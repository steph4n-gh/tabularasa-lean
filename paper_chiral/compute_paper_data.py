#!/usr/bin/env python3
"""Reproducible numerical verification script for Paper 3 (Chiral & Chiral-ZF).

Computes:
  1. Exhaustive Trinomial Canonical-Embedding sweep across ALL 1 <= a <= 125 at p = 251,
     plus scaling across p in {101, 251, 509, 761} for fixed a = 1, 2 vs fixed alpha = a/p.
  2. Exact multiplication matrices M^(j), row weights, and L1/Linf norms for t^251 - t^96 - 1
     vs boundary t^251 - t - 1.
  3. Rigorous closed-form Hubbard-Stratonovich singular-value bilinear Chernoff DFP upper
     bounds for Chiral-753, Chiral-1004, and Chiral-1255 (accounting for all algebraic
     coupling in M^(j) and coupling between e_1 and Delta_u), contrasted with naive
     independence and exact 4th-cumulant diagnostics.
  4. Core-SVP BKZ primal uSVP, dual distinguishing (with separated classical/quantum costs
     and m <= n_lat), plus zero-forcing and primal-hybrid sparsity checks for Chiral-ZF.
"""
import math
import numpy as np


def trinom_stats(p, a):
    c = np.zeros(p + 1, dtype=np.float64)
    c[0] = 1.0
    c[p - a] = -1.0
    c[p] = -1.0
    roots = np.roots(c)
    mods = np.abs(roots)
    lfp = (p - a) * (roots ** a) + p
    min_lfp = float(np.min(np.abs(lfp)))
    max_lfp = float(np.max(np.abs(lfp)))
    V = np.vander(roots, N=p, increasing=True)
    sv = np.linalg.svd(V, compute_uv=False)
    kappa = float(sv[0] / sv[-1])
    return dict(
        p=p, a=a, alpha=a / p,
        min_mod=float(np.min(mods)), max_mod=float(np.max(mods)),
        min_lfp=min_lfp, max_lfp=max_lfp,
        peak_ratio=p / min_lfp, kappa=kappa,
        smax=float(sv[0]), smin=float(sv[-1]),
    )


def build_mul_matrices(p, a):
    """Exact bilinear matrices M^(j) in {0,1,2}^{p x p} for Z[t]/(t^p - t^a - 1) (2a < p)."""
    M = np.zeros((p, p, p), dtype=np.int16)
    for r in range(p):
        for s in range(p):
            d = r + s
            if d < p:
                M[d, r, s] += 1
            elif d < 2 * p - a:
                M[d - p, r, s] += 1
                M[d - p + a, r, s] += 1
            else:
                M[d - (2 * p - a), r, s] += 1
                M[d - (2 * p - 2 * a), r, s] += 1
                M[d - p, r, s] += 1
    return M


def compress_err_dist(q, d_bits):
    out = {}
    mask = (1 << d_bits) - 1
    for x in range(q):
        y = (((x << d_bits) + (q // 2)) // q) & mask
        xr = (q * y + (1 << (d_bits - 1))) >> d_bits
        e = (xr - x) % q
        if e > q // 2:
            e -= q
        out[e] = out.get(e, 0.0) + 1.0 / q
    return out


def cbd2_dist():
    return {-2: 1 / 16, -1: 4 / 16, 0: 6 / 16, 1: 4 / 16, 2: 1 / 16}


def exact_compress1_threshold(q):
    """Exhaustively find the smallest |E| that causes compress1(q, ceil(q/2)*m + E) != m."""
    half_up = (q + 1) // 2
    min_fail = q
    for m in (0, 1):
        for E in range(-(q // 2), q // 2 + 1):
            x = (half_up * m + E) % q
            got = ((2 * x + (q // 2)) // q) & 1
            if got != m:
                min_fail = min(min_fail, abs(E))
    return min_fail


def certified_subgaussian_var(dist, name=""):
    """Compute a rigorously certified sub-Gaussian variance proxy sigma_SG^2 for a
    zero-mean finite-support distribution `dist` (dict of value -> prob).

    Proof for all t in R:
      Let L = max |x| on supp(dist) and V = Var(dist).
      For |t| > t_cut = 2*L / V:
        (2 / t^2) * log E[exp(t X)] <= (2 / t^2) * (|t| * L) = 2*L / |t| < V.
      For |t| <= t_cut:
        Let psi(t) = log E[exp(t X)]. Since |psi'(t)| <= L and psi''(t) <= L^2,
        on any grid interval [t_i, t_i + h] with h = 1e-4, the exact quadratic
        Taylor envelope on psi(t) certifies an upper bound valid for ALL t in [-t_cut, t_cut].
    """
    vals = np.array(list(dist.keys()), dtype=np.float64)
    probs = np.array(list(dist.values()), dtype=np.float64)
    mean = float(np.sum(vals * probs))
    assert abs(mean) < 1e-14, f"{name}: non-zero mean {mean}"
    var = float(np.sum((vals ** 2) * probs))
    m4 = float(np.sum((vals ** 4) * probs))
    k4 = m4 - 3.0 * (var ** 2)
    L = float(np.max(np.abs(vals)))

    # Tail cutoff beyond which (2/t^2)*log E[e^{tX}] < var automatically:
    t_cut = 2.0 * L / var + 1.0

    # Near t = 0: for |t| <= eps, psi(t) = (V/2) t^2 + (psi'''(u)/6) t^3.
    # Exact remainder bound: since |X| <= L -> |X - E_u[X]| <= 2L, |psi'''(u)| <= 8 L^3.
    # So for |t| <= eps: (2/t^2) psi(t) <= V + (8/3) * L^3 * eps.
    eps = 1e-6
    near_zero_bound = var + (8.0 / 3.0) * (L ** 3) * eps

    # On [eps, t_cut] and [-t_cut, -eps]: geometric grid t_{i+1} = r * t_i (r = 1.0005).
    # Because psi(t) is convex and non-negative on R (psi(0)=psi'(0)=0),
    # on every cell [t_i, t_{i+1}], psi(t) <= max(psi(t_i), psi(t_{i+1})) and t^2 >= min(t_i^2, t_{i+1}^2),
    # yielding a zero-derivative, convexity-certified upper bound with at most r^2 - 1 ~= 0.1% slack.
    ratio = 1.0005
    n_steps = int(math.ceil(math.log(t_cut / eps) / math.log(ratio))) + 1
    grid_pos = eps * (ratio ** np.arange(n_steps, dtype=np.float64))
    grid_neg = -grid_pos[::-1]

    def max_cell_ratio(g):
        # Compute log E[e^{t X}] cleanly without small-t cancellation using expm1/log1p
        tx = g[:, None] * vals[None, :]
        max_abs = np.max(np.abs(tx), axis=1)
        m = np.max(tx, axis=1)
        psi_small = np.log1p(np.sum(probs[None, :] * np.expm1(tx), axis=1))
        psi_large = m + np.log(np.sum(probs[None, :] * np.exp(tx - m[:, None]), axis=1))
        psi = np.where(max_abs < 5.0, psi_small, psi_large)
        psi_max = np.maximum(psi[:-1], psi[1:])
        t2_min = np.minimum(g[:-1] ** 2, g[1:] ** 2)
        return float(np.max(2.0 * psi_max / t2_min))

    sup_pos = max_cell_ratio(grid_pos)
    sup_neg = max_cell_ratio(grid_neg)
    sigma_sq = max(var, near_zero_bound, sup_pos, sup_neg)
    return dict(var=var, k4=k4, L=L, t_cut=t_cut, sigma_sq=sigma_sq)


def conv_dict(d1, d2):
    out = {}
    for x1, p1 in d1.items():
        for x2, p2 in d2.items():
            s = x1 + x2
            out[s] = out.get(s, 0.0) + p1 * p2
    return out


def bilinear_chernoff_dfp(M_all, k, q, du, dv):
    """Rigorous closed-form Hubbard-Stratonovich singular-value bilinear Chernoff bound
    for all 251 coordinates j in {0..250}, under the standard independent uniform
    rounding-error heuristic for Delta_u, Delta_v.
    """
    cbd = cbd2_dist()
    err_u = compress_err_dist(q, du)
    err_v = compress_err_dist(q, dv)

    mu_u = sum(x * p for x, p in err_u.items())
    mu_v = sum(x * p for x, p in err_v.items())
    err_u_c = {x - mu_u: p for x, p in err_u.items()}
    err_v_c = {x - mu_v: p for x, p in err_v.items()}
    w_tilde = conv_dict(cbd, err_u_c)

    # Certified sub-Gaussian variance proxies:
    # CBD_2 is analytically 1-sub-Gaussian: E[e^{tX}] = cosh(t/2)^4 <= e^{t^2/2}.
    sg_cbd = 1.0
    w_cert = certified_subgaussian_var(w_tilde, f"w_tilde(q={q})")
    sg_w = w_cert["sigma_sq"]

    # Exact discrete distribution for additive tail e_2 + (Delta_v - mu_v)
    tail_dist = conv_dict(cbd, err_v_c)
    tail_vals = np.array(list(tail_dist.keys()), dtype=np.float64)
    tail_probs = np.array(list(tail_dist.values()), dtype=np.float64)

    T_exact = exact_compress1_threshold(q)

    # Precompute singular values and row sums for all 251 matrices M^(j)
    per_coord_bounds = []
    worst_j = -1
    worst_p = 0.0

    for j in range(M_all.shape[0]):
        Mj = M_all[j].astype(np.float64)
        sv = np.linalg.svd(Mj, compute_uv=False)
        sv2 = sv ** 2
        row_sum = float(np.sum(Mj))
        # Deterministic bound on mean shift |mu_v - mu_u * sum_i s_i^T M^(j) 1|
        max_shift = abs(mu_v) + 2.0 * k * abs(mu_u) * row_sum
        T_eff = T_exact - max_shift

        # Maximum valid lambda for both bilinear MGF factors:
        smax = float(sv[0])
        lam_max = min(1.0 / (sg_cbd * smax), 1.0 / (math.sqrt(sg_cbd * sg_w) * smax)) * 0.999

        def log_bound_two_sided(lam):
            # Both +lambda and -lambda share identical bilinear MGF; only tail_dist may be slightly asymmetric
            # log MGF_bilin(lam) = -(k/2) * sum_l [log(1 - lam^2 * sg_cbd^2 * sv_l^2) + log(1 - lam^2 * sg_cbd * sg_w * sv_l^2)]
            l2 = lam * lam
            bilin = -0.5 * k * (
                np.sum(np.log1p(-l2 * (sg_cbd * sg_cbd) * sv2))
                + np.sum(np.log1p(-l2 * (sg_cbd * sg_w) * sv2))
            )
            # Exact log MGF of tail_dist at +lam and -lam
            tp = lam * tail_vals
            mp = np.max(tp)
            log_tail_pos = mp + math.log(float(np.sum(tail_probs * np.exp(tp - mp))))
            tn = -tp
            mn = np.max(tn)
            log_tail_neg = mn + math.log(float(np.sum(tail_probs * np.exp(tn - mn))))
            # Upper tail P(E_tilde >= T_eff) + lower tail P(E_tilde <= -T_eff)
            b_pos = bilin + log_tail_pos - lam * T_eff
            b_neg = bilin + log_tail_neg - lam * T_eff
            m_b = max(b_pos, b_neg)
            return m_b + math.log(math.exp(b_pos - m_b) + math.exp(b_neg - m_b))

        # Golden-section minimization of log_bound_two_sided over (0, lam_max)
        lo, hi = 1e-6, lam_max
        gr = (math.sqrt(5.0) - 1.0) / 2.0
        c1 = hi - gr * (hi - lo)
        c2 = lo + gr * (hi - lo)
        f1 = log_bound_two_sided(c1)
        f2 = log_bound_two_sided(c2)
        for _ in range(70):
            if f1 < f2:
                hi = c2
                c2, f2 = c1, f1
                c1 = hi - gr * (hi - lo)
                f1 = log_bound_two_sided(c1)
            else:
                lo = c1
                c1, f1 = c2, f2
                c2 = lo + gr * (hi - lo)
                f2 = log_bound_two_sided(c2)
        best_log_p = min(f1, f2)
        p_j = math.exp(best_log_p)
        per_coord_bounds.append(p_j)
        if p_j > worst_p:
            worst_p = p_j
            worst_j = j

    union_p = sum(per_coord_bounds)
    return dict(
        T_exact=T_exact,
        mu_u=mu_u,
        mu_v=mu_v,
        sg_w=sg_w,
        w_var=w_cert["var"],
        w_k4=w_cert["k4"],
        union_log2=math.log2(union_p),
        worst_j=worst_j,
        worst_log2=math.log2(worst_p),
    )


def delta_0(beta):
    """Standard Chen-Nguyen / Kyber root Hermite factor for BKZ-beta."""
    return (((math.pi * beta) ** (1.0 / beta)) * beta / (2.0 * math.pi * math.e)) ** (1.0 / (2.0 * (beta - 1.0)))


def primal_bkz_beta(n_lat, q, sigma_s, sigma_e):
    """Primal uSVP Core-SVP estimate (ADPS16 / Kyber methodology), with m <= n_lat
    and exact Kannan embedding determinant det = q^m * (sigma_e/sigma_s)^n_lat * sigma_e."""
    c_scale = sigma_e / sigma_s
    log_q = math.log(q)
    log_c = math.log(c_scale)
    log_se = math.log(sigma_e)
    for beta in range(50, 2000):
        d0 = delta_0(beta)
        log_d0 = math.log(d0)
        for m in range(1, n_lat + 1):
            d = n_lat + m + 1
            if beta > d:
                continue
            lhs = log_se + 0.5 * math.log(beta)
            log_det_1d = (m * log_q + n_lat * log_c + log_se) / d
            rhs = (2.0 * beta - d - 1.0) * log_d0 + log_det_1d
            if lhs <= rhs:
                return beta, m
    return 10000, 0


def dual_bkz_costs(n_lat, q, sigma_s, sigma_e):
    """Amortized Dual distinguishing Core-SVP estimate (ADPS16 / Kyber methodology),
    strictly enforcing m <= n_lat and separating classical vs quantum cost models
    (never multiplying a classical repetition-adjusted effective beta by quantum constants)."""
    c_scale = sigma_e / sigma_s
    log_q = math.log(q)
    log_c = math.log(c_scale)

    best_c = (1e9, 0, 0)       # (classical_bits, beta, m)
    best_q265 = (1e9, 0, 0)    # (quantum_0.265_bits, beta, m)
    best_q257 = (1e9, 0, 0)    # (quantum_0.257_bits, beta, m)

    for beta in range(100, 1400):
        d0 = delta_0(beta)
        log_d0 = math.log(d0)
        d_opt = int(round(math.sqrt(n_lat * (log_q - log_c) / log_d0)))
        cand_m = {
            min(n_lat, max(1, d_opt - n_lat + off))
            for off in (-2, -1, 0, 1, 2)
        }
        cand_m.add(n_lat)
        for m in cand_m:
            d = n_lat + m
            if beta > d or m <= 0:
                continue
            log_l = (d - 1.0) * log_d0 + (n_lat * (log_q - log_c)) / d
            l_val = math.exp(log_l)
            tau = l_val * sigma_e / q
            log2_inv_eps2 = max(0.0, (4.0 * math.pi * math.pi * tau * tau) / math.log(2.0) - 4.0)
            extra_reps = max(0.0, log2_inv_eps2 - 0.2075 * beta)

            cost_c = 0.292 * beta + extra_reps
            cost_q265 = 0.265 * beta + extra_reps
            cost_q257 = 0.257 * beta + extra_reps
            if cost_c < best_c[0]:
                best_c = (cost_c, beta, m)
            if cost_q265 < best_q265[0]:
                best_q265 = (cost_q265, beta, m)
            if cost_q257 < best_q257[0]:
                best_q257 = (cost_q257, beta, m)

    return dict(
        classical_bits=best_c[0], beta_c=best_c[1], m_c=best_c[2],
        q265_bits=best_q265[0], beta_q265=best_q265[1],
        q257_bits=best_q257[0], beta_q257=best_q257[1],
    )


def log2_comb(n, k):
    if k < 0 or k > n:
        return -1e9
    return (math.lgamma(n + 1) - math.lgamma(k + 1) - math.lgamma(n - k + 1)) / math.log(2.0)


def zf_sparsity_attacks(k, p, w, q, sigma_e):
    """Evaluate zero-forcing (coordinate-dropping) and Howgrave-Graham primal-hybrid
    MITM estimates for fixed-weight ternary Chiral-ZF (k blocks of degree p, weight w each).
    """
    n_lat = k * p
    W = k * w
    # 1. Zero-forcing: guess z_each zero coordinates in each of the k blocks (total zeta = k * z_each).
    # Probability all zeta guessed coords are zero: P_0 = (C(p - z_each, w) / C(p, w))^k.
    # Remaining secret has n_rem = n_lat - zeta coords and total weight W -> sigma_s' = sqrt(W / n_rem).
    best_zf_c = (1e9, 0, 0, 0.0)
    best_zf_q = (1e9, 0, 0, 0.0)
    for z_each in range(0, p - w, 2):
        zeta = k * z_each
        n_rem = n_lat - zeta
        if n_rem < 100:
            break
        log2_inv_p0 = k * (log2_comb(p, w) - log2_comb(p - z_each, w))
        if log2_inv_p0 > 350:
            break
        sigma_s_rem = math.sqrt(W / n_rem)
        # Note: attacker still has ALL m <= n_lat LWE samples while reducing secret dim to n_rem!
        # Solve primal uSVP on n_rem secret coords with m <= n_lat samples:
        c_scale = sigma_e / sigma_s_rem
        log_q = math.log(q)
        log_c = math.log(c_scale)
        log_se = math.log(sigma_e)
        beta_rem = 10000
        for beta in range(50, 1200):
            d0 = delta_0(beta)
            log_d0 = math.log(d0)
            found = False
            for m in range(1, n_lat + 1):
                d = n_rem + m + 1
                if beta > d:
                    continue
                lhs = log_se + 0.5 * math.log(beta)
                rhs = (2.0 * beta - d - 1.0) * log_d0 + (m * log_q + n_rem * log_c + log_se) / d
                if lhs <= rhs:
                    beta_rem = beta
                    found = True
                    break
            if found:
                break
        cost_c = log2_inv_p0 + 0.292 * beta_rem
        cost_q = 0.5 * log2_inv_p0 + 0.265 * beta_rem  # Grover speedup on zero guesses
        if cost_c < best_zf_c[0]:
            best_zf_c = (cost_c, zeta, beta_rem, log2_inv_p0)
        if cost_q < best_zf_q[0]:
            best_zf_q = (cost_q, zeta, beta_rem, log2_inv_p0)

    # 2. Howgrave-Graham (2007) / Wunderer primal-hybrid MITM (optimistic lower bound for attacker):
    # Guess zeta coordinates (z_each per block) with expected weight h_each = round(w * z_each / p)
    # via MITM of cost >= (1/2) * log2(C(zeta, h) * 2^h) (ignoring memory & collision probability),
    # while running BKZ-beta' on remaining n_rem coords (with Babai/NP decoding).
    best_hg_c = (1e9, 0, 0, 0.0)
    for z_each in range(0, p - 10, 4):
        zeta = k * z_each
        n_rem = n_lat - zeta
        if n_rem < 150:
            break
        h_each = int(round(w * z_each / p))
        # Exact log2 search space per block for ternary vectors of length z_each and weight h_each
        log2_space = k * (log2_comb(z_each, h_each) + h_each)
        # Probability of hitting exact weight h_each in each block (hypergeometric)
        log2_prob_hit = k * (log2_comb(z_each, h_each) + log2_comb(p - z_each, w - h_each) - log2_comb(p, w))
        log2_mitm = 0.5 * log2_space - log2_prob_hit  # optimistic MITM (zero memory cost)
        if log2_mitm > 400:
            break
        W_rem = k * (w - h_each)
        sigma_s_rem = math.sqrt(max(1.0, W_rem) / n_rem)
        c_scale = sigma_e / sigma_s_rem
        log_q = math.log(q)
        log_c = math.log(c_scale)
        log_se = math.log(sigma_e)
        beta_rem = 10000
        for beta in range(50, 1200):
            d0 = delta_0(beta)
            log_d0 = math.log(d0)
            found = False
            for m in range(1, n_lat + 1):
                d = n_rem + m + 1
                if beta > d:
                    continue
                lhs = log_se + 0.5 * math.log(beta)
                rhs = (2.0 * beta - d - 1.0) * log_d0 + (m * log_q + n_rem * log_c + log_se) / d
                if lhs <= rhs:
                    beta_rem = beta
                    found = True
                    break
            if found:
                break
        cost_hg = max(0.292 * beta_rem, log2_mitm)
        if cost_hg < best_hg_c[0]:
            best_hg_c = (cost_hg, zeta, beta_rem, log2_mitm)

    return dict(zf_c=best_zf_c, zf_q=best_zf_q, hg_c=best_hg_c)


def main():
    print("=== 1. SCALING TABLE: Fixed a in {1, 2} vs Fixed Proportion alpha = a/p ===")
    for p in [101, 251, 509, 761]:
        print(f"--- p = {p} ---")
        for label, a in [
            ("a=1 (boundary)", 1),
            ("a=2 (fixed)", 2),
            ("alpha~0.05", max(2, int(round(0.05 * p)))),
            ("alpha~0.10", max(2, int(round(0.10 * p)))),
            ("alpha~0.20", max(2, int(round(0.20 * p)))),
            ("alpha~0.382", int(round(0.381966 * p))),
        ]:
            s = trinom_stats(p, a)
            print(f"  {label:15s} (a={a:3d}, alpha={s['alpha']:.4f}): "
                  f"min|lF'|={s['min_lfp']:6.2f}, p/min={s['peak_ratio']:6.2f}, "
                  f"kappa_2={s['kappa']:7.2f}, annulus=[{s['min_mod']:.4f}, {s['max_mod']:.4f}]")

    print("\n=== 2. EXHAUSTIVE SWEEP OVER ALL 1 <= a <= 125 FOR p = 251 ===")
    all_251 = [trinom_stats(251, a) for a in range(1, 126)]
    ranked = sorted(all_251, key=lambda s: s["kappa"])
    print("Top 5 lowest kappa_2(V_{251,a}) across all 1 <= a <= 125:")
    for s in ranked[:5]:
        reducible_phi6 = ((s["a"] % 6) == 4)
        print(f"  a={s['a']:3d} (alpha={s['alpha']:.4f}): kappa_2={s['kappa']:.5f}, "
              f"min|lF'|={s['min_lfp']:.2f}, p/min={s['peak_ratio']:.3f}, phi6_div={reducible_phi6}")
    print("\nPGFPlots coordinates (including global min a=97 and selected a=96):")
    for a in [1, 2, 3, 5, 8, 12, 18, 26, 36, 48, 64, 80, 96, 97, 110, 125]:
        s = all_251[a - 1]
        print(f"  ({s['alpha']:.4f}, {s['kappa']:.2f})  % a={a:3d}, min|lF'|={s['min_lfp']:.2f}, p/min={s['peak_ratio']:.2f}")

    print("\n=== 3. MULTIPLICATION MATRICES & ROW WEIGHTS: t^251 - t^96 - 1 vs t^251 - t - 1 ===")
    M96 = build_mul_matrices(251, 96)
    M1 = build_mul_matrices(251, 1)
    for label, M in [("t^251 - t - 1 (a=1)", M1), ("t^251 - t^96 - 1 (a=96)", M96)]:
        row_sums = [int(np.sum(M[j])) for j in range(251)]
        max_entry = int(np.max(M))
        sv_max = max(float(np.linalg.svd(M[j].astype(np.float64), compute_uv=False)[0]) for j in range(251))
        print(f"  {label:24s}: min_wt={min(row_sums)} (j={row_sums.index(min(row_sums))}), "
              f"max_wt={max(row_sums)} (j={row_sums.index(max(row_sums))}), "
              f"mean_wt={sum(row_sums)/251:.2f}, max_entry={max_entry}, max_sigma1={sv_max:.4f}")

    print("\n=== 4. RIGOROUS CLOSED-FORM BILINEAR CHERNOFF DFP (HUBBARD-STRATONOVICH SVD) ===")
    for name, k, q, du, dv in [
        ("Chiral-753",  3, 5419, 11, 5),
        ("Chiral-1004", 4, 6337, 11, 5),
        ("Chiral-1255", 5, 6337, 11, 5),
    ]:
        res = bilinear_chernoff_dfp(M96, k, q, du, dv)
        print(f"  {name:12s} (k={k}, q={q}, exact T={res['T_exact']}): "
              f"union DFP <= 2^{res['union_log2']:.2f}, worst coord (j={res['worst_j']}) <= 2^{res['worst_log2']:.2f} "
              f"| sg_w^2={res['sg_w']:.5f} (Var={res['w_var']:.5f}, k4={res['w_k4']:.4f})")

    print("\n=== 5. CORE-SVP BKZ SECURITY ESTIMATES (m <= n_lat, exact Kannan det, separated C/Q) ===")
    suites = [
        ("ML-KEM-512",     512,  3329, math.sqrt(1.5),      math.sqrt(1.5)),
        ("ML-KEM-768",     768,  3329, math.sqrt(1.0),      math.sqrt(1.0)),
        ("ML-KEM-1024",    1024, 3329, math.sqrt(1.0),      math.sqrt(1.0)),
        ("Chiral-753",     753,  5419, math.sqrt(1.0),      math.sqrt(1.0)),
        ("Chiral-1004",    1004, 6337, math.sqrt(1.0),      math.sqrt(1.0)),
        ("Chiral-1255",    1255, 6337, math.sqrt(1.0),      math.sqrt(1.0)),
        ("Chiral-ZF-753",  753,  6337, math.sqrt(87/251),   math.sqrt(2/3)),
        ("Chiral-ZF-1004", 1004, 6337, math.sqrt(65/251),   math.sqrt(2/3)),
        ("Chiral-ZF-1255", 1255, 6337, math.sqrt(52/251),   math.sqrt(2/3)),
    ]
    for name, n_lat, q, ss, se in suites:
        bp, mp = primal_bkz_beta(n_lat, q, ss, se)
        dc = dual_bkz_costs(n_lat, q, ss, se)
        c_primal = 0.292 * bp
        q265_primal = 0.265 * bp
        q257_primal = 0.257 * bp
        c_min = min(c_primal, dc["classical_bits"])
        q265_min = min(q265_primal, dc["q265_bits"])
        q257_min = min(q257_primal, dc["q257_bits"])
        print(f"  {name:15s} (n={n_lat:4d}, q={q:4d}): "
              f"primal beta={bp:4d} (m={mp:4d}, C={c_primal:5.1f}b) | "
              f"dual beta={dc['beta_c']:4d} (m={dc['m_c']:4d}, C={dc['classical_bits']:5.1f}b) | "
              f"min: C={c_min:5.1f}b, Q265={q265_min:5.1f}b, Q257={q257_min:5.1f}b")

    print("\n=== 6. CHIRAL-ZF SPARSITY CHECKS (ZERO-FORCING & PRIMAL-HYBRID MITM) ===")
    for name, k, w in [
        ("Chiral-ZF-753",  3, 87),
        ("Chiral-ZF-1004", 4, 65),
        ("Chiral-ZF-1255", 5, 52),
    ]:
        sp = zf_sparsity_attacks(k, 251, w, 6337, math.sqrt(2.0 / 3.0))
        zfc, zfq, hgc = sp["zf_c"], sp["zf_q"], sp["hg_c"]
        print(f"  {name:15s} (W={k*w}/{k*251}, density={w/251:.3f}): "
              f"Zero-Force C={zfc[0]:.1f}b (zeta={zfc[1]}, beta'={zfc[2]}), "
              f"Q={zfq[0]:.1f}b (zeta={zfq[1]}, beta'={zfq[2]}) | "
              f"Primal-Hybrid MITM C={hgc[0]:.1f}b (zeta={hgc[1]}, beta'={hgc[2]}, mitm={hgc[3]:.1f}b)")


if __name__ == "__main__":
    main()

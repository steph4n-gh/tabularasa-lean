#!/usr/bin/env python3
"""
Standalone Post-Quantum Non-Cyclotomic Ring Certifier CLI
=========================================================
Generates and optionally kernel-verifies standalone, zero-Mathlib Lean 4
certificates (strictly `[propext]`-only) for:

  1. General monic integer polynomials (`--poly c0,c1,...,cd`):
     - Exact complex root annulus via Rump-SDD Schur-Cohn Bezoutian certificates
       (Part I of `Discovered.NonCyclotomicRingCertifier`).
     - Optional mod-q irreducibility -> Z[t]-irreducibility + zero intermediate
       subfields (prime degree) + Dedekind S_p Galois rigidity (Part III).

  2. Arbitrary prime-degree NTRU-Prime trinomials `t^p - t - 1 mod q`
     (`--trinomial p q [--sntrup-w w]`):
     - Exact complex root annulus + 2x multiplication expansion + k* = 2
       contraction + single-axiom realizability (Part II).
     - Fast Kronecker-packed Rabin prime-degree irreducibility over F_q[t] and
       Z[t] + zero intermediate subfields (Part IV).
     - Optional deterministic zero-decryption-failure certificate for
       Streamlined NTRU Prime parameters `(p, q, w)` with `q >= 16w + 1` (Part V).

Zero external Python dependencies (pure Python 3 standard library).
"""

import argparse
import cmath
import math
import os
import subprocess
import sys
from fractions import Fraction
from typing import List, Optional, Tuple


# ---------------------------------------------------------------------------
# Basic arithmetic helpers
# ---------------------------------------------------------------------------

def is_prime(n: int) -> bool:
    if n < 2:
        return False
    if n < 4:
        return True
    if n % 2 == 0 or n % 3 == 0:
        return False
    d = 5
    while d * d <= n:
        if n % d == 0 or n % (d + 2) == 0:
            return False
        d += 6
    return True


def ceil_sqrt_strict(n: int) -> int:
    """Smallest integer b >= 2 such that n < b * b."""
    b = math.isqrt(n) + 1
    while b * b <= n:
        b += 1
    return max(2, b)


# ---------------------------------------------------------------------------
# Polynomial root finding (Durand-Kerner) & Rump-SDD Schur-Cohn Bezoutian
# ---------------------------------------------------------------------------

def poly_eval_complex(coeffs: List[int], z: complex) -> complex:
    acc = 0j
    for c in reversed(coeffs):
        acc = acc * z + c
    return acc


def durand_kerner_roots(coeffs: List[int], iters: int = 400) -> List[complex]:
    """Find all complex roots of a monic polynomial coeffs[0] + ... + 1*t^d."""
    d = len(coeffs) - 1
    assert coeffs[d] == 1, "Polynomial must be monic"
    # Initial radius bound (Cauchy)
    radius = 1.0 + max(abs(c) for c in coeffs[:-1])
    roots = [
        radius * cmath.exp(2j * math.pi * (k + 0.1234567) / d)
        for k in range(d)
    ]
    for _ in range(iters):
        max_delta = 0.0
        for i in range(d):
            zi = roots[i]
            val = poly_eval_complex(coeffs, zi)
            denom = 1.0 + 0j
            for j in range(d):
                if i != j:
                    diff = zi - roots[j]
                    if abs(diff) < 1e-15:
                        diff = 1e-12 + 1e-12j
                    denom *= diff
            delta = val / denom
            roots[i] = zi - delta
            if abs(delta) > max_delta:
                max_delta = abs(delta)
        if max_delta < 1e-13:
            break
    return roots


def scale_poly_upper(coeffs: List[int], a: int, b: int) -> List[int]:
    """P_{a,b}(w) = sum_{j=0}^d c_j * a^j * b^(d-j) * w^j (matches Lean `scaleZPoly`)."""
    d = len(coeffs) - 1
    return [coeffs[j] * (a ** j) * (b ** (d - j)) for j in range(d + 1)]


def scale_poly_lower(coeffs: List[int], a: int, b: int) -> List[int]:
    """P^*_{a,b}(w) = sum_{j=0}^d c_{d-j} * b^j * a^(d-j) * w^j (matches Lean `revScaleZPoly`)."""
    d = len(coeffs) - 1
    return [coeffs[d - j] * (b ** j) * (a ** (d - j)) for j in range(d + 1)]


def schur_bezoutian(p: List[int]) -> List[List[int]]:
    """Exact integer Schur-Cohn Bezoutian matrix B_{i,j} (matches Lean `schurMatrixEntry`)."""
    d = len(p) - 1
    B = [[0] * d for _ in range(d)]
    for i in range(d):
        for j in range(d):
            s = 0
            for k in range(min(i, j) + 1):
                s += p[d - (i - k)] * p[d - (j - k)] - p[i - k] * p[j - k]
            B[i][j] = s
    return B


def check_rump_sdd(B: List[List[int]], D: int, L: List[List[int]], require_all_pos: bool = False) -> Tuple[bool, List[int]]:
    """Verify exact Lean `checkRumpSDD` (or `checkRumpSDDMin ... 1` when `require_all_pos=True`)."""
    d = len(B)
    R = [[0] * d for _ in range(d)]
    for i in range(d):
        for j in range(d):
            ltl = sum(L[r][i] * L[r][j] for r in range(d))
            R[i][j] = D * B[i][j] - ltl
    margins = []
    for i in range(d):
        off = sum(abs(R[i][j]) for j in range(d) if j != i)
        margins.append(R[i][i] - off)
    if require_all_pos:
        ok = (D >= 1) and all(m >= 1 for m in margins)
    else:
        ok = (D >= 1) and all(m >= 0 for m in margins) and (margins[0] >= 1)
    return ok, margins


def compute_rump_sdd_cert(p: List[int], require_all_pos: bool = False) -> Optional[Tuple[int, List[List[int]], List[int]]]:
    """
    Compute an exact integer upper-triangular Cholesky certificate `(D, L)` such
    that `D * B - L^T L` is strictly diagonally dominant (`checkRumpSDD = true`).
    Uses float Cholesky on `(1 - eps) * B` scaled by `D = S^2` (or `D = 1` if B is large).
    """
    d = len(p) - 1
    B = schur_bezoutian(p)
    # Try D = 1 first (if B is already large), then increasing perfect-square D = S^2
    for S in [1, 2, 4, 16, 64, 256, 1024, 4096, 65536]:
        D = S * S
        for shrink in [1e-4, 1e-3, 5e-3, 1e-2, 5e-2, 1e-5, 1e-6]:
            # Compute upper-triangular Cholesky R of M = D * B * (1 - shrink)
            # We want R^T R ≈ (1 - shrink) * D * B so D*B - R^T R ≈ shrink * D * B > 0
            # Even better: subtract `eps * trace/d * I` so residual ≈ eps * I (pure diagonal!)
            diag_min = min(B[i][i] for i in range(d))
            if diag_min <= 0:
                return None
            # Float Cholesky on M = D * B - delta * I
            # Choose delta as a small fraction of minimum eigenvalue estimate
            # First run plain Cholesky on D * B to estimate smallest pivot
            M0 = [[float(D * B[i][j]) for j in range(d)] for i in range(d)]
            # Cholesky: M0 = U^T U (upper triangular U)
            U0 = [[0.0] * d for _ in range(d)]
            spd = True
            for i in range(d):
                s = M0[i][i] - sum(U0[k][i] ** 2 for k in range(i))
                if s <= 0.0:
                    spd = False
                    break
                U0[i][i] = math.sqrt(s)
                for j in range(i + 1, d):
                    U0[i][j] = (M0[i][j] - sum(U0[k][i] * U0[k][j] for k in range(i))) / U0[i][i]
            if not spd:
                return None
            min_piv_sq = min(U0[i][i] ** 2 for i in range(d))
            delta = shrink * min_piv_sq
            M = [[float(D * B[i][j]) - (delta if i == j else 0.0) for j in range(d)] for i in range(d)]
            U = [[0.0] * d for _ in range(d)]
            ok_chol = True
            for i in range(d):
                s = M[i][i] - sum(U[k][i] ** 2 for k in range(i))
                if s <= 0.0:
                    ok_chol = False
                    break
                U[i][i] = math.sqrt(s)
                for j in range(i + 1, d):
                    U[i][j] = (M[i][j] - sum(U[k][i] * U[k][j] for k in range(i))) / U[i][i]
            if not ok_chol:
                continue
            L = [[int(round(U[i][j])) if j >= i else 0 for j in range(d)] for i in range(d)]
            ok, margins = check_rump_sdd(B, D, L, require_all_pos=require_all_pos)
            if ok:
                return D, L, margins
    return None


def find_annulus_certs(coeffs: List[int]) -> Tuple[int, int, int, List[List[int]], int, int, int, List[List[int]]]:
    """Automatically find tight rational annulus aLo/bLo < |lambda| < aHi/bHi with Rump-SDD certs."""
    roots = durand_kerner_roots(coeffs)
    mags = [abs(r) for r in roots]
    r_min, r_max = min(mags), max(mags)
    if r_min <= 1e-12:
        raise ValueError("Polynomial appears to have root 0; constant term must be nonzero.")

    # Choose clean denominator 100 (or 1000 if needed)
    for b in [100, 200, 500, 1000]:
        a_lo = max(1, int(math.floor(r_min * b)) - 1)
        a_hi = int(math.ceil(r_max * b)) + 1
        # Tighten as much as possible while keeping Rump-SDD cert valid
        p_lo = scale_poly_lower(coeffs, a_lo, b)
        p_hi = scale_poly_upper(coeffs, a_hi, b)
        c_lo = compute_rump_sdd_cert(p_lo, require_all_pos=True)
        c_hi = compute_rump_sdd_cert(p_hi, require_all_pos=False)
        if c_lo is not None and c_hi is not None:
            return a_lo, b, c_lo[0], c_lo[1], a_hi, b, c_hi[0], c_hi[1]
    raise RuntimeError(f"Could not find Rump-SDD annulus certificate around [{r_min:.5f}, {r_max:.5f}].")


# ---------------------------------------------------------------------------
# Finite-field polynomial algebra (for F_q irreducibility & Dedekind S_p)
# ---------------------------------------------------------------------------

def fp_trim(a: List[int], q: int) -> List[int]:
    r = [x % q for x in a]
    while r and r[-1] == 0:
        r.pop()
    return r


def fp_mul(a: List[int], b: List[int], q: int) -> List[int]:
    if not a or not b:
        return []
    out = [0] * (len(a) + len(b) - 1)
    for i, ai in enumerate(a):
        if ai:
            for j, bj in enumerate(b):
                out[i + j] = (out[i + j] + ai * bj) % q
    return fp_trim(out, q)


def fp_divmod(a: List[int], b: List[int], q: int) -> Tuple[List[int], List[int]]:
    r = fp_trim(a, q)
    b = fp_trim(b, q)
    assert b, "Division by zero polynomial"
    db = len(b) - 1
    inv_lb = pow(b[-1], q - 2, q)
    if len(r) < len(b):
        return [], r
    quo = [0] * (len(r) - db)
    for i in range(len(r) - 1, db - 1, -1):
        if i < len(r) and r[i] != 0:
            f = (r[i] * inv_lb) % q
            quo[i - db] = f
            for j in range(db + 1):
                r[i - db + j] = (r[i - db + j] - f * b[j]) % q
    return fp_trim(quo, q), fp_trim(r, q)


def fp_gcd(a: List[int], b: List[int], q: int) -> List[int]:
    x, y = fp_trim(a, q), fp_trim(b, q)
    while y:
        _, r = fp_divmod(x, y, q)
        x, y = y, r
    if x:
        inv = pow(x[-1], q - 2, q)
        x = [(c * inv) % q for c in x]
    return x


def fp_powmod(base: List[int], e: int, mod: List[int], q: int) -> List[int]:
    res = [1]
    _, cur = fp_divmod(base, mod, q)
    while e > 0:
        if e & 1:
            _, res = fp_divmod(fp_mul(res, cur, q), mod, q)
        e >>= 1
        if e > 0:
            _, cur = fp_divmod(fp_mul(cur, cur, q), mod, q)
    return res


def fp_is_irred(f: List[int], q: int) -> bool:
    f = fp_trim(f, q)
    d = len(f) - 1
    if d < 1:
        return False
    if d == 1:
        return True
    cur = [0, 1]
    for k in range(1, d // 2 + 1):
        cur = fp_powmod(cur, q, f, q)
        h = list(cur)
        if len(h) < 2:
            h += [0] * (2 - len(h))
        h[1] = (h[1] - 1) % q
        if len(fp_gcd(h, f, q)) > 1:
            return False
    return True


def find_small_irred_and_dedekind_primes(coeffs: List[int], max_p: int = 500) -> Tuple[Optional[int], Optional[Tuple[int, List[int], List[int]]]]:
    """For small prime-degree F, find smallest prime q where F is irreducible and ell where F = g2 * gOdd."""
    d = len(coeffs) - 1
    q_irred = None
    dedekind = None
    for p in range(2, max_p):
        if not is_prime(p):
            continue
        fp = fp_trim([c % p for c in coeffs], p)
        if len(fp) - 1 != d:
            continue
        if q_irred is None and fp_is_irred(fp, p):
            q_irred = p
        if dedekind is None and d >= 3 and d % 2 == 1:
            # Check if F mod p splits as exact g2 * gOdd (deg 2 * deg d-2, both irreducible)
            t1 = fp_powmod([0, 1], p, fp, p)
            h1 = list(t1) + [0] * max(0, 2 - len(t1))
            h1[1] = (h1[1] - 1) % p
            lin_gcd = fp_gcd(h1, fp, p)
            if d == 3:
                if len(lin_gcd) - 1 == 1:
                    g2, rem = fp_divmod(fp, lin_gcd, p)
                    if not rem and len(g2) - 1 == 2 and fp_is_irred(g2, p) and fp_is_irred(lin_gcd, p):
                        dedekind = (p, g2, lin_gcd)
            elif len(lin_gcd) == 1:
                t2 = fp_powmod(t1, p, fp, p)
                h2 = list(t2) + [0] * max(0, 2 - len(t2))
                h2[1] = (h2[1] - 1) % p
                g2 = fp_gcd(h2, fp, p)
                if len(g2) - 1 == 2:
                    godd, rem = fp_divmod(fp, g2, p)
                    if not rem and len(godd) - 1 == d - 2 and fp_is_irred(g2, p) and fp_is_irred(godd, p):
                        dedekind = (p, g2, godd)
        if q_irred is not None and (dedekind is not None or d < 3 or d % 2 == 0):
            break
    return q_irred, dedekind


# ---------------------------------------------------------------------------
# Fast trinomial arithmetic (for arbitrary prime-degree t^p - t - 1 mod q)
# ---------------------------------------------------------------------------

def trinom_mul(a: List[int], b: List[int], p: int, q: int) -> List[int]:
    tmp = [0] * (2 * p)
    for i, ai in enumerate(a):
        if ai:
            for j, bj in enumerate(b):
                tmp[i + j] += ai * bj
    for i in range(2 * p - 2, p - 1, -1):
        v = tmp[i] % q
        tmp[i - p] += v
        tmp[i - p + 1] += v
    return [tmp[i] % q for i in range(p)]


def trinom_pow(base: List[int], e: int, p: int, q: int) -> List[int]:
    res = [0] * p
    res[0] = 1
    cur = list(base)
    while e > 0:
        if e & 1:
            res = trinom_mul(res, cur, p, q)
        e >>= 1
        if e > 0:
            cur = trinom_mul(cur, cur, p, q)
    return res


def trinom_comp_bk(a: List[int], b: List[int], p: int, q: int) -> List[int]:
    """Brent-Kung modular composition a(b) mod (t^p - t - 1, q)."""
    m = max(1, math.isqrt(p))
    g = (p + m - 1) // m
    baby = [[0] * p for _ in range(m + 1)]
    baby[0][0] = 1
    baby[1] = list(b)
    for i in range(2, m + 1):
        baby[i] = trinom_mul(baby[i - 1], b, p, q)
    acc = [0] * p
    for j in range(g - 1, -1, -1):
        block = [0] * p
        for i in range(m):
            idx = j * m + i
            if idx >= p:
                break
            ai = a[idx]
            if ai:
                bi = baby[i]
                for k in range(p):
                    block[k] = (block[k] + ai * bi[k]) % q
        if j < g - 1:
            acc = trinom_mul(acc, baby[m], p, q)
            for k in range(p):
                acc[k] = (acc[k] + block[k]) % q
        else:
            acc = block
    return acc


def vec_to_hex16(v: List[int]) -> str:
    top = len(v) - 1
    while top > 0 and v[top] == 0:
        top -= 1
    parts = [f"0x{v[top]:x}"] + [f"{v[i]:04x}" for i in range(top - 1, -1, -1)]
    return "".join(parts)


def trinom_has_root(p: int, q: int) -> bool:
    for a in range(q):
        if (pow(a, p, q) - a - 1) % q == 0:
            return True
    return False


# ---------------------------------------------------------------------------
# Lean 4 certificate emitters
# ---------------------------------------------------------------------------

def format_lean_matrix(L: List[List[int]]) -> str:
    rows = ["[" + ", ".join(str(v) for v in row) + "]" for row in L]
    return "[\n    " + ",\n    ".join(rows) + "\n  ]"


def emit_poly_lean(coeffs: List[int], name: str, with_galois: bool) -> str:
    d = len(coeffs) - 1
    a_lo, b_lo, d_lo, l_lo, a_hi, b_hi, d_hi, l_hi = find_annulus_certs(coeffs)
    print(f"[poly] Certified root annulus: {a_lo}/{b_lo} < |λ| < {a_hi}/{b_hi} (D_lo={d_lo}, D_hi={d_hi})")

    q_irred, dedekind = (None, None)
    if with_galois and is_prime(d):
        q_irred, dedekind = find_small_irred_and_dedekind_primes(coeffs)
        print(f"[poly] Prime degree d={d}: q_irred={q_irred}, dedekind_ell={dedekind[0] if dedekind else None}")

    poly_lit = "[" + ", ".join(str(c) for c in coeffs) + "]"
    lines = [
        "import Discovered.NonCyclotomicRingCertifier",
        "",
        "open NonCyclotomicRingCertifier",
        "open BeyondTorsionAndCommutativity",
        "open UniversalMatrixAndPhaseTransition",
        "open ExactPhaseBoundary",
        "open UniversalMagmaRealization",
        "",
        f"namespace Cert_{name}",
        "",
        f"def polyTarget : ZPoly := {poly_lit}",
        "",
        f"def certLowerL : List (List Int) :=\n  {format_lean_matrix(l_lo)}",
        "",
        f"def certUpperL : List (List Int) :=\n  {format_lean_matrix(l_hi)}",
        "",
        f"/-- Machine-verified Rump-SDD Schur-Cohn root annulus for `{name}`:",
        f"    every complex root λ ∈ R[i] satisfies `{a_lo}/{b_lo} < |λ| < {a_hi}/{b_hi}`. -/",
        f"theorem {name}_annulus_certified {{K : Type}} (R : OrderedSqRing K)",
        "    (hNeg1 : ¬ R.P (R.neg R.one))",
        "    (hAntisym : ∀ x : K, R.P x → R.P (R.neg x) → x = R.zero)",
        "    (lam : K × K) (hRoot : cEvalZPoly R polyTarget lam = R.cZero) :",
        f"    (¬ R.P (R.sub (rNat R ({a_lo} * {a_lo})) (R.mul (rNat R ({b_lo} * {b_lo})) (R.cNorm lam)))) ∧",
        f"    (¬ R.P (R.sub (R.mul (rNat R ({b_hi} * {b_hi})) (R.cNorm lam)) (rNat R ({a_hi} * {a_hi})))) :=",
        f"  schurCohn_root_annulus_of_rumpSDD polyTarget {d} {a_lo} {b_lo} {d_lo} {a_hi} {b_hi} {d_hi}",
        "    (matLookup certLowerL) (matLookup certUpperL)",
        "    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)",
        "    (by decide) (by decide) (by decide) (by decide)",
        "    R hNeg1 hAntisym lam hRoot",
        "",
        f"/-- info: 'Cert_{name}.{name}_annulus_certified' depends on axioms: [propext] -/",
        f"#guard_msgs in #print axioms {name}_annulus_certified",
    ]

    if q_irred is not None and d <= 7 and q_irred <= 11:
        b_d = ceil_sqrt_strict(d)
        b_q = ceil_sqrt_strict(q_irred)
        lines += [
            "",
            f"/-- Machine-verified 𝔽_{q_irred}[t] and monic ℤ[t] irreducibility + prime-degree divisor condition for `{name}`. -/",
            f"theorem {name}_irred_certified :",
            f"    fpIsIrred {q_irred} (pmOfPoly {q_irred} polyTarget) ∧",
            "    (∀ A B : ZPoly, zPolyIsMonic A → zPolyIsMonic B → polyMul A B = polyTarget → A = [1] ∨ B = [1]) ∧",
            f"    (∀ m : Nat, 1 < m → m < {d} → ¬ (m ∣ {d})) := by",
            f"  have hp : IsPrimeNat {d} := isPrimeNat_of_check (p := {d}) (bound := {b_d}) (by decide)",
            f"  have hq : IsPrimeNat {q_irred} := isPrimeNat_of_check (p := {q_irred}) (bound := {b_q}) (by decide)",
            f"  have hirr : fpIsIrred {q_irred} (pmOfPoly {q_irred} polyTarget) :=",
            "    fpIsIrred_of_check hq ⟨by decide, by decide, by decide⟩ (by decide) (by decide)",
            "  exact ⟨hirr, fun A B hA hB hM => int_monic_irred_of_fpIsIrred hirr A B hA hB hM,",
            "         no_intermediate_subfield_degree_of_prime hp⟩",
            "",
            f"/-- info: 'Cert_{name}.{name}_irred_certified' depends on axioms: [propext] -/",
            f"#guard_msgs in #print axioms {name}_irred_certified",
        ]
        if dedekind is not None and dedekind[0] <= 11:
            ell, g2, godd = dedekind
            b_ell = ceil_sqrt_strict(ell)
            g2_lit = "[" + ", ".join(str(c) for c in g2) + "]"
            godd_lit = "[" + ", ".join(str(c) for c in godd) + "]"
            lines += [
                "",
                f"/-- Dedekind S_{d} hypothesis & subgroup-closure certificate for `{name}` (q={q_irred}, ℓ={ell};",
                "    classical Dedekind's theorem externally yields Gal = S_p). -/",
                f"theorem {name}_dedekind_Sp_certified :",
                f"    DedekindSpCertificate {d} polyTarget {q_irred} {ell} {g2_lit} {godd_lit} := by",
                f"  have hp : IsPrimeNat {d} := isPrimeNat_of_check (p := {d}) (bound := {b_d}) (by decide)",
                f"  have hq : IsPrimeNat {q_irred} := isPrimeNat_of_check (p := {q_irred}) (bound := {b_q}) (by decide)",
                f"  have hell : IsPrimeNat {ell} := isPrimeNat_of_check (p := {ell}) (bound := {b_ell}) (by decide)",
                f"  have hirr_q : fpIsIrred {q_irred} (pmOfPoly {q_irred} polyTarget) :=",
                "    fpIsIrred_of_check hq ⟨by decide, by decide, by decide⟩ (by decide) (by decide)",
                f"  have hg2 : fpIsIrred {ell} {g2_lit} :=",
                "    fpIsIrred_of_check hell ⟨by decide, by decide, by decide⟩ (by decide) (by decide)",
                f"  have hgOdd : fpIsIrred {ell} {godd_lit} :=",
                "    fpIsIrred_of_check hell ⟨by decide, by decide, by decide⟩ (by decide) (by decide)",
                "  exact ⟨hp, by decide, hirr_q,",
                "         fun A B hA hB hM => int_monic_irred_of_fpIsIrred hirr_q A B hA hB hM,",
                "         no_intermediate_subfield_degree_of_prime hp,",
                "         by decide, hg2, by decide, hgOdd, by decide, by decide, by decide,",
                "         fun H σ τ hσ hτ hcy a b hab hsw => perm_pcycle_and_transposition_generate_Sp hp H σ τ hσ hτ hcy a b hab hsw,",
                f"         Sp_nonabelian (by decide), fun σ hN => Sp_point_stabilizer_self_normalizing (by decide) σ hN⟩",
                "",
                f"/-- info: 'Cert_{name}.{name}_dedekind_Sp_certified' depends on axioms: [propext] -/",
                f"#guard_msgs in #print axioms {name}_dedekind_Sp_certified",
            ]

    lines += ["", f"end Cert_{name}", ""]
    return "\n".join(lines)


def emit_trinomial_lean(p: int, q: int, name: str, sntrup_w: Optional[int]) -> str:
    if p < 3 or not is_prime(p):
        raise ValueError(f"p = {p} must be an odd prime >= 3.")
    if p >= 4096:
        raise ValueError(f"p = {p} must be < 2^12 = 4096 for the Lean 4 root-check fuel bound.")
    if q < 2 or not is_prime(q):
        raise ValueError(f"q = {q} must be prime.")
    if q >= (1 << 14):
        raise ValueError(f"q = {q} must be < 2^14 = 16384 for the 14-step Kronecker powering loop.")
    if 32 * q * q + 96 * p * q * q * q >= (1 << 60):
        raise ValueError(f"Carry bound 32*q^2 + 96*p*q^3 >= 2^60 exceeded for (p={p}, q={q}).")
    if trinom_has_root(p, q):
        raise ValueError(f"t^{p} - t - 1 has a root in F_{q} — it is REDUCIBLE mod {q}!")

    # Choose Kronecker split depth k_sp (p <= 8 * 2^k_sp) and Brent-Kung (kb, kg) with kb <= 5
    k_sp = 0
    while 8 * (1 << k_sp) < p:
        k_sp += 1
    depth = 1
    while (1 << depth) < p:
        depth += 1
    kb = min(5, max(1, depth // 2))
    kg = max(1, depth - kb)
    while (1 << (kb + kg)) < p:
        kg += 1

    # Compute split binary Frobenius chain
    print(f"[trinomial] Computing Frobenius chain for t^{p} - t - 1 mod {q} (k_sp={k_sp}, kb={kb}, kg={kg}, depth={depth})...")
    t_vec = [0] * p
    t_vec[1] = 1
    cur = trinom_pow(t_vec, q, p, q)
    cur_e = 1
    defs = [
        f"private def sp : List Nat := buildSplitPows {k_sp} KBase8 []",
        f"private def pSplits : List Nat := buildSplitPows {depth} PBase []",
        f"private def kSplits : List Nat := buildSplitPows {depth} KBase []",
        f"private def bp : Nat := fastPow KBase {p}",
        f"private def f1 : Nat := unpackTree pSplits kSplits {vec_to_hex16(cur)}",
    ]
    steps = []  # (kind, from_e, to_e)  kind: 0=comp, 1=powq
    msb = p.bit_length() - 1
    for bit in range(msb - 1, -1, -1):
        b = (p >> bit) & 1
        prev_e = cur_e
        nxt = trinom_comp_bk(cur, cur, p, q)
        cur_e = 2 * cur_e
        defs.append(f"private def f{cur_e} : Nat := unpackTree pSplits kSplits {vec_to_hex16(nxt)}")
        steps.append((0, prev_e, cur_e))
        if b:
            cur = trinom_pow(nxt, q, p, q)
            even_e = cur_e
            cur_e += 1
            if bit > 0:
                defs.append(f"private def f{cur_e} : Nat := unpackTree pSplits kSplits {vec_to_hex16(cur)}")
            steps.append((1, even_e, cur_e))
        else:
            cur = nxt

    if cur_e != p or cur != t_vec:
        raise RuntimeError(f"t^(q^{p}) != t mod (t^{p} - t - 1, {q}) — polynomial is REDUCIBLE mod {q}!")
    print(f"[trinomial] Verified t^({q}^{p}) == t (mod t^{p} - t - 1, {q}) — IRREDUCIBLE!")

    # Compute tight trinomial root annulus aLo/10000 < |lambda| < aHi/10000
    # Lower bound: (a/b)^p + a/b < 1 (smallest positive real root of r^p + r = 1)
    # Upper bound: (a/b)^p > a/b + 1 (unique positive real root of r^p = r + 1)
    lo, hi = 0.0, 1.0
    for _ in range(80):
        mid = 0.5 * (lo + hi)
        if mid ** p + mid < 1.0:
            lo = mid
        else:
            hi = mid
    a_lo = max(1, int(math.floor(lo * 10000)) - 1)
    while (a_lo / 10000.0) ** p + (a_lo / 10000.0) >= 1.0:
        a_lo -= 1
    lo2, hi2 = 1.0, 2.0
    for _ in range(80):
        mid = 0.5 * (lo2 + hi2)
        if mid ** p > mid + 1.0:
            hi2 = mid
        else:
            lo2 = mid
    a_hi = int(math.ceil(hi2 * 10000)) + 1
    while (a_hi / 10000.0) ** p <= (a_hi / 10000.0) + 1.0:
        a_hi += 1
    ann_fuel = p.bit_length() + 1

    step_thms = [
        f"private theorem step_1 : kronPowLoop8 bp {q} sp 14 {q} KBase 1 = f1 := by rfl"
    ]
    chain_lines = [
        f"  have hv : ValidKronParams {p} {q} {k_sp} := ⟨by decide, by decide, by decide, by decide⟩",
        f"  have hsp : IsSplitChain KBase8 {k_sp} sp := buildSplitPows_chain KBase8 {k_sp}",
        f"  have hbp : bp = KBase ^ {p} := @fastPow_eq KBase {p} (by decide)",
        f"  have hq14 : {q} < 2 ^ 14 := by decide",
        f"  have hkb5 : {kb} ≤ 5 := by decide",
        f"  have hdeg : {p} ≤ 2 ^ ({kb} + {kg}) := by decide",
        "  have hf1 := frobValid_base_fast hbp hv hsp hq14 step_1",
    ]
    for kind, from_e, to_e in steps:
        rhs = "KBase" if to_e == p else f"f{to_e}"
        if kind == 0:
            step_thms.append(
                f"private theorem step_{to_e} : kronComp8 bp {q} sp {kb} {kg} f{from_e} f{from_e} = {rhs} := by rfl"
            )
            chain_lines.append(
                f"  have hf{to_e} := frobValid_comp_fast hbp hq hv hsp hkb5 hdeg hf{from_e} hf{from_e} step_{to_e}"
            )
        else:
            step_thms.append(
                f"private theorem step_{to_e} : kronPowLoop8 bp {q} sp 14 {q} f{from_e} 1 = {rhs} := by rfl"
            )
            chain_lines.append(
                f"  have hf{to_e} := frobValid_pow_q_fast hbp hq hv hsp hq14 hf{from_e} step_{to_e}"
            )
    step_thms.append(f"private theorem no_root : checkNoRootTrinom {p} {q} = true := by rfl")
    chain_lines.append(f"  exact hf{p}")

    b_p = ceil_sqrt_strict(p)
    b_q = ceil_sqrt_strict(q)

    imports = [
        "import Discovered.NonCyclotomicRingCertifier",
        "import Discovered.PrimeDegreeIrreducibility",
    ]
    if sntrup_w is not None:
        imports.append("import Discovered.SntrupCorrectness")

    lines = imports + [
        "",
        "open NonCyclotomicRingCertifier",
        "open PrimeDegreeIrreducibility",
        "open BeyondTorsionAndCommutativity",
        "open UniversalMatrixAndPhaseTransition",
        "open ExactPhaseBoundary",
        "open UniversalMagmaRealization",
    ]
    if sntrup_w is not None:
        lines.append("open SntrupCorrectness")
    lines += [
        "",
        f"namespace Cert_{name}",
        "",
    ] + defs + [""] + step_thms + [
        "",
        f"private theorem frob_chain (hq : IsPrimeNat {q}) : FrobValid {p} {q} {p} KBase := by",
    ] + chain_lines + [
        "",
        f"/-- Machine-verified 𝔽_{q}[t] and monic ℤ[t] irreducibility + zero subfields for `t^{p} - t - 1`. -/",
        f"theorem {name}_irred_certified :",
        f"    fpIsIrred {q} (pmOfPoly {q} (monicZPoly (ntruPrimeVecZ {p} (by decide)))) ∧",
        "    (∀ A B : BeyondTorsionAndCommutativity.ZPoly, zPolyIsMonic A → zPolyIsMonic B →",
        f"      polyMul A B = monicZPoly (ntruPrimeVecZ {p} (by decide)) → A = [1] ∨ B = [1]) ∧",
        f"    (∀ m : Nat, 1 < m → m < {p} → ¬ (m ∣ {p})) := by",
        f"  have hp : IsPrimeNat {p} := isPrimeNat_of_tree_check (bound := {b_p}) (by decide) (by decide) (by decide) (by rfl)",
        f"  have hq : IsPrimeNat {q} := isPrimeNat_of_tree_check (bound := {b_q}) (by decide) (by decide) (by decide) (by rfl)",
        "  exact trinom_irred_of_frob_cert (by decide) (by decide) hp hq no_root (frob_chain hq)",
        "",
        f"/-- Machine-verified root annulus `{a_lo}/10000 < |λ| < {a_hi}/10000`, 2x expansion, and k* = 2 contraction. -/",
        f"theorem {name}_geometry_certified {{K : Type}} (R : OrderedSqRing K) (hNeg1 : ¬ R.P (R.neg R.one))",
        f"    (lam : K × K) (hRoot : cEvalZPoly R (monicZPoly (ntruPrimeVecZ {p} (by decide))) lam = R.cZero) :",
        f"    (¬ R.P (R.sub (rNat R ({a_lo} * {a_lo})) (R.mul (rNat R (10000 * 10000)) (R.cNorm lam)))) ∧",
        f"    (¬ R.P (R.sub (R.mul (rNat R (10000 * 10000)) (R.cNorm lam)) (rNat R ({a_hi} * {a_hi})))) ∧",
        f"    (∀ u v : Nat → Int, l1Norm {p} (trinomialMul {p} u v) ≤ 2 * (l1Norm {p} u * l1Norm {p} v)) ∧",
        f"    (matInvNorm1 (by decide) (ntruPrimeVecZ {p} (by decide)) 2 ≤ 3) := by",
        f"  have hpow := ntruPrime_root_iff_pow_eq {p} (by decide) R lam hRoot",
        f"  have hann := trinomial_root_annulus_binPow {p} {ann_fuel} {a_lo} 10000 {a_hi} 10000",
        "    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)",
        "    R hNeg1 lam hpow",
        f"  exact ⟨hann.1, hann.2, fun u v => trinomial_ring_mul_l1_bound {p} (by decide) u v,",
        f"         ntruPrime_exact_contraction_k2 {p} (by decide)⟩",
        "",
        f"/-- info: 'Cert_{name}.{name}_irred_certified' depends on axioms: [propext] -/",
        f"#guard_msgs in #print axioms {name}_irred_certified",
        "",
        f"/-- info: 'Cert_{name}.{name}_geometry_certified' depends on axioms: [propext] -/",
        f"#guard_msgs in #print axioms {name}_geometry_certified",
    ]

    if sntrup_w is not None:
        if q < 16 * sntrup_w + 1:
            raise ValueError(f"Zero decryption failure requires q >= 16*w + 1 ({q} < {16 * sntrup_w + 1}).")
        if sntrup_w < 1 or sntrup_w > p:
            raise ValueError(f"Weight w = {sntrup_w} must satisfy 1 <= w <= p = {p}.")
        lines += [
            "",
            f"/-- Deterministic zero-decryption-failure certificate for Streamlined NTRU Prime core PKE ({p}, {q}, {sntrup_w}). -/",
            f"theorem {name}_zero_decryption_failure :",
            f"    (∀ f g : Nat → Int, IsShort {p} {sntrup_w} f → IsSmall {p} g →",
            f"      ∃ h : Nat → Int, (∀ k, k < {p} → (h k).natAbs ≤ {q // 2}) ∧ IsPubKey {p} {q} f g h) ∧",
            f"    (∀ f g v h r : Nat → Int, IsShort {p} {sntrup_w} f → IsSmall {p} g →",
            f"      IsUnitMod3 {p} g v → IsPubKey {p} {q} f g h → IsShort {p} {sntrup_w} r →",
            f"      ∀ k : Nat, k < {p} → sntrupDecrypt {p} {q} {sntrup_w} f v (sntrupEncrypt {p} {q} h r) k = r k) ∧",
            f"    (∀ f g v h r : Nat → Int, IsShort {p} {sntrup_w} f → IsSmall {p} g →",
            f"      IsUnitMod3 {p} g v → IsPubKey {p} {q} f g h → IsShort {p} {sntrup_w} r →",
            f"      ∀ k : Nat, k < {p} → sntrupDecrypt {p} {q} {sntrup_w} f v (sntrupEncryptModQ {p} {q} h r) k = r k) := by",
            f"  have hq : IsPrimeNat {q} := isPrimeNat_of_tree_check (bound := {b_q}) (by decide) (by decide) (by decide) (by rfl)",
            f"  exact sntrup_zero_decryption_failure (p := {p}) (q := {q}) (w := {sntrup_w})",
            f"    (by decide) hq (by decide) (by decide) (by decide) {name}_irred_certified.1",
            "",
            f"/-- info: 'Cert_{name}.{name}_zero_decryption_failure' depends on axioms: [propext] -/",
            f"#guard_msgs in #print axioms {name}_zero_decryption_failure",
        ]

    lines += ["", f"end Cert_{name}", ""]
    return "\n".join(lines)


def main() -> int:
    parser = argparse.ArgumentParser(
        description="Generate and Lean-4-kernel-verify zero-Mathlib post-quantum ring certificates."
    )
    group = parser.add_mutually_exclusive_group(required=True)
    group.add_argument(
        "--poly",
        type=str,
        help="Comma-separated integer coefficients c0,c1,...,1 of a monic polynomial F(t) = sum c_j t^j.",
    )
    group.add_argument(
        "--trinomial",
        nargs=2,
        type=int,
        metavar=("P", "Q"),
        help="Prime degree P and prime modulus Q for NTRU-Prime trinomial t^P - t - 1 mod Q.",
    )
    parser.add_argument("--name", type=str, default=None, help="Identifier prefix for Lean declarations.")
    parser.add_argument("--out", type=str, required=True, help="Output .lean certificate file path.")
    parser.add_argument(
        "--with-galois",
        action="store_true",
        help="(--poly mode) Also search for irreducibility and Dedekind S_p witnesses.",
    )
    parser.add_argument(
        "--sntrup-w",
        type=int,
        default=None,
        help="(--trinomial mode) Attach Streamlined NTRU Prime zero-decryption-failure proof for weight W.",
    )
    parser.add_argument(
        "--verify",
        action="store_true",
        help="Immediately run `lake env lean -DwarningAsError=true` to kernel-verify the emitted certificate.",
    )
    raw_argv = sys.argv[1:]
    norm_argv: List[str] = []
    i = 0
    while i < len(raw_argv):
        if raw_argv[i] == "--poly" and i + 1 < len(raw_argv) and len(raw_argv[i + 1]) >= 2 and raw_argv[i + 1][0] == "-" and raw_argv[i + 1][1].isdigit():
            norm_argv.append(f"--poly={raw_argv[i + 1]}")
            i += 2
        else:
            norm_argv.append(raw_argv[i])
            i += 1
    args = parser.parse_args(norm_argv)

    if args.poly is not None:
        coeffs = [int(x.strip()) for x in args.poly.split(",") if x.strip()]
        if len(coeffs) < 3 or coeffs[-1] != 1:
            parser.error("Polynomial must be monic of degree >= 2 (trailing coefficient 1).")
        if coeffs[0] == 0:
            parser.error("Constant term c0 must be nonzero.")
        name = args.name or f"poly_deg{len(coeffs) - 1}"
        lean_src = emit_poly_lean(coeffs, name, with_galois=args.with_galois)
    else:
        p, q = args.trinomial
        name = args.name or f"trinom_{p}_{q}"
        lean_src = emit_trinomial_lean(p, q, name, sntrup_w=args.sntrup_w)

    out_dir = os.path.dirname(os.path.abspath(args.out))
    if out_dir:
        os.makedirs(out_dir, exist_ok=True)
    with open(args.out, "w") as f:
        f.write(lean_src)
    print(f"[certify_ring] Wrote {len(lean_src)} bytes to {args.out}")

    if args.verify:
        repo_root = os.path.abspath(os.path.join(os.path.dirname(__file__), "..", ".."))
        cmd = ["lake", "env", "lean", "-DwarningAsError=true", os.path.abspath(args.out)]
        print(f"[certify_ring] Kernel-verifying: {' '.join(cmd)}")
        res = subprocess.run(cmd, cwd=repo_root)
        if res.returncode != 0:
            print("[certify_ring] VERIFICATION FAILED!", file=sys.stderr)
            return res.returncode
        print("[certify_ring] KERNEL VERIFICATION PASSED (0 warnings, [propext]-only)!")
    return 0


if __name__ == "__main__":
    sys.exit(main())

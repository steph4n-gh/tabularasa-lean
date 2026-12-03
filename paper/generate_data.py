#!/usr/bin/env python3
"""Generate exact numerical datasets and the 62-cubic LaTeX appendix table
for 'The Exact Complex Radius-1/2 Phase Boundary for Difference-Scaled Magmas'.
All numbers are computed from exact integer arithmetic + high-precision roots."""

import os
import math
import numpy as np
import sympy as sp

os.makedirs("paper/data", exist_ok=True)


def exact_roots(coeffs):
    """High-precision complex roots using SymPy (handles repeated roots like (t±1)^3 cleanly)."""
    x = sp.Symbol("x")
    poly = sum(c * x ** (len(coeffs) - 1 - i) for i, c in enumerate(coeffs))
    roots = []
    for fac, mult in sp.factor_list(poly)[1]:
        # Each irreducible factor is square-free, so nroots has full 30-digit accuracy!
        froots = [complex(r.evalf(30)) for r in sp.Poly(fac, x).nroots(n=30, maxsteps=200)]
        for r in froots:
            roots.extend([r] * mult)
    return roots


def cubic_step(c0, c1, c2, v):
    x, y, z = v
    return (y - c0 * c1 * x, z - c0 * c2 * x, -c0 * x)


def cubic_norm_seq(c0, c1, c2, max_k):
    vs = [(1, 0, 0), (0, 1, 0), (0, 0, 1)]
    seq = [1]
    for _ in range(1, max_k + 1):
        vs = [cubic_step(c0, c1, c2, v) for v in vs]
        seq.append(max(abs(v[0]) + abs(v[1]) + abs(v[2]) for v in vs))
    return seq


def quad_step(c0, b, v):
    x, y = v
    return (y - c0 * b * x, -c0 * x)


def quad_first_k(c0, b):
    vs = [(1, 0), (0, 1)]
    for k in range(1, 30):
        vs = [quad_step(c0, b, v) for v in vs]
        nrm = max(abs(v[0]) + abs(v[1]) for v in vs)
        if nrm < (1 << k):
            return k, nrm
    raise RuntimeError("No contraction")


def biquad_step(a, v):
    x0, x1, x2, x3 = v
    return (x1, x2 - a * x0, x3, -x0)


def biquad_norm_seq(a, max_k):
    vs = [(1, 0, 0, 0), (0, 1, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1)]
    seq = [1]
    for _ in range(1, max_k + 1):
        vs = [biquad_step(a, v) for v in vs]
        seq.append(max(sum(abs(c) for c in v) for v in vs))
    return seq


def is_cubic_irreducible(c0, c1, c2):
    # A monic integer cubic is reducible iff it has an integer root dividing c0 in {-1, 1}, i.e. ±1!
    f1 = 1 + c2 + c1 + c0
    fm1 = -1 + c2 - c1 + c0
    return (f1 != 0) and (fm1 != 0)


# 1. Exact 62 cubics matching ExactPhaseBoundary.lean
cubics = []
for c0 in [-1, 1]:
    for c2 in range(-4, 5):
        for c1 in range(-4, 5):
            p, q, r = c0 * c1, c0 * c2, c0
            if (8 + 4 * p + 2 * q + r > 0 and
                8 - 4 * p + 2 * q - r > 0 and
                abs(c1 - 4 * q) <= 15):
                seq = cubic_norm_seq(c0, c1, c2, 20)
                k_star, n_star = next((k, seq[k]) for k in range(1, 21) if seq[k] < (1 << k))
                roots = exact_roots([1, c2, c1, c0])
                min_r = min(abs(rt) for rt in roots)
                max_r = max(abs(rt) for rt in roots)
                irr = is_cubic_irreducible(c0, c1, c2)
                cubics.append((c0, c1, c2, k_star, n_star, min_r, max_r, irr, roots))

assert len(cubics) == 62, f"Expected 62 cubics, got {len(cubics)}"
print(f"Verified 62 cubics: {sum(1 for c in cubics if c[7])} irreducible, {sum(1 for c in cubics if not c[7])} reducible.")

# Verify exact 31 sign-conjugate pairs: (c0, c1, c2) <-> (-c0, c1, -c2)
by_triple = {(c[0], c[1], c[2]): c for c in cubics}
pairs = []
for c in cubics:
    c0, c1, c2 = c[0], c[1], c[2]
    if c0 == -1:
        partner = by_triple[(1, c1, -c2)]
        assert partner[3] == c[3] and partner[4] == c[4], "Sign symmetry mismatch!"
        assert abs(partner[5] - c[5]) < 1e-12 and partner[7] == c[7]
        pairs.append(c)
assert len(pairs) == 31
# Sort pairs by (min_r ascending, k_star descending, c2, c1)
pairs.sort(key=lambda c: (c[5], -c[3], c[2], c[1]))

# 2. Write complex root datasets
def write_roots_dat(filename, roots_list):
    with open(filename, "w") as f:
        f.write("re im\n")
        for rt in roots_list:
            f.write(f"{rt.real:.8f} {rt.imag:.8f}\n")


write_roots_dat("paper/data/quartic_good.dat", exact_roots([1, 0, 4, 0, 1]))
write_roots_dat("paper/data/quartic_bad.dat", exact_roots([1, 0, 5, 0, 1]))
write_roots_dat("paper/data/golden.dat", exact_roots([1, -1, -1]))

all_cubic_roots = [rt for c in cubics for rt in c[8]]
write_roots_dat("paper/data/cubics_all_roots.dat", all_cubic_roots)

boundary_keys = [(-1, -3, -3), (1, -3, 3), (-1, 1, -4), (1, 1, 4)]
boundary_roots = [rt for k in boundary_keys for rt in by_triple[k][8]]
write_roots_dat("paper/data/cubics_boundary_roots.dat", boundary_roots)

named_keys = [(-1, -1, -1), (-1, -1, 0), (-1, 0, -1)]
named_roots = [rt for k in named_keys for rt in by_triple[k][8]]
write_roots_dat("paper/data/cubics_named_roots.dat", named_roots)

# 3. Write contraction scaling datasets: margin = min|lambda| - 0.5 vs k*
quads = [(1, -2), (1, -1), (1, 0), (1, 1), (1, 2), (-1, -1), (-1, 0), (-1, 1)]
with open("paper/data/scaling_quad.dat", "w") as f:
    f.write("margin k\n")
    for c0, b in quads:
        k_star, _ = quad_first_k(c0, b)
        min_r = min(abs(rt) for rt in exact_roots([1, b, c0]))
        f.write(f"{min_r - 0.5:.8f} {k_star}\n")

with open("paper/data/scaling_biquad.dat", "w") as f:
    f.write("margin k\n")
    for a in range(-4, 5):
        seq = biquad_norm_seq(a, 15)
        k_star = next(k for k in range(1, 16) if seq[k] < (1 << k))
        min_r = min(abs(rt) for rt in exact_roots([1, 0, a, 0, 1]))
        f.write(f"{min_r - 0.5:.8f} {k_star}\n")

with open("paper/data/scaling_cubic.dat", "w") as f:
    f.write("margin k\n")
    for c in cubics:
        f.write(f"{c[5] - 0.5:.8f} {c[3]}\n")

# 4. Write normalized decay curves N_F(k) / 2^k for k = 0..18
q4_seq = biquad_norm_seq(4, 18)
q5_seq = biquad_norm_seq(5, 18)
c16_seq = cubic_norm_seq(-1, -3, -3, 18)
trib_seq = cubic_norm_seq(-1, -1, -1, 18)

for fname, seq in [
    ("paper/data/decay_q4.dat", q4_seq),
    ("paper/data/decay_q5.dat", q5_seq),
    ("paper/data/decay_c16.dat", c16_seq),
    ("paper/data/decay_trib.dat", trib_seq),
]:
    with open(fname, "w") as f:
        f.write("k ratio\n")
        for k, val in enumerate(seq):
            f.write(f"{k} {val / (1 << k):.6f}\n")

# 5. Write complete 31-pair (62-cubic) LaTeX appendix table
named_tags = {
    (-1, -1, -1): "Tribonacci",
    (-1, -1, 0): "Plastic",
    (-1, 0, -1): "Supergolden",
    (-1, -3, -3): "Sharpest $\\min|\\lambda|$",
    (-1, 1, -4): "Tied max~$k^*=16$",
    (-1, 3, -3): "$(t \\mp 1)^3$ (Jordan)",
    (-1, 0, 0): "Cyclotomic",
}


def fmt_poly_pair(c1, c2):
    # F_-(t) = t^3 + c2 t^2 + c1 t - 1; partner F_+(t) = -F_-(-t) = t^3 - c2 t^2 + c1 t + 1
    terms = ["t^3"]
    if c2 != 0:
        sgn = "\\pm" if c2 > 0 else "\\mp"
        coef = "" if abs(c2) == 1 else str(abs(c2))
        terms.append(f"{sgn} {coef}t^2")
    if c1 != 0:
        sgn = "+" if c1 > 0 else "-"
        coef = "" if abs(c1) == 1 else str(abs(c1))
        terms.append(f"{sgn} {coef}t")
    terms.append("\\mp 1")
    return "$" + " ".join(terms) + "$"


with open("paper/table_62_cubics.tex", "w") as f:
    f.write("% Auto-generated from exact integer arithmetic (31 sign-conjugate pairs = 62 cubics)\n")
    f.write("\\begin{table}[ht!]\n")
    f.write("\\centering\n")
    f.write("\\caption{Complete census of all $62$ realizable monic integer cubic units $F(t) = t^3 + c_2 t^2 + c_1 t + c_0$, grouped into $31$ sign-conjugate pairs $F_-(t)$ (upper signs, $c_0 = -1$) and $F_+(t) = -F_-(-t)$ (lower signs, $c_0 = +1$), ordered by increasing $\\min|\\lambda|$. Both members of each pair share identical root moduli, irreducibility over $\\mathbb{Q}$, first contraction exponent $k^*$, and integer norm $\\mathcal{N}_F(k^*) < 2^{k^*}$.}\n")
    f.write("\\label{tab:all62cubics}\n")
    f.write("\\scriptsize\n")
    f.write("\\setlength{\\tabcolsep}{4.5pt}\n")
    f.write("\\begin{tabular}{@{}r l c r r c l@{}}\n")
    f.write("\\toprule\n")
    f.write("\\# & Pair $F_\\mp(t)$ & $\\min|\\lambda|$ & $\\max|\\lambda|$ & $k^*$ & $\\mathcal{N}_F(k^*) / 2^{k^*}$ & Irred. / Note \\\\\n")
    f.write("\\midrule\n")
    for idx, c in enumerate(pairs, 1):
        c0, c1, c2, k_star, n_star, min_r, max_r, irr, _ = c
        poly_s = fmt_poly_pair(c1, c2)
        irr_s = "Irred." if irr else "Red."
        tag = named_tags.get((c0, c1, c2), "")
        note = f"{irr_s} ({tag})" if tag else irr_s
        f.write(f"{idx} & {poly_s} & ${min_r:.6f}$ & ${max_r:.4f}$ & ${k_star}$ & ${n_star} / {1 << k_star}$ & {note} \\\\\n")
    f.write("\\bottomrule\n")
    f.write("\\end{tabular}\n")
    f.write("\\end{table}\n")

print("Generated all data files and paper/table_62_cubics.tex successfully!")
print(f"Summary stats: q4 at k=10: {q4_seq[10]}/1024; c16 at k=16: {c16_seq[16]}/65536; max|lambda| across all 62 cubics: {max(c[6] for c in cubics):.6f}")

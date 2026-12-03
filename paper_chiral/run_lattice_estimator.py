#!/usr/bin/env python3
"""Official Martin Albrecht `lattice-estimator` evaluation for Chiral, Chiral-ZF, and ML-KEM.

Runs both:
  1. `LWE.estimate.rough` (Core-SVP GSA / ADPS16 classical 0.292*beta, including MATZOV dual_hybrid)
  2. Full `LWE.estimate` (default concrete BDGL16 gate-count & CN11 shape model across
     usvp, bdd, bdd_hybrid, bdd_mitm_hybrid, dual, dual_hybrid, dual_mitm_hybrid).

Usage:
  PYTHONPATH=/path/to/lattice-estimator sage -python paper_chiral/run_lattice_estimator.py
  (or via a Python environment with `passagemath-standard` installed).
"""
import math
import sys
from estimator import LWE, ND, RC, schemes
from estimator.lwe_parameters import LWEParameters


def fmt_log2(val):
    try:
        f = float(val)
        if not math.isfinite(f) or f <= 0:
            return "inf"
        return f"{math.log2(f):.1f}"
    except Exception:
        return str(val)


def main():
    suites = [
        ("ML-KEM-512",     schemes.Kyber512),
        ("ML-KEM-768",     schemes.Kyber768),
        ("ML-KEM-1024",    schemes.Kyber1024),
        ("Chiral-753",     LWEParameters(n=753,  q=5419, Xs=ND.CenteredBinomial(2), Xe=ND.CenteredBinomial(2), m=753,  tag="Chiral-753")),
        ("Chiral-1004",    LWEParameters(n=1004, q=6337, Xs=ND.CenteredBinomial(2), Xe=ND.CenteredBinomial(2), m=1004, tag="Chiral-1004")),
        ("Chiral-1255",    LWEParameters(n=1255, q=6337, Xs=ND.CenteredBinomial(2), Xe=ND.CenteredBinomial(2), m=1255, tag="Chiral-1255")),
        ("Chiral-ZF-753",  LWEParameters(n=753,  q=6337, Xs=ND.SparseTernary(131, 130, 753),  Xe=ND.Ternary, m=753,  tag="Chiral-ZF-753")),
        ("Chiral-ZF-1004", LWEParameters(n=1004, q=6337, Xs=ND.SparseTernary(130, 130, 1004), Xe=ND.Ternary, m=1004, tag="Chiral-ZF-1004")),
        ("Chiral-ZF-1255", LWEParameters(n=1255, q=6337, Xs=ND.SparseTernary(130, 130, 1255), Xe=ND.Ternary, m=1255, tag="Chiral-ZF-1255")),
    ]

    print("=== 1. OFFICIAL lattice-estimator `LWE.estimate.rough` (Core-SVP GSA / ADPS16) ===")
    rough_summary = {}
    for name, params in suites:
        print(f"\n--- {name} ---")
        sys.stdout.flush()
        res = LWE.estimate.rough(params, jobs=4, quiet=False)
        rough_summary[name] = res

    print("\n=== 2. OFFICIAL lattice-estimator FULL `LWE.estimate` (Default MATZOV/BDGL16 Concrete Gates) ===")
    full_summary = {}
    for name, params in suites:
        print(f"\n--- {name} ---")
        sys.stdout.flush()
        res = LWE.estimate(params, deny_list=("bkw", "arora-gb"), jobs=4, quiet=False)
        full_summary[name] = res

    print("\n=== 3. SUMMARY TABLE ===")
    print(f"{'Scheme':15s} | {'Rough uSVP':16s} | {'Rough MATZOV':16s} | {'Full Best Attack (default MATZOV/BDGL16)':42s}")
    print("-" * 98)
    for name, _ in suites:
        r = rough_summary[name]
        u = r.get("usvp", None)
        dh = r.get("dual_hybrid", None)
        u_str = f"{fmt_log2(u['rop'])}b (b={u.get('beta', '?')})" if u is not None else "-"
        dh_str = f"{fmt_log2(dh['rop'])}b (b={dh.get('beta', '?')})" if dh is not None else "-"

        f = full_summary[name]
        best_atk, best_rop, best_beta = None, float("inf"), "?"
        for atk, cost in f.items():
            try:
                rop = float(cost.get("rop", float("inf")))
            except Exception:
                continue
            if rop < best_rop:
                best_rop = rop
                best_atk = atk
                best_beta = cost.get("beta", "?")
        f_str = f"{fmt_log2(best_rop)}b ({best_atk}, b={best_beta})" if best_atk is not None else "-"
        print(f"{name:15s} | {u_str:16s} | {dh_str:16s} | {f_str:42s}")


if __name__ == "__main__":
    main()

# TabulaRasa — Zero-Mathlib Formal Verification for Difference-Scaled Magmas & Post-Quantum Rings

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24766474.svg)](https://doi.org/10.5281/zenodo.24766474)

- **Author:** Stephan Arrington (Independent Researcher · [ORCID 0009-0008-5000-5084](https://orcid.org/0009-0008-5000-5084))
- **Repository:** [https://github.com/steph4n-gh/tabularasa-lean](https://github.com/steph4n-gh/tabularasa-lean)
- **Lean Toolchain:** `leanprover/lean4:v4.36.0` (`lakefile.toml` enforces `warningAsError = true`)

This repository contains three companion research papers, their complete standalone zero-Mathlib Lean 4 formalizations, a standalone Python 3 certificate-generating CLI tool for post-quantum polynomial rings, a zero-dependency constant-time C99 implementation of the Chiral KEM suite, and reproducible arXiv / IACR ePrint / Zenodo source bundles.

Every public theorem across all three papers uses **zero Mathlib**, **zero `sorry`**, **zero `native_decide`**, **zero `omega`**, **zero `Classical.choice`**, **zero `Quot.sound`**, **zero `funext`**, and **zero `set_option` overrides**, and carries a compile-time `#guard_msgs in #print axioms` guard showing strictly `[propext]` or zero axioms.

> [!NOTE]
> **AI-Assisted Formalization Disclosure:** Large-language-model coding and proof-search assistants were used during this project to assist with Lean 4 proof engineering, witness synthesis, verification scripting, and manuscript drafting. No mathematical or cryptographic claim rests on AI output: every theorem is independently verified from first principles by the Lean 4 kernel (`lake build --wfail`, `#guard_msgs in #print axioms`, and `leanchecker`).

---

## Publications & Release Bundles

### Paper 1 — The Exact Complex Radius-1/2 Phase Boundary for Difference-Scaled Magmas

- **Zenodo Preprint (DOI):** [10.5281/zenodo.24766474](https://doi.org/10.5281/zenodo.24766474) (all versions: [10.5281/zenodo.24766473](https://doi.org/10.5281/zenodo.24766473))
- **Manuscript:** [`paper/main.pdf`](paper/main.pdf) ([`paper/main.tex`](paper/main.tex))
- **Formalization:** [`Discovered/ExactPhaseBoundary.lean`](Discovered/ExactPhaseBoundary.lean) (5,838 lines; 26/26 guarded public theorems: 5 zero-axiom, 21 `[propext]`-only)
- **Source Bundle:** [`release/arxiv_exact_phase_boundary.tar.gz`](release/arxiv_exact_phase_boundary.tar.gz) (unpacked in [`release/arxiv_exact_phase_boundary/`](release/arxiv_exact_phase_boundary/))
- **Summary:** Proves the Master Five-Way Equivalence over pure $\mathbb{Z}$ with a constructive division-free greedy dyadic compiler, a zero-real-analysis ordered-square-ring complex spectral bridge, Northcott annulus bounds, and complete infinite classifications for monic quadratics (8), biquadratics $t^4 + at^2 + 1$ (9), and monic cubics in $\mathbb{Z}^3$ (62).

### Paper 2 — Zero-Mathlib Formal Certification of Non-Cyclotomic Post-Quantum Rings and Streamlined NTRU Prime

- **IACR ePrint:** Submitted (pending report ID assignment)
- **Manuscript:** [`paper_crypto/main.pdf`](paper_crypto/main.pdf) ([`paper_crypto/main.tex`](paper_crypto/main.tex))
- **Formalization (16,060 lines; 172/172 guarded public theorems: 5 zero-axiom, 167 `[propext]`-only):**
  - [`Discovered/NonCyclotomicRingCertifier.lean`](Discovered/NonCyclotomicRingCertifier.lean) — 5,957 lines, 46/46 guarded (1 zero-axiom, 45 `[propext]`): universal degree $d$ Rump–SDD Schur–Cohn Bezoutian root-annulus certifier, exact trinomial expansion $`\lVert u \cdot v \rVert_1 \le 2 \lVert u \rVert_1 \lVert v \rVert_1`$ & $`\lVert u \cdot v \rVert_\infty \le 2 \lVert u \rVert_1 \lVert v \rVert_\infty`$, and exact $k^* = 2$ contraction $`\mathcal{N}_F(2) \le 3`$.
  - [`Discovered/PrimeDegreeIrreducibility.lean`](Discovered/PrimeDegreeIrreducibility.lean) — 5,636 lines, 85/85 guarded (2 zero-axiom, 83 `[propext]`): elementary prime-degree Rabin irreducibility + verified Kronecker-packed Frobenius engine ($B = 2^{60}$, balanced 8-way modular reduction, Brent–Kung composition), certifying `NTRU-11` and four NIST Round 3 rings at their actual moduli.
  - [`Discovered/SntrupCorrectness.lean`](Discovered/SntrupCorrectness.lean) — 2,114 lines, 26/26 guarded (2 zero-axiom, 24 `[propext]`): full quotient-ring laws for $\mathbb{Z}[t]/(t^p - t - 1)$, constructive KeyGen Bézout invertibility of $3f \in R/q$, Round 3 §2.3.4 core deterministic PKE with exact weight $w$ fallback (`sntrupFallbackShort`), non-vacuity witnesses, and deterministic zero decryption failures whenever $16w + 1 \le q$.
  - [`Discovered/NistSpGaloisRigidity.lean`](Discovered/NistSpGaloisRigidity.lean) — 2,353 lines, 15/15 guarded (0 zero-axiom, 15 `[propext]`): multi-odd-cycle $S_p$ subgroup closure, Euclid's lemma & genuine square-freeness in $\mathbb{F}_\ell[t]$, monic degree $p$ `DedekindOddSplitCertificate`, and square-free prime-tail Dedekind factorizations for all four covered NIST rings.
- **Standalone CLI Ring Certifier:** [`tools/ring-certifier/certify_ring.py`](tools/ring-certifier/certify_ring.py) ([CLI guide](tools/ring-certifier/README.md))
- **IACR ePrint Source Bundle:** [`release/eprint_ntru_prime_certifier.tar.gz`](release/eprint_ntru_prime_certifier.tar.gz) (unpacked in [`release/eprint_ntru_prime_certifier/`](release/eprint_ntru_prime_certifier/))

### Paper 3 — Chiral: Post-Cyclotomic Module-LWE via Balanced Trinomial Canonical-Embedding Conditioning, Formal $S_{251}$ Rigidity, and Verified Single-NTT Arithmetic

- **IACR ePrint / Zenodo:** Preparing submission
- **Manuscript:** [`paper_chiral/main.pdf`](paper_chiral/main.pdf) ([`paper_chiral/main.tex`](paper_chiral/main.tex))
- **Formalization:** [`Discovered/BalancedTrinomialPhaseTransition.lean`](Discovered/BalancedTrinomialPhaseTransition.lean) (5,492 lines; 33/33 guarded public theorems: 2 zero-axiom, 31 `[propext]`-only) — certifies the codifferent identity & universal floor $|\lambda F'_{p,a}(\lambda)| \ge a$, sharp balanced-trinomial expansion $E_1 = C_{1,\infty} = 3$ and $512$-point integer negacyclic fold equivalence, exact `Compress_1` zero-failure decryption for `Chiral-ZF-753/1004/1255`, prime-degree inertness mod $5419$ and $6337$, monic $\mathbb{Z}[t]$-irreducibility, and a square-free Dedekind $S_{251}$ certificate at $\ell = 569$.
- **Constant-Time C99 Implementation & OpenSSL Benchmark Suite:** [`tools/chiral-c/`](tools/chiral-c/) — zero-dependency strict ISO C99, zero hardware division instructions (`make audit-asm`), zero SIMD arithmetic instructions in strict-scalar mode (`-fno-vectorize -fno-slp-vectorize`, `123.3 µs` E+D / `8,111 ops/s` for `Chiral-753` on Apple M4 Pro), bit-exact Python cross-verification (`make verify-py`), `60,600` KEM round-trips + ASan/UBSan clean (`make test`), and head-to-head OpenSSL 4.1.0 benchmarks (`make bench-vs-openssl-scalar`).
- **Numerical & Security Verification Scripts:** [`paper_chiral/compute_paper_data.py`](paper_chiral/compute_paper_data.py) (closed-form Hubbard–Stratonovich bilinear Chernoff DFP bounds $\le 2^{-211.6}, 2^{-212.7}, 2^{-177.4}$) and [`paper_chiral/run_lattice_estimator.py`](paper_chiral/run_lattice_estimator.py) (official `malb/lattice-estimator` commit `67e4e7d` evaluation: `183.0b / 240.3b / 301.9b` concrete MATZOV dual-hybrid security for `Chiral-753/1004/1255`, and `162.4b / 210.7b / 259.4b` for `Chiral-ZF-753/1004/1255`).
- **Release Bundles:** [`release/eprint_chiral.tar.gz`](release/eprint_chiral.tar.gz) (IACR ePrint LaTeX source, unpacked in [`release/eprint_chiral/`](release/eprint_chiral/)) and [`release/zenodo_chiral_2026-12-03.tar.gz`](release/zenodo_chiral_2026-12-03.tar.gz) (clean source-only Zenodo artifact archive).

---

## Certified NIST Round 3 Streamlined NTRU Prime Parameter Sets

NIST Round 3 specifies six Streamlined NTRU Prime parameter sets (`sntrup653`, `761`, `857`, `953`, `1013`, `1277`). Four of the six—including `sntrup761` (OpenSSH 9.0–9.9 default; succeeded as default by `mlkem768x25519-sha256` in OpenSSH 10.0 while still supported) and NIST Category 5 (`sntrup1277`)—are formally certified in the compiled Lean 4 modules (`sntrup953` and `sntrup1013` are not included in the compiled instances):

| Parameter Set | $(p, q, w)$ | Zero-Failure Bound | Root Annulus $\lvert\lambda\rvert$ | Dedekind Prime $\ell$ | Square-Free Factor Degrees | Excluded Root |
| --- | --- | --- | --- | --- | --- | --- |
| `sntrup653` | $(653, 4621, 288)$ | $16w + 1 = 4609 \le 4621$ | $[0.9925, 1.0011]$ | $2543$ | $[2, 1, 3, 647]$ | $2194$ |
| `sntrup761` (OpenSSH 9.0–9.9 default) | $(761, 4591, 286)$ | $16w + 1 = 4577 \le 4591$ | $[0.9934, 1.0010]$ | $3607$ | $[2, 1, 7, 751]$ | $734$ |
| `sntrup857` | $(857, 5167, 322)$ | $16w + 1 = 5153 \le 5167$ | $[0.9940, 1.0009]$ | $5039$ | $[2, 3, 13, 839]$ | none |
| `sntrup1277` (NIST Cat-5) | $(1277, 7879, 492)$ | $16w + 1 = 7873 \le 7879$ | $[0.9957, 1.0006]$ | $16057$ | $[2, 1, 43, 1231]$ | $15839$ |

---

## Explicit Trust & Scope Boundary

1. **Classical Dedekind / Galois / Kronecker–Weber Bridge (External to Lean):**
   `Discovered/NistSpGaloisRigidity.lean` formally verifies all integer-polynomial (`monic_F`, `deg_F`, `int_irred`), finite-field (`irred_mod_q`, `factor_prod`, `g2_irred`, `odd_irred`, `deg_sum`, `pairwise_distinct`, `square_free`), and finite-group closure (`Sp_generated_from_odd_split`, `Sp_nonabelian_cert`, `Sp_trivial_aut`, `no_subfields`) hypotheses in `DedekindOddSplitCertificate`. Lean does **not** define $\mathrm{Gal}(F/\mathbb{Q})$, splitting fields, discriminants, or Frobenius automorphisms; deducing $\mathrm{Gal}(F/\mathbb{Q}) = S_p$, trivial $\mathrm{Aut}(\mathbb{Q}[t]/(F)/\mathbb{Q})$, zero proper intermediate subfields, and non-cyclotomicity applies classical Dedekind's theorem, the Fundamental Theorem of Galois Theory, the Tower Law, and Kronecker–Weber externally.
2. **Core Deterministic PKE vs. Full FO-KEM:**
   `Discovered/SntrupCorrectness.lean` certifies the algebraic core deterministic public-key encryption primitive of Streamlined NTRU Prime, including constructive invertibility of $3f \in R/q$, rounding encryption, and Round 3 §2.3.4 decryption with the exact weight $w$ fallback (`sntrupFallbackShort w`). Invertibility of $g \in R/3$ (`IsUnitMod3`) is an explicit hypothesis matching KeyGen rejection sampling. The outer Fujisaki–Okamoto KEM wrapper (SHA-512 hashing, confirmation hash, byte serialization, and implicit rejection) is outside scope.

---

## Quickstart & One-Command Full Verification

Run the complete end-to-end verification suite (baseline SHA-256 lock check, 231/231 `#guard_msgs` coverage & hygiene audit across all three papers, `lake build --wfail`, all 14 `lake exe tabularasa test` groups, live CLI Lean-kernel tests, and clean Tectonic builds of all three unpacked release tarballs):

```bash
bash scripts/verify_all.sh
```

Or run the standalone CLI ring certifier directly on custom rings:

```bash
# Arbitrary degree-d monic polynomial (Rump-SDD root annulus + optional Dedekind S_d check)
python3 tools/ring-certifier/certify_ring.py \
  --poly=-1,0,-1,0,0,1 --with-galois --out /tmp/cert_ntru5.lean --verify

# Custom prime-degree NTRU Prime trinomial + deterministic zero-decryption-failure proof
python3 tools/ring-certifier/certify_ring.py \
  --trinomial 101 491 --sntrup-w 30 --out /tmp/cert_ntru101.lean --verify
```

---

## Baseline SHA-256 Checksums of Frozen Core Artifacts

- `Discovered/ExactPhaseBoundary.lean`: `1d2aeb68e76bf176610405264d206d671347340a1306290a870422678ae99496`
- `Discovered/NonCyclotomicRingCertifier.lean`: `0fb3b6b1045188e840e39b5914dd09f58325228cc005cc5434c9fc0ad96ecdfd`

---

## Citation

```bibtex
@misc{arrington2026phaseboundary,
  author       = {Arrington, Stephan},
  title        = {The Exact Complex Radius-1/2 Phase Boundary for Difference-Scaled Magmas},
  year         = {2026},
  month        = dec,
  publisher    = {Zenodo},
  version      = {v1},
  doi          = {10.5281/zenodo.24766474},
  url          = {https://doi.org/10.5281/zenodo.24766474}
}
```

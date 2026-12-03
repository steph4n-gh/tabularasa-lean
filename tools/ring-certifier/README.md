# Standalone Post-Quantum Non-Cyclotomic Ring Certifier CLI

`certify_ring.py` is a zero-dependency Python 3 CLI that automatically finds mathematical witnesses for candidate non-cyclotomic post-quantum rings, emits standalone zero-Mathlib Lean 4 proof modules, and kernel-verifies them with `lake env lean -DwarningAsError=true` (strictly `[propext]`-only).

## Requirements

- Python 3.8+ (standard library only — zero `pip` packages required)
- Lean 4 / `lake` built in this repository (`lake build --wfail`)

## Mode 1: Arbitrary Monic Integer Polynomials (`--poly`)

Provide comma-separated integer coefficients `c0,c1,...,1` for $F(t) = c_0 + c_1 t + \dots + t^d \in \mathbb{Z}[t]$ ($d \ge 2$, nonzero constant term $c_0$), together with `--out <path>`.
The tool runs a **bounded heuristic witness search** over rational annulus denominators ($b \in \{100, 200, 500, 1000\}$, so candidate lower radii are $\ge 10^{-3}$) and Cholesky scaling factors ($S \le 65536$) to derive exact integer Rump–SDD Schur–Cohn Bezoutian certificates (`D·B - LᵀL`, checking `checkRumpSDDMin ... 1` for the lower radius and `checkRumpSDD` for the upper radius) for a tight root annulus $`a_{\mathrm{lo}}/b_{\mathrm{lo}} < |\lambda| < a_{\mathrm{hi}}/b_{\mathrm{hi}}`$. Inputs with roots below $10^{-3}$ (e.g., $t^2 - 1001t + 1$ or $t^2 + 4000t + 1$) or ill-conditioned Bezoutians outside this search window fail closed with a nonzero exit code rather than emitting an unverified file. When `--with-galois` is passed for a prime degree $3 \le d \le 7$ admitting small primes $q \le 11$ (irreducibility) and $\ell \le 11$ (a $(2, d-2)$ split), it also emits `DedekindSpCertificate` witnesses (from which $\mathrm{Gal}(F/\mathbb{Q}) = S_d$ follows classically via Dedekind's theorem).

```bash
python3 tools/ring-certifier/certify_ring.py \
  --poly=-1,0,-1,0,0,1 \
  --name quintic_demo \
  --with-galois \
  --out /tmp/quintic_demo.lean \
  --verify
```

## Mode 2: Prime-Degree NTRU-Prime Trinomials (`--trinomial`)

Certifies $t^p - t - 1 \pmod q$ (with required `--out <path>`) for any prime $3 \le p < 4096$ ($p < 2^{12}$) and prime $q < 2^{14} = 16384$ satisfying the 60-bit Kronecker carry bound $32 q^2 + 96 p q^3 < 2^{60}$ **where $t^p - t - 1$ is irreducible over $\mathbb{F}_q$** (reducible pairs such as `--trinomial 3 5`, where $t^3 - t - 1 \equiv (t - 2)(t^2 + 2t + 3) \pmod 5$, fail closed with a nonzero exit code):
- Finite-field irreducibility $\mathbb{F}_q[t]/(t^p - t - 1)$, monic $\mathbb{Z}[t]$ irreducibility, and the prime-degree divisor condition $\forall m,\; 1 < m < p \implies m \nmid p$ (classically ruling out proper intermediate subfields by the Tower Law) via Kronecker-packed Rabin certificates.
- Exact complex root annulus, $\le 2\times$ ring multiplication expansion, and $k^* = 2$ companion contraction.
- Optional `--sntrup-w W`: attaches a deterministic core-PKE zero-decryption-failure theorem (including the Round 3 §2.3.4 weight $W$ fallback) for Streamlined NTRU Prime parameters $(p, q, W)$ when $1 \le W \le p$ and $q \ge 16W + 1$.

```bash
# Example: prime-degree trinomial t^101 - t - 1 mod 491 with weight w = 30
python3 tools/ring-certifier/certify_ring.py \
  --trinomial 101 491 \
  --name ntru101 \
  --sntrup-w 30 \
  --out /tmp/ntru101.lean \
  --verify
```

## Audit Guarantee

Every emitted **public** theorem in the generated Lean 4 file includes `#guard_msgs in #print axioms` (private internal Frobenius checkpoint lemmas are checked transitively through those public theorems' axiom reports), ensuring Lean's kernel rejects any proof that depends on `Classical.choice`, `Quot.sound`, `funext`, `native_decide`, or `sorryAx`.

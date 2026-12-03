# Universal Non-Commutative Matrix Algebra Realization, Artin–Wedderburn Categoricity, and the Complex Radius-$\tfrac{1}{2}$ Phase Transition

## Abstract

In our companion paper ([docs/beyond_torsion_and_commutativity.md](file:///Volumes/Storage/tablarsssssa/docs/beyond_torsion_and_commutativity.md)), we broke the classical torsion and commutativity barriers for single-axiom pure-magma varieties—realizing characteristic-$0$ infinite-order unit rings ($\mathbb{Z}[\psi]$, $\mathbb{Z}[\rho]$, $\mathbb{Z}[\phi]$, and an $S_5$ quintic), proving a real Archimedean radius-$\tfrac{1}{2}$ impossibility barrier blocking $\mathbb{Z}[\sqrt{2}]$ and $\mathbb{Z}[\phi^2]$ under $a \ast b = \tau(a - b)$, and constructing individual non-commutative realizations of $\mathrm{Cl}_{1,1}(\mathbb{Z})$, $M_2(\mathbb{F}_p)$ ($p$ odd), and $M_3(\mathbb{F}_2) / \mathrm{PSL}_2(\mathbb{F}_7)$.

Four fundamental questions remained open (Section 8 of [docs/beyond_torsion_and_commutativity.md](file:///Volumes/Storage/tablarsssssa/docs/beyond_torsion_and_commutativity.md)):
1. Can *every* full matrix algebra $M_n(\mathbb{Z})$ and *every* Artin–Wedderburn simple matrix algebra $M_n(\mathbb{F}_q)$—for **all** $n \ge 2$ and **all** characteristics (including characteristic $0$, characteristic $2$, $M_2(\mathbb{F}_2)$, and prime-power fields $\mathbb{F}_{p^k}$)—be realized by a single pure-magma identity with exact finite spectrum $\{q^{nd}\}$ and **unconditional finite categoricity**?
2. Why did $M_2(\mathbb{F}_2)$ resist every prior affine-quasigroup realization?
3. Does the radius-$\tfrac{1}{2}$ obstruction extend from real embeddings to **complex** embeddings $\mathbb{Q}(\alpha) \hookrightarrow \mathbb{C}$, blocking even totally complex algebraic units with zero real roots?
4. Is the radius-$\tfrac{1}{2}$ barrier intrinsic to rings like Silver $\mathbb{Z}[\sqrt{2}]$ and $\mathbb{Z}[\phi^2]$, or is it an artifact of the difference-scaled line $A + B = 0$ that disappears the instant one steps off to a general affine-unit magma $a \ast b = A a - b$?

We resolve **all four problems completely**. Every theorem is formalized and machine-checked in standalone, zero-Mathlib Lean 4 ([Discovered/UniversalMatrixAndPhaseTransition.lean](file:///Volumes/Storage/tablarsssssa/Discovered/UniversalMatrixAndPhaseTransition.lean), 8,670 lines, **82/82 public theorems** audited via `#guard_msgs in #print axioms`: **53 literal zero-axiom**, **29 `[propext]`-only**, zero `Classical.choice`, zero `Quot.sound`, zero `sorry`, zero `native_decide`, zero `omega`, zero `funext`):

1. **Part I (Track A) — Universal Matrix Algebra Realization & Constructive Artin–Wedderburn Categoricity (All $n \ge 2$, All Characteristics):**
   - **General Idempotent Origin-Shift Linearity (`origin_idemp_automatic_linearity`, Zero Axioms):** Any affine magma $u \ast v = A u + B v + c$ with an idempotent $e \ast e = e$ automatically becomes strictly linear ($u \ast v = A_e u +' B_e v$, zero constant term) in the shifted group $G.\mathrm{shiftOrigin}(e)$.
   - **Constructive Finite-Field Linear Algebra (`finField_vec_iso_and_card`, Zero `Classical.choice` / Zero `Quot.sound`):** A standalone greedy basis theorem over arbitrary finite fields `FinField q` proves every finite vector space on $\mathrm{Fin}\, m$ is $K$-linearly isomorphic to $\mathrm{Fin}(q^d)$ (hence $m = q^d$).
   - **The $M_2(\mathbb{F}_2)$ Quasigroup Constant-Term Obstruction (`m2_F2_quasigroup_no_constant_term`):** Every non-commuting pair $(A, B) \in \mathrm{GL}_2(\mathbb{F}_2)$ fixes a nonzero vector under $A + B$; hence **no** pure magma term of any arity is constant on any non-medial affine quasigroup over $\mathbb{F}_2^2$. Escaping quasigroups via singular $A$ is mathematically necessary.
   - **Universal $M_2(\mathbb{Z})$ & $M_n(\mathbb{Z})$ Realization in All Characteristics (`m2Z_universal_single_axiom_realization`, `mnZ_universal_single_axiom_realization`, `all_MnZ_char0_witness`):** Using singular $A = E_{21}$, $B = E_{12} - E_{21}$ for $n = 2$ (a 3-op subtraction term $\mathrm{op}(a, b) = (e \ast a) \ast (a \ast b)$!) and the cyclic shift $A = P$, $B = E_{12} - P$ for all $n \ge 3$, one unified single pure-magma identity `AllMnSingleAxiom n` realizes $M_n(\mathbb{Z})$ with **all $n^4$ matrix-unit equations** $E_{ij} E_{kl} = \delta_{jk} E_{il}$ in characteristic $0$, in characteristic $2$ (including order-$4$ $M_2(\mathbb{F}_2)$!), and in every prime characteristic $p$.
   - **Constructive Morita Equivalence & Unconditional Finite Categoricity for Every $M_n(\mathbb{F}_p)$ and Every Artin–Wedderburn Algebra $M_n(\mathbb{F}_q)$ (`morita_Mn_FinField_iso_and_card`, `all_Mn_Fp_exact_spectrum_and_categorical`, `artin_wedderburn_exact_spectrum_and_categorical`):** Extending to arbitrary central units $T^m = I$ (`M2UnitSingleAxiom`) and $Q(T) \cdot T = I$ (`MnUnitSingleAxiom`) with **automatic centrality** ($TA = AT$, $TB = BT$) proves that for *every* $n \ge 2$ and *every* finitely generated finite field $\mathbb{F}_q$:
     1. Exact finite spectrum: a model of size $m$ exists iff $m = q^{nd}$ for some $d \in \mathbb{N}$;
     2. **Unconditional finite categoricity:** any two models of the same finite order $m$ are isomorphic as pure magmas (`MagmaIso`)!
     Concrete corollaries cover all prime fields $M_n(\mathbb{F}_p)$, prime-power matrix algebras **$M_2(\mathbb{F}_4)$** (order $16$), **$M_3(\mathbb{F}_4)$** (order $64$), **$M_2(\mathbb{F}_9)$** (order $81$), and the characteristic-$0$ non-commutative algebraic-integer matrix algebra **$M_3(\mathbb{Z}[\sqrt{2}])$** (`m3_ZSqrt2_char0_single_axiom_realization`).
2. **Part II (Track B) — The Complex Radius-$\tfrac{1}{2}$ Phase Transition & Exact Separation Theorem:**
   - **Complex Archimedean Radius-$\tfrac{1}{2}$ Obstruction (`complex_archimedean_half_barrier`, `complex_archimedean_no_subtraction`, `complex_archimedean_no_neg_or_inv`, ALL ZERO AXIOMS):** Over the algebraic Gaussian extension $R[i]$ of any `OrderedSqRing` (zero reals, zero $\sqrt{\cdot}$), combining the **parallelogram identity** $N(z - w) + N(z + w) = 2N(z) + 2N(w)$ with **Brahmagupta–Fibonacci norm multiplicativity** $N(\tau z) = N(\tau) N(z)$ proves that whenever $4 N(\tau) \le 1$ ($|\tau|_{\mathbb{C}} \le \tfrac{1}{2}$), every pure magma term over $a \ast b = \tau(a - b)$ maps the unit disk $\{N(z) \le 1\}$ into itself and cannot express subtraction $a - b$ (nor $-u$ or $\tau^{-1} u$ when $4 N(\tau) < 1$).
   - **Totally Complex Quartic Impossibility (`totally_complex_quartic_no_real_roots`, Zero Axioms; `totally_complex_quartic_impossibility`):** The quartic $t^4 + 6t^2 + 1$ has **zero roots** in *any* `OrderedSqRing` with $-1 \notin P$ (no real embeddings at all!), yet its purely imaginary root $\tau = (\sqrt{2} - 1) i \in \mathbb{Z}[\sqrt{2}][i]$ satisfies $4 N(\tau) = 12 - 8\sqrt{2} < 1$ (since $121 < 128$), proving unconditional impossibility of subtraction, negation, and $\tau^{-1}$ at all term depths.
   - **The Exact Separation Theorem (`affine_zero_shift_identity`, `affine_unit_universal_realization`, `silver_ZSqrt2_char0_rescue`, `goldenSq_ZPhi2_char0_rescue`, `difference_vs_affine_separation`):** Stepping off $A + B = 0$ to the affine-unit magma $a \ast b = A a - b$ ($B = -I$) satisfies the universal algebraic identity $(2 - t) K_T(t) + P_T(t) = 1$ for every single-variable magma tree $T(w)$, which automatically forces $e \ast e = e$ and zero constant shift! Using this compiler, **both** Silver $\mathbb{Z}[\sqrt{2}]$ and $\mathbb{Z}[\phi^2]$—previously proved unconditionally impossible under $a \ast b = \tau(a - b)$—are **rescued in characteristic $0$ with a single pure-magma identity and `extraRels = []` (zero extra relations)**!

---

## 1. Headline Overview: What Changes Across the Four Frontiers

| Mathematical Frontier | Previous State ([BeyondTorsionAndCommutativity.lean](file:///Volumes/Storage/tablarsssssa/Discovered/BeyondTorsionAndCommutativity.lean)) | New Breakthrough ([UniversalMatrixAndPhaseTransition.lean](file:///Volumes/Storage/tablarsssssa/Discovered/UniversalMatrixAndPhaseTransition.lean)) |
|---|---|---|
| **Matrix size $n$** | Only $M_2(\mathbb{F}_p)$ ($p$ odd) and one sporadic $M_3(\mathbb{F}_2)$ | **ALL $n \ge 2$** unified (`AllMnSingleAxiom`, `AllMnFqSingleAxiom`), all $n^4$ matrix units |
| **Characteristic $2$ & $M_2(\mathbb{F}_2)$** | $\mathrm{Cl}_{1,1}(\mathbb{F}_2)$ collapsed to commutative; $M_2(\mathbb{F}_2)$ missing | Proved **quasigroup impossibility** on $M_2(\mathbb{F}_2)$, then **realized $M_2(\mathbb{F}_2)$ (order 4)** & all $M_n(\mathbb{F}_2)$ via singular $A$ |
| **Scalar Ring $R$** | Prime fields $\mathbb{F}_p$ ($p$ odd) or $\mathbb{F}_2$ only | **Every** $\mathbb{Z}$, **every** $\mathbb{F}_p$, **every** prime-power field $\mathbb{F}_q$ ($\mathbb{F}_4$, $\mathbb{F}_9$, …), and char-$0$ **$M_3(\mathbb{Z}[\sqrt{2}])$** |
| **Finite Model Classification** | Finite spectrum $\{p^{2d}\}$, $\{8^d\}$ only (no uniqueness) | **Exact spectrum $\{q^{nd}\}$ AND unconditional finite categoricity (`MagmaIso`)** via constructive Morita equivalence |
| **Radius-$\tfrac{1}{2}$ Obstruction** | Real-embedded conjugates only (`PositiveConeRing`) | **Full complex disk** $4 N(\tau) \le 1$ in $R[i]$ (Zero Axioms!) + totally complex quartic $t^4 + 6t^2 + 1$ (zero real roots!) |
| **Silver $\mathbb{Z}[\sqrt{2}]$ & $\mathbb{Z}[\phi^2]$** | Unconditionally impossible under $a \ast b = \tau(a - b)$ | **Exact Separation Theorem:** both rescued in **char $0$ with `extraRels = []`** under $a \ast b = A a - b$! |

---

## 2. Part I (Track A): Universal Matrix Algebras & Constructive Artin–Wedderburn Categoricity

### 2.1 General Idempotent Origin-Shift Linearity & Constructive Finite-Field Linear Algebra

Every non-commutative single-axiom compiler in this paper rests on two zero-`Classical.choice`, zero-`Quot.sound` foundational engines.

**Theorem 1.1 (General Idempotent Origin-Shift Linearity, `origin_idemp_automatic_linearity`, [L68](file:///Volumes/Storage/tablarsssssa/Discovered/UniversalMatrixAndPhaseTransition.lean#L68), Zero Axioms).** *Let $(G, +)$ be any Abelian group, $A, B \in \mathrm{End}(G)$, $c \in G$, and $u \ast v := A u + B v + c$. If there exists any idempotent $e \in G$ ($e \ast e = e$), then in the shifted Abelian group $G' := G.\mathrm{shiftOrigin}(e)$ ($x +' y := x + y - e$, $0' := e$), the unary translations $A_e(u) := u \ast e$ and $B_e(v) := e \ast v$ are additive endomorphisms of $G'$ conjugate to $A, B$ via $u \mapsto u + e$, and*
$$\forall u, v \in G, \qquad u \ast v \;=\; A_e(u) +' B_e(v) \qquad (\text{exact zero constant term!}).$$

Whereas `origin_e_automatic_linearity` in [BeyondTorsionAndCommutativity.lean](file:///Volumes/Storage/tablarsssssa/Discovered/BeyondTorsionAndCommutativity.lean#L2829) required $(A + B)^2 = 0$, Theorem 1.1 works for **any** mechanism that produces a canonical idempotent $e$—both nilpotent diagonals in Part I and polynomial zero terms in Part II!

To classify finite models up to explicit magma isomorphism `MagmaIso` ([L267](file:///Volumes/Storage/tablarsssssa/Discovered/UniversalMatrixAndPhaseTransition.lean#L267)) without Mathlib, `Quot.sound`, or `Classical.choice`, we build standalone finite fields `FinField q` ([L681](file:///Volumes/Storage/tablarsssssa/Discovered/UniversalMatrixAndPhaseTransition.lean#L681)) and vector spaces `FinVecSpace F G smul` ([L737](file:///Volumes/Storage/tablarsssssa/Discovered/UniversalMatrixAndPhaseTransition.lean#L737)) directly on `Fin q` and `Fin m`, using explicit `Nat.beq` index comparisons (`a.1 == b.1`) and structural pairing `pairEnc`/`pairFst`/`pairSnd` on `Fin (M * N)` (`prodAbFin`, [L502](file:///Volumes/Storage/tablarsssssa/Discovered/UniversalMatrixAndPhaseTransition.lean#L502)).

**Theorem 1.2 (Constructive Finite-Field Greedy Basis Theorem, `finField_vec_iso_and_card`, [L1033](file:///Volumes/Storage/tablarsssssa/Discovered/UniversalMatrixAndPhaseTransition.lean#L1033), `[propext]`).** *Let $F$ be any `FinField q`, $G$ an Abelian group on $\mathrm{Fin}\, m$ ($m \ge 1$), and $V$ a `FinVecSpace F G smul`. Then there exist $d \in \mathbb{N}$ and mutually inverse $F$-linear bijections $\varphi : \mathrm{Fin}(q^d) \leftrightarrow \mathrm{Fin}\, m$ (so in particular $m = q^d$).*

*Proof idea.* Starting from the empty independent list `bs = []`, repeatedly search `Fin m` constructively (`findOutsideSpanAux`) for an element $x \notin \mathrm{span}(\mathrm{bs})$. If found, appending $x$ preserves injectivity of `evalBasis` ([L848](file:///Volumes/Storage/tablarsssssa/Discovered/UniversalMatrixAndPhaseTransition.lean#L848)) by field division (`F.inv`), strictly increasing $q^{\mathrm{bs.length}} \le m$ (`fin_inj_le`), so well-founded induction on $m - q^{\mathrm{bs.length}}$ terminates with a spanning independent basis of length $d$; constructive pigeonhole (`fin_surj_of_inj`) yields the explicit inverse $\varphi^{-1}$. Every prime field $\mathbb{F}_p$ (`finFieldPrime`, [L1123](file:///Volumes/Storage/tablarsssssa/Discovered/UniversalMatrixAndPhaseTransition.lean#L1123)) induces a `FinVecSpace` on any exponent-$p$ Abelian group (`finVecSpace_of_prime_exp`, [L1191](file:///Volumes/Storage/tablarsssssa/Discovered/UniversalMatrixAndPhaseTransition.lean#L1191)). $\square$

---

### 2.2 The $M_2(\mathbb{F}_2)$ Quasigroup Constant-Term Obstruction

Why did every quasigroup-based attempt ($A, B \in \mathrm{GL}_2(\mathbb{F}_2)$) fail to realize $M_2(\mathbb{F}_2)$ on $\mathbb{F}_2^2$? Because $\mathrm{GL}_2(\mathbb{F}_2) \cong S_3$ has order $6$, and **every** non-commuting pair $(A, B)$ of invertible $2 \times 2$ matrices over $\mathbb{F}_2$ has a nonzero fixed vector under $A + B$!

**Theorem 1.3 ($M_2(\mathbb{F}_2)$ Quasigroup Constant-Term Obstruction, `m2_F2_quasigroup_no_constant_term`, [L1324](file:///Volumes/Storage/tablarsssssa/Discovered/UniversalMatrixAndPhaseTransition.lean#L1324), `[propext]`).** *For every pair $M_1, M_2 \in \mathrm{GL}_2(\mathbb{F}_2)$ with $M_1 M_2 \neq M_2 M_1$, the affine quasigroup $u \ast v := M_1 u + M_2 v$ on $\mathbb{F}_2^2$ possesses a **nonzero idempotent** $v \neq 0$ ($v \ast v = v$). Consequently, **no** pure magma term $T$ of any arity $m$ can be constant on $(\mathbb{F}_2^2, \ast)$!*

*Proof.* Both $0$ and $v \neq 0$ are idempotents, so every magma term $T$ evaluates to $0$ on $(0, \dots, 0)$ and to $v$ on $(v, \dots, v)$ (`evalMagmaTerm_idemp_const`). A nested $16 \times 16$ structural `Bool` checker verified by `rfl` certifies the existence of $v \neq 0$ across all $256$ matrix pairs with zero `native_decide` and zero `Quot.sound`. $\square$

> **Conceptual consequence:** Any single-axiom realization of $M_2(\mathbb{F}_2)$ that locates the origin via a constant pure-magma term **must leave the quasigroup world** and allow at least one of $A, B$ to be **singular**!

---

### 2.3 Universal $M_2(\mathbb{Z})$ Single-Axiom Realization (All Characteristics, Including Char $0$ and Char $2$!)

Dropping invertibility of $A$ unlocks a stunningly compact universal realization of $M_2(\mathbb{Z})$ that works simultaneously in **every** characteristic—including characteristic $0$ and characteristic $2$ ($M_2(\mathbb{F}_2)$, order $4$)! Set
$$A \;=\; E_{21} \;=\; \begin{pmatrix} 0 & 0 \\ 1 & 0 \end{pmatrix}, \qquad B \;=\; E_{12} - E_{21} \;=\; \begin{pmatrix} 0 & 1 \\ -1 & 0 \end{pmatrix}.$$
Look at the miraculous relations satisfied by $(A, B)$ over $\mathbb{Z}$ (with **zero division by $2$**!):
$$A^2 = 0, \qquad B^2 = -I, \qquad AB + BA = I, \qquad A + B = E_{12} \implies (A + B)^2 = 0!$$
Now set $e := (w \ast w) \ast (w \ast w)$, $R(u) := u \ast e = A u$, $L(v) := e \ast v = B v$, and consider the **3-operation** derived binary operation:
$$\mathrm{op}(a, b) \;:=\; (e \ast a) \ast (a \ast b) \;=\; L(a) \ast (a \ast b).$$
In any model of $u \ast v = A u + B v$ satisfying $A^2 = 0$, $B^2 = -I$, $AB + BA = I$, compute $\mathrm{op}(a, b)$:
$$\mathrm{op}(a, b) \;=\; A(B a) + B(A a + B b) \;=\; (AB + BA) a + B^2 b \;=\; I \cdot a - I \cdot b \;=\; a - b!$$
Even more remarkably, the converse extracts **$B^2 = -I$, $AB + BA = I$, $(A + B)^2 = 0$, AND $e = 0$ completely for free** from $\mathrm{op}(a, b) = a - b$ plus just **four** base defects (`dBilin`, `dAddR`, `dAddL`, `dA2` in `m2ZDefect`, [L1410](file:///Volumes/Storage/tablarsssssa/Discovered/UniversalMatrixAndPhaseTransition.lean#L1410)), defining `M2ZSingleAxiom extraRels` ([L1447](file:///Volumes/Storage/tablarsssssa/Discovered/UniversalMatrixAndPhaseTransition.lean#L1447))!

**Theorem 1.4 (Universal $M_2(\mathbb{Z})$ Realization, `m2Z_universal_single_axiom_realization`, [L1459](file:///Volumes/Storage/tablarsssssa/Discovered/UniversalMatrixAndPhaseTransition.lean#L1459), `[propext]`).** *For any nonempty magma $(X, \ast)$ and any `extraRels : List NCPoly`, `M2ZSingleAxiom extraRels star` holds **if and only if** there exist an Abelian group $G$ on $X$ and $A, B \in \mathrm{End}(G)$ with $a \ast b = A a + B b$, $A^2 = 0$, $B^2 = -I$, $AB + BA = I$, and all `extraRels` vanishing.*

**Theorem 1.5 (All 16 Matrix-Unit Equations, `m2Z_matrix_units_from_AB`, [L1638](file:///Volumes/Storage/tablarsssssa/Discovered/UniversalMatrixAndPhaseTransition.lean#L1638), Zero Axioms).** *Under $A^2 = 0$, $B^2 = -I$, $AB + BA = I$ in **any** Abelian group, the four explicit matrix units*
$$E_{00} := BA, \qquad E_{01} := A + B, \qquad E_{10} := A, \qquad E_{11} := AB$$
*satisfy all $16$ equations $E_{ij} E_{kl} = \delta_{jk} E_{il}$ and $E_{00} + E_{11} = I$ identically—in every characteristic, with zero division by $2$!*

Concrete corollaries immediately verify both ends of the characteristic spectrum:
- **Characteristic $0$ infinite non-commutative, non-medial $M_2(\mathbb{Z})$ witness** on $\mathbb{Z}^2$ (`m2Z_char0_noncomm_nonmedial`, [L1691](file:///Volumes/Storage/tablarsssssa/Discovered/UniversalMatrixAndPhaseTransition.lean#L1691));
- **Order-$4$ non-commutative, non-medial $M_2(\mathbb{F}_2)$ witness** on $\mathrm{Fin}\, 4$ (`m2_F2_order4_noncomm_nonmedial`, [L1724](file:///Volumes/Storage/tablarsssssa/Discovered/UniversalMatrixAndPhaseTransition.lean#L1724)), breaking the $M_2(\mathbb{F}_2)$ barrier!

---

### 2.4 Universal $M_n(\mathbb{Z})$ Single-Axiom Realization for All $n \ge 3$ (and Unified All $n \ge 2$)

For every $n \ge 3$, we choose the cyclic permutation matrix $A = P$ ($P e_i = e_{(i+1) \bmod n}$, so $A^n = I$) and $B = E_{01} - P$, so that the diagonal is the single rank-$1$ nilpotent matrix unit
$$N \;:=\; A + B \;=\; E_{01}, \qquad N^2 = 0!$$
How do we recover subtraction $\mathrm{op}(a, b) = a - b$ purely as a closed-form magma term in $a, b, e$ for **every** $n \ge 3$ simultaneously? Observe that $N A = E_{01} P = E_{00}$ and $A^{n-1} N A = E_{n-1, 0}$, while for $x_1 := R^{n-1}(b) = A^{n-1} b$:
- $x_2 := x_1 \ast x_1 = N A^{n-1} b$,
- $x_3 := R^{n-2}(L(x_2)) = A^{n-2} B N A^{n-1} b = A^{n-2}(N - A) N A^{n-1} b = -A^{n-1} N A^{n-1} b$ (using $N^2 = 0$!),
- $x_1 \ast x_3 = A x_1 + B x_3 = b - (N - A) A^{n-1} N A^{n-1} b = b - N A^{n-1} N A^{n-1} b + N A^{n-1} b = b + N A^{n-1} b$ (using $N A^{n-1} N = 0$ since $n - 1 \neq 1$ for $n \ge 3$!).

Wait—what about multiplying $x_1 \ast x_3$ on the left by $A^{n-1}$ and feeding it into the second slot of $\ast$ (`mnZOp`, [L1924](file:///Volumes/Storage/tablarsssssa/Discovered/UniversalMatrixAndPhaseTransition.lean#L1924))?
$$\mathrm{op}_n(a, b) \;:=\; R^{n-1}(a) \;\ast\; R^{n-1}\bigl(x_1 \ast x_3\bigr) \;=\; A^n a + B A^{n-1}(b + N A^{n-1} b).$$
Expanding $B = N - A$ and using $N^2 = 0$, $N A^{n-1} N = 0$, and $A^n = I$, the $N A^{n-1} b$ terms cancel **identically**:
$$\mathrm{op}_n(a, b) \;=\; a + N A^{n-1} b + N A^{n-1} N A^{n-1} b - b - N A^{n-1} b \;=\; a - b!$$
And all $n^2$ matrix units are generated uniformly by the single formula (`polyEij`, [L1770](file:///Volumes/Storage/tablarsssssa/Discovered/UniversalMatrixAndPhaseTransition.lean#L1770)):
$$E_{ij} \;:=\; A^i \, N \, A^{n + 1 - j} \qquad (0 \le i, j < n),$$
controlled by the concise polynomial relation set `mnZCoreRels n` ([L1818](file:///Volumes/Storage/tablarsssssa/Discovered/UniversalMatrixAndPhaseTransition.lean#L1818)): $A^n = I$, $N A N = N$, $N A^k N = 0$ ($0 \le k < n$, $k \neq 1$), and $\sum_{i=0}^{n-1} E_{ii} = I$ (`IsMnZOps`, [L1977](file:///Volumes/Storage/tablarsssssa/Discovered/UniversalMatrixAndPhaseTransition.lean#L1977)).

**Theorem 1.6 (Universal $M_n(\mathbb{Z})$ Realization for All $n \ge 3$, `mnZ_universal_single_axiom_realization`, [L1989](file:///Volumes/Storage/tablarsssssa/Discovered/UniversalMatrixAndPhaseTransition.lean#L1989), `[propext]`).** *For every $n \ge 3$, every nonempty magma $(X, \ast)$, and every `extraRels : List NCPoly`, `MnZSingleAxiom n extraRels star` ([L1969](file:///Volumes/Storage/tablarsssssa/Discovered/UniversalMatrixAndPhaseTransition.lean#L1969)) holds **if and only if** there exist an Abelian group $G$ and $A, B \in \mathrm{End}(G)$ with $a \ast b = A a + B b$, $(A + B)^2 = 0$, `IsMnZOps n G A B`, and all `extraRels` vanishing.*

**Theorem 1.7 (All $n^4$ Matrix-Unit Equations, `mnZ_matrix_units_from_AB`, [L2350](file:///Volumes/Storage/tablarsssssa/Discovered/UniversalMatrixAndPhaseTransition.lean#L2350), `[propext]`).** *For every $n \ge 3$, `IsMnZOps n G A B` implies all $n^4$ matrix-unit equations $E_{ij} E_{kl} = \delta_{jk} E_{il}$ ($0 \le i, j, k, l < n$) and $\sum_{i=0}^{n-1} E_{ii} = I$!*

Combining $n = 2$ and $n \ge 3$ into one unified family `AllMnSingleAxiom n extraRels` ([L2401](file:///Volumes/Storage/tablarsssssa/Discovered/UniversalMatrixAndPhaseTransition.lean#L2401)) yields:
- **Theorem 1.8 (`all_MnZ_char0_witness`, [L2532](file:///Volumes/Storage/tablarsssssa/Discovered/UniversalMatrixAndPhaseTransition.lean#L2532), `[propext]`):** For **every** $n \ge 2$, the canonical magma on `VecZ n` ($\mathbb{Z}^n$) satisfies `AllMnSingleAxiom n []`, is **characteristic $0$**, **non-commutative**, and **non-medial**!

---

### 2.5 Constructive Morita Equivalence, Prime-Power Artin–Wedderburn Realization, Exact Spectrum, and Finite Categoricity

Given *any* finite model on $\mathrm{Fin}\, m$ of a single-axiom matrix algebra over a finite field $F = \mathrm{FinField}\, q$, we extract $n^2$ $F$-linear matrix units $E_{ij} : \mathrm{Fin}\, m \to \mathrm{Fin}\, m$ satisfying $E_{ij} E_{kl} = \delta_{jk} E_{il}$ and $\sum_{i=0}^{n-1} E_{ii} = I$. Applying Theorem 1.2 constructively to the Peirce image subspace $V_0 := \{x \in \mathrm{Fin}\, m : E_{00}(x) = x\}$ yields a finite $F$-basis of size $d$ (`V₀ ≅ F^d`), and transporting along the column shifts $E_{i0}$ constructs an explicit $F$-linear and matrix-unit-equivariant bijection:

**Theorem 1.9 (Constructive Morita Equivalence, `morita_Mn_FinField_iso_and_card`, [L3308](file:///Volumes/Storage/tablarsssssa/Discovered/UniversalMatrixAndPhaseTransition.lean#L3308), `[propext]`).** *For every $n \ge 2$, every `FinField q`, and every finite $M_n(F)$-module on $\mathrm{Fin}\, m$ ($m \ge 1$), there exist $d \in \mathbb{N}$ and explicit mutually inverse bijections $\mathrm{Fin}((q^d)^n) \leftrightarrow \mathrm{Fin}\, m$ intertwining addition, $F$-scalar multiplication, and **all $n^2$ matrix units** $E_{ij}$—proving both $m = q^{nd}$ and canonical isomorphism to $(F^d)^n$!*

Specializing immediately to prime fields (`charPPoly p`) gives:

**Theorem 1.10 (Exact Spectrum & Unconditional Finite Categoricity for Every $M_n(\mathbb{F}_p)$, `all_Mn_Fp_exact_spectrum_and_categorical`, [L4026](file:///Volumes/Storage/tablarsssssa/Discovered/UniversalMatrixAndPhaseTransition.lean#L4026), `[propext]`).** *For **every** $n \ge 2$, **every** prime $p$ (including $p = 2$!), and **every** finite carrier size $m \ge 1$:*
1. *(Exact Finite Spectrum):* $\bigl(\exists \ast \text{ on } \mathrm{Fin}\, m,\; \mathrm{AllMnSingleAxiom}\, n\, [\mathrm{charPPoly}\, p]\,(\ast)\bigr) \;\iff\; \exists d \in \mathbb{N},\; m = p^{nd}$.
2. *(Unconditional Finite Categoricity):* Any two models $\ast_1, \ast_2$ of `AllMnSingleAxiom n [charPPoly p]` on $\mathrm{Fin}\, m$ satisfy `MagmaIso star₁ star₂`!

#### Extending to Arbitrary Unit Rings $R$ and All Artin–Wedderburn Simple Matrix Algebras $M_n(\mathbb{F}_q)$!

What about **non-prime** finite fields $\mathbb{F}_{p^k}$ ($k \ge 2$) and characteristic-$0$ algebraic-integer matrix rings such as $M_3(\mathbb{Z}[\sqrt{2}])$? How do we inject an arbitrary scalar unit $\theta \in R^\times$ into our two-generator magma $a \ast b = A a + B b$ *without* adding a third generator?

The answer is **scaling the off-diagonal matrix unit by $\theta$**—which encodes $\theta$ as a **central** polynomial $T(A, B)$ with **automatic centrality**!

- **Case $n = 2$ (`M2UnitSingleAxiom m extraRels`, [L4580](file:///Volumes/Storage/tablarsssssa/Discovered/UniversalMatrixAndPhaseTransition.lean#L4580)):** Take $A = E_{21}$ and $B = \theta E_{12} - E_{21}$ where $\theta^m = 1$ (e.g., a primitive $(q - 1)$-th root of unity in $\mathbb{F}_q^\times$). Then:
  $$A^2 = 0, \qquad (A + B)^2 = (\theta E_{12})^2 = 0, \qquad T \;:=\; AB + BA \;=\; \theta I \;=\; -B^2!$$
  Since $B^{2(m-1)} = (-1)^{m-1} T^{m-1} = (-1)^{m-1} \theta^{-1} I$, the closed-form pure-magma subtraction term `m2UnitOp m` ([L4530](file:///Volumes/Storage/tablarsssssa/Discovered/UniversalMatrixAndPhaseTransition.lean#L4530))—$L^{2(m-1)}((e \ast a) \ast (a \ast b))$ for odd $m$, or $L^{2(m-1)}((e \ast b) \ast (b \ast a))$ for even $m$—evaluates to $a - b$ and extracts **$T^m = I$, $B^2 = -T$, AND automatic centrality $TA = AT$, $TB = BT$ for free** from only 5 core defects (`m2Unit_universal_realization`, [L4628](file:///Volumes/Storage/tablarsssssa/Discovered/UniversalMatrixAndPhaseTransition.lean#L4628))! The matrix units $E_{00} = T^{m-1} BA$, $E_{01} = T^{m-1}(A + B)$, $E_{10} = A$, $E_{11} = T^{m-1} AB$ satisfy all 16 matrix-unit equations and commute with $T$ (`m2Unit_matrix_units_from_AB`, [L4937](file:///Volumes/Storage/tablarsssssa/Discovered/UniversalMatrixAndPhaseTransition.lean#L4937)).
- **Case $n \ge 3$ (`MnUnitSingleAxiom n Q scalarRels`, [L5247](file:///Volumes/Storage/tablarsssssa/Discovered/UniversalMatrixAndPhaseTransition.lean#L5247)):** Take $A = P$ and $B = \theta E_{01} - P$ for **any** unit $\theta$ satisfying $Q(\theta)\,\theta = 1$ (even infinite-order units like $\theta = 1 + \sqrt{2} \in \mathbb{Z}[\sqrt{2}]^\times$ with $Q(t) = t - 2$!). Remarkably, the exact same subtraction term `mnZOp n` works **completely unchanged** (because $N = \theta E_{01}$ still satisfies $N^2 = 0$ and $N A^{n-1} N = 0$!), the trace polynomial
  $$T \;:=\; \sum_{i=0}^{n-1} A^i N A^{n+1-i} \;=\; \theta I$$
  satisfies $T N = N A N = N T$ and **commutes with both $A$ and $B$ automatically**, and the rescaled matrix units $E_{ij} := Q(T) A^i N A^{n+1-j}$ satisfy all $n^4$ matrix-unit equations and commute with $T$ (`mnUnit_universal_realization`, [L5264](file:///Volumes/Storage/tablarsssssa/Discovered/UniversalMatrixAndPhaseTransition.lean#L5264); `mnUnit_matrix_units_from_AB`, [L5579](file:///Volumes/Storage/tablarsssssa/Discovered/UniversalMatrixAndPhaseTransition.lean#L5579))!

Packaging any finite field $F = \mathrm{FinField}\, q$ together with a multiplicative generator $\theta \in F^\times$ of order $m$ (`GeneratedFinField`, [L5916](file:///Volumes/Storage/tablarsssssa/Discovered/UniversalMatrixAndPhaseTransition.lean#L5916)) yields the unified single pure-magma identity `AllMnFqSingleAxiom n F G` ([L5956](file:///Volumes/Storage/tablarsssssa/Discovered/UniversalMatrixAndPhaseTransition.lean#L5956)):

**Theorem 1.11 (Constructive Artin–Wedderburn Realization, Exact Spectrum & Finite Categoricity, `artin_wedderburn_exact_spectrum_and_categorical`, [L6268](file:///Volumes/Storage/tablarsssssa/Discovered/UniversalMatrixAndPhaseTransition.lean#L6268), `[propext]`).** *For every $n \ge 2$, every generated finite field $(F, G)$ of order $q$, and every finite carrier size $m \ge 1$:*
1. *(Exact Finite Spectrum):* $\bigl(\exists \ast \text{ on } \mathrm{Fin}\, m,\; \mathrm{AllMnFqSingleAxiom}\, n\, F\, G\,(\ast)\bigr) \;\iff\; \exists d \in \mathbb{N},\; m = q^{nd}$.
2. *(Unconditional Finite Categoricity):* Any two models $\ast_1, \ast_2$ of `AllMnFqSingleAxiom n F G` on $\mathrm{Fin}\, m$ are isomorphic as pure magmas (`MagmaIso star₁ star₂`)!

Using our constructive quadratic finite-field builder `mkQuadFinField` ([L6604](file:///Volumes/Storage/tablarsssssa/Discovered/UniversalMatrixAndPhaseTransition.lean#L6604)) and generator constructor `mkGeneratedQuadFinField` ([L6847](file:///Volumes/Storage/tablarsssssa/Discovered/UniversalMatrixAndPhaseTransition.lean#L6847)), we instantiate Theorem 1.11 on concrete prime-power matrix algebras AND combine with Track B's Silver ring $\mathbb{Z}[\sqrt{2}]$ in characteristic $0$:
- **$M_2(\mathbb{F}_4)$** ($\mathbb{F}_4 = \mathbb{F}_2[\theta]/(\theta^2 + \theta + 1)$, exact spectrum $\{16^d\}$, categorical — `m2_F4_exact_spectrum_and_categorical`, [L7116](file:///Volumes/Storage/tablarsssssa/Discovered/UniversalMatrixAndPhaseTransition.lean#L7116));
- **$M_3(\mathbb{F}_4)$** (exact spectrum $\{64^d\}$, categorical — `m3_F4_exact_spectrum_and_categorical`, [L7127](file:///Volumes/Storage/tablarsssssa/Discovered/UniversalMatrixAndPhaseTransition.lean#L7127));
- **$M_2(\mathbb{F}_9)$** ($\mathbb{F}_9 = \mathbb{F}_3[\theta]/(\theta^2 - \theta - 1)$, order-$8$ primitive root, exact spectrum $\{81^d\}$, categorical — `m2_F9_exact_spectrum_and_categorical`, [L7138](file:///Volumes/Storage/tablarsssssa/Discovered/UniversalMatrixAndPhaseTransition.lean#L7138));
- **Characteristic-$0$ $M_3(\mathbb{Z}[\sqrt{2}])$** (`m3_ZSqrt2_char0_single_axiom_realization`, [L7183](file:///Volumes/Storage/tablarsssssa/Discovered/UniversalMatrixAndPhaseTransition.lean#L7183)): even though scalar $\mathbb{Z}[\sqrt{2}]$ is blocked under $a \ast b = \tau(a - b)$, the $3 \times 3$ non-commutative matrix algebra $M_3(\mathbb{Z}[\sqrt{2}])$ is single-axiom realizable in characteristic $0$ via `MnUnitSingleAxiom 3 [-2, 1] [[-1, -2, 1]]`!

---

## 3. Part II (Track B): The Complex Radius-$\tfrac{1}{2}$ Phase Transition & Exact Separation Theorem

### 3.1 The Complex Archimedean Radius-$\tfrac{1}{2}$ Obstruction in $R[i]$ (Zero Axioms)

Open Problem 1 of [docs/beyond_torsion_and_commutativity.md](file:///Volumes/Storage/tablarsssssa/docs/beyond_torsion_and_commutativity.md) asked whether the radius-$\tfrac{1}{2}$ contraction barrier for $a \ast b = \tau(a - b)$ extends from real embeddings to **complex** embeddings $|\tau|_{\mathbb{C}} \le \tfrac{1}{2}$—ruling out even totally complex algebraic units with **no real roots at all**.

Rather than introducing Dedekind cuts, Cauchy reals, or square roots, we work completely algebraically over an `OrderedSqRing` ([L7358](file:///Volumes/Storage/tablarsssssa/Discovered/UniversalMatrixAndPhaseTransition.lean#L7358)): a commutative ring $(R, +, \cdot)$ with a cone $P \subseteq R$ containing $0, 1$, closed under $+$ and $\cdot$, and satisfying $x^2 \in P$ for all $x \in R$. On the Gaussian extension $R[i] = R \times R$ with norm $N(a, b) := a^2 + b^2$ (`cNorm`, [L7465](file:///Volumes/Storage/tablarsssssa/Discovered/UniversalMatrixAndPhaseTransition.lean#L7465)), define the closed unit disk by $z \in D_1 \iff 1 - N(z) \in P$ (`cInDisk`, [L7468](file:///Volumes/Storage/tablarsssssa/Discovered/UniversalMatrixAndPhaseTransition.lean#L7468)).

Two classical ring identities—both proved with **literally zero axioms**—replace the triangle inequality and $|\cdot|$ completely:
1. **Brahmagupta–Fibonacci Norm Multiplicativity (`cNorm_mul`, [L7482](file:///Volumes/Storage/tablarsssssa/Discovered/UniversalMatrixAndPhaseTransition.lean#L7482), Zero Axioms):** $N(z \cdot w) = N(z) \cdot N(w)$.
2. **Parallelogram Identity (`cNorm_parallelogram`, [L7516](file:///Volumes/Storage/tablarsssssa/Discovered/UniversalMatrixAndPhaseTransition.lean#L7516), Zero Axioms):** $N(z - w) + N(z + w) = 2 N(z) + 2 N(w)$.

Since $N(z + w) \in P$ (sum of two squares!), whenever $z, w \in D_1$ we immediately obtain (`cSub_norm_le_four`, [L7540](file:///Volumes/Storage/tablarsssssa/Discovered/UniversalMatrixAndPhaseTransition.lean#L7540), Zero Axioms):
$$4 - N(z - w) \;=\; 2(1 - N(z)) + 2(1 - N(w)) + N(z + w) \;\in\; P!$$
Multiplying by $N(\tau) \in P$ via Brahmagupta–Fibonacci gives $N(\tau(z - w)) = N(\tau) N(z - w) \le 4 N(\tau) \le 1$ whenever $1 - 4 N(\tau) \in P$ (i.e., $|\tau|_{\mathbb{C}} \le \tfrac{1}{2}$)!

**Theorem 2.1–2.4 (Complex Archimedean Radius-$\tfrac{1}{2}$ Obstruction, ALL ZERO AXIOMS).** *Let $(R, P)$ be any `OrderedSqRing`, $\tau \in R[i]$ satisfy $1 - 4 N(\tau) \in P$, and set $z \ast w := \tau(z - w)$ on $R[i]$. Then:*
1. *(Unit-Disk Invariance, `complex_archimedean_half_barrier`, [L7574](file:///Volumes/Storage/tablarsssssa/Discovered/UniversalMatrixAndPhaseTransition.lean#L7574)):* Every pure magma term $T$ of any arity and depth maps $D_1^m$ into $D_1$.
2. *(Strict Disk Contraction of Non-Variables, `complex_archimedean_half_barrier_nonvar`, [L7597](file:///Volumes/Storage/tablarsssssa/Discovered/UniversalMatrixAndPhaseTransition.lean#L7597)):* Every non-variable term $T = t_1 \ast t_2$ satisfies $4 N(\tau) - N(\mathrm{eval}(T)) \in P$.
3. *(No Subtraction Term, `complex_archimedean_no_subtraction`, [L7612](file:///Volumes/Storage/tablarsssssa/Discovered/UniversalMatrixAndPhaseTransition.lean#L7612)):* If $-1 \notin P$, **no** binary `MagmaTerm 2` of any depth evaluates to $z - w$ on $R[i]$ (evaluate at $z = 1, w = -1 \in D_1$: $N(2) = 4$, giving $1 - 4 \in P$, hence $-1 = (1 - 4) + 2 \in P$, contradiction!).
4. *(No Negation or Inverse Term, `complex_archimedean_no_neg_or_inv`, [L7649](file:///Volumes/Storage/tablarsssssa/Discovered/UniversalMatrixAndPhaseTransition.lean#L7649)):* If $4 N(\tau) - 1 \notin P$ ($|\tau|_{\mathbb{C}} < \tfrac{1}{2}$) and $\tau \tau^{-1} = 1$ with $0, 1 \notin \{-1, \tau^{-1}\}$, **no** `UnaryInvTerm` of any depth evaluates to $-u$ or $\tau^{-1} u$ on $R[i]$!

### 3.2 Unconditional Impossibility for the Totally Complex Quartic $t^4 + 6t^2 + 1$

To show that the complex barrier strictly strengthens the real barrier, consider the irreducible reciprocal quartic $F(t) = t^4 + 6 t^2 + 1$:
- **Zero Real Roots (`totally_complex_quartic_no_real_roots`, [L7755](file:///Volumes/Storage/tablarsssssa/Discovered/UniversalMatrixAndPhaseTransition.lean#L7755), Zero Axioms):** In *any* `OrderedSqRing` with $-1 \notin P$, $x^4 + 6 x^2 + 1 = 0$ implies $-1 = (x^2)^2 + 6 x^2 \in P$, contradiction! Hence the real barrier of [BeyondTorsionAndCommutativity.lean](file:///Volumes/Storage/tablarsssssa/Discovered/BeyondTorsionAndCommutativity.lean) is completely blind to $t^4 + 6t^2 + 1$.
- **Exact Complex Obstruction in $\mathbb{Z}[\sqrt{2}][i]$ (`totally_complex_quartic_impossibility`, [L7902](file:///Volumes/Storage/tablarsssssa/Discovered/UniversalMatrixAndPhaseTransition.lean#L7902), `[propext]`):** Equipping $\mathbb{Z}[\sqrt{2}]$ with `zSqrt2OrderedSqRing` ([L7775](file:///Volumes/Storage/tablarsssssa/Discovered/UniversalMatrixAndPhaseTransition.lean#L7775)), the purely imaginary unit
  $$\tau \;=\; (\sqrt{2} - 1)\, i, \qquad \tau^{-1} \;=\; -(\sqrt{2} + 1)\, i$$
  satisfies $\tau^4 + 6 \tau^2 + 1 = 0$, $\tau \tau^{-1} = 1$, and $4 N(\tau) = 4(3 - 2\sqrt{2}) = 12 - 8\sqrt{2} < 1$ (since $11^2 = 121 < 128 = 2 \cdot 8^2$). Theorem 2.3–2.4 immediately rules out **every** binary subtraction term and **every** unary negation or inversion term of any depth!

---

### 3.3 The Exact Separation Theorem: Rescuing Silver $\mathbb{Z}[\sqrt{2}]$ and $\mathbb{Z}[\phi^2]$ in Characteristic $0$

Open Problem 2 of [docs/beyond_torsion_and_commutativity.md](file:///Volumes/Storage/tablarsssssa/docs/beyond_torsion_and_commutativity.md) asked whether the radius-$\tfrac{1}{2}$ impossibility of $\mathbb{Z}[\sqrt{2}]$ and $\mathbb{Z}[\phi^2]$ can be bypassed by stepping off the difference-scaled line $A + B = 0$ ($a \ast b = A(a - b)$).

Consider the **affine-unit magma** ($B = -I$, so $A + B = A - I \neq 0$):
$$a \ast b \;=\; A a - b \qquad (\text{with general affine perturbation } a \ast b = A a - b + c).$$
How can we (i) recover a canonical constant zero element $e = 0$, (ii) automatically eliminate the affine shift $c$, and (iii) recover subtraction $a - b$—all inside pure magma syntax?

Look at any single-variable magma tree $T : \mathrm{SingleVarTerm}$ ([L7955](file:///Volumes/Storage/tablarsssssa/Discovered/UniversalMatrixAndPhaseTransition.lean#L7955)) evaluated at $w$ in $a \ast b = A a - b + c$:
$$\mathrm{evalSingleVar}(\ast, w, T) \;=\; P_T(A)\, w + K_T(A)\, c,$$
where the variable polynomial `affineZeroPoly` $P_T(t)$ ([L7966](file:///Volumes/Storage/tablarsssssa/Discovered/UniversalMatrixAndPhaseTransition.lean#L7966)) and shift polynomial `affineShiftPoly` $K_T(t)$ ([L7972](file:///Volumes/Storage/tablarsssssa/Discovered/UniversalMatrixAndPhaseTransition.lean#L7972)) satisfy the simultaneous recursions:
$$P_{\mathrm{var}}(t) = 1,\quad P_{t_1 \ast t_2}(t) = t P_{t_1}(t) - P_{t_2}(t), \qquad K_{\mathrm{var}}(t) = 0,\quad K_{t_1 \ast t_2}(t) = t K_{t_1}(t) - K_{t_2}(t) + 1.$$
Now discover the **universal algebraic identity** linking $P_T$ and $K_T$!

**Theorem 2.5 (Affine Zero-Shift Identity, `affine_zero_shift_identity`, [L8016](file:///Volumes/Storage/tablarsssssa/Discovered/UniversalMatrixAndPhaseTransition.lean#L8016), `[propext]`).** *For **every** single-variable magma tree $T : \mathrm{SingleVarTerm}$, in $\mathbb{Z}[t]$:*
$$(2 - t)\, K_T(t) + P_T(t) \;=\; 1!$$

*Proof (3 lines by structural induction).* Base case: $(2 - t) \cdot 0 + 1 = 1$. Step:
$$(2 - t)(t K_1 - K_2 + 1) + (t P_1 - P_2) \;=\; t\bigl((2 - t) K_1 + P_1\bigr) - \bigl((2 - t) K_2 + P_2\bigr) + (2 - t) \;=\; t \cdot 1 - 1 + (2 - t) \;=\; 1! \quad \square$$

Look at the magic this identity produces! Whenever $P_T(A) = 0$ on an affine magma $a \ast b = A a - b + c$:
1. $e := \mathrm{evalSingleVar}(\ast, w, T) = P_T(A) w + K_T(A) c = K_T(A) c$ is **independent of $w$**;
2. By Theorem 2.5, $(2 - A) K_T(A) c = (I - P_T(A)) c = c$, which rearranges to $(A - I) e + c = e$, i.e., **$e \ast e = e$ automatically**!
3. By Theorem 1.1 (`origin_idemp_automatic_linearity`), shifting the origin to $e$ kills $c$ completely ($a \ast b = A a - b$), so $R(a) = a \ast e = A a$ and $L(b) = e \ast b = -b$!
4. Finally, given any `invT : UnaryInvTerm` whose affine polynomial `affineInvPoly` $Q_{\mathrm{invT}}(t)$ ([L7978](file:///Volumes/Storage/tablarsssssa/Discovered/UniversalMatrixAndPhaseTransition.lean#L7978)) satisfies $Q_{\mathrm{invT}}(A) A = I$, the pure magma term
   $$\mathrm{op}(a, b) \;:=\; \mathrm{evalInv}(\ast, e, a, \mathrm{invT}) \ast b \;=\; A\bigl(Q_{\mathrm{invT}}(A)\, a\bigr) - b \;=\; a - b$$
   recovers group subtraction **with zero torsion** (`AffineUnitSingleAxiom`, [L8124](file:///Volumes/Storage/tablarsssssa/Discovered/UniversalMatrixAndPhaseTransition.lean#L8124))!

**Theorem 2.6 (Universal Affine-Unit Single-Axiom Realization, `affine_unit_universal_realization`, [L8138](file:///Volumes/Storage/tablarsssssa/Discovered/UniversalMatrixAndPhaseTransition.lean#L8138), `[propext]`).** *For any nonempty magma $(X, \ast)$, `zeroT : SingleVarTerm`, `invT : UnaryInvTerm`, and `extraRels : List ZPoly`, `AffineUnitSingleAxiom zeroT invT extraRels star` holds **if and only if** there exist an Abelian group $G$ and $A \in \mathrm{End}(G)$ with $a \ast b = A a - b$, $P_{\mathrm{zeroT}}(A) = 0$, $Q_{\mathrm{invT}}(A) A = I$, and all `extraRels` vanishing!*

Now behold two **tiny, zero-extra-relation** instantiations that rescue BOTH obstructed rings in characteristic $0$:

| Rescued Ring | Minimal Poly $F(t)$ | `zeroT` ($P(t) = -F(t)$) | `invT` ($Q(t) \equiv t^{-1} \bmod F$) | `extraRels` | Lean Theorem |
|---|---|---|---|---|---|
| **Silver $\mathbb{Z}[\sqrt{2}]$** ($\delta = 1 + \sqrt{2}$) | $t^2 - 2t - 1$ | $w \ast ((w \ast w) \ast w)$ (3 ops!) | $a \ast ((a \ast a) \ast (a \ast a))$ (4 ops!) | **`[]`** (**none!**) | `silver_ZSqrt2_char0_rescue` ([L8363](file:///Volumes/Storage/tablarsssssa/Discovered/UniversalMatrixAndPhaseTransition.lean#L8363)) |
| **$\mathbb{Z}[\phi^2]$** ($\phi^2 = \frac{3 + \sqrt{5}}{2}$) | $t^2 - 3t + 1$ | $w \ast ((w \ast w) \ast (w \ast w))$ (4 ops!) | $a \ast (((a \ast a) \ast a) \ast (a \ast ((e \ast a) \ast a)))$ (7 ops!) | **`[]`** (**none!**) | `goldenSq_ZPhi2_char0_rescue` ([L8419](file:///Volumes/Storage/tablarsssssa/Discovered/UniversalMatrixAndPhaseTransition.lean#L8419)) |

- For **Silver $\mathbb{Z}[\sqrt{2}]$**, `silverZeroT` ([L8328](file:///Volumes/Storage/tablarsssssa/Discovered/UniversalMatrixAndPhaseTransition.lean#L8328)) has $P(t) = -t^2 + 2t + 1 = -(t^2 - 2t - 1)$ directly, and `silverInvT` ([L8331](file:///Volumes/Storage/tablarsssssa/Discovered/UniversalMatrixAndPhaseTransition.lean#L8331)) has $Q(t) = -t^2 + 3t - 1$ with $t Q(t) - 1 = (1 - t)(t^2 - 2t - 1)$!
- For **$\mathbb{Z}[\phi^2]$**, `goldenSqZeroT` ([L8334](file:///Volumes/Storage/tablarsssssa/Discovered/UniversalMatrixAndPhaseTransition.lean#L8334)) has $P(t) = -t^2 + 3t - 1 = -(t^2 - 3t + 1)$ directly, and `goldenSqInvT` ([L8338](file:///Volumes/Storage/tablarsssssa/Discovered/UniversalMatrixAndPhaseTransition.lean#L8338)) has $Q(t) = -t^3 + t^2 + 4t + 1$ with $t Q(t) - 1 = -(t^2 + 2t + 1)(t^2 - 3t + 1)$!

Putting the difference-magma impossibility theorems of [BeyondTorsionAndCommutativity.lean](file:///Volumes/Storage/tablarsssssa/Discovered/BeyondTorsionAndCommutativity.lean) side by side with our new affine-unit rescues proves the exact boundary:

**Theorem 2.7 (The Exact Separation Theorem, `difference_vs_affine_separation`, [L8481](file:///Volumes/Storage/tablarsssssa/Discovered/UniversalMatrixAndPhaseTransition.lean#L8481), `[propext]`).** *For BOTH Silver $\mathbb{Z}[\sqrt{2}]$ and $\mathbb{Z}[\phi^2]$:*
1. *Under $a \ast b = \tau(a - b)$ ($A + B = 0$), subtraction is unconditionally impossible by any `MagmaTerm 2` of any depth;*
2. *Under $a \ast b = A a - b$ ($B = -I$), BOTH rings are single-axiom realizable in characteristic $0$ with `extraRels = []`!*

---

## 4. Lean 4 Formalization & 100% Kernel Purity Audit

All results in this paper are formalized in [Discovered/UniversalMatrixAndPhaseTransition.lean](file:///Volumes/Storage/tablarsssssa/Discovered/UniversalMatrixAndPhaseTransition.lean) (8,670 lines), imported into [Discovered.lean](file:///Volumes/Storage/tablarsssssa/Discovered.lean), and machine-checked under:

- `lake env lean -DwarningAsError=true Discovered/UniversalMatrixAndPhaseTransition.lean` (**0 errors, 0 warnings**),
- `lake build --wfail` (**86/86 build jobs succeeded, 0 warnings**),
- `lake exe tabularasa test` (**all 14 soundness & regression test groups passed**),
- Static purity audit: **0** occurrences of `sorry`, `admit`, `native_decide`, `Classical.choice`, `Quot.sound`, `Lean.ofReduceBool`, `maxHeartbeats`, `maxRecDepth`, `omega`, `funext`, user `axiom`, or `import Mathlib`,
- **100% `#guard_msgs in #print axioms` coverage** across all **82 public theorems** ([L8505–L8668](file:///Volumes/Storage/tablarsssssa/Discovered/UniversalMatrixAndPhaseTransition.lean#L8505-L8668)): **53 depend on literally ZERO axioms (`[]`)** and **29 depend ONLY on `[propext]`**.

### Complete Index of Flagship Public Theorems

| Part | Line | Lean Theorem | Mathematical Result | Axioms |
|---|---:|---|---|---|
| I | [L68](file:///Volumes/Storage/tablarsssssa/Discovered/UniversalMatrixAndPhaseTransition.lean#L68) | `origin_idemp_automatic_linearity` | Any idempotent $e \ast e = e$ kills the affine constant term in $G.\mathrm{shiftOrigin}(e)$ | **ZERO** |
| I | [L1033](file:///Volumes/Storage/tablarsssssa/Discovered/UniversalMatrixAndPhaseTransition.lean#L1033) | `finField_vec_iso_and_card` | Constructive greedy basis: every finite $K$-vector space on $\mathrm{Fin}\, m$ is $\cong \mathrm{Fin}(q^d)$ | `[propext]` |
| I | [L1191](file:///Volumes/Storage/tablarsssssa/Discovered/UniversalMatrixAndPhaseTransition.lean#L1191) | `finVecSpace_of_prime_exp` | Every exponent-$p$ Abelian group is a `FinVecSpace` over `finFieldPrime p` | `[propext]` |
| I | [L1324](file:///Volumes/Storage/tablarsssssa/Discovered/UniversalMatrixAndPhaseTransition.lean#L1324) | `m2_F2_quasigroup_no_constant_term` | No constant magma term exists on any non-medial affine quasigroup over $\mathbb{F}_2^2$ | `[propext]` |
| I | [L1459](file:///Volumes/Storage/tablarsssssa/Discovered/UniversalMatrixAndPhaseTransition.lean#L1459) | `m2Z_universal_single_axiom_realization` | Universal $M_2(\mathbb{Z})$ single-axiom biconditional (all chars, 3-op subtraction) | `[propext]` |
| I | [L1638](file:///Volumes/Storage/tablarsssssa/Discovered/UniversalMatrixAndPhaseTransition.lean#L1638) | `m2Z_matrix_units_from_AB` | All 16 matrix-unit equations $E_{ij} E_{kl} = \delta_{jk} E_{il}$ from $A^2 = 0, B^2 = -I, AB + BA = I$ | **ZERO** |
| I | [L1691](file:///Volumes/Storage/tablarsssssa/Discovered/UniversalMatrixAndPhaseTransition.lean#L1691) | `m2Z_char0_noncomm_nonmedial` | Characteristic-$0$ infinite non-commutative, non-medial $M_2(\mathbb{Z})$ witness | `[propext]` |
| I | [L1724](file:///Volumes/Storage/tablarsssssa/Discovered/UniversalMatrixAndPhaseTransition.lean#L1724) | `m2_F2_order4_noncomm_nonmedial` | Order-$4$ non-commutative, non-medial $M_2(\mathbb{F}_2)$ witness | `[propext]` |
| I | [L1989](file:///Volumes/Storage/tablarsssssa/Discovered/UniversalMatrixAndPhaseTransition.lean#L1989) | `mnZ_universal_single_axiom_realization` | Universal $M_n(\mathbb{Z})$ single-axiom biconditional for every $n \ge 3$ (all chars) | `[propext]` |
| I | [L2350](file:///Volumes/Storage/tablarsssssa/Discovered/UniversalMatrixAndPhaseTransition.lean#L2350) | `mnZ_matrix_units_from_AB` | All $n^4$ matrix-unit equations $E_{ij} E_{kl} = \delta_{jk} E_{il}$ for every $n \ge 3$ | `[propext]` |
| I | [L2532](file:///Volumes/Storage/tablarsssssa/Discovered/UniversalMatrixAndPhaseTransition.lean#L2532) | `all_MnZ_char0_witness` | Char-$0$ non-commutative, non-medial `AllMnSingleAxiom n []` witness for all $n \ge 2$ | `[propext]` |
| I | [L3308](file:///Volumes/Storage/tablarsssssa/Discovered/UniversalMatrixAndPhaseTransition.lean#L3308) | `morita_Mn_FinField_iso_and_card` | Constructive Morita equivalence: every finite $M_n(\mathbb{F}_q)$-module is $\cong (\mathbb{F}_q^d)^n$ ($m = q^{nd}$) | `[propext]` |
| I | [L4026](file:///Volumes/Storage/tablarsssssa/Discovered/UniversalMatrixAndPhaseTransition.lean#L4026) | `all_Mn_Fp_exact_spectrum_and_categorical` | Exact spectrum $\{p^{nd}\}$ & unconditional finite categoricity for **every** $M_n(\mathbb{F}_p)$ | `[propext]` |
| I | [L4628](file:///Volumes/Storage/tablarsssssa/Discovered/UniversalMatrixAndPhaseTransition.lean#L4628) | `m2Unit_universal_realization` | Universal $M_2(R)$ single-axiom biconditional for any central unit $T^m = I$ | `[propext]` |
| I | [L4937](file:///Volumes/Storage/tablarsssssa/Discovered/UniversalMatrixAndPhaseTransition.lean#L4937) | `m2Unit_matrix_units_from_AB` | All 16 $M_2(R)$ matrix-unit equations + automatic centrality of $T = AB + BA$ | `[propext]` |
| I | [L5264](file:///Volumes/Storage/tablarsssssa/Discovered/UniversalMatrixAndPhaseTransition.lean#L5264) | `mnUnit_universal_realization` | Universal $M_n(R)$ single-axiom biconditional for any $n \ge 3$ & unit $Q(T) \cdot T = I$ | `[propext]` |
| I | [L5579](file:///Volumes/Storage/tablarsssssa/Discovered/UniversalMatrixAndPhaseTransition.lean#L5579) | `mnUnit_matrix_units_from_AB` | All $n^4$ $M_n(R)$ matrix-unit equations + automatic centrality of $T$ | `[propext]` |
| I | [L6268](file:///Volumes/Storage/tablarsssssa/Discovered/UniversalMatrixAndPhaseTransition.lean#L6268) | `artin_wedderburn_exact_spectrum_and_categorical` | Exact spectrum $\{q^{nd}\}$ & finite categoricity for **every** Artin–Wedderburn $M_n(\mathbb{F}_q)$ | `[propext]` |
| I | [L7116](file:///Volumes/Storage/tablarsssssa/Discovered/UniversalMatrixAndPhaseTransition.lean#L7116) | `m2_F4_exact_spectrum_and_categorical` | Concrete $M_2(\mathbb{F}_4)$ exact spectrum $\{16^d\}$ & finite categoricity | `[propext]` |
| I | [L7127](file:///Volumes/Storage/tablarsssssa/Discovered/UniversalMatrixAndPhaseTransition.lean#L7127) | `m3_F4_exact_spectrum_and_categorical` | Concrete $M_3(\mathbb{F}_4)$ exact spectrum $\{64^d\}$ & finite categoricity | `[propext]` |
| I | [L7138](file:///Volumes/Storage/tablarsssssa/Discovered/UniversalMatrixAndPhaseTransition.lean#L7138) | `m2_F9_exact_spectrum_and_categorical` | Concrete $M_2(\mathbb{F}_9)$ exact spectrum $\{81^d\}$ & finite categoricity | `[propext]` |
| I | [L7183](file:///Volumes/Storage/tablarsssssa/Discovered/UniversalMatrixAndPhaseTransition.lean#L7183) | `m3_ZSqrt2_char0_single_axiom_realization` | Char-$0$ infinite non-commutative, non-medial $M_3(\mathbb{Z}[\sqrt{2}])$ single-axiom witness | `[propext]` |
| II | [L7482](file:///Volumes/Storage/tablarsssssa/Discovered/UniversalMatrixAndPhaseTransition.lean#L7482) | `OrderedSqRing.cNorm_mul` | Brahmagupta–Fibonacci norm multiplicativity $N(zw) = N(z) N(w)$ in $R[i]$ | **ZERO** |
| II | [L7516](file:///Volumes/Storage/tablarsssssa/Discovered/UniversalMatrixAndPhaseTransition.lean#L7516) | `OrderedSqRing.cNorm_parallelogram` | Parallelogram identity $N(z-w) + N(z+w) = 2 N(z) + 2 N(w)$ in $R[i]$ | **ZERO** |
| II | [L7574](file:///Volumes/Storage/tablarsssssa/Discovered/UniversalMatrixAndPhaseTransition.lean#L7574) | `complex_archimedean_half_barrier` | Complex unit-disk invariance under $4 N(\tau) \le 1$ ($|\tau|_{\mathbb{C}} \le \tfrac{1}{2}$) | **ZERO** |
| II | [L7597](file:///Volumes/Storage/tablarsssssa/Discovered/UniversalMatrixAndPhaseTransition.lean#L7597) | `complex_archimedean_half_barrier_nonvar` | Strict disk contraction $N(\mathrm{eval}(T)) \le 4 N(\tau)$ for non-variable terms | **ZERO** |
| II | [L7612](file:///Volumes/Storage/tablarsssssa/Discovered/UniversalMatrixAndPhaseTransition.lean#L7612) | `complex_archimedean_no_subtraction` | No binary magma term expresses $z - w$ in $R[i]$ when $4 N(\tau) \le 1$ | **ZERO** |
| II | [L7649](file:///Volumes/Storage/tablarsssssa/Discovered/UniversalMatrixAndPhaseTransition.lean#L7649) | `complex_archimedean_no_neg_or_inv` | No unary term expresses $-u$ or $\tau^{-1} u$ in $R[i]$ when $4 N(\tau) < 1$ | **ZERO** |
| II | [L7755](file:///Volumes/Storage/tablarsssssa/Discovered/UniversalMatrixAndPhaseTransition.lean#L7755) | `totally_complex_quartic_no_real_roots` | $t^4 + 6t^2 + 1$ has zero roots in any `OrderedSqRing` with $-1 \notin P$ | **ZERO** |
| II | [L7902](file:///Volumes/Storage/tablarsssssa/Discovered/UniversalMatrixAndPhaseTransition.lean#L7902) | `totally_complex_quartic_impossibility` | Unconditional complex obstruction for $t^4 + 6t^2 + 1$ in $\mathbb{Z}[\sqrt{2}][i]$ | `[propext]` |
| II | [L8016](file:///Volumes/Storage/tablarsssssa/Discovered/UniversalMatrixAndPhaseTransition.lean#L8016) | `affine_zero_shift_identity` | Universal identity $(2 - t) K_T(t) + P_T(t) = 1$ for every `SingleVarTerm` | `[propext]` |
| II | [L8138](file:///Volumes/Storage/tablarsssssa/Discovered/UniversalMatrixAndPhaseTransition.lean#L8138) | `affine_unit_universal_realization` | Universal affine-unit ($a \ast b = A a - b$) single-axiom realization biconditional | `[propext]` |
| II | [L8363](file:///Volumes/Storage/tablarsssssa/Discovered/UniversalMatrixAndPhaseTransition.lean#L8363) | `silver_ZSqrt2_char0_rescue` | Char-$0$ single-axiom rescue of Silver $\mathbb{Z}[\sqrt{2}]$ with `extraRels = []` | `[propext]` |
| II | [L8419](file:///Volumes/Storage/tablarsssssa/Discovered/UniversalMatrixAndPhaseTransition.lean#L8419) | `goldenSq_ZPhi2_char0_rescue` | Char-$0$ single-axiom rescue of $\mathbb{Z}[\phi^2]$ with `extraRels = []` | `[propext]` |
| II | [L8481](file:///Volumes/Storage/tablarsssssa/Discovered/UniversalMatrixAndPhaseTransition.lean#L8481) | `difference_vs_affine_separation` | Exact Separation Theorem: difference magma impossible vs. affine-unit rescue | `[propext]` |

*(The remaining 47 public theorems are standalone `MagmaIso`, `FinField`, `FinVecSpace`, `OrderedSqRing`, and canonical realization helper theorems—44 literal zero-axiom and 3 `[propext]`-only—all individually guarded in Part III, [L8505–L8668](file:///Volumes/Storage/tablarsssssa/Discovered/UniversalMatrixAndPhaseTransition.lean#L8505-L8668).)*

---

## 5. Open Problems & Next Frontiers

1. **Sufficiency of the Complex Radius-$\tfrac{1}{2}$ Threshold:** Theorem 2.1–2.4 shows that every complex embedding $\sigma : \mathbb{Q}(\alpha) \hookrightarrow \mathbb{C}$ must satisfy $|\sigma(\alpha)| > \tfrac{1}{2}$ for a difference-scaled magma $a \ast b = \alpha(a - b)$ to admit a `UnaryInvTerm`. Conversely, does $|\sigma(\alpha)| > \tfrac{1}{2}$ for *all* complex embeddings (together with $\alpha \in \mathcal{O}_K^\times$) suffice for the existence of a `UnaryInvTerm`, making $|\sigma(\alpha)| = \tfrac{1}{2}$ an *exact* necessary-and-sufficient phase boundary?
2. **Universal Single-Axiom Realization of *All* Finite-Dimensional Semisimple Algebras (Full Artin–Wedderburn Products) and Arbitrary Number-Field Orders:** We have now realized every simple factor $M_n(\mathbb{F}_q)$ (and $M_n(\mathbb{Z})$, $M_3(\mathbb{Z}[\sqrt{2}])$), and rescued both Silver $\mathbb{Z}[\sqrt{2}]$ and $\mathbb{Z}[\phi^2]$ via $a \ast b = A a - b$. Does every algebraic unit $\alpha \in \mathcal{O}_K^\times$ admit a single-axiom realization via $a \ast b = A a - b$—or is there an analogous complex/real contraction barrier around the shifted fixed point $t = 2$ (where $2 - t = 0$ in Theorem 2.5)?
3. **Division Algebras and Quaternion Orders ($\mathbb{H}_{\mathbb{Z}}$):** Over a division ring of characteristic $0$, $(A + B)^2 = 0$ forces $A + B = 0$ (commutativity!). Can the general idempotent origin-shift lemma (`origin_idemp_automatic_linearity`, Theorem 1.1) combined with a *non-nilpotent* canonical idempotent term realize the Hurwitz quaternion order $\mathbb{H}_{\mathbb{Z}}$ or arbitrary central simple algebras $M_n(D)$ by a single pure-magma identity?
4. **Minimizing Variable & Operation Complexity for Matrix Algebras:** Our unified compiler guarantees single-axiom realization and exact categoricity for every $M_n(\mathbb{F}_q)$, with $M_2(\mathbb{Z})$ already down to a 3-operation subtraction term `(e * a) * (a * b)`. What is the minimum variable count and minimum operation count of a single pure-magma axiom realizing $M_2(\mathbb{F}_2)$ (order 4) or $M_n(\mathbb{F}_p)$?

---

## References

- **E. Artin (1927).** *Zur Theorie der hyperkomplexen Zahlen.* Abh. Math. Sem. Univ. Hamburg **5**, 251–260.
- **R. H. Bruck (1944).** *Some results in the theory of quasigroups.* Trans. Amer. Math. Soc. **55**, 19–52.
- **G. Higman and B. H. Neumann (1952).** *Groups as groupoids with one law.* Publ. Math. Debrecen **2**, 215–221.
- **K. Morita (1958).** *Duality for modules and its applications to the theory of rings with minimum condition.* Sci. Rep. Tokyo Kyoiku Daigaku **6**, 83–142.
- **D. C. Murdoch (1941).** *Structure of abelian quasi-groups.* Trans. Amer. Math. Soc. **49**, 392–409.
- **A. Tarski (1938).** *Ein Beitrag zur Axiomatik der Abelschen Gruppen.* Fund. Math. **30**, 253–256.
- **K. Toyoda (1941).** *On axioms of linear functions.* Proc. Imp. Acad. Tokyo **17**, 221–227.
- **J. H. M. Wedderburn (1908).** *On hypercomplex numbers.* Proc. London Math. Soc. **6**, 77–118.
- **Companion Work (this repository):** [docs/beyond_torsion_and_commutativity.md](file:///Volumes/Storage/tablarsssssa/docs/beyond_torsion_and_commutativity.md), [docs/universal_magma_realization_theorem.md](file:///Volumes/Storage/tablarsssssa/docs/universal_magma_realization_theorem.md), [docs/plastic_modular_magma_theorem.md](file:///Volumes/Storage/tablarsssssa/docs/plastic_modular_magma_theorem.md), [docs/fermat_mersenne_magma_spectrum.md](file:///Volumes/Storage/tablarsssssa/docs/fermat_mersenne_magma_spectrum.md).

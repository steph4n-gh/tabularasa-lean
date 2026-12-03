# Beyond Torsion and Commutativity: Single-Axiom Pure-Magma Realizations of Characteristic-Zero Algebraic Unit Rings, Clifford Algebras, and Simple Matrix Algebras

## Abstract

In our companion paper ([docs/universal_magma_realization_theorem.md](file:///Volumes/Storage/tablarsssssa/docs/universal_magma_realization_theorem.md)), we proved that a single linear-size pure-magma identity $E_{k;\, F_1, \dots, F_r}$ realizes the module category of every quotient ring $\mathbb{Z}[t]/(t^k - (-1)^{k-1}, F_1, \dots, F_r)$. Every model of that compiler, however, remained constrained by two classical algebraic barriers:

1. **The Torsion Barrier:** Recovering group subtraction from iterated multiplication enforced a finite-order torsion law $A^k = \pm I$, restricting characteristic-$0$ realizations to cyclotomic rings $\mathbb{Z}[\zeta_n]$ and excluding infinite-order algebraic units such as the golden ratio $\phi$, plastic constant $\rho$, supergolden ratio $\psi$, or non-solvable characteristic-$0$ $S_5$ quintic units.
2. **The Commutativity & Mediality Barrier:** Under Toyoda–Bruck–Murdoch theory, every difference-scaled ($A + B = 0$) or idempotent ($A + B = I$) affine magma $x \ast y = A x + B y + c$ forces $A \circ B = B \circ A$ and mediality $(a \ast b) \ast (c \ast d) = (a \ast c) \ast (b \ast d)$, confining all realizations to modules over *commutative* rings.

We demolish both barriers simultaneously. Through a constructive **Master Abelian Fusion Engine** built on a 6-line zero-axiom reduction of the 5-operation twisted Tarski law $T_{uu,2}$, we establish three main bodies of results—**every single theorem** completely formalized and machine-checked in standalone, zero-Mathlib Lean 4 ([Discovered/BeyondTorsionAndCommutativity.lean](file:///Volumes/Storage/tablarsssssa/Discovered/BeyondTorsionAndCommutativity.lean), 5,652 lines, **87/87 public theorems** audited via `#guard_msgs in #print axioms`: **58 literal zero-axiom**, **29 `[propext]`-only**, zero `Classical.choice`, zero `Quot.sound`, zero `sorry`, zero `native_decide`):

1. **Part I — Master Abelian Fusion Engine (Zero Axioms).** We prove `tuu2_to_tarski` in 6 elementary equational steps and establish `master_abelian_fusion`: over *arbitrary* (finite or infinite) sets, one universal identity fuses Tarski's Abelian-group subtraction law with any finite list of syntactically-specializing equational defects (`foldDefects_iff`), with zero torsion hypothesis.
2. **Part II (Track 1) — Breaking the Torsion Barrier & the Archimedean Radius-$\tfrac{1}{2}$ Obstruction.**
   - **Torsion-Free Universal Single-Axiom Realization (`torsion_free_universal_realization`):** Compiling any binary unary-inversion term `invT` (evaluating to $Q(A)(u)$ in $x \ast y = A(x - y)$) and any finite list of integer polynomials `extraRels` yields a single pure-magma identity characterizing all modules over $\mathbb{Z}[t]/(t Q(t) - 1, \text{extraRels})$ with **zero torsion relation $A^k = I$**.
   - **Four Flagship Characteristic-$0$ Infinite-Order Witnesses:** We prove explicit characteristic-$0$, infinite-order single-axiom realizations for the **Supergolden** ring $\mathbb{Z}[\psi] = \mathbb{Z}[t]/(t^3 - t^2 - 1)$ (`supergolden_char0_infinite_order`, with `extraRels = []` and a 2-operation inversion term $(u \ast e) \ast u$), the **Plastic** ring $\mathbb{Z}[\rho] = \mathbb{Z}[t]/(t^3 - t - 1)$ (`plastic_char0_infinite_order`), the **Golden** ring $\mathbb{Z}[\phi] = \mathbb{Z}[t]/(t^2 - t - 1)$ (`golden_char0_infinite_order`, resolving Open Problem 1 of our companion paper), and the **non-solvable $S_5$ quintic** ring $\mathbb{Z}[t]/(t^5 - t - 1)$ (`quintic_S5_char0_infinite_order`).
   - **The Archimedean Radius-$\tfrac{1}{2}$ Obstruction (`archimedean_half_barrier`, `archimedean_no_subtraction`, `archimedean_no_neg_or_inv`, Zero Axioms):** In any commutative ring equipped with a positive cone (`PositiveConeRing`), if a real-embedded conjugate $\tau$ satisfies $|\tau| \le \tfrac{1}{2}$, then every pure magma term over $x \ast y = \tau(x - y)$ maps $[-1, 1]^m$ into $[-1, 1]$ and cannot express subtraction $x - y$; when $|\tau| < \tfrac{1}{2}$, no unary term can express $-u$ or $\tau^{-1} u$. We instantiate this via pure integer arithmetic to prove unconditional impossibility for the **Silver ratio** $\mathbb{Z}[\sqrt{2}]$ (`silver_ZSqrt2_impossibility`, $\tau = 1 - \sqrt{2}$, $2|\tau| = 2(\sqrt{2} - 1) < 1$) and **$\mathbb{Z}[\phi^2]$** (`goldenSq_ZPhi2_impossibility`, $\tau = 2 - \phi$, $2|\tau| = 3 - \sqrt{5} < 1$).
3. **Part III (Track 2) — Escaping Commutativity & Mediality: Clifford Algebras, $M_2(\mathbb{F}_p)$, and $M_3(\mathbb{F}_2) / \mathrm{PSL}_2(\mathbb{F}_7)$.**
   - **Structural Obstruction & Nilpotent-Diagonal Liberation (Zero Axioms):** We prove that both $A + B = 0$ and $A + B = I$ force $AB = BA$ and mediality (`affine_commutativity_obstruction`). Breaking out requires a *non-scalar* diagonal $N := A + B$; when $N^2 = 0$, the **Origin-$e$ Automatic Linearity Lemma** (`origin_e_automatic_linearity`) proves that $e := (w \ast w) \ast (w \ast w)$ is a canonical constant idempotent in **every** characteristic, and shifting the origin to $e$ automatically annihilates the affine constant term ($x \ast y = A_e x + B_e y$).
   - **Clifford / Split-Quaternion Single-Axiom Realization (`clifford_cl11_single_axiom_realization`):** Defining $\mathrm{op}(a, b) := (b \ast e) \ast (e \ast a)$ automatically forces $A^2 = -I$, $B^2 = +I$, and $e = 0$, giving an exact biconditional over all sets for left $\mathrm{Cl}_{1,1}(\mathbb{Z})$-modules (`AB + BA = 0`) and arbitrary non-commutative quotients. We prove a characteristic-$0$ infinite non-commutative, non-medial witness (`cl11_char0_noncomm_nonmedial`), full realization and explicit 4-matrix-unit span of **$M_2(\mathbb{F}_p)$ for every odd prime $p$** (`m2_Fp_realization_and_full_span`, concrete order-$9$ $M_2(\mathbb{F}_3)$ and order-$25$ $M_2(\mathbb{F}_5)$ witnesses), and—via a constructive zero-`Quot.sound` prime-exponent group cardinality theorem (`abGroup_prime_exp_card`)—the **exact finite spectrum $\{p^{2d} : d \ge 0\}$** (`cl11_mod_prime_exact_spectrum`).
   - **Characteristic-$2$ Nilpotent-Diagonal Compiler, $M_3(\mathbb{F}_2)$, and the Klein Simple Group (`nilp_char2_single_axiom_realization`, `m3f2_order8_noncomm_nonmedial_and_full_span`, `m3f2_exact_spectrum`):** Setting $\mathrm{op}(a, b) := R^{k-1}(a) \ast L^{m-1}(b)$ automatically enforces $A^k = I$, $B^m = I$, and $e = 0$ in characteristic $2$. Specializing to $(k, m) = (3, 7)$ with two explicit matrices $A, B \in \mathrm{GL}_3(\mathbb{F}_2)$ satisfying $A + B = E_{12}$ yields **one single pure-magma identity `M3F2SingleAxiom`** whose order-$8$ model is non-commutative and non-medial, spans **all $512$ matrices of $M_3(\mathbb{F}_2)$** via 9 explicit word sums $E_{ij}$ (with $E_{11} + E_{22} + E_{33} = I$ identically in every char-$2$ algebra), satisfies the exact **Hurwitz $(2, 3, 7)$ generating relations** ($A^3 = I$, $B^7 = I$, $(A^2 B)^2 = I$, $A(A^2 B) = B$) of the Klein simple group $\mathrm{GL}_3(\mathbb{F}_2) \cong \mathrm{PSL}_2(\mathbb{F}_7)$ of order $168$, and has **exact finite spectrum $\{8^d : d \ge 0\}$**.

---

## 1. Introduction: Two Classical Barriers in Single-Axiom Magma Realization

Single-axiom bases for Abelian groups date back to Tarski (1938) and Higman–Neumann (1952), who showed that the single binary operation of subtraction $x \circ y = x - y$ can be axiomatized by one identity. In our companion paper ([docs/universal_magma_realization_theorem.md](file:///Volumes/Storage/tablarsssssa/docs/universal_magma_realization_theorem.md)), we extended this paradigm to a universal linear-size compiler $E_{k;\, F_1, \dots, F_r}$ realizing $R\text{-}\mathbf{Mod}$ for every commutative quotient $R = \mathbb{Z}[t]/(t^k - (-1)^{k-1}, F_1, \dots, F_r)$, complete with sharp variable-count bounds, finite spectra, finite categoricity, and non-solvable $A_5$/$S_5$ finite quotients.

Yet two deep structural walls bounded that entire theory:

1. **Why every prior characteristic-$0$ realization had finite-order $A$:** To recover group addition and subtraction inside a difference-scaled magma $x \ast y = A(x - y)$, the universal compiler inverted $A$ via iterated left-multiplication $\ell_0^{k-1}(u) = (-1)^{k-1} A^{k-1} u = A^{-1} u$, which hardwired the torsion relation $A^k = (-1)^{k-1} I$. Consequently, in characteristic $0$, $A$ could only act as a root of unity $\zeta_n$—leaving open (Open Problem 1 of [docs/universal_magma_realization_theorem.md](file:///Volumes/Storage/tablarsssssa/docs/universal_magma_realization_theorem.md)) whether *any* single pure-magma identity realizes a characteristic-$0$ number-field ring generated by an infinite-order unit such as $\mathbb{Z}[\phi]$ or $\mathbb{Z}[\rho]$.
2. **Why every prior realization was commutative and medial:** In an affine magma $x \ast y = A x + B y + c$ over an Abelian group, the classical choices $B = -A$ (difference-scaled) and $B = I - A$ (idempotent) both express $B$ as a polynomial in $A$, forcing $AB = BA$ and mediality. Escaping into genuinely non-commutative algebras—such as Clifford algebras $\mathrm{Cl}_{1,1}(\mathbb{Z})$ or full matrix algebras $M_n(\mathbb{F}_q)$—requires breaking both $A + B = 0$ and $A + B = I$ while still recovering a canonical zero element $e$ and a subtraction operation $\mathrm{op}(a, b) = a - b$ inside pure magma syntax.

This paper resolves both problems through a unified algebraic architecture:

- **One universal equational substrate (Part I):** Rather than rebuilding Tarski-style cancellation proofs from scratch for each new magma law, we isolate the **Master Abelian Fusion Theorem** (`master_abelian_fusion`), which compiles Tarski's subtraction law plus *any* finite list of syntactically-specializing equational defects into a single binary identity over arbitrary sets.
- **Inverting infinite-order units by pure magma terms (Part II / Track 1):** In $x \ast y = A(x - y)$, any unary binary tree $T(u, e)$ evaluates to $Q(A)(u)$ for an explicit integer polynomial $Q(t) \in \mathbb{Z}[t]$ with $Q(0) = 0$. Whenever an algebraic unit $\alpha$ satisfies a polynomial identity $t Q(t) - 1 = K(t) F(t)$, the *magma term* $\mathrm{op}(a, b) := T(a \ast b, e)$ directly equals $Q(A)(A(a - b)) = a - b$—recovering group subtraction with **zero torsion**! Equally remarkably, this mechanism encounters a sharp analytic phase boundary: if any real-embedded conjugate $\tau$ of $\alpha$ lies inside the closed interval $[-\tfrac{1}{2}, \tfrac{1}{2}]$, every pure magma term over $x \ast y = \tau(x - y)$ contracts $[-1, 1]^m$ back into $[-1, 1]$, making subtraction—and for $|\tau| < \tfrac{1}{2}$, negation and $\tau^{-1}$—provably unexpressible at **any** term depth!
- **Nilpotent-diagonal automatic linearity (Part III / Track 2):** Replacing the scalar diagonal $A + B \in \{0, I\}$ by a **nilpotent diagonal** $(A + B)^2 = 0$ allows $A$ and $B$ to be non-commuting invertible operators while still making the double-square $e := (w \ast w) \ast (w \ast w)$ a constant idempotent in **every** characteristic. Shifting the group origin to $e$ automatically eliminates the affine constant term $c$, unlocking both the characteristic-$0$ / odd-prime Clifford algebra $\mathrm{Cl}_{1,1}$ (yielding $M_2(\mathbb{F}_p)$ for every odd prime $p$ with exact spectrum $\{p^{2d}\}$) and a general characteristic-$2$ nilpotent-diagonal compiler whose $(3, 7)$ instance realizes the simple matrix algebra $M_3(\mathbb{F}_2)$ and the Klein simple group $\mathrm{GL}_3(\mathbb{F}_2) \cong \mathrm{PSL}_2(\mathbb{F}_7)$ with exact spectrum $\{8^d\}$.

---

## 2. Part I: The Master Abelian Fusion Engine

### 2.1 The 6-Line Zero-Axiom Reduction `T_uu_2 → Tarski`

Tarski's single axiom (`TarskiLaw`, [L208](file:///Volumes/Storage/tablarsssssa/Discovered/BeyondTorsionAndCommutativity.lean#L208)) for an Abelian group in subtraction form $\mathrm{op}(a, b) = a - b$ is the 3-variable identity
$$\forall x, y, z \in X, \qquad \mathrm{op}\bigl(x,\; \mathrm{op}(y,\; \mathrm{op}(z,\; \mathrm{op}(x, y)))\bigr) \;=\; z.$$
Constructively (`tarskiToAbGroup`, [L263](file:///Volumes/Storage/tablarsssssa/Discovered/BeyondTorsionAndCommutativity.lean#L263)), any model of `TarskiLaw` with a basepoint $w_0$ carries an Abelian group structure $G$ with $0 := \mathrm{op}(w_0, w_0)$, $-a := \mathrm{op}(0, a)$, $a + b := \mathrm{op}(a, \mathrm{op}(0, b))$, and $\mathrm{op}(a, b) = a - b$, with zero axioms (`abGroup_to_tarski`, [L321](file:///Volumes/Storage/tablarsssssa/Discovered/BeyondTorsionAndCommutativity.lean#L321)).

To inject arbitrary equational defects without disturbing Tarski's cancellation, consider the 5-operation twisted Tarski identity `Tuu2Law` ([L342](file:///Volumes/Storage/tablarsssssa/Discovered/BeyondTorsionAndCommutativity.lean#L342)):
$$\forall x, y, z, u \in X, \qquad \mathrm{op}\Bigl(x,\; \mathrm{op}\bigl(y,\; \mathrm{op}(\mathrm{op}(z, \mathrm{op}(u, u)),\; \mathrm{op}(x, y))\bigr)\Bigr) \;=\; z.$$

**Theorem 1.1 (`tuu2_to_tarski`, [L348](file:///Volumes/Storage/tablarsssssa/Discovered/BeyondTorsionAndCommutativity.lean#L348), Zero Axioms).** *On every set $X$ (finite or infinite), `Tuu2Law op` implies `TarskiLaw op`.*

*Proof (6 lines).* Fix $c, a \in X$ and set $e := \mathrm{op}(a, a)$, $c' := \mathrm{op}(c, e)$, $e' := \mathrm{op}(c', c')$, and $y := \mathrm{op}(e, e')$. Five instantiations of `Tuu2Law` yield:
1. $h_1 : \mathrm{op}(c, y) = c$ (from $x = c, y = e, z = c, u = a$);
2. $h_2 : \mathrm{op}(c, \mathrm{op}(y, \mathrm{op}(c', c))) = c$ (from $x = c, y = y, z = c, u = a$, rewriting by $h_1$);
3. $h_3 : \mathrm{op}(c', c) = e$ (from $x = c', y = c, z = e, u = c'$, rewriting by $h_2$);
4. $h_4 : \mathrm{op}(c, \mathrm{op}(y, \mathrm{op}(y, c))) = e$ (from $x = c, y = y, z = e, u = c'$, rewriting by $h_1$);
5. $h_5 : \mathrm{op}(y, e) = e$ (from $x = y, y = c, z = e, u = c'$, rewriting by $h_4$).

Substituting $h_3$ and $h_5$ into $h_2$ yields $\mathrm{op}(c, e) = c$, i.e., $\forall c, a,\; \mathrm{op}(c, \mathrm{op}(a, a)) = c$. Substituting $u := x$ into `Tuu2Law` immediately collapses $\mathrm{op}(z, \mathrm{op}(x, x))$ to $z$, producing `TarskiLaw op`. $\square$

### 2.2 Master Abelian Fusion and Lossless Defect Folding

**Definition (`MasterAbelianFusionLaw`, [L382](file:///Volumes/Storage/tablarsssssa/Discovered/BeyondTorsionAndCommutativity.lean#L382)).** Given a binary operation $\mathrm{op} : X \times X \to X$ and two defect maps $P, Q : \iota \to X$ over an arbitrary index type $\iota$, define:
$$\forall x, y, z, u \in X,\; \forall v \in \iota, \qquad \mathrm{op}\Bigl(x,\; \mathrm{op}\bigl(y,\; \mathrm{op}\bigl(\mathrm{op}\bigl(z,\; \mathrm{op}(\mathrm{op}(P(v), u), \mathrm{op}(Q(v), u))\bigr),\; \mathrm{op}(x, y)\bigr)\bigr)\Bigr) \;=\; z.$$

**Theorem 1.2 (`master_abelian_fusion`, [L391](file:///Volumes/Storage/tablarsssssa/Discovered/BeyondTorsionAndCommutativity.lean#L391), Zero Axioms).** *Suppose there exists a specialization point $s \in \iota$ with $P(s) = Q(s)$. Then on any set $X$ (finite or infinite),*
$$\mathrm{MasterAbelianFusionLaw}(\mathrm{op}, P, Q) \;\iff\; \mathrm{TarskiLaw}(\mathrm{op}) \;\wedge\; (\forall v \in \iota,\; P(v) = Q(v)).$$

*Proof sketch.* Specializing $v := s$ with $A := P(s) = Q(s)$ shows $L_A(u) := \mathrm{op}(A, u)$ is surjective (by setting $x := A$), so $\mathrm{op}(\mathrm{op}(A, u), \mathrm{op}(A, u))$ ranges over all squares $\mathrm{op}(w, w)$—giving `Tuu2Law op`, hence `TarskiLaw op` by Theorem 1.1. In the resulting Abelian group $G$ where $\mathrm{op}(a, b) = a - b$, the inner term $\mathrm{op}(\mathrm{op}(P(v), u), \mathrm{op}(Q(v), u))$ simplifies to $(P(v) - u) - (Q(v) - u) = P(v) - Q(v)$, and evaluating at $x = y = z = u = A$ forces $P(v) - Q(v) = 0$, i.e., $P(v) = Q(v)$. The converse is immediate in $G$. $\square$

To fuse *any* finite list of defects into a single defect pair $(P, Q)$ without losing syntactic specialization, we package each equational requirement as a `Defect α` ([L452](file:///Volumes/Storage/tablarsssssa/Discovered/BeyondTorsionAndCommutativity.lean#L452)): a tuple $(\iota, P, Q, s, P(s) = Q(s))$. Two defects $D_1, D_2$ combine into a single defect on $\iota_1 \times \iota_2$ via
$$P_{12}(v_1, v_2) := \mathrm{op}(P_1(v_1), P_2(v_2)), \qquad Q_{12}(v_1, v_2) := \mathrm{op}(Q_1(v_1), Q_2(v_2)), \qquad s_{12} := (s_1, s_2).$$
Because $P_2(s_2) = Q_2(s_2)$ and $P_1(s_1) = Q_1(s_1)$, specializing one coordinate isolates the other inside any Abelian group (`Defect.combine_iff`, [L470](file:///Volumes/Storage/tablarsssssa/Discovered/BeyondTorsionAndCommutativity.lean#L470), Zero Axioms). Folding over an arbitrary finite list (`foldDefects`, [L506](file:///Volumes/Storage/tablarsssssa/Discovered/BeyondTorsionAndCommutativity.lean#L506)) proves `foldDefects_iff` ([L513](file:///Volumes/Storage/tablarsssssa/Discovered/BeyondTorsionAndCommutativity.lean#L513), `[propext]`): the single combined defect vanishes iff *every* defect in the list vanishes identically.

> **Architectural payoff:** Every single-axiom compiler in Parts II and III is now an instant instance of `MasterAbelianFusionLaw`: choose a derived magma term $\mathrm{op}(a, b)$ that evaluates to $a - b$ in the target algebra, list the defining equational defects (each with a trivial diagonal/basepoint specialization `hs := rfl`), and fold!

---

## 3. Part II (Track 1): Breaking the Torsion Barrier — Characteristic-Zero Algebraic Unit Rings

### 3.1 Unary Inversion Trees and the Torsion-Free Compiler

Consider a difference-scaled magma $x \ast y = A(x - y)$ over an Abelian group $G$, with canonical zero $e := w \ast w = 0$. Define the inductive type `UnaryInvTerm` ([L900](file:///Volumes/Storage/tablarsssssa/Discovered/BeyondTorsionAndCommutativity.lean#L900)) of pure binary trees built from the variable leaf `var` ($u$) and the zero leaf `zero` ($e$):
```lean
inductive UnaryInvTerm where
  | zero : UnaryInvTerm
  | var  : UnaryInvTerm
  | mul  : UnaryInvTerm → UnaryInvTerm → UnaryInvTerm
```
Its evaluation `evalInv star e u T` interprets `.zero ↦ e`, `.var ↦ u`, `.mul t₁ t₂ ↦ (eval t₁) * (eval t₂)`. Two structural lemmas hold unconditionally:
- **Idempotent collapse (`evalInv_idemp`, [L914](file:///Volumes/Storage/tablarsssssa/Discovered/BeyondTorsionAndCommutativity.lean#L914), Zero Axioms):** Whenever $e \ast e = e$, we have `evalInv star e e T = e` for every `T : UnaryInvTerm`.
- **Exact polynomial representation (`invTermPoly`, [L923](file:///Volumes/Storage/tablarsssssa/Discovered/BeyondTorsionAndCommutativity.lean#L923); `evalInv_eq_evalPoly`, [L930](file:///Volumes/Storage/tablarsssssa/Discovered/BeyondTorsionAndCommutativity.lean#L930)):** Mapping `.zero ↦ 0`, `.var ↦ 1`, `.mul t₁ t₂ ↦ t \cdot (Q(t_1) - Q(t_2))$ assigns every `invT` an integer polynomial $Q_{\mathrm{invT}}(t) \in \mathbb{Z}[t]$ such that in any difference-scaled magma $x \ast y = A(x - y)$,
  $$\mathrm{evalInv}(\ast, 0, u, \mathrm{invT}) \;=\; Q_{\mathrm{invT}}(A)(u).$$

Given any `invT : UnaryInvTerm` and any finite list of integer polynomials `extraRels : List ZPoly`, define the derived subtraction term at basepoint $w$ by
$$e := w \ast w, \qquad \mathrm{op}(a, b) := \mathrm{evalInv}(\ast, e, a \ast b, \mathrm{invT}), \qquad z_0 := \mathrm{op}(w, w),$$
and fold the four base defects (`dConst`: $v \ast v = e$; `dAff`: $a \ast b - (a - b) \ast e = a \ast a - (a - a) \ast e$; `dAdd`: $(a - b) \ast e - a \ast e = (b - b) \ast e - b \ast e$; `dInv`: $\mathrm{evalInv}(\ast, e, a \ast e, \mathrm{invT}) - a = \text{base}$) together with the polynomial ideal defects `dExtras` (`magmaEvalPoly op z₀ (· * e) p a = base`) via `torsionFreeDefect` ([L959](file:///Volumes/Storage/tablarsssssa/Discovered/BeyondTorsionAndCommutativity.lean#L959)). Applying `MasterAbelianFusionLaw` produces **one single universally quantified pure-magma identity** `TorsionFreeSingleAxiom invT extraRels star` ([L992](file:///Volumes/Storage/tablarsssssa/Discovered/BeyondTorsionAndCommutativity.lean#L992)).

**Theorem 2.1 (`torsion_free_universal_realization`, [L1008](file:///Volumes/Storage/tablarsssssa/Discovered/BeyondTorsionAndCommutativity.lean#L1008), `[propext]`).** *Let $(X, \ast)$ be any nonempty magma (finite or infinite), `invT : UnaryInvTerm`, and `extraRels : List ZPoly`. Then `TorsionFreeSingleAxiom invT extraRels star` holds **if and only if** there exist an Abelian group $G$ on $X$ and an additive endomorphism $A : X \to X$ such that:*
1. $\forall a, b \in X,\; a \ast b = A(a - b)$,
2. $\forall a \in X,\; Q_{\mathrm{invT}}(A)(A a) = a$ *(pure polynomial unit inverse, with **zero** torsion condition $A^k = I$!)*,
3. $\forall F \in \mathrm{extraRels},\; \forall a \in X,\; F(A)(a) = 0$.

*Why no extra defect is needed for $e = z_0 = 0$:* Once `dConst` gives $v \ast v = e$ for all $v$, we have $e \ast e = e$; by `evalInv_idemp`, $z_0 = \mathrm{op}(w, w) = \mathrm{evalInv}(\ast, e, w \ast w, \mathrm{invT}) = \mathrm{evalInv}(\ast, e, e, \mathrm{invT}) = e$ automatically! Thus the Abelian group identity $z_0$ and the magma constant square $e$ coincide automatically.

**Factorization Criterion (`unit_inv_of_poly_factor`, [L1209](file:///Volumes/Storage/tablarsssssa/Discovered/BeyondTorsionAndCommutativity.lean#L1209), `[propext]`).** *If $t Q_{\mathrm{invT}}(t) - 1 = K(t) F(t)$ in $\mathbb{Z}[t]$, then every $\mathbb{Z}[t]/(F(t))$-module automatically satisfies $Q_{\mathrm{invT}}(A)(A a) = a$!*

### 3.2 Four Flagship Characteristic-$0$ Infinite-Order Realizations

Using Theorem 2.1 and `unit_inv_of_poly_factor` (with exact polynomial factorizations verified by `rfl` at [L1243–L1255](file:///Volumes/Storage/tablarsssssa/Discovered/BeyondTorsionAndCommutativity.lean#L1243-L1255)), we construct four flagship characteristic-$0$, infinite-order, torsion-free single-axiom magma realizations on free $\mathbb{Z}$-modules $\mathbb{Z}^d$:

| Algebraic Unit Ring | Minimal Polynomial $F(t)$ | Inversion Term `invT` (ops) | $Q_{\mathrm{invT}}(t)$ | Exact Factorization $t Q(t) - 1 = K(t) F(t)$ | `extraRels` | Lean Theorem |
|---|---|---|---|---|---|---|
| **Supergolden** $\mathbb{Z}[\psi]$ | $t^3 - t^2 - 1$ | $(u \ast e) \ast u$ (2 ops) | $t^2 - t$ | $1 \cdot (t^3 - t^2 - 1)$ | `[]` (**none!**) | `supergolden_char0_infinite_order` ([L1311](file:///Volumes/Storage/tablarsssssa/Discovered/BeyondTorsionAndCommutativity.lean#L1311)) |
| **Plastic** $\mathbb{Z}[\rho]$ | $t^3 - t - 1$ | $u \ast ((u \ast e) \ast u)$ (3 ops) | $-t^3 + t^2 + t$ | $(1 - t)(t^3 - t - 1)$ | `[t^3 - t - 1]` | `plastic_char0_infinite_order` ([L1396](file:///Volumes/Storage/tablarsssssa/Discovered/BeyondTorsionAndCommutativity.lean#L1396)) |
| **Golden** $\mathbb{Z}[\phi]$ | $t^2 - t - 1$ | $(((u \ast (u \ast e)) \ast u) \ast (u \ast (u \ast (u \ast (u \ast e)))))$ (8 ops) | $t^5 - 2t^4 + 2t^3 - 2t^2$ | $(t^4 - t^3 + 2t^2 - t + 1)(t^2 - t - 1)$ | `[t^2 - t - 1]` | `golden_char0_infinite_order` ([L1489](file:///Volumes/Storage/tablarsssssa/Discovered/BeyondTorsionAndCommutativity.lean#L1489)) |
| **Non-solvable $S_5$ Quintic** | $t^5 - t - 1$ | $u \ast (e \ast (e \ast ((u \ast e) \ast u)))$ (5 ops) | $-t^5 + t^4 + t$ | $(1 - t)(t^5 - t - 1)$ | `[t^5 - t - 1]` | `quintic_S5_char0_infinite_order` ([L1593](file:///Volumes/Storage/tablarsssssa/Discovered/BeyondTorsionAndCommutativity.lean#L1593)) |

For each of the four witnesses, the Lean theorem proves all three claims simultaneously:
1. The companion-matrix difference magma $(x, y) \mapsto A(x - y)$ on $\mathbb{Z}^d$ satisfies `TorsionFreeSingleAxiom invT extraRels`.
2. **Infinite multiplicative order (no torsion):** $\forall k \ge 1,\; A^k(v_0) \neq v_0$ (proved via strictly monotone coordinate bounds on $A^k(v_0)$!).
3. **Characteristic $0$:** $\forall n \ge 1,\; n \cdot v_0 \neq 0$.

Two highlights stand out:
- **Supergolden $\mathbb{Z}[\psi]$ needs `extraRels = []`!** Because $Q_{\mathrm{sg}}(t) = t^2 - t$ satisfies $t Q_{\mathrm{sg}}(t) - 1 = t^3 - t^2 - 1$ with **trivial cofactor $K(t) = 1$**, the inversion defect `dInv` alone enforces $A^3 = A^2 + I$—making `TorsionFreeSingleAxiom invT_supergolden []` a pure, zero-extra-relation single-axiom realization of $\mathbb{Z}[\psi]\text{-}\mathbf{Mod}$!
- **Golden $\mathbb{Z}[\phi]$ resolves Open Problem 1 of [docs/universal_magma_realization_theorem.md](file:///Volumes/Storage/tablarsssssa/docs/universal_magma_realization_theorem.md):** Why did `invT_golden` require depth $5$ (8 operations) instead of $2$ or $3$? Look at the real conjugate $\bar{\phi} = \frac{1 - \sqrt{5}}{2} \approx -0.61803$. Although $|\bar{\phi}| > \tfrac{1}{2}$, it sits quite close to $\tfrac{1}{2}$, so reaching $Q(\bar{\phi}) = \bar{\phi}^{-1} = -\phi \approx -1.61803$ by applying $x \ast y = \bar{\phi}(x - y)$ (which amplifies ball radii by at most $2|\bar{\phi}| \approx 1.236$ per depth!) requires $\bigl(2|\bar{\phi}|\bigr)^d \ge |\bar{\phi}|^{-1} = \phi$, i.e., $d \ge \frac{\log \phi}{\log(2/\phi)} \approx 2.27$ (and integer-coefficient parity forces $d = 5$)! What happens when a conjugate falls *at or below* $\tfrac{1}{2}$? That is our next theorem.

---

## 4. The Archimedean Radius-$\tfrac{1}{2}$ Obstruction Theorem

The failure of small-depth inversion terms for $\mathbb{Z}[\sqrt{2}]$ (Silver ratio $\delta = 1 + \sqrt{2}$, conjugate $\bar{\delta} = 1 - \sqrt{2} \approx -0.4142$) and $\mathbb{Z}[\phi^2]$ (conjugate $\bar{\phi}^2 = \frac{3 - \sqrt{5}}{2} \approx 0.3820$) is not a search failure—it is an **absolute geometric impossibility** holding across *all* magma terms of *arbitrary* arity and *arbitrary* depth!

### 4.1 Positive-Cone Formulation (Zero Axioms)

Rather than requiring total order, antisymmetry, real analysis, or an `abs` function, we formulate the barrier over a `PositiveConeRing` ([L1680](file:///Volumes/Storage/tablarsssssa/Discovered/BeyondTorsionAndCommutativity.lean#L1680)): a commutative ring $K$ with a subset $P \subseteq K$ containing $0, 1$ and closed under $+$ and $\cdot$. Define the symmetric ball $x \in [-M, M]$ simply by $M - x \in P \;\wedge\; M + x \in P$ (`PositiveConeRing.InBall`, [L1710](file:///Volumes/Storage/tablarsssssa/Discovered/BeyondTorsionAndCommutativity.lean#L1710)).

**Theorem 2.6 (Archimedean Radius-$\tfrac{1}{2}$ Obstruction, Zero Axioms).** *Let $(K, P)$ be a `PositiveConeRing`, let $\tau \in K$, and suppose $\sigma \in \{\tau, -\tau\}$ satisfies $\sigma \in P$ and $1 - 2\sigma \in P$ (i.e., $|\tau| \le \tfrac{1}{2}$). Equip $K$ with the difference-scaled magma $x \ast y := \tau(x - y)$. Then for every $m \ge 0$ and every assignment $\mathrm{env} : \mathrm{Fin}\, m \to [-1, 1]$:*
1. *(Ball Invariance, `archimedean_half_barrier`, [L1733](file:///Volumes/Storage/tablarsssssa/Discovered/BeyondTorsionAndCommutativity.lean#L1733)):* Every pure magma term $T$ of any depth evaluates inside $[-1, 1]$.
2. *(Strict Contraction of Non-Variables, `archimedean_half_barrier_nonvar`, [L1771](file:///Volumes/Storage/tablarsssssa/Discovered/BeyondTorsionAndCommutativity.lean#L1771)):* Every non-variable term $T = t_1 \ast t_2$ evaluates inside $[-2\sigma, 2\sigma]$.
3. *(No Subtraction Term, `archimedean_no_subtraction`, [L1796](file:///Volumes/Storage/tablarsssssa/Discovered/BeyondTorsionAndCommutativity.lean#L1796)):* If $-1 \notin P$, then **no** binary magma term $T(x, y)$ of any depth evaluates to $x - y$ on $K$ (proof: evaluate at $x = 1, y = -1 \in [-1, 1]$; $x - y = 2 \in [-1, 1]$ gives $-1 = 1 - 2 \in P$, contradiction!).
4. *(No Negation or Inverse Term, `archimedean_no_neg_or_inv`, [L1823](file:///Volumes/Storage/tablarsssssa/Discovered/BeyondTorsionAndCommutativity.lean#L1823)):* If $2\sigma - 1 \notin P$ (strict inequality $|\tau| < \tfrac{1}{2}$), $\tau \tau^{-1} = 1$, and $0, 1 \notin \{-1, \tau^{-1}\}$, then **no** `UnaryInvTerm` $T(u, 0)$ of any depth evaluates to $-u$ or to $\tau^{-1} u$ on $K$ (proof: $u = 1, e = 0$ puts any non-variable term inside $[-2\sigma, 2\sigma]$, whereas $-1 \in [-2\sigma, 2\sigma]$ gives $2\sigma - 1 \in P$ and $\tau^{-1} \in [-2\sigma, 2\sigma]$ multiplied by $\sigma \in P$ gives $2\sigma^2 - 1 \in P$, hence $2\sigma - 1 \in P$!).

*Proof of (1)–(2) in 3 lines.* By structural induction on $T$: if $a, b \in [-1, 1]$, then $2 - (a - b) = (1 - a) + (1 + b) \in P$ and $2 + (a - b) = (1 + a) + (1 - b) \in P$, so $a - b \in [-2, 2]$. Multiplying by $\sigma \in P$ yields $\tau(a - b) \in [-2\sigma, 2\sigma]$. Adding $1 - 2\sigma \in P$ yields $\tau(a - b) \in [-1, 1]$. $\square$

### 4.2 Unconditional Pure-Integer Obstructions for $\mathbb{Z}[\sqrt{2}]$ and $\mathbb{Z}[\phi^2]$

To apply Theorem 2.6 to quadratic integer rings without real numbers or irrationality proofs, we define the decidable integer positive cone on $\mathbb{Z}[\sqrt{D}]$ ($D \ge 1$) directly by squaring signs (`quadPositiveConeRing`, [L2359](file:///Volumes/Storage/tablarsssssa/Discovered/BeyondTorsionAndCommutativity.lean#L2359)):
$$a + b\sqrt{D} \in P \;\iff\; (a \ge 0 \wedge b \ge 0) \;\vee\; (a \ge 0 \wedge b < 0 \wedge a^2 \ge D b^2) \;\vee\; (a < 0 \wedge b > 0 \wedge D b^2 \ge a^2),$$
and analogously on $\mathbb{Z}[\phi]$ via $2(a + b\phi) = (2a + b) + b\sqrt{5}$ (`zPhiRing`, [L2491](file:///Volumes/Storage/tablarsssssa/Discovered/BeyondTorsionAndCommutativity.lean#L2491)).

- **Theorem 2.7 (`silver_ZSqrt2_impossibility`, [L2409](file:///Volumes/Storage/tablarsssssa/Discovered/BeyondTorsionAndCommutativity.lean#L2409), `[propext]`):** In $\mathbb{Z}[\sqrt{2}]$ with $\tau = 1 - \sqrt{2}$ (root of $t^2 - 2t - 1 = 0$, $\tau^{-1} = -1 - \sqrt{2}$), we have $\sigma = -\tau = \sqrt{2} - 1 \in P$ and $1 - 2\sigma = 3 - 2\sqrt{2} \in P$ (since $3^2 = 9 > 8 = 2 \cdot 2^2$). Hence $x \ast y = \tau(x - y)$ **cannot** express $x - y$ by any binary magma term, nor $-u$ or $\tau^{-1} u$ by any unary magma term!
- **Theorem 2.8 (`goldenSq_ZPhi2_impossibility`, [L2596](file:///Volumes/Storage/tablarsssssa/Discovered/BeyondTorsionAndCommutativity.lean#L2596), `[propext]`):** In $\mathbb{Z}[\phi]$ with $\tau = 2 - \phi = \frac{3 - \sqrt{5}}{2}$ (root of $t^2 - 3t + 1 = 0$, $\tau^{-1} = \phi^2 = 1 + \phi$), we have $\tau \in P$ and $1 - 2\tau = \sqrt{5} - 2 \in P$ (since $5 > 4$). Hence $x \ast y = \tau(x - y)$ **cannot** express $x - y$, $-u$, or $\tau^{-1} u$ by any magma term of any depth!

This uncovers a sharp **Archimedean threshold at $|\tau| = \tfrac{1}{2}$** for torsion-free difference-scaled magma varieties: every real-embedded Galois conjugate of $A$ must strictly clear the radius-$\tfrac{1}{2}$ contraction disk (as $\mathbb{Z}[\phi]$, $\mathbb{Z}[\rho]$, $\mathbb{Z}[\psi]$, and $\mathbb{Z}[t]/(t^5 - t - 1)$ all do!), whereas units with a real conjugate inside $[-\tfrac{1}{2}, \tfrac{1}{2}]$ (such as $\mathbb{Z}[\sqrt{2}]$ and $\mathbb{Z}[\phi^2]$) are unconditionally obstructed from difference-scaled unary inversion!

---

## 5. Part III (Track 2): Escaping Commutativity & Mediality — Clifford and Matrix Algebras

### 5.1 The Commutativity Obstruction & Nilpotent-Diagonal Automatic Linearity

Consider a general affine magma $x \ast y = A x + B y + c$ over an Abelian group $G$, where $A, B \in \mathrm{End}(G)$. Recall `IsMedial` ([L2635](file:///Volumes/Storage/tablarsssssa/Discovered/BeyondTorsionAndCommutativity.lean#L2635)): $(a \ast b) \ast (c \ast d) = (a \ast c) \ast (b \ast d)$.

**Theorem 3.1 (`affine_medial_of_comm`, [L2640](file:///Volumes/Storage/tablarsssssa/Discovered/BeyondTorsionAndCommutativity.lean#L2640); `affine_commutativity_obstruction`, [L2660](file:///Volumes/Storage/tablarsssssa/Discovered/BeyondTorsionAndCommutativity.lean#L2660), Zero Axioms).**
1. If $A \circ B = B \circ A$, then $x \ast y = A x + B y + c$ is unconditionally medial.
2. If **either** $A + B = 0$ (difference-scaled) **or** $A + B = I$ (idempotent), then $A \circ B = B \circ A$ and $\ast$ is unconditionally medial!

To escape commutativity and mediality, the diagonal operator $N := A + B$ **must be neither $0$ nor $I$**. Yet without $x \ast x = \text{const}$ (from $N = 0$) or $x \ast x = x$ (from $N = I$), how can a pure magma identity canonically locate the origin $0$ and eliminate the affine shift $c$?

The answer is **nilpotent diagonal $N^2 = (A + B)^2 = 0$**! Notice that $w \ast w = N w + c$, so the *second* squaring kills $w$ completely:
$$(w \ast w) \ast (w \ast w) \;=\; N(N w + c) + c \;=\; N^2 w + N c + c \;=\; N c + c!$$

**Theorem 3.2 (Origin-$e$ Nilpotent-Diagonal Automatic Linearity Lemma, `origin_e_automatic_linearity`, [L2829](file:///Volumes/Storage/tablarsssssa/Discovered/BeyondTorsionAndCommutativity.lean#L2829), Zero Axioms).** *Let $(G, +)$ be any Abelian group (of **any** characteristic, including $0$ and $2$), $A, B \in \mathrm{End}(G)$, $c \in G$, $u \ast v := A u + B v + c$, and suppose $(A + B)^2 = 0$. Set $e := (A + B)c + c$, let $G' := G.\mathrm{shiftOrigin}(e)$ ($x +' y := x + y - e$, $0' := e$), and define $A_e(u) := u \ast e$ and $B_e(v) := e \ast v$. Then:*
1. $\forall w,\; (w \ast w) \ast (w \ast w) = e$ *(constant double-squaring!)*,
2. $e \ast e = e$ *(canonical idempotent!)*,
3. $A_e, B_e \in \mathrm{End}(G')$ are conjugate to $A, B$ via $u \mapsto u + e$, and
4. $\forall u, v,\; u \ast v = A_e(u) +' B_e(v)$ *(**zero constant term**, automatically in every characteristic!)*.

This single lemma breaks the commutativity barrier wide open: whenever two non-commuting operators satisfy $(A + B)^2 = 0$, the closed term $e := (w \ast w) \ast (w \ast w)$ gives us pure linear projections $R(u) := u \ast e = A u$ and $L(v) := e \ast v = B v$ at zero cost in **every** characteristic!

### 5.2 Non-Commutative Clifford Algebra $\mathrm{Cl}_{1,1}(\mathbb{Z})$ & Full Matrix Algebras $M_2(\mathbb{F}_p)$

In the split-quaternion / Clifford algebra $\mathrm{Cl}_{1,1}(\mathbb{Z}) = \mathbb{Z}\langle A, B \rangle / (A^2 + 1,\, B^2 - 1,\, AB + BA)$, the diagonal operator $N = A + B$ is **automatically nilpotent**:
$$(A + B)^2 \;=\; A^2 + (AB + BA) + B^2 \;=\; -I + 0 + I \;=\; 0!$$
Even better: because $A^2 = -I$ and $B^2 = +I$, defining
$$e := (w \ast w) \ast (w \ast w), \qquad R(u) := u \ast e, \qquad L(v) := e \ast v, \qquad \mathrm{op}(a, b) := R(b) \ast L(a) = (b \ast e) \ast (e \ast a)$$
evaluates in any $\mathrm{Cl}_{1,1}(\mathbb{Z})$-module to
$$\mathrm{op}(a, b) \;=\; A(A b) + B(B a) \;=\; -b + a \;=\; a - b!$$
Better still, the converse extracts $A^2 = -I$, $B^2 = +I$, and $e = 0$ **for free** from `op(a, b) = a - b` plus just four base defects (`dBilin`, `dAddR`, `dAddL`, `dAntiComm`) and any list `extraRels : List NCPoly` of non-commutative integer polynomial relations in $\mathbb{Z}\langle A, B \rangle$ (`Cl11SingleAxiom`, [L2965](file:///Volumes/Storage/tablarsssssa/Discovered/BeyondTorsionAndCommutativity.lean#L2965))!

**Theorem 3.3 (`clifford_cl11_single_axiom_realization`, [L3007](file:///Volumes/Storage/tablarsssssa/Discovered/BeyondTorsionAndCommutativity.lean#L3007), `[propext]`).** *For any nonempty magma $(X, \ast)$ and any finite list `extraRels : List NCPoly`, `Cl11SingleAxiom extraRels star` holds **if and only if** there exist an Abelian group $G$ on $X$ and additive endomorphisms $A, B \in \mathrm{End}(G)$ such that:*
1. $\forall a, b,\; a \ast b = A a + B b$ *(purely linear, zero constant term)*,
2. $A^2 = -I$, $B^2 = +I$, and $AB + BA = 0$ *(left $\mathrm{Cl}_{1,1}(\mathbb{Z})$-module structure)*,
3. $\forall P \in \mathrm{extraRels},\; \forall x,\; P(A, B)(x) = 0$.

Using the concrete non-commuting $2 \times 2$ integer matrices
$$A \;=\; \begin{pmatrix} 0 & -1 \\ 1 & 0 \end{pmatrix}, \qquad B \;=\; \begin{pmatrix} 0 & -1 \\ -1 & 0 \end{pmatrix}, \qquad AB \;=\; \begin{pmatrix} 1 & 0 \\ 0 & -1 \end{pmatrix} \;=\; -BA, \qquad A + B \;=\; \begin{pmatrix} 0 & -2 \\ 0 & 0 \end{pmatrix},$$
we establish three major corollaries:

- **Theorem 3.4 (Characteristic-$0$ Infinite Non-Commutative, Non-Medial Witness, `cl11_char0_noncomm_nonmedial`, [L3250](file:///Volumes/Storage/tablarsssssa/Discovered/BeyondTorsionAndCommutativity.lean#L3250), `[propext]`):** On $\mathbb{Z}^2$, $u \ast v := A u + B v$ satisfies `Cl11SingleAxiom []`, has $AB \neq BA$, is **non-medial**, and has characteristic $0$.
- **Theorem 3.5 (Full Matrix Algebra $M_2(\mathbb{F}_p)$ Realization for Every Odd Prime $p$, `m2_Fp_realization_and_full_span`, [L3358](file:///Volumes/Storage/tablarsssssa/Discovered/BeyondTorsionAndCommutativity.lean#L3358), `[propext]`):** For **every** odd prime $p$, adding the single characteristic-$p$ relation `charPPoly p` ($p \cdot I = 0$) produces the single pure-magma identity `Cl11SingleAxiom [charPPoly p]`. Its reduction on $\mathbb{F}_p^2$ is non-commutative and non-medial, and with $c := (p + 1)/2 \equiv 2^{-1} \pmod p$, the four explicit combinations
  $$E_{11} = c(I + AB), \qquad E_{22} = c(I - AB), \qquad E_{12} = c(-A - B), \qquad E_{21} = c(A - B)$$
  equal the four standard matrix units of $M_2(\mathbb{F}_p)$ and span **all** $2 \times 2$ matrices over $\mathbb{F}_p$! Concrete finite witnesses are also verified at order $9$ ($M_2(\mathbb{F}_3)$, `m2_F3_noncomm_nonmedial`, [L3551](file:///Volumes/Storage/tablarsssssa/Discovered/BeyondTorsionAndCommutativity.lean#L3551)) and order $25$ ($M_2(\mathbb{F}_5)$, `m2_F5_noncomm_nonmedial`, [L3559](file:///Volumes/Storage/tablarsssssa/Discovered/BeyondTorsionAndCommutativity.lean#L3559)).

### 5.3 Constructive Prime-Exponent Cardinality and Exact Spectrum $\{p^{2d}\}$

In any finite model of `Cl11SingleAxiom [charPPoly p]` on $\mathrm{Fin}\, n$ (odd prime $p$), we have $(AB)^2 = -A^2 B^2 = +I$, so the Peirce idempotents $E_+ := c(I + AB)$ and $E_- := c(I - AB)$ split the underlying $\mathbb{F}_p$-vector space $V$ into $V = V_+ \oplus V_-$. Moreover, $B$ anticommutes with $AB$ ($B(AB) = -(AB)B$), so $B$ restricts to an involutive **bijection** between $V_+$ and $V_-$! Therefore $|V_+| = |V_-| = m$ and $n = |V| = m^2$.

To conclude that $m = p^d$ (and hence $n = p^{2d}$) *without* Mathlib, *without* `Quot.sound`, and *without* `Classical.choice`, we prove the standalone constructive cardinality theorem:

**Theorem (`abGroup_prime_exp_card`, [L4050](file:///Volumes/Storage/tablarsssssa/Discovered/BeyondTorsionAndCommutativity.lean#L4050), `[propext]`).** *If $(G, +)$ is an Abelian group on $\mathrm{Fin}\, m$ ($m \ge 1$) of prime exponent $p$ ($\forall x,\; p \cdot x = 0$), then $\exists d \in \mathbb{N},\; m = p^d$.*

*Constructive proof highlights.* Rather than forming quotient types (which invoke `Quot.sound`) or using `Nat.gcd` (whose Lean 4 lemmas transitively import `Classical.choice`), we construct an explicit canonical transversal of each cyclic subgroup $\langle g \rangle$ by selecting the minimum-index element of every coset $x + \langle g \rangle$, prove every non-zero element has exact order $p$ via structural Euclidean descent (`nsmul_common_div_zero`, no `Nat.gcd`), exhibit a direct bijection $\mathrm{Fin}\, m \simeq \mathrm{Fin}\, p \times \mathrm{Transversal}$, and induct on $m$.

Combining this with the Peirce bijection $V_+ \cong V_-$ and direct-power products yields:

**Theorem 3.6 (Exact Non-Commutative Finite Spectrum of $\mathrm{Cl}_{1,1}(\mathbb{F}_p) \cong M_2(\mathbb{F}_p)$, `cl11_mod_prime_exact_spectrum`, [L4354](file:///Volumes/Storage/tablarsssssa/Discovered/BeyondTorsionAndCommutativity.lean#L4354), `[propext]`).** *For every odd prime $p$ and every $n \ge 1$,*
$$\bigl(\exists \ast : \mathrm{Fin}\, n \times \mathrm{Fin}\, n \to \mathrm{Fin}\, n,\; \mathrm{Cl11SingleAxiom}\,[\mathrm{charPPoly}\, p]\,(\ast)\bigr) \;\iff\; \exists d \in \mathbb{N},\; n = p^{2d}.$$

---

## 6. Simple Matrix Algebras & the Klein Simple Group $\mathrm{GL}_3(\mathbb{F}_2) \cong \mathrm{PSL}_2(\mathbb{F}_7)$

### 6.1 The General Characteristic-$2$ Nilpotent-Diagonal Compiler

Notice that $\mathrm{Cl}_{1,1}(\mathbb{F}_2)$ degenerates because $2 = 0$ collapses $A^2 = -I = +I$ and $AB + BA = 0$ into $AB = BA$ (commutativity!). To conquer characteristic $2$ *and* arbitrary simple matrix algebras $M_n(\mathbb{F}_2)$ and non-Abelian finite simple groups, we generalize Theorem 3.3 to **arbitrary** finite-order generators $A^k = I$ and $B^m = I$ ($k, m \ge 1$) with nilpotent diagonal $(A + B)^2 = 0$ in characteristic $2$.

In characteristic $2$, subtraction equals addition ($a - b = a + b$), so setting
$$e := (w \ast w) \ast (w \ast w), \qquad R(u) := u \ast e, \qquad L(v) := e \ast v, \qquad \mathrm{op}(a, b) := R^{k-1}(a) \ast L^{m-1}(b)$$
evaluates in any target model to
$$\mathrm{op}(a, b) \;=\; A(A^{k-1} a) + B(B^{m-1} b) \;=\; A^k a + B^m b \;=\; a + b \;=\; a - b!$$
Folding the five base defects (`dBilin`, `dAddR`, `dAddL`, `dChar2`, `dNilp`: $(A + B)^2 = 0$) plus any list `extraRels : List NCPoly` into `MasterAbelianFusionLaw` yields the single universal pure-magma identity `NilpChar2SingleAxiom k m extraRels star` ([L4662](file:///Volumes/Storage/tablarsssssa/Discovered/BeyondTorsionAndCommutativity.lean#L4662)). Once again, $e = 0$, $A^k = I$, and $B^m = I$ are extracted **automatically** from $\mathrm{op}(a, b) = a + b$!

**Theorem 3.7 (`nilp_char2_single_axiom_realization`, [L4697](file:///Volumes/Storage/tablarsssssa/Discovered/BeyondTorsionAndCommutativity.lean#L4697), `[propext]`).** *For any $k, m \ge 1$, any nonempty magma $(X, \ast)$, and any finite list `extraRels : List NCPoly`, `NilpChar2SingleAxiom k m extraRels star` holds **if and only if** there exist an Abelian group $G$ of characteristic $2$ ($\forall x,\; x + x = 0$) and additive endomorphisms $A, B \in \mathrm{End}(G)$ such that:*
1. $\forall a, b,\; a \ast b = A a + B b$ *(exact zero-constant linearity)*,
2. $A^k = I$, $B^m = I$, and $(A + B)^2 = 0$,
3. $\forall P \in \mathrm{extraRels},\; \forall x,\; P(A, B)(x) = 0$.

### 6.2 Realizing $M_3(\mathbb{F}_2)$ and the Hurwitz $(2, 3, 7)$ Klein Simple Group $\mathrm{PSL}_2(\mathbb{F}_7)$

Can two matrices $A, B \in \mathrm{GL}_3(\mathbb{F}_2)$ simultaneously (i) have nilpotent sum $(A + B)^2 = 0$, (ii) span the **entire** $9$-dimensional simple matrix algebra $M_3(\mathbb{F}_2)$ (all $512$ matrices), and (iii) generate the **entire** Klein simple group $\mathrm{GL}_3(\mathbb{F}_2) \cong \mathrm{PSL}_2(\mathbb{F}_7)$ of order $168$ as a **Hurwitz $(2, 3, 7)$ generating pair**?

Yes! Define the two explicit matrices over $\mathbb{F}_2$ (`m3A`, `m3B`, [L5024–L5029](file:///Volumes/Storage/tablarsssssa/Discovered/BeyondTorsionAndCommutativity.lean#L5024-L5029)):
$$A \;=\; \begin{pmatrix} 1 & 0 & 1 \\ 1 & 1 & 0 \\ 1 & 0 & 0 \end{pmatrix}, \qquad B \;=\; \begin{pmatrix} 1 & 1 & 1 \\ 1 & 1 & 0 \\ 1 & 0 & 0 \end{pmatrix}.$$
Observe their extraordinary properties:
- **Rank-1 Nilpotent Diagonal:** $A + B = \begin{pmatrix} 0 & 1 & 0 \\ 0 & 0 & 0 \\ 0 & 0 & 0 \end{pmatrix} = E_{12}$, so $(A + B)^2 = E_{12}^2 = 0$!
- **Exact Hurwitz $(2, 3, 7)$ Triple for $\mathrm{GL}_3(\mathbb{F}_2) \cong \mathrm{PSL}_2(\mathbb{F}_7)$:** Setting $y := A$ and $x := A^2 B$, we have
  $$y^3 = A^3 = I, \qquad x^2 = (A^2 B)^2 = I, \qquad (y x)^7 = B^7 = I,$$
  with $A \neq I$, $B \neq I$, $A^2 B \neq I$, and $A(A^2 B) = B$! Because $\mathrm{PSL}_2(\mathbb{F}_7)$ is the **smallest** non-trivial Hurwitz group (order $168$, realizing Klein's quartic curve of genus $3$), any non-trivial $(2, 3, 7)$ triple inside $\mathrm{GL}_3(\mathbb{F}_2)$ generates all $168$ elements of $\mathrm{GL}_3(\mathbb{F}_2) \cong \mathrm{PSL}_2(\mathbb{F}_7)$.
- **Explicit 9-Matrix-Unit Basis of $M_3(\mathbb{F}_2)$ (`m3E11`–`m3E33`, [L4959–L4970](file:///Volumes/Storage/tablarsssssa/Discovered/BeyondTorsionAndCommutativity.lean#L4959-L4970)):** Every standard matrix unit $E_{ij}$ of $M_3(\mathbb{F}_2)$ is an explicit sum of at most $6$ words of length $\le 4$ in $\mathbb{F}_2\langle A, B \rangle$:
  $$\begin{aligned}
  E_{11} &= A + B + A^2 + BA, & E_{12} &= A + B, & E_{13} &= B + A^2 B + ABA, \\
  E_{21} &= B + AB + BA + A^2 B + ABA + A^2 BA, & E_{22} &= I + A + B + A^2 + AB + A^2 B, & E_{23} &= BA + ABA + A^2 BA, \\
  E_{31} &= I + A + A^2 B + A^2 BA, & E_{32} &= I + A^2 B, & E_{33} &= AB + BA + A^2 B.
  \end{aligned}$$
- **Free Characteristic-$2$ Peirce Sum Identity (`m3_peirce_sum_id`, [L5167](file:///Volumes/Storage/tablarsssssa/Discovered/BeyondTorsionAndCommutativity.lean#L5167)):** Remarkably, summing the three diagonal polynomials cancels every non-constant word pairwise modulo $2$:
  $$E_{11} + E_{22} + E_{33} \;=\; I \quad \text{identically in EVERY characteristic-$2$ algebra!}$$

We package the 13 symbolic Peirce idempotence, mutual orthogonality, and coordinate-bijection relations
$$E_{ii}^2 = E_{ii},\qquad E_{ii} E_{jj} = 0 \; (i \neq j),\qquad E_{12} E_{21} = E_{11},\quad E_{21} E_{12} = E_{22},\quad E_{13} E_{31} = E_{11},\quad E_{31} E_{13} = E_{33}$$
into `m3f2ExtraRels` ([L4974](file:///Volumes/Storage/tablarsssssa/Discovered/BeyondTorsionAndCommutativity.lean#L4974)) and define the single pure-magma identity
$$\mathrm{M3F2SingleAxiom} \;:=\; \mathrm{NilpChar2SingleAxiom}\; 3\; 7\; \mathrm{m3f2ExtraRels}$$
([L4993](file:///Volumes/Storage/tablarsssssa/Discovered/BeyondTorsionAndCommutativity.lean#L4993)).

**Theorem 3.8 ($M_3(\mathbb{F}_2)$ / Klein Simple Group Order-$8$ Realization & Full Matrix Span, `m3f2_order8_noncomm_nonmedial_and_full_span`, [L5117](file:///Volumes/Storage/tablarsssssa/Discovered/BeyondTorsionAndCommutativity.lean#L5117), `[propext]`).** *The order-$8$ magma $(\mathrm{Fin}\, 8, u \ast v := A u + B v)$:*
1. Satisfies the single pure-magma identity `M3F2SingleAxiom`;
2. Is **non-commutative** ($AB \neq BA$) and **non-medial**;
3. Realizes the exact **Hurwitz $(2, 3, 7)$ generating relations** of $\mathrm{GL}_3(\mathbb{F}_2) \cong \mathrm{PSL}_2(\mathbb{F}_7)$ ($A^3 = I, A \neq I, B^7 = I, B \neq I, (A^2 B)^2 = I, A^2 B \neq I, A(A^2 B) = B$);
4. Evaluates `m3E11`–`m3E33` to all 9 standard matrix units $E_{ij}$ on $\mathbb{F}_2^3$, hence spans **all 512 matrices of $M_3(\mathbb{F}_2)$**.

**Theorem 3.9 (Exact Finite Spectrum $\{8^d : d \ge 0\}$ of `M3F2SingleAxiom`, `m3f2_exact_spectrum`, [L5204](file:///Volumes/Storage/tablarsssssa/Discovered/BeyondTorsionAndCommutativity.lean#L5204), `[propext]`).** *For every finite carrier size $n \ge 1$,*
$$\bigl(\exists \ast : \mathrm{Fin}\, n \times \mathrm{Fin}\, n \to \mathrm{Fin}\, n,\; \mathrm{M3F2SingleAxiom}(\ast)\bigr) \;\iff\; \exists d \in \mathbb{N},\; n = 8^d.$$

*Proof idea.* In any model on $\mathrm{Fin}\, n$, `m3_peirce_sum_id` plus the 9 Peirce idempotence/orthogonality relations decompose the $\mathbb{F}_2$-vector space $V$ into the internal direct sum $V = V_1 \oplus V_2 \oplus V_3$ ($V_i := E_{ii} V$). The 4 remaining relations establish mutually inverse bijections $V_1 \cong V_2$ (via $E_{21}, E_{12}$) and $V_1 \cong V_3$ (via $E_{31}, E_{13}$), so $|V_1| = |V_2| = |V_3| = m$ and $n = m^3$. Applying `abGroup_prime_exp_card` to $V_1$ (exponent $2$) forces $m = 2^d$, hence $n = (2^d)^3 = 8^d$. Conversely, the $d$-fold direct power of the order-$8$ witness realizes every $8^d$. $\square$

---

## 7. Lean 4 Formalization & Zero-Axiom Purity Audit

All results in this paper are formalized in [Discovered/BeyondTorsionAndCommutativity.lean](file:///Volumes/Storage/tablarsssssa/Discovered/BeyondTorsionAndCommutativity.lean) (5,652 lines), imported into [Discovered.lean](file:///Volumes/Storage/tablarsssssa/Discovered.lean), and machine-checked under:

- `lake env lean -DwarningAsError=true Discovered/BeyondTorsionAndCommutativity.lean` (0 errors, 0 warnings),
- `lake build --wfail` (84/84 build jobs succeeded, 0 warnings),
- `lake exe tabularasa test` (all 14 soundness & regression test groups passed),
- Static purity audit: **0** occurrences of `sorry`, `admit`, `native_decide`, `Classical.choice`, `Quot.sound`, `Lean.ofReduceBool`, `maxHeartbeats`, `maxRecDepth`, `omega`, `funext`, user `axiom`, or `import Mathlib`,
- **100% `#guard_msgs in #print axioms` coverage** across all **87 public theorems**: **58 depend on literally ZERO axioms (`[]`)** and **29 depend ONLY on `[propext]`**.

### Main Public Theorems Summary

| Part | Line | Lean Theorem | Main Mathematical Content | Axioms |
|---|---:|---|---|---|
| I | [L321](file:///Volumes/Storage/tablarsssssa/Discovered/BeyondTorsionAndCommutativity.lean#L321) | `abGroup_to_tarski` | Every `AbGroup` satisfies `TarskiLaw` under subtraction | **ZERO** |
| I | [L348](file:///Volumes/Storage/tablarsssssa/Discovered/BeyondTorsionAndCommutativity.lean#L348) | `tuu2_to_tarski` | 6-line reduction $T_{uu,2} \implies \text{Tarski}$ over arbitrary sets | **ZERO** |
| I | [L391](file:///Volumes/Storage/tablarsssssa/Discovered/BeyondTorsionAndCommutativity.lean#L391) | `master_abelian_fusion` | Master Abelian Fusion biconditional over arbitrary sets | **ZERO** |
| I | [L470](file:///Volumes/Storage/tablarsssssa/Discovered/BeyondTorsionAndCommutativity.lean#L470) | `Defect.combine_iff` | Binary lossless defect fusion | **ZERO** |
| I | [L513](file:///Volumes/Storage/tablarsssssa/Discovered/BeyondTorsionAndCommutativity.lean#L513) | `foldDefects_iff` | Arbitrary finite-list lossless defect fusion | `[propext]` |
| II | [L914](file:///Volumes/Storage/tablarsssssa/Discovered/BeyondTorsionAndCommutativity.lean#L914) | `evalInv_idemp` | Automatic idempotent collapse `evalInv star e e T = e` | **ZERO** |
| II | [L930](file:///Volumes/Storage/tablarsssssa/Discovered/BeyondTorsionAndCommutativity.lean#L930) | `evalInv_eq_evalPoly` | Exact polynomial semantics `evalInv = Q_invT(A)` | `[propext]` |
| II | [L1008](file:///Volumes/Storage/tablarsssssa/Discovered/BeyondTorsionAndCommutativity.lean#L1008) | `torsion_free_universal_realization` | Torsion-free universal single-axiom realization biconditional | `[propext]` |
| II | [L1209](file:///Volumes/Storage/tablarsssssa/Discovered/BeyondTorsionAndCommutativity.lean#L1209) | `unit_inv_of_poly_factor` | Polynomial factorization $tQ(t)-1 = K(t)F(t) \implies Q(A)A = I$ | `[propext]` |
| II | [L1311](file:///Volumes/Storage/tablarsssssa/Discovered/BeyondTorsionAndCommutativity.lean#L1311) | `supergolden_char0_infinite_order` | Char-$0$ infinite-order $\mathbb{Z}[\psi]$ (`extraRels = []`) | `[propext]` |
| II | [L1396](file:///Volumes/Storage/tablarsssssa/Discovered/BeyondTorsionAndCommutativity.lean#L1396) | `plastic_char0_infinite_order` | Char-$0$ infinite-order $\mathbb{Z}[\rho]$ ($t^3 - t - 1$) | `[propext]` |
| II | [L1489](file:///Volumes/Storage/tablarsssssa/Discovered/BeyondTorsionAndCommutativity.lean#L1489) | `golden_char0_infinite_order` | Char-$0$ infinite-order $\mathbb{Z}[\phi]$ ($t^2 - t - 1$) | `[propext]` |
| II | [L1593](file:///Volumes/Storage/tablarsssssa/Discovered/BeyondTorsionAndCommutativity.lean#L1593) | `quintic_S5_char0_infinite_order` | Char-$0$ infinite-order non-solvable $S_5$ quintic ($t^5 - t - 1$) | `[propext]` |
| II | [L1733](file:///Volumes/Storage/tablarsssssa/Discovered/BeyondTorsionAndCommutativity.lean#L1733) | `archimedean_half_barrier` | Archimedean radius-$\tfrac{1}{2}$ ball invariance (`PositiveConeRing`) | **ZERO** |
| II | [L1771](file:///Volumes/Storage/tablarsssssa/Discovered/BeyondTorsionAndCommutativity.lean#L1771) | `archimedean_half_barrier_nonvar` | Strict $[-2\sigma, 2\sigma]$ contraction of all non-variable terms | **ZERO** |
| II | [L1796](file:///Volumes/Storage/tablarsssssa/Discovered/BeyondTorsionAndCommutativity.lean#L1796) | `archimedean_no_subtraction` | No binary term expresses $x - y$ when $|\tau| \le \tfrac{1}{2}$ | **ZERO** |
| II | [L1823](file:///Volumes/Storage/tablarsssssa/Discovered/BeyondTorsionAndCommutativity.lean#L1823) | `archimedean_no_neg_or_inv` | No unary term expresses $-u$ or $\tau^{-1} u$ when $|\tau| < \tfrac{1}{2}$ | **ZERO** |
| II | [L2409](file:///Volumes/Storage/tablarsssssa/Discovered/BeyondTorsionAndCommutativity.lean#L2409) | `silver_ZSqrt2_impossibility` | Unconditional impossibility for Silver ratio $\mathbb{Z}[\sqrt{2}]$ | `[propext]` |
| II | [L2596](file:///Volumes/Storage/tablarsssssa/Discovered/BeyondTorsionAndCommutativity.lean#L2596) | `goldenSq_ZPhi2_impossibility` | Unconditional impossibility for $\mathbb{Z}[\phi^2]$ | `[propext]` |
| III | [L2640](file:///Volumes/Storage/tablarsssssa/Discovered/BeyondTorsionAndCommutativity.lean#L2640) | `affine_medial_of_comm` | Commuting $AB = BA \implies$ mediality | **ZERO** |
| III | [L2660](file:///Volumes/Storage/tablarsssssa/Discovered/BeyondTorsionAndCommutativity.lean#L2660) | `affine_commutativity_obstruction` | Both $A + B = 0$ and $A + B = I$ force $AB = BA$ and mediality | **ZERO** |
| III | [L2829](file:///Volumes/Storage/tablarsssssa/Discovered/BeyondTorsionAndCommutativity.lean#L2829) | `origin_e_automatic_linearity` | $(A+B)^2 = 0 \implies e = (w\ast w)\ast(w\ast w)$ constant idempotent & zero shift | **ZERO** |
| III | [L3007](file:///Volumes/Storage/tablarsssssa/Discovered/BeyondTorsionAndCommutativity.lean#L3007) | `clifford_cl11_single_axiom_realization` | Exact biconditional for left $\mathrm{Cl}_{1,1}(\mathbb{Z})$-modules & quotients | `[propext]` |
| III | [L3250](file:///Volumes/Storage/tablarsssssa/Discovered/BeyondTorsionAndCommutativity.lean#L3250) | `cl11_char0_noncomm_nonmedial` | Char-$0$ infinite non-commutative, non-medial $\mathrm{Cl}_{1,1}(\mathbb{Z})$ witness | `[propext]` |
| III | [L3358](file:///Volumes/Storage/tablarsssssa/Discovered/BeyondTorsionAndCommutativity.lean#L3358) | `m2_Fp_realization_and_full_span` | Full $M_2(\mathbb{F}_p)$ realization & 4-matrix-unit span for every odd prime $p$ | `[propext]` |
| III | [L3551](file:///Volumes/Storage/tablarsssssa/Discovered/BeyondTorsionAndCommutativity.lean#L3551) | `m2_F3_noncomm_nonmedial` | Concrete order-$9$ $M_2(\mathbb{F}_3)$ witness | `[propext]` |
| III | [L3559](file:///Volumes/Storage/tablarsssssa/Discovered/BeyondTorsionAndCommutativity.lean#L3559) | `m2_F5_noncomm_nonmedial` | Concrete order-$25$ $M_2(\mathbb{F}_5)$ witness | `[propext]` |
| III | [L4050](file:///Volumes/Storage/tablarsssssa/Discovered/BeyondTorsionAndCommutativity.lean#L4050) | `abGroup_prime_exp_card` | Constructive prime-exponent finite Abelian group cardinality ($m = p^d$) | `[propext]` |
| III | [L4354](file:///Volumes/Storage/tablarsssssa/Discovered/BeyondTorsionAndCommutativity.lean#L4354) | `cl11_mod_prime_exact_spectrum` | Exact finite spectrum $\{p^{2d} : d \ge 0\}$ for $\mathrm{Cl}_{1,1}(\mathbb{F}_p)$ | `[propext]` |
| III | [L4697](file:///Volumes/Storage/tablarsssssa/Discovered/BeyondTorsionAndCommutativity.lean#L4697) | `nilp_char2_single_axiom_realization` | General char-$2$ nilpotent-diagonal single-axiom realization biconditional | `[propext]` |
| III | [L5117](file:///Volumes/Storage/tablarsssssa/Discovered/BeyondTorsionAndCommutativity.lean#L5117) | `m3f2_order8_noncomm_nonmedial_and_full_span` | Order-$8$ $M_3(\mathbb{F}_2)$ full span & Hurwitz $(2,3,7)$ $\mathrm{PSL}_2(\mathbb{F}_7)$ | `[propext]` |
| III | [L5204](file:///Volumes/Storage/tablarsssssa/Discovered/BeyondTorsionAndCommutativity.lean#L5204) | `m3f2_exact_spectrum` | Exact finite spectrum $\{8^d : d \ge 0\}$ for `M3F2SingleAxiom` | `[propext]` |

*(The remaining 55 public theorems are standalone `AbGroup`, `IsAddEndo`, `zsmul`, `evalPoly`, and `evalNCWord`/`evalNCPoly` algebraic foundation lemmas—50 literal zero-axiom and 5 `[propext]`-only—all individually audited in Section 4 of [Discovered/BeyondTorsionAndCommutativity.lean](file:///Volumes/Storage/tablarsssssa/Discovered/BeyondTorsionAndCommutativity.lean#L5257-L5652).)*

---

## 8. Open Problems & Outlook

1. **Exact Characterization of Difference-Scaled Algebraic Units (Closing the Radius-$\tfrac{1}{2}$ Gap):** Theorem 2.6 proves that any algebraic unit $\alpha$ with a real conjugate $|\tau| < \tfrac{1}{2}$ cannot be inverted by a `UnaryInvTerm` in $x \ast y = \alpha(x - y)$, while Theorem 2.1 succeeds for $\mathbb{Z}[\phi]$, $\mathbb{Z}[\rho]$, $\mathbb{Z}[\psi]$, and $\mathbb{Z}[t]/(t^5 - t - 1)$, all of whose complex conjugates satisfy $|\sigma(\alpha)| > \tfrac{1}{2}$ (indeed, does $|\sigma(\alpha)| > \tfrac{1}{2}$ for *every* complex embedding $\sigma : \mathbb{Q}(\alpha) \hookrightarrow \mathbb{C}$—not merely real ones—suffice for the existence of a `UnaryInvTerm`? Note that a complex-disk variant of Theorem 2.6 immediately rules out $|\sigma(\alpha)| < \tfrac{1}{2}$ in $\mathbb{C}$ too!).
2. **Escaping the Radius-$\tfrac{1}{2}$ Barrier for $\mathbb{Z}[\sqrt{2}]$ via Non-Difference-Scaled Affine Laws:** Theorem 2.7 blocks $x \ast y = \tau(x - y)$ for $\mathbb{Z}[\sqrt{2}]$, not arbitrary affine laws $x \ast y = A x + B y$. Since $\sqrt{2}$ has conjugates $\pm \sqrt{2}$ with $|\pm \sqrt{2}| = \sqrt{2} > 1$, or shifting to $A + B \neq 0$, can a single pure-magma identity with $x \ast y = \delta x + (1 - \delta) y$ or a nilpotent-diagonal $2 \times 2$ representation realize $\mathbb{Z}[\sqrt{2}]\text{-}\mathbf{Mod}$ in characteristic $0$?
3. **Universal Realization of All Simple Matrix Algebras $M_n(\mathbb{F}_q)$ and Finite Simple Groups:** Our nilpotent-diagonal architecture realized $M_2(\mathbb{F}_p)$ (every odd prime $p$, exact spectrum $\{p^{2d}\}$) and $M_3(\mathbb{F}_2)$ / $\mathrm{PSL}_2(\mathbb{F}_7)$ (exact spectrum $\{8^d\}$). Notice that for any $n \ge 2$ and any prime power $q$, $M_n(\mathbb{F}_q)$ contains invertible generating pairs $(A, B)$ whose sum $A + B$ is a rank-$1$ nilpotent matrix ($E_{12}$, so $(A + B)^2 = 0$!). Does *every* simple matrix algebra $M_n(\mathbb{F}_q)$ ($n \ge 2$)—and every 2-generated finite simple group admitting a faithful representation with a rank-$1$ nilpotent sum $A + B$ (including alternating, Chevalley, and sporadic simple groups)—admit a single pure-magma identity with exact spectrum $\{q^{nd} : d \ge 0\}$?
4. **Quaternion Orders $\mathbb{H}_{\mathbb{Z}}$ and Arbitrary Characteristic-$0$ Non-Commutative Algebras:** Can the origin-$e$ nilpotent-diagonal method be extended to arbitrary-characteristic matrix algebras $M_n(\mathbb{Z})$ ($n \ge 3$) or Hurwitz quaternion orders (where $(A + B)^2 = 0$ fails over division rings, requiring a higher-nilpotency diagonal $(A + B)^k = 0$ or a non-nilpotent canonical idempotent)?

---

## References

- **R. H. Bruck (1944).** *Some results in the theory of quasigroups.* Trans. Amer. Math. Soc. **55**, 19–52.
- **G. Higman and B. H. Neumann (1952).** *Groups as groupoids with one law.* Publ. Math. Debrecen **2**, 215–221.
- **A. Hurwitz (1893).** *Über algebraische Gebilde mit eindeutigen Transformationen in sich.* Math. Ann. **41**, 403–442.
- **F. Klein (1879).** *Über die Transformation siebenter Ordnung der elliptischen Funktionen.* Math. Ann. **14**, 428–471.
- **W. McCune and R. Padmanabhan (1996).** *Automated Deduction in Equational Logic and Cubic Curves.* LNAI **1095**, Springer-Verlag.
- **D. C. Murdoch (1941).** *Structure of abelian quasi-groups.* Trans. Amer. Math. Soc. **49**, 392–409.
- **R. Padmanabhan and R. W. Quackenbush (1973).** *Equational theories of algebras with distributive congruences.* Proc. Amer. Math. Soc. **41**, 373–377.
- **A. Tarski (1938).** *Ein Beitrag zur Axiomatik der Abelschen Gruppen.* Fund. Math. **30**, 253–256.
- **K. Toyoda (1941).** *On axioms of linear functions.* Proc. Imp. Acad. Tokyo **17**, 221–227.
- **Companion Work (this repository):** [docs/universal_magma_realization_theorem.md](file:///Volumes/Storage/tablarsssssa/docs/universal_magma_realization_theorem.md), [docs/plastic_modular_magma_theorem.md](file:///Volumes/Storage/tablarsssssa/docs/plastic_modular_magma_theorem.md), [docs/fermat_mersenne_magma_spectrum.md](file:///Volumes/Storage/tablarsssssa/docs/fermat_mersenne_magma_spectrum.md).

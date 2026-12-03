# The Plastic–Modular Magma Theorem: Non-Abelian $S_3$ Cubic Spectra, Three-Way Categoricity Failure, and Weight-1 Modular Form Reciprocity from a Single Three-Variable Magma Identity

## Abstract

We introduce and completely classify a one-parameter family of three-variable single axioms in the language of pure magmas $(X, \ast)$:
$$M_{2m+1} \;\;:\;\;\; x \ast \Bigl(y \ast \bigl(z \ast L_y^{2m}(x)\bigr)\Bigr) \;=\; z \qquad (m \in \mathbb{N}),$$
where $L_y^0(w) = w$, $L_y^{k+1}(w) = y \ast L_y^k(w)$, and $M_{2m+1}$ contains $2m + 4$ binary operations. Whereas our previous family $E_{2m} : x \ast L_y^{2m}(z \ast (y \ast x)) = z$ lives over the Abelian quadratic ring $\mathbb{Z}[i]$ (where splitting is governed by congruence modulo $4$ via Kronecker–Weber), $M_{2m+1}$ breaks through the Abelian quadratic frontier into **non-Abelian $S_3$ cubic algebraic number theory**, governed by the **Plastic Constant** $\rho \approx 1.324718$ (the unique real root of $\rho^3 - \rho - 1 = 0$, field discriminant $-23$), **Pierce–Lehmer / Perrin numbers**, and the **weight-1 modular cusp form**
$$\eta(\tau)\,\eta(23\tau) \;=\; q \prod_{n \ge 1} (1 - q^n)(1 - q^{23n}) \;=\; \sum_{n \ge 1} a_n q^n \;\in\; S_1\!\bigl(\Gamma_0(23), \chi_{-23}\bigr).$$

We prove four main theorems for **every** $m \in \mathbb{N}$, fully machine-checked in standalone, zero-Mathlib Lean 4 (`Discovered/PlasticModularMagma.lean`, 11,471 lines, 36 public theorems):

1. **Universal Plastic-Module Rigidity (Zero Axioms).** Every model of $M_{2m+1}$ on an arbitrary set $X$ (finite or infinite) is unconditionally an idempotent, flexible, medial, two-sided distributive quasigroup. Fixing any basepoint $e_0 \in X$, the variety $\mathcal{V}(M_{2m+1})$ is equivalent—both on objects and on magma isomorphisms—to the category of modules over the cubic ring quotient
   $$R_m \;=\; \mathbb{Z}[\rho] / \bigl(\rho^{2m+5} - 1\bigr), \qquad \rho^3 = \rho + 1,$$
   with multiplication recovered by $x \ast y = \rho^2 x + (1 - \rho^2) y = \rho^2 x - \rho^{-1} y$ (equivalently $x \ast y = \rho^2(x - y) + y$). Every element of every model is annihilated by the **Pierce–Lehmer plastic norm**
   $$N_m \;:=\; \bigl|N_{K_{-23}/\mathbb{Q}}(\rho^{2m+5} - 1)\bigr| \;=\; \bigl|U_{2m+5} - V_{2m+5}\bigr| \;\ge\; 1,$$
   where $U_k = \operatorname{Tr}(\rho^k)$ is the Perrin sequence and $V_k = \operatorname{Tr}(\rho^{-k})$ is the reciprocal Perrin sequence.
2. **Complete Finite Spectrum for All $m \in \mathbb{N}$.** A finite set of cardinality $n \ge 1$ admits a model of $M_{2m+1}$ if and only if for every prime $p \mid n$:
   - $p \mid N_m$, and
   - if $x^3 - x - 1$ is irreducible over $\mathbb{F}_p$ (equivalently, the Fourier coefficient $a_p(\eta(\tau)\eta(23\tau)) = -1$, or $p = 2x^2 + xy + 3y^2$), then $3 \mid v_p(n)$.

   Crucially, because $N_{K_{-23}/\mathbb{Q}}(\rho) = +1$, **no** mixed prime ($a_p = 0$) can ever realize an isolated quadratic-field spectrum block $p^2$ without already having a linear root realizing $p$ itself (`Md_norm_one_no_pure_quadratic`), and the double root $r = 10$ at the ramified discriminant prime $p = 23$ satisfies $10^k \not\equiv 1 \pmod{23}$ for every odd $k$ (`Md_ramified_23_never_divides`).
3. **Complete Finite Categoricity Classification & Three-Way Failure Taxonomy.** The variety $\mathcal{V}(M_{2m+1})$ is finite-categorical (all finite models of a given order are isomorphic) if and only if for every prime $p \mid N_m$:
   $$v_p(N_m) \;=\; \begin{cases} 1 & \text{if } x^3 - x - 1 \text{ has a root in } \mathbb{F}_p \;\; (a_p \in \{0, 1, 2\}), \\ 3 & \text{if } x^3 - x - 1 \text{ is irreducible over } \mathbb{F}_p \;\; (a_p = -1). \end{cases}$$
   When this criterion fails, necessity splits into **three structurally distinct non-categoricity mechanisms**, two of which are algebraically impossible in quadratic $E_{2m}$:
   - **Type I (Hensel / Galois-ring lifting):** $M_{25}$ ($N_{12} = 59^2$, a **Plastic–Wieferich prime** where $\tilde{r} = 299$ lifts $r = 4$ to $\mathbb{Z}/59^2\mathbb{Z} \not\cong \mathbb{F}_{59}^2$ even though $59 \nmid 29$) and $M_{35}$ ($3^6 \mid N_{17}$, Galois ring $GR(9, 3) \not\cong \mathbb{F}_{27}^2$ at order $729$).
   - **Type II (Mixed-degree companion-matrix failure — impossible in $E_{2m}$):** $M_{227}$ ($43^3 \mid N_{113}$, $a_{43} = 0$, $r = 10$, pure Type II with no Hensel lift: $\mathbb{F}_{43^2} \not\cong \mathbb{F}_{43}^2$ at order $1849$).
   - **Type III (Prime-order three-way split — impossible in $E_{2m}$):** $M_{107}$ ($223^3 \mid N_{53}$, $a_{223} = 2$), exhibiting **three pairwise non-isomorphic models at the prime order $p = 223$** corresponding to $r \in \{33, 63, 127\}$.
4. **Universal Inert-Cubic Frobenius Realization & Modular Form Reciprocity.** For **every** inert cubic prime $p$ (every prime with $a_p(\eta(\tau)\eta(23\tau)) = -1$), $\rho^{p^2 + p + 1} = 1$ in $\mathbb{F}_p[\rho] \cong \mathbb{F}_{p^3}$ (`Md_inert_cubic_frobenius_universal`), producing an explicit $\mathbb{F}_{p^3}$-model of $M_{p^2 + p - 3}$ of exact order $p^3$ (`Md_inert_cubic_frobenius_magma`). In particular, $M_3$ ($N_1 = 8 = 2^3$), $M_5$ ($N_2 = 19$), $M_7$ ($N_3 = 23$, ramified), $M_9$ ($N_4 = 27 = 3^3$, characteristic $3$), and $M_{17}$ ($N_8 = 2^3 \cdot 43$) are all verified categorical with exact spectra, and the weight-1 modular reciprocity law $a_p(\eta(\tau)\eta(23\tau)) = \#\{r \in \mathbb{F}_p : r^3 = r + 1\} - 1$ is kernel-verified with **zero axioms** for all 25 primes $p < 100$.

---

## 1. Introduction: Breaking the Abelian Quadratic Frontier

In our companion study of the Fermat–Mersenne magma varieties
$$E_{2m} \;\;:\;\;\; x \ast L_y^{2m}\!\bigl(z \ast (y \ast x)\bigr) \;=\; z,$$
every finite model reduces to a module over the Gaussian quotient ring $\mathbb{Z}[i]/(2^{m+1} - i^m)$. Because $\mathbb{Q}(i)/\mathbb{Q}$ is an Abelian quadratic extension, the Kronecker–Weber theorem dictates that prime splitting in $\mathbb{Z}[i]$ is controlled solely by a congruence condition modulo $4$: primes $p \equiv 1 \pmod 4$ split (giving spectrum blocks $p$), primes $p \equiv 3 \pmod 4$ stay inert (giving blocks $p^2$), and $2$ never divides the odd modulus $\mathrm{charMod}(m)$. Furthermore, because a quadratic polynomial has degree $2$, a prime $p$ can produce at most two roots (and in $E_{2m}$ only the two conjugate roots $\pm i$ exist, never mixed linear-plus-quadratic splitting, and never characteristic $2$ or $3$ cubic blocks).

A natural question drives this paper:

> *Can a single, elementary three-variable pure-magma identity force an unconditional linear representation over a **non-Abelian** number field—escaping Kronecker–Weber so that its finite spectrum and categoricity are governed by an $S_3$ cubic Galois closure and the Fourier coefficients of a weight-1 modular cusp form?*

The answer is **yes**, achieved by moving the nested left-multiplication tower $L_y^{2m}$ onto the innermost variable $x$ inside a twisted four-operation seed:
$$M_{2m+1} \;\;:\;\;\; x \ast \Bigl(y \ast \bigl(z \ast L_y^{2m}(x)\bigr)\Bigr) \;=\; z \qquad (m \in \mathbb{N}).$$

For $m = 0$, $M_1$ is the 4-operation law $x \ast (y \ast (z \ast x)) = z$, which collapses to singletons ($|X| = 1$). At $m = 1$, $M_3$ is a 6-operation law whose smallest non-trivial finite model has order $8 = 2^3$ (an affine $\mathbb{F}_8$-space with no models of order $2$ or $4$). At $m = 2, 3, 4$, the minimum non-trivial finite model orders trace $19$, $23$ (the discriminant of $x^3 - x - 1$), and $27 = 3^3$ (an affine $\mathbb{F}_{27}$-space of characteristic $3$, impossible in $E_{2m}$).

The unifying reason is that $M_{2m+1}$ forces an unconditional medial idempotent quasigroup structure whose affine endomorphism $A(x) = x \ast e_0$ and $B(y) = e_0 \ast y$ satisfy the **plastic cubic relation**
$$B^3 \;=\; B - \mathrm{id} \quad \Longleftrightarrow \quad \rho^3 \;=\; \rho + 1 \qquad (\rho := -B^{-1}, \; A = \rho^2, \; B = 1 - \rho^2),$$
together with the single cyclotomic-like torsion relation
$$\rho^{2m+5} \;=\; \mathrm{id}.$$

### Why $K_{-23} = \mathbb{Q}(\rho)$ Breaks Every Abelian Constraint

The splitting field $L = \mathbb{Q}(\rho, \sqrt{-23})$ of $f(X) = X^3 - X - 1$ has Galois group $\mathrm{Gal}(L/\mathbb{Q}) \cong S_3$ and Hilbert class field tower over $\mathbb{Q}(\sqrt{-23})$ (whose class number is $h(-23) = 3$). By Artin reciprocity and Deligne–Serre's correspondence for odd two-dimensional Galois representations $\operatorname{Gal}(\overline{\mathbb{Q}}/\mathbb{Q}) \to \mathrm{GL}_2(\mathbb{C})$ factoring through $S_3$, the Frobenius traces of $L/\mathbb{Q}$ match the Fourier coefficients of the unique normalized weight-1 cusp form of level $23$ and nebentypus $\chi_{-23} = \left(\frac{-23}{\cdot}\right)$:
$$f_{23}(\tau) \;=\; \eta(\tau)\,\eta(23\tau) \;=\; q \prod_{n=1}^{\infty} (1 - q^n)(1 - q^{23n}) \;=\; \sum_{n=1}^{\infty} a_n q^n \;\in\; S_1\!\bigl(\Gamma_0(23), \chi_{-23}\bigr).$$
For every prime $p$, the splitting of $x^3 - x - 1 \pmod p$ is governed identically by $a_p$:

| Artin splitting class of $p$ in $K_{-23}$ | $a_p(\eta(\tau)\eta(23\tau))$ | $\chi_{-23}(p)$ | Binary quadratic form | Factorization of $x^3 - x - 1 \pmod p$ | Primitive finite block(s) in $M_{2m+1}$ |
|---|---:|---:|---|---|---|
| **Inert cubic** (density $1/3$) | $-1$ | $+1$ | $p = 2x^2 + xy + 3y^2$ | irreducible cubic | $p^3$ (strictly $3 \mid v_p(n)$!) |
| **Mixed linear + quadratic** (density $1/2$) | $0$ | $-1$ | none of disc $-23$ | $(x - r)(x^2 + rx + r^2 - 1)$ | $p$ (and $p^2$ only if $p^3 \mid N_m$!) |
| **Ramified discriminant** ($p = 23$) | $+1$ | $0$ | $23 = 1^2 + 1\cdot 2 + 6\cdot 2^2$ | $(x - 3)(x - 10)^2$ | $23$ (simple root $r = 3$ only; $r = 10$ forbidden!) |
| **Totally split** (density $1/6$) | $+2$ | $+1$ | $p = x^2 + xy + 6y^2$ | $(x - r_1)(x - r_2)(x - r_3)$ | $p$ (up to **3 non-isomorphic** models of order $p$!) |

Notice the profound contrast with Kronecker–Weber: both totally split primes ($a_p = 2$, e.g. $p = 59$) and inert cubic primes ($a_p = -1$, e.g. $p = 2, 3, 13, 29, 31, 41, 47, 71, 73$) have $\chi_{-23}(p) = +1$, yet **no congruence condition modulo any integer $N$** can separate $p = x^2 + xy + 6y^2$ from $p = 2x^2 + xy + 3y^2$. Thus the primes requiring cubic-power spectrum blocks $p^{3r}$ in $M_{2m+1}$ are genuinely non-Abelian—governed by binary quadratic form class-group splitting and the modular form $\eta(\tau)\eta(23\tau)$.

---

## 2. Related Work

**Medial quasigroups and linear representations.** Murdoch [1], Toyoda [2], and Bruck [3] proved that every medial quasigroup $(X, \ast)$ is a principal isotope of an Abelian group $(X, +)$ of the form $x \ast y = \alpha(x) + \beta(y) + c$ with commuting automorphisms $\alpha, \beta \in \mathrm{Aut}(X, +)$. When $(X, \ast)$ is idempotent, fixing any basepoint $e_0 \in X$ kills $c$ and gives $\alpha + \beta = \mathrm{id}$.

**Plastic quasigroups.** Vedran Krčadinac and Vladimir Volenec [4, 5] introduced *plastic quasigroups* (alongside their earlier $G_2$-quasigroups associated with cubic Pisot numbers [4]) by defining them as **idempotent medial quasigroups (IM-quasigroups)** satisfying the extra identity
$$a \cdot \bigl((a \cdot (a \cdot b)) \cdot b\bigr) \;=\; b.$$
Under the Murdoch–Toyoda–Bruck representation $x \cdot y = (1 - \alpha)x + \alpha y$ of an IM-quasigroup, this identity reduces to $(\alpha - 1)(\alpha^3 - \alpha - 1) = 0$; cancelling the invertible endomorphism $\alpha - 1$ yields unrestricted $\mathbb{Z}[\rho]$-modules (including characteristic-$0$ vector spaces over $\mathbb{R}$ or $\mathbb{C}$).

Our family $M_{2m+1}$ differs fundamentally from Krčadinac and Volenec's plastic quasigroups in three ways:
1. **Unconditional single-axiom pure-magma forcing.** In the variety of pure magmas, $a \cdot ((a \cdot (a \cdot b)) \cdot b) = b$ alone does not force quasigroup cancellation, idempotence, or mediality (for example, the right projection $x \cdot y = y$ satisfies it identically). By contrast, each $M_{2m+1} : x \ast (y \ast (z \ast L_y^{2m}(x))) = z$ is a *single* three-variable pure-magma identity that unconditionally forces idempotence (`Md_idem`), polynomial two-sided quasigroup inverses (`Md_quasigroup`), two-sided distributivity (`Md_ldist`, `Md_rdist`), and mediality (`Md_medial`), with zero auxiliary assumptions.
2. **Cyclotomic-like torsion quotients.** Rather than the unrestricted characteristic-$0$ ring $\mathbb{Z}[\rho]$, each $M_{2m+1}$ cuts out the exact finite-characteristic quotient $\mathbb{Z}[\rho]/(\rho^{2m+5} - 1)$ with affine operation $x \ast y = \rho^2 x + (1 - \rho^2)y = \rho^2 x - \rho^{-1}y$.
3. **Complete finite spectrum and finite categoricity.** Krčadinac and Volenec did not study torsion subvarieties, finite spectra, or finite categoricity; Theorems 4.2–4.4 below completely classify both the finite spectrum and finite categoricity of $M_{2m+1}$ for every $m \in \mathbb{N}$ via Pierce–Lehmer / Perrin norms and the weight-1 cusp form $\eta(\tau)\eta(23\tau)$.

---

## 3. Preliminaries and Core Definitions

Throughout, $\mathbb{N} = \{0, 1, 2, \dots\}$. For a magma $(X, \ast)$, define left-multiplication iteration by $L_y^0(w) = w$ and $L_y^{k+1}(w) = y \ast L_y^k(w)$. Define:
$$\mathrm{SatisfiesMd}(m, \ast) \;\;:\Longleftrightarrow\;\; \forall x, y, z \in X,\;\; x \ast \Bigl(y \ast \bigl(z \ast L_y^{2m}(x)\bigr)\Bigr) \;=\; z.$$
Two magmas $(X, \ast_1)$ and $(Y, \ast_2)$ are isomorphic ($\mathrm{MagmaIso}(\ast_1, \ast_2)$) if there exist mutually inverse maps $f : X \to Y$ and $g : Y \to X$ with $f(x \ast_1 y) = f(x) \ast_2 f(y)$.

### Plastic Powers, Pierce–Lehmer Norms, and Perrin Numbers

In the maximal order $\mathcal{O}_{K_{-23}} = \mathbb{Z}[\rho]$ ($\rho^3 = \rho + 1$), define the exact coordinate triple $(a_k, b_k, c_k) \in \mathbb{N}^3$ (`plasticPow k`) by $\rho^k = a_k + b_k \rho + c_k \rho^2$:
$$(a_0, b_0, c_0) = (1, 0, 0), \qquad (a_{k+1}, b_{k+1}, c_{k+1}) = (c_k,\; a_k + c_k,\; b_k).$$
The multiplication matrix of $\alpha = x + y \rho + z \rho^2 \in \mathbb{Z}[\rho]$ in the basis $(1, \rho, \rho^2)$ is
$$M(x, y, z) \;=\; \begin{pmatrix} x & z & y \\ y & x + z & y + z \\ z & y & x + z \end{pmatrix},$$
whose determinant is the algebraic field norm
$$N_{\mathbb{Z}[\rho]}(x, y, z) \;=\; x^3 + y^3 + z^3 + 2x^2 z + x z^2 - x y^2 - 3 x y z - y z^2.$$
For each $m \in \mathbb{N}$, define the **$m$-th Pierce–Lehmer plastic norm** (`pierceLehmerNorm m`):
$$N_m \;:=\; \bigl|N_{\mathbb{Z}[\rho]}(a_{2m+5} - 1,\; b_{2m+5},\; c_{2m+5})\bigr| \;=\; \bigl|N_{K_{-23}/\mathbb{Q}}(\rho^{2m+5} - 1)\bigr|.$$

Define the Perrin sequence $U_k = \operatorname{Tr}(\rho^k)$ and the reciprocal Perrin sequence $V_k = \operatorname{Tr}(\rho^{-k})$ by
$$U_0 = 3,\; U_1 = 0,\; U_2 = 2,\; U_{k+3} = U_{k+1} + U_k,$$
$$V_0 = 3,\; V_1 = -1,\; V_2 = 1,\; V_{k+3} = V_k - V_{k+2}.$$
Because $\rho_1 \rho_2 \rho_3 = 1$, expanding $\prod_{i=1}^3 (\rho_i^k - 1) = 1 - \sum \rho_i^k + \sum \rho_i^{-k} - 1$ immediately suggests $N_m = |U_{2m+5} - V_{2m+5}|$, which we prove algebraically from scratch in Section 4.

---

## 4. Main Theorems

### Theorem 4.1 (Part I — Universal Plastic-Module Equivalence and Norm Annihilation)
*Lean: `Md_idem`, `Md_quasigroup`, `Md_ldist`, `Md_rdist`, `Md_abelian_and_plastic`, `Md_medial`, `Md_iff_Plastic_module`, `Md_iso_iff_Plastic_iso`, `Md_norm_annihilates`, `M1_trivial` (all **ZERO axioms**); `pierceLehmerNorm_pos`, `pierceLehmerNorm_eq_perrin_diff` (`[propext]` only).*

Let $m \in \mathbb{N}$, let $X$ be any type (finite or infinite), let $\ast : X \to X \to X$, and fix any basepoint $e_0 \in X$.

1. **(Unconditional algebraic rigidity)** If $\mathrm{SatisfiesMd}(m, \ast)$, then $(X, \ast)$ is an idempotent, flexible, medial, two-sided distributive quasigroup.
2. **(Bidirectional $\mathbb{Z}[\rho]/(\rho^{2m+5}-1)$-module equivalence)** $\mathrm{SatisfiesMd}(m, \ast)$ holds if and only if there exist an Abelian group structure $(X, +, e_0, -)$ and an additive automorphism $\rho : X \to X$ satisfying, for all $x, y \in X$:
   - $\rho^3(x) = \rho(x) + x$,
   - $\rho^{2m+5}(x) = x$, and
   - $x \ast y = \rho^2(x) + (y - \rho^2(y))$ (equivalently $x \ast y = \rho^2(x) - \rho^{-1}(y)$, since $1 - \rho^2 = -\rho^{-1}$ in $\mathbb{Z}[\rho]$).

   Conversely, from any model $(X, \ast, e_0)$, the isotopic Abelian group and plastic operator are explicitly recovered by
   $$x + y \;:=\; \bigl(e_0 \ast L_{e_0}^{2m}(x)\bigr) \ast \bigl(y \ast e_0\bigr), \qquad \rho(x) \;:=\; e_0 \ast \bigl(e_0 \ast L_{e_0}^{2m+1}(x)\bigr).$$
3. **(Isomorphism equivalence)** Two pointed models $(X, \ast_1, e_{01})$ and $(Y, \ast_2, e_{02})$ of $M_{2m+1}$ are isomorphic as magmas if and only if their canonical isotopic $(+, \rho)$-modules are isomorphic.
4. **(Universal Pierce–Lehmer norm annihilation & Perrin formula)** For every $m \in \mathbb{N}$:
   - $N_m = |U_{2m+5} - V_{2m+5}| \ge 1$ (`pierceLehmerNorm_pos`, `pierceLehmerNorm_eq_perrin_diff`);
   - in every model of $M_{2m+1}$, every element satisfies $N_m \bullet x = e_0$ (`Md_norm_annihilates`);
   - for $m = 0$ ($M_1$, 4 operations), $N_0 = 1$, so every model is trivial: $\forall x, y \in X,\; x = y$ (`M1_trivial`).

### Theorem 4.2 (Part II — Norm-One Obstruction Laws & Complete Finite Spectrum)
*Lean: `Md_ramified_23_never_divides`, `Md_norm_one_split_all_three`, `Md_norm_one_no_pure_quadratic`, `exists_plastic_root_of_dvd_norm`, `plastic_root_simple_of_pow`, `Md_complete_finite_spectrum` (`[propext]` only).*

1. **(Ramified $23$ double-root exclusion)** For every $m \in \mathbb{N}$, the double root $r = 10$ of $x^3 - x - 1 \equiv (x - 3)(x - 10)^2 \pmod{23}$ satisfies $10^{2m+5} \not\equiv 1 \pmod{23}$. Consequently, only the simple root $r = 3$ (of odd order $11$) ever contributes to $M_{2m+1}$.
2. **(Norm-one obstruction against pure quadratic blocks)** Let $p$ be a prime and let $r \in \mathbb{F}_p$ be a root of $r^3 = r + 1$. Write $Q_r = \begin{pmatrix} 0 & 1 - r^2 \\ 1 & -r \end{pmatrix}$ for the companion matrix of the residual quadratic factor $x^2 + r x + (r^2 - 1)$ of $x^3 - x - 1$. Then:
   - $\det(Q_r) = r^2 - 1 = r^{-1} \pmod p$;
   - if $Q_r^{2m+5} \equiv I_2 \pmod p$, taking determinants forces $r^{-(2m+5)} \equiv 1 \pmod p$, hence $r^{2m+5} \equiv 1 \pmod p$!

   Therefore, **no** mixed prime ($a_p = 0$) can ever realize an irreducible quadratic-field model $\mathbb{F}_{p^2}$ at $M_{2m+1}$ without *already* admitting a linear model $\mathbb{F}_p$ of order $p$. Likewise, for a totally split prime with roots $r_1, r_2, r_3$, if $r_1^{2m+5} \equiv r_2^{2m+5} \equiv 1 \pmod p$, then $r_1 r_2 r_3 = 1$ forces $r_3^{2m+5} \equiv 1 \pmod p$ as well (`Md_norm_one_split_all_three`).
3. **(Complete Finite Spectrum Theorem)** Define `HasPlasticSpectrum m n` to hold if and only if $n \ge 1$ and for every prime $p \mid n$:
   - $p \mid N_m$, and
   - if $x^3 - x - 1$ has no root in $\mathbb{F}_p$ (`¬ HasPlasticRootMod p`), then $3 \mid v_p(n)$.

   Then for **every** $m \in \mathbb{N}$ and **every** integer $n \ge 1$:
   $$\bigl(\exists \ast : \mathrm{Fin}\,n \to \mathrm{Fin}\,n \to \mathrm{Fin}\,n,\;\; \mathrm{SatisfiesMd}(m, \ast)\bigr) \;\;\Longleftrightarrow\;\; \mathrm{HasPlasticSpectrum}(m, n).$$

### Theorem 4.3 (Part III — Complete Finite Categoricity Classification)
*Lean: `Md_complete_finite_categoricity` (`[propext]` only).*

Call $M_{2m+1}$ *finite-categorical* (`IsFinCategoricalM m`) if for every $n \ge 1$ and every pair $\ast_1, \ast_2$ on $\mathrm{Fin}\,n$ satisfying $M_{2m+1}$, we have $\mathrm{MagmaIso}(\ast_1, \ast_2)$. Define the arithmetic predicate `IsPlasticCatNorm m` to mean that for every prime $p \mid N_m$:
- if $\mathrm{HasPlasticRootMod}(p)$, then $v_p(N_m) = 1$;
- if $\neg \mathrm{HasPlasticRootMod}(p)$ (i.e. $p$ is inert cubic), then $v_p(N_m) = 3$.

Then for **every** $m \in \mathbb{N}$:
$$\mathrm{IsFinCategoricalM}(m) \;\;\Longleftrightarrow\;\; \mathrm{IsPlasticCatNorm}(m).$$

#### The Exact Three-Way Failure Taxonomy (Necessity Proof)

Whenever $\mathrm{IsPlasticCatNorm}(m)$ fails at a prime $p \mid N_m$, the algebraic norm factorization
$$N_m \equiv \prod_{i} (r_i^{2m+5} - 1) \pmod{p^2} \quad\text{or}\quad N_m \equiv (r^{2m+5} - 1) \det(Q_r^{2m+5} - I_2) \pmod{p^2}$$
forces **exactly one** of three mutually exhaustive structural obstructions, each producing an explicit non-isomorphic pair of finite models of identical cardinality:

| Failure Type | Arithmetic Condition at $p \mid N_m$ | Non-Isomorphic Model Pair | Order | Possible in Quadratic $E_{2m}$? | First Witness in $M_{2m+1}$ |
|---|---|---|---:|:---:|---|
| **Type I-split (Hensel lift)** | $v_p(N_m) \ge 2$, unique active root $r \in \mathbb{F}_p$, Hensel lift $\tilde{r}^{2m+5} \equiv 1 \pmod{p^2}$ | $\mathbb{Z}/p^2\mathbb{Z}_{\tilde{r}} \;\not\cong\; \mathbb{F}_{p,r}^2$ | $p^2$ | Yes ($E_{66}$, $p=17$) | **$M_{25}$** ($p=59$, Plastic–Wieferich!) |
| **Type I-inert (Galois ring)** | $p$ inert cubic ($a_p = -1$), $v_p(N_m) \ge 6$ | $GR(p^2, 3) \;\not\cong\; \mathbb{F}_{p^3}^2$ | $p^6$ | Inert analogue ($E_4$, $3^4$) | **$M_{35}$** ($p=3$, order $729$) |
| **Type II (Mixed-degree companion)** | $a_p = 0$, $v_p(N_m) \ge 3$, $r^{2m+5} \equiv 1$ and $Q_r^{2m+5} \equiv I_2 \pmod p$ | $\mathbb{F}_{p^2, Q_r} \;\not\cong\; \mathbb{F}_{p,r}^2$ | $p^2$ | **IMPOSSIBLE** | **$M_{227}$** ($p=43$, order $1849$, pure!) |
| **Type III (Prime-order 3-way split)** | $a_p = 2$, $v_p(N_m) \ge 3$, all 3 roots $r_1, r_2, r_3$ satisfy $r_i^{2m+5} \equiv 1 \pmod p$ | $\mathbb{F}_{p, r_1} \not\cong \mathbb{F}_{p, r_2} \not\cong \mathbb{F}_{p, r_3}$ | **$p$ (prime!)** | **IMPOSSIBLE** (max 2 roots, only even $m$) | **$M_{107}$** ($p=223$, 3 models of order $223$) |

### Theorem 4.4 (Part IV — Universal Inert-Cubic Frobenius Realization & Weight-1 Modular Reciprocity)
*Lean: `Md_inert_cubic_frobenius_universal`, `Md_inert_cubic_frobenius_magma`, `eta23_inert_cubic_primes_below_100` (`[propext]` only); `eta23_reciprocity_table` (**ZERO axioms**).*

1. **(Universal Frobenius Theorem in $\mathbb{F}_{p^3}$)** For **every** inert cubic prime $p$ (`IsInertCubicPrime p`, i.e., $p$ prime and $x^3 - x - 1$ irreducible over $\mathbb{F}_p$), in the finite field $\mathbb{F}_{p^3} \cong \mathbb{F}_p[\rho]/(\rho^3 - \rho - 1)$ the plastic generator satisfies
   $$\rho^{p^2 + p + 1} \;=\; N_{\mathbb{F}_{p^3}/\mathbb{F}_p}(\rho) \;=\; 1.$$
   Since $p^2 + p + 1$ is always odd and $\ge 7$, setting $m_p := (p^2 + p - 4)/2 \in \mathbb{N}$ gives $2 m_p + 5 = p^2 + p + 1$ and yields an explicit $\mathbb{F}_{p^3}$-model (`opCubicRing`) of $M_{p^2 + p - 3}$ of exact cardinality $p^3$, while $M_{p^2 + p - 3}$ admits no model of order $p$ or $p^2$.
2. **(Weight-1 Modular Form Reciprocity)** For every prime $p < 100$ (all 25 primes, spanning all four Artin classes $a_p \in \{-1, 0, 1, 2\}$),
   $$a_p\bigl(\eta(\tau)\,\eta(23\tau)\bigr) \;=\; \#\bigl\{r \in \mathbb{F}_p : r^3 = r + 1\bigr\} - 1,$$
   and every prime $p < 100$ with $a_p = -1$ ($p \in \{2, 3, 13, 29, 31, 41, 47, 71, 73\}$) is certified `IsInertCubicPrime p`, hence unconditionally realized as a cubic-power model $\mathbb{F}_{p^3}$ of $M_{p^2 + p - 3}$.

---

## 5. Proof Architecture and Key Innovations

The complete formalization is self-contained with **zero Mathlib dependencies** and uses **no classical choice (`Classical.choice`) and no quotients (`Quot.sound`)**. Five mathematical and proof-engineering levers make this possible:

### 5.1 Pure-Equational Extraction of the Plastic Operator (Section 3, Zero Axioms)

Starting strictly from $x \ast (y \ast (z \ast L_y^{2m}(x))) = z$:

1. **Idempotence & Quasigroup Cancellation.** Setting $x = y$ and unfolding yields $L_x$ bijectivity, idempotence $x \ast x = x$ (`Md_idem`), left key reduction (`Md_lkr`), flexibility $(x \ast y) \ast x = x \ast (y \ast x)$ (`Md_flex1`), and explicit two-sided polynomial quasigroup inverses (`Md_quasigroup`).
2. **Distributivity & Mediality.** Deriving the vanishing identity (`Md_vanishX`) and inner-swap identity (`Md_swap`) establishes left and right self-distributivity (`Md_ldist`, `Md_rdist`), which via the isotopic Abelian group
   $$x + y := \bigl(e_0 \ast L_{e_0}^{2m}(x)\bigr) \ast (y \ast e_0)$$
   yields commutativity, associativity, mediality $(x \ast y) \ast (u \ast v) = (x \ast u) \ast (y \ast v)$ (`Md_medial`), and the exact Toyoda–Bruck affine form $x \ast y = A(x) + B(y)$ with $A + B = \mathrm{id}$.
3. **The Plastic Law.** Defining $\rho(x) := e_0 \ast (e_0 \ast L_{e_0}^{2m+1}(x))$ turns the original identity $M_{2m+1}$ into the two simultaneous operator equations $\rho^3 = \rho + \mathrm{id}$ and $\rho^{2m+5} = \mathrm{id}$, with $A = \rho^2$ and $B = \mathrm{id} - \rho^2$ (`Md_abelian_and_plastic`, `Md_iff_Plastic_module`).

### 5.2 Pure-`Nat` Adjugate Norm Annihilation & Certified Multivariate `Int`-Polynomial Lever (Sections 4–5)

In any Abelian group $(X, +)$ carrying $\rho$ with $\rho^3 = \rho + \mathrm{id}$ and $\rho^{2m+5} = \mathrm{id}$, the element $\alpha = \rho^{2m+5} - 1 = (a - 1) + b \rho + c \rho^2$ annihilates every $x \in X$. Multiplying by the classical adjugate matrix $\operatorname{adj}(M(a-1, b, c))$ in $\mathbb{Z}[\rho]$ yields the scalar relation
$$N_{\mathbb{Z}[\rho]}(a-1, b, c) \bullet x \;=\; e_0$$
purely in equational Abelian-group arithmetic (`Md_norm_annihilates`, zero axioms!).

To prove $N_m = |U_{2m+5} - V_{2m+5}|$ (`pierceLehmerNorm_eq_perrin_diff`) and the master determinant factorizations modulo $p^2$ cleanly without `ring`, we built a tiny reflective normalizer `pexpr_eq_of_norm` over 4-variable integer polynomials (`PExpr`) in Section 5—a 60-line certified lever reused across Sections 5, 7, 9, and 10.

### 5.3 Universal Cubic Frobenius Theorem Without Galois Theory Libraries (Section 7B)

To prove $\rho^{p^2 + p + 1} = 1$ in $\mathbb{F}_p[\rho]$ for **all** inert cubic primes $p$ without Mathlib's finite-field or Galois-theory stack, we formalize $\mathbb{F}_p[\rho]$ explicitly as triples $(u, v, w) \in (\mathbb{Z}/p\mathbb{Z})^3$:

1. **Field inverse via Euclidean algorithm / resultant:** Since $x^3 - x - 1$ has no root in $\mathbb{F}_p$, it is irreducible over $\mathbb{F}_p$, so every nonzero triple has an explicit multiplicative inverse (`f3_inv`).
2. **Freshman's Dream:** Proving the binomial theorem in $\mathbb{F}_p[\rho]$ and $p \mid \binom{p}{j}$ for $0 < j < p$ shows $(z_1 + z_2)^p = z_1^p + z_2^p$.
3. **Synthetic Division & Frobenius Fixed Field:** Any degree-$d$ polynomial over the field $\mathbb{F}_p[\rho]$ has at most $d$ roots. Since the $p$ elements of $\mathbb{F}_p$ already satisfy $z^p = z$, we get the exact fixed-field characterization $z^p = z \iff z \in \mathbb{F}_p$!
4. **Symmetric Vieta Identity:** Applying Frobenius to $\rho^3 - \rho - 1 = 0$ shows that $\rho$, $\rho^p$, and $\rho^{p^2}$ are the three **distinct** roots of $X^3 - X - 1$ in $\mathbb{F}_p[\rho]$ (distinctness holds because $\rho^p = \rho$ would force $\rho \in \mathbb{F}_p$, contradicting irreducibility). Multiplying $(X - \rho)(X - \rho^p)(X - \rho^{p^2}) = X^3 - X - 1$ equates the constant term to
   $$\rho \cdot \rho^p \cdot \rho^{p^2} \;=\; \rho^{p^2 + p + 1} \;=\; 1.$$

### 5.4 Inert-Cubic Cube Reduction & Constructive Projective Vector-Space Engines (Section 9)

Proving **categoricity sufficiency** (`IsPlasticCatNorm m → IsFinCategoricalM m`) without Mathlib's structure theorem for finitely generated modules over PIDs required two clean structural insights:

1. **Inert-Cubic Cube Reduction (`Md_inert_prime_div_cube_annihilates`):** When $p$ is inert cubic with $v_p(N_m) = 3$, write $N_m = p^3 Q$ with $p \nmid Q$. Because $p \mid N_m$ and $x^3 - x - 1$ is irreducible over $\mathbb{F}_p$, all three coordinates $(a - 1, b, c)$ of $\rho^{2m+5} - 1$ are divisible by $p$. Dividing by $p$ gives $\alpha = p \cdot \beta$ in $\mathbb{Z}[\rho]$ with $N(\beta) = Q$. Applying pure-`Nat` adjugate annihilation to $y = p \bullet x$ (which is annihilated by $\beta$!) proves
   $$(p \cdot Q) \bullet x \;=\; e_0 \qquad \forall x \in X!$$
   Thus every $p$-primary component of a finite $M_{2m+1}$-model has exponent dividing $p$ (not $p^3$!), making it an $\mathbb{F}_{p^3}$-vector space!
2. **Projective Splitting Engines (`fin_vec_Fp_engine`, `fin_vec_F3_engine`):** Instead of maintaining cumbersome dimension-counting bijections across `Fin (p^k)`, we prove by strong induction on $|X|$ a **simultaneous** pair of properties for every finite $\mathbb{F}_p$-space (resp. $\mathbb{F}_{p^3}$-space):
   - *(Projectivity / splitting)* Any surjective linear map onto a subspace splits via a linear section;
   - *(Uniqueness)* Any two finite $\mathbb{F}_p$-spaces (resp. $\mathbb{F}_{p^3}$-spaces) of the same cardinality are linearly isomorphic.

   Combined with CRT primary decomposition (`fin_abelian_crt_split`) and the uniqueness of the active root when $v_p(N_m) = 1$ (`Md_split_unique_scalar`), this closes categoricity sufficiency in full generality with `[propext]` only!

---

## 6. Concrete Classification Tables

### 6.1 The First 18 Laws $M_1$ through $M_{35}$ (Plus Key Non-Categoricity Witnesses)

Every value of $N_m = |U_{2m+5} - V_{2m+5}|$, its prime factorization, spectrum, and categoricity status for $m = 0, \dots, 17$ plus the flagship Type III ($M_{107}$) and Type II ($M_{227}$) witnesses:

| $m$ | Law | Ops | $k = 2m+5$ | $U_k$ | $V_k$ | Pierce–Lehmer Norm $N_m$ | Exact Finite Spectrum | Categorical? | Lean 4 Certified |
|---:|---|---:|---:|---:|---:|---|---|---:|:---:|
| $0$ | $M_1$ | $4$ | $5$ | $5$ | $4$ | $1$ | $\{1\}$ (trivial) | Yes | `M1_trivial` |
| $1$ | **$M_3$** | $6$ | $7$ | $7$ | $-1$ | $8 = 2^3$ | $\{8^r\}$ ($a_2 = -1$ inert) | **Yes** | `M3_exact_cubic_spectrum_and_categorical` |
| $2$ | **$M_5$** | $8$ | $9$ | $12$ | $-7$ | $19$ | $\{19^r\}$ ($a_{19} = 0$) | **Yes** | `M5_exact_spectrum_and_categorical` |
| $3$ | **$M_7$** | $10$ | $11$ | $22$ | $-1$ | $23$ | $\{23^r\}$ ($a_{23} = 1$, ramified!) | **Yes** | `M7_ramified_23_spectrum_and_categorical` |
| $4$ | **$M_9$** | $12$ | $13$ | $39$ | $12$ | $27 = 3^3$ | $\{27^r\}$ ($a_3 = -1$, char 3!) | **Yes** | `M9_char3_cubic_spectrum_and_categorical` |
| $5$ | $M_{11}$ | $14$ | $15$ | $68$ | $7$ | $61$ | $\{61^r\}$ | Yes | via General Thms 4.2–4.3 |
| $6$ | $M_{13}$ | $16$ | $17$ | $119$ | $-18$ | $137$ | $\{137^r\}$ | Yes | via General Thms 4.2–4.3 |
| $7$ | $M_{15}$ | $18$ | $19$ | $209$ | $-20$ | $229$ | $\{229^r\}$ | Yes | via General Thms 4.2–4.3 |
| $8$ | **$M_{17}$** | $20$ | $21$ | $367$ | $23$ | $344 = 2^3 \cdot 43$ | $\{8^a \cdot 43^b\}$ (mixed!) | **Yes** | `M17_mixed_cubic_linear_spectrum_and_categorical` |
| $9$ | $M_{19}$ | $22$ | $23$ | $644$ | $45$ | $599$ | $\{599^r\}$ | Yes | via General Thms 4.2–4.3 |
| $10$ | $M_{21}$ | $24$ | $25$ | $1130$ | $-21$ | $1151$ | $\{1151^r\}$ | Yes | via General Thms 4.2–4.3 |
| $11$ | $M_{23}$ | $26$ | $27$ | $1983$ | $-88$ | $2071 = 19 \cdot 109$ | $\{19^a \cdot 109^b\}$ | Yes | via General Thms 4.2–4.3 |
| $12$ | **$M_{25}$** | $28$ | $29$ | $3480$ | $-1$ | $3481 = 59^2$ | $\{59^r\}$ | **NO (Type I-split: Plastic–Wieferich!)** | `M25_typeI_hensel_square_noncategorical` |
| $13$ | $M_{27}$ | $30$ | $31$ | $6107$ | $154$ | $5953$ | $\{5953^r\}$ | Yes | via General Thms 4.2–4.3 |
| $14$ | $M_{29}$ | $32$ | $33$ | $10717$ | $68$ | $10649 = 23 \cdot 463$ | $\{23^a \cdot 463^b\}$ | Yes | via General Thms 4.2–4.3 |
| $15$ | $M_{31}$ | $34$ | $35$ | $18807$ | $-241$ | $19048 = 2^3 \cdot 2381$ | $\{8^a \cdot 2381^b\}$ | Yes | via General Thms 4.2–4.3 |
| $16$ | $M_{33}$ | $36$ | $37$ | $33004$ | $-223$ | $33227 = 149 \cdot 223$ | $\{149^a \cdot 223^b\}$ | Yes | via General Thms 4.2–4.3 |
| $17$ | **$M_{35}$** | $38$ | $39$ | $57918$ | $327$ | $57591 = 3^6 \cdot 79$ | $\{27^a \cdot 79^b\}$ | **NO (Type I-inert: $GR(9,3) \not\cong \mathbb{F}_{27}^2$)** | `M35_typeI_inert_cubic_galois_ring_noncategorical` |
| $53$ | **$M_{107}$** | $110$ | $111$ | $3.71 \times 10^{13}$ | — | $223^3 \mid N_{53}$ | $223 \in \mathrm{Spec}$ (**3 models at order 223!**) | **NO (Type III: 3-way prime-order split!)** | `M107_typeIII_prime_order_three_models` |
| $113$ | **$M_{227}$** | $230$ | $231$ | $1.68 \times 10^{28}$ | — | $43^3 \mid N_{113}$ | $43^2 = 1849$: $\mathbb{F}_{43^2} \not\cong \mathbb{F}_{43}^2$ | **NO (Pure Type II: mixed companion!)** | `M227_typeII_mixed_degree_noncategorical` |

#### Three Structural Highlights

1. **$M_{25}$ (`m = 12`) and the Plastic–Wieferich Prime $p = 59$:** The prime $59$ splits completely in $K_{-23}$ ($a_{59} = 2$), with roots $\{4, 13, 42\}$. Roots $13$ and $42$ have even order $58$, so only $r = 4$ (odd order $29$) enters $M_{25}$. Remarkably, even though $59 \nmid 29$, the unique Hensel lift $\tilde{r} = 299 \in \mathbb{Z}/59^2\mathbb{Z}$ satisfies $299^{29} \equiv 1 \pmod{59^2}$ (hence $299^{58} \equiv 1 \pmod{59^2}$). Thus $p = 59$ is a **Plastic–Wieferich prime**, causing $M_{25}$ to be the very first non-categorical law in the entire tower!
2. **$M_{107}$ (`m = 53`) and Prime-Order Three-Way Splitting at $p = 223$:** At $M_{33}$ ($k = 37$), only the root $r = 33$ (of order $37$) divides $N_{16} = 149 \cdot 223$, so $M_{33}$ is categorical at order $223$. At $k = 3 \cdot 37 = 111$ ($M_{107}$), the remaining two roots $r = 63$ and $r = 127$ (both of order $111$) join simultaneously, yielding **three pairwise non-isomorphic models of prime order $223$**.
3. **$M_{227}$ (`m = 113`) as a Pure Type II Witness at $p = 43$:** At $p = 43$ ($a_{43} = 0$), $x^3 - x - 1 \equiv (x - 10)(x^2 + 10x + 13) \pmod{43}$. For $k = 231 = (43^2 - 1)/8$, the Hensel lift $\tilde{r} = 1429 \pmod{43^2}$ satisfies $1429^{231} \equiv 1291 \not\equiv 1 \pmod{43^2}$, so **no** cyclic $\mathbb{Z}/43^2\mathbb{Z}$ model exists. Instead, both $\mathbb{F}_{43}^2$ ($10^{231} \equiv 1 \pmod{43}$) and the irreducible quadratic-field model $\mathbb{F}_{43^2}$ ($Q_{10}^{231} \equiv I_2 \pmod{43}$) exist at order $43^2 = 1849$ and are non-isomorphic.

### 6.2 Weight-1 Modular Form Reciprocity Table ($p < 100$)

Verified with **zero axioms** in `eta23_reciprocity_table` and certified inert-cubic in `eta23_inert_cubic_primes_below_100`:

| $p$ | $a_p(\eta(\tau)\eta(23\tau))$ | $\chi_{-23}(p)$ | Roots of $x^3 - x - 1 \pmod p$ | Quadratic Form Representation | First $M_{2m+1}$ Realizing $p$ | Primitive Block |
|---:|---:|---:|---|---|---|---:|
| $2$ | **$-1$** | $+1$ | $\emptyset$ (inert cubic) | $2 = 2(1)^2 + 1\cdot 0 + 3(0)^2$ | $M_3$ ($m = 1$) | $2^3 = 8$ |
| $3$ | **$-1$** | $+1$ | $\emptyset$ (inert cubic) | $3 = 2(0)^2 + 0\cdot 1 + 3(1)^2$ | $M_9$ ($m = 4$) | $3^3 = 27$ |
| $5$ | $0$ | $-1$ | $\{2\}$ (even ord $4$) | — | never (even ord) | — |
| $7$ | $0$ | $-1$ | $\{5\}$ (even ord $6$) | — | never (even ord) | — |
| $11$ | $0$ | $-1$ | $\{6\}$ (even ord $10$) | — | never (even ord) | — |
| $13$ | **$-1$** | $+1$ | $\emptyset$ (inert cubic) | $13 = 2(2)^2 + 2\cdot 1 + 3(1)^2$ | $M_{179}$ ($m = 89$) | $13^3 = 2197$ |
| $17$ | $0$ | $-1$ | $\{5\}$ (even ord $16$) | — | never (even ord) | — |
| $19$ | $0$ | $-1$ | $\{6\}$ (odd ord $9$) | — | $M_5$ ($m = 2$) | $19$ |
| $23$ | **$+1$** | $0$ | $\{3, 10\}$ (ramified: $3$ ord $11$, $10$ ord $22$) | $23 = 1^2 + 1\cdot 2 + 6(2)^2$ | $M_7$ ($m = 3$) | $23$ |
| $29$ | **$-1$** | $+1$ | $\emptyset$ (inert cubic) | $29 = 2(-2)^2 + (-2)(3) + 3(3)^2$ | $M_{867}$ ($m = 433$) | $29^3$ |
| $31$ | **$-1$** | $+1$ | $\emptyset$ (inert cubic) | $31 = 2(-4)^2 + (-4)(1) + 3(1)^2$ | $M_{989}$ ($m = 494$) | $31^3$ |
| $37$ | $0$ | $-1$ | $\{13\}$ (even ord $36$) | — | never (even ord) | — |
| $41$ | **$-1$** | $+1$ | $\emptyset$ (inert cubic) | $41 = 2(2)^2 + 2(3) + 3(3)^2$ | $M_{1719}$ ($m = 859$) | $41^3$ |
| $43$ | $0$ | $-1$ | $\{10\}$ (odd ord $21$) | — | $M_{17}$ ($m = 8$) | $43$ |
| $47$ | **$-1$** | $+1$ | $\emptyset$ (inert cubic) | $47 = 2(-4)^2 + (-4)(3) + 3(3)^2$ | $M_{2253}$ ($m = 1126$) | $47^3$ |
| $53$ | $0$ | $-1$ | $\{37\}$ (even ord $52$) | — | never (even ord) | — |
| $59$ | **$+2$** | $+1$ | $\{4, 13, 42\}$ ($4$ ord $29$, Wieferich!) | $59 = 5^2 + 5(2) + 6(2)^2$ | $M_{25}$ ($m = 12$) | $59$ |
| $61$ | $0$ | $-1$ | $\{57\}$ (odd ord $15$) | — | $M_{11}$ ($m = 5$) | $61$ |
| $67$ | $0$ | $-1$ | $\{7\}$ (even ord $66$) | — | never (even ord) | — |
| $71$ | **$-1$** | $+1$ | $\emptyset$ (inert cubic) | $71 = 2(4)^2 + 4(3) + 3(3)^2$ | $M_{5109}$ ($m = 2554$) | $71^3$ |
| $73$ | **$-1$** | $+1$ | $\emptyset$ (inert cubic) | $73 = 2(-2)^2 + (-2)(5) + 3(5)^2$ | $M_{5399}$ ($m = 2699$) | $73^3$ |
| $79$ | $0$ | $-1$ | $\{20\}$ (odd ord $39$) | — | $M_{35}$ ($m = 17$) | $79$ |
| $83$ | $0$ | $-1$ | $\{66\}$ (even ord $82$) | — | never (even ord) | — |
| $89$ | $0$ | $-1$ | $\{17\}$ (even ord $88$) | — | never (even ord) | — |
| $97$ | $0$ | $-1$ | $\{51\}$ (even ord $96$) | — | never (even ord) | — |

*(Note: For all nine inert cubic primes $p < 100$, the exact order of $\rho \in \mathbb{F}_{p^3}^\times$ is $p^2 + p + 1$; the smallest inert cubic prime where $\operatorname{ord}(\rho)$ properly divides $p^2 + p + 1$ is $p = 151$, where $\operatorname{ord}(\rho) = 1093 = (151^2 + 151 + 1)/21$.)*

---

## 7. Standalone Zero-Mathlib Lean 4 Formalization & Audit

The entire theory is machine-checked in a single standalone file, [Discovered/PlasticModularMagma.lean](file:///Volumes/Storage/tablarsssssa/Discovered/PlasticModularMagma.lean) (11,471 lines), wired into [Discovered.lean](file:///Volumes/Storage/tablarsssssa/Discovered.lean).

### Verification & Purity Guarantees

- **Zero Mathlib dependencies** (pure Lean 4 core only).
- **Zero forbidden escapes:** 0 occurrences of `sorry`, `admit`, `native_decide`, `Classical.choice`, `Quot.sound`, `Lean.ofReduceBool`, `set_option maxHeartbeats`, `set_option maxRecDepth`, `implemented_by`, `extern`, or user `axiom`.
- **Clean strict build & test suite:** `lake build --wfail` succeeds across all 80 jobs with zero warnings; `lake exe tabularasa test` passes all 14/14 soundness & regression test groups.
- **100% compile-time axiom auditing:** Every single one of the **36 public theorems** has a verified `#guard_msgs in #print axioms` block — **15 theorems with ZERO axioms** and **21 theorems depending strictly on `[propext]`**.

### Complete Public Theorem & Axiom Audit Table

| # | Public Theorem (`PlasticModularMagma.*`) | Line | Axioms | Summary |
|---:|---|---:|---|---|
| 1 | `Md_idem` | 427 | **None (0)** | Unconditional idempotence $x \ast x = x$ |
| 2 | `Md_lkr` | 478 | **None (0)** | Left key reduction identity |
| 3 | `Md_flex1` | 487 | **None (0)** | Flexibility $(x \ast y) \ast x = x \ast (y \ast x)$ |
| 4 | `Md_quasigroup` | 514 | **None (0)** | Explicit two-sided polynomial quasigroup inverses |
| 5 | `Md_vanishX` | 529 | **None (0)** | Outer-variable vanishing lemma |
| 6 | `Md_swap` | 550 | **None (0)** | Inner-variable transposition law |
| 7 | `Md_ldist` | 560 | **None (0)** | Left self-distributivity |
| 8 | `Md_rdist` | 598 | **None (0)** | Right self-distributivity |
| 9 | `Md_abelian_and_plastic` | 621 | **None (0)** | Isotopic Abelian group $(X, +, e_0)$ & plastic operator $\rho$ |
| 10 | `Md_medial` | 939 | **None (0)** | Unconditional mediality $(x \ast y) \ast (u \ast v) = (x \ast u) \ast (y \ast v)$ |
| 11 | `Md_iff_Plastic_module` | 952 | **None (0)** | Bidirectional equivalence with $\mathbb{Z}[\rho]/(\rho^{2m+5}-1)$-modules |
| 12 | `Md_iso_iff_Plastic_iso` | 1140 | **None (0)** | Magma isomorphism $\iff$ isotopic $(+, \rho)$-module isomorphism |
| 13 | `Md_norm_annihilates` | 1525 | **None (0)** | Universal Pierce–Lehmer norm annihilation $N_m \bullet x = e_0$ |
| 14 | `pierceLehmerNorm_pos` | 1766 | `[propext]` | Mod-2 descent: $N_m \ge 1$ for all $m \in \mathbb{N}$ |
| 15 | `M1_trivial` | 1805 | **None (0)** | $M_1$ ($m = 0$, $N_0 = 1$) collapses to singletons |
| 16 | `pierceLehmerNorm_eq_perrin_diff` | 2316 | `[propext]` | Exact identity $N_m = |U_{2m+5} - V_{2m+5}|$ for all $m \in \mathbb{N}$ |
| 17 | `Md_ramified_23_never_divides` | 2870 | `[propext]` | Double root $r = 10$ at $p = 23$ never satisfies $10^{2m+5} \equiv 1 \pmod{23}$ |
| 18 | `Md_norm_one_split_all_three` | 2907 | `[propext]` | Norm-one law: two active roots in $\mathbb{F}_p$ force the third |
| 19 | `Md_norm_one_no_pure_quadratic` | 3033 | `[propext]` | Norm-one law: $Q_r^{2m+5} \equiv I_2 \pmod p \implies r^{2m+5} \equiv 1 \pmod p$ |
| 20 | `exists_plastic_root_of_dvd_norm` | 4111 | `[propext]` | Active root extraction $r^{2m+5} \equiv 1 \pmod p$ when $p \mid N_m$ |
| 21 | `plastic_root_simple_of_pow` | 4167 | `[propext]` | Every active root $r$ has $3r^2 \not\equiv 1 \pmod p$ (Hensel-liftable!) |
| 22 | `Md_inert_cubic_frobenius_universal` | 5533 | `[propext]` | Universal Frobenius law $\rho^{p^2 + p + 1} = 1$ in $\mathbb{F}_{p^3}$ for all inert $p$ |
| 23 | `Md_complete_finite_spectrum` | 7813 | `[propext]` | **Theorem 4.2:** Complete finite spectrum for all $m \in \mathbb{N}$ and $n \ge 1$ |
| 24 | `Md_inert_cubic_frobenius_magma` | 8341 | `[propext]` | Explicit $\mathbb{F}_{p^3}$-model of $M_{p^2 + p - 3}$ for every inert cubic prime $p$ |
| 25 | `Md_complete_finite_categoricity` | 10744 | `[propext]` | **Theorem 4.3:** Complete finite categoricity iff `IsPlasticCatNorm m` |
| 26 | `M3_exact_cubic_spectrum_and_categorical` | 11202 | `[propext]` | $M_3$ ($N_1 = 8$): exact spectrum $\{8^r\}$ & categorical |
| 27 | `M5_exact_spectrum_and_categorical` | 11209 | `[propext]` | $M_5$ ($N_2 = 19$): exact spectrum $\{19^r\}$ & categorical |
| 28 | `M7_ramified_23_spectrum_and_categorical` | 11217 | `[propext]` | $M_7$ ($N_3 = 23$): ramified prime, exact spectrum $\{23^r\}$ & categorical |
| 29 | `M9_char3_cubic_spectrum_and_categorical` | 11225 | `[propext]` | $M_9$ ($N_4 = 27$): char-3 inert cubic, exact spectrum $\{27^r\}$ & categorical |
| 30 | `M17_mixed_cubic_linear_spectrum_and_categorical` | 11233 | `[propext]` | $M_{17}$ ($N_8 = 2^3 \cdot 43$): mixed spectrum $\{8^a \cdot 43^b\}$ & categorical |
| 31 | `M25_typeI_hensel_square_noncategorical` | 11306 | `[propext]` | **Type I-split (Plastic–Wieferich):** $M_{25}$, $\mathbb{Z}/59^2\mathbb{Z} \not\cong \mathbb{F}_{59}^2$ |
| 32 | `M35_typeI_inert_cubic_galois_ring_noncategorical` | 11325 | `[propext]` | **Type I-inert (Galois ring):** $M_{35}$, $GR(9, 3) \not\cong \mathbb{F}_{27}^2$ at order $729$ |
| 33 | `M107_typeIII_prime_order_three_models` | 11339 | `[propext]` | **Type III (3-way prime split):** $M_{107}$, 3 non-iso models of prime order $223$ |
| 34 | `M227_typeII_mixed_degree_noncategorical` | 11364 | `[propext]` | **Type II (pure mixed-degree):** $M_{227}$, $\mathbb{F}_{43^2} \not\cong \mathbb{F}_{43}^2$ at order $1849$ |
| 35 | `eta23_reciprocity_table` | 11391 | **None (0)** | $a_p(\eta(\tau)\eta(23\tau)) = \#\{r \in \mathbb{F}_p : r^3 = r + 1\} - 1$ for all 25 primes $p < 100$ |
| 36 | `eta23_inert_cubic_primes_below_100` | 11424 | `[propext]` | All 9 inert cubic primes $p < 100$ certified `IsInertCubicPrime p` |

---

## 8. Open Problems and Future Directions

1. **Distribution of Plastic–Wieferich Primes.** Our witness $M_{25}$ uncovered $p = 59$ as a Plastic–Wieferich prime ($\tilde{r}^{29} \equiv 1 \pmod{59^2}$ with $59 \nmid 29$). Are there infinitely many Plastic–Wieferich primes, and what is the density of inert cubic Plastic–Wieferich primes (where $\rho^{p^2 + p + 1} \equiv 1 \pmod{p^2}$ in $\mathbb{Z}[\rho]$, forcing Type I-inert failure at the *very first* appearance of $p$)?
2. **Asymptotic Density of Categorical $M_{2m+1}$.** Among the first 18 laws ($m = 0, \dots, 17$), 16 are finite-categorical and only 2 ($M_{25}, M_{35}$) fail. What is the natural density of $\{m \in \mathbb{N} : \mathrm{IsFinCategoricalM}(m)\}$, and are there infinitely many prime Pierce–Lehmer norms $N_m$ (the cubic analogue of Mersenne/Fermat prime questions)?
3. **Analytic Modularity in Pure Equational Logic.** Can the general identity $a_p(\eta(\tau)\eta(23\tau)) = \#\{r \in \mathbb{F}_p : r^3 = r + 1\} - 1$ be formalized uniformly for *all* primes $p$ (via Hecke operators or binary quadratic forms of discriminant $-23$) inside a lightweight Lean 4 framework?
4. **Beyond Solvable Galois Groups: Non-Solvable $A_5$ / Quintic Magma Varieties.** Both $E_{2m}$ (Abelian $C_2$, Gaussian $\mathbb{Z}[i]$) and $M_{2m+1}$ (non-Abelian solvable $S_3$, Plastic $\mathbb{Z}[\rho]$ and weight-1 dihedral cusp form $\eta(\tau)\eta(23\tau)$) arise from 3-variable medial-forcing identities. Does there exist a short 3-variable pure-magma identity whose universal affine ring is the ring of integers of a **non-solvable** $A_5$ quintic field (e.g., $x^5 - x - 1 = 0$, or the icosahedral weight-1 cusp form of level $2083$)? Such a law would tie the finite spectrum of a single binary magma equation directly to Langlands reciprocity for icosahedral Artin representations. *(Resolved affirmatively via our Universal Single-Axiom Realization Theorem in the sequel paper `docs/universal_magma_realization_theorem.md`.)*

---

## References

1. D. C. Murdoch, *Structure of abelian quasi-groups*, Trans. Amer. Math. Soc. **49** (1941), 392–409.
2. K. Toyoda, *On axioms of linear functions*, Proc. Imp. Acad. Tokyo **17** (1941), 221–227.
3. R. H. Bruck, *Some results in the theory of quasigroups*, Trans. Amer. Math. Soc. **55** (1944), 19–52.
4. V. Krčadinac and V. Volenec, *A class of quasigroups associated with a cubic Pisot number*, Quasigroups and Related Systems **13** (2005), no. 2, 269–280.
5. V. Krčadinac and V. Volenec, *The plastic quasigroups*, Mathematica Pannonica **18/1** (2007), 43–50.

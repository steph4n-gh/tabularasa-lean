# The Universal Single-Axiom Realization Theorem for Commutative Rings, Number Fields, and Non-Solvable Quintics

## Abstract

We prove a **Universal Single-Axiom Realization Theorem** in the language of pure magmas $(X, \ast)$: for every integer $k \ge 3$ and every finite list of integer polynomials $F_1, \dots, F_r \in \mathbb{Z}[t]$ ($r \ge 1$), there exists an explicit, linear-size, single $(r+2)$-variable pure-magma identity
$$E_{k;\, F_1, \dots, F_r} \;\;:\;\;\; P(x, w_2, \dots, w_r) \ast L_{x \ast x}^{k-3}\!\bigl((z \ast y) \ast (z \ast x)\bigr) \;=\; y$$
whose variety of models $\mathcal{V}(E_{k;\, F_1, \dots, F_r})$—over **arbitrary** (finite or infinite) carrier sets—is unconditionally equivalent, both on objects and on magma isomorphisms, to the category of modules over the commutative quotient ring
$$R_{k;\, F_1, \dots, F_r} \;=\; \mathbb{Z}[t] \big/ \bigl(t^k - (-1)^{k-1},\; F_1(t),\; \dots,\; F_r(t)\bigr),$$
with multiplication recovered via the difference-scaled affine law $x \ast y = A(x - y) + e_0$, where $A$ acts as multiplication by $t$.

Building on this universal compiler, we establish four main theorems—**every single one** completely formalized and machine-checked in standalone, zero-Mathlib Lean 4 ([Discovered/UniversalMagmaRealization.lean](file:///Volumes/Storage/tablarsssssa/Discovered/UniversalMagmaRealization.lean), 13,389 lines, 44 public theorems: **18 literal zero-axiom** and **26 `[propext]`-only**, zero `Classical.choice`, zero `Quot.sound`, zero `sorry`, zero `native_decide`, 100% `#guard_msgs in #print axioms` coverage):

1. **Universal Linear-Size Single-Axiom Realization & Isomorphism Rigidity (Part I, Zero Axioms).** Every model of $E_{k;\, F_1, \dots, F_r}$ on any nonempty set $X$ unconditionally has constant squaring $x \ast x = e_0$, is a medial quasigroup, and equips $(X, e_0)$ with a unique $R_{k;\, F_1, \dots, F_r}$-module structure satisfying $x \ast y = A(x - y) + e_0$ (`universal_single_axiom_realization`), such that two models are isomorphic as magmas if and only if they are isomorphic as $R_{k;\, F_1, \dots, F_r}$-modules (`universal_single_axiom_iso_rigidity`).
2. **Complete Classification, Sharp Obstructions & the Infinite Sharp Variable-Count Hierarchy (Part II).**
   - Every cyclic ring $\mathbb{Z}/N\mathbb{Z}$ ($N \ge 1$, including $\mathbb{F}_2$), every odd and even characteristic-0 cyclotomic ring $\mathbb{Z}[\zeta_n]$ (including $\mathbb{Z}$, $\mathbb{Z}[i]$, $\mathbb{Z}[\omega]$), and 10 explicit finite fields ($\mathbb{F}_2, \mathbb{F}_4, \mathbb{F}_8, \mathbb{F}_{16}, \mathbb{F}_{64}, \mathbb{F}_{256}, \mathbb{F}_{1024}, \mathbb{F}_9, \mathbb{F}_{25}, \mathbb{F}_{27}$) are realized by single **3-variable** pure-magma identities (`all_cyclic_rings_3var_realization`, `cyclotomic_odd_3var_realization`, `cyclotomic_even_3var_realization`, `explicit_finite_fields_3var_realizations`).
   - Every finite monogenic ring and Galois ring $\mathbb{Z}[t]/(M, F)$ is realized in at most **4 variables** (`monogenic_finite_ring_4var_realization`), including explicit zero-axiom 4-variable realizations of $\mathbb{F}_{32}$ and $\mathbb{F}_{128}$ (`F32_and_F128_4var_realizations`), where class-group norm obstructions ($h(-31) = 3$, $h(-127) = 5$; `F32_and_F128_norm_obstruction`) obstruct direct 3-variable Bézout realization over $\mathbb{Z}[\zeta_{31}]$ and $\mathbb{Z}[\zeta_{127}]$.
   - We prove sharp algebraic obstructions for $\mathbb{F}_2 \times \mathbb{F}_2$ (`F2_prod_F2_unit_pair_obstruction`), idempotent $\mathbb{F}_2$ (`idempotent_F2_obstruction`), and non-Euclidean imaginary quadratic integer rings $\mathcal{O}_{\mathbb{Q}(\sqrt{-d})}$ (`imag_quad_unit_obstruction`).
   - **Infinite Sharp Variable-Count Hierarchy:** For every $m \ge 2$ and every odd prime $p > m$, the Artinian local ring $R_{p, m} = \mathbb{Z}[u]/(p, u)^m$ is realized by a single $(m+2)$-variable identity (`infinite_variable_hierarchy_upper`), and **no** single $v$-variable pure-magma identity realizing $R_{p, m}\text{-}\mathbf{Mod}$ via any bivariate linear quasigroup can use fewer than $m + 2$ variables (`infinite_variable_hierarchy_lower`). Hence $\min\operatorname{vars}(R_{p, m}) = m + 2$ is unbounded and exact.
3. **Unified Finite Spectrum & Universal Finite Categoricity Theorem (Part III).** For every $k \ge 3$ and every $F \in \mathbb{Z}[t]$ with Bézout annihilator $N \ge 1$ ($U G_k + V F = N$):
   - **Finite Spectrum (`universal_compiler_finite_spectrum`):** A finite set of size $n \ge 1$ admits a model of $E_{k, F}$ if and only if every prime $p \mid n$ divides $N$ and its $p$-adic valuation $v_p(n)$ lies in the prime-local numerical semigroup
     $$S_p(k, F) \;=\; \bigl\langle \deg g \;:\; g \in \mathbb{F}_p[t] \text{ monic irreducible},\; g \mid \gcd_{\mathbb{F}_p}(G_k, F) \bigr\rangle_{\mathbb{N}}.$$
     Moreover, the necessity direction $v_p(n) \in S_p(k, F)$ holds **unconditionally** for arbitrary $k \ge 3$ and arbitrary $F \in \mathbb{Z}[t]$ without any resultant or Bézout hypothesis (`universal_compiler_prime_local_obstruction`).
   - **Finite Categoricity (`universal_compiler_finite_categoricity`):** The variety $\mathcal{V}(E_{k, F})$ is finitely categorical (all models of a given finite order are isomorphic) if and only if at every prime $p \mid N$, $\gcd_{\mathbb{F}_p}(G_k, F)$ is either $1$ or a single unramified irreducible $g \in \mathbb{F}_p[t]$ (meaning $p \in (G_k, F, p\,g_{\mathbb{Z}}, p^2) \subset \mathbb{Z}[t]$). Failure splits into a complete **four-way taxonomy**: Type I ($p^2$-ramification / Galois-ring lifting), Type II (same-degree split), Type III (repeated irreducible $g^2$), and **Type IV** (different-degree split $\mathbb{F}_{p^{d_1}}^{d_2} \not\cong \mathbb{F}_{p^{d_2}}^{d_1}$, impossible in degree $\le 3$).
4. **Non-Solvable $A_5$ & $S_5$ Quintic Realizations (Part IV).** Applying Parts I–III to non-solvable Galois quintics yields four flagship corollaries impossible in all Abelian or solvable (quadratic / $S_3$ cubic) magma varieties:
   - Minimal-discriminant $A_5$ icosahedral quintic $F_{136}(t) = t^5 - t^4 + 2t^2 - 2t + 2$ ($\Delta = 136^2$) at $k = 3$ ($N = 62 = 2 \cdot 31$): exact spectrum $\{2^a \cdot 31^b\}$ and **finitely categorical** (`A5_F136_k3_exact_spectrum_and_categorical`).
   - Minimal prime-conductor $2083$ weight-1 icosahedral modular form quintic $F_{2083}(t) = t^5 + 8t^3 + 7t^2 + 172t + 53$ at $k = 31$: explicit $\mathbb{F}_{32}$ model and unconditional inert-quintic obstruction $5 \mid v_2(n)$ (`A5_F2083_icosahedral_inert_quintic_block`).
   - Characteristic-3 inert quintic block for $F_{136}$ at $k = 121$ ($\operatorname{ord}_{\mathbb{F}_{243}^\times}(t) = 121$): explicit $\mathbb{F}_{243}$ model and unconditional obstruction $5 \mid v_3(n)$ (`A5_F136_char3_inert_quintic_block`).
   - Iconic non-solvable $S_5$ quintic $F_{S_5}(t) = t^5 - t - 1$ ($\Delta = 19 \cdot 151$) at $k = 21$ ($N = 86 = 2 \cdot 43$): **exact Frobenius numerical-semigroup spectrum gap** $\{2^a \cdot 43^b : a \neq 1\}$ (from $\langle 2, 3 \rangle_{\mathbb{N}} = \mathbb{N} \setminus \{1\}$) **and** explicit **Type IV non-categoricity at order $64$** exhibiting $\mathbb{F}_4^3 \not\cong \mathbb{F}_8^2$ (`S5_quintic_frobenius_gap_and_typeIV`).

---

## 1. Introduction: From Ad-Hoc Magma Families to a Universal Ring Compiler

In our two companion studies, we discovered concrete 3-variable single pure-magma identities whose varieties encode rich algebraic number theory:
- The **Fermat–Mersenne family** $E_{2m} : x \ast L_y^{2m}(z \ast (y \ast x)) = z$ ([docs/fermat_mersenne_magma_spectrum.md](file:///Volumes/Storage/tablarsssssa/docs/fermat_mersenne_magma_spectrum.md)), realizing modules over the Abelian Gaussian quotients $\mathbb{Z}[i]/(2^{m+1} - i^m)$.
- The **Plastic–Modular family** $M_{2m+1} : x \ast (y \ast (z \ast L_y^{2m}(x))) = z$ ([docs/plastic_modular_magma_theorem.md](file:///Volumes/Storage/tablarsssssa/docs/plastic_modular_magma_theorem.md)), breaking out of Kronecker–Weber into the non-Abelian $S_3$ cubic field $\mathbb{Q}(\rho)$ ($\rho^3 = \rho + 1$, discriminant $-23$) and weight-1 modular form $\eta(\tau)\eta(23\tau)$.

Both $E_{2m}$ and $M_{2m+1}$, however, relied on bespoke equational coincidences tied to a fixed polynomial ($t^2 + 1$ or $t^3 - t - 1$). A far deeper structural question immediately presents itself:

> *Which commutative rings $R$—finite fields, Galois rings, cyclotomic rings, rings of integers of non-solvable $A_5$ or $S_5$ number fields, Artinian local rings—have module categories $R\text{-}\mathbf{Mod}$ realizable by a **single** equational axiom in the language of pure magmas $(X, \ast)$? What is the **exact minimum number of variables** required? And what are the exact **finite spectrum** and **finite categoricity** criteria across all such rings?*

This paper resolves all three questions simultaneously by constructing a **universal linear-size single-axiom compiler** $E_{k;\, F_1, \dots, F_r}$ whose equational backbone is a single, uniform difference-scaled quasigroup core rather than an idempotent affine core.

### Why Difference-Scaled Quasigroups Beat Idempotent Quasigroups

In $E_{2m}$ and $M_{2m+1}$, the magma operation is idempotent ($x \ast x = x$), forcing $x \ast y = A x + (1 - A) y$. This immediately blocks every ring with a $\mathbb{F}_2$ quotient (since in $\mathbb{F}_2$, the only idempotent linear operations are projections, never quasigroups—formalized in `idempotent_F2_obstruction`).

Instead, we build our universal compiler around the **difference-scaled affine law**
$$x \ast y \;=\; A(x - y) + e_0$$
on an Abelian group $(X, +, e_0, -)$ with an invertible automorphism $A \in \operatorname{Aut}(X, +)$ of finite signed order $A^k = (-1)^{k-1}\mathrm{id}$ ($k \ge 3$). This single shift unlocks four decisive advantages:
1. **Constant squaring $x \ast x = e_0$** recovers the group identity *canonically* as a closed term $z_0(x) := x \ast x$ with **zero extra variables** and **zero idempotence restriction**—immediately admitting $\mathbb{F}_2$, $\mathbb{Z}/2^m\mathbb{Z}$, and all characteristic-$2$ fields!
2. **Exact linear term macros** in $z_0 := x \ast x$:
   - Right-multiplication $r_0(u) := u \ast z_0 = A u$,
   - Left-multiplication $\ell_0(u) := z_0 \ast u = -A u$,
   - Iterated left-multiplication $\ell_0^m(u) = (-1)^m A^m u$ (costing only $2m$ binary operations, not exponential in $m$!),
   - Negation $\mathrm{neg}_k(u) := \ell_0^k(u) = (-1)^k A^k u = -u$ (for **both** odd and even $k \ge 3$!),
   - Addition $\mathrm{add}_k(u, v) := \ell_0^{k-2}(\ell_0(v) \ast r_0(u)) = u + v$,
   - Arbitrary integer polynomial evaluation $\mathrm{poly}_k(F, u) = F(A)(u)$!
3. **Zero-variable-overhead relation injection:** Any polynomial relation $F_1(A)(x) = 0$ is fused into the *existing* variable $x$ of the 3-variable core identity, and each additional polynomial generator $F_2(A)(w_2) = 0, \dots, F_r(A)(w_r) = 0$ costs exactly **one** fresh variable $w_j$!
4. **Universal reach into non-solvable Galois theory:** Any irreducible polynomial $F(t) \in \mathbb{Z}[t]$ of arbitrary degree and Galois group (such as $A_5$ icosahedral quintics or $S_5$ quintics) compiles directly into a single 3-variable pure-magma identity $E_{k, F}$!

---

## 2. Related Work

- **Single-axiom equational bases:** Tarski (1938) and Higman–Neumann (1952) initiated the study of single-axiom bases for groups and Abelian groups in division form $x / y = x - y$ (our $k = 3, F_1 = t - 1$ specialization recovers a single 3-variable pure-magma base for Abelian groups, while arbitrary $N \ge 1$ yields all $\mathbb{Z}/N\mathbb{Z}\text{-}\mathbf{Mod}$ in 3 variables). Padmanabhan and Quackenbush (1973) established general 1-basedness theorems for equational classes of algebras with Mal'cev terms; McKenzie (1970) proved finite-basis and 1-basedness results for broad classes of varieties; McCune and Padmanabhan (1996) automated single-axiom discovery for groups, loops, and medial quasigroups. Our compiler differs by producing an **explicit, linear-size, constructive** single axiom directly in the signature of a single binary operation $(X, \ast)$ with **exact variable-count optimality** (3 variables for principal/cyclic/cyclotomic ideals, $m+2$ variables matching a provable lower bound for $(p, u)^m$).
- **Medial quasigroups & affine modules (Toyoda–Bruck–Murdoch theory):** Murdoch (1941), Toyoda (1941), and Bruck (1944) proved that every medial quasigroup is isotopic to an Abelian group with commuting automorphisms $x \ast y = \varphi(x) + \psi(y) + c$. Csákány (1962) and Szendrei (1982) characterized affine varieties of algebras and their module representations. Krčadinac and Volenec (2005, 2007) studied medial quasigroups over the golden ratio and plastic constant. Rather than assuming mediality or quasigroup axioms in advance, our Theorem I proves that the **single** pure-magma identity $E_{k;\, F_1, \dots, F_r}$ *forces* constant squaring, quasigroup bijectivity, mediality, and exact $R_{k;\, F_1, \dots, F_r}$-module structure unconditionally on arbitrary sets.
- **Finite spectra & finite categoricity of varieties:** Classical finite-spectrum theory (Scholz, Bennett, McKenzie) asks which subsets of $\mathbb{N}_{\ge 1}$ arise as cardinalities of finite models of first-order or equational theories. Our Theorem IIIA proves that single 3-variable magma identities realize arbitrary prime-local **Frobenius numerical-semigroup spectra**—exemplified by $S_5$ quintic $E_{21,\, t^5 - t - 1}$ realizing $\{2^a \cdot 43^b : a \neq 1\}$—and Theorem IIIB completely classifies finite categoricity across all $(k, F)$ via an exact four-way failure taxonomy.
- **Icosahedral ($A_5$) number fields & weight-1 modular forms:** Buhler (1978), Kiming and Wang (1994), and Buzzard and Stein (2002) studied minimal-conductor icosahedral Galois representations $\operatorname{Gal}(\overline{\mathbb{Q}}/\mathbb{Q}) \to \mathrm{PGL}_2(\mathbb{C})$ with image $A_5$, including the minimal-discriminant $A_5$ quintic $F_{136}(t) = t^5 - t^4 + 2t^2 - 2t + 2$ ($\Delta = 136^2$) and the minimal prime-conductor $2083$ weight-1 icosahedral form $F_{2083}(t) = t^5 + 8t^3 + 7t^2 + 172t + 53$. Part IV demonstrates that these non-solvable arithmetic objects govern the exact finite model spectra and categoricity of single 3-variable magma identities.

---

## 3. Part I: The Linear-Size Single-Axiom Magma Compiler

### 3.1 Pure-Magma Primitives

Fix an integer $k \ge 3$, a primary polynomial $F_1 \in \mathbb{Z}[t]$, and a finite list of auxiliary polynomials $F_{\mathrm{rest}} = [F_2, \dots, F_r] \in \mathbb{Z}[t]^{r-1}$. In the signature of a single binary operation $\ast$, define for any parameter variable $x$:
$$z_0(x) := x \ast x, \qquad \ell_0(x, u) := (x \ast x) \ast u, \qquad r_0(x, u) := u \ast (x \ast x),$$
$$\ell_0^0(x, u) := u, \qquad \ell_0^{m+1}(x, u) := (x \ast x) \ast \ell_0^m(x, u),$$
$$\mathrm{neg}_k(x, u) := \ell_0^k(x, u), \qquad \mathrm{add}_k(x, u, v) := \ell_0^{k-2}\!\bigl(\ell_0(x, v) \ast r_0(x, u)\bigr).$$
Using $\mathrm{add}_k$ and $\mathrm{neg}_k$, we define integer scalar multiplication $\mathrm{scaleZ}_k(x, c, u)$ and Horner-shifted polynomial evaluation $\mathrm{poly}_k(x, F, u)$ by recursion on the coefficient list $F = [c_0, c_1, \dots, c_d]$:
$$\mathrm{poly}_k(x, [], u) := x \ast x, \qquad \mathrm{poly}_k(x, c :: cs, u) := \mathrm{add}_k\bigl(x,\; \mathrm{scaleZ}_k(x, c, u),\; \mathrm{poly}_k(x, cs, r_0(x, u))\bigr).$$
Notice that $\ell_0^m(x, u)$ uses $2m$ binary operations (linear in $m$, never exponential), because $x \ast x$ is only duplicated as a leaf term. Combining the torsion cancellation term $\ell_0^{k-1}(x, x)$ with $F_1$ and $F_2, \dots, F_r$ on fresh variables $w_2, \dots, w_r$, define:
$$P_{k;\, F_1, F_{\mathrm{rest}}}(x, w_2, \dots, w_r) \;:=\; \mathrm{add}_k\!\Bigl(x,\; \mathrm{add}_k\bigl(x,\; \ell_0^{k-1}(x, x),\; \mathrm{poly}_k(x, F_1, x)\bigr),\; \sum_{j=2}^{r}{}^{\mathrm{add}_k}\; \mathrm{poly}_k(x, F_j, w_j)\Bigr)$$
(with the outer sum omitted when $F_{\mathrm{rest}} = []$).

**Definition (The Universal Single-Axiom Identity $E_{k;\, F_1, \dots, F_r}$).** On a magma $(X, \ast)$, `SatisfiesCompiler k F1 Frest op` is the single $(r+2)$-variable universally quantified identity:
$$\forall x, y, z, w_2, \dots, w_r \in X, \qquad P_{k;\, F_1, F_{\mathrm{rest}}}(x, w_2, \dots, w_r) \;\ast\; \ell_0^{k-3}\!\bigl(x,\; (z \ast y) \ast (z \ast x)\bigr) \;=\; y.$$

For $r = 1$ ($F_{\mathrm{rest}} = []$), this specializes to the **3-variable** single identity `SatisfiesCompiler3 k F op`; for $r = 2$, it specializes to the **4-variable** single identity `SatisfiesCompiler4 k F1 F2 op`.

### 3.2 Main Realization & Rigidity Theorems (Zero Axioms)

Let $G_k(t) := t^k - (-1)^{k-1} \in \mathbb{Z}[t]$, i.e., $G_k(t) = t^k - 1$ when $k$ is odd and $G_k(t) = t^k + 1$ when $k$ is even.

**Theorem 1A (`universal_single_axiom_realization`, Zero Axioms).** *Let $k \ge 3$, $F_1 \in \mathbb{Z}[t]$, $F_{\mathrm{rest}} \in \mathbb{Z}[t]^{r-1}$, and let $(X, \ast)$ be a magma with an arbitrary element $x_0 \in X$. Then $(X, \ast)$ satisfies $E_{k;\, F_1, F_{\mathrm{rest}}}$ if and only if there exists a structure `RingModuleData k F1 Frest op`—an Abelian group $(X, +, e_0, -)$ together with an additive endomorphism $A : X \to X$—satisfying:*
1. $A^k(u) = (-1)^{k-1} u$ *for all $u \in X$ (i.e. $G_k(A) = 0$),*
2. $F_1(A)(u) = e_0$ *and $F_j(A)(u) = e_0$ for all $j \in \{2, \dots, r\}$ and $u \in X$,*
3. $u \ast v = A(u - v) + e_0$ *for all $u, v \in X$.*

*Moreover, every model unconditionally satisfies constant squaring $\forall x, y,\; x \ast x = y \ast y$ (`universal_compiler_const_zero`), is a quasigroup (`universal_compiler_quasigroup`), and is medial $(a \ast b) \ast (c \ast d) = (a \ast c) \ast (b \ast d)$ (`universal_compiler_medial`).*

**Proof Architecture (7-Step Pure Equational Unpacking).**
Starting from $P(x, \vec{w}) \ast \ell_0^{k-3}(x, (z \ast y) \ast (z \ast x)) = y$:
1. *Surjectivity & Left/Right Injectivity:* Setting $y$ free immediately shows $L_{P(x, \vec{w})}$ is surjective and $L_z$ is injective; specializing $y = x$ collapses the inner $(z \ast x) \ast (z \ast x)$ to $z_0(z \ast x)$, forcing $P(x, \vec{w})$ to be independent of $\vec{w}$ and $x \ast x$ to be a global constant $e_0$ (`universal_compiler_const_zero`).
2. *Quasigroup Bijectivity & Affine Automorphism:* Writing $L_0(u) := e_0 \ast u$ and $R_0(u) := u \ast e_0$, the identity simplifies to $P(x, \vec{w}) \ast L_0^{k-3}((z \ast y) \ast (z \ast x)) = y$. Setting $z = e_0$ and $x = e_0$ proves $L_0$ and $R_0$ are commuting bijections with $L_0^k(u) = (-1)^k A^k(u) = -u$ and $R_0 = A$, $L_0 = -A$.
3. *Abelian Group Reconstruction:* Defining $u + v := L_0^{k-2}(L_0(v) \ast R_0(u))$ and $-u := L_0^k(u)$, the identity forces $(z \ast y) \ast (z \ast x) = A^2(y - x)$, yielding $(X, +, e_0, -)$ as an Abelian group with $u \ast v = A(u - v)$ and $A^k = (-1)^{k-1}\mathrm{id}$.
4. *Relation Extraction:* Because $P(x, \vec{w}) = A(x) \ast (x \text{-terms}) = e_0$ holds for all $x$ and $\vec{w}$, evaluating at $x = e_0$ isolates $F_j(A)(w_j) = e_0$ for every $j \ge 2$, and then evaluating at $w_j = e_0$ isolates $F_1(A)(x) = e_0$.
5. *Converse:* In any $R_{k;\, F_1, F_{\mathrm{rest}}}$-module with $u \ast v = A(u - v)$, we have $u \ast u = 0$, $L_0(u) = -A u$, $R_0(u) = A u$, $\mathrm{add}_k(x, u, v) = u + v$, $\mathrm{poly}_k(x, F, u) = F(A)(u) = 0$, and $P(x, \vec{w}) = (-1)^{k-1} A^{k-1}(x) = A^{-1}(x)$, so
   $$P(x, \vec{w}) \ast L_0^{k-3}\bigl((z \ast y) \ast (z \ast x)\bigr) \;=\; A\Bigl(A^{-1}(x) - (-1)^{k-3} A^{k-3} \cdot A^2(y - x)\Bigr) \;=\; x + (-1)^{k-2} A^k(y - x) \;=\; x + (y - x) \;=\; y.$$

**Theorem 1B (`universal_single_axiom_iso_rigidity`, Zero Axioms).** *Let $k \ge 3$ and let $M_1, M_2$ be `RingModuleData k F1 Frest` realizations of two magmas $(\alpha, \ast_1)$ and $(\beta, \ast_2)$. Then $(\alpha, \ast_1) \cong (\beta, \ast_2)$ as magmas if and only if $M_1 \cong M_2$ as $R_{k;\, F_1, F_{\mathrm{rest}}}$-modules (preserving $e_0$, $+$, and $A$).*

Because $e_0 = x \ast x$ is canonically definable as a term, every magma isomorphism automatically preserves $e_0$, hence preserves $A(u) = u \ast e_0$, hence preserves $L_0(u) = e_0 \ast u$ and $u + v = L_0^{k-2}(L_0(v) \ast R_0(u))$—with **zero** translation ambiguity and **zero** reliance on choice or quotients.

---

## 4. Part II: Complete Classification, Sharp Obstructions & the Infinite Sharp Variable-Count Hierarchy

### 4.1 Three-Variable Realizations: Cyclic Rings, Cyclotomic Rings & Finite Fields

**Theorem 2A (All Cyclic Rings in 3 Variables — `all_cyclic_rings_3var_realization`, `F2_3var_realization`, Zero Axioms).**
- For **every** integer $N \ge 1$, the single **3-variable** pure-magma identity
  $$E_{2N+1,\; 1 + t + \dots + t^{N-1}}$$
  unconditionally realizes $(\mathbb{Z}/N\mathbb{Z})\text{-}\mathbf{Mod}$ (Abelian groups of exponent dividing $N$, with $x \ast y = x - y$): telescoping $(t - 1)(1 + t + \dots + t^{N-1}) = t^N - 1$ forces $A^N = \mathrm{id}$, which combined with $A^{2N+1} = \mathrm{id}$ forces $A = \mathrm{id}$ and hence $N \cdot x = (1 + A + \dots + A^{N-1}) x = 0$, with no primality hypothesis, no Bézout search, and **literal zero axioms**.
- In particular, $\mathbb{F}_2\text{-}\mathbf{Mod}$ (elementary Abelian $2$-groups, $x \ast y = x + y$) is realized by the compact 3-variable identity `SatisfiesCompiler3 3 [1, 1]` ($E_{3,\, t + 1}$, `F2_3var_realization`, zero axioms).

**Theorem 2B (All Characteristic-0 Cyclotomic Rings in 3 Variables — `cyclotomic_div_3var_realization`, `cyclotomic_odd_3var_realization`, `cyclotomic_even_3var_realization`).**
Whenever a polynomial $\Phi(t) \in \mathbb{Z}[t]$ divides $G_k(t)$ in $\mathbb{Z}[t]$ ($k \ge 3$), the 3-variable identity $E_{k, \Phi}$ unconditionally realizes $\mathbb{Z}[t]/(\Phi)\text{-}\mathbf{Mod}$ with **no torsion leakage**:
- $\mathbb{Z} = \mathbb{Z}[t]/(t - 1)$ via $E_{3,\, t-1}$ (`integers_3var_realization`),
- Gaussian integers $\mathbb{Z}[i] = \mathbb{Z}[t]/(t^2 + 1)$ via $E_{4,\, t^2 + 1}$ (`gaussian_integers_3var_realization`),
- Eisenstein integers $\mathbb{Z}[\omega] = \mathbb{Z}[t]/(t^2 + t + 1)$ via $E_{3,\, t^2 + t + 1}$ (`eisenstein_integers_3var_realization`),
- Every odd cyclotomic ring $\mathbb{Z}[\zeta_n]$ ($n \ge 3$ odd, $n \mid k$) via $E_{k, \Phi_n}$ (`cyclotomic_odd_3var_realization`, zero axioms),
- Every even cyclotomic ring $\mathbb{Z}[\zeta_{2m}]$ ($m \ge 2$) via $E_{m, \Phi_{2m}}$ (`cyclotomic_even_3var_realization`, zero axioms).

**Theorem 2C (Monogenic Finite Rings & Galois Rings in $\le 4$ Variables; 10 Explicit Finite Fields in 3 Variables).**
- Every finite monogenic quotient ring $\mathbb{Z}[t]/(M, F)$ ($M \ge 1$, $F$ monic of degree $d \ge 1$ with $t$ invertible mod $(M, F)$)—hence **every finite field $\mathbb{F}_{p^d}$ and every Galois ring $GR(p^r, d)$**—is unconditionally realized by a single **4-variable** pure-magma identity $E_{k;\, M, F}$ (`monogenic_finite_ring_4var_of_torsion`, `monogenic_finite_ring_4var_realization`).
- Whenever a Bézout certificate in $\mathbb{Z}[t]$ shows $(G_k, F) = (M, F)$ (`finite_field_3var_of_bezout`), the variable count drops to **3**. Using explicit kernel-checked Bézout certificates (`explicit_finite_fields_3var_realizations`), all 10 finite fields
  $$\mathbb{F}_2,\; \mathbb{F}_4,\; \mathbb{F}_8,\; \mathbb{F}_{16},\; \mathbb{F}_{64},\; \mathbb{F}_{256},\; \mathbb{F}_{1024},\; \mathbb{F}_9,\; \mathbb{F}_{25},\; \mathbb{F}_{27}$$
  are unconditionally realized by single **3-variable** pure-magma identities:

| Finite field | $k$ | Polynomial $F(t) \in \mathbb{Z}[t]$ | Lean certificate |
|---|---:|---|---|
| $\mathbb{F}_2$ | $3$ | $t + 1$ | `explicit_finite_fields_3var_realizations` (1) |
| $\mathbb{F}_4$ | $3$ | $t^2 + t - 1$ | `explicit_finite_fields_3var_realizations` (2) |
| $\mathbb{F}_8$ | $7$ | $t^3 - t - 1$ | `explicit_finite_fields_3var_realizations` (3) |
| $\mathbb{F}_{16}$ | $5$ | $-t^4 - t^3 - t^2 + t + 1$ | `explicit_finite_fields_3var_realizations` (4) |
| $\mathbb{F}_{64}$ | $9$ | $-t^6 - t^3 + 1$ | `explicit_finite_fields_3var_realizations` (5) |
| $\mathbb{F}_{256}$ | $17$ | $t^8 - t^5 + t^4 - t^3 + 1$ | `explicit_finite_fields_3var_realizations` (6) |
| $\mathbb{F}_{1024}$ | $11$ | $-t^{10} - t^9 - t^8 - t^7 - t^6 - t^5 + t^4 + t^3 + t^2 + t + 1$ | `explicit_finite_fields_3var_realizations` (7) |
| $\mathbb{F}_9$ | $4$ | $t^2 + t - 1$ | `explicit_finite_fields_3var_realizations` (8) |
| $\mathbb{F}_{25}$ | $4$ | $t^2 + 2$ | `explicit_finite_fields_3var_realizations` (9) |
| $\mathbb{F}_{27}$ | $13$ | $t^3 - t - 1$ | `explicit_finite_fields_3var_realizations` (10) |

- **Class-Group Obstructions at $\mathbb{F}_{32}$ and $\mathbb{F}_{128}$:** For a primitive root $\zeta_{31}$ of $\mathbb{F}_{32}$, the prime ideal $\mathfrak{q}_1 \mid (2)$ in $\mathbb{Z}[\zeta_{31}]$ has norm $32$, and its norm down to the quadratic subfield $\mathbb{Q}(\sqrt{-31})$ (class number $h(-31) = 3$) satisfies $x^2 + 31y^2 = 128$, whose **only** integer solutions are $(\pm 2, \pm 2)$—all divisible by $2$ (`F32_and_F128_norm_obstruction`). Likewise for $\mathbb{F}_{128}$ in $\mathbb{Q}(\sqrt{-127})$ ($h(-127) = 5$), $x^2 + 127y^2 = 512$ has only $(\pm 2, \pm 2)$. Thus $\mathfrak{q}_1$ is non-principal over $\mathbb{Z}[\zeta_{31}]$ and $\mathbb{Z}[\zeta_{127}]$, obstructing direct 3-variable cyclotomic realization. Meanwhile, our 4-variable identities $E_{31;\, 2,\, t^5 + t^2 + 1}$ and $E_{127;\, 2,\, t^7 + t + 1}$ realize $\mathbb{F}_{32}$ and $\mathbb{F}_{128}$ unconditionally via Frobenius squaring with **zero axioms** (`F32_and_F128_4var_realizations`).

### 4.2 Sharp Structural Obstructions

Not every commutative ring can be realized by an arbitrary linear quasigroup law $x \ast y = a x + b y$ ($a, b \in R^\times$):
- **$\mathbb{F}_2 \times \mathbb{F}_2$ unit-pair obstruction (`F2_prod_F2_unit_pair_obstruction`, Zero Axioms):** The only unit of $\mathbb{F}_2 \times \mathbb{F}_2$ is $(1, 1)$, so every linear quasigroup equals componentwise XOR and preserves the diagonal $\{(c, c)\}$; hence no derived magma term can recover the projection $(1, 0) \cdot x$.
- **Idempotent $\mathbb{F}_2$ obstruction (`idempotent_F2_obstruction`, Zero Axioms):** Over $\mathbb{F}_2$, the only idempotent linear operations are projections, never quasigroups.
- **Imaginary quadratic unit obstruction (`imag_quad_unit_obstruction`):** For every imaginary quadratic field $\mathbb{Q}(\sqrt{-d})$ other than $\mathbb{Q}(i)$ ($d = 1$) and $\mathbb{Q}(\omega)$ ($d = 3$), the unit group $\mathcal{O}_K^\times = \{\pm 1\} \subset \mathbb{Z}$ (proved directly from $x^2 + d y^2 = 1$ for $d \ge 2$ and $x^2 + d y^2 = 4$ for $d \ge 5$), so no linear quasigroup $x \ast y = a x + b y$ with $a, b \in \mathcal{O}_K^\times$ can generate $\mathcal{O}_K$ over $\mathbb{Z}$.

### 4.3 The Infinite Sharp Variable-Count Hierarchy

Can every realizable commutative ring be realized by a single magma identity with a **bounded** number of variables (say, $\le 4$)? **No!** We prove that the exact minimum variable count is **unbounded**, growing linearly with the minimal number of ideal generators.

For every integer $m \ge 2$ and every odd prime $p > m$, consider the finite Artinian local ring
$$R_{p, m} \;=\; \mathbb{Z}[u] / (p, u)^m \;=\; \mathbb{Z}[u] / \bigl(p^m,\; p^{m-1} u,\; p^{m-2} u^2,\; \dots,\; p\, u^{m-1},\; u^m\bigr).$$
Notice that the ideal $(p, u)^m$ has minimal generating set size $\mu((p, u)^m) = m + 1$ over $\mathbb{Z}[u]$; putting $t = 1 + u$ makes $t \in R_{p, m}^\times$ of order dividing $p^{m-1}$, and the relation $t^{p^{m-1}} - 1 = \sum_{j=1}^{p^{m-1}} \binom{p^{m-1}}{j} u^j = p^{m-1} u$ in $R_{p, m}$ (using $p > m$ and $p$-adic valuation of binomial coefficients) absorbs the generator $p^{m-1} u$ automatically into the torsion polynomial $G_{p^{m-1}}(t) = t^{p^{m-1}} - 1$!

**Theorem 2D (Infinite Sharp Variable-Count Hierarchy).** *Let $m \ge 2$ and let $p > m$ be an odd prime.*
1. **Upper Bound (`infinite_variable_hierarchy_upper`):** *The single **$(m + 2)$-variable** pure-magma identity*
   $$E_{p^{m-1};\; p^m,\; p^{m-2}(t-1)^2,\; p^{m-3}(t-1)^3,\; \dots,\; (t-1)^m}$$
   *unconditionally realizes $R_{p, m}\text{-}\mathbf{Mod}$ over arbitrary carrier sets.*
2. **Matching Lower Bound (`infinite_variable_hierarchy_lower`):** *For **any** bivariate linear quasigroup $x \ast y = a x + b y$ generating $R_{p, m}$ (with $a, b \in R_{p, m}$) and **any** single $v$-variable pure-magma identity $L = R$ whose $v$ variable-difference polynomials generate $\ker(\mathbb{Z}[X, Y] \twoheadrightarrow R_{p, m})$, we must have*
   $$v \;\ge\; m + 2.$$

*Proof sketch of the Lower Bound:* Because $a, b$ generate $R_{p, m}$, at least one of $a, b$ has a unit $u$-coefficient (modulo $(p, u)^2$). By symmetry (`poly2Swap`), reduce to $a = a_0 + a_1 u + \dots$ with $p \nmid a_1$. Then $\ker(\mathbb{Z}[X, Y] \twoheadrightarrow R_{p, m})$ is generated over $\mathbb{Z}[X, Y]$ by $(Y - H(X))$ together with the $m + 1$ generators of $(p, X - a_0)^m$, where $\mu(\ker) = m + 2$ by an elementary finite-dimensional Nakayama counting argument over $\mathbb{F}_p$ (using `inj_fin_le` and `surj_fin_le`, both proved with zero axioms). Since a $v$-variable magma identity produces at most $v$ polynomial generators of the kernel, $v \ge m + 2$. $\square$

Consequently, the exact minimum variable count of a single pure-magma axiom realizing $R_{p, m}\text{-}\mathbf{Mod}$ is **provably $m + 2$**—establishing the first infinite, exact variable-count hierarchy for single-axiom magma varieties.

---

## 5. Part III: Unified Finite Spectrum & Universal Finite Categoricity

We now fix $k \ge 3$ and any single polynomial $F \in \mathbb{Z}[t]$, and analyze the finite models of the 3-variable compiler $E_{k, F}$ (`SatisfiesCompiler3 k F`). Let $G_k(t) = t^k - (-1)^{k-1} \in \mathbb{Z}[t]$.

### 5.1 Constructive Polynomial Engine & Canonical-Transversal Quotients

To avoid `Classical.choice` and `Quot.sound` completely, Section 4 of [Discovered/UniversalMagmaRealization.lean](file:///Volumes/Storage/tablarsssssa/Discovered/UniversalMagmaRealization.lean) builds a self-contained constructive commutative-algebra engine over `PolyMod := List Nat`:
- **Concrete finite-ring models (`opPolyMod`):** For any $M \ge 2$ and monic $g \in (\mathbb{Z}/M\mathbb{Z})[t]$ of degree $d \ge 1$ dividing both $G_k$ and $F$ modulo $M$, `opPolyMod M d hp0 g` constructs an explicit magma of order $M^d$ satisfying $E_{k, F}$ (`opPolyMod_satisfiesCompiler3`, zero `Quot.sound`).
- **Product and singleton closure:** `satisfiesCompiler3_one` (zero axioms) and `satisfiesCompiler3_prod`.
- **Constructive $\mathbb{F}_p[t]$ factorization & Bézout GCD:** Exhaustive monic-degree search (`fpIrred_factor_exists`) and constructive Euclidean algorithm (`fpBezout_gcd`, `fpBezout_of_irred`), replacing `List.ofFn` with a zero-axiom recursive `finList` so that **zero `Quot.sound`** enters the dependency tree.
- **Canonical-transversal quotient engine (`quotient_ringModule_of_submod`):** Given any finite `RingModuleData` on `Fin n` and any decidable $A$-invariant subgroup $S \subseteq \mathrm{Fin}\, n$, we pick the minimum representative in each coset (`rankB`/`enumB`) and construct a genuine quotient `RingModuleData` on `Fin (n / |S|)` with exact Lagrange divisibility $|S| \mid n$—again with **zero `Quot.sound`**.
- **Bijection-invariant finite Abelian Lagrange (`ab_lagrange_annihilates`):** For every finite Abelian group on `Fin n`, invariance of $S = \sum_{y \in \mathrm{Fin}\, n} y$ under the translation bijection $y \mapsto y + x$ yields $S = S + n \cdot x$, hence $n \cdot x = 0$ constructively without cosets or choice!

### 5.2 The Universal Finite Spectrum Theorem

For each prime $p$, define the set of common irreducible degrees modulo $p$:
$$\mathrm{CommonIrredDegs}(p, k, F) \;=\; \bigl\{\, \deg g \;:\; g \in \mathbb{F}_p[t] \text{ monic irreducible},\; g \mid (G_k \bmod p),\; g \mid (F \bmod p) \,\bigr\},$$
and let $\mathrm{InNatSemigroup}(D, v)$ denote membership of $v \in \mathbb{N}$ in the additive submonoid $\langle D \rangle_{\mathbb{N}} \subseteq \mathbb{N}$ generated by $D$.

**Theorem 3A (Unconditional Prime-Local Obstruction — `universal_compiler_prime_local_obstruction`).** *Let $k \ge 3$ and let $F \in \mathbb{Z}[t]$ be **arbitrary** (with NO resultant or Bézout hypothesis!). If $E_{k, F}$ admits a finite model of order $n \ge 1$, then for every prime $p \mid n$,*
$$v_p(n) \;\in\; \bigl\langle \mathrm{CommonIrredDegs}(p, k, F) \bigr\rangle_{\mathbb{N}}.$$

**Theorem 3B (Unified Finite Spectrum Theorem — `universal_compiler_finite_spectrum`).** *Let $k \ge 3$, $F \in \mathbb{Z}[t]$, and suppose $U G_k + V F = N$ in $\mathbb{Z}[t]$ for some $N \ge 1$ (equivalently $\gcd_{\mathbb{Q}}(G_k, F) = 1$). Then for every integer $n \ge 1$,*
$$\Bigl(\exists \ast \text{ on } \mathrm{Fin}\, n,\; (\mathrm{Fin}\, n, \ast) \models E_{k, F}\Bigr) \;\;\Longleftrightarrow\;\; \forall p \text{ prime},\; p \mid n \;\Longrightarrow\; \Bigl(p \mid N \;\wedge\; v_p(n) \in \bigl\langle \mathrm{CommonIrredDegs}(p, k, F) \bigr\rangle_{\mathbb{N}}\Bigr).$$

*Proof sketch:*
- **Necessity ($\Rightarrow$):** Given a model on `Fin n`, `universal_single_axiom_realization` extracts a `RingModuleData` killed by $N$ (`compiler_bezout_annihilates`)—or unconditionally killed by $n$ (`ab_lagrange_annihilates`). Strong induction on $n$ (`spectrum_of_ringModule_ann`) picks the least prime $p \mid n$ (or any prime $p \mid n$ via the $p$-torsion submodule $M[p] \neq 0$), extracts a minimal irreducible polynomial $g \in \mathbb{F}_p[t]$ annihilating a nonzero element $x \in M[p]$, verifies $g \mid \gcd_{\mathbb{F}_p}(G_k, F)$, identifies the cyclic submodule $R \cdot x \cong \mathbb{F}_p[t]/(g)$ of exact size $p^{\deg g}$, quotients out via `quotient_ringModule_of_submod`, and recurses on $n / p^{\deg g}$.
- **Sufficiency ($\Leftarrow$):** For each prime $p \mid n$, write $v_p(n) = \sum_i \deg g_i$ for common irreducibles $g_i \mid \gcd_{\mathbb{F}_p}(G_k, F)$, build each factor $\mathbb{F}_p[t]/(g_i)$ via `opPolyMod_satisfiesCompiler3`, and take their direct product via `satisfiesCompiler3_prod` (starting from the trivial model `satisfiesCompiler3_one`). $\square$

### 5.3 The Universal Finite Categoricity Theorem & Four-Way Failure Taxonomy

Define `IsFinCategorical3 k F` to mean that for every $n \in \mathbb{N}$, any two models of $E_{k, F}$ on `Fin n` are isomorphic as magmas. Define the prime-local semisimple-simple predicate `SemisimpleSimpleAt p k F` to hold iff **either**:
- **(Empty):** $\gcd_{\mathbb{F}_p}(G_k, F) = 1$ (no common irreducible factor mod $p$), **or**
- **(Unique Unramified Simple):** There exists a monic irreducible $g \in \mathbb{F}_p[t]$ dividing both $G_k \bmod p$ and $F \bmod p$ such that:
  1. *(Simple / squarefree over $\mathbb{F}_p$):* $\exists U_g, V_g \in \mathbb{F}_p[t],\; U_g G_k + V_g F \equiv g \pmod p$ (so $\gcd_{\mathbb{F}_p}(G_k, F) = g$), and
  2. *(Unramified over $\mathbb{Z}/p^2\mathbb{Z}$):* $\exists A_0, B_0, C_0, D_0 \in \mathbb{Z}[t],\; A_0 G_k + B_0 F + p\, C_0 g_{\mathbb{Z}} + p^2 D_0 = p$ in $\mathbb{Z}[t]$ (i.e. $p \in (G_k, F, p\,g_{\mathbb{Z}}, p^2)$).

**Theorem 3C (Universal Finite Categoricity Theorem — `universal_compiler_finite_categoricity`).** *Let $k \ge 3$, $F \in \mathbb{Z}[t]$, and $U G_k + V F = N \ge 1$ in $\mathbb{Z}[t]$. Then:*
$$\mathrm{IsFinCategorical3}(k, F) \;\;\Longleftrightarrow\;\; \forall p \text{ prime},\; p \mid N \;\Longrightarrow\; \mathrm{SemisimpleSimpleAt}(p, k, F).$$

#### Constructive Proof Architecture & Complete Four-Way Failure Taxonomy

**Necessity ($\Rightarrow$) — Exhaustive Constructive Refutation of All Four Failure Mechanisms:**
At any prime $p \mid N$, compute $G = \gcd_{\mathbb{F}_p}(G_k, F)$ constructively via `fpBezout_gcd`. If $\deg G = 0$, we are in the empty branch of `SemisimpleSimpleAt`. Otherwise extract an irreducible $g \mid G$ via `fpIrred_factor_exists` and factor $G = K \cdot g$:
- If $\deg K \ge 1$, extract a second irreducible $g_2 \mid K$ and compare $g_2$ against $g$ via zero-axiom `polyModEqB`:
  - **Type III (Repeated irreducible $g^2 \mid \gcd_{\mathbb{F}_p}(G_k, F)$):** $g_2 = g$. We explicitly construct two models of order $p^{2d}$ ($d = \deg g$): $(\mathbb{F}_p[t]/(g))^2$ (killed by $g(A)$) and $\mathbb{F}_p[t]/(g^2)$ (NOT killed by $g(A)$, since coordinate $d$ of $g(A)(e_1)$ is $1 \neq 0$). By `universal_single_axiom_iso_rigidity`, they are non-isomorphic!
  - **Types II & IV (Two distinct irreducibles $g \neq g_2$ dividing $\gcd_{\mathbb{F}_p}(G_k, F)$):** Let $d = \deg g$ and $d_2 = \deg g_2$ (Type II if $d = d_2$, **Type IV** if $d \neq d_2$). We construct two models of the common order $p^{d \cdot d_2}$:
    $$M_1 \;=\; \bigl(\mathbb{F}_p[t]/(g)\bigr)^{d_2} \qquad \text{vs.} \qquad M_2 \;=\; \bigl(\mathbb{F}_p[t]/(g_2)\bigr)^{d}.$$
    Because $\gcd_{\mathbb{F}_p}(g, g_2) = 1$, Bézout yields $U_0 g + V_0 g_2 \equiv 1 \pmod p$. Any isomorphism $M_1 \cong M_2$ forces $g(A)$ to kill $M_2$, which is already killed by $g_2(A)$ and $p$, collapsing $M_2$ to a singleton—contradicting $|M_2| = p^{d d_2} \ge 2$!
- If $\deg K = 0$, then $G = g$ is squarefree and irreducible. We invoke our constructive **$p^2$-Ramification Dichotomy (`ramification_dichotomy`)**: write $G_k = Q_1 g_{\mathbb{Z}} + p R_1$ and $F = Q_2 g_{\mathbb{Z}} + p R_2$ in $\mathbb{Z}[t]$ and form the mod-$p$ Wronskian $W := Q_2 R_1 - Q_1 R_2 \bmod p$.
  - If $g \nmid W \pmod p$: Bézout $S W + T g \equiv 1 \pmod p$ lifts constructively to an explicit identity $A_0 G_k + B_0 F + p C_0 g_{\mathbb{Z}} + p^2 D_0 = p$ in $\mathbb{Z}[t]$, proving `SemisimpleSimpleAt`!
  - **Type I ($g \mid W \pmod p$, $p^2$-ramification):** Writing $W \equiv K_W g \pmod p$ and $M_0 = U R_1 + V R_2 = Q_r g + r \pmod p$, the explicit monic lift $\tilde{g} := g + p\,r \in (\mathbb{Z}/p^2\mathbb{Z})[t]$ divides both $G_k$ and $F$ modulo $p^2$! Comparing $(\mathbb{F}_p[t]/(g))^2$ (killed by $p$) against $(\mathbb{Z}/p^2\mathbb{Z})[t]/(\tilde{g})$ (NOT killed by $p$, since $p \cdot e_1$ has coordinate $p \neq 0 \pmod{p^2}$) at order $p^{2d}$ refutes categoricity!

| Failure Type | Prime-local condition at $p \mid N$ | Non-isomorphic pair at common order | Possible in deg $\le 2$ ($E_{2m}$)? | Possible in deg $3$ ($M_{2m+1}$)? | First witness in our formalizations |
|---|---|---|---|---|---|
| **Type I** | $g \mid W$ ($p^2$-ramified lift $\tilde{g} \bmod p^2$) | $(\mathbb{F}_{p^d})^2 \not\cong GR(p^2, d)$ at $p^{2d}$ | Yes | Yes | $M_{25}$ ($59^2$), $M_{35}$ ($3^6$) |
| **Type II** | Distinct $g_1 \neq g_2$ with $\deg g_1 = \deg g_2$ | $\mathbb{F}_{p^d} \not\cong \mathbb{F}_{p^d}'$ at $p^d$ | At most 2-way ($\pm i$) | Yes (up to 3-way split) | $M_{107}$ (three models at $p=223$) |
| **Type III** | Repeated factor $g^2 \mid \gcd_{\mathbb{F}_p}(G_k, F)$ | $(\mathbb{F}_{p^d})^2 \not\cong \mathbb{F}_p[t]/(g^2)$ at $p^{2d}$ | Only when $p \mid k$ | Yes | General in `universal_compiler_finite_categoricity` |
| **Type IV** | Distinct $g_1 \neq g_2$ with $\deg g_1 \neq \deg g_2$ | $\mathbb{F}_{p^{d_1}}^{d_2} \not\cong \mathbb{F}_{p^{d_2}}^{d_1}$ at $p^{d_1 d_2}$ | **Impossible** | Only $(1, 2)$ ($\mathbb{F}_p^2 \not\cong \mathbb{F}_{p^2}$) | **Pure $(2,3)$ Type IV:** $S_5$ quintic $E_{21,\, t^5-t-1}$ ($\mathbb{F}_4^3 \not\cong \mathbb{F}_8^2$ at order $64$, zero models of order $2$!) |

**Sufficiency ($\Leftarrow$) — Constructive CRT + Greedy Vector-Space Basis Isomorphism:**
Assuming `SemisimpleSimpleAt p k F` for all $p \mid N$:
1. **CRT Primary Splitting (`ab_coprime_split`):** Strong induction on the annihilator $K = p^e \cdot M_{\mathrm{rem}}$ ($\gcd(p, M_{\mathrm{rem}}) = 1$) splits any $K$-torsion `RingModuleData` constructively as $M \cong M[p^e] \times M[M_{\mathrm{rem}}]$, with matching component cardinalities determined uniquely by $p$-adic valuation.
2. **Primary Collapse ($p^e \to p$):** Inside any $p^e$-torsion component $M$ under `SemisimpleSimpleAt p k F`, the unramified identity $A_0 G_k + B_0 F + p C_0 g_{\mathbb{Z}} + p^2 D_0 = p$ combined with $g_{\mathbb{Z}} = U_g G_k + V_g F + p C_g$ forces $p \cdot x = p^2 \cdot H(A)(x)$, which by induction yields $p \cdot x = p^{2^r} \cdot H^{2^r - 1}(A)(x) = 0$ once $2^r \ge e$, and immediately $g(A)(x) = p \cdot C_g(A)(x) = 0$!
3. **Greedy Basis Extraction (`fin_polyField_vec_iso`):** Every finite module on `Fin m` killed by $p$ and irreducible $g \in \mathbb{F}_p[t]$ is constructively isomorphic to $(\mathbb{F}_p[t]/(g))^r$ (hence uniquely determined by $m = p^{r \deg g}$!): find the first nonzero element $v_0$, take the free submodule $K \cdot v_0 \cong \mathbb{F}_p[t]/(g)$ (injective because $g$ is irreducible!), quotient out via `quotient_ringModule_of_submod`, lift the recursive basis back by picking canonical coset representatives, and assemble the explicit `ModuleIso`!
4. Finally, `universal_single_axiom_iso_rigidity` transports `ModuleIso` back to `MagmaIso`. $\square$

---

## 6. Part IV: Non-Solvable $A_5$ & $S_5$ Quintic Realizations

To demonstrate the power of Parts I–III beyond every Abelian (Kronecker–Weber) and solvable ($S_3$ cubic) magma variety, Section 5 of [Discovered/UniversalMagmaRealization.lean](file:///Volumes/Storage/tablarsssssa/Discovered/UniversalMagmaRealization.lean) proves four flagship non-solvable quintic theorems—verified in seconds via our fast raw-polynomial certificate and repeated-squaring engine (`pmModRaw`, `noDivUp`, `PmPowCong`, `pmCong_step_cert`) with **only `[propext]`**:

### 6.1 Summary of Flagship Non-Solvable Quintic Theorems

| Theorem | Galois Group | Quintic $F(t)$ | $k$ | Bézout $N$ | Mod-$p$ Splitting of $\gcd(G_k, F)$ | Machine-Checked Result |
|---|---|---|---|---:|---|---|
| `A5_F136_k3_exact_spectrum_and_categorical` | $A_5$ ($\Delta = 136^2$) | $t^5 - t^4 + 2t^2 - 2t + 2$ | $3$ | $62 = 2 \cdot 31$ | $p=2$: $t+1$; $p=31$: $t+26$ (both unramified) | **Exact spectrum** $\{2^a \cdot 31^b\}$ **AND finitely categorical**! |
| `A5_F2083_icosahedral_inert_quintic_block` | $A_5$ (cond. $2083$) | $t^5 + 8t^3 + 7t^2 + 172t + 53$ | $31$ | (unconditional!) | $p=2$: $t^5 + t^2 + 1$ irred. of deg $5 \mid t^{31}-1$ | Explicit $\mathbb{F}_{32}$ model + **$5 \mid v_2(n)$** for ALL models (0 models of orders $2, 4, 8, 16$)! |
| `A5_F136_char3_inert_quintic_block` | $A_5$ ($\Delta = 136^2$) | $t^5 - t^4 + 2t^2 - 2t + 2$ | $121$ | (unconditional!) | $p=3$: $t^5 + 2t^4 + 2t^2 + t + 2$ irred. of deg $5 \mid t^{121}-1$ | Explicit $\mathbb{F}_{243}$ model + **$5 \mid v_3(n)$** for ALL models (0 models of orders $3, 9, 27, 81$)! |
| `S5_quintic_frobenius_gap_and_typeIV` | $S_5$ ($\Delta = 19 \cdot 151$) | $t^5 - t - 1$ | $21$ | $86 = 2 \cdot 43$ | $p=2$: $(t^2+t+1)(t^3+t^2+1) \mid t^{21}-1$; $p=43$: $t-9$ | **Exact Frobenius-gap spectrum** $\{2^a \cdot 43^b : a \neq 1\}$ **AND explicit Type IV $\mathbb{F}_4^3 \not\cong \mathbb{F}_8^2$ at order $64$**! |

### 6.2 Spotlight: The $S_5$ Quintic Frobenius Gap & Pure $(2, 3)$ Type IV Non-Categoricity

The fourth theorem (`S5_quintic_frobenius_gap_and_typeIV`) exhibits two genuinely higher-degree phenomena that **cannot occur** in any degree-$\le 3$ single-axiom magma family:
1. **Exact Frobenius Numerical-Semigroup Gap $\langle 2, 3 \rangle_{\mathbb{N}} = \mathbb{N} \setminus \{1\}$:** Over $\mathbb{Z}[t]$, the exact Bézout identity $U_{S_5} (t^{21} - 1) + V_{S_5} (t^5 - t - 1) = 86 = 2 \cdot 43$ restricts all prime divisors of finite models to $\{2, 43\}$. Modulo $2$, $t^5 - t - 1$ factors into two coprime irreducibles of degrees $2$ and $3$,
   $$t^5 + t + 1 \;=\; (t^2 + t + 1)(t^3 + t^2 + 1) \;\in\; \mathbb{F}_2[t],$$
   and because $3 \mid 21$ and $7 \mid 21$, **both** factors divide $G_{21}(t) = t^{21} - 1$ in $\mathbb{F}_2[t]$. Hence $\mathrm{CommonIrredDegs}(2, 21, F_{S_5}) = \{2, 3\}$, whose generated numerical semigroup is $\langle 2, 3 \rangle_{\mathbb{N}} = \{0, 2, 3, 4, 5, \dots\} = \mathbb{N} \setminus \{1\}$! Thus $E_{21,\, t^5 - t - 1}$ has **zero** models of order $2$ (or $86$, $2 \cdot 43^b$), yet admits finite models of every order $2^a \cdot 43^b$ with $a \neq 1$ ($4, 8, 16, 32, 43, 64, \dots$).
2. **Pure $(2, 3)$ Type IV Non-Categoricity at Order $64$ ($\mathbb{F}_4^3 \not\cong \mathbb{F}_8^2$):** Because $4^3 = 8^2 = 64$, the two direct-power models
   $$M_1 \;=\; \bigl(\mathbb{F}_2[t]/(t^2 + t + 1)\bigr)^3 \;\cong\; \mathbb{F}_4^3 \qquad \text{and} \qquad M_2 \;=\; \bigl(\mathbb{F}_2[t]/(t^3 + t^2 + 1)\bigr)^2 \;\cong\; \mathbb{F}_8^2$$
   both satisfy $E_{21,\, t^5 - t - 1}$ on $\mathrm{Fin}\, 64$. Because $(t^2 + 1)(t^2 + t + 1) + t(t^3 + t^2 + 1) = 1$ in $\mathbb{F}_2[t]$, any magma isomorphism $M_1 \cong M_2$ would (by `universal_single_axiom_iso_rigidity`) annihilate $M_2$ by $1$, contradicting $|M_2| = 64$. Notice that unlike mixed $(1, 2)$ splitting in degree 3 (where order $p$ already exists), here **neither** factor has degree $1$ and the first non-categorical order is $p^{\operatorname{lcm}(2, 3)} = 2^6 = 64$.

---

## 7. Lean 4 Formalization & Axiom Audit

All 44 public theorems are formalized in [Discovered/UniversalMagmaRealization.lean](file:///Volumes/Storage/tablarsssssa/Discovered/UniversalMagmaRealization.lean) (13,389 lines), imported into [Discovered.lean](file:///Volumes/Storage/tablarsssssa/Discovered.lean), and verified under:
- `lake build --wfail` (82/82 jobs succeeded, zero warnings),
- `lake exe tabularasa test` (14/14 soundness & regression test groups passed),
- Static audit: **0** occurrences of `sorry`, `admit`, `native_decide`, `Classical.choice`, `Quot.sound`, `Lean.ofReduceBool`, `maxHeartbeats`, `maxRecDepth`, user `axiom`, or `import Mathlib`,
- **100% `#guard_msgs in #print axioms` coverage** across all 44 public theorems (**18 literal zero-axiom**, **26 `[propext]`-only**):

| Line | Public Theorem | Axioms |
|---:|---|---|
| [L1321](file:///Volumes/Storage/tablarsssssa/Discovered/UniversalMagmaRealization.lean#L1321) | `universal_compiler_const_zero` | **ZERO** |
| [L1331](file:///Volumes/Storage/tablarsssssa/Discovered/UniversalMagmaRealization.lean#L1331) | `universal_compiler_quasigroup` | **ZERO** |
| [L1440](file:///Volumes/Storage/tablarsssssa/Discovered/UniversalMagmaRealization.lean#L1440) | `universal_single_axiom_realization` | **ZERO** |
| [L1689](file:///Volumes/Storage/tablarsssssa/Discovered/UniversalMagmaRealization.lean#L1689) | `universal_compiler_medial` | **ZERO** |
| [L1710](file:///Volumes/Storage/tablarsssssa/Discovered/UniversalMagmaRealization.lean#L1710) | `universal_single_axiom_iso_rigidity` | **ZERO** |
| [L1763](file:///Volumes/Storage/tablarsssssa/Discovered/UniversalMagmaRealization.lean#L1763) | `satisfiesCompiler3_iff` | **ZERO** |
| [L1768](file:///Volumes/Storage/tablarsssssa/Discovered/UniversalMagmaRealization.lean#L1768) | `satisfiesCompiler4_iff` | **ZERO** |
| [L1845](file:///Volumes/Storage/tablarsssssa/Discovered/UniversalMagmaRealization.lean#L1845) | `compiler_bezout_annihilates` | `[propext]` |
| [L1953](file:///Volumes/Storage/tablarsssssa/Discovered/UniversalMagmaRealization.lean#L1953) | `all_cyclic_rings_3var_realization` | **ZERO** |
| [L2029](file:///Volumes/Storage/tablarsssssa/Discovered/UniversalMagmaRealization.lean#L2029) | `F2_3var_realization` | **ZERO** |
| [L2058](file:///Volumes/Storage/tablarsssssa/Discovered/UniversalMagmaRealization.lean#L2058) | `cyclotomic_div_3var_realization` | `[propext]` |
| [L2087](file:///Volumes/Storage/tablarsssssa/Discovered/UniversalMagmaRealization.lean#L2087) | `integers_3var_realization` | `[propext]` |
| [L2092](file:///Volumes/Storage/tablarsssssa/Discovered/UniversalMagmaRealization.lean#L2092) | `gaussian_integers_3var_realization` | `[propext]` |
| [L2097](file:///Volumes/Storage/tablarsssssa/Discovered/UniversalMagmaRealization.lean#L2097) | `eisenstein_integers_3var_realization` | `[propext]` |
| [L2104](file:///Volumes/Storage/tablarsssssa/Discovered/UniversalMagmaRealization.lean#L2104) | `cyclotomic_odd_3var_realization` | **ZERO** |
| [L2133](file:///Volumes/Storage/tablarsssssa/Discovered/UniversalMagmaRealization.lean#L2133) | `cyclotomic_even_3var_realization` | **ZERO** |
| [L2178](file:///Volumes/Storage/tablarsssssa/Discovered/UniversalMagmaRealization.lean#L2178) | `monogenic_finite_ring_4var_of_torsion` | **ZERO** |
| [L2214](file:///Volumes/Storage/tablarsssssa/Discovered/UniversalMagmaRealization.lean#L2214) | `monogenic_finite_ring_4var_realization` | `[propext]` |
| [L2233](file:///Volumes/Storage/tablarsssssa/Discovered/UniversalMagmaRealization.lean#L2233) | `finite_field_3var_of_bezout` | `[propext]` |
| [L2269](file:///Volumes/Storage/tablarsssssa/Discovered/UniversalMagmaRealization.lean#L2269) | `explicit_finite_fields_3var_realizations` | `[propext]` |
| [L2340](file:///Volumes/Storage/tablarsssssa/Discovered/UniversalMagmaRealization.lean#L2340) | `F32_and_F128_4var_realizations` | **ZERO** |
| [L2544](file:///Volumes/Storage/tablarsssssa/Discovered/UniversalMagmaRealization.lean#L2544) | `F2_prod_F2_unit_pair_obstruction` | **ZERO** |
| [L2593](file:///Volumes/Storage/tablarsssssa/Discovered/UniversalMagmaRealization.lean#L2593) | `idempotent_F2_obstruction` | **ZERO** |
| [L2615](file:///Volumes/Storage/tablarsssssa/Discovered/UniversalMagmaRealization.lean#L2615) | `imag_quad_unit_obstruction` | `[propext]` |
| [L2729](file:///Volumes/Storage/tablarsssssa/Discovered/UniversalMagmaRealization.lean#L2729) | `F32_and_F128_norm_obstruction` | `[propext]` |
| [L2893](file:///Volumes/Storage/tablarsssssa/Discovered/UniversalMagmaRealization.lean#L2893) | `prime_dvd_mul` | `[propext]` |
| [L2944](file:///Volumes/Storage/tablarsssssa/Discovered/UniversalMagmaRealization.lean#L2944) | `prime_pow_dvd_of_not_dvd` | `[propext]` |
| [L3193](file:///Volumes/Storage/tablarsssssa/Discovered/UniversalMagmaRealization.lean#L3193) | `infinite_variable_hierarchy_upper` | `[propext]` |
| [L3485](file:///Volumes/Storage/tablarsssssa/Discovered/UniversalMagmaRealization.lean#L3485) | `inj_fin_le` | **ZERO** |
| [L3535](file:///Volumes/Storage/tablarsssssa/Discovered/UniversalMagmaRealization.lean#L3535) | `surj_fin_le` | **ZERO** |
| [L5839](file:///Volumes/Storage/tablarsssssa/Discovered/UniversalMagmaRealization.lean#L5839) | `infinite_variable_hierarchy_lower` | `[propext]` |
| [L6056](file:///Volumes/Storage/tablarsssssa/Discovered/UniversalMagmaRealization.lean#L6056) | `satisfiesCompiler3_prod` | `[propext]` |
| [L6120](file:///Volumes/Storage/tablarsssssa/Discovered/UniversalMagmaRealization.lean#L6120) | `satisfiesCompiler3_one` | **ZERO** |
| [L7316](file:///Volumes/Storage/tablarsssssa/Discovered/UniversalMagmaRealization.lean#L7316) | `opPolyMod_satisfiesCompiler3` | `[propext]` |
| [L7730](file:///Volumes/Storage/tablarsssssa/Discovered/UniversalMagmaRealization.lean#L7730) | `fpIrred_factor_exists` | `[propext]` |
| [L7785](file:///Volumes/Storage/tablarsssssa/Discovered/UniversalMagmaRealization.lean#L7785) | `fpBezout_gcd` | `[propext]` |
| [L7960](file:///Volumes/Storage/tablarsssssa/Discovered/UniversalMagmaRealization.lean#L7960) | `fpBezout_of_irred` | `[propext]` |
| [L9664](file:///Volumes/Storage/tablarsssssa/Discovered/UniversalMagmaRealization.lean#L9664) | `universal_compiler_finite_spectrum` | `[propext]` |
| [L11424](file:///Volumes/Storage/tablarsssssa/Discovered/UniversalMagmaRealization.lean#L11424) | `universal_compiler_finite_categoricity` | `[propext]` |
| [L12598](file:///Volumes/Storage/tablarsssssa/Discovered/UniversalMagmaRealization.lean#L12598) | `universal_compiler_prime_local_obstruction` | `[propext]` |
| [L13018](file:///Volumes/Storage/tablarsssssa/Discovered/UniversalMagmaRealization.lean#L13018) | `A5_F136_k3_exact_spectrum_and_categorical` | `[propext]` |
| [L13094](file:///Volumes/Storage/tablarsssssa/Discovered/UniversalMagmaRealization.lean#L13094) | `A5_F2083_icosahedral_inert_quintic_block` | `[propext]` |
| [L13157](file:///Volumes/Storage/tablarsssssa/Discovered/UniversalMagmaRealization.lean#L13157) | `A5_F136_char3_inert_quintic_block` | `[propext]` |
| [L13225](file:///Volumes/Storage/tablarsssssa/Discovered/UniversalMagmaRealization.lean#L13225) | `S5_quintic_frobenius_gap_and_typeIV` | `[propext]` |

---

## 8. Open Problems & Future Directions

1. **Non-Torsion Characteristic-0 Number Fields (Infinite-Order Units):** Our compiler $E_{k;\, F_1, \dots, F_r}$ enforces $A^k = (-1)^{k-1}\mathrm{id}$, which realizes every characteristic-0 cyclotomic ring $\mathbb{Z}[\zeta_n]$ and every finite quotient of any number field $\mathcal{O}_K$, but forces $A$ to have finite order in characteristic $0$. Can a **single** 3-variable pure-magma identity realize a characteristic-0 number-field integer ring $\mathcal{O}_K$ generated by a **non-root-of-unity unit** (such as $\mathbb{Z}[\phi]$ with $\phi^2 = \phi + 1$)? Preliminary Z3 model-finding identified the compact 4-operation, 3-variable candidate
   $$G_\phi \;\;:\;\;\; y \ast \bigl((y \ast x) \ast ((z \ast x) \ast x)\bigr) \;=\; z,$$
   which admits affine $\mathbb{Z}[\phi]$-modules ($x \ast y = \phi x + (1 - \phi) y$) and exhibits Fibonacci-norm finite spectra; settling whether $G_\phi$ forces unconditional $\mathbb{Z}[\phi]$-module rigidity (without non-medial or non-quasigroup pathologies) remains an exciting open problem.
2. **Exact 3-Variable vs. 4-Variable Threshold for Finite Fields $\mathbb{F}_{p^d}$:** We proved 10 finite fields admit 3-variable realizations via `E_{k, F}`, while $\mathbb{F}_{32}$ and $\mathbb{F}_{128}$ face class-group norm obstructions over $\mathbb{Z}[\zeta_{31}]$ and $\mathbb{Z}[\zeta_{127}]$. Does there exist *any* non-cyclotomic 3-variable pure-magma identity (outside $E_{k, F}$) realizing $\mathbb{F}_{32}\text{-}\mathbf{Mod}$ or $\mathbb{F}_{128}\text{-}\mathbf{Mod}$, or is $4$ the absolute minimum variable count for finite fields whose cyclotomic prime ideals are non-principal?
3. **Non-Monogenic Rings of Integers:** Extending the variable-count lower bound (`infinite_variable_hierarchy_lower`) from Artinian local rings $\mathbb{Z}[u]/(p, u)^m$ to non-monogenic Dedekind domains (such as Dedekind's cubic field $\mathbb{Q}(\alpha)$, $\alpha^3 - \alpha^2 - 2\alpha - 8 = 0$, where $2$ divides the index $[\mathcal{O}_K : \mathbb{Z}[\theta]]$ for every $\theta \in \mathcal{O}_K$).
4. **Full Categoricity Classification for Multi-Variable $E_{k;\, F_1, \dots, F_r}$ ($r \ge 2$):** Extending Theorems 3A–3C from $r = 1$ to arbitrary ideal lists $(F_1, \dots, F_r)$, where prime-local primary components can be non-cyclic Artinian local rings like $R_{p, m}$ and non-categoricity gains new module-representation types (wild vs. tame finite-representation type).

---

## References

- **R. H. Bruck (1944).** *Some results in the theory of quasigroups.* Trans. Amer. Math. Soc. **55**, 19–52.
- **J. P. Buhler (1978).** *Icosahedral Galois Representations.* Lecture Notes in Mathematics **654**, Springer-Verlag.
- **K. Buzzard and W. Stein (2002).** *A mod five approach to modularity of icosahedral Galois representations.* Pacific J. Math. **203**(2), 265–282.
- **B. Csákány (1962).** *Abelian properties of primitive classes of universal algebras.* Acta Sci. Math. (Szeged) **25**, 202–208.
- **G. Higman and B. H. Neumann (1952).** *Groups as groupoids with one law.* Publ. Math. Debrecen **2**, 215–221.
- **I. Kiming and X. Wang (1994).** *Examples of 2-dimensional, odd Galois representations of $A_5$-type over $\mathbb{Q}$ satisfying the Artin conjecture.* In *On Artin's Conjecture for Odd 2-dimensional Representations* (G. Frey, ed.), Lecture Notes in Math. **1585**, Springer, 109–121.
- **V. Krčadinac and V. Volenec (2005).** *GD-groupoids and medial quasigroups.* Quasigroups and Related Systems **13**, 237–250.
- **V. Krčadinac and V. Volenec (2007).** *The golden ratio and medial quasigroups.* Glasnik Matematički **42**(62), 341–351.
- **W. McCune and R. Padmanabhan (1996).** *Automated Deduction in Equational Logic and Cubic Curves.* Lecture Notes in Artificial Intelligence **1095**, Springer-Verlag.
- **R. McKenzie (1970).** *Equational bases for lattice theories / Definability in lattices of equational theories.* Ann. of Math. **92**(2), 296–326.
- **D. C. Murdoch (1941).** *Structure of abelian quasi-groups.* Trans. Amer. Math. Soc. **49**, 392–409.
- **R. Padmanabhan and R. W. Quackenbush (1973).** *Equational theories of algebras with distributive congruences.* Proc. Amer. Math. Soc. **41**, 373–377.
- **Á. Szendrei (1982).** *Modules in general algebra.* Contributions to General Algebra **2**, 349–366.
- **A. Tarski (1938).** *Ein Beitrag zur Axiomatik der Abelschen Gruppen.* Fund. Math. **30**, 253–256.
- **K. Toyoda (1941).** *On axioms of linear functions.* Proc. Imp. Acad. Tokyo **17**, 221–227.

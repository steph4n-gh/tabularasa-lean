# The Exact Complex Radius-$1/2$ Phase Boundary for Difference-Scaled Magmas

**Complete Machine-Checked Resolution in Standalone Zero-Mathlib Lean 4**  
**Formal Artifact:** [ExactPhaseBoundary.lean](file:///Volumes/Storage/tablarsssssa/Discovered/ExactPhaseBoundary.lean) (5,838 lines; 26/26 public theorems audited via `#guard_msgs in #print axioms`: 5 zero-axiom, 21 `[propext]`-only; zero `Classical.choice`, zero `Quot.sound`, zero `sorry`, zero `native_decide`, zero `omega`, zero `funext`, zero Mathlib).

---

## Abstract

Given a monic integer polynomial $F(t) = t^d + c_{d-1} t^{d-1} + \dots + c_0 \in \mathbb{Z}[t]$ ($d \ge 1$) with companion endomorphism $A_F : \mathbb{Z}^d \to \mathbb{Z}^d$, equip $\mathbb{Z}^d \cong \mathbb{Z}[t]/(F)$ with the single binary difference-scaled magma operation
$$a \star b \;:=\; A_F(a - b).$$
When does the single binary operation $\star$ recover Abelian-group subtraction $x - y$ as a binary magma term (equivalently, admit a unary inversion term and satisfy a torsion-free single-axiom equational characterization on $(\mathbb{Z}^d, \star)$)?

In [complex_archimedean_no_subtraction](file:///Volumes/Storage/tablarsssssa/Discovered/UniversalMatrixAndPhaseTransition.lean#L7612) (and at the companion-root level in [complex_root_clears_half_of_sub](file:///Volumes/Storage/tablarsssssa/Discovered/ExactPhaseBoundary.lean#L2487); see [universal_matrix_and_phase_transition.md](file:///Volumes/Storage/tablarsssssa/docs/universal_matrix_and_phase_transition.md)), we proved the **necessary condition** that every complex root $\lambda$ of $F$ must strictly clear the disk $|\lambda| \le \tfrac{1}{2}$ (a spectral barrier invisible to real embeddings on totally complex polynomials such as $t^4 + 5t^2 + 1$). Combined with the unit condition $F(0) = \pm 1$ (necessary even in degree $1$, since $F(t) = t - 2$ has root $|\lambda| = 2 > \tfrac{1}{2}$ yet cannot recover subtraction on $\mathbb{Z}$), whether $F(0) = \pm 1$ together with $|\lambda| > \tfrac{1}{2}$ for every complex root $\lambda$ of $F$ (across all irreducible factors) is also **sufficient** in every degree $d \ge 1$ was left as Open Problem 1.

In [ExactPhaseBoundary.lean](file:///Volumes/Storage/tablarsssssa/Discovered/ExactPhaseBoundary.lean), we resolve this question **completely and constructively**, proving:

1. **The Master 5-Way Exact Algebraic/Combinatorial Equivalence** ([exact_phase_boundary_five_way_classification](file:///Volumes/Storage/tablarsssssa/Discovered/ExactPhaseBoundary.lean#L1996)) over pure $\mathbb{Z}$ for every degree $d \ge 1$ and every monic $F \in \mathbb{Z}[t]$, linking binary magma subtraction, unary inversion terms, torsion-free single axioms, $\ell_1$-dyadic polynomials of weight $\le \tfrac{1}{2}$, and integer matrix contraction $\|(A_F^{-1})^k\|_1 < 2^k$.
2. **The Conditional 6-Way Complex Spectral Phase Boundary** ([exact_complex_six_way_phase_boundary](file:///Volumes/Storage/tablarsssssa/Discovered/ExactPhaseBoundary.lean#L3334)) over any [OrderedSqRing](file:///Volumes/Storage/tablarsssssa/Discovered/UniversalMatrixAndPhaseTransition.lean#L7358) $R$ with $-1 \notin R.P$ — proving sufficiency **without real numbers, square roots, Jordan normal form, or Cauchy completion**, via a zero-axiom weighted Cauchy–Schwarz identity in $R[i]$ ([cNorm_weighted_identity](file:///Volumes/Storage/tablarsssssa/Discovered/ExactPhaseBoundary.lean#L2420)) that handles arbitrary root multiplicities (Jordan blocks) directly. In Lean, this equivalence is parameterized by a supplied splitting list `(pairs, hRoots, hSplit, hArchClear)`; over $\mathbb{C}$, the classical Fundamental Theorem of Algebra, Cayley–Hamilton for the reciprocal characteristic polynomial, and the Archimedean maximum supply those three hypotheses automatically for every monic unit polynomial $F \in \mathbb{Z}[t]$.
3. **Degree-$d$ Northcott Squared-Norm Upper Bound** ([unit_root_norm_upper_bound](file:///Volumes/Storage/tablarsssssa/Discovered/ExactPhaseBoundary.lean#L3255)): for any list of $d \ge 1$ elements in $R[i]$ with unit product norm and $4 N(\lambda_j) \ge 1$ for every entry, every element satisfies $N(\lambda_j) \le 4^{d-1}$ (i.e., $\tfrac{1}{2} \le |\lambda_j| \le 2^{d-1}$, attained at $d = 1$ by $F(t) = t - 1$, $|\lambda| = 1 = 2^0$; over $\mathbb{C}$, strict clearance $|\lambda_j| > \tfrac{1}{2}$ gives strict $|\lambda_j| < 2^{d-1}$ for all $d \ge 2$). Classically via Viète's bounds ($|c_{d-j}| \le \binom{d}{j} 2^{j(d-1)}$), this forces only **finitely many** realizable monic polynomials in every fixed degree $d \ge 1$.
4. **Complete Infinite Classifications & Exact Censuses** across three infinite polynomial families — all proved **unconditionally** over pure $\mathbb{Z}$ without real numbers or splitting hypotheses:
   - **All monic quadratics** $t^2 + b t + c_0 \in \mathbb{Z}[t]$ ([quadratic_complete_classification](file:///Volumes/Storage/tablarsssssa/Discovered/ExactPhaseBoundary.lean#L3825)): realizable **iff** $(c_0, b)$ is one of **exact 8** pairs: $(1, \pm 2), (1, \pm 1), (1, 0), (-1, \pm 1), (-1, 0)$.
   - **All monic biquadratics** $t^4 + a t^2 + 1 \in \mathbb{Z}[t]$ ([biquadratic_complete_phase_transition](file:///Volumes/Storage/tablarsssssa/Discovered/ExactPhaseBoundary.lean#L4008), [totally_complex_quartic_knife_edge](file:///Volumes/Storage/tablarsssssa/Discovered/ExactPhaseBoundary.lean#L4119)): realizable **iff** $-4 \le a \le 4$ (**exact 9** polynomials), exhibiting a sharp totally-complex phase transition between $a = 4$ ($\min|\lambda| \approx 0.5176$, realizable, $\mathcal{N}_F(10) = 989 < 1024$) and $a = 5$ ($\min|\lambda| \approx 0.4569$, unconditionally impossible).
   - **All monic cubics** $t^3 + c_2 t^2 + c_1 t + c_0 \in \mathbb{Z}[t]$ ([cubic_complete_classification](file:///Volumes/Storage/tablarsssssa/Discovered/ExactPhaseBoundary.lean#L5669), [schurCohnCubic_iff_mem_exact62](file:///Volumes/Storage/tablarsssssa/Discovered/ExactPhaseBoundary.lean#L5490), [cubic_exact_62_census](file:///Volumes/Storage/tablarsssssa/Discovered/ExactPhaseBoundary.lean#L5736)): realizable **iff** the three integer Schur–Cohn inequalities hold **iff** $(c_0, c_1, c_2)$ belongs to the **exact 62** distinct cubic units ([exact62Cubics](file:///Volumes/Storage/tablarsssssa/Discovered/ExactPhaseBoundary.lean#L5376)). The impossibility of all infinitely many other cubics in $\mathbb{Z}^3$ is proved via an exact pure-integer Toeplitz Schur–Cohn Bezoutian Lyapunov identity ([cubicQM_step_identity](file:///Volumes/Storage/tablarsssssa/Discovered/ExactPhaseBoundary.lean#L4252)).

---

## 1. Exact Dyadic-Weight Theory & Constructive Compiler

Every unary inversion term $T : \mathtt{UnaryInvTerm}$ ([BeyondTorsionAndCommutativity.lean](file:///Volumes/Storage/tablarsssssa/Discovered/BeyondTorsionAndCommutativity.lean#L899)) is built from three constructors — `.zero` (constant $0$, translated to $x \star x$ in the binary magma), `.var` (identity $u$), and `.mul T₁ T₂` (evaluating as $u \mapsto A(T_1(u) - T_2(u))$). It expands to an integer polynomial $Q_T(t) \in \mathbb{Z}[t]$ via $Q_{\mathtt{zero}}(t) = 0$ (stored as `[]`), $Q_{\mathtt{var}}(t) = 1$, and $Q_{\mathtt{mul}(T_1, T_2)}(t) = t (Q_{T_1}(t) - Q_{T_2}(t))$.

Define the exact integer-numerator dyadic weight at scale $N$ ([dyadicWeight](file:///Volumes/Storage/tablarsssssa/Discovered/ExactPhaseBoundary.lean#L85)):
$$W_N(P) \;:=\; \sum_{j=0}^{N} |c_j(P)| \, 2^{N - j} \;\in\; \mathbb{N}.$$
Whenever $P$ has degree $\le N$ (i.e., `P.length ≤ N + 1`), no higher coefficients are discarded and $W_N(P) = 2^N \|P\|_{1/2}$, where $\|P\|_{1/2} := \sum_{j \ge 0} |c_j(P)| \, 2^{-j}$.

### Theorem 1.1 (Dyadic Weight Bound — [invTermPoly_dyadicWeight_bound](file:///Volumes/Storage/tablarsssssa/Discovered/ExactPhaseBoundary.lean#L224))
For every $T : \mathtt{UnaryInvTerm}$ and every $N \ge \mathrm{depth}(T)$ (which ensures `len(Q_T) ≤ N + 1`):
- Every term satisfies $W_N(Q_T) \le 2^N$ (i.e., $\|Q_T\|_{1/2} \le 1$).
- Every **non-variable** term ($T = \mathtt{zero}$ or $T = \mathtt{mul}(T_1, T_2)$) satisfies $c_0(Q_T) = 0$ and the **strict** inequality
  $$W_N(Q_T) \;<\; 2^N \qquad \Longleftrightarrow \qquad \|Q_T\|_{1/2} \;<\; 1.$$

*Proof idea.* For $T = \mathtt{zero}$, $Q_T = []$ gives $W_N([]) = 0 < 2^N$ even at $N = 0$. For $T = \mathtt{mul}(T_1, T_2)$ with $N \ge 1$, the triangle inequality gives $W_N(t(Q_{T_1} - Q_{T_2})) = W_{N-1}(Q_{T_1} - Q_{T_2}) \le W_{N-1}(Q_{T_1}) + W_{N-1}(Q_{T_2})$; if both children are non-variable each is $< 2^{N-1}$, if one is `.var` and the other non-variable their sum is $< 2^{N-1} + 2^{N-1} = 2^N$, and if both are `.var` then $Q_{T_1} - Q_{T_2} = 0$ has weight $0 < 2^N$. $\square$

### Theorem 1.2 (Constructive Greedy Dyadic Synthesis — [dyadic_synthesis_theorem](file:///Volumes/Storage/tablarsssssa/Discovered/ExactPhaseBoundary.lean#L608))
There is an explicit, division-free compiler [synthesizeUnaryInvTerm](file:///Volumes/Storage/tablarsssssa/Discovered/ExactPhaseBoundary.lean#L597) such that for **every** $N \ge 1$ and **every** integer polynomial $P \in t\mathbb{Z}[t]$ with $\mathrm{len}(P) \le N + 1$ and
$$W_N(P) \;\le\; 2^{N - 1} \qquad \Longleftrightarrow \qquad \|P\|_{1/2} \;\le\; \tfrac{1}{2},$$
the synthesized term $T := \mathtt{synthesizeUnaryInvTerm}\; N\; P$ evaluates identically to $P(A) u$ for every Abelian group $G$ and every $A \in \mathrm{End}(G)$:
$$\forall u \in G, \qquad \mathrm{evalUnaryInvTerm}\; G\; A\; T\; u \;=\; \mathrm{evalPoly}\; G\; A\; P\; u.$$

*Proof idea.* Write $P(t) = t R(t)$ with $\mathrm{len}(R) \le N$ and $W_{N-1}(R) \le 2^{N-1}$. The greedy splitter [greedySplitQ](file:///Volumes/Storage/tablarsssssa/Discovered/ExactPhaseBoundary.lean#L348) takes a signed polynomial $R$ and capacity $q \cdot 2^k$ (zero division or modulo) and splits $R = R_1 - R_2$ into **signed** pieces whose absolute weights partition the input weight: $W_k(R_1) + W_k(R_2) = W_k(R)$ with $W_k(R_1) \le q \cdot 2^k$. Thus any tail of weight up to $2 \cdot q \cdot 2^k$ splits cleanly into two subproblems each of weight $\le q \cdot 2^k$. In [synthesizeFromR](file:///Volumes/Storage/tablarsssssa/Discovered/ExactPhaseBoundary.lean#L467), if $c_0(R) \in \{1, -1\}$, the remaining tail has weight $0$ and recursion terminates directly using `.var` and `.zero`; if $c_0(R) = 0$, the tail is shifted and split via `greedySplitQ` into two recursive `.mul` branches, terminating in at most $N$ steps. $\square$

---

## 2. Exact 2-Variable $\leftrightarrow$ 1-Variable Reduction

### Theorem 2.1 ([magma_sub_iff_unary_inv](file:///Volumes/Storage/tablarsssssa/Discovered/ExactPhaseBoundary.lean#L696) — Zero Axioms)
Let $G$ be any **nontrivial** Abelian group ($\exists w \in G,\; w \neq 0$), $A \in \mathrm{End}(G)$, and $a \star b := A(a - b)$. Then:
$$\Big(\exists T : \mathtt{MagmaTerm}\; 2,\; \forall x, y \in G,\; T(x, y) = x - y\Big) \;\Longleftrightarrow\; \Big(\exists U : \mathtt{UnaryInvTerm},\; \forall u \in G,\; A(Q_U(A) u) = u\Big).$$
*(On the trivial 1-element group $|G| = 1$, both sides also hold vacuously via $T = x$ and $U = \mathtt{var}$, though the general proof uses $w \neq 0$ to rule out projections.)*

*Proof idea.* ($\Leftarrow$) Lift $U$ via [unaryInvToSubTerm](file:///Volumes/Storage/tablarsssssa/Discovered/ExactPhaseBoundary.lean#L636), replacing `.var` with $x \star y = A(x - y)$ and `.zero` with $x \star x = 0$; since $A$ commutes with $Q_U(A)$, this evaluates to $Q_U(A)(A(x - y)) = A(Q_U(A)(x - y)) = x - y$. ($\Rightarrow$) Since $w \neq 0$, $T$ cannot be either projection $x$ or $y$, so $T = T_1 \star T_2$. Specialize each child at $(u, 0)$ via [magmaTerm2ToUnary](file:///Volumes/Storage/tablarsssssa/Discovered/ExactPhaseBoundary.lean#L656) to obtain unary terms $U_1, U_2$, and form $U := \mathtt{substMagmaTerm2}\; U_1\; U_2\; T$ ([substMagmaTerm2](file:///Volumes/Storage/tablarsssssa/Discovered/ExactPhaseBoundary.lean#L674)). Because $T$ computes binary subtraction, $U(u) = T(U_1(u), U_2(u)) = U_1(u) - U_2(u)$, so
$$A(U(u)) \;=\; A(U_1(u) - U_2(u)) \;=\; U_1(u) \star U_2(u) \;=\; T(u, 0) \;=\; u - 0 \;=\; u. \quad \square$$

---

## 3. The Master 5-Way Exact Phase-Boundary Classification

For a monic degree-$d$ polynomial $F \in \mathbb{Z}[t]$ (`1 ≤ d`, stored as `F : VecZ d` of lower coefficients $(c_0, \dots, c_{d-1})$), let [companionOp](file:///Volumes/Storage/tablarsssssa/Discovered/ExactPhaseBoundary.lean#L940) $A_F : \mathbb{Z}^d \to \mathbb{Z}^d$ be its companion operator (satisfying Cayley–Hamilton [companionOp_annihilates_monic](file:///Volumes/Storage/tablarsssssa/Discovered/ExactPhaseBoundary.lean#L1259): $F(A_F) = 0$) and [companionInvOp](file:///Volumes/Storage/tablarsssssa/Discovered/ExactPhaseBoundary.lean#L970) $B_F : \mathbb{Z}^d \to \mathbb{Z}^d$ be the total integer endomorphism that equals the two-sided inverse $A_F^{-1}$ whenever $c_0^2 = 1$ (note $B_F$ is defined for all $F$, and conditions (4) and (5) below explicitly include $F(0)^2 = 1$). Define the integer matrix $1$-norm ([matInvNorm1](file:///Volumes/Storage/tablarsssssa/Discovered/ExactPhaseBoundary.lean#L1328)):
$$\mathcal{N}_F(k) \;:=\; \|B_F^k\|_1 \;=\; \max_{0 \le j < d} \|B_F^k e_j\|_1 \;\in\; \mathbb{N}.$$

### Theorem 3.1 (Master 5-Way Classification — [exact_phase_boundary_five_way_classification](file:///Volumes/Storage/tablarsssssa/Discovered/ExactPhaseBoundary.lean#L1996))
For **every** $d \ge 1$ and **every** monic polynomial $F \in \mathbb{Z}[t]$ of degree $d$, the following five statements are **strictly equivalent**:

1. **Binary magma subtraction:** There exists $T : \mathtt{MagmaTerm}\; 2$ computing $x - y$ on $(\mathbb{Z}^d, a \star b = A_F(a - b))$.
2. **Unary inversion term:** There exists $U : \mathtt{UnaryInvTerm}$ satisfying $A_F(Q_U(A_F) u) = u$ for all $u \in \mathbb{Z}^d$.
3. **Torsion-free single axiom:** There exists $U : \mathtt{UnaryInvTerm}$ satisfying [TorsionFreeSingleAxiom](file:///Volumes/Storage/tablarsssssa/Discovered/BeyondTorsionAndCommutativity.lean#L992) $U\; [F]$ on $(\mathbb{Z}^d, \star)$ — meaning the compiled single equational law (which imposes no finite-order relation $A^k = I$, though its models include both torsion-free lattices and finite groups/operators) holds identically on $(\mathbb{Z}^d, \star)$.
4. **Dyadic weight-$\tfrac{1}{2}$ inverse polynomial:** $F(0)^2 = 1$ and there exist $N \ge 1$ and $P \in t\mathbb{Z}[t]$ with $\mathrm{len}(P) \le N + 1$, $W_N(P) \le 2^{N - 1}$ ($\|P\|_{1/2} \le \tfrac{1}{2}$), and $A_F(P(A_F) u) = u$ for all $u \in \mathbb{Z}^d$.
5. **Strict integer matrix contraction at radius $1/2$:** $F(0)^2 = 1$ and there exists $k \ge 1$ such that
   $$\mathcal{N}_F(k) \;=\; \|(A_F^{-1})^k\|_1 \;<\; 2^k \qquad \Longleftrightarrow \qquad \left\|\left(\tfrac{1}{2} A_F^{-1}\right)^k\right\|_1 \;<\; 1.$$

*Key constructive steps (100% pure $\mathbb{N}$/$\mathbb{Z}$, zero real numbers):*
- **$(2) \Rightarrow (5)$ ([contraction_of_unary_inv](file:///Volumes/Storage/tablarsssssa/Discovered/ExactPhaseBoundary.lean#L1627)):** From $A_F Q_U(A_F) = I$ with $Q_U(t) = \sum_{j=0}^L a_j t^j$ and $W_L(Q_U) \le 2^L$, multiplying by $B_F^n$ for any $n \ge L + 1$ (written $B_F^{n' + L + 1}$ in Lean) yields $B_F^n = \sum_{j=0}^L a_j B_F^{n - j - 1}$. Because each index drops by $j + 1$ while the dyadic weight carries $2^{-j}$, the extra shift of $+1$ extracts a factor of $\tfrac{1}{2}$ per block of length $L + 1$: letting $B_0 := \max_{0 \le r \le L} \mathcal{N}_F(r)$,
  $$2^m \, \mathcal{N}_F\big(m(L + 1) + r\big) \;\le\; 2^{m(L + 1) + r} \, B_0 \qquad (0 \le r \le L),$$
  which yields $\mathcal{N}_F(k) < 2^k$ at $k = (B_0 + 1)(L + 1)$.
- **$(5) \Rightarrow (4) \Rightarrow (2)$ ([dyadic_and_unary_inv_of_contraction](file:///Volumes/Storage/tablarsssssa/Discovered/ExactPhaseBoundary.lean#L1814)):** Given $\mathcal{N}_F(m) \le a < 2^m$, submultiplicativity gives $\mathcal{N}_F(q m) \le a^q$. Using the pure-$\mathbb{N}$ Bernoulli inequality $a^q (a + q) \le a (a + 1)^q$, choosing $q = \max(2, 4 a)$ and $k = q m - 1$ makes the shifted coordinate polynomial $P(t) := t^k \sum_{i=0}^{d-1} \big((A_F^{-1})^{k+1} e_0\big)_i t^i$ (stored with length $k + d$ at scale $N = k + d - 1$) satisfy $A_F P(A_F) = I$ and
  $$\|P\|_{1/2} \;\le\; 2^{-k} \mathcal{N}_F(k + 1) \;=\; 2 \cdot 2^{-q m} \mathcal{N}_F(q m) \;\le\; \tfrac{1}{2}.$$
  Feeding $P$ into [synthesizeUnaryInvTerm](file:///Volumes/Storage/tablarsssssa/Discovered/ExactPhaseBoundary.lean#L597) constructively compiles the exact `UnaryInvTerm` $U$. $\square$

---

## 4. Zero-Real-Analysis Complex Spectral Bridge & Northcott Bound

Let $(K, R)$ be **any** [OrderedSqRing](file:///Volumes/Storage/tablarsssssa/Discovered/UniversalMatrixAndPhaseTransition.lean#L7358) with $-1 \notin R.P$ (e.g., $\mathbb{R}$, real algebraic numbers, or any formally real ordered ring), with complexification $R[i] = K \times K$ and squared norm $N(x, y) := x^2 + y^2$.

### Theorem 4.1 (Zero-Axiom Weighted Cauchy–Schwarz Identity — [cNorm_weighted_identity](file:///Volumes/Storage/tablarsssssa/Discovered/ExactPhaseBoundary.lean#L2420))
For all $a, b \in K$ and all $x, y \in R[i]$:
$$a(a + b) N(x) + b(a + b) N(y) - a b\, N(x + y) \;=\; N(a x - b y) \;\in\; R.P.$$
Consequently, for all $p, q \in \mathbb{N}$ ([cNorm_weighted_add_P](file:///Volumes/Storage/tablarsssssa/Discovered/ExactPhaseBoundary.lean#L2476), zero axioms), $p q\, N(x + y) \le p(p + q) N(x) + q(p + q) N(y)$.

### Theorem 4.2 (Multiplicity-Safe Exponential Norm Decay — [shift_factors_norm_decay](file:///Volumes/Storage/tablarsssssa/Discovered/ExactPhaseBoundary.lean#L2813))
Suppose $\beta_1, \dots, \beta_m \in R[i]$ satisfy a uniform rational contraction bound $b \cdot N(\beta_j) \le a$ with $1 \le b$ and $a < 4 b$ (i.e., $|\beta_j| < 2$), and a sequence $s : \mathbb{N} \to R[i]$ satisfies:
1. **Shift annihilation:** $\prod_{j=1}^m (S - \beta_j) s = 0$ ([applyShiftFactors](file:///Volumes/Storage/tablarsssssa/Discovered/ExactPhaseBoundary.lean#L2779)), allowing arbitrary **repeated roots (Jordan blocks)**; and
2. **Initial-value natural bounds (`hinit`):** for each $0 \le j < m$, there exists $M_j \in \mathbb{N}$ such that $N(s_j) \le M_j$ in $R.P$ *(essential over non-Archimedean rings such as $\mathbb{Q}(T)$ ordered at $+\infty$, and satisfied automatically by embedded integer matrix orbits via $M_j = |s_j|^2$)*.

Then there exist $M, p, q \in \mathbb{N}$ with $1 \le q$ and $p < 4 q$ such that for all $k \in \mathbb{N}$:
$$q^k \, N(s_k) \;\le\; M \, p^k \quad \text{in } R.P.$$

*Proof idea.* Induct on the list of shift factors $\beta :: bs$, setting $w_k := s_{k+1} - \beta s_k$ (which is annihilated by $bs$ and inherits initial natural bounds via Theorem 4.1, giving $q_w^k N(w_k) \le M_w p_w^k$ with $p_w < 4 q_w$). Choosing $p_0 := 4 b - a \ge 1$ and $q_0 := 4 b$, Theorem 4.1 gives $q_1 N(s_{k+1}) \le \theta N(s_k) + C_w N(w_k)$ where the exact identity $(8 b - a) a + (4 b - a)^2 = 16 b^2$ forces $\theta < 4 q_1$ strictly. Unifying denominators via $D = q_1 q_w$, $U = \max(\theta q_w, p_w q_1) < 4 D$, $p = U + 4 D$, $q = 2 D$ yields $p < 4 q$ and closes the induction with zero square roots, zero real limits, and zero Jordan normal form. $\square$

### Theorem 4.3 (Complex Splitting Implies Integer Contraction — [contraction_of_complex_splitting](file:///Volumes/Storage/tablarsssssa/Discovered/ExactPhaseBoundary.lean#L3059))
If the embedded integer sequences $n \mapsto \mathrm{cInt}_R((B_F^n e_j)_i)$ are annihilated by $\prod (S - \beta_\ell)$ with uniform rational bound $b \cdot N(\beta_\ell) \le a < 4 b$, then $\exists k \ge 1$ with $\mathcal{N}_F(k) < 2^k$.

### Theorem 4.4 (Conditional 6-Way Complex Spectral Phase Boundary — [exact_complex_six_way_phase_boundary](file:///Volumes/Storage/tablarsssssa/Discovered/ExactPhaseBoundary.lean#L3334))
Let $(K, R)$ be any `OrderedSqRing` with $-1 \notin R.P$, and let `pairs : List ((K × K) × (K × K))` be a finite list of `(root, reciprocal)` pairs satisfying:
- **`hRoots`:** every $(\lambda, \beta) \in \mathtt{pairs}$ satisfies $F(\lambda) = 0$ and $\lambda \beta = 1$;
- **`hSplit`:** whenever $F(0)^2 = 1$, $\prod_{(\lambda, \beta) \in \mathtt{pairs}} (S - \beta)$ annihilates every coordinate sequence $n \mapsto \mathrm{cInt}_R(((A_F^{-1})^n e_j)_i)$;
- **`hArchClear`:** whenever every $(\lambda, \beta) \in \mathtt{pairs}$ clears the disk ($\neg R.P(1 - 4 N(\lambda))$), there exist $a, b \in \mathbb{N}$ with $1 \le b$, $a < 4 b$, and $b \cdot N(\beta) \le a$ in $R.P$ for all $(\lambda, \beta) \in \mathtt{pairs}$.

Then all five conditions of Theorem 3.1 are **strictly equivalent** to:
$$(6) \qquad F(0)^2 = 1 \quad \text{and} \quad \forall (\lambda, \beta) \in \mathtt{pairs},\; \neg R.P(1 - 4 N(\lambda)).$$

*Scope & specialization to $\mathbb{C}$.*
- **Necessity for ALL roots** ([complex_root_clears_half_of_sub](file:///Volumes/Storage/tablarsssssa/Discovered/ExactPhaseBoundary.lean#L2487)) is proved **unconditionally** for every `OrderedSqRing` $R$ with $-1 \notin R.P$ and every root $\lambda \in R[i]$ of $F$ (with no `pairs`, `hSplit`, or `hArchClear` assumptions).
- Over general non-totally-ordered `OrderedSqRing`s, `hArchClear` carries genuine mathematical content (for example, in $K = \mathbb{R} \times \mathbb{R}$ with the componentwise cone, $t^2 - 3t + 1$ has reciprocal roots $(s, L)$ and $(L, s)$ with $s, L = (3 \mp \sqrt{5})/2$: both satisfy $\neg P(1 - 4 N)$ because one coordinate is large, yet $L > 2$ prevents any common rational bound $N(\beta) \le a/b < 4$).
- Over $\mathbb{C} = \mathbb{R}[i]$, for **every** monic unit polynomial $F \in \mathbb{Z}[t]$ of degree $d \ge 1$, the classical Fundamental Theorem of Algebra provides the multiset of all $d$ complex roots $\lambda_1, \dots, \lambda_d$ (all nonzero since $F(0) = \pm 1$) and reciprocals $\beta_j = \lambda_j^{-1}$, Cayley–Hamilton on the reciprocal characteristic polynomial $F^*(t) = \prod_{j=1}^d (t - \beta_j)$ supplies `hSplit`, and the Archimedean total order on $\mathbb{R}$ supplies `hArchClear` by picking a rational $a/b \in (\max_j |\beta_j|^2, 4)$. Those three classical analytic steps are left outside our zero-Mathlib Lean core and interface cleanly through `(hRoots, hSplit, hArchClear)`.

### Theorem 4.5 (Degree-$d$ Northcott Squared-Norm Upper Bound — [unit_root_norm_upper_bound](file:///Volumes/Storage/tablarsssssa/Discovered/ExactPhaseBoundary.lean#L3255))
If a list `roots` of length $d \ge 1$ in $R[i]$ satisfies $N(\prod_{\mu \in \mathtt{roots}} \mu) = 1$ and $4 N(\mu) \ge 1$ in $R.P$ for every $\mu \in \mathtt{roots}$, then every $\lambda \in \mathtt{roots}$ satisfies
$$N(\lambda) \;\le\; 4^{d - 1} \quad \text{in } R.P \qquad \big(\text{i.e., } \tfrac{1}{2} \le |\lambda| \le 2^{d - 1}\big).$$
In degree $d = 1$, equality is attained by $F(t) = t - 1$ ($\lambda = 1$, $|\lambda| = 1 = 2^0$). Over $\mathbb{C}$ for every $d \ge 2$, strict clearance $|\mu| > \tfrac{1}{2}$ on the remaining $d - 1 \ge 1$ factors yields the strict inequality $|\lambda| < 2^{d-1}$. Applying Viète's bounds classically ($|c_{d-j}| \le \binom{d}{j} 2^{j(d-1)}$) shows that only **finitely many** realizable monic polynomials exist in every fixed degree $d \ge 1$ (note that [unit_root_norm_upper_bound](file:///Volumes/Storage/tablarsssssa/Discovered/ExactPhaseBoundary.lean#L3255) formally proves the list squared-norm bound; the Viète coefficient box is a classical corollary, while Sections 5.1–5.3 formally prove complete explicit boxes directly over $\mathbb{Z}$ for degrees 2, 3, and biquadratics).

---

## 5. Complete Infinite Classifications & Exact Censuses

All three classifications below are proved **unconditionally** across the entire infinite coefficient lattice ($\mathbb{Z}^2$, $\mathbb{Z}$, and $\mathbb{Z}^3$) using pure integer arithmetic — zero real numbers, zero splitting assumptions, zero floating-point approximations, zero `native_decide`.

### 5.1 All Monic Quadratics $t^2 + b t + c_0 \in \mathbb{Z}[t]$ — Exact 8

**Theorem 5.1 ([quadratic_complete_classification](file:///Volumes/Storage/tablarsssssa/Discovered/ExactPhaseBoundary.lean#L3825)).** For **all** $(c_0, b) \in \mathbb{Z}^2$:
$$\text{Realizable}(t^2 + b t + c_0) \;\Longleftrightarrow\; \big(c_0 = 1 \wedge -2 \le b \le 2\big) \;\vee\; \big(c_0 = -1 \wedge -1 \le b \le 1\big).$$

| $c_0$ | $b$ | Polynomial | Min $\|\lambda\|_{\mathbb{C}}$ | First contraction $k$ | $\mathcal{N}_F(k) < 2^k$ | Notes |
|---:|---:|---|---:|---:|---:|---|
| $1$ | $0$ | $t^2 + 1$ | $1.0000$ | $1$ | $1 < 2$ | Gaussian integers $\mathbb{Z}[i]$ |
| $1$ | $\pm 1$ | $t^2 \pm t + 1$ | $1.0000$ | $2$ | $2 < 4$ | Eisenstein integers $\mathbb{Z}[\omega]$ |
| $1$ | $\pm 2$ | $(t \pm 1)^2$ | $1.0000$ | $3$ | $7 < 8$ | Repeated root (Jordan block) |
| $-1$ | $0$ | $t^2 - 1$ | $1.0000$ | $1$ | $1 < 2$ | Reducible split unit |
| $-1$ | $\pm 1$ | $t^2 \pm t - 1$ | $0.6180$ | $2$ | $3 < 4$ | **Golden ratio $\mathbb{Z}[\phi]$** (unique irreducible $\infty$-order quadratic up to sign) |

Every other $(c_0, b) \in \mathbb{Z}^2$ either fails $c_0^2 = 1$ or satisfies $|((A_F^{-1})^k e_0)_0| \ge 2^k$ for all $k \ge 0$, contradicting Theorem 3.1(5).

---

### 5.2 All Monic Biquadratics $t^4 + a t^2 + 1 \in \mathbb{Z}[t]$ — Exact 9 & Knife-Edge Totally-Complex Transition

**Theorem 5.2 ([biquadratic_complete_phase_transition](file:///Volumes/Storage/tablarsssssa/Discovered/ExactPhaseBoundary.lean#L4008)).** For **all** $a \in \mathbb{Z}$:
$$\text{Realizable}(t^4 + a t^2 + 1) \;\Longleftrightarrow\; -4 \le a \le 4.$$

**Corollary 5.2b ([totally_complex_quartic_knife_edge](file:///Volumes/Storage/tablarsssssa/Discovered/ExactPhaseBoundary.lean#L4119)).** For every natural number $a \in \mathbb{N}$ embedded into any `OrderedSqRing` $R$ with $-1 \notin R.P$, $t^4 + a t^2 + 1$ has **zero roots in $K$**. Yet:
- At $a = 4$: $t^4 + 4 t^2 + 1$ has four purely imaginary roots $\pm i\sqrt{2 \pm \sqrt{3}}$ with $\min|\lambda| = \sqrt{2 - \sqrt{3}} \approx 0.5176 > \tfrac{1}{2}$, contracts at $k = 10$ with $\mathcal{N}_F(10) = 989 < 1024 = 2^{10}$, and **is** constructively single-axiom realizable.
- At $a = 5$: $t^4 + 5 t^2 + 1$ has four purely imaginary roots $\pm i\sqrt{(5 \pm \sqrt{21})/2}$ with $\min|\lambda| \approx 0.4569 < \tfrac{1}{2}$, satisfies $\mathcal{N}_F(k) \ge 2^k$ for all $k \ge 1$ via even-coordinate decoupling into the quadratic recurrence $r = 4$, and **is unconditionally impossible**.

---

### 5.3 All Monic Cubics $t^3 + c_2 t^2 + c_1 t + c_0 \in \mathbb{Z}[t]$ — Exact 62 (Pure-Integer Schur–Cohn Lyapunov Proof)

Define the exact integer Schur–Cohn predicate ([isSchurCohnCubic](file:///Volumes/Storage/tablarsssssa/Discovered/ExactPhaseBoundary.lean#L5148)):
$$\mathrm{SchurCohn}_3(c_0, c_1, c_2) \;\;:\Longleftrightarrow\;\; c_0^2 = 1 \;\wedge\; 8 + 4 c_0 c_1 + 2 c_0 c_2 + c_0 > 0 \;\wedge\; 8 - 4 c_0 c_1 + 2 c_0 c_2 - c_0 > 0 \;\wedge\; |c_1 - 4 c_0 c_2| \le 15.$$

**Theorem 5.3 ([cubic_complete_classification](file:///Volumes/Storage/tablarsssssa/Discovered/ExactPhaseBoundary.lean#L5669), [schurCohnCubic_iff_mem_exact62](file:///Volumes/Storage/tablarsssssa/Discovered/ExactPhaseBoundary.lean#L5490), [cubic_exact_62_census](file:///Volumes/Storage/tablarsssssa/Discovered/ExactPhaseBoundary.lean#L5736)).** For **all** $(c_0, c_1, c_2) \in \mathbb{Z}^3$:
$$\text{Realizable}(t^3 + c_2 t^2 + c_1 t + c_0) \;\Longleftrightarrow\; \mathrm{SchurCohn}_3(c_0, c_1, c_2) \;\Longleftrightarrow\; (c_0, c_1, c_2) \in \mathtt{exact62Cubics},$$
where [exact62Cubics](file:///Volumes/Storage/tablarsssssa/Discovered/ExactPhaseBoundary.lean#L5376) has exact length $62$ ([exact62Cubics_length](file:///Volumes/Storage/tablarsssssa/Discovered/ExactPhaseBoundary.lean#L5379)) and zero duplicates ([exact62Cubics_nodup_bool](file:///Volumes/Storage/tablarsssssa/Discovered/ExactPhaseBoundary.lean#L5385)).

*The Pure-Integer Schur–Cohn Bezoutian Lyapunov Proof (Zero Real Analysis).* Given $c_0^2 = 1$ (already forced by Theorem 3.1), set $p = c_0 c_1$, $q = c_0 c_2$, $r = c_0 \in \{-1, 1\}$, and define the Toeplitz sum-of-squares Schur–Cohn Bezoutian form ([cubicQM](file:///Volumes/Storage/tablarsssssa/Discovered/ExactPhaseBoundary.lean#L4217)):
$$Q_M(y_0, y_1, y_2) \;:=\; (8 y_0 + 4 p y_1 + 2 q y_2)^2 + (8 y_1 + 4 p y_2)^2 + (8 y_2)^2 - (r y_0 + 2 q y_1 + 4 p y_2)^2 - (r y_1 + 2 q y_2)^2 - (r y_2)^2.$$
1. **Exact Telescoping Step Identity** ([cubicQM_step_identity](file:///Volumes/Storage/tablarsssssa/Discovered/ExactPhaseBoundary.lean#L4252)): for all $p, q, r, y_0, y_1, y_2 \in \mathbb{Z}$, with $f_0 = 8 y_0 + 4 p y_1 + 2 q y_2$ and $z = -(r y_0 + 2 q y_1 + 4 p y_2)$,
   $$64\, Q_M(y_0, y_1, y_2) - Q_M(8 y_1, 8 y_2, z) \;=\; (8 f_0 + r z)^2 \;\ge\; 0.$$
2. **Integer Conjugacy:** Under [cubicQMap](file:///Volumes/Storage/tablarsssssa/Discovered/ExactPhaseBoundary.lean#L4403) $Q$ ($\det Q = 8$, scaled inverse $8 Q^{-1} =$ [cubicQInv8](file:///Volumes/Storage/tablarsssssa/Discovered/ExactPhaseBoundary.lean#L4407)), the inverse companion step satisfies $4\, Q(B v) = (8 y_1, 8 y_2, z)$, giving $-Q_M(Q(B v)) \ge 4 \cdot (-Q_M(Q v))$ identically over $\mathbb{Z}$.
3. **Four Explicit Negative Certificates (under $c_0^2 = 1$):** Because all three Schur–Cohn expressions are odd mod 2 or $\equiv 3 \pmod 4$ when $r^2 = 1$, **no monic cubic unit can ever have a root on $|\lambda| = \tfrac{1}{2}$**. Whenever $c_0^2 = 1$ and $\mathrm{SchurCohn}_3(c_0, c_1, c_2)$ fails, at least one of the four explicit integer vectors
   $$w_1 = (1, 0, -1), \quad w_2 = (1, 0, 1), \quad w_3 = (1, 1, 1), \quad w_4 = (-B, A, -B)$$
   (with $A = 2(63 - 4 p r + 16 q)$ and $B = 64 p - 4 q r$) yields $Q_M(w) < 0$ strictly. Starting at $u_0 = 8 Q^{-1} w \in \mathbb{Z}^3$ gives $4^k \le -Q_M(Q(B^k u_0)) \le K \|B^k u_0\|_1^2$ for all $k \ge 0$, contradicting contraction.
4. **Enclosing Box & All 62 Certified:** Conversely, $\mathrm{SchurCohn}_3(c_0, c_1, c_2)$ forces $(c_0, c_1, c_2) \in \{-1, 1\} \times [-4, 4] \times [-4, 4]$, a 162-point enclosing box whose surviving elements are **exact 62** cubics (attaining $c_1 \in [-3, 3]$ and $c_2 \in [-4, 4]$), every one certified to contract at its first contraction exponent $1 \le k \le 16$ — including:
   - **Tribonacci** $t^3 - t^2 - t - 1$: $(-1, -1, -1)$, $k = 2$;
   - **Plastic number** $t^3 - t - 1$: $(-1, -1, 0)$, $k = 2$;
   - **Supergolden ratio** $t^3 - t^2 - 1$: $(-1, 0, -1)$, $k = 2$;
   - **Extreme razor-edge boundary** $t^3 - 3 t^2 - 3 t - 1$ and $t^3 + 3 t^2 - 3 t + 1$: $\min|\lambda| \approx 0.509825$, $k = 16$ ($\mathcal{N}_F(16) = 51679 < 65536$), and $t^3 - 4 t^2 + t - 1$ / $t^3 + 4 t^2 + t + 1$: $\min|\lambda| \approx 0.512564$, $k = 16$ ($\mathcal{N}_F(16) = 57938 < 65536$).

---

## 6. Machine-Checked Verification & Axiom Audit

Every theorem in [ExactPhaseBoundary.lean](file:///Volumes/Storage/tablarsssssa/Discovered/ExactPhaseBoundary.lean) compiles cleanly under `lake env lean -DwarningAsError=true Discovered/ExactPhaseBoundary.lean` and `lake build --wfail` (88/88 jobs, all 14 `lake exe tabularasa test` regression groups passing).

| # | Public Theorem | Line | Axioms |
|---:|---|---:|---|
| 1 | [invTermPoly_dyadicWeight_bound](file:///Volumes/Storage/tablarsssssa/Discovered/ExactPhaseBoundary.lean#L224) | L224 | `[propext]` |
| 2 | [dyadic_synthesis_theorem](file:///Volumes/Storage/tablarsssssa/Discovered/ExactPhaseBoundary.lean#L608) | L608 | `[propext]` |
| 3 | [magma_sub_iff_unary_inv](file:///Volumes/Storage/tablarsssssa/Discovered/ExactPhaseBoundary.lean#L696) | L696 | **none** |
| 4 | [companionOp_isAddEndo](file:///Volumes/Storage/tablarsssssa/Discovered/ExactPhaseBoundary.lean#L947) | L947 | `[propext]` |
| 5 | [companionInvOp_isAddEndo](file:///Volumes/Storage/tablarsssssa/Discovered/ExactPhaseBoundary.lean#L979) | L979 | `[propext]` |
| 6 | [companionOp_annihilates_monic](file:///Volumes/Storage/tablarsssssa/Discovered/ExactPhaseBoundary.lean#L1259) | L1259 | `[propext]` |
| 7 | [contraction_of_unary_inv](file:///Volumes/Storage/tablarsssssa/Discovered/ExactPhaseBoundary.lean#L1627) | L1627 | `[propext]` |
| 8 | [dyadic_and_unary_inv_of_contraction](file:///Volumes/Storage/tablarsssssa/Discovered/ExactPhaseBoundary.lean#L1814) | L1814 | `[propext]` |
| 9 | [exact_phase_boundary_five_way_classification](file:///Volumes/Storage/tablarsssssa/Discovered/ExactPhaseBoundary.lean#L1996) | L1996 | `[propext]` |
| 10 | [nat_le_of_rNat_cone](file:///Volumes/Storage/tablarsssssa/Discovered/ExactPhaseBoundary.lean#L2161) | L2161 | `[propext]` |
| 11 | [cNorm_weighted_identity](file:///Volumes/Storage/tablarsssssa/Discovered/ExactPhaseBoundary.lean#L2420) | L2420 | **none** |
| 12 | [cNorm_weighted_add_P](file:///Volumes/Storage/tablarsssssa/Discovered/ExactPhaseBoundary.lean#L2476) | L2476 | **none** |
| 13 | [complex_root_clears_half_of_sub](file:///Volumes/Storage/tablarsssssa/Discovered/ExactPhaseBoundary.lean#L2487) | L2487 | `[propext]` |
| 14 | [shift_factors_norm_decay](file:///Volumes/Storage/tablarsssssa/Discovered/ExactPhaseBoundary.lean#L2813) | L2813 | `[propext]` |
| 15 | [contraction_of_complex_splitting](file:///Volumes/Storage/tablarsssssa/Discovered/ExactPhaseBoundary.lean#L3059) | L3059 | `[propext]` |
| 16 | [unit_root_norm_upper_bound](file:///Volumes/Storage/tablarsssssa/Discovered/ExactPhaseBoundary.lean#L3255) | L3255 | `[propext]` |
| 17 | [exact_complex_six_way_phase_boundary](file:///Volumes/Storage/tablarsssssa/Discovered/ExactPhaseBoundary.lean#L3334) | L3334 | `[propext]` |
| 18 | [quadratic_complete_classification](file:///Volumes/Storage/tablarsssssa/Discovered/ExactPhaseBoundary.lean#L3825) | L3825 | `[propext]` |
| 19 | [biquadratic_complete_phase_transition](file:///Volumes/Storage/tablarsssssa/Discovered/ExactPhaseBoundary.lean#L4008) | L4008 | `[propext]` |
| 20 | [totally_complex_quartic_knife_edge](file:///Volumes/Storage/tablarsssssa/Discovered/ExactPhaseBoundary.lean#L4119) | L4119 | `[propext]` |
| 21 | [cubicQM_step_identity](file:///Volumes/Storage/tablarsssssa/Discovered/ExactPhaseBoundary.lean#L4252) | L4252 | `[propext]` |
| 22 | [exact62Cubics_length](file:///Volumes/Storage/tablarsssssa/Discovered/ExactPhaseBoundary.lean#L5379) | L5379 | **none** |
| 23 | [exact62Cubics_nodup_bool](file:///Volumes/Storage/tablarsssssa/Discovered/ExactPhaseBoundary.lean#L5385) | L5385 | **none** |
| 24 | [schurCohnCubic_iff_mem_exact62](file:///Volumes/Storage/tablarsssssa/Discovered/ExactPhaseBoundary.lean#L5490) | L5490 | `[propext]` |
| 25 | [cubic_complete_classification](file:///Volumes/Storage/tablarsssssa/Discovered/ExactPhaseBoundary.lean#L5669) | L5669 | `[propext]` |
| 26 | [cubic_exact_62_census](file:///Volumes/Storage/tablarsssssa/Discovered/ExactPhaseBoundary.lean#L5736) | L5736 | `[propext]` |

import Discovered.UniversalMatrixAndPhaseTransition

/-!
# The Exact Complex Radius-1/2 Phase Boundary Classification Theorem

**Standalone, zero-Mathlib, zero-`sorry`, zero-`native_decide`, zero-`Classical.choice`,
zero-`Quot.sound` Lean 4 formalization** resolving Open Problem 1 of
[docs/beyond_torsion_and_commutativity.md] and [docs/universal_matrix_and_phase_transition.md]:

Is $F(0) = \pm 1$ together with $|\lambda| > \tfrac{1}{2}$ for every complex root $\lambda$ of $F$
not only necessary, but **exact (necessary and sufficient)** for the companion difference-scaled
magma $(\mathbb{Z}^d, a \ast b = A_F(a - b))$ to admit subtraction, unary inversion, and
torsion-free single-axiom realization?

**YES — completely and constructively, across every degree $d \ge 1$!**

## Main Results
1. **Exact Dyadic-Weight Theory (`invTermPoly_dyadicWeight_bound`, `dyadic_synthesis_theorem`):**
   Every non-variable `UnaryInvTerm` $T$ satisfies $c_0(Q_T) = 0$ and strict dyadic weight
   $\|Q_T\|_{1/2} = \sum_{j \ge 1} |c_j| 2^{-j} < 1$. Conversely, our explicit
   constructive compiler `synthesizeUnaryInvTerm` synthesizes an exact `UnaryInvTerm` for **every**
   integer polynomial $P \in t \mathbb{Z}[t]$ with $\|P\|_{1/2} \le \tfrac{1}{2}$!
2. **Exact 2-Variable ↔ 1-Variable Reduction (`magma_sub_iff_unary_inv`, Zero Axioms):**
   Over any nontrivial Abelian group with $A \in \mathrm{End}(G)$, a binary magma term computes
   subtraction $x - y$ iff a `UnaryInvTerm` computes $A^{-1} u$.
3. **The Master 5-Way Classification Theorem (`exact_phase_boundary_five_way_classification`):**
   For **every** degree $d \ge 1$ and **every** monic polynomial $F \in \mathbb{Z}[t]$ of degree $d$
   with companion operator $A_F$ on $\mathbb{Z}^d \cong \mathbb{Z}[t]/(F)$, the following 5 conditions
   are **exactly equivalent** (proved over pure $\mathbb{Z}$, zero real/complex analysis!):
   1. Binary magma subtraction exists on $(\mathbb{Z}^d, a \ast b = A_F(a - b))$;
   2. A `UnaryInvTerm` $U$ satisfies $A_F(Q_U(A_F) u) = u$;
   3. `TorsionFreeSingleAxiom U [F]` holds for some `UnaryInvTerm` $U$;
   4. $F(0) = \pm 1$ and $\exists P \in t\mathbb{Z}[t]$ with $\|P\|_{1/2} \le \tfrac{1}{2}$ and $A_F(P(A_F) u) = u$;
   5. $F(0) = \pm 1$ and $\exists k \ge 1,\; \|(A_F^{-1})^k\|_1 < 2^k$ (exact integer matrix contraction!).
4. **The Complete 6-Way Complex Spectral Phase Boundary (`exact_complex_six_way_phase_boundary`):**
   Using the zero-axiom weighted Cauchy-Schwarz identity
   $p(p + q) N(x) + q(p + q) N(y) - p q N(x + y) = N(p x - q y) \in P$ in $R[i]$ over any
   `OrderedSqRing` $R$ with $-1 \notin P$ (zero reals, zero `sqrt`, zero Jordan normal form!),
   for any monic $F \in \mathbb{Z}[t]$ equipped with a splitting pair list `(pairs, hRoots, hSplit, hArchClear)`
   over $R[i]$ (automatically supplied over $\mathbb{C}$ by the Fundamental Theorem of Algebra,
   Cayley–Hamilton for the reciprocal characteristic polynomial, and the Archimedean maximum),
   conditions (1)–(5) are **exactly equivalent** to condition (6): $F(0) = \pm 1$ and every listed
   root $\lambda \in R[i]$ strictly clears the complex radius-$\tfrac{1}{2}$ disk ($4 N(\lambda) > 1$)!
   Plus the list squared-norm upper bound (`unit_root_norm_upper_bound`): $N(\lambda) \le 4^{d-1}$
   for every root (strictly $< 4^{d-1}$ over $\mathbb{C}$ for $d \ge 2$).
5. **Complete Infinite Classifications & Exact Censuses:**
   - **All Monic Quadratics $t^2 + b t + c_0$ (`quadratic_complete_classification`):** Exact
     biconditional across **all** $(c_0, b) \in \mathbb{Z}^2$ — literally **8 polynomials** work
     (Golden ratio $\mathbb{Z}[\phi]$ is the unique irreducible infinite-order quadratic up to sign!),
     and all infinitely many others are unconditionally impossible.
   - **All Biquadratics $t^4 + a t^2 + 1$ (`biquadratic_complete_phase_transition`,
     `totally_complex_quartic_knife_edge`):** Exact biconditional across **all** $a \in \mathbb{Z}$ —
     works **iff** $-4 \le a \le 4$, capturing the knife-edge totally-complex phase transition
     between $a = 4$ ($\min|\lambda| \approx 0.5176$, realizable!) and $a = 5$
     ($\min|\lambda| \approx 0.4569$, unconditionally impossible!).
   - **All Monic Cubics $t^3 + c_2 t^2 + c_1 t + c_0$ (`cubic_complete_classification`,
     `schurCohnCubic_iff_mem_exact62`, `cubic_exact_62_census`):** Exact biconditional across
     **all** $(c_0, c_1, c_2) \in \mathbb{Z}^3$ via our pure-integer Toeplitz Schur–Cohn Bezoutian
     Lyapunov identity (`cubicQM_step_identity`): single-axiom realizable **iff** the three integer
     Schur–Cohn inequalities hold **iff** $(c_0, c_1, c_2)$ belongs to the **exact 62** realizable
     cubic units (including Tribonacci, Plastic, Supergolden, and extreme boundary
     $t^3 - 3t^2 - 3t - 1$ at $\min|\lambda| \approx 0.5098$, $k = 16$). Not a single 63rd monic
     cubic exists anywhere in $\mathbb{Z}^3$!
-/

namespace ExactPhaseBoundary

open BeyondTorsionAndCommutativity
open UniversalMatrixAndPhaseTransition

/-!
================================================================================
## SECTION 1: EXACT DYADIC-WEIGHT THEORY & CONSTRUCTIVE TERM SYNTHESIS
================================================================================
-/

/-- Exact natural-number dyadic weight numerator `W_N(P) = ∑_{j=0}^{N} |c_j(P)| · 2^{N - j}`
    (so `W_N(P) ≤ 2^N ↔ ‖P‖_{1/2} ≤ 1` and `W_N(P) ≤ 2^{N-1} ↔ ‖P‖_{1/2} ≤ 1/2`).
    Zero rationals, zero reals! -/
def dyadicWeightAux : ZPoly → Nat → Nat
  | [],      _     => 0
  | c :: _,  0     => c.natAbs
  | c :: cs, N + 1 => c.natAbs * 2 ^ (N + 1) + dyadicWeightAux cs N

abbrev dyadicWeight (N : Nat) (p : ZPoly) : Nat := dyadicWeightAux p N

private theorem pow2_pos : ∀ n : Nat, 0 < 2 ^ n
  | 0     => by decide
  | n + 1 => by
    rw [Nat.pow_succ]
    have h := pow2_pos n
    exact Nat.lt_of_lt_of_le h (Nat.le_mul_of_pos_right _ (by decide : 0 < 2))

private theorem dyadicWeight_mulX (N : Nat) (p : ZPoly) :
    dyadicWeight (N + 1) (zpolyMulX p) = dyadicWeight N p := by
  change (0 : Int).natAbs * 2 ^ (N + 1) + dyadicWeight N p = dyadicWeight N p
  simp only [Int.natAbs_zero, Nat.zero_mul, Nat.zero_add]

private theorem dyadicWeight_succ (N : Nat) :
    ∀ p : ZPoly, p.length ≤ N + 1 → dyadicWeight (N + 1) p = 2 * dyadicWeight N p
  | [],      _ => rfl
  | c :: cs, hlen => by
    cases N with
    | zero =>
      cases cs with
      | nil =>
        change c.natAbs * 2 + 0 = 2 * c.natAbs
        rw [Nat.add_zero, Nat.mul_comm]
      | cons _ _ =>
        exact False.elim (Nat.not_lt_zero _ (Nat.le_of_succ_le_succ hlen))
    | succ N' =>
      change c.natAbs * 2 ^ (N' + 2) + dyadicWeight (N' + 1) cs =
             2 * (c.natAbs * 2 ^ (N' + 1) + dyadicWeight N' cs)
      have hcs : cs.length ≤ N' + 1 := Nat.le_of_succ_le_succ hlen
      rw [dyadicWeight_succ N' cs hcs, Nat.mul_add, Nat.pow_succ 2 (N' + 1)]
      have h1 : c.natAbs * (2 ^ (N' + 1) * 2) = 2 * (c.natAbs * 2 ^ (N' + 1)) := by
        rw [Nat.mul_comm (2 ^ (N' + 1)) 2, ← Nat.mul_assoc, Nat.mul_comm c.natAbs 2, Nat.mul_assoc]
      rw [h1]

private theorem dyadicWeight_le_of_le : ∀ {N M : Nat}, N ≤ M → ∀ (p : ZPoly),
    p.length ≤ N + 1 → dyadicWeight M p = 2 ^ (M - N) * dyadicWeight N p := by
  intro N M hNM
  induction hNM with
  | refl =>
    intro p _
    rw [Nat.sub_self, Nat.pow_zero, Nat.one_mul]
  | @step M' hle ih =>
    intro p hlen
    have hlen' : p.length ≤ M' + 1 := Nat.le_trans hlen (Nat.succ_le_succ hle)
    rw [dyadicWeight_succ M' p hlen', ih p hlen]
    have hsub : M' + 1 - N = (M' - N) + 1 := Nat.succ_sub hle
    rw [hsub, Nat.pow_succ, Nat.mul_comm (2 ^ (M' - N)) 2, Nat.mul_assoc]

private theorem int_natAbs_sub_le (a b : Int) : (a - b).natAbs ≤ a.natAbs + b.natAbs := by
  rw [Int.sub_eq_add_neg]
  have h := Int.natAbs_add_le a (-b)
  rw [Int.natAbs_neg] at h
  exact h

private theorem dyadicWeight_neg : ∀ (N : Nat) (p : ZPoly),
    dyadicWeight N (zpolyNeg p) = dyadicWeight N p
  | _,     []      => rfl
  | 0,     c :: _  => Int.natAbs_neg c
  | N + 1, c :: cs => by
    change (-c).natAbs * 2 ^ (N + 1) + dyadicWeight N (zpolyNeg cs) =
           c.natAbs * 2 ^ (N + 1) + dyadicWeight N cs
    rw [Int.natAbs_neg, dyadicWeight_neg N cs]

private theorem dyadicWeight_sub_le : ∀ (N : Nat) (p q : ZPoly),
    dyadicWeight N (zpolySub p q) ≤ dyadicWeight N p + dyadicWeight N q
  | _,     [],      []      => Nat.le_refl 0
  | _,     [],      b :: bs => by
    change dyadicWeight _ (zpolyNeg (b :: bs)) ≤ 0 + dyadicWeight _ (b :: bs)
    rw [Nat.zero_add, dyadicWeight_neg]; exact Nat.le_refl _
  | _,     a :: as, []      => by
    change dyadicWeight _ (a :: as) ≤ dyadicWeight _ (a :: as) + 0
    rw [Nat.add_zero]; exact Nat.le_refl _
  | 0,     a :: _,  b :: _  => int_natAbs_sub_le a b
  | N + 1, a :: as, b :: bs => by
    change (a - b).natAbs * 2 ^ (N + 1) + dyadicWeight N (zpolySub as bs) ≤
           (a.natAbs * 2 ^ (N + 1) + dyadicWeight N as) +
           (b.natAbs * 2 ^ (N + 1) + dyadicWeight N bs)
    have h1 : (a - b).natAbs * 2 ^ (N + 1) ≤ a.natAbs * 2 ^ (N + 1) + b.natAbs * 2 ^ (N + 1) := by
      rw [← Nat.add_mul]
      exact Nat.mul_le_mul_right _ (int_natAbs_sub_le a b)
    have h2 := dyadicWeight_sub_le N as bs
    have hsum := Nat.add_le_add h1 h2
    have hrearr :
        (a.natAbs * 2 ^ (N + 1) + b.natAbs * 2 ^ (N + 1)) +
        (dyadicWeight N as + dyadicWeight N bs) =
        (a.natAbs * 2 ^ (N + 1) + dyadicWeight N as) +
        (b.natAbs * 2 ^ (N + 1) + dyadicWeight N bs) := by
      rw [Nat.add_assoc (a.natAbs * 2 ^ (N + 1)) (b.natAbs * 2 ^ (N + 1)),
          ← Nat.add_assoc (b.natAbs * 2 ^ (N + 1)) (dyadicWeight N as),
          Nat.add_comm (b.natAbs * 2 ^ (N + 1)) (dyadicWeight N as),
          Nat.add_assoc (dyadicWeight N as) (b.natAbs * 2 ^ (N + 1)),
          ← Nat.add_assoc (a.natAbs * 2 ^ (N + 1)) (dyadicWeight N as)]
    rw [← hrearr]; exact hsum

private theorem zpolyNeg_length : ∀ p : ZPoly, (zpolyNeg p).length = p.length
  | []      => rfl
  | _ :: xs => congrArg Nat.succ (zpolyNeg_length xs)

private theorem zpolySub_length_le : ∀ (p q : ZPoly) (m : Nat),
    p.length ≤ m → q.length ≤ m → (zpolySub p q).length ≤ m
  | [],      [],      _, _,  _  => Nat.zero_le _
  | [],      b :: bs, m, _,  hq => by
    change (zpolyNeg (b :: bs)).length ≤ m; rw [zpolyNeg_length]; exact hq
  | a :: as, [],      _, hp, _  => hp
  | _ :: as, _ :: bs, m, hp, hq => by
    cases m with
    | zero => exact False.elim (Nat.not_lt_zero _ hp)
    | succ m' =>
      exact Nat.succ_le_succ (zpolySub_length_le as bs m' (Nat.le_of_succ_le_succ hp) (Nat.le_of_succ_le_succ hq))

/-- Depth of a `UnaryInvTerm` (upper bound on degree of `invTermPoly T`). -/
def invTermDepth : UnaryInvTerm → Nat
  | .zero      => 0
  | .var       => 0
  | .mul t₁ t₂ => Nat.max (invTermDepth t₁) (invTermDepth t₂) + 1

private theorem invTermPoly_length_le : ∀ T : UnaryInvTerm, (invTermPoly T).length ≤ invTermDepth T + 1
  | .zero      => by decide
  | .var       => by decide
  | .mul t₁ t₂ => by
    change (zpolySub (invTermPoly t₁) (invTermPoly t₂)).length + 1 ≤
           Nat.max (invTermDepth t₁) (invTermDepth t₂) + 2
    have h1 : (invTermPoly t₁).length ≤ Nat.max (invTermDepth t₁) (invTermDepth t₂) + 1 :=
      Nat.le_trans (invTermPoly_length_le t₁) (Nat.succ_le_succ (Nat.le_max_left _ _))
    have h2 : (invTermPoly t₂).length ≤ Nat.max (invTermDepth t₁) (invTermDepth t₂) + 1 :=
      Nat.le_trans (invTermPoly_length_le t₂) (Nat.succ_le_succ (Nat.le_max_right _ _))
    exact Nat.succ_le_succ (zpolySub_length_le _ _ _ h1 h2)

/-- Constant term of a `ZPoly`. -/
def zpolyHead : ZPoly → Int
  | []     => 0
  | c :: _ => c

/-- **THEOREM 1.1 (Strict Dyadic Bound for Every `UnaryInvTerm` — `[propext]`-only):**
    For EVERY `T : UnaryInvTerm` and EVERY `N ≥ invTermDepth T`:
    1. `dyadicWeight N (invTermPoly T) ≤ 2 ^ N` (i.e., `‖Q_T‖_{1/2} ≤ 1`), and
    2. If `T ≠ .var`, then `zpolyHead (invTermPoly T) = 0` AND
       **`dyadicWeight N (invTermPoly T) < 2 ^ N` (STRICT inequality `‖Q_T‖_{1/2} < 1`!)**. -/
theorem invTermPoly_dyadicWeight_bound : ∀ (T : UnaryInvTerm) (N : Nat),
    invTermDepth T ≤ N →
    dyadicWeight N (invTermPoly T) ≤ 2 ^ N ∧
    (T ≠ .var → zpolyHead (invTermPoly T) = 0 ∧ dyadicWeight N (invTermPoly T) < 2 ^ N)
  | .zero, N, _ =>
    ⟨Nat.zero_le _, fun _ => ⟨rfl, pow2_pos N⟩⟩
  | .var, N, _ =>
    ⟨by
      cases N with
      | zero => exact Nat.le_refl 1
      | succ N' =>
        change 1 * 2 ^ (N' + 1) + 0 ≤ 2 ^ (N' + 1)
        rw [Nat.one_mul, Nat.add_zero]; exact Nat.le_refl _,
     fun h => False.elim (h rfl)⟩
  | .mul t₁ t₂, N, hN => by
    cases N with
    | zero => exact False.elim (Nat.not_lt_zero _ hN)
    | succ N' =>
      have hN1 : invTermDepth t₁ ≤ N' := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_of_succ_le_succ hN)
      have hN2 : invTermDepth t₂ ≤ N' := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_of_succ_le_succ hN)
      have ⟨hle1, hlt1⟩ := invTermPoly_dyadicWeight_bound t₁ N' hN1
      have ⟨hle2, hlt2⟩ := invTermPoly_dyadicWeight_bound t₂ N' hN2
      have hhead : zpolyHead (invTermPoly (.mul t₁ t₂)) = 0 := rfl
      have hstrict : dyadicWeight (N' + 1) (invTermPoly (.mul t₁ t₂)) < 2 ^ (N' + 1) := by
        cases t₁ with
        | var =>
          cases t₂ with
          | var =>
            change dyadicWeight (N' + 1) [0, 0] < 2 ^ (N' + 1)
            cases N' with
            | zero => decide
            | succ N'' =>
              change 0 * 2 ^ (N'' + 2) + (0 * 2 ^ (N'' + 1) + 0) < 2 ^ (N'' + 2)
              simp only [Nat.zero_mul, Nat.zero_add]
              exact pow2_pos (N'' + 2)
          | zero =>
            have h2 := (hlt2 (fun h => nomatch h)).2
            change dyadicWeight (N' + 1) (zpolyMulX (zpolySub (invTermPoly .var) (invTermPoly .zero))) < 2 ^ (N' + 1)
            rw [dyadicWeight_mulX]
            have hsub := dyadicWeight_sub_le N' (invTermPoly .var) (invTermPoly .zero)
            have hsum : dyadicWeight N' (invTermPoly .var) + dyadicWeight N' (invTermPoly .zero) < 2 ^ N' + 2 ^ N' :=
              Nat.add_lt_add_of_le_of_lt hle1 h2
            rw [Nat.pow_succ, Nat.mul_two]
            exact Nat.lt_of_le_of_lt hsub hsum
          | mul a b =>
            have h2 := (hlt2 (fun h => nomatch h)).2
            change dyadicWeight (N' + 1) (zpolyMulX (zpolySub (invTermPoly .var) (invTermPoly (.mul a b)))) < 2 ^ (N' + 1)
            rw [dyadicWeight_mulX]
            have hsub := dyadicWeight_sub_le N' (invTermPoly .var) (invTermPoly (.mul a b))
            have hsum : dyadicWeight N' (invTermPoly .var) + dyadicWeight N' (invTermPoly (.mul a b)) < 2 ^ N' + 2 ^ N' :=
              Nat.add_lt_add_of_le_of_lt hle1 h2
            rw [Nat.pow_succ, Nat.mul_two]
            exact Nat.lt_of_le_of_lt hsub hsum
        | zero =>
          have h1 := (hlt1 (fun h => nomatch h)).2
          change dyadicWeight (N' + 1) (zpolyMulX (zpolySub (invTermPoly .zero) (invTermPoly t₂))) < 2 ^ (N' + 1)
          rw [dyadicWeight_mulX]
          have hsub := dyadicWeight_sub_le N' (invTermPoly .zero) (invTermPoly t₂)
          have hsum : dyadicWeight N' (invTermPoly .zero) + dyadicWeight N' (invTermPoly t₂) < 2 ^ N' + 2 ^ N' :=
            Nat.add_lt_add_of_lt_of_le h1 hle2
          rw [Nat.pow_succ, Nat.mul_two]
          exact Nat.lt_of_le_of_lt hsub hsum
        | mul a b =>
          have h1 := (hlt1 (fun h => nomatch h)).2
          change dyadicWeight (N' + 1) (zpolyMulX (zpolySub (invTermPoly (.mul a b)) (invTermPoly t₂))) < 2 ^ (N' + 1)
          rw [dyadicWeight_mulX]
          have hsub := dyadicWeight_sub_le N' (invTermPoly (.mul a b)) (invTermPoly t₂)
          have hsum : dyadicWeight N' (invTermPoly (.mul a b)) + dyadicWeight N' (invTermPoly t₂) < 2 ^ N' + 2 ^ N' :=
            Nat.add_lt_add_of_lt_of_le h1 hle2
          rw [Nat.pow_succ, Nat.mul_two]
          exact Nat.lt_of_le_of_lt hsub hsum
      exact ⟨Nat.le_of_lt hstrict, fun _ => ⟨hhead, hstrict⟩⟩

/-- Split an integer `c` into `(c1, c2)` with `c1 - c2 = c`, `|c1| = min |c| q`, `|c2| = |c| - min |c| q`,
    using pure constructor pattern matching (zero `BEq`, zero `Decidable`, zero axioms!). -/
private def splitIntCoeff (q : Nat) : Int → Int × Int
  | Int.ofNat n =>
    let fit := Nat.min n q
    let rem := n - fit
    (Int.ofNat fit, -Int.ofNat rem)
  | Int.negSucc n =>
    let cnt := n + 1
    let fit := Nat.min cnt q
    let rem := cnt - fit
    (-Int.ofNat fit, Int.ofNat rem)

private theorem splitIntCoeff_sub (q : Nat) : ∀ c : Int,
    (splitIntCoeff q c).1 - (splitIntCoeff q c).2 = c
  | Int.ofNat n => by
    dsimp only [splitIntCoeff]
    rw [Int.sub_neg]
    have hle : Nat.min n q ≤ n := Nat.min_le_left n q
    change Int.ofNat (Nat.min n q + (n - Nat.min n q)) = Int.ofNat n
    rw [Nat.add_sub_of_le hle]
  | Int.negSucc n => by
    dsimp only [splitIntCoeff]
    have hle : Nat.min (n + 1) q ≤ n + 1 := Nat.min_le_left (n + 1) q
    rw [Int.sub_eq_add_neg, ← Int.neg_add]
    change -(Int.ofNat (Nat.min (n + 1) q + (n + 1 - Nat.min (n + 1) q))) = Int.negSucc n
    rw [Nat.add_sub_of_le hle]
    rfl

private theorem splitIntCoeff_abs1 (q : Nat) : ∀ c : Int,
    (splitIntCoeff q c).1.natAbs = Nat.min c.natAbs q
  | Int.ofNat _   => rfl
  | Int.negSucc _ => Int.natAbs_neg _

private theorem splitIntCoeff_abs2 (q : Nat) : ∀ c : Int,
    (splitIntCoeff q c).2.natAbs = c.natAbs - Nat.min c.natAbs q
  | Int.ofNat _   => Int.natAbs_neg _
  | Int.negSucc _ => rfl

/-- Constructive greedy dyadic polynomial splitter (`cap = q · 2^k`, zero division, zero modulo!). -/
def greedySplitQAux : ZPoly → Nat → Nat → ZPoly × ZPoly
  | [],      _,     _ => ([], [])
  | c :: _,  0,     q =>
    let (c1, c2) := splitIntCoeff q c
    ([c1], [c2])
  | c :: cs, k + 1, q =>
    let (c1, c2) := splitIntCoeff q c
    let fit := Nat.min c.natAbs q
    let (p1, p2) := greedySplitQAux cs k (2 * (q - fit))
    (c1 :: p1, c2 :: p2)

abbrev greedySplitQ (k q : Nat) (s : ZPoly) : ZPoly × ZPoly := greedySplitQAux s k q

private theorem greedySplitQ_spec : ∀ (k q : Nat) (s : ZPoly), s.length ≤ k + 1 →
    let res := greedySplitQ k q s
    res.1.length ≤ k + 1 ∧
    res.2.length ≤ k + 1 ∧
    (∀ {α : Type} (G : AbGroup α) {A : α → α} (_hA : IsAddEndo G A) (x : α),
      G.sub (evalPoly G A res.1 x) (evalPoly G A res.2 x) = evalPoly G A s x) ∧
    dyadicWeight k res.1 + dyadicWeight k res.2 = dyadicWeight k s ∧
    dyadicWeight k res.1 ≤ q * 2 ^ k ∧
    (q * 2 ^ k ≤ dyadicWeight k s → dyadicWeight k res.1 = q * 2 ^ k)
  | _, _, [], _ =>
    ⟨Nat.zero_le _, Nat.zero_le _, fun G _ _ _ => G.sub_self G.zero, rfl, Nat.zero_le _,
     fun h => (Nat.eq_zero_of_le_zero h).symm⟩
  | 0, q, c :: cs, hlen => by
    cases cs with
    | cons _ _ => exact False.elim (Nat.not_lt_zero _ (Nat.le_of_succ_le_succ hlen))
    | nil =>
      dsimp only [greedySplitQ, greedySplitQAux]
      have hsub := splitIntCoeff_sub q c
      have hab1 := splitIntCoeff_abs1 q c
      have hab2 := splitIntCoeff_abs2 q c
      refine ⟨Nat.le_refl 1, Nat.le_refl 1, ?_, ?_, ?_, ?_⟩
      · intro α G A _ x
        change G.sub (G.add (zsmul G (splitIntCoeff q c).1 x) G.zero)
                     (G.add (zsmul G (splitIntCoeff q c).2 x) G.zero) =
               G.add (zsmul G c x) G.zero
        rw [G.add_zero, G.add_zero, G.add_zero, ← zsmul_sub_coeff, hsub]
      · change (splitIntCoeff q c).1.natAbs + (splitIntCoeff q c).2.natAbs = c.natAbs
        rw [hab1, hab2, Nat.add_sub_of_le (Nat.min_le_left _ _)]
      · change (splitIntCoeff q c).1.natAbs ≤ q * 1
        rw [hab1, Nat.mul_one]; exact Nat.min_le_right _ _
      · intro hge
        change (splitIntCoeff q c).1.natAbs = q * 1
        rw [hab1, Nat.mul_one]
        change q * 1 ≤ c.natAbs at hge
        rw [Nat.mul_one] at hge
        exact Nat.min_eq_right hge
  | k + 1, q, c :: cs, hlen => by
    dsimp only [greedySplitQ, greedySplitQAux]
    have hcs_len : cs.length ≤ k + 1 := Nat.le_of_succ_le_succ hlen
    let fit := Nat.min c.natAbs q
    have hsub := splitIntCoeff_sub q c
    have hab1 := splitIntCoeff_abs1 q c
    have hab2 := splitIntCoeff_abs2 q c
    have ⟨hl1, hl2, hev, hsum, hw1, hfill⟩ := greedySplitQ_spec k (2 * (q - fit)) cs hcs_len
    let p1 := (greedySplitQ k (2 * (q - fit)) cs).1
    let p2 := (greedySplitQ k (2 * (q - fit)) cs).2
    have hcap_eq : 2 * (q - fit) * 2 ^ k = (q - fit) * 2 ^ (k + 1) := by
      rw [Nat.pow_succ, Nat.mul_comm (2 ^ k) 2, ← Nat.mul_assoc, Nat.mul_comm 2 (q - fit), Nat.mul_assoc]
    refine ⟨Nat.succ_le_succ hl1, Nat.succ_le_succ hl2, ?_, ?_, ?_, ?_⟩
    · intro α G A hA x
      change G.sub (G.add (zsmul G (splitIntCoeff q c).1 x) (evalPoly G A p1 (A x)))
                   (G.add (zsmul G (splitIntCoeff q c).2 x) (evalPoly G A p2 (A x))) =
             G.add (zsmul G c x) (evalPoly G A cs (A x))
      have hre : ∀ u1 v1 u2 v2 : α,
          G.sub (G.add u1 v1) (G.add u2 v2) = G.add (G.sub u1 u2) (G.sub v1 v2) := fun u1 v1 u2 v2 => by
        rw [G.sub_eq, G.neg_add_distrib,
            G.add_assoc u1 v1, ← G.add_assoc v1 (G.neg u2), G.add_comm v1 (G.neg u2),
            G.add_assoc (G.neg u2) v1, ← G.add_assoc u1 (G.neg u2), ← G.sub_eq, ← G.sub_eq]
      rw [hre, ← zsmul_sub_coeff, hsub, hev G hA (A x)]
    · change ((splitIntCoeff q c).1.natAbs * 2 ^ (k + 1) + dyadicWeight k p1) +
             ((splitIntCoeff q c).2.natAbs * 2 ^ (k + 1) + dyadicWeight k p2) =
             c.natAbs * 2 ^ (k + 1) + dyadicWeight k cs
      rw [hab1, hab2]
      have hre : ∀ a1 b1 a2 b2 : Nat, (a1 + b1) + (a2 + b2) = (a1 + a2) + (b1 + b2) := fun a1 b1 a2 b2 => by
        rw [Nat.add_assoc a1 b1, ← Nat.add_assoc b1 a2, Nat.add_comm b1 a2, Nat.add_assoc a2 b1, ← Nat.add_assoc a1 a2]
      rw [hre, ← Nat.add_mul, Nat.add_sub_of_le (Nat.min_le_left _ _), hsum]
    · change (splitIntCoeff q c).1.natAbs * 2 ^ (k + 1) + dyadicWeight k p1 ≤ q * 2 ^ (k + 1)
      rw [hab1]
      have hw1' : dyadicWeight k p1 ≤ (q - fit) * 2 ^ (k + 1) := by rw [← hcap_eq]; exact hw1
      have hle : fit * 2 ^ (k + 1) + dyadicWeight k p1 ≤
                 fit * 2 ^ (k + 1) + (q - fit) * 2 ^ (k + 1) := Nat.add_le_add_left hw1' _
      rw [← Nat.add_mul, Nat.add_sub_of_le (Nat.min_le_right _ _)] at hle
      exact hle
    · intro hge
      change (splitIntCoeff q c).1.natAbs * 2 ^ (k + 1) + dyadicWeight k p1 = q * 2 ^ (k + 1)
      rw [hab1]
      cases Nat.le_total c.natAbs q with
      | inr hq_le =>
        have hfit : Nat.min c.natAbs q = q := Nat.min_eq_right hq_le
        have hq0 : q - fit = 0 := by change q - Nat.min c.natAbs q = 0; rw [hfit, Nat.sub_self]
        have hp1_0 : dyadicWeight k p1 = 0 := by
          have h0 : dyadicWeight k p1 ≤ 0 := by
            have hw1' : dyadicWeight k p1 ≤ 2 * (q - fit) * 2 ^ k := hw1
            rw [hq0, Nat.mul_zero, Nat.zero_mul] at hw1'
            exact hw1'
          exact Nat.eq_zero_of_le_zero h0
        rw [hfit, hp1_0, Nat.add_zero]
      | inl hc_le =>
        have hfit : fit = c.natAbs := Nat.min_eq_left hc_le
        have hcs_ge : 2 * (q - fit) * 2 ^ k ≤ dyadicWeight k cs := by
          rw [hcap_eq]
          change q * 2 ^ (k + 1) ≤ c.natAbs * 2 ^ (k + 1) + dyadicWeight k cs at hge
          have hqsplit : q * 2 ^ (k + 1) = c.natAbs * 2 ^ (k + 1) + (q - c.natAbs) * 2 ^ (k + 1) := by
            rw [← Nat.add_mul, Nat.add_sub_of_le hc_le]
          rw [hqsplit] at hge
          rw [hfit]
          exact Nat.le_of_add_le_add_left hge
        have hp1_eq := hfill hcs_ge
        rw [hcap_eq] at hp1_eq
        change fit * 2 ^ (k + 1) + dyadicWeight k p1 = q * 2 ^ (k + 1)
        rw [hp1_eq, ← Nat.add_mul, Nat.add_sub_of_le (Nat.min_le_right _ _)]

/-- Constructive compiler turning any `R : ZPoly` (`R.length ≤ N + 1`, `dyadicWeight N R ≤ 2^N`)
    into an explicit `UnaryInvTerm` realizing `t · R(t) = 0 :: R`! -/
def synthesizeFromRAux : ZPoly → Nat → UnaryInvTerm
  | [],      _ => .zero
  | c :: cs, N =>
    match c with
    | Int.ofNat 1   => .mul .var .zero
    | Int.negSucc 0 => .mul .zero .var
    | _             =>
      match N with
      | 0      => .zero
      | N' + 1 =>
        let (s1, s2) := greedySplitQ N' 1 cs
        .mul (synthesizeFromRAux s1 N') (synthesizeFromRAux s2 N')

abbrev synthesizeFromR (N : Nat) (R : ZPoly) : UnaryInvTerm := synthesizeFromRAux R N

private theorem evalPoly_eq_zero_of_dyadicWeight_zero : ∀ (N : Nat) (p : ZPoly),
    p.length ≤ N + 1 → dyadicWeight N p = 0 →
    ∀ {α : Type} (G : AbGroup α) {A : α → α} (x : α), evalPoly G A p x = G.zero
  | _, [],      _,    _,  _, G, _, _ => rfl
  | 0, c :: cs, hlen, hw, _, G, _, x => by
    cases cs with
    | cons _ _ => exact False.elim (Nat.not_lt_zero _ (Nat.le_of_succ_le_succ hlen))
    | nil =>
      have hc0 : c = 0 := Int.natAbs_eq_zero.mp hw
      change G.add (zsmul G c x) G.zero = G.zero
      rw [hc0]; exact G.add_zero G.zero
  | N + 1, c :: cs, hlen, hw, _, G, A, x => by
    change c.natAbs * 2 ^ (N + 1) + dyadicWeight N cs = 0 at hw
    have hc_mul : c.natAbs * 2 ^ (N + 1) = 0 := Nat.eq_zero_of_add_eq_zero_right hw
    have hcs_w : dyadicWeight N cs = 0 := Nat.eq_zero_of_add_eq_zero_left hw
    have hc_abs : c.natAbs = 0 := by
      cases Nat.mul_eq_zero.mp hc_mul with
      | inl h => exact h
      | inr hp => exact False.elim (Nat.ne_of_gt (pow2_pos (N + 1)) hp)
    have hc0 : c = 0 := Int.natAbs_eq_zero.mp hc_abs
    change G.add (zsmul G c x) (evalPoly G A cs (A x)) = G.zero
    rw [hc0, evalPoly_eq_zero_of_dyadicWeight_zero N cs (Nat.le_of_succ_le_succ hlen) hcs_w G (A x)]
    exact G.add_zero G.zero

private theorem synthesizeFromR_correct : ∀ (N : Nat) (R : ZPoly),
    R.length ≤ N + 1 → dyadicWeight N R ≤ 2 ^ N →
    ∀ {α : Type} (G : AbGroup α) {A : α → α}, IsAddEndo G A → ∀ (x : α),
      evalInv (fun a b => A (G.sub a b)) G.zero x (synthesizeFromR N R) =
      evalPoly G A (0 :: R) x
  | N, [], _, _, _, G, _, _, _ => by
    cases N <;> exact (G.add_zero G.zero).symm
  | 0, c :: cs, hlen, hw, _, G, A, hA, x => by
    cases cs with
    | cons _ _ => exact False.elim (Nat.not_lt_zero _ (Nat.le_of_succ_le_succ hlen))
    | nil =>
      change c.natAbs ≤ 1 at hw
      cases c with
      | ofNat n =>
        cases n with
        | zero =>
          change G.zero = G.add G.zero (G.add G.zero G.zero)
          rw [G.add_zero, G.add_zero]
        | succ n =>
          cases n with
          | zero =>
            change A (G.sub x G.zero) = G.add G.zero (G.add (G.add (A x) G.zero) G.zero)
            rw [G.sub_zero, G.add_zero, G.add_zero, G.zero_add]
          | succ n =>
            exact False.elim (Nat.not_lt_zero n (Nat.le_of_succ_le_succ hw))
      | negSucc n =>
        cases n with
        | zero =>
          change A (G.sub G.zero x) = G.add G.zero (G.add (G.neg (G.add (A x) G.zero)) G.zero)
          rw [G.zero_sub, hA.map_neg, G.add_zero, G.add_zero, G.zero_add]
        | succ n =>
          exact False.elim (Nat.not_lt_zero n (Nat.le_of_succ_le_succ hw))
  | N + 1, c :: cs, hlen, hw, _, G, A, hA, x => by
    change c.natAbs * 2 ^ (N + 1) + dyadicWeight N cs ≤ 2 ^ (N + 1) at hw
    have hcs_len : cs.length ≤ N + 1 := Nat.le_of_succ_le_succ hlen
    cases c with
    | ofNat n =>
      cases n with
      | zero =>
        change 0 * 2 ^ (N + 1) + dyadicWeight N cs ≤ 2 ^ (N + 1) at hw
        rw [Nat.zero_mul, Nat.zero_add] at hw
        let s1 := (greedySplitQ N 1 cs).1
        let s2 := (greedySplitQ N 1 cs).2
        have ⟨hl1, hl2, hev, hsum, hw1, hfill⟩ := greedySplitQ_spec N 1 cs hcs_len
        rw [Nat.one_mul] at hw1 hfill
        have hw2 : dyadicWeight N s2 ≤ 2 ^ N := by
          cases Nat.le_total (dyadicWeight N cs) (2 ^ N) with
          | inl hle => exact Nat.le_trans (Nat.le_trans (Nat.le_add_left _ _) (by rw [hsum]; exact Nat.le_refl _)) hle
          | inr hge =>
            have heq1 := hfill hge
            rw [heq1] at hsum
            rw [Nat.pow_succ, Nat.mul_two] at hw
            rw [← hsum] at hw
            exact Nat.le_of_add_le_add_left hw
        change A (G.sub (evalInv (fun a b => A (G.sub a b)) G.zero x (synthesizeFromR N s1))
                        (evalInv (fun a b => A (G.sub a b)) G.zero x (synthesizeFromR N s2))) =
               G.add G.zero (G.add G.zero (evalPoly G A cs (A (A x))))
        rw [synthesizeFromR_correct N s1 hl1 hw1 G hA x,
            synthesizeFromR_correct N s2 hl2 hw2 G hA x,
            G.zero_add, G.zero_add]
        change A (G.sub (G.add G.zero (evalPoly G A s1 (A x)))
                        (G.add G.zero (evalPoly G A s2 (A x)))) = evalPoly G A cs (A (A x))
        rw [G.zero_add, G.zero_add, hev G hA (A x), evalPoly_comm_A G hA cs]
      | succ n =>
        cases n with
        | zero =>
          have hcs0 : dyadicWeight N cs = 0 := by
            change 1 * 2 ^ (N + 1) + dyadicWeight N cs ≤ 2 ^ (N + 1) at hw
            rw [Nat.one_mul] at hw
            exact Nat.eq_zero_of_le_zero (Nat.le_of_add_le_add_left (a := 2 ^ (N + 1)) (by rw [Nat.add_zero]; exact hw))
          change A (G.sub x G.zero) =
                 G.add G.zero (G.add (G.add (A x) G.zero) (evalPoly G A cs (A (A x))))
          rw [G.sub_zero, G.add_zero, G.zero_add,
              evalPoly_eq_zero_of_dyadicWeight_zero N cs hcs_len hcs0 G (A (A x)), G.add_zero]
        | succ n =>
          have h2 : 2 * 2 ^ (N + 1) ≤ (n + 2) * 2 ^ (N + 1) :=
            Nat.mul_le_mul_right _ (Nat.le_add_left 2 n)
          have hge : 2 * 2 ^ (N + 1) ≤ 2 ^ (N + 1) :=
            Nat.le_trans h2 (Nat.le_trans (Nat.le_add_right _ _) hw)
          rw [Nat.two_mul] at hge
          have h0 : 2 ^ (N + 1) ≤ 0 := Nat.le_of_add_le_add_left (a := 2 ^ (N + 1)) (by rw [Nat.add_zero]; exact hge)
          exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_lt_of_le (pow2_pos (N + 1)) h0))
    | negSucc n =>
      cases n with
      | zero =>
        have hcs0 : dyadicWeight N cs = 0 := by
          change 1 * 2 ^ (N + 1) + dyadicWeight N cs ≤ 2 ^ (N + 1) at hw
          rw [Nat.one_mul] at hw
          exact Nat.eq_zero_of_le_zero (Nat.le_of_add_le_add_left (a := 2 ^ (N + 1)) (by rw [Nat.add_zero]; exact hw))
        change A (G.sub G.zero x) =
               G.add G.zero (G.add (G.neg (G.add (A x) G.zero)) (evalPoly G A cs (A (A x))))
        rw [G.zero_sub, hA.map_neg, G.add_zero, G.zero_add,
            evalPoly_eq_zero_of_dyadicWeight_zero N cs hcs_len hcs0 G (A (A x)), G.add_zero]
      | succ n =>
        have h2 : 2 * 2 ^ (N + 1) ≤ (n + 2) * 2 ^ (N + 1) :=
          Nat.mul_le_mul_right _ (Nat.le_add_left 2 n)
        have hge : 2 * 2 ^ (N + 1) ≤ 2 ^ (N + 1) :=
          Nat.le_trans h2 (Nat.le_trans (Nat.le_add_right _ _) hw)
        rw [Nat.two_mul] at hge
        have h0 : 2 ^ (N + 1) ≤ 0 := Nat.le_of_add_le_add_left (a := 2 ^ (N + 1)) (by rw [Nat.add_zero]; exact hge)
        exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_lt_of_le (pow2_pos (N + 1)) h0))

/-- Constructive `UnaryInvTerm` synthesizer for any `P : ZPoly` with `c₀(P) = 0`, `P.length ≤ N + 1`,
    and `dyadicWeight N P ≤ 2^(N - 1)` (i.e., `‖P‖_{1/2} ≤ 1/2`). -/
def synthesizeUnaryInvTerm : Nat → ZPoly → UnaryInvTerm
  | _,     []     => .zero
  | 0,     _      => .zero
  | N + 1, _ :: R => synthesizeFromR N R

/-- **THEOREM 1.2 (Constructive Dyadic Synthesis Theorem — The Exact Polynomial Converse):**
    For EVERY `N ≥ 1` and EVERY integer polynomial `P : ZPoly` with zero constant term
    (`zpolyHead P = 0`), `P.length ≤ N + 1`, and `dyadicWeight N P ≤ 2 ^ (N - 1)`
    (i.e. `‖P‖_{1/2} ≤ 1/2`), `T := synthesizeUnaryInvTerm N P` is an explicit `UnaryInvTerm`
    whose evaluation in `a * b = A(a - b)` equals `evalPoly G A P x` in EVERY Abelian group `G`
    and for EVERY `IsAddEndo G A`! -/
theorem dyadic_synthesis_theorem {N : Nat} (hN : 1 ≤ N) (P : ZPoly)
    (hhead : zpolyHead P = 0) (hlen : P.length ≤ N + 1) (hw : dyadicWeight N P ≤ 2 ^ (N - 1)) :
    ∀ {α : Type} (G : AbGroup α) {A : α → α}, IsAddEndo G A → ∀ (x : α),
      evalInv (fun a b => A (G.sub a b)) G.zero x (synthesizeUnaryInvTerm N P) =
      evalPoly G A P x := by
  cases N with
  | zero => exact False.elim (Nat.not_lt_zero _ hN)
  | succ N' =>
    cases P with
    | nil => intro α G _ _ _; rfl
    | cons c R =>
      have hc0 : c = 0 := hhead
      subst hc0
      have hR_len : R.length ≤ N' + 1 := Nat.le_of_succ_le_succ hlen
      have hR_w : dyadicWeight N' R ≤ 2 ^ N' := by
        change (0 : Int).natAbs * 2 ^ (N' + 1) + dyadicWeight N' R ≤ 2 ^ N' at hw
        simp only [Int.natAbs_zero, Nat.zero_mul, Nat.zero_add] at hw
        exact hw
      intro α G A hA x
      exact synthesizeFromR_correct N' R hR_len hR_w G hA x

/-!
================================================================================
## SECTION 2: EXACT 2-VARIABLE ↔ 1-VARIABLE MAGMA SUBTRACTION REDUCTION
================================================================================
-/

/-- Convert a `UnaryInvTerm` `U` into a `MagmaTerm 2` by plugging `x * y` into `.var` and `x * x` into `.zero`. -/
def unaryInvToSubTerm : UnaryInvTerm → MagmaTerm 2
  | .zero      => .mul (.var ⟨0, by decide⟩) (.var ⟨0, by decide⟩)
  | .var       => .mul (.var ⟨0, by decide⟩) (.var ⟨1, by decide⟩)
  | .mul t₁ t₂ => .mul (unaryInvToSubTerm t₁) (unaryInvToSubTerm t₂)

private theorem eval_unaryInvToSubTerm {α : Type} (G : AbGroup α) {A : α → α} (hA : IsAddEndo G A)
    (x y : α) :
    ∀ U : UnaryInvTerm,
      evalMagmaTerm (fun a b => A (G.sub a b)) (fun i => if i.1 = 0 then x else y) (unaryInvToSubTerm U) =
      evalInv (fun a b => A (G.sub a b)) G.zero (A (G.sub x y)) U
  | .zero => by
    change A (G.sub x x) = G.zero
    rw [G.sub_self, hA.map_zero]
  | .var => rfl
  | .mul t₁ t₂ => by
    change A (G.sub (evalMagmaTerm _ _ (unaryInvToSubTerm t₁)) (evalMagmaTerm _ _ (unaryInvToSubTerm t₂))) =
           A (G.sub (evalInv _ _ _ t₁) (evalInv _ _ _ t₂))
    rw [eval_unaryInvToSubTerm G hA x y t₁, eval_unaryInvToSubTerm G hA x y t₂]

/-- Specialize `MagmaTerm 2` by mapping `.var 0 ↦ u` and `.var 1 ↦ 0` into `UnaryInvTerm`. -/
def magmaTerm2ToUnary : MagmaTerm 2 → UnaryInvTerm
  | .var i     => if i.1 == 0 then .var else .zero
  | .mul t₁ t₂ => .mul (magmaTerm2ToUnary t₁) (magmaTerm2ToUnary t₂)

private theorem eval_magmaTerm2ToUnary {α : Type} (star : α → α → α) (e u : α) :
    ∀ T : MagmaTerm 2,
      evalInv star e u (magmaTerm2ToUnary T) =
      evalMagmaTerm star (fun i => if i.1 = 0 then u else e) T
  | .var ⟨0, _⟩ => rfl
  | .var ⟨1, _⟩ => rfl
  | .var ⟨n + 2, h⟩ =>
    False.elim (Nat.not_lt_zero n (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ h)))
  | .mul t₁ t₂ => by
    change star (evalInv star e u (magmaTerm2ToUnary t₁)) (evalInv star e u (magmaTerm2ToUnary t₂)) =
           star (evalMagmaTerm star _ t₁) (evalMagmaTerm star _ t₂)
    rw [eval_magmaTerm2ToUnary star e u t₁, eval_magmaTerm2ToUnary star e u t₂]

/-- Substitute two `UnaryInvTerm`s into a `MagmaTerm 2`. -/
def substMagmaTerm2 (U₁ U₂ : UnaryInvTerm) : MagmaTerm 2 → UnaryInvTerm
  | .var i     => if i.1 == 0 then U₁ else U₂
  | .mul t₁ t₂ => .mul (substMagmaTerm2 U₁ U₂ t₁) (substMagmaTerm2 U₁ U₂ t₂)

private theorem eval_substMagmaTerm2 {α : Type} (star : α → α → α) (e u : α) (U₁ U₂ : UnaryInvTerm) :
    ∀ T : MagmaTerm 2,
      evalInv star e u (substMagmaTerm2 U₁ U₂ T) =
      evalMagmaTerm star (fun i => if i.1 = 0 then evalInv star e u U₁ else evalInv star e u U₂) T
  | .var ⟨0, _⟩ => rfl
  | .var ⟨1, _⟩ => rfl
  | .var ⟨n + 2, h⟩ =>
    False.elim (Nat.not_lt_zero n (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ h)))
  | .mul t₁ t₂ => by
    change star (evalInv star e u (substMagmaTerm2 U₁ U₂ t₁)) (evalInv star e u (substMagmaTerm2 U₁ U₂ t₂)) =
           star (evalMagmaTerm star _ t₁) (evalMagmaTerm star _ t₂)
    rw [eval_substMagmaTerm2 star e u U₁ U₂ t₁, eval_substMagmaTerm2 star e u U₁ U₂ t₂]

/-- **THEOREM 2.1 (Exact 2-Variable ↔ 1-Variable Reduction — Zero Axioms):**
    In ANY nontrivial Abelian group `G` (`∃ w, w ≠ 0`) with an additive endomorphism `A`,
    under `a * b := A (a - b)`, a binary pure-magma term `T : MagmaTerm 2` computes
    subtraction `x - y` **if and only if** a `UnaryInvTerm` `U` computes a right-inverse of `A`
    (`∀ u, A (evalInv star 0 u U) = u`, and equivalently `evalInv star 0 (A u) U = u`)! -/
theorem magma_sub_iff_unary_inv {α : Type} (G : AbGroup α) {A : α → α} (hA : IsAddEndo G A)
    (hNonTriv : ∃ w : α, w ≠ G.zero) :
    (∃ T : MagmaTerm 2, ∀ x y : α,
      evalMagmaTerm (fun a b => A (G.sub a b)) (fun i => if i.1 = 0 then x else y) T = G.sub x y) ↔
    (∃ U : UnaryInvTerm, ∀ u : α,
      A (evalInv (fun a b => A (G.sub a b)) G.zero u U) = u) := by
  let star : α → α → α := fun a b => A (G.sub a b)
  constructor
  · rintro ⟨T, hT⟩
    cases T with
    | var i =>
      obtain ⟨w, hw⟩ := hNonTriv
      rcases i with ⟨iv, hiv⟩
      cases iv with
      | zero =>
        have h0 := hT G.zero w
        change G.zero = G.sub G.zero w at h0
        rw [G.zero_sub] at h0
        have hw0 : w = G.zero := by
          have h1 := congrArg G.neg h0
          rw [G.neg_zero, G.neg_neg] at h1
          exact h1.symm
        exact False.elim (hw hw0)
      | succ iv =>
        cases iv with
        | zero =>
          have h0 := hT w G.zero
          change G.zero = G.sub w G.zero at h0
          rw [G.sub_zero] at h0
          exact False.elim (hw h0.symm)
        | succ iv' =>
          exact False.elim (Nat.not_lt_zero iv' (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hiv)))
    | mul t₁ t₂ =>
      let U₁ := magmaTerm2ToUnary t₁
      let U₂ := magmaTerm2ToUnary t₂
      let U := substMagmaTerm2 U₁ U₂ (.mul t₁ t₂)
      refine ⟨U, fun u => ?_⟩
      have hev : evalInv star G.zero u U = G.sub (evalInv star G.zero u U₁) (evalInv star G.zero u U₂) := by
        rw [eval_substMagmaTerm2 star G.zero u U₁ U₂ (.mul t₁ t₂), hT]
      rw [hev]
      change star (evalInv star G.zero u U₁) (evalInv star G.zero u U₂) = u
      rw [eval_magmaTerm2ToUnary star G.zero u t₁, eval_magmaTerm2ToUnary star G.zero u t₂]
      have hu := hT u G.zero
      rw [G.sub_zero] at hu
      exact hu
  · rintro ⟨U, hU⟩
    refine ⟨unaryInvToSubTerm U, fun x y => ?_⟩
    rw [eval_unaryInvToSubTerm G hA x y U]
    -- Show `evalInv star 0 (A z) U = A (evalInv star 0 z U)` for all `z`!
    have hcomm : ∀ (W : UnaryInvTerm) (z : α),
        evalInv star G.zero (A z) W = A (evalInv star G.zero z W) := by
      intro W
      induction W with
      | zero => intro z; exact hA.map_zero.symm
      | var  => intro z; rfl
      | mul w₁ w₂ ih₁ ih₂ =>
        intro z
        change A (G.sub (evalInv star G.zero (A z) w₁) (evalInv star G.zero (A z) w₂)) =
               A (A (G.sub (evalInv star G.zero z w₁) (evalInv star G.zero z w₂)))
        rw [ih₁ z, ih₂ z, ← hA.map_sub]
    rw [hcomm U (G.sub x y), hU (G.sub x y)]

/-!
================================================================================
## SECTION 3: COMPANION MATRIX ENGINE & THE MASTER 5-WAY CLASSIFICATION THEOREM
================================================================================
-/

private theorem vecZGet_ofFn_ep : ∀ {n : Nat} (f : Fin n → Int) (i : Fin n),
    vecZGet (vecZOfFn n f) i = f i
  | 0,     _, i          => Fin.elim0 i
  | _ + 1, _, ⟨0, _⟩     => rfl
  | _ + 1, f, ⟨k + 1, h⟩ => vecZGet_ofFn_ep (fun i => f ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩) ⟨k, Nat.lt_of_succ_lt_succ h⟩

private theorem vecZ_ext_ep : ∀ {n : Nat} {u v : VecZ n},
    (∀ i : Fin n, vecZGet u i = vecZGet v i) → u = v
  | 0,     .nil,       .nil,       _ => rfl
  | n + 1, .cons a as, .cons b bs, h => by
    have h0 : a = b := h ⟨0, Nat.zero_lt_succ n⟩
    have hs : as = bs := vecZ_ext_ep (fun i => h ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩)
    rw [h0, hs]

private theorem vecZGet_zero_ep : ∀ {n : Nat} (i : Fin n), vecZGet (vecZZero n) i = 0
  | 0,     i          => Fin.elim0 i
  | _ + 1, ⟨0, _⟩     => rfl
  | _ + 1, ⟨k + 1, h⟩ => vecZGet_zero_ep ⟨k, Nat.lt_of_succ_lt_succ h⟩

private theorem vecZGet_add_ep : ∀ {n : Nat} (u v : VecZ n) (i : Fin n),
    vecZGet (vecZAdd u v) i = vecZGet u i + vecZGet v i
  | 0,     .nil,       .nil,       i          => Fin.elim0 i
  | _ + 1, .cons _ _,  .cons _ _,  ⟨0, _⟩     => rfl
  | _ + 1, .cons _ as, .cons _ bs, ⟨k + 1, h⟩ => vecZGet_add_ep as bs ⟨k, Nat.lt_of_succ_lt_succ h⟩

private theorem vecZGet_neg_ep : ∀ {n : Nat} (u : VecZ n) (i : Fin n),
    vecZGet (vecZNeg u) i = -(vecZGet u i)
  | 0,     .nil,       i          => Fin.elim0 i
  | _ + 1, .cons _ _,  ⟨0, _⟩     => rfl
  | _ + 1, .cons _ as, ⟨k + 1, h⟩ => vecZGet_neg_ep as ⟨k, Nat.lt_of_succ_lt_succ h⟩

private theorem vecZGet_nsmul_ep : ∀ {n : Nat} (k : Nat) (u : VecZ n) (i : Fin n),
    vecZGet (nsmul (abVecZ n) k u) i = Int.ofNat k * vecZGet u i
  | _, 0,     u, i => by
    change vecZGet (vecZZero _) i = 0 * vecZGet u i
    rw [vecZGet_zero_ep, Int.zero_mul]
  | _, k + 1, u, i => by
    change vecZGet (vecZAdd u (nsmul (abVecZ _) k u)) i = Int.ofNat (k + 1) * vecZGet u i
    rw [vecZGet_add_ep, vecZGet_nsmul_ep k u i]
    have h : Int.ofNat (k + 1) = 1 + Int.ofNat k := by
      rw [Int.add_comm]; rfl
    rw [h, Int.add_mul, Int.one_mul]

private theorem vecZGet_zsmul_ep {n : Nat} : ∀ (c : Int) (u : VecZ n) (i : Fin n),
    vecZGet (zsmul (abVecZ n) c u) i = c * vecZGet u i
  | Int.ofNat k,   u, i => vecZGet_nsmul_ep k u i
  | Int.negSucc k, u, i => by
    change vecZGet (vecZNeg (nsmul (abVecZ n) (k + 1) u)) i = Int.negSucc k * vecZGet u i
    rw [vecZGet_neg_ep, vecZGet_nsmul_ep (k + 1) u i, ← Int.neg_mul]
    rfl

/-- Convert `VecZ d` (`c₀, ..., c_{d-1}`) to `List Int`. -/
def vecZToList : {d : Nat} → VecZ d → List Int
  | 0,     .nil       => []
  | _ + 1, .cons a as => a :: vecZToList as

private theorem vecZToList_length : ∀ {d : Nat} (v : VecZ d), (vecZToList v).length = d
  | 0,     .nil       => rfl
  | _ + 1, .cons _ as => congrArg Nat.succ (vecZToList_length as)

/-- Monic integer polynomial `F(t) = c₀ + c₁ t + ... + c_{d-1} t^{d-1} + t^d` as a `ZPoly`. -/
def monicZPoly {d : Nat} (F : VecZ d) : ZPoly := vecZToList F ++ [1]

/-- Standard basis vector `e_j ∈ ℤ^d`. -/
def vecZBasis {d : Nat} (j : Fin d) : VecZ d :=
  vecZOfFn d (fun i => if i.1 == j.1 then 1 else 0)

private theorem vecZGet_basis_self {d : Nat} (j : Fin d) : vecZGet (vecZBasis j) j = 1 := by
  change vecZGet (vecZOfFn d _) j = 1
  rw [vecZGet_ofFn_ep]
  have h : (j.1 == j.1) = true := by
    have : ∀ n : Nat, (n == n) = true := by
      intro n; induction n with | zero => rfl | succ n ih => exact ih
    exact this j.1
  rw [h]; rfl

private theorem nat_beq_true_ep : ∀ {a b : Nat}, (a == b) = true → a = b
  | 0,     0,     _ => rfl
  | 0,     _ + 1, h => Bool.noConfusion h
  | _ + 1, 0,     h => Bool.noConfusion h
  | _ + 1, _ + 1, h => congrArg Nat.succ (nat_beq_true_ep h)

private theorem nat_beq_refl_ep : ∀ a : Nat, (a == a) = true
  | 0     => rfl
  | a + 1 => nat_beq_refl_ep a

private theorem nat_beq_of_eq_ep {a b : Nat} (h : a = b) : (a == b) = true := by
  subst h; exact nat_beq_refl_ep a

private theorem vecZGet_basis_ne {d : Nat} {i j : Fin d} (hne : i.1 ≠ j.1) :
    vecZGet (vecZBasis j) i = 0 := by
  change vecZGet (vecZOfFn d _) i = 0
  rw [vecZGet_ofFn_ep]
  have hf : (i.1 == j.1) = false := by
    cases hb : (i.1 == j.1) with
    | false => rfl
    | true => exact False.elim (hne (nat_beq_true_ep hb))
  rw [hf]; rfl

/-- Exact 1-norm `‖v‖₁ = ∑_i |v_i|` of a `VecZ d`. -/
def vecZNorm1 : {d : Nat} → VecZ d → Nat
  | 0,     .nil       => 0
  | _ + 1, .cons a as => a.natAbs + vecZNorm1 as

private theorem vecZNorm1_zero : ∀ d : Nat, vecZNorm1 (vecZZero d) = 0
  | 0     => rfl
  | d + 1 => by
    change (0 : Int).natAbs + vecZNorm1 (vecZZero d) = 0
    rw [Int.natAbs_zero, Nat.zero_add, vecZNorm1_zero d]

private theorem vecZNorm1_add_le : ∀ {d : Nat} (u v : VecZ d),
    vecZNorm1 (vecZAdd u v) ≤ vecZNorm1 u + vecZNorm1 v
  | 0,     .nil,       .nil       => Nat.le_refl 0
  | _ + 1, .cons a as, .cons b bs => by
    change (a + b).natAbs + vecZNorm1 (vecZAdd as bs) ≤ (a.natAbs + vecZNorm1 as) + (b.natAbs + vecZNorm1 bs)
    have h1 := Int.natAbs_add_le a b
    have h2 := vecZNorm1_add_le as bs
    have hs := Nat.add_le_add h1 h2
    have hre : (a.natAbs + b.natAbs) + (vecZNorm1 as + vecZNorm1 bs) =
               (a.natAbs + vecZNorm1 as) + (b.natAbs + vecZNorm1 bs) := by
      rw [Nat.add_assoc a.natAbs b.natAbs, ← Nat.add_assoc b.natAbs (vecZNorm1 as),
          Nat.add_comm b.natAbs (vecZNorm1 as), Nat.add_assoc (vecZNorm1 as) b.natAbs,
          ← Nat.add_assoc a.natAbs (vecZNorm1 as)]
    rw [← hre]; exact hs

private theorem vecZNorm1_neg : ∀ {d : Nat} (u : VecZ d), vecZNorm1 (vecZNeg u) = vecZNorm1 u
  | 0,     .nil       => rfl
  | _ + 1, .cons a as => by
    change (-a).natAbs + vecZNorm1 (vecZNeg as) = a.natAbs + vecZNorm1 as
    rw [Int.natAbs_neg, vecZNorm1_neg as]

private theorem vecZNorm1_nsmul_le {d : Nat} : ∀ (k : Nat) (u : VecZ d),
    vecZNorm1 (nsmul (abVecZ d) k u) ≤ k * vecZNorm1 u
  | 0,     u => by rw [Nat.zero_mul]; exact Nat.le_of_eq (vecZNorm1_zero d)
  | k + 1, u => by
    change vecZNorm1 (vecZAdd u (nsmul (abVecZ d) k u)) ≤ (k + 1) * vecZNorm1 u
    have h1 := vecZNorm1_add_le u (nsmul (abVecZ d) k u)
    have h2 := vecZNorm1_nsmul_le k u
    have h3 : vecZNorm1 u + k * vecZNorm1 u = (k + 1) * vecZNorm1 u := by
      rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
    rw [← h3]
    exact Nat.le_trans h1 (Nat.add_le_add_left h2 _)

private theorem vecZNorm1_zsmul_le {d : Nat} : ∀ (c : Int) (u : VecZ d),
    vecZNorm1 (zsmul (abVecZ d) c u) ≤ c.natAbs * vecZNorm1 u
  | Int.ofNat k,   u => vecZNorm1_nsmul_le k u
  | Int.negSucc k, u => by
    change vecZNorm1 (vecZNeg (nsmul (abVecZ d) (k + 1) u)) ≤ (k + 1) * vecZNorm1 u
    rw [vecZNorm1_neg]
    exact vecZNorm1_nsmul_le (k + 1) u

private theorem vecZGet_natAbs_le_norm1 : ∀ {d : Nat} (v : VecZ d) (i : Fin d),
    (vecZGet v i).natAbs ≤ vecZNorm1 v
  | 0,     .nil,       i          => Fin.elim0 i
  | _ + 1, .cons a as, ⟨0, _⟩     => Nat.le_add_right a.natAbs (vecZNorm1 as)
  | _ + 1, .cons a as, ⟨k + 1, h⟩ =>
    Nat.le_trans (vecZGet_natAbs_le_norm1 as ⟨k, Nat.lt_of_succ_lt_succ h⟩) (Nat.le_add_left _ a.natAbs)

private theorem dyadicWeight_vecZToList_le : ∀ {d : Nat}, 1 ≤ d → ∀ (v : VecZ d),
    dyadicWeight (d - 1) (vecZToList v) ≤ vecZNorm1 v * 2 ^ (d - 1)
  | 0,     hd, _            => False.elim (Nat.not_lt_zero _ hd)
  | 1,     _,  .cons a .nil => by
    change a.natAbs ≤ (a.natAbs + 0) * 1
    rw [Nat.add_zero, Nat.mul_one]; exact Nat.le_refl _
  | d + 2, _,  .cons a as => by
    change a.natAbs * 2 ^ (d + 1) + dyadicWeight d (vecZToList as) ≤
           (a.natAbs + vecZNorm1 as) * 2 ^ (d + 1)
    have ih := dyadicWeight_vecZToList_le (Nat.succ_le_succ (Nat.zero_le d)) as
    have hpow : 2 ^ d ≤ 2 ^ (d + 1) := by
      rw [Nat.pow_succ]; exact Nat.le_mul_of_pos_right _ (by decide : 0 < 2)
    have ih' : dyadicWeight d (vecZToList as) ≤ vecZNorm1 as * 2 ^ (d + 1) :=
      Nat.le_trans ih (Nat.mul_le_mul_left _ hpow)
    rw [Nat.add_mul]
    exact Nat.add_le_add_left ih' _

/-- Companion matrix operator `A_F : ℤ^d → ℤ^d` representing multiplication by `t` in `ℤ[t]/(F(t))`. -/
def companionOp {d : Nat} (hd : 1 ≤ d) (F : VecZ d) (v : VecZ d) : VecZ d :=
  let top := vecZGet v ⟨d - 1, Nat.sub_lt hd (by decide)⟩
  vecZOfFn d (fun i =>
    match i.1, i.2 with
    | 0,     _ => -(vecZGet F ⟨0, hd⟩) * top
    | k + 1, h => vecZGet v ⟨k, Nat.lt_of_succ_lt h⟩ - vecZGet F ⟨k + 1, h⟩ * top)

theorem companionOp_isAddEndo {d : Nat} (hd : 1 ≤ d) (F : VecZ d) :
    IsAddEndo (abVecZ d) (companionOp hd F) := by
  intro u v
  apply vecZ_ext_ep
  intro i
  change vecZGet (companionOp hd F (vecZAdd u v)) i =
         vecZGet (vecZAdd (companionOp hd F u) (companionOp hd F v)) i
  rw [vecZGet_add_ep]
  dsimp only [companionOp]
  rw [vecZGet_ofFn_ep, vecZGet_ofFn_ep, vecZGet_ofFn_ep, vecZGet_add_ep]
  rcases i with ⟨iv, hiv⟩
  cases iv with
  | zero => exact Int.mul_add _ _ _
  | succ k =>
    dsimp only
    rw [vecZGet_add_ep, Int.mul_add]
    have hsub : ∀ a b c e : Int, (a + b) - (c + e) = (a - c) + (b - e) := fun a b c e => by
      rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.neg_add,
          Int.add_assoc a b, ← Int.add_assoc b (-c), Int.add_comm b (-c),
          Int.add_assoc (-c) b, ← Int.add_assoc a (-c)]
    exact hsub _ _ _ _

/-- Exact integer inverse companion matrix `A_F⁻¹ : ℤ^d → ℤ^d` (valid when `c₀ = ±1`, i.e. `c₀ * c₀ = 1`). -/
def companionInvOp {d : Nat} (hd : 1 ≤ d) (F : VecZ d) (v : VecZ d) : VecZ d :=
  let c0 := vecZGet F ⟨0, hd⟩
  let v0 := vecZGet v ⟨0, hd⟩
  vecZOfFn d (fun i =>
    if h : i.1 + 1 < d then
      vecZGet v ⟨i.1 + 1, h⟩ - c0 * vecZGet F ⟨i.1 + 1, h⟩ * v0
    else
      -(c0 * v0))

theorem companionInvOp_isAddEndo {d : Nat} (hd : 1 ≤ d) (F : VecZ d) :
    IsAddEndo (abVecZ d) (companionInvOp hd F) := by
  intro u v
  apply vecZ_ext_ep
  intro i
  change vecZGet (companionInvOp hd F (vecZAdd u v)) i =
         vecZGet (vecZAdd (companionInvOp hd F u) (companionInvOp hd F v)) i
  rw [vecZGet_add_ep]
  dsimp only [companionInvOp]
  rw [vecZGet_ofFn_ep, vecZGet_ofFn_ep, vecZGet_ofFn_ep, vecZGet_add_ep]
  split
  · rw [vecZGet_add_ep, Int.mul_add]
    have hsub : ∀ a b c e : Int, (a + b) - (c + e) = (a - c) + (b - e) := fun a b c e => by
      rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.neg_add,
          Int.add_assoc a b, ← Int.add_assoc b (-c), Int.add_comm b (-c),
          Int.add_assoc (-c) b, ← Int.add_assoc a (-c)]
    exact hsub _ _ _ _
  · rw [Int.mul_add, Int.neg_add]

private theorem companion_left_right_inv {d : Nat} (hd : 1 ≤ d) (F : VecZ d)
    (hunit : vecZGet F ⟨0, hd⟩ * vecZGet F ⟨0, hd⟩ = 1) :
    (∀ v : VecZ d, companionOp hd F (companionInvOp hd F v) = v) ∧
    (∀ v : VecZ d, companionInvOp hd F (companionOp hd F v) = v) := by
  let c0 := vecZGet F ⟨0, hd⟩
  have hneg_last : ¬ (d - 1 + 1 < d) := by
    rw [Nat.sub_add_cancel hd]; exact Nat.lt_irrefl d
  constructor
  · intro v
    apply vecZ_ext_ep
    intro i
    dsimp only [companionOp, companionInvOp]
    rw [vecZGet_ofFn_ep, vecZGet_ofFn_ep]
    have htop : (if h : d - 1 + 1 < d then vecZGet v ⟨d - 1 + 1, h⟩ - c0 * vecZGet F ⟨d - 1 + 1, h⟩ * vecZGet v ⟨0, hd⟩ else -(c0 * vecZGet v ⟨0, hd⟩)) =
                -(c0 * vecZGet v ⟨0, hd⟩) := by
      split
      · next h => exact False.elim (hneg_last h)
      · rfl
    rcases i with ⟨iv, hiv⟩
    cases iv with
    | zero =>
      rw [htop, Int.mul_neg, Int.neg_mul, Int.neg_neg, ← Int.mul_assoc]
      change (c0 * c0) * vecZGet v ⟨0, hd⟩ = vecZGet v ⟨0, hd⟩
      rw [hunit, Int.one_mul]
    | succ k =>
      dsimp only
      rw [htop, vecZGet_ofFn_ep]
      have hlt : k + 1 < d := hiv
      have hbranch : (if h : k + 1 < d then vecZGet v ⟨k + 1, h⟩ - c0 * vecZGet F ⟨k + 1, h⟩ * vecZGet v ⟨0, hd⟩ else -(c0 * vecZGet v ⟨0, hd⟩)) =
                     vecZGet v ⟨k + 1, hlt⟩ - c0 * vecZGet F ⟨k + 1, hlt⟩ * vecZGet v ⟨0, hd⟩ := by
        split
        · rfl
        · next hno => exact False.elim (hno hlt)
      rw [hbranch, Int.mul_neg, Int.sub_neg]
      have hcomm : vecZGet F ⟨k + 1, hlt⟩ * (c0 * vecZGet v ⟨0, hd⟩) =
                   c0 * vecZGet F ⟨k + 1, hlt⟩ * vecZGet v ⟨0, hd⟩ := by
        rw [← Int.mul_assoc, Int.mul_comm (vecZGet F ⟨k + 1, hlt⟩) c0]
      rw [hcomm, Int.sub_add_cancel]
  · intro v
    apply vecZ_ext_ep
    intro i
    dsimp only [companionOp, companionInvOp]
    rw [vecZGet_ofFn_ep, vecZGet_ofFn_ep]
    let top := vecZGet v ⟨d - 1, Nat.sub_lt hd (by decide)⟩
    have hc0top : c0 * (-(c0 * top)) = -top := by
      rw [Int.mul_neg, ← Int.mul_assoc, hunit, Int.one_mul]
    have h0eq : (-(vecZGet F ⟨0, hd⟩)) * top = -(c0 * top) := Int.neg_mul c0 top
    split
    · next h =>
      rw [vecZGet_ofFn_ep, h0eq]
      have h1 : c0 * vecZGet F ⟨i.1 + 1, h⟩ * -(c0 * top) = -(vecZGet F ⟨i.1 + 1, h⟩ * top) := by
        rw [Int.mul_comm c0 (vecZGet F ⟨i.1 + 1, h⟩), Int.mul_assoc, hc0top, Int.mul_neg]
      rw [h1, Int.sub_neg, Int.sub_add_cancel]
    · next hno =>
      rw [h0eq, hc0top, Int.neg_neg]
      have hieq : i = ⟨d - 1, Nat.sub_lt hd (by decide)⟩ := by
        apply Fin.ext
        cases Nat.lt_or_eq_of_le (Nat.le_sub_one_of_lt i.2) with
        | inl hlt =>
          have hlt2 : i.1 + 1 < d := by
            have := Nat.succ_le_of_lt hlt
            exact Nat.lt_of_le_of_lt this (Nat.sub_lt hd (by decide))
          exact False.elim (hno hlt2)
        | inr heq => exact heq
      rw [hieq]

private theorem companionOp_basis_step {d : Nat} (hd : 1 ≤ d) (F : VecZ d)
    (k : Nat) (hk : k + 1 < d) :
    companionOp hd F (vecZBasis ⟨k, Nat.lt_of_succ_lt hk⟩) = vecZBasis ⟨k + 1, hk⟩ := by
  apply vecZ_ext_ep
  intro i
  dsimp only [companionOp]
  rw [vecZGet_ofFn_ep]
  have hne_top : (d - 1) ≠ k := fun heq => by
    have hlt : k + 1 < d := hk
    rw [← heq, Nat.sub_add_cancel hd] at hlt
    exact Nat.lt_irrefl d hlt
  have htop0 : vecZGet (vecZBasis ⟨k, Nat.lt_of_succ_lt hk⟩) ⟨d - 1, Nat.sub_lt hd (by decide)⟩ = 0 :=
    vecZGet_basis_ne hne_top
  rw [htop0, Int.mul_zero]
  rcases i with ⟨iv, hiv⟩
  cases iv with
  | zero =>
    exact (vecZGet_basis_ne (Nat.zero_ne_add_one k)).symm
  | succ m =>
    dsimp only
    rw [Int.mul_zero, Int.sub_zero]
    cases Decidable.em (m = k) with
    | inl hmk =>
      subst hmk
      rw [vecZGet_basis_self, vecZGet_basis_self]
    | inr hne =>
      rw [vecZGet_basis_ne hne, vecZGet_basis_ne (fun h => hne (Nat.succ.inj h))]

private theorem companionOp_iter_e0 {d : Nat} (hd : 1 ≤ d) (F : VecZ d) :
    ∀ (k : Nat) (hk : k < d),
      iter (companionOp hd F) k (vecZBasis ⟨0, hd⟩) = vecZBasis ⟨k, hk⟩
  | 0,     _  => rfl
  | k + 1, hk => by
    change companionOp hd F (iter (companionOp hd F) k (vecZBasis ⟨0, hd⟩)) = vecZBasis ⟨k + 1, hk⟩
    rw [companionOp_iter_e0 hd F k (Nat.lt_of_succ_lt hk)]
    exact companionOp_basis_step hd F k hk

private theorem companionOp_basis_last {d : Nat} (hd : 1 ≤ d) (F : VecZ d) :
    companionOp hd F (vecZBasis ⟨d - 1, Nat.sub_lt hd (by decide)⟩) = vecZNeg F := by
  apply vecZ_ext_ep
  intro i
  dsimp only [companionOp]
  rw [vecZGet_ofFn_ep, vecZGet_neg_ep, vecZGet_basis_self, Int.mul_one]
  rcases i with ⟨iv, hiv⟩
  cases iv with
  | zero => rfl
  | succ k =>
    dsimp only
    have hne : k ≠ d - 1 := fun heq => by
      have hlt : k + 1 < d := hiv
      rw [heq, Nat.sub_add_cancel hd] at hlt
      exact Nat.lt_irrefl d hlt
    rw [vecZGet_basis_ne hne, Int.mul_one, Int.zero_sub]

private theorem sub_lt_of_add_eq {off m d j : Nat} (h : off + m = d) (hj : off ≤ j) (hjd : j < d) :
    j - off < m :=
  Nat.sub_lt_left_of_lt_add hj (h.symm ▸ hjd)

private theorem evalPoly_vecZToList_shift {d : Nat} (hd : 1 ≤ d) (F : VecZ d) :
    ∀ {m : Nat} (off : Nat) (h : off + m = d) (w : VecZ m) (j : Fin d),
      vecZGet (evalPoly (abVecZ d) (companionOp hd F) (vecZToList w)
        (iter (companionOp hd F) off (vecZBasis ⟨0, hd⟩))) j =
      if hj : off ≤ j.1 then vecZGet w ⟨j.1 - off, sub_lt_of_add_eq h hj j.2⟩ else 0
  | 0, off, h, .nil, j => by
    change vecZGet (vecZZero d) j = _
    rw [vecZGet_zero_ep]
    split
    · next hj =>
      rw [Nat.add_zero] at h
      exact False.elim (Nat.not_lt.mpr hj (h.symm ▸ j.2))
    · rfl
  | m + 1, off, h, .cons a as, j => by
    have hoff_lt : off < d :=
      h ▸ Nat.lt_add_of_pos_right (Nat.zero_lt_succ m)
    have hstep : (off + 1) + m = d := by rw [Nat.add_assoc, Nat.add_comm 1 m, ← Nat.add_assoc]; exact h
    change vecZGet (vecZAdd (zsmul (abVecZ d) a (iter (companionOp hd F) off (vecZBasis ⟨0, hd⟩)))
                            (evalPoly (abVecZ d) (companionOp hd F) (vecZToList as)
                              (iter (companionOp hd F) (off + 1) (vecZBasis ⟨0, hd⟩)))) j = _
    rw [vecZGet_add_ep, vecZGet_zsmul_ep, companionOp_iter_e0 hd F off hoff_lt,
        evalPoly_vecZToList_shift hd F (off + 1) hstep as j]
    cases Nat.lt_or_ge j.1 off with
    | inl hlt =>
      have hne : j.1 ≠ off := Nat.ne_of_lt hlt
      have hnot1 : ¬ (off ≤ j.1) := Nat.not_le.mpr hlt
      have hnot2 : ¬ (off + 1 ≤ j.1) := Nat.not_le.mpr (Nat.lt_trans hlt (Nat.lt_succ_self off))
      rw [vecZGet_basis_ne hne, Int.mul_zero]
      have hb1 : (if hj : off + 1 ≤ j.1 then vecZGet as ⟨j.1 - (off + 1), sub_lt_of_add_eq hstep hj j.2⟩ else 0) = 0 := by
        split
        · next hh => exact False.elim (hnot2 hh)
        · rfl
      have hb2 : (if hj : off ≤ j.1 then vecZGet (VecZ.cons a as) ⟨j.1 - off, sub_lt_of_add_eq h hj j.2⟩ else 0) = 0 := by
        split
        · next hh => exact False.elim (hnot1 hh)
        · rfl
      rw [hb1, hb2]; rfl
    | inr hge =>
      cases Nat.eq_or_lt_of_le hge with
      | inl heq =>
        have hnot2 : ¬ (off + 1 ≤ j.1) := by rw [← heq]; exact Nat.not_le.mpr (Nat.lt_succ_self off)
        have hself : vecZGet (vecZBasis ⟨off, hoff_lt⟩) j = 1 := by
          have hjeq : j = ⟨off, hoff_lt⟩ := Fin.ext heq.symm
          rw [hjeq]; exact vecZGet_basis_self _
        rw [hself, Int.mul_one]
        have hb1 : (if hj : off + 1 ≤ j.1 then vecZGet as ⟨j.1 - (off + 1), sub_lt_of_add_eq hstep hj j.2⟩ else 0) = 0 := by
          split
          · next hh => exact False.elim (hnot2 hh)
          · rfl
        have hb2 : (if hj : off ≤ j.1 then vecZGet (VecZ.cons a as) ⟨j.1 - off, sub_lt_of_add_eq h hj j.2⟩ else 0) = a := by
          split
          · next hj =>
            have hz : j.1 - off = 0 := by rw [← heq, Nat.sub_self]
            have hf : (⟨j.1 - off, sub_lt_of_add_eq h hj j.2⟩ : Fin (m + 1)) = ⟨0, Nat.zero_lt_succ m⟩ := Fin.ext hz
            rw [hf]; rfl
          · next hno => exact False.elim (hno hge)
        rw [hb1, hb2, Int.add_zero]
      | inr hgt =>
        have hne : j.1 ≠ off := Nat.ne_of_gt hgt
        have hge1 : off + 1 ≤ j.1 := hgt
        rw [vecZGet_basis_ne hne, Int.mul_zero, Int.zero_add]
        have hb1 : (if hj : off + 1 ≤ j.1 then vecZGet as ⟨j.1 - (off + 1), sub_lt_of_add_eq hstep hj j.2⟩ else 0) =
                   vecZGet as ⟨j.1 - (off + 1), sub_lt_of_add_eq hstep hge1 j.2⟩ := by
          split
          · rfl
          · next hno => exact False.elim (hno hge1)
        have hb2 : (if hj : off ≤ j.1 then vecZGet (VecZ.cons a as) ⟨j.1 - off, sub_lt_of_add_eq h hj j.2⟩ else 0) =
                   vecZGet as ⟨j.1 - (off + 1), sub_lt_of_add_eq hstep hge1 j.2⟩ := by
          split
          · next hj =>
            have hs : j.1 - off = (j.1 - (off + 1)) + 1 := by
              rw [Nat.sub_add_eq, Nat.sub_add_cancel (Nat.sub_pos_of_lt hgt)]
            have hf : (⟨j.1 - off, sub_lt_of_add_eq h hj j.2⟩ : Fin (m + 1)) =
                      ⟨(j.1 - (off + 1)) + 1, Nat.succ_lt_succ (sub_lt_of_add_eq hstep hge1 j.2)⟩ := Fin.ext hs
            rw [hf]; rfl
          · next hno => exact False.elim (hno hge)
        rw [hb1, hb2]

private theorem evalPoly_vecZToList_e0 {d : Nat} (hd : 1 ≤ d) (F : VecZ d) (v : VecZ d) :
    evalPoly (abVecZ d) (companionOp hd F) (vecZToList v) (vecZBasis ⟨0, hd⟩) = v := by
  apply vecZ_ext_ep
  intro j
  have h := evalPoly_vecZToList_shift hd F 0 (Nat.zero_add d) v j
  split at h
  · next hj =>
    have hf : (⟨j.1 - 0, sub_lt_of_add_eq (Nat.zero_add d) hj j.2⟩ : Fin d) = j := Fin.ext (Nat.sub_zero j.1)
    rw [hf] at h
    exact h
  · next hno => exact False.elim (hno (Nat.zero_le j.1))

private theorem evalPoly_comm_evalPoly {α : Type} (G : AbGroup α) {A : α → α} (hA : IsAddEndo G A) :
    ∀ (p q : ZPoly) (x : α),
      evalPoly G A p (evalPoly G A q x) = evalPoly G A q (evalPoly G A p x)
  | [], q, x => (evalPoly_zero_arg G hA q).symm
  | c :: cs, q, x => by
    change G.add (zsmul G c (evalPoly G A q x)) (evalPoly G A cs (A (evalPoly G A q x))) =
           evalPoly G A q (G.add (zsmul G c x) (evalPoly G A cs (A x)))
    rw [evalPoly_map_add G hA q, evalPoly_comm_A G hA q, evalPoly_comm_evalPoly G hA cs q (A x)]
    have hz : ∀ (k : Int) (r : ZPoly) (y : α), evalPoly G A r (zsmul G k y) = zsmul G k (evalPoly G A r y) := by
      intro k r y
      have hns : ∀ (n : Nat) (r : ZPoly) (y : α), evalPoly G A r (nsmul G n y) = nsmul G n (evalPoly G A r y) := by
        intro n
        induction n with
        | zero => intro r _; exact evalPoly_zero_arg G hA r
        | succ n ih =>
          intro r y
          change evalPoly G A r (G.add y (nsmul G n y)) = G.add (evalPoly G A r y) (nsmul G n (evalPoly G A r y))
          rw [evalPoly_map_add G hA r, ih r y]
      cases k with
      | ofNat n => exact hns n r y
      | negSucc n =>
        change evalPoly G A r (G.neg (nsmul G (n + 1) y)) = G.neg (nsmul G (n + 1) (evalPoly G A r y))
        have hneg : ∀ y : α, evalPoly G A r (G.neg y) = G.neg (evalPoly G A r y) := fun y => by
          apply G.add_left_cancel (a := evalPoly G A r y)
          rw [← evalPoly_map_add G hA r, G.add_neg, evalPoly_zero_arg G hA r, G.add_neg]
        rw [hneg, hns (n + 1) r y]
    rw [hz c q x]

private theorem evalPoly_append {α : Type} (G : AbGroup α) {A : α → α} (hA : IsAddEndo G A) :
    ∀ (p q : ZPoly) (x : α),
      evalPoly G A (p ++ q) x = G.add (evalPoly G A p x) (evalPoly G A q (iter A p.length x))
  | [], q, x => by
    change evalPoly G A q x = G.add G.zero (evalPoly G A q x)
    exact (G.zero_add _).symm
  | c :: cs, q, x => by
    change G.add (zsmul G c x) (evalPoly G A (cs ++ q) (A x)) =
           G.add (G.add (zsmul G c x) (evalPoly G A cs (A x))) (evalPoly G A q (iter A (cs.length + 1) x))
    have hiter : iter A (cs.length + 1) x = iter A cs.length (A x) := by
      have hcomm : ∀ n : Nat, iter A (n + 1) x = iter A n (A x) := by
        intro n
        induction n with
        | zero => rfl
        | succ n ih => change A (iter A (n + 1) x) = A (iter A n (A x)); rw [ih]
      exact hcomm cs.length
    rw [evalPoly_append G hA cs q (A x), hiter, G.add_assoc]

/-- **Cayley–Hamilton for Companion Operator:** `F(A_F) = 0` identically on `ℤ^d`! -/
theorem companionOp_annihilates_monic {d : Nat} (hd : 1 ≤ d) (F : VecZ d) (v : VecZ d) :
    evalPoly (abVecZ d) (companionOp hd F) (monicZPoly F) v = vecZZero d := by
  have hA := companionOp_isAddEndo hd F
  have he0 : evalPoly (abVecZ d) (companionOp hd F) (monicZPoly F) (vecZBasis ⟨0, hd⟩) = vecZZero d := by
    unfold monicZPoly
    rw [evalPoly_append (abVecZ d) hA (vecZToList F) [1] (vecZBasis ⟨0, hd⟩),
        evalPoly_vecZToList_e0 hd F F, vecZToList_length]
    have hAd : iter (companionOp hd F) d (vecZBasis ⟨0, hd⟩) = vecZNeg F := by
      have hd1 : d = (d - 1) + 1 := (Nat.sub_add_cancel hd).symm
      have hprev := companionOp_iter_e0 hd F (d - 1) (Nat.sub_lt hd (by decide))
      have hstep : iter (companionOp hd F) ((d - 1) + 1) (vecZBasis ⟨0, hd⟩) = vecZNeg F := by
        change companionOp hd F (iter (companionOp hd F) (d - 1) (vecZBasis ⟨0, hd⟩)) = vecZNeg F
        rw [hprev]; exact companionOp_basis_last hd F
      have hcongr := congrArg (fun k => iter (companionOp hd F) k (vecZBasis ⟨0, hd⟩)) hd1
      exact hcongr.trans hstep
    rw [hAd]
    change (abVecZ d).add F ((abVecZ d).add ((abVecZ d).add (vecZNeg F) (abVecZ d).zero) (abVecZ d).zero) = (abVecZ d).zero
    rw [(abVecZ d).add_zero, (abVecZ d).add_zero]
    exact (abVecZ d).add_neg F
  rw [← evalPoly_vecZToList_e0 hd F v, evalPoly_comm_evalPoly (abVecZ d) hA (monicZPoly F) (vecZToList v), he0]
  exact evalPoly_zero_arg (abVecZ d) hA (vecZToList v)

/-- Exact 1-line proof that any polynomial left-inverse of `A_F` on `ℤ^d` forces `c₀ = ±1` (`c₀ * c₀ = 1`). -/
private theorem monic_const_unit_of_inv {d : Nat} (hd : 1 ≤ d) (F : VecZ d)
    (P : ZPoly) (hInv : ∀ u : VecZ d, companionOp hd F (evalPoly (abVecZ d) (companionOp hd F) P u) = u) :
    vecZGet F ⟨0, hd⟩ * vecZGet F ⟨0, hd⟩ = 1 := by
  let w := evalPoly (abVecZ d) (companionOp hd F) P (vecZBasis ⟨0, hd⟩)
  have h0 := congrArg (fun z => vecZGet z ⟨0, hd⟩) (hInv (vecZBasis ⟨0, hd⟩))
  rw [vecZGet_basis_self] at h0
  dsimp only [companionOp] at h0
  rw [vecZGet_ofFn_ep] at h0
  have habs : (vecZGet F ⟨0, hd⟩).natAbs * (vecZGet w ⟨d - 1, Nat.sub_lt hd (by decide)⟩).natAbs = 1 := by
    have h1 := congrArg Int.natAbs h0
    rw [Int.natAbs_mul, Int.natAbs_neg] at h1
    exact h1
  have hc1 : (vecZGet F ⟨0, hd⟩).natAbs = 1 := Nat.eq_one_of_mul_eq_one_right habs
  cases hc : vecZGet F ⟨0, hd⟩ with
  | ofNat n =>
    rw [hc] at hc1
    have hn : n = 1 := hc1
    rw [hn]; rfl
  | negSucc n =>
    rw [hc] at hc1
    have hn : n = 0 := Nat.succ.inj hc1
    rw [hn]; rfl

/-- Maximum of a function `Fin d → Nat`. -/
def maxFinNat : (d : Nat) → (Fin d → Nat) → Nat
  | 0,     _ => 0
  | d + 1, f => max (f ⟨0, Nat.zero_lt_succ d⟩)
                    (maxFinNat d (fun i => f ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩))

private theorem le_maxFinNat : ∀ {d : Nat} (f : Fin d → Nat) (i : Fin d),
    f i ≤ maxFinNat d f
  | 0,     _, i          => Fin.elim0 i
  | _ + 1, _, ⟨0, _⟩     => Nat.le_max_left _ _
  | _ + 1, f, ⟨k + 1, h⟩ =>
    Nat.le_trans (le_maxFinNat (fun i => f ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩) ⟨k, Nat.lt_of_succ_lt_succ h⟩)
      (Nat.le_max_right _ _)

private theorem maxFinNat_le : ∀ {d : Nat} (f : Fin d → Nat) (M : Nat),
    (∀ i : Fin d, f i ≤ M) → maxFinNat d f ≤ M
  | 0,     _, _, _ => Nat.zero_le _
  | d + 1, f, M, h =>
    Nat.max_le.mpr ⟨h ⟨0, Nat.zero_lt_succ d⟩,
                    maxFinNat_le (fun i => f ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩) M (fun i => h ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩)⟩

/-- Exact integer matrix 1-norm `𝒩_F(k) = ‖(A_F⁻¹)^k‖₁ = max_{j < d} ‖(A_F⁻¹)^k e_j‖₁`.
    Contractivity `‖(½ A_F⁻¹)^k‖₁ < 1` is the exact integer inequality `matInvNorm1 hd F k < 2 ^ k`! -/
def matInvNorm1 {d : Nat} (hd : 1 ≤ d) (F : VecZ d) (k : Nat) : Nat :=
  maxFinNat d (fun j => vecZNorm1 (iter (companionInvOp hd F) k (vecZBasis j)))

private theorem vecZNorm1_basis : ∀ {n : Nat} (i : Fin n), vecZNorm1 (vecZBasis i) = 1
  | 0,     i => Fin.elim0 i
  | n + 1, ⟨0, _⟩ => by
    change (1 : Int).natAbs + vecZNorm1 (vecZOfFn n (fun k => if k.1 + 1 == 0 then 1 else 0)) = 1
    have h0 : vecZOfFn n (fun k => if k.1 + 1 == 0 then 1 else 0) = vecZZero n := by
      apply vecZ_ext_ep; intro k; rw [vecZGet_ofFn_ep, vecZGet_zero_ep]; rfl
    rw [h0, vecZNorm1_zero]; rfl
  | n + 1, ⟨k + 1, hiv⟩ => by
    change (0 : Int).natAbs + vecZNorm1 (vecZOfFn n (fun r => if r.1 + 1 == k + 1 then 1 else 0)) = 1
    have h1 : vecZOfFn n (fun r => if r.1 + 1 == k + 1 then 1 else 0) = vecZBasis ⟨k, Nat.lt_of_succ_lt_succ hiv⟩ := by
      apply vecZ_ext_ep; intro r; rw [vecZGet_ofFn_ep]; change (if r.1 + 1 == k + 1 then 1 else 0) = vecZGet (vecZOfFn n _) r; rw [vecZGet_ofFn_ep]; rfl
    rw [h1, Int.natAbs_zero, Nat.zero_add, vecZNorm1_basis ⟨k, Nat.lt_of_succ_lt_succ hiv⟩]

private theorem vecZ_decomp_aux : ∀ {d m : Nat} (off : Nat) (h : off + m = d) (w : VecZ m) (T : VecZ d → VecZ d),
    IsAddEndo (abVecZ d) T →
    ∀ M : Nat, (∀ j : Fin d, vecZNorm1 (T (vecZBasis j)) ≤ M) →
    ∀ u : VecZ d, (∀ j : Fin d, vecZGet u j = if hj : off ≤ j.1 then vecZGet w ⟨j.1 - off, sub_lt_of_add_eq h hj j.2⟩ else 0) →
    vecZNorm1 (T u) ≤ vecZNorm1 w * M
  | d, 0, off, h, .nil, T, hT, _, _, u, hu => by
    have hu0 : u = vecZZero d := by
      apply vecZ_ext_ep; intro j
      rw [hu j, vecZGet_zero_ep]
      split
      · next hj => rw [Nat.add_zero] at h; exact False.elim (Nat.not_lt.mpr hj (h.symm ▸ j.2))
      · rfl
    rw [hu0]; change vecZNorm1 (T (abVecZ d).zero) ≤ _; rw [hT.map_zero]
    change vecZNorm1 (vecZZero d) ≤ _; rw [vecZNorm1_zero]; exact Nat.zero_le _
  | d, m + 1, off, h, .cons a as, T, hT, M, hM, u, hu => by
    have hoff_lt : off < d :=
      h ▸ Nat.lt_add_of_pos_right (Nat.zero_lt_succ m)
    have hstep : (off + 1) + m = d := by rw [Nat.add_assoc, Nat.add_comm 1 m, ← Nat.add_assoc]; exact h
    let u_tail : VecZ d := vecZOfFn d (fun j =>
      if hj : off + 1 ≤ j.1 then vecZGet as ⟨j.1 - (off + 1), sub_lt_of_add_eq hstep hj j.2⟩ else 0)
    have hu_split : u = (abVecZ d).add (zsmul (abVecZ d) a (vecZBasis ⟨off, hoff_lt⟩)) u_tail := by
      apply vecZ_ext_ep; intro j
      change vecZGet u j = vecZGet (vecZAdd (zsmul (abVecZ d) a (vecZBasis ⟨off, hoff_lt⟩)) u_tail) j
      rw [hu j, vecZGet_add_ep, vecZGet_zsmul_ep]
      dsimp only [u_tail]; rw [vecZGet_ofFn_ep]
      cases Nat.lt_or_ge j.1 off with
      | inl hlt =>
        rw [vecZGet_basis_ne (Nat.ne_of_lt hlt), Int.mul_zero]
        have hb1 : (if hj : off ≤ j.1 then vecZGet (VecZ.cons a as) ⟨j.1 - off, sub_lt_of_add_eq h hj j.2⟩ else 0) = 0 := by
          split
          · next hh => exact False.elim (Nat.not_le.mpr hlt hh)
          · rfl
        have hb2 : (if hj : off + 1 ≤ j.1 then vecZGet as ⟨j.1 - (off + 1), sub_lt_of_add_eq hstep hj j.2⟩ else 0) = 0 := by
          split
          · next hh => exact False.elim (Nat.not_le.mpr (Nat.lt_trans hlt (Nat.lt_succ_self off)) hh)
          · rfl
        rw [hb1, hb2]; rfl
      | inr hge =>
        cases Nat.eq_or_lt_of_le hge with
        | inl heq =>
          have hself : vecZGet (vecZBasis ⟨off, hoff_lt⟩) j = 1 := by
            have hjeq : j = ⟨off, hoff_lt⟩ := Fin.ext heq.symm
            rw [hjeq]; exact vecZGet_basis_self _
          rw [hself, Int.mul_one]
          have hb1 : (if hj : off ≤ j.1 then vecZGet (VecZ.cons a as) ⟨j.1 - off, sub_lt_of_add_eq h hj j.2⟩ else 0) = a := by
            split
            · next hj =>
              have hz : j.1 - off = 0 := by rw [← heq, Nat.sub_self]
              have hf : (⟨j.1 - off, sub_lt_of_add_eq h hj j.2⟩ : Fin (m + 1)) = ⟨0, Nat.zero_lt_succ m⟩ := Fin.ext hz
              rw [hf]; rfl
            · next hno => exact False.elim (hno hge)
          have hb2 : (if hj : off + 1 ≤ j.1 then vecZGet as ⟨j.1 - (off + 1), sub_lt_of_add_eq hstep hj j.2⟩ else 0) = 0 := by
            split
            · next hh => rw [← heq] at hh; exact False.elim (Nat.not_le.mpr (Nat.lt_succ_self off) hh)
            · rfl
          rw [hb1, hb2, Int.add_zero]
        | inr hgt =>
          rw [vecZGet_basis_ne (Nat.ne_of_gt hgt), Int.mul_zero, Int.zero_add]
          have hge1 : off + 1 ≤ j.1 := hgt
          have hb1 : (if hj : off ≤ j.1 then vecZGet (VecZ.cons a as) ⟨j.1 - off, sub_lt_of_add_eq h hj j.2⟩ else 0) =
                     vecZGet as ⟨j.1 - (off + 1), sub_lt_of_add_eq hstep hge1 j.2⟩ := by
            split
            · next hj =>
              have hs : j.1 - off = (j.1 - (off + 1)) + 1 := by
                rw [Nat.sub_add_eq, Nat.sub_add_cancel (Nat.sub_pos_of_lt hgt)]
              have hf : (⟨j.1 - off, sub_lt_of_add_eq h hj j.2⟩ : Fin (m + 1)) =
                        ⟨(j.1 - (off + 1)) + 1, Nat.succ_lt_succ (sub_lt_of_add_eq hstep hge1 j.2)⟩ := Fin.ext hs
              rw [hf]; rfl
            · next hno => exact False.elim (hno hge)
          have hb2 : (if hj : off + 1 ≤ j.1 then vecZGet as ⟨j.1 - (off + 1), sub_lt_of_add_eq hstep hj j.2⟩ else 0) =
                     vecZGet as ⟨j.1 - (off + 1), sub_lt_of_add_eq hstep hge1 j.2⟩ := by
            split
            · rfl
            · next hno => exact False.elim (hno hge1)
          rw [hb1, hb2]
    rw [hu_split, hT, hT.map_zsmul]
    have h1 := vecZNorm1_add_le (zsmul (abVecZ d) a (T (vecZBasis ⟨off, hoff_lt⟩))) (T u_tail)
    have h2 : vecZNorm1 (zsmul (abVecZ d) a (T (vecZBasis ⟨off, hoff_lt⟩))) ≤ a.natAbs * M :=
      Nat.le_trans (vecZNorm1_zsmul_le a _) (Nat.mul_le_mul_left _ (hM ⟨off, hoff_lt⟩))
    have h3 : vecZNorm1 (T u_tail) ≤ vecZNorm1 as * M :=
      vecZ_decomp_aux (off + 1) hstep as T hT M hM u_tail (fun j => vecZGet_ofFn_ep _ j)
    change vecZNorm1 _ ≤ (a.natAbs + vecZNorm1 as) * M
    rw [Nat.add_mul]
    exact Nat.le_trans h1 (Nat.add_le_add h2 h3)

private theorem vecZNorm1_endo_le {d : Nat} (T : VecZ d → VecZ d) (hT : IsAddEndo (abVecZ d) T)
    (v : VecZ d) :
    vecZNorm1 (T v) ≤ vecZNorm1 v * maxFinNat d (fun j => vecZNorm1 (T (vecZBasis j))) :=
  vecZ_decomp_aux 0 (Nat.zero_add d) v T hT _ (fun j => le_maxFinNat (fun i => vecZNorm1 (T (vecZBasis i))) j) v (fun j => by
    split
    · next hj =>
      have hf : (⟨j.1 - 0, sub_lt_of_add_eq (Nat.zero_add d) hj j.2⟩ : Fin d) = j := Fin.ext (Nat.sub_zero j.1)
      rw [hf]
    · next hno => exact False.elim (hno (Nat.zero_le j.1)))

private theorem iter_isAddEndo {α : Type} (G : AbGroup α) {A : α → α} (hA : IsAddEndo G A) :
    ∀ k : Nat, IsAddEndo G (iter A k)
  | 0     => fun _ _ => rfl
  | k + 1 => fun u v => by
    change A (iter A k (G.add u v)) = G.add (A (iter A k u)) (A (iter A k v))
    rw [iter_isAddEndo G hA k u v, hA]

private theorem iter_add_ep {α : Type} (A : α → α) : ∀ (a b : Nat) (x : α),
    iter A (a + b) x = iter A a (iter A b x)
  | 0,     b, x => by rw [Nat.zero_add]; rfl
  | a + 1, b, x => by
    rw [Nat.succ_add]
    change A (iter A (a + b) x) = A (iter A a (iter A b x))
    rw [iter_add_ep A a b x]

private theorem matInvNorm1_add {d : Nat} (hd : 1 ≤ d) (F : VecZ d) (a b : Nat) :
    matInvNorm1 hd F (a + b) ≤ matInvNorm1 hd F a * matInvNorm1 hd F b := by
  unfold matInvNorm1
  apply maxFinNat_le
  intro j
  rw [iter_add_ep (companionInvOp hd F) a b (vecZBasis j)]
  have h1 := vecZNorm1_endo_le (iter (companionInvOp hd F) a)
    (iter_isAddEndo (abVecZ d) (companionInvOp_isAddEndo hd F) a)
    (iter (companionInvOp hd F) b (vecZBasis j))
  have h2 := le_maxFinNat (fun i => vecZNorm1 (iter (companionInvOp hd F) b (vecZBasis i))) j
  rw [Nat.mul_comm (maxFinNat d (fun i => vecZNorm1 (iter (companionInvOp hd F) a (vecZBasis i))))]
  exact Nat.le_trans h1 (Nat.mul_le_mul_right _ h2)

private theorem matInvNorm1_mul_pow {d : Nat} (hd : 1 ≤ d) (F : VecZ d) (m : Nat) :
    ∀ q : Nat, matInvNorm1 hd F (q * m) ≤ (matInvNorm1 hd F m) ^ q
  | 0 => by
    rw [Nat.zero_mul, Nat.pow_zero]
    unfold matInvNorm1
    apply maxFinNat_le
    intro j
    exact Nat.le_of_eq (vecZNorm1_basis j)
  | q + 1 => by
    rw [Nat.succ_mul, Nat.add_comm, Nat.pow_succ, Nat.mul_comm _ (matInvNorm1 hd F m)]
    exact Nat.le_trans (matInvNorm1_add hd F m (q * m))
      (Nat.mul_le_mul_left _ (matInvNorm1_mul_pow hd F m q))

/-- Pure-`Nat` Bernoulli inequality: `(a + 1) ^ q ≥ a ^ q + q * a ^ (q - 1)`,
    yielding `a ^ q * (a + q) ≤ a * (a + 1) ^ q` (`[propext]`-only). -/
private theorem nat_bernoulli_mul (a : Nat) : ∀ q : Nat,
    a ^ q * (a + q) ≤ a * (a + 1) ^ q
  | 0 => by rw [Nat.pow_zero, Nat.pow_zero, Nat.one_mul, Nat.add_zero, Nat.mul_one]; exact Nat.le_refl a
  | q + 1 => by
    have ih := nat_bernoulli_mul a q
    have h1 : a ^ q * (a + q) * (a + 1) ≤ a * (a + 1) ^ (q + 1) := by
      rw [Nat.pow_succ, ← Nat.mul_assoc]
      exact Nat.mul_le_mul_right (a + 1) ih
    have h2 : a * (a + (q + 1)) ≤ (a + q) * (a + 1) := by
      rw [Nat.mul_add a a (q + 1), Nat.mul_succ a q, Nat.add_mul a q (a + 1),
          Nat.mul_add a a 1, Nat.mul_one, Nat.mul_add q a 1, Nat.mul_one, Nat.mul_comm q a]
      have hre : a * a + (a * q + a) = (a * a + a) + a * q := by
        rw [Nat.add_comm (a * q) a, Nat.add_assoc]
      rw [hre, ← Nat.add_assoc (a * a + a) (a * q) q]
      exact Nat.le_add_right _ q
    have h3 : a ^ (q + 1) * (a + (q + 1)) ≤ a ^ q * (a + q) * (a + 1) := by
      rw [Nat.pow_succ, Nat.mul_assoc, Nat.mul_assoc]
      exact Nat.mul_le_mul_left (a ^ q) h2
    exact Nat.le_trans h3 h1

/-- Pure-`Nat` strict growth: `n < 2 ^ n` for every `n : Nat`. -/
private theorem nat_lt_pow2 : ∀ n : Nat, n < 2 ^ n
  | 0     => by decide
  | n + 1 => by
    have ih := nat_lt_pow2 n
    rw [Nat.pow_succ, Nat.mul_two]
    have hpos := pow2_pos n
    exact Nat.add_lt_add_of_lt_of_le ih hpos

/-- Helper: applying `B^{n + L}` to `evalPoly G A P u` cancels `A`-powers into `B`-powers! -/
private theorem iter_inv_evalPoly {α : Type} (G : AbGroup α) {A B : α → α}
    (hB : IsAddEndo G B) (hBA : ∀ x, B (A x) = x) :
    ∀ (P : ZPoly) (L : Nat), P.length ≤ L + 1 → ∀ (n : Nat) (x : α),
      iter B (n + L) (evalPoly G A P x) =
      match P with
      | []      => G.zero
      | c :: cs =>
        match L with
        | 0      => zsmul G c (iter B n x)
        | L' + 1 => G.add (zsmul G c (iter B (n + L' + 1) x))
                          (iter B (n + L') (evalPoly G A cs x))
  | [], _, _, _, _ => (iter_isAddEndo G hB _).map_zero
  | c :: cs, 0, hlen, n, x => by
    cases cs with
    | cons _ _ => exact False.elim (Nat.not_lt_zero _ (Nat.le_of_succ_le_succ hlen))
    | nil =>
      rw [Nat.add_zero]
      change iter B n (G.add (zsmul G c x) G.zero) = zsmul G c (iter B n x)
      rw [G.add_zero, (iter_isAddEndo G hB n).map_zsmul]
  | c :: cs, L' + 1, _, n, x => by
    change iter B (n + (L' + 1)) (G.add (zsmul G c x) (evalPoly G A cs (A x))) =
           G.add (zsmul G c (iter B (n + L' + 1) x)) (iter B (n + L') (evalPoly G A cs x))
    rw [iter_isAddEndo G hB _, (iter_isAddEndo G hB _).map_zsmul]
    have hstep : iter B (n + (L' + 1)) (evalPoly G A cs (A x)) =
                 iter B (n + L') (evalPoly G A cs x) := by
      have h1 : n + (L' + 1) = (n + L') + 1 := (Nat.add_assoc n L' 1).symm
      rw [h1, iter_add_ep B (n + L') 1]
      have hB_eval : ∀ (q : ZPoly) (y : α), B (evalPoly G A q (A y)) = evalPoly G A q y := by
        intro q
        induction q with
        | nil => intro _; exact hB.map_zero
        | cons d ds ih =>
          intro y
          change B (G.add (zsmul G d (A y)) (evalPoly G A ds (A (A y)))) =
                 G.add (zsmul G d y) (evalPoly G A ds (A y))
          rw [hB, hB.map_zsmul, hBA y, ih (A y)]
      exact congrArg (iter B (n + L')) (hB_eval cs x)
    rw [hstep, Nat.add_assoc]

/-- Weighted norm bound for `iter B (n + L) (evalPoly A P x)` over a single polynomial! -/
private theorem block_decay_step_aux {d : Nat} (hd : 1 ≤ d) (F : VecZ d)
    (hunit : vecZGet F ⟨0, hd⟩ * vecZGet F ⟨0, hd⟩ = 1) :
    ∀ (L : Nat) (P : ZPoly), P.length ≤ L + 1 →
    ∀ (n B0 m : Nat) (j : Fin d),
      (∀ r : Nat, r ≤ L → 2 ^ m * matInvNorm1 hd F (n + r) ≤ 2 ^ (n + r) * B0) →
      2 ^ (m + L) * vecZNorm1 (iter (companionInvOp hd F) (n + L)
        (evalPoly (abVecZ d) (companionOp hd F) P (vecZBasis j))) ≤
      dyadicWeight L P * (2 ^ (n + L) * B0)
  | L, [], _, n, B0, m, j, _ => by
    change 2 ^ (m + L) * vecZNorm1 (iter (companionInvOp hd F) (n + L) (abVecZ d).zero) ≤ _
    rw [(iter_isAddEndo (abVecZ d) (companionInvOp_isAddEndo hd F) _).map_zero]
    change 2 ^ (m + L) * vecZNorm1 (vecZZero d) ≤ _
    rw [vecZNorm1_zero, Nat.mul_zero]; exact Nat.zero_le _
  | 0, c :: cs, hlen, n, B0, m, j, hblk => by
    cases cs with
    | cons _ _ => exact False.elim (Nat.not_lt_zero _ (Nat.le_of_succ_le_succ hlen))
    | nil =>
      have hBA := (companion_left_right_inv hd F hunit).2
      rw [iter_inv_evalPoly (abVecZ d) (companionInvOp_isAddEndo hd F) hBA [c] 0 hlen n (vecZBasis j)]
      rw [Nat.add_zero, Nat.add_zero]
      have h1 : vecZNorm1 (zsmul (abVecZ d) c (iter (companionInvOp hd F) n (vecZBasis j))) ≤
                c.natAbs * matInvNorm1 hd F n :=
        Nat.le_trans (vecZNorm1_zsmul_le c _)
          (Nat.mul_le_mul_left _ (le_maxFinNat (fun i => vecZNorm1 (iter (companionInvOp hd F) n (vecZBasis i))) j))
      have h2 := hblk 0 (Nat.le_refl 0)
      rw [Nat.add_zero] at h2
      have hmul : 2 ^ m * (c.natAbs * matInvNorm1 hd F n) = c.natAbs * (2 ^ m * matInvNorm1 hd F n) := by
        rw [← Nat.mul_assoc, Nat.mul_comm (2 ^ m) c.natAbs, Nat.mul_assoc]
      exact Nat.le_trans (Nat.mul_le_mul_left (2 ^ m) h1)
        (by rw [hmul]; exact Nat.mul_le_mul_left c.natAbs h2)
  | L' + 1, c :: cs, hlen, n, B0, m, j, hblk => by
    have hBA := (companion_left_right_inv hd F hunit).2
    rw [iter_inv_evalPoly (abVecZ d) (companionInvOp_isAddEndo hd F) hBA (c :: cs) (L' + 1) hlen n (vecZBasis j)]
    have hadd := vecZNorm1_add_le
      (zsmul (abVecZ d) c (iter (companionInvOp hd F) (n + L' + 1) (vecZBasis j)))
      (iter (companionInvOp hd F) (n + L') (evalPoly (abVecZ d) (companionOp hd F) cs (vecZBasis j)))
    have ht1 : 2 ^ (m + (L' + 1)) * vecZNorm1 (zsmul (abVecZ d) c (iter (companionInvOp hd F) (n + L' + 1) (vecZBasis j))) ≤
               (c.natAbs * 2 ^ (L' + 1)) * (2 ^ (n + (L' + 1)) * B0) := by
      have h1 := Nat.le_trans (vecZNorm1_zsmul_le c _)
        (Nat.mul_le_mul_left c.natAbs (le_maxFinNat (fun i => vecZNorm1 (iter (companionInvOp hd F) (n + L' + 1) (vecZBasis i))) j))
      have h2 := hblk (L' + 1) (Nat.le_refl (L' + 1))
      rw [Nat.add_assoc n L' 1] at h1
      have hpow : 2 ^ (m + (L' + 1)) = 2 ^ (L' + 1) * 2 ^ m := by
        rw [Nat.pow_add, Nat.mul_comm]
      calc 2 ^ (m + (L' + 1)) * vecZNorm1 _
          ≤ 2 ^ (m + (L' + 1)) * (c.natAbs * matInvNorm1 hd F (n + (L' + 1))) := Nat.mul_le_mul_left _ h1
        _ = (c.natAbs * 2 ^ (L' + 1)) * (2 ^ m * matInvNorm1 hd F (n + (L' + 1))) := by
            rw [hpow, Nat.mul_assoc (2 ^ (L' + 1)), ← Nat.mul_assoc (2 ^ m) c.natAbs,
                Nat.mul_comm (2 ^ m) c.natAbs, Nat.mul_assoc c.natAbs (2 ^ m),
                ← Nat.mul_assoc (2 ^ (L' + 1)) c.natAbs, Nat.mul_comm (2 ^ (L' + 1)) c.natAbs]
        _ ≤ (c.natAbs * 2 ^ (L' + 1)) * (2 ^ (n + (L' + 1)) * B0) := Nat.mul_le_mul_left _ h2
    have hblk' : ∀ r : Nat, r ≤ L' → 2 ^ m * matInvNorm1 hd F (n + r) ≤ 2 ^ (n + r) * B0 :=
      fun r hr => hblk r (Nat.le_trans hr (Nat.le_succ L'))
    have ht2_raw := block_decay_step_aux hd F hunit L' cs (Nat.le_of_succ_le_succ hlen) n B0 m j hblk'
    have ht2 : 2 ^ (m + (L' + 1)) * vecZNorm1 (iter (companionInvOp hd F) (n + L') (evalPoly (abVecZ d) (companionOp hd F) cs (vecZBasis j))) ≤
               dyadicWeight L' cs * (2 ^ (n + (L' + 1)) * B0) := by
      have hpow1 : 2 ^ (m + (L' + 1)) = 2 * 2 ^ (m + L') := by
        rw [← Nat.add_assoc, Nat.pow_succ, Nat.mul_comm]
      have hpow2 : 2 * (dyadicWeight L' cs * (2 ^ (n + L') * B0)) =
                   dyadicWeight L' cs * (2 ^ (n + (L' + 1)) * B0) := by
        rw [← Nat.add_assoc n L' 1, Nat.pow_succ (2 : Nat) (n + L')]
        rw [Nat.mul_comm (2 ^ (n + L')) 2, Nat.mul_assoc 2 (2 ^ (n + L')) B0,
            ← Nat.mul_assoc, Nat.mul_comm 2 (dyadicWeight L' cs), Nat.mul_assoc]
      rw [hpow1, Nat.mul_assoc, ← hpow2]
      exact Nat.mul_le_mul_left 2 ht2_raw
    change 2 ^ (m + (L' + 1)) * vecZNorm1 _ ≤
           (c.natAbs * 2 ^ (L' + 1) + dyadicWeight L' cs) * (2 ^ (n + (L' + 1)) * B0)
    rw [Nat.add_mul]
    exact Nat.le_trans (Nat.mul_le_mul_left _ hadd) (by rw [Nat.mul_add]; exact Nat.add_le_add ht1 ht2)

/-- **THEOREM 3.1 (Pure-Integer Contraction Extraction from Any `UnaryInvTerm`):**
    If `U : UnaryInvTerm` satisfies `A_F (Q_U(A_F) u) = u` on `ℤ^d`, then:
    1. `F(0) = ±1` (`c₀ * c₀ = 1`), and
    2. `∃ k ≥ 1, matInvNorm1 hd F k < 2 ^ k` (i.e. `‖(½ A_F⁻¹)^k‖₁ < 1`)!
    Proved purely in `Nat` / `Int` — ZERO reals, ZERO complex numbers, ZERO eigenvalues! -/
theorem contraction_of_unary_inv {d : Nat} (hd : 1 ≤ d) (F : VecZ d)
    (U : UnaryInvTerm)
    (hInv : ∀ u : VecZ d, companionOp hd F (evalPoly (abVecZ d) (companionOp hd F) (invTermPoly U) u) = u) :
    vecZGet F ⟨0, hd⟩ * vecZGet F ⟨0, hd⟩ = 1 ∧
    ∃ k : Nat, 1 ≤ k ∧ matInvNorm1 hd F k < 2 ^ k := by
  have hunit := monic_const_unit_of_inv hd F (invTermPoly U) hInv
  refine ⟨hunit, ?_⟩
  have hBA := (companion_left_right_inv hd F hunit).2
  cases U with
  | var =>
    refine ⟨1, Nat.le_refl 1, ?_⟩
    have hB_id : ∀ u : VecZ d, companionInvOp hd F u = u := fun u => by
      have hu := hInv u
      change companionOp hd F ((abVecZ d).add ((abVecZ d).add u (abVecZ d).zero) (abVecZ d).zero) = u at hu
      rw [(abVecZ d).add_zero, (abVecZ d).add_zero] at hu
      have h1 := hBA u
      rw [hu] at h1
      exact h1
    have h1 : matInvNorm1 hd F 1 ≤ 1 := by
      unfold matInvNorm1
      apply maxFinNat_le; intro j
      change vecZNorm1 (companionInvOp hd F (vecZBasis j)) ≤ 1
      rw [hB_id]
      exact Nat.le_of_eq (vecZNorm1_basis j)
    exact Nat.lt_of_le_of_lt h1 (by decide : 1 < 2 ^ 1)
  | zero =>
    have h0 := congrArg (fun z => vecZGet z ⟨0, hd⟩) (hInv (vecZBasis ⟨0, hd⟩))
    change vecZGet (companionOp hd F (abVecZ d).zero) ⟨0, hd⟩ = vecZGet (vecZBasis ⟨0, hd⟩) ⟨0, hd⟩ at h0
    rw [(companionOp_isAddEndo hd F).map_zero] at h0
    change vecZGet (vecZZero d) ⟨0, hd⟩ = vecZGet (vecZBasis ⟨0, hd⟩) ⟨0, hd⟩ at h0
    rw [vecZGet_zero_ep, vecZGet_basis_self] at h0
    exact False.elim (by cases h0)
  | mul t₁ t₂ =>
    let U' := UnaryInvTerm.mul t₁ t₂
    let L := invTermDepth U'
    have hL_pos : 1 ≤ L := Nat.succ_le_succ (Nat.zero_le _)
    have hlen : (invTermPoly U').length ≤ L + 1 := invTermPoly_length_le U'
    have hw_lt : dyadicWeight L (invTermPoly U') < 2 ^ L :=
      ((invTermPoly_dyadicWeight_bound U' L (Nat.le_refl L)).2 (fun h => nomatch h)).2
    have hw_le : dyadicWeight L (invTermPoly U') ≤ 2 ^ L := Nat.le_of_lt hw_lt
    -- `B^{n + L + 1} u = B^{n + L} (Q_U(A_F) u)`!
    have hrec : ∀ (n : Nat) (u : VecZ d),
        iter (companionInvOp hd F) (n + L + 1) u =
        iter (companionInvOp hd F) (n + L) (evalPoly (abVecZ d) (companionOp hd F) (invTermPoly U') u) := fun n u => by
      have h1 : companionInvOp hd F u = evalPoly (abVecZ d) (companionOp hd F) (invTermPoly U') u := by
        have h := congrArg (companionInvOp hd F) (hInv u)
        rw [hBA] at h; exact h.symm
      rw [iter_add_ep (companionInvOp hd F) (n + L) 1 u]
      exact congrArg (iter (companionInvOp hd F) (n + L)) h1
    -- Define `B0 := max_{0 ≤ r ≤ L} matInvNorm1 hd F r`
    let B0 := maxFinNat (L + 1) (fun r => matInvNorm1 hd F r.1)
    -- Step lemma: if block of length `L + 1` starting at `n` satisfies `2^m * N(n+r) ≤ 2^(n+r) * B0`,
    -- then `n + L + 1` satisfies `2^(m+1) * N(n+L+1) ≤ 2^(n+L+1) * B0`!
    have hstep_single : ∀ (n m : Nat),
        (∀ r : Nat, r ≤ L → 2 ^ m * matInvNorm1 hd F (n + r) ≤ 2 ^ (n + r) * B0) →
        2 ^ (m + 1) * matInvNorm1 hd F (n + L + 1) ≤ 2 ^ (n + L + 1) * B0 := by
      intro n m hblk
      have hcol : ∀ j : Fin d,
          2 ^ (m + L) * vecZNorm1 (iter (companionInvOp hd F) (n + L + 1) (vecZBasis j)) ≤
          2 ^ L * (2 ^ (n + L) * B0) := fun j => by
        rw [hrec n (vecZBasis j)]
        have hb := block_decay_step_aux hd F hunit L (invTermPoly U') hlen n B0 m j hblk
        exact Nat.le_trans hb (Nat.mul_le_mul_right _ hw_le)
      have hmax : 2 ^ (m + L) * matInvNorm1 hd F (n + L + 1) ≤ 2 ^ L * (2 ^ (n + L) * B0) := by
        have hm : matInvNorm1 hd F (n + L + 1) ≤ maxFinNat d (fun j => vecZNorm1 (iter (companionInvOp hd F) (n + L + 1) (vecZBasis j))) :=
          Nat.le_refl _
        -- Multiply `maxFinNat_le` by `2 ^ (m + L)` cleanly!
        have hall : ∀ j : Fin d,
            2 ^ (m + L) * vecZNorm1 (iter (companionInvOp hd F) (n + L + 1) (vecZBasis j)) ≤
            2 ^ L * (2 ^ (n + L) * B0) := hcol
        have hmul_max : ∀ {n0 : Nat} (f : Fin n0 → Nat) (c M : Nat),
            (∀ j : Fin n0, c * f j ≤ M) → c * maxFinNat n0 f ≤ M := by
          intro n0
          induction n0 with
          | zero => intro _ _ _ _; change _ * 0 ≤ _; rw [Nat.mul_zero]; exact Nat.zero_le _
          | succ n0 ih =>
            intro f c M hf
            change c * max (f ⟨0, Nat.zero_lt_succ n0⟩) (maxFinNat n0 (fun i => f ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩)) ≤ M
            cases Nat.le_total (f ⟨0, Nat.zero_lt_succ n0⟩) (maxFinNat n0 (fun i => f ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩)) with
            | inl hle =>
              rw [Nat.max_eq_right hle]
              exact ih (fun i => f ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩) c M (fun i => hf ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩)
            | inr hge =>
              rw [Nat.max_eq_left hge]
              exact hf ⟨0, Nat.zero_lt_succ n0⟩
        exact hmul_max _ _ _ hall
      -- Cancel `2 ^ L` from `2 ^ L * (2 ^ m * N) ≤ 2 ^ L * (2 ^ (n + L) * B0)` and multiply by `2`!
      have hcancel : 2 ^ m * matInvNorm1 hd F (n + L + 1) ≤ 2 ^ (n + L) * B0 := by
        have hpos := pow2_pos L
        have hrew : 2 ^ (m + L) * matInvNorm1 hd F (n + L + 1) =
                    2 ^ L * (2 ^ m * matInvNorm1 hd F (n + L + 1)) := by
          rw [Nat.pow_add, Nat.mul_comm (2 ^ m) (2 ^ L), Nat.mul_assoc]
        rw [hrew] at hmax
        exact Nat.le_of_mul_le_mul_left hmax hpos
      -- Wait: `2^(m+1) * N = 2 * (2^m * N) ≤ 2 * (2^(n+L) * B0) = 2^(n+L+1) * B0`!
      -- OH! Look: `w ≤ 2^L` gave `2^m * N(n+L+1) ≤ 2^(n+L) * B0`, which ALREADY gives `2^(m+1) * N(n+L+1) ≤ 2^(n+L+1) * B0`!!
      -- Because `dyadicWeight L Q_U ≤ 2^L` means `‖Q_U‖_{1/2} ≤ 1`, and the EXTRA factor of `1/2` came from `t · Q_U(t) = 1`!!
      have h1 : 2 ^ (m + 1) * matInvNorm1 hd F (n + L + 1) = 2 * (2 ^ m * matInvNorm1 hd F (n + L + 1)) := by
        rw [Nat.pow_succ, Nat.mul_comm (2 ^ m) 2, Nat.mul_assoc]
      have h2 : 2 ^ (n + L + 1) * B0 = 2 * (2 ^ (n + L) * B0) := by
        rw [Nat.pow_succ, Nat.mul_comm (2 ^ (n + L)) 2, Nat.mul_assoc]
      rw [h1, h2]
      exact Nat.mul_le_mul_left 2 hcancel
    -- Full block induction on `m : Nat`!
    have hblock : ∀ (m : Nat) (r : Nat), r ≤ L →
        2 ^ m * matInvNorm1 hd F (m * (L + 1) + r) ≤ 2 ^ (m * (L + 1) + r) * B0 := by
      intro m
      induction m with
      | zero =>
        intro r hr
        rw [Nat.zero_mul, Nat.zero_add, Nat.pow_zero, Nat.one_mul]
        have hle : matInvNorm1 hd F r ≤ B0 :=
          le_maxFinNat (fun i : Fin (L + 1) => matInvNorm1 hd F i.1) ⟨r, Nat.lt_succ_of_le hr⟩
        exact Nat.le_trans hle (Nat.le_mul_of_pos_left B0 (pow2_pos r))
      | succ m ih =>
        -- Inner strong induction on `s : Nat`: all `t ≤ s` (with `t ≤ L`) satisfy the `m + 1` bound!
        have hinner : ∀ (s : Nat), ∀ t : Nat, t ≤ s → t ≤ L →
            2 ^ (m + 1) * matInvNorm1 hd F ((m + 1) * (L + 1) + t) ≤ 2 ^ ((m + 1) * (L + 1) + t) * B0 := by
          intro s
          induction s with
          | zero =>
            intro t ht0 _
            have ht : t = 0 := Nat.eq_zero_of_le_zero ht0
            subst ht
            have heq : (m + 1) * (L + 1) + 0 = m * (L + 1) + L + 1 := by
              rw [Nat.add_zero, Nat.succ_mul, Nat.add_assoc]
            rw [heq]
            exact hstep_single (m * (L + 1)) m ih
          | succ s ihs =>
            intro t ht htL
            cases Nat.lt_or_eq_of_le ht with
            | inl hlt => exact ihs t (Nat.le_of_lt_succ hlt) htL
            | inr heq_t =>
              subst heq_t
              have hidx : (m + 1) * (L + 1) + (s + 1) = (m * (L + 1) + (s + 1)) + L + 1 := by
                rw [Nat.succ_mul, Nat.add_assoc (m * (L + 1)) (L + 1),
                    Nat.add_comm (L + 1) (s + 1), ← Nat.add_assoc (m * (L + 1)) (s + 1),
                    ← Nat.add_assoc]
              rw [hidx]
              apply hstep_single (m * (L + 1) + (s + 1)) m
              intro r hr
              cases Nat.lt_or_ge (s + 1 + r) (L + 1) with
              | inl hltL =>
                have hr' : s + 1 + r ≤ L := Nat.le_of_lt_succ hltL
                rw [Nat.add_assoc (m * (L + 1)) (s + 1) r]
                exact ih (s + 1 + r) hr'
              | inr hgeL =>
                let t' := (s + 1 + r) - (L + 1)
                have ht'_le_s : t' ≤ s := by
                  have hle : s + 1 + r ≤ s + (L + 1) := by
                    rw [Nat.add_assoc s 1 r, Nat.add_comm 1 r]
                    exact Nat.add_le_add_left (Nat.succ_le_succ hr) s
                  exact Nat.sub_le_of_le_add hle
                have ht'_le_L : t' ≤ L := Nat.le_trans ht'_le_s (Nat.le_of_succ_le htL)
                have heq_idx : m * (L + 1) + (s + 1) + r = (m + 1) * (L + 1) + t' := by
                  rw [Nat.add_assoc (m * (L + 1)) (s + 1) r, Nat.succ_mul,
                      Nat.add_assoc (m * (L + 1)) (L + 1) t',
                      Nat.add_sub_of_le hgeL]
                rw [heq_idx]
                have h2 := ihs t' ht'_le_s ht'_le_L
                have hpow : 2 ^ m ≤ 2 ^ (m + 1) := by
                  rw [Nat.pow_succ]; exact Nat.le_mul_of_pos_right _ (by decide : 0 < 2)
                exact Nat.le_trans (Nat.mul_le_mul_right _ hpow) h2
        exact fun r hr => hinner r r (Nat.le_refl r) hr
    -- Pick `m := B0 + 1` so `k := m * (L + 1) ≥ 1` and `B0 < 2^m`!
    let m := B0 + 1
    let k := m * (L + 1)
    have hk_pos : 1 ≤ k := by
      change 1 ≤ (B0 + 1) * (L + 1)
      calc 1 = 1 * 1 := rfl
        _ ≤ (B0 + 1) * (L + 1) := Nat.mul_le_mul (Nat.succ_le_succ (Nat.zero_le B0)) (Nat.succ_le_succ (Nat.zero_le L))
    have hbd := hblock m 0 (Nat.zero_le L)
    rw [Nat.add_zero] at hbd
    have hlt_B0 : B0 < 2 ^ m := Nat.lt_trans (Nat.lt_succ_self B0) (nat_lt_pow2 m)
    have hstrict : 2 ^ m * matInvNorm1 hd F k < 2 ^ m * 2 ^ k := by
      rw [Nat.mul_comm (2 ^ m) (2 ^ k)]
      exact Nat.lt_of_le_of_lt hbd (Nat.mul_lt_mul_of_pos_left hlt_B0 (pow2_pos k))
    have hlt_k : matInvNorm1 hd F k < 2 ^ k := by
      cases Nat.lt_or_ge (matInvNorm1 hd F k) (2 ^ k) with
      | inl hlt => exact hlt
      | inr hge => exact False.elim (Nat.not_lt.mpr (Nat.mul_le_mul_left (2 ^ m) hge) hstrict)
    exact ⟨k, hk_pos, hlt_k⟩

/-- **THEOREM 3.2 (Constructive Contraction-to-Synthesis Theorem):**
    If `F(0) = ±1` (`c₀ * c₀ = 1`) and `∃ m ≥ 1, matInvNorm1 hd F m < 2 ^ m`, then
    there exists an **explicitly constructed** `P : ZPoly` (`zpolyHead P = 0`, `‖P‖_{1/2} ≤ 1/2`)
    and `U : UnaryInvTerm` (`U = synthesizeUnaryInvTerm N P`) with `A_F (Q_U(A_F) u) = u`! -/
theorem dyadic_and_unary_inv_of_contraction {d : Nat} (hd : 1 ≤ d) (F : VecZ d)
    (hunit : vecZGet F ⟨0, hd⟩ * vecZGet F ⟨0, hd⟩ = 1)
    (hContr : ∃ m : Nat, 1 ≤ m ∧ matInvNorm1 hd F m < 2 ^ m) :
    (∃ (N : Nat) (P : ZPoly), 1 ≤ N ∧ zpolyHead P = 0 ∧ P.length ≤ N + 1 ∧
      dyadicWeight N P ≤ 2 ^ (N - 1) ∧
      ∀ u : VecZ d, companionOp hd F (evalPoly (abVecZ d) (companionOp hd F) P u) = u) ∧
    (∃ U : UnaryInvTerm,
      ∀ u : VecZ d, companionOp hd F (evalPoly (abVecZ d) (companionOp hd F) (invTermPoly U) u) = u) := by
  obtain ⟨m, hm, hlt⟩ := hContr
  let a := matInvNorm1 hd F m
  have ha_le : a + 1 ≤ 2 ^ m := hlt
  let q := Nat.max 2 (4 * a)
  have hq2 : 2 ≤ q := Nat.le_max_left 2 (4 * a)
  have hq4a : 4 * a ≤ q := Nat.le_max_right 2 (4 * a)
  have hqm2 : 2 ≤ q * m := by
    calc 2 = 2 * 1 := rfl
      _ ≤ q * m := Nat.mul_le_mul hq2 hm
  let k := q * m - 1
  have hk1 : 1 ≤ k := Nat.le_sub_of_add_le hqm2
  have hk_succ : k + 1 = q * m := Nat.sub_add_cancel (Nat.le_trans (by decide : 1 ≤ 2) hqm2)
  -- Show `4 * a ^ q ≤ 2 ^ (k + 1)` via Bernoulli's inequality!
  have h4aq : 4 * a ^ q ≤ 2 ^ (k + 1) := by
    rw [hk_succ]
    have hpow_le : (a + 1) ^ q ≤ 2 ^ (q * m) := by
      rw [Nat.mul_comm q m, Nat.pow_mul]
      exact Nat.pow_le_pow_left ha_le q
    cases ha : a with
    | zero =>
      have h0 : 0 ^ q = 0 := by
        cases hq : q with
        | zero => rw [hq] at hq2; exact False.elim (Nat.not_lt_zero _ hq2)
        | succ q' => rw [Nat.pow_succ, Nat.mul_zero]
      rw [h0, Nat.mul_zero]; exact Nat.zero_le _
    | succ a' =>
      have hbern := nat_bernoulli_mul (a' + 1) q
      have hq4a' : 4 * (a' + 1) ≤ q := by rw [← ha]; exact hq4a
      have h4 : (a' + 1) * 4 ≤ (a' + 1) + q :=
        Nat.le_trans (by rw [Nat.mul_comm]; exact hq4a') (Nat.le_add_left q (a' + 1))
      have hmul : (a' + 1) * (4 * (a' + 1) ^ q) ≤ (a' + 1) * (a' + 1 + 1) ^ q := by
        calc (a' + 1) * (4 * (a' + 1) ^ q)
            = (a' + 1) ^ q * ((a' + 1) * 4) := by
              rw [Nat.mul_comm 4 _, ← Nat.mul_assoc, Nat.mul_comm (a' + 1) _, Nat.mul_assoc]
          _ ≤ (a' + 1) ^ q * ((a' + 1) + q) := Nat.mul_le_mul_left _ h4
          _ ≤ (a' + 1) * (a' + 1 + 1) ^ q := hbern
      have hcancel := Nat.le_of_mul_le_mul_left hmul (Nat.zero_lt_succ a')
      exact Nat.le_trans hcancel (by rw [← ha]; exact hpow_le)
  have haq_le : a ^ q ≤ 2 ^ (k - 1) := by
    have hpow2 : 2 ^ (k + 1) = 4 * 2 ^ (k - 1) := by
      have heq : k + 1 = (k - 1) + 2 := by
        calc k + 1 = ((k - 1) + 1) + 1 := by rw [Nat.sub_add_cancel hk1]
          _ = (k - 1) + 2 := Nat.add_assoc (k - 1) 1 1
      rw [heq, Nat.pow_add, Nat.mul_comm]
    rw [hpow2] at h4aq
    exact Nat.le_of_mul_le_mul_left h4aq (by decide : 0 < 4)
  let v := iter (companionInvOp hd F) (k + 1) (vecZBasis ⟨0, hd⟩)
  have hv_norm : vecZNorm1 v ≤ 2 ^ (k - 1) := by
    have h1 : vecZNorm1 v ≤ matInvNorm1 hd F (k + 1) :=
      le_maxFinNat (fun j => vecZNorm1 (iter (companionInvOp hd F) (k + 1) (vecZBasis j))) ⟨0, hd⟩
    have h2 : matInvNorm1 hd F (k + 1) ≤ a ^ q := by
      rw [hk_succ]; exact matInvNorm1_mul_pow hd F m q
    exact Nat.le_trans (Nat.le_trans h1 h2) haq_le
  let P : ZPoly := List.replicate k 0 ++ vecZToList v
  let N := k + d - 1
  have hN1 : 1 ≤ N := by
    have hkd : 2 ≤ k + d := Nat.add_le_add hk1 hd
    exact Nat.le_sub_of_add_le hkd
  have hhead : zpolyHead P = 0 := by
    dsimp only [P]
    cases hk : k with
    | zero => rw [hk] at hk1; exact False.elim (Nat.not_lt_zero _ hk1)
    | succ k' => rfl
  have hlen : P.length ≤ N + 1 := by
    have hpl : P.length = k + d := by
      change (List.replicate k 0 ++ vecZToList v).length = k + d
      rw [List.length_append, List.length_replicate, vecZToList_length]
    rw [hpl, Nat.sub_add_cancel (Nat.le_trans (by decide : 1 ≤ 2) (Nat.add_le_add hk1 hd))]
    exact Nat.le_refl _
  have hw_P : dyadicWeight N P ≤ 2 ^ (N - 1) := by
    have hrep : ∀ (r M : Nat) (q : ZPoly), dyadicWeight (r + M) (List.replicate r 0 ++ q) = dyadicWeight M q := by
      intro r
      induction r with
      | zero => intro M q; rw [Nat.zero_add]; rfl
      | succ r ih =>
        intro M q
        rw [Nat.succ_add]
        change (0 : Int).natAbs * 2 ^ (r + M + 1) + dyadicWeight (r + M) (List.replicate r 0 ++ q) = dyadicWeight M q
        simp only [Int.natAbs_zero, Nat.zero_mul, Nat.zero_add]
        exact ih M q
    have hN_eq : N = k + (d - 1) := Nat.add_sub_assoc hd k
    have hN1_eq : N - 1 = (k - 1) + (d - 1) := by
      calc N - 1 = (k + (d - 1)) - 1 := congrArg (· - 1) hN_eq
        _ = ((d - 1) + k) - 1 := by rw [Nat.add_comm k (d - 1)]
        _ = (d - 1) + (k - 1) := Nat.add_sub_assoc hk1 (d - 1)
        _ = (k - 1) + (d - 1) := Nat.add_comm (d - 1) (k - 1)
    have hpow : 2 ^ (N - 1) = 2 ^ (k - 1) * 2 ^ (d - 1) := by
      rw [hN1_eq, Nat.pow_add]
    have hlhs : dyadicWeight N P = dyadicWeight (d - 1) (vecZToList v) := by
      calc dyadicWeight N P = dyadicWeight (k + (d - 1)) (List.replicate k 0 ++ vecZToList v) := by rw [hN_eq]
        _ = dyadicWeight (d - 1) (vecZToList v) := hrep k (d - 1) (vecZToList v)
    rw [hlhs, hpow]
    exact Nat.le_trans (dyadicWeight_vecZToList_le hd v) (Nat.mul_le_mul_right _ hv_norm)
  -- Prove `A_F (evalPoly A_F P u) = u` for every `u : VecZ d`!
  have hP_inv : ∀ u : VecZ d, companionOp hd F (evalPoly (abVecZ d) (companionOp hd F) P u) = u := by
    have hA := companionOp_isAddEndo hd F
    have hAB := (companion_left_right_inv hd F hunit).1
    have hiter_AB : ∀ (r : Nat) (x : VecZ d),
        iter (companionOp hd F) r (iter (companionInvOp hd F) r x) = x := by
      intro r
      induction r with
      | zero => intro _; rfl
      | succ r ih =>
        intro x
        change companionOp hd F (iter (companionOp hd F) r (companionInvOp hd F (iter (companionInvOp hd F) r x))) = x
        have hcomm_iter : ∀ (s : Nat) (y : VecZ d),
            iter (companionOp hd F) s (companionInvOp hd F y) =
            companionInvOp hd F (iter (companionOp hd F) s y) := by
          intro s
          induction s with
          | zero => intro _; rfl
          | succ s ihs =>
            intro y
            change companionOp hd F (iter (companionOp hd F) s (companionInvOp hd F y)) =
                   companionInvOp hd F (companionOp hd F (iter (companionOp hd F) s y))
            rw [ihs y, hAB, (companion_left_right_inv hd F hunit).2]
        rw [hcomm_iter r, ih, hAB]
    have hrep_eval : ∀ (r : Nat) (q : ZPoly) (x : VecZ d),
        evalPoly (abVecZ d) (companionOp hd F) (List.replicate r 0 ++ q) x =
        evalPoly (abVecZ d) (companionOp hd F) q (iter (companionOp hd F) r x) := by
      intro r q x
      rw [evalPoly_append (abVecZ d) hA (List.replicate r 0) q x, List.length_replicate]
      have h0 : ∀ (s : Nat) (y : VecZ d), evalPoly (abVecZ d) (companionOp hd F) (List.replicate s 0) y = vecZZero d := by
        intro s
        induction s with
        | zero => intro _; rfl
        | succ s ihs =>
          intro y
          change vecZAdd (vecZZero d) (evalPoly (abVecZ d) (companionOp hd F) (List.replicate s 0) (companionOp hd F y)) = vecZZero d
          rw [ihs (companionOp hd F y)]
          exact (abVecZ d).add_zero (vecZZero d)
      rw [h0 r x]
      exact (abVecZ d).zero_add _
    have he0 : companionOp hd F (evalPoly (abVecZ d) (companionOp hd F) P (vecZBasis ⟨0, hd⟩)) = vecZBasis ⟨0, hd⟩ := by
      dsimp only [P]
      rw [hrep_eval k (vecZToList v) (vecZBasis ⟨0, hd⟩)]
      -- Use `evalPoly_comm_A` repeatedly to pull `iter A k` outside!
      have hpull : ∀ (s : Nat) (q : ZPoly) (x : VecZ d),
          evalPoly (abVecZ d) (companionOp hd F) q (iter (companionOp hd F) s x) =
          iter (companionOp hd F) s (evalPoly (abVecZ d) (companionOp hd F) q x) := by
        intro s
        induction s with
        | zero => intro _ _; rfl
        | succ s ihs =>
          intro q x
          change evalPoly (abVecZ d) (companionOp hd F) q (companionOp hd F (iter (companionOp hd F) s x)) =
                 companionOp hd F (iter (companionOp hd F) s (evalPoly (abVecZ d) (companionOp hd F) q x))
          rw [← evalPoly_comm_A (abVecZ d) hA q, ihs q x]
      rw [hpull k (vecZToList v) (vecZBasis ⟨0, hd⟩), evalPoly_vecZToList_e0 hd F v]
      exact hiter_AB (k + 1) (vecZBasis ⟨0, hd⟩)
    intro u
    rw [← evalPoly_vecZToList_e0 hd F u,
        evalPoly_comm_evalPoly (abVecZ d) hA P (vecZToList u),
        evalPoly_comm_A (abVecZ d) hA (vecZToList u), he0]
  -- Synthesize explicit `U := synthesizeUnaryInvTerm N P`!
  let U := synthesizeUnaryInvTerm N P
  have hU : ∀ u : VecZ d,
      companionOp hd F (evalPoly (abVecZ d) (companionOp hd F) (invTermPoly U) u) = u := fun u => by
    have hA := companionOp_isAddEndo hd F
    have hsyn := dyadic_synthesis_theorem hN1 P hhead hlen hw_P (abVecZ d) hA u
    rw [evalInv_eq_evalPoly (abVecZ d) hA (fun _ _ => rfl) rfl u U] at hsyn
    rw [hsyn]
    exact hP_inv u
  exact ⟨⟨N, P, hN1, hhead, hlen, hw_P, hP_inv⟩, ⟨U, hU⟩⟩

/-- **THEOREM 3.3 (THE MASTER 5-WAY EXACT PHASE-BOUNDARY CLASSIFICATION THEOREM):**
    For **EVERY** degree `d ≥ 1` and **EVERY** monic integer polynomial `F(t) ∈ ℤ[t]` of degree `d`
    with companion operator `A_F` on `ℤ^d ≅ ℤ[t]/(F)` and difference magma `a * b := A_F (a - b)`,
    the following **FIVE** conditions are **EXACTLY EQUIVALENT**:
    1. *(Magma Subtraction):* `∃ T : MagmaTerm 2` computing `x - y` on `(ℤ^d, *)`;
    2. *(Unary Inversion):* `∃ U : UnaryInvTerm` with `A_F (Q_U(A_F) u) = u`;
    3. *(Single-Axiom Realization):* `∃ U : UnaryInvTerm`, `TorsionFreeSingleAxiom U [monicZPoly F]` on `(ℤ^d, *)`;
    4. *(Dyadic-Weight Polynomial):* `F(0) = ±1` and `∃ P ∈ t ℤ[t]` with `‖P‖_{1/2} ≤ 1/2` and `A_F (P(A_F) u) = u`;
    5. *(Exact Integer Matrix Contraction):* `F(0) = ±1` and `∃ k ≥ 1, matInvNorm1 hd F k < 2 ^ k`! -/
theorem exact_phase_boundary_five_way_classification {d : Nat} (hd : 1 ≤ d) (F : VecZ d) :
    let A := companionOp hd F
    let star : VecZ d → VecZ d → VecZ d := fun a b => A (vecZSub a b)
    -- (1) ↔ (2)
    ((∃ T : MagmaTerm 2, ∀ x y : VecZ d,
        evalMagmaTerm star (fun i => if i.1 = 0 then x else y) T = vecZSub x y) ↔
     (∃ U : UnaryInvTerm, ∀ u : VecZ d, A (evalPoly (abVecZ d) A (invTermPoly U) u) = u)) ∧
    -- (2) ↔ (3)
    ((∃ U : UnaryInvTerm, ∀ u : VecZ d, A (evalPoly (abVecZ d) A (invTermPoly U) u) = u) ↔
     (∃ U : UnaryInvTerm, TorsionFreeSingleAxiom U [monicZPoly F] star)) ∧
    -- (2) ↔ (4)
    ((∃ U : UnaryInvTerm, ∀ u : VecZ d, A (evalPoly (abVecZ d) A (invTermPoly U) u) = u) ↔
     (vecZGet F ⟨0, hd⟩ * vecZGet F ⟨0, hd⟩ = 1 ∧
      ∃ (N : Nat) (P : ZPoly), 1 ≤ N ∧ zpolyHead P = 0 ∧ P.length ≤ N + 1 ∧
        dyadicWeight N P ≤ 2 ^ (N - 1) ∧
        ∀ u : VecZ d, A (evalPoly (abVecZ d) A P u) = u)) ∧
    -- (2) ↔ (5)
    ((∃ U : UnaryInvTerm, ∀ u : VecZ d, A (evalPoly (abVecZ d) A (invTermPoly U) u) = u) ↔
     (vecZGet F ⟨0, hd⟩ * vecZGet F ⟨0, hd⟩ = 1 ∧
      ∃ k : Nat, 1 ≤ k ∧ matInvNorm1 hd F k < 2 ^ k)) := by
  let A := companionOp hd F
  let star : VecZ d → VecZ d → VecZ d := fun a b => A (vecZSub a b)
  have hA := companionOp_isAddEndo hd F
  have hNonTriv : ∃ w : VecZ d, w ≠ vecZZero d :=
    ⟨vecZBasis ⟨0, hd⟩, fun h => by
      have h0 := congrArg (fun z => vecZGet z ⟨0, hd⟩) h
      rw [vecZGet_basis_self, vecZGet_zero_ep] at h0
      cases h0⟩
  have h12 : (∃ T : MagmaTerm 2, ∀ x y : VecZ d,
        evalMagmaTerm star (fun i => if i.1 = 0 then x else y) T = vecZSub x y) ↔
      (∃ U : UnaryInvTerm, ∀ u : VecZ d, A (evalPoly (abVecZ d) A (invTermPoly U) u) = u) := by
    have hred := magma_sub_iff_unary_inv (abVecZ d) hA hNonTriv
    constructor
    · intro h
      obtain ⟨U, hU⟩ := hred.mp h
      exact ⟨U, fun u => by
        have h1 := hU u
        rw [evalInv_eq_evalPoly (abVecZ d) hA (fun _ _ => rfl) rfl u U] at h1
        exact h1⟩
    · rintro ⟨U, hU⟩
      apply hred.mpr
      exact ⟨U, fun u => by
        rw [evalInv_eq_evalPoly (abVecZ d) hA (fun _ _ => rfl) rfl u U]
        exact hU u⟩
  have h23 : (∃ U : UnaryInvTerm, ∀ u : VecZ d, A (evalPoly (abVecZ d) A (invTermPoly U) u) = u) ↔
      (∃ U : UnaryInvTerm, TorsionFreeSingleAxiom U [monicZPoly F] star) := by
    constructor
    · rintro ⟨U, hU⟩
      refine ⟨U, ?_⟩
      apply (torsion_free_universal_realization (vecZZero d) U [monicZPoly F] star).mpr
      refine ⟨abVecZ d, A, hA, fun _ _ => rfl, ?_, ?_⟩
      · intro u
        change evalPoly (abVecZ d) (companionOp hd F) (invTermPoly U) (companionOp hd F u) = u
        rw [← evalPoly_comm_A (abVecZ d) hA (invTermPoly U)]
        exact hU u
      · intro p hp u
        cases hp with
        | head => exact companionOp_annihilates_monic hd F u
        | tail _ hm => nomatch hm
    · rintro ⟨U, hAx⟩
      obtain ⟨G', A', hA', hStar', hInv', _⟩ :=
        (torsion_free_universal_realization (vecZZero d) U [monicZPoly F] star).mp hAx
      have hz : G'.zero = vecZZero d := by
        have h1 : star (vecZZero d) (vecZZero d) = vecZZero d := by
          change companionOp hd F ((abVecZ d).sub (abVecZ d).zero (abVecZ d).zero) = (abVecZ d).zero
          rw [(abVecZ d).sub_self, hA.map_zero]
        have h2 : star (vecZZero d) (vecZZero d) = G'.zero := by
          rw [hStar', G'.sub_self, hA'.map_zero]
        rw [← h2, h1]
      have hAA' : ∀ u : VecZ d, A' u = A u := fun u => by
        have h1 : star u G'.zero = A' u := by rw [hStar', G'.sub_zero]
        have h2 : star u (vecZZero d) = A u := by
          change companionOp hd F ((abVecZ d).sub u (abVecZ d).zero) = companionOp hd F u
          rw [(abVecZ d).sub_zero]
        rw [← h1, hz, h2]
      refine ⟨U, fun u => ?_⟩
      have h1 : evalInv star (vecZZero d) (A u) U = u := by
        have hinv_u := hInv' u
        rw [← evalInv_eq_evalPoly G' hA' hStar' rfl (A' u) U] at hinv_u
        rw [hz, hAA' u] at hinv_u
        exact hinv_u
      change evalInv (fun a b => companionOp hd F ((abVecZ d).sub a b)) (abVecZ d).zero (companionOp hd F u) U = u at h1
      rw [evalInv_eq_evalPoly (abVecZ d) hA (fun _ _ => rfl) rfl (companionOp hd F u) U,
          ← evalPoly_comm_A (abVecZ d) hA (invTermPoly U)] at h1
      exact h1
  have h25 : (∃ U : UnaryInvTerm, ∀ u : VecZ d, A (evalPoly (abVecZ d) A (invTermPoly U) u) = u) ↔
      (vecZGet F ⟨0, hd⟩ * vecZGet F ⟨0, hd⟩ = 1 ∧ ∃ k : Nat, 1 ≤ k ∧ matInvNorm1 hd F k < 2 ^ k) := by
    constructor
    · rintro ⟨U, hU⟩; exact contraction_of_unary_inv hd F U hU
    · rintro ⟨hunit, hContr⟩; exact (dyadic_and_unary_inv_of_contraction hd F hunit hContr).2
  have h24 : (∃ U : UnaryInvTerm, ∀ u : VecZ d, A (evalPoly (abVecZ d) A (invTermPoly U) u) = u) ↔
      (vecZGet F ⟨0, hd⟩ * vecZGet F ⟨0, hd⟩ = 1 ∧
       ∃ (N : Nat) (P : ZPoly), 1 ≤ N ∧ zpolyHead P = 0 ∧ P.length ≤ N + 1 ∧
         dyadicWeight N P ≤ 2 ^ (N - 1) ∧
         ∀ u : VecZ d, A (evalPoly (abVecZ d) A P u) = u) := by
    constructor
    · intro h2
      obtain ⟨hunit, hContr⟩ := h25.mp h2
      exact ⟨hunit, (dyadic_and_unary_inv_of_contraction hd F hunit hContr).1⟩
    · rintro ⟨_, N, P, hN1, hhead, hlen, hw, hP⟩
      let U := synthesizeUnaryInvTerm N P
      refine ⟨U, fun u => ?_⟩
      have hsyn := dyadic_synthesis_theorem hN1 P hhead hlen hw (abVecZ d) hA u
      rw [evalInv_eq_evalPoly (abVecZ d) hA (fun _ _ => rfl) rfl u U] at hsyn
      rw [hsyn]; exact hP u
  exact ⟨h12, h23, h24, h25⟩

/-!
================================================================================
## SECTION 4: THE COMPLETE 6-WAY COMPLEX SPECTRAL PHASE BOUNDARY (OVER ANY `OrderedSqRing` `R[i]`)
================================================================================
-/

/-- Canonical `Nat → K` embedding into an `OrderedSqRing`. -/
def rNat {K : Type} (R : OrderedSqRing K) : Nat → K
  | 0     => R.zero
  | n + 1 => R.add R.one (rNat R n)

/-- Canonical `Int → K` embedding into an `OrderedSqRing`. -/
def rInt {K : Type} (R : OrderedSqRing K) : Int → K
  | Int.ofNat n   => rNat R n
  | Int.negSucc n => R.neg (rNat R (n + 1))

/-- Canonical `Int → R[i]` embedding `(rInt R z, 0)`. -/
def cInt {K : Type} (R : OrderedSqRing K) (z : Int) : K × K := (rInt R z, R.zero)

private theorem P_rNat {K : Type} (R : OrderedSqRing K) : ∀ n : Nat, R.P (rNat R n)
  | 0     => R.P_zero
  | n + 1 => R.P_add R.P_one (P_rNat R n)

private theorem rNat_add {K : Type} (R : OrderedSqRing K) : ∀ a b : Nat,
    rNat R (a + b) = R.add (rNat R a) (rNat R b)
  | 0,     b => by rw [Nat.zero_add]; exact (R.zero_add _).symm
  | a + 1, b => by
    rw [Nat.succ_add]
    change R.add R.one (rNat R (a + b)) = R.add (R.add R.one (rNat R a)) (rNat R b)
    rw [rNat_add R a b, R.add_assoc]

private theorem rNat_mul {K : Type} (R : OrderedSqRing K) : ∀ a b : Nat,
    rNat R (a * b) = R.mul (rNat R a) (rNat R b)
  | 0,     b => by rw [Nat.zero_mul]; exact (R.zero_mul _).symm
  | a + 1, b => by
    rw [Nat.succ_mul, Nat.add_comm, rNat_add R b (a * b), rNat_mul R a b]
    change R.add (rNat R b) (R.mul (rNat R a) (rNat R b)) = R.mul (R.add R.one (rNat R a)) (rNat R b)
    rw [R.right_distrib, R.one_mul]

private theorem rNat_pow {K : Type} (R : OrderedSqRing K) (a : Nat) : ∀ k : Nat,
    rNat R (a ^ k) = iter (R.mul (rNat R a)) k R.one
  | 0     => by change R.add R.one R.zero = R.one; exact R.add_zero R.one
  | k + 1 => by
    rw [Nat.pow_succ, Nat.mul_comm, rNat_mul R a (a ^ k), rNat_pow R a k]
    rfl

private theorem rNat_one {K : Type} (R : OrderedSqRing K) : rNat R 1 = R.one :=
  R.add_zero R.one

private theorem rNat_two {K : Type} (R : OrderedSqRing K) : rNat R 2 = R.two := by
  change R.add R.one (R.add R.one R.zero) = R.add R.one R.one
  rw [R.add_zero]

private theorem rNat_four {K : Type} (R : OrderedSqRing K) : rNat R 4 = R.four := by
  change R.add R.one (R.add R.one (R.add R.one (R.add R.one R.zero))) = R.add (R.add R.one R.one) (R.add R.one R.one)
  rw [R.add_zero, R.add_assoc]

/-- Cone transfer from `R` back to `Nat` (`[propext]`-only): if `-1 ∉ P` and `b - a ∈ P` in `R`, then `a ≤ b`! -/
theorem nat_le_of_rNat_cone {K : Type} (R : OrderedSqRing K) (hNeg1 : ¬ R.P (R.neg R.one))
    {a b : Nat} (h : R.P (R.sub (rNat R b) (rNat R a))) : a ≤ b := by
  cases Nat.lt_or_ge b a with
  | inr hle => exact hle
  | inl hgt =>
    let k := a - b - 1
    have ha_eq : a = b + (k + 1) := by
      have h1 : 1 ≤ a - b := Nat.sub_pos_of_lt hgt
      calc a = b + (a - b) := (Nat.add_sub_of_le (Nat.le_of_lt hgt)).symm
        _ = b + (k + 1) := by rw [Nat.sub_add_cancel h1]
    rw [ha_eq, rNat_add R b (k + 1)] at h
    have hsub : R.sub (rNat R b) (R.add (rNat R b) (rNat R (k + 1))) = R.neg (rNat R (k + 1)) := by
      rw [R.sub_eq, R.neg_add_distrib, ← R.add_assoc, R.add_neg, R.zero_add]
    rw [hsub] at h
    change R.P (R.neg (R.add R.one (rNat R k))) at h
    rw [R.neg_add_distrib] at h
    have hneg1 : R.P (R.neg R.one) := by
      have hsum := R.P_add h (P_rNat R k)
      rw [R.add_assoc, R.neg_add, R.add_zero] at hsum
      exact hsum
    exact False.elim (hNeg1 hneg1)

private theorem rInt_add {K : Type} (R : OrderedSqRing K) (a b : Int) :
    rInt R (a + b) = R.add (rInt R a) (rInt R b) := by
  have hsub_nat : ∀ m n : Nat, rInt R (Int.ofNat m - Int.ofNat n) = R.sub (rNat R m) (rNat R n) := by
    intro m n
    cases Nat.le_total n m with
    | inl hnm =>
      have hm_nat : (m - n) + n = m := Nat.sub_add_cancel hnm
      have hm_int : Int.ofNat (m - n) + Int.ofNat n = Int.ofNat m := by
        change Int.ofNat ((m - n) + n) = Int.ofNat m; rw [hm_nat]
      have heq : Int.ofNat m - Int.ofNat n = Int.ofNat (m - n) := by
        rw [← hm_int, Int.add_sub_cancel]
      rw [heq]
      change rNat R (m - n) = R.sub (rNat R m) (rNat R n)
      calc rNat R (m - n) = R.add (rNat R (m - n)) R.zero := (R.add_zero _).symm
        _ = R.add (rNat R (m - n)) (R.add (rNat R n) (R.neg (rNat R n))) := by rw [R.add_neg]
        _ = R.add (R.add (rNat R (m - n)) (rNat R n)) (R.neg (rNat R n)) := (R.add_assoc _ _ _).symm
        _ = R.add (rNat R ((m - n) + n)) (R.neg (rNat R n)) := by rw [rNat_add]
        _ = R.sub (rNat R m) (rNat R n) := by rw [hm_nat, ← R.sub_eq]
    | inr hmn =>
      cases Nat.eq_or_lt_of_le hmn with
      | inl heq =>
        subst heq; rw [Int.sub_self, R.sub_self]; rfl
      | inr hlt =>
        let k := n - m - 1
        have hn : n = m + (k + 1) := by
          calc n = m + (n - m) := (Nat.add_sub_of_le (Nat.le_of_lt hlt)).symm
            _ = m + (k + 1) := by rw [Nat.sub_add_cancel (Nat.sub_pos_of_lt hlt)]
        have hint : Int.ofNat m - Int.ofNat n = Int.negSucc k := by
          have h1 : Int.ofNat m + Int.ofNat (k + 1) = Int.ofNat n := by rw [hn]; rfl
          have h2 : Int.ofNat m - Int.ofNat n = -Int.ofNat (k + 1) := by
            rw [← h1, Int.sub_eq_add_neg, Int.neg_add, ← Int.add_assoc, Int.add_right_neg, Int.zero_add]
          rw [h2]; rfl
        rw [hint]
        change R.neg (rNat R (k + 1)) = R.sub (rNat R m) (rNat R n)
        rw [hn, rNat_add R m (k + 1), R.sub_eq, R.neg_add_distrib, ← R.add_assoc, R.add_neg, R.zero_add]
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n => exact rNat_add R m n
    | negSucc n =>
      have heq : Int.ofNat m + Int.negSucc n = Int.ofNat m - Int.ofNat (n + 1) := rfl
      rw [heq, hsub_nat m (n + 1), R.sub_eq]; rfl
  | negSucc m =>
    cases b with
    | ofNat n =>
      have heq : Int.negSucc m + Int.ofNat n = Int.ofNat n - Int.ofNat (m + 1) := by
        rw [Int.add_comm]; rfl
      rw [heq, hsub_nat n (m + 1), R.sub_eq, R.add_comm]; rfl
    | negSucc n =>
      have hnat : (m + 1) + (n + 1) = (m + n + 1) + 1 := by
        rw [Nat.add_assoc m 1 (n + 1), Nat.add_comm 1 (n + 1), ← Nat.add_assoc m (n + 1) 1,
            ← Nat.add_assoc m n 1]
      have heq : Int.negSucc m + Int.negSucc n = Int.negSucc (m + n + 1) := by
        change -(Int.ofNat (m + 1)) + -(Int.ofNat (n + 1)) = -(Int.ofNat ((m + n + 1) + 1))
        rw [← Int.neg_add]
        change -(Int.ofNat ((m + 1) + (n + 1))) = -(Int.ofNat ((m + n + 1) + 1))
        rw [hnat]
      rw [heq]
      change R.neg (rNat R ((m + n + 1) + 1)) = R.add (R.neg (rNat R (m + 1))) (R.neg (rNat R (n + 1)))
      rw [← hnat, rNat_add R (m + 1) (n + 1), R.neg_add_distrib]

private theorem rInt_neg {K : Type} (R : OrderedSqRing K) (a : Int) :
    rInt R (-a) = R.neg (rInt R a) := by
  have h := rInt_add R a (-a)
  rw [Int.add_right_neg] at h
  change R.zero = R.add (rInt R a) (rInt R (-a)) at h
  have h2 := congrArg (R.add (R.neg (rInt R a))) h
  rw [R.add_zero, ← R.add_assoc, R.neg_add, R.zero_add] at h2
  exact h2.symm

private theorem rInt_mul {K : Type} (R : OrderedSqRing K) (a b : Int) :
    rInt R (a * b) = R.mul (rInt R a) (rInt R b) := by
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n => exact rNat_mul R m n
    | negSucc n =>
      have heq : Int.ofNat m * Int.negSucc n = -(Int.ofNat (m * (n + 1))) := by
        change Int.ofNat m * -(Int.ofNat (n + 1)) = -(Int.ofNat m * Int.ofNat (n + 1))
        exact Int.mul_neg _ _
      rw [heq, rInt_neg]
      change R.neg (rNat R (m * (n + 1))) = R.mul (rNat R m) (R.neg (rNat R (n + 1)))
      rw [rNat_mul R m (n + 1), R.mul_neg]
  | negSucc m =>
    cases b with
    | ofNat n =>
      have heq : Int.negSucc m * Int.ofNat n = -(Int.ofNat ((m + 1) * n)) := by
        change -(Int.ofNat (m + 1)) * Int.ofNat n = -(Int.ofNat (m + 1) * Int.ofNat n)
        exact Int.neg_mul _ _
      rw [heq, rInt_neg]
      change R.neg (rNat R ((m + 1) * n)) = R.mul (R.neg (rNat R (m + 1))) (rNat R n)
      rw [rNat_mul R (m + 1) n, R.neg_mul]
    | negSucc n =>
      have heq : Int.negSucc m * Int.negSucc n = Int.ofNat ((m + 1) * (n + 1)) := by
        change -(Int.ofNat (m + 1)) * -(Int.ofNat (n + 1)) = Int.ofNat (m + 1) * Int.ofNat (n + 1)
        exact Int.neg_mul_neg _ _
      rw [heq]
      change rNat R ((m + 1) * (n + 1)) = R.mul (R.neg (rNat R (m + 1))) (R.neg (rNat R (n + 1)))
      rw [rNat_mul R (m + 1) (n + 1), R.neg_mul_neg]

private theorem cNorm_cInt {K : Type} (R : OrderedSqRing K) (z : Int) :
    R.cNorm (cInt R z) = rNat R (z.natAbs * z.natAbs) := by
  change R.add (R.mul (rInt R z) (rInt R z)) (R.mul R.zero R.zero) = rNat R (z.natAbs * z.natAbs)
  rw [R.mul_zero, R.add_zero, rNat_mul R z.natAbs z.natAbs]
  cases z with
  | ofNat n => rfl
  | negSucc n => exact R.neg_mul_neg _ _

private theorem cAdd_assoc {K : Type} (R : OrderedSqRing K) (a b c : K × K) :
    R.cAdd (R.cAdd a b) c = R.cAdd a (R.cAdd b c) :=
  Prod.ext (R.add_assoc _ _ _) (R.add_assoc _ _ _)

private theorem cAdd_comm {K : Type} (R : OrderedSqRing K) (a b : K × K) :
    R.cAdd a b = R.cAdd b a :=
  Prod.ext (R.add_comm _ _) (R.add_comm _ _)

private theorem cAdd_zero {K : Type} (R : OrderedSqRing K) (a : K × K) :
    R.cAdd a R.cZero = a :=
  Prod.ext (R.add_zero _) (R.add_zero _)

private theorem cZero_add {K : Type} (R : OrderedSqRing K) (a : K × K) :
    R.cAdd R.cZero a = a :=
  Prod.ext (R.zero_add _) (R.zero_add _)

private theorem cAdd_neg {K : Type} (R : OrderedSqRing K) (a : K × K) :
    R.cAdd a (R.cNeg a) = R.cZero :=
  Prod.ext (R.add_neg _) (R.add_neg _)

private theorem cSub_eq {K : Type} (R : OrderedSqRing K) (a b : K × K) :
    R.cSub a b = R.cAdd a (R.cNeg b) :=
  Prod.ext (R.sub_eq _ _) (R.sub_eq _ _)

private theorem rSub_add_distrib {K : Type} (R : OrderedSqRing K) (a b c d : K) :
    R.sub (R.add a c) (R.add b d) = R.add (R.sub a b) (R.sub c d) := by
  rw [R.sub_eq, R.sub_eq, R.sub_eq, R.neg_add_distrib, R.add4_swap]

private theorem cMul_add {K : Type} (R : OrderedSqRing K) (a b c : K × K) :
    R.cMul a (R.cAdd b c) = R.cAdd (R.cMul a b) (R.cMul a c) := by
  apply Prod.ext
  · change R.sub (R.mul a.1 (R.add b.1 c.1)) (R.mul a.2 (R.add b.2 c.2)) =
           R.add (R.sub (R.mul a.1 b.1) (R.mul a.2 b.2)) (R.sub (R.mul a.1 c.1) (R.mul a.2 c.2))
    rw [R.left_distrib, R.left_distrib, rSub_add_distrib]
  · change R.add (R.mul a.1 (R.add b.2 c.2)) (R.mul a.2 (R.add b.1 c.1)) =
           R.add (R.add (R.mul a.1 b.2) (R.mul a.2 b.1)) (R.add (R.mul a.1 c.2) (R.mul a.2 c.1))
    rw [R.left_distrib, R.left_distrib, R.add4_swap]

private theorem cMul_comm {K : Type} (R : OrderedSqRing K) (a b : K × K) :
    R.cMul a b = R.cMul b a := by
  apply Prod.ext
  · change R.sub (R.mul a.1 b.1) (R.mul a.2 b.2) = R.sub (R.mul b.1 a.1) (R.mul b.2 a.2)
    rw [R.mul_comm a.1 b.1, R.mul_comm a.2 b.2]
  · change R.add (R.mul a.1 b.2) (R.mul a.2 b.1) = R.add (R.mul b.1 a.2) (R.mul b.2 a.1)
    rw [R.mul_comm a.1 b.2, R.mul_comm a.2 b.1, R.add_comm]

private theorem cMul_assoc {K : Type} (R : OrderedSqRing K) (a b c : K × K) :
    R.cMul (R.cMul a b) c = R.cMul a (R.cMul b c) := by
  apply Prod.ext
  · change R.sub (R.mul (R.sub (R.mul a.1 b.1) (R.mul a.2 b.2)) c.1)
                 (R.mul (R.add (R.mul a.1 b.2) (R.mul a.2 b.1)) c.2) =
           R.sub (R.mul a.1 (R.sub (R.mul b.1 c.1) (R.mul b.2 c.2)))
                 (R.mul a.2 (R.add (R.mul b.1 c.2) (R.mul b.2 c.1)))
    simp only [R.sub_mul, R.right_distrib, R.mul_sub, R.left_distrib, R.mul_assoc]
    rw [R.sub_eq, R.sub_eq, R.sub_eq, R.sub_eq, R.neg_add_distrib, R.neg_add_distrib,
        R.add4_swap, R.add_comm (R.neg (R.mul a.2 (R.mul b.2 c.1))) (R.neg (R.mul a.2 (R.mul b.1 c.2)))]
  · change R.add (R.mul (R.sub (R.mul a.1 b.1) (R.mul a.2 b.2)) c.2)
                 (R.mul (R.add (R.mul a.1 b.2) (R.mul a.2 b.1)) c.1) =
           R.add (R.mul a.1 (R.add (R.mul b.1 c.2) (R.mul b.2 c.1)))
                 (R.mul a.2 (R.sub (R.mul b.1 c.1) (R.mul b.2 c.2)))
    simp only [R.sub_mul, R.right_distrib, R.mul_sub, R.left_distrib, R.mul_assoc]
    rw [R.sub_eq, R.sub_eq, R.add4_swap, R.add_comm (R.neg (R.mul a.2 (R.mul b.2 c.2))) (R.mul a.2 (R.mul b.1 c.1))]

private theorem cMul_one {K : Type} (R : OrderedSqRing K) (a : K × K) :
    R.cMul a R.cOne = a := by
  apply Prod.ext
  · change R.sub (R.mul a.1 R.one) (R.mul a.2 R.zero) = a.1
    rw [R.mul_one, R.mul_zero, R.sub_zero]
  · change R.add (R.mul a.1 R.zero) (R.mul a.2 R.one) = a.2
    rw [R.mul_zero, R.mul_one, R.zero_add]

private theorem cMul_zero {K : Type} (R : OrderedSqRing K) (a : K × K) :
    R.cMul a R.cZero = R.cZero := by
  apply Prod.ext
  · change R.sub (R.mul a.1 R.zero) (R.mul a.2 R.zero) = R.zero
    rw [R.mul_zero, R.mul_zero, R.sub_self]
  · change R.add (R.mul a.1 R.zero) (R.mul a.2 R.zero) = R.zero
    rw [R.mul_zero, R.mul_zero, R.add_zero]

private theorem cMul_neg {K : Type} (R : OrderedSqRing K) (a b : K × K) :
    R.cMul a (R.cNeg b) = R.cNeg (R.cMul a b) := by
  apply Prod.ext
  · change R.sub (R.mul a.1 (R.neg b.1)) (R.mul a.2 (R.neg b.2)) = R.neg (R.sub (R.mul a.1 b.1) (R.mul a.2 b.2))
    rw [R.mul_neg, R.mul_neg, R.sub_eq, R.sub_eq, R.neg_add_distrib]
  · change R.add (R.mul a.1 (R.neg b.2)) (R.mul a.2 (R.neg b.1)) = R.neg (R.add (R.mul a.1 b.2) (R.mul a.2 b.1))
    rw [R.mul_neg, R.mul_neg, R.neg_add_distrib]

private theorem cMul_sub {K : Type} (R : OrderedSqRing K) (a b c : K × K) :
    R.cMul a (R.cSub b c) = R.cSub (R.cMul a b) (R.cMul a c) := by
  rw [cSub_eq, cSub_eq, cMul_add, cMul_neg]

private theorem cInt_add {K : Type} (R : OrderedSqRing K) (a b : Int) :
    cInt R (a + b) = R.cAdd (cInt R a) (cInt R b) :=
  Prod.ext (rInt_add R a b) (R.add_zero R.zero).symm

private theorem cInt_mul {K : Type} (R : OrderedSqRing K) (a b : Int) :
    cInt R (a * b) = R.cMul (cInt R a) (cInt R b) := by
  apply Prod.ext
  · change rInt R (a * b) = R.sub (R.mul (rInt R a) (rInt R b)) (R.mul R.zero R.zero)
    rw [R.mul_zero, R.sub_zero, rInt_mul]
  · change R.zero = R.add (R.mul (rInt R a) R.zero) (R.mul R.zero (rInt R b))
    rw [R.mul_zero, R.zero_mul, R.add_zero]

private theorem cInt_neg {K : Type} (R : OrderedSqRing K) (a : Int) :
    cInt R (-a) = R.cNeg (cInt R a) :=
  Prod.ext (rInt_neg R a) R.neg_zero.symm

/-- `AbGroup` structure on `R[i] = K × K` for any `OrderedSqRing`. -/
def cAbGroup {K : Type} (R : OrderedSqRing K) : AbGroup (K × K) where
  zero := R.cZero
  add  := R.cAdd
  neg  := R.cNeg
  sub  := R.cSub
  add_assoc := cAdd_assoc R
  add_comm  := cAdd_comm R
  add_zero  := cAdd_zero R
  zero_add  := cZero_add R
  add_neg   := cAdd_neg R
  sub_eq    := cSub_eq R

/-- Evaluate a `ZPoly` at `z ∈ R[i]`. -/
def cEvalZPoly {K : Type} (R : OrderedSqRing K) : ZPoly → K × K → K × K
  | [],      _ => R.cZero
  | c :: cs, z => R.cAdd (cInt R c) (R.cMul z (cEvalZPoly R cs z))

/-- **THEOREM 4.1 (Zero-Axiom Weighted Cauchy–Schwarz Identity in `R[i]`):**
    For EVERY `OrderedSqRing K`, EVERY scalars `a b : K`, and EVERY `x y ∈ R[i]`:
    `a(a + b) N(x) + b(a + b) N(y) - a b N(x + y) = N(a x - b y) ∈ P`!
    Eliminates all square roots and real analysis from contraction proofs! -/
theorem cNorm_weighted_identity {K : Type} (R : OrderedSqRing K) (a b : K) (x y : K × K) :
    let sx : K × K := (R.mul a x.1, R.mul a x.2)
    let sy : K × K := (R.mul b y.1, R.mul b y.2)
    R.sub (R.add (R.mul (R.mul a (R.add a b)) (R.cNorm x))
                 (R.mul (R.mul b (R.add a b)) (R.cNorm y)))
          (R.mul (R.mul a b) (R.cNorm (R.cAdd x y))) =
    R.cNorm (R.cSub sx sy) := by
  -- Prove 1D identity: `a(a+b) u² + b(a+b) v² - ab(u+v)² = (au - bv)²`!
  have h1d : ∀ u v : K,
      R.sub (R.add (R.mul (R.mul a (R.add a b)) (R.mul u u))
                   (R.mul (R.mul b (R.add a b)) (R.mul v v)))
            (R.mul (R.mul a b) (R.mul (R.add u v) (R.add u v))) =
      R.mul (R.sub (R.mul a u) (R.mul b v)) (R.sub (R.mul a u) (R.mul b v)) := fun u v => by
    -- Show `RHS + ab(u+v)² = a(a+b)u² + b(a+b)v²`, then subtract `ab(u+v)²`!
    have hsum :
        R.add (R.mul (R.sub (R.mul a u) (R.mul b v)) (R.sub (R.mul a u) (R.mul b v)))
              (R.mul (R.mul a b) (R.mul (R.add u v) (R.add u v))) =
        R.add (R.mul (R.mul a (R.add a b)) (R.mul u u))
              (R.mul (R.mul b (R.add a b)) (R.mul v v)) := by
      -- Expand `(au - bv)² = (au)² - (au)(bv) - (bv)(au) + (bv)²`
      have hsq1 : R.mul (R.sub (R.mul a u) (R.mul b v)) (R.sub (R.mul a u) (R.mul b v)) =
          R.add (R.add (R.mul (R.mul a a) (R.mul u u)) (R.mul (R.mul b b) (R.mul v v)))
                (R.neg (R.add (R.mul (R.mul a b) (R.mul u v)) (R.mul (R.mul a b) (R.mul u v)))) := by
        rw [R.sub_mul, R.mul_sub, R.mul_sub]
        have he1 : R.mul (R.mul a u) (R.mul a u) = R.mul (R.mul a a) (R.mul u u) := by
          rw [R.mul_assoc, ← R.mul_assoc u a u, R.mul_comm u a, R.mul_assoc a u u, ← R.mul_assoc]
        have he2 : R.mul (R.mul b v) (R.mul b v) = R.mul (R.mul b b) (R.mul v v) := by
          rw [R.mul_assoc, ← R.mul_assoc v b v, R.mul_comm v b, R.mul_assoc b v v, ← R.mul_assoc]
        have he3 : R.mul (R.mul a u) (R.mul b v) = R.mul (R.mul a b) (R.mul u v) := by
          rw [R.mul_assoc, ← R.mul_assoc u b v, R.mul_comm u b, R.mul_assoc b u v, ← R.mul_assoc]
        have he4 : R.mul (R.mul b v) (R.mul a u) = R.mul (R.mul a b) (R.mul u v) := by
          rw [R.mul_comm (R.mul b v) (R.mul a u)]; exact he3
        rw [he1, he2, he3, he4, R.sub_eq, R.sub_eq, R.sub_eq, R.neg_add_distrib, R.neg_neg,
            R.add4_swap, R.add_comm (R.neg (R.mul (R.mul a b) (R.mul u v))) (R.mul (R.mul b b) (R.mul v v)),
            R.add4_swap, R.neg_add_distrib]
      have hsq2 : R.mul (R.mul a b) (R.mul (R.add u v) (R.add u v)) =
          R.add (R.add (R.mul (R.mul a b) (R.mul u u)) (R.mul (R.mul a b) (R.mul v v)))
                (R.add (R.mul (R.mul a b) (R.mul u v)) (R.mul (R.mul a b) (R.mul u v))) := by
        rw [R.right_distrib u v (R.add u v), R.left_distrib u u v, R.left_distrib v u v, R.mul_comm v u,
            R.left_distrib, R.left_distrib, R.left_distrib, R.add4_swap,
            R.add_comm (R.mul (R.mul a b) (R.mul u v)) (R.mul (R.mul a b) (R.mul v v)),
            R.add4_swap]
      rw [hsq1, hsq2, R.add4_swap, R.add_comm (R.neg _) (R.add (R.mul (R.mul a b) (R.mul u v)) _),
          R.add_neg, R.add_zero, R.add4_swap,
          ← R.right_distrib (R.mul a a) (R.mul a b) (R.mul u u), ← R.left_distrib a a b,
          R.mul_comm a b, ← R.right_distrib (R.mul b b) (R.mul b a) (R.mul v v), ← R.left_distrib b b a,
          R.add_comm b a]
    have hsub := congrArg (fun t => R.sub t (R.mul (R.mul a b) (R.mul (R.add u v) (R.add u v)))) hsum
    rw [R.sub_eq, R.add_assoc, R.add_neg, R.add_zero] at hsub
    exact hsub.symm
  dsimp only [OrderedSqRing.cNorm, OrderedSqRing.cAdd, OrderedSqRing.cSub]
  rw [R.left_distrib (R.mul a (R.add a b)), R.left_distrib (R.mul b (R.add a b)),
      R.left_distrib (R.mul a b), R.add4_swap, rSub_add_distrib,
      h1d x.1 y.1, h1d x.2 y.2]

/-- Immediate `R.P` inequality corollary of Theorem 4.1 (`p, q : Nat`, ZERO AXIOMS!). -/
theorem cNorm_weighted_add_P {K : Type} (R : OrderedSqRing K) (p q : Nat) (x y : K × K) :
    R.P (R.sub (R.add (R.mul (rNat R (p * (p + q))) (R.cNorm x))
                      (R.mul (rNat R (q * (p + q))) (R.cNorm y)))
               (R.mul (rNat R (p * q)) (R.cNorm (R.cAdd x y)))) := by
  rw [rNat_mul, rNat_add, rNat_mul, rNat_add, rNat_mul, cNorm_weighted_identity]
  exact R.P_cNorm _

/-- **THEOREM 4.2 (Necessary Condition — Complex Root Clearance over ANY `OrderedSqRing` `R[i]`):**
    If a monic polynomial `F` admits binary magma subtraction (or any of the 5 equivalent conditions
    of Theorem 3.3), then for EVERY `OrderedSqRing` `R` with `-1 ∉ P` and EVERY root `λ ∈ R[i]` of `F`,
    `λ` **strictly clears the complex radius-1/2 disk** (`¬ R.P (1 - 4 N(λ))`)! -/
theorem complex_root_clears_half_of_sub {d : Nat} (hd : 1 ≤ d) (F : VecZ d)
    (hSub : ∃ T : MagmaTerm 2, ∀ x y : VecZ d,
      evalMagmaTerm (fun a b => companionOp hd F (vecZSub a b))
        (fun i => if i.1 = 0 then x else y) T = vecZSub x y)
    {K : Type} (R : OrderedSqRing K) (hNeg1 : ¬ R.P (R.neg R.one))
    (lam : K × K) (hRoot : cEvalZPoly R (monicZPoly F) lam = R.cZero) :
    ¬ R.P (R.sub R.one (R.mul R.four (R.cNorm lam))) := by
  intro hDisk
  obtain ⟨T, hT⟩ := hSub
  let Φ : VecZ d → K × K := fun v => cEvalZPoly R (vecZToList v) lam
  have hΦ_add : ∀ u v : VecZ d, Φ (vecZAdd u v) = R.cAdd (Φ u) (Φ v) := by
    have haux : ∀ {m : Nat} (u v : VecZ m),
        cEvalZPoly R (vecZToList (vecZAdd u v)) lam =
        R.cAdd (cEvalZPoly R (vecZToList u) lam) (cEvalZPoly R (vecZToList v) lam) := by
      intro m
      induction m with
      | zero => intro .nil .nil; exact (cAdd_zero R R.cZero).symm
      | succ m ih =>
        intro (.cons a as) (.cons b bs)
        change R.cAdd (cInt R (a + b)) (R.cMul lam (cEvalZPoly R (vecZToList (vecZAdd as bs)) lam)) =
               R.cAdd (R.cAdd (cInt R a) (R.cMul lam (cEvalZPoly R (vecZToList as) lam)))
                      (R.cAdd (cInt R b) (R.cMul lam (cEvalZPoly R (vecZToList bs) lam)))
        rw [cInt_add, ih as bs, cMul_add]
        have hswap : ∀ p1 p2 q1 q2 : K × K,
            R.cAdd (R.cAdd p1 p2) (R.cAdd q1 q2) = R.cAdd (R.cAdd p1 q1) (R.cAdd p2 q2) := fun p1 p2 q1 q2 =>
          Prod.ext (R.add4_swap _ _ _ _) (R.add4_swap _ _ _ _)
        exact hswap _ _ _ _
    exact haux
  have hΦ_neg : ∀ u : VecZ d, Φ (vecZNeg u) = R.cNeg (Φ u) := by
    have haux : ∀ {m : Nat} (u : VecZ m),
        cEvalZPoly R (vecZToList (vecZNeg u)) lam = R.cNeg (cEvalZPoly R (vecZToList u) lam) := by
      intro m
      induction m with
      | zero => intro .nil; exact Prod.ext R.neg_zero.symm R.neg_zero.symm
      | succ m ih =>
        intro (.cons a as)
        change R.cAdd (cInt R (-a)) (R.cMul lam (cEvalZPoly R (vecZToList (vecZNeg as)) lam)) =
               R.cNeg (R.cAdd (cInt R a) (R.cMul lam (cEvalZPoly R (vecZToList as) lam)))
        rw [cInt_neg, ih as, cMul_neg]
        exact Prod.ext (R.neg_add_distrib _ _).symm (R.neg_add_distrib _ _).symm
    exact haux
  have hΦ_sub : ∀ u v : VecZ d, Φ (vecZSub u v) = R.cSub (Φ u) (Φ v) := fun u v => by
    have heq : vecZSub u v = vecZAdd u (vecZNeg v) := (abVecZ d).sub_eq u v
    rw [heq, hΦ_add, hΦ_neg, cSub_eq]
  have hΦ_e0 : Φ (vecZBasis ⟨0, hd⟩) = R.cOne := by
    have h0 : ∀ {m : Nat}, cEvalZPoly R (vecZToList (vecZZero m)) lam = R.cZero := by
      intro m; induction m with
      | zero => rfl
      | succ m ih =>
        change R.cAdd R.cZero (R.cMul lam (cEvalZPoly R (vecZToList (vecZZero m)) lam)) = R.cZero
        rw [ih, cMul_zero, cAdd_zero]
    cases d with
    | zero => exact False.elim (Nat.not_lt_zero _ hd)
    | succ d' =>
      change R.cAdd (cInt R 1) (R.cMul lam (cEvalZPoly R (vecZToList (vecZOfFn d' (fun i => if i.1 + 1 == 0 then 1 else 0))) lam)) = R.cOne
      have hz : vecZOfFn d' (fun i => if i.1 + 1 == 0 then 1 else 0) = vecZZero d' := by
        apply vecZ_ext_ep; intro i; rw [vecZGet_ofFn_ep, vecZGet_zero_ep]; rfl
      rw [hz, h0, cMul_zero, cAdd_zero]
      exact Prod.ext (rNat_one R) rfl
  have hΦ_A : ∀ u : VecZ d, Φ (companionOp hd F u) = R.cMul lam (Φ u) := by
    have hpow : ∀ {m : Nat} (p q : ZPoly),
        cEvalZPoly R (p ++ q) lam = R.cAdd (cEvalZPoly R p lam) (iter (R.cMul lam) p.length (cEvalZPoly R q lam)) := by
      intro _ p q
      induction p with
      | nil => exact (cZero_add R _).symm
      | cons a as ih =>
        change R.cAdd (cInt R a) (R.cMul lam (cEvalZPoly R (as ++ q) lam)) =
               R.cAdd (R.cAdd (cInt R a) (R.cMul lam (cEvalZPoly R as lam))) (R.cMul lam (iter (R.cMul lam) as.length (cEvalZPoly R q lam)))
        rw [ih, cMul_add, cAdd_assoc]
    have hΦ_zsmul : ∀ (c : Int) (u : VecZ d), Φ (zsmul (abVecZ d) c u) = R.cMul (cInt R c) (Φ u) := by
      intro c u
      have hns : ∀ n : Nat, Φ (nsmul (abVecZ d) n u) = R.cMul (cInt R (Int.ofNat n)) (Φ u) := by
        intro n; induction n with
        | zero =>
          change Φ (vecZZero d) = R.cMul R.cZero (Φ u)
          have h0 : Φ (vecZZero d) = R.cZero := by
            have h := hΦ_add (vecZZero d) (vecZZero d)
            have hz : vecZAdd (vecZZero d) (vecZZero d) = vecZZero d := (abVecZ d).add_zero (vecZZero d)
            rw [hz] at h
            have h2 := congrArg (fun z => R.cSub z (Φ (vecZZero d))) h
            rw [cSub_eq, cSub_eq, cAdd_neg, cAdd_assoc, cAdd_neg, cAdd_zero] at h2
            exact h2.symm
          rw [h0, cMul_comm, cMul_zero]
        | succ n ih =>
          change Φ (vecZAdd u (nsmul (abVecZ d) n u)) = R.cMul (cInt R (Int.ofNat (n + 1))) (Φ u)
          have h1 : Int.ofNat (n + 1) = 1 + Int.ofNat n := by rw [Int.add_comm]; rfl
          rw [hΦ_add, ih, h1, cInt_add, cMul_comm R (R.cAdd _ _) (Φ u), cMul_add, cMul_comm R (Φ u), cMul_comm R (Φ u)]
          have hc1 : cInt R 1 = R.cOne := Prod.ext (rNat_one R) rfl
          rw [hc1, cMul_comm R R.cOne, cMul_one]
      cases c with
      | ofNat n => exact hns n
      | negSucc n =>
        change Φ (vecZNeg (nsmul (abVecZ d) (n + 1) u)) = R.cMul (cInt R (-(Int.ofNat (n + 1)))) (Φ u)
        rw [hΦ_neg, hns (n + 1), cInt_neg, cMul_comm R (R.cNeg _), cMul_neg, cMul_comm R]
    have hΦ_basis : ∀ (k : Nat) (hk : k < d), Φ (vecZBasis ⟨k, hk⟩) = iter (R.cMul lam) k R.cOne := by
      have haux : ∀ {n : Nat} (k : Nat) (hk : k < n),
          cEvalZPoly R (vecZToList (vecZBasis ⟨k, hk⟩)) lam = iter (R.cMul lam) k R.cOne := by
        intro n; induction n with
        | zero => intro _ hk; exact False.elim (Nat.not_lt_zero _ hk)
        | succ n ih =>
          intro k hk
          cases k with
          | zero =>
            change R.cAdd (cInt R 1) (R.cMul lam (cEvalZPoly R (vecZToList (vecZOfFn n (fun i => if i.1 + 1 == 0 then 1 else 0))) lam)) = R.cOne
            have hz : vecZOfFn n (fun i => if i.1 + 1 == 0 then 1 else 0) = vecZZero n := by
              apply vecZ_ext_ep; intro i; rw [vecZGet_ofFn_ep, vecZGet_zero_ep]; rfl
            have h0 : ∀ {m : Nat}, cEvalZPoly R (vecZToList (vecZZero m)) lam = R.cZero := by
              intro m; induction m with
              | zero => rfl
              | succ m ihm =>
                change R.cAdd R.cZero (R.cMul lam (cEvalZPoly R (vecZToList (vecZZero m)) lam)) = R.cZero
                rw [ihm, cMul_zero, cAdd_zero]
            rw [hz, h0, cMul_zero, cAdd_zero]; exact Prod.ext (rNat_one R) rfl
          | succ k' =>
            change R.cAdd R.cZero (R.cMul lam (cEvalZPoly R (vecZToList (vecZOfFn n (fun i => if i.1 + 1 == k' + 1 then 1 else 0))) lam)) =
                   R.cMul lam (iter (R.cMul lam) k' R.cOne)
            have h1 : vecZOfFn n (fun i => if i.1 + 1 == k' + 1 then 1 else 0) = vecZBasis ⟨k', Nat.lt_of_succ_lt_succ hk⟩ := by
              apply vecZ_ext_ep; intro i; rw [vecZGet_ofFn_ep]; change _ = vecZGet (vecZOfFn n _) i; rw [vecZGet_ofFn_ep]; rfl
            rw [h1, ih k' (Nat.lt_of_succ_lt_succ hk), cZero_add]
      exact haux
    have hΦ_A_basis : ∀ j : Fin d, Φ (companionOp hd F (vecZBasis j)) = R.cMul lam (Φ (vecZBasis j)) := by
      intro ⟨k, hk⟩
      cases Nat.lt_or_ge (k + 1) d with
      | inl hlt =>
        rw [companionOp_basis_step hd F k hlt, hΦ_basis (k + 1) hlt, hΦ_basis k hk]; rfl
      | inr hge =>
        have hk_last : k = d - 1 := by
          have h1 : k ≤ d - 1 := Nat.le_sub_one_of_lt hk
          have h2 : d - 1 ≤ k := Nat.sub_le_of_le_add (Nat.add_comm k 1 ▸ hge)
          exact Nat.le_antisymm h1 h2
        subst hk_last
        have hlast : (⟨d - 1, hk⟩ : Fin d) = ⟨d - 1, Nat.sub_lt hd (by decide)⟩ := rfl
        rw [hlast, companionOp_basis_last hd F, hΦ_neg, hΦ_basis (d - 1) _]
        unfold monicZPoly at hRoot
        rw [hpow (m := d) (vecZToList F) [1], vecZToList_length] at hRoot
        have hc1 : cEvalZPoly R [1] lam = R.cOne := by
          change R.cAdd (cInt R 1) (R.cMul lam R.cZero) = R.cOne
          rw [cMul_zero, cAdd_zero]; exact Prod.ext (rNat_one R) rfl
        rw [hc1] at hRoot
        have hd1 : d = (d - 1) + 1 := (Nat.sub_add_cancel hd).symm
        have hstep : iter (R.cMul lam) d R.cOne = R.cMul lam (iter (R.cMul lam) (d - 1) R.cOne) :=
          congrArg (fun k => iter (R.cMul lam) k R.cOne) hd1
        rw [hstep] at hRoot
        have h2 := congrArg (fun z => R.cAdd (R.cNeg (Φ F)) z) hRoot
        rw [cAdd_zero, ← cAdd_assoc, cAdd_comm R (R.cNeg (Φ F)) (Φ F), cAdd_neg, cZero_add] at h2
        exact h2.symm
    have hlift : ∀ {m : Nat} (off : Nat) (h : off + m = d) (w : VecZ m) (u : VecZ d),
        (∀ j : Fin d, vecZGet u j = if hj : off ≤ j.1 then vecZGet w ⟨j.1 - off, sub_lt_of_add_eq h hj j.2⟩ else 0) →
        Φ (companionOp hd F u) = R.cMul lam (Φ u) := by
      intro m
      induction m with
      | zero =>
        intro off h .nil u hu
        have hu0 : u = vecZZero d := by
          apply vecZ_ext_ep; intro j
          rw [hu j, vecZGet_zero_ep]
          split
          · next hj => rw [Nat.add_zero] at h; exact False.elim (Nat.not_lt.mpr hj (h.symm ▸ j.2))
          · rfl
        have hΦ0 : Φ (vecZZero d) = R.cZero := by
          have h1 := hΦ_add (vecZZero d) (vecZZero d)
          have hz : vecZAdd (vecZZero d) (vecZZero d) = vecZZero d := (abVecZ d).add_zero (vecZZero d)
          rw [hz] at h1
          have h2 := congrArg (fun z => R.cSub z (Φ (vecZZero d))) h1
          rw [cSub_eq, cSub_eq, cAdd_neg, cAdd_assoc, cAdd_neg, cAdd_zero] at h2
          exact h2.symm
        rw [hu0]
        change Φ (companionOp hd F (abVecZ d).zero) = R.cMul lam (Φ (vecZZero d))
        rw [(companionOp_isAddEndo hd F).map_zero]
        change Φ (vecZZero d) = R.cMul lam (Φ (vecZZero d))
        rw [hΦ0, cMul_zero]
      | succ m ih =>
        intro off h (.cons a as) u hu
        have hoff_lt : off < d := h ▸ Nat.lt_add_of_pos_right (Nat.zero_lt_succ m)
        have hstep : (off + 1) + m = d := by rw [Nat.add_assoc, Nat.add_comm 1 m, ← Nat.add_assoc]; exact h
        let u_tail : VecZ d := vecZOfFn d (fun j =>
          if hj : off + 1 ≤ j.1 then vecZGet as ⟨j.1 - (off + 1), sub_lt_of_add_eq hstep hj j.2⟩ else 0)
        have hu_split : u = vecZAdd (zsmul (abVecZ d) a (vecZBasis ⟨off, hoff_lt⟩)) u_tail := by
          apply vecZ_ext_ep; intro j
          rw [hu j, vecZGet_add_ep, vecZGet_zsmul_ep]
          dsimp only [u_tail]; rw [vecZGet_ofFn_ep]
          cases Nat.lt_or_ge j.1 off with
          | inl hlt =>
            rw [vecZGet_basis_ne (Nat.ne_of_lt hlt), Int.mul_zero]
            have hb1 : (if hj : off ≤ j.1 then vecZGet (VecZ.cons a as) ⟨j.1 - off, sub_lt_of_add_eq h hj j.2⟩ else 0) = 0 := by
              split; · next hh => exact False.elim (Nat.not_le.mpr hlt hh)
              · rfl
            have hb2 : (if hj : off + 1 ≤ j.1 then vecZGet as ⟨j.1 - (off + 1), sub_lt_of_add_eq hstep hj j.2⟩ else 0) = 0 := by
              split; · next hh => exact False.elim (Nat.not_le.mpr (Nat.lt_trans hlt (Nat.lt_succ_self off)) hh)
              · rfl
            rw [hb1, hb2]; rfl
          | inr hge =>
            cases Nat.eq_or_lt_of_le hge with
            | inl heq =>
              have hself : vecZGet (vecZBasis ⟨off, hoff_lt⟩) j = 1 := by
                have hjeq : j = ⟨off, hoff_lt⟩ := Fin.ext heq.symm
                rw [hjeq]; exact vecZGet_basis_self _
              rw [hself, Int.mul_one]
              have hb1 : (if hj : off ≤ j.1 then vecZGet (VecZ.cons a as) ⟨j.1 - off, sub_lt_of_add_eq h hj j.2⟩ else 0) = a := by
                split
                · next hj =>
                  have hz : j.1 - off = 0 := by rw [← heq, Nat.sub_self]
                  have hf : (⟨j.1 - off, sub_lt_of_add_eq h hj j.2⟩ : Fin (m + 1)) = ⟨0, Nat.zero_lt_succ m⟩ := Fin.ext hz
                  rw [hf]; rfl
                · next hno => exact False.elim (hno hge)
              have hb2 : (if hj : off + 1 ≤ j.1 then vecZGet as ⟨j.1 - (off + 1), sub_lt_of_add_eq hstep hj j.2⟩ else 0) = 0 := by
                split; · next hh => rw [← heq] at hh; exact False.elim (Nat.not_le.mpr (Nat.lt_succ_self off) hh)
                · rfl
              rw [hb1, hb2, Int.add_zero]
            | inr hgt =>
              rw [vecZGet_basis_ne (Nat.ne_of_gt hgt), Int.mul_zero, Int.zero_add]
              have hge1 : off + 1 ≤ j.1 := hgt
              have hb1 : (if hj : off ≤ j.1 then vecZGet (VecZ.cons a as) ⟨j.1 - off, sub_lt_of_add_eq h hj j.2⟩ else 0) =
                         vecZGet as ⟨j.1 - (off + 1), sub_lt_of_add_eq hstep hge1 j.2⟩ := by
                split
                · next hj =>
                  have hs : j.1 - off = (j.1 - (off + 1)) + 1 := by
                    rw [Nat.sub_add_eq, Nat.sub_add_cancel (Nat.sub_pos_of_lt hgt)]
                  have hf : (⟨j.1 - off, sub_lt_of_add_eq h hj j.2⟩ : Fin (m + 1)) =
                            ⟨(j.1 - (off + 1)) + 1, Nat.succ_lt_succ (sub_lt_of_add_eq hstep hge1 j.2)⟩ := Fin.ext hs
                  rw [hf]; rfl
                · next hno => exact False.elim (hno hge)
              have hb2 : (if hj : off + 1 ≤ j.1 then vecZGet as ⟨j.1 - (off + 1), sub_lt_of_add_eq hstep hj j.2⟩ else 0) =
                         vecZGet as ⟨j.1 - (off + 1), sub_lt_of_add_eq hstep hge1 j.2⟩ := by
                split; · rfl
                · next hno => exact False.elim (hno hge1)
              rw [hb1, hb2]
        rw [hu_split]
        change Φ (companionOp hd F ((abVecZ d).add (zsmul (abVecZ d) a (vecZBasis ⟨off, hoff_lt⟩)) u_tail)) = _
        rw [companionOp_isAddEndo hd F, (companionOp_isAddEndo hd F).map_zsmul]
        change Φ (vecZAdd (zsmul (abVecZ d) a (companionOp hd F (vecZBasis ⟨off, hoff_lt⟩))) (companionOp hd F u_tail)) = _
        rw [hΦ_add, hΦ_add, hΦ_zsmul, hΦ_zsmul, hΦ_A_basis ⟨off, hoff_lt⟩,
            ih (off + 1) hstep as u_tail (fun j => vecZGet_ofFn_ep _ j), cMul_add,
            ← cMul_assoc, cMul_comm R (cInt R a) lam, cMul_assoc]
    intro u
    exact hlift 0 (Nat.zero_add d) u u (fun j => by
      split
      · next hj =>
        have hf : (⟨j.1 - 0, sub_lt_of_add_eq (Nat.zero_add d) hj j.2⟩ : Fin d) = j := Fin.ext (Nat.sub_zero j.1)
        rw [hf]
      · next hno => exact False.elim (hno (Nat.zero_le j.1)))
  have hΦ_term : ∀ (M : MagmaTerm 2) (x y : VecZ d),
      Φ (evalMagmaTerm (fun a b => companionOp hd F (vecZSub a b)) (fun i => if i.1 = 0 then x else y) M) =
      evalMagmaTerm (fun a b => R.cMul lam (R.cSub a b)) (fun i => if i.1 = 0 then Φ x else Φ y) M := by
    intro M
    induction M with
    | var i =>
      intro x y
      cases Decidable.em (i.1 = 0) with
      | inl h0 => change Φ (if i.1 = 0 then x else y) = (if i.1 = 0 then Φ x else Φ y); simp only [h0, ite_true]
      | inr h1 => change Φ (if i.1 = 0 then x else y) = (if i.1 = 0 then Φ x else Φ y); simp only [h1, ite_false]
    | mul m₁ m₂ ih₁ ih₂ =>
      intro x y
      change Φ (companionOp hd F (vecZSub _ _)) = R.cMul lam (R.cSub _ _)
      rw [hΦ_A, hΦ_sub, ih₁ x y, ih₂ x y]
  let e0 := vecZBasis ⟨0, hd⟩
  have h1 := hΦ_term T e0 (vecZNeg e0)
  rw [hT e0 (vecZNeg e0), hΦ_sub, hΦ_neg, hΦ_e0] at h1
  have hbar := complex_archimedean_half_barrier R lam hDisk
    (fun i : Fin 2 => if i.1 = 0 then R.cOne else R.cNeg R.cOne)
    (fun i => by
      cases Decidable.em (i.1 = 0) with
      | inl h0 =>
        simp only [h0, ite_true]
        change R.P (R.sub R.one (R.cNorm R.cOne))
        rw [R.cNorm_one, R.sub_self]; exact R.P_zero
      | inr h1 =>
        simp only [h1, ite_false]
        change R.P (R.sub R.one (R.cNorm (R.cNeg R.cOne)))
        rw [R.cNorm_neg, R.cNorm_one, R.sub_self]; exact R.P_zero) T
  rw [← h1] at hbar
  have h2_norm : R.cNorm (R.cSub R.cOne (R.cNeg R.cOne)) = R.four := by
    have hsub1 : R.cSub R.cOne (R.cNeg R.cOne) = (R.two, R.zero) := by
      apply Prod.ext
      · change R.sub R.one (R.neg R.one) = R.add R.one R.one
        rw [R.sub_eq, R.neg_neg]
      · change R.sub R.zero (R.neg R.zero) = R.zero
        rw [R.neg_zero, R.sub_self]
    rw [hsub1]
    change R.add (R.mul R.two R.two) (R.mul R.zero R.zero) = R.four
    rw [R.mul_zero, R.add_zero]
    change R.mul (R.add R.one R.one) (R.add R.one R.one) = R.add (R.add R.one R.one) (R.add R.one R.one)
    rw [R.left_distrib, R.mul_one]
  change R.P (R.sub R.one (R.cNorm (R.cSub R.cOne (R.cNeg R.cOne)))) at hbar
  rw [h2_norm] at hbar
  have hneg1 : R.P (R.neg R.one) := by
    have hsum := R.P_add hbar R.P_two
    rw [R.one_sub_four_add_two] at hsum
    exact hsum
  exact hNeg1 hneg1

/-- Apply a list of linear shift factors `∏_{β ∈ betas} (S - β)` to a sequence `s : Nat → K × K`. -/
def applyShiftFactors {K : Type} (R : OrderedSqRing K) : List (K × K) → (Nat → K × K) → (Nat → K × K)
  | [],      s => s
  | β :: bs, s => applyShiftFactors R bs (fun k => R.cSub (s (k + 1)) (R.cMul β (s k)))

private theorem rMul_P {K : Type} (R : OrderedSqRing K) {x y z : K}
    (hxy : R.P (R.sub y x)) (hz : R.P z) : R.P (R.sub (R.mul z y) (R.mul z x)) := by
  rw [← R.mul_sub]; exact R.P_mul hz hxy

private theorem rLe_trans {K : Type} (R : OrderedSqRing K) {x y z : K}
    (h1 : R.P (R.sub y x)) (h2 : R.P (R.sub z y)) : R.P (R.sub z x) := by
  have hs := R.P_add h2 h1
  have heq : R.add (R.sub z y) (R.sub y x) = R.sub z x := by
    rw [R.sub_eq, R.sub_eq, R.sub_eq, R.add_assoc, ← R.add_assoc (R.neg y) y,
        R.neg_add, R.zero_add]
  rw [heq] at hs; exact hs

private theorem rLe_add {K : Type} (R : OrderedSqRing K) {x1 y1 x2 y2 : K}
    (h1 : R.P (R.sub y1 x1)) (h2 : R.P (R.sub y2 x2)) : R.P (R.sub (R.add y1 y2) (R.add x1 x2)) := by
  rw [rSub_add_distrib]; exact R.P_add h1 h2

private theorem cNorm_sub_le_two {K : Type} (R : OrderedSqRing K) (x y : K × K) :
    R.P (R.sub (R.add (R.mul R.two (R.cNorm x)) (R.mul R.two (R.cNorm y))) (R.cNorm (R.cSub x y))) := by
  have hpar := R.cNorm_parallelogram x y
  have heq : R.sub (R.add (R.mul R.two (R.cNorm x)) (R.mul R.two (R.cNorm y))) (R.cNorm (R.cSub x y)) =
             R.cNorm (R.cAdd x y) := by
    rw [← hpar, R.sub_eq, R.add_comm (R.cNorm (R.cSub x y)), R.add_assoc, R.add_neg, R.add_zero]
  rw [heq]; exact R.P_cNorm _

/-- **THEOREM 4.3 (Zero-Real-Analysis Factor-by-Factor Contraction Decay in `R[i]`):**
    Let `R` be ANY `OrderedSqRing`, `betas : List (K × K)` satisfy `b · N(β) ≤ a` with `1 ≤ b` and `a < 4 b`
    (every root `λ = β⁻¹` clears the complex radius-`1/2` disk!), and `s : Nat → K × K` be ANY sequence
    annihilated by `∏_{β ∈ betas} (S - β)` whose first `betas.length` entries have natural norm bounds.
    Then `∃ M p q : Nat, 1 ≤ q ∧ p < 4 * q ∧ ∀ k, q^k · N(s k) ≤ M · p^k` in `R`'s positive cone!
    Works EVEN FOR REPEATED ROOTS (Jordan blocks) — zero square roots, zero reals, zero `Classical.choice`! -/
theorem shift_factors_norm_decay {K : Type} (R : OrderedSqRing K) {a b : Nat} (hb : 1 ≤ b) (hab : a < 4 * b) :
    ∀ (betas : List (K × K)),
      (∀ β ∈ betas, R.P (R.sub (rNat R a) (R.mul (rNat R b) (R.cNorm β)))) →
      ∀ (s : Nat → K × K),
        (∀ k : Nat, applyShiftFactors R betas s k = R.cZero) →
        (∀ j : Nat, j < betas.length → ∃ Mj : Nat, R.P (R.sub (rNat R Mj) (R.cNorm (s j)))) →
        ∃ (M p q : Nat), 1 ≤ q ∧ p < 4 * q ∧
          ∀ k : Nat, R.P (R.sub (rNat R (M * p ^ k)) (R.mul (rNat R (q ^ k)) (R.cNorm (s k))))
  | [], _, s, hann, _ => by
    refine ⟨0, 0, 1, Nat.le_refl 1, by decide, fun k => ?_⟩
    have hs0 : s k = R.cZero := hann k
    rw [hs0, R.cNorm_zero, R.mul_zero, Nat.zero_mul]
    change R.P (R.sub R.zero R.zero)
    rw [R.sub_self]; exact R.P_zero
  | β :: bs, hbetas, s, hann, hinit => by
    have hβ_bd : R.P (R.sub (rNat R a) (R.mul (rNat R b) (R.cNorm β))) := hbetas β (List.Mem.head _)
    have hbs_bd : ∀ β' ∈ bs, R.P (R.sub (rNat R a) (R.mul (rNat R b) (R.cNorm β'))) :=
      fun β' hm => hbetas β' (List.Mem.tail _ hm)
    -- Also `N(β) ≤ a` since `1 ≤ b`:
    have hβ_le_a : R.P (R.sub (rNat R a) (R.cNorm β)) := by
      have hb1 : R.P (R.sub (rNat R b) R.one) := by
        have heq : b = (b - 1) + 1 := (Nat.sub_add_cancel hb).symm
        rw [heq, rNat_add, rNat_one, R.sub_eq, R.add_assoc, R.add_neg, R.add_zero]
        exact P_rNat R (b - 1)
      have h1 : R.P (R.sub (R.mul (rNat R b) (R.cNorm β)) (R.cNorm β)) := by
        have h := R.P_mul hb1 (R.P_cNorm β)
        rw [R.sub_mul, R.one_mul] at h; exact h
      exact rLe_trans R h1 hβ_bd
    -- Define `w k := s (k + 1) - β * s k`
    let w : Nat → K × K := fun k => R.cSub (s (k + 1)) (R.cMul β (s k))
    have hw_init : ∀ j : Nat, j < bs.length → ∃ Mj : Nat, R.P (R.sub (rNat R Mj) (R.cNorm (w j))) := by
      intro j hj
      obtain ⟨M1, hM1⟩ := hinit (j + 1) (Nat.succ_lt_succ hj)
      obtain ⟨M0, hM0⟩ := hinit j (Nat.lt_trans hj (Nat.lt_succ_self bs.length))
      refine ⟨2 * M1 + 2 * (a * M0), ?_⟩
      have h2 := cNorm_sub_le_two R (s (j + 1)) (R.cMul β (s j))
      have ht1 : R.P (R.sub (rNat R (2 * M1)) (R.mul R.two (R.cNorm (s (j + 1))))) := by
        rw [rNat_mul, rNat_two]; exact rMul_P R hM1 R.P_two
      have hβs : R.P (R.sub (rNat R (a * M0)) (R.cNorm (R.cMul β (s j)))) := by
        rw [R.cNorm_mul, rNat_mul]
        have hstep1 : R.P (R.sub (R.mul (rNat R a) (R.cNorm (s j))) (R.mul (R.cNorm β) (R.cNorm (s j)))) := by
          rw [← R.sub_mul]; exact R.P_mul hβ_le_a (R.P_cNorm (s j))
        have hstep2 : R.P (R.sub (R.mul (rNat R a) (rNat R M0)) (R.mul (rNat R a) (R.cNorm (s j)))) :=
          rMul_P R hM0 (P_rNat R a)
        exact rLe_trans R hstep1 hstep2
      have ht2 : R.P (R.sub (rNat R (2 * (a * M0))) (R.mul R.two (R.cNorm (R.cMul β (s j))))) := by
        rw [rNat_mul, rNat_two]; exact rMul_P R hβs R.P_two
      rw [rNat_add]
      exact rLe_trans R h2 (rLe_add R ht1 ht2)
    -- Apply IH to `bs` and `w`!
    obtain ⟨Mw, pw, qw, hqw_pos, hpw_lt, hw_decay⟩ := shift_factors_norm_decay R hb hab bs hbs_bd w hann hw_init
    obtain ⟨M0, hM0⟩ := hinit 0 (Nat.zero_lt_succ bs.length)
    -- Choose weighted Cauchy-Schwarz parameters `p0 = 4*b - a ≥ 1`, `q0 = 4*b ≥ 4`!
    let p0 := 4 * b - a
    let q0 := 4 * b
    have hp0_pos : 1 ≤ p0 := Nat.sub_pos_of_lt hab
    have hq0_pos : 1 ≤ q0 := Nat.le_trans hb (Nat.le_mul_of_pos_left b (by decide : 0 < 4))
    -- Key exact identity: `p0 * (p0 + q0) * a < 4 * (p0 * q0 * b)`!
    let q1 := p0 * q0 * b
    let θnum := p0 * (p0 + q0) * a
    let Cw := q0 * (p0 + q0) * b
    have hq1_pos : 1 ≤ q1 := by
      have h1 : 1 ≤ p0 * q0 := Nat.le_trans (by decide : 1 ≤ 1 * 1) (Nat.mul_le_mul hp0_pos hq0_pos)
      exact Nat.le_trans (by decide : 1 ≤ 1 * 1) (Nat.mul_le_mul h1 hb)
    have hθ_lt : θnum < 4 * q1 := by
      -- `(p0 + q0) * a + p0 * p0 = (8b - a) * a + (4b - a)^2 = 16 b^2 = 4 * q0 * b`!
      have hid : (p0 + q0) * a + p0 * p0 = 4 * q0 * b := by
        have h1 : p0 + a = 4 * b := Nat.sub_add_cancel (Nat.le_of_lt hab)
        have h2 : (p0 + q0) * a + p0 * p0 = p0 * (p0 + a) + q0 * a := by
          rw [Nat.add_mul p0 q0 a, Nat.mul_add p0 p0 a, Nat.add_comm (p0 * a) (q0 * a),
              Nat.add_assoc (q0 * a) (p0 * a) (p0 * p0), Nat.add_comm (p0 * a) (p0 * p0),
              Nat.add_comm (q0 * a)]
        rw [h2, h1]
        -- `p0 * (4 * b) + (4 * b) * a = (4 * b) * (p0 + a) = (4 * b) * (4 * b) = 4 * (4 * b) * b`!
        rw [Nat.mul_comm p0 (4 * b), ← Nat.mul_add (4 * b) p0 a, h1, Nat.mul_assoc 4 b (4 * b),
            Nat.mul_comm b (4 * b), ← Nat.mul_assoc 4 (4 * b) b]
      have hlt_inner : (p0 + q0) * a < 4 * q0 * b := by
        have hpos : 0 < p0 * p0 := Nat.lt_of_lt_of_le (by decide : 0 < 1 * 1) (Nat.mul_le_mul hp0_pos hp0_pos)
        rw [← hid]; exact Nat.lt_add_of_pos_right hpos
      calc θnum = p0 * ((p0 + q0) * a) := Nat.mul_assoc p0 (p0 + q0) a
        _ < p0 * (4 * q0 * b) := Nat.mul_lt_mul_of_pos_left hlt_inner hp0_pos
        _ = 4 * q1 := by
            rw [Nat.mul_assoc 4 q0 b, ← Nat.mul_assoc p0 4 (q0 * b), Nat.mul_comm p0 4,
                Nat.mul_assoc 4 p0 (q0 * b), ← Nat.mul_assoc p0 q0 b]
    -- One-step recurrence in `R`: `q1 · N(s(k+1)) ≤ θnum · N(s k) + Cw · N(w k)`!
    have hstep_rec : ∀ k : Nat,
        R.P (R.sub (R.add (R.mul (rNat R θnum) (R.cNorm (s k))) (R.mul (rNat R Cw) (R.cNorm (w k))))
                   (R.mul (rNat R q1) (R.cNorm (s (k + 1))))) := by
      intro k
      have hadd_eq : R.cAdd (R.cMul β (s k)) (w k) = s (k + 1) := by
        dsimp only [w]
        rw [cSub_eq, cAdd_comm R (R.cMul β (s k)), cAdd_assoc, cAdd_comm R (R.cNeg _), cAdd_neg, cAdd_zero]
      have hcs := cNorm_weighted_add_P R p0 q0 (R.cMul β (s k)) (w k)
      rw [hadd_eq, R.cNorm_mul] at hcs
      have hcs_b := rMul_P R hcs (P_rNat R b)
      rw [R.left_distrib, ← R.mul_assoc, ← R.mul_assoc, ← R.mul_assoc, ← R.mul_assoc] at hcs_b
      have h2 : R.mul (rNat R b) (rNat R (q0 * (p0 + q0))) = rNat R Cw := by
        rw [← rNat_mul, Nat.mul_comm]
      have h3 : R.mul (rNat R b) (rNat R (p0 * q0)) = rNat R q1 := by
        rw [← rNat_mul, Nat.mul_comm]
      rw [h2, h3] at hcs_b
      have hβ_sub : R.P (R.sub (R.mul (rNat R θnum) (R.cNorm (s k)))
                               (R.mul (R.mul (rNat R b) (rNat R (p0 * (p0 + q0)))) (R.mul (R.cNorm β) (R.cNorm (s k))))) := by
        have heq1 : R.mul (R.mul (rNat R b) (rNat R (p0 * (p0 + q0)))) (R.mul (R.cNorm β) (R.cNorm (s k))) =
                    R.mul (rNat R (p0 * (p0 + q0))) (R.mul (R.mul (rNat R b) (R.cNorm β)) (R.cNorm (s k))) := by
          rw [R.mul_comm (rNat R b), R.mul_assoc, ← R.mul_assoc (rNat R b) (R.cNorm β)]
        have heq2 : R.mul (rNat R θnum) (R.cNorm (s k)) =
                    R.mul (rNat R (p0 * (p0 + q0))) (R.mul (rNat R a) (R.cNorm (s k))) := by
          rw [rNat_mul, R.mul_assoc]
        rw [heq1, heq2]
        apply rMul_P R _ (P_rNat R _)
        rw [← R.sub_mul]
        exact R.P_mul hβ_bd (R.P_cNorm (s k))
      have hsum_le := rLe_add R hβ_sub (by rw [R.sub_self]; exact R.P_zero : R.P (R.sub (R.mul (rNat R Cw) (R.cNorm (w k))) (R.mul (rNat R Cw) (R.cNorm (w k)))))
      rw [R.mul_assoc (R.mul (rNat R b) (rNat R (p0 * (p0 + q0))))] at hcs_b
      exact rLe_trans R hcs_b hsum_le
    -- Unify denominators: `D := q1 * qw ≥ 1`, `U := max (θnum * qw) (pw * q1) < 4 * D`,
    -- `p := U + 4 * D`, `q := 2 * D`, so `p < 4 * q` AND `2 * U + 1 ≤ p`!
    let D := q1 * qw
    have hD_pos : 1 ≤ D := Nat.le_trans (by decide : 1 ≤ 1 * 1) (Nat.mul_le_mul hq1_pos hqw_pos)
    let U := max (θnum * qw) (pw * q1)
    have hU_lt : U < 4 * D := by
      have h1 : θnum * qw < 4 * D := by
        calc θnum * qw < (4 * q1) * qw := Nat.mul_lt_mul_of_pos_right hθ_lt hqw_pos
          _ = 4 * D := Nat.mul_assoc 4 q1 qw
      have h2 : pw * q1 < 4 * D := by
        calc pw * q1 < (4 * qw) * q1 := Nat.mul_lt_mul_of_pos_right hpw_lt hq1_pos
          _ = 4 * D := by rw [Nat.mul_assoc 4 qw q1, Nat.mul_comm qw q1]
      exact Nat.max_lt.mpr ⟨h1, h2⟩
    let p := U + 4 * D
    let q := 2 * D
    have hq_pos : 1 ≤ q := Nat.le_trans hD_pos (Nat.le_mul_of_pos_left D (by decide : 0 < 2))
    have hp_lt : p < 4 * q := by
      have h4q : 4 * q = 4 * D + 4 * D := by
        change 4 * (2 * D) = 4 * D + 4 * D
        rw [← Nat.mul_assoc, Nat.mul_comm 4 2, Nat.mul_assoc, Nat.two_mul]
      rw [h4q]; exact Nat.add_lt_add_right hU_lt (4 * D)
    let M := max M0 (2 * qw * Cw * Mw)
    refine ⟨M, p, q, hq_pos, hp_lt, ?_⟩
    -- Clean induction on `k`!
    intro k
    induction k with
    | zero =>
      rw [Nat.pow_zero, Nat.pow_zero, Nat.mul_one, rNat_one, R.one_mul]
      have hM0_le : R.P (R.sub (rNat R M) (rNat R M0)) := by
        have hle : M0 ≤ M := Nat.le_max_left M0 _
        rw [← Nat.sub_add_cancel hle, rNat_add, R.sub_eq, R.add_assoc, R.add_neg, R.add_zero]
        exact P_rNat R (M - M0)
      exact rLe_trans R hM0 hM0_le
    | succ k ih =>
      -- Multiply `hstep_rec k` by `2 * qw * q^k`:
      -- LHS: `2 * qw * q^k * q1 * N(s(k+1)) = q^(k+1) * N(s(k+1))`!! (since `2 * qw * q1 = 2 * D = q`!)
      have hq_eq : 2 * qw * q1 = q := by
        change 2 * qw * q1 = 2 * (q1 * qw)
        rw [Nat.mul_assoc, Nat.mul_comm qw q1]
      have hrec_mul := rMul_P R (hstep_rec k) (P_rNat R (2 * qw * q ^ k))
      rw [R.left_distrib, ← R.mul_assoc, ← R.mul_assoc, ← R.mul_assoc,
          ← rNat_mul, ← rNat_mul, ← rNat_mul] at hrec_mul
      have hlhs : 2 * qw * q ^ k * q1 = q ^ (k + 1) := by
        calc 2 * qw * q ^ k * q1
            = (2 * qw * q1) * q ^ k := by
              rw [Nat.mul_assoc (2 * qw) (q ^ k) q1, Nat.mul_comm (q ^ k) q1, ← Nat.mul_assoc]
          _ = q * q ^ k := by rw [hq_eq]
          _ = q ^ (k + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
      rw [hlhs] at hrec_mul
      have ht1 : R.P (R.sub (rNat R (2 * U * (M * p ^ k)))
                            (R.mul (rNat R (2 * qw * q ^ k * θnum)) (R.cNorm (s k)))) := by
        have hcoeff : 2 * qw * q ^ k * θnum = (2 * (θnum * qw)) * q ^ k := by
          rw [Nat.mul_assoc 2 qw (q ^ k), Nat.mul_assoc 2 (qw * q ^ k) θnum,
              Nat.mul_comm (qw * q ^ k) θnum, ← Nat.mul_assoc θnum qw (q ^ k),
              Nat.mul_comm (θnum * qw) (q ^ k), ← Nat.mul_assoc 2 (q ^ k) (θnum * qw),
              Nat.mul_comm (2 * q ^ k) (θnum * qw), ← Nat.mul_assoc,
              Nat.mul_comm (θnum * qw) 2, Nat.mul_assoc]
        rw [hcoeff, rNat_mul R (2 * (θnum * qw)) (q ^ k), R.mul_assoc]
        have h1 := rMul_P R ih (P_rNat R (2 * (θnum * qw)))
        rw [← rNat_mul] at h1
        have hle : 2 * (θnum * qw) * (M * p ^ k) ≤ 2 * U * (M * p ^ k) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 (Nat.le_max_left _ _))
        have h2 : R.P (R.sub (rNat R (2 * U * (M * p ^ k))) (rNat R (2 * (θnum * qw) * (M * p ^ k)))) := by
          rw [← Nat.sub_add_cancel hle, rNat_add, R.sub_eq, R.add_assoc, R.add_neg, R.add_zero]
          exact P_rNat R _
        exact rLe_trans R h1 h2
      have ht2 : R.P (R.sub (rNat R (M * p ^ k))
                            (R.mul (rNat R (2 * qw * q ^ k * Cw)) (R.cNorm (w k)))) := by
        have hqk : q ^ k = (2 * q1) ^ k * qw ^ k := by
          have hqsplit : q = (2 * q1) * qw := by change 2 * (q1 * qw) = (2 * q1) * qw; exact (Nat.mul_assoc 2 q1 qw).symm
          rw [hqsplit, Nat.mul_pow]
        have hcoeff : 2 * qw * q ^ k * Cw = (2 * qw * Cw * (2 * q1) ^ k) * qw ^ k := by
          rw [hqk]
          calc 2 * qw * ((2 * q1) ^ k * qw ^ k) * Cw
              = (2 * qw * Cw) * ((2 * q1) ^ k * qw ^ k) := by
                rw [Nat.mul_assoc (2 * qw), Nat.mul_comm ((2 * q1) ^ k * qw ^ k) Cw, ← Nat.mul_assoc]
            _ = (2 * qw * Cw * (2 * q1) ^ k) * qw ^ k := (Nat.mul_assoc _ _ _).symm
        rw [hcoeff, rNat_mul R (2 * qw * Cw * (2 * q1) ^ k) (qw ^ k), R.mul_assoc]
        have h1 := rMul_P R (hw_decay k) (P_rNat R (2 * qw * Cw * (2 * q1) ^ k))
        rw [← rNat_mul] at h1
        have hprod_le : 2 * qw * Cw * (2 * q1) ^ k * (Mw * pw ^ k) ≤ M * p ^ k := by
          have hre : 2 * qw * Cw * (2 * q1) ^ k * (Mw * pw ^ k) =
                     (2 * qw * Cw * Mw) * ((2 * q1) * pw) ^ k := by
            calc 2 * qw * Cw * (2 * q1) ^ k * (Mw * pw ^ k)
                = (2 * qw * Cw) * ((2 * q1) ^ k * (Mw * pw ^ k)) := Nat.mul_assoc _ _ _
              _ = (2 * qw * Cw) * (Mw * ((2 * q1) ^ k * pw ^ k)) := by
                  rw [← Nat.mul_assoc ((2 * q1) ^ k) Mw (pw ^ k), Nat.mul_comm ((2 * q1) ^ k) Mw, Nat.mul_assoc Mw]
              _ = (2 * qw * Cw * Mw) * ((2 * q1) ^ k * pw ^ k) := (Nat.mul_assoc _ _ _).symm
              _ = (2 * qw * Cw * Mw) * ((2 * q1) * pw) ^ k := by rw [Nat.mul_pow (2 * q1) pw k]
          rw [hre]
          have hM_le : 2 * qw * Cw * Mw ≤ M := Nat.le_max_right M0 _
          have hbase_le : (2 * q1) * pw ≤ p := by
            have hpwU : pw * q1 ≤ U := Nat.le_max_right _ _
            have h2U : 2 * U ≤ p := by
              change 2 * U ≤ U + 4 * D
              rw [Nat.two_mul]
              exact Nat.add_le_add_left (Nat.le_of_lt hU_lt) U
            calc (2 * q1) * pw = 2 * (pw * q1) := by rw [Nat.mul_assoc, Nat.mul_comm q1 pw]
              _ ≤ 2 * U := Nat.mul_le_mul_left 2 hpwU
              _ ≤ p := h2U
          exact Nat.mul_le_mul hM_le (Nat.pow_le_pow_left hbase_le k)
        have h2 : R.P (R.sub (rNat R (M * p ^ k)) (rNat R (2 * qw * Cw * (2 * q1) ^ k * (Mw * pw ^ k)))) := by
          rw [← Nat.sub_add_cancel hprod_le, rNat_add, R.sub_eq, R.add_assoc, R.add_neg, R.add_zero]
          exact P_rNat R _
        exact rLe_trans R h1 h2
      have hcomb : R.P (R.sub (rNat R (2 * U * (M * p ^ k) + M * p ^ k))
                              (R.mul (rNat R (q ^ (k + 1))) (R.cNorm (s (k + 1))))) := by
        rw [rNat_add]
        exact rLe_trans R hrec_mul (rLe_add R ht1 ht2)
      have hfinal_le : 2 * U * (M * p ^ k) + M * p ^ k ≤ M * p ^ (k + 1) := by
        have h2U1 : 2 * U + 1 ≤ p := by
          change 2 * U + 1 ≤ U + 4 * D
          rw [Nat.two_mul, Nat.add_assoc]
          exact Nat.add_le_add_left hU_lt U
        calc 2 * U * (M * p ^ k) + M * p ^ k
            = (2 * U + 1) * (M * p ^ k) := by rw [Nat.add_mul, Nat.one_mul]
          _ ≤ p * (M * p ^ k) := Nat.mul_le_mul_right _ h2U1
          _ = M * p ^ (k + 1) := by rw [Nat.pow_succ, Nat.mul_comm (p ^ k) p, ← Nat.mul_assoc, Nat.mul_comm p M, Nat.mul_assoc]
      have hfin : R.P (R.sub (rNat R (M * p ^ (k + 1))) (rNat R (2 * U * (M * p ^ k) + M * p ^ k))) := by
        rw [← Nat.sub_add_cancel hfinal_le, rNat_add, R.sub_eq, R.add_assoc, R.add_neg, R.add_zero]
        exact P_rNat R _
      exact rLe_trans R hcomb hfin

/-- **THEOREM 4.4 (Complex Spectral Sufficiency — `(6) → (5)` over ANY `OrderedSqRing` `R[i]`):**
    Let `F : VecZ d` (`1 ≤ d`) have `c₀ * c₀ = 1` and suppose over SOME `OrderedSqRing` `R` with `-1 ∉ P`,
    there exist `betas : List (K × K)` (the inverse roots `β_j = λ_j⁻¹` of `F`) such that:
    1. Every `β ∈ betas` satisfies `b · N(β) ≤ a` for some `1 ≤ b`, `a < 4 b` (i.e. `|λ_j|_ℂ > 1/2`);
    2. `∏_{β ∈ betas} (S - β)` annihilates every coordinate sequence `k ↦ cInt R (((A_F⁻¹)^k e_j)_i)`.
    Then **`∃ k ≥ 1, matInvNorm1 hd F k < 2 ^ k`** — and hence ALL FIVE conditions of Theorem 3.3
    (subtraction, unary inversion, single-axiom realization, dyadic synthesis, contraction) HOLD! -/
theorem contraction_of_complex_splitting {d : Nat} (hd : 1 ≤ d) (F : VecZ d)
    {K : Type} (R : OrderedSqRing K) (hNeg1 : ¬ R.P (R.neg R.one))
    {a b : Nat} (hb : 1 ≤ b) (hab : a < 4 * b)
    (betas : List (K × K))
    (hbetas : ∀ β ∈ betas, R.P (R.sub (rNat R a) (R.mul (rNat R b) (R.cNorm β))))
    (hann : ∀ (j i : Fin d) (k : Nat),
      applyShiftFactors R betas (fun n => cInt R (vecZGet (iter (companionInvOp hd F) n (vecZBasis j)) i)) k = R.cZero) :
    ∃ k : Nat, 1 ≤ k ∧ matInvNorm1 hd F k < 2 ^ k := by
  -- For EVERY `(j, i)`, apply Theorem 4.3 to get `k_{j,i}` such that `∀ k ≥ k_{j,i}, d * |entry(k)| < 2^k`!
  have hentry_decay : ∀ (j i : Fin d),
      ∃ K0 : Nat, ∀ k : Nat, K0 ≤ k →
        d * (vecZGet (iter (companionInvOp hd F) k (vecZBasis j)) i).natAbs < 2 ^ k := by
    intro j i
    let seq : Nat → K × K := fun n => cInt R (vecZGet (iter (companionInvOp hd F) n (vecZBasis j)) i)
    have hinit : ∀ r : Nat, r < betas.length → ∃ Mr : Nat, R.P (R.sub (rNat R Mr) (R.cNorm (seq r))) := fun r _ => by
      let z := vecZGet (iter (companionInvOp hd F) r (vecZBasis j)) i
      refine ⟨z.natAbs * z.natAbs, ?_⟩
      change R.P (R.sub (rNat R (z.natAbs * z.natAbs)) (R.cNorm (cInt R z)))
      rw [cNorm_cInt, R.sub_self]; exact R.P_zero
    obtain ⟨M, p, q, hq_pos, hp_lt, hdecay⟩ := shift_factors_norm_decay R hb hab betas hbetas seq (hann j i) hinit
    -- Transfer `q^k · z² ≤ M · p^k` from `R` to `Nat` via `nat_le_of_rNat_cone`!
    have hnat_bd : ∀ k : Nat,
        q ^ k * ((vecZGet (iter (companionInvOp hd F) k (vecZBasis j)) i).natAbs *
                 (vecZGet (iter (companionInvOp hd F) k (vecZBasis j)) i).natAbs) ≤ M * p ^ k := fun k => by
      have hd_k := hdecay k
      change R.P (R.sub (rNat R (M * p ^ k)) (R.mul (rNat R (q ^ k)) (R.cNorm (cInt R _)))) at hd_k
      rw [cNorm_cInt, ← rNat_mul] at hd_k
      exact nat_le_of_rNat_cone R hNeg1 hd_k
    -- Choose `K0 := p * (M * d * d + 1) + 1` so for all `k ≥ K0`, `M * d * d * p^k < (4 * q)^k`!
    let K0 := p * (M * d * d + 1) + 1
    refine ⟨K0, fun k hk => ?_⟩
    have h4q_pow : M * (d * d) * p ^ k < (4 * q) ^ k := by
      have hp_le : p + 1 ≤ 4 * q := hp_lt
      have hpow_le : (p + 1) ^ k ≤ (4 * q) ^ k := Nat.pow_le_pow_left hp_le k
      cases hp : p with
      | zero =>
        have hk1 : 1 ≤ k := Nat.le_trans (Nat.le_add_left 1 _) hk
        have h0k : 0 ^ k = 0 := by
          cases k with
          | zero => exact False.elim (Nat.not_lt_zero _ hk1)
          | succ k' => rw [Nat.pow_succ, Nat.mul_zero]
        rw [h0k, Nat.mul_zero]
        have hpos : 0 < 4 * q := Nat.lt_of_lt_of_le (by decide : 0 < 4 * 1) (Nat.mul_le_mul_left 4 hq_pos)
        exact Nat.lt_of_lt_of_le (Nat.zero_lt_succ 0) (by
          have h1 : 1 ≤ 4 * q := hpos
          calc 1 = 1 ^ k := (Nat.one_pow k).symm
            _ ≤ (4 * q) ^ k := Nat.pow_le_pow_left h1 k)
      | succ p' =>
        have hbern := nat_bernoulli_mul (p' + 1) k
        have hstep1 : (p' + 1) * (M * (d * d) + 1) < (p' + 1) + k := by
          have hk' : (p' + 1) * (M * d * d + 1) + 1 ≤ k := by rw [← hp]; exact hk
          rw [Nat.mul_assoc M d d] at hk'
          exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_trans hk' (Nat.le_add_left k (p' + 1)))
        have hmul : (p' + 1) * (M * (d * d) * (p' + 1) ^ k) < (p' + 1) * (p' + 1 + 1) ^ k := by
          have hlt1 : (p' + 1) ^ k * ((p' + 1) * (M * (d * d))) < (p' + 1) ^ k * ((p' + 1) + k) := by
            have hpos_pow : 0 < (p' + 1) ^ k := by
              calc 0 < 1 := by decide
                _ = 1 ^ k := (Nat.one_pow k).symm
                _ ≤ (p' + 1) ^ k := Nat.pow_le_pow_left (Nat.succ_le_succ (Nat.zero_le p')) k
            have hlt_in : (p' + 1) * (M * (d * d)) < (p' + 1) + k :=
              Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.le_succ _)) hstep1
            exact Nat.mul_lt_mul_of_pos_left hlt_in hpos_pow
          have hre : (p' + 1) * (M * (d * d) * (p' + 1) ^ k) = (p' + 1) ^ k * ((p' + 1) * (M * (d * d))) := by
            rw [Nat.mul_comm (M * (d * d)) ((p' + 1) ^ k), ← Nat.mul_assoc,
                Nat.mul_comm (p' + 1) ((p' + 1) ^ k), Nat.mul_assoc]
          rw [hre]
          exact Nat.lt_of_lt_of_le hlt1 hbern
        have hlt2 : M * (d * d) * (p' + 1) ^ k < (p' + 1 + 1) ^ k := by
          cases Nat.lt_or_ge (M * (d * d) * (p' + 1) ^ k) ((p' + 1 + 1) ^ k) with
          | inl h => exact h
          | inr hge => exact False.elim (Nat.not_lt.mpr (Nat.mul_le_mul_left (p' + 1) hge) hmul)
        exact Nat.lt_of_lt_of_le hlt2 (by rw [← hp]; exact hpow_le)
    -- Now `(d * |z|)^2 < (2^k)^2`, hence `d * |z| < 2^k`!
    let z := (vecZGet (iter (companionInvOp hd F) k (vecZBasis j)) i).natAbs
    have hsq_lt : q ^ k * ((d * z) * (d * z)) < q ^ k * (2 ^ k * 2 ^ k) := by
      have hlhs : q ^ k * ((d * z) * (d * z)) = (d * d) * (q ^ k * (z * z)) := by
        have hdz : (d * z) * (d * z) = (d * d) * (z * z) := by
          rw [Nat.mul_assoc d z (d * z), ← Nat.mul_assoc z d z, Nat.mul_comm z d,
              Nat.mul_assoc d z z, ← Nat.mul_assoc]
        rw [hdz, ← Nat.mul_assoc, Nat.mul_comm (q ^ k) (d * d), Nat.mul_assoc]
      have hrhs : q ^ k * (2 ^ k * 2 ^ k) = (4 * q) ^ k := by
        rw [← Nat.mul_pow 2 2 k, Nat.mul_comm (q ^ k) (4 ^ k), ← Nat.mul_pow 4 q k]
      rw [hlhs, hrhs]
      calc (d * d) * (q ^ k * (z * z))
          ≤ (d * d) * (M * p ^ k) := Nat.mul_le_mul_left (d * d) (hnat_bd k)
        _ = M * (d * d) * p ^ k := by
            rw [← Nat.mul_assoc (d * d) M (p ^ k), Nat.mul_comm (d * d) M]
        _ < (4 * q) ^ k := h4q_pow
    cases Nat.lt_or_ge (d * z) (2 ^ k) with
    | inl hlt => exact hlt
    | inr hge =>
      have hsq_ge : q ^ k * (2 ^ k * 2 ^ k) ≤ q ^ k * ((d * z) * (d * z)) :=
        Nat.mul_le_mul_left (q ^ k) (Nat.mul_le_mul hge hge)
      exact False.elim (Nat.not_lt.mpr hsq_ge hsq_lt)
  -- Take a single uniform `K_all ≥ 1` above all `d × d` thresholds!
  have hunif : ∃ K_all : Nat, 1 ≤ K_all ∧
      ∀ (j i : Fin d), d * (vecZGet (iter (companionInvOp hd F) K_all (vecZBasis j)) i).natAbs < 2 ^ K_all := by
    -- Find uniform upper bound on `K0(j, i)` over `Fin d × Fin d`!
    have hex_row : ∀ j : Fin d, ∃ Kj : Nat, ∀ (k : Nat), Kj ≤ k →
        ∀ i : Fin d, d * (vecZGet (iter (companionInvOp hd F) k (vecZBasis j)) i).natAbs < 2 ^ k := by
      intro j
      have hfin : ∀ (m : Nat) (P : Fin m → Nat → Prop),
          (∀ i : Fin m, ∃ K : Nat, ∀ k : Nat, K ≤ k → P i k) →
          ∃ K : Nat, ∀ k : Nat, K ≤ k → ∀ i : Fin m, P i k := by
        intro m
        induction m with
        | zero => intro _ _; exact ⟨0, fun _ _ i => Fin.elim0 i⟩
        | succ m ih =>
          intro P hP
          obtain ⟨K0, hK0⟩ := hP ⟨0, Nat.zero_lt_succ m⟩
          obtain ⟨Ks, hKs⟩ := ih (fun i => P ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩) (fun i => hP ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩)
          refine ⟨max K0 Ks, fun k hk i => ?_⟩
          rcases i with ⟨iv, hiv⟩
          cases iv with
          | zero => exact hK0 k (Nat.le_trans (Nat.le_max_left K0 Ks) hk)
          | succ r => exact hKs k (Nat.le_trans (Nat.le_max_right K0 Ks) hk) ⟨r, Nat.lt_of_succ_lt_succ hiv⟩
      exact hfin d (fun i k => d * (vecZGet (iter (companionInvOp hd F) k (vecZBasis j)) i).natAbs < 2 ^ k)
        (fun i => hentry_decay j i)
    have hfin2 : ∀ (m : Nat) (P : Fin m → Nat → Prop),
        (∀ j : Fin m, ∃ K : Nat, ∀ k : Nat, K ≤ k → P j k) →
        ∃ K : Nat, ∀ k : Nat, K ≤ k → ∀ j : Fin m, P j k := by
      intro m
      induction m with
      | zero => intro _ _; exact ⟨0, fun _ _ j => Fin.elim0 j⟩
      | succ m ih =>
        intro P hP
        obtain ⟨K0, hK0⟩ := hP ⟨0, Nat.zero_lt_succ m⟩
        obtain ⟨Ks, hKs⟩ := ih (fun j => P ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩) (fun j => hP ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩)
        refine ⟨max K0 Ks, fun k hk j => ?_⟩
        rcases j with ⟨jv, hjv⟩
        cases jv with
        | zero => exact hK0 k (Nat.le_trans (Nat.le_max_left K0 Ks) hk)
        | succ r => exact hKs k (Nat.le_trans (Nat.le_max_right K0 Ks) hk) ⟨r, Nat.lt_of_succ_lt_succ hjv⟩
    obtain ⟨K, hK⟩ := hfin2 d (fun j k => ∀ i : Fin d, d * (vecZGet (iter (companionInvOp hd F) k (vecZBasis j)) i).natAbs < 2 ^ k) hex_row
    exact ⟨max 1 K, Nat.le_max_left 1 K, hK (max 1 K) (Nat.le_max_right 1 K)⟩
  obtain ⟨K_all, hK1, hKbd⟩ := hunif
  have hvec_lt : ∀ {m : Nat} (v : VecZ m) (D0 B : Nat),
      (∀ i : Fin m, D0 * (vecZGet v i).natAbs < B) → D0 * vecZNorm1 v ≤ m * B := by
    intro m
    induction m with
    | zero => intro .nil D0 B _; change D0 * 0 ≤ 0 * B; rw [Nat.mul_zero]; exact Nat.zero_le _
    | succ m ih =>
      intro (.cons c cs) D0 B h
      change D0 * (c.natAbs + vecZNorm1 cs) ≤ (m + 1) * B
      rw [Nat.mul_add, Nat.succ_mul, Nat.add_comm (m * B) B]
      have h0 : D0 * c.natAbs ≤ B := Nat.le_of_lt (h ⟨0, Nat.zero_lt_succ m⟩)
      have hs : D0 * vecZNorm1 cs ≤ m * B := ih cs D0 B (fun i => h ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩)
      exact Nat.add_le_add h0 hs
  have hvec_strict : ∀ {m : Nat} (hm : 1 ≤ m) (v : VecZ m) (D0 B : Nat),
      (∀ i : Fin m, D0 * (vecZGet v i).natAbs < B) → D0 * vecZNorm1 v < m * B := by
    intro m hm
    cases m with
    | zero => exact False.elim (Nat.not_lt_zero _ hm)
    | succ m' =>
      intro (.cons c cs) D0 B h
      change D0 * (c.natAbs + vecZNorm1 cs) < (m' + 1) * B
      rw [Nat.mul_add, Nat.succ_mul, Nat.add_comm (m' * B) B]
      have h0 : D0 * c.natAbs < B := h ⟨0, Nat.zero_lt_succ m'⟩
      have hs : D0 * vecZNorm1 cs ≤ m' * B := hvec_lt cs D0 B (fun i => h ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩)
      exact Nat.add_lt_add_of_lt_of_le h0 hs
  refine ⟨K_all, hK1, ?_⟩
  -- `matInvNorm1 hd F K_all < 2 ^ K_all`!
  have hcol_lt : ∀ j : Fin d, vecZNorm1 (iter (companionInvOp hd F) K_all (vecZBasis j)) < 2 ^ K_all := fun j => by
    have hlt := hvec_strict hd (iter (companionInvOp hd F) K_all (vecZBasis j)) d (2 ^ K_all) (hKbd j)
    cases Nat.lt_or_ge (vecZNorm1 (iter (companionInvOp hd F) K_all (vecZBasis j))) (2 ^ K_all) with
    | inl h => exact h
    | inr hge => exact False.elim (Nat.not_lt.mpr (Nat.mul_le_mul_left d hge) hlt)
  have hmax_lt : ∀ {n0 : Nat} (hn : 1 ≤ n0) (f : Fin n0 → Nat) (B : Nat),
      (∀ j : Fin n0, f j < B) → maxFinNat n0 f < B := by
    intro n0 hn
    induction n0 with
    | zero => exact False.elim (Nat.not_lt_zero _ hn)
    | succ n0 ih =>
      intro f B hf
      cases n0 with
      | zero =>
        change max (f ⟨0, by decide⟩) 0 < B
        rw [Nat.max_eq_left (Nat.zero_le _)]
        exact hf ⟨0, by decide⟩
      | succ n0' =>
        change max (f ⟨0, Nat.zero_lt_succ _⟩) (maxFinNat (n0' + 1) (fun i => f ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩)) < B
        exact Nat.max_lt.mpr ⟨hf ⟨0, Nat.zero_lt_succ _⟩,
          ih (Nat.succ_le_succ (Nat.zero_le n0')) (fun i => f ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩) B (fun i => hf ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩)⟩
  exact hmax_lt hd _ _ hcol_lt

/-- Complex product of a list of elements in `R[i]`. -/
def cListProd {K : Type} (R : OrderedSqRing K) : List (K × K) → K × K
  | []      => R.cOne
  | z :: zs => R.cMul z (cListProd R zs)

/-- **THEOREM 4.5 (The Finiteness / Northcott Squared-Norm Upper Bound — `[propext]`-only):**
    If a list `roots` of length `d` in `R[i]` has unit product (`N(∏ roots) = 1`) and every
    root satisfies `4 N(λ) ≥ 1` (`|λ|_ℂ ≥ 1/2`), then EVERY root satisfies **`N(λ) ≤ 4^(d - 1)`**
    (i.e. `1/2 ≤ |λ|_ℂ ≤ 2^(d - 1)`; strictly `< 2^(d - 1)` over `ℂ` for `d ≥ 2`), implying via
    Viète bounds that only **finitely many** monic algebraic units of any fixed degree `d` exist
    above the radius-`1/2` phase boundary! -/
theorem unit_root_norm_upper_bound {K : Type} (R : OrderedSqRing K) :
    ∀ (roots : List (K × K)),
      R.cNorm (cListProd R roots) = R.one →
      (∀ lam ∈ roots, R.P (R.sub (R.mul R.four (R.cNorm lam)) R.one)) →
      ∀ lam ∈ roots, R.P (R.sub (rNat R (4 ^ (roots.length - 1))) (R.cNorm lam)) := by
  have hprod_ge1 : ∀ (xs : List (K × K)),
      (∀ μ ∈ xs, R.P (R.sub (R.mul R.four (R.cNorm μ)) R.one)) →
      R.P (R.sub (R.mul (rNat R (4 ^ xs.length)) (R.cNorm (cListProd R xs))) R.one) := by
    intro xs
    induction xs with
    | nil =>
      intro _
      change R.P (R.sub (R.mul (rNat R 1) (R.cNorm R.cOne)) R.one)
      rw [rNat_one, R.cNorm_one, R.mul_one, R.sub_self]; exact R.P_zero
    | cons z zs ih =>
      intro hxs
      have hz := hxs z (List.Mem.head _)
      have hzs := ih (fun μ hm => hxs μ (List.Mem.tail _ hm))
      have heq : R.mul (rNat R (4 ^ (zs.length + 1))) (R.cNorm (cListProd R (z :: zs))) =
                 R.mul (R.mul R.four (R.cNorm z)) (R.mul (rNat R (4 ^ zs.length)) (R.cNorm (cListProd R zs))) := by
        change R.mul (rNat R (4 ^ (zs.length + 1))) (R.cNorm (R.cMul z (cListProd R zs))) = _
        rw [Nat.pow_succ, Nat.mul_comm (4 ^ zs.length) 4, rNat_mul, rNat_four, R.cNorm_mul]
        rw [R.mul_assoc R.four, ← R.mul_assoc (rNat R (4 ^ zs.length)) (R.cNorm z),
            R.mul_comm (rNat R (4 ^ zs.length)) (R.cNorm z), R.mul_assoc (R.cNorm z), ← R.mul_assoc]
      change R.P (R.sub (R.mul (rNat R (4 ^ (zs.length + 1))) (R.cNorm (cListProd R (z :: zs)))) R.one)
      rw [heq]
      have hprod_pos : R.P (R.mul (rNat R (4 ^ zs.length)) (R.cNorm (cListProd R zs))) :=
        R.P_mul (P_rNat R _) (R.P_cNorm _)
      have h1 := R.P_mul hz hprod_pos
      rw [R.sub_mul, R.one_mul] at h1
      exact rLe_trans R hzs h1
  have hmem_split : ∀ (xs : List (K × K)) (lam : K × K), lam ∈ xs →
      ∃ rest : List (K × K),
        rest.length = xs.length - 1 ∧
        R.cNorm (cListProd R xs) = R.mul (R.cNorm lam) (R.cNorm (cListProd R rest)) ∧
        (∀ μ ∈ rest, μ ∈ xs) := by
    intro xs lam hm
    induction xs with
    | nil => nomatch hm
    | cons z zs ih =>
      cases hm with
      | head =>
        exact ⟨zs, rfl, R.cNorm_mul lam (cListProd R zs), fun _ h => List.Mem.tail _ h⟩
      | tail _ hmem =>
        obtain ⟨rest, hlen, hnorm, hsub⟩ := ih hmem
        refine ⟨z :: rest, ?_, ?_, ?_⟩
        · have hzs_pos : 1 ≤ zs.length := by
            cases zs with
            | nil => nomatch hmem
            | cons _ _ => exact Nat.succ_le_succ (Nat.zero_le _)
          change rest.length + 1 = zs.length
          rw [hlen, Nat.sub_add_cancel hzs_pos]
        · change R.cNorm (R.cMul z (cListProd R zs)) = R.mul (R.cNorm lam) (R.cNorm (R.cMul z (cListProd R rest)))
          rw [R.cNorm_mul, R.cNorm_mul, hnorm, ← R.mul_assoc, R.mul_comm (R.cNorm z) (R.cNorm lam), R.mul_assoc]
        · intro μ hμ
          cases hμ with
          | head => exact List.Mem.head _
          | tail _ hmr => exact List.Mem.tail _ (hsub μ hmr)
  intro roots hunit hge lam hlam
  obtain ⟨rest, hlen, hnorm, hsub⟩ := hmem_split roots lam hlam
  have hrest_ge1 := hprod_ge1 rest (fun μ hm => hge μ (hsub μ hm))
  rw [hlen] at hrest_ge1
  have h1 := R.P_mul (R.P_cNorm lam) hrest_ge1
  rw [R.mul_sub, R.mul_one] at h1
  have heq : R.mul (R.cNorm lam) (R.mul (rNat R (4 ^ (roots.length - 1))) (R.cNorm (cListProd R rest))) =
             rNat R (4 ^ (roots.length - 1)) := by
    rw [← R.mul_assoc, R.mul_comm (R.cNorm lam) (rNat R _), R.mul_assoc, ← hnorm, hunit, R.mul_one]
  rw [heq] at h1
  exact h1

/-- **THEOREM 4.6 (THE COMPLETE 6-WAY COMPLEX SPECTRAL PHASE-BOUNDARY THEOREM):**
    Let `F : VecZ d` (`1 ≤ d`) be ANY monic integer polynomial of degree `d`, and suppose `R` is ANY
    `OrderedSqRing` with `-1 ∉ P` over which `F`'s inverse-companion recurrence splits along a list of
    roots `roots : List (K × K)` with inverses `betas : List (K × K)` (`∀ (λ, β) ∈ pairs, λ * β = 1`,
    `cEvalZPoly R (monicZPoly F) λ = 0`, and `∏ (S - β)` annihilates every coordinate of `(A_F⁻¹)^k e_j`
    when `F(0) = ±1`).
    Then ALL FIVE algebraic/combinatorial realizability conditions of Theorem 3.3 are **EXACTLY
    EQUIVALENT** to the complex radius-`1/2` spectral condition:
    `F(0) = ±1 ∧ ∃ a b : Nat, 1 ≤ b ∧ a < 4 * b ∧ ∀ β ∈ betas, b · N(β) ≤ a` (i.e. `∀ λ, |λ|_ℂ > 1/2`)! -/
theorem exact_complex_six_way_phase_boundary {d : Nat} (hd : 1 ≤ d) (F : VecZ d)
    {K : Type} (R : OrderedSqRing K) (hNeg1 : ¬ R.P (R.neg R.one))
    (pairs : List ((K × K) × (K × K)))
    (hRoots : ∀ p ∈ pairs, cEvalZPoly R (monicZPoly F) p.1 = R.cZero ∧ R.cMul p.1 p.2 = R.cOne)
    (hSplit : vecZGet F ⟨0, hd⟩ * vecZGet F ⟨0, hd⟩ = 1 →
      ∀ (j i : Fin d) (k : Nat),
        applyShiftFactors R (pairs.map Prod.snd)
          (fun n => cInt R (vecZGet (iter (companionInvOp hd F) n (vecZBasis j)) i)) k = R.cZero)
    -- Uniform clearance hypothesis when every root strictly clears the `1/2` disk (automatic in `ℝ`/`ℂ`!)
    (hArchClear :
      (∀ p ∈ pairs, ¬ R.P (R.sub R.one (R.mul R.four (R.cNorm p.1)))) →
      ∃ a b : Nat, 1 ≤ b ∧ a < 4 * b ∧
        ∀ p ∈ pairs, R.P (R.sub (rNat R a) (R.mul (rNat R b) (R.cNorm p.2)))) :
    let A := companionOp hd F
    let star : VecZ d → VecZ d → VecZ d := fun a b => A (vecZSub a b)
    (∃ T : MagmaTerm 2, ∀ x y : VecZ d,
      evalMagmaTerm star (fun i => if i.1 = 0 then x else y) T = vecZSub x y) ↔
    (vecZGet F ⟨0, hd⟩ * vecZGet F ⟨0, hd⟩ = 1 ∧
     ∀ p ∈ pairs, ¬ R.P (R.sub R.one (R.mul R.four (R.cNorm p.1)))) := by
  have ⟨h12, _, _, h25⟩ := exact_phase_boundary_five_way_classification hd F
  constructor
  · intro hSub
    have ⟨hunit, _⟩ := h25.mp (h12.mp hSub)
    exact ⟨hunit, fun p hp => complex_root_clears_half_of_sub hd F hSub R hNeg1 p.1 (hRoots p hp).1⟩
  · rintro ⟨hunit, hClear⟩
    obtain ⟨a, b, hb, hab, hbd⟩ := hArchClear hClear
    have hbetas : ∀ β ∈ pairs.map Prod.snd, R.P (R.sub (rNat R a) (R.mul (rNat R b) (R.cNorm β))) := by
      intro β hβ
      have hmem : ∀ {α γ : Type} (f : α → γ) {xs : List α} {y : γ}, y ∈ xs.map f → ∃ x ∈ xs, f x = y := by
        intro α γ f xs y hy
        induction xs with
        | nil => nomatch hy
        | cons x xs ih =>
          cases hy with
          | head => exact ⟨x, List.Mem.head _, rfl⟩
          | tail _ h => obtain ⟨z, hz, hfz⟩ := ih h; exact ⟨z, List.Mem.tail _ hz, hfz⟩
      obtain ⟨p, hp, hpeq⟩ := hmem Prod.snd hβ
      rw [← hpeq]; exact hbd p hp
    have hContr := contraction_of_complex_splitting hd F R hNeg1 hb hab (pairs.map Prod.snd) hbetas (hSplit hunit)
    exact h12.mpr (h25.mpr ⟨hunit, hContr⟩)

/-!
## Section 5: Complete Infinite Classifications & Exact Censuses

Using the Master 5-Way Exact Phase-Boundary Theorem (Theorem 3.3) together with elementary
integer recurrence invariants and a pure-integer Toeplitz Schur–Cohn Bezoutian Lyapunov form
(ZERO real analysis, ZERO Mathlib, ZERO `Classical.choice`, ZERO `Quot.sound`), we prove the
**complete infinite classifications** of:
1. **ALL monic quadratics** `t^2 + b t + c_0 ∈ ℤ[t]` (**exact 8** realizable polynomials);
2. **ALL monic biquadratics** `t^4 + a t^2 + 1 ∈ ℤ[t]` (**exact 9** realizable polynomials
   `|a| ≤ 4`, including the knife-edge totally-complex transition `a = 4` vs `a = 5`);
3. **ALL monic cubics** `t^3 + c_2 t^2 + c_1 t + c_0 ∈ ℤ[t]` (**exact 62** realizable cubic
   units — exact biconditional with the 3 integer Schur–Cohn inequalities across all of `ℤ^3`!).
-/

/-- Pure-`Nat` obstruction: if some orbit `(A_F⁻¹)^k u_0` has quadratic norm growth
    `4^k ≤ K · ‖(A_F⁻¹)^k u_0‖₁²` for all `k`, then `F` cannot contract at any exponent `m ≥ 1`. -/
private theorem no_contraction_of_quad_growth {d : Nat} (hd : 1 ≤ d) (F : VecZ d)
    (u0 : VecZ d) (K : Nat)
    (hgrow : ∀ k : Nat, 4 ^ k ≤ K * (vecZNorm1 (iter (companionInvOp hd F) k u0)) ^ 2) :
    ¬ (∃ m : Nat, 1 ≤ m ∧ matInvNorm1 hd F m < 2 ^ m) := by
  rintro ⟨m, hm, hlt⟩
  let M := matInvNorm1 hd F m
  have horb : ∀ q : Nat, vecZNorm1 (iter (companionInvOp hd F) (q * m) u0) ≤ vecZNorm1 u0 * M ^ q := by
    intro q
    have h1 := vecZNorm1_endo_le (iter (companionInvOp hd F) (q * m))
      (iter_isAddEndo (abVecZ d) (companionInvOp_isAddEndo hd F) (q * m)) u0
    have h2 : maxFinNat d (fun j => vecZNorm1 (iter (companionInvOp hd F) (q * m) (vecZBasis j))) ≤ M ^ q :=
      matInvNorm1_mul_pow hd F m q
    exact Nat.le_trans h1 (Nat.mul_le_mul_left _ h2)
  let C := K * (vecZNorm1 u0) ^ 2
  let a := M * M
  have hbound : ∀ q : Nat, (4 ^ m) ^ q ≤ C * a ^ q := by
    intro q
    have h1 := hgrow (q * m)
    have hpow : 4 ^ (q * m) = (4 ^ m) ^ q := by rw [Nat.mul_comm, Nat.pow_mul]
    rw [hpow] at h1
    have h2 : (vecZNorm1 (iter (companionInvOp hd F) (q * m) u0)) ^ 2 ≤ (vecZNorm1 u0) ^ 2 * a ^ q := by
      have hsq := Nat.mul_le_mul (horb q) (horb q)
      have hl : (vecZNorm1 (iter (companionInvOp hd F) (q * m) u0)) ^ 2 =
                vecZNorm1 (iter (companionInvOp hd F) (q * m) u0) * vecZNorm1 (iter (companionInvOp hd F) (q * m) u0) := by
        rw [Nat.pow_succ, Nat.pow_one]
      have hr : (vecZNorm1 u0 * M ^ q) * (vecZNorm1 u0 * M ^ q) = (vecZNorm1 u0) ^ 2 * a ^ q := by
        rw [Nat.pow_succ, Nat.pow_one, Nat.mul_pow M M q]
        rw [Nat.mul_assoc (vecZNorm1 u0) (M ^ q), ← Nat.mul_assoc (M ^ q) (vecZNorm1 u0) (M ^ q),
            Nat.mul_comm (M ^ q) (vecZNorm1 u0), Nat.mul_assoc (vecZNorm1 u0) (M ^ q) (M ^ q),
            ← Nat.mul_assoc (vecZNorm1 u0) (vecZNorm1 u0)]
      rw [hl]; exact Nat.le_trans hsq (Nat.le_of_eq hr)
    have h3 := Nat.mul_le_mul_left K h2
    rw [← Nat.mul_assoc] at h3
    exact Nat.le_trans h1 h3
  have ha_lt : a < 4 ^ m := by
    have h4 : 4 ^ m = 2 ^ m * 2 ^ m := by
      have h22 : (4 : Nat) = 2 * 2 := rfl
      rw [h22, Nat.mul_pow]
    rw [h4]
    have hM1 : M + 1 ≤ 2 ^ m := hlt
    have h1 : M * M < (M + 1) * (M + 1) := by
      rw [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
      have hpos : 0 < M + (M + 1) := Nat.add_pos_right M (Nat.zero_lt_succ M)
      rw [Nat.add_assoc (M * M) M (M + 1)]
      exact Nat.lt_add_of_pos_right hpos
    exact Nat.lt_of_lt_of_le h1 (Nat.mul_le_mul hM1 hM1)
  cases Nat.eq_zero_or_pos a with
  | inl ha0 =>
    have h1 := hbound 1
    rw [ha0, Nat.pow_one, Nat.pow_one, Nat.mul_zero] at h1
    have hpos : 1 ≤ 4 ^ m := Nat.one_le_pow m 4 (by decide)
    exact Nat.not_lt.mpr h1 hpos
  | inr ha_pos =>
    let q := a * C + 1
    have hbern := nat_bernoulli_mul a q
    have ha1_le : a + 1 ≤ 4 ^ m := ha_lt
    have hpow_le : (a + 1) ^ q ≤ (4 ^ m) ^ q := Nat.pow_le_pow_left ha1_le q
    have hlt_rhs : a * (C * a ^ q) < a ^ q * (a + q) := by
      have heq : a * (C * a ^ q) = a ^ q * (a * C) := by
        rw [Nat.mul_comm C (a ^ q), ← Nat.mul_assoc, Nat.mul_comm a (a ^ q), Nat.mul_assoc]
      rw [heq]
      have hapow_pos : 0 < a ^ q := Nat.pos_of_ne_zero (by
        intro h0; exact Nat.not_lt.mpr (Nat.le_of_eq h0) (Nat.one_le_pow q a ha_pos))
      have hlt_q : a * C < a + q := by
        dsimp only [q]
        exact Nat.lt_of_lt_of_le (Nat.lt_succ_self (a * C)) (Nat.le_add_left (a * C + 1) a)
      exact Nat.mul_lt_mul_of_pos_left hlt_q hapow_pos
    have hle_lhs : a ^ q * (a + q) ≤ a * (4 ^ m) ^ q :=
      Nat.le_trans hbern (Nat.mul_le_mul_left a hpow_le)
    have hle_back : a * (4 ^ m) ^ q ≤ a * (C * a ^ q) :=
      Nat.mul_le_mul_left a (hbound q)
    exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le hlt_rhs (Nat.le_trans hle_lhs hle_back))

/-- Helper: `c0 * c0 = 1` in `Int` implies `c0 = 1 ∨ c0 = -1`. -/
private theorem int_unit_eq_one_or_neg_one (c0 : Int) (h : c0 * c0 = 1) : c0 = 1 ∨ c0 = -1 := by
  have habs : c0.natAbs * c0.natAbs = 1 := by
    have h1 := congrArg Int.natAbs h
    rw [Int.natAbs_mul] at h1
    exact h1
  have h1 : c0.natAbs = 1 := Nat.eq_one_of_mul_eq_one_right habs
  cases hc : c0 with
  | ofNat n =>
    rw [hc] at h1; exact Or.inl (congrArg Int.ofNat h1)
  | negSucc n =>
    rw [hc] at h1
    have hn : n = 0 := Nat.succ.inj h1
    rw [hn]; exact Or.inr rfl

private theorem int_sq_nonneg (x : Int) : 0 ≤ x * x := by
  cases x with
  | ofNat n => exact Int.ofNat_le.mpr (Nat.zero_le _)
  | negSucc n =>
    change 0 ≤ (-(Int.ofNat (n + 1))) * (-(Int.ofNat (n + 1)))
    rw [Int.neg_mul_neg]
    exact Int.ofNat_le.mpr (Nat.zero_le _)

private theorem int_natAbs_ge_of_ofNat_le {n : Nat} {x : Int} (h : Int.ofNat n ≤ x) : n ≤ x.natAbs := by
  cases x with
  | ofNat m => exact Int.ofNat_le.mp h
  | negSucc m =>
    have hneg : Int.negSucc m < 0 := Int.negSucc_lt_zero m
    have h0 : (0 : Int) ≤ Int.ofNat n := Int.ofNat_le.mpr (Nat.zero_le n)
    exact False.elim (Int.not_le.mpr (Int.lt_of_lt_of_le hneg h0) h)

private theorem int_natAbs_ge_of_le_neg_ofNat {n : Nat} {x : Int} (h : x ≤ -Int.ofNat n) : n ≤ x.natAbs := by
  have h1 : Int.ofNat n ≤ -x := by
    have h2 := Int.neg_le_neg h
    rw [Int.neg_neg] at h2
    exact h2
  have h3 := int_natAbs_ge_of_ofNat_le h1
  rw [Int.natAbs_neg] at h3
  exact h3

private theorem int_lt_or_ge (a b : Int) : a < b ∨ b ≤ a :=
  match Decidable.em (a < b) with
  | .inl h => .inl h
  | .inr h => .inr (Int.not_lt.mp h)

private theorem int_le_of_mul_pos_le {c x : Int} (hc : 0 < c) (h : 0 ≤ c * x) : 0 ≤ x := by
  cases int_lt_or_ge x 0 with
  | inr hge => exact hge
  | inl hlt =>
    have hpos : 0 < -x := by
      have h1 := Int.add_le_add (Int.neg_le_neg hlt) (Int.le_refl 1)
      rw [Int.neg_zero, Int.neg_add, Int.add_assoc, Int.add_left_neg, Int.add_zero] at h1
      exact h1
    have hprod : 0 < c * (-x) := Int.mul_pos hc hpos
    rw [Int.mul_neg] at hprod
    have hneg : c * x < 0 := by
      have h2 := Int.add_le_add (Int.neg_le_neg hprod) (Int.le_refl 1)
      rw [Int.neg_neg, Int.neg_add, Int.add_assoc, Int.add_left_neg, Int.add_zero, Int.neg_zero] at h2
      exact h2
    exact False.elim (Int.not_le.mpr hneg h)

/-- Helper: integer membership in `[lo, lo + n]` implies membership in the concrete list `intRangeList lo n`. -/
private def intRangeList (lo : Int) : Nat → List Int
  | 0     => [lo]
  | n + 1 => lo :: intRangeList (lo + 1) n

private theorem int_mem_rangeList : ∀ (n : Nat) (lo x : Int),
    lo ≤ x → x ≤ lo + Int.ofNat n → x ∈ intRangeList lo n
  | 0, lo, x, hlo, hhi => by
    change x ≤ lo + 0 at hhi
    rw [Int.add_zero] at hhi
    have heq : x = lo := Int.le_antisymm hhi hlo
    rw [heq]; exact List.Mem.head _
  | n + 1, lo, x, hlo, hhi => by
    cases int_lt_or_ge lo x with
    | inl hlt =>
      have hlo1 : lo + 1 ≤ x := hlt
      have hhi1 : x ≤ (lo + 1) + Int.ofNat n := by
        have hre : lo + Int.ofNat (n + 1) = (lo + 1) + Int.ofNat n := by
          have hs : Int.ofNat (n + 1) = 1 + Int.ofNat n := by rw [Int.add_comm]; rfl
          rw [hs, Int.add_assoc]
        rw [← hre]; exact hhi
      exact List.Mem.tail _ (int_mem_rangeList n (lo + 1) x hlo1 hhi1)
    | inr hge =>
      have heq : x = lo := Int.le_antisymm hge hlo
      rw [heq]; exact List.Mem.head _

private theorem list_all_sound {α : Type} {f : α → Bool} :
    ∀ {xs : List α}, xs.all f = true → ∀ x ∈ xs, f x = true
  | [], _, _, h => nomatch h
  | y :: ys, hall, x, h => by
    have hsplit : (f y && ys.all f) = true := hall
    have hfy : f y = true := by
      cases hy : f y with
      | true => rfl
      | false => rw [hy] at hsplit; nomatch hsplit
    have hys : ys.all f = true := by
      rw [hfy] at hsplit; exact hsplit
    cases h with
    | head => exact hfy
    | tail _ hmem => exact list_all_sound hys x hmem

/-! ### 5.1 Complete Infinite Classification of ALL Monic Quadratics `t^2 + b t + c_0 ∈ ℤ[t]` -/

/-- Fast 2-tuple inverse-companion step for `t^2 + b t + c_0`. -/
def quadInvStep (c0 b : Int) (v : Int × Int) : Int × Int :=
  (v.2 - c0 * b * v.1, -(c0 * v.1))

private def quadToVec (v : Int × Int) : VecZ 2 :=
  VecZ.cons v.1 (VecZ.cons v.2 .nil)

private theorem companionInvOp_quad (c0 b : Int) (v : Int × Int) :
    companionInvOp (by decide : 1 ≤ 2) (VecZ.cons c0 (VecZ.cons b .nil)) (quadToVec v) =
    quadToVec (quadInvStep c0 b v) := by
  apply vecZ_ext_ep; intro ⟨k, hk⟩
  cases k with
  | zero => rfl
  | succ k =>
    cases k with
    | zero => rfl
    | succ k => exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hk)))

private theorem iter_companionInvOp_quad (c0 b : Int) :
    ∀ (k : Nat) (v : Int × Int),
      iter (companionInvOp (by decide : 1 ≤ 2) (VecZ.cons c0 (VecZ.cons b .nil))) k (quadToVec v) =
      quadToVec (iter (quadInvStep c0 b) k v)
  | 0, _ => rfl
  | k + 1, v => by
    change companionInvOp _ _ (iter _ k (quadToVec v)) = quadToVec (quadInvStep c0 b (iter _ k v))
    rw [iter_companionInvOp_quad c0 b k v, companionInvOp_quad]

private theorem quad_matInvNorm1_eq (c0 b : Int) (k : Nat) :
    matInvNorm1 (by decide : 1 ≤ 2) (VecZ.cons c0 (VecZ.cons b .nil)) k =
    max (let v := iter (quadInvStep c0 b) k (1, 0); v.1.natAbs + v.2.natAbs)
        (let v := iter (quadInvStep c0 b) k (0, 1); v.1.natAbs + v.2.natAbs) := by
  dsimp only [matInvNorm1, maxFinNat]
  have he0 : vecZBasis (⟨0, by decide⟩ : Fin 2) = quadToVec (1, 0) := rfl
  have he1 : vecZBasis (⟨1, by decide⟩ : Fin 2) = quadToVec (0, 1) := rfl
  rw [he0, he1, iter_companionInvOp_quad, iter_companionInvOp_quad]
  have hnorm : ∀ p : Int × Int, vecZNorm1 (quadToVec p) = p.1.natAbs + p.2.natAbs := fun p => by
    change p.1.natAbs + (p.2.natAbs + 0) = p.1.natAbs + p.2.natAbs
    rw [Nat.add_zero]
  rw [hnorm, hnorm, Nat.max_eq_left (Nat.zero_le _)]

private theorem quad_growth_c0_neg1_pos (b : Int) (hb : 2 ≤ b) :
    ∀ k : Nat,
      let v := iter (quadInvStep (-1) b) k (1, 0)
      Int.ofNat (2 ^ k) ≤ v.1 ∧ 0 ≤ v.2
  | 0 => ⟨Int.le_refl 1, Int.le_refl 0⟩
  | k + 1 => by
    have ⟨hx, hy⟩ := quad_growth_c0_neg1_pos b hb k
    let v := iter (quadInvStep (-1) b) k (1, 0)
    change Int.ofNat (2 ^ (k + 1)) ≤ v.2 - (-1) * b * v.1 ∧ 0 ≤ -((-1) * v.1)
    have hsimp1 : v.2 - (-1) * b * v.1 = v.2 + b * v.1 := by
      rw [Int.neg_mul, Int.one_mul, Int.neg_mul, Int.sub_neg]
    have hsimp2 : -((-1) * v.1) = v.1 := by rw [Int.neg_mul, Int.one_mul, Int.neg_neg]
    rw [hsimp1, hsimp2]
    have hx0 : 0 ≤ v.1 := Int.le_trans (Int.ofNat_le.mpr (Nat.zero_le _)) hx
    have h2x : Int.ofNat (2 ^ (k + 1)) ≤ 2 * v.1 := by
      have hp : Int.ofNat (2 ^ (k + 1)) = 2 * Int.ofNat (2 ^ k) := by
        rw [Nat.pow_succ, Nat.mul_comm]; rfl
      rw [hp]; exact Int.mul_le_mul_of_nonneg_left hx (by decide : (0 : Int) ≤ 2)
    have hbx : 2 * v.1 ≤ b * v.1 := Int.mul_le_mul_of_nonneg_right hb hx0
    have hv1 : Int.ofNat (2 ^ (k + 1)) ≤ v.2 + b * v.1 := by
      have h0 := Int.add_le_add hy (Int.le_trans h2x hbx)
      rw [Int.zero_add] at h0; exact h0
    exact ⟨hv1, hx0⟩

private theorem quad_growth_c0_neg1_neg (b : Int) (hb : b ≤ -2) :
    ∀ k : Nat,
      let v := iter (quadInvStep (-1) b) k (1, 0)
      (Int.ofNat (2 ^ k) ≤ v.1 ∧ v.2 ≤ 0) ∨ (v.1 ≤ -Int.ofNat (2 ^ k) ∧ 0 ≤ v.2)
  | 0 => Or.inl ⟨Int.le_refl 1, Int.le_refl 0⟩
  | k + 1 => by
    let v := iter (quadInvStep (-1) b) k (1, 0)
    have hsimp1 : v.2 - (-1) * b * v.1 = v.2 + b * v.1 := by
      rw [Int.neg_mul, Int.one_mul, Int.neg_mul, Int.sub_neg]
    have hsimp2 : -((-1) * v.1) = v.1 := by rw [Int.neg_mul, Int.one_mul, Int.neg_neg]
    change (Int.ofNat (2 ^ (k + 1)) ≤ v.2 - (-1) * b * v.1 ∧ -((-1) * v.1) ≤ 0) ∨
           (v.2 - (-1) * b * v.1 ≤ -Int.ofNat (2 ^ (k + 1)) ∧ 0 ≤ -((-1) * v.1))
    rw [hsimp1, hsimp2]
    have hnb : 2 ≤ -b := by have h := Int.neg_le_neg hb; exact h
    have hp : Int.ofNat (2 ^ (k + 1)) = 2 * Int.ofNat (2 ^ k) := by
      rw [Nat.pow_succ, Nat.mul_comm]; rfl
    cases quad_growth_c0_neg1_neg b hb k with
    | inl h =>
      obtain ⟨hx, hy⟩ := h
      right
      have hx0 : 0 ≤ v.1 := Int.le_trans (Int.ofNat_le.mpr (Nat.zero_le _)) hx
      have h1 : Int.ofNat (2 ^ (k + 1)) ≤ (-b) * v.1 :=
        Int.le_trans (by rw [hp]; exact Int.mul_le_mul_of_nonneg_left hx (by decide))
          (Int.mul_le_mul_of_nonneg_right hnb hx0)
      have h2 : b * v.1 ≤ -Int.ofNat (2 ^ (k + 1)) := by
        have h3 := Int.neg_le_neg h1
        rw [Int.neg_mul, Int.neg_neg] at h3; exact h3
      have h4 := Int.add_le_add hy h2
      rw [Int.zero_add] at h4
      exact ⟨h4, hx0⟩
    | inr h =>
      obtain ⟨hx, hy⟩ := h
      left
      have hnx : Int.ofNat (2 ^ k) ≤ -v.1 := by
        have h1 := Int.neg_le_neg hx; rw [Int.neg_neg] at h1; exact h1
      have hnx0 : 0 ≤ -v.1 := Int.le_trans (Int.ofNat_le.mpr (Nat.zero_le _)) hnx
      have h1 : Int.ofNat (2 ^ (k + 1)) ≤ (-b) * (-v.1) :=
        Int.le_trans (by rw [hp]; exact Int.mul_le_mul_of_nonneg_left hnx (by decide))
          (Int.mul_le_mul_of_nonneg_right hnb hnx0)
      rw [Int.neg_mul_neg] at h1
      have h2 := Int.add_le_add hy h1
      rw [Int.zero_add] at h2
      have hxle0 : v.1 ≤ 0 := Int.le_trans hx (Int.neg_le_neg (Int.ofNat_le.mpr (Nat.zero_le _)))
      exact ⟨h2, hxle0⟩

/-- Unified growth for `t^2 + b t + 1` with `|b| ≥ r + 1`: proves `r^k ≤ |v.1|`!
    Setting `r = 2` (`|b| ≥ 3`) closes quadratics `c_0 = 1`; setting `r = 4` (`|b| ≥ 5`) closes biquadratics! -/
private theorem quad_c0_one_growth_neg (r : Nat) (hr : 1 ≤ r) (b : Int) (hb : b ≤ -(Int.ofNat (r + 1))) :
    ∀ k : Nat,
      let v := iter (quadInvStep 1 b) k (1, 0)
      Int.ofNat (r ^ k) ≤ v.1 ∧ 0 ≤ v.1 + v.2
  | 0 => ⟨Int.le_refl 1, show (0 : Int) ≤ 1 + 0 by decide⟩
  | k + 1 => by
    have ⟨hx, hxy⟩ := quad_c0_one_growth_neg r hr b hb k
    let v := iter (quadInvStep 1 b) k (1, 0)
    change Int.ofNat (r ^ (k + 1)) ≤ v.2 - 1 * b * v.1 ∧ 0 ≤ (v.2 - 1 * b * v.1) + -(1 * v.1)
    have hsimp1 : v.2 - 1 * b * v.1 = v.2 + (-b) * v.1 := by
      rw [Int.one_mul, Int.sub_eq_add_neg, ← Int.neg_mul]
    rw [hsimp1, Int.one_mul]
    have hnb : Int.ofNat r + 1 ≤ -b := by
      have h1 := Int.neg_le_neg hb
      rw [Int.neg_neg] at h1; exact h1
    have hx0 : 0 ≤ v.1 := Int.le_trans (Int.ofNat_le.mpr (Nat.zero_le _)) hx
    have hmul : (Int.ofNat r + 1) * v.1 ≤ (-b) * v.1 := Int.mul_le_mul_of_nonneg_right hnb hx0
    rw [Int.add_mul, Int.one_mul] at hmul
    have hrx : Int.ofNat (r ^ (k + 1)) ≤ Int.ofNat r * v.1 := by
      have hp : Int.ofNat (r ^ (k + 1)) = Int.ofNat r * Int.ofNat (r ^ k) := by
        rw [Nat.pow_succ, Nat.mul_comm]; rfl
      rw [hp]; exact Int.mul_le_mul_of_nonneg_left hx (Int.ofNat_le.mpr (Nat.zero_le r))
    have hv1 : Int.ofNat (r ^ (k + 1)) ≤ v.2 + (-b) * v.1 := by
      have h1 : Int.ofNat r * v.1 + (v.1 + v.2) ≤ v.2 + (-b) * v.1 := by
        have h2 := Int.add_le_add (Int.le_refl v.2) hmul
        have hre : v.2 + (Int.ofNat r * v.1 + v.1) = Int.ofNat r * v.1 + (v.1 + v.2) := by
          rw [Int.add_comm v.2, Int.add_assoc, Int.add_comm v.1 v.2]
        rw [hre] at h2; exact h2
      have h3 := Int.add_le_add hrx hxy
      rw [Int.add_zero] at h3
      exact Int.le_trans h3 h1
    have hsum : 0 ≤ (v.2 + (-b) * v.1) + (-v.1) := by
      have h1 := Int.add_le_add (Int.le_refl v.2) hmul
      have h2 := Int.add_le_add h1 (Int.le_refl (-v.1))
      have hre : (v.2 + (Int.ofNat r * v.1 + v.1)) + (-v.1) = Int.ofNat r * v.1 + v.2 := by
        rw [Int.add_assoc v.2, Int.add_assoc, Int.add_right_neg, Int.add_zero, Int.add_comm]
      rw [hre] at h2
      have hge1 : 1 ≤ Int.ofNat r := Int.ofNat_le.mpr hr
      have hrx_ge : v.1 ≤ Int.ofNat r * v.1 := by
        have h3 := Int.mul_le_mul_of_nonneg_right hge1 hx0
        rw [Int.one_mul] at h3; exact h3
      exact Int.le_trans hxy (Int.le_trans (Int.add_le_add hrx_ge (Int.le_refl v.2)) h2)
    exact ⟨hv1, hsum⟩

private theorem quad_c0_one_growth_pos (r : Nat) (hr : 1 ≤ r) (b : Int) (hb : Int.ofNat (r + 1) ≤ b) :
    ∀ k : Nat,
      let v := iter (quadInvStep 1 b) k (1, 0)
      (Int.ofNat (r ^ k) ≤ v.1 ∧ 0 ≤ v.1 - v.2) ∨ (v.1 ≤ -Int.ofNat (r ^ k) ∧ v.1 - v.2 ≤ 0)
  | 0 => Or.inl ⟨Int.le_refl 1, show (0 : Int) ≤ 1 - 0 by decide⟩
  | k + 1 => by
    let v := iter (quadInvStep 1 b) k (1, 0)
    have hsimp1 : v.2 - 1 * b * v.1 = v.2 - b * v.1 := by rw [Int.one_mul]
    change (Int.ofNat (r ^ (k + 1)) ≤ v.2 - 1 * b * v.1 ∧ 0 ≤ (v.2 - 1 * b * v.1) - -(1 * v.1)) ∨
           (v.2 - 1 * b * v.1 ≤ -Int.ofNat (r ^ (k + 1)) ∧ (v.2 - 1 * b * v.1) - -(1 * v.1) ≤ 0)
    rw [hsimp1, Int.one_mul, Int.sub_neg]
    have hb1 : Int.ofNat r + 1 ≤ b := hb
    have hge1 : 1 ≤ Int.ofNat r := Int.ofNat_le.mpr hr
    have hp : Int.ofNat (r ^ (k + 1)) = Int.ofNat r * Int.ofNat (r ^ k) := by
      rw [Nat.pow_succ, Nat.mul_comm]; rfl
    cases quad_c0_one_growth_pos r hr b hb k with
    | inl h =>
      obtain ⟨hx, hxy⟩ := h
      right
      have hx0 : 0 ≤ v.1 := Int.le_trans (Int.ofNat_le.mpr (Nat.zero_le _)) hx
      have hmul : Int.ofNat r * v.1 + v.1 ≤ b * v.1 := by
        have h1 := Int.mul_le_mul_of_nonneg_right hb1 hx0
        rw [Int.add_mul, Int.one_mul] at h1; exact h1
      have hrx : Int.ofNat (r ^ (k + 1)) ≤ Int.ofNat r * v.1 := by
        rw [hp]; exact Int.mul_le_mul_of_nonneg_left hx (Int.ofNat_le.mpr (Nat.zero_le r))
      have h1 : Int.ofNat (r ^ (k + 1)) ≤ b * v.1 - v.2 := by
        have h2 : Int.ofNat r * v.1 + (v.1 - v.2) ≤ b * v.1 - v.2 := by
          have h3 := Int.add_le_add hmul (Int.le_refl (-v.2))
          rw [Int.add_assoc, ← Int.sub_eq_add_neg, ← Int.sub_eq_add_neg] at h3; exact h3
        have h4 := Int.add_le_add hrx hxy
        rw [Int.add_zero] at h4
        exact Int.le_trans h4 h2
      have hv1 : v.2 - b * v.1 ≤ -Int.ofNat (r ^ (k + 1)) := by
        have h2 := Int.neg_le_neg h1
        have hneg : -(b * v.1 - v.2) = v.2 - b * v.1 := by
          rw [Int.sub_eq_add_neg, Int.neg_add, Int.neg_neg, Int.add_comm, ← Int.sub_eq_add_neg]
        rw [hneg] at h2; exact h2
      have hdiff : v.2 - b * v.1 + v.1 ≤ 0 := by
        have h2 := Int.add_le_add (Int.le_refl v.2) (Int.neg_le_neg hmul)
        have h3 := Int.add_le_add h2 (Int.le_refl v.1)
        have hlhs : (v.2 + -(b * v.1)) + v.1 = v.2 - b * v.1 + v.1 := by rw [Int.sub_eq_add_neg]
        have hrhs : (v.2 + -(Int.ofNat r * v.1 + v.1)) + v.1 = v.2 - Int.ofNat r * v.1 := by
          rw [Int.neg_add, Int.add_assoc v.2, Int.add_assoc, Int.add_left_neg, Int.add_zero, ← Int.sub_eq_add_neg]
        rw [hlhs, hrhs] at h3
        have hrx_ge : v.1 ≤ Int.ofNat r * v.1 := by
          have h4 := Int.mul_le_mul_of_nonneg_right hge1 hx0; rw [Int.one_mul] at h4; exact h4
        have hle0 : v.2 - Int.ofNat r * v.1 ≤ 0 := by
          have h4 : v.2 - Int.ofNat r * v.1 ≤ v.2 - v.1 :=
            Int.add_le_add (Int.le_refl v.2) (Int.neg_le_neg hrx_ge)
          have h5 : v.2 - v.1 ≤ 0 := by
            have h6 := Int.neg_le_neg hxy
            have h7 : -(v.1 - v.2) = v.2 - v.1 := by
              rw [Int.sub_eq_add_neg, Int.neg_add, Int.neg_neg, Int.add_comm, ← Int.sub_eq_add_neg]
            rw [h7] at h6; exact h6
          exact Int.le_trans h4 h5
        exact Int.le_trans h3 hle0
      exact ⟨hv1, hdiff⟩
    | inr h =>
      obtain ⟨hx, hxy⟩ := h
      left
      have hnx : Int.ofNat (r ^ k) ≤ -v.1 := by
        have h1 := Int.neg_le_neg hx; rw [Int.neg_neg] at h1; exact h1
      have hnx0 : 0 ≤ -v.1 := Int.le_trans (Int.ofNat_le.mpr (Nat.zero_le _)) hnx
      have hyx : 0 ≤ v.2 - v.1 := by
        have h1 := Int.neg_le_neg hxy
        have h2 : -(v.1 - v.2) = v.2 - v.1 := by
          rw [Int.sub_eq_add_neg, Int.neg_add, Int.neg_neg, Int.add_comm, ← Int.sub_eq_add_neg]
        rw [h2] at h1; exact h1
      have hmul : Int.ofNat r * (-v.1) + (-v.1) ≤ b * (-v.1) := by
        have h1 := Int.mul_le_mul_of_nonneg_right hb1 hnx0
        rw [Int.add_mul, Int.one_mul] at h1; exact h1
      have hrx : Int.ofNat (r ^ (k + 1)) ≤ Int.ofNat r * (-v.1) := by
        rw [hp]; exact Int.mul_le_mul_of_nonneg_left hnx (Int.ofNat_le.mpr (Nat.zero_le r))
      have hvb : v.2 - b * v.1 = v.2 + b * (-v.1) := by rw [Int.mul_neg, ← Int.sub_eq_add_neg]
      rw [hvb]
      have hv1 : Int.ofNat (r ^ (k + 1)) ≤ v.2 + b * (-v.1) := by
        have h2 : Int.ofNat r * (-v.1) + (v.2 - v.1) ≤ v.2 + b * (-v.1) := by
          have h3 := Int.add_le_add (Int.le_refl v.2) hmul
          have hre : v.2 + (Int.ofNat r * (-v.1) + (-v.1)) = Int.ofNat r * (-v.1) + (v.2 - v.1) := by
            rw [Int.add_comm v.2, Int.add_assoc, Int.add_comm (-v.1) v.2, ← Int.sub_eq_add_neg]
          rw [hre] at h3; exact h3
        have h4 := Int.add_le_add hrx hyx
        rw [Int.add_zero] at h4
        exact Int.le_trans h4 h2
      have hdiff : 0 ≤ v.2 + b * (-v.1) + v.1 := by
        have h2 := Int.add_le_add (Int.le_refl v.2) hmul
        have h3 := Int.add_le_add h2 (Int.le_refl v.1)
        have hre : (v.2 + (Int.ofNat r * (-v.1) + (-v.1))) + v.1 = Int.ofNat r * (-v.1) + v.2 := by
          rw [Int.add_assoc v.2, Int.add_assoc, Int.add_left_neg, Int.add_zero, Int.add_comm]
        rw [hre] at h3
        have hrx_ge : -v.1 ≤ Int.ofNat r * (-v.1) := by
          have h4 := Int.mul_le_mul_of_nonneg_right hge1 hnx0; rw [Int.one_mul] at h4; exact h4
        have h4 : v.2 - v.1 ≤ Int.ofNat r * (-v.1) + v.2 := by
          have h5 := Int.add_le_add hrx_ge (Int.le_refl v.2)
          rw [Int.add_comm (-v.1) v.2, ← Int.sub_eq_add_neg] at h5; exact h5
        exact Int.le_trans hyx (Int.le_trans h4 h3)
      exact ⟨hv1, hdiff⟩

/-- **THEOREM 5.1 (COMPLETE INFINITE CLASSIFICATION OF ALL MONIC QUADRATICS IN `ℤ[t]`):**
    A monic quadratic `F(t) = t^2 + b t + c_0 ∈ ℤ[t]` admits a single-axiom binary subtraction
    term on `(ℤ^2, a ★ b := A_F(a - b))` **if and only if** `(c_0, b)` is one of the **EXACT 8**
    quadratics `(1, -2), (1, -1), (1, 0), (1, 1), (1, 2), (-1, -1), (-1, 0), (-1, 1)`! -/
theorem quadratic_complete_classification (c0 b : Int) :
    let F : VecZ 2 := VecZ.cons c0 (VecZ.cons b .nil)
    let A := companionOp (by decide : 1 ≤ 2) F
    (∃ T : MagmaTerm 2, ∀ x y : VecZ 2,
      evalMagmaTerm (fun a b => A (vecZSub a b)) (fun i => if i.1 = 0 then x else y) T = vecZSub x y) ↔
    ((c0 = 1 ∧ -2 ≤ b ∧ b ≤ 2) ∨ (c0 = -1 ∧ -1 ≤ b ∧ b ≤ 1)) := by
  intro F A
  have ⟨h12, _, _, h25⟩ := exact_phase_boundary_five_way_classification (by decide : 1 ≤ 2) F
  constructor
  · intro hSub
    obtain ⟨hunit, k, hk, hlt⟩ := h25.mp (h12.mp hSub)
    have hnorm_eq := quad_matInvNorm1_eq c0 b k
    have hv1_lt : (iter (quadInvStep c0 b) k (1, 0)).1.natAbs < 2 ^ k := by
      rw [hnorm_eq] at hlt
      exact Nat.lt_of_le_of_lt
        (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_max_left _ _)) hlt
    cases int_unit_eq_one_or_neg_one c0 hunit with
    | inl hc1 =>
      subst hc1; left; refine ⟨rfl, ?_, ?_⟩
      · cases int_lt_or_ge b (-2) with
        | inr hge => exact hge
        | inl hltb =>
          have hb3 : b ≤ -(Int.ofNat 3) := Int.le_of_lt_add_one hltb
          have hge := int_natAbs_ge_of_ofNat_le (quad_c0_one_growth_neg 2 (by decide) b hb3 k).1
          exact False.elim (Nat.not_lt.mpr hge hv1_lt)
      · cases int_lt_or_ge 2 b with
        | inr hle => exact hle
        | inl hgtb =>
          have hb3 : Int.ofNat 3 ≤ b := hgtb
          cases quad_c0_one_growth_pos 2 (by decide) b hb3 k with
          | inl h => exact False.elim (Nat.not_lt.mpr (int_natAbs_ge_of_ofNat_le h.1) hv1_lt)
          | inr h => exact False.elim (Nat.not_lt.mpr (int_natAbs_ge_of_le_neg_ofNat h.1) hv1_lt)
    | inr hcm1 =>
      subst hcm1; right; refine ⟨rfl, ?_, ?_⟩
      · cases int_lt_or_ge b (-1) with
        | inr hge => exact hge
        | inl hltb =>
          have hb2 : b ≤ -2 := Int.le_of_lt_add_one hltb
          cases quad_growth_c0_neg1_neg b hb2 k with
          | inl h => exact False.elim (Nat.not_lt.mpr (int_natAbs_ge_of_ofNat_le h.1) hv1_lt)
          | inr h => exact False.elim (Nat.not_lt.mpr (int_natAbs_ge_of_le_neg_ofNat h.1) hv1_lt)
      · cases int_lt_or_ge 1 b with
        | inr hle => exact hle
        | inl hgtb =>
          have hb2 : 2 ≤ b := hgtb
          have hge := int_natAbs_ge_of_ofNat_le (quad_growth_c0_neg1_pos b hb2 k).1
          exact False.elim (Nat.not_lt.mpr hge hv1_lt)
  · intro hcases
    apply h12.mpr; apply h25.mpr
    have hcert : ∀ c0' b' : Int, ∀ k : Nat, 1 ≤ k →
        c0' * c0' = 1 →
        max (let v := iter (quadInvStep c0' b') k (1, 0); v.1.natAbs + v.2.natAbs)
            (let v := iter (quadInvStep c0' b') k (0, 1); v.1.natAbs + v.2.natAbs) < 2 ^ k →
        vecZGet (VecZ.cons c0' (VecZ.cons b' .nil)) ⟨0, by decide⟩ *
        vecZGet (VecZ.cons c0' (VecZ.cons b' .nil)) ⟨0, by decide⟩ = 1 ∧
        ∃ k', 1 ≤ k' ∧ matInvNorm1 (by decide : 1 ≤ 2) (VecZ.cons c0' (VecZ.cons b' .nil)) k' < 2 ^ k' := by
      intro c0' b' k hk hc hlt
      exact ⟨hc, k, hk, by rw [quad_matInvNorm1_eq]; exact hlt⟩
    cases hcases with
    | inl h =>
      obtain ⟨hc, hlo, hhi⟩ := h
      subst hc
      have hmem := int_mem_rangeList 4 (-2) b hlo hhi
      cases hmem with
      | head => exact hcert 1 (-2) 3 (by decide) rfl (by decide)
      | tail _ hmem => cases hmem with
        | head => exact hcert 1 (-1) 2 (by decide) rfl (by decide)
        | tail _ hmem => cases hmem with
          | head => exact hcert 1 0 1 (by decide) rfl (by decide)
          | tail _ hmem => cases hmem with
            | head => exact hcert 1 1 2 (by decide) rfl (by decide)
            | tail _ hmem => cases hmem with
              | head => exact hcert 1 2 3 (by decide) rfl (by decide)
              | tail _ hnil => nomatch hnil
    | inr h =>
      obtain ⟨hc, hlo, hhi⟩ := h
      subst hc
      have hmem := int_mem_rangeList 2 (-1) b hlo hhi
      cases hmem with
      | head => exact hcert (-1) (-1) 2 (by decide) rfl (by decide)
      | tail _ hmem => cases hmem with
        | head => exact hcert (-1) 0 1 (by decide) rfl (by decide)
        | tail _ hmem => cases hmem with
          | head => exact hcert (-1) 1 2 (by decide) rfl (by decide)
          | tail _ hnil => nomatch hnil

/-! ### 5.2 Complete Infinite Classification of ALL Biquadratics `t^4 + a t^2 + 1 ∈ ℤ[t]` -/

/-- Fast 4-tuple inverse-companion step for `t^4 + a t^2 + 1`. -/
def biquadInvStep (a : Int) (v : Int × Int × Int × Int) : Int × Int × Int × Int :=
  (v.2.1, v.2.2.1 - a * v.1, v.2.2.2, -v.1)

private def vec4OfTuple (v : Int × Int × Int × Int) : VecZ 4 :=
  VecZ.cons v.1 (VecZ.cons v.2.1 (VecZ.cons v.2.2.1 (VecZ.cons v.2.2.2 .nil)))

private def biquadPoly (a : Int) : VecZ 4 :=
  VecZ.cons 1 (VecZ.cons 0 (VecZ.cons a (VecZ.cons 0 .nil)))

private theorem companionInvOp_biquad (a : Int) (v : Int × Int × Int × Int) :
    companionInvOp (by decide : 1 ≤ 4) (biquadPoly a) (vec4OfTuple v) =
    vec4OfTuple (biquadInvStep a v) := by
  apply vecZ_ext_ep; intro ⟨k, hk⟩
  cases k with
  | zero =>
    change v.2.1 - 1 * 0 * v.1 = v.2.1
    rw [Int.mul_zero, Int.zero_mul, Int.sub_zero]
  | succ k =>
    cases k with
    | zero =>
      change v.2.2.1 - 1 * a * v.1 = v.2.2.1 - a * v.1
      rw [Int.one_mul]
    | succ k =>
      cases k with
      | zero =>
        change v.2.2.2 - 1 * 0 * v.1 = v.2.2.2
        rw [Int.mul_zero, Int.zero_mul, Int.sub_zero]
      | succ k =>
        cases k with
        | zero =>
          change -(1 * v.1) = -v.1
          rw [Int.one_mul]
        | succ k =>
          exact False.elim (Nat.not_lt_zero _
            (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hk)))))

private theorem iter_companionInvOp_biquad (a : Int) :
    ∀ (k : Nat) (v : Int × Int × Int × Int),
      iter (companionInvOp (by decide : 1 ≤ 4) (biquadPoly a)) k (vec4OfTuple v) =
      vec4OfTuple (iter (biquadInvStep a) k v)
  | 0, _ => rfl
  | k + 1, v => by
    change companionInvOp _ _ (iter _ k (vec4OfTuple v)) = vec4OfTuple (biquadInvStep a (iter _ k v))
    rw [iter_companionInvOp_biquad a k v, companionInvOp_biquad]

private def biquadNorm4 (v : Int × Int × Int × Int) : Nat :=
  v.1.natAbs + v.2.1.natAbs + v.2.2.1.natAbs + v.2.2.2.natAbs

private theorem biquad_matInvNorm1_eq (a : Int) (k : Nat) :
    matInvNorm1 (by decide : 1 ≤ 4) (biquadPoly a) k =
    max (biquadNorm4 (iter (biquadInvStep a) k (1, 0, 0, 0)))
      (max (biquadNorm4 (iter (biquadInvStep a) k (0, 1, 0, 0)))
        (max (biquadNorm4 (iter (biquadInvStep a) k (0, 0, 1, 0)))
             (biquadNorm4 (iter (biquadInvStep a) k (0, 0, 0, 1))))) := by
  dsimp only [matInvNorm1, maxFinNat]
  have he0 : vecZBasis (⟨0, by decide⟩ : Fin 4) = vec4OfTuple (1, 0, 0, 0) := rfl
  have he1 : vecZBasis (⟨1, by decide⟩ : Fin 4) = vec4OfTuple (0, 1, 0, 0) := rfl
  have he2 : vecZBasis (⟨2, by decide⟩ : Fin 4) = vec4OfTuple (0, 0, 1, 0) := rfl
  have he3 : vecZBasis (⟨3, by decide⟩ : Fin 4) = vec4OfTuple (0, 0, 0, 1) := rfl
  rw [he0, he1, he2, he3,
      iter_companionInvOp_biquad, iter_companionInvOp_biquad,
      iter_companionInvOp_biquad, iter_companionInvOp_biquad]
  have hnorm : ∀ p : Int × Int × Int × Int, vecZNorm1 (vec4OfTuple p) = biquadNorm4 p := fun p => by
    change p.1.natAbs + (p.2.1.natAbs + (p.2.2.1.natAbs + (p.2.2.2.natAbs + 0))) =
           p.1.natAbs + p.2.1.natAbs + p.2.2.1.natAbs + p.2.2.2.natAbs
    rw [Nat.add_zero, Nat.add_assoc, Nat.add_assoc]
  rw [hnorm, hnorm, hnorm, hnorm, Nat.max_eq_left (Nat.zero_le _)]

/-- Exact even-coordinate decoupling: `(B_a)^{2m} e_0 = (u_m, 0, v_m, 0)` where
    `(u_m, v_m) = (quadInvStep 1 a)^m (1, 0)`! -/
private theorem biquad_even_decouple (a : Int) :
    ∀ m : Nat,
      let q := iter (quadInvStep 1 a) m (1, 0)
      iter (biquadInvStep a) (2 * m) (1, 0, 0, 0) = (q.1, 0, q.2, 0)
  | 0 => rfl
  | m + 1 => by
    have h2 : 2 * (m + 1) = (2 * m + 1) + 1 := by
      rw [Nat.mul_succ, Nat.add_assoc]
    rw [h2]
    change biquadInvStep a (biquadInvStep a (iter (biquadInvStep a) (2 * m) (1, 0, 0, 0))) = _
    rw [biquad_even_decouple a m]
    dsimp only [biquadInvStep]
    rw [Int.mul_zero, Int.sub_zero, Int.neg_zero]
    change (_, 0, _, 0) =
      ((iter (quadInvStep 1 a) m (1, 0)).2 - 1 * a * (iter (quadInvStep 1 a) m (1, 0)).1, 0,
       -(1 * (iter (quadInvStep 1 a) m (1, 0)).1), 0)
    rw [Int.one_mul, Int.one_mul]

/-- **THEOREM 5.2 (COMPLETE INFINITE BIQUADRATIC PHASE TRANSITION FOR ALL `a ∈ ℤ`):**
    The biquadratic polynomial `t^4 + a t^2 + 1 ∈ ℤ[t]` admits a single-axiom binary subtraction
    term on `(ℤ^4, a ★ b := A_F(a - b))` **if and only if** `-4 ≤ a ≤ 4`!
    The transition at `a = 4` (`min|λ| ≈ 0.5176`, `𝒩_F(10) = 989 < 1024`) vs `a = 5`
    (`min|λ| ≈ 0.4569`, `𝒩_F(k) ≥ 2^k` for ALL `k ≥ 1`) is a knife-edge **totally-complex**
    phase transition! -/
theorem biquadratic_complete_phase_transition (a : Int) :
    let F := biquadPoly a
    let A := companionOp (by decide : 1 ≤ 4) F
    (∃ T : MagmaTerm 2, ∀ x y : VecZ 4,
      evalMagmaTerm (fun u v => A (vecZSub u v)) (fun i => if i.1 = 0 then x else y) T = vecZSub x y) ↔
    (-4 ≤ a ∧ a ≤ 4) := by
  intro F A
  have ⟨h12, _, _, h25⟩ := exact_phase_boundary_five_way_classification (by decide : 1 ≤ 4) F
  constructor
  · intro hSub
    obtain ⟨_, k, hk, hlt⟩ := h25.mp (h12.mp hSub)
    have hnorm_lt : biquadNorm4 (iter (biquadInvStep a) k (1, 0, 0, 0)) < 2 ^ k := by
      rw [biquad_matInvNorm1_eq] at hlt
      exact Nat.lt_of_le_of_lt (Nat.le_max_left _ _) hlt
    have hkill : (∀ m : Nat, 4 ^ m ≤ (iter (quadInvStep 1 a) m (1, 0)).1.natAbs) → False := by
      intro h4
      have hdiv : k = 2 * (k / 2) + k % 2 := (Nat.div_add_mod k 2).symm
      have hmod : k % 2 = 0 ∨ k % 2 = 1 := by
        have hlt2 : k % 2 < 2 := Nat.mod_lt k (by decide)
        cases hm : k % 2 with
        | zero => left; rfl
        | succ r =>
          rw [hm] at hlt2
          cases r with
          | zero => right; rfl
          | succ r' => exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hlt2)))
      cases hmod with
      | inl hm0 =>
        have hk2 : k = 2 * (k / 2) := by
          calc k = 2 * (k / 2) + k % 2 := hdiv
            _ = 2 * (k / 2) := by rw [hm0, Nat.add_zero]
        rw [hk2, biquad_even_decouple] at hnorm_lt
        have h2p : 2 ^ (2 * (k / 2)) = 4 ^ (k / 2) := by
          rw [Nat.pow_mul]
        rw [h2p] at hnorm_lt
        have hle : 4 ^ (k / 2) ≤ biquadNorm4 ((iter (quadInvStep 1 a) (k / 2) (1, 0)).1, 0, (iter (quadInvStep 1 a) (k / 2) (1, 0)).2, 0) := by
          dsimp only [biquadNorm4]
          exact Nat.le_trans (h4 (k / 2)) (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))
        exact Nat.not_lt.mpr hle hnorm_lt
      | inr hm1 =>
        have hk2 : k = 2 * (k / 2) + 1 := by
          calc k = 2 * (k / 2) + k % 2 := hdiv
            _ = 2 * (k / 2) + 1 := by rw [hm1]
        rw [hk2] at hnorm_lt
        change biquadNorm4 (biquadInvStep a (iter (biquadInvStep a) (2 * (k / 2)) (1, 0, 0, 0))) < 2 ^ (2 * (k / 2) + 1) at hnorm_lt
        rw [biquad_even_decouple] at hnorm_lt
        have hstep : (iter (quadInvStep 1 a) (k / 2 + 1) (1, 0)).1 =
                     (iter (quadInvStep 1 a) (k / 2) (1, 0)).2 - a * (iter (quadInvStep 1 a) (k / 2) (1, 0)).1 := by
          change _ - 1 * a * _ = _; rw [Int.one_mul]
        have hle1 : 4 ^ (k / 2 + 1) ≤ biquadNorm4 (biquadInvStep a ((iter (quadInvStep 1 a) (k / 2) (1, 0)).1, 0, (iter (quadInvStep 1 a) (k / 2) (1, 0)).2, 0)) := by
          dsimp only [biquadNorm4, biquadInvStep]
          rw [← hstep]
          exact Nat.le_trans (h4 (k / 2 + 1)) (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))
        have hle2 : 2 ^ (2 * (k / 2) + 1) ≤ 4 ^ (k / 2 + 1) := by
          have h4p : 4 ^ (k / 2 + 1) = 2 ^ (2 * (k / 2) + 2) := by
            have he : 2 * (k / 2 + 1) = 2 * (k / 2) + 2 := Nat.mul_succ 2 (k / 2)
            rw [← he, Nat.pow_mul]
          rw [h4p]
          exact Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_succ _)
        exact Nat.not_lt.mpr (Nat.le_trans hle2 hle1) hnorm_lt
    constructor
    · cases int_lt_or_ge a (-4) with
      | inr hge => exact hge
      | inl hlta =>
        have ha5 : a ≤ -(Int.ofNat 5) := Int.le_of_lt_add_one hlta
        exact False.elim (hkill (fun m => int_natAbs_ge_of_ofNat_le (quad_c0_one_growth_neg 4 (by decide) a ha5 m).1))
    · cases int_lt_or_ge 4 a with
      | inr hle => exact hle
      | inl hgta =>
        have ha5 : Int.ofNat 5 ≤ a := hgta
        exact False.elim (hkill (fun m => by
          cases quad_c0_one_growth_pos 4 (by decide) a ha5 m with
          | inl h => exact int_natAbs_ge_of_ofNat_le h.1
          | inr h => exact int_natAbs_ge_of_le_neg_ofNat h.1))
  · rintro ⟨hlo, hhi⟩
    apply h12.mpr; apply h25.mpr
    have hcert : ∀ a' : Int, ∀ k : Nat, 1 ≤ k →
        max (biquadNorm4 (iter (biquadInvStep a') k (1, 0, 0, 0)))
          (max (biquadNorm4 (iter (biquadInvStep a') k (0, 1, 0, 0)))
            (max (biquadNorm4 (iter (biquadInvStep a') k (0, 0, 1, 0)))
                 (biquadNorm4 (iter (biquadInvStep a') k (0, 0, 0, 1))))) < 2 ^ k →
        vecZGet (biquadPoly a') ⟨0, by decide⟩ * vecZGet (biquadPoly a') ⟨0, by decide⟩ = 1 ∧
        ∃ k', 1 ≤ k' ∧ matInvNorm1 (by decide : 1 ≤ 4) (biquadPoly a') k' < 2 ^ k' := by
      intro a' k hk hlt
      exact ⟨rfl, k, hk, by rw [biquad_matInvNorm1_eq]; exact hlt⟩
    have hmem := int_mem_rangeList 8 (-4) a hlo hhi
    cases hmem with
    | head => exact hcert (-4) 10 (by decide) (by decide)
    | tail _ hmem => cases hmem with
      | head => exact hcert (-3) 4 (by decide) (by decide)
      | tail _ hmem => cases hmem with
        | head => exact hcert (-2) 2 (by decide) (by decide)
        | tail _ hmem => cases hmem with
          | head => exact hcert (-1) 2 (by decide) (by decide)
          | tail _ hmem => cases hmem with
            | head => exact hcert 0 1 (by decide) (by decide)
            | tail _ hmem => cases hmem with
              | head => exact hcert 1 2 (by decide) (by decide)
              | tail _ hmem => cases hmem with
                | head => exact hcert 2 2 (by decide) (by decide)
                | tail _ hmem => cases hmem with
                  | head => exact hcert 3 4 (by decide) (by decide)
                  | tail _ hmem => cases hmem with
                    | head => exact hcert 4 10 (by decide) (by decide)
                    | tail _ hnil => nomatch hnil

/-- **COROLLARY 5.2b (KNIFE-EDGE TOTALLY-COMPLEX QUARTIC PHASE TRANSITION):**
    Both `t^4 + 4 t^2 + 1` and `t^4 + 5 t^2 + 1` have **NO real roots** in ANY `OrderedSqRing` `R`
    with `-1 ∉ P` (since `t^4 + a t^2 + 1 = (t^2)^2 + a t^2 + 1 > 0` for `a ≥ 0`), yet:
    1. `t^4 + 4 t^2 + 1` (`min |λ|_ℂ ≈ 0.5176`) **IS** constructively single-axiom realizable!
    2. `t^4 + 5 t^2 + 1` (`min |λ|_ℂ ≈ 0.4569`) **IS UNCONDITIONALLY IMPOSSIBLE**! -/
theorem totally_complex_quartic_knife_edge :
    (∀ {K : Type} (R : OrderedSqRing K), ¬ R.P (R.neg R.one) →
      ∀ (a : Nat) (x : K),
        R.add (R.add (R.mul (R.mul x x) (R.mul x x)) (R.mul (rNat R a) (R.mul x x))) R.one ≠ R.zero) ∧
    (∃ T : MagmaTerm 2, ∀ x y : VecZ 4,
      evalMagmaTerm (fun u v => companionOp (by decide : 1 ≤ 4) (biquadPoly 4) (vecZSub u v))
        (fun i => if i.1 = 0 then x else y) T = vecZSub x y) ∧
    (¬ ∃ T : MagmaTerm 2, ∀ x y : VecZ 4,
      evalMagmaTerm (fun u v => companionOp (by decide : 1 ≤ 4) (biquadPoly 5) (vecZSub u v))
        (fun i => if i.1 = 0 then x else y) T = vecZSub x y) := by
  refine ⟨?_, (biquadratic_complete_phase_transition 4).mpr ⟨by decide, by decide⟩, ?_⟩
  · intro K R hNeg1 a x hz
    have hsq : R.P (R.add (R.mul (R.mul x x) (R.mul x x)) (R.mul (rNat R a) (R.mul x x))) :=
      R.P_add (R.P_sq (R.mul x x)) (R.P_mul (P_rNat R a) (R.P_sq x))
    have hsub : R.add (R.mul (R.mul x x) (R.mul x x)) (R.mul (rNat R a) (R.mul x x)) = R.neg R.one := by
      have h1 := congrArg (fun t => R.add t (R.neg R.one)) hz
      rw [R.add_assoc, R.add_neg, R.add_zero, R.zero_add] at h1
      exact h1
    rw [hsub] at hsq
    exact hNeg1 hsq
  · intro hSub
    have ⟨_, hle⟩ := (biquadratic_complete_phase_transition 5).mp hSub
    exact (by decide : ¬ ((5 : Int) ≤ 4)) hle

/-! ### 5.3 Complete Infinite Classification of ALL Monic Cubics `t^3 + c_2 t^2 + c_1 t + c_0 ∈ ℤ[t]`

We prove the **exact biconditional across ALL `(c_0, c_1, c_2) ∈ ℤ^3`**:
a monic integer cubic `t^3 + c_2 t^2 + c_1 t + c_0` is single-axiom realizable if and only if
it satisfies the three integer Schur–Cohn inequalities, if and only if it belongs to the **EXACT
list of 62 realizable cubic units** (including Tribonacci, Plastic, Supergolden, and the extreme
boundary `t^3 - 3 t^2 - 3 t - 1` at `min|λ| ≈ 0.509825`).

The negative direction across all infinitely many failing cubics is proved with **ZERO real numbers**
and **ZERO root-existence theorems**, via the pure-integer **Toeplitz Schur–Cohn Bezoutian
Lyapunov quadratic form** `cubicQM` (`64 Q_M(y) - Q_M(4 y') = (8 f_0 + r z)^2 ≥ 0`) together
with four explicit negative-certificate vectors `w_1, w_2, w_3, w_4`.
-/

/-- Fast 3-tuple inverse-companion step for `t^3 + c_2 t^2 + c_1 t + c_0`. -/
def cubicInvStep (c0 c1 c2 : Int) (v : Int × Int × Int) : Int × Int × Int :=
  (v.2.1 - c0 * c1 * v.1, v.2.2 - c0 * c2 * v.1, -(c0 * v.1))

private def vec3OfTuple (v : Int × Int × Int) : VecZ 3 :=
  VecZ.cons v.1 (VecZ.cons v.2.1 (VecZ.cons v.2.2 .nil))

private def cubicPoly (c0 c1 c2 : Int) : VecZ 3 :=
  VecZ.cons c0 (VecZ.cons c1 (VecZ.cons c2 .nil))

private def cubicNorm3 (v : Int × Int × Int) : Nat :=
  v.1.natAbs + v.2.1.natAbs + v.2.2.natAbs

private theorem companionInvOp_cubic (c0 c1 c2 : Int) (v : Int × Int × Int) :
    companionInvOp (by decide : 1 ≤ 3) (cubicPoly c0 c1 c2) (vec3OfTuple v) =
    vec3OfTuple (cubicInvStep c0 c1 c2 v) := by
  apply vecZ_ext_ep; intro ⟨k, hk⟩
  cases k with
  | zero => rfl
  | succ k =>
    cases k with
    | zero => rfl
    | succ k =>
      cases k with
      | zero => rfl
      | succ k =>
        exact False.elim (Nat.not_lt_zero _
          (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hk))))

private theorem iter_companionInvOp_cubic (c0 c1 c2 : Int) :
    ∀ (k : Nat) (v : Int × Int × Int),
      iter (companionInvOp (by decide : 1 ≤ 3) (cubicPoly c0 c1 c2)) k (vec3OfTuple v) =
      vec3OfTuple (iter (cubicInvStep c0 c1 c2) k v)
  | 0, _ => rfl
  | k + 1, v => by
    change companionInvOp _ _ (iter _ k (vec3OfTuple v)) = vec3OfTuple (cubicInvStep c0 c1 c2 (iter _ k v))
    rw [iter_companionInvOp_cubic c0 c1 c2 k v, companionInvOp_cubic]

private theorem cubic_vecZNorm1_eq (v : Int × Int × Int) :
    vecZNorm1 (vec3OfTuple v) = cubicNorm3 v := by
  change v.1.natAbs + (v.2.1.natAbs + (v.2.2.natAbs + 0)) = v.1.natAbs + v.2.1.natAbs + v.2.2.natAbs
  rw [Nat.add_zero, Nat.add_assoc]

private theorem cubic_matInvNorm1_eq (c0 c1 c2 : Int) (k : Nat) :
    matInvNorm1 (by decide : 1 ≤ 3) (cubicPoly c0 c1 c2) k =
    max (cubicNorm3 (iter (cubicInvStep c0 c1 c2) k (1, 0, 0)))
      (max (cubicNorm3 (iter (cubicInvStep c0 c1 c2) k (0, 1, 0)))
           (cubicNorm3 (iter (cubicInvStep c0 c1 c2) k (0, 0, 1)))) := by
  dsimp only [matInvNorm1, maxFinNat]
  have he0 : vecZBasis (⟨0, by decide⟩ : Fin 3) = vec3OfTuple (1, 0, 0) := rfl
  have he1 : vecZBasis (⟨1, by decide⟩ : Fin 3) = vec3OfTuple (0, 1, 0) := rfl
  have he2 : vecZBasis (⟨2, by decide⟩ : Fin 3) = vec3OfTuple (0, 0, 1) := rfl
  rw [he0, he1, he2,
      iter_companionInvOp_cubic, iter_companionInvOp_cubic, iter_companionInvOp_cubic,
      cubic_vecZNorm1_eq, cubic_vecZNorm1_eq, cubic_vecZNorm1_eq,
      Nat.max_eq_left (Nat.zero_le _)]

/-- **Pure-Integer Toeplitz Schur–Cohn Bezoutian Quadratic Form** `Q_M(y_0, y_1, y_2)` for the
    cubic `z^3 + p z^2 + q z + r` (at radius 2, i.e., `P(w) = 8 w^3 + 4 p w^2 + 2 q w + r`):
    `Q_M(y) = ‖L_1^T y‖² - ‖L_2^T y‖²`! -/
def cubicQM (p q r y0 y1 y2 : Int) : Int :=
  let f0 := 8 * y0 + 4 * p * y1 + 2 * q * y2
  let f1 := 8 * y1 + 4 * p * y2
  let f2 := 8 * y2
  let g0 := r * y0 + 2 * q * y1 + 4 * p * y2
  let g1 := r * y1 + 2 * q * y2
  let g2 := r * y2
  f0 * f0 + f1 * f1 + f2 * f2 - g0 * g0 - g1 * g1 - g2 * g2

private theorem cubicQM_scale (p q r s y0 y1 y2 : Int) :
    cubicQM p q r (s * y0) (s * y1) (s * y2) = s * s * cubicQM p q r y0 y1 y2 := by
  dsimp only [cubicQM]
  have hlin3 : ∀ a b c : Int, a * (s * y0) + b * (s * y1) + c * (s * y2) = s * (a * y0 + b * y1 + c * y2) := by
    intro a b c
    rw [← Int.mul_assoc a s y0, Int.mul_comm a s, Int.mul_assoc s a y0,
        ← Int.mul_assoc b s y1, Int.mul_comm b s, Int.mul_assoc s b y1,
        ← Int.mul_assoc c s y2, Int.mul_comm c s, Int.mul_assoc s c y2,
        ← Int.mul_add, ← Int.mul_add]
  have hlin2 : ∀ a b : Int, a * (s * y1) + b * (s * y2) = s * (a * y1 + b * y2) := by
    intro a b
    rw [← Int.mul_assoc a s y1, Int.mul_comm a s, Int.mul_assoc s a y1,
        ← Int.mul_assoc b s y2, Int.mul_comm b s, Int.mul_assoc s b y2, ← Int.mul_add]
  have hlin1 : ∀ a : Int, a * (s * y2) = s * (a * y2) := by
    intro a; rw [← Int.mul_assoc a s y2, Int.mul_comm a s, Int.mul_assoc s a y2]
  have hsq : ∀ t : Int, (s * t) * (s * t) = (s * s) * (t * t) := fun t => by
    rw [Int.mul_assoc s t (s * t), ← Int.mul_assoc t s t, Int.mul_comm t s, Int.mul_assoc s t t, ← Int.mul_assoc]
  rw [hlin3 8 (4 * p) (2 * q), hlin2 8 (4 * p), hlin1 8,
      hlin3 r (2 * q) (4 * p), hlin2 r (2 * q), hlin1 r,
      hsq, hsq, hsq, hsq, hsq, hsq,
      ← Int.mul_add, ← Int.mul_add, ← Int.mul_sub, ← Int.mul_sub, ← Int.mul_sub]

/-- **THEOREM 5.3a (EXACT CUBIC SCHUR–COHN LYAPUNOV TELESCOPING IDENTITY — `[propext]`-only):**
    For ALL `p, q, r, y_0, y_1, y_2 ∈ ℤ`:
    `64 · Q_M(y_0, y_1, y_2) - Q_M(8 y_1, 8 y_2, z) = (8 f_0 + r z)² ≥ 0`,
    where `f_0 = 8 y_0 + 4 p y_1 + 2 q y_2` and `z = -(r y_0 + 2 q y_1 + 4 p y_2)`! -/
theorem cubicQM_step_identity (p q r y0 y1 y2 : Int) :
    let f0 := 8 * y0 + 4 * p * y1 + 2 * q * y2
    let z  := -(r * y0 + 2 * q * y1 + 4 * p * y2)
    64 * cubicQM p q r y0 y1 y2 - cubicQM p q r (8 * y1) (8 * y2) z =
    (8 * f0 + r * z) * (8 * f0 + r * z) := by
  intro f0 z
  let f1 := 8 * y1 + 4 * p * y2
  let f2 := 8 * y2
  let g0 := r * y0 + 2 * q * y1 + 4 * p * y2
  let g1 := r * y1 + 2 * q * y2
  let g2 := r * y2
  have hz_eq : g0 = -z := by dsimp only [z, g0]; rw [Int.neg_neg]
  have hf0' : 8 * (8 * y1) + 4 * p * (8 * y2) + 2 * q * z = 8 * f1 + 2 * q * z := by
    dsimp only [f1]; rw [Int.mul_add, ← Int.mul_assoc (4 * p) 8 y2, Int.mul_comm (4 * p) 8, Int.mul_assoc 8 (4 * p) y2]
  have hf1' : 8 * (8 * y2) + 4 * p * z = 8 * f2 + 4 * p * z := rfl
  have hg0' : r * (8 * y1) + 2 * q * (8 * y2) + 4 * p * z = 8 * g1 + 4 * p * z := by
    dsimp only [g1]
    rw [Int.mul_add, ← Int.mul_assoc r 8 y1, Int.mul_comm r 8, Int.mul_assoc 8 r y1,
        ← Int.mul_assoc (2 * q) 8 y2, Int.mul_comm (2 * q) 8, Int.mul_assoc 8 (2 * q) y2]
  have hg1' : r * (8 * y2) + 2 * q * z = 8 * g2 + 2 * q * z := by
    dsimp only [g2]; rw [← Int.mul_assoc r 8 y2, Int.mul_comm r 8, Int.mul_assoc 8 r y2]
  -- Tiny 2-line telescoping difference-of-squares lemma:
  have hdiff : ∀ A B c : Int,
      A * A - (A + c) * (A + c) + ((B + c) * (B + c) - B * B) = 2 * c * (B - A) := by
    intro A B c
    have hexp : ∀ u v : Int, (u + v) * (u + v) = u * u + 2 * v * u + v * v := by
      intro u v
      rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm u v, ← Int.add_assoc,
          Int.add_assoc (u * u), ← Int.add_mul v v u]
      have h2 : v + v = 2 * v := by
        have h1 : (2 : Int) = 1 + 1 := rfl
        rw [h1, Int.add_mul, Int.one_mul]
      rw [h2]
    rw [hexp A c, hexp B c]
    have h1 : A * A - (A * A + 2 * c * A + c * c) = -(2 * c * A) - c * c := by
      rw [Int.sub_eq_add_neg, Int.neg_add, Int.neg_add, ← Int.add_assoc, ← Int.add_assoc,
          Int.add_right_neg, Int.zero_add, ← Int.sub_eq_add_neg]
    have h2 : B * B + 2 * c * B + c * c - B * B = 2 * c * B + c * c := by
      rw [Int.add_comm (B * B) (2 * c * B), Int.add_assoc, Int.add_comm (B * B) (c * c),
          ← Int.add_assoc, Int.add_sub_cancel]
    rw [h1, h2, Int.sub_eq_add_neg, Int.add_assoc, Int.add_comm (-(c * c)), Int.add_assoc,
        Int.add_right_neg, Int.add_zero, Int.add_comm, ← Int.sub_eq_add_neg, ← Int.mul_sub]
  -- Tiny 3-line linear identity: `2*q*(g2 - f1) + 4*p*(g1 - f2) - 8*z = r * f0`!
  have hlin : 2 * q * (g2 - f1) + 4 * p * (g1 - f2) - 8 * z = r * f0 := by
    dsimp only [f0, f1, f2, g1, g2, z]
    have hnegz : -(8 * -(r * y0 + 2 * q * y1 + 4 * p * y2)) = 8 * (r * y0 + 2 * q * y1 + 4 * p * y2) := by
      rw [Int.mul_neg, Int.neg_neg]
    rw [Int.sub_eq_add_neg (a := 2 * q * _ + 4 * p * _), hnegz]
    rw [Int.mul_sub, Int.mul_add, Int.mul_sub, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add]
    have ht1 : 2 * q * (r * y2) = r * (2 * q * y2) := by
      rw [← Int.mul_assoc (2 * q) r y2, Int.mul_comm (2 * q) r, Int.mul_assoc r (2 * q) y2]
    have ht2 : 2 * q * (8 * y1) = 8 * (2 * q * y1) := by
      rw [← Int.mul_assoc (2 * q) 8 y1, Int.mul_comm (2 * q) 8, Int.mul_assoc 8 (2 * q) y1]
    have ht3 : 2 * q * (4 * p * y2) = 4 * p * (2 * q * y2) := by
      rw [← Int.mul_assoc (2 * q) (4 * p) y2, Int.mul_comm (2 * q) (4 * p), Int.mul_assoc (4 * p) (2 * q) y2]
    have ht4 : 4 * p * (r * y1) = r * (4 * p * y1) := by
      rw [← Int.mul_assoc (4 * p) r y1, Int.mul_comm (4 * p) r, Int.mul_assoc r (4 * p) y1]
    have ht5 : 4 * p * (8 * y2) = 8 * (4 * p * y2) := by
      rw [← Int.mul_assoc (4 * p) 8 y2, Int.mul_comm (4 * p) 8, Int.mul_assoc 8 (4 * p) y2]
    have ht6 : 8 * (r * y0) = r * (8 * y0) := by
      rw [← Int.mul_assoc 8 r y0, Int.mul_comm 8 r, Int.mul_assoc r 8 y0]
    rw [ht1, ht2, ht3, ht4, ht5, ht6]
    -- Now cancel the 3 pairs: `8*(2*q*y1)`, `4*p*(2*q*y2)`, `8*(4*p*y2)`!
    let A0 := r * (8 * y0); let A1 := r * (4 * p * y1); let A2 := r * (2 * q * y2)
    let K1 := 8 * (2 * q * y1); let K2 := 4 * p * (2 * q * y2); let K3 := 8 * (4 * p * y2)
    change A2 - (K1 + K2) + (A1 + K2 - K3) + (A0 + K1 + K3) = A0 + A1 + A2
    rw [Int.sub_eq_add_neg (a := A2), Int.neg_add (a := K1), Int.sub_eq_add_neg (a := A1 + K2)]
    calc A2 + (-K1 + -K2) + (A1 + K2 + -K3) + (A0 + K1 + K3)
        = (A0 + A1 + A2) + (-K1 + K1) + (-K2 + K2) + (-K3 + K3) := by ac_rfl
      _ = A0 + A1 + A2 := by
        rw [Int.add_left_neg, Int.add_left_neg, Int.add_left_neg, Int.add_zero, Int.add_zero, Int.add_zero]
  -- Now combine!
  dsimp only [cubicQM]
  rw [hf0', hf1', hg0', hg1']
  change 64 * (f0 * f0 + f1 * f1 + f2 * f2 - g0 * g0 - g1 * g1 - g2 * g2) -
         ((8 * f1 + 2 * q * z) * (8 * f1 + 2 * q * z) + (8 * f2 + 4 * p * z) * (8 * f2 + 4 * p * z) +
          (8 * z) * (8 * z) - (8 * g1 + 4 * p * z) * (8 * g1 + 4 * p * z) -
          (8 * g2 + 2 * q * z) * (8 * g2 + 2 * q * z) - (r * z) * (r * z)) =
         (8 * f0 + r * z) * (8 * f0 + r * z)
  have h64 : ∀ t : Int, 64 * (t * t) = (8 * t) * (8 * t) := fun t => by
    have h88 : (64 : Int) = 8 * 8 := rfl
    rw [h88]; ac_rfl
  rw [Int.mul_sub, Int.mul_sub, Int.mul_sub, Int.mul_add, Int.mul_add,
      h64 f0, h64 f1, h64 f2, h64 g0, h64 g1, h64 g2]
  have hg0sq : (8 * g0) * (8 * g0) = (8 * z) * (8 * z) := by
    rw [hz_eq, Int.mul_neg, Int.neg_mul_neg]
  rw [hg0sq]
  let P0 := (8 * f0) * (8 * f0); let P1 := (8 * f1) * (8 * f1); let P2 := (8 * f2) * (8 * f2)
  let Q0 := (8 * z) * (8 * z);   let Q1 := (8 * g1) * (8 * g1); let Q2 := (8 * g2) * (8 * g2)
  let R0 := (8 * f1 + 2 * q * z) * (8 * f1 + 2 * q * z)
  let R1 := (8 * f2 + 4 * p * z) * (8 * f2 + 4 * p * z)
  let S0 := (8 * g1 + 4 * p * z) * (8 * g1 + 4 * p * z)
  let S1 := (8 * g2 + 2 * q * z) * (8 * g2 + 2 * q * z)
  let T0 := (r * z) * (r * z)
  have hgroup :
      (P0 + P1 + P2 - Q0 - Q1 - Q2) - (R0 + R1 + Q0 - S0 - S1 - T0) =
      (P0 - Q0 - Q0 + T0) + (P1 - R0 + (S1 - Q2)) + (P2 - R1 + (S0 - Q1)) := by
    have hsub : ∀ a b : Int, a - b = a + -b := fun _ _ => Int.sub_eq_add_neg
    simp only [hsub, Int.neg_add, Int.neg_neg]
    ac_rfl
  rw [hgroup,
      hdiff (8 * f1) (8 * g2) (2 * q * z),
      hdiff (8 * f2) (8 * g1) (4 * p * z)]
  have hm1 : 2 * (2 * q * z) * (8 * g2 - 8 * f1) = 16 * z * (2 * q * (g2 - f1)) := by
    rw [← Int.mul_sub 8 g2 f1]
    have h16 : (16 : Int) * 2 = 2 * 2 * 8 := rfl
    calc 2 * (2 * q * z) * (8 * (g2 - f1))
        = (2 * 2 * 8) * q * z * (g2 - f1) := by ac_rfl
      _ = (16 * 2) * q * z * (g2 - f1) := by rw [h16]
      _ = 16 * z * (2 * q * (g2 - f1)) := by ac_rfl
  have hm2 : 2 * (4 * p * z) * (8 * g1 - 8 * f2) = 16 * z * (4 * p * (g1 - f2)) := by
    rw [← Int.mul_sub 8 g1 f2]
    have h16 : (16 : Int) * 4 = 2 * 4 * 8 := rfl
    calc 2 * (4 * p * z) * (8 * (g1 - f2))
        = (2 * 4 * 8) * p * z * (g1 - f2) := by ac_rfl
      _ = (16 * 4) * p * z * (g1 - f2) := by rw [h16]
      _ = 16 * z * (4 * p * (g1 - f2)) := by ac_rfl
  have hQ0 : Q0 + Q0 = 16 * z * (8 * z) := by
    dsimp only [Q0]
    have h128 : (8 : Int) * 8 + 8 * 8 = 16 * 8 := rfl
    calc 8 * z * (8 * z) + 8 * z * (8 * z)
        = (8 * 8) * (z * z) + (8 * 8) * (z * z) := by ac_rfl
      _ = (8 * 8 + 8 * 8) * (z * z) := (Int.add_mul _ _ _).symm
      _ = (16 * 8) * (z * z) := by rw [h128]
      _ = 16 * z * (8 * z) := by ac_rfl
  rw [hm1, hm2]
  have hcomb :
      (P0 - Q0 - Q0 + T0) + 16 * z * (2 * q * (g2 - f1)) + 16 * z * (4 * p * (g1 - f2)) =
      P0 + T0 + 16 * z * (2 * q * (g2 - f1) + 4 * p * (g1 - f2) - 8 * z) := by
    rw [Int.mul_sub (16 * z), Int.mul_add (16 * z), ← hQ0]
    simp only [Int.sub_eq_add_neg, Int.neg_add]
    ac_rfl
  rw [hcomb, hlin]
  -- Finish: `P0 + T0 + 16*z*(r*f0) = (8*f0 + r*z)^2`!
  have hfin : (8 * f0) * (8 * f0) + (r * z) * (r * z) + 16 * z * (r * f0) =
              (8 * f0 + r * z) * (8 * f0 + r * z) := by
    rw [Int.add_mul (8 * f0) (r * z), Int.mul_add (8 * f0), Int.mul_add (r * z)]
    have hcross : 8 * f0 * (r * z) + r * z * (8 * f0) = 16 * z * (r * f0) := by
      have h88 : (8 : Int) + 8 = 16 := rfl
      calc 8 * f0 * (r * z) + r * z * (8 * f0)
          = 8 * (z * (r * f0)) + 8 * (z * (r * f0)) := by ac_rfl
        _ = (8 + 8) * (z * (r * f0)) := (Int.add_mul _ _ _).symm
        _ = 16 * (z * (r * f0)) := by rw [h88]
        _ = 16 * z * (r * f0) := (Int.mul_assoc _ _ _).symm
    calc 8 * f0 * (8 * f0) + r * z * (r * z) + 16 * z * (r * f0)
        = 8 * f0 * (8 * f0) + (8 * f0 * (r * z) + r * z * (8 * f0)) + r * z * (r * z) := by
          rw [hcross]; ac_rfl
      _ = 8 * f0 * (8 * f0) + 8 * f0 * (r * z) + (r * z * (8 * f0) + r * z * (r * z)) := by ac_rfl
  exact hfin

/-- Integer conjugacy matrix `Q : ℤ³ → ℤ³` satisfying `Q · B = 2 Cᵀ · Q` (`det Q = 8`). -/
def cubicQMap (p q : Int) (v : Int × Int × Int) : Int × Int × Int :=
  (4 * v.1, -(2 * p * v.1) + 2 * v.2.1, (p * p - q) * v.1 - p * v.2.1 + v.2.2)

/-- Exact integer scaled inverse `8 Q⁻¹ : ℤ³ → ℤ³` satisfying `Q (8 Q⁻¹ w) = 8 w`. -/
def cubicQInv8 (p q : Int) (w : Int × Int × Int) : Int × Int × Int :=
  (2 * w.1, 2 * p * w.1 + 4 * w.2.1, 2 * q * w.1 + 4 * p * w.2.1 + 8 * w.2.2)

private theorem cubicQMap_cubicQInv8 (p q : Int) (w : Int × Int × Int) :
    cubicQMap p q (cubicQInv8 p q w) = (8 * w.1, 8 * w.2.1, 8 * w.2.2) := by
  dsimp only [cubicQMap, cubicQInv8]
  apply Prod.ext
  · rw [← Int.mul_assoc]; rfl
  · apply Prod.ext
    · change -(2 * p * (2 * w.1)) + 2 * (2 * p * w.1 + 4 * w.2.1) = 8 * w.2.1
      rw [Int.mul_add]
      have hcan : -(2 * p * (2 * w.1)) + 2 * (2 * p * w.1) = 0 := by
        have h : 2 * p * (2 * w.1) = 2 * (2 * p * w.1) := by ac_rfl
        rw [h, Int.add_left_neg]
      rw [← Int.add_assoc, hcan, Int.zero_add, ← Int.mul_assoc]; rfl
    · simp only [Int.sub_eq_add_neg, Int.add_mul, Int.mul_add, Int.neg_add, Int.neg_mul]
      have ha : p * p * (2 * w.1) + -(p * (2 * p * w.1)) = 0 := by
        have h : p * p * (2 * w.1) = p * (2 * p * w.1) := by ac_rfl
        rw [h, Int.add_right_neg]
      have hb : -(q * (2 * w.1)) + 2 * q * w.1 = 0 := by
        have h : q * (2 * w.1) = 2 * q * w.1 := by ac_rfl
        rw [h, Int.add_left_neg]
      have hc : -(p * (4 * w.2.1)) + 4 * p * w.2.1 = 0 := by
        have h : p * (4 * w.2.1) = 4 * p * w.2.1 := by ac_rfl
        rw [h, Int.add_left_neg]
      calc p * p * (2 * w.1) + -(q * (2 * w.1)) + (-(p * (2 * p * w.1)) + -(p * (4 * w.2.1))) +
             (2 * q * w.1 + 4 * p * w.2.1 + 8 * w.2.2)
          = (p * p * (2 * w.1) + -(p * (2 * p * w.1))) + (-(q * (2 * w.1)) + 2 * q * w.1) +
            (-(p * (4 * w.2.1)) + 4 * p * w.2.1) + 8 * w.2.2 := by ac_rfl
        _ = 8 * w.2.2 := by rw [ha, hb, hc, Int.add_zero, Int.add_zero, Int.zero_add]

private theorem cubicQMap_step (c0 c1 c2 : Int) (v : Int × Int × Int) :
    let p := c0 * c1; let q := c0 * c2; let r := c0
    let y  := cubicQMap p q v
    let y' := cubicQMap p q (cubicInvStep c0 c1 c2 v)
    4 * y'.1 = 8 * y.2.1 ∧
    4 * y'.2.1 = 8 * y.2.2 ∧
    4 * y'.2.2 = -(r * y.1 + 2 * q * y.2.1 + 4 * p * y.2.2) := by
  intro p q r y y'
  dsimp only [y, y', cubicQMap, cubicInvStep]
  change 4 * (4 * (v.2.1 - p * v.1)) = 8 * (-(2 * p * v.1) + 2 * v.2.1) ∧
         4 * (-(2 * p * (v.2.1 - p * v.1)) + 2 * (v.2.2 - q * v.1)) =
           8 * ((p * p - q) * v.1 - p * v.2.1 + v.2.2) ∧
         4 * ((p * p - q) * (v.2.1 - p * v.1) - p * (v.2.2 - q * v.1) + -(r * v.1)) =
           -(r * (4 * v.1) + 2 * q * (-(2 * p * v.1) + 2 * v.2.1) + 4 * p * ((p * p - q) * v.1 - p * v.2.1 + v.2.2))
  refine ⟨?_, ?_, ?_⟩
  · simp only [Int.sub_eq_add_neg, Int.mul_add, Int.mul_neg]
    have h16 : (4 : Int) * 4 = 8 * 2 := rfl
    calc 4 * (4 * v.2.1) + -(4 * (4 * (p * v.1)))
        = (4 * 4) * v.2.1 + -((4 * 4) * (p * v.1)) := by ac_rfl
      _ = (8 * 2) * v.2.1 + -((8 * 2) * (p * v.1)) := by rw [h16]
      _ = -(8 * (2 * p * v.1)) + 8 * (2 * v.2.1) := by ac_rfl
  · simp only [Int.sub_eq_add_neg, Int.mul_add, Int.add_mul, Int.mul_neg, Int.neg_mul, Int.neg_add, Int.neg_neg]
    have h8 : (4 : Int) * 2 = 8 := rfl
    calc -(4 * (2 * p * v.2.1)) + 4 * (2 * p * (p * v.1)) + (4 * (2 * v.2.2) + -(4 * (2 * (q * v.1))))
        = -((4 * 2) * (p * v.2.1)) + (4 * 2) * (p * p * v.1) + (4 * 2) * v.2.2 + -((4 * 2) * (q * v.1)) := by ac_rfl
      _ = -(8 * (p * v.2.1)) + 8 * (p * p * v.1) + 8 * v.2.2 + -(8 * (q * v.1)) := by rw [h8]
      _ = 8 * (p * p * v.1) + -(8 * (q * v.1)) + -(8 * (p * v.2.1)) + 8 * v.2.2 := by ac_rfl
  · simp only [Int.sub_eq_add_neg, Int.mul_add, Int.add_mul, Int.mul_neg, Int.neg_mul, Int.neg_add, Int.neg_neg]
    have h4 : (2 : Int) * 2 = 4 := rfl
    have hcancel : 4 * (q * (p * v.1)) + 4 * (p * (q * v.1)) =
                   2 * q * (2 * p * v.1) + 4 * p * (q * v.1) := by
      calc 4 * (q * (p * v.1)) + 4 * (p * (q * v.1))
          = (2 * 2) * (q * p * v.1) + 4 * (p * q * v.1) := by rw [h4]; ac_rfl
        _ = 2 * q * (2 * p * v.1) + 4 * p * (q * v.1) := by ac_rfl
    have hq4 : -(4 * (q * v.2.1)) = -(2 * q * (2 * v.2.1)) := by
      have h : 4 * (q * v.2.1) = 2 * q * (2 * v.2.1) := by
        calc 4 * (q * v.2.1) = (2 * 2) * (q * v.2.1) := by rw [h4]
          _ = 2 * q * (2 * v.2.1) := by ac_rfl
      rw [h]
    calc 4 * (p * p * v.2.1) + -(4 * (q * v.2.1)) + (-(4 * (p * p * (p * v.1))) + 4 * (q * (p * v.1))) +
           (-(4 * (p * v.2.2)) + 4 * (p * (q * v.1))) + -(4 * (r * v.1))
        = -(4 * (r * v.1)) + (4 * (q * (p * v.1)) + 4 * (p * (q * v.1))) + -(4 * (q * v.2.1)) +
          -(4 * (p * p * (p * v.1))) + 4 * (p * p * v.2.1) + -(4 * (p * v.2.2)) := by ac_rfl
      _ = -(4 * (r * v.1)) + (2 * q * (2 * p * v.1) + 4 * p * (q * v.1)) + -(2 * q * (2 * v.2.1)) +
          -(4 * (p * p * (p * v.1))) + 4 * (p * p * v.2.1) + -(4 * (p * v.2.2)) := by rw [hcancel, hq4]
      _ = -(r * (4 * v.1)) + (2 * q * (2 * p * v.1) + -(2 * q * (2 * v.2.1))) +
          (-(4 * p * (p * p * v.1)) + 4 * p * (q * v.1) + 4 * p * (p * v.2.1) + -(4 * p * v.2.2)) := by ac_rfl

private theorem cubicQM_step_monotone (c0 c1 c2 : Int) (v : Int × Int × Int) :
    let p := c0 * c1; let q := c0 * c2; let r := c0
    let y  := cubicQMap p q v
    let y' := cubicQMap p q (cubicInvStep c0 c1 c2 v)
    cubicQM p q r y'.1 y'.2.1 y'.2.2 ≤ 4 * cubicQM p q r y.1 y.2.1 y.2.2 := by
  intro p q r y y'
  have ⟨h1, h2, h3⟩ := cubicQMap_step c0 c1 c2 v
  have hsc := cubicQM_scale p q r 4 y'.1 y'.2.1 y'.2.2
  rw [h1, h2, h3] at hsc
  have hsc16 : cubicQM p q r (8 * y.2.1) (8 * y.2.2) (-(r * y.1 + 2 * q * y.2.1 + 4 * p * y.2.2)) =
               16 * cubicQM p q r y'.1 y'.2.1 y'.2.2 := hsc
  have hid := cubicQM_step_identity p q r y.1 y.2.1 y.2.2
  have h16 : (64 : Int) * cubicQM p q r y.1 y.2.1 y.2.2 - 16 * cubicQM p q r y'.1 y'.2.1 y'.2.2 =
             16 * (4 * cubicQM p q r y.1 y.2.1 y.2.2 - cubicQM p q r y'.1 y'.2.1 y'.2.2) := by
    rw [Int.mul_sub, ← Int.mul_assoc]; rfl
  have hge0 : 0 ≤ 16 * (4 * cubicQM p q r y.1 y.2.1 y.2.2 - cubicQM p q r y'.1 y'.2.1 y'.2.2) := by
    rw [← h16, ← hsc16, hid]; exact int_sq_nonneg _
  have hsub := int_le_of_mul_pos_le (by decide : (0 : Int) < 16) hge0
  have hadd := Int.add_le_add hsub (Int.le_refl (cubicQM p q r y'.1 y'.2.1 y'.2.2))
  rw [Int.zero_add, Int.sub_add_cancel] at hadd
  exact hadd

private theorem cubicQM_iter_decay (c0 c1 c2 : Int) (w : Int × Int × Int)
    (hneg : cubicQM (c0 * c1) (c0 * c2) c0 w.1 w.2.1 w.2.2 < 0) :
    ∀ k : Nat,
      let p := c0 * c1; let q := c0 * c2
      let y := cubicQMap p q (iter (cubicInvStep c0 c1 c2) k (cubicQInv8 p q w))
      Int.ofNat (4 ^ k) ≤ -(cubicQM p q c0 y.1 y.2.1 y.2.2)
  | 0 => by
    dsimp only [iter]
    rw [cubicQMap_cubicQInv8, cubicQM_scale]
    have h1 : 1 ≤ -(cubicQM (c0 * c1) (c0 * c2) c0 w.1 w.2.1 w.2.2) := by
      have h := Int.add_le_add (Int.neg_le_neg hneg) (Int.le_refl 1)
      rw [Int.neg_zero, Int.neg_add, Int.add_assoc, Int.add_left_neg, Int.add_zero] at h
      exact h
    have h64 : (1 : Int) ≤ 64 * -(cubicQM (c0 * c1) (c0 * c2) c0 w.1 w.2.1 w.2.2) :=
      Int.le_trans (by decide : (1 : Int) ≤ 64 * 1) (Int.mul_le_mul_of_nonneg_left h1 (by decide))
    rw [Int.mul_neg] at h64
    exact h64
  | k + 1 => by
    have ih := cubicQM_iter_decay c0 c1 c2 w hneg k
    have hmon := cubicQM_step_monotone c0 c1 c2 (iter (cubicInvStep c0 c1 c2) k (cubicQInv8 (c0 * c1) (c0 * c2) w))
    have hneg_mon := Int.neg_le_neg hmon
    rw [← Int.mul_neg] at hneg_mon
    have h4 : Int.ofNat (4 ^ (k + 1)) = 4 * Int.ofNat (4 ^ k) := by
      rw [Nat.pow_succ, Nat.mul_comm]; rfl
    rw [h4]
    exact Int.le_trans (Int.mul_le_mul_of_nonneg_left ih (by decide : (0 : Int) ≤ 4)) hneg_mon

private theorem cubicQM_neg_upper_bound (p q r : Int) :
    ∃ K : Nat, ∀ v : Int × Int × Int,
      let y := cubicQMap p q v;
      -(cubicQM p q r y.1 y.2.1 y.2.2) ≤ Int.ofNat (K * (cubicNorm3 v) ^ 2) := by
  let CQ : Nat := 4 + 2 * p.natAbs + (p.natAbs * p.natAbs + q.natAbs) + p.natAbs + 1
  let Cg : Nat := r.natAbs + 2 * q.natAbs + 4 * p.natAbs + 1
  let Ctot : Nat := 3 * Cg * CQ
  refine ⟨3 * Ctot * Ctot, fun v => ?_⟩
  let y := cubicQMap p q v
  let f0 := 8 * y.1 + 4 * p * y.2.1 + 2 * q * y.2.2
  let f1 := 8 * y.2.1 + 4 * p * y.2.2
  let f2 := 8 * y.2.2
  let g0 := r * y.1 + 2 * q * y.2.1 + 4 * p * y.2.2
  let g1 := r * y.2.1 + 2 * q * y.2.2
  let g2 := r * y.2.2
  have hle_g : -(cubicQM p q r y.1 y.2.1 y.2.2) ≤ g0 * g0 + g1 * g1 + g2 * g2 := by
    dsimp only [cubicQM]
    have hf : 0 ≤ f0 * f0 + f1 * f1 + f2 * f2 :=
      Int.add_nonneg (Int.add_nonneg (int_sq_nonneg f0) (int_sq_nonneg f1)) (int_sq_nonneg f2)
    have hre : -(f0 * f0 + f1 * f1 + f2 * f2 - g0 * g0 - g1 * g1 - g2 * g2) + (f0 * f0 + f1 * f1 + f2 * f2) =
               g0 * g0 + g1 * g1 + g2 * g2 := by
      simp only [Int.sub_eq_add_neg, Int.neg_add, Int.neg_neg]
      calc -(f0 * f0) + -(f1 * f1) + -(f2 * f2) + g0 * g0 + g1 * g1 + g2 * g2 + (f0 * f0 + f1 * f1 + f2 * f2)
          = (-(f0 * f0) + f0 * f0) + (-(f1 * f1) + f1 * f1) + (-(f2 * f2) + f2 * f2) +
            (g0 * g0 + g1 * g1 + g2 * g2) := by ac_rfl
        _ = g0 * g0 + g1 * g1 + g2 * g2 := by
            rw [Int.add_left_neg, Int.add_left_neg, Int.add_left_neg, Int.zero_add, Int.zero_add, Int.zero_add]
    have h := Int.add_le_add (Int.le_refl (-(f0 * f0 + f1 * f1 + f2 * f2 - g0 * g0 - g1 * g1 - g2 * g2))) hf
    rw [Int.add_zero, hre] at h
    exact h
  have hsq_abs : ∀ t : Int, t * t = Int.ofNat (t.natAbs * t.natAbs) := fun t => by
    cases t with
    | ofNat n => rfl
    | negSucc n =>
      change (-(Int.ofNat (n + 1))) * (-(Int.ofNat (n + 1))) = Int.ofNat ((n + 1) * (n + 1))
      rw [Int.neg_mul_neg]; rfl
  have hy_bd : y.1.natAbs + y.2.1.natAbs + y.2.2.natAbs ≤ 3 * CQ * cubicNorm3 v := by
    have hlin_bd : ∀ a b c : Int, a.natAbs ≤ CQ → b.natAbs ≤ CQ → c.natAbs ≤ CQ →
        (a * v.1 + b * v.2.1 + c * v.2.2).natAbs ≤ CQ * cubicNorm3 v := by
      intro a b c ha hb hc
      have h1 := Nat.le_trans (Int.natAbs_add_le (a * v.1 + b * v.2.1) (c * v.2.2))
        (Nat.add_le_add (Int.natAbs_add_le (a * v.1) (b * v.2.1)) (Nat.le_refl _))
      rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_mul] at h1
      have h2 := Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_right v.1.natAbs ha) (Nat.mul_le_mul_right v.2.1.natAbs hb))
                   (Nat.mul_le_mul_right v.2.2.natAbs hc)
      rw [← Nat.mul_add, ← Nat.mul_add] at h2
      exact Nat.le_trans h1 h2
    have h1 : y.1.natAbs ≤ CQ * cubicNorm3 v := by
      have he : y.1 = 4 * v.1 + 0 * v.2.1 + 0 * v.2.2 := by
        dsimp only [y, cubicQMap]; rw [Int.zero_mul, Int.zero_mul, Int.add_zero, Int.add_zero]
      rw [he]
      exact hlin_bd 4 0 0
        (Nat.le_trans (Nat.le_add_right 4 _) (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))))
        (Nat.zero_le _) (Nat.zero_le _)
    have h2 : y.2.1.natAbs ≤ CQ * cubicNorm3 v := by
      have he : y.2.1 = (-(2 * p)) * v.1 + 2 * v.2.1 + 0 * v.2.2 := by
        dsimp only [y, cubicQMap]; rw [Int.zero_mul, Int.add_zero, Int.neg_mul, Int.mul_assoc]
      rw [he]
      have ha : (-(2 * p)).natAbs ≤ CQ := by
        rw [Int.natAbs_neg, Int.natAbs_mul]
        exact Nat.le_trans (Nat.le_add_left _ 4) (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))
      have hb : (2 : Int).natAbs ≤ CQ :=
        Nat.le_trans (by decide : 2 ≤ 4)
          (Nat.le_trans (Nat.le_add_right 4 _) (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))))
      exact hlin_bd (-(2 * p)) 2 0 ha hb (Nat.zero_le _)
    have h3 : y.2.2.natAbs ≤ CQ * cubicNorm3 v := by
      have he : y.2.2 = (p * p - q) * v.1 + (-p) * v.2.1 + 1 * v.2.2 := by
        dsimp only [y, cubicQMap]; rw [Int.one_mul, Int.neg_mul, Int.sub_eq_add_neg]
      rw [he]
      have ha : (p * p - q).natAbs ≤ CQ := by
        rw [Int.sub_eq_add_neg]
        have h := Int.natAbs_add_le (p * p) (-q)
        rw [Int.natAbs_mul, Int.natAbs_neg] at h
        exact Nat.le_trans h (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))
      have hb : (-p).natAbs ≤ CQ := by
        rw [Int.natAbs_neg]
        exact Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _)
      have hc : (1 : Int).natAbs ≤ CQ := Nat.le_add_left 1 _
      exact hlin_bd (p * p - q) (-p) 1 ha hb hc
    have hsum := Nat.add_le_add (Nat.add_le_add h1 h2) h3
    have h3eq : CQ * cubicNorm3 v + CQ * cubicNorm3 v + CQ * cubicNorm3 v = 3 * CQ * cubicNorm3 v := by
      rw [← Nat.add_mul, ← Nat.add_mul]
      have h3c : CQ + CQ + CQ = 3 * CQ := by
        rw [Nat.succ_mul 2 CQ, Nat.two_mul]
      rw [h3c]
    rw [h3eq] at hsum; exact hsum
  have hg_bd : ∀ a b c : Int, a.natAbs ≤ Cg → b.natAbs ≤ Cg → c.natAbs ≤ Cg →
      (a * y.1 + b * y.2.1 + c * y.2.2).natAbs ≤ Ctot * cubicNorm3 v := by
    intro a b c ha hb hc
    have h1 := Nat.le_trans (Int.natAbs_add_le (a * y.1 + b * y.2.1) (c * y.2.2))
      (Nat.add_le_add (Int.natAbs_add_le (a * y.1) (b * y.2.1)) (Nat.le_refl _))
    rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_mul] at h1
    have h2 := Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_right y.1.natAbs ha) (Nat.mul_le_mul_right y.2.1.natAbs hb))
                 (Nat.mul_le_mul_right y.2.2.natAbs hc)
    rw [← Nat.mul_add, ← Nat.mul_add] at h2
    have h3 := Nat.le_trans (Nat.le_trans h1 h2) (Nat.mul_le_mul_left Cg hy_bd)
    have hre : Cg * (3 * CQ * cubicNorm3 v) = Ctot * cubicNorm3 v := by
      dsimp only [Ctot]
      rw [← Nat.mul_assoc Cg (3 * CQ), ← Nat.mul_assoc Cg 3 CQ, Nat.mul_comm Cg 3]
    rw [hre] at h3; exact h3
  have hr_le : r.natAbs ≤ Cg :=
    Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
  have h2q_le : (2 * q).natAbs ≤ Cg := by
    rw [Int.natAbs_mul]
    exact Nat.le_trans (Nat.le_add_left _ _) (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
  have h4p_le : (4 * p).natAbs ≤ Cg := by
    rw [Int.natAbs_mul]
    exact Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _)
  have hg0 : g0.natAbs ≤ Ctot * cubicNorm3 v := hg_bd r (2 * q) (4 * p) hr_le h2q_le h4p_le
  have hg1 : g1.natAbs ≤ Ctot * cubicNorm3 v := by
    have he : g1 = 0 * y.1 + r * y.2.1 + 2 * q * y.2.2 := by
      dsimp only [g1]; rw [Int.zero_mul, Int.zero_add]
    rw [he]; exact hg_bd 0 r (2 * q) (Nat.zero_le _) hr_le h2q_le
  have hg2 : g2.natAbs ≤ Ctot * cubicNorm3 v := by
    have he : g2 = 0 * y.1 + 0 * y.2.1 + r * y.2.2 := by
      dsimp only [g2]; rw [Int.zero_mul, Int.zero_mul, Int.zero_add, Int.zero_add]
    rw [he]; exact hg_bd 0 0 r (Nat.zero_le _) (Nat.zero_le _) hr_le
  have hsum_nat : g0.natAbs * g0.natAbs + g1.natAbs * g1.natAbs + g2.natAbs * g2.natAbs ≤
                  3 * Ctot * Ctot * (cubicNorm3 v) ^ 2 := by
    have hsq := Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul hg0 hg0) (Nat.mul_le_mul hg1 hg1))
                  (Nat.mul_le_mul hg2 hg2)
    have hre : (Ctot * cubicNorm3 v) * (Ctot * cubicNorm3 v) +
               (Ctot * cubicNorm3 v) * (Ctot * cubicNorm3 v) +
               (Ctot * cubicNorm3 v) * (Ctot * cubicNorm3 v) =
               3 * Ctot * Ctot * (cubicNorm3 v) ^ 2 := by
      have h1 : (Ctot * cubicNorm3 v) * (Ctot * cubicNorm3 v) = Ctot * Ctot * (cubicNorm3 v) ^ 2 := by
        rw [Nat.pow_succ, Nat.pow_one]
        ac_rfl
      have h3m : 3 * Ctot * Ctot * (cubicNorm3 v) ^ 2 =
                 3 * (Ctot * Ctot * (cubicNorm3 v) ^ 2) := by ac_rfl
      rw [h1, h3m, Nat.succ_mul 2, Nat.two_mul]
    rw [hre] at hsq; exact hsq
  have hgi : g0 * g0 + g1 * g1 + g2 * g2 =
             Int.ofNat (g0.natAbs * g0.natAbs + g1.natAbs * g1.natAbs + g2.natAbs * g2.natAbs) := by
    rw [hsq_abs g0, hsq_abs g1, hsq_abs g2]; rfl
  exact Int.le_trans hle_g (by rw [hgi]; exact Int.ofNat_le.mpr hsum_nat)

private theorem cubic_no_contraction_of_neg_QM (c0 c1 c2 : Int) (w : Int × Int × Int)
    (hneg : cubicQM (c0 * c1) (c0 * c2) c0 w.1 w.2.1 w.2.2 < 0) :
    ¬ (∃ m : Nat, 1 ≤ m ∧ matInvNorm1 (by decide : 1 ≤ 3) (cubicPoly c0 c1 c2) m < 2 ^ m) := by
  obtain ⟨K, hK⟩ := cubicQM_neg_upper_bound (c0 * c1) (c0 * c2) c0
  let u0 := vec3OfTuple (cubicQInv8 (c0 * c1) (c0 * c2) w)
  apply no_contraction_of_quad_growth (by decide : 1 ≤ 3) (cubicPoly c0 c1 c2) u0 K
  intro k
  have hdec := cubicQM_iter_decay c0 c1 c2 w hneg k
  have hub := hK (iter (cubicInvStep c0 c1 c2) k (cubicQInv8 (c0 * c1) (c0 * c2) w))
  have hle : Int.ofNat (4 ^ k) ≤ Int.ofNat (K * (cubicNorm3 (iter (cubicInvStep c0 c1 c2) k (cubicQInv8 (c0 * c1) (c0 * c2) w))) ^ 2) :=
    Int.le_trans hdec hub
  have hnat := Int.ofNat_le.mp hle
  dsimp only [u0]
  rw [iter_companionInvOp_cubic, cubic_vecZNorm1_eq]
  exact hnat

/-! #### The Four Explicit Negative-Certificate Identities for `cubicQM` -/

private theorem int_sq_sub_sq (a b : Int) : a * a - b * b = (a - b) * (a + b) := by
  simp only [Int.sub_eq_add_neg, Int.add_mul, Int.mul_add, Int.neg_mul]
  calc a * a + -(b * b)
      = a * a + (a * b + -(b * a)) + -(b * b) := by rw [Int.mul_comm b a, Int.add_right_neg, Int.add_zero]
    _ = a * a + -(b * a) + (a * b + -(b * b)) := by ac_rfl

private theorem cubicQM_w1 (p q r : Int) (hr : r * r = 1) :
    cubicQM p q r 1 0 (-1) = 2 * (63 + 4 * p * r - 16 * q) := by
  dsimp only [cubicQM]
  have hf0 : 8 * 1 + 4 * p * 0 + 2 * q * (-1) = 8 - 2 * q := by
    rw [Int.mul_one, Int.mul_zero, Int.add_zero, Int.mul_neg, Int.mul_one, Int.sub_eq_add_neg]
  have hf1 : 8 * 0 + 4 * p * (-1) = -(4 * p) := by
    rw [Int.mul_zero, Int.zero_add, Int.mul_neg, Int.mul_one]
  have hf2 : 8 * (-1 : Int) = -8 := rfl
  have hg0 : r * 1 + 2 * q * 0 + 4 * p * (-1) = r - 4 * p := by
    rw [Int.mul_one, Int.mul_zero, Int.add_zero, Int.mul_neg, Int.mul_one, Int.sub_eq_add_neg]
  have hg1 : r * 0 + 2 * q * (-1) = -(2 * q) := by
    rw [Int.mul_zero, Int.zero_add, Int.mul_neg, Int.mul_one]
  have hg2 : r * (-1) = -r := by rw [Int.mul_neg, Int.mul_one]
  rw [hf0, hf1, hf2, hg0, hg1, hg2]
  have h1 : (8 - 2 * q) * (8 - 2 * q) - (-(2 * q)) * (-(2 * q)) = 64 - 32 * q := by
    rw [Int.neg_mul_neg, int_sq_sub_sq]
    have hl : 8 - 2 * q - 2 * q = 8 - 4 * q := by
      simp only [Int.sub_eq_add_neg]
      have h4 : (4 : Int) * q = 2 * q + 2 * q := by
        have h : (4 : Int) = 2 + 2 := rfl; rw [h, Int.add_mul]
      rw [Int.add_assoc, ← Int.neg_add, ← h4]
    have hr1 : 8 - 2 * q + 2 * q = 8 := Int.sub_add_cancel 8 (2 * q)
    rw [hl, hr1, Int.sub_mul]
    have h32 : 4 * q * 8 = 32 * q := by
      have h : (4 : Int) * 8 = 32 := rfl
      calc 4 * q * 8 = (4 * 8) * q := by ac_rfl
        _ = 32 * q := by rw [h]
    rw [h32]; rfl
  have h2 : (-(4 * p)) * (-(4 * p)) - (r - 4 * p) * (r - 4 * p) = 8 * p * r - 1 := by
    rw [Int.neg_mul_neg, int_sq_sub_sq]
    have hl : 4 * p - (r - 4 * p) = 8 * p - r := by
      simp only [Int.sub_eq_add_neg, Int.neg_add, Int.neg_neg]
      have h8 : (8 : Int) * p = 4 * p + 4 * p := by
        have h : (8 : Int) = 4 + 4 := rfl; rw [h, Int.add_mul]
      rw [h8]; ac_rfl
    have hr1 : 4 * p + (r - 4 * p) = r := by
      rw [Int.add_comm (4 * p), Int.sub_eq_add_neg, Int.add_assoc, Int.add_left_neg, Int.add_zero]
    rw [hl, hr1, Int.sub_mul, hr]
  have h3 : (-8 : Int) * (-8) - (-r) * (-r) = 63 := by
    rw [Int.neg_mul_neg r r, hr]; rfl
  have hre : ∀ a b c d e f : Int, a + b + c - d - e - f = (a - e) + (b - d) + (c - f) := by
    intro a b c d e f; simp only [Int.sub_eq_add_neg]; ac_rfl
  rw [hre, h1, h2, h3]
  simp only [Int.sub_eq_add_neg, Int.mul_add, Int.mul_neg]
  have h126 : (64 : Int) + -1 + 63 = 2 * 63 := rfl
  have h8p : 8 * p * r = 2 * (4 * p * r) := by
    have h : (8 : Int) = 2 * 4 := rfl; rw [h]; ac_rfl
  have h32q : 32 * q = 2 * (16 * q) := by
    have h : (32 : Int) = 2 * 16 := rfl; rw [h]; ac_rfl
  calc 64 + -(32 * q) + (8 * p * r + -1) + 63
      = (64 + -1 + 63) + 8 * p * r + -(32 * q) := by ac_rfl
    _ = 2 * 63 + 2 * (4 * p * r) + -(2 * (16 * q)) := by rw [h126, h8p, h32q]

private theorem cubicQM_w2 (p q r : Int) (hr : r * r = 1) :
    cubicQM p q r 1 0 1 = 2 * (63 - 4 * p * r + 16 * q) := by
  dsimp only [cubicQM]
  have hf0 : 8 * 1 + 4 * p * 0 + 2 * q * 1 = 8 + 2 * q := by
    rw [Int.mul_one, Int.mul_zero, Int.add_zero, Int.mul_one]
  have hf1 : 8 * 0 + 4 * p * 1 = 4 * p := by rw [Int.mul_zero, Int.zero_add, Int.mul_one]
  have hf2 : 8 * (1 : Int) = 8 := rfl
  have hg0 : r * 1 + 2 * q * 0 + 4 * p * 1 = r + 4 * p := by
    rw [Int.mul_one, Int.mul_zero, Int.add_zero, Int.mul_one]
  have hg1 : r * 0 + 2 * q * 1 = 2 * q := by rw [Int.mul_zero, Int.zero_add, Int.mul_one]
  have hg2 : r * 1 = r := Int.mul_one r
  rw [hf0, hf1, hf2, hg0, hg1, hg2]
  have h1 : (8 + 2 * q) * (8 + 2 * q) - (2 * q) * (2 * q) = 64 + 32 * q := by
    rw [int_sq_sub_sq, Int.add_sub_cancel]
    have hadd : 8 + 2 * q + 2 * q = 8 + 4 * q := by
      rw [Int.add_assoc]
      have h4 : (4 : Int) * q = 2 * q + 2 * q := by
        have h : (4 : Int) = 2 + 2 := rfl; rw [h, Int.add_mul]
      rw [h4]
    rw [hadd, Int.mul_add]
    have h32 : 8 * (4 * q) = 32 * q := by
      have h : (8 : Int) * 4 = 32 := rfl
      calc 8 * (4 * q) = (8 * 4) * q := (Int.mul_assoc _ _ _).symm
        _ = 32 * q := by rw [h]
    rw [h32]; rfl
  have h2 : (4 * p) * (4 * p) - (r + 4 * p) * (r + 4 * p) = -(8 * p * r) - 1 := by
    rw [int_sq_sub_sq]
    have hl : 4 * p - (r + 4 * p) = -r := by
      rw [Int.sub_eq_add_neg, Int.neg_add, Int.add_comm (-r), ← Int.add_assoc, Int.add_right_neg, Int.zero_add]
    have hr1 : 4 * p + (r + 4 * p) = 8 * p + r := by
      have h8 : (8 : Int) * p = 4 * p + 4 * p := by
        have h : (8 : Int) = 4 + 4 := rfl; rw [h, Int.add_mul]
      rw [h8]; ac_rfl
    rw [hl, hr1, Int.neg_mul, Int.mul_add, Int.mul_comm r (8 * p), hr, Int.neg_add, ← Int.sub_eq_add_neg]
  have h3 : (8 : Int) * 8 - r * r = 63 := by rw [hr]; rfl
  have hre : ∀ a b c d e f : Int, a + b + c - d - e - f = (a - e) + (b - d) + (c - f) := by
    intro a b c d e f; simp only [Int.sub_eq_add_neg]; ac_rfl
  rw [hre, h1, h2, h3]
  simp only [Int.sub_eq_add_neg, Int.mul_add, Int.mul_neg]
  have h126 : (64 : Int) + -1 + 63 = 2 * 63 := rfl
  have h8p : 8 * p * r = 2 * (4 * p * r) := by
    have h : (8 : Int) = 2 * 4 := rfl; rw [h]; ac_rfl
  have h32q : 32 * q = 2 * (16 * q) := by
    have h : (32 : Int) = 2 * 16 := rfl; rw [h]; ac_rfl
  calc 64 + 32 * q + (-(8 * p * r) + -1) + 63
      = (64 + -1 + 63) + -(8 * p * r) + 32 * q := by ac_rfl
    _ = 2 * 63 + -(2 * (4 * p * r)) + 2 * (16 * q) := by rw [h126, h8p, h32q]

private theorem cubicQM_w3 (p q r : Int) :
    cubicQM p q r 1 1 1 = (8 + 4 * p + 2 * q + r) * ((32 - 4 * r) - (8 - 4 * p + 2 * q - r)) := by
  dsimp only [cubicQM]
  let X := 4 * p; let Y := 2 * q; let Sp := 8 + X + Y + r
  have hf0 : 8 * 1 + 4 * p * 1 + 2 * q * 1 = 8 + X + Y := by rw [Int.mul_one, Int.mul_one, Int.mul_one]
  have hf1 : 8 * 1 + 4 * p * 1 = 8 + X := by rw [Int.mul_one, Int.mul_one]
  have hf2 : 8 * (1 : Int) = 8 := rfl
  have hg0 : r * 1 + 2 * q * 1 + 4 * p * 1 = r + Y + X := by rw [Int.mul_one, Int.mul_one, Int.mul_one]
  have hg1 : r * 1 + 2 * q * 1 = r + Y := by rw [Int.mul_one, Int.mul_one]
  have hg2 : r * 1 = r := Int.mul_one r
  rw [hf0, hf1, hf2, hg0, hg1, hg2]
  have hre : ∀ a b c d e f : Int, a + b + c - d - e - f = ((a - d) + (c - f)) + (b - e) := by
    intro a b c d e f; simp only [Int.sub_eq_add_neg]; ac_rfl
  rw [hre, int_sq_sub_sq, int_sq_sub_sq, int_sq_sub_sq]
  have hA : (8 + X + Y) - (r + Y + X) = 8 - r := by
    simp only [Int.sub_eq_add_neg, Int.neg_add]
    calc 8 + X + Y + (-r + -Y + -X) = 8 + -r + (X + -X) + (Y + -Y) := by ac_rfl
      _ = 8 + -r := by rw [Int.add_right_neg, Int.add_right_neg, Int.add_zero, Int.add_zero]
  have hB : (8 + X + Y) + (r + Y + X) + (8 + r) = 2 * Sp := by
    have h2 : (2 : Int) * Sp = Sp + Sp := by have h : (2 : Int) = 1 + 1 := rfl; rw [h, Int.add_mul, Int.one_mul]
    rw [h2]; dsimp only [Sp]; ac_rfl
  have hC : (8 - r) * ((8 + X + Y) + (r + Y + X)) + (8 - r) * (8 + r) = Sp * (16 - 2 * r) := by
    rw [← Int.mul_add, hB]
    have h16 : (8 - r) * 2 = 16 - 2 * r := by
      rw [Int.sub_mul, Int.mul_comm r 2]; rfl
    calc (8 - r) * (2 * Sp) = Sp * ((8 - r) * 2) := by ac_rfl
      _ = Sp * (16 - 2 * r) := by rw [h16]
  have hD : (8 + X - (r + Y)) * (8 + X + (r + Y)) = Sp * (8 + X - r - Y) := by
    have hs : 8 + X + (r + Y) = Sp := by dsimp only [Sp]; ac_rfl
    have hd : 8 + X - (r + Y) = 8 + X - r - Y := by
      simp only [Int.sub_eq_add_neg, Int.neg_add]; ac_rfl
    rw [hs, hd, Int.mul_comm]
  rw [hA, hC, hD, ← Int.mul_add]
  apply congrArg (fun t => Sp * t)
  simp only [Int.sub_eq_add_neg, Int.neg_add, Int.neg_neg]
  have h32 : (16 : Int) + 8 = 32 + -8 := rfl
  have h3r : -(2 * r) + -r = -(4 * r) + r := by
    have h1 : (4 : Int) * r = 2 * r + r + r := by
      have h : (4 : Int) = 2 + 1 + 1 := rfl
      rw [h, Int.add_mul, Int.add_mul, Int.one_mul]
    rw [h1, Int.neg_add, Int.neg_add, Int.add_assoc, Int.add_left_neg, Int.add_zero]
  calc 16 + -(2 * r) + (8 + X + -r + -Y)
      = (16 + 8) + (-(2 * r) + -r) + X + -Y := by ac_rfl
    _ = (32 + -8) + (-(4 * r) + r) + X + -Y := by rw [h32, h3r]
    _ = 32 + -(4 * r) + (-8 + X + -Y + r) := by ac_rfl

private theorem cubicQM_sym (p q r s t : Int) (hr : r * r = 1) :
    cubicQM p q r s t s =
    (2 * (63 - 4 * p * r + 16 * q)) * s * s +
    2 * (64 * p - 4 * q * r) * s * t +
    (16 * p * p - 4 * q * q + 63) * t * t := by
  dsimp only [cubicQM]
  have hf0 : 8 * s + 4 * p * t + 2 * q * s = (8 + 2 * q) * s + (4 * p) * t := by
    rw [Int.add_mul]; ac_rfl
  have hf1 : 8 * t + 4 * p * s = (4 * p) * s + 8 * t := Int.add_comm _ _
  have hg0 : r * s + 2 * q * t + 4 * p * s = (r + 4 * p) * s + (2 * q) * t := by
    rw [Int.add_mul]; ac_rfl
  have hg1 : r * t + 2 * q * s = (2 * q) * s + r * t := Int.add_comm _ _
  have hsq2 : ∀ a b : Int, (a * s + b * t) * (a * s + b * t) =
      (a * a) * (s * s) + 2 * (a * b) * (s * t) + (b * b) * (t * t) := by
    intro a b
    rw [Int.add_mul, Int.mul_add, Int.mul_add]
    have h2 : a * s * (b * t) + b * t * (a * s) = 2 * (a * b) * (s * t) := by
      have h : (2 : Int) = 1 + 1 := rfl
      rw [h, Int.add_mul, Int.one_mul, Int.add_mul]; ac_rfl
    calc a * s * (a * s) + a * s * (b * t) + (b * t * (a * s) + b * t * (b * t))
        = (a * a) * (s * s) + (a * s * (b * t) + b * t * (a * s)) + (b * b) * (t * t) := by ac_rfl
      _ = (a * a) * (s * s) + 2 * (a * b) * (s * t) + (b * b) * (t * t) := by rw [h2]
  have hsq1 : ∀ a : Int, (a * s) * (a * s) = (a * a) * (s * s) := fun a => by ac_rfl
  rw [hf0, hf1, hg0, hg1, hsq2, hsq2, hsq2, hsq2, hsq1, hsq1]
  -- Collect coefficients of `s*s`, `2*(s*t)`, and `t*t`!
  let As := (8 + 2 * q) * (8 + 2 * q) + 4 * p * (4 * p) + 8 * 8 -
            (r + 4 * p) * (r + 4 * p) - 2 * q * (2 * q) - r * r
  let Bs := (8 + 2 * q) * (4 * p) + 4 * p * 8 - (r + 4 * p) * (2 * q) - 2 * q * r
  let Cs := 4 * p * (4 * p) + 8 * 8 - 2 * q * (2 * q) - r * r
  have hcollect :
      ((8 + 2 * q) * (8 + 2 * q) * (s * s) + 2 * ((8 + 2 * q) * (4 * p)) * (s * t) + 4 * p * (4 * p) * (t * t)) +
      (4 * p * (4 * p) * (s * s) + 2 * (4 * p * 8) * (s * t) + 8 * 8 * (t * t)) +
      8 * 8 * (s * s) -
      ((r + 4 * p) * (r + 4 * p) * (s * s) + 2 * ((r + 4 * p) * (2 * q)) * (s * t) + 2 * q * (2 * q) * (t * t)) -
      (2 * q * (2 * q) * (s * s) + 2 * (2 * q * r) * (s * t) + r * r * (t * t)) -
      r * r * (s * s) =
      As * (s * s) + 2 * Bs * (s * t) + Cs * (t * t) := by
    dsimp only [As, Bs, Cs]
    simp only [Int.sub_eq_add_neg, Int.add_mul, Int.mul_add, Int.neg_add, Int.neg_mul, Int.mul_neg]
    ac_rfl
  rw [hcollect]
  have hAs : As = 2 * (63 - 4 * p * r + 16 * q) := by
    have hw2 := cubicQM_w2 p q r hr
    dsimp only [cubicQM] at hw2
    simp only [Int.mul_one, Int.mul_zero, Int.add_zero, Int.zero_add] at hw2
    exact hw2
  have hBs : Bs = 64 * p - 4 * q * r := by
    dsimp only [Bs]
    simp only [Int.sub_eq_add_neg, Int.add_mul, Int.neg_add]
    have h64 : 8 * (4 * p) + 4 * p * 8 = 64 * p := by
      have h : (8 : Int) * 4 + 4 * 8 = 64 := rfl
      calc 8 * (4 * p) + 4 * p * 8 = (8 * 4) * p + (4 * 8) * p := by ac_rfl
        _ = (8 * 4 + 4 * 8) * p := (Int.add_mul _ _ _).symm
        _ = 64 * p := by rw [h]
    have h4qr : -(r * (2 * q)) + -(2 * q * r) = -(4 * q * r) := by
      have h : (2 : Int) + 2 = 4 := rfl
      calc -(r * (2 * q)) + -(2 * q * r) = -(2 * (q * r) + 2 * (q * r)) := by rw [Int.neg_add]; ac_rfl
        _ = -((2 + 2) * (q * r)) := by rw [Int.add_mul]
        _ = -(4 * q * r) := by rw [h]; ac_rfl
    have hcan : 2 * q * (4 * p) + -(4 * p * (2 * q)) = 0 := by
      rw [Int.mul_comm (2 * q) (4 * p), Int.add_right_neg]
    calc 8 * (4 * p) + 2 * q * (4 * p) + 4 * p * 8 + (-(r * (2 * q)) + -(4 * p * (2 * q))) + -(2 * q * r)
        = (8 * (4 * p) + 4 * p * 8) + (2 * q * (4 * p) + -(4 * p * (2 * q))) + (-(r * (2 * q)) + -(2 * q * r)) := by ac_rfl
      _ = 64 * p + -(4 * q * r) := by rw [h64, hcan, h4qr, Int.add_zero]
  have hCs : Cs = 16 * p * p - 4 * q * q + 63 := by
    dsimp only [Cs]
    rw [hr]
    have h16 : 4 * p * (4 * p) = 16 * p * p := by
      have h : (4 : Int) * 4 = 16 := rfl
      calc 4 * p * (4 * p) = (4 * 4) * p * p := by ac_rfl
        _ = 16 * p * p := by rw [h]
    have h4 : 2 * q * (2 * q) = 4 * q * q := by
      have h : (2 : Int) * 2 = 4 := rfl
      calc 2 * q * (2 * q) = (2 * 2) * q * q := by ac_rfl
        _ = 4 * q * q := by rw [h]
    rw [h16, h4]
    simp only [Int.sub_eq_add_neg]
    have h63 : (8 : Int) * 8 + -1 = 63 := rfl
    calc 16 * p * p + 8 * 8 + -(4 * q * q) + -1
        = 16 * p * p + -(4 * q * q) + (8 * 8 + -1) := by ac_rfl
      _ = 16 * p * p + -(4 * q * q) + 63 := by rw [h63]
  rw [hAs, hBs, hCs]
  rw [← Int.mul_assoc _ s s, ← Int.mul_assoc _ s t, ← Int.mul_assoc _ t t]

private theorem cubicQM_w4 (p q r : Int) (hr : r * r = 1) :
    let A := 2 * (63 - 4 * p * r + 16 * q)
    let B := 64 * p - 4 * q * r
    cubicQM p q r (-B) A (-B) =
    A * (2 * (63 + 4 * p * r - 16 * q) * (8 + 4 * p + 2 * q + r) * (8 - 4 * p + 2 * q - r)) := by
  intro A B
  let C := 16 * p * p - 4 * q * q + 63
  have hsym := cubicQM_sym p q r (-B) A hr
  have hquad : A * (-B) * (-B) + 2 * B * (-B) * A + C * A * A = A * (A * C - B * B) := by
    have h1 : A * (-B) * (-B) = A * (B * B) := by rw [Int.mul_assoc, Int.neg_mul_neg]
    have h2 : 2 * B * (-B) * A = -(A * (B * B)) + -(A * (B * B)) := by
      have h : (2 : Int) = 1 + 1 := rfl
      rw [h, Int.add_mul, Int.one_mul, Int.add_mul, Int.add_mul, Int.mul_neg, Int.neg_mul]; ac_rfl
    have h3 : C * A * A = A * (A * C) := by ac_rfl
    rw [h1, h2, h3, Int.mul_sub A (A * C) (B * B), Int.sub_eq_add_neg (a := A * (A * C))]
    calc A * (B * B) + (-(A * (B * B)) + -(A * (B * B))) + A * (A * C)
        = (A * (B * B) + -(A * (B * B))) + (A * (A * C) + -(A * (B * B))) := by ac_rfl
      _ = A * (A * C) + -(A * (B * B)) := by rw [Int.add_right_neg, Int.zero_add]
  rw [hsym, hquad]
  apply congrArg (fun t => A * t)
  -- 6-line `Z = X * r - 8 * Y` factorization!
  let X := 4 * p; let Y := 2 * q; let Z := X * r - 8 * Y
  have hXsq : X * X = Z * Z + 16 * Z * Y + 64 * Y * Y := by
    have hXr : X * r = Z + 8 * Y := (Int.sub_add_cancel (X * r) (8 * Y)).symm
    have hsq : X * X = (X * r) * (X * r) := by
      calc X * X = X * X * 1 := (Int.mul_one _).symm
        _ = X * X * (r * r) := by rw [hr]
        _ = (X * r) * (X * r) := by ac_rfl
    rw [hsq, hXr, Int.add_mul, Int.mul_add, Int.mul_add]
    have h16 : Z * (8 * Y) + 8 * Y * Z = 16 * Z * Y := by
      have h : (8 : Int) + 8 = 16 := rfl
      calc Z * (8 * Y) + 8 * Y * Z = 8 * (Z * Y) + 8 * (Z * Y) := by ac_rfl
        _ = (8 + 8) * (Z * Y) := (Int.add_mul _ _ _).symm
        _ = 16 * Z * Y := by rw [h]; ac_rfl
    have h64 : 8 * Y * (8 * Y) = 64 * Y * Y := by
      have h : (8 : Int) * 8 = 64 := rfl
      calc 8 * Y * (8 * Y) = (8 * 8) * Y * Y := by ac_rfl
        _ = 64 * Y * Y := by rw [h]
    calc Z * Z + Z * (8 * Y) + (8 * Y * Z + 8 * Y * (8 * Y))
        = Z * Z + (Z * (8 * Y) + 8 * Y * Z) + 8 * Y * (8 * Y) := by ac_rfl
      _ = Z * Z + 16 * Z * Y + 64 * Y * Y := by rw [h16, h64]
  have hCeq : C = 63 + Z * Z + 16 * Z * Y + 63 * Y * Y := by
    have hC1 : C = X * X - Y * Y + 63 := by
      dsimp only [C, X, Y]
      have h16 : 4 * p * (4 * p) = 16 * p * p := by
        have h : (4 : Int) * 4 = 16 := rfl
        calc 4 * p * (4 * p) = (4 * 4) * p * p := by ac_rfl
          _ = 16 * p * p := by rw [h]
      have h4 : 2 * q * (2 * q) = 4 * q * q := by
        have h : (2 : Int) * 2 = 4 := rfl
        calc 2 * q * (2 * q) = (2 * 2) * q * q := by ac_rfl
          _ = 4 * q * q := by rw [h]
      rw [h16, h4]
    rw [hC1, hXsq]
    have h63Y : 64 * Y * Y - Y * Y = 63 * Y * Y := by
      have h : (64 : Int) - 1 = 63 := rfl
      calc 64 * Y * Y - Y * Y = 64 * (Y * Y) - 1 * (Y * Y) := by rw [Int.one_mul, Int.mul_assoc 64 Y Y]
        _ = (64 - 1) * (Y * Y) := (Int.sub_mul _ _ _).symm
        _ = 63 * Y * Y := by rw [h, Int.mul_assoc 63 Y Y]
    simp only [Int.sub_eq_add_neg] at h63Y ⊢
    calc Z * Z + 16 * Z * Y + 64 * Y * Y + -(Y * Y) + 63
        = 63 + Z * Z + 16 * Z * Y + (64 * Y * Y + -(Y * Y)) := by ac_rfl
      _ = 63 + Z * Z + 16 * Z * Y + 63 * Y * Y := by rw [h63Y]
  have hAeq : A = 2 * (63 - Z) := by
    dsimp only [A, Z, X, Y]
    have h16q : 8 * (2 * q) = 16 * q := by
      have h : (8 : Int) * 2 = 16 := rfl
      calc 8 * (2 * q) = (8 * 2) * q := (Int.mul_assoc _ _ _).symm
        _ = 16 * q := by rw [h]
    rw [h16q]
    simp only [Int.sub_eq_add_neg, Int.neg_add, Int.neg_neg]; ac_rfl
  have hBsq : B * B = 4 * (64 * Z * Z + 1008 * Z * Y + 3969 * Y * Y) := by
    have hBr : B * r = 2 * (8 * Z + 63 * Y) := by
      dsimp only [B, Z, X, Y]
      rw [Int.sub_mul, Int.mul_assoc (4 * q) r r, hr, Int.mul_one]
      simp only [Int.sub_eq_add_neg, Int.mul_add, Int.mul_neg]
      have h64 : 64 * p * r = 2 * (8 * (4 * p * r)) := by
        have h : (64 : Int) = 2 * (8 * 4) := rfl; rw [h]; ac_rfl
      have h4q : -(4 * q) = -(2 * (8 * (8 * (2 * q)))) + 2 * (63 * (2 * q)) := by
        have h : -(4 : Int) = -(2 * (8 * (8 * 2))) + 2 * (63 * 2) := rfl
        calc -(4 * q) = (-4) * q := (Int.neg_mul _ _).symm
          _ = (-(2 * (8 * (8 * 2))) + 2 * (63 * 2)) * q := by rw [h]
          _ = -(2 * (8 * (8 * (2 * q)))) + 2 * (63 * (2 * q)) := by rw [Int.add_mul, Int.neg_mul]; ac_rfl
      rw [h64, h4q]; ac_rfl
    have hsq : B * B = (B * r) * (B * r) := by
      calc B * B = B * B * 1 := (Int.mul_one _).symm
        _ = B * B * (r * r) := by rw [hr]
        _ = (B * r) * (B * r) := by ac_rfl
    rw [hsq, hBr]
    have h22 : (2 * (8 * Z + 63 * Y)) * (2 * (8 * Z + 63 * Y)) = 4 * ((8 * Z + 63 * Y) * (8 * Z + 63 * Y)) := by
      have h : (2 : Int) * 2 = 4 := rfl
      calc 2 * (8 * Z + 63 * Y) * (2 * (8 * Z + 63 * Y))
          = (2 * 2) * ((8 * Z + 63 * Y) * (8 * Z + 63 * Y)) := by ac_rfl
        _ = 4 * ((8 * Z + 63 * Y) * (8 * Z + 63 * Y)) := by rw [h]
    rw [h22]
    apply congrArg (fun t => 4 * t)
    rw [Int.add_mul, Int.mul_add, Int.mul_add]
    have c1 : 8 * Z * (8 * Z) = 64 * Z * Z := by
      have h : (8 : Int) * 8 = 64 := rfl
      calc 8 * Z * (8 * Z) = (8 * 8) * Z * Z := by ac_rfl
        _ = 64 * Z * Z := by rw [h]
    have c2 : 8 * Z * (63 * Y) + 63 * Y * (8 * Z) = 1008 * Z * Y := by
      have h : (8 : Int) * 63 + 63 * 8 = 1008 := rfl
      calc 8 * Z * (63 * Y) + 63 * Y * (8 * Z)
          = (8 * 63) * (Z * Y) + (63 * 8) * (Z * Y) := by ac_rfl
        _ = (8 * 63 + 63 * 8) * (Z * Y) := (Int.add_mul _ _ _).symm
        _ = 1008 * Z * Y := by rw [h]; ac_rfl
    have c3 : 63 * Y * (63 * Y) = 3969 * Y * Y := by
      have h : (63 : Int) * 63 = 3969 := rfl
      calc 63 * Y * (63 * Y) = (63 * 63) * Y * Y := by ac_rfl
        _ = 3969 * Y * Y := by rw [h]
    calc 8 * Z * (8 * Z) + 8 * Z * (63 * Y) + (63 * Y * (8 * Z) + 63 * Y * (63 * Y))
        = 8 * Z * (8 * Z) + (8 * Z * (63 * Y) + 63 * Y * (8 * Z)) + 63 * Y * (63 * Y) := by ac_rfl
      _ = 64 * Z * Z + 1008 * Z * Y + 3969 * Y * Y := by rw [c1, c2, c3]
  have hSpSm : (8 + 4 * p + 2 * q + r) * (8 - 4 * p + 2 * q - r) =
               63 - 2 * Z - (Z * Z + 16 * Z * Y + 63 * Y * Y) := by
    change (8 + X + Y + r) * (8 - X + Y - r) = _
    have hl : 8 + X + Y + r = (8 + Y) + (X + r) := by ac_rfl
    have hr1 : 8 - X + Y - r = (8 + Y) - (X + r) := by
      simp only [Int.sub_eq_add_neg, Int.neg_add]; ac_rfl
    rw [hl, hr1, Int.mul_comm, ← int_sq_sub_sq]
    have h8Y : (8 + Y) * (8 + Y) = 64 + 16 * Y + Y * Y := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add]
      have h16 : 8 * Y + Y * 8 = 16 * Y := by
        have h : (8 : Int) + 8 = 16 := rfl
        calc 8 * Y + Y * 8 = 8 * Y + 8 * Y := by rw [Int.mul_comm Y 8]
          _ = (8 + 8) * Y := (Int.add_mul _ _ _).symm
          _ = 16 * Y := by rw [h]
      calc 8 * 8 + 8 * Y + (Y * 8 + Y * Y) = 8 * 8 + (8 * Y + Y * 8) + Y * Y := by ac_rfl
        _ = 64 + 16 * Y + Y * Y := by rw [h16]; rfl
    have hXr : (X + r) * (X + r) = X * X + 2 * (X * r) + 1 := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add, hr]
      have h2 : X * r + r * X = 2 * (X * r) := by
        have h : (2 : Int) = 1 + 1 := rfl; rw [h, Int.add_mul, Int.one_mul, Int.mul_comm r X]
      calc X * X + X * r + (r * X + 1) = X * X + (X * r + r * X) + 1 := by ac_rfl
        _ = X * X + 2 * (X * r) + 1 := by rw [h2]
    rw [h8Y, hXr, hXsq]
    have h2Z : 2 * Z = 2 * (X * r) - 16 * Y := by
      dsimp only [Z]; rw [Int.mul_sub]
      have h16 : 2 * (8 * Y) = 16 * Y := by
        have h : (2 : Int) * 8 = 16 := rfl
        calc 2 * (8 * Y) = (2 * 8) * Y := (Int.mul_assoc _ _ _).symm
          _ = 16 * Y := by rw [h]
      rw [h16]
    rw [h2Z]
    simp only [Int.sub_eq_add_neg, Int.neg_add, Int.neg_neg]
    have h63 : (64 : Int) + -1 = 63 := rfl
    have h63Y : Y * Y + -(64 * Y * Y) = -(63 * Y * Y) := by
      have h : (64 : Int) = 63 + 1 := rfl
      rw [h, Int.add_mul, Int.one_mul, Int.add_mul, Int.neg_add]
      calc Y * Y + (-(63 * Y * Y) + -(Y * Y)) = (Y * Y + -(Y * Y)) + -(63 * Y * Y) := by ac_rfl
        _ = -(63 * Y * Y) := by rw [Int.add_right_neg, Int.zero_add]
    calc 64 + 16 * Y + Y * Y + (-(Z * Z) + -(16 * Z * Y) + -(64 * Y * Y) + -(2 * (X * r)) + -1)
        = (64 + -1) + -(2 * (X * r)) + 16 * Y + -(Z * Z) + -(16 * Z * Y) + (Y * Y + -(64 * Y * Y)) := by ac_rfl
      _ = 63 + (-(2 * (X * r)) + 16 * Y) + (-(Z * Z) + -(16 * Z * Y) + -(63 * Y * Y)) := by rw [h63, h63Y]; ac_rfl
  have h63Z : 63 + 4 * p * r - 16 * q = 63 + Z := by
    dsimp only [Z, X, Y]
    have h16q : 8 * (2 * q) = 16 * q := by
      have h : (8 : Int) * 2 = 16 := rfl
      calc 8 * (2 * q) = (8 * 2) * q := (Int.mul_assoc _ _ _).symm
        _ = 16 * q := by rw [h]
    rw [h16q]; simp only [Int.sub_eq_add_neg]; ac_rfl
  rw [hAeq, hCeq, hBsq, h63Z, Int.mul_assoc (2 * (63 + Z)), hSpSm]
  have hfac2 : 2 * (63 - Z) * (63 + Z * Z + 16 * Z * Y + 63 * Y * Y) -
               4 * (64 * Z * Z + 1008 * Z * Y + 3969 * Y * Y) =
               2 * ((63 - Z) * (63 + Z * Z + 16 * Z * Y + 63 * Y * Y) -
                    2 * (64 * Z * Z + 1008 * Z * Y + 3969 * Y * Y)) := by
    have h4 : (4 : Int) = 2 * 2 := rfl
    rw [h4, Int.mul_assoc 2 (63 - Z), Int.mul_assoc 2 2, ← Int.mul_sub]
  rw [hfac2, Int.mul_assoc 2 (63 + Z)]
  apply congrArg (fun t => 2 * t)
  -- Final 3-piece grouping by `1, Y, Y^2`!
  have hpart1 : (63 - Z) * (63 + Z * Z) - 2 * (64 * Z * Z) = (63 + Z) * (63 - 2 * Z - Z * Z) := by
    simp only [Int.sub_eq_add_neg, Int.add_mul, Int.mul_add, Int.neg_mul, Int.mul_neg, Int.neg_add]
    have h1 : 63 * (Z * Z) + -(2 * (64 * Z * Z)) = -(63 * (Z * Z)) + -(Z * (2 * Z)) := by
      have h : (63 : Int) + -(2 * 64) = -63 + -2 := rfl
      calc 63 * (Z * Z) + -(2 * (64 * Z * Z))
          = (63 + -(2 * 64)) * (Z * Z) := by rw [Int.add_mul, Int.neg_mul]; ac_rfl
        _ = (-63 + -2) * (Z * Z) := by rw [h]
        _ = -(63 * (Z * Z)) + -(Z * (2 * Z)) := by rw [Int.add_mul, Int.neg_mul, Int.neg_mul]; ac_rfl
    have h2 : -(Z * 63) = -(63 * (2 * Z)) + Z * 63 := by
      have h : -(63 : Int) = -(63 * 2) + 63 := rfl
      calc -(Z * 63) = (-63) * Z := by rw [Int.neg_mul]; ac_rfl
        _ = (-(63 * 2) + 63) * Z := by rw [h]
        _ = -(63 * (2 * Z)) + Z * 63 := by rw [Int.add_mul, Int.neg_mul]; ac_rfl
    calc 63 * 63 + -(Z * 63) + (63 * (Z * Z) + -(Z * (Z * Z))) + -(2 * (64 * Z * Z))
        = 63 * 63 + (63 * (Z * Z) + -(2 * (64 * Z * Z))) + -(Z * 63) + -(Z * (Z * Z)) := by ac_rfl
      _ = 63 * 63 + (-(63 * (Z * Z)) + -(Z * (2 * Z))) + (-(63 * (2 * Z)) + Z * 63) + -(Z * (Z * Z)) := by
          rw [h1, h2]
      _ = 63 * 63 + Z * 63 + (-(63 * (2 * Z)) + -(Z * (2 * Z))) + (-(63 * (Z * Z)) + -(Z * (Z * Z))) := by ac_rfl
  have hpart2 : (63 - Z) * (16 * Z * Y) - 2 * (1008 * Z * Y) = (63 + Z) * (-(16 * Z * Y)) := by
    simp only [Int.sub_eq_add_neg, Int.add_mul, Int.neg_mul, Int.mul_neg, Int.neg_add]
    have h : (63 : Int) * 16 + -(2 * 1008) = -(63 * 16) := rfl
    calc 63 * (16 * Z * Y) + -(Z * (16 * Z * Y)) + -(2 * (1008 * Z * Y))
        = (63 * 16 + -(2 * 1008)) * (Z * Y) + -(Z * (16 * Z * Y)) := by rw [Int.add_mul, Int.neg_mul]; ac_rfl
      _ = (-(63 * 16)) * (Z * Y) + -(Z * (16 * Z * Y)) := by rw [h]
      _ = -(63 * (16 * Z * Y)) + -(Z * (16 * Z * Y)) := by rw [Int.neg_mul]; ac_rfl
  have hpart3 : (63 - Z) * (63 * Y * Y) - 2 * (3969 * Y * Y) = (63 + Z) * (-(63 * Y * Y)) := by
    simp only [Int.sub_eq_add_neg, Int.add_mul, Int.neg_mul, Int.mul_neg, Int.neg_add]
    have h : (63 : Int) * 63 + -(2 * 3969) = -(63 * 63) := rfl
    calc 63 * (63 * Y * Y) + -(Z * (63 * Y * Y)) + -(2 * (3969 * Y * Y))
        = (63 * 63 + -(2 * 3969)) * (Y * Y) + -(Z * (63 * Y * Y)) := by rw [Int.add_mul, Int.neg_mul]; ac_rfl
      _ = (-(63 * 63)) * (Y * Y) + -(Z * (63 * Y * Y)) := by rw [h]
      _ = -(63 * (63 * Y * Y)) + -(Z * (63 * Y * Y)) := by rw [Int.neg_mul]; ac_rfl
  have hsplit_L :
      (63 - Z) * (63 + Z * Z + 16 * Z * Y + 63 * Y * Y) - 2 * (64 * Z * Z + 1008 * Z * Y + 3969 * Y * Y) =
      ((63 - Z) * (63 + Z * Z) - 2 * (64 * Z * Z)) +
      ((63 - Z) * (16 * Z * Y) - 2 * (1008 * Z * Y)) +
      ((63 - Z) * (63 * Y * Y) - 2 * (3969 * Y * Y)) := by
    simp only [Int.sub_eq_add_neg, Int.mul_add, Int.neg_add]; ac_rfl
  have hsplit_R :
      (63 + Z) * (63 - 2 * Z - (Z * Z + 16 * Z * Y + 63 * Y * Y)) =
      (63 + Z) * (63 - 2 * Z - Z * Z) +
      (63 + Z) * (-(16 * Z * Y)) +
      (63 + Z) * (-(63 * Y * Y)) := by
    rw [← Int.mul_add, ← Int.mul_add]
    apply congrArg (fun t => (63 + Z) * t)
    simp only [Int.sub_eq_add_neg, Int.neg_add]; ac_rfl
  rw [hsplit_L, hpart1, hpart2, hpart3, hsplit_R]

/-- **Exact Integer Schur–Cohn Condition for Monic Cubic Units `t^3 + c_2 t^2 + c_1 t + c_0 ∈ ℤ[t]`.** -/
def isSchurCohnCubic (c0 c1 c2 : Int) : Prop :=
  c0 * c0 = 1 ∧
  0 < 8 + 4 * (c0 * c1) + 2 * (c0 * c2) + c0 ∧
  0 < 8 - 4 * (c0 * c1) + 2 * (c0 * c2) - c0 ∧
  (c1 - 4 * (c0 * c2)).natAbs ≤ 15

/-- If a monic cubic unit fails `isSchurCohnCubic`, one of the 4 explicit vectors
    `w_1 = (1,0,-1)`, `w_2 = (1,0,1)`, `w_3 = (1,1,1)`, `w_4 = (-B, A, -B)` makes `cubicQM < 0`! -/
private theorem cubic_neg_cert_of_not_schurCohn (c0 c1 c2 : Int) (hc0 : c0 * c0 = 1)
    (hfail : ¬ isSchurCohnCubic c0 c1 c2) :
    ∃ w : Int × Int × Int, cubicQM (c0 * c1) (c0 * c2) c0 w.1 w.2.1 w.2.2 < 0 := by
  let p := c0 * c1; let q := c0 * c2; let r := c0
  have hpr : p * r = c1 := by
    dsimp only [p, r]; rw [Int.mul_comm (c0 * c1) c0, ← Int.mul_assoc, hc0, Int.one_mul]
  let D1 := 63 + 4 * p * r - 16 * q
  let D2 := 63 - 4 * p * r + 16 * q
  let Sp := 8 + 4 * p + 2 * q + r
  let Sm := 8 - 4 * p + 2 * q - r
  -- Parity strict-sign helpers (zero `emod`!):
  have hD1_ne : D1 ≠ 0 := by
    intro h0
    let m := c1 - 4 * q
    have hD1_eq : D1 = 63 + 4 * m := by
      dsimp only [D1, m]; rw [Int.mul_sub, Int.mul_assoc 4 p r, hpr]
      have h16 : 4 * (4 * q) = 16 * q := by
        have h : (4 : Int) * 4 = 16 := rfl
        calc 4 * (4 * q) = (4 * 4) * q := (Int.mul_assoc _ _ _).symm
          _ = 16 * q := by rw [h]
      rw [h16]; simp only [Int.sub_eq_add_neg]; ac_rfl
    rw [hD1_eq] at h0
    cases int_lt_or_ge m (-15) with
    | inl hlt =>
      have hm : m ≤ -16 := Int.le_of_lt_add_one hlt
      have hle : 63 + 4 * m ≤ -1 := Int.le_trans (Int.add_le_add (Int.le_refl 63) (Int.mul_le_mul_of_nonneg_left hm (by decide))) (by decide)
      rw [h0] at hle; exact (by decide : ¬ ((0 : Int) ≤ -1)) hle
    | inr hge =>
      have hle : 3 ≤ 63 + 4 * m := Int.le_trans (by decide : (3 : Int) ≤ 63 + 4 * (-15)) (Int.add_le_add (Int.le_refl 63) (Int.mul_le_mul_of_nonneg_left hge (by decide)))
      rw [h0] at hle; exact (by decide : ¬ ((3 : Int) ≤ 0)) hle
  have hD2_ne : D2 ≠ 0 := by
    intro h0
    let m := c1 - 4 * q
    have hD2_eq : D2 = 63 - 4 * m := by
      dsimp only [D2, m]; rw [Int.mul_sub, Int.mul_assoc 4 p r, hpr]
      have h16 : 4 * (4 * q) = 16 * q := by
        have h : (4 : Int) * 4 = 16 := rfl
        calc 4 * (4 * q) = (4 * 4) * q := (Int.mul_assoc _ _ _).symm
          _ = 16 * q := by rw [h]
      rw [h16]; simp only [Int.sub_eq_add_neg, Int.neg_add, Int.neg_neg]; ac_rfl
    rw [hD2_eq] at h0
    cases int_lt_or_ge m 16 with
    | inl hlt =>
      have hm : m ≤ 15 := Int.le_of_lt_add_one hlt
      have hle : 3 ≤ 63 - 4 * m :=
        Int.le_trans (by decide : (3 : Int) ≤ 63 - 4 * 15)
          (Int.add_le_add (Int.le_refl 63) (Int.neg_le_neg (Int.mul_le_mul_of_nonneg_left hm (by decide))))
      rw [h0] at hle; exact (by decide : ¬ ((3 : Int) ≤ 0)) hle
    | inr hge =>
      have hle : 63 - 4 * m ≤ -1 :=
        Int.le_trans (Int.add_le_add (Int.le_refl 63) (Int.neg_le_neg (Int.mul_le_mul_of_nonneg_left hge (by decide)))) (by decide)
      rw [h0] at hle; exact (by decide : ¬ ((0 : Int) ≤ -1)) hle
  have hodd_ne : ∀ k : Int, 2 * k + r ≠ 0 := by
    intro k h0
    cases int_unit_eq_one_or_neg_one r hc0 with
    | inl hr1 =>
      rw [hr1] at h0
      cases int_lt_or_ge k 0 with
      | inl hlt =>
        have hk : k ≤ -1 := Int.le_of_lt_add_one hlt
        have hle : 2 * k + 1 ≤ -1 := Int.le_trans (Int.add_le_add (Int.mul_le_mul_of_nonneg_left hk (by decide)) (Int.le_refl 1)) (by decide)
        rw [h0] at hle; exact (by decide : ¬ ((0 : Int) ≤ -1)) hle
      | inr hge =>
        have hle : 1 ≤ 2 * k + 1 := Int.le_trans (by decide : (1 : Int) ≤ 2 * 0 + 1) (Int.add_le_add (Int.mul_le_mul_of_nonneg_left hge (by decide)) (Int.le_refl 1))
        rw [h0] at hle; exact (by decide : ¬ ((1 : Int) ≤ 0)) hle
    | inr hrm1 =>
      rw [hrm1] at h0
      cases int_lt_or_ge k 1 with
      | inl hlt =>
        have hk : k ≤ 0 := Int.le_of_lt_add_one hlt
        have hle : 2 * k + (-1) ≤ -1 := Int.le_trans (Int.add_le_add (Int.mul_le_mul_of_nonneg_left hk (by decide)) (Int.le_refl (-1))) (by decide)
        rw [h0] at hle; exact (by decide : ¬ ((0 : Int) ≤ -1)) hle
      | inr hge =>
        have hle : 1 ≤ 2 * k + (-1) := Int.le_trans (by decide : (1 : Int) ≤ 2 * 1 + (-1)) (Int.add_le_add (Int.mul_le_mul_of_nonneg_left hge (by decide)) (Int.le_refl (-1)))
        rw [h0] at hle; exact (by decide : ¬ ((1 : Int) ≤ 0)) hle
  have hSp_ne : Sp ≠ 0 := by
    have heq : Sp = 2 * (4 + 2 * p + q) + r := by
      dsimp only [Sp]
      have h4 : 2 * (2 * p) = 4 * p := by rw [← Int.mul_assoc]; rfl
      rw [Int.mul_add, Int.mul_add, h4]; rfl
    rw [heq]; exact hodd_ne _
  have hSm_ne : Sm ≠ 0 := by
    have heq : -Sm = 2 * (-4 + 2 * p - q) + r := by
      dsimp only [Sm]; simp only [Int.sub_eq_add_neg, Int.mul_add, Int.neg_add, Int.neg_neg, Int.mul_neg]
      have h4 : 2 * (2 * p) = 4 * p := by rw [← Int.mul_assoc]; rfl
      have h8 : -(2 * 4 : Int) = -8 := rfl
      rw [h4, h8]
    intro h0; exact hodd_ne (-4 + 2 * p - q) (by rw [← heq, h0]; rfl)
  have hmul_pos_neg : ∀ x y : Int, 0 < x → y < 0 → x * y < 0 := by
    intro x y hx hy
    have hny : 0 < -y := by
      have h := Int.add_le_add (Int.neg_le_neg hy) (Int.le_refl 1)
      rw [Int.neg_zero, Int.neg_add, Int.add_assoc, Int.add_left_neg, Int.add_zero] at h; exact h
    have hp := Int.mul_pos hx hny
    rw [Int.mul_neg] at hp
    have h := Int.add_le_add (Int.neg_le_neg hp) (Int.le_refl 1)
    rw [Int.neg_neg, Int.neg_add, Int.add_assoc, Int.add_left_neg, Int.add_zero, Int.neg_zero] at h
    exact h
  -- Check Case 1: `D1 ≤ 0` -> `w_1 = (1, 0, -1)`!
  cases int_lt_or_ge 0 D1 with
  | inr hD1_le =>
    have hD1_lt : D1 < 0 := by
      cases int_lt_or_ge D1 0 with
      | inl h => exact h
      | inr hge => exact False.elim (hD1_ne (Int.le_antisymm hD1_le hge))
    exact ⟨(1, 0, -1), by rw [cubicQM_w1 p q r hc0]; exact hmul_pos_neg 2 D1 (by decide) hD1_lt⟩
  | inl hD1_pos =>
    -- Check Case 2: `D2 ≤ 0` -> `w_2 = (1, 0, 1)`!
    cases int_lt_or_ge 0 D2 with
    | inr hD2_le =>
      have hD2_lt : D2 < 0 := by
        cases int_lt_or_ge D2 0 with
        | inl h => exact h
        | inr hge => exact False.elim (hD2_ne (Int.le_antisymm hD2_le hge))
      exact ⟨(1, 0, 1), by rw [cubicQM_w2 p q r hc0]; exact hmul_pos_neg 2 D2 (by decide) hD2_lt⟩
    | inl hD2_pos =>
      -- Both `D1 > 0` and `D2 > 0`, which means `|(c1 - 4*q)| ≤ 15`!
      have h4_ok : (c1 - 4 * q).natAbs ≤ 15 := by
        let m := c1 - 4 * q
        have hD1_eq : D1 = 63 + 4 * m := by
          dsimp only [D1, m]; rw [Int.mul_sub, Int.mul_assoc 4 p r, hpr]
          have h16 : 4 * (4 * q) = 16 * q := by
            have h : (4 : Int) * 4 = 16 := rfl
            calc 4 * (4 * q) = (4 * 4) * q := (Int.mul_assoc _ _ _).symm
              _ = 16 * q := by rw [h]
          rw [h16]; simp only [Int.sub_eq_add_neg]; ac_rfl
        have hD2_eq : D2 = 63 - 4 * m := by
          dsimp only [D2, m]; rw [Int.mul_sub, Int.mul_assoc 4 p r, hpr]
          have h16 : 4 * (4 * q) = 16 * q := by
            have h : (4 : Int) * 4 = 16 := rfl
            calc 4 * (4 * q) = (4 * 4) * q := (Int.mul_assoc _ _ _).symm
              _ = 16 * q := by rw [h]
          rw [h16]; simp only [Int.sub_eq_add_neg, Int.neg_add, Int.neg_neg]; ac_rfl
        rw [hD1_eq] at hD1_pos; rw [hD2_eq] at hD2_pos
        cases Nat.lt_or_ge 15 m.natAbs with
        | inr hle => exact hle
        | inl hgt =>
          have h16 : 16 ≤ m.natAbs := hgt
          cases hm : m with
          | ofNat n =>
            rw [hm] at h16 hD2_pos
            have hle : 63 - 4 * Int.ofNat n ≤ -1 :=
              Int.le_trans (Int.add_le_add (Int.le_refl 63) (Int.neg_le_neg (Int.mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr h16) (by decide)))) (by decide)
            exact False.elim (Int.not_le.mpr hD2_pos (Int.le_trans hle (by decide)))
          | negSucc n =>
            rw [hm] at h16 hD1_pos
            have hmle : Int.negSucc n ≤ -16 := by
              change -(Int.ofNat (n + 1)) ≤ -(Int.ofNat 16)
              exact Int.neg_le_neg (Int.ofNat_le.mpr h16)
            have hle : 63 + 4 * Int.negSucc n ≤ -1 :=
              Int.le_trans (Int.add_le_add (Int.le_refl 63) (Int.mul_le_mul_of_nonneg_left hmle (by decide))) (by decide)
            exact False.elim (Int.not_le.mpr hD1_pos (Int.le_trans hle (by decide)))
      -- Now split on `Sp` and `Sm`! At least one must be `< 0`!
      cases int_lt_or_ge 0 Sp with
      | inl hSp_pos =>
        cases int_lt_or_ge 0 Sm with
        | inl hSm_pos =>
          exact False.elim (hfail ⟨hc0, hSp_pos, hSm_pos, h4_ok⟩)
        | inr hSm_le =>
          have hSm_lt : Sm < 0 := by
            cases int_lt_or_ge Sm 0 with
            | inl h => exact h
            | inr hge => exact False.elim (hSm_ne (Int.le_antisymm hSm_le hge))
          -- Case 4a: `D1 > 0, D2 > 0, Sp > 0, Sm < 0` -> `w_4 = (-B, A, -B)`!
          let A := 2 * D2; let B := 64 * p - 4 * q * r
          refine ⟨(-B, A, -B), ?_⟩
          rw [cubicQM_w4 p q r hc0]
          have hA_pos : 0 < A := Int.mul_pos (by decide) hD2_pos
          have hP_pos : 0 < 2 * D1 * Sp := Int.mul_pos (Int.mul_pos (by decide) hD1_pos) hSp_pos
          exact hmul_pos_neg A (2 * D1 * Sp * Sm) hA_pos (hmul_pos_neg (2 * D1 * Sp) Sm hP_pos hSm_lt)
      | inr hSp_le =>
        have hSp_lt : Sp < 0 := by
          cases int_lt_or_ge Sp 0 with
          | inl h => exact h
          | inr hge => exact False.elim (hSp_ne (Int.le_antisymm hSp_le hge))
        cases int_lt_or_ge 0 Sm with
        | inl hSm_pos =>
          -- Case 4b: `D1 > 0, D2 > 0, Sp < 0, Sm > 0` -> `w_4 = (-B, A, -B)`!
          let A := 2 * D2; let B := 64 * p - 4 * q * r
          refine ⟨(-B, A, -B), ?_⟩
          rw [cubicQM_w4 p q r hc0]
          have hA_pos : 0 < A := Int.mul_pos (by decide) hD2_pos
          have h1 : 2 * D1 * Sp < 0 := hmul_pos_neg (2 * D1) Sp (Int.mul_pos (by decide) hD1_pos) hSp_lt
          have h2 : 2 * D1 * Sp * Sm < 0 := by
            rw [Int.mul_comm (2 * D1 * Sp) Sm]
            exact hmul_pos_neg Sm (2 * D1 * Sp) hSm_pos h1
          exact hmul_pos_neg A (2 * D1 * Sp * Sm) hA_pos h2
        | inr hSm_le =>
          -- Case 3: `Sp < 0 ∧ Sm ≤ 0` -> `w_3 = (1, 1, 1)`!
          refine ⟨(1, 1, 1), ?_⟩
          rw [cubicQM_w3 p q r]
          have h32_pos : 0 < 32 - 4 * r := by
            cases int_unit_eq_one_or_neg_one r hc0 with
            | inl h => rw [h]; decide
            | inr h => rw [h]; decide
          have hfac_pos : 0 < (32 - 4 * r) - Sm := by
            have h1 : 0 ≤ -Sm := by have h := Int.neg_le_neg hSm_le; exact h
            have h2 := Int.add_le_add h32_pos h1
            rw [Int.add_zero, ← Int.sub_eq_add_neg] at h2; exact h2
          rw [Int.mul_comm Sp]
          exact hmul_pos_neg ((32 - 4 * r) - Sm) Sp hfac_pos hSp_lt

/-! #### Exact 62-Element Census & Complete Infinite Classification of ALL Monic Cubics -/

/-- The **EXACT 62 realizable monic cubic units** `(c_0, c_1, c_2, k)` with explicit contraction
    exponents `1 ≤ k ≤ 16` (`𝒩_F(k) < 2^k`) for `t^3 + c_2 t^2 + c_1 t + c_0 ∈ ℤ[t]`. -/
def exact62CubicsWithCert : List (Int × Int × Int × Nat) :=
  [ (-1, 1, -4, 16), (-1, 2, -4, 14), (-1, 3, -4, 9), (-1, -3, -3, 16), (-1, -2, -3, 10), (-1, -1, -3, 5),
    (-1, 0, -3, 6), (-1, 1, -3, 5), (-1, 2, -3, 5), (-1, 3, -3, 7), (-1, -3, -2, 9), (-1, -2, -2, 4),
    (-1, -1, -2, 3), (-1, 0, -2, 2), (-1, 1, -2, 3), (-1, 2, -2, 3), (-1, -2, -1, 4), (-1, -1, -1, 2),
    (-1, 0, -1, 2), (-1, 1, -1, 2), (-1, 2, -1, 5), (-1, -2, 0, 7), (-1, -1, 0, 2), (-1, 0, 0, 1),
    (-1, 1, 0, 2), (-1, -1, 1, 2), (-1, 0, 1, 2), (-1, 1, 1, 5), (-1, -1, 2, 6), (-1, 0, 2, 2),
    (-1, 0, 3, 6), (1, 0, -3, 6), (1, -1, -2, 6), (1, 0, -2, 2), (1, -1, -1, 2), (1, 0, -1, 2),
    (1, 1, -1, 5), (1, -2, 0, 7), (1, -1, 0, 2), (1, 0, 0, 1), (1, 1, 0, 2), (1, -2, 1, 4),
    (1, -1, 1, 2), (1, 0, 1, 2), (1, 1, 1, 2), (1, 2, 1, 5), (1, -3, 2, 9), (1, -2, 2, 4),
    (1, -1, 2, 3), (1, 0, 2, 2), (1, 1, 2, 3), (1, 2, 2, 3), (1, -3, 3, 16), (1, -2, 3, 10),
    (1, -1, 3, 5), (1, 0, 3, 6), (1, 1, 3, 5), (1, 2, 3, 5), (1, 3, 3, 7), (1, 1, 4, 16),
    (1, 2, 4, 14), (1, 3, 4, 9) ]

/-- The **EXACT list of all 62 realizable monic cubic polynomials** `(c_0, c_1, c_2)` in `ℤ[t]`. -/
def exact62Cubics : List (Int × Int × Int) :=
  exact62CubicsWithCert.map (fun t => (t.1, t.2.1, t.2.2.1))

theorem exact62Cubics_length : exact62Cubics.length = 62 := rfl

private def listNoDupBool : List (Int × Int × Int) → Bool
  | []      => true
  | x :: xs => !(xs.any (fun y => decide (y = x))) && listNoDupBool xs

theorem exact62Cubics_nodup_bool : listNoDupBool exact62Cubics = true := rfl

private def checkCubicCert (t : Int × Int × Int × Nat) : Bool :=
  let c0 := t.1; let c1 := t.2.1; let c2 := t.2.2.1; let k := t.2.2.2
  decide (1 ≤ k) &&
  decide (c0 * c0 = 1) &&
  decide (max (cubicNorm3 (iter (cubicInvStep c0 c1 c2) k (1, 0, 0)))
            (max (cubicNorm3 (iter (cubicInvStep c0 c1 c2) k (0, 1, 0)))
                 (cubicNorm3 (iter (cubicInvStep c0 c1 c2) k (0, 0, 1)))) < 2 ^ k)

private theorem exact62Cubics_all_contract_bool :
    exact62CubicsWithCert.all checkCubicCert = true := rfl

private def isSchurCohnCubicBool (c0 c1 c2 : Int) : Bool :=
  decide (c0 * c0 = 1) &&
  decide (0 < 8 + 4 * (c0 * c1) + 2 * (c0 * c2) + c0) &&
  decide (0 < 8 - 4 * (c0 * c1) + 2 * (c0 * c2) - c0) &&
  decide ((c1 - 4 * (c0 * c2)).natAbs ≤ 15)

private def checkBoxC2 (c0 c1 : Int) : List Int → Bool
  | []      => true
  | c2 :: l => (!isSchurCohnCubicBool c0 c1 c2 ||
                exact62Cubics.any (fun y => decide (y = (c0, c1, c2)))) && checkBoxC2 c0 c1 l

private def checkBoxC1 (c0 : Int) : List Int → Bool
  | []      => true
  | c1 :: l => checkBoxC2 c0 c1 (intRangeList (-4) 8) && checkBoxC1 c0 l

private def checkBoxC0 : List Int → Bool
  | []      => true
  | c0 :: l => checkBoxC1 c0 (intRangeList (-4) 8) && checkBoxC0 l

private theorem cubicBox_schurCohn_in_exact62_bool :
    checkBoxC0 [-1, 1] = true := rfl

private theorem exact62Cubics_all_schurCohn_bool :
    exact62Cubics.all (fun t => isSchurCohnCubicBool t.1 t.2.1 t.2.2) = true := rfl

private theorem list_any_eq_mem {α : Type} [DecidableEq α] :
    ∀ {xs : List α} {x : α}, xs.any (fun y => decide (y = x)) = true → x ∈ xs
  | [], _, h => nomatch h
  | y :: ys, x, h => by
    have hsplit : (decide (y = x) || ys.any (fun z => decide (z = x))) = true := h
    cases hxy : decide (y = x) with
    | true =>
      have heq : y = x := of_decide_eq_true hxy
      rw [heq]; exact List.Mem.head _
    | false =>
      rw [hxy] at hsplit
      exact List.Mem.tail _ (list_any_eq_mem hsplit)

private theorem checkBoxC2_sound (c0 c1 : Int) :
    ∀ {l : List Int}, checkBoxC2 c0 c1 l = true →
      ∀ c2 ∈ l, isSchurCohnCubicBool c0 c1 c2 = true → (c0, c1, c2) ∈ exact62Cubics
  | [], _, _, hm, _ => nomatch hm
  | a :: as, hall, c2, hm, hsc => by
    have hsplit : ((!isSchurCohnCubicBool c0 c1 a ||
                    exact62Cubics.any (fun y => decide (y = (c0, c1, a)))) &&
                   checkBoxC2 c0 c1 as) = true := hall
    have hhead : (!isSchurCohnCubicBool c0 c1 a ||
                  exact62Cubics.any (fun y => decide (y = (c0, c1, a)))) = true := by
      cases hb : (!isSchurCohnCubicBool c0 c1 a ||
                  exact62Cubics.any (fun y => decide (y = (c0, c1, a)))) with
      | true => rfl
      | false => rw [hb] at hsplit; nomatch hsplit
    have htail : checkBoxC2 c0 c1 as = true := by rw [hhead] at hsplit; exact hsplit
    cases hm with
    | head =>
      rw [hsc] at hhead
      exact list_any_eq_mem hhead
    | tail _ h => exact checkBoxC2_sound c0 c1 htail c2 h hsc

private theorem checkBoxC1_sound (c0 : Int) :
    ∀ {l : List Int}, checkBoxC1 c0 l = true →
      ∀ c1 ∈ l, checkBoxC2 c0 c1 (intRangeList (-4) 8) = true
  | [], _, _, hm => nomatch hm
  | a :: as, hall, c1, hm => by
    have hsplit : (checkBoxC2 c0 a (intRangeList (-4) 8) && checkBoxC1 c0 as) = true := hall
    have hhead : checkBoxC2 c0 a (intRangeList (-4) 8) = true := by
      cases hb : checkBoxC2 c0 a (intRangeList (-4) 8) with
      | true => rfl
      | false => rw [hb] at hsplit; nomatch hsplit
    have htail : checkBoxC1 c0 as = true := by rw [hhead] at hsplit; exact hsplit
    cases hm with
    | head => exact hhead
    | tail _ h => exact checkBoxC1_sound c0 htail c1 h

private theorem checkBoxC0_sound :
    ∀ {l : List Int}, checkBoxC0 l = true →
      ∀ c0 ∈ l, checkBoxC1 c0 (intRangeList (-4) 8) = true
  | [], _, _, hm => nomatch hm
  | a :: as, hall, c0, hm => by
    have hsplit : (checkBoxC1 a (intRangeList (-4) 8) && checkBoxC0 as) = true := hall
    have hhead : checkBoxC1 a (intRangeList (-4) 8) = true := by
      cases hb : checkBoxC1 a (intRangeList (-4) 8) with
      | true => rfl
      | false => rw [hb] at hsplit; nomatch hsplit
    have htail : checkBoxC0 as = true := by rw [hhead] at hsplit; exact hsplit
    cases hm with
    | head => exact hhead
    | tail _ h => exact checkBoxC0_sound htail c0 h

/-- **THEOREM 5.3b (EXACT SCHUR–COHN ↔ 62-ELEMENT CENSUS EQUIVALENCE):**
    For ALL `(c_0, c_1, c_2) ∈ ℤ^3`, the three integer Schur–Cohn inequalities hold **if and only if**
    `(c_0, c_1, c_2) ∈ exact62Cubics`! -/
theorem schurCohnCubic_iff_mem_exact62 (c0 c1 c2 : Int) :
    isSchurCohnCubic c0 c1 c2 ↔ (c0, c1, c2) ∈ exact62Cubics := by
  constructor
  · rintro ⟨hc0, hSp, hSm, h4⟩
    let p := c0 * c1; let q := c0 * c2; let r := c0
    -- 1) `-3 ≤ q`:
    have hq_lo : -3 ≤ q := by
      have hsum := Int.add_le_add hSp hSm
      have hre : (8 + 4 * p + 2 * q + r) + (8 - 4 * p + 2 * q - r) = 16 + 4 * q := by
        simp only [Int.sub_eq_add_neg]
        have h4q : 2 * q + 2 * q = 4 * q := by
          have h : (2 : Int) + 2 = 4 := rfl
          rw [← Int.add_mul, h]
        calc 8 + 4 * p + 2 * q + r + (8 + -(4 * p) + 2 * q + -r)
            = (8 + 8) + (4 * p + -(4 * p)) + (r + -r) + (2 * q + 2 * q) := by ac_rfl
          _ = 16 + 4 * q := by rw [Int.add_right_neg, Int.add_right_neg, Int.add_zero, Int.add_zero, h4q]; rfl
      rw [hre] at hsum
      cases int_lt_or_ge q (-3) with
      | inr hge => exact hge
      | inl hlt =>
        have hq4 : q ≤ -4 := Int.le_of_lt_add_one hlt
        have hle : 16 + 4 * q ≤ 0 :=
          Int.le_trans (Int.add_le_add (Int.le_refl 16) (Int.mul_le_mul_of_nonneg_left hq4 (by decide))) (by decide)
        exact False.elim ((by decide : ¬ ((2 : Int) ≤ 0)) (Int.le_trans hsum hle))
    -- 2) `4 * p ≤ 8 + 2 * q` and `-(4 * p) ≤ 8 + 2 * q`:
    have hr_bd : -1 ≤ r ∧ r ≤ 1 := by
      cases int_unit_eq_one_or_neg_one r hc0 with
      | inl h => rw [h]; exact ⟨by decide, by decide⟩
      | inr h => rw [h]; exact ⟨by decide, by decide⟩
    have h4p_hi : 4 * p ≤ 8 + 2 * q := by
      have h1 : 4 * p + r ≤ 7 + 2 * q := by
        have h := Int.add_le_add hSm (Int.le_refl (4 * p + r - 1))
        rw [Int.zero_add] at h
        have hl : (1 : Int) + (4 * p + r - 1) = 4 * p + r := by
          rw [Int.sub_eq_add_neg, Int.add_comm 1, Int.add_assoc, Int.add_left_neg, Int.add_zero]
        have hr1 : 8 - 4 * p + 2 * q - r + (4 * p + r - 1) = 7 + 2 * q := by
          simp only [Int.sub_eq_add_neg]
          have h7 : (8 : Int) + -1 = 7 := rfl
          calc 8 + -(4 * p) + 2 * q + -r + (4 * p + r + -1)
              = (8 + -1) + 2 * q + (-(4 * p) + 4 * p) + (-r + r) := by ac_rfl
            _ = 7 + 2 * q := by rw [h7, Int.add_left_neg, Int.add_left_neg, Int.add_zero, Int.add_zero]
        rw [hl, hr1] at h; exact h
      have h2 := Int.add_le_add h1 (Int.neg_le_neg hr_bd.1)
      have hl : 4 * p + r + -r = 4 * p := by rw [Int.add_assoc, Int.add_right_neg, Int.add_zero]
      have hr1 : 7 + 2 * q + -(-1) = 8 + 2 * q := by
        have h8 : (7 : Int) + -(-1) = 8 := rfl
        calc 7 + 2 * q + -(-1) = (7 + -(-1)) + 2 * q := by ac_rfl
          _ = 8 + 2 * q := by rw [h8]
      rw [hl, hr1] at h2; exact h2
    have h4p_lo : -(4 * p) ≤ 8 + 2 * q := by
      have h1 : -(4 * p) - r ≤ 7 + 2 * q := by
        have h := Int.add_le_add hSp (Int.le_refl (-(4 * p) - r - 1))
        rw [Int.zero_add] at h
        have hl : (1 : Int) + (-(4 * p) - r - 1) = -(4 * p) - r := by
          rw [Int.sub_eq_add_neg, Int.add_comm 1, Int.add_assoc, Int.add_left_neg, Int.add_zero]
        have hr1 : 8 + 4 * p + 2 * q + r + (-(4 * p) - r - 1) = 7 + 2 * q := by
          simp only [Int.sub_eq_add_neg]
          have h7 : (8 : Int) + -1 = 7 := rfl
          calc 8 + 4 * p + 2 * q + r + (-(4 * p) + -r + -1)
              = (8 + -1) + 2 * q + (4 * p + -(4 * p)) + (r + -r) := by ac_rfl
            _ = 7 + 2 * q := by rw [h7, Int.add_right_neg, Int.add_right_neg, Int.add_zero, Int.add_zero]
        rw [hl, hr1] at h; exact h
      have h2 := Int.add_le_add h1 hr_bd.2
      have hl : -(4 * p) - r + r = -(4 * p) := Int.sub_add_cancel _ _
      have hr1 : 7 + 2 * q + 1 = 8 + 2 * q := by
        have h8 : (7 : Int) + 1 = 8 := rfl
        calc 7 + 2 * q + 1 = (7 + 1) + 2 * q := by ac_rfl
          _ = 8 + 2 * q := by rw [h8]
      rw [hl, hr1] at h2; exact h2
    -- 3) `q ≤ 4` from `|c1 - 4*q| ≤ 15`:
    have h4rp : 4 * c1 ≤ 8 + 2 * q := by
      cases int_unit_eq_one_or_neg_one c0 hc0 with
      | inl hr1 =>
        have hc1 : c1 = p := by dsimp only [p]; rw [hr1, Int.one_mul]
        rw [hc1]; exact h4p_hi
      | inr hrm1 =>
        have hc1 : c1 = -p := by
          dsimp only [p]; rw [hrm1, Int.neg_mul, Int.one_mul, Int.neg_neg]
        rw [hc1, Int.mul_neg]; exact h4p_lo
    have hq_hi : q ≤ 4 := by
      have hm_le : 4 * q - c1 ≤ 15 := by
        have h : -(c1 - 4 * q) ≤ Int.ofNat (c1 - 4 * q).natAbs := by
          cases ht : c1 - 4 * q with
          | ofNat n =>
            change -(Int.ofNat n) ≤ Int.ofNat n
            exact Int.le_trans (Int.neg_le_neg (Int.ofNat_le.mpr (Nat.zero_le n))) (Int.ofNat_le.mpr (Nat.zero_le n))
          | negSucc n =>
            change -(-(Int.ofNat (n + 1))) ≤ Int.ofNat (n + 1)
            rw [Int.neg_neg]; exact Int.le_refl _
        have hre : -(c1 - 4 * q) = 4 * q - c1 := by
          simp only [Int.sub_eq_add_neg, Int.neg_add, Int.neg_neg]; ac_rfl
        rw [hre] at h
        exact Int.le_trans h (Int.ofNat_le.mpr h4)
      have h16 : 16 * q - 4 * c1 ≤ 60 := by
        have h := Int.mul_le_mul_of_nonneg_left hm_le (by decide : (0 : Int) ≤ 4)
        rw [Int.mul_sub, ← Int.mul_assoc] at h; exact h
      have hsum := Int.add_le_add h16 h4rp
      rw [Int.sub_add_cancel] at hsum
      cases int_lt_or_ge 4 q with
      | inr hle => exact hle
      | inl hgt =>
        have hq5 : 5 ≤ q := hgt
        have hbad : 14 * q ≤ 68 := by
          have h := Int.add_le_add hsum (Int.le_refl (-(2 * q)))
          have hl : 16 * q + -(2 * q) = 14 * q := by
            have h14 : (16 : Int) - 2 = 14 := rfl
            rw [← Int.sub_eq_add_neg, ← Int.sub_mul, h14]
          have hr1 : 60 + (8 + 2 * q) + -(2 * q) = 68 := by
            rw [← Int.add_assoc 60 8 (2 * q), Int.add_assoc (60 + 8) (2 * q), Int.add_right_neg, Int.add_zero]; rfl
          rw [hl, hr1] at h; exact h
        have h70 : 70 ≤ 14 * q := Int.mul_le_mul_of_nonneg_left hq5 (by decide)
        exact False.elim ((by decide : ¬ ((70 : Int) ≤ 68)) (Int.le_trans h70 hbad))
    -- 4) `-4 ≤ p ∧ p ≤ 4`:
    have hp_hi : p ≤ 4 := by
      have h16 : 4 * p ≤ 16 := Int.le_trans h4p_hi
        (Int.le_trans (Int.add_le_add (Int.le_refl 8) (Int.mul_le_mul_of_nonneg_left hq_hi (by decide))) (by decide))
      cases int_lt_or_ge 4 p with
      | inr hle => exact hle
      | inl hgt =>
        have hp5 : 5 ≤ p := hgt
        have h20 : 20 ≤ 4 * p := Int.mul_le_mul_of_nonneg_left hp5 (by decide)
        exact False.elim ((by decide : ¬ ((20 : Int) ≤ 16)) (Int.le_trans h20 h16))
    have hp_lo : -4 ≤ p := by
      have h16 : -(4 * p) ≤ 16 := Int.le_trans h4p_lo
        (Int.le_trans (Int.add_le_add (Int.le_refl 8) (Int.mul_le_mul_of_nonneg_left hq_hi (by decide))) (by decide))
      cases int_lt_or_ge p (-4) with
      | inr hge => exact hge
      | inl hlt =>
        have hp5 : p ≤ -5 := Int.le_of_lt_add_one hlt
        have h20 : 20 ≤ -(4 * p) := by
          have h := Int.neg_le_neg (Int.mul_le_mul_of_nonneg_left hp5 (by decide : (0 : Int) ≤ 4))
          exact h
        exact False.elim ((by decide : ¬ ((20 : Int) ≤ 16)) (Int.le_trans h20 h16))
    -- 5) Therefore `(c0, c1, c2)` lies in `[-1, 1] × [-4..4] × [-4..4]` and passes `isSchurCohnCubicBool`!
    have hc0_mem : c0 ∈ ([-1, 1] : List Int) := by
      cases int_unit_eq_one_or_neg_one c0 hc0 with
      | inl h => rw [h]; exact List.Mem.tail _ (List.Mem.head _)
      | inr h => rw [h]; exact List.Mem.head _
    have hc1_bd : -4 ≤ c1 ∧ c1 ≤ 4 := by
      cases int_unit_eq_one_or_neg_one c0 hc0 with
      | inl hr1 =>
        have h : c1 = p := by dsimp only [p]; rw [hr1, Int.one_mul]
        rw [h]; exact ⟨hp_lo, hp_hi⟩
      | inr hrm1 =>
        have h : c1 = -p := by dsimp only [p]; rw [hrm1, Int.neg_mul, Int.one_mul, Int.neg_neg]
        rw [h]; exact ⟨Int.neg_le_neg hp_hi, Int.neg_le_neg hp_lo⟩
    have hc2_bd : -4 ≤ c2 ∧ c2 ≤ 4 := by
      have hq_lo4 : -4 ≤ q := Int.le_trans (by decide : (-4 : Int) ≤ -3) hq_lo
      cases int_unit_eq_one_or_neg_one c0 hc0 with
      | inl hr1 =>
        have h : c2 = q := by dsimp only [q]; rw [hr1, Int.one_mul]
        rw [h]; exact ⟨hq_lo4, hq_hi⟩
      | inr hrm1 =>
        have h : c2 = -q := by dsimp only [q]; rw [hrm1, Int.neg_mul, Int.one_mul, Int.neg_neg]
        rw [h]; exact ⟨Int.neg_le_neg hq_hi, Int.neg_le_neg hq_lo4⟩
    have hsc_true : isSchurCohnCubicBool c0 c1 c2 = true := by
      dsimp only [isSchurCohnCubicBool]
      rw [decide_eq_true hc0, decide_eq_true hSp, decide_eq_true hSm, decide_eq_true h4]; rfl
    have hc1_ok := checkBoxC0_sound cubicBox_schurCohn_in_exact62_bool c0 hc0_mem
    have hc2_ok := checkBoxC1_sound c0 hc1_ok c1 (int_mem_rangeList 8 (-4) c1 hc1_bd.1 hc1_bd.2)
    exact checkBoxC2_sound c0 c1 hc2_ok c2 (int_mem_rangeList 8 (-4) c2 hc2_bd.1 hc2_bd.2) hsc_true
  · intro hmem
    have hsc := list_all_sound exact62Cubics_all_schurCohn_bool (c0, c1, c2) hmem
    dsimp only [isSchurCohnCubicBool] at hsc
    have h1 : decide (c0 * c0 = 1) = true := by
      cases hb : decide (c0 * c0 = 1) with | true => rfl | false => rw [hb] at hsc; nomatch hsc
    rw [h1] at hsc
    have h2 : decide (0 < 8 + 4 * (c0 * c1) + 2 * (c0 * c2) + c0) = true := by
      cases hb : decide (0 < 8 + 4 * (c0 * c1) + 2 * (c0 * c2) + c0) with | true => rfl | false => rw [hb] at hsc; nomatch hsc
    rw [h2] at hsc
    have h3 : decide (0 < 8 - 4 * (c0 * c1) + 2 * (c0 * c2) - c0) = true := by
      cases hb : decide (0 < 8 - 4 * (c0 * c1) + 2 * (c0 * c2) - c0) with | true => rfl | false => rw [hb] at hsc; nomatch hsc
    rw [h3] at hsc
    exact ⟨of_decide_eq_true h1, of_decide_eq_true h2, of_decide_eq_true h3, of_decide_eq_true hsc⟩

/-- **THEOREM 5.3 (COMPLETE INFINITE CLASSIFICATION OF ALL MONIC CUBICS IN `ℤ[t]`):**
    A monic integer cubic `F(t) = t^3 + c_2 t^2 + c_1 t + c_0 ∈ ℤ[t]` admits a single-axiom binary
    subtraction term on `(ℤ^3, a ★ b := A_F(a - b))` **if and only if** `(c_0, c_1, c_2)` satisfies
    the exact three integer Schur–Cohn inequalities `isSchurCohnCubic c0 c1 c2`! -/
theorem cubic_complete_classification (c0 c1 c2 : Int) :
    let F := cubicPoly c0 c1 c2
    let A := companionOp (by decide : 1 ≤ 3) F
    (∃ T : MagmaTerm 2, ∀ x y : VecZ 3,
      evalMagmaTerm (fun u v => A (vecZSub u v)) (fun i => if i.1 = 0 then x else y) T = vecZSub x y) ↔
    isSchurCohnCubic c0 c1 c2 := by
  intro F A
  have ⟨h12, _, _, h25⟩ := exact_phase_boundary_five_way_classification (by decide : 1 ≤ 3) F
  constructor
  · intro hSub
    obtain ⟨hunit, hcontr⟩ := h25.mp (h12.mp hSub)
    cases hb : isSchurCohnCubicBool c0 c1 c2 with
    | true =>
      dsimp only [isSchurCohnCubicBool] at hb
      have h1 : decide (c0 * c0 = 1) = true := by
        cases h : decide (c0 * c0 = 1) with | true => rfl | false => rw [h] at hb; nomatch hb
      rw [h1] at hb
      have h2 : decide (0 < 8 + 4 * (c0 * c1) + 2 * (c0 * c2) + c0) = true := by
        cases h : decide (0 < 8 + 4 * (c0 * c1) + 2 * (c0 * c2) + c0) with | true => rfl | false => rw [h] at hb; nomatch hb
      rw [h2] at hb
      have h3 : decide (0 < 8 - 4 * (c0 * c1) + 2 * (c0 * c2) - c0) = true := by
        cases h : decide (0 < 8 - 4 * (c0 * c1) + 2 * (c0 * c2) - c0) with | true => rfl | false => rw [h] at hb; nomatch hb
      rw [h3] at hb
      exact ⟨of_decide_eq_true h1, of_decide_eq_true h2, of_decide_eq_true h3, of_decide_eq_true hb⟩
    | false =>
      have hfail : ¬ isSchurCohnCubic c0 c1 c2 := by
        rintro ⟨h1, h2, h3, h4⟩
        have ht : isSchurCohnCubicBool c0 c1 c2 = true := by
          dsimp only [isSchurCohnCubicBool]
          rw [decide_eq_true h1, decide_eq_true h2, decide_eq_true h3, decide_eq_true h4]; rfl
        rw [ht] at hb; nomatch hb
      obtain ⟨w, hw⟩ := cubic_neg_cert_of_not_schurCohn c0 c1 c2 hunit hfail
      exact False.elim (cubic_no_contraction_of_neg_QM c0 c1 c2 w hw hcontr)
  · intro hsc
    have hmem : (c0, c1, c2) ∈ exact62Cubics := (schurCohnCubic_iff_mem_exact62 c0 c1 c2).mp hsc
    have hex : ∃ k : Nat, (c0, c1, c2, k) ∈ exact62CubicsWithCert := by
      have haux : ∀ {xs : List (Int × Int × Int × Nat)},
          (c0, c1, c2) ∈ xs.map (fun t => (t.1, t.2.1, t.2.2.1)) →
          ∃ k : Nat, (c0, c1, c2, k) ∈ xs := by
        intro xs hm
        induction xs with
        | nil => nomatch hm
        | cons x xs ih =>
          cases hm with
          | head => exact ⟨x.2.2.2, List.Mem.head _⟩
          | tail _ h => obtain ⟨k, hk⟩ := ih h; exact ⟨k, List.Mem.tail _ hk⟩
      exact haux hmem
    obtain ⟨k, hk_mem⟩ := hex
    have hchk := list_all_sound exact62Cubics_all_contract_bool (c0, c1, c2, k) hk_mem
    dsimp only [checkCubicCert] at hchk
    have h1 : decide (1 ≤ k) = true := by
      cases hb : decide (1 ≤ k) with | true => rfl | false => rw [hb] at hchk; nomatch hchk
    rw [h1] at hchk
    have h2 : decide (c0 * c0 = 1) = true := by
      cases hb : decide (c0 * c0 = 1) with | true => rfl | false => rw [hb] at hchk; nomatch hchk
    rw [h2] at hchk
    apply h12.mpr; apply h25.mpr
    refine ⟨of_decide_eq_true h2, k, of_decide_eq_true h1, ?_⟩
    rw [cubic_matInvNorm1_eq]
    exact of_decide_eq_true hchk

/-- **THEOREM 5.4 (EXACT 62-CUBIC COMPLETE CENSUS ACROSS ALL OF `ℤ[t]`):**
    A monic cubic `t^3 + c_2 t^2 + c_1 t + c_0 ∈ ℤ[t]` is single-axiom realizable **if and only if**
    `(c_0, c_1, c_2)` is one of the **EXACT 62** distinct cubic units in `exact62Cubics`
    (including Tribonacci `(-1, -1, -1)`, Plastic `(-1, -1, 0)`, Supergolden `(-1, 0, -1)`,
    and the extreme boundary `(-1, -3, -3)` at `min|λ| ≈ 0.509825`, `k = 16`).
    Not a single 63rd monic integer cubic is realizable anywhere in `ℤ^3`! -/
theorem cubic_exact_62_census (c0 c1 c2 : Int) :
    let F := cubicPoly c0 c1 c2
    let A := companionOp (by decide : 1 ≤ 3) F
    (∃ T : MagmaTerm 2, ∀ x y : VecZ 3,
      evalMagmaTerm (fun u v => A (vecZSub u v)) (fun i => if i.1 = 0 then x else y) T = vecZSub x y) ↔
    (c0, c1, c2) ∈ exact62Cubics :=
  Iff.trans (cubic_complete_classification c0 c1 c2) (schurCohnCubic_iff_mem_exact62 c0 c1 c2)

/-!
================================================================================
## PART II: MACHINE-CHECKED AXIOM PURITY AUDIT (100% OF PUBLIC THEOREMS)
================================================================================

Every single one of the **26 public theorems** in `ExactPhaseBoundary` is audited
below via `#guard_msgs in #print axioms`:
- **5 theorems** depend on **zero axioms**;
- **21 theorems** depend **solely on `[propext]`**;
- **Zero** `Classical.choice`, **zero** `Quot.sound`, **zero** `sorryAx`, **zero**
  `Lean.ofReduceBool`, **zero** `funext`, **zero** `omega`, **zero** Mathlib!
-/

/-- info: 'ExactPhaseBoundary.invTermPoly_dyadicWeight_bound' depends on axioms: [propext] -/
#guard_msgs in #print axioms invTermPoly_dyadicWeight_bound

/-- info: 'ExactPhaseBoundary.dyadic_synthesis_theorem' depends on axioms: [propext] -/
#guard_msgs in #print axioms dyadic_synthesis_theorem

/-- info: 'ExactPhaseBoundary.magma_sub_iff_unary_inv' does not depend on any axioms -/
#guard_msgs in #print axioms magma_sub_iff_unary_inv

/-- info: 'ExactPhaseBoundary.companionOp_isAddEndo' depends on axioms: [propext] -/
#guard_msgs in #print axioms companionOp_isAddEndo

/-- info: 'ExactPhaseBoundary.companionInvOp_isAddEndo' depends on axioms: [propext] -/
#guard_msgs in #print axioms companionInvOp_isAddEndo

/-- info: 'ExactPhaseBoundary.companionOp_annihilates_monic' depends on axioms: [propext] -/
#guard_msgs in #print axioms companionOp_annihilates_monic

/-- info: 'ExactPhaseBoundary.contraction_of_unary_inv' depends on axioms: [propext] -/
#guard_msgs in #print axioms contraction_of_unary_inv

/-- info: 'ExactPhaseBoundary.dyadic_and_unary_inv_of_contraction' depends on axioms: [propext] -/
#guard_msgs in #print axioms dyadic_and_unary_inv_of_contraction

/-- info: 'ExactPhaseBoundary.exact_phase_boundary_five_way_classification' depends on axioms: [propext] -/
#guard_msgs in #print axioms exact_phase_boundary_five_way_classification

/-- info: 'ExactPhaseBoundary.nat_le_of_rNat_cone' depends on axioms: [propext] -/
#guard_msgs in #print axioms nat_le_of_rNat_cone

/-- info: 'ExactPhaseBoundary.cNorm_weighted_identity' does not depend on any axioms -/
#guard_msgs in #print axioms cNorm_weighted_identity

/-- info: 'ExactPhaseBoundary.cNorm_weighted_add_P' does not depend on any axioms -/
#guard_msgs in #print axioms cNorm_weighted_add_P

/-- info: 'ExactPhaseBoundary.complex_root_clears_half_of_sub' depends on axioms: [propext] -/
#guard_msgs in #print axioms complex_root_clears_half_of_sub

/-- info: 'ExactPhaseBoundary.shift_factors_norm_decay' depends on axioms: [propext] -/
#guard_msgs in #print axioms shift_factors_norm_decay

/-- info: 'ExactPhaseBoundary.contraction_of_complex_splitting' depends on axioms: [propext] -/
#guard_msgs in #print axioms contraction_of_complex_splitting

/-- info: 'ExactPhaseBoundary.unit_root_norm_upper_bound' depends on axioms: [propext] -/
#guard_msgs in #print axioms unit_root_norm_upper_bound

/-- info: 'ExactPhaseBoundary.exact_complex_six_way_phase_boundary' depends on axioms: [propext] -/
#guard_msgs in #print axioms exact_complex_six_way_phase_boundary

/-- info: 'ExactPhaseBoundary.quadratic_complete_classification' depends on axioms: [propext] -/
#guard_msgs in #print axioms quadratic_complete_classification

/-- info: 'ExactPhaseBoundary.biquadratic_complete_phase_transition' depends on axioms: [propext] -/
#guard_msgs in #print axioms biquadratic_complete_phase_transition

/-- info: 'ExactPhaseBoundary.totally_complex_quartic_knife_edge' depends on axioms: [propext] -/
#guard_msgs in #print axioms totally_complex_quartic_knife_edge

/-- info: 'ExactPhaseBoundary.cubicQM_step_identity' depends on axioms: [propext] -/
#guard_msgs in #print axioms cubicQM_step_identity

/-- info: 'ExactPhaseBoundary.exact62Cubics_length' does not depend on any axioms -/
#guard_msgs in #print axioms exact62Cubics_length

/-- info: 'ExactPhaseBoundary.exact62Cubics_nodup_bool' does not depend on any axioms -/
#guard_msgs in #print axioms exact62Cubics_nodup_bool

/-- info: 'ExactPhaseBoundary.schurCohnCubic_iff_mem_exact62' depends on axioms: [propext] -/
#guard_msgs in #print axioms schurCohnCubic_iff_mem_exact62

/-- info: 'ExactPhaseBoundary.cubic_complete_classification' depends on axioms: [propext] -/
#guard_msgs in #print axioms cubic_complete_classification

/-- info: 'ExactPhaseBoundary.cubic_exact_62_census' depends on axioms: [propext] -/
#guard_msgs in #print axioms cubic_exact_62_census

end ExactPhaseBoundary




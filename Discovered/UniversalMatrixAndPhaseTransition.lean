import Discovered.BeyondTorsionAndCommutativity

/-!
# Universal Non-Commutative Matrix Algebras & The Complex Radius-1/2 Phase Transition

**Standalone, zero-Mathlib, zero-`sorry`, zero-`native_decide`, zero-`Classical.choice`,
zero-`Quot.sound` Lean 4 formalization** extending
[Discovered/BeyondTorsionAndCommutativity.lean] in two major directions:

## Part I — Track A: Universal Non-Commutative Matrix Algebra Realization (All `n ≥ 2`)
1. **General Idempotent Origin-Shift Linearity (`origin_idemp_automatic_linearity`):**
   Any affine magma `u * v = A u + B v + c` possessing an idempotent `e * e = e` becomes
   purely linear (`u * v = A_e u +' B_e v`, zero constant term) in `G.shiftOrigin e`.
2. **Constructive Finite-Field Linear Algebra (`FinField`, `finFieldPrime`, `finField_vec_iso_and_card`):**
   Greedy basis construction proving every finite `K`-vector space on `Fin m` is `K`-linearly
   isomorphic to `Fin (q^d)` (hence `m = q^d`) with zero `Classical.choice` and zero `Quot.sound`.
3. **The `M₂(𝔽₂)` Quasigroup Obstruction (`m2_F2_quasigroup_no_constant_term`):**
   Every non-commuting pair `(A, B) ∈ GL₂(𝔽₂)` fixes a nonzero vector under `A + B`, so NO
   pure magma term of any arity is constant on any non-medial affine quasigroup over `𝔽₂²`.
4. **Universal `M₂(ℤ)` Single-Axiom Realization — All Characteristics (`M2ZSingleAxiom`):**
   Escaping the quasigroup restriction via `A = E₂₁` (`A² = 0`), `B = E₁₂ - E₂₁` (`B² = -I`,
   `AB + BA = I`, `(A + B)² = 0`), `op a b = (e * a) * (a * b) = a - b` realizes ALL of `M₂(ℤ)`
   in char 0, `M₂(𝔽₂)` (order 4), and `M₂(𝔽_p)` for EVERY prime `p` (including `p = 2`!), with
   exact finite spectrum `{p^(2d) : d ≥ 0}` AND unconditional finite categoricity.
5. **Universal `M_n(ℤ)` Single-Axiom Realization for ALL `n ≥ 3` (and Unified ALL `n ≥ 2`):**
   Using the cyclic shift `A = P` (`A^n = I`) and `B = -P + E₁₂` (`(A + B)² = 0`), a single
   closed-form pure-magma subtraction term realizes `M_n(ℤ)` for every `n ≥ 3` (and combined with
   `M2ZSingleAxiom`, **every `n ≥ 2`**) with all `n⁴` matrix-unit equations `E_ij E_kl = δ_jk E_il`,
   characteristic-0 witnesses, exact finite spectrum `{p^(nd) : d ≥ 0}`, and unconditional finite
   categoricity for EVERY `n ≥ 2` and EVERY prime `p`!
6. **Artin–Wedderburn Prime-Power Extension (`M2UnitSingleAxiom`, `MnUnitSingleAxiom`, `AllMnFqSingleAxiom`):**
   Extends to `M_n(𝔽_q)` for arbitrary finite fields `𝔽_q` (`q = p^k`, instantiated on `M₂(𝔽₄)`,
   `M₃(𝔽₄)`, `M₂(𝔽₉)`) and characteristic-0 unit-ring matrix algebras (`M₃(ℤ[√2])`), with exact
   spectrum `{q^(nd)}` and unconditional finite categoricity!

## Part II — Track B: The Complex Radius-1/2 Phase Transition & Separation Theorem
1. **Complex Archimedean Radius-1/2 Obstruction (`OrderedSqRing`, Zero Axioms):**
   Purely algebraic Gaussian extension `R[i]` over an `OrderedSqRing` (zero reals, zero `sqrt`),
   proving via the parallelogram identity and Brahmagupta–Fibonacci multiplicativity that
   `4 N(τ) ≤ 1` (`|τ|_ℂ ≤ 1/2`) traps every magma term in the unit disk and blocks subtraction,
   negation, and `τ⁻¹` — instantiated on the **totally complex quartic** `t⁴ + 6 t² + 1` (proved to
   have zero real roots in any `OrderedSqRing` with `-1 ∉ P`, and impossible in `ℤ[√2][i]`!).
2. **The Exact Separation Theorem (`AffineUnitSingleAxiom`, `difference_vs_affine_separation`):**
   Stepping off the difference-scaled line to `a * b = A a - b`, the universal polynomial identity
   `(2 - t) K(t) + P(t) = 1` automatically enforces `e * e = e` and zero shift, rescuing BOTH
   **Silver `ℤ[√2]`** (`t² - 2t - 1`) and **`ℤ[φ²]`** (`t² - 3t + 1`) in characteristic 0 with
   `extraRels = []`!
-/

namespace UniversalMatrixAndPhaseTransition

open BeyondTorsionAndCommutativity

/-!
================================================================================
## PART I — TRACK A: UNIVERSAL NON-COMMUTATIVE MATRIX ALGEBRAS (ALL `n ≥ 2`)
================================================================================
-/

/-! ### Section 1.1: General Idempotent Origin-Shift Linearity & Basic Constructive Helpers -/

/-- **THEOREM 1.1 (General Idempotent Origin-Shift Linearity Lemma — Zero Axioms):**
    In ANY affine magma `star u v = A u + B v + c` over an Abelian group `G`, if `e : α`
    is idempotent (`star e e = e`), then in the shifted group `G' := G.shiftOrigin e`:
    1. `A_e u := star u e` and `B_e v := star e v` are additive endomorphisms of `G'`,
    2. `star u v = G'.add (A_e u) (B_e v)` (exact zero constant term!),
    3. `A_e (u + e) = A u + e` and `B_e (v + e) = B v + e` (conjugate to `A, B`!). -/
theorem origin_idemp_automatic_linearity {α : Type} (G : AbGroup α) {A B : α → α}
    (hA : IsAddEndo G A) (hB : IsAddEndo G B) (c : α)
    {star : α → α → α} (hStar : ∀ u v : α, star u v = G.add (G.add (A u) (B v)) c)
    (e : α) (hIdemp : star e e = e) :
    let G' := G.shiftOrigin e
    let A_e : α → α := fun u => star u e
    let B_e : α → α := fun v => star e v
    IsAddEndo G' A_e ∧
    IsAddEndo G' B_e ∧
    (∀ u v : α, star u v = G'.add (A_e u) (B_e v)) ∧
    (∀ u : α, A_e (G.add u e) = G.add (A u) e) ∧
    (∀ v : α, B_e (G.add v e) = G.add (B v) e) := by
  have he_eq : G.add (G.add (A e) (B e)) c = e := by rw [← hStar e e, hIdemp]
  have hA_conj : ∀ u : α, star (G.add u e) e = G.add (A u) e := fun u => by
    rw [hStar (G.add u e) e, hA, G.add_assoc (A u) (A e), G.add_assoc (A u), he_eq]
  have hB_conj : ∀ v : α, star e (G.add v e) = G.add (B v) e := fun v => by
    rw [hStar e (G.add v e), hB, ← G.add_assoc (A e) (B v), G.add_comm (A e) (B v),
        G.add_assoc (B v) (A e), G.add_assoc (B v), he_eq]
  have hA_shift : ∀ u : α, star u e = G.add (A (G.sub u e)) e := fun u => by
    have h := hA_conj (G.sub u e)
    rw [G.sub_add_cancel] at h; exact h
  have hB_shift : ∀ v : α, star e v = G.add (B (G.sub v e)) e := fun v => by
    have h := hB_conj (G.sub v e)
    rw [G.sub_add_cancel] at h; exact h
  have hsub_shift : ∀ u v : α, G.sub (G.sub (G.add u v) e) e = G.add (G.sub u e) (G.sub v e) := fun u v => by
    rw [G.sub_eq, G.sub_eq, G.sub_eq, G.sub_eq,
        G.add_assoc (G.add u v) (G.neg e) (G.neg e),
        G.add_assoc u v (G.add (G.neg e) (G.neg e)),
        ← G.add_assoc v (G.neg e) (G.neg e), G.add_comm (G.add v (G.neg e)) (G.neg e),
        ← G.add_assoc u (G.neg e) (G.add v (G.neg e))]
  have hcancel_e : ∀ x : α, G.add x e = G.sub (G.add x (G.add e e)) e := fun x => by
    rw [← G.add_assoc x e e, G.add_sub_cancel]
  have hAe_endo : IsAddEndo (G.shiftOrigin e) (fun u => star u e) := fun u v => by
    change star (G.sub (G.add u v) e) e = G.sub (G.add (star u e) (star v e)) e
    rw [hA_shift u, hA_shift v, hA_shift (G.sub (G.add u v) e), hsub_shift u v, hA]
    rw [G.add_assoc (A (G.sub u e)) e, ← G.add_assoc e (A (G.sub v e)),
        G.add_comm e (A (G.sub v e)), G.add_assoc (A (G.sub v e)) e,
        ← G.add_assoc (A (G.sub u e)) (A (G.sub v e))]
    exact hcancel_e _
  have hBe_endo : IsAddEndo (G.shiftOrigin e) (fun v => star e v) := fun u v => by
    change star e (G.sub (G.add u v) e) = G.sub (G.add (star e u) (star e v)) e
    rw [hB_shift u, hB_shift v, hB_shift (G.sub (G.add u v) e), hsub_shift u v, hB]
    rw [G.add_assoc (B (G.sub u e)) e, ← G.add_assoc e (B (G.sub v e)),
        G.add_comm e (B (G.sub v e)), G.add_assoc (B (G.sub v e)) e,
        ← G.add_assoc (B (G.sub u e)) (B (G.sub v e))]
    exact hcancel_e _
  have hLin : ∀ u v : α, star u v = (G.shiftOrigin e).add (star u e) (star e v) := fun u v => by
    change star u v = G.sub (G.add (star u e) (star e v)) e
    rw [hStar u e, hStar e v, hStar u v]
    have hswap : ∀ p q r s : α, G.add (G.add p q) (G.add r s) = G.add (G.add p r) (G.add q s) := fun p q r s => by
      rw [G.add_assoc p q, ← G.add_assoc q r s, G.add_comm q r, G.add_assoc r q s, ← G.add_assoc p r]
    have h1 : G.add (G.add (G.add (A u) (B e)) c) (G.add (G.add (A e) (B v)) c) =
              G.add (G.add (G.add (A u) (B v)) c) (G.add (G.add (A e) (B e)) c) := by
      rw [hswap (G.add (A u) (B e)) c (G.add (A e) (B v)) c,
          hswap (A u) (B e) (A e) (B v),
          G.add_comm (B e) (B v), ← hswap (A u) (B v) (A e) (B e),
          ← hswap (G.add (A u) (B v)) c (G.add (A e) (B e)) c]
    rw [h1, he_eq, G.add_sub_cancel]
  exact ⟨hAe_endo, hBe_endo, hLin, hA_conj, hB_conj⟩

/-- Standalone helper: extract `IsAddEndo` from subtraction additivity defect. -/
private theorem isAddEndo_of_sub_def {α : Type} (G : AbGroup α) (F : α → α)
    (hF : ∀ a b : α, G.sub (F (G.sub a b)) (F a) = G.sub (F (G.sub b b)) (F b)) :
    IsAddEndo G (fun u => G.sub (F u) (F G.zero)) := by
  let T : α → α := fun u => G.sub (F u) (F G.zero)
  have hT_sub : ∀ a b : α, T (G.sub a b) = G.sub (T a) (T b) := fun a b => by
    have h1 := hF a b
    rw [G.sub_self b] at h1
    have h2 : G.sub (F (G.sub a b)) (F G.zero) = G.sub (F a) (F b) :=
      (G.sub_eq_sub_iff _ _ _ _).mp h1
    have h3 : G.sub (T a) (T b) = G.sub (F a) (F b) := by
      change G.sub (G.sub (F a) (F G.zero)) (G.sub (F b) (F G.zero)) = G.sub (F a) (F b)
      rw [G.sub_sub_sub, G.sub_eq, G.neg_add_distrib,
          G.add_assoc (F a) (F G.zero), G.add_comm (F G.zero) (G.add (G.neg (F G.zero)) (G.neg (F b))),
          G.add_assoc (G.neg (F G.zero)) (G.neg (F b)) (F G.zero), G.add_comm (G.neg (F b)) (F G.zero),
          ← G.add_assoc (G.neg (F G.zero)) (F G.zero) (G.neg (F b)), G.neg_add, G.zero_add, ← G.sub_eq]
    exact h2.trans h3.symm
  have hT0 : T G.zero = G.zero := G.sub_self (F G.zero)
  have hTneg : ∀ b : α, T (G.neg b) = G.neg (T b) := fun b => by
    rw [← G.zero_sub b, hT_sub, hT0, G.zero_sub]
  intro a b
  change T (G.add a b) = G.add (T a) (T b)
  rw [← G.sub_neg a b, hT_sub, hTneg, G.sub_neg]

/-- Universe-polymorphic `List.mem_map` without `Classical.choice`/`Quot.sound`. -/
private theorem lmem_map_of_mem {α : Type u} {β : Type v} (f : α → β) {x : α} :
    ∀ {xs : List α}, x ∈ xs → f x ∈ xs.map f
  | _ :: _, .head _   => .head _
  | _ :: _, .tail _ h => .tail _ (lmem_map_of_mem f h)

private theorem lmem_of_mem_map {α : Type u} {β : Type v} (f : α → β) {y : β} :
    ∀ {xs : List α}, y ∈ xs.map f → ∃ x : α, x ∈ xs ∧ f x = y
  | x :: _, .head _   => ⟨x, .head _, rfl⟩
  | _ :: _, .tail _ h => let ⟨a, ha, hab⟩ := lmem_of_mem_map f h; ⟨a, .tail _ ha, hab⟩

private theorem lmem_append_left {α : Type u} {x : α} :
    ∀ {xs ys : List α}, x ∈ xs → x ∈ xs ++ ys
  | _ :: _, _, .head _   => .head _
  | _ :: _, _, .tail _ h => .tail _ (lmem_append_left h)

private theorem lmem_append_right {α : Type u} {x : α} :
    ∀ (xs : List α) {ys : List α}, x ∈ ys → x ∈ xs ++ ys
  | [],      _, h => h
  | _ :: xs, _, h => .tail _ (lmem_append_right xs h)

private theorem lmem_append_iff {α : Type u} {x : α} :
    ∀ {xs ys : List α}, x ∈ xs ++ ys → x ∈ xs ∨ x ∈ ys
  | [],      _, h         => Or.inr h
  | _ :: _,  _, .head _   => Or.inl (.head _)
  | _ :: _,  _, .tail _ h => match lmem_append_iff h with
    | Or.inl hx => Or.inl (.tail _ hx)
    | Or.inr hy => Or.inr hy

private theorem nat_pow_pos {a : Nat} (ha : 0 < a) : ∀ d : Nat, 0 < a ^ d
  | 0     => Nat.zero_lt_one
  | d + 1 => Nat.mul_pos (nat_pow_pos ha d) ha

private theorem nat_div_lt_of_lt_mul {a b c : Nat} (_hb : 0 < b) (h : a < b * c) : a / b < c := by
  cases Nat.lt_or_ge (a / b) c with
  | inl hlt => exact hlt
  | inr hge =>
    have h1 : b * c ≤ b * (a / b) := Nat.mul_le_mul_left b hge
    have h2 : b * (a / b) ≤ a :=
      Nat.le_trans (Nat.le_add_right (b * (a / b)) (a % b)) (Nat.le_of_eq (Nat.div_add_mod a b))
    exact False.elim (Nat.not_lt.mpr (Nat.le_trans h1 h2) h)

private theorem iter_fix {α : Type} {f : α → α} {x : α} (hx : f x = x) :
    ∀ n : Nat, iter f n x = x
  | 0     => rfl
  | n + 1 => by change f (iter f n x) = x; rw [iter_fix hx n, hx]

private theorem iter_zero_of_endo {α : Type} (G : AbGroup α) {f : α → α} (hf : IsAddEndo G f) :
    ∀ n : Nat, iter f n G.zero = G.zero
  | 0     => rfl
  | n + 1 => by change f (iter f n G.zero) = G.zero; rw [iter_zero_of_endo G hf n, hf.map_zero]

private theorem iter_add_step {α : Type} (f : α → α) :
    ∀ (a b : Nat) (x : α), iter f (a + b) x = iter f a (iter f b x)
  | 0,     b, x => by rw [Nat.zero_add]; rfl
  | a + 1, b, x => by
    rw [Nat.succ_add]
    change f (iter f (a + b) x) = f (iter f a (iter f b x))
    rw [iter_add_step f a b x]

private theorem iter_endo {α : Type} (G : AbGroup α) {f : α → α} (hf : IsAddEndo G f) :
    ∀ n : Nat, IsAddEndo G (iter f n)
  | 0     => fun _ _ => rfl
  | n + 1 => fun a b => by
    change f (iter f n (G.add a b)) = G.add (f (iter f n a)) (f (iter f n b))
    rw [iter_endo G hf n a b, hf]

private theorem iter_comm {α : Type} {f g : α → α} (hfg : ∀ x, f (g x) = g (f x)) :
    ∀ (n : Nat) (x : α), iter f n (g x) = g (iter f n x)
  | 0,     _ => rfl
  | n + 1, x => by
    change f (iter f n (g x)) = g (f (iter f n x))
    rw [iter_comm hfg n x, hfg]

private theorem ite_bool_true {α : Sort u} (a b : α) : (if true = true then a else b) = a := rfl
private theorem ite_bool_false {α : Sort u} (a b : α) : (if false = true then a else b) = b := rfl

private theorem nat_beq_eq_true : ∀ {a b : Nat}, (a == b) = true → a = b
  | 0,     0,     _ => rfl
  | 0,     _ + 1, h => Bool.noConfusion h
  | _ + 1, 0,     h => Bool.noConfusion h
  | _ + 1, _ + 1, h => congrArg Nat.succ (nat_beq_eq_true h)

private theorem nat_beq_refl : ∀ (a : Nat), (a == a) = true
  | 0     => rfl
  | a + 1 => nat_beq_refl a

private theorem nat_beq_of_eq {a b : Nat} (h : a = b) : (a == b) = true := by
  subst h; exact nat_beq_refl a

private theorem fin_beq_eq_true {m : Nat} {a b : Fin m} (h : (a.1 == b.1) = true) : a = b :=
  Fin.ext (nat_beq_eq_true h)

private theorem fin_beq_refl {m : Nat} (a : Fin m) : (a.1 == a.1) = true :=
  nat_beq_refl a.1

private theorem fin_beq_of_eq {m : Nat} {a b : Fin m} (h : a = b) : (a.1 == b.1) = true := by
  subst h; exact fin_beq_refl a

private theorem iter_mod {α : Type} {f : α → α} {n : Nat}
    (hfn : ∀ x : α, iter f n x = x) :
    ∀ (k : Nat) (x : α), iter f k x = iter f (k % n) x := by
  intro k x
  have hmul : ∀ (q : Nat) (u : α), iter f (n * q) u = u := by
    intro q
    induction q with
    | zero => intro u; rw [Nat.mul_zero]; rfl
    | succ q ih =>
      intro u
      rw [Nat.mul_succ, Nat.add_comm, iter_add_step, hfn, ih]
  calc iter f k x = iter f (n * (k / n) + k % n) x := by rw [Nat.div_add_mod k n]
    _ = iter f (n * (k / n)) (iter f (k % n) x) := iter_add_step f _ _ x
    _ = iter f (k % n) x := hmul _ _

/-- Helper: magma isomorphism between two binary operations. -/
def MagmaIso {α β : Type} (s₁ : α → α → α) (s₂ : β → β → β) : Prop :=
  ∃ (f : α → β) (g : β → α),
    (∀ x, g (f x) = x) ∧ (∀ y, f (g y) = y) ∧
    (∀ x y, f (s₁ x y) = s₂ (f x) (f y))

theorem magmaIso_refl {α : Type} (s : α → α → α) : MagmaIso s s :=
  ⟨id, id, fun _ => rfl, fun _ => rfl, fun _ _ => rfl⟩

theorem magmaIso_symm {α β : Type} {s₁ : α → α → α} {s₂ : β → β → β}
    (h : MagmaIso s₁ s₂) : MagmaIso s₂ s₁ := by
  obtain ⟨f, g, hgf, hfg, hhom⟩ := h
  refine ⟨g, f, hfg, hgf, fun x y => ?_⟩
  have h1 := hhom (g x) (g y)
  rw [hfg x, hfg y] at h1
  have h2 := congrArg g h1
  rw [hgf] at h2
  exact h2.symm

theorem magmaIso_trans {α β γ : Type} {s₁ : α → α → α} {s₂ : β → β → β} {s₃ : γ → γ → γ}
    (h₁ : MagmaIso s₁ s₂) (h₂ : MagmaIso s₂ s₃) : MagmaIso s₁ s₃ := by
  obtain ⟨f₁, g₁, hgf₁, hfg₁, hhom₁⟩ := h₁
  obtain ⟨f₂, g₂, hgf₂, hfg₂, hhom₂⟩ := h₂
  refine ⟨fun x => f₂ (f₁ x), fun z => g₁ (g₂ z),
    fun x => by dsimp only; rw [hgf₂, hgf₁],
    fun z => by dsimp only; rw [hfg₁, hfg₂],
    fun x y => by dsimp only; rw [hhom₁, hhom₂]⟩

/-- Finite pigeonhole lemmas (standalone, zero axioms). -/
private def finInsert (k : Nat) (x : Fin (k + 1)) (i : Fin k) : Fin (k + 1) :=
  if i.1 < x.1 then ⟨i.1, Nat.lt_trans i.2 (Nat.lt_succ_self k)⟩
  else ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩

private theorem finInsert_ne (k : Nat) (x : Fin (k + 1)) (i : Fin k) :
    finInsert k x i ≠ x := by
  unfold finInsert
  split
  · next hlt => intro heq; exact Nat.ne_of_lt hlt (congrArg Fin.val heq)
  · next hge =>
    intro heq
    have hv : i.1 + 1 = x.1 := congrArg Fin.val heq
    have hle : x.1 ≤ i.1 := Nat.le_of_not_lt hge
    exact Nat.not_lt.mpr hle (by rw [← hv]; exact Nat.lt_succ_self i.1)

private def finRemove (k : Nat) (x y : Fin (k + 1)) (h : y ≠ x) : Fin k :=
  if hlt : y.1 < x.1 then
    ⟨y.1, Nat.lt_of_lt_of_le hlt (Nat.le_of_lt_succ x.2)⟩
  else
    ⟨y.1 - 1, by
      have hgt : x.1 < y.1 := by
        cases Nat.lt_or_eq_of_le (Nat.le_of_not_lt hlt) with
        | inl hlt' => exact hlt'
        | inr heq  => exact False.elim (h (Fin.ext heq.symm))
      have hpos : 0 < y.1 := Nat.lt_of_le_of_lt (Nat.zero_le x.1) hgt
      have hsub : y.1 - 1 + 1 = y.1 := Nat.sub_add_cancel hpos
      have hlt' : y.1 - 1 + 1 < k + 1 := by rw [hsub]; exact y.2
      exact Nat.lt_of_succ_lt_succ hlt'⟩

private theorem finRemove_inj (k : Nat) (x y₁ y₂ : Fin (k + 1))
    (h₁ : y₁ ≠ x) (h₂ : y₂ ≠ x) (heq : finRemove k x y₁ h₁ = finRemove k x y₂ h₂) :
    y₁ = y₂ := by
  unfold finRemove at heq
  split at heq
  · next hlt1 =>
    split at heq
    · exact Fin.ext (Fin.mk.inj heq)
    · next hge2 =>
      have hv : y₁.1 = y₂.1 - 1 := congrArg Fin.val heq
      have hgt2 : x.1 < y₂.1 := by
        cases Nat.lt_or_eq_of_le (Nat.le_of_not_lt hge2) with
        | inl hlt' => exact hlt'
        | inr heq' => exact False.elim (h₂ (Fin.ext heq'.symm))
      have hle : x.1 ≤ y₂.1 - 1 := Nat.le_sub_of_add_le hgt2
      rw [← hv] at hle
      exact False.elim (Nat.not_lt.mpr hle hlt1)
  · next hge1 =>
    split at heq
    · next hlt2 =>
      have hv : y₁.1 - 1 = y₂.1 := congrArg Fin.val heq
      have hgt1 : x.1 < y₁.1 := by
        cases Nat.lt_or_eq_of_le (Nat.le_of_not_lt hge1) with
        | inl hlt' => exact hlt'
        | inr heq' => exact False.elim (h₁ (Fin.ext heq'.symm))
      have hle : x.1 ≤ y₁.1 - 1 := Nat.le_sub_of_add_le hgt1
      rw [hv] at hle
      exact False.elim (Nat.not_lt.mpr hle hlt2)
    · next hge2 =>
      have hv : y₁.1 - 1 = y₂.1 - 1 := congrArg Fin.val heq
      have hgt1 : x.1 < y₁.1 := by
        cases Nat.lt_or_eq_of_le (Nat.le_of_not_lt hge1) with
        | inl hlt' => exact hlt'
        | inr heq' => exact False.elim (h₁ (Fin.ext heq'.symm))
      have hgt2 : x.1 < y₂.1 := by
        cases Nat.lt_or_eq_of_le (Nat.le_of_not_lt hge2) with
        | inl hlt' => exact hlt'
        | inr heq' => exact False.elim (h₂ (Fin.ext heq'.symm))
      have h1 : y₁.1 - 1 + 1 = y₁.1 := Nat.sub_add_cancel (Nat.lt_of_le_of_lt (Nat.zero_le x.1) hgt1)
      have h2 : y₂.1 - 1 + 1 = y₂.1 := Nat.sub_add_cancel (Nat.lt_of_le_of_lt (Nat.zero_le x.1) hgt2)
      exact Fin.ext (by rw [← h1, ← h2, hv])

private theorem fin_inj_le : ∀ {m n : Nat} (f : Fin m → Fin n),
    (∀ a b, f a = f b → a = b) → m ≤ n
  | 0, _, _, _ => Nat.zero_le _
  | m + 1, 0, f, _ => Fin.elim0 (f ⟨0, Nat.zero_lt_succ m⟩)
  | m + 1, n + 1, f, hinj => by
    let last : Fin (m + 1) := ⟨m, Nat.lt_succ_self m⟩
    let f' : Fin m → Fin n := fun i =>
      let i' : Fin (m + 1) := ⟨i.1, Nat.lt_trans i.2 (Nat.lt_succ_self m)⟩
      finRemove n (f last) (f i') (fun heq => Nat.ne_of_lt i.2 (congrArg Fin.val (hinj i' last heq)))
    have hinj' : ∀ a b : Fin m, f' a = f' b → a = b := fun a b hab => by
      have h1 := finRemove_inj n (f last) _ _ _ _ hab
      have h2 := hinj _ _ h1
      exact Fin.ext (Fin.mk.inj h2)
    exact Nat.succ_le_succ (fin_inj_le f' hinj')

/-- Constructive search for a preimage on `Fin m` (decidable). -/
private def findPreimageAux {m n : Nat} (f : Fin m → Fin n) (y : Fin n) :
    (k : Nat) → k ≤ m → Option (Fin m)
  | 0,     _  => none
  | k + 1, hk =>
    let i : Fin m := ⟨k, hk⟩
    if (f i).1 == y.1 then some i else findPreimageAux f y k (Nat.le_of_lt hk)

private theorem findPreimageAux_some {m n : Nat} (f : Fin m → Fin n) (y : Fin n) :
    ∀ (k : Nat) (hk : k ≤ m) (x : Fin m), findPreimageAux f y k hk = some x → f x = y
  | 0,     _,  _, h => by cases h
  | k + 1, hk, x, h => by
    unfold findPreimageAux at h
    dsimp only at h
    split at h
    · next hbeq =>
      cases h
      exact fin_beq_eq_true hbeq
    · exact findPreimageAux_some f y k (Nat.le_of_lt hk) x h

private theorem findPreimageAux_none {m n : Nat} (f : Fin m → Fin n) (y : Fin n) :
    ∀ (k : Nat) (hk : k ≤ m), findPreimageAux f y k hk = none →
      ∀ (i : Fin m), i.1 < k → f i ≠ y
  | 0,     _,  _,     i, hi => False.elim (Nat.not_lt_zero i.1 hi)
  | k + 1, hk, hnone, i, hi => by
    unfold findPreimageAux at hnone
    dsimp only at hnone
    split at hnone
    · cases hnone
    · next hneq =>
      cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with
      | inl hlt => exact findPreimageAux_none f y k (Nat.le_of_lt hk) hnone i hlt
      | inr heq =>
        intro hfy
        have hi_eq : i = ⟨k, hk⟩ := Fin.ext heq
        rw [hi_eq] at hfy
        exact hneq (fin_beq_of_eq hfy)

/-- Constructive pigeonhole: an injective endomap `Fin m → Fin m` is surjective (and gives an
    explicit inverse function `g` with `f (g y) = y` and `g (f x) = x`!). Zero axioms! -/
private theorem fin_surj_of_inj {m : Nat} (f : Fin m → Fin m)
    (hinj : ∀ a b, f a = f b → a = b) :
    ∀ y : Fin m, ∃ x : Fin m, f x = y := by
  intro y
  cases h : findPreimageAux f y m (Nat.le_refl m) with
  | some x => exact ⟨x, findPreimageAux_some f y m (Nat.le_refl m) x h⟩
  | none =>
    have hno : ∀ i : Fin m, f i ≠ y := fun i =>
      findPreimageAux_none f y m (Nat.le_refl m) h i i.2
    cases m with
    | zero => exact Fin.elim0 y
    | succ k =>
      let g : Fin (k + 1) → Fin k := fun i => finRemove k y (f i) (hno i)
      have hginj : ∀ a b, g a = g b → a = b := fun a b hab =>
        hinj a b (finRemove_inj k y (f a) (f b) (hno a) (hno b) hab)
      have hle : k + 1 ≤ k := fin_inj_le g hginj
      exact False.elim (Nat.not_lt.mpr hle (Nat.lt_succ_self k))

private def finInvOfInj {m : Nat} (f : Fin m → Fin m)
    (hinj : ∀ a b, f a = f b → a = b) (y : Fin m) : Fin m :=
  match h : findPreimageAux f y m (Nat.le_refl m) with
  | some x => x
  | none =>
    False.elim (by
      obtain ⟨x, hx⟩ := fin_surj_of_inj f hinj y
      exact findPreimageAux_none f y m (Nat.le_refl m) h x x.2 hx)

private theorem finInvOfInj_right {m : Nat} (f : Fin m → Fin m)
    (hinj : ∀ a b, f a = f b → a = b) (y : Fin m) :
    f (finInvOfInj f hinj y) = y := by
  unfold finInvOfInj
  split
  · next x hx => exact findPreimageAux_some f y m (Nat.le_refl m) x hx
  · next h =>
    exact False.elim (by
      obtain ⟨x, hx⟩ := fin_surj_of_inj f hinj y
      exact findPreimageAux_none f y m (Nat.le_refl m) h x x.2 hx)

private theorem finInvOfInj_left {m : Nat} (f : Fin m → Fin m)
    (hinj : ∀ a b, f a = f b → a = b) (x : Fin m) :
    finInvOfInj f hinj (f x) = x :=
  hinj _ _ (finInvOfInj_right f hinj (f x))

/-- Bijection between `Fin m` and `Fin n` implies `m = n` (zero axioms!). -/
private theorem fin_bij_eq {m n : Nat} (f : Fin m → Fin n) (g : Fin n → Fin m)
    (hgf : ∀ x, g (f x) = x) (hfg : ∀ y, f (g y) = y) : m = n := by
  have h1 : m ≤ n := fin_inj_le f (fun a b hab => by rw [← hgf a, ← hgf b, hab])
  have h2 : n ≤ m := fin_inj_le g (fun a b hab => by rw [← hfg a, ← hfg b, hab])
  exact Nat.le_antisymm h1 h2

/-- Finite product pairing `Fin a × Fin b ≃ Fin (a * b)`. -/
private def pairEnc {a b : Nat} (x : Fin a) (y : Fin b) : Fin (a * b) :=
  ⟨x.1 * b + y.1, by
    have h1 : x.1 + 1 ≤ a := x.2
    have h2 : x.1 * b + b = (x.1 + 1) * b := by rw [Nat.succ_mul]
    have h3 : (x.1 + 1) * b ≤ a * b := Nat.mul_le_mul_right b h1
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left y.2 (x.1 * b)) (by rw [h2]; exact h3)⟩

private def pairFst {a b : Nat} (hb : 0 < b) (z : Fin (a * b)) : Fin a :=
  ⟨z.1 / b, nat_div_lt_of_lt_mul hb (Nat.lt_of_lt_of_eq z.2 (Nat.mul_comm a b))⟩

private def pairSnd {a b : Nat} (hb : 0 < b) (z : Fin (a * b)) : Fin b :=
  ⟨z.1 % b, Nat.mod_lt z.1 hb⟩

private theorem pairFst_enc {a b : Nat} (hb : 0 < b) (x : Fin a) (y : Fin b) :
    pairFst hb (pairEnc x y) = x := Fin.ext (by
  change (x.1 * b + y.1) / b = x.1
  rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hb,
      Nat.div_eq_of_lt y.2, Nat.zero_add])

private theorem pairSnd_enc {a b : Nat} (hb : 0 < b) (x : Fin a) (y : Fin b) :
    pairSnd hb (pairEnc x y) = y := Fin.ext (by
  change (x.1 * b + y.1) % b = y.1
  rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt y.2])

private theorem pairEnc_fst_snd {a b : Nat} (hb : 0 < b) (z : Fin (a * b)) :
    pairEnc (pairFst hb z) (pairSnd hb z) = z := Fin.ext (by
  change z.1 / b * b + z.1 % b = z.1
  rw [Nat.mul_comm]; exact Nat.div_add_mod z.1 b)

/-- Product `AbGroup` on `Fin (a * b)`. -/
def prodAbFin {a b : Nat} (hb : 0 < b) (G₁ : AbGroup (Fin a)) (G₂ : AbGroup (Fin b)) :
    AbGroup (Fin (a * b)) where
  zero := pairEnc G₁.zero G₂.zero
  add u v := pairEnc (G₁.add (pairFst hb u) (pairFst hb v)) (G₂.add (pairSnd hb u) (pairSnd hb v))
  neg u   := pairEnc (G₁.neg (pairFst hb u)) (G₂.neg (pairSnd hb u))
  sub u v := pairEnc (G₁.sub (pairFst hb u) (pairFst hb v)) (G₂.sub (pairSnd hb u) (pairSnd hb v))
  add_assoc x y z := by
    rw [pairFst_enc, pairSnd_enc, pairFst_enc, pairSnd_enc, G₁.add_assoc, G₂.add_assoc]
  add_comm x y := by rw [G₁.add_comm, G₂.add_comm]
  add_zero x := by
    rw [pairFst_enc, pairSnd_enc, G₁.add_zero, G₂.add_zero, pairEnc_fst_snd]
  zero_add x := by
    rw [pairFst_enc, pairSnd_enc, G₁.zero_add, G₂.zero_add, pairEnc_fst_snd]
  add_neg x := by
    rw [pairFst_enc, pairSnd_enc, G₁.add_neg, G₂.add_neg]
  sub_eq x y := by rw [G₁.sub_eq, G₂.sub_eq, pairFst_enc, pairSnd_enc]

/-- Constructive `Fin`-index reindexing of any decidable subset `P : Fin m → Bool`. -/
private def filterFinList : (m : Nat) → (Fin m → Bool) → List (Fin m)
  | 0,     _ => []
  | m + 1, P =>
    let rest := (filterFinList m (fun i => P ⟨i.1, Nat.lt_trans i.2 (Nat.lt_succ_self m)⟩)).map
      (fun i => ⟨i.1, Nat.lt_trans i.2 (Nat.lt_succ_self m)⟩)
    let last : Fin (m + 1) := ⟨m, Nat.lt_succ_self m⟩
    if P last then rest ++ [last] else rest

private theorem mem_filterFinList_iff : ∀ {m : Nat} (P : Fin m → Bool) (x : Fin m),
    x ∈ filterFinList m P ↔ P x = true
  | 0,     _, x => Fin.elim0 x
  | m + 1, P, x => by
    let P' : Fin m → Bool := fun i => P ⟨i.1, Nat.lt_trans i.2 (Nat.lt_succ_self m)⟩
    let emb : Fin m → Fin (m + 1) := fun i => ⟨i.1, Nat.lt_trans i.2 (Nat.lt_succ_self m)⟩
    let rest := (filterFinList m P').map emb
    let last : Fin (m + 1) := ⟨m, Nat.lt_succ_self m⟩
    have hrest : ∀ y : Fin (m + 1), y ∈ rest ↔ y.1 < m ∧ P y = true := fun y => by
      constructor
      · intro hy
        obtain ⟨i, hi, rfl⟩ := lmem_of_mem_map emb hy
        exact ⟨i.2, (mem_filterFinList_iff P' i).mp hi⟩
      · rintro ⟨hlt, hPy⟩
        exact lmem_map_of_mem emb ((mem_filterFinList_iff P' ⟨y.1, hlt⟩).mpr hPy)
    unfold filterFinList
    change (x ∈ if P last then rest ++ [last] else rest) ↔ P x = true
    cases hPl : P last with
    | true =>
      rw [ite_bool_true]
      constructor
      · intro hx
        cases lmem_append_iff hx with
        | inl h1 => exact ((hrest x).mp h1).2
        | inr h2 =>
          have hx_eq : x = last := match h2 with
            | .head _ => rfl
            | .tail _ h3 => nomatch h3
          rw [hx_eq]; exact hPl
      · intro hPx
        cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ x.2) with
        | inl hlt => exact lmem_append_left ((hrest x).mpr ⟨hlt, hPx⟩)
        | inr heq =>
          have hxl : x = last := Fin.ext heq
          rw [hxl]
          exact lmem_append_right rest (.head _)
    | false =>
      rw [ite_bool_false]
      constructor
      · intro hx; exact ((hrest x).mp hx).2
      · intro hPx
        cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ x.2) with
        | inl hlt => exact (hrest x).mpr ⟨hlt, hPx⟩
        | inr heq =>
          have hxl : x = last := Fin.ext heq
          rw [hxl, hPl] at hPx
          exact Bool.noConfusion hPx

private def listNoDup {α : Type} : List α → Prop
  | []      => True
  | x :: xs => x ∉ xs ∧ listNoDup xs

private theorem listNoDup_append_singleton {α : Type} :
    ∀ {xs : List α} {a : α}, listNoDup xs → a ∉ xs → listNoDup (xs ++ [a])
  | [],      _, _,         _  => And.intro (fun h => nomatch h) trivial
  | _ :: _,  a, ⟨hx, hnd⟩, ha =>
    And.intro
      (fun hm => match lmem_append_iff hm with
        | Or.inl h1 => hx h1
        | Or.inr h2 => match h2 with
          | .head _ => ha (.head _)
          | .tail _ h3 => nomatch h3)
      (listNoDup_append_singleton hnd (fun h => ha (.tail _ h)))

private theorem listNoDup_map_inj {α β : Type} {f : α → β} (hinj : ∀ a b, f a = f b → a = b) :
    ∀ {xs : List α}, listNoDup xs → listNoDup (xs.map f)
  | [],      _        => trivial
  | x :: xs, ⟨hx, hnd⟩ =>
    And.intro
      (fun hm => let ⟨y, hy, hyx⟩ := lmem_of_mem_map f hm; hx (by rw [← hinj y x hyx]; exact hy))
      (listNoDup_map_inj hinj hnd)

private theorem filterFinList_noDup : ∀ {m : Nat} (P : Fin m → Bool), listNoDup (filterFinList m P)
  | 0,     _ => trivial
  | m + 1, P => by
    let P' : Fin m → Bool := fun i => P ⟨i.1, Nat.lt_trans i.2 (Nat.lt_succ_self m)⟩
    let emb : Fin m → Fin (m + 1) := fun i => ⟨i.1, Nat.lt_trans i.2 (Nat.lt_succ_self m)⟩
    have hemb_inj : ∀ a b : Fin m, emb a = emb b → a = b := fun a b h =>
      Fin.ext (Fin.mk.inj h)
    have hnd_rest : listNoDup ((filterFinList m P').map emb) :=
      listNoDup_map_inj hemb_inj (filterFinList_noDup P')
    let last : Fin (m + 1) := ⟨m, Nat.lt_succ_self m⟩
    have hlast_not : last ∉ (filterFinList m P').map emb := fun hm => by
      obtain ⟨i, _, hi⟩ := lmem_of_mem_map emb hm
      exact Nat.ne_of_lt i.2 (congrArg Fin.val hi)
    unfold filterFinList
    dsimp only
    split
    · exact listNoDup_append_singleton hnd_rest hlast_not
    · exact hnd_rest

private theorem list_get_inj_of_noDup {α : Type} :
    ∀ {xs : List α}, listNoDup xs → ∀ (i j : Fin xs.length), xs[i.1]'i.2 = xs[j.1]'j.2 → i = j
  | [],      _,        i, _, _   => Fin.elim0 i
  | _ :: _,  _,        ⟨0, _⟩, ⟨0, _⟩, _ => rfl
  | x :: xs, ⟨hx, _⟩,  ⟨0, _⟩, ⟨j + 1, hj⟩, heq => by
    change x = xs[j]'(Nat.lt_of_succ_lt_succ hj) at heq
    have hmem : xs[j]'(Nat.lt_of_succ_lt_succ hj) ∈ xs := List.getElem_mem _
    exact False.elim (hx (by rw [heq]; exact hmem))
  | x :: xs, ⟨hx, _⟩,  ⟨i + 1, hi⟩, ⟨0, _⟩, heq => by
    change xs[i]'(Nat.lt_of_succ_lt_succ hi) = x at heq
    have hmem : xs[i]'(Nat.lt_of_succ_lt_succ hi) ∈ xs := List.getElem_mem _
    exact False.elim (hx (by rw [← heq]; exact hmem))
  | _ :: xs, ⟨_, hnd⟩, ⟨i + 1, hi⟩, ⟨j + 1, hj⟩, heq => by
    have hij := list_get_inj_of_noDup hnd ⟨i, Nat.lt_of_succ_lt_succ hi⟩ ⟨j, Nat.lt_of_succ_lt_succ hj⟩ heq
    exact Fin.ext (congrArg Nat.succ (congrArg Fin.val hij))

private def listFindIdx {m : Nat} : (xs : List (Fin m)) → (a : Fin m) → Option (Fin xs.length)
  | [],      _ => none
  | x :: xs, a =>
    match x.1 == a.1 with
    | true  => some ⟨0, Nat.zero_lt_succ _⟩
    | false =>
      match listFindIdx xs a with
      | none   => none
      | some i => some ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩

private theorem listFindIdx_some {m : Nat} :
    ∀ (xs : List (Fin m)) (a : Fin m) (i : Fin xs.length),
      listFindIdx xs a = some i → xs[i.1]'i.2 = a
  | [],      _, i, _ => Fin.elim0 i
  | x :: xs, a, i, h => by
    unfold listFindIdx at h
    cases hbeq : (x.1 == a.1) with
    | true =>
      rw [hbeq] at h
      cases h
      exact fin_beq_eq_true hbeq
    | false =>
      rw [hbeq] at h
      cases h2 : listFindIdx xs a with
      | none => rw [h2] at h; cases h
      | some j =>
        rw [h2] at h; cases h
        exact listFindIdx_some xs a j h2

private theorem listFindIdx_mem {m : Nat} :
    ∀ {xs : List (Fin m)} {a : Fin m}, a ∈ xs → ∃ i : Fin xs.length, listFindIdx xs a = some i
  | [],      _, h => nomatch h
  | x :: xs, a, h => by
    cases hxa : (x.1 == a.1) with
    | true =>
      exact ⟨⟨0, Nat.zero_lt_succ _⟩, by unfold listFindIdx; rw [hxa]⟩
    | false =>
      cases h with
      | head => exact False.elim (Bool.noConfusion (hxa.symm.trans (fin_beq_refl x)))
      | tail _ hm =>
        obtain ⟨j, hj⟩ := listFindIdx_mem hm
        exact ⟨⟨j.1 + 1, Nat.succ_lt_succ j.2⟩, by unfold listFindIdx; rw [hxa, hj]⟩

/-! ### Section 1.2: Constructive Finite-Field Linear Algebra (Greedy Basis Theorem) -/

/-- Standalone finite field on `Fin q` (`2 ≤ q`, zero Mathlib). -/
structure FinField (q : Nat) where
  hq           : 2 ≤ q
  zero         : Fin q
  one          : Fin q
  add          : Fin q → Fin q → Fin q
  neg          : Fin q → Fin q
  mul          : Fin q → Fin q → Fin q
  inv          : Fin q → Fin q
  zero_ne_one  : zero ≠ one
  add_assoc    : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm     : ∀ a b, add a b = add b a
  add_zero     : ∀ a, add a zero = a
  add_neg      : ∀ a, add a (neg a) = zero
  mul_assoc    : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_comm     : ∀ a b, mul a b = mul b a
  mul_one      : ∀ a, mul a one = a
  mul_zero     : ∀ a, mul a zero = zero
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  mul_inv      : ∀ a, a ≠ zero → mul a (inv a) = one

namespace FinField

def sub {q : Nat} (F : FinField q) (a b : Fin q) : Fin q := F.add a (F.neg b)

theorem zero_add {q : Nat} (F : FinField q) (a : Fin q) : F.add F.zero a = a := by
  rw [F.add_comm, F.add_zero]

theorem neg_add {q : Nat} (F : FinField q) (a : Fin q) : F.add (F.neg a) a = F.zero := by
  rw [F.add_comm, F.add_neg]

theorem one_mul {q : Nat} (F : FinField q) (a : Fin q) : F.mul F.one a = a := by
  rw [F.mul_comm, F.mul_one]

theorem zero_mul {q : Nat} (F : FinField q) (a : Fin q) : F.mul F.zero a = F.zero := by
  rw [F.mul_comm, F.mul_zero]

theorem right_distrib {q : Nat} (F : FinField q) (a b c : Fin q) :
    F.mul (F.add a b) c = F.add (F.mul a c) (F.mul b c) := by
  rw [F.mul_comm, F.left_distrib, F.mul_comm c a, F.mul_comm c b]

theorem sub_eq_zero_iff {q : Nat} (F : FinField q) (a b : Fin q) :
    F.sub a b = F.zero ↔ a = b := by
  constructor
  · intro h
    have h1 := congrArg (fun t => F.add t b) h
    change F.add (F.add a (F.neg b)) b = F.add F.zero b at h1
    rw [F.add_assoc, F.neg_add, F.add_zero, F.zero_add] at h1
    exact h1
  · intro h; subst h; exact F.add_neg a

theorem q_pos {q : Nat} (F : FinField q) : 0 < q :=
  Nat.lt_of_lt_of_le (by decide : 0 < 2) F.hq

end FinField

/-- Left `F`-vector space axioms on an `AbGroup α`. -/
structure FinVecSpace {q : Nat} (F : FinField q) {α : Type}
    (G : AbGroup α) (smul : Fin q → α → α) : Prop where
  smul_one        : ∀ v, smul F.one v = v
  smul_zero       : ∀ v, smul F.zero v = G.zero
  smul_add_scalar : ∀ a b v, smul (F.add a b) v = G.add (smul a v) (smul b v)
  smul_add_vec    : ∀ a u v, smul a (G.add u v) = G.add (smul a u) (smul a v)
  smul_mul        : ∀ a b v, smul (F.mul a b) v = smul a (smul b v)

namespace FinVecSpace

theorem smul_neg_scalar {q : Nat} {F : FinField q} {α : Type} {G : AbGroup α}
    {smul : Fin q → α → α} (V : FinVecSpace F G smul) (a : Fin q) (v : α) :
    smul (F.neg a) v = G.neg (smul a v) := by
  have h : G.add (smul a v) (smul (F.neg a) v) = G.zero := by
    rw [← V.smul_add_scalar, F.add_neg, V.smul_zero]
  have h2 := congrArg (fun t => G.add (G.neg (smul a v)) t) h
  rw [← G.add_assoc, G.neg_add, G.zero_add, G.add_zero] at h2
  exact h2

theorem smul_sub_scalar {q : Nat} {F : FinField q} {α : Type} {G : AbGroup α}
    {smul : Fin q → α → α} (V : FinVecSpace F G smul) (a b : Fin q) (v : α) :
    smul (F.sub a b) v = G.sub (smul a v) (smul b v) := by
  change smul (F.add a (F.neg b)) v = G.sub (smul a v) (smul b v)
  rw [V.smul_add_scalar, V.smul_neg_scalar, G.sub_eq]

theorem smul_zero_vec {q : Nat} {F : FinField q} {α : Type} {G : AbGroup α}
    {smul : Fin q → α → α} (V : FinVecSpace F G smul) (a : Fin q) :
    smul a G.zero = G.zero := by
  have h := V.smul_add_vec a G.zero G.zero
  rw [G.add_zero] at h
  have h2 : G.add (smul a G.zero) G.zero = G.add (smul a G.zero) (smul a G.zero) := by
    rw [G.add_zero]; exact h
  exact (G.add_left_cancel h2).symm

theorem smul_neg_vec {q : Nat} {F : FinField q} {α : Type} {G : AbGroup α}
    {smul : Fin q → α → α} (V : FinVecSpace F G smul) (a : Fin q) (v : α) :
    smul a (G.neg v) = G.neg (smul a v) := by
  have h : G.add (smul a v) (smul a (G.neg v)) = G.zero := by
    rw [← V.smul_add_vec, G.add_neg, V.smul_zero_vec]
  have h2 := congrArg (fun t => G.add (G.neg (smul a v)) t) h
  rw [← G.add_assoc, G.neg_add, G.zero_add, G.add_zero] at h2
  exact h2

theorem smul_sub_vec {q : Nat} {F : FinField q} {α : Type} {G : AbGroup α}
    {smul : Fin q → α → α} (V : FinVecSpace F G smul) (a : Fin q) (u v : α) :
    smul a (G.sub u v) = G.sub (smul a u) (smul a v) := by
  rw [G.sub_eq, G.sub_eq, V.smul_add_vec, V.smul_neg_vec]

end FinVecSpace

/-- Canonical `d`-dimensional vector space `F^d` encoded on `Fin (q ^ d)`! -/
def vecAbGroup {q : Nat} (F : FinField q) : (d : Nat) → AbGroup (Fin (q ^ d))
  | 0 =>
    { zero := ⟨0, Nat.zero_lt_one⟩
      add _ _ := ⟨0, Nat.zero_lt_one⟩
      neg _   := ⟨0, Nat.zero_lt_one⟩
      sub _ _ := ⟨0, Nat.zero_lt_one⟩
      add_assoc _ _ _ := rfl
      add_comm _ _    := rfl
      add_zero a      := Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ a.2)).symm
      zero_add a      := Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ a.2)).symm
      add_neg _       := rfl
      sub_eq _ _      := rfl }
  | d + 1 =>
    let G₁ : AbGroup (Fin (q ^ d)) := vecAbGroup F d
    let G₂ : AbGroup (Fin q) :=
      { zero := F.zero, add := F.add, neg := F.neg, sub := F.sub,
        add_assoc := F.add_assoc, add_comm := F.add_comm, add_zero := F.add_zero,
        zero_add := F.zero_add, add_neg := F.add_neg, sub_eq := fun _ _ => rfl }
    prodAbFin F.q_pos G₁ G₂

def vecSmul {q : Nat} (F : FinField q) : (d : Nat) → Fin q → Fin (q ^ d) → Fin (q ^ d)
  | 0,     _, _ => ⟨0, Nat.zero_lt_one⟩
  | d + 1, c, v =>
    pairEnc (vecSmul F d c (pairFst F.q_pos v)) (F.mul c (pairSnd F.q_pos v))

theorem vecSpace_canonical {q : Nat} (F : FinField q) :
    ∀ d : Nat, FinVecSpace F (vecAbGroup F d) (vecSmul F d)
  | 0 =>
    { smul_one := fun v => Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ v.2)).symm
      smul_zero := fun _ => rfl
      smul_add_scalar := fun _ _ _ => rfl
      smul_add_vec := fun _ _ _ => rfl
      smul_mul := fun _ _ _ => rfl }
  | d + 1 =>
    let ih := vecSpace_canonical F d
    { smul_one := fun v => by
        change pairEnc (vecSmul F d F.one (pairFst F.q_pos v)) (F.mul F.one (pairSnd F.q_pos v)) = v
        rw [ih.smul_one, F.one_mul]
        exact pairEnc_fst_snd F.q_pos v
      smul_zero := fun v => by
        change pairEnc (vecSmul F d F.zero (pairFst F.q_pos v)) (F.mul F.zero (pairSnd F.q_pos v)) =
               pairEnc (vecAbGroup F d).zero F.zero
        rw [ih.smul_zero, F.zero_mul]
      smul_add_scalar := fun a b v => by
        change pairEnc (vecSmul F d (F.add a b) (pairFst F.q_pos v)) (F.mul (F.add a b) (pairSnd F.q_pos v)) =
               pairEnc ((vecAbGroup F d).add (pairFst F.q_pos (pairEnc _ _)) (pairFst F.q_pos (pairEnc _ _)))
                       (F.add (pairSnd F.q_pos (pairEnc _ _)) (pairSnd F.q_pos (pairEnc _ _)))
        rw [ih.smul_add_scalar, F.right_distrib, pairFst_enc, pairFst_enc, pairSnd_enc, pairSnd_enc]
      smul_add_vec := fun a u v => by
        change pairEnc (vecSmul F d a (pairFst F.q_pos (pairEnc _ _))) (F.mul a (pairSnd F.q_pos (pairEnc _ _))) =
               pairEnc ((vecAbGroup F d).add (pairFst F.q_pos (pairEnc _ _)) (pairFst F.q_pos (pairEnc _ _)))
                       (F.add (pairSnd F.q_pos (pairEnc _ _)) (pairSnd F.q_pos (pairEnc _ _)))
        rw [pairFst_enc, pairSnd_enc, pairFst_enc, pairFst_enc, pairSnd_enc, pairSnd_enc,
            ih.smul_add_vec, F.left_distrib]
      smul_mul := fun a b v => by
        change pairEnc (vecSmul F d (F.mul a b) (pairFst F.q_pos v)) (F.mul (F.mul a b) (pairSnd F.q_pos v)) =
               pairEnc (vecSmul F d a (pairFst F.q_pos (pairEnc _ _))) (F.mul a (pairSnd F.q_pos (pairEnc _ _)))
        rw [pairFst_enc, pairSnd_enc, ih.smul_mul, F.mul_assoc] }

/-- Evaluate a basis list `bs` (least-significant coordinate at head, matching `q ^ (d + 1) = q^d * q`). -/
def evalBasis {q : Nat} (F : FinField q) {α : Type} (G : AbGroup α) (smul : Fin q → α → α) :
    (bs : List α) → Fin (q ^ bs.length) → α
  | [],      _   => G.zero
  | b :: bs, idx =>
    G.add (evalBasis F G smul bs (pairFst F.q_pos idx)) (smul (pairSnd F.q_pos idx) b)

private theorem evalBasis_add {q : Nat} (F : FinField q) {α : Type} (G : AbGroup α)
    {smul : Fin q → α → α} (V : FinVecSpace F G smul) :
    ∀ (bs : List α) (u v : Fin (q ^ bs.length)),
      evalBasis F G smul bs ((vecAbGroup F bs.length).add u v) =
      G.add (evalBasis F G smul bs u) (evalBasis F G smul bs v)
  | [],      _, _ => (G.add_zero G.zero).symm
  | b :: bs, u, v => by
    change G.add (evalBasis F G smul bs (pairFst F.q_pos (pairEnc _ _)))
                 (smul (pairSnd F.q_pos (pairEnc _ _)) b) =
           G.add (G.add (evalBasis F G smul bs (pairFst F.q_pos u)) (smul (pairSnd F.q_pos u) b))
                 (G.add (evalBasis F G smul bs (pairFst F.q_pos v)) (smul (pairSnd F.q_pos v) b))
    rw [pairFst_enc, pairSnd_enc, evalBasis_add F G V bs, V.smul_add_scalar]
    rw [G.add_assoc (evalBasis F G smul bs (pairFst F.q_pos u)),
        ← G.add_assoc (evalBasis F G smul bs (pairFst F.q_pos v)),
        G.add_comm (evalBasis F G smul bs (pairFst F.q_pos v)) (smul (pairSnd F.q_pos u) b),
        G.add_assoc (smul (pairSnd F.q_pos u) b),
        ← G.add_assoc (evalBasis F G smul bs (pairFst F.q_pos u))]

private theorem evalBasis_smul {q : Nat} (F : FinField q) {α : Type} (G : AbGroup α)
    {smul : Fin q → α → α} (V : FinVecSpace F G smul) :
    ∀ (bs : List α) (c : Fin q) (u : Fin (q ^ bs.length)),
      evalBasis F G smul bs (vecSmul F bs.length c u) = smul c (evalBasis F G smul bs u)
  | [],      c, _ => (V.smul_zero_vec c).symm
  | b :: bs, c, u => by
    change G.add (evalBasis F G smul bs (pairFst F.q_pos (pairEnc _ _)))
                 (smul (pairSnd F.q_pos (pairEnc _ _)) b) =
           smul c (G.add (evalBasis F G smul bs (pairFst F.q_pos u)) (smul (pairSnd F.q_pos u) b))
    rw [pairFst_enc, pairSnd_enc, evalBasis_smul F G V bs, V.smul_mul, V.smul_add_vec]

private theorem evalBasis_zero {q : Nat} (F : FinField q) {α : Type} (G : AbGroup α)
    {smul : Fin q → α → α} (V : FinVecSpace F G smul) :
    ∀ (bs : List α), evalBasis F G smul bs (vecAbGroup F bs.length).zero = G.zero
  | []      => rfl
  | b :: bs => by
    change G.add (evalBasis F G smul bs (pairFst F.q_pos (pairEnc _ _)))
                 (smul (pairSnd F.q_pos (pairEnc _ _)) b) = G.zero
    rw [pairFst_enc, pairSnd_enc, evalBasis_zero F G V bs, V.smul_zero, G.add_zero]

private theorem evalBasis_sub {q : Nat} (F : FinField q) {α : Type} (G : AbGroup α)
    {smul : Fin q → α → α} (V : FinVecSpace F G smul) (bs : List α)
    (u v : Fin (q ^ bs.length)) :
    evalBasis F G smul bs ((vecAbGroup F bs.length).sub u v) =
    G.sub (evalBasis F G smul bs u) (evalBasis F G smul bs v) := by
  have h : G.add (evalBasis F G smul bs ((vecAbGroup F bs.length).sub u v))
                 (evalBasis F G smul bs v) = evalBasis F G smul bs u := by
    rw [← evalBasis_add F G V bs, (vecAbGroup F bs.length).sub_add_cancel]
  have h2 := congrArg (fun t => G.sub t (evalBasis F G smul bs v)) h
  rw [G.add_sub_cancel] at h2
  exact h2

private theorem evalBasis_extend_inj {q : Nat} (F : FinField q) {α : Type} (G : AbGroup α)
    {smul : Fin q → α → α} (V : FinVecSpace F G smul) (bs : List α) (x : α)
    (hinj : ∀ u v, evalBasis F G smul bs u = evalBasis F G smul bs v → u = v)
    (hnot : ∀ u : Fin (q ^ bs.length), evalBasis F G smul bs u ≠ x) :
    ∀ u v : Fin (q ^ (x :: bs).length),
      evalBasis F G smul (x :: bs) u = evalBasis F G smul (x :: bs) v → u = v := by
  intro u v huv
  let u₁ := pairFst F.q_pos u; let c₁ := pairSnd F.q_pos u
  let u₂ := pairFst F.q_pos v; let c₂ := pairSnd F.q_pos v
  change G.add (evalBasis F G smul bs u₁) (smul c₁ x) =
         G.add (evalBasis F G smul bs u₂) (smul c₂ x) at huv
  have hdiff : smul (F.sub c₁ c₂) x = evalBasis F G smul bs ((vecAbGroup F bs.length).sub u₂ u₁) := by
    rw [V.smul_sub_scalar, evalBasis_sub F G V bs]
    have h1 := congrArg (fun t => G.sub t (smul c₂ x)) huv
    rw [G.add_sub_cancel] at h1
    have h1' : G.add (evalBasis F G smul bs u₁) (G.sub (smul c₁ x) (smul c₂ x)) = evalBasis F G smul bs u₂ := by
      rw [G.add_sub_assoc]; exact h1
    have h2 := congrArg (fun t => G.sub t (evalBasis F G smul bs u₁)) h1'
    rw [G.add_comm (evalBasis F G smul bs u₁), G.add_sub_cancel] at h2
    exact h2
  have hc : c₁ = c₂ := by
    cases hne : (c₁.1 == c₂.1) with
    | true => exact fin_beq_eq_true hne
    | false =>
      have hcne : F.sub c₁ c₂ ≠ F.zero := fun hz =>
        Bool.noConfusion (hne.symm.trans (fin_beq_of_eq ((F.sub_eq_zero_iff c₁ c₂).mp hz)))
      let invd := F.inv (F.sub c₁ c₂)
      have h1 := congrArg (smul invd) hdiff
      rw [← V.smul_mul, F.mul_comm invd, F.mul_inv _ hcne, V.smul_one,
          ← evalBasis_smul F G V bs] at h1
      exact False.elim (hnot _ h1.symm)
  rw [hc] at huv
  have hu : u₁ = u₂ := hinj u₁ u₂ (G.add_right_cancel huv)
  rw [← pairEnc_fst_snd F.q_pos u, ← pairEnc_fst_snd F.q_pos v]
  change pairEnc u₁ c₁ = pairEnc u₂ c₂
  rw [hu, hc]

private def findOutsideSpanAux {q m : Nat} (F : FinField q) (G : AbGroup (Fin m))
    (smul : Fin q → Fin m → Fin m) (bs : List (Fin m)) :
    (k : Nat) → k ≤ m → Option (Fin m)
  | 0,     _  => none
  | k + 1, hk =>
    let x : Fin m := ⟨k, hk⟩
    match findPreimageAux (evalBasis F G smul bs) x (q ^ bs.length) (Nat.le_refl _) with
    | some _ => findOutsideSpanAux F G smul bs k (Nat.le_of_lt hk)
    | none   => some x

private theorem findOutsideSpanAux_some {q m : Nat} (F : FinField q) (G : AbGroup (Fin m))
    (smul : Fin q → Fin m → Fin m) (bs : List (Fin m)) :
    ∀ (k : Nat) (hk : k ≤ m) (x : Fin m),
      findOutsideSpanAux F G smul bs k hk = some x →
      ∀ u : Fin (q ^ bs.length), evalBasis F G smul bs u ≠ x
  | 0,     _,  _, h => by cases h
  | k + 1, hk, x, h => by
    unfold findOutsideSpanAux at h
    dsimp only at h
    cases hp : findPreimageAux (evalBasis F G smul bs) ⟨k, hk⟩ (q ^ bs.length) (Nat.le_refl _) with
    | some _ =>
      rw [hp] at h
      exact findOutsideSpanAux_some F G smul bs k (Nat.le_of_lt hk) x h
    | none =>
      rw [hp] at h; cases h
      intro u
      exact findPreimageAux_none (evalBasis F G smul bs) ⟨k, hk⟩ (q ^ bs.length) (Nat.le_refl _) hp u u.2

private theorem findOutsideSpanAux_none {q m : Nat} (F : FinField q) (G : AbGroup (Fin m))
    (smul : Fin q → Fin m → Fin m) (bs : List (Fin m)) :
    ∀ (k : Nat) (hk : k ≤ m),
      findOutsideSpanAux F G smul bs k hk = none →
      ∀ x : Fin m, x.1 < k → ∃ u : Fin (q ^ bs.length), evalBasis F G smul bs u = x
  | 0,     _,  _,     x, hx => False.elim (Nat.not_lt_zero x.1 hx)
  | k + 1, hk, hnone, x, hx => by
    unfold findOutsideSpanAux at hnone
    dsimp only at hnone
    cases hp : findPreimageAux (evalBasis F G smul bs) ⟨k, hk⟩ (q ^ bs.length) (Nat.le_refl _) with
    | none => rw [hp] at hnone; cases hnone
    | some u =>
      rw [hp] at hnone
      cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hx) with
      | inl hlt => exact findOutsideSpanAux_none F G smul bs k (Nat.le_of_lt hk) hnone x hlt
      | inr heq =>
        have hxk : x = ⟨k, hk⟩ := Fin.ext heq
        rw [hxk]
        exact ⟨u, findPreimageAux_some (evalBasis F G smul bs) ⟨k, hk⟩ (q ^ bs.length) (Nat.le_refl _) u hp⟩

private theorem nat_lt_pow_base2 {q : Nat} (hq : 2 ≤ q) : ∀ d : Nat, d < q ^ d
  | 0     => Nat.zero_lt_one
  | d + 1 => by
    have ih := nat_lt_pow_base2 hq d
    have h1 : d + 1 ≤ q ^ d := ih
    have h2 : q ^ d < q ^ d * 2 := by
      rw [Nat.mul_two]
      exact Nat.lt_add_of_pos_right (nat_pow_pos (Nat.lt_of_lt_of_le (by decide : 0 < 2) hq) d)
    have h3 : q ^ d * 2 ≤ q ^ d * q := Nat.mul_le_mul_left (q ^ d) hq
    exact Nat.lt_of_le_of_lt h1 (Nat.lt_of_lt_of_le h2 h3)

private theorem greedyBasisAux {q m : Nat} (F : FinField q) (G : AbGroup (Fin m))
    {smul : Fin q → Fin m → Fin m} (V : FinVecSpace F G smul) :
    ∀ (fuel : Nat) (bs : List (Fin m)),
      m - bs.length ≤ fuel →
      (∀ u v, evalBasis F G smul bs u = evalBasis F G smul bs v → u = v) →
      ∃ bs' : List (Fin m),
        (∀ u v, evalBasis F G smul bs' u = evalBasis F G smul bs' v → u = v) ∧
        (∀ x : Fin m, ∃ u : Fin (q ^ bs'.length), evalBasis F G smul bs' u = x)
  | 0, bs, hfuel, hinj => by
    have hlen : m ≤ bs.length := Nat.le_of_sub_eq_zero (Nat.eq_zero_of_le_zero hfuel)
    have hpow : q ^ bs.length ≤ m := fin_inj_le (evalBasis F G smul bs) hinj
    have hlt : bs.length < q ^ bs.length := nat_lt_pow_base2 F.hq bs.length
    exact False.elim (Nat.not_lt.mpr (Nat.le_trans hpow hlen) hlt)
  | fuel + 1, bs, hfuel, hinj => by
    cases h : findOutsideSpanAux F G smul bs m (Nat.le_refl m) with
    | none =>
      exact ⟨bs, hinj, fun x => findOutsideSpanAux_none F G smul bs m (Nat.le_refl m) h x x.2⟩
    | some x =>
      have hnot := findOutsideSpanAux_some F G smul bs m (Nat.le_refl m) x h
      have hinj' := evalBasis_extend_inj F G V bs x hinj hnot
      have hlt_len : bs.length < m :=
        Nat.lt_of_lt_of_le (nat_lt_pow_base2 F.hq bs.length) (fin_inj_le (evalBasis F G smul bs) hinj)
      have hfuel' : m - (x :: bs).length ≤ fuel := by
        change m - (bs.length + 1) ≤ fuel
        have hstep : m - (bs.length + 1) + 1 = m - bs.length := by
          rw [Nat.sub_add_eq, Nat.sub_add_cancel (Nat.sub_pos_of_lt hlt_len)]
        exact Nat.le_of_succ_le_succ (by change (m - (bs.length + 1)) + 1 ≤ fuel + 1; rw [hstep]; exact hfuel)
      exact greedyBasisAux F G V fuel (x :: bs) hfuel' hinj'

/-- **THEOREM 1.2 (Constructive Finite-Field Vector Space Isomorphism & Cardinality):**
    Every finite `F`-vector space on `Fin m` (`m ≥ 1`) has an explicit `F`-basis of length `d`,
    giving BOTH `m = q ^ d` AND an explicit `F`-linear `AbGroup` isomorphism `Fin (q^d) ≃ Fin m`!
    (Zero `Classical.choice`, zero `Quot.sound`!) -/
theorem finField_vec_iso_and_card {q m : Nat} (F : FinField q) (G : AbGroup (Fin m))
    {smul : Fin q → Fin m → Fin m} (V : FinVecSpace F G smul) :
    ∃ (d : Nat) (f : Fin (q ^ d) → Fin m) (g : Fin m → Fin (q ^ d)),
      m = q ^ d ∧
      (∀ u, g (f u) = u) ∧
      (∀ x, f (g x) = x) ∧
      (∀ u v, f ((vecAbGroup F d).add u v) = G.add (f u) (f v)) ∧
      (∀ c u, f (vecSmul F d c u) = smul c (f u)) := by
  have hinj0 : ∀ u v : Fin (q ^ ([] : List (Fin m)).length),
      evalBasis F G smul [] u = evalBasis F G smul [] v → u = v := fun u v _ =>
    Fin.ext (by
      have hu : u.1 = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ u.2)
      have hv : v.1 = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ v.2)
      rw [hu, hv])
  obtain ⟨bs, hinj, hsurj⟩ := greedyBasisAux F G V m [] (Nat.le_refl m) hinj0
  let d := bs.length
  let f : Fin (q ^ d) → Fin m := evalBasis F G smul bs
  have hle1 : q ^ d ≤ m := fin_inj_le f hinj
  have hle2 : m ≤ q ^ d := by
    -- Construct a right inverse `r : Fin m → Fin (q^d)` via `findPreimageAux`
    let r : Fin m → Fin (q ^ d) := fun x =>
      match hp : findPreimageAux f x (q ^ d) (Nat.le_refl _) with
      | some u => u
      | none   => False.elim (by
          obtain ⟨u, hu⟩ := hsurj x
          exact findPreimageAux_none f x (q ^ d) (Nat.le_refl _) hp u u.2 hu)
    have hr_right : ∀ x, f (r x) = x := fun x => by
      dsimp only [r]
      split
      · next u hu => exact findPreimageAux_some f x (q ^ d) (Nat.le_refl _) u hu
      · next hp =>
        exact False.elim (by
          obtain ⟨u, hu⟩ := hsurj x
          exact findPreimageAux_none f x (q ^ d) (Nat.le_refl _) hp u u.2 hu)
    exact fin_inj_le r (fun a b hab => by rw [← hr_right a, ← hr_right b, hab])
  have hmeq : m = q ^ d := Nat.le_antisymm hle2 hle1
  let g : Fin m → Fin (q ^ d) := fun x =>
    match hp : findPreimageAux f x (q ^ d) (Nat.le_refl _) with
    | some u => u
    | none   => False.elim (by
        obtain ⟨u, hu⟩ := hsurj x
        exact findPreimageAux_none f x (q ^ d) (Nat.le_refl _) hp u u.2 hu)
  have hfg : ∀ x, f (g x) = x := fun x => by
    dsimp only [g]
    split
    · next u hu => exact findPreimageAux_some f x (q ^ d) (Nat.le_refl _) u hu
    · next hp =>
      exact False.elim (by
        obtain ⟨u, hu⟩ := hsurj x
        exact findPreimageAux_none f x (q ^ d) (Nat.le_refl _) hp u u.2 hu)
  have hgf : ∀ u, g (f u) = u := fun u => hinj _ _ (hfg (f u))
  exact ⟨d, f, g, hmeq, hgf, hfg, evalBasis_add F G V bs, evalBasis_smul F G V bs⟩

/-- Clean constructive Euclid's lemma via strong induction on `a < p` (zero `Nat.gcd`, zero `Classical.choice`). -/
private theorem prime_dvd_mul_lt (p : Nat) (hp : IsPrime p) :
    ∀ (fuel a b : Nat), a ≤ fuel → 0 < a → a < p → p ∣ a * b → p ∣ b
  | 0, a, _, hle, hpos, _, _ => False.elim (Nat.not_lt_zero 0 (Nat.lt_of_lt_of_le hpos hle))
  | fuel + 1, a, b, hle, hpos, hlt, hdvd => by
    cases Nat.eq_or_lt_of_le hpos with
    | inl h1 =>
      rw [← h1, Nat.one_mul] at hdvd; exact hdvd
    | inr hgt1 =>
      -- `1 < a < p`. Divide `p` by `a`: `a * q + r = p`, `0 < r < a`.
      let q := p / a
      let r := p % a
      have hdiv : a * q + r = p := Nat.div_add_mod p a
      have hr_lt : r < a := Nat.mod_lt p hpos
      have hr_pos : 0 < r := by
        cases hrz : r with
        | zero =>
          have hd : a ∣ p := Nat.dvd_of_mod_eq_zero hrz
          cases hp.2 a hd with
          | inl ha1 => exact False.elim (Nat.ne_of_lt hgt1 ha1.symm)
          | inr hap => exact False.elim (Nat.ne_of_lt hlt hap)
        | succ _ => exact Nat.zero_lt_succ _
      -- `r * b = p * b - (a * b) * q`, so `p ∣ r * b`!
      have hdvd_r : p ∣ r * b := by
        obtain ⟨k, hk⟩ := hdvd
        have h1 : (a * q) * b + r * b = p * b := by rw [← Nat.add_mul, hdiv]
        have h2 : (a * q) * b = p * (k * q) := by
          rw [Nat.mul_right_comm a q b, hk, Nat.mul_assoc]
        rw [h2] at h1
        have hle_pq : p * (k * q) ≤ p * b := by rw [← h1]; exact Nat.le_add_right _ _
        have hle_b : k * q ≤ b := Nat.le_of_mul_le_mul_left hle_pq (Nat.lt_trans hpos hlt)
        refine ⟨b - k * q, ?_⟩
        rw [Nat.mul_sub, ← h1, Nat.add_comm, Nat.add_sub_cancel]
      have hr_le : r ≤ fuel := Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hr_lt hle)
      exact prime_dvd_mul_lt p hp fuel r b hr_le hr_pos (Nat.lt_trans hr_lt hlt) hdvd_r

/-- Constructive `FinField p` for EVERY prime `p` (including `p = 2` and all odd primes!). -/
def finFieldPrime (p : Nat) (hp : IsPrime p) : FinField p :=
  have hp_pos : 0 < p := Nat.lt_of_lt_of_le (by decide : 0 < 2) hp.1
  have h1_lt : 1 < p := Nat.lt_of_lt_of_le (by decide : 1 < 2) hp.1
  let mulFn : Fin p → Fin p → Fin p := fun a b => ⟨(a.1 * b.1) % p, Nat.mod_lt _ hp_pos⟩
  have hmul_inj : ∀ (a : Fin p), a ≠ ⟨0, hp_pos⟩ → ∀ b c : Fin p, mulFn a b = mulFn a c → b = c := by
    intro a ha b c hbc
    have ha_pos : 0 < a.1 := by
      cases h : a.1 with
      | zero => exact False.elim (ha (Fin.ext h))
      | succ _ => exact Nat.zero_lt_succ _
    have hmod : (a.1 * b.1) % p = (a.1 * c.1) % p := congrArg Fin.val hbc
    have hdvd_diff : ∀ x y : Fin p, x.1 ≤ y.1 → (a.1 * x.1) % p = (a.1 * y.1) % p → x = y := by
      intro x y hxy hmeq
      have hdvd : p ∣ a.1 * (y.1 - x.1) := by
        rw [Nat.mul_sub]
        have hle_mul : a.1 * x.1 ≤ a.1 * y.1 := Nat.mul_le_mul_left a.1 hxy
        have hdx := Nat.div_add_mod (a.1 * x.1) p
        have hdy := Nat.div_add_mod (a.1 * y.1) p
        have hqle : (a.1 * x.1) / p ≤ (a.1 * y.1) / p := Nat.div_le_div_right hle_mul
        refine ⟨(a.1 * y.1) / p - (a.1 * x.1) / p, ?_⟩
        rw [Nat.mul_sub]
        have h3 : p * ((a.1 * y.1) / p) + (a.1 * x.1) % p = a.1 * y.1 := by rw [hmeq]; exact hdy
        have h4 : a.1 * y.1 - a.1 * x.1 =
                  (p * ((a.1 * y.1) / p) + (a.1 * x.1) % p) - (p * ((a.1 * x.1) / p) + (a.1 * x.1) % p) := by
          rw [h3, hdx]
        rw [h4, Nat.add_sub_add_right]
      have hdvd_yx : p ∣ (y.1 - x.1) := prime_dvd_mul_lt p hp a.1 a.1 (y.1 - x.1) (Nat.le_refl _) ha_pos a.2 hdvd
      obtain ⟨k, hk⟩ := hdvd_yx
      cases k with
      | zero =>
        rw [Nat.mul_zero] at hk
        exact Fin.ext (Nat.le_antisymm hxy (Nat.le_of_sub_eq_zero hk))
      | succ k' =>
        have hge : p ≤ y.1 - x.1 := by
          rw [hk, Nat.mul_succ]; exact Nat.le_add_left p (p * k')
        exact False.elim (Nat.not_lt.mpr (Nat.le_trans hge (Nat.sub_le y.1 x.1)) y.2)
    cases Nat.le_total b.1 c.1 with
    | inl hle => exact hdvd_diff b c hle hmod
    | inr hle => exact (hdvd_diff c b hle hmod.symm).symm
  { hq := hp.1
    zero := ⟨0, hp_pos⟩
    one  := ⟨1, h1_lt⟩
    add  := (abFin p hp_pos).add
    neg  := (abFin p hp_pos).neg
    mul  := mulFn
    inv  := fun a =>
      if h : a = ⟨0, hp_pos⟩ then ⟨0, hp_pos⟩
      else finInvOfInj (mulFn a) (hmul_inj a h) ⟨1, h1_lt⟩
    zero_ne_one := fun h => Nat.noConfusion (congrArg Fin.val h)
    add_assoc := (abFin p hp_pos).add_assoc
    add_comm  := (abFin p hp_pos).add_comm
    add_zero  := (abFin p hp_pos).add_zero
    add_neg   := (abFin p hp_pos).add_neg
    mul_assoc := fun a b c => Fin.ext (by
      change ((a.1 * b.1) % p * c.1) % p = (a.1 * ((b.1 * c.1) % p)) % p
      rw [Nat.mod_mul_mod, Nat.mul_mod_mod, Nat.mul_assoc])
    mul_comm  := fun a b => Fin.ext (by change (a.1 * b.1) % p = (b.1 * a.1) % p; rw [Nat.mul_comm])
    mul_one   := fun a => Fin.ext (by change (a.1 * 1) % p = a.1; rw [Nat.mul_one, Nat.mod_eq_of_lt a.2])
    mul_zero  := fun a => Fin.ext (by change (a.1 * 0) % p = 0; rw [Nat.mul_zero, Nat.zero_mod])
    left_distrib := fun a b c => Fin.ext (by
      change (a.1 * ((b.1 + c.1) % p)) % p = ((a.1 * b.1) % p + (a.1 * c.1) % p) % p
      rw [Nat.mul_mod_mod, Nat.mul_add, Nat.add_mod_mod, Nat.mod_add_mod])
    mul_inv := fun a ha => by
      split
      · next heq => exact False.elim (ha heq)
      · next hne => exact finInvOfInj_right (mulFn a) (hmul_inj a hne) ⟨1, h1_lt⟩ }

/-- Any prime-exponent `AbGroup` on `α` is automatically a `FinVecSpace (finFieldPrime p hp)`! -/
theorem finVecSpace_of_prime_exp {p : Nat} (hp : IsPrime p) {α : Type} (G : AbGroup α)
    (hExp : ∀ x : α, nsmul G p x = G.zero) :
    FinVecSpace (finFieldPrime p hp) G (fun c v => nsmul G c.1 v) := by
  have hnsmul_mod : ∀ (k : Nat) (v : α), nsmul G (k % p) v = nsmul G k v := fun k v => by
    have hmul : ∀ q : Nat, nsmul G (p * q) v = G.zero := fun q => by
      induction q with
      | zero => rw [Nat.mul_zero]; rfl
      | succ q ih => rw [Nat.mul_succ, nsmul_add_nat, ih, hExp, G.add_zero]
    have hd : p * (k / p) + k % p = k := Nat.div_add_mod k p
    have h1 := congrArg (fun t => nsmul G t v) hd
    rw [nsmul_add_nat, hmul, G.zero_add] at h1
    exact h1
  have hnsmul_mul : ∀ (a b : Nat) (v : α), nsmul G (a * b) v = nsmul G a (nsmul G b v) := fun a b v => by
    induction a with
    | zero => rw [Nat.zero_mul]; rfl
    | succ a ih =>
      rw [Nat.succ_mul, Nat.add_comm, nsmul_add_nat, ih]; rfl
  refine
    { smul_one := fun v => by change G.add v G.zero = v; exact G.add_zero v
      smul_zero := fun _ => rfl
      smul_add_scalar := fun a b v => by
        change nsmul G ((a.1 + b.1) % p) v = G.add (nsmul G a.1 v) (nsmul G b.1 v)
        rw [hnsmul_mod, nsmul_add_nat]
      smul_add_vec := fun a u v => nsmul_add G a.1 u v
      smul_mul := fun a b v => by
        change nsmul G ((a.1 * b.1) % p) v = nsmul G a.1 (nsmul G b.1 v)
        rw [hnsmul_mod, hnsmul_mul] }

/-! ### Section 1.3: The `M₂(𝔽₂)` Quasigroup Obstruction & Universal `M₂(ℤ)` Single-Axiom Realization -/

/-- `𝔽₂²` on `Fin 4` (`bit0 = v % 2`, `bit1 = v / 2`). -/
private def abF2_2 : AbGroup (Fin 4) where
  zero := ⟨0, by decide⟩
  add u v := ⟨((u.1 % 2 + v.1 % 2) % 2) + 2 * ((u.1 / 2 + v.1 / 2) % 2), by
    have h0 : (u.1 % 2 + v.1 % 2) % 2 ≤ 1 := Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))
    have h1 : (u.1 / 2 + v.1 / 2) % 2 ≤ 1 := Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))
    have h2 : 2 * ((u.1 / 2 + v.1 / 2) % 2) ≤ 2 := Nat.mul_le_mul_left 2 h1
    exact Nat.lt_succ_of_le (Nat.add_le_add h0 h2)⟩
  neg u := u
  sub u v := ⟨((u.1 % 2 + v.1 % 2) % 2) + 2 * ((u.1 / 2 + v.1 / 2) % 2), by
    have h0 : (u.1 % 2 + v.1 % 2) % 2 ≤ 1 := Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))
    have h1 : (u.1 / 2 + v.1 / 2) % 2 ≤ 1 := Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))
    have h2 : 2 * ((u.1 / 2 + v.1 / 2) % 2) ≤ 2 := Nat.mul_le_mul_left 2 h1
    exact Nat.lt_succ_of_le (Nat.add_le_add h0 h2)⟩
  add_assoc := by decide
  add_comm  := by decide
  add_zero  := by decide
  zero_add  := by decide
  add_neg   := by decide
  sub_eq _ _ := rfl

/-- Apply a `2 × 2` matrix over `𝔽₂` (packed as 4 bits `Fin 16`) to `v : Fin 4`. -/
def mat2F2Apply (M : Fin 16) (v : Fin 4) : Fin 4 :=
  let a := M.1 % 2
  let b := (M.1 / 2) % 2
  let c := (M.1 / 4) % 2
  let d := (M.1 / 8) % 2
  let x := v.1 % 2
  let y := v.1 / 2
  ⟨(a * x + b * y) % 2 + 2 * ((c * x + d * y) % 2), by
    have h0 : (a * x + b * y) % 2 ≤ 1 := Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))
    have h1 : (c * x + d * y) % 2 ≤ 1 := Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))
    have h2 : 2 * ((c * x + d * y) % 2) ≤ 2 := Nat.mul_le_mul_left 2 h1
    exact Nat.lt_succ_of_le (Nat.add_le_add h0 h2)⟩

def mat2F2Det (M : Fin 16) : Nat :=
  let a := M.1 % 2; let b := (M.1 / 2) % 2; let c := (M.1 / 4) % 2; let d := (M.1 / 8) % 2
  (a * d + b * c) % 2

private theorem evalMagmaTerm_idemp_const {α : Type} {star : α → α → α} {e : α}
    (he : star e e = e) {m : Nat} :
    ∀ T : MagmaTerm m, evalMagmaTerm star (fun _ => e) T = e
  | .var _     => rfl
  | .mul t₁ t₂ => by
    change star (evalMagmaTerm star (fun _ => e) t₁) (evalMagmaTerm star (fun _ => e) t₂) = e
    rw [evalMagmaTerm_idemp_const he t₁, evalMagmaTerm_idemp_const he t₂, he]

private def findF2Fix (A B : Fin 16) : Fin 4 :=
  if (abF2_2.add (mat2F2Apply A ⟨1, by decide⟩) (mat2F2Apply B ⟨1, by decide⟩)).1 == 1 then ⟨1, by decide⟩
  else if (abF2_2.add (mat2F2Apply A ⟨2, by decide⟩) (mat2F2Apply B ⟨2, by decide⟩)).1 == 2 then ⟨2, by decide⟩
  else ⟨3, by decide⟩

private def isNonCommF2B (A B : Fin 16) : Bool :=
  !((mat2F2Apply A (mat2F2Apply B ⟨1, by decide⟩)).1 == (mat2F2Apply B (mat2F2Apply A ⟨1, by decide⟩)).1) ||
  !((mat2F2Apply A (mat2F2Apply B ⟨2, by decide⟩)).1 == (mat2F2Apply B (mat2F2Apply A ⟨2, by decide⟩)).1) ||
  !((mat2F2Apply A (mat2F2Apply B ⟨3, by decide⟩)).1 == (mat2F2Apply B (mat2F2Apply A ⟨3, by decide⟩)).1)

private def checkPairF2B (A B : Fin 16) : Bool :=
  if (mat2F2Det A == 1) && (mat2F2Det B == 1) && isNonCommF2B A B then
    let v := findF2Fix A B
    !(v.1 == 0) && ((abF2_2.add (mat2F2Apply A v) (mat2F2Apply B v)).1 == v.1)
  else true

private def checkRowF2B (A : Fin 16) : Nat → Bool
  | 0     => true
  | b + 1 => checkPairF2B A ⟨b % 16, Nat.mod_lt _ (by decide)⟩ && checkRowF2B A b

private def checkAllF2B : Nat → Bool
  | 0     => true
  | a + 1 => checkRowF2B ⟨a % 16, Nat.mod_lt _ (by decide)⟩ 16 && checkAllF2B a

private theorem checkRowF2B_sound (A : Fin 16) :
    ∀ (n b : Nat), b < n → checkRowF2B A n = true →
      checkPairF2B A ⟨b % 16, Nat.mod_lt _ (by decide)⟩ = true
  | 0,     _, hb, _  => False.elim (Nat.not_lt_zero _ hb)
  | n + 1, b, hb, hc => by
    unfold checkRowF2B at hc
    cases h1 : checkPairF2B A ⟨n % 16, Nat.mod_lt _ (by decide)⟩ with
    | false => rw [h1] at hc; cases hc
    | true  =>
      rw [h1] at hc
      cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hb) with
      | inl hlt => exact checkRowF2B_sound A n b hlt hc
      | inr heq => rw [heq]; exact h1

private theorem checkAllF2B_sound :
    ∀ (n a : Nat), a < n → checkAllF2B n = true →
      checkRowF2B ⟨a % 16, Nat.mod_lt _ (by decide)⟩ 16 = true
  | 0,     _, ha, _  => False.elim (Nat.not_lt_zero _ ha)
  | n + 1, a, ha, hc => by
    unfold checkAllF2B at hc
    cases h1 : checkRowF2B ⟨n % 16, Nat.mod_lt _ (by decide)⟩ 16 with
    | false => rw [h1] at hc; cases hc
    | true  =>
      rw [h1] at hc
      cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ ha) with
      | inl hlt => exact checkAllF2B_sound n a hlt hc
      | inr heq => rw [heq]; exact h1

/-- **THEOREM 1.3 (`M₂(𝔽₂)` Quasigroup Constant-Term Obstruction — Zero Axioms):**
    For EVERY pair of non-commuting invertible matrices `A, B ∈ GL₂(𝔽₂)`, the affine
    quasigroup `star u v := A u + B v` on `𝔽₂²` has a nonzero idempotent `v ≠ 0` (`v * v = v`),
    and therefore **NO** pure magma term `T` of ANY arity `m` can be constant on `(𝔽₂², star)`! -/
theorem m2_F2_quasigroup_no_constant_term (M₁ M₂ : Fin 16)
    (hGL₁ : mat2F2Det M₁ = 1) (hGL₂ : mat2F2Det M₂ = 1)
    (hNonComm : ∃ v : Fin 4, mat2F2Apply M₁ (mat2F2Apply M₂ v) ≠ mat2F2Apply M₂ (mat2F2Apply M₁ v)) :
    let star : Fin 4 → Fin 4 → Fin 4 := fun u v => abF2_2.add (mat2F2Apply M₁ u) (mat2F2Apply M₂ v)
    (∃ v : Fin 4, v ≠ ⟨0, by decide⟩ ∧ star v v = v) ∧
    (∀ (m : Nat) (T : MagmaTerm m) (c : Fin 4),
      ¬ (∀ env : Fin m → Fin 4, evalMagmaTerm star env T = c)) := by
  have h0Apply : ∀ A : Fin 16, mat2F2Apply A ⟨0, by decide⟩ = ⟨0, by decide⟩ := fun A =>
    Fin.ext (by
      change (A.1 % 2 * (0 % 2) + A.1 / 2 % 2 * (0 / 2)) % 2 +
             2 * ((A.1 / 4 % 2 * (0 % 2) + A.1 / 8 % 2 * (0 / 2)) % 2) = 0
      simp only [Nat.zero_mod, Nat.zero_div, Nat.mul_zero, Nat.add_zero])
  have h0Fix : abF2_2.add (mat2F2Apply M₁ ⟨0, by decide⟩) (mat2F2Apply M₂ ⟨0, by decide⟩) = ⟨0, by decide⟩ := by
    rw [h0Apply, h0Apply]; rfl
  have hNCB : isNonCommF2B M₁ M₂ = true := by
    obtain ⟨v, hv⟩ := hNonComm
    rcases v with ⟨vn, hvn⟩
    cases vn with
    | zero => exact False.elim (hv (by rw [h0Apply, h0Apply, h0Apply]))
    | succ vn =>
      cases vn with
      | zero =>
        have hbf : ((mat2F2Apply M₁ (mat2F2Apply M₂ ⟨1, by decide⟩)).1 == (mat2F2Apply M₂ (mat2F2Apply M₁ ⟨1, by decide⟩)).1) = false := by
          cases hb : ((mat2F2Apply M₁ (mat2F2Apply M₂ ⟨1, by decide⟩)).1 == (mat2F2Apply M₂ (mat2F2Apply M₁ ⟨1, by decide⟩)).1) with
          | false => rfl
          | true => exact False.elim (hv (fin_beq_eq_true hb))
        dsimp only [isNonCommF2B]; rw [hbf]; rfl
      | succ vn =>
        cases vn with
        | zero =>
          have hbf : ((mat2F2Apply M₁ (mat2F2Apply M₂ ⟨2, by decide⟩)).1 == (mat2F2Apply M₂ (mat2F2Apply M₁ ⟨2, by decide⟩)).1) = false := by
            cases hb : ((mat2F2Apply M₁ (mat2F2Apply M₂ ⟨2, by decide⟩)).1 == (mat2F2Apply M₂ (mat2F2Apply M₁ ⟨2, by decide⟩)).1) with
            | false => rfl
            | true => exact False.elim (hv (fin_beq_eq_true hb))
          dsimp only [isNonCommF2B]; rw [hbf]
          cases ((mat2F2Apply M₁ (mat2F2Apply M₂ ⟨1, by decide⟩)).1 == (mat2F2Apply M₂ (mat2F2Apply M₁ ⟨1, by decide⟩)).1) <;> rfl
        | succ vn =>
          cases vn with
          | zero =>
            have hbf : ((mat2F2Apply M₁ (mat2F2Apply M₂ ⟨3, by decide⟩)).1 == (mat2F2Apply M₂ (mat2F2Apply M₁ ⟨3, by decide⟩)).1) = false := by
              cases hb : ((mat2F2Apply M₁ (mat2F2Apply M₂ ⟨3, by decide⟩)).1 == (mat2F2Apply M₂ (mat2F2Apply M₁ ⟨3, by decide⟩)).1) with
              | false => rfl
              | true => exact False.elim (hv (fin_beq_eq_true hb))
            dsimp only [isNonCommF2B]; rw [hbf]
            cases ((mat2F2Apply M₁ (mat2F2Apply M₂ ⟨1, by decide⟩)).1 == (mat2F2Apply M₂ (mat2F2Apply M₁ ⟨1, by decide⟩)).1) <;>
              cases ((mat2F2Apply M₁ (mat2F2Apply M₂ ⟨2, by decide⟩)).1 == (mat2F2Apply M₂ (mat2F2Apply M₁ ⟨2, by decide⟩)).1) <;> rfl
          | succ vn' =>
            exact False.elim (Nat.not_lt_zero vn' (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hvn)))))
  have hCheckAll : checkAllF2B 16 = true := rfl
  have hPair : checkPairF2B M₁ M₂ = true := by
    have hrow := checkAllF2B_sound 16 M₁.1 M₁.2 hCheckAll
    have hM1 : (⟨M₁.1 % 16, Nat.mod_lt _ (by decide)⟩ : Fin 16) = M₁ := Fin.ext (Nat.mod_eq_of_lt M₁.2)
    rw [hM1] at hrow
    have hpair := checkRowF2B_sound M₁ 16 M₂.1 M₂.2 hrow
    have hM2 : (⟨M₂.1 % 16, Nat.mod_lt _ (by decide)⟩ : Fin 16) = M₂ := Fin.ext (Nat.mod_eq_of_lt M₂.2)
    rw [hM2] at hpair
    exact hpair
  dsimp only [checkPairF2B] at hPair
  rw [nat_beq_of_eq hGL₁, nat_beq_of_eq hGL₂, hNCB] at hPair
  let v := findF2Fix M₁ M₂
  have hv0 : v ≠ ⟨0, by decide⟩ := fun heq => by
    have h0 : v.1 = 0 := congrArg Fin.val heq
    have hb : (v.1 == 0) = true := nat_beq_of_eq h0
    change (if true && true && true then !(v.1 == 0) && _ else true) = true at hPair
    rw [hb] at hPair; cases hPair
  have hvfix : abF2_2.add (mat2F2Apply M₁ v) (mat2F2Apply M₂ v) = v := by
    change (if true && true && true then !(v.1 == 0) && ((abF2_2.add (mat2F2Apply M₁ v) (mat2F2Apply M₂ v)).1 == v.1) else true) = true at hPair
    cases hb : ((abF2_2.add (mat2F2Apply M₁ v) (mat2F2Apply M₂ v)).1 == v.1) with
    | true  => exact fin_beq_eq_true hb
    | false =>
      rw [hb] at hPair
      cases hb0 : (v.1 == 0) <;> rw [hb0] at hPair <;> cases hPair
  refine ⟨⟨v, hv0, hvfix⟩, ?_⟩
  intro m T c hconst
  let st : Fin 4 → Fin 4 → Fin 4 := fun u w => abF2_2.add (mat2F2Apply M₁ u) (mat2F2Apply M₂ w)
  have h0 : evalMagmaTerm st (fun _ => ⟨0, by decide⟩) T = ⟨0, by decide⟩ :=
    evalMagmaTerm_idemp_const (star := st) h0Fix T
  have hv : evalMagmaTerm st (fun _ => v) T = v :=
    evalMagmaTerm_idemp_const (star := st) hvfix T
  have heq : v = ⟨0, by decide⟩ := by
    rw [← hv, hconst (fun _ => v), ← hconst (fun _ => ⟨0, by decide⟩), h0]
  exact hv0 heq

/-! #### Universal `M₂(ℤ)` Single-Axiom Realization (All Characteristics, Including Char 0 & Char 2!) -/

/-- Build the folded defect list for `M2ZSingleAxiom` (`A = E₂₁`, `B = E₁₂ - E₂₁`). -/
def m2ZDefect {α : Type} (extraRels : List NCPoly) (star : α → α → α) (w : α) : Defect α :=
  let e := star (star w w) (star w w)
  let R : α → α := fun u => star u e
  let L : α → α := fun v => star e v
  let op : α → α → α := fun a b => star (L a) (star a b)
  let z₀ := op w w
  let dBilin : Defect α :=
    { ι := α × α
      P := fun ab => op (star ab.1 ab.2) (op (R ab.1) (op z₀ (L ab.2)))
      Q := fun _  => op (star e e) (op (R e) (op z₀ (L e)))
      s := (e, e), hs := rfl }
  let dAddR : Defect α :=
    { ι := α × α
      P := fun ab => op (R (op ab.1 ab.2)) (R ab.1)
      Q := fun ab => op (R (op ab.2 ab.2)) (R ab.2)
      s := (w, w), hs := rfl }
  let dAddL : Defect α :=
    { ι := α × α
      P := fun ab => op (L (op ab.1 ab.2)) (L ab.1)
      Q := fun ab => op (L (op ab.2 ab.2)) (L ab.2)
      s := (w, w), hs := rfl }
  let dA2 : Defect α :=
    { ι := α
      P := fun a => R (R a)
      Q := fun _ => R (R z₀)
      s := z₀, hs := rfl }
  let dExtras : List (Defect α) := extraRels.map fun p =>
    { ι := α
      P := fun a => magmaEvalNCPoly op z₀ R L p a
      Q := fun _ => magmaEvalNCPoly op z₀ R L p z₀
      s := z₀, hs := rfl }
  foldDefects op w ([dBilin, dAddR, dAddL, dA2] ++ dExtras)

/-- **THE UNIVERSAL `M₂(ℤ)` SINGLE PURE-MAGMA IDENTITY (ALL CHARACTERISTICS, INCLUDING CHAR 0 & CHAR 2!):**
    Uses `e := (w*w)*(w*w)` and the 3-op subtraction term `op a b := (e * a) * (a * b)`.
    Automatically forces `e = 0`, `A² = 0`, `B² = -I`, `AB + BA = I`, `(A + B)² = 0`,
    and ALL 16 matrix-unit equations of `M₂(ℤ)`! -/
def M2ZSingleAxiom (extraRels : List NCPoly) {α : Type} (star : α → α → α) : Prop :=
  ∀ w : α,
    let e := star (star w w) (star w w)
    let op : α → α → α := fun a b => star (star e a) (star a b)
    let D := m2ZDefect extraRels star w
    MasterAbelianFusionLaw op D.P D.Q

/-- **THEOREM 1.4 (Universal `M₂(ℤ)` Single-Axiom Realization — All Finite & Infinite Sets):**
    For any nonempty magma `(α, star)` and any `extraRels : List NCPoly`,
    `M2ZSingleAxiom extraRels star` holds **if and only if** there exist `G : AbGroup α`
    and additive endomorphisms `A, B` with `star a b = A a + B b`, `A² = 0`, `B² = -I`,
    `AB + BA = I`, and all `extraRels` vanishing! -/
theorem m2Z_universal_single_axiom_realization {α : Type} (w₀ : α)
    (extraRels : List NCPoly) (star : α → α → α) :
    M2ZSingleAxiom extraRels star ↔
    ∃ (G : AbGroup α) (A B : α → α),
      IsAddEndo G A ∧ IsAddEndo G B ∧
      (∀ a b : α, star a b = G.add (A a) (B b)) ∧
      (∀ x : α, A (A x) = G.zero) ∧
      (∀ x : α, B (B x) = G.neg x) ∧
      (∀ x : α, G.add (A (B x)) (B (A x)) = x) ∧
      (∀ p ∈ extraRels, ∀ x : α, evalNCPoly G A B p x = G.zero) := by
  constructor
  · intro hAx
    let e := star (star w₀ w₀) (star w₀ w₀)
    let R : α → α := fun u => star u e
    let L : α → α := fun v => star e v
    let op : α → α → α := fun a b => star (L a) (star a b)
    let D := m2ZDefect extraRels star w₀
    have ⟨hT, hDef⟩ := (master_abelian_fusion op D.P D.Q D.s D.hs).mp (hAx w₀)
    let G := tarskiToAbGroup op w₀ hT
    let z₀ : α := op w₀ w₀
    have hz0 : z₀ = G.zero := rfl
    have hAll := (foldDefects_iff G w₀ _).mp hDef
    have hBilin : ∀ a b : α, G.sub (star a b) (G.add (R a) (L b)) = G.sub (star e e) (G.add (R e) (L e)) := by
      have hm := hAll _ (List.Mem.head _)
      intro a b
      have h := hm (a, b)
      change G.sub (star a b) (G.sub (R a) (G.sub G.zero (L b))) =
             G.sub (star e e) (G.sub (R e) (G.sub G.zero (L e))) at h
      rw [G.zero_sub, G.sub_neg, G.zero_sub, G.sub_neg] at h; exact h
    have hAddR : ∀ a b : α, G.sub (R (G.sub a b)) (R a) = G.sub (R (G.sub b b)) (R b) := by
      have hm := hAll _ (List.Mem.tail _ (List.Mem.head _))
      intro a b; exact hm (a, b)
    have hAddL : ∀ a b : α, G.sub (L (G.sub a b)) (L a) = G.sub (L (G.sub b b)) (L b) := by
      have hm := hAll _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
      intro a b; exact hm (a, b)
    have hA2Raw : ∀ a : α, R (R a) = R (R G.zero) := by
      have hm := hAll _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))
      exact hm
    let A₀ : α → α := fun u => G.sub (R u) (R G.zero)
    let B₀ : α → α := fun v => G.sub (L v) (L G.zero)
    have hA₀ : IsAddEndo G A₀ := isAddEndo_of_sub_def G R hAddR
    have hB₀ : IsAddEndo G B₀ := isAddEndo_of_sub_def G L hAddL
    have hR_eq : ∀ u : α, R u = G.add (A₀ u) (R G.zero) := fun u => (G.sub_add_cancel (R u) (R G.zero)).symm
    have hL_eq : ∀ v : α, L v = G.add (B₀ v) (L G.zero) := fun v => (G.sub_add_cancel (L v) (L G.zero)).symm
    let k := G.sub (star e e) (G.add (R e) (L e))
    let c := G.add (G.add (R G.zero) (L G.zero)) k
    have hStarAff : ∀ a b : α, star a b = G.add (G.add (A₀ a) (B₀ b)) c := fun a b => by
      have h1 := congrArg (fun t => G.add t (G.add (R a) (L b))) (hBilin a b)
      rw [G.sub_add_cancel, G.add_comm k] at h1
      rw [h1, hR_eq a, hL_eq b]
      rw [G.add_assoc (A₀ a) (R G.zero), ← G.add_assoc (R G.zero) (B₀ b),
          G.add_comm (R G.zero) (B₀ b), G.add_assoc (B₀ b) (R G.zero),
          ← G.add_assoc (A₀ a) (B₀ b), G.add_assoc (G.add (A₀ a) (B₀ b))]
    -- Extract `A₀² = 0` from `hA2Raw`
    have hA2 : ∀ x : α, A₀ (A₀ x) = G.zero := fun x => by
      have h1 : R (R x) = G.add (A₀ (A₀ x)) (R (R G.zero)) := by
        rw [hR_eq (R x), hR_eq x, hA₀, G.add_assoc (A₀ (A₀ x)), ← hR_eq (R G.zero)]
      have h2 : G.add (A₀ (A₀ x)) (R (R G.zero)) = G.add G.zero (R (R G.zero)) := by
        rw [G.zero_add, ← h1]; exact hA2Raw x
      exact G.add_right_cancel h2
    -- Free extraction of `AB + BA = I` and `B² = -I` from `op a b = star (L a) (star a b)`!
    let c_op := G.add (G.add (A₀ (L G.zero)) (B₀ c)) c
    have hop_exp : ∀ a b : α,
        G.sub a b = G.add (G.add (G.add (A₀ (B₀ a)) (B₀ (A₀ a))) (B₀ (B₀ b))) c_op := fun a b => by
      change op a b = _
      change star (L a) (star a b) = _
      rw [hStarAff (L a) (star a b), hL_eq a, hStarAff a b, hA₀, hB₀, hB₀]
      have hswap : ∀ p q r s : α, G.add (G.add p q) (G.add r s) = G.add (G.add p r) (G.add q s) := fun p q r s => by
        rw [G.add_assoc p q, ← G.add_assoc q r s, G.add_comm q r, G.add_assoc r q s, ← G.add_assoc p r]
      rw [hswap (A₀ (B₀ a)) (A₀ (L G.zero)) (G.add (B₀ (A₀ a)) (B₀ (B₀ b))) (B₀ c),
          ← G.add_assoc (A₀ (B₀ a)) (B₀ (A₀ a)) (B₀ (B₀ b)),
          G.add_assoc (G.add (G.add (A₀ (B₀ a)) (B₀ (A₀ a))) (B₀ (B₀ b)))]
    have hc_op : c_op = G.zero := by
      have h := hop_exp G.zero G.zero
      rw [G.sub_self, hB₀.map_zero, hA₀.map_zero, hB₀.map_zero,
          G.add_zero, G.add_zero, G.zero_add] at h
      exact h.symm
    have hAntiI : ∀ x : α, G.add (A₀ (B₀ x)) (B₀ (A₀ x)) = x := fun x => by
      have h := hop_exp x G.zero
      rw [G.sub_zero, hB₀.map_zero, hB₀.map_zero, G.add_zero, hc_op, G.add_zero] at h
      exact h.symm
    have hB2 : ∀ x : α, B₀ (B₀ x) = G.neg x := fun x => by
      have h := hop_exp G.zero x
      rw [G.zero_sub, hB₀.map_zero, hA₀.map_zero, hB₀.map_zero,
          G.add_zero, G.zero_add, hc_op, G.add_zero] at h
      exact h.symm
    -- Automatic `(A₀ + B₀)² = A₀² + (A₀ B₀ + B₀ A₀) + B₀² = 0 + I - I = 0`!
    have hNilp : ∀ x : α, G.add (A₀ (G.add (A₀ x) (B₀ x))) (B₀ (G.add (A₀ x) (B₀ x))) = G.zero := fun x => by
      rw [hA₀, hB₀, hA2 x, G.zero_add, hB2 x, ← G.add_assoc, hAntiI x, G.add_neg]
    have ⟨hConst_e, hIdemp_e, _, _, _, _, _⟩ :=
      origin_e_automatic_linearity G hA₀ hB₀ c hStarAff hNilp
    have he_idemp : star e e = e := by
      have h := hConst_e w₀
      change e = _ at h
      rw [h]; exact hIdemp_e
    -- 1-line collapse `e = G.zero` from `op e e = (e * e) * (e * e) = e`!
    have he_zero : e = G.zero := by
      have h1 : op e e = G.zero := G.sub_self e
      have h2 : op e e = e := by change star (star e e) (star e e) = e; rw [he_idemp, he_idemp]
      rw [← h2, h1]
    have hR0 : R G.zero = G.zero := by change star G.zero e = G.zero; rw [← he_zero, he_idemp]
    have hL0 : L G.zero = G.zero := by change star e G.zero = G.zero; rw [← he_zero, he_idemp]
    have hc0 : c = G.zero := by
      have h := hStarAff G.zero G.zero
      rw [hA₀.map_zero, hB₀.map_zero, G.add_zero, G.zero_add] at h
      rw [← h, ← he_zero, he_idemp]
    have hRe : ∀ u, R u = A₀ u := fun u => by rw [hR_eq u, hR0, G.add_zero]
    have hLe : ∀ v, L v = B₀ v := fun v => by rw [hL_eq v, hL0, G.add_zero]
    have hStarLin : ∀ a b, star a b = G.add (A₀ a) (B₀ b) := fun a b => by
      rw [hStarAff a b, hc0, G.add_zero]
    have hExtras : ∀ p ∈ extraRels, ∀ x : α, evalNCPoly G A₀ B₀ p x = G.zero := fun p hp x => by
      have hm := hAll _ (lmem_append_right [_, _, _, _] (lmem_map_of_mem _ hp))
      have h := hm x
      change magmaEvalNCPoly op z₀ R L p x = magmaEvalNCPoly op z₀ R L p z₀ at h
      rw [magmaEvalNCPoly_eq_evalNCPoly G (op := op) (fun _ _ => rfl) hz0 hRe hLe p x,
          magmaEvalNCPoly_eq_evalNCPoly G (op := op) (fun _ _ => rfl) hz0 hRe hLe p z₀,
          hz0, evalNCPoly_zero_arg G hA₀ hB₀ p] at h
      exact h
    exact ⟨G, A₀, B₀, hA₀, hB₀, hStarLin, hA2, hB2, hAntiI, hExtras⟩
  · rintro ⟨G, A, B, hA, hB, hStar, hA2, hB2, hAntiI, hExtras⟩
    intro w
    let e := star (star w w) (star w w)
    let R : α → α := fun u => star u e
    let L : α → α := fun v => star e v
    let op : α → α → α := fun a b => star (L a) (star a b)
    have hNilp : ∀ x : α, G.add (A (G.add (A x) (B x))) (B (G.add (A x) (B x))) = G.zero := fun x => by
      rw [hA, hB, hA2 x, G.zero_add, hB2 x, ← G.add_assoc, hAntiI x, G.add_neg]
    have he0 : e = G.zero := by
      change star (star w w) (star w w) = G.zero
      rw [hStar w w, hStar]; exact hNilp w
    have hRe : ∀ u, R u = A u := fun u => by
      change star u e = A u; rw [he0, hStar, hB.map_zero, G.add_zero]
    have hLe : ∀ v, L v = B v := fun v => by
      change star e v = B v; rw [he0, hStar, hA.map_zero, G.zero_add]
    have hSub : ∀ a b, op a b = G.sub a b := fun a b => by
      change star (L a) (star a b) = G.sub a b
      rw [hLe a, hStar (B a) (star a b), hStar a b, hB, ← G.add_assoc, hAntiI a, hB2 b, G.sub_eq]
    have hT : TarskiLaw op := tarskiLaw_congr (fun a b => (hSub a b).symm) (abGroup_to_tarski G)
    let D := m2ZDefect extraRels star w
    refine (master_abelian_fusion op D.P D.Q D.s D.hs).mpr ⟨hT, ?_⟩
    have hz0 : op w w = G.zero := by rw [hSub, G.sub_self]
    refine (foldDefects_iff (tarskiToAbGroup op w hT) w _).mpr ?_
    intro d hd
    cases hd with
    | head =>
      rintro ⟨a, b⟩
      change op (star a b) (op (R a) (op (op w w) (L b))) =
             op (star e e) (op (R e) (op (op w w) (L e)))
      rw [hz0, hSub, hSub, hSub, hSub, hSub, hSub, G.zero_sub, G.sub_neg, G.zero_sub, G.sub_neg,
          hRe, hLe, hRe, hLe, hStar a b, hStar e e, G.sub_self, G.sub_self]
    | tail _ hm1 => cases hm1 with
    | head =>
      rintro ⟨a, b⟩
      change op (R (op a b)) (R a) = op (R (op b b)) (R b)
      rw [hSub, hSub, hSub, hSub, hRe, hRe, hRe, hRe, hA.map_sub, hA.map_sub,
          G.sub_self, G.sub_sub, G.add_comm (A b) (A a), ← G.sub_sub, G.sub_self]
    | tail _ hm2 => cases hm2 with
    | head =>
      rintro ⟨a, b⟩
      change op (L (op a b)) (L a) = op (L (op b b)) (L b)
      rw [hSub, hSub, hSub, hSub, hLe, hLe, hLe, hLe, hB.map_sub, hB.map_sub,
          G.sub_self, G.sub_sub, G.add_comm (B b) (B a), ← G.sub_sub, G.sub_self]
    | tail _ hm3 => cases hm3 with
    | head =>
      intro a
      change R (R a) = R (R (op w w))
      rw [hRe, hRe, hRe, hRe, hA2 a, hA2 (op w w)]
    | tail _ hm4 =>
      obtain ⟨p, hp, rfl⟩ := lmem_of_mem_map _ hm4
      intro a
      change magmaEvalNCPoly op (op w w) R L p a = magmaEvalNCPoly op (op w w) R L p (op w w)
      rw [magmaEvalNCPoly_eq_evalNCPoly G hSub hz0 hRe hLe p a,
          magmaEvalNCPoly_eq_evalNCPoly G hSub hz0 hRe hLe p (op w w),
          hz0, hExtras p hp a, evalNCPoly_zero_arg G hA hB p]

/-- **THEOREM 1.5 (Exact `M₂(ℤ)` Matrix-Unit Isomorphism from `A² = 0, B² = -I, AB + BA = I` — Zero Axioms):**
    In ANY model of `M2ZSingleAxiom`, the 4 explicit operators `E₁₁ = BA`, `E₂₂ = AB`,
    `E₂₁ = A`, `E₁₂ = A + B` satisfy ALL 16 matrix-unit multiplication identities
    `E_ij E_kl = δ_jk E_il` AND `E₁₁ + E₂₂ = I`! -/
theorem m2Z_matrix_units_from_AB {α : Type} (G : AbGroup α) {A B : α → α}
    (hA : IsAddEndo G A) (hB : IsAddEndo G B)
    (hA2 : ∀ x, A (A x) = G.zero)
    (hB2 : ∀ x, B (B x) = G.neg x)
    (hAntiI : ∀ x, G.add (A (B x)) (B (A x)) = x) :
    let E11 : α → α := fun x => B (A x)
    let E22 : α → α := fun x => A (B x)
    let E21 : α → α := A
    let E12 : α → α := fun x => G.add (A x) (B x)
    (∀ x, G.add (E11 x) (E22 x) = x) ∧
    (∀ x, E11 (E11 x) = E11 x) ∧ (∀ x, E22 (E22 x) = E22 x) ∧
    (∀ x, E11 (E22 x) = G.zero) ∧ (∀ x, E22 (E11 x) = G.zero) ∧
    (∀ x, E12 (E21 x) = E11 x) ∧ (∀ x, E21 (E12 x) = E22 x) ∧
    (∀ x, E12 (E12 x) = G.zero) ∧ (∀ x, E21 (E21 x) = G.zero) ∧
    (∀ x, E11 (E12 x) = E12 x) ∧ (∀ x, E12 (E22 x) = E12 x) ∧
    (∀ x, E22 (E21 x) = E21 x) ∧ (∀ x, E21 (E11 x) = E21 x) ∧
    (∀ x, E11 (E21 x) = G.zero) ∧ (∀ x, E22 (E12 x) = G.zero) ∧
    (∀ x, E12 (E11 x) = G.zero) ∧ (∀ x, E21 (E22 x) = G.zero) := by
  have hABA : ∀ x, A (B (A x)) = A x := fun x => by
    have h := congrArg A (hAntiI x)
    rw [hA, hA2, G.zero_add] at h; exact h
  have hBAB : ∀ x, B (A (B x)) = G.add (A x) (B x) := fun x => by
    have h := congrArg B (hAntiI x)
    rw [hB, hB2] at h
    have h2 := congrArg (fun t => G.add t (A x)) h
    rw [G.add_assoc, G.add_comm (G.neg (A x)) (A x), G.add_neg, G.add_zero, G.add_comm (B x)] at h2
    exact h2
  have hNilp : ∀ x, G.add (A (G.add (A x) (B x))) (B (G.add (A x) (B x))) = G.zero := fun x => by
    rw [hA, hB, hA2, G.zero_add, hB2, ← G.add_assoc, hAntiI, G.add_neg]
  refine ⟨fun x => by rw [G.add_comm]; exact hAntiI x,
    fun x => by dsimp only; rw [hABA],
    fun x => by dsimp only; rw [hBAB, hA, hA2, G.zero_add],
    fun x => by dsimp only; rw [hA2, hB.map_zero],
    fun x => by dsimp only; rw [hB2, hA.map_neg, hA2, G.neg_zero],
    fun x => by dsimp only; rw [hA2, G.zero_add],
    fun x => by dsimp only; rw [hA, hA2, G.zero_add],
    hNilp,
    hA2,
    fun x => by dsimp only; rw [hA, hA2, G.zero_add, hBAB],
    fun x => by dsimp only; rw [hA2, G.zero_add, hBAB],
    hABA,
    hABA,
    fun x => by dsimp only; rw [hA2, hB.map_zero],
    fun x => by dsimp only; rw [hB, hB2, hA, hABA, hA.map_neg, G.add_neg],
    fun x => by dsimp only; rw [hABA, hB2, G.add_neg],
    fun x => by dsimp only; rw [hA2]⟩

/-- Characteristic-0 `M₂(ℤ)` concrete witness on `ℤ²`. -/
def m2Z_A (v : Int × Int) : Int × Int := (0, v.1)
def m2Z_B (v : Int × Int) : Int × Int := (v.2, -v.1)
def m2Z_star (u v : Int × Int) : Int × Int := abZ2.add (m2Z_A u) (m2Z_B v)

/-- **THEOREM 1.6 (Characteristic-0 `M₂(ℤ)` Witness — Non-Commutative, Non-Medial, Full `M₂(ℤ)` Span):** -/
theorem m2Z_char0_noncomm_nonmedial :
    M2ZSingleAxiom [] m2Z_star ∧
    (m2Z_A (m2Z_B (1, 0)) ≠ m2Z_B (m2Z_A (1, 0))) ∧
    ¬ IsMedial m2Z_star ∧
    (∀ n : Nat, 0 < n → nsmul abZ2 n (1, 0) ≠ (0, 0)) ∧
    (∀ x y : Int,
      m2Z_B (m2Z_A (x, y)) = (x, 0) ∧
      m2Z_A (m2Z_B (x, y)) = (0, y) ∧
      m2Z_A (x, y) = (0, x) ∧
      abZ2.add (m2Z_A (x, y)) (m2Z_B (x, y)) = (y, 0)) := by
  have hA : IsAddEndo abZ2 m2Z_A := fun _ _ => Prod.ext rfl rfl
  have hB : IsAddEndo abZ2 m2Z_B := fun _ _ => Prod.ext rfl Int.neg_add
  refine ⟨?_, by decide, ?_, golden_char0_infinite_order.2.2, ?_⟩
  · apply (m2Z_universal_single_axiom_realization (0, 0) [] m2Z_star).mpr
    refine ⟨abZ2, m2Z_A, m2Z_B, hA, hB, fun _ _ => rfl, ?_, ?_, ?_, fun _ hm => nomatch hm⟩
    · rintro ⟨x, y⟩; rfl
    · rintro ⟨x, y⟩; exact Prod.ext rfl rfl
    · rintro ⟨x, y⟩; exact Prod.ext (Int.zero_add x) (Int.add_zero y)
  · intro hmed
    exact (by decide : m2Z_star (m2Z_star (1, 0) (0, 0)) (m2Z_star (0, 0) (0, 0)) ≠
                       m2Z_star (m2Z_star (1, 0) (0, 0)) (m2Z_star (0, 0) (0, 0)) ∨
                       m2Z_star (m2Z_star (0, 0) (1, 0)) (m2Z_star (0, 0) (0, 0)) ≠
                       m2Z_star (m2Z_star (0, 0) (0, 0)) (m2Z_star (1, 0) (0, 0))).elim
      (fun h => h rfl) (fun h => h (hmed (0, 0) (1, 0) (0, 0) (0, 0)))
  · intro x y
    exact ⟨rfl, rfl, rfl, Prod.ext (Int.zero_add y) (Int.add_right_neg x)⟩

/-- Concrete order-4 `M₂(𝔽₂)` witness (directly beating the `M₂(𝔽₂)` quasigroup obstruction!). -/
def m2F2_A (v : Fin 4) : Fin 4 := mat2F2Apply ⟨4, by decide⟩ v   -- [[0,0],[1,0]] = E₂₁
def m2F2_B (v : Fin 4) : Fin 4 := mat2F2Apply ⟨6, by decide⟩ v   -- [[0,1],[1,0]] = E₁₂ + E₂₁
def m2F2_star (u v : Fin 4) : Fin 4 := abF2_2.add (m2F2_A u) (m2F2_B v)

/-- **THEOREM 1.7 (Order-4 `M₂(𝔽₂)` Single-Axiom Realization — Beating the Quasigroup Obstruction!):** -/
theorem m2_F2_order4_noncomm_nonmedial :
    M2ZSingleAxiom [charPPoly 2] m2F2_star ∧
    (∃ v : Fin 4, m2F2_A (m2F2_B v) ≠ m2F2_B (m2F2_A v)) ∧
    ¬ IsMedial m2F2_star := by
  have hA : IsAddEndo abF2_2 m2F2_A := by unfold IsAddEndo; decide
  have hB : IsAddEndo abF2_2 m2F2_B := by unfold IsAddEndo; decide
  refine ⟨?_, ⟨⟨1, by decide⟩, by decide⟩, ?_⟩
  · apply (m2Z_universal_single_axiom_realization ⟨0, by decide⟩ [charPPoly 2] m2F2_star).mpr
    refine ⟨abF2_2, m2F2_A, m2F2_B, hA, hB, fun _ _ => rfl, by decide, by decide, by decide, ?_⟩
    intro p hp x
    cases hp with
    | head => revert x; decide
    | tail _ h => cases h
  · intro hmed
    exact (by decide : m2F2_star (m2F2_star ⟨0, by decide⟩ ⟨1, by decide⟩) (m2F2_star ⟨0, by decide⟩ ⟨0, by decide⟩) ≠
                       m2F2_star (m2F2_star ⟨0, by decide⟩ ⟨0, by decide⟩) (m2F2_star ⟨1, by decide⟩ ⟨0, by decide⟩))
      (hmed ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩)

/-! ### Section 1.4: Universal `M_n(ℤ)` Single-Axiom Realization for EVERY `n ≥ 3` (and Unified ALL `n ≥ 2`) -/

/-- Monomial `A^k` as an `NCWord`. -/
def wordA : Nat → NCWord
  | 0     => []
  | k + 1 => false :: wordA k

private theorem evalNCWord_wordA {α : Type} (A B : α → α) :
    ∀ (k : Nat) (x : α), evalNCWord A B (wordA k) x = iter A k x
  | 0,     _ => rfl
  | k + 1, x => by
    change A (evalNCWord A B (wordA k) x) = A (iter A k x)
    rw [evalNCWord_wordA A B k x]

/-- `A^n - I` as an `NCPoly`. -/
def polyAnSubI (n : Nat) : NCPoly := [(1, wordA n), (-1, [])]

/-- `N A^k N` where `N = A + B` expanded directly as a 4-term `NCPoly`. -/
def polyNAkN (k : Nat) : NCPoly :=
  [ (1, false :: (wordA k ++ [false])),
    (1, false :: (wordA k ++ [true])),
    (1, true  :: (wordA k ++ [false])),
    (1, true  :: (wordA k ++ [true])) ]

/-- `N A N - N` as an `NCPoly`. -/
def polyNANSubN : NCPoly := polyNAkN 1 ++ [(-1, [false]), (-1, [true])]

/-- Matrix unit polynomial `E_{i, j} := A^i (A + B) A^{n + 1 - j}` as a 2-term `NCPoly`. -/
def polyEij (n i j : Nat) : NCPoly :=
  [ (1, wordA i ++ (false :: wordA (n + 1 - j))),
    (1, wordA i ++ (true  :: wordA (n + 1 - j))) ]

/-- Sum `∑_{i=0}^{k-1} E_{i, i}` as an `NCPoly`. -/
def polySumEiiAux (n : Nat) : Nat → NCPoly
  | 0     => []
  | k + 1 => polySumEiiAux n k ++ polyEij n k k

/-- `(∑_{i=0}^{n-1} E_{i, i}) - I` as an `NCPoly`. -/
def polySumEiiSubI (n : Nat) : NCPoly := polySumEiiAux n n ++ [(-1, [])]

/-- List of all `k < n` with `k ≠ 1`, built structurally. -/
private def natListSkip1 : Nat → List Nat
  | 0     => []
  | k + 1 => if k == 1 then natListSkip1 k else k :: natListSkip1 k

private theorem mem_natListSkip1_iff : ∀ {n k : Nat}, k ∈ natListSkip1 n ↔ k < n ∧ k ≠ 1
  | 0, k => Iff.intro (fun h => nomatch h) (fun ⟨hlt, _⟩ => False.elim (Nat.not_lt_zero k hlt))
  | n + 1, k => by
    unfold natListSkip1
    cases h1 : (n == 1) with
    | true =>
      rw [ite_bool_true]
      have hn1 : n = 1 := nat_beq_eq_true h1
      constructor
      · intro hm
        obtain ⟨hlt, hne⟩ := mem_natListSkip1_iff.mp hm
        exact ⟨Nat.lt_trans hlt (Nat.lt_succ_self n), hne⟩
      · rintro ⟨hlt, hne⟩
        cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hlt) with
        | inl hlt' => exact mem_natListSkip1_iff.mpr ⟨hlt', hne⟩
        | inr heq  => exact False.elim (hne (heq.trans hn1))
    | false =>
      rw [ite_bool_false]
      constructor
      · intro hm
        cases hm with
        | head => exact ⟨Nat.lt_succ_self n, fun heq => Bool.noConfusion (h1.symm.trans (nat_beq_of_eq heq))⟩
        | tail _ h =>
          obtain ⟨hlt, hne⟩ := mem_natListSkip1_iff.mp h
          exact ⟨Nat.lt_trans hlt (Nat.lt_succ_self n), hne⟩
      · rintro ⟨hlt, hne⟩
        cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hlt) with
        | inl hlt' => exact .tail _ (mem_natListSkip1_iff.mpr ⟨hlt', hne⟩)
        | inr heq  => rw [heq]; exact .head _

/-- Core non-commutative defining relations for `M_n(ℤ)` (`n ≥ 3`). -/
def mnZCoreRels (n : Nat) : List NCPoly :=
  [polyAnSubI n, polyNANSubN, polySumEiiSubI n] ++ (natListSkip1 n).map polyNAkN

private theorem zsmul_one_eq {α : Type} (G : AbGroup α) (x : α) : zsmul G 1 x = x := by
  change G.add x G.zero = x; exact G.add_zero x

private theorem zsmul_neg_one_eq {α : Type} (G : AbGroup α) (x : α) : zsmul G (-1) x = G.neg x := by
  change G.neg (G.add x G.zero) = G.neg x; rw [G.add_zero]

private theorem evalNCPoly_AnSubI {α : Type} (G : AbGroup α) (A B : α → α) (n : Nat) (x : α) :
    evalNCPoly G A B (polyAnSubI n) x = G.sub (iter A n x) x := by
  change G.add (zsmul G 1 (evalNCWord A B (wordA n) x)) (G.add (zsmul G (-1) x) G.zero) = G.sub (iter A n x) x
  rw [zsmul_one_eq, zsmul_neg_one_eq, evalNCWord_wordA, G.add_zero, G.sub_eq]

private theorem evalNCPoly_NAkN {α : Type} (G : AbGroup α) {A B : α → α}
    (hA : IsAddEndo G A) (hB : IsAddEndo G B) (k : Nat) (x : α) :
    evalNCPoly G A B (polyNAkN k) x =
    G.add (A (iter A k (G.add (A x) (B x)))) (B (iter A k (G.add (A x) (B x)))) := by
  have h1 : ∀ c : Bool, evalNCWord A B (false :: (wordA k ++ [c])) x = A (iter A k (evalNCWord A B [c] x)) := fun c => by
    change A (evalNCWord A B (wordA k ++ [c]) x) = _
    rw [evalNCWord_append, evalNCWord_wordA]
  have h2 : ∀ c : Bool, evalNCWord A B (true :: (wordA k ++ [c])) x = B (iter A k (evalNCWord A B [c] x)) := fun c => by
    change B (evalNCWord A B (wordA k ++ [c]) x) = _
    rw [evalNCWord_append, evalNCWord_wordA]
  change G.add (zsmul G 1 (evalNCWord A B (false :: (wordA k ++ [false])) x))
        (G.add (zsmul G 1 (evalNCWord A B (false :: (wordA k ++ [true])) x))
        (G.add (zsmul G 1 (evalNCWord A B (true  :: (wordA k ++ [false])) x))
        (G.add (zsmul G 1 (evalNCWord A B (true  :: (wordA k ++ [true])) x)) G.zero))) = _
  simp only [zsmul_one_eq, G.add_zero, h1, h2]
  change G.add (A (iter A k (A x))) (G.add (A (iter A k (B x)))
        (G.add (B (iter A k (A x))) (B (iter A k (B x))))) = _
  rw [← G.add_assoc (A (iter A k (A x))), ← hA, ← iter_endo G hA k, ← hB, ← iter_endo G hA k]

private theorem evalNCPoly_Eij {α : Type} (G : AbGroup α) {A B : α → α}
    (hA : IsAddEndo G A) (n i j : Nat) (x : α) :
    evalNCPoly G A B (polyEij n i j) x =
    iter A i (G.add (A (iter A (n + 1 - j) x)) (B (iter A (n + 1 - j) x))) := by
  change G.add (zsmul G 1 (evalNCWord A B (wordA i ++ (false :: wordA (n + 1 - j))) x))
        (G.add (zsmul G 1 (evalNCWord A B (wordA i ++ (true  :: wordA (n + 1 - j))) x)) G.zero) = _
  rw [zsmul_one_eq, zsmul_one_eq, G.add_zero, evalNCWord_append, evalNCWord_append,
      evalNCWord_wordA, evalNCWord_wordA]
  change G.add (iter A i (A (evalNCWord A B (wordA (n + 1 - j)) x)))
               (iter A i (B (evalNCWord A B (wordA (n + 1 - j)) x))) = _
  rw [evalNCWord_wordA, ← iter_endo G hA i]

/-- Direct Abelian sum `∑_{i=0}^{k-1} f i`. -/
def sumFinG {α : Type} (G : AbGroup α) (f : Nat → α) : Nat → α
  | 0     => G.zero
  | k + 1 => G.add (sumFinG G f k) (f k)

private theorem sumFinG_zero {α : Type} (G : AbGroup α) {f : Nat → α}
    (hf : ∀ i, f i = G.zero) : ∀ k : Nat, sumFinG G f k = G.zero
  | 0     => rfl
  | k + 1 => by change G.add (sumFinG G f k) (f k) = G.zero; rw [sumFinG_zero G hf k, hf k, G.add_zero]

private theorem sumFinG_congr {α : Type} (G : AbGroup α) {f g : Nat → α} :
    ∀ (k : Nat), (∀ i, i < k → f i = g i) → sumFinG G f k = sumFinG G g k
  | 0,     _ => rfl
  | k + 1, h => by
    change G.add (sumFinG G f k) (f k) = G.add (sumFinG G g k) (g k)
    rw [sumFinG_congr G k (fun i hi => h i (Nat.lt_trans hi (Nat.lt_succ_self k))), h k (Nat.lt_succ_self k)]

private theorem sumFinG_add {α : Type} (G : AbGroup α) (f g : Nat → α) :
    ∀ k : Nat, sumFinG G (fun i => G.add (f i) (g i)) k = G.add (sumFinG G f k) (sumFinG G g k)
  | 0     => (G.add_zero G.zero).symm
  | k + 1 => by
    change G.add (sumFinG G (fun i => G.add (f i) (g i)) k) (G.add (f k) (g k)) =
           G.add (G.add (sumFinG G f k) (f k)) (G.add (sumFinG G g k) (g k))
    rw [sumFinG_add G f g k]
    rw [G.add_assoc (sumFinG G f k), ← G.add_assoc (sumFinG G g k) (f k),
        G.add_comm (sumFinG G g k) (f k), G.add_assoc (f k), ← G.add_assoc (sumFinG G f k)]

private theorem sumFinG_endo {α : Type} (G : AbGroup α) {T : α → α} (hT : IsAddEndo G T)
    (f : Nat → α) : ∀ k : Nat, T (sumFinG G f k) = sumFinG G (fun i => T (f i)) k
  | 0     => hT.map_zero
  | k + 1 => by
    change T (G.add (sumFinG G f k) (f k)) = G.add (sumFinG G (fun i => T (f i)) k) (T (f k))
    rw [hT, sumFinG_endo G hT f k]

private theorem sumFinG_single {α : Type} (G : AbGroup α) (f : Nat → α) :
    ∀ (k j : Nat), j < k → (∀ i, i < k → i ≠ j → f i = G.zero) → sumFinG G f k = f j
  | 0,     j, hj, _ => False.elim (Nat.not_lt_zero j hj)
  | k + 1, j, hj, h => by
    change G.add (sumFinG G f k) (f k) = f j
    cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with
    | inl hlt =>
      rw [h k (Nat.lt_succ_self k) (Nat.ne_of_gt hlt), G.add_zero]
      exact sumFinG_single G f k j hlt (fun i hi hne => h i (Nat.lt_trans hi (Nat.lt_succ_self k)) hne)
    | inr heq =>
      have hz : sumFinG G f k = G.zero := by
        rw [sumFinG_congr G k (f := f) (g := fun _ => G.zero)
              (fun i hi => h i (Nat.lt_trans hi (Nat.lt_succ_self k)) (by rw [heq]; exact Nat.ne_of_lt hi))]
        exact sumFinG_zero G (fun _ => rfl) k
      rw [hz, G.zero_add, heq]

private theorem evalNCPoly_sumEiiAux {α : Type} (G : AbGroup α) {A B : α → α}
    (hA : IsAddEndo G A) (n : Nat) :
    ∀ (k : Nat) (x : α),
      evalNCPoly G A B (polySumEiiAux n k) x =
      sumFinG G (fun i => iter A i (G.add (A (iter A (n + 1 - i) x)) (B (iter A (n + 1 - i) x)))) k
  | 0,     _ => rfl
  | k + 1, x => by
    change evalNCPoly G A B (ncPolyAdd (polySumEiiAux n k) (polyEij n k k)) x = _
    rw [evalNCPoly_add, evalNCPoly_sumEiiAux G hA n k x, evalNCPoly_Eij G hA n k k x]; rfl

/-- Closed-form pure-magma subtraction term for `M_n(ℤ)` (`n ≥ 3`). -/
def mnZOp {α : Type} (n : Nat) (star : α → α → α) (w : α) (a b : α) : α :=
  let e := star (star w w) (star w w)
  let R : α → α := fun u => star u e
  let L : α → α := fun v => star e v
  let x1 := iter R (n - 1) b
  let x2 := star x1 x1
  let x3 := iter R (n - 2) (L x2)
  star (iter R (n - 1) a) (iter R (n - 1) (star x1 x3))

/-- Build the folded defect list for `MnZSingleAxiom n extraRels` (`n ≥ 3`). -/
def mnZDefect {α : Type} (n : Nat) (extraRels : List NCPoly) (star : α → α → α) (w : α) : Defect α :=
  let e := star (star w w) (star w w)
  let R : α → α := fun u => star u e
  let L : α → α := fun v => star e v
  let op := mnZOp n star w
  let z₀ := op w w
  let S : α → α := fun u => op (R u) (op z₀ (L u))
  let dBilin : Defect α :=
    { ι := α × α
      P := fun ab => op (star ab.1 ab.2) (op (R ab.1) (op z₀ (L ab.2)))
      Q := fun _  => op (star e e) (op (R e) (op z₀ (L e)))
      s := (e, e), hs := rfl }
  let dAddR : Defect α :=
    { ι := α × α
      P := fun ab => op (R (op ab.1 ab.2)) (R ab.1)
      Q := fun ab => op (R (op ab.2 ab.2)) (R ab.2)
      s := (w, w), hs := rfl }
  let dAddL : Defect α :=
    { ι := α × α
      P := fun ab => op (L (op ab.1 ab.2)) (L ab.1)
      Q := fun ab => op (L (op ab.2 ab.2)) (L ab.2)
      s := (w, w), hs := rfl }
  let dNilp : Defect α :=
    { ι := α
      P := fun a => S (S a)
      Q := fun _ => S (S z₀)
      s := z₀, hs := rfl }
  let dRels : List (Defect α) := (mnZCoreRels n ++ extraRels).map fun p =>
    { ι := α
      P := fun a => magmaEvalNCPoly op z₀ R L p a
      Q := fun _ => magmaEvalNCPoly op z₀ R L p z₀
      s := z₀, hs := rfl }
  foldDefects op w ([dBilin, dAddR, dAddL, dNilp] ++ dRels)

/-- **THE UNIVERSAL `M_n(ℤ)` SINGLE PURE-MAGMA IDENTITY (EVERY `n ≥ 3`, ALL CHARACTERISTICS!):** -/
def MnZSingleAxiom (n : Nat) (extraRels : List NCPoly) {α : Type} (star : α → α → α) : Prop :=
  ∀ w : α,
    let op := mnZOp n star w
    let D := mnZDefect n extraRels star w
    MasterAbelianFusionLaw op D.P D.Q

/-- Core matrix-unit structure for `M_n(ℤ)` (`n ≥ 3`):
    `A^n = I`, `NAN = N`, `∀ k < n, k ≠ 1 → N A^k N = 0`, `∑_{i<n} E_{i,i} = I`. -/
def IsMnZOps {α : Type} (n : Nat) (G : AbGroup α) (A B : α → α) : Prop :=
  let N : α → α := fun u => G.add (A u) (B u)
  (∀ x, iter A n x = x) ∧
  (∀ x, N (A (N x)) = N x) ∧
  (∀ k, k < n → k ≠ 1 → ∀ x, N (iter A k (N x)) = G.zero) ∧
  (∀ x, sumFinG G (fun i => iter A i (N (iter A (n + 1 - i) x))) n = x)

/-- **THEOREM 1.8 (Universal `M_n(ℤ)` Single-Axiom Realization for ALL `n ≥ 3`):**
    For every `n ≥ 3`, every nonempty set `α`, and every `extraRels : List NCPoly`,
    `MnZSingleAxiom n extraRels star` holds **if and only if** there exist `G : AbGroup α`
    and additive endomorphisms `A, B` with `star a b = A a + B b`, `IsMnZOps n G A B`,
    and all `extraRels` vanishing! -/
theorem mnZ_universal_single_axiom_realization {α : Type} (w₀ : α)
    {n : Nat} (hn : 3 ≤ n) (extraRels : List NCPoly) (star : α → α → α) :
    MnZSingleAxiom n extraRels star ↔
    ∃ (G : AbGroup α) (A B : α → α),
      IsAddEndo G A ∧ IsAddEndo G B ∧
      (∀ a b : α, star a b = G.add (A a) (B b)) ∧
      IsMnZOps n G A B ∧
      (∀ p ∈ extraRels, ∀ x : α, evalNCPoly G A B p x = G.zero) := by
  have hn1 : (n - 1) + 1 = n := Nat.sub_add_cancel (Nat.le_trans (by decide : 1 ≤ 3) hn)
  have hn2 : (n - 2) + 1 = n - 1 := by
    have h2 : 2 ≤ n := Nat.le_trans (by decide : 2 ≤ 3) hn
    have h3 : (n - 2) + 2 = n := Nat.sub_add_cancel h2
    have h4 : ((n - 2) + 1) + 1 = (n - 1) + 1 := by rw [Nat.add_assoc, h3, hn1]
    exact Nat.succ.inj h4
  have hnm1_lt : n - 1 < n := by rw [← hn1]; exact Nat.lt_succ_self (n - 1)
  have hnm1_ne1 : n - 1 ≠ 1 := by
    intro h
    have h3 : n = 2 := by rw [← hn1, h]
    rw [h3] at hn
    exact (by decide : ¬ (3 ≤ 2)) hn
  constructor
  · intro hAx
    let e := star (star w₀ w₀) (star w₀ w₀)
    let R : α → α := fun u => star u e
    let L : α → α := fun v => star e v
    let op := mnZOp n star w₀
    let D := mnZDefect n extraRels star w₀
    have ⟨hT, hDef⟩ := (master_abelian_fusion op D.P D.Q D.s D.hs).mp (hAx w₀)
    let G := tarskiToAbGroup op w₀ hT
    let z₀ : α := op w₀ w₀
    have hz0 : z₀ = G.zero := rfl
    have hAll := (foldDefects_iff G w₀ _).mp hDef
    have hBilin : ∀ a b : α, G.sub (star a b) (G.add (R a) (L b)) = G.sub (star e e) (G.add (R e) (L e)) := by
      have hm := hAll _ (List.Mem.head _)
      intro a b
      have h := hm (a, b)
      change G.sub (star a b) (G.sub (R a) (G.sub G.zero (L b))) =
             G.sub (star e e) (G.sub (R e) (G.sub G.zero (L e))) at h
      rw [G.zero_sub, G.sub_neg, G.zero_sub, G.sub_neg] at h; exact h
    have hAddR : ∀ a b : α, G.sub (R (G.sub a b)) (R a) = G.sub (R (G.sub b b)) (R b) := by
      have hm := hAll _ (List.Mem.tail _ (List.Mem.head _))
      intro a b; exact hm (a, b)
    have hAddL : ∀ a b : α, G.sub (L (G.sub a b)) (L a) = G.sub (L (G.sub b b)) (L b) := by
      have hm := hAll _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
      intro a b; exact hm (a, b)
    have hNilpRaw : ∀ a : α, G.add (R (G.add (R a) (L a))) (L (G.add (R a) (L a))) =
                             G.add (R (G.add (R G.zero) (L G.zero))) (L (G.add (R G.zero) (L G.zero))) := by
      have hm := hAll _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))
      intro a
      have h := hm a
      change G.sub (R (G.sub (R a) (G.sub G.zero (L a))))
                   (G.sub G.zero (L (G.sub (R a) (G.sub G.zero (L a))))) =
             G.sub (R (G.sub (R G.zero) (G.sub G.zero (L G.zero))))
                   (G.sub G.zero (L (G.sub (R G.zero) (G.sub G.zero (L G.zero))))) at h
      rw [G.zero_sub, G.sub_neg, G.zero_sub, G.sub_neg,
          G.zero_sub, G.sub_neg, G.zero_sub, G.sub_neg] at h
      exact h
    let A₀ : α → α := fun u => G.sub (R u) (R G.zero)
    let B₀ : α → α := fun v => G.sub (L v) (L G.zero)
    have hA₀ : IsAddEndo G A₀ := isAddEndo_of_sub_def G R hAddR
    have hB₀ : IsAddEndo G B₀ := isAddEndo_of_sub_def G L hAddL
    have hR_eq : ∀ u : α, R u = G.add (A₀ u) (R G.zero) := fun u => (G.sub_add_cancel (R u) (R G.zero)).symm
    have hL_eq : ∀ v : α, L v = G.add (B₀ v) (L G.zero) := fun v => (G.sub_add_cancel (L v) (L G.zero)).symm
    let k := G.sub (star e e) (G.add (R e) (L e))
    let c := G.add (G.add (R G.zero) (L G.zero)) k
    have hStarAff : ∀ a b : α, star a b = G.add (G.add (A₀ a) (B₀ b)) c := fun a b => by
      have h1 := congrArg (fun t => G.add t (G.add (R a) (L b))) (hBilin a b)
      rw [G.sub_add_cancel, G.add_comm k] at h1
      rw [h1, hR_eq a, hL_eq b]
      rw [G.add_assoc (A₀ a) (R G.zero), ← G.add_assoc (R G.zero) (B₀ b),
          G.add_comm (R G.zero) (B₀ b), G.add_assoc (B₀ b) (R G.zero),
          ← G.add_assoc (A₀ a) (B₀ b), G.add_assoc (G.add (A₀ a) (B₀ b))]
    -- Extract `(A₀ + B₀)² = 0` from `hNilpRaw`
    have hNilp : ∀ x : α, G.add (A₀ (G.add (A₀ x) (B₀ x))) (B₀ (G.add (A₀ x) (B₀ x))) = G.zero := fun x => by
      let s0 := G.add (R G.zero) (L G.zero)
      let N0 : α → α := fun u => G.add (A₀ u) (B₀ u)
      have hS_eq : ∀ u, G.add (R u) (L u) = G.add (N0 u) s0 := fun u => by
        rw [hR_eq u, hL_eq u]
        rw [G.add_assoc (A₀ u) (R G.zero), ← G.add_assoc (R G.zero) (B₀ u),
            G.add_comm (R G.zero) (B₀ u), G.add_assoc (B₀ u) (R G.zero),
            ← G.add_assoc (A₀ u) (B₀ u)]
      have hN0_endo : IsAddEndo G N0 := fun u v => by
        change G.add (A₀ (G.add u v)) (B₀ (G.add u v)) = _
        rw [hA₀, hB₀, G.add_assoc (A₀ u) (A₀ v), ← G.add_assoc (A₀ v) (B₀ u),
            G.add_comm (A₀ v) (B₀ u), G.add_assoc (B₀ u) (A₀ v), ← G.add_assoc (A₀ u) (B₀ u)]
      have h1 := hNilpRaw x
      rw [hS_eq (G.add (R x) (L x)), hS_eq x, hN0_endo, G.add_assoc (N0 (N0 x))] at h1
      have h2 : G.add (N0 s0) s0 = G.add (R s0) (L s0) := (hS_eq s0).symm
      rw [h2] at h1
      have h3 : G.add (N0 (N0 x)) (G.add (R s0) (L s0)) = G.add G.zero (G.add (R s0) (L s0)) := by
        rw [G.zero_add]; exact h1
      exact G.add_right_cancel h3
    -- Automatic linearity + 1-line collapse `e = G.zero`!
    have ⟨hConst_e, hIdemp_e, _, _, _, _, _⟩ :=
      origin_e_automatic_linearity G hA₀ hB₀ c hStarAff hNilp
    have he_idemp : star e e = e := by
      have h := hConst_e w₀; change e = _ at h; rw [h]; exact hIdemp_e
    have hRe_fix : R e = e := he_idemp
    have hLe_fix : L e = e := he_idemp
    have he_zero : e = G.zero := by
      have h1 : op e e = G.zero := G.sub_self e
      have h2 : op e e = e := by
        change star (iter R (n - 1) e)
                    (iter R (n - 1) (star (iter R (n - 1) e)
                      (iter R (n - 2) (L (star (iter R (n - 1) e) (iter R (n - 1) e)))))) = e
        rw [iter_fix hRe_fix, he_idemp, hLe_fix, iter_fix hRe_fix, he_idemp, iter_fix hRe_fix, he_idemp]
      rw [← h2, h1]
    have hR0 : R G.zero = G.zero := by change star G.zero e = G.zero; rw [← he_zero, he_idemp]
    have hL0 : L G.zero = G.zero := by change star e G.zero = G.zero; rw [← he_zero, he_idemp]
    have hc0 : c = G.zero := by
      have h := hStarAff G.zero G.zero
      rw [hA₀.map_zero, hB₀.map_zero, G.add_zero, G.zero_add] at h
      rw [← h, ← he_zero, he_idemp]
    have hRe : ∀ u, R u = A₀ u := fun u => by rw [hR_eq u, hR0, G.add_zero]
    have hLe : ∀ v, L v = B₀ v := fun v => by rw [hL_eq v, hL0, G.add_zero]
    have hStarLin : ∀ a b, star a b = G.add (A₀ a) (B₀ b) := fun a b => by
      rw [hStarAff a b, hc0, G.add_zero]
    -- Extract all `mnZCoreRels n ++ extraRels`
    have hAllRels : ∀ p ∈ mnZCoreRels n ++ extraRels, ∀ x : α, evalNCPoly G A₀ B₀ p x = G.zero := fun p hp x => by
      have hm := hAll _ (lmem_append_right [_, _, _, _] (lmem_map_of_mem _ hp))
      have h := hm x
      change magmaEvalNCPoly op z₀ R L p x = magmaEvalNCPoly op z₀ R L p z₀ at h
      rw [magmaEvalNCPoly_eq_evalNCPoly G (op := op) (fun _ _ => rfl) hz0 hRe hLe p x,
          magmaEvalNCPoly_eq_evalNCPoly G (op := op) (fun _ _ => rfl) hz0 hRe hLe p z₀,
          hz0, evalNCPoly_zero_arg G hA₀ hB₀ p] at h
      exact h
    have hAn : ∀ x, iter A₀ n x = x := fun x => by
      have h := hAllRels (polyAnSubI n) (lmem_append_left (.head _)) x
      rw [evalNCPoly_AnSubI] at h
      exact (G.sub_eq_zero_iff _ _).mp h
    have hNAN : ∀ x, G.add (A₀ (A₀ (G.add (A₀ x) (B₀ x)))) (B₀ (A₀ (G.add (A₀ x) (B₀ x)))) = G.add (A₀ x) (B₀ x) := fun x => by
      have h := hAllRels polyNANSubN (lmem_append_left (.tail _ (.head _))) x
      change evalNCPoly G A₀ B₀ (ncPolyAdd (polyNAkN 1) [(-1, [false]), (-1, [true])]) x = G.zero at h
      rw [evalNCPoly_add, evalNCPoly_NAkN G hA₀ hB₀ 1 x] at h
      have hneg : evalNCPoly G A₀ B₀ [(-1, [false]), (-1, [true])] x = G.neg (G.add (A₀ x) (B₀ x)) := by
        change G.add (zsmul G (-1) (A₀ x)) (G.add (zsmul G (-1) (B₀ x)) G.zero) = _
        rw [zsmul_neg_one_eq, zsmul_neg_one_eq, G.add_zero, G.neg_add_distrib]
      rw [hneg, ← G.sub_eq] at h
      exact (G.sub_eq_zero_iff _ _).mp h
    have hSumEii : ∀ x, sumFinG G (fun i => iter A₀ i (G.add (A₀ (iter A₀ (n + 1 - i) x)) (B₀ (iter A₀ (n + 1 - i) x)))) n = x := fun x => by
      have h := hAllRels (polySumEiiSubI n) (lmem_append_left (.tail _ (.tail _ (.head _)))) x
      change evalNCPoly G A₀ B₀ (ncPolyAdd (polySumEiiAux n n) [(-1, [])]) x = G.zero at h
      rw [evalNCPoly_add, evalNCPoly_sumEiiAux G hA₀ n n x] at h
      have hneg : evalNCPoly G A₀ B₀ [(-1, [])] x = G.neg x := by
        change G.add (zsmul G (-1) x) G.zero = G.neg x; rw [zsmul_neg_one_eq, G.add_zero]
      rw [hneg, ← G.sub_eq] at h
      exact (G.sub_eq_zero_iff _ _).mp h
    have hNAkN : ∀ k, k < n → k ≠ 1 → ∀ x,
        G.add (A₀ (iter A₀ k (G.add (A₀ x) (B₀ x)))) (B₀ (iter A₀ k (G.add (A₀ x) (B₀ x)))) = G.zero := fun k hk hne x => by
      have hm : polyNAkN k ∈ mnZCoreRels n :=
        lmem_append_right [_, _, _] (lmem_map_of_mem polyNAkN (mem_natListSkip1_iff.mpr ⟨hk, hne⟩))
      have h := hAllRels (polyNAkN k) (lmem_append_left hm) x
      rw [evalNCPoly_NAkN G hA₀ hB₀ k x] at h
      exact h
    have hExtras : ∀ p ∈ extraRels, ∀ x, evalNCPoly G A₀ B₀ p x = G.zero := fun p hp x =>
      hAllRels p (lmem_append_right _ hp) x
    exact ⟨G, A₀, B₀, hA₀, hB₀, hStarLin, ⟨hAn, hNAN, hNAkN, hSumEii⟩, hExtras⟩
  · rintro ⟨G, A, B, hA, hB, hStar, ⟨hAn, hNAN, hNAkN, hSumEii⟩, hExtras⟩
    intro w
    let N : α → α := fun u => G.add (A u) (B u)
    have hN_endo : IsAddEndo G N := fun u v => by
      change G.add (A (G.add u v)) (B (G.add u v)) = _
      rw [hA, hB, G.add_assoc (A u) (A v), ← G.add_assoc (A v) (B u),
          G.add_comm (A v) (B u), G.add_assoc (B u) (A v), ← G.add_assoc (A u) (B u)]
    have hN2 : ∀ x, N (N x) = G.zero := hNAkN 0 (Nat.lt_of_lt_of_le (by decide : 0 < 3) hn) (by decide)
    have hN_nm1_N : ∀ x, N (iter A (n - 1) (N x)) = G.zero := hNAkN (n - 1) hnm1_lt hnm1_ne1
    have hB_eq : ∀ u, B u = G.sub (N u) (A u) := fun u => by
      change B u = G.sub (G.add (A u) (B u)) (A u)
      rw [G.add_comm (A u) (B u), G.add_sub_cancel]
    let e := star (star w w) (star w w)
    let R : α → α := fun u => star u e
    let L : α → α := fun v => star e v
    let op := mnZOp n star w
    have he0 : e = G.zero := by
      change star (star w w) (star w w) = G.zero
      rw [hStar w w, hStar]; exact hN2 w
    have hRe : ∀ u, R u = A u := fun u => by
      change star u e = A u; rw [he0, hStar, hB.map_zero, G.add_zero]
    have hLe : ∀ v, L v = B v := fun v => by
      change star e v = B v; rw [he0, hStar, hA.map_zero, G.zero_add]
    have hIterR : ∀ (k : Nat) (u : α), iter R k u = iter A k u := fun k u => by
      induction k with
      | zero => rfl
      | succ k ih => change R (iter R k u) = A (iter A k u); rw [ih, hRe]
    have hAn_step : ∀ u, A (iter A (n - 1) u) = u := fun u => by
      have h : iter A ((n - 1) + 1) u = u := by rw [hn1]; exact hAn u
      rw [Nat.add_comm, iter_add_step] at h; exact h
    have hAn2_step : ∀ u, iter A (n - 2) (A u) = iter A (n - 1) u := fun u => by
      have h := iter_add_step A (n - 2) 1 u
      rw [hn2] at h; exact h.symm
    -- Prove `op a b = G.sub a b`!
    have hSub : ∀ a b, op a b = G.sub a b := fun a b => by
      change star (iter R (n - 1) a)
                  (iter R (n - 1) (star (iter R (n - 1) b)
                    (iter R (n - 2) (L (star (iter R (n - 1) b) (iter R (n - 1) b)))))) = G.sub a b
      simp only [hIterR, hLe]
      let x1 := iter A (n - 1) b
      let x2 := N x1
      have hstar_x1 : star x1 x1 = x2 := hStar x1 x1
      rw [hstar_x1]
      have hBx2 : B x2 = G.neg (A x2) := by
        rw [hB_eq x2, hN2 x1, G.zero_sub]
      have hx3 : iter A (n - 2) (B x2) = G.neg (iter A (n - 1) x2) := by
        rw [hBx2, (iter_endo G hA (n - 2)).map_neg, hAn2_step]
      have hBx3 : B (iter A (n - 2) (B x2)) = x2 := by
        rw [hx3, hB.map_neg, hB_eq, hN_nm1_N x1, G.zero_sub, G.neg_neg, hAn_step]
      have hmid : star x1 (iter A (n - 2) (B x2)) = G.add b x2 := by
        rw [hStar, hAn_step b, hBx3]
      rw [hmid, iter_endo G hA (n - 1)]
      have hBwb : B (G.add (iter A (n - 1) b) (iter A (n - 1) x2)) = G.neg b := by
        rw [hB, hB_eq (iter A (n - 1) b), hB_eq (iter A (n - 1) x2),
            hAn_step b, hN_nm1_N x1, hAn_step x2, G.zero_sub]
        change G.add (G.sub x2 b) (G.neg x2) = G.neg b
        rw [G.sub_eq, G.add_comm x2 (G.neg b), G.add_assoc, G.add_neg, G.add_zero]
      rw [hStar, hAn_step a, hBwb, G.sub_eq]
    have hT : TarskiLaw op := tarskiLaw_congr (fun a b => (hSub a b).symm) (abGroup_to_tarski G)
    let D := mnZDefect n extraRels star w
    refine (master_abelian_fusion op D.P D.Q D.s D.hs).mpr ⟨hT, ?_⟩
    have hz0 : op w w = G.zero := by rw [hSub, G.sub_self]
    refine (foldDefects_iff (tarskiToAbGroup op w hT) w _).mpr ?_
    intro d hd
    cases hd with
    | head =>
      rintro ⟨a, b⟩
      change op (star a b) (op (R a) (op (op w w) (L b))) =
             op (star e e) (op (R e) (op (op w w) (L e)))
      rw [hz0, hSub, hSub, hSub, hSub, hSub, hSub, G.zero_sub, G.sub_neg, G.zero_sub, G.sub_neg,
          hRe, hLe, hRe, hLe, hStar a b, hStar e e, G.sub_self, G.sub_self]
    | tail _ hm1 => cases hm1 with
    | head =>
      rintro ⟨a, b⟩
      change op (R (op a b)) (R a) = op (R (op b b)) (R b)
      rw [hSub, hSub, hSub, hSub, hRe, hRe, hRe, hRe, hA.map_sub, hA.map_sub,
          G.sub_self, G.sub_sub, G.add_comm (A b) (A a), ← G.sub_sub, G.sub_self]
    | tail _ hm2 => cases hm2 with
    | head =>
      rintro ⟨a, b⟩
      change op (L (op a b)) (L a) = op (L (op b b)) (L b)
      rw [hSub, hSub, hSub, hSub, hLe, hLe, hLe, hLe, hB.map_sub, hB.map_sub,
          G.sub_self, G.sub_sub, G.add_comm (B b) (B a), ← G.sub_sub, G.sub_self]
    | tail _ hm3 => cases hm3 with
    | head =>
      intro a
      change op (R (op (R a) (op (op w w) (L a)))) (op (op w w) (L (op (R a) (op (op w w) (L a))))) =
             op (R (op (R (op w w)) (op (op w w) (L (op w w)))))
                (op (op w w) (L (op (R (op w w)) (op (op w w) (L (op w w))))))
      rw [hz0, hSub, hSub, hSub, hSub, hSub, hSub, hSub, hSub,
          G.zero_sub, G.sub_neg, G.zero_sub, G.sub_neg, G.zero_sub, G.sub_neg, G.zero_sub, G.sub_neg,
          hRe, hLe, hRe, hLe, hRe, hLe, hRe, hLe]
      change N (N a) = N (N G.zero)
      rw [hN2 a, hN2 G.zero]
    | tail _ hm4 =>
      obtain ⟨p, hp, rfl⟩ := lmem_of_mem_map _ hm4
      intro a
      change magmaEvalNCPoly op (op w w) R L p a = magmaEvalNCPoly op (op w w) R L p (op w w)
      rw [magmaEvalNCPoly_eq_evalNCPoly G hSub hz0 hRe hLe p a,
          magmaEvalNCPoly_eq_evalNCPoly G hSub hz0 hRe hLe p (op w w),
          hz0, evalNCPoly_zero_arg G hA hB p]
      cases lmem_append_iff hp with
      | inr hp_ex => exact hExtras p hp_ex a
      | inl hp_core =>
        cases hp_core with
        | head =>
          rw [evalNCPoly_AnSubI, hAn a, G.sub_self]
        | tail _ hc1 => cases hc1 with
        | head =>
          change evalNCPoly G A B (ncPolyAdd (polyNAkN 1) [(-1, [false]), (-1, [true])]) a = G.zero
          rw [evalNCPoly_add, evalNCPoly_NAkN G hA hB 1 a]
          have hneg : evalNCPoly G A B [(-1, [false]), (-1, [true])] a = G.neg (N a) := by
            change G.add (zsmul G (-1) (A a)) (G.add (zsmul G (-1) (B a)) G.zero) = _
            rw [zsmul_neg_one_eq, zsmul_neg_one_eq, G.add_zero, G.neg_add_distrib]
          rw [hneg, ← G.sub_eq]; exact (G.sub_eq_zero_iff _ _).mpr (hNAN a)
        | tail _ hc2 => cases hc2 with
        | head =>
          change evalNCPoly G A B (ncPolyAdd (polySumEiiAux n n) [(-1, [])]) a = G.zero
          rw [evalNCPoly_add, evalNCPoly_sumEiiAux G hA n n a]
          have hneg : evalNCPoly G A B [(-1, [])] a = G.neg a := by
            change G.add (zsmul G (-1) a) G.zero = G.neg a; rw [zsmul_neg_one_eq, G.add_zero]
          rw [hneg, ← G.sub_eq]; exact (G.sub_eq_zero_iff _ _).mpr (hSumEii a)
        | tail _ hc3 =>
          obtain ⟨k, hk, rfl⟩ := lmem_of_mem_map polyNAkN hc3
          obtain ⟨hk_lt, hk_ne1⟩ := mem_natListSkip1_iff.mp hk
          rw [evalNCPoly_NAkN G hA hB k a]
          exact hNAkN k hk_lt hk_ne1 a

/-- Helper arithmetic lemma: for `j < n`, `k < n`, `n ≥ 2`, `((n + 1 - j) + k) % n = 1 ↔ j = k`. -/
private theorem mod_shift_eq_one_iff {n j k : Nat} (hn : 2 ≤ n) (hj : j < n) (hk : k < n) :
    ((n + 1 - j) + k) % n = 1 ↔ j = k := by
  have hn_pos : 0 < n := Nat.lt_of_lt_of_le (by decide : 0 < 2) hn
  have hj_le : j ≤ n + 1 := Nat.le_of_lt (Nat.lt_trans hj (Nat.lt_succ_self n))
  constructor
  · intro hmod
    cases Nat.lt_or_ge j k with
    | inl hjk =>
      -- `j < k < n`: `(n + 1 - j) + k = n + (1 + k - j)` where `2 ≤ 1 + k - j ≤ n`
      have h1 : (n + 1 - j) + k = n + (1 + (k - j)) := by
        have hs1 : j ≤ k := Nat.le_of_lt hjk
        have hs2 : j + ((n + 1 - j) + k) = j + (n + (1 + (k - j))) := by
          rw [← Nat.add_assoc j (n + 1 - j) k, Nat.add_sub_of_le hj_le]
          calc n + 1 + k = n + (1 + k) := Nat.add_assoc n 1 k
            _ = n + (1 + (j + (k - j))) := by rw [Nat.add_sub_of_le hs1]
            _ = n + (j + (1 + (k - j))) := by rw [← Nat.add_assoc 1 j, Nat.add_comm 1 j, Nat.add_assoc j 1]
            _ = j + (n + (1 + (k - j))) := by rw [← Nat.add_assoc n j, Nat.add_comm n j, Nat.add_assoc j n]
        exact Nat.add_left_cancel hs2
      rw [h1, Nat.add_mod_left] at hmod
      have hkj_ge1 : 1 ≤ k - j := Nat.sub_pos_of_lt hjk
      have hkj_lt : k - j < n := Nat.lt_of_le_of_lt (Nat.sub_le k j) hk
      cases Nat.lt_or_eq_of_le (Nat.succ_le_succ (Nat.le_of_lt_succ (Nat.succ_lt_succ hkj_lt))) with
      | inl hlt =>
        have hlt_n : 1 + (k - j) < n ∨ 1 + (k - j) = n := by
          rw [Nat.add_comm]; exact Nat.lt_or_eq_of_le hkj_lt
        cases hlt_n with
        | inl hlt' =>
          rw [Nat.mod_eq_of_lt hlt'] at hmod
          have h0 : k - j = 0 := Nat.add_left_cancel (hmod.trans (Nat.add_zero 1).symm)
          exact False.elim (Nat.not_lt.mpr (Nat.le_of_eq h0) hkj_ge1)
        | inr heq' =>
          rw [heq', Nat.mod_self] at hmod; exact Nat.noConfusion hmod
      | inr heq =>
        have hlt_n : 1 + (k - j) < n ∨ 1 + (k - j) = n := by
          rw [Nat.add_comm]; exact Nat.lt_or_eq_of_le hkj_lt
        cases hlt_n with
        | inl hlt' =>
          rw [Nat.mod_eq_of_lt hlt'] at hmod
          have h0 : k - j = 0 := Nat.add_left_cancel (hmod.trans (Nat.add_zero 1).symm)
          exact False.elim (Nat.not_lt.mpr (Nat.le_of_eq h0) hkj_ge1)
        | inr heq' =>
          rw [heq', Nat.mod_self] at hmod; exact Nat.noConfusion hmod
    | inr hkj =>
      cases Nat.eq_or_lt_of_le hkj with
      | inl heq => exact heq.symm
      | inr hlt_kj =>
        -- `k < j < n`: `2 ≤ (n + 1 - j) + k ≤ n`
        have hle_n : (n + 1 - j) + k ≤ n := by
          have hs : j + ((n + 1 - j) + k) ≤ j + n := by
            rw [← Nat.add_assoc, Nat.add_sub_of_le hj_le, Nat.add_assoc n 1 k,
                Nat.add_comm 1 k, Nat.add_comm n (k + 1)]
            exact Nat.add_le_add_right hlt_kj n
          exact Nat.le_of_add_le_add_left hs
        have hge2 : 2 ≤ (n + 1 - j) + k := by
          have hs : j + 2 ≤ j + ((n + 1 - j) + k) := by
            rw [← Nat.add_assoc, Nat.add_sub_of_le hj_le]
            exact Nat.le_trans (Nat.succ_le_succ hj) (Nat.le_add_right (n + 1) k)
          exact Nat.le_of_add_le_add_left hs
        cases Nat.lt_or_eq_of_le hle_n with
        | inl hlt' =>
          rw [Nat.mod_eq_of_lt hlt'] at hmod
          rw [hmod] at hge2; exact False.elim ((by decide : ¬ (2 ≤ 1)) hge2)
        | inr heq' =>
          rw [heq', Nat.mod_self] at hmod; exact Nat.noConfusion hmod
  · intro heq
    subst heq
    have h1 : (n + 1 - j) + j = n + 1 := Nat.sub_add_cancel hj_le
    rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (by decide : 1 < 2) hn)]

/-- **THEOREM 1.9 (Exact `M_n(ℤ)` Matrix-Unit Isomorphism — ALL `n⁴` Identities, Zero Axioms!):**
    For EVERY `n ≥ 3` and ANY `IsMnZOps n G A B`, the `n²` operators
    `E i j x := iter A i (N (iter A (n + 1 - j) x))` (`0 ≤ i, j < n`) satisfy:
    1. `E i j (E k l x) = if j = k then E i l x else 0` (ALL `n⁴` matrix-unit laws!),
    2. `∑_{i < n} E i i x = x` (complete Peirce partition of unity!),
    3. `A x = ∑_{i < n} E ((i + 1) % n) i x` and `B x = E 0 1 x - A x` (exact generators!). -/
theorem mnZ_matrix_units_from_AB {α : Type} {n : Nat} (hn : 3 ≤ n)
    (G : AbGroup α) {A B : α → α} (hA : IsAddEndo G A) (hB : IsAddEndo G B)
    (hOps : IsMnZOps n G A B) :
    let N : α → α := fun u => G.add (A u) (B u)
    let E : Nat → Nat → α → α := fun i j x => iter A i (N (iter A (n + 1 - j) x))
    (∀ i j k l : Nat, i < n → j < n → k < n → l < n → ∀ x : α,
      E i j (E k l x) = if j = k then E i l x else G.zero) ∧
    (∀ x : α, sumFinG G (fun i => E i i x) n = x) ∧
    (∀ x : α, A x = sumFinG G (fun i => E ((i + 1) % n) i x) n) ∧
    (∀ x : α, B x = G.sub (E 0 1 x) (A x)) := by
  obtain ⟨hAn, hNAN, hNAkN, hSumEii⟩ := hOps
  let N : α → α := fun u => G.add (A u) (B u)
  let E : Nat → Nat → α → α := fun i j x => iter A i (N (iter A (n + 1 - j) x))
  have hn2 : 2 ≤ n := Nat.le_trans (by decide : 2 ≤ 3) hn
  have hn_pos : 0 < n := Nat.lt_of_lt_of_le (by decide : 0 < 2) hn2
  have hN_endo : IsAddEndo G N := fun u v => by
    change G.add (A (G.add u v)) (B (G.add u v)) = _
    rw [hA, hB, G.add_assoc (A u) (A v), ← G.add_assoc (A v) (B u),
        G.add_comm (A v) (B u), G.add_assoc (B u) (A v), ← G.add_assoc (A u) (B u)]
  have hMul : ∀ i j k l : Nat, i < n → j < n → k < n → l < n → ∀ x : α,
      E i j (E k l x) = if j = k then E i l x else G.zero := fun i j k l _ hj hk _ x => by
    change iter A i (N (iter A (n + 1 - j) (iter A k (N (iter A (n + 1 - l) x))))) = _
    rw [← iter_add_step A (n + 1 - j) k, iter_mod hAn ((n + 1 - j) + k)]
    split
    · next hjk =>
      have hm1 : ((n + 1 - j) + k) % n = 1 := (mod_shift_eq_one_iff hn2 hj hk).mpr hjk
      rw [hm1]
      exact congrArg (iter A i) (hNAN (iter A (n + 1 - l) x))
    · next hjk =>
      have hne1 : ((n + 1 - j) + k) % n ≠ 1 := fun h => hjk ((mod_shift_eq_one_iff hn2 hj hk).mp h)
      have hz : N (iter A (((n + 1 - j) + k) % n) (N (iter A (n + 1 - l) x))) = G.zero :=
        hNAkN _ (Nat.mod_lt _ hn_pos) hne1 _
      rw [hz, iter_zero_of_endo G hA i]
  have hA_rec : ∀ x : α, A x = sumFinG G (fun i => E ((i + 1) % n) i x) n := fun x => by
    have h := congrArg A (hSumEii x)
    rw [sumFinG_endo G hA] at h
    rw [← h]
    refine sumFinG_congr G n (fun i _ => ?_)
    have hm := iter_mod hAn (i + 1) (N (iter A (n + 1 - i) x))
    exact hm
  have hB_rec : ∀ x : α, B x = G.sub (E 0 1 x) (A x) := fun x => by
    have hE01 : E 0 1 x = N x := by
      change N (iter A (n + 1 - 1) x) = N x
      rw [Nat.add_sub_cancel, hAn]
    rw [hE01]
    change B x = G.sub (G.add (A x) (B x)) (A x)
    rw [G.add_comm (A x) (B x), G.add_sub_cancel]
  exact ⟨hMul, hSumEii, hA_rec, hB_rec⟩

/-- **UNIFIED SINGLE PURE-MAGMA IDENTITY FOR ALL `n ≥ 2` (`M_n(ℤ)` and quotients `M_n(ℤ)/I`):**
    Uses `M2ZSingleAxiom` for `n = 2` and `MnZSingleAxiom n` for `n ≥ 3`. -/
def AllMnSingleAxiom (n : Nat) (extraRels : List NCPoly) {α : Type} (star : α → α → α) : Prop :=
  if n == 2 then M2ZSingleAxiom extraRels star else MnZSingleAxiom n extraRels star

/-! #### Characteristic-0 `M_n(ℤ)` Concrete Witness for EVERY `n ≥ 2` (Zero `funext`, Pure Structural `VecZ n`!) -/

/-- Structural length-indexed integer vector `ℤ^n` (zero `funext`, zero `Quot.sound`!). -/
inductive VecZ : Nat → Type where
  | nil  : VecZ 0
  | cons : Int → VecZ n → VecZ (n + 1)

def vecZZero : (n : Nat) → VecZ n
  | 0     => .nil
  | n + 1 => .cons 0 (vecZZero n)

def vecZAdd : {n : Nat} → VecZ n → VecZ n → VecZ n
  | 0,     .nil,        .nil        => .nil
  | _ + 1, .cons a as,  .cons b bs  => .cons (a + b) (vecZAdd as bs)

def vecZNeg : {n : Nat} → VecZ n → VecZ n
  | 0,     .nil       => .nil
  | _ + 1, .cons a as => .cons (-a) (vecZNeg as)

def vecZSub : {n : Nat} → VecZ n → VecZ n → VecZ n
  | 0,     .nil,        .nil        => .nil
  | _ + 1, .cons a as,  .cons b bs  => .cons (a - b) (vecZSub as bs)

def vecZGet : {n : Nat} → VecZ n → Fin n → Int
  | 0,     .nil,       i          => Fin.elim0 i
  | _ + 1, .cons a _,  ⟨0, _⟩     => a
  | _ + 1, .cons _ as, ⟨k + 1, h⟩ => vecZGet as ⟨k, Nat.lt_of_succ_lt_succ h⟩

def vecZOfFn : (n : Nat) → (Fin n → Int) → VecZ n
  | 0,     _ => .nil
  | n + 1, f => .cons (f ⟨0, Nat.zero_lt_succ n⟩)
                      (vecZOfFn n (fun i => f ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩))

private theorem vecZGet_ofFn : ∀ {n : Nat} (f : Fin n → Int) (i : Fin n),
    vecZGet (vecZOfFn n f) i = f i
  | 0,     _, i          => Fin.elim0 i
  | _ + 1, _, ⟨0, _⟩     => rfl
  | _ + 1, f, ⟨k + 1, h⟩ => vecZGet_ofFn (fun i => f ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩) ⟨k, Nat.lt_of_succ_lt_succ h⟩

private theorem vecZ_ext : ∀ {n : Nat} {u v : VecZ n},
    (∀ i : Fin n, vecZGet u i = vecZGet v i) → u = v
  | 0,     .nil,       .nil,       _ => rfl
  | n + 1, .cons a as, .cons b bs, h => by
    have h0 : a = b := h ⟨0, Nat.zero_lt_succ n⟩
    have hs : as = bs := vecZ_ext (fun i => h ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩)
    rw [h0, hs]

private theorem vecZGet_zero : ∀ {n : Nat} (i : Fin n), vecZGet (vecZZero n) i = 0
  | 0,     i          => Fin.elim0 i
  | _ + 1, ⟨0, _⟩     => rfl
  | _ + 1, ⟨k + 1, h⟩ => vecZGet_zero ⟨k, Nat.lt_of_succ_lt_succ h⟩

private theorem vecZGet_add : ∀ {n : Nat} (u v : VecZ n) (i : Fin n),
    vecZGet (vecZAdd u v) i = vecZGet u i + vecZGet v i
  | 0,     .nil,       .nil,       i          => Fin.elim0 i
  | _ + 1, .cons _ _,  .cons _ _,  ⟨0, _⟩     => rfl
  | _ + 1, .cons _ as, .cons _ bs, ⟨k + 1, h⟩ => vecZGet_add as bs ⟨k, Nat.lt_of_succ_lt_succ h⟩

private theorem vecZGet_neg : ∀ {n : Nat} (u : VecZ n) (i : Fin n),
    vecZGet (vecZNeg u) i = -(vecZGet u i)
  | 0,     .nil,       i          => Fin.elim0 i
  | _ + 1, .cons _ _,  ⟨0, _⟩     => rfl
  | _ + 1, .cons _ as, ⟨k + 1, h⟩ => vecZGet_neg as ⟨k, Nat.lt_of_succ_lt_succ h⟩

private theorem vecZGet_sub : ∀ {n : Nat} (u v : VecZ n) (i : Fin n),
    vecZGet (vecZSub u v) i = vecZGet u i - vecZGet v i
  | 0,     .nil,       .nil,       i          => Fin.elim0 i
  | _ + 1, .cons _ _,  .cons _ _,  ⟨0, _⟩     => rfl
  | _ + 1, .cons _ as, .cons _ bs, ⟨k + 1, h⟩ => vecZGet_sub as bs ⟨k, Nat.lt_of_succ_lt_succ h⟩

def abVecZ (n : Nat) : AbGroup (VecZ n) where
  zero := vecZZero n
  add  := vecZAdd
  neg  := vecZNeg
  sub  := vecZSub
  add_assoc a b c := vecZ_ext (fun i => by simp only [vecZGet_add]; exact Int.add_assoc _ _ _)
  add_comm a b    := vecZ_ext (fun i => by simp only [vecZGet_add]; exact Int.add_comm _ _)
  add_zero a      := vecZ_ext (fun i => by simp only [vecZGet_add, vecZGet_zero]; exact Int.add_zero _)
  zero_add a      := vecZ_ext (fun i => by simp only [vecZGet_add, vecZGet_zero]; exact Int.zero_add _)
  add_neg a       := vecZ_ext (fun i => by simp only [vecZGet_add, vecZGet_neg, vecZGet_zero]; exact Int.add_right_neg _)
  sub_eq a b      := vecZ_ext (fun i => by simp only [vecZGet_sub, vecZGet_add, vecZGet_neg]; exact Int.sub_eq_add_neg)

/-- Standard cyclic shift `P : VecZ n → VecZ n` (`(P v)_i = v_{(i + n - 1) % n}`, i.e. `P e_k = e_{(k+1)%n}`). -/
def mnZShift (n : Nat) (hn : 0 < n) (v : VecZ n) : VecZ n :=
  vecZOfFn n (fun i => vecZGet v ⟨(i.1 + n - 1) % n, Nat.mod_lt _ hn⟩)

/-- Standard matrix unit `E_{r, c} : VecZ n → VecZ n` (`(E_{r,c} v)_i = if i = r then v_c else 0`). -/
def mnZStdUnit (n : Nat) (r c : Fin n) (v : VecZ n) : VecZ n :=
  vecZOfFn n (fun i => if i.1 == r.1 then vecZGet v c else 0)

/-- Perturbed opposite shift `B = -P + E_{0, 1}` on `VecZ n` (`n ≥ 3`). -/
def mnZB (n : Nat) (hn : 3 ≤ n) (v : VecZ n) : VecZ n :=
  have hpos : 0 < n := Nat.lt_of_lt_of_le (by decide : 0 < 3) hn
  vecZAdd (vecZNeg (mnZShift n hpos v))
          (mnZStdUnit n ⟨0, hpos⟩ ⟨1, Nat.lt_of_lt_of_le (by decide : 1 < 3) hn⟩ v)

def mnZStar (n : Nat) (hn : 3 ≤ n) (u v : VecZ n) : VecZ n :=
  vecZAdd (mnZShift n (Nat.lt_of_lt_of_le (by decide : 0 < 3) hn) u) (mnZB n hn v)

private theorem vecZGet_iter_shift {n : Nat} (hn : 0 < n) (v : VecZ n) :
    ∀ (k : Nat) (i : Fin n),
      vecZGet (iter (mnZShift n hn) k v) i =
      vecZGet v ⟨(i.1 + (n - 1) * k) % n, Nat.mod_lt _ hn⟩
  | 0, i =>
    congrArg (vecZGet v) (Fin.ext (by
      change i.1 = (i.1 + (n - 1) * 0) % n
      rw [Nat.mul_zero, Nat.add_zero, Nat.mod_eq_of_lt i.2]))
  | k + 1, i => by
    change vecZGet (mnZShift n hn (iter (mnZShift n hn) k v)) i = _
    have hstep : vecZGet (mnZShift n hn (iter (mnZShift n hn) k v)) i =
                 vecZGet (iter (mnZShift n hn) k v) ⟨(i.1 + n - 1) % n, Nat.mod_lt _ hn⟩ :=
      vecZGet_ofFn _ i
    rw [hstep, vecZGet_iter_shift hn v k]
    have h1 : (n - 1) + 1 = n := Nat.sub_add_cancel hn
    have h2 : i.1 + n - 1 = i.1 + (n - 1) := by
      have hs : (i.1 + (n - 1)) + 1 = i.1 + n := by rw [Nat.add_assoc, h1]
      rw [← hs, Nat.add_sub_cancel]
    have hidx : ((i.1 + n - 1) % n + (n - 1) * k) % n = (i.1 + (n - 1) * (k + 1)) % n := by
      rw [h2, Nat.mod_add_mod, Nat.mul_succ, Nat.add_assoc i.1 (n - 1),
          Nat.add_comm (n - 1) ((n - 1) * k)]
    exact congrArg (vecZGet v) (Fin.ext hidx)

/-- **THEOREM 1.10 (Characteristic-0 `M_n(ℤ)` Realization for EVERY `n ≥ 2`!):**
    For EVERY integer `n ≥ 2`, there exists a concrete binary operation on `VecZ n` (`ℤ^n`) that:
    1. Satisfies the single pure-magma identity `AllMnSingleAxiom n []`,
    2. Is **non-commutative** (`A ∘ B ≠ B ∘ A`) and **non-medial**,
    3. Has **characteristic 0** (`∀ k > 0, k • e₀ ≠ 0`),
    4. Spans **ALL `n²` standard matrix units `E_{r, c}` of `M_n(ℤ)`**! -/
theorem all_MnZ_char0_witness {n : Nat} (hn : 2 ≤ n) :
    ∃ (star : VecZ n → VecZ n → VecZ n) (A B : VecZ n → VecZ n),
      AllMnSingleAxiom n [] star ∧
      (∃ v : VecZ n, A (B v) ≠ B (A v)) ∧
      ¬ IsMedial star ∧
      (∀ k : Nat, 0 < k → nsmul (abVecZ n) k (vecZOfFn n (fun i => if i.1 == 0 then 1 else 0)) ≠ vecZZero n) ∧
      (∀ r c : Fin n, ∃ p : NCPoly, ∀ v : VecZ n, evalNCPoly (abVecZ n) A B p v = mnZStdUnit n r c v) := by
  have hpos : 0 < n := Nat.lt_of_lt_of_le (by decide : 0 < 2) hn
  have hchar0 : ∀ k : Nat, 0 < k →
      nsmul (abVecZ n) k (vecZOfFn n (fun i => if i.1 == 0 then 1 else 0)) ≠ vecZZero n := by
    intro k hk heq
    have hget : ∀ (m : Nat) (u : VecZ n) (i : Fin n),
        vecZGet (nsmul (abVecZ n) m u) i = Int.ofNat m * vecZGet u i := by
      intro m u i
      induction m with
      | zero => change vecZGet (vecZZero n) i = 0 * vecZGet u i; rw [vecZGet_zero, Int.zero_mul]
      | succ m ih =>
        change vecZGet (vecZAdd u (nsmul (abVecZ n) m u)) i = Int.ofNat (m + 1) * vecZGet u i
        rw [vecZGet_add, ih]
        change vecZGet u i + Int.ofNat m * vecZGet u i = (Int.ofNat m + 1) * vecZGet u i
        rw [Int.add_mul, Int.one_mul, Int.add_comm]
    have h0 := congrArg (fun u => vecZGet u ⟨0, hpos⟩) heq
    rw [hget, vecZGet_ofFn, vecZGet_zero] at h0
    change Int.ofNat k * 1 = 0 at h0
    rw [Int.mul_one] at h0
    have hk0 : k = 0 := Int.ofNat.inj h0
    rw [hk0] at hk
    exact Nat.not_lt_zero 0 hk
  cases Nat.eq_or_lt_of_le hn with
  | inl hn2 =>
    subst hn2
    let A : VecZ 2 → VecZ 2 := fun v => vecZOfFn 2 (fun i => if i.1 == 1 then vecZGet v ⟨0, by decide⟩ else 0)
    let B : VecZ 2 → VecZ 2 := fun v => vecZOfFn 2 (fun i => if i.1 == 0 then vecZGet v ⟨1, by decide⟩ else -(vecZGet v ⟨0, by decide⟩))
    let star : VecZ 2 → VecZ 2 → VecZ 2 := fun u v => vecZAdd (A u) (B v)
    have hA : IsAddEndo (abVecZ 2) A := fun u v => vecZ_ext (fun i => by
      change vecZGet (A (vecZAdd u v)) i = vecZGet (vecZAdd (A u) (A v)) i
      rw [vecZGet_add]
      dsimp only [A]; rw [vecZGet_ofFn, vecZGet_ofFn, vecZGet_ofFn]
      cases (i.1 == 1) with
      | true => rw [ite_bool_true, ite_bool_true, ite_bool_true, vecZGet_add]
      | false => rw [ite_bool_false, ite_bool_false, ite_bool_false]; rfl)
    have hB : IsAddEndo (abVecZ 2) B := fun u v => vecZ_ext (fun i => by
      change vecZGet (B (vecZAdd u v)) i = vecZGet (vecZAdd (B u) (B v)) i
      rw [vecZGet_add]
      dsimp only [B]; rw [vecZGet_ofFn, vecZGet_ofFn, vecZGet_ofFn]
      cases (i.1 == 0) with
      | true => rw [ite_bool_true, ite_bool_true, ite_bool_true, vecZGet_add]
      | false => rw [ite_bool_false, ite_bool_false, ite_bool_false, vecZGet_add, Int.neg_add])
    have hAx : AllMnSingleAxiom 2 [] star := by
      change M2ZSingleAxiom [] star
      apply (m2Z_universal_single_axiom_realization (vecZZero 2) [] star).mpr
      refine ⟨abVecZ 2, A, B, hA, hB, fun _ _ => rfl, ?_, ?_, ?_, fun _ hm => nomatch hm⟩
      · intro x; cases x with | cons a xs => cases xs with | cons b ys => cases ys with | nil => rfl
      · intro x; cases x with | cons a xs => cases xs with | cons b ys => cases ys with | nil => rfl
      · intro x; cases x with | cons a xs => cases xs with | cons b ys => cases ys with | nil =>
        change VecZ.cons (0 + a) (.cons (b + 0) .nil) = VecZ.cons a (.cons b .nil)
        rw [Int.zero_add, Int.add_zero]
    let e0 : VecZ 2 := .cons 1 (.cons 0 .nil)
    have hNonComm : A (B e0) ≠ B (A e0) := fun h => by
      have h0 := congrArg (fun u => vecZGet u ⟨0, by decide⟩) h
      exact (by decide : (0 : Int) ≠ 1) h0
    have hNonMed : ¬ IsMedial star := fun hmed => by
      have h := hmed (vecZZero 2) e0 (vecZZero 2) (vecZZero 2)
      have h0 := congrArg (fun u => vecZGet u ⟨0, by decide⟩) h
      exact (by decide : (0 : Int) ≠ 1) h0
    have hSpan : ∀ r c : Fin 2, ∃ p : NCPoly, ∀ v : VecZ 2, evalNCPoly (abVecZ 2) A B p v = mnZStdUnit 2 r c v := by
      intro ⟨r, hr⟩ ⟨c, hc⟩
      cases r with
      | zero => cases c with
        | zero =>
          refine ⟨[(1, [true, false])], fun v => ?_⟩
          cases v with | cons a xs => cases xs with | cons b ys => cases ys with | nil =>
          change VecZ.cons ((a + 0) + 0) (.cons ((0 + 0) + 0) .nil) = VecZ.cons a (.cons 0 .nil)
          simp only [Int.add_zero]
        | succ c' => cases c' with
          | zero =>
            refine ⟨[(1, [false]), (1, [true])], fun v => ?_⟩
            cases v with | cons a xs => cases xs with | cons b ys => cases ys with | nil =>
            have h1 : (0 : Int) + (b + 0) = b := by rw [Int.add_zero, Int.zero_add]
            have h2 : a + (-a + 0) = 0 := by rw [Int.add_zero, Int.add_right_neg]
            change VecZ.cons ((0 + 0) + ((b + 0) + 0)) (.cons ((a + 0) + ((-a + 0) + 0)) .nil) = VecZ.cons b (.cons 0 .nil)
            simp only [Int.add_zero, Int.zero_add, Int.add_right_neg]
          | succ m => exact False.elim (Nat.not_lt_zero m (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hc)))
      | succ r' => cases r' with
        | zero => cases c with
          | zero =>
            refine ⟨[(1, [false])], fun v => ?_⟩
            cases v with | cons a xs => cases xs with | cons b ys => cases ys with | nil =>
            change VecZ.cons ((0 + 0) + 0) (.cons ((a + 0) + 0) .nil) = VecZ.cons 0 (.cons a .nil)
            simp only [Int.add_zero]
          | succ c' => cases c' with
            | zero =>
              refine ⟨[(1, [false, true])], fun v => ?_⟩
              cases v with | cons a xs => cases xs with | cons b ys => cases ys with | nil =>
              change VecZ.cons ((0 + 0) + 0) (.cons ((b + 0) + 0) .nil) = VecZ.cons 0 (.cons b .nil)
              simp only [Int.add_zero]
            | succ m => exact False.elim (Nat.not_lt_zero m (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hc)))
        | succ m => exact False.elim (Nat.not_lt_zero m (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hr)))
    exact ⟨star, A, B, hAx, ⟨e0, hNonComm⟩, hNonMed, hchar0, hSpan⟩
  | inr hgt2 =>
    have hn3 : 3 ≤ n := hgt2
    have hne2 : (n == 2) = false := by
      cases h : (n == 2) with
      | false => rfl
      | true =>
        have heq : n = 2 := nat_beq_eq_true h
        rw [heq] at hn3; exact False.elim ((by decide : ¬ (3 ≤ 2)) hn3)
    let A := mnZShift n hpos
    let B := mnZB n hn3
    let star := mnZStar n hn3
    let E01 := mnZStdUnit n ⟨0, hpos⟩ ⟨1, Nat.lt_of_lt_of_le (by decide : 1 < 3) hn3⟩
    have hA : IsAddEndo (abVecZ n) A := fun u v => vecZ_ext (fun i => by
      change vecZGet (A (vecZAdd u v)) i = vecZGet (vecZAdd (A u) (A v)) i
      dsimp only [A, mnZShift]; rw [vecZGet_add, vecZGet_ofFn, vecZGet_ofFn, vecZGet_ofFn, vecZGet_add])
    have hE01_endo : IsAddEndo (abVecZ n) E01 := fun u v => vecZ_ext (fun i => by
      change vecZGet (E01 (vecZAdd u v)) i = vecZGet (vecZAdd (E01 u) (E01 v)) i
      rw [vecZGet_add]
      dsimp only [E01, mnZStdUnit]; rw [vecZGet_ofFn, vecZGet_ofFn, vecZGet_ofFn]
      cases (i.1 == 0) with
      | true => rw [ite_bool_true, ite_bool_true, ite_bool_true, vecZGet_add]
      | false => rw [ite_bool_false, ite_bool_false, ite_bool_false]; rfl)
    have hB : IsAddEndo (abVecZ n) B := fun u v => vecZ_ext (fun i => by
      change vecZGet (vecZAdd (vecZNeg (A ((abVecZ n).add u v))) (E01 ((abVecZ n).add u v))) i =
             vecZGet (vecZAdd (vecZAdd (vecZNeg (A u)) (E01 u)) (vecZAdd (vecZNeg (A v)) (E01 v))) i
      rw [hA, hE01_endo]
      change vecZGet (vecZAdd (vecZNeg (vecZAdd (A u) (A v))) (vecZAdd (E01 u) (E01 v))) i = _
      simp only [vecZGet_add, vecZGet_neg, Int.neg_add]
      rw [Int.add_assoc (-vecZGet (A u) i) (-vecZGet (A v) i),
          ← Int.add_assoc (-vecZGet (A v) i) (vecZGet (E01 u) i),
          Int.add_comm (-vecZGet (A v) i) (vecZGet (E01 u) i),
          Int.add_assoc (vecZGet (E01 u) i), ← Int.add_assoc (-vecZGet (A u) i)])
    have hN_eq : ∀ u, vecZAdd (A u) (B u) = E01 u := fun u => vecZ_ext (fun i => by
      change vecZGet (vecZAdd (A u) (vecZAdd (vecZNeg (A u)) (E01 u))) i = vecZGet (E01 u) i
      rw [vecZGet_add, vecZGet_add, vecZGet_neg, ← Int.add_assoc, Int.add_right_neg, Int.zero_add])
    have hAn : ∀ x, iter A n x = x := fun x => vecZ_ext (fun i => by
      rw [vecZGet_iter_shift hpos x n i]
      have hidx : (i.1 + (n - 1) * n) % n = i.1 := by
        rw [Nat.mul_comm (n - 1) n, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt i.2]
      exact congrArg (vecZGet x) (Fin.ext hidx))
    -- Compute `E01 (iter A k (E01 x))` directly!
    have hShift1 : (1 + (n - 1) * 1) % n = 0 := by
      rw [Nat.mul_one, Nat.add_comm, Nat.sub_add_cancel hpos, Nat.mod_self]
    have hShift_k_eq0 : ∀ k : Nat, k < n → ((1 + (n - 1) * k) % n = 0 ↔ k = 1) := fun k hk => by
      have hkey : (1 + (n - 1) * k) + k = 1 + n * k := by
        have hn1 : (n - 1) + 1 = n := Nat.sub_add_cancel hpos
        rw [Nat.add_assoc 1 ((n - 1) * k) k]
        have hstep : (n - 1) * k + k = n * k := by
          calc (n - 1) * k + k = (n - 1) * k + 1 * k := by rw [Nat.one_mul]
            _ = ((n - 1) + 1) * k := (Nat.add_mul (n - 1) 1 k).symm
            _ = n * k := by rw [hn1]
        rw [hstep]
      constructor
      · intro h0
        have h1 : ((1 + (n - 1) * k) + k) % n = k := by
          rw [Nat.add_mod, h0, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hk]
        have h2 : (1 + n * k) % n = 1 := by
          rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (by decide : 1 < 3) hn3)]
        rw [hkey, h2] at h1
        exact h1.symm
      · intro hk1; subst hk1; exact hShift1
    have hNAN : ∀ x, vecZAdd (A (A (vecZAdd (A x) (B x)))) (B (A (vecZAdd (A x) (B x)))) = vecZAdd (A x) (B x) := fun x => by
      rw [hN_eq, hN_eq]
      apply vecZ_ext; intro i
      dsimp only [E01, mnZStdUnit]
      rw [vecZGet_ofFn, vecZGet_ofFn]
      cases (i.1 == 0) with
      | false => rw [ite_bool_false, ite_bool_false]
      | true =>
        rw [ite_bool_true, ite_bool_true]
        have h1 : vecZGet (iter A 1 (E01 x)) ⟨1, Nat.lt_of_lt_of_le (by decide : 1 < 3) hn3⟩ =
                  vecZGet (E01 x) ⟨(1 + (n - 1) * 1) % n, Nat.mod_lt _ hpos⟩ :=
          vecZGet_iter_shift hpos (E01 x) 1 ⟨1, _⟩
        change vecZGet (iter A 1 (E01 x)) ⟨1, _⟩ = _
        rw [h1]
        have hfin : (⟨(1 + (n - 1) * 1) % n, Nat.mod_lt _ hpos⟩ : Fin n) = ⟨0, hpos⟩ := Fin.ext hShift1
        rw [hfin]
        dsimp only [E01, mnZStdUnit]; rw [vecZGet_ofFn]; rfl
    have hNAkN : ∀ k, k < n → k ≠ 1 → ∀ x,
        vecZAdd (A (iter A k (vecZAdd (A x) (B x)))) (B (iter A k (vecZAdd (A x) (B x)))) = vecZZero n := fun k hk hne x => by
      rw [hN_eq, hN_eq]
      apply vecZ_ext; intro i
      rw [vecZGet_zero]
      dsimp only [E01, mnZStdUnit]
      rw [vecZGet_ofFn]
      cases (i.1 == 0) with
      | false => rw [ite_bool_false]
      | true =>
        rw [ite_bool_true]
        change vecZGet (iter A k (E01 x)) ⟨1, Nat.lt_of_lt_of_le (by decide : 1 < 3) hn3⟩ = 0
        rw [vecZGet_iter_shift hpos (E01 x) k]
        dsimp only [E01, mnZStdUnit]; rw [vecZGet_ofFn]
        have hnz : (1 + (n - 1) * k) % n ≠ 0 := fun h0 => hne ((hShift_k_eq0 k hk).mp h0)
        cases hb : (((1 + (n - 1) * k) % n) == 0) with
        | false => rw [ite_bool_false]
        | true  => exact False.elim (hnz (nat_beq_eq_true hb))
    -- Compute `E i j x = iter A i (E01 (iter A (n + 1 - j) x)) = mnZStdUnit n ⟨i,_⟩ ⟨j,_⟩ x`!
    have hEij_eq : ∀ (r c : Fin n) (x : VecZ n),
        iter A r.1 (vecZAdd (A (iter A (n + 1 - c.1) x)) (B (iter A (n + 1 - c.1) x))) =
        mnZStdUnit n r c x := fun r c x => by
      rw [hN_eq]
      apply vecZ_ext; intro i
      rw [vecZGet_iter_shift hpos]
      dsimp only [E01, mnZStdUnit]
      rw [vecZGet_ofFn, vecZGet_ofFn]
      have hir : ((i.1 + (n - 1) * r.1) % n == 0) = (i.1 == r.1) := by
        have hkey : (i.1 + (n - 1) * r.1) + r.1 = i.1 + n * r.1 := by
          have hn1 : (n - 1) + 1 = n := Nat.sub_add_cancel hpos
          rw [Nat.add_assoc i.1 ((n - 1) * r.1) r.1]
          have hstep : (n - 1) * r.1 + r.1 = n * r.1 := by
            calc (n - 1) * r.1 + r.1 = (n - 1) * r.1 + 1 * r.1 := by rw [Nat.one_mul]
              _ = ((n - 1) + 1) * r.1 := (Nat.add_mul (n - 1) 1 r.1).symm
              _ = n * r.1 := by rw [hn1]
          rw [hstep]
        cases h1 : ((i.1 + (n - 1) * r.1) % n == 0) with
        | true =>
          have h0 : (i.1 + (n - 1) * r.1) % n = 0 := nat_beq_eq_true h1
          have hl : ((i.1 + (n - 1) * r.1) + r.1) % n = r.1 := by
            rw [Nat.add_mod, h0, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt r.2]
          have hr' : (i.1 + n * r.1) % n = i.1 := by
            rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt i.2]
          rw [hkey, hr'] at hl
          exact (nat_beq_of_eq hl).symm
        | false =>
          cases h2 : (i.1 == r.1) with
          | false => rfl
          | true =>
            have heq : i.1 = r.1 := nat_beq_eq_true h2
            have h0 : (i.1 + (n - 1) * r.1) % n = 0 := by
              rw [heq]
              have hs : r.1 + (n - 1) * r.1 = n * r.1 := by
                have hn1 : 1 + (n - 1) = n := by rw [Nat.add_comm]; exact Nat.sub_add_cancel hpos
                calc r.1 + (n - 1) * r.1 = 1 * r.1 + (n - 1) * r.1 := by rw [Nat.one_mul]
                  _ = (1 + (n - 1)) * r.1 := (Nat.add_mul 1 (n - 1) r.1).symm
                  _ = n * r.1 := by rw [hn1]
              rw [hs, Nat.mul_mod_right]
            exact False.elim (Bool.noConfusion (h1.symm.trans (nat_beq_of_eq h0)))
      rw [hir]
      cases (i.1 == r.1) with
      | false => rw [ite_bool_false, ite_bool_false]
      | true =>
        rw [ite_bool_true, ite_bool_true, vecZGet_iter_shift hpos x (n + 1 - c.1)]
        have hc_idx : (1 + (n - 1) * (n + 1 - c.1)) % n = c.1 := by
          have hc_le : c.1 ≤ n + 1 := Nat.le_of_lt (Nat.lt_trans c.2 (Nat.lt_succ_self n))
          have hkey : (1 + (n - 1) * (n + 1 - c.1)) + (n + 1 - c.1) = 1 + n * (n + 1 - c.1) := by
            have hn1 : (n - 1) + 1 = n := Nat.sub_add_cancel hpos
            rw [Nat.add_assoc 1]
            have hstep : (n - 1) * (n + 1 - c.1) + (n + 1 - c.1) = n * (n + 1 - c.1) := by
              calc (n - 1) * (n + 1 - c.1) + (n + 1 - c.1)
                  = (n - 1) * (n + 1 - c.1) + 1 * (n + 1 - c.1) := by rw [Nat.one_mul]
                _ = ((n - 1) + 1) * (n + 1 - c.1) := (Nat.add_mul _ _ _).symm
                _ = n * (n + 1 - c.1) := by rw [hn1]
            rw [hstep]
          have hadd_c : (1 + (n - 1) * (n + 1 - c.1)) + (n + 1) = c.1 + (1 + n * (n + 1 - c.1)) := by
            have h := congrArg (fun t => t + c.1) hkey
            rw [Nat.add_assoc (1 + (n - 1) * (n + 1 - c.1)), Nat.sub_add_cancel hc_le,
                Nat.add_comm _ c.1] at h
            exact h
          have hm := congrArg (fun t => t % n) hadd_c
          rw [Nat.add_mod (1 + (n - 1) * (n + 1 - c.1)) (n + 1),
              Nat.add_mod_left n 1,
              ← Nat.add_assoc c.1 1 (n * (n + 1 - c.1)), Nat.add_mul_mod_self_left,
              Nat.add_mod c.1 1] at hm
          -- Both sides are `(X + 1) % n = (c.1 + 1) % n` where `X = (1 + (n-1)*(n+1-c.1)) % n < n` and `c.1 < n`!
          let X := (1 + (n - 1) * (n + 1 - c.1)) % n
          have hX_lt : X < n := Nat.mod_lt _ hpos
          have h1mod : 1 % n = 1 := Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (by decide : 1 < 3) hn3)
          have hX1 : (X + 1) % n = (c.1 + 1) % n := by
            have hL : (X + 1) % n = ((1 + (n - 1) * (n + 1 - c.1)) % n + 1 % n) % n := by
              change ((1 + (n - 1) * (n + 1 - c.1)) % n + 1) % n = _
              rw [h1mod]
            have hR : (c.1 + 1) % n = (c.1 % n + 1 % n) % n := Nat.add_mod c.1 1 n
            rw [hL, hR]; exact hm
          -- Cancel `+ 1` mod `n` for `X < n` and `c.1 < n`!
          have hcancel : ∀ a b : Nat, a < n → b < n → (a + 1) % n = (b + 1) % n → a = b := by
            intro a b ha hb hab
            cases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt ha) with
            | inl ha1 =>
              have ha1' : a + 1 < n := ha1
              rw [Nat.mod_eq_of_lt ha1'] at hab
              cases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt hb) with
              | inl hb1 =>
                have hb1' : b + 1 < n := hb1
                rw [Nat.mod_eq_of_lt hb1'] at hab; exact Nat.succ.inj hab
              | inr hb1 =>
                have hb1' : b + 1 = n := hb1
                rw [hb1', Nat.mod_self] at hab; exact False.elim (Nat.noConfusion hab)
            | inr ha1 =>
              have ha1' : a + 1 = n := ha1
              rw [ha1', Nat.mod_self] at hab
              cases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt hb) with
              | inl hb1 =>
                have hb1' : b + 1 < n := hb1
                rw [Nat.mod_eq_of_lt hb1'] at hab; exact False.elim (Nat.noConfusion hab.symm)
              | inr hb1 =>
                have hb1' : b + 1 = n := hb1
                exact Nat.succ.inj (ha1'.trans hb1'.symm)
          exact hcancel X c.1 hX_lt c.2 hX1
        exact congrArg (vecZGet x) (Fin.ext hc_idx)
    have hSumEii : ∀ x, sumFinG (abVecZ n) (fun i => iter A i (vecZAdd (A (iter A (n + 1 - i) x)) (B (iter A (n + 1 - i) x)))) n = x := fun x => by
      have hcongr := sumFinG_congr (abVecZ n) n
        (f := fun i => iter A i (vecZAdd (A (iter A (n + 1 - i) x)) (B (iter A (n + 1 - i) x))))
        (g := fun i => if h : i < n then mnZStdUnit n ⟨i, h⟩ ⟨i, h⟩ x else vecZZero n)
        (fun i hi => by
          have hd : (if h : i < n then mnZStdUnit n ⟨i, h⟩ ⟨i, h⟩ x else vecZZero n) = mnZStdUnit n ⟨i, hi⟩ ⟨i, hi⟩ x := by
            split
            · rfl
            · next hno => exact False.elim (hno hi)
          rw [hd]; exact hEij_eq ⟨i, hi⟩ ⟨i, hi⟩ x)
      rw [hcongr]
      apply vecZ_ext; intro j
      have hsum_coord : ∀ (k : Nat), k ≤ n →
          vecZGet (sumFinG (abVecZ n) (fun i => if h : i < n then mnZStdUnit n ⟨i, h⟩ ⟨i, h⟩ x else vecZZero n) k) j =
          if j.1 < k then vecZGet x j else 0 := by
        intro k hk
        induction k with
        | zero =>
          split
          · next h => exact False.elim (Nat.not_lt_zero j.1 h)
          · exact vecZGet_zero j
        | succ k ih =>
          have hk_lt : k < n := Nat.lt_of_succ_le hk
          change vecZGet (vecZAdd (sumFinG (abVecZ n) _ k) (if h : k < n then mnZStdUnit n ⟨k, h⟩ ⟨k, h⟩ x else vecZZero n)) j = _
          have hd : (if h : k < n then mnZStdUnit n ⟨k, h⟩ ⟨k, h⟩ x else vecZZero n) = mnZStdUnit n ⟨k, hk_lt⟩ ⟨k, hk_lt⟩ x := by
            split
            · rfl
            · next hno => exact False.elim (hno hk_lt)
          rw [vecZGet_add, ih (Nat.le_of_lt hk_lt), hd]
          have hget_k : vecZGet (mnZStdUnit n ⟨k, hk_lt⟩ ⟨k, hk_lt⟩ x) j =
                        if (j.1 == k) = true then vecZGet x ⟨k, hk_lt⟩ else 0 := vecZGet_ofFn _ j
          rw [hget_k]
          cases Nat.lt_or_ge j.1 k with
          | inl hlt =>
            have hne : (j.1 == k) = false := by
              cases hb : (j.1 == k) with
              | false => rfl
              | true => exact False.elim (Nat.ne_of_lt hlt (nat_beq_eq_true hb))
            rw [hne, ite_bool_false, Int.add_zero]
            have hlt2 : j.1 < k + 1 := Nat.lt_trans hlt (Nat.lt_succ_self k)
            have h1 : (if j.1 < k then vecZGet x j else 0) = vecZGet x j := by
              split
              · rfl
              · next hno => exact False.elim (hno hlt)
            have h2 : (if j.1 < k + 1 then vecZGet x j else 0) = vecZGet x j := by
              split
              · rfl
              · next hno => exact False.elim (hno hlt2)
            rw [h1, h2]
          | inr hge =>
            cases Nat.eq_or_lt_of_le hge with
            | inl heq =>
              have heq_symm : j.1 = k := heq.symm
              have hbeq : (j.1 == k) = true := nat_beq_of_eq heq_symm
              rw [hbeq, ite_bool_true]
              have hnot : ¬ (j.1 < k) := Nat.not_lt.mpr hge
              have hlt2 : j.1 < k + 1 := by rw [heq_symm]; exact Nat.lt_succ_self k
              split
              · next h1 => exact False.elim (hnot h1)
              · rw [Int.zero_add]; exact congrArg (vecZGet x) (Fin.ext heq)
            | inr hgt =>
              have hne : (j.1 == k) = false := by
                cases hb : (j.1 == k) with
                | false => rfl
                | true => exact False.elim (Nat.ne_of_gt hgt (nat_beq_eq_true hb))
              rw [hne, ite_bool_false, Int.add_zero]
              have hnot1 : ¬ (j.1 < k) := Nat.not_lt.mpr hge
              have hnot2 : ¬ (j.1 < k + 1) := Nat.not_lt.mpr hgt
              split
              · next h1 => exact False.elim (hnot1 h1)
              · rfl
      have hres := hsum_coord n (Nat.le_refl n)
      split at hres
      · exact hres
      · next hno => exact False.elim (hno j.2)
    have hAx : AllMnSingleAxiom n [] star := by
      unfold AllMnSingleAxiom; rw [hne2, ite_bool_false]
      apply (mnZ_universal_single_axiom_realization (vecZZero n) hn3 [] star).mpr
      exact ⟨abVecZ n, A, B, hA, hB, fun _ _ => rfl, ⟨hAn, hNAN, hNAkN, hSumEii⟩, fun _ hm => nomatch hm⟩
    let e1 : VecZ n := vecZOfFn n (fun i => if i.1 == 1 then 1 else 0)
    have hNonComm : A (B e1) ≠ B (A e1) := fun h => by
      have h1 := congrArg (fun u => vecZGet u ⟨1, Nat.lt_of_lt_of_le (by decide : 1 < 3) hn3⟩) h
      have hget_AB : vecZGet (A (B e1)) ⟨1, Nat.lt_of_lt_of_le (by decide : 1 < 3) hn3⟩ =
                     -(vecZGet (iter A 2 e1) ⟨1, Nat.lt_of_lt_of_le (by decide : 1 < 3) hn3⟩) + 1 := by
        change vecZGet (A ((abVecZ n).add ((abVecZ n).neg (A e1)) (E01 e1))) ⟨1, _⟩ = _
        rw [hA, hA.map_neg]
        change vecZGet (vecZAdd (vecZNeg (A (A e1))) (A (E01 e1))) ⟨1, _⟩ = _
        rw [vecZGet_add, vecZGet_neg]
        have hAE : vecZGet (A (E01 e1)) ⟨1, Nat.lt_of_lt_of_le (by decide : 1 < 3) hn3⟩ = 1 := by
          have hs := vecZGet_iter_shift hpos (E01 e1) 1 ⟨1, Nat.lt_of_lt_of_le (by decide : 1 < 3) hn3⟩
          change vecZGet (iter A 1 (E01 e1)) ⟨1, _⟩ = 1
          rw [hs]
          have hfin : (⟨(1 + (n - 1) * 1) % n, Nat.mod_lt _ hpos⟩ : Fin n) = ⟨0, hpos⟩ := Fin.ext hShift1
          rw [hfin]
          have hg1 : vecZGet (E01 e1) ⟨0, hpos⟩ = vecZGet e1 ⟨1, Nat.lt_of_lt_of_le (by decide : 1 < 3) hn3⟩ :=
            vecZGet_ofFn _ ⟨0, hpos⟩
          rw [hg1]
          exact vecZGet_ofFn _ ⟨1, Nat.lt_of_lt_of_le (by decide : 1 < 3) hn3⟩
        rw [hAE]; rfl
      have hget_BA : vecZGet (B (A e1)) ⟨1, Nat.lt_of_lt_of_le (by decide : 1 < 3) hn3⟩ =
                     -(vecZGet (iter A 2 e1) ⟨1, Nat.lt_of_lt_of_le (by decide : 1 < 3) hn3⟩) := by
        change vecZGet (vecZAdd (vecZNeg (A (A e1))) (E01 (A e1))) ⟨1, _⟩ = _
        rw [vecZGet_add, vecZGet_neg]
        have hEA : vecZGet (E01 (A e1)) ⟨1, Nat.lt_of_lt_of_le (by decide : 1 < 3) hn3⟩ = 0 := by
          dsimp only [E01, mnZStdUnit]; rw [vecZGet_ofFn]; rfl
        rw [hEA, Int.add_zero]; rfl
      rw [hget_AB, hget_BA] at h1
      have h2 := congrArg (fun t => vecZGet (iter A 2 e1) ⟨1, Nat.lt_of_lt_of_le (by decide : 1 < 3) hn3⟩ + t) h1
      rw [← Int.add_assoc, Int.add_right_neg, Int.zero_add] at h2
      exact (by decide : (1 : Int) ≠ 0) h2
    have hNonMed : ¬ IsMedial star := fun hmed => by
      have h := hmed (vecZZero n) e1 (vecZZero n) (vecZZero n)
      have h1 : star (star (vecZZero n) e1) (star (vecZZero n) (vecZZero n)) = A (B e1) := by
        change (abVecZ n).add (A ((abVecZ n).add (A (abVecZ n).zero) (B e1)))
                              (B ((abVecZ n).add (A (abVecZ n).zero) (B (abVecZ n).zero))) = A (B e1)
        rw [hA.map_zero, hB.map_zero, (abVecZ n).zero_add, (abVecZ n).zero_add, hB.map_zero, (abVecZ n).add_zero]
      have h2 : star (star (vecZZero n) (vecZZero n)) (star e1 (vecZZero n)) = B (A e1) := by
        change (abVecZ n).add (A ((abVecZ n).add (A (abVecZ n).zero) (B (abVecZ n).zero)))
                              (B ((abVecZ n).add (A e1) (B (abVecZ n).zero))) = B (A e1)
        rw [hA.map_zero, hB.map_zero, (abVecZ n).zero_add, (abVecZ n).add_zero, hA.map_zero, (abVecZ n).zero_add]
      rw [h1, h2] at h
      exact hNonComm h
    have hSpan : ∀ r c : Fin n, ∃ p : NCPoly, ∀ v : VecZ n, evalNCPoly (abVecZ n) A B p v = mnZStdUnit n r c v := by
      intro r c
      refine ⟨polyEij n r.1 c.1, fun v => ?_⟩
      rw [evalNCPoly_Eij (abVecZ n) hA n r.1 c.1 v]
      exact hEij_eq r c v
    exact ⟨star, A, B, hAx, ⟨e1, hNonComm⟩, hNonMed, hchar0, hSpan⟩

/-! ### Section 1.5: Constructive Morita Equivalence, Exact Spectrum `{p^(nd)}`, & Unconditional Finite Categoricity for EVERY `M_n(𝔽_p)` (`n ≥ 2`, EVERY Prime `p`!) -/

/-- Cast between `Fin a` and `Fin b` along `a = b` (zero axioms). -/
private def finCast {a b : Nat} (h : a = b) (x : Fin a) : Fin b := ⟨x.1, by rw [← h]; exact x.2⟩

private theorem finCast_symm {a b : Nat} (h : a = b) (x : Fin a) :
    finCast h.symm (finCast h x) = x := Fin.ext rfl

/-- Injectivity of `d ↦ b ^ d` for `2 ≤ b`. -/
private theorem nat_pow_inj_exp {b : Nat} (hb : 2 ≤ b) : ∀ {d₁ d₂ : Nat}, b ^ d₁ = b ^ d₂ → d₁ = d₂
  | 0, 0, _ => rfl
  | 0, d₂ + 1, h => by
    have hb_pos : 0 < b := Nat.lt_of_lt_of_le (by decide : 0 < 2) hb
    have hge : 2 ≤ b ^ (d₂ + 1) := by
      have h1 : 1 ≤ b ^ d₂ := nat_pow_pos hb_pos d₂
      calc 2 = 1 * 2 := (Nat.one_mul 2).symm
        _ ≤ b ^ d₂ * b := Nat.mul_le_mul h1 hb
        _ = b ^ (d₂ + 1) := rfl
    rw [← h] at hge
    exact False.elim ((by decide : ¬ (2 ≤ 1)) hge)
  | d₁ + 1, 0, h => by
    have hb_pos : 0 < b := Nat.lt_of_lt_of_le (by decide : 0 < 2) hb
    have hge : 2 ≤ b ^ (d₁ + 1) := by
      have h1 : 1 ≤ b ^ d₁ := nat_pow_pos hb_pos d₁
      calc 2 = 1 * 2 := (Nat.one_mul 2).symm
        _ ≤ b ^ d₁ * b := Nat.mul_le_mul h1 hb
        _ = b ^ (d₁ + 1) := rfl
    rw [h] at hge
    exact False.elim ((by decide : ¬ (2 ≤ 1)) hge)
  | d₁ + 1, d₂ + 1, h => by
    have hb_pos : 0 < b := Nat.lt_of_lt_of_le (by decide : 0 < 2) hb
    have heq : b ^ d₁ = b ^ d₂ := Nat.eq_of_mul_eq_mul_right hb_pos h
    exact congrArg Nat.succ (nat_pow_inj_exp hb heq)

/-- `k`-fold product `AbGroup` on `Fin (N ^ k)` from `G : AbGroup (Fin N)`. -/
def powAbFin {N : Nat} (hN : 0 < N) (G : AbGroup (Fin N)) : (k : Nat) → AbGroup (Fin (N ^ k))
  | 0 =>
    { zero := ⟨0, Nat.zero_lt_one⟩
      add _ _ := ⟨0, Nat.zero_lt_one⟩
      neg _   := ⟨0, Nat.zero_lt_one⟩
      sub _ _ := ⟨0, Nat.zero_lt_one⟩
      add_assoc _ _ _ := rfl
      add_comm _ _    := rfl
      add_zero a := Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ a.2)).symm
      zero_add a := Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ a.2)).symm
      add_neg _  := rfl
      sub_eq _ _ := rfl }
  | k + 1 => prodAbFin hN (powAbFin hN G k) G

/-- Extract coordinate `i < k` from `u : Fin (N ^ k)`. -/
def powGet {N : Nat} (hN : 0 < N) (zN : Fin N) : (k : Nat) → Fin (N ^ k) → Nat → Fin N
  | 0,     _, _ => zN
  | k + 1, u, i => if i == k then pairSnd hN u else powGet hN zN k (pairFst hN u) i

private theorem powGet_succ {N : Nat} (hN : 0 < N) (zN : Fin N) (k : Nat)
    (u : Fin (N ^ (k + 1))) (i : Nat) :
    powGet hN zN (k + 1) u i = if i == k then pairSnd hN u else powGet hN zN k (pairFst hN u) i := rfl

/-- Inject `v : Fin N` at coordinate `i < k` (and `zN` elsewhere) in `Fin (N ^ k)`. -/
def powSingle {N : Nat} (hN : 0 < N) (zN : Fin N) : (k : Nat) → Nat → Fin N → Fin (N ^ k)
  | 0,     _, _ => ⟨0, Nat.zero_lt_one⟩
  | k + 1, i, v =>
    match (i == k) with
    | true  => pairEnc (powSingle hN zN k (k + 1) zN) v
    | false => pairEnc (powSingle hN zN k i v) zN

/-- Canonical `k`-fold `F`-scalar multiplication on `Fin ((q ^ d) ^ k)`. -/
def powSmul {q : Nat} (F : FinField q) (d : Nat) :
    (k : Nat) → Fin q → Fin ((q ^ d) ^ k) → Fin ((q ^ d) ^ k)
  | 0,     _, _ => ⟨0, Nat.zero_lt_one⟩
  | k + 1, c, u =>
    have hqd : 0 < q ^ d := nat_pow_pos F.q_pos d
    pairEnc (powSmul F d k c (pairFst hqd u)) (vecSmul F d c (pairSnd hqd u))

/-- Canonical matrix unit `E_{r, c}` on `Fin (N ^ n)`: puts coordinate `c` into slot `r`. -/
def powMatUnit {N : Nat} (hN : 0 < N) (zN : Fin N) (n r c : Nat) (u : Fin (N ^ n)) : Fin (N ^ n) :=
  powSingle hN zN n r (powGet hN zN n u c)

private theorem powSingle_out_zero {N : Nat} (hN : 0 < N) (G : AbGroup (Fin N)) :
    ∀ (k i : Nat), k ≤ i → powSingle hN G.zero k i G.zero = (powAbFin hN G k).zero
  | 0,     _, _   => rfl
  | k + 1, i, hki => by
    unfold powSingle
    have hne : (i == k) = false := by
      cases hb : (i == k) with
      | false => rfl
      | true =>
        have heq : i = k := nat_beq_eq_true hb
        rw [heq] at hki
        exact False.elim (Nat.not_lt.mpr hki (Nat.lt_succ_self k))
    rw [hne]
    change pairEnc (powSingle hN G.zero k i G.zero) G.zero = pairEnc (powAbFin hN G k).zero G.zero
    rw [powSingle_out_zero hN G k i (Nat.le_of_succ_le hki)]

private theorem powGet_zero {N : Nat} (hN : 0 < N) (G : AbGroup (Fin N)) :
    ∀ (k i : Nat), powGet hN G.zero k (powAbFin hN G k).zero i = G.zero
  | 0,     _ => rfl
  | k + 1, i => by
    unfold powGet
    change (if (i == k) = true then pairSnd hN (pairEnc (powAbFin hN G k).zero G.zero)
            else powGet hN G.zero k (pairFst hN (pairEnc (powAbFin hN G k).zero G.zero)) i) = G.zero
    rw [pairSnd_enc, pairFst_enc]
    cases (i == k) with
    | true => rw [ite_bool_true]
    | false => rw [ite_bool_false]; exact powGet_zero hN G k i

private theorem powGet_add {N : Nat} (hN : 0 < N) (G : AbGroup (Fin N)) :
    ∀ (k : Nat) (u v : Fin (N ^ k)) (i : Nat),
      powGet hN G.zero k ((powAbFin hN G k).add u v) i =
      G.add (powGet hN G.zero k u i) (powGet hN G.zero k v i)
  | 0,     _, _, _ => (G.add_zero G.zero).symm
  | k + 1, u, v, i => by
    unfold powGet
    change (if (i == k) = true then pairSnd hN (pairEnc _ _)
            else powGet hN G.zero k (pairFst hN (pairEnc _ _)) i) = _
    rw [pairSnd_enc, pairFst_enc]
    cases (i == k) with
    | true => rw [ite_bool_true, ite_bool_true, ite_bool_true]
    | false => rw [ite_bool_false, ite_bool_false, ite_bool_false]; exact powGet_add hN G k _ _ i

private theorem powGet_single {N : Nat} (hN : 0 < N) (G : AbGroup (Fin N)) :
    ∀ (k r c : Nat) (v : Fin N), r < k →
      powGet hN G.zero k (powSingle hN G.zero k r v) c = if c = r then v else G.zero
  | 0,     r, _, _, hr => False.elim (Nat.not_lt_zero r hr)
  | k + 1, r, c, v, hr => by
    unfold powSingle powGet
    cases hrc : (r == k) with
    | true =>
      have hrk : r = k := nat_beq_eq_true hrc
      dsimp only
      rw [pairSnd_enc, pairFst_enc]
      cases hck : (c == k) with
      | true =>
        have hck' : c = k := nat_beq_eq_true hck
        rw [ite_bool_true]
        split
        · rfl
        · next hne => exact False.elim (hne (hck'.trans hrk.symm))
      | false =>
        rw [ite_bool_false, powSingle_out_zero hN G k (k + 1) (Nat.le_succ k), powGet_zero]
        split
        · next heq => exact False.elim (Bool.noConfusion (hck.symm.trans (nat_beq_of_eq (heq.trans hrk))))
        · rfl
    | false =>
      have hr_lt : r < k := by
        cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hr) with
        | inl hlt => exact hlt
        | inr heq => exact False.elim (Bool.noConfusion (hrc.symm.trans (nat_beq_of_eq heq)))
      dsimp only
      rw [pairSnd_enc, pairFst_enc]
      cases hck : (c == k) with
      | true =>
        have hck' : c = k := nat_beq_eq_true hck
        rw [ite_bool_true]
        split
        · next heq => exact False.elim (Nat.ne_of_lt hr_lt (heq.symm.trans hck'))
        · rfl
      | false =>
        rw [ite_bool_false]
        exact powGet_single hN G k r c v hr_lt

private theorem powSingle_add {N : Nat} (hN : 0 < N) (G : AbGroup (Fin N)) :
    ∀ (k r : Nat) (u v : Fin N),
      powSingle hN G.zero k r (G.add u v) =
      (powAbFin hN G k).add (powSingle hN G.zero k r u) (powSingle hN G.zero k r v)
  | 0,     _, _, _ => rfl
  | k + 1, r, u, v => by
    unfold powSingle
    cases (r == k) with
    | true =>
      change pairEnc (powSingle hN G.zero k (k + 1) G.zero) (G.add u v) =
             pairEnc ((powAbFin hN G k).add (pairFst hN (pairEnc _ _)) (pairFst hN (pairEnc _ _)))
                     (G.add (pairSnd hN (pairEnc _ _)) (pairSnd hN (pairEnc _ _)))
      rw [pairFst_enc, pairFst_enc, pairSnd_enc, pairSnd_enc,
          powSingle_out_zero hN G k (k + 1) (Nat.le_succ k), (powAbFin hN G k).add_zero]
    | false =>
      change pairEnc (powSingle hN G.zero k r (G.add u v)) G.zero =
             pairEnc ((powAbFin hN G k).add (pairFst hN (pairEnc _ _)) (pairFst hN (pairEnc _ _)))
                     (G.add (pairSnd hN (pairEnc _ _)) (pairSnd hN (pairEnc _ _)))
      rw [pairFst_enc, pairFst_enc, pairSnd_enc, pairSnd_enc, G.add_zero, powSingle_add hN G k r u v]

private theorem powSingle_zero {N : Nat} (hN : 0 < N) (G : AbGroup (Fin N)) :
    ∀ (k r : Nat), powSingle hN G.zero k r G.zero = (powAbFin hN G k).zero
  | 0,     _ => rfl
  | k + 1, r => by
    unfold powSingle
    cases (r == k) with
    | true =>
      change pairEnc (powSingle hN G.zero k (k + 1) G.zero) G.zero = pairEnc (powAbFin hN G k).zero G.zero
      rw [powSingle_out_zero hN G k (k + 1) (Nat.le_succ k)]
    | false =>
      change pairEnc (powSingle hN G.zero k r G.zero) G.zero = pairEnc (powAbFin hN G k).zero G.zero
      rw [powSingle_zero hN G k r]

private theorem pow_ext {N : Nat} (hN : 0 < N) (G : AbGroup (Fin N)) :
    ∀ (k : Nat) (u v : Fin (N ^ k)),
      (∀ i, i < k → powGet hN G.zero k u i = powGet hN G.zero k v i) → u = v
  | 0, u, v, _ => Fin.ext (by
      have hu : u.1 = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ u.2)
      have hv : v.1 = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ v.2)
      rw [hu, hv])
  | k + 1, u, v, h => by
    have hlast : pairSnd hN u = pairSnd hN v := by
      have hk := h k (Nat.lt_succ_self k)
      unfold powGet at hk
      rw [nat_beq_refl k, ite_bool_true, ite_bool_true] at hk
      exact hk
    have hfst : pairFst hN u = pairFst hN v := by
      apply pow_ext hN G k
      intro i hi
      have h1 := h i (Nat.lt_trans hi (Nat.lt_succ_self k))
      have hne : (i == k) = false := by
        cases hb : (i == k) with
        | false => rfl
        | true => exact False.elim (Nat.ne_of_lt hi (nat_beq_eq_true hb))
      unfold powGet at h1
      rw [hne, ite_bool_false, ite_bool_false] at h1
      exact h1
    rw [← pairEnc_fst_snd hN u, ← pairEnc_fst_snd hN v, hfst, hlast]

private theorem powMatUnit_endo {N : Nat} (hN : 0 < N) (G : AbGroup (Fin N)) (n r c : Nat) :
    IsAddEndo (powAbFin hN G n) (powMatUnit hN G.zero n r c) := fun u v => by
  unfold powMatUnit
  rw [powGet_add, powSingle_add]

private theorem powMatUnit_mul {N : Nat} (hN : 0 < N) (G : AbGroup (Fin N)) (n i j k l : Nat)
    (hk : k < n) (u : Fin (N ^ n)) :
    powMatUnit hN G.zero n i j (powMatUnit hN G.zero n k l u) =
    if j = k then powMatUnit hN G.zero n i l u else (powAbFin hN G n).zero := by
  unfold powMatUnit
  rw [powGet_single hN G n k j _ hk]
  split
  · rfl
  · exact powSingle_zero hN G n i

private theorem powMatUnit_sum {N : Nat} (hN : 0 < N) (G : AbGroup (Fin N)) (n : Nat)
    (u : Fin (N ^ n)) :
    sumFinG (powAbFin hN G n) (fun i => powMatUnit hN G.zero n i i u) n = u := by
  apply pow_ext hN G n
  intro j hj
  have hget_sum : ∀ (k : Nat), k ≤ n →
      powGet hN G.zero n (sumFinG (powAbFin hN G n) (fun i => powMatUnit hN G.zero n i i u) k) j =
      if j < k then powGet hN G.zero n u j else G.zero := by
    intro k hk
    induction k with
    | zero =>
      change powGet hN G.zero n (powAbFin hN G n).zero j = _
      rw [powGet_zero]
      split
      · next h => exact False.elim (Nat.not_lt_zero j h)
      · rfl
    | succ k ih =>
      have hk_lt : k < n := Nat.lt_of_succ_le hk
      change powGet hN G.zero n ((powAbFin hN G n).add (sumFinG (powAbFin hN G n) _ k)
                                  (powMatUnit hN G.zero n k k u)) j = _
      rw [powGet_add, ih (Nat.le_of_lt hk_lt)]
      unfold powMatUnit
      rw [powGet_single hN G n k j _ hk_lt]
      cases Nat.lt_or_ge j k with
      | inl hlt =>
        have hlt2 : j < k + 1 := Nat.lt_trans hlt (Nat.lt_succ_self k)
        have h1 : (if j < k then powGet hN G.zero n u j else G.zero) = powGet hN G.zero n u j := by
          split
          · rfl
          · next hno => exact False.elim (hno hlt)
        have h2 : (if j = k then powGet hN G.zero n u k else G.zero) = G.zero := by
          split
          · next heq => exact False.elim (Nat.ne_of_lt hlt heq)
          · rfl
        have h3 : (if j < k + 1 then powGet hN G.zero n u j else G.zero) = powGet hN G.zero n u j := by
          split
          · rfl
          · next hno => exact False.elim (hno hlt2)
        rw [h1, h2, h3, G.add_zero]
      | inr hge =>
        cases Nat.eq_or_lt_of_le hge with
        | inl heq =>
          have h1 : (if j < k then powGet hN G.zero n u j else G.zero) = G.zero := by
            split
            · next hlt => exact False.elim (Nat.not_lt.mpr hge hlt)
            · rfl
          have h2 : (if j = k then powGet hN G.zero n u k else G.zero) = powGet hN G.zero n u j := by
            split
            · rw [heq]
            · next hne => exact False.elim (hne heq.symm)
          have h3 : (if j < k + 1 then powGet hN G.zero n u j else G.zero) = powGet hN G.zero n u j := by
            split
            · rfl
            · next hno => exact False.elim (hno (by rw [← heq]; exact Nat.lt_succ_self k))
          rw [h1, h2, h3, G.zero_add]
        | inr hgt =>
          have h1 : (if j < k then powGet hN G.zero n u j else G.zero) = G.zero := by
            split
            · next hlt => exact False.elim (Nat.not_lt.mpr hge hlt)
            · rfl
          have h2 : (if j = k then powGet hN G.zero n u k else G.zero) = G.zero := by
            split
            · next heq => exact False.elim (Nat.ne_of_gt hgt heq)
            · rfl
          have h3 : (if j < k + 1 then powGet hN G.zero n u j else G.zero) = G.zero := by
            split
            · next hlt2 => exact False.elim (Nat.not_lt.mpr hgt hlt2)
            · rfl
          rw [h1, h2, h3, G.add_zero]
  have hres := hget_sum n (Nat.le_refl n)
  rw [hres]
  split
  · rfl
  · next hno => exact False.elim (hno hj)

/-- Canonical `M_n(F)` magma operation on `Fin ((q ^ d) ^ n)` (`n ≥ 2`). -/
def canonMnA {q : Nat} (F : FinField q) (d n : Nat) (u : Fin ((q ^ d) ^ n)) : Fin ((q ^ d) ^ n) :=
  let hqd := nat_pow_pos F.q_pos d
  let z := (vecAbGroup F d).zero
  if n == 2 then powMatUnit hqd z n 1 0 u
  else sumFinG (powAbFin hqd (vecAbGroup F d) n) (fun i => powMatUnit hqd z n ((i + 1) % n) i u) n

def canonMnB {q : Nat} (F : FinField q) (d n : Nat) (u : Fin ((q ^ d) ^ n)) : Fin ((q ^ d) ^ n) :=
  let hqd := nat_pow_pos F.q_pos d
  let z := (vecAbGroup F d).zero
  let G := powAbFin hqd (vecAbGroup F d) n
  G.sub (powMatUnit hqd z n 0 1 u) (canonMnA F d n u)

def canonMnStar {q : Nat} (F : FinField q) (d n : Nat) (u v : Fin ((q ^ d) ^ n)) : Fin ((q ^ d) ^ n) :=
  let hqd := nat_pow_pos F.q_pos d
  let G := powAbFin hqd (vecAbGroup F d) n
  G.add (canonMnA F d n u) (canonMnB F d n v)

private def moritaLiftAux {q m : Nat} (F : FinField q) (d : Nat) (G : AbGroup (Fin m))
    (E : Nat → Nat → Fin m → Fin m) (ψ : Fin (q ^ d) → Fin m) :
    (k : Nat) → Fin ((q ^ d) ^ k) → Fin m
  | 0,     _ => G.zero
  | k + 1, u =>
    let hqd := nat_pow_pos F.q_pos d
    G.add (moritaLiftAux F d G E ψ k (pairFst hqd u)) (E k 0 (ψ (pairSnd hqd u)))

private def moritaUnliftAux {q m : Nat} (F : FinField q) (d : Nat)
    (E : Nat → Nat → Fin m → Fin m) (coord : Fin m → Fin (q ^ d)) :
    (k : Nat) → Fin m → Fin ((q ^ d) ^ k)
  | 0,     _ => ⟨0, Nat.zero_lt_one⟩
  | k + 1, x => pairEnc (moritaUnliftAux F d E coord k x) (coord (E 0 k x))

/-- **THEOREM 1.11 (Constructive Morita Equivalence Theorem over Any Finite Field `F : FinField q`):**
    For EVERY `n ≥ 2`, EVERY finite field `F : FinField q`, and EVERY finite left `M_n(F)`-module
    `(Fin m, G, smul, E)` (`m ≥ 1`), there exists `d : Nat` and an explicit bijection
    `lift : Fin ((q ^ d) ^ n) ≃ Fin m` such that:
    1. `m = q ^ (n * d)`,
    2. `lift` preserves `+`, `F`-scalar multiplication `smul`, AND ALL `n²` matrix units `E i j`!
    (Zero `Classical.choice`, zero `Quot.sound`!) -/
theorem morita_Mn_FinField_iso_and_card {q m n : Nat} (hn : 2 ≤ n) (F : FinField q)
    (G : AbGroup (Fin m)) {smul : Fin q → Fin m → Fin m} (V : FinVecSpace F G smul)
    (E : Nat → Nat → Fin m → Fin m)
    (hE_endo : ∀ i j, i < n → j < n → IsAddEndo G (E i j))
    (hE_smul : ∀ i j, i < n → j < n → ∀ c x, E i j (smul c x) = smul c (E i j x))
    (hE_mul : ∀ i j k l, i < n → j < n → k < n → l < n → ∀ x,
      E i j (E k l x) = if j = k then E i l x else G.zero)
    (hE_sum : ∀ x, sumFinG G (fun i => E i i x) n = x) :
    ∃ (d : Nat) (lift : Fin ((q ^ d) ^ n) → Fin m) (unlift : Fin m → Fin ((q ^ d) ^ n)),
      m = q ^ (n * d) ∧
      (∀ u, unlift (lift u) = u) ∧
      (∀ x, lift (unlift x) = x) ∧
      (∀ u v, lift ((powAbFin (nat_pow_pos F.q_pos d) (vecAbGroup F d) n).add u v) = G.add (lift u) (lift v)) ∧
      (∀ c u, lift (powSmul F d n c u) = smul c (lift u)) ∧
      (∀ i j, i < n → j < n → ∀ u,
        lift (powMatUnit (nat_pow_pos F.q_pos d) (vecAbGroup F d).zero n i j u) = E i j (lift u)) := by
  have hn0 : 0 < n := Nat.lt_of_lt_of_le (by decide : 0 < 2) hn
  -- Step 1: Construct the image subspace `V₀ = {x : Fin m | (E 0 0 x).1 == x.1}` on `Fin m₀`
  let P0 : Fin m → Bool := fun x => (E 0 0 x).1 == x.1
  let xs0 := filterFinList m P0
  let m0 := xs0.length
  have hnd0 : listNoDup xs0 := filterFinList_noDup P0
  let inc0 : Fin m0 → Fin m := fun i => xs0[i.1]'i.2
  have hinc0_fix : ∀ i : Fin m0, E 0 0 (inc0 i) = inc0 i := fun i =>
    fin_beq_eq_true ((mem_filterFinList_iff P0 (inc0 i)).mp (List.getElem_mem i.2))
  have hinc0_inj : ∀ i j : Fin m0, inc0 i = inc0 j → i = j := fun i j hij =>
    list_get_inj_of_noDup hnd0 i j hij
  let proj0 : Fin m → Fin m0 := fun x =>
    have hmem : E 0 0 x ∈ xs0 := (mem_filterFinList_iff P0 (E 0 0 x)).mpr (by
      have hid := hE_mul 0 0 0 0 hn0 hn0 hn0 hn0 x
      have hid' : E 0 0 (E 0 0 x) = E 0 0 x := by
        rw [hid]
        split
        · rfl
        · next hno => exact False.elim (hno rfl)
      exact fin_beq_of_eq hid')
    match hf : listFindIdx xs0 (E 0 0 x) with
    | some i => i
    | none   => False.elim (by obtain ⟨j, hj⟩ := listFindIdx_mem hmem; rw [hj] at hf; cases hf)
  have hinc_proj : ∀ x : Fin m, inc0 (proj0 x) = E 0 0 x := fun x => by
    dsimp only [proj0]
    split
    · next i hi => exact listFindIdx_some xs0 (E 0 0 x) i hi
    · next hf =>
      have hmem : E 0 0 x ∈ xs0 := (mem_filterFinList_iff P0 (E 0 0 x)).mpr (by
        have hid := hE_mul 0 0 0 0 hn0 hn0 hn0 hn0 x
        have hid' : E 0 0 (E 0 0 x) = E 0 0 x := by
          rw [hid]
          split
          · rfl
          · next hno => exact False.elim (hno rfl)
        exact fin_beq_of_eq hid')
      exact False.elim (by obtain ⟨j, hj⟩ := listFindIdx_mem hmem; rw [hj] at hf; cases hf)
  have hproj_inc : ∀ i : Fin m0, proj0 (inc0 i) = i := fun i =>
    hinc0_inj _ _ (by rw [hinc_proj, hinc0_fix])
  have hE0_add : ∀ x y : Fin m0, E 0 0 (G.add (inc0 x) (inc0 y)) = G.add (inc0 x) (inc0 y) := fun x y => by
    rw [hE_endo 0 0 hn0 hn0, hinc0_fix, hinc0_fix]
  have hE0_smul : ∀ (c : Fin q) (x : Fin m0), E 0 0 (smul c (inc0 x)) = smul c (inc0 x) := fun c x => by
    rw [hE_smul 0 0 hn0 hn0, hinc0_fix]
  let G0 : AbGroup (Fin m0) :=
    { zero := proj0 G.zero
      add a b := proj0 (G.add (inc0 a) (inc0 b))
      neg a   := proj0 (G.neg (inc0 a))
      sub a b := proj0 (G.sub (inc0 a) (inc0 b))
      add_assoc a b c := hinc0_inj _ _ (by
        change inc0 (proj0 (G.add (inc0 (proj0 (G.add (inc0 a) (inc0 b)))) (inc0 c))) =
               inc0 (proj0 (G.add (inc0 a) (inc0 (proj0 (G.add (inc0 b) (inc0 c))))))
        rw [hinc_proj, hinc_proj, hinc_proj, hinc_proj, hE0_add, hE0_add, G.add_assoc])
      add_comm a b := hinc0_inj _ _ (by
        change inc0 (proj0 (G.add (inc0 a) (inc0 b))) = inc0 (proj0 (G.add (inc0 b) (inc0 a)))
        rw [hinc_proj, hinc_proj, G.add_comm])
      add_zero a := hinc0_inj _ _ (by
        change inc0 (proj0 (G.add (inc0 a) (inc0 (proj0 G.zero)))) = inc0 a
        rw [hinc_proj, hinc_proj, (hE_endo 0 0 hn0 hn0).map_zero, G.add_zero, hinc0_fix])
      zero_add a := hinc0_inj _ _ (by
        change inc0 (proj0 (G.add (inc0 (proj0 G.zero)) (inc0 a))) = inc0 a
        rw [hinc_proj, hinc_proj, (hE_endo 0 0 hn0 hn0).map_zero, G.zero_add, hinc0_fix])
      add_neg a := hinc0_inj _ _ (by
        change inc0 (proj0 (G.add (inc0 a) (inc0 (proj0 (G.neg (inc0 a)))))) = inc0 (proj0 G.zero)
        rw [hinc_proj, hinc_proj, hinc_proj, (hE_endo 0 0 hn0 hn0).map_neg, hinc0_fix, G.add_neg])
      sub_eq a b := hinc0_inj _ _ (by
        change inc0 (proj0 (G.sub (inc0 a) (inc0 b))) = inc0 (proj0 (G.add (inc0 a) (inc0 (proj0 (G.neg (inc0 b))))))
        rw [hinc_proj, hinc_proj, hinc_proj, (hE_endo 0 0 hn0 hn0).map_neg, hinc0_fix, G.sub_eq]) }
  let smul0 : Fin q → Fin m0 → Fin m0 := fun c a => proj0 (smul c (inc0 a))
  have V0 : FinVecSpace F G0 smul0 :=
    { smul_one := fun a => hinc0_inj _ _ (by
        change inc0 (proj0 (smul F.one (inc0 a))) = inc0 a
        rw [hinc_proj, V.smul_one, hinc0_fix])
      smul_zero := fun a => hinc0_inj _ _ (by
        change inc0 (proj0 (smul F.zero (inc0 a))) = inc0 (proj0 G.zero)
        rw [hinc_proj, hinc_proj, V.smul_zero])
      smul_add_scalar := fun a b v => hinc0_inj _ _ (by
        change inc0 (proj0 (smul (F.add a b) (inc0 v))) =
               inc0 (proj0 (G.add (inc0 (proj0 (smul a (inc0 v)))) (inc0 (proj0 (smul b (inc0 v))))))
        rw [hinc_proj, hinc_proj, hinc_proj, hinc_proj, V.smul_add_scalar, hE0_smul, hE0_smul])
      smul_add_vec := fun a u v => hinc0_inj _ _ (by
        change inc0 (proj0 (smul a (inc0 (proj0 (G.add (inc0 u) (inc0 v)))))) =
               inc0 (proj0 (G.add (inc0 (proj0 (smul a (inc0 u)))) (inc0 (proj0 (smul a (inc0 v))))))
        rw [hinc_proj, hinc_proj, hinc_proj, hinc_proj, hinc_proj,
            hE0_add, hE0_smul, hE0_smul, V.smul_add_vec])
      smul_mul := fun a b v => hinc0_inj _ _ (by
        change inc0 (proj0 (smul (F.mul a b) (inc0 v))) =
               inc0 (proj0 (smul a (inc0 (proj0 (smul b (inc0 v))))))
        rw [hinc_proj, hinc_proj, hinc_proj, hE0_smul, hE0_smul, hE_smul 0 0 hn0 hn0, hE0_smul, V.smul_mul]) }
  -- Step 2: Apply Theorem 1.2 (`finField_vec_iso_and_card`) to `V₀`!
  obtain ⟨d, φ, φInv, _, hφInv_φ, hφ_φInv, hφ_add, hφ_smul⟩ := finField_vec_iso_and_card F G0 V0
  let hqd : 0 < q ^ d := nat_pow_pos F.q_pos d
  let GV := vecAbGroup F d
  let ψ : Fin (q ^ d) → Fin m := fun u => inc0 (φ u)
  have hψ_fix : ∀ u, E 0 0 (ψ u) = ψ u := fun u => hinc0_fix (φ u)
  have hψ_add : ∀ u v, ψ (GV.add u v) = G.add (ψ u) (ψ v) := fun u v => by
    dsimp only [ψ]
    rw [hφ_add u v]
    change inc0 (proj0 (G.add (inc0 (φ u)) (inc0 (φ v)))) = G.add (inc0 (φ u)) (inc0 (φ v))
    rw [hinc_proj, hE_endo 0 0 hn0 hn0, hinc0_fix, hinc0_fix]
  have hψ_zero : ψ GV.zero = G.zero := by
    have h := hψ_add GV.zero GV.zero
    rw [GV.add_zero] at h
    have h2 : G.add (ψ GV.zero) G.zero = G.add (ψ GV.zero) (ψ GV.zero) := by rw [G.add_zero]; exact h
    exact (G.add_left_cancel h2).symm
  have hψ_smul : ∀ c u, ψ (vecSmul F d c u) = smul c (ψ u) := fun c u => by
    dsimp only [ψ]
    rw [hφ_smul c u]
    change inc0 (proj0 (smul c (inc0 (φ u)))) = smul c (inc0 (φ u))
    rw [hinc_proj, hE_smul 0 0 hn0 hn0, hinc0_fix]
  -- Step 3: Use top-level `moritaLiftAux` and `moritaUnliftAux`!
  let liftAux := moritaLiftAux F d G E ψ
  let unliftAux := moritaUnliftAux F d E (fun x => φInv (proj0 x))
  have hE0_liftAux : ∀ (k j : Nat), k ≤ n → j < n → ∀ u : Fin ((q ^ d) ^ k),
      E 0 j (liftAux k u) = if j < k then ψ (powGet hqd GV.zero k u j) else G.zero := by
    intro k
    induction k with
    | zero =>
      intro j _ hj _
      change E 0 j G.zero = if j < 0 then _ else G.zero
      rw [(hE_endo 0 j hn0 hj).map_zero]
      split
      · next h => exact False.elim (Nat.not_lt_zero j h)
      · rfl
    | succ k ih =>
      intro j hk1 hj u
      have hk_lt : k < n := Nat.lt_of_succ_le hk1
      change E 0 j (G.add (liftAux k (pairFst hqd u)) (E k 0 (ψ (pairSnd hqd u)))) = _
      rw [hE_endo 0 j hn0 hj, ih j (Nat.le_of_lt hk_lt) hj (pairFst hqd u),
          hE_mul 0 j k 0 hn0 hj hk_lt hn0 (ψ (pairSnd hqd u))]
      rw [powGet_succ]
      cases Nat.lt_or_ge j k with
      | inl hlt =>
        have hlt2 : j < k + 1 := Nat.lt_trans hlt (Nat.lt_succ_self k)
        have hne_b : (j == k) = false := by
          cases hb : (j == k) with
          | false => rfl
          | true => exact False.elim (Nat.ne_of_lt hlt (nat_beq_eq_true hb))
        have h1 : (if j < k then ψ (powGet hqd GV.zero k (pairFst hqd u) j) else G.zero) =
                  ψ (powGet hqd GV.zero k (pairFst hqd u) j) := by
          split
          · rfl
          · next hno => exact False.elim (hno hlt)
        have h2 : (if j = k then E 0 0 (ψ (pairSnd hqd u)) else G.zero) = G.zero := by
          split
          · next heq => exact False.elim (Nat.ne_of_lt hlt heq)
          · rfl
        have h3 : (if j < k + 1 then ψ (if (j == k) = true then pairSnd hqd u else powGet hqd GV.zero k (pairFst hqd u) j) else G.zero) =
                  ψ (powGet hqd GV.zero k (pairFst hqd u) j) := by
          rw [hne_b, ite_bool_false]
          split
          · rfl
          · next hno => exact False.elim (hno hlt2)
        rw [h1, h2, h3, G.add_zero]
      | inr hge =>
        cases Nat.eq_or_lt_of_le hge with
        | inl heq =>
          have h1 : (if j < k then ψ (powGet hqd GV.zero k (pairFst hqd u) j) else G.zero) = G.zero := by
            split
            · next hlt => exact False.elim (Nat.not_lt.mpr hge hlt)
            · rfl
          have h2 : (if j = k then E 0 0 (ψ (pairSnd hqd u)) else G.zero) = ψ (pairSnd hqd u) := by
            split
            · exact hψ_fix _
            · next hne => exact False.elim (hne heq.symm)
          have h3 : (if j < k + 1 then ψ (if (j == k) = true then pairSnd hqd u else powGet hqd GV.zero k (pairFst hqd u) j) else G.zero) =
                    ψ (pairSnd hqd u) := by
            rw [nat_beq_of_eq heq.symm, ite_bool_true]
            split
            · rfl
            · next hno => exact False.elim (hno (by rw [← heq]; exact Nat.lt_succ_self k))
          rw [h1, h2, h3, G.zero_add]
        | inr hgt =>
          have h1 : (if j < k then ψ (powGet hqd GV.zero k (pairFst hqd u) j) else G.zero) = G.zero := by
            split
            · next hlt => exact False.elim (Nat.not_lt.mpr hge hlt)
            · rfl
          have h2 : (if j = k then E 0 0 (ψ (pairSnd hqd u)) else G.zero) = G.zero := by
            split
            · next heq => exact False.elim (Nat.ne_of_gt hgt heq)
            · rfl
          have h3 : (if j < k + 1 then ψ (if (j == k) = true then pairSnd hqd u else powGet hqd GV.zero k (pairFst hqd u) j) else G.zero) =
                    G.zero := by
            split
            · next hlt2 => exact False.elim (Nat.not_lt.mpr hgt hlt2)
            · rfl
          rw [h1, h2, h3, G.add_zero]
  have hpowGet_unlift : ∀ (k j : Nat), j < k → ∀ x : Fin m,
      powGet hqd GV.zero k (unliftAux k x) j = φInv (proj0 (E 0 j x)) := by
    intro k
    induction k with
    | zero => intro j hj; exact False.elim (Nat.not_lt_zero j hj)
    | succ k ih =>
      intro j hj x
      unfold powGet
      change (if (j == k) = true then pairSnd hqd (pairEnc (unliftAux k x) (φInv (proj0 (E 0 k x))))
              else powGet hqd GV.zero k (pairFst hqd (pairEnc (unliftAux k x) (φInv (proj0 (E 0 k x))))) j) = _
      rw [pairSnd_enc, pairFst_enc]
      cases hjk : (j == k) with
      | true => rw [ite_bool_true, nat_beq_eq_true hjk]
      | false =>
        rw [ite_bool_false]
        have hj_lt : j < k := by
          cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with
          | inl hlt => exact hlt
          | inr heq => exact False.elim (Bool.noConfusion (hjk.symm.trans (nat_beq_of_eq heq)))
        exact ih j hj_lt x
  have hunlift_lift : ∀ u : Fin ((q ^ d) ^ n), unliftAux n (liftAux n u) = u := fun u => by
    apply pow_ext hqd GV n
    intro j hj
    rw [hpowGet_unlift n j hj, hE0_liftAux n j (Nat.le_refl n) hj u]
    have h1 : (if j < n then ψ (powGet hqd GV.zero n u j) else G.zero) = ψ (powGet hqd GV.zero n u j) := by
      split
      · rfl
      · next hno => exact False.elim (hno hj)
    rw [h1]
    change φInv (proj0 (inc0 (φ (powGet hqd GV.zero n u j)))) = _
    rw [hproj_inc, hφInv_φ]
  have hlift_unlift_aux : ∀ (k : Nat), k ≤ n → ∀ x : Fin m,
      liftAux k (unliftAux k x) = sumFinG G (fun i => E i i x) k := by
    intro k
    induction k with
    | zero => intro _ _; rfl
    | succ k ih =>
      intro hk1 x
      have hk_lt : k < n := Nat.lt_of_succ_le hk1
      change G.add (liftAux k (pairFst hqd (pairEnc (unliftAux k x) (φInv (proj0 (E 0 k x))))))
                   (E k 0 (ψ (pairSnd hqd (pairEnc (unliftAux k x) (φInv (proj0 (E 0 k x))))))) =
             G.add (sumFinG G (fun i => E i i x) k) (E k k x)
      rw [pairFst_enc, pairSnd_enc, ih (Nat.le_of_lt hk_lt) x]
      have hmid : ψ (φInv (proj0 (E 0 k x))) = E 0 k x := by
        change inc0 (φ (φInv (proj0 (E 0 k x)))) = E 0 k x
        rw [hφ_φInv, hinc_proj, hE_mul 0 0 0 k hn0 hn0 hn0 hk_lt x]
        split
        · rfl
        · next hne => exact False.elim (hne rfl)
      rw [hmid, hE_mul k 0 0 k hk_lt hn0 hn0 hk_lt x]
      split
      · rfl
      · next hne => exact False.elim (hne rfl)
  have hlift_unlift : ∀ x : Fin m, liftAux n (unliftAux n x) = x := fun x => by
    rw [hlift_unlift_aux n (Nat.le_refl n) x, hE_sum x]
  have hm_eq : m = q ^ (n * d) := by
    have hbij : (q ^ d) ^ n = m := fin_bij_eq (liftAux n) (unliftAux n) hunlift_lift hlift_unlift
    rw [← hbij, ← Nat.pow_mul, Nat.mul_comm d n]
  have hlift_add_aux : ∀ (k : Nat), k ≤ n → ∀ u v : Fin ((q ^ d) ^ k),
      liftAux k ((powAbFin hqd GV k).add u v) = G.add (liftAux k u) (liftAux k v) := by
    intro k
    induction k with
    | zero => intro _ _ _; exact (G.add_zero G.zero).symm
    | succ k ih =>
      intro hk1 u v
      have hk_lt : k < n := Nat.lt_of_succ_le hk1
      change G.add (liftAux k (pairFst hqd (pairEnc _ _))) (E k 0 (ψ (pairSnd hqd (pairEnc _ _)))) =
             G.add (G.add (liftAux k (pairFst hqd u)) (E k 0 (ψ (pairSnd hqd u))))
                   (G.add (liftAux k (pairFst hqd v)) (E k 0 (ψ (pairSnd hqd v))))
      rw [pairFst_enc, pairSnd_enc, ih (Nat.le_of_lt hk_lt), hψ_add, hE_endo k 0 hk_lt hn0]
      rw [G.add_assoc (liftAux k (pairFst hqd u)),
          ← G.add_assoc (liftAux k (pairFst hqd v)) (E k 0 (ψ (pairSnd hqd u))),
          G.add_comm (liftAux k (pairFst hqd v)) (E k 0 (ψ (pairSnd hqd u))),
          G.add_assoc (E k 0 (ψ (pairSnd hqd u))),
          ← G.add_assoc (liftAux k (pairFst hqd u))]
  have hlift_smul_aux : ∀ (k : Nat), k ≤ n → ∀ (c : Fin q) (u : Fin ((q ^ d) ^ k)),
      liftAux k (powSmul F d k c u) = smul c (liftAux k u) := by
    intro k
    induction k with
    | zero => intro _ c _; exact (V.smul_zero_vec c).symm
    | succ k ih =>
      intro hk1 c u
      have hk_lt : k < n := Nat.lt_of_succ_le hk1
      change G.add (liftAux k (pairFst hqd (pairEnc _ _))) (E k 0 (ψ (pairSnd hqd (pairEnc _ _)))) =
             smul c (G.add (liftAux k (pairFst hqd u)) (E k 0 (ψ (pairSnd hqd u))))
      rw [pairFst_enc, pairSnd_enc, ih (Nat.le_of_lt hk_lt), hψ_smul, hE_smul k 0 hk_lt hn0, V.smul_add_vec]
  have hlift_E : ∀ i j, i < n → j < n → ∀ u : Fin ((q ^ d) ^ n),
      liftAux n (powMatUnit hqd GV.zero n i j u) = E i j (liftAux n u) := fun i j hi hj u => by
    -- Prove equality after applying `unliftAux n` (since `unliftAux n` is injective)!
    have hcheck : ∀ r : Nat, r < n →
        E 0 r (liftAux n (powMatUnit hqd GV.zero n i j u)) = E 0 r (E i j (liftAux n u)) := fun r hr => by
      rw [hE0_liftAux n r (Nat.le_refl n) hr]
      have h1 : (if r < n then ψ (powGet hqd GV.zero n (powMatUnit hqd GV.zero n i j u) r) else G.zero) =
                ψ (powGet hqd GV.zero n (powMatUnit hqd GV.zero n i j u) r) := by
        split
        · rfl
        · next hno => exact False.elim (hno hr)
      rw [h1]
      unfold powMatUnit
      rw [powGet_single hqd GV n i r _ hi, hE_mul 0 r i j hn0 hr hi hj (liftAux n u)]
      split
      · next hri =>
        rw [hE0_liftAux n j (Nat.le_refl n) hj u]
        split
        · rfl
        · next hno => exact False.elim (hno hj)
      · exact hψ_zero
    have hunl : unliftAux n (liftAux n (powMatUnit hqd GV.zero n i j u)) =
                unliftAux n (E i j (liftAux n u)) := by
      apply pow_ext hqd GV n
      intro r hr
      rw [hpowGet_unlift n r hr, hpowGet_unlift n r hr, hcheck r hr]
    have hfinal := congrArg (liftAux n) hunl
    rw [hlift_unlift, hlift_unlift] at hfinal
    exact hfinal
  exact ⟨d, liftAux n, unliftAux n, hm_eq, hunlift_lift, hlift_unlift,
         hlift_add_aux n (Nat.le_refl n), hlift_smul_aux n (Nat.le_refl n), hlift_E⟩

private theorem nsmul_prodAbFin {M N : Nat} (hN : 0 < N)
    (G₁ : AbGroup (Fin M)) (G₂ : AbGroup (Fin N)) (r : Nat) (x : Fin (M * N)) :
    nsmul (prodAbFin hN G₁ G₂) r x =
    pairEnc (nsmul G₁ r (pairFst hN x)) (nsmul G₂ r (pairSnd hN x)) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    change pairEnc (G₁.add (pairFst hN x) (pairFst hN (nsmul (prodAbFin hN G₁ G₂) r x)))
                   (G₂.add (pairSnd hN x) (pairSnd hN (nsmul (prodAbFin hN G₁ G₂) r x))) = _
    rw [ih, pairFst_enc, pairSnd_enc]; rfl

/-- Verify that the canonical model `canonMnStar (finFieldPrime p hp) d n` satisfies
    `AllMnSingleAxiom n [charPPoly p]` for EVERY `n ≥ 2`, EVERY prime `p`, and EVERY `d : Nat`! -/
theorem canonMn_satisfies_AllMn_Fp {p : Nat} (hp : IsPrime p) {n : Nat} (hn : 2 ≤ n) (d : Nat) :
    AllMnSingleAxiom n [charPPoly p] (canonMnStar (finFieldPrime p hp) d n) := by
  let F := finFieldPrime p hp
  let hqd : 0 < p ^ d := nat_pow_pos F.q_pos d
  let GV := vecAbGroup F d
  let G := powAbFin hqd GV n
  let E : Nat → Nat → Fin ((p ^ d) ^ n) → Fin ((p ^ d) ^ n) := powMatUnit hqd GV.zero n
  have hE_endo : ∀ i j, IsAddEndo G (E i j) := fun i j => powMatUnit_endo hqd GV n i j
  have hExp_vec : ∀ (k : Nat) (u : Fin (p ^ k)), nsmul (vecAbGroup F k) p u = (vecAbGroup F k).zero := by
    intro k
    induction k with
    | zero =>
      intro u
      exact Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (nsmul (vecAbGroup F 0) p u).2))
    | succ k ih =>
      intro u
      have hns := nsmul_prodAbFin F.q_pos (vecAbGroup F k) (abFin p F.q_pos) p u
      change nsmul (prodAbFin F.q_pos (vecAbGroup F k) (abFin p F.q_pos)) p u = _
      rw [hns, ih]
      have hp_fin : nsmul (abFin p F.q_pos) p (pairSnd F.q_pos u) = (abFin p F.q_pos).zero := by
        have hmul : ∀ (r : Nat) (x : Fin p), (nsmul (abFin p F.q_pos) r x).1 = (r * x.1) % p := by
          intro r x
          induction r with
          | zero => change 0 = (0 * x.1) % p; rw [Nat.zero_mul, Nat.zero_mod]
          | succ r ihr =>
            change (x.1 + (nsmul (abFin p F.q_pos) r x).1) % p = ((r + 1) * x.1) % p
            rw [ihr, Nat.add_mod_mod, Nat.succ_mul, Nat.add_comm]
        exact Fin.ext (by rw [hmul, Nat.mul_mod_right]; rfl)
      rw [hp_fin]; rfl
  have hExp : ∀ u : Fin ((p ^ d) ^ n), nsmul G p u = G.zero := by
    have hpow_exp : ∀ (k : Nat) (u : Fin ((p ^ d) ^ k)),
        nsmul (powAbFin hqd GV k) p u = (powAbFin hqd GV k).zero := by
      intro k
      induction k with
      | zero => intro u; exact Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (nsmul (powAbFin hqd GV 0) p u).2))
      | succ k ih =>
        intro u
        have hns := nsmul_prodAbFin hqd (powAbFin hqd GV k) GV p u
        change nsmul (prodAbFin hqd (powAbFin hqd GV k) GV) p u = _
        rw [hns, ih, hExp_vec d]; rfl
    exact hpow_exp n
  have hCharRel : ∀ (A B : Fin ((p ^ d) ^ n) → Fin ((p ^ d) ^ n)) (r : NCPoly),
      r ∈ [charPPoly p] → ∀ x, evalNCPoly G A B r x = G.zero := fun A B r hr x => by
    cases hr with
    | head =>
      change G.add (nsmul G p x) G.zero = G.zero
      rw [hExp x, G.add_zero]
    | tail _ h => cases h
  cases Nat.eq_or_lt_of_le hn with
  | inl hn2 =>
    subst hn2
    change M2ZSingleAxiom [charPPoly p] (canonMnStar F d 2)
    have hA_eq : ∀ u, canonMnA F d 2 u = E 1 0 u := fun _ => rfl
    have hB_eq : ∀ u, canonMnB F d 2 u = G.sub (E 0 1 u) (E 1 0 u) := fun _ => rfl
    have hA_endo : IsAddEndo G (canonMnA F d 2) := hE_endo 1 0
    have hB_endo : IsAddEndo G (canonMnB F d 2) := fun u v => by
      rw [hB_eq, hB_eq, hB_eq, hE_endo 0 1, hE_endo 1 0]
      rw [G.sub_eq, G.sub_eq, G.sub_eq, G.neg_add_distrib,
          G.add_assoc (E 0 1 u) (E 0 1 v), ← G.add_assoc (E 0 1 v) (G.neg (E 1 0 u)),
          G.add_comm (E 0 1 v) (G.neg (E 1 0 u)), G.add_assoc (G.neg (E 1 0 u)),
          ← G.add_assoc (E 0 1 u)]
    apply (m2Z_universal_single_axiom_realization G.zero [charPPoly p] (canonMnStar F d 2)).mpr
    refine ⟨G, canonMnA F d 2, canonMnB F d 2, hA_endo, hB_endo, fun _ _ => rfl, ?_, ?_, ?_, hCharRel _ _⟩
    · intro x
      rw [hA_eq, hA_eq]
      dsimp only [E]
      rw [powMatUnit_mul hqd GV 2 1 0 1 0 (by decide) x]
      split
      · next h => cases h
      · rfl
    · intro x
      rw [hB_eq, hB_eq, (hE_endo 0 1).map_sub, (hE_endo 1 0).map_sub]
      dsimp only [E]
      rw [powMatUnit_mul hqd GV 2 0 1 0 1 (by decide) x,
          powMatUnit_mul hqd GV 2 0 1 1 0 (by decide) x,
          powMatUnit_mul hqd GV 2 1 0 0 1 (by decide) x,
          powMatUnit_mul hqd GV 2 1 0 1 0 (by decide) x]
      have hsum : G.add (E 0 0 x) (E 1 1 x) = x := by
        have hs := powMatUnit_sum hqd GV 2 x
        change G.add (G.add G.zero (E 0 0 x)) (E 1 1 x) = x at hs
        rw [G.zero_add] at hs; exact hs
      have hf1 : (if 1 = 0 then powMatUnit hqd GV.zero 2 0 1 x else G.zero) = G.zero := by
        split
        · next h => cases h
        · rfl
      have hf2 : (if 1 = 1 then powMatUnit hqd GV.zero 2 0 0 x else G.zero) = E 0 0 x := by
        split
        · rfl
        · next h => exact False.elim (h rfl)
      have hf3 : (if 0 = 0 then powMatUnit hqd GV.zero 2 1 1 x else G.zero) = E 1 1 x := by
        split
        · rfl
        · next h => exact False.elim (h rfl)
      have hf4 : (if 0 = 1 then powMatUnit hqd GV.zero 2 1 0 x else G.zero) = G.zero := by
        split
        · next h => cases h
        · rfl
      rw [hf1, hf2, hf3, hf4, G.zero_sub, G.sub_zero, G.sub_eq, ← G.neg_add_distrib, hsum]
    · intro x
      simp only [hA_eq, hB_eq]
      rw [(hE_endo 1 0).map_sub]
      dsimp only [E]
      rw [powMatUnit_mul hqd GV 2 1 0 0 1 (by decide) x,
          powMatUnit_mul hqd GV 2 1 0 1 0 (by decide) x,
          powMatUnit_mul hqd GV 2 0 1 1 0 (by decide) x]
      have hsum : G.add (E 0 0 x) (E 1 1 x) = x := by
        have hs := powMatUnit_sum hqd GV 2 x
        change G.add (G.add G.zero (E 0 0 x)) (E 1 1 x) = x at hs
        rw [G.zero_add] at hs; exact hs
      have hf1 : (if 0 = 0 then powMatUnit hqd GV.zero 2 1 1 x else G.zero) = E 1 1 x := by
        split
        · rfl
        · next h => exact False.elim (h rfl)
      have hf2 : (if 0 = 1 then powMatUnit hqd GV.zero 2 1 0 x else G.zero) = G.zero := by
        split
        · next h => cases h
        · rfl
      have hf3 : (if 1 = 1 then powMatUnit hqd GV.zero 2 0 0 x else G.zero) = E 0 0 x := by
        split
        · rfl
        · next h => exact False.elim (h rfl)
      rw [hf1, hf2, hf3, G.sub_zero, G.sub_zero, G.add_comm, hsum]
  | inr hgt2 =>
    have hn3 : 3 ≤ n := hgt2
    have hpos : 0 < n := Nat.lt_of_lt_of_le (by decide : 0 < 3) hn3
    have hne2 : (n == 2) = false := by
      cases h : (n == 2) with
      | false => rfl
      | true => rw [nat_beq_eq_true h] at hn3; exact False.elim ((by decide : ¬ (3 ≤ 2)) hn3)
    unfold AllMnSingleAxiom; rw [hne2, ite_bool_false]
    let A := canonMnA F d n
    let B := canonMnB F d n
    have hA_def : ∀ u, A u = sumFinG G (fun i => E ((i + 1) % n) i u) n := fun u => by
      dsimp only [A, canonMnA]; rw [hne2, ite_bool_false]
    have hA_endo : IsAddEndo G A := fun u v => by
      rw [hA_def, hA_def, hA_def, ← sumFinG_add]
      exact sumFinG_congr G n (fun i _ => hE_endo ((i + 1) % n) i u v)
    have hB_endo : IsAddEndo G B := fun u v => by
      change G.sub (E 0 1 (G.add u v)) (A (G.add u v)) =
             G.add (G.sub (E 0 1 u) (A u)) (G.sub (E 0 1 v) (A v))
      rw [hE_endo 0 1, hA_endo, G.sub_eq, G.sub_eq, G.sub_eq, G.neg_add_distrib,
          G.add_assoc (E 0 1 u) (E 0 1 v), ← G.add_assoc (E 0 1 v) (G.neg (A u)),
          G.add_comm (E 0 1 v) (G.neg (A u)), G.add_assoc (G.neg (A u)), ← G.add_assoc (E 0 1 u)]
    have hN_eq : ∀ u, G.add (A u) (B u) = E 0 1 u := fun u => by
      change G.add (A u) (G.sub (E 0 1 u) (A u)) = E 0 1 u
      rw [G.add_comm, G.sub_add_cancel]
    have hA_get : ∀ (u : Fin ((p ^ d) ^ n)) (j : Nat), j < n →
        powGet hqd GV.zero n (A u) j = powGet hqd GV.zero n u ((j + (n - 1)) % n) := fun u j hj => by
      rw [hA_def]
      -- Compute coordinate `j` of `∑_{i<n} E ((i+1)%n) i u`!
      let target := (j + (n - 1)) % n
      have htarget_lt : target < n := Nat.mod_lt _ hpos
      have htarget_succ : (target + 1) % n = j := by
        change ((j + (n - 1)) % n + 1) % n = j
        rw [Nat.mod_add_mod, Nat.add_assoc, Nat.sub_add_cancel hpos, Nat.add_mod_right, Nat.mod_eq_of_lt hj]
      have huniq : ∀ i : Nat, i < n → ((i + 1) % n = j ↔ i = target) := fun i hi => by
        constructor
        · intro heq
          have hs : i + n = (i + 1) + (n - 1) := by
            calc i + n = i + ((n - 1) + 1) := by rw [Nat.sub_add_cancel hpos]
              _ = i + (1 + (n - 1)) := by rw [Nat.add_comm (n - 1) 1]
              _ = (i + 1) + (n - 1) := (Nat.add_assoc i 1 (n - 1)).symm
          have h1 : (i + n) % n = (j + (n - 1)) % n := by
            calc (i + n) % n = ((i + 1) + (n - 1)) % n := by rw [hs]
              _ = ((i + 1) % n + (n - 1) % n) % n := Nat.add_mod _ _ _
              _ = (j + (n - 1) % n) % n := by rw [heq]
              _ = (j + (n - 1)) % n := by rw [Nat.add_mod_mod]
          rw [Nat.add_mod_right, Nat.mod_eq_of_lt hi] at h1
          exact h1
        · intro heq; rw [heq]; exact htarget_succ
      have hsum_get : ∀ (k : Nat), k ≤ n →
          powGet hqd GV.zero n (sumFinG G (fun i => E ((i + 1) % n) i u) k) j =
          if target < k then powGet hqd GV.zero n u target else GV.zero := by
        intro k hk
        induction k with
        | zero =>
          change powGet hqd GV.zero n (powAbFin hqd GV n).zero j = _
          rw [powGet_zero]
          split
          · next h => exact False.elim (Nat.not_lt_zero _ h)
          · rfl
        | succ k ih =>
          have hk_lt : k < n := Nat.lt_of_succ_le hk
          change powGet hqd GV.zero n (G.add (sumFinG G _ k) (E ((k + 1) % n) k u)) j = _
          rw [powGet_add, ih (Nat.le_of_lt hk_lt)]
          dsimp only [E, powMatUnit]
          rw [powGet_single hqd GV n ((k + 1) % n) j _ (Nat.mod_lt _ hpos)]
          cases Nat.lt_or_ge target k with
          | inl hlt =>
            have hlt2 : target < k + 1 := Nat.lt_trans hlt (Nat.lt_succ_self k)
            have h1 : (if target < k then powGet hqd GV.zero n u target else GV.zero) = powGet hqd GV.zero n u target := by
              split
              · rfl
              · next hno => exact False.elim (hno hlt)
            have h2 : (if j = (k + 1) % n then powGet hqd GV.zero n u k else GV.zero) = GV.zero := by
              split
              · next heq => exact False.elim (Nat.ne_of_lt hlt ((huniq k hk_lt).mp heq.symm).symm)
              · rfl
            have h3 : (if target < k + 1 then powGet hqd GV.zero n u target else GV.zero) = powGet hqd GV.zero n u target := by
              split
              · rfl
              · next hno => exact False.elim (hno hlt2)
            rw [h1, h2, h3, GV.add_zero]
          | inr hge =>
            cases Nat.eq_or_lt_of_le hge with
            | inl heq =>
              have h1 : (if target < k then powGet hqd GV.zero n u target else GV.zero) = GV.zero := by
                split
                · next hlt => exact False.elim (Nat.not_lt.mpr hge hlt)
                · rfl
              have h2 : (if j = (k + 1) % n then powGet hqd GV.zero n u k else GV.zero) = powGet hqd GV.zero n u target := by
                split
                · rw [heq]
                · next hne => exact False.elim (hne ((huniq k hk_lt).mpr heq).symm)
              have h3 : (if target < k + 1 then powGet hqd GV.zero n u target else GV.zero) = powGet hqd GV.zero n u target := by
                split
                · rfl
                · next hno => exact False.elim (hno (by rw [← heq]; exact Nat.lt_succ_self k))
              rw [h1, h2, h3, GV.zero_add]
            | inr hgt =>
              have h1 : (if target < k then powGet hqd GV.zero n u target else GV.zero) = GV.zero := by
                split
                · next hlt => exact False.elim (Nat.not_lt.mpr hge hlt)
                · rfl
              have h2 : (if j = (k + 1) % n then powGet hqd GV.zero n u k else GV.zero) = GV.zero := by
                split
                · next heq => exact False.elim (Nat.ne_of_gt hgt ((huniq k hk_lt).mp heq.symm).symm)
                · rfl
              have h3 : (if target < k + 1 then powGet hqd GV.zero n u target else GV.zero) = GV.zero := by
                split
                · next hlt2 => exact False.elim (Nat.not_lt.mpr hgt hlt2)
                · rfl
              rw [h1, h2, h3, GV.add_zero]
      have hres := hsum_get n (Nat.le_refl n)
      rw [hres]
      split
      · rfl
      · next hno => exact False.elim (hno htarget_lt)
    have hIterA_get : ∀ (k : Nat) (u : Fin ((p ^ d) ^ n)) (j : Nat), j < n →
        powGet hqd GV.zero n (iter A k u) j = powGet hqd GV.zero n u ((j + (n - 1) * k) % n) := by
      intro k
      induction k with
      | zero => intro u j hj; rw [Nat.mul_zero, Nat.add_zero, Nat.mod_eq_of_lt hj]; rfl
      | succ k ih =>
        intro u j hj
        change powGet hqd GV.zero n (A (iter A k u)) j = _
        rw [hA_get _ j hj, ih u ((j + (n - 1)) % n) (Nat.mod_lt _ hpos),
            Nat.mod_add_mod, Nat.mul_succ, Nat.add_assoc j (n - 1), Nat.add_comm (n - 1) ((n - 1) * k)]
    have hAn : ∀ x, iter A n x = x := fun x => pow_ext hqd GV n _ _ (fun j hj => by
      rw [hIterA_get n x j hj, Nat.mul_comm (n - 1) n, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hj])
    have hShift1 : (1 + (n - 1) * 1) % n = 0 := by
      rw [Nat.mul_one, Nat.add_comm, Nat.sub_add_cancel hpos, Nat.mod_self]
    have hShift_k_eq0 : ∀ k : Nat, k < n → ((1 + (n - 1) * k) % n = 0 ↔ k = 1) := fun k hk => by
      have hkey : (1 + (n - 1) * k) + k = 1 + n * k := by
        have hn1 : (n - 1) + 1 = n := Nat.sub_add_cancel hpos
        rw [Nat.add_assoc 1 ((n - 1) * k) k]
        have hstep : (n - 1) * k + k = n * k := by
          calc (n - 1) * k + k = (n - 1) * k + 1 * k := by rw [Nat.one_mul]
            _ = ((n - 1) + 1) * k := (Nat.add_mul _ _ _).symm
            _ = n * k := by rw [hn1]
        rw [hstep]
      constructor
      · intro h0
        have h1 : ((1 + (n - 1) * k) + k) % n = k := by
          rw [Nat.add_mod, h0, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hk]
        have h2 : (1 + n * k) % n = 1 := by
          rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (by decide : 1 < 3) hn3)]
        rw [hkey, h2] at h1; exact h1.symm
      · intro hk1; subst hk1; exact hShift1
    have hNAN : ∀ x, G.add (A (A (G.add (A x) (B x)))) (B (A (G.add (A x) (B x)))) = G.add (A x) (B x) := fun x => by
      rw [hN_eq, hN_eq]
      apply pow_ext hqd GV n; intro j hj
      dsimp only [E, powMatUnit]
      rw [powGet_single hqd GV n 0 j _ hpos, powGet_single hqd GV n 0 j _ hpos]
      split
      · change powGet hqd GV.zero n (iter A 1 (powSingle hqd GV.zero n 0 (powGet hqd GV.zero n x 1))) 1 = _
        rw [hIterA_get 1 _ 1 (Nat.lt_of_lt_of_le (by decide : 1 < 3) hn3), hShift1,
            powGet_single hqd GV n 0 0 _ hpos]
        split
        · rfl
        · next hno => exact False.elim (hno rfl)
      · rfl
    have hNAkN : ∀ k, k < n → k ≠ 1 → ∀ x,
        G.add (A (iter A k (G.add (A x) (B x)))) (B (iter A k (G.add (A x) (B x)))) = G.zero := fun k hk hne x => by
      rw [hN_eq, hN_eq]
      apply pow_ext hqd GV n; intro j hj
      rw [powGet_zero]
      dsimp only [E, powMatUnit]
      rw [powGet_single hqd GV n 0 j _ hpos]
      split
      · rw [hIterA_get k _ 1 (Nat.lt_of_lt_of_le (by decide : 1 < 3) hn3),
            powGet_single hqd GV n 0 _ _ hpos]
        split
        · next h0 => exact False.elim (hne ((hShift_k_eq0 k hk).mp h0))
        · rfl
      · rfl
    have hSumEii : ∀ x, sumFinG G (fun i => iter A i (G.add (A (iter A (n + 1 - i) x)) (B (iter A (n + 1 - i) x)))) n = x := fun x => by
      have hterm : ∀ i, i < n → iter A i (G.add (A (iter A (n + 1 - i) x)) (B (iter A (n + 1 - i) x))) = E i i x := fun i hi => by
        rw [hN_eq]
        apply pow_ext hqd GV n; intro j hj
        rw [hIterA_get i _ j hj]
        dsimp only [E, powMatUnit]
        rw [powGet_single hqd GV n 0 _ _ hpos, powGet_single hqd GV n i j _ hi]
        have hji : (j + (n - 1) * i) % n = 0 ↔ j = i := by
          have hkey : (j + (n - 1) * i) + i = j + n * i := by
            have hn1 : (n - 1) + 1 = n := Nat.sub_add_cancel hpos
            rw [Nat.add_assoc j ((n - 1) * i) i]
            have hs : (n - 1) * i + i = n * i := by
              calc (n - 1) * i + i = (n - 1) * i + 1 * i := by rw [Nat.one_mul]
                _ = ((n - 1) + 1) * i := (Nat.add_mul _ _ _).symm
                _ = n * i := by rw [hn1]
            rw [hs]
          constructor
          · intro h0
            have h1 : ((j + (n - 1) * i) + i) % n = i := by
              rw [Nat.add_mod, h0, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hi]
            have h2 : (j + n * i) % n = j := by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hj]
            rw [hkey, h2] at h1; exact h1
          · intro heq; subst heq
            have hs : j + (n - 1) * j = n * j := by
              have hn1 : 1 + (n - 1) = n := by rw [Nat.add_comm]; exact Nat.sub_add_cancel hpos
              calc j + (n - 1) * j = 1 * j + (n - 1) * j := by rw [Nat.one_mul]
                _ = (1 + (n - 1)) * j := (Nat.add_mul _ _ _).symm
                _ = n * j := by rw [hn1]
            rw [hs, Nat.mul_mod_right]
        split
        · next h0 =>
          have hjeq : j = i := hji.mp h0
          split
          · rw [hIterA_get (n + 1 - i) x 1 (Nat.lt_of_lt_of_le (by decide : 1 < 3) hn3)]
            have hi_idx : (1 + (n - 1) * (n + 1 - i)) % n = i := by
              have hi_le : i ≤ n + 1 := Nat.le_of_lt (Nat.lt_trans hi (Nat.lt_succ_self n))
              have hkey : (1 + (n - 1) * (n + 1 - i)) + (n + 1 - i) = 1 + n * (n + 1 - i) := by
                have hn1 : (n - 1) + 1 = n := Nat.sub_add_cancel hpos
                rw [Nat.add_assoc 1]
                have hs : (n - 1) * (n + 1 - i) + (n + 1 - i) = n * (n + 1 - i) := by
                  calc (n - 1) * (n + 1 - i) + (n + 1 - i) = (n - 1) * (n + 1 - i) + 1 * (n + 1 - i) := by rw [Nat.one_mul]
                    _ = ((n - 1) + 1) * (n + 1 - i) := (Nat.add_mul _ _ _).symm
                    _ = n * (n + 1 - i) := by rw [hn1]
                rw [hs]
              have hadd_i : (1 + (n - 1) * (n + 1 - i)) + (n + 1) = i + (1 + n * (n + 1 - i)) := by
                have h := congrArg (fun t => t + i) hkey
                rw [Nat.add_assoc (1 + (n - 1) * (n + 1 - i)), Nat.sub_add_cancel hi_le, Nat.add_comm _ i] at h
                exact h
              have hm := congrArg (fun t => t % n) hadd_i
              rw [Nat.add_mod (1 + (n - 1) * (n + 1 - i)) (n + 1), Nat.add_mod_left n 1,
                  ← Nat.add_assoc i 1 (n * (n + 1 - i)), Nat.add_mul_mod_self_left, Nat.add_mod i 1] at hm
              let X := (1 + (n - 1) * (n + 1 - i)) % n
              have h1mod : 1 % n = 1 := Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (by decide : 1 < 3) hn3)
              have hX1 : (X + 1) % n = (i + 1) % n := by
                have hL : (X + 1) % n = ((1 + (n - 1) * (n + 1 - i)) % n + 1 % n) % n := by
                  change ((1 + (n - 1) * (n + 1 - i)) % n + 1) % n = _; rw [h1mod]
                rw [hL, Nat.add_mod i 1]; exact hm
              have hcancel : ∀ a b : Nat, a < n → b < n → (a + 1) % n = (b + 1) % n → a = b := by
                intro a b ha hb hab
                cases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt ha) with
                | inl ha1 =>
                  have ha1' : a + 1 < n := ha1
                  rw [Nat.mod_eq_of_lt ha1'] at hab
                  cases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt hb) with
                  | inl hb1 => have hb1' : b + 1 < n := hb1; rw [Nat.mod_eq_of_lt hb1'] at hab; exact Nat.succ.inj hab
                  | inr hb1 => have hb1' : b + 1 = n := hb1; rw [hb1', Nat.mod_self] at hab; exact False.elim (Nat.noConfusion hab)
                | inr ha1 =>
                  have ha1' : a + 1 = n := ha1
                  rw [ha1', Nat.mod_self] at hab
                  cases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt hb) with
                  | inl hb1 => have hb1' : b + 1 < n := hb1; rw [Nat.mod_eq_of_lt hb1'] at hab; exact False.elim (Nat.noConfusion hab.symm)
                  | inr hb1 => have hb1' : b + 1 = n := hb1; exact Nat.succ.inj (ha1'.trans hb1'.symm)
              exact hcancel X i (Nat.mod_lt _ hpos) hi hX1
            rw [hi_idx]
          · next hne => exact False.elim (hne hjeq)
        · next hnz =>
          split
          · next hjeq => exact False.elim (hnz (hji.mpr hjeq))
          · rfl
      rw [sumFinG_congr G n hterm, powMatUnit_sum hqd GV n x]
    apply (mnZ_universal_single_axiom_realization G.zero hn3 [charPPoly p] (canonMnStar F d n)).mpr
    exact ⟨G, A, B, hA_endo, hB_endo, fun _ _ => rfl, ⟨hAn, hNAN, hNAkN, hSumEii⟩, hCharRel A B⟩

/-- **THEOREM 1.12 (EXACT FINITE SPECTRUM `{p^(nd)}` AND UNCONDITIONAL FINITE CATEGORICITY FOR EVERY `M_n(𝔽_p)` — ALL `n ≥ 2`, ALL PRIMES `p` INCLUDING `p = 2`!):**
    For EVERY matrix dimension `n ≥ 2`, EVERY prime `p` (`p = 2, 3, 5, 7, ...`), and EVERY finite size `m ≥ 1`:
    1. **Exact Finite Spectrum:** There exists a magma `(Fin m, star)` satisfying the single pure-magma
       identity `AllMnSingleAxiom n [charPPoly p]` **if and only if** `m = p ^ (n * d)` for some `d : Nat`!
    2. **Unconditional Finite Categoricity:** ANY two models `star₁, star₂` of
       `AllMnSingleAxiom n [charPPoly p]` on `Fin m` are **isomorphic as magmas**! -/
theorem all_Mn_Fp_exact_spectrum_and_categorical {p n m : Nat} (hp : IsPrime p)
    (hn : 2 ≤ n) (hm : 1 ≤ m) :
    ((∃ star : Fin m → Fin m → Fin m, AllMnSingleAxiom n [charPPoly p] star) ↔
     (∃ d : Nat, m = p ^ (n * d))) ∧
    (∀ star₁ star₂ : Fin m → Fin m → Fin m,
      AllMnSingleAxiom n [charPPoly p] star₁ →
      AllMnSingleAxiom n [charPPoly p] star₂ →
      MagmaIso star₁ star₂) := by
  let F := finFieldPrime p hp
  -- Extract canonical isomorphism `MagmaIso (canonMnStar F d n) star` for ANY model `star` on `Fin m`!
  have hModelIso : ∀ star : Fin m → Fin m → Fin m, AllMnSingleAxiom n [charPPoly p] star →
      ∃ d : Nat, m = p ^ (n * d) ∧ MagmaIso (canonMnStar F d n) star := by
    intro star hAx
    cases Nat.eq_or_lt_of_le hn with
    | inl hn2 =>
      subst hn2
      change M2ZSingleAxiom [charPPoly p] star at hAx
      obtain ⟨G, A, B, hA, hB, hStar, hA2, hB2, hAntiI, hExtras⟩ :=
        (m2Z_universal_single_axiom_realization ⟨0, hm⟩ [charPPoly p] star).mp hAx
      have hExp : ∀ x : Fin m, nsmul G p x = G.zero := fun x => by
        have h := hExtras (charPPoly p) (.head _) x
        change G.add (nsmul G p x) G.zero = G.zero at h
        rw [G.add_zero] at h; exact h
      have V : FinVecSpace F G (fun c v => nsmul G c.1 v) := finVecSpace_of_prime_exp hp G hExp
      have hU := m2Z_matrix_units_from_AB G hA hB hA2 hB2 hAntiI
      let E : Nat → Nat → Fin m → Fin m := fun i j x =>
        match i, j with
        | 0, 0 => B (A x)
        | 0, 1 => G.add (A x) (B x)
        | 1, 0 => A x
        | _, _ => A (B x)
      have hE_endo : ∀ i j, i < 2 → j < 2 → IsAddEndo G (E i j) := fun i j hi hj => by
        cases i with
        | zero => cases j with
          | zero => intro u v; change B (A (G.add u v)) = G.add (B (A u)) (B (A v)); rw [hA, hB]
          | succ j' => cases j' with
            | zero =>
              intro u v
              change G.add (A (G.add u v)) (B (G.add u v)) = G.add (G.add (A u) (B u)) (G.add (A v) (B v))
              rw [hA, hB, G.add_assoc (A u) (A v), ← G.add_assoc (A v) (B u),
                  G.add_comm (A v) (B u), G.add_assoc (B u) (A v), ← G.add_assoc (A u) (B u)]
            | succ r => exact False.elim (Nat.not_lt_zero r (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hj)))
        | succ i' => cases i' with
          | zero => cases j with
            | zero => exact hA
            | succ j' => cases j' with
              | zero => intro u v; change A (B (G.add u v)) = G.add (A (B u)) (A (B v)); rw [hB, hA]
              | succ r => exact False.elim (Nat.not_lt_zero r (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hj)))
          | succ r => exact False.elim (Nat.not_lt_zero r (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hi)))
      have hE_smul : ∀ i j, i < 2 → j < 2 → ∀ (c : Fin p) (x : Fin m), E i j (nsmul G c.1 x) = nsmul G c.1 (E i j x) :=
        fun i j hi hj c x => (hE_endo i j hi hj).map_nsmul c.1 x
      have hE_mul : ∀ i j k l, i < 2 → j < 2 → k < 2 → l < 2 → ∀ x,
          E i j (E k l x) = if j = k then E i l x else G.zero := by
        intro i j k l hi hj hk hl x
        cases i with
        | zero => cases j with
          | zero => cases k with
            | zero => cases l with
              | zero => exact hU.2.1 x
              | succ l' => cases l' with
                | zero => exact hU.2.2.2.2.2.2.2.2.2.1 x
                | succ r => exact False.elim (Nat.not_lt_zero r (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hl)))
            | succ k' => cases k' with
              | zero => cases l with
                | zero => exact hU.2.2.2.2.2.2.2.2.2.2.2.2.2.1 x
                | succ l' => cases l' with
                  | zero => exact hU.2.2.2.1 x
                  | succ r => exact False.elim (Nat.not_lt_zero r (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hl)))
              | succ r => exact False.elim (Nat.not_lt_zero r (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hk)))
          | succ j' => cases j' with
            | zero => cases k with
              | zero => cases l with
                | zero => exact hU.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 x
                | succ l' => cases l' with
                  | zero => exact hU.2.2.2.2.2.2.2.1 x
                  | succ r => exact False.elim (Nat.not_lt_zero r (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hl)))
              | succ k' => cases k' with
                | zero => cases l with
                  | zero => exact hU.2.2.2.2.2.1 x
                  | succ l' => cases l' with
                    | zero => exact hU.2.2.2.2.2.2.2.2.2.2.1 x
                    | succ r => exact False.elim (Nat.not_lt_zero r (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hl)))
                | succ r => exact False.elim (Nat.not_lt_zero r (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hk)))
            | succ r => exact False.elim (Nat.not_lt_zero r (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hj)))
        | succ i' => cases i' with
          | zero => cases j with
            | zero => cases k with
              | zero => cases l with
                | zero => exact hU.2.2.2.2.2.2.2.2.2.2.2.2.1 x
                | succ l' => cases l' with
                  | zero => exact hU.2.2.2.2.2.2.1 x
                  | succ r => exact False.elim (Nat.not_lt_zero r (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hl)))
              | succ k' => cases k' with
                | zero => cases l with
                  | zero => exact hU.2.2.2.2.2.2.2.2.1 x
                  | succ l' => cases l' with
                    | zero => exact hU.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 x
                    | succ r => exact False.elim (Nat.not_lt_zero r (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hl)))
                | succ r => exact False.elim (Nat.not_lt_zero r (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hk)))
            | succ j' => cases j' with
              | zero => cases k with
                | zero => cases l with
                  | zero => exact hU.2.2.2.2.1 x
                  | succ l' => cases l' with
                    | zero => exact hU.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 x
                    | succ r => exact False.elim (Nat.not_lt_zero r (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hl)))
                | succ k' => cases k' with
                  | zero => cases l with
                    | zero => exact hU.2.2.2.2.2.2.2.2.2.2.2.1 x
                    | succ l' => cases l' with
                      | zero => exact hU.2.2.1 x
                      | succ r => exact False.elim (Nat.not_lt_zero r (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hl)))
                  | succ r => exact False.elim (Nat.not_lt_zero r (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hk)))
              | succ r => exact False.elim (Nat.not_lt_zero r (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hj)))
          | succ r => exact False.elim (Nat.not_lt_zero r (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hi)))
      have hE_sum : ∀ x, sumFinG G (fun i => E i i x) 2 = x := fun x => by
        change G.add (G.add G.zero (B (A x))) (A (B x)) = x
        rw [G.zero_add]; exact hU.1 x
      obtain ⟨d, lift, unlift, hmeq, hgf, hfg, hadd, _, hEeq⟩ :=
        morita_Mn_FinField_iso_and_card (by decide : 2 ≤ 2) F G V E hE_endo hE_smul hE_mul hE_sum
      refine ⟨d, hmeq, lift, unlift, hgf, hfg, fun u v => ?_⟩
      let hqd := nat_pow_pos F.q_pos d
      let Gc := powAbFin hqd (vecAbGroup F d) 2
      have hlift_sub : ∀ x y, lift (Gc.sub x y) = G.sub (lift x) (lift y) := fun x y => by
        have h1 : G.add (lift (Gc.sub x y)) (lift y) = lift x := by rw [← hadd, Gc.sub_add_cancel]
        have h2 := congrArg (fun t => G.sub t (lift y)) h1
        rw [G.add_sub_cancel] at h2; exact h2
      change lift (Gc.add (canonMnA F d 2 u) (Gc.sub (powMatUnit hqd (vecAbGroup F d).zero 2 0 1 v) (canonMnA F d 2 v))) =
             star (lift u) (lift v)
      rw [hadd, hlift_sub]
      change G.add (lift (powMatUnit hqd (vecAbGroup F d).zero 2 1 0 u))
                   (G.sub (lift (powMatUnit hqd (vecAbGroup F d).zero 2 0 1 v))
                          (lift (powMatUnit hqd (vecAbGroup F d).zero 2 1 0 v))) = star (lift u) (lift v)
      rw [hEeq 1 0 (by decide) (by decide) u, hEeq 0 1 (by decide) (by decide) v, hEeq 1 0 (by decide) (by decide) v]
      change G.add (A (lift u)) (G.sub (G.add (A (lift v)) (B (lift v))) (A (lift v))) = star (lift u) (lift v)
      rw [G.add_comm (A (lift v)) (B (lift v)), G.add_sub_cancel, hStar]
    | inr hgt2 =>
      have hn3 : 3 ≤ n := hgt2
      have hne2 : (n == 2) = false := by
        cases h : (n == 2) with
        | false => rfl
        | true => rw [nat_beq_eq_true h] at hn3; exact False.elim ((by decide : ¬ (3 ≤ 2)) hn3)
      unfold AllMnSingleAxiom at hAx; rw [hne2, ite_bool_false] at hAx
      obtain ⟨G, A, B, hA, hB, hStar, hOps, hExtras⟩ :=
        (mnZ_universal_single_axiom_realization ⟨0, hm⟩ hn3 [charPPoly p] star).mp hAx
      have hExp : ∀ x : Fin m, nsmul G p x = G.zero := fun x => by
        have h := hExtras (charPPoly p) (.head _) x
        change G.add (nsmul G p x) G.zero = G.zero at h
        rw [G.add_zero] at h; exact h
      have V : FinVecSpace F G (fun c v => nsmul G c.1 v) := finVecSpace_of_prime_exp hp G hExp
      have hU := mnZ_matrix_units_from_AB hn3 G hA hB hOps
      let E : Nat → Nat → Fin m → Fin m := fun i j x => iter A i (G.add (A (iter A (n + 1 - j) x)) (B (iter A (n + 1 - j) x)))
      have hE_endo : ∀ i j, i < n → j < n → IsAddEndo G (E i j) := fun i j _ _ u v => by
        dsimp only [E]
        rw [iter_endo G hA (n + 1 - j), hA, hB,
            G.add_assoc (A (iter A (n + 1 - j) u)) (A (iter A (n + 1 - j) v)),
            ← G.add_assoc (A (iter A (n + 1 - j) v)) (B (iter A (n + 1 - j) u)),
            G.add_comm (A (iter A (n + 1 - j) v)) (B (iter A (n + 1 - j) u)),
            G.add_assoc (B (iter A (n + 1 - j) u)),
            ← G.add_assoc (A (iter A (n + 1 - j) u)),
            iter_endo G hA i]
      have hE_smul : ∀ i j, i < n → j < n → ∀ (c : Fin p) (x : Fin m), E i j (nsmul G c.1 x) = nsmul G c.1 (E i j x) :=
        fun i j hi hj c x => (hE_endo i j hi hj).map_nsmul c.1 x
      obtain ⟨d, lift, unlift, hmeq, hgf, hfg, hadd, _, hEeq⟩ :=
        morita_Mn_FinField_iso_and_card hn F G V E hE_endo hE_smul hU.1 hU.2.1
      refine ⟨d, hmeq, lift, unlift, hgf, hfg, fun u v => ?_⟩
      let hqd := nat_pow_pos F.q_pos d
      let Gc := powAbFin hqd (vecAbGroup F d) n
      have hlift_sub : ∀ x y, lift (Gc.sub x y) = G.sub (lift x) (lift y) := fun x y => by
        have h1 : G.add (lift (Gc.sub x y)) (lift y) = lift x := by rw [← hadd, Gc.sub_add_cancel]
        have h2 := congrArg (fun t => G.sub t (lift y)) h1
        rw [G.add_sub_cancel] at h2; exact h2
      have hlift_sum : ∀ (f : Nat → Fin ((p ^ d) ^ n)) (k : Nat),
          lift (sumFinG Gc f k) = sumFinG G (fun i => lift (f i)) k := fun f k => by
        induction k with
        | zero =>
          have h0 : lift Gc.zero = G.zero := by
            have h := hadd Gc.zero Gc.zero; rw [Gc.add_zero] at h
            have h2 : G.add (lift Gc.zero) G.zero = G.add (lift Gc.zero) (lift Gc.zero) := by rw [G.add_zero]; exact h
            exact (G.add_left_cancel h2).symm
          exact h0
        | succ k ih =>
          change lift (Gc.add (sumFinG Gc f k) (f k)) = G.add (sumFinG G (fun i => lift (f i)) k) (lift (f k))
          rw [hadd, ih]
      have hlift_A : ∀ x, lift (canonMnA F d n x) = A (lift x) := fun x => by
        dsimp only [canonMnA]; rw [hne2, ite_bool_false, hlift_sum, hU.2.2.1 (lift x)]
        exact sumFinG_congr G n (fun i hi =>
          hEeq ((i + 1) % n) i (Nat.mod_lt _ (Nat.lt_of_lt_of_le (by decide : 0 < 3) hn3)) hi x)
      have hlift_B : ∀ x, lift (canonMnB F d n x) = B (lift x) := fun x => by
        dsimp only [canonMnB]; rw [hlift_sub, hlift_A,
          hEeq 0 1 (Nat.lt_of_lt_of_le (by decide : 0 < 3) hn3) (Nat.lt_of_lt_of_le (by decide : 1 < 3) hn3) x,
          hU.2.2.2 (lift x)]
      change lift (Gc.add (canonMnA F d n u) (canonMnB F d n v)) = star (lift u) (lift v)
      rw [hadd, hlift_A, hlift_B, hStar]
  constructor
  · constructor
    · rintro ⟨star, hAx⟩
      obtain ⟨d, hmeq, _⟩ := hModelIso star hAx
      exact ⟨d, hmeq⟩
    · rintro ⟨d, hmeq⟩
      have hdim : (p ^ d) ^ n = m := by rw [← Nat.pow_mul, Nat.mul_comm d n, ← hmeq]
      let starM : Fin m → Fin m → Fin m := fun u v =>
        finCast hdim (canonMnStar F d n (finCast hdim.symm u) (finCast hdim.symm v))
      have hAxC : AllMnSingleAxiom n [charPPoly p] (canonMnStar F d n) := canonMn_satisfies_AllMn_Fp hp hn d
      -- Transport `AllMnSingleAxiom` along the bijection `finCast hdim : Fin ((p^d)^n) ≃ Fin m`!
      refine ⟨starM, ?_⟩
      cases Nat.eq_or_lt_of_le hn with
      | inl hn2 =>
        subst hn2
        change M2ZSingleAxiom [charPPoly p] starM
        obtain ⟨G, A, B, hA, hB, hStar, hA2, hB2, hAntiI, hExtras⟩ :=
          (m2Z_universal_single_axiom_realization (finCast hdim.symm ⟨0, hm⟩) [charPPoly p] (canonMnStar F d 2)).mp hAxC
        let f := finCast hdim; let g := finCast hdim.symm
        have hfg : ∀ x, f (g x) = x := fun _ => Fin.ext rfl
        have hgf : ∀ u, g (f u) = u := fun _ => Fin.ext rfl
        let G' : AbGroup (Fin m) :=
          { zero := f G.zero
            add x y := f (G.add (g x) (g y))
            neg x := f (G.neg (g x))
            sub x y := f (G.sub (g x) (g y))
            add_assoc x y z := by rw [hgf, hgf, G.add_assoc]
            add_comm x y := by rw [G.add_comm]
            add_zero x := by rw [hgf, G.add_zero, hfg]
            zero_add x := by rw [hgf, G.zero_add, hfg]
            add_neg x := by rw [hgf, G.add_neg]
            sub_eq x y := by rw [hgf, G.sub_eq] }
        let A' : Fin m → Fin m := fun x => f (A (g x))
        let B' : Fin m → Fin m := fun x => f (B (g x))
        apply (m2Z_universal_single_axiom_realization ⟨0, hm⟩ [charPPoly p] starM).mpr
        refine ⟨G', A', B',
          fun x y => by change f (A (g (f (G.add (g x) (g y))))) = f (G.add (g (f (A (g x)))) (g (f (A (g y))))); rw [hgf, hgf, hgf, hA],
          fun x y => by change f (B (g (f (G.add (g x) (g y))))) = f (G.add (g (f (B (g x)))) (g (f (B (g y))))); rw [hgf, hgf, hgf, hB],
          fun x y => by change f (canonMnStar F d 2 (g x) (g y)) = f (G.add (g (f (A (g x)))) (g (f (B (g y))))); rw [hgf, hgf, hStar],
          fun x => by change f (A (g (f (A (g x))))) = f G.zero; rw [hgf, hA2],
          fun x => by change f (B (g (f (B (g x))))) = f (G.neg (g x)); rw [hgf, hB2],
          fun x => by change f (G.add (g (f (A (g (f (B (g x))))))) (g (f (B (g (f (A (g x)))))))) = x; rw [hgf, hgf, hgf, hgf, hAntiI, hfg],
          fun r hr x => by
            cases hr with
            | head =>
              have hns : ∀ k u, nsmul G' k u = f (nsmul G k (g u)) := fun k u => by
                induction k with
                | zero => rfl
                | succ k ih => change f (G.add (g u) (g (nsmul G' k u))) = f (G.add (g u) (nsmul G k (g u))); rw [ih, hgf]
              change G'.add (nsmul G' p x) G'.zero = G'.zero
              rw [hns p x, G'.add_zero]
              have hx := hExtras (charPPoly p) (.head _) (g x)
              change G.add (nsmul G p (g x)) G.zero = G.zero at hx
              rw [G.add_zero] at hx; exact congrArg f hx
            | tail _ h => cases h⟩
      | inr hgt2 =>
        have hn3 : 3 ≤ n := hgt2
        have hne2 : (n == 2) = false := by
          cases h : (n == 2) with
          | false => rfl
          | true => rw [nat_beq_eq_true h] at hn3; exact False.elim ((by decide : ¬ (3 ≤ 2)) hn3)
        unfold AllMnSingleAxiom; rw [hne2, ite_bool_false]
        unfold AllMnSingleAxiom at hAxC; rw [hne2, ite_bool_false] at hAxC
        obtain ⟨G, A, B, hA, hB, hStar, ⟨hAn, hNAN, hNAkN, hSumEii⟩, hExtras⟩ :=
          (mnZ_universal_single_axiom_realization (finCast hdim.symm ⟨0, hm⟩) hn3 [charPPoly p] (canonMnStar F d n)).mp hAxC
        let f := finCast hdim; let g := finCast hdim.symm
        have hfg : ∀ x, f (g x) = x := fun _ => Fin.ext rfl
        have hgf : ∀ u, g (f u) = u := fun _ => Fin.ext rfl
        let G' : AbGroup (Fin m) :=
          { zero := f G.zero
            add x y := f (G.add (g x) (g y))
            neg x := f (G.neg (g x))
            sub x y := f (G.sub (g x) (g y))
            add_assoc x y z := by rw [hgf, hgf, G.add_assoc]
            add_comm x y := by rw [G.add_comm]
            add_zero x := by rw [hgf, G.add_zero, hfg]
            zero_add x := by rw [hgf, G.zero_add, hfg]
            add_neg x := by rw [hgf, G.add_neg]
            sub_eq x y := by rw [hgf, G.sub_eq] }
        let A' : Fin m → Fin m := fun x => f (A (g x))
        let B' : Fin m → Fin m := fun x => f (B (g x))
        have hiterA' : ∀ k x, iter A' k x = f (iter A k (g x)) := fun k x => by
          induction k with
          | zero => exact (hfg x).symm
          | succ k ih => change f (A (g (iter A' k x))) = f (A (iter A k (g x))); rw [ih, hgf]
        have hsum' : ∀ (φ : Nat → Fin ((p ^ d) ^ n)) (k : Nat),
            sumFinG G' (fun i => f (φ i)) k = f (sumFinG G φ k) := fun φ k => by
          induction k with
          | zero => rfl
          | succ k ih => change f (G.add (g (sumFinG G' _ k)) (g (f (φ k)))) = _; rw [ih, hgf, hgf]; rfl
        have hN' : ∀ u : Fin m, G'.add (A' u) (B' u) = f (G.add (A (g u)) (B (g u))) := fun u => by
          change f (G.add (g (f (A (g u)))) (g (f (B (g u))))) = _
          rw [hgf, hgf]
        apply (mnZ_universal_single_axiom_realization ⟨0, hm⟩ hn3 [charPPoly p] starM).mpr
        refine ⟨G', A', B',
          fun x y => by change f (A (g (f (G.add (g x) (g y))))) = f (G.add (g (f (A (g x)))) (g (f (A (g y))))); rw [hgf, hgf, hgf, hA],
          fun x y => by change f (B (g (f (G.add (g x) (g y))))) = f (G.add (g (f (B (g x)))) (g (f (B (g y))))); rw [hgf, hgf, hgf, hB],
          fun x y => by change f (canonMnStar F d n (g x) (g y)) = f (G.add (g (f (A (g x)))) (g (f (B (g y))))); rw [hgf, hgf, hStar],
          ⟨fun x => by rw [hiterA', hAn, hfg],
           fun x => by
             dsimp only
             rw [hN', hN']
             change f (G.add (A (g (f (A (g (f (G.add (A (g x)) (B (g x)))))))))
                             (B (g (f (A (g (f (G.add (A (g x)) (B (g x)))))))))) = _
             simp only [hgf]
             exact congrArg f (hNAN (g x)),
           fun k hk hne x => by
             dsimp only
             rw [hN', hN', hiterA', hgf, hgf]
             exact congrArg f (hNAkN k hk hne (g x)),
           fun x => by
             have hcongr := sumFinG_congr G' n
               (f := fun i => iter A' i (G'.add (A' (iter A' (n + 1 - i) x)) (B' (iter A' (n + 1 - i) x))))
               (g := fun i => f (iter A i (G.add (A (iter A (n + 1 - i) (g x))) (B (iter A (n + 1 - i) (g x))))))
               (fun i _ => by
                 rw [hN', hiterA', hiterA', hgf, hgf])
             rw [hcongr, hsum', hSumEii (g x), hfg]⟩,
          fun r hr x => by
            cases hr with
            | head =>
              have hns : ∀ k u, nsmul G' k u = f (nsmul G k (g u)) := fun k u => by
                induction k with
                | zero => rfl
                | succ k ih => change f (G.add (g u) (g (nsmul G' k u))) = f (G.add (g u) (nsmul G k (g u))); rw [ih, hgf]
              change G'.add (nsmul G' p x) G'.zero = G'.zero
              rw [hns p x, G'.add_zero]
              have hx := hExtras (charPPoly p) (.head _) (g x)
              change G.add (nsmul G p (g x)) G.zero = G.zero at hx
              rw [G.add_zero] at hx; exact congrArg f hx
            | tail _ h => cases h⟩
  · intro star₁ star₂ hAx₁ hAx₂
    obtain ⟨d₁, hm₁, hiso₁⟩ := hModelIso star₁ hAx₁
    obtain ⟨d₂, hm₂, hiso₂⟩ := hModelIso star₂ hAx₂
    have heq_nd : n * d₁ = n * d₂ := nat_pow_inj_exp hp.1 (hm₁.symm.trans hm₂)
    have hd_eq : d₁ = d₂ := Nat.eq_of_mul_eq_mul_left (Nat.lt_of_lt_of_le (by decide : 0 < 2) hn) heq_nd
    subst hd_eq
    exact magmaIso_trans (magmaIso_symm hiso₁) hiso₂

/-!
================================================================================
SECTION 1.6: ARTIN–WEDDERBURN PRIME-POWER MATRIX ALGEBRAS `M_n(𝔽_q)` & GENERAL
             UNIT-RING MATRIX ALGEBRAS `M_n(R)` (INCLUDING CHAR-0 `M_3(ℤ[√2])`)
================================================================================

We generalize Sections 1.3–1.5 from prime fields `𝔽_p` and `ℤ` to:
1. **`M2UnitSingleAxiom m extraRels`** (`1 ≤ m`, all characteristics including char 0 & char 2):
   With `A = E_{21}`, `B = θ E_{12} - E_{21}`, `T := AB + BA = -B² = θ I` is **automatically
   central** (`T A = A T`, `T B = B T`), and the single pure-magma subtraction term
   `m2UnitOp m` automatically forces `e = 0`, `c = 0`, `A² = 0`, `B² = -T`, **`T^m = I` for free**,
   and ALL 16 matrix-unit equations of `M_2(R)`!
2. **`MnUnitSingleAxiom n Q scalarRels`** (`n ≥ 3`, ANY unit `θ` with `Q(θ)·θ = 1` in ANY ring `R`):
   Uses the **exact same `mnZOp n` subtraction term unchanged**! `T := ∑ A^i N A^{n+1-i}` is
   **automatically central** with `T N = N A N = N T`, and `Q(T)·T = I` produces ALL `n⁴`
   matrix-unit equations `E_{ij} E_{kl} = δ_{jk} E_{il}` and `∑ E_{ii} = I`!
3. **Unified Artin–Wedderburn Realization (`artin_wedderburn_exact_spectrum_and_categorical`):**
   For EVERY `n ≥ 2` and EVERY finite field `𝔽_q` (`q = p^r`) equipped with a `GeneratedFinField`,
   `AllMnFqSingleAxiom n F gen` has exact finite spectrum `{q^{n·d} : d ∈ ℕ}` and is
   **unconditionally finitely categorical**!
4. **Constructive Builders & Concrete Flagship Instances:**
   - Every prime field `𝔽_p` (`mkGeneratedFinFieldPrime`) and every quadratic extension
     `𝔽_{p²} = 𝔽_p[t]/(t² - s t - u)` (`mkQuadFinField`, `mkGeneratedQuadFinField`).
   - Concrete Artin–Wedderburn witnesses: `M_2(𝔽_4)` (order 16), `M_3(𝔽_4)` (order 64),
     `M_2(𝔽_9)` (order 81).
   - **Characteristic-0 `M_3(ℤ[√2])`:** proving that even though scalar `ℤ[√2]` is obstructed
     under `a * b = τ(a - b)`, the non-commutative matrix algebra `M_3(ℤ[√2])` IS single-axiom
     realizable in characteristic 0!
-/

/-! ### 1.6.1 `ZPoly`–`NCPoly` Composition Bridge -/

private theorem iter_succ_right {α : Type} (f : α → α) (k : Nat) (x : α) :
    iter f (k + 1) x = iter f k (f x) :=
  iter_add_step f k 1 x

private theorem not_succ_succ_lt_two (k : Nat) (h : k + 2 < 2) : False :=
  Nat.not_lt_zero k (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ h))

private theorem ite_pos {p : Prop} [Decidable p] {α : Type} {a b : α} (h : p) :
    (if p then a else b) = a := by
  split
  · rfl
  · next hno => exact False.elim (hno h)

private theorem ite_neg {p : Prop} [Decidable p] {α : Type} {a b : α} (h : ¬ p) :
    (if p then a else b) = b := by
  split
  · next hyes => exact False.elim (h hyes)
  · rfl

private theorem eq_of_sub_eq_zero {α : Type} (G : AbGroup α) {a b : α} (h : G.sub a b = G.zero) :
    a = b := by
  have h1 := congrArg (fun t => G.add t b) h
  rw [G.sub_add_cancel, G.zero_add] at h1
  exact h1

/-- `t^k` as a `ZPoly`. -/
def zpolyMonomial : Nat → ZPoly
  | 0     => [1]
  | k + 1 => 0 :: zpolyMonomial k

/-- Constant polynomial `p` (`p · I = 0`) as a `ZPoly`. -/
def zpolyCharP (p : Nat) : ZPoly := [Int.ofNat p]

private theorem evalPoly_monomial {α : Type} (G : AbGroup α) (T : α → α) :
    ∀ (k : Nat) (x : α), evalPoly G T (zpolyMonomial k) x = iter T k x
  | 0, x => by
    change G.add (zsmul G 1 x) G.zero = x
    rw [zsmul_one_eq, G.add_zero]
  | k + 1, x => by
    change G.add G.zero (evalPoly G T (zpolyMonomial k) (T x)) = iter T (k + 1) x
    rw [G.zero_add, evalPoly_monomial G T k (T x), ← iter_succ_right]

private theorem evalPoly_comm_other {α : Type} (G : AbGroup α) {T f : α → α}
    (hf : IsAddEndo G f) (hcomm : ∀ x, f (T x) = T (f x)) :
    ∀ (P : ZPoly) (x : α), f (evalPoly G T P x) = evalPoly G T P (f x)
  | [], _ => hf.map_zero
  | c :: cs, x => by
    change f (G.add (zsmul G c x) (evalPoly G T cs (T x))) =
           G.add (zsmul G c (f x)) (evalPoly G T cs (T (f x)))
    rw [hf, hf.map_zsmul, evalPoly_comm_other G hf hcomm cs (T x), hcomm]

private theorem evalNCWord_endo {α : Type} (G : AbGroup α) {A B : α → α}
    (hA : IsAddEndo G A) (hB : IsAddEndo G B) :
    ∀ (w : List Bool), IsAddEndo G (evalNCWord A B w)
  | [] => fun _ _ => rfl
  | false :: ws => fun x y => by
    change A (evalNCWord A B ws (G.add x y)) = G.add (A (evalNCWord A B ws x)) (A (evalNCWord A B ws y))
    rw [evalNCWord_endo G hA hB ws x y, hA]
  | true :: ws => fun x y => by
    change B (evalNCWord A B ws (G.add x y)) = G.add (B (evalNCWord A B ws x)) (B (evalNCWord A B ws y))
    rw [evalNCWord_endo G hA hB ws x y, hB]

private theorem evalNCPoly_endo {α : Type} (G : AbGroup α) {A B : α → α}
    (hA : IsAddEndo G A) (hB : IsAddEndo G B) :
    ∀ (p : NCPoly), IsAddEndo G (evalNCPoly G A B p)
  | [] => fun _ _ => (G.add_zero G.zero).symm
  | (c, w) :: ps => fun x y => by
    change G.add (zsmul G c (evalNCWord A B w (G.add x y))) (evalNCPoly G A B ps (G.add x y)) =
           G.add (G.add (zsmul G c (evalNCWord A B w x)) (evalNCPoly G A B ps x))
                 (G.add (zsmul G c (evalNCWord A B w y)) (evalNCPoly G A B ps y))
    rw [evalNCWord_endo G hA hB w x y, zsmul_add_elem, evalNCPoly_endo G hA hB ps x y]
    rw [G.add_assoc (zsmul G c (evalNCWord A B w x)),
        ← G.add_assoc (zsmul G c (evalNCWord A B w y)) (evalNCPoly G A B ps x),
        G.add_comm (zsmul G c (evalNCWord A B w y)) (evalNCPoly G A B ps x),
        G.add_assoc (evalNCPoly G A B ps x),
        ← G.add_assoc (zsmul G c (evalNCWord A B w x))]

/-- Multiply an `NCPoly` on the left by a single monomial `c · w`. -/
def ncPolyMulTerm (c : Int) (w : List Bool) (q : NCPoly) : NCPoly :=
  q.map fun kw => (c * kw.1, w ++ kw.2)

/-- Non-commutative composition product `(p · q)(x) = p(q(x))` on `NCPoly`. -/
def ncPolyMul : NCPoly → NCPoly → NCPoly
  | [],            _ => []
  | (c, w) :: ps,  q => ncPolyMulTerm c w q ++ ncPolyMul ps q

private theorem evalNCPoly_mulTerm {α : Type} (G : AbGroup α) {A B : α → α}
    (hA : IsAddEndo G A) (hB : IsAddEndo G B) (c : Int) (w : List Bool) :
    ∀ (q : NCPoly) (x : α),
      evalNCPoly G A B (ncPolyMulTerm c w q) x =
      zsmul G c (evalNCWord A B w (evalNCPoly G A B q x))
  | [], x => by
    change G.zero = zsmul G c (evalNCWord A B w G.zero)
    rw [(evalNCWord_endo G hA hB w).map_zero, zsmul_zero]
  | (k, u) :: qs, x => by
    change G.add (zsmul G (c * k) (evalNCWord A B (w ++ u) x)) (evalNCPoly G A B (ncPolyMulTerm c w qs) x) =
           zsmul G c (evalNCWord A B w (G.add (zsmul G k (evalNCWord A B u x)) (evalNCPoly G A B qs x)))
    rw [evalNCWord_append, zsmul_mul_coeff, evalNCPoly_mulTerm G hA hB c w qs x,
        evalNCWord_endo G hA hB w, (evalNCWord_endo G hA hB w).map_zsmul, zsmul_add_elem]

private theorem evalNCPoly_mul {α : Type} (G : AbGroup α) {A B : α → α}
    (hA : IsAddEndo G A) (hB : IsAddEndo G B) :
    ∀ (p q : NCPoly) (x : α),
      evalNCPoly G A B (ncPolyMul p q) x = evalNCPoly G A B p (evalNCPoly G A B q x)
  | [], _, _ => rfl
  | (c, w) :: ps, q, x => by
    change evalNCPoly G A B (ncPolyAdd (ncPolyMulTerm c w q) (ncPolyMul ps q)) x =
           G.add (zsmul G c (evalNCWord A B w (evalNCPoly G A B q x)))
                 (evalNCPoly G A B ps (evalNCPoly G A B q x))
    rw [evalNCPoly_add, evalNCPoly_mulTerm G hA hB c w q x, evalNCPoly_mul G hA hB ps q x]

/-- Substitute a non-commutative polynomial `Tpoly` into a univariate `P : ZPoly`,
    producing an `NCPoly` evaluating to `evalPoly G (evalNCPoly G A B Tpoly) P`. -/
def ncPolyOfZPoly (Tpoly : NCPoly) : ZPoly → NCPoly
  | []      => []
  | c :: cs => (c, []) :: ncPolyMul (ncPolyOfZPoly Tpoly cs) Tpoly

private theorem evalNCPoly_ofZPoly {α : Type} (G : AbGroup α) {A B : α → α}
    (hA : IsAddEndo G A) (hB : IsAddEndo G B) (Tpoly : NCPoly) :
    ∀ (P : ZPoly) (x : α),
      evalNCPoly G A B (ncPolyOfZPoly Tpoly P) x =
      evalPoly G (evalNCPoly G A B Tpoly) P x
  | [], _ => rfl
  | c :: cs, x => by
    change G.add (zsmul G c x) (evalNCPoly G A B (ncPolyMul (ncPolyOfZPoly Tpoly cs) Tpoly) x) =
           G.add (zsmul G c x) (evalPoly G (evalNCPoly G A B Tpoly) cs (evalNCPoly G A B Tpoly x))
    rw [evalNCPoly_mul G hA hB, evalNCPoly_ofZPoly G hA hB Tpoly cs]

/-- The central element `T := AB + BA` for `M_2(R)` as an `NCPoly`. -/
def polyM2T : NCPoly := [(1, [false, true]), (1, [true, false])]

private theorem evalNCPoly_M2T {α : Type} (G : AbGroup α) (A B : α → α) (x : α) :
    evalNCPoly G A B polyM2T x = G.add (A (B x)) (B (A x)) := by
  change G.add (zsmul G 1 (A (B x))) (G.add (zsmul G 1 (B (A x))) G.zero) = _
  rw [zsmul_one_eq, zsmul_one_eq, G.add_zero]

/-! ### 1.6.2 Universal `M_2(R)` Single-Axiom Realization for Any `m`-th Root Unit `T^m = I` -/

/-- Closed-form pure-magma subtraction term for `M_2(R)` when `T := AB + BA = -B²` satisfies `T^m = I`
    (`m ≥ 1`). Works in ALL characteristics (including char 0 and char 2)! -/
def m2UnitOp {α : Type} (m : Nat) (star : α → α → α) (w a b : α) : α :=
  let e := star (star w w) (star w w)
  let L : α → α := fun v => star e v
  if m % 2 == 1 then
    iter L (2 * (m - 1)) (star (L a) (star a b))
  else
    iter L (2 * (m - 1)) (star (L b) (star b a))

/-- Folded defect list for `M2UnitSingleAxiom m extraRels`: ONLY 5 core defects + `extraRels`!
    `T^m = I` is extracted AUTOMATICALLY from `m2UnitOp m` alone! -/
def m2UnitDefect {α : Type} (m : Nat) (extraRels : List NCPoly) (star : α → α → α) (w : α) : Defect α :=
  let e := star (star w w) (star w w)
  let R : α → α := fun u => star u e
  let L : α → α := fun v => star e v
  let op := m2UnitOp m star w
  let z₀ := op w w
  let S : α → α := fun u => op (R u) (op z₀ (L u))
  let dBilin : Defect α :=
    { ι := α × α
      P := fun ab => op (star ab.1 ab.2) (op (R ab.1) (op z₀ (L ab.2)))
      Q := fun _  => op (star e e) (op (R e) (op z₀ (L e)))
      s := (e, e), hs := rfl }
  let dAddR : Defect α :=
    { ι := α × α
      P := fun ab => op (R (op ab.1 ab.2)) (R ab.1)
      Q := fun ab => op (R (op ab.2 ab.2)) (R ab.2)
      s := (w, w), hs := rfl }
  let dAddL : Defect α :=
    { ι := α × α
      P := fun ab => op (L (op ab.1 ab.2)) (L ab.1)
      Q := fun ab => op (L (op ab.2 ab.2)) (L ab.2)
      s := (w, w), hs := rfl }
  let dA2 : Defect α :=
    { ι := α
      P := fun a => R (R a)
      Q := fun _ => R (R z₀)
      s := z₀, hs := rfl }
  let dNilp : Defect α :=
    { ι := α
      P := fun a => S (S a)
      Q := fun _ => S (S z₀)
      s := z₀, hs := rfl }
  let dExtras : List (Defect α) := extraRels.map fun p =>
    { ι := α
      P := fun a => magmaEvalNCPoly op z₀ R L p a
      Q := fun _ => magmaEvalNCPoly op z₀ R L p z₀
      s := z₀, hs := rfl }
  foldDefects op w ([dBilin, dAddR, dAddL, dA2, dNilp] ++ dExtras)

/-- **THE UNIVERSAL `M_2(R)` SINGLE PURE-MAGMA IDENTITY FOR ANY `T^m = I` (`m ≥ 1`, ALL CHARS):** -/
def M2UnitSingleAxiom (m : Nat) (extraRels : List NCPoly) {α : Type} (star : α → α → α) : Prop :=
  ∀ w : α,
    let op := m2UnitOp m star w
    let D := m2UnitDefect m extraRels star w
    MasterAbelianFusionLaw op D.P D.Q

private theorem iter_B_even_negT {α : Type} (G : AbGroup α) {B T : α → α}
    (hT : IsAddEndo G T) (hB2 : ∀ x, B (B x) = G.neg (T x)) :
    ∀ (r : Nat) (x : α),
      iter B (2 * r) x = if r % 2 == 0 then iter T r x else G.neg (iter T r x)
  | 0, x => rfl
  | r + 1, x => by
    have h2 : 2 * (r + 1) = (2 * r + 1) + 1 := by
      rw [Nat.mul_succ, Nat.add_assoc]
    rw [h2]
    change B (B (iter B (2 * r) x)) = _
    rw [hB2, iter_B_even_negT G hT hB2 r x]
    have hmod : r % 2 = 0 ∨ r % 2 = 1 := by
      have hlt : r % 2 < 2 := Nat.mod_lt r (by decide : 0 < 2)
      cases h : r % 2 with
      | zero => exact Or.inl rfl
      | succ k =>
        cases k with
        | zero => exact Or.inr rfl
        | succ k' =>
          rw [h] at hlt
          exact False.elim (not_succ_succ_lt_two k' hlt)
    cases hmod with
    | inl h0 =>
      have h1 : (r + 1) % 2 = 1 := by rw [Nat.add_mod, h0]
      rw [nat_beq_of_eq h0, ite_bool_true]
      have hne : ((r + 1) % 2 == 0) = false := by rw [h1]; rfl
      rw [hne, ite_bool_false]; rfl
    | inr h1 =>
      have h0 : (r + 1) % 2 = 0 := by rw [Nat.add_mod, h1]
      have hne : (r % 2 == 0) = false := by rw [h1]; rfl
      rw [hne, ite_bool_false, nat_beq_of_eq h0, ite_bool_true, hT.map_neg, G.neg_neg]; rfl

private theorem iter_fix_of_fix {α : Type} {f : α → α} {e : α} (h : f e = e) :
    ∀ k : Nat, iter f k e = e
  | 0     => rfl
  | k + 1 => by change f (iter f k e) = e; rw [iter_fix_of_fix h k, h]

/-- **THEOREM 1.13 (Universal `M_2(R)` Single-Axiom Realization for Every `T^m = I`, `m ≥ 1`):**
    For every `m ≥ 1`, every nonempty set `α`, and every `extraRels : List NCPoly`,
    `M2UnitSingleAxiom m extraRels star` holds **if and only if** there exist `G : AbGroup α`
    and additive endomorphisms `A, B` with `star a b = A a + B b`, `A² = 0`, `B² = -(AB + BA)`,
    `(AB + BA)^m = I`, and all `extraRels` vanishing! -/
theorem m2Unit_universal_realization {α : Type} (w₀ : α) {m : Nat} (hm : 1 ≤ m)
    (extraRels : List NCPoly) (star : α → α → α) :
    M2UnitSingleAxiom m extraRels star ↔
    ∃ (G : AbGroup α) (A B : α → α),
      IsAddEndo G A ∧ IsAddEndo G B ∧
      (∀ a b : α, star a b = G.add (A a) (B b)) ∧
      (∀ x : α, A (A x) = G.zero) ∧
      (∀ x : α, B (B x) = G.neg (G.add (A (B x)) (B (A x)))) ∧
      (∀ x : α, iter (fun u => G.add (A (B u)) (B (A u))) m x = x) ∧
      (∀ p ∈ extraRels, ∀ x : α, evalNCPoly G A B p x = G.zero) := by
  have hm1 : (m - 1) + 1 = m := Nat.sub_add_cancel hm
  have hmod_cases : m % 2 = 0 ∨ m % 2 = 1 := by
    have hlt : m % 2 < 2 := Nat.mod_lt m (by decide : 0 < 2)
    cases h : m % 2 with
    | zero => exact Or.inl rfl
    | succ k =>
      cases k with
      | zero => exact Or.inr rfl
      | succ k' => rw [h] at hlt; exact False.elim (not_succ_succ_lt_two k' hlt)
  constructor
  · intro hAx
    let e := star (star w₀ w₀) (star w₀ w₀)
    let R : α → α := fun u => star u e
    let L : α → α := fun v => star e v
    let op := m2UnitOp m star w₀
    let D := m2UnitDefect m extraRels star w₀
    have ⟨hT, hDef⟩ := (master_abelian_fusion op D.P D.Q D.s D.hs).mp (hAx w₀)
    let G := tarskiToAbGroup op w₀ hT
    let z₀ : α := op w₀ w₀
    have hz0 : z₀ = G.zero := rfl
    have hAll := (foldDefects_iff G w₀ _).mp hDef
    have hBilin : ∀ a b : α, G.sub (star a b) (G.add (R a) (L b)) = G.sub (star e e) (G.add (R e) (L e)) := by
      have hm_d := hAll _ (List.Mem.head _)
      intro a b
      have h := hm_d (a, b)
      change G.sub (star a b) (G.sub (R a) (G.sub G.zero (L b))) =
             G.sub (star e e) (G.sub (R e) (G.sub G.zero (L e))) at h
      rw [G.zero_sub, G.sub_neg, G.zero_sub, G.sub_neg] at h; exact h
    have hAddR : ∀ a b : α, G.sub (R (G.sub a b)) (R a) = G.sub (R (G.sub b b)) (R b) := by
      have hm_d := hAll _ (List.Mem.tail _ (List.Mem.head _))
      intro a b; exact hm_d (a, b)
    have hAddL : ∀ a b : α, G.sub (L (G.sub a b)) (L a) = G.sub (L (G.sub b b)) (L b) := by
      have hm_d := hAll _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
      intro a b; exact hm_d (a, b)
    have hA2Raw : ∀ a : α, R (R a) = R (R G.zero) := by
      have hm_d := hAll _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))
      exact hm_d
    have hNilpRaw : ∀ a : α, G.add (R (G.add (R a) (L a))) (L (G.add (R a) (L a))) =
                             G.add (R (G.add (R G.zero) (L G.zero))) (L (G.add (R G.zero) (L G.zero))) := by
      have hm_d := hAll _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))
      intro a
      have h := hm_d a
      change G.sub (R (G.sub (R a) (G.sub G.zero (L a)))) (G.sub G.zero (L (G.sub (R a) (G.sub G.zero (L a))))) =
             G.sub (R (G.sub (R G.zero) (G.sub G.zero (L G.zero))))
                   (G.sub G.zero (L (G.sub (R G.zero) (G.sub G.zero (L G.zero))))) at h
      simp only [G.zero_sub, G.sub_neg] at h; exact h
    let A₀ : α → α := fun u => G.sub (R u) (R G.zero)
    let B₀ : α → α := fun v => G.sub (L v) (L G.zero)
    have hA₀ : IsAddEndo G A₀ := isAddEndo_of_sub_def G R hAddR
    have hB₀ : IsAddEndo G B₀ := isAddEndo_of_sub_def G L hAddL
    have hR_eq : ∀ u : α, R u = G.add (A₀ u) (R G.zero) := fun u => (G.sub_add_cancel (R u) (R G.zero)).symm
    have hL_eq : ∀ v : α, L v = G.add (B₀ v) (L G.zero) := fun v => (G.sub_add_cancel (L v) (L G.zero)).symm
    let k := G.sub (star e e) (G.add (R e) (L e))
    let c := G.add (G.add (R G.zero) (L G.zero)) k
    have hStarAff : ∀ a b : α, star a b = G.add (G.add (A₀ a) (B₀ b)) c := fun a b => by
      have h1 := congrArg (fun t => G.add t (G.add (R a) (L b))) (hBilin a b)
      rw [G.sub_add_cancel, G.add_comm k] at h1
      rw [h1, hR_eq a, hL_eq b]
      rw [G.add_assoc (A₀ a) (R G.zero), ← G.add_assoc (R G.zero) (B₀ b),
          G.add_comm (R G.zero) (B₀ b), G.add_assoc (B₀ b) (R G.zero),
          ← G.add_assoc (A₀ a) (B₀ b), G.add_assoc (G.add (A₀ a) (B₀ b))]
    have hA2 : ∀ x : α, A₀ (A₀ x) = G.zero := fun x => by
      have h1 : R (R x) = G.add (A₀ (A₀ x)) (R (R G.zero)) := by
        rw [hR_eq (R x), hR_eq x, hA₀, G.add_assoc (A₀ (A₀ x)), ← hR_eq (R G.zero)]
      have h2 : G.add (A₀ (A₀ x)) (R (R G.zero)) = G.add G.zero (R (R G.zero)) := by
        rw [G.zero_add, ← h1]; exact hA2Raw x
      exact G.add_right_cancel h2
    have hNilp : ∀ x : α, G.add (A₀ (G.add (A₀ x) (B₀ x))) (B₀ (G.add (A₀ x) (B₀ x))) = G.zero := fun x => by
      let S₀ : α → α := fun u => G.add (A₀ u) (B₀ u)
      have hS₀ : IsAddEndo G S₀ := fun u v => by
        dsimp only [S₀]; rw [hA₀, hB₀]
        rw [G.add_assoc (A₀ u) (A₀ v), ← G.add_assoc (A₀ v) (B₀ u),
            G.add_comm (A₀ v) (B₀ u), G.add_assoc (B₀ u) (A₀ v), ← G.add_assoc (A₀ u) (B₀ u)]
      let cS := G.add (R G.zero) (L G.zero)
      have hRL_eq : ∀ u, G.add (R u) (L u) = G.add (S₀ u) cS := fun u => by
        rw [hR_eq u, hL_eq u]
        rw [G.add_assoc (A₀ u) (R G.zero), ← G.add_assoc (R G.zero) (B₀ u),
            G.add_comm (R G.zero) (B₀ u), G.add_assoc (B₀ u) (R G.zero),
            ← G.add_assoc (A₀ u) (B₀ u)]
      have h1 : G.add (R (G.add (R x) (L x))) (L (G.add (R x) (L x))) =
                G.add (S₀ (S₀ x)) (G.add (R (G.add (R G.zero) (L G.zero))) (L (G.add (R G.zero) (L G.zero)))) := by
        rw [hRL_eq (G.add (R x) (L x)), hRL_eq x, hS₀, G.add_assoc (S₀ (S₀ x))]
        have hz : G.add (R G.zero) (L G.zero) = cS := rfl
        rw [hz, ← hRL_eq cS]
      have h2 : G.add (S₀ (S₀ x)) (G.add (R (G.add (R G.zero) (L G.zero))) (L (G.add (R G.zero) (L G.zero)))) =
                G.add G.zero (G.add (R (G.add (R G.zero) (L G.zero))) (L (G.add (R G.zero) (L G.zero)))) := by
        rw [G.zero_add, ← h1]; exact hNilpRaw x
      exact G.add_right_cancel h2
    -- Origin idempotency & immediate zero-shift collapse `e = 0`, `c = 0`!
    have ⟨hConst_e, hIdemp_e, _, _, _, _, _⟩ :=
      origin_e_automatic_linearity G hA₀ hB₀ c hStarAff hNilp
    have he_idemp : star e e = e := by
      have h := hConst_e w₀; change e = _ at h; rw [h]; exact hIdemp_e
    have he_zero : e = G.zero := by
      have h1 : op e e = G.zero := G.sub_self e
      have h2 : op e e = e := by
        dsimp only [op, m2UnitOp]
        have hLe : L e = e := he_idemp
        have hiter : iter L (2 * (m - 1)) e = e := iter_fix_of_fix hLe (2 * (m - 1))
        cases (m % 2 == 1) with
        | true => rw [ite_bool_true]; change iter L (2 * (m - 1)) (star (L e) (star e e)) = e; rw [hLe, he_idemp, he_idemp, hiter]
        | false => rw [ite_bool_false]; change iter L (2 * (m - 1)) (star (L e) (star e e)) = e; rw [hLe, he_idemp, he_idemp, hiter]
      rw [← h2, h1]
    have hR0 : R G.zero = G.zero := by change star G.zero e = G.zero; rw [← he_zero, he_idemp]
    have hL0 : L G.zero = G.zero := by change star e G.zero = G.zero; rw [← he_zero, he_idemp]
    have hc0 : c = G.zero := by
      have h := hStarAff G.zero G.zero
      rw [hA₀.map_zero, hB₀.map_zero, G.add_zero, G.zero_add] at h
      rw [← h, ← he_zero, he_idemp]
    have hRe : ∀ u, R u = A₀ u := fun u => by rw [hR_eq u, hR0, G.add_zero]
    have hLe : ∀ v, L v = B₀ v := fun v => by rw [hL_eq v, hL0, G.add_zero]
    have hStarLin : ∀ a b, star a b = G.add (A₀ a) (B₀ b) := fun a b => by
      rw [hStarAff a b, hc0, G.add_zero]
    -- `B₀² = -(A₀ B₀ + B₀ A₀)` directly from `A₀² = 0` and `(A₀ + B₀)² = 0`!
    let T : α → α := fun u => G.add (A₀ (B₀ u)) (B₀ (A₀ u))
    have hT_endo : IsAddEndo G T := fun u v => by
      dsimp only [T]; rw [hB₀, hA₀, hA₀, hB₀]
      rw [G.add_assoc (A₀ (B₀ u)) (A₀ (B₀ v)), ← G.add_assoc (A₀ (B₀ v)) (B₀ (A₀ u)),
          G.add_comm (A₀ (B₀ v)) (B₀ (A₀ u)), G.add_assoc (B₀ (A₀ u)) (A₀ (B₀ v)),
          ← G.add_assoc (A₀ (B₀ u)) (B₀ (A₀ u))]
    have hB2 : ∀ x : α, B₀ (B₀ x) = G.neg (T x) := fun x => by
      have h := hNilp x
      rw [hA₀, hB₀, hA2 x, G.zero_add, ← G.add_assoc] at h
      have h2 := congrArg (fun t => G.add (G.neg (T x)) t) h
      rw [← G.add_assoc, G.neg_add, G.zero_add, G.add_zero] at h2
      exact h2
    -- Free extraction of `T^m = I` from `op a G.zero = a`!
    have hTm : ∀ x : α, iter T m x = x := fun x => by
      have hop_x : op x G.zero = x := G.sub_zero x
      have hinner : ∀ u v, star (L u) (star u v) = G.sub (T u) (T v) := fun u v => by
        rw [hLe u, hStarLin, hStarLin, hB₀, hB2 v, ← G.add_assoc, ← G.sub_eq]
      cases hmod_cases with
      | inl hm_even =>
        have hne1 : (m % 2 == 1) = false := by rw [hm_even]; rfl
        have hm1_odd : (m - 1) % 2 = 1 := by
          have h1 : ((m - 1) % 2 + 1) % 2 = 0 := by
            calc ((m - 1) % 2 + 1) % 2 = ((m - 1) + 1) % 2 := Nat.mod_add_mod _ _ _
              _ = m % 2 := by rw [hm1]
              _ = 0 := hm_even
          have hlt : (m - 1) % 2 < 2 := Nat.mod_lt _ (by decide : 0 < 2)
          cases h : (m - 1) % 2 with
          | zero => rw [h] at h1; cases h1
          | succ k =>
            cases k with
            | zero => rfl
            | succ k' => rw [h] at hlt; exact False.elim (not_succ_succ_lt_two k' hlt)
        have hne0 : ((m - 1) % 2 == 0) = false := by rw [hm1_odd]; rfl
        dsimp only [op, m2UnitOp] at hop_x
        rw [hne1, ite_bool_false, hinner G.zero x, hT_endo.map_zero, G.zero_sub] at hop_x
        have hiterL : ∀ k y, iter L k y = iter B₀ k y := fun k y => by
          induction k with
          | zero => rfl
          | succ k ih => change L (iter L k y) = B₀ (iter B₀ k y); rw [ih, hLe]
        rw [hiterL, iter_B_even_negT G hT_endo hB2 (m - 1), hne0, ite_bool_false,
            (iter_endo G hT_endo (m - 1)).map_neg, G.neg_neg, ← iter_succ_right, hm1] at hop_x
        exact hop_x
      | inr hm_odd =>
        have hm1_even : (m - 1) % 2 = 0 := by
          have h1 : ((m - 1) % 2 + 1) % 2 = 1 := by
            calc ((m - 1) % 2 + 1) % 2 = ((m - 1) + 1) % 2 := Nat.mod_add_mod _ _ _
              _ = m % 2 := by rw [hm1]
              _ = 1 := hm_odd
          have hlt : (m - 1) % 2 < 2 := Nat.mod_lt _ (by decide : 0 < 2)
          cases h : (m - 1) % 2 with
          | zero => rfl
          | succ k =>
            cases k with
            | zero => rw [h] at h1; cases h1
            | succ k' => rw [h] at hlt; exact False.elim (not_succ_succ_lt_two k' hlt)
        dsimp only [op, m2UnitOp] at hop_x
        rw [nat_beq_of_eq hm_odd, ite_bool_true, hinner x G.zero, hT_endo.map_zero, G.sub_zero] at hop_x
        have hiterL : ∀ k y, iter L k y = iter B₀ k y := fun k y => by
          induction k with
          | zero => rfl
          | succ k ih => change L (iter L k y) = B₀ (iter B₀ k y); rw [ih, hLe]
        rw [hiterL, iter_B_even_negT G hT_endo hB2 (m - 1), nat_beq_of_eq hm1_even, ite_bool_true,
            ← iter_succ_right, hm1] at hop_x
        exact hop_x
    have hExtras : ∀ p ∈ extraRels, ∀ x : α, evalNCPoly G A₀ B₀ p x = G.zero := fun p hp x => by
      have hm_d := hAll _ (lmem_append_right [_, _, _, _, _] (lmem_map_of_mem _ hp))
      have h := hm_d x
      change magmaEvalNCPoly op z₀ R L p x = magmaEvalNCPoly op z₀ R L p z₀ at h
      rw [magmaEvalNCPoly_eq_evalNCPoly G (op := op) (fun _ _ => rfl) hz0 hRe hLe p x,
          magmaEvalNCPoly_eq_evalNCPoly G (op := op) (fun _ _ => rfl) hz0 hRe hLe p z₀,
          hz0, evalNCPoly_zero_arg G hA₀ hB₀ p] at h
      exact h
    exact ⟨G, A₀, B₀, hA₀, hB₀, hStarLin, hA2, hB2, hTm, hExtras⟩
  · rintro ⟨G, A, B, hA, hB, hStar, hA2, hB2, hTm, hExtras⟩
    intro w
    let T : α → α := fun u => G.add (A (B u)) (B (A u))
    have hT_endo : IsAddEndo G T := fun u v => by
      dsimp only [T]; rw [hB, hA, hA, hB]
      rw [G.add_assoc (A (B u)) (A (B v)), ← G.add_assoc (A (B v)) (B (A u)),
          G.add_comm (A (B v)) (B (A u)), G.add_assoc (B (A u)) (A (B v)),
          ← G.add_assoc (A (B u)) (B (A u))]
    have hNilp : ∀ x : α, G.add (A (G.add (A x) (B x))) (B (G.add (A x) (B x))) = G.zero := fun x => by
      rw [hA, hB, hA2 x, G.zero_add, hB2 x, ← G.add_assoc, G.add_neg]
    let e := star (star w w) (star w w)
    have he0 : e = G.zero := by
      change star (star w w) (star w w) = G.zero
      rw [hStar w w, hStar]; exact hNilp w
    let R : α → α := fun u => star u e
    let L : α → α := fun v => star e v
    have hRe : ∀ u, R u = A u := fun u => by change star u e = A u; rw [he0, hStar, hB.map_zero, G.add_zero]
    have hLe : ∀ v, L v = B v := fun v => by change star e v = B v; rw [he0, hStar, hA.map_zero, G.zero_add]
    have hiterL : ∀ k y, iter L k y = iter B k y := fun k y => by
      induction k with
      | zero => rfl
      | succ k ih => change L (iter L k y) = B (iter B k y); rw [ih, hLe]
    let op := m2UnitOp m star w
    have hop : ∀ a b : α, op a b = G.sub a b := fun a b => by
      have hinner : ∀ u v, star (L u) (star u v) = T (G.sub u v) := fun u v => by
        rw [hLe u, hStar, hStar, hB, hB2 v, ← G.add_assoc, ← G.sub_eq, hT_endo.map_sub]
      dsimp only [op, m2UnitOp]
      cases hmod_cases with
      | inl hm_even =>
        have hne1 : (m % 2 == 1) = false := by rw [hm_even]; rfl
        have hm1_odd : (m - 1) % 2 = 1 := by
          have h1 : ((m - 1) % 2 + 1) % 2 = 0 := by
            calc ((m - 1) % 2 + 1) % 2 = ((m - 1) + 1) % 2 := Nat.mod_add_mod _ _ _
              _ = m % 2 := by rw [hm1]
              _ = 0 := hm_even
          have hlt : (m - 1) % 2 < 2 := Nat.mod_lt _ (by decide : 0 < 2)
          cases h : (m - 1) % 2 with
          | zero => rw [h] at h1; cases h1
          | succ k =>
            cases k with
            | zero => rfl
            | succ k' => rw [h] at hlt; exact False.elim (not_succ_succ_lt_two k' hlt)
        have hne0 : ((m - 1) % 2 == 0) = false := by rw [hm1_odd]; rfl
        rw [hne1, ite_bool_false, hinner b a, hiterL, iter_B_even_negT G hT_endo hB2 (m - 1),
            hne0, ite_bool_false, ← iter_succ_right, hm1, hTm, G.sub_eq, G.neg_add_distrib,
            G.neg_neg, G.add_comm, ← G.sub_eq]
      | inr hm_odd =>
        have hm1_even : (m - 1) % 2 = 0 := by
          have h1 : ((m - 1) % 2 + 1) % 2 = 1 := by
            calc ((m - 1) % 2 + 1) % 2 = ((m - 1) + 1) % 2 := Nat.mod_add_mod _ _ _
              _ = m % 2 := by rw [hm1]
              _ = 1 := hm_odd
          have hlt : (m - 1) % 2 < 2 := Nat.mod_lt _ (by decide : 0 < 2)
          cases h : (m - 1) % 2 with
          | zero => rfl
          | succ k =>
            cases k with
            | zero => rw [h] at h1; cases h1
            | succ k' => rw [h] at hlt; exact False.elim (not_succ_succ_lt_two k' hlt)
        rw [nat_beq_of_eq hm_odd, ite_bool_true, hinner a b, hiterL, iter_B_even_negT G hT_endo hB2 (m - 1),
            nat_beq_of_eq hm1_even, ite_bool_true, ← iter_succ_right, hm1, hTm]
    have hT : TarskiLaw op := tarskiLaw_congr (fun a b => (hop a b).symm) (abGroup_to_tarski G)
    let D := m2UnitDefect m extraRels star w
    refine (master_abelian_fusion op D.P D.Q D.s D.hs).mpr ⟨hT, ?_⟩
    have hz0 : op w w = G.zero := by rw [hop, G.sub_self]
    refine (foldDefects_iff (tarskiToAbGroup op w hT) w _).mpr ?_
    intro d hd
    cases hd with
    | head =>
      rintro ⟨a, b⟩
      change op (star a b) (op (R a) (op (op w w) (L b))) =
             op (star e e) (op (R e) (op (op w w) (L e)))
      simp only [hop, G.zero_sub, G.sub_neg, hRe, hLe, hStar, G.sub_self]
    | tail _ hd =>
      cases hd with
      | head =>
        rintro ⟨a, b⟩
        change op (R (op a b)) (R a) = op (R (op b b)) (R b)
        simp only [hop, hRe, hA.map_sub, G.sub_self, hA.map_zero, G.zero_sub]
        rw [G.sub_eq, G.sub_eq, G.add_comm (A a), G.add_assoc, G.add_neg, G.add_zero]
      | tail _ hd =>
        cases hd with
        | head =>
          rintro ⟨a, b⟩
          change op (L (op a b)) (L a) = op (L (op b b)) (L b)
          simp only [hop, hLe, hB.map_sub, G.sub_self, hB.map_zero, G.zero_sub]
          rw [G.sub_eq, G.sub_eq, G.add_comm (B a), G.add_assoc, G.add_neg, G.add_zero]
        | tail _ hd =>
          cases hd with
          | head =>
            intro a
            change R (R a) = R (R (op w w))
            rw [hRe, hRe, hRe, hRe, hA2, hA2]
          | tail _ hd =>
            cases hd with
            | head =>
              intro a
              change op (R (op (R a) (op (op w w) (L a)))) (op (op w w) (L (op (R a) (op (op w w) (L a))))) =
                     op (R (op (R (op w w)) (op (op w w) (L (op w w)))))
                        (op (op w w) (L (op (R (op w w)) (op (op w w) (L (op w w))))))
              simp only [hop, G.sub_self, G.zero_sub, G.sub_neg, hRe, hLe, hNilp]
            | tail _ hd =>
              obtain ⟨p, hp, rfl⟩ := lmem_of_mem_map _ hd
              intro a
              change magmaEvalNCPoly op (op w w) R L p a = magmaEvalNCPoly op (op w w) R L p (op w w)
              rw [magmaEvalNCPoly_eq_evalNCPoly G (op := op) hop hz0 hRe hLe p a,
                  magmaEvalNCPoly_eq_evalNCPoly G (op := op) hop hz0 hRe hLe p (op w w),
                  hz0, hExtras p hp a, evalNCPoly_zero_arg G hA hB p]

/-- **THEOREM 1.13b (Automatic Centrality & All 16 Matrix-Unit Equations for `M_2(R)`):**
    From just `A² = 0`, `B² = -T` (`T := AB + BA`), and `T^m = I`, we AUTOMATICALLY get
    `T A = A T`, `T B = B T`, AND the full `2 × 2` matrix-unit algebra `E_{ij}` commuting with `T`! -/
theorem m2Unit_matrix_units_from_AB {α : Type} {m : Nat} (hm : 1 ≤ m)
    (G : AbGroup α) {A B : α → α} (hA : IsAddEndo G A) (hB : IsAddEndo G B)
    (hA2 : ∀ x, A (A x) = G.zero)
    (hB2 : ∀ x, B (B x) = G.neg (G.add (A (B x)) (B (A x))))
    (hTm : ∀ x, iter (fun u => G.add (A (B u)) (B (A u))) m x = x) :
    let T : α → α := fun u => G.add (A (B u)) (B (A u))
    let U : α → α := iter T (m - 1)
    let E : Nat → Nat → α → α := fun i j =>
      match i, j with
      | 0, 0 => fun x => U (B (A x))
      | 0, 1 => fun x => U (G.add (A x) (B x))
      | 1, 0 => A
      | 1, 1 => fun x => U (A (B x))
      | _, _ => fun _ => G.zero
    IsAddEndo G T ∧
    (∀ x, T (A x) = A (T x)) ∧
    (∀ x, T (B x) = B (T x)) ∧
    (∀ i j, i < 2 → j < 2 → IsAddEndo G (E i j)) ∧
    (∀ i j, i < 2 → j < 2 → ∀ x, E i j (T x) = T (E i j x)) ∧
    (∀ i j k l, i < 2 → j < 2 → k < 2 → l < 2 → ∀ x, E i j (E k l x) = if j = k then E i l x else G.zero) ∧
    (∀ x, sumFinG G (fun i => E i i x) 2 = x) ∧
    (∀ x, A x = E 1 0 x) ∧
    (∀ x, B x = G.sub (T (E 0 1 x)) (E 1 0 x)) := by
  have hm1 : (m - 1) + 1 = m := Nat.sub_add_cancel hm
  let T : α → α := fun u => G.add (A (B u)) (B (A u))
  have hT_endo : IsAddEndo G T := fun u v => by
    dsimp only [T]; rw [hB, hA, hA, hB]
    rw [G.add_assoc (A (B u)) (A (B v)), ← G.add_assoc (A (B v)) (B (A u)),
        G.add_comm (A (B v)) (B (A u)), G.add_assoc (B (A u)) (A (B v)),
        ← G.add_assoc (A (B u)) (B (A u))]
  let U : α → α := iter T (m - 1)
  have hU_endo : IsAddEndo G U := iter_endo G hT_endo (m - 1)
  have hUT : ∀ x, U (T x) = x := fun x => by
    dsimp only [U]; rw [← iter_succ_right, hm1]; exact hTm x
  have hTU : ∀ x, T (U x) = x := fun x => by
    dsimp only [U]; change iter T ((m - 1) + 1) x = x; rw [hm1]; exact hTm x
  have hTA : ∀ x, T (A x) = A (T x) := fun x => by
    dsimp only [T]
    rw [hA, hA2 x, hB.map_zero, G.add_zero, hA2 (B x), G.zero_add]
  have hTB : ∀ x, T (B x) = B (T x) := fun x => by
    have hTB_neg : ∀ u, T u = G.neg (B (B u)) := fun u => by rw [hB2 u, G.neg_neg]
    rw [hTB_neg (B x), hTB_neg x, hB.map_neg]
  have hUA : ∀ x, U (A x) = A (U x) := fun x => by
    have hcomm : ∀ k y, iter T k (A y) = A (iter T k y) := fun k => by
      induction k with
      | zero => intro _; rfl
      | succ k ih => intro y; change T (iter T k (A y)) = A (T (iter T k y)); rw [ih, hTA]
    exact hcomm (m - 1) x
  have hUB : ∀ x, U (B x) = B (U x) := fun x => by
    have hcomm : ∀ k y, iter T k (B y) = B (iter T k y) := fun k => by
      induction k with
      | zero => intro _; rfl
      | succ k ih => intro y; change T (iter T k (B y)) = B (T (iter T k y)); rw [ih, hTB]
    exact hcomm (m - 1) x
  let N : α → α := fun u => G.add (A u) (B u)
  have hN_endo : IsAddEndo G N := fun u v => by
    dsimp only [N]; rw [hA, hB]
    rw [G.add_assoc (A u) (A v), ← G.add_assoc (A v) (B u), G.add_comm (A v) (B u),
        G.add_assoc (B u) (A v), ← G.add_assoc (A u) (B u)]
  have hN2 : ∀ x, N (N x) = G.zero := fun x => by
    dsimp only [N]; rw [hA, hB, hA2 x, G.zero_add, hB2 x, ← G.add_assoc, G.add_neg]
  have hTN : ∀ x, T (N x) = N (T x) := fun x => by
    dsimp only [N]; rw [hT_endo, hTA, hTB]
  have hUN : ∀ x, U (N x) = N (U x) := fun x => by
    dsimp only [N]; rw [hU_endo, hUA, hUB]
  have hAN : ∀ x, A (N x) = A (B x) := fun x => by
    dsimp only [N]; rw [hA, hA2 x, G.zero_add]
  have hNA : ∀ x, N (A x) = B (A x) := fun x => by
    dsimp only [N]; rw [hA2 x, G.zero_add]
  have hABA : ∀ x, A (B (A x)) = T (A x) := fun x => by
    dsimp only [T]; rw [hA2 x, hB.map_zero, G.add_zero]
  have hBAB : ∀ x, B (A (B x)) = T (N x) := fun x => by
    have h1 : B (T x) = G.add (B (A (B x))) (B (B (A x))) := hB _ _
    rw [hB2 (A x), ← hTB x] at h1
    have h2 := congrArg (fun t => G.add t (T (A x))) h1
    rw [G.add_assoc (B (A (B x))) (G.neg (T (A x))) (T (A x)), G.neg_add, G.add_zero] at h2
    rw [← h2, G.add_comm, ← hT_endo]
  have hNAN : ∀ x, N (A (N x)) = T (N x) := fun x => by
    rw [hAN x]
    change G.add (A (A (B x))) (B (A (B x))) = T (N x)
    rw [hA2 (B x), G.zero_add, hBAB x]
  let E : Nat → Nat → α → α := fun i j =>
    match i, j with
    | 0, 0 => fun x => U (B (A x))
    | 0, 1 => fun x => U (N x)
    | 1, 0 => A
    | 1, 1 => fun x => U (A (B x))
    | _, _ => fun _ => G.zero
  have hE_endo : ∀ i j, i < 2 → j < 2 → IsAddEndo G (E i j) := fun i j hi hj => by
    cases i with
    | zero =>
      cases j with
      | zero => intro x y; change U (B (A (G.add x y))) = G.add (U (B (A x))) (U (B (A y))); rw [hA, hB, hU_endo]
      | succ j =>
        cases j with
        | zero => intro x y; change U (N (G.add x y)) = G.add (U (N x)) (U (N y)); rw [hN_endo, hU_endo]
        | succ k' => exact False.elim (not_succ_succ_lt_two k' hj)
    | succ i =>
      cases i with
      | zero =>
        cases j with
        | zero => exact hA
        | succ j =>
          cases j with
          | zero => intro x y; change U (A (B (G.add x y))) = G.add (U (A (B x))) (U (A (B y))); rw [hB, hA, hU_endo]
          | succ k' => exact False.elim (not_succ_succ_lt_two k' hj)
      | succ k' => exact False.elim (not_succ_succ_lt_two k' hi)
  have hE_T : ∀ i j, i < 2 → j < 2 → ∀ x, E i j (T x) = T (E i j x) := fun i j hi hj x => by
    have hUT_comm : ∀ y, U (T y) = T (U y) := fun y => by rw [hUT y, hTU y]
    cases i with
    | zero =>
      cases j with
      | zero => change U (B (A (T x))) = T (U (B (A x))); rw [← hTA, ← hTB, hUT_comm]
      | succ j =>
        cases j with
        | zero => change U (N (T x)) = T (U (N x)); rw [← hTN, hUT_comm]
        | succ k' => exact False.elim (not_succ_succ_lt_two k' hj)
    | succ i =>
      cases i with
      | zero =>
        cases j with
        | zero => exact (hTA x).symm
        | succ j =>
          cases j with
          | zero => change U (A (B (T x))) = T (U (A (B x))); rw [← hTB, ← hTA, hUT_comm]
          | succ k' => exact False.elim (not_succ_succ_lt_two k' hj)
      | succ k' => exact False.elim (not_succ_succ_lt_two k' hi)
  have hE_mul : ∀ i j k l, i < 2 → j < 2 → k < 2 → l < 2 → ∀ x,
      E i j (E k l x) = if j = k then E i l x else G.zero := fun i j k l hi hj hk hl x => by
    cases i with
    | zero =>
      cases j with
      | zero =>
        cases k with
        | zero =>
          cases l with
          | zero =>
            change U (B (A (U (B (A x))))) = if 0 = 0 then U (B (A x)) else G.zero
            rw [← hUA, ← hUB, hABA x, ← hTB, hUT, ite_pos rfl]
          | succ l =>
            cases l with
            | zero =>
              change U (B (A (U (N x)))) = if 0 = 0 then U (N x) else G.zero
              rw [← hUA, ← hUB, hAN x, hBAB x, hUT, ite_pos rfl]
            | succ l' => exact False.elim (not_succ_succ_lt_two l' hl)
        | succ k =>
          cases k with
          | zero =>
            cases l with
            | zero =>
              change U (B (A (A x))) = if 0 = 1 then A x else G.zero
              rw [hA2 x, hB.map_zero, hU_endo.map_zero, ite_neg (by decide)]
            | succ l =>
              cases l with
              | zero =>
                change U (B (A (U (A (B x))))) = if 0 = 1 then U (A (B x)) else G.zero
                rw [← hUA, hA2 (B x), hU_endo.map_zero, hB.map_zero, hU_endo.map_zero, ite_neg (by decide)]
              | succ l' => exact False.elim (not_succ_succ_lt_two l' hl)
          | succ k' => exact False.elim (not_succ_succ_lt_two k' hk)
      | succ j =>
        cases j with
        | zero =>
          cases k with
          | zero =>
            cases l with
            | zero =>
              change U (N (U (B (A x)))) = if 1 = 0 then U (B (A x)) else G.zero
              rw [← hUN, ← hNA x, hN2 (A x), hU_endo.map_zero, hU_endo.map_zero, ite_neg (by decide)]
            | succ l =>
              cases l with
              | zero =>
                change U (N (U (N x))) = if 1 = 0 then U (N x) else G.zero
                rw [← hUN, hN2 x, hU_endo.map_zero, hU_endo.map_zero, ite_neg (by decide)]
              | succ l' => exact False.elim (not_succ_succ_lt_two l' hl)
          | succ k =>
            cases k with
            | zero =>
              cases l with
              | zero =>
                change U (N (A x)) = if 1 = 1 then U (B (A x)) else G.zero
                rw [hNA x, ite_pos rfl]
              | succ l =>
                cases l with
                | zero =>
                  change U (N (U (A (B x)))) = if 1 = 1 then U (N x) else G.zero
                  rw [← hUN, ← hAN x, hNAN x, hUT, ite_pos rfl]
                | succ l' => exact False.elim (not_succ_succ_lt_two l' hl)
            | succ k' => exact False.elim (not_succ_succ_lt_two k' hk)
        | succ j' => exact False.elim (not_succ_succ_lt_two j' hj)
    | succ i =>
      cases i with
      | zero =>
        cases j with
        | zero =>
          cases k with
          | zero =>
            cases l with
            | zero =>
              change A (U (B (A x))) = if 0 = 0 then A x else G.zero
              rw [← hUA, hABA x, hUT, ite_pos rfl]
            | succ l =>
              cases l with
              | zero =>
                change A (U (N x)) = if 0 = 0 then U (A (B x)) else G.zero
                rw [← hUA, hAN x, ite_pos rfl]
              | succ l' => exact False.elim (not_succ_succ_lt_two l' hl)
          | succ k =>
            cases k with
            | zero =>
              cases l with
              | zero =>
                change A (A x) = if 0 = 1 then A x else G.zero
                rw [hA2 x, ite_neg (by decide)]
              | succ l =>
                cases l with
                | zero =>
                  change A (U (A (B x))) = if 0 = 1 then U (A (B x)) else G.zero
                  rw [← hUA, hA2 (B x), hU_endo.map_zero, ite_neg (by decide)]
                | succ l' => exact False.elim (not_succ_succ_lt_two l' hl)
            | succ k' => exact False.elim (not_succ_succ_lt_two k' hk)
        | succ j =>
          cases j with
          | zero =>
            cases k with
            | zero =>
              cases l with
              | zero =>
                change U (A (B (U (B (A x))))) = if 1 = 0 then A x else G.zero
                rw [← hUB, ← hUA, hB2 (A x), hA.map_neg, hU_endo.map_neg, hU_endo.map_neg,
                    ← hTA, hA2 x, hT_endo.map_zero, hU_endo.map_zero, hU_endo.map_zero, G.neg_zero,
                    ite_neg (by decide)]
              | succ l =>
                cases l with
                | zero =>
                  change U (A (B (U (N x)))) = if 1 = 0 then U (A (B x)) else G.zero
                  rw [← hUB, ← hUA, ← hAN (N x), hN2 x, hA.map_zero, hU_endo.map_zero, hU_endo.map_zero,
                      ite_neg (by decide)]
                | succ l' => exact False.elim (not_succ_succ_lt_two l' hl)
            | succ k =>
              cases k with
              | zero =>
                cases l with
                | zero =>
                  change U (A (B (A x))) = if 1 = 1 then A x else G.zero
                  rw [hABA x, hUT, ite_pos rfl]
                | succ l =>
                  cases l with
                  | zero =>
                    change U (A (B (U (A (B x))))) = if 1 = 1 then U (A (B x)) else G.zero
                    rw [← hUB, ← hUA, hABA (B x), hUT, ite_pos rfl]
                  | succ l' => exact False.elim (not_succ_succ_lt_two l' hl)
              | succ k' => exact False.elim (not_succ_succ_lt_two k' hk)
          | succ j' => exact False.elim (not_succ_succ_lt_two j' hj)
      | succ i' => exact False.elim (not_succ_succ_lt_two i' hi)
  have hE_sum : ∀ x, sumFinG G (fun i => E i i x) 2 = x := fun x => by
    change G.add (G.add G.zero (U (B (A x)))) (U (A (B x))) = x
    rw [G.zero_add, ← hU_endo, G.add_comm]
    exact hUT x
  have hB_rec : ∀ x, B x = G.sub (T (E 0 1 x)) (E 1 0 x) := fun x => by
    change B x = G.sub (T (U (G.add (A x) (B x)))) (A x)
    rw [hTU, G.add_comm (A x) (B x), G.sub_eq, G.add_assoc, G.add_neg, G.add_zero]
  exact ⟨hT_endo, hTA, hTB, hE_endo, hE_T, hE_mul, hE_sum, fun _ => rfl, hB_rec⟩

/-! ### 1.6.3 Universal `M_n(R)` Single-Axiom Realization for ALL `n ≥ 3` & ANY Unit `θ` (`Q(θ)·θ = 1`) -/

/-- Core non-commutative relations for `M_n(R)` (`n ≥ 3`) with unit `T := ∑ A^i N A^{n+1-i}`
    having inverse `Q(T)` (`Q(T) · T - I = 0`, encoded as `(-1) :: Q`!). -/
def mnUnitCoreRels (n : Nat) (Q : ZPoly) : List NCPoly :=
  [polyAnSubI n, ncPolyOfZPoly (polySumEiiAux n n) ((-1) :: Q)] ++ (natListSkip1 n).map polyNAkN

/-- Folded defect list for `MnUnitSingleAxiom n Q scalarRels` (`n ≥ 3`),
    reusing the EXACT same `mnZOp n` subtraction term unchanged! -/
def mnUnitDefect {α : Type} (n : Nat) (Q : ZPoly) (scalarRels : List ZPoly)
    (star : α → α → α) (w : α) : Defect α :=
  let e := star (star w w) (star w w)
  let R : α → α := fun u => star u e
  let L : α → α := fun v => star e v
  let op := mnZOp n star w
  let z₀ := op w w
  let S : α → α := fun u => op (R u) (op z₀ (L u))
  let dBilin : Defect α :=
    { ι := α × α
      P := fun ab => op (star ab.1 ab.2) (op (R ab.1) (op z₀ (L ab.2)))
      Q := fun _  => op (star e e) (op (R e) (op z₀ (L e)))
      s := (e, e), hs := rfl }
  let dAddR : Defect α :=
    { ι := α × α
      P := fun ab => op (R (op ab.1 ab.2)) (R ab.1)
      Q := fun ab => op (R (op ab.2 ab.2)) (R ab.2)
      s := (w, w), hs := rfl }
  let dAddL : Defect α :=
    { ι := α × α
      P := fun ab => op (L (op ab.1 ab.2)) (L ab.1)
      Q := fun ab => op (L (op ab.2 ab.2)) (L ab.2)
      s := (w, w), hs := rfl }
  let dNilp : Defect α :=
    { ι := α
      P := fun a => S (S a)
      Q := fun _ => S (S z₀)
      s := z₀, hs := rfl }
  let allRels : List NCPoly :=
    mnUnitCoreRels n Q ++ scalarRels.map (ncPolyOfZPoly (polySumEiiAux n n))
  let dRels : List (Defect α) := allRels.map fun p =>
    { ι := α
      P := fun a => magmaEvalNCPoly op z₀ R L p a
      Q := fun _ => magmaEvalNCPoly op z₀ R L p z₀
      s := z₀, hs := rfl }
  foldDefects op w ([dBilin, dAddR, dAddL, dNilp] ++ dRels)

/-- **THE UNIVERSAL `M_n(R)` SINGLE PURE-MAGMA IDENTITY FOR ALL `n ≥ 3` AND ANY UNIT-GENERATED RING `R`!** -/
def MnUnitSingleAxiom (n : Nat) (Q : ZPoly) (scalarRels : List ZPoly) {α : Type}
    (star : α → α → α) : Prop :=
  ∀ w : α,
    let op := mnZOp n star w
    let D := mnUnitDefect n Q scalarRels star w
    MasterAbelianFusionLaw op D.P D.Q

/-- Core matrix-unit operator structure for `M_n(R)` (`n ≥ 3`) with central unit
    `T := ∑_{i<n} A^i N A^{n+1-i}` satisfying `Q(T) · T = I`. -/
def IsMnUnitOps {α : Type} (n : Nat) (Q : ZPoly) (G : AbGroup α) (A B : α → α) : Prop :=
  let N : α → α := fun u => G.add (A u) (B u)
  let T : α → α := fun u => sumFinG G (fun i => iter A i (N (iter A (n + 1 - i) u))) n
  (∀ x, iter A n x = x) ∧
  (∀ k, k < n → k ≠ 1 → ∀ x, N (iter A k (N x)) = G.zero) ∧
  (∀ x, evalPoly G T Q (T x) = x)

/-- **THEOREM 1.14 (Universal `M_n(R)` Single-Axiom Realization for ALL `n ≥ 3` & ANY Unit `θ`):** -/
theorem mnUnit_universal_realization {α : Type} (w₀ : α) {n : Nat} (hn : 3 ≤ n)
    (Q : ZPoly) (scalarRels : List ZPoly) (star : α → α → α) :
    MnUnitSingleAxiom n Q scalarRels star ↔
    ∃ (G : AbGroup α) (A B : α → α),
      IsAddEndo G A ∧ IsAddEndo G B ∧
      (∀ a b : α, star a b = G.add (A a) (B b)) ∧
      IsMnUnitOps n Q G A B ∧
      (∀ P ∈ scalarRels, ∀ x : α,
        evalPoly G (fun u => sumFinG G (fun i => iter A i (G.add (A (iter A (n + 1 - i) u))
                                                                 (B (iter A (n + 1 - i) u)))) n) P x = G.zero) := by
  have hn1 : (n - 1) + 1 = n := Nat.sub_add_cancel (Nat.le_trans (by decide : 1 ≤ 3) hn)
  have hn2 : (n - 2) + 1 = n - 1 := by
    have hge2 : 2 ≤ n := Nat.le_trans (by decide : 2 ≤ 3) hn
    have h1 : (n - 2) + 2 = n := Nat.sub_add_cancel hge2
    have h2 : ((n - 2) + 1) + 1 = (n - 1) + 1 := by rw [Nat.add_assoc, h1, hn1]
    exact Nat.succ.inj h2
  have hn_pos : 0 < n := Nat.lt_of_lt_of_le (by decide : 0 < 3) hn
  have hnm1_lt : n - 1 < n := by
    have h : n - 1 < (n - 1) + 1 := Nat.lt_succ_self (n - 1); rw [hn1] at h; exact h
  have hnm1_ne1 : n - 1 ≠ 1 := by
    intro heq
    have h : n = 2 := by rw [← hn1, heq]
    rw [h] at hn; exact (by decide : ¬ (3 ≤ 2)) hn
  constructor
  · intro hAx
    let e := star (star w₀ w₀) (star w₀ w₀)
    let R : α → α := fun u => star u e
    let L : α → α := fun v => star e v
    let op := mnZOp n star w₀
    let D := mnUnitDefect n Q scalarRels star w₀
    have ⟨hT, hDef⟩ := (master_abelian_fusion op D.P D.Q D.s D.hs).mp (hAx w₀)
    let G := tarskiToAbGroup op w₀ hT
    let z₀ : α := op w₀ w₀
    have hz0 : z₀ = G.zero := rfl
    have hAll := (foldDefects_iff G w₀ _).mp hDef
    have hBilin : ∀ a b : α, G.sub (star a b) (G.add (R a) (L b)) = G.sub (star e e) (G.add (R e) (L e)) := by
      have hm := hAll _ (List.Mem.head _)
      intro a b
      have h := hm (a, b)
      change G.sub (star a b) (G.sub (R a) (G.sub G.zero (L b))) =
             G.sub (star e e) (G.sub (R e) (G.sub G.zero (L e))) at h
      rw [G.zero_sub, G.sub_neg, G.zero_sub, G.sub_neg] at h; exact h
    have hAddR : ∀ a b : α, G.sub (R (G.sub a b)) (R a) = G.sub (R (G.sub b b)) (R b) := by
      have hm := hAll _ (List.Mem.tail _ (List.Mem.head _))
      intro a b; exact hm (a, b)
    have hAddL : ∀ a b : α, G.sub (L (G.sub a b)) (L a) = G.sub (L (G.sub b b)) (L b) := by
      have hm := hAll _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
      intro a b; exact hm (a, b)
    have hNilpRaw : ∀ a : α, G.add (R (G.add (R a) (L a))) (L (G.add (R a) (L a))) =
                             G.add (R (G.add (R G.zero) (L G.zero))) (L (G.add (R G.zero) (L G.zero))) := by
      have hm := hAll _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))
      intro a
      have h := hm a
      change G.sub (R (G.sub (R a) (G.sub G.zero (L a)))) (G.sub G.zero (L (G.sub (R a) (G.sub G.zero (L a))))) =
             G.sub (R (G.sub (R G.zero) (G.sub G.zero (L G.zero))))
                   (G.sub G.zero (L (G.sub (R G.zero) (G.sub G.zero (L G.zero))))) at h
      simp only [G.zero_sub, G.sub_neg] at h; exact h
    let A₀ : α → α := fun u => G.sub (R u) (R G.zero)
    let B₀ : α → α := fun v => G.sub (L v) (L G.zero)
    have hA₀ : IsAddEndo G A₀ := isAddEndo_of_sub_def G R hAddR
    have hB₀ : IsAddEndo G B₀ := isAddEndo_of_sub_def G L hAddL
    have hR_eq : ∀ u : α, R u = G.add (A₀ u) (R G.zero) := fun u => (G.sub_add_cancel (R u) (R G.zero)).symm
    have hL_eq : ∀ v : α, L v = G.add (B₀ v) (L G.zero) := fun v => (G.sub_add_cancel (L v) (L G.zero)).symm
    let k := G.sub (star e e) (G.add (R e) (L e))
    let c := G.add (G.add (R G.zero) (L G.zero)) k
    have hStarAff : ∀ a b : α, star a b = G.add (G.add (A₀ a) (B₀ b)) c := fun a b => by
      have h1 := congrArg (fun t => G.add t (G.add (R a) (L b))) (hBilin a b)
      rw [G.sub_add_cancel, G.add_comm k] at h1
      rw [h1, hR_eq a, hL_eq b]
      rw [G.add_assoc (A₀ a) (R G.zero), ← G.add_assoc (R G.zero) (B₀ b),
          G.add_comm (R G.zero) (B₀ b), G.add_assoc (B₀ b) (R G.zero),
          ← G.add_assoc (A₀ a) (B₀ b), G.add_assoc (G.add (A₀ a) (B₀ b))]
    have hNilp : ∀ x : α, G.add (A₀ (G.add (A₀ x) (B₀ x))) (B₀ (G.add (A₀ x) (B₀ x))) = G.zero := fun x => by
      let S₀ : α → α := fun u => G.add (A₀ u) (B₀ u)
      have hS₀ : IsAddEndo G S₀ := fun u v => by
        dsimp only [S₀]; rw [hA₀, hB₀]
        rw [G.add_assoc (A₀ u) (A₀ v), ← G.add_assoc (A₀ v) (B₀ u),
            G.add_comm (A₀ v) (B₀ u), G.add_assoc (B₀ u) (A₀ v), ← G.add_assoc (A₀ u) (B₀ u)]
      let cS := G.add (R G.zero) (L G.zero)
      have hRL_eq : ∀ u, G.add (R u) (L u) = G.add (S₀ u) cS := fun u => by
        rw [hR_eq u, hL_eq u]
        rw [G.add_assoc (A₀ u) (R G.zero), ← G.add_assoc (R G.zero) (B₀ u),
            G.add_comm (R G.zero) (B₀ u), G.add_assoc (B₀ u) (R G.zero),
            ← G.add_assoc (A₀ u) (B₀ u)]
      have h1 : G.add (R (G.add (R x) (L x))) (L (G.add (R x) (L x))) =
                G.add (S₀ (S₀ x)) (G.add (R (G.add (R G.zero) (L G.zero))) (L (G.add (R G.zero) (L G.zero)))) := by
        rw [hRL_eq (G.add (R x) (L x)), hRL_eq x, hS₀, G.add_assoc (S₀ (S₀ x))]
        have hz : G.add (R G.zero) (L G.zero) = cS := rfl
        rw [hz, ← hRL_eq cS]
      have h2 : G.add (S₀ (S₀ x)) (G.add (R (G.add (R G.zero) (L G.zero))) (L (G.add (R G.zero) (L G.zero)))) =
                G.add G.zero (G.add (R (G.add (R G.zero) (L G.zero))) (L (G.add (R G.zero) (L G.zero)))) := by
        rw [G.zero_add, ← h1]; exact hNilpRaw x
      exact G.add_right_cancel h2
    have ⟨hConst_e, hIdemp_e, _, _, _, _, _⟩ :=
      origin_e_automatic_linearity G hA₀ hB₀ c hStarAff hNilp
    have he_idemp : star e e = e := by
      have h := hConst_e w₀; change e = _ at h; rw [h]; exact hIdemp_e
    have he_zero : e = G.zero := by
      have h1 : op e e = G.zero := G.sub_self e
      have hRe_e : R e = e := he_idemp
      have hLe_e : L e = e := he_idemp
      have hiterR_e : ∀ k, iter R k e = e := iter_fix_of_fix hRe_e
      have h2 : op e e = e := by
        change star (iter R (n - 1) e)
                    (iter R (n - 1) (star (iter R (n - 1) e)
                                          (iter R (n - 2) (L (star (iter R (n - 1) e) (iter R (n - 1) e)))))) = e
        simp only [hiterR_e, he_idemp, hLe_e]
      rw [← h2, h1]
    have hR0 : R G.zero = G.zero := by change star G.zero e = G.zero; rw [← he_zero, he_idemp]
    have hL0 : L G.zero = G.zero := by change star e G.zero = G.zero; rw [← he_zero, he_idemp]
    have hc0 : c = G.zero := by
      have h := hStarAff G.zero G.zero
      rw [hA₀.map_zero, hB₀.map_zero, G.add_zero, G.zero_add] at h
      rw [← h, ← he_zero, he_idemp]
    have hRe : ∀ u, R u = A₀ u := fun u => by rw [hR_eq u, hR0, G.add_zero]
    have hLe : ∀ v, L v = B₀ v := fun v => by rw [hL_eq v, hL0, G.add_zero]
    have hStarLin : ∀ a b, star a b = G.add (A₀ a) (B₀ b) := fun a b => by
      rw [hStarAff a b, hc0, G.add_zero]
    have hRelEval : ∀ p ∈ (mnUnitCoreRels n Q ++ scalarRels.map (ncPolyOfZPoly (polySumEiiAux n n))),
        ∀ x : α, evalNCPoly G A₀ B₀ p x = G.zero := fun p hp x => by
      have hm := hAll _ (lmem_append_right [_, _, _, _] (lmem_map_of_mem _ hp))
      have h := hm x
      change magmaEvalNCPoly op z₀ R L p x = magmaEvalNCPoly op z₀ R L p z₀ at h
      rw [magmaEvalNCPoly_eq_evalNCPoly G (op := op) (fun _ _ => rfl) hz0 hRe hLe p x,
          magmaEvalNCPoly_eq_evalNCPoly G (op := op) (fun _ _ => rfl) hz0 hRe hLe p z₀,
          hz0, evalNCPoly_zero_arg G hA₀ hB₀ p] at h
      exact h
    let T : α → α := fun u => sumFinG G (fun i => iter A₀ i (G.add (A₀ (iter A₀ (n + 1 - i) u))
                                                                   (B₀ (iter A₀ (n + 1 - i) u)))) n
    have hT_eq : ∀ u, evalNCPoly G A₀ B₀ (polySumEiiAux n n) u = T u := fun u =>
      evalNCPoly_sumEiiAux G hA₀ n n u
    have hT_poly_eq : ∀ (P : ZPoly) (x : α),
        evalNCPoly G A₀ B₀ (ncPolyOfZPoly (polySumEiiAux n n) P) x = evalPoly G T P x := fun P x => by
      rw [evalNCPoly_ofZPoly G hA₀ hB₀]
      have heq_f : ∀ (Q' : ZPoly) (y : α),
          evalPoly G (evalNCPoly G A₀ B₀ (polySumEiiAux n n)) Q' y = evalPoly G T Q' y := fun Q' => by
        induction Q' with
        | nil => intro _; rfl
        | cons c' cs' ih =>
          intro y
          change G.add (zsmul G c' y) (evalPoly G _ cs' (evalNCPoly G A₀ B₀ (polySumEiiAux n n) y)) =
                 G.add (zsmul G c' y) (evalPoly G T cs' (T y))
          rw [hT_eq y, ih (T y)]
      exact heq_f P x
    have hAn : ∀ x, iter A₀ n x = x := fun x => by
      have h := hRelEval (polyAnSubI n) (lmem_append_left (lmem_append_left (List.Mem.head _))) x
      rw [evalNCPoly_AnSubI] at h
      exact eq_of_sub_eq_zero G h
    have hQT : ∀ x, evalPoly G T Q (T x) = x := fun x => by
      have h := hRelEval (ncPolyOfZPoly (polySumEiiAux n n) ((-1) :: Q))
                  (lmem_append_left (lmem_append_left (List.Mem.tail _ (List.Mem.head _)))) x
      rw [hT_poly_eq] at h
      change G.add (zsmul G (-1) x) (evalPoly G T Q (T x)) = G.zero at h
      rw [zsmul_neg_one_eq] at h
      have h2 := congrArg (fun t => G.add x t) h
      rw [← G.add_assoc, G.add_neg, G.zero_add, G.add_zero] at h2
      exact h2
    have hNAkN : ∀ k, k < n → k ≠ 1 → ∀ x,
        G.add (A₀ (iter A₀ k (G.add (A₀ x) (B₀ x)))) (B₀ (iter A₀ k (G.add (A₀ x) (B₀ x)))) = G.zero := fun k hk hne x => by
      have hm_k : polyNAkN k ∈ mnUnitCoreRels n Q :=
        lmem_append_right [_, _] (lmem_map_of_mem _ (mem_natListSkip1_iff.mpr ⟨hk, hne⟩))
      have h := hRelEval (polyNAkN k) (lmem_append_left hm_k) x
      rw [evalNCPoly_NAkN G hA₀ hB₀ k x] at h; exact h
    have hScalars : ∀ P ∈ scalarRels, ∀ x, evalPoly G T P x = G.zero := fun P hP x => by
      have hm_p := lmem_append_right (mnUnitCoreRels n Q) (lmem_map_of_mem (ncPolyOfZPoly (polySumEiiAux n n)) hP)
      have h := hRelEval _ hm_p x
      rw [hT_poly_eq] at h; exact h
    exact ⟨G, A₀, B₀, hA₀, hB₀, hStarLin, ⟨hAn, hNAkN, hQT⟩, hScalars⟩
  · rintro ⟨G, A, B, hA, hB, hStar, ⟨hAn, hNAkN, hQT⟩, hScalars⟩
    intro w
    let N : α → α := fun u => G.add (A u) (B u)
    have hNAkN' : ∀ k, k < n → k ≠ 1 → ∀ y, N (iter A k (N y)) = G.zero := hNAkN
    have hN_endo : IsAddEndo G N := fun u v => by
      dsimp only [N]; rw [hA, hB]
      rw [G.add_assoc (A u) (A v), ← G.add_assoc (A v) (B u), G.add_comm (A v) (B u),
          G.add_assoc (B u) (A v), ← G.add_assoc (A u) (B u)]
    have hN2 : ∀ x, N (N x) = G.zero := fun x => hNAkN' 0 hn_pos (by decide) x
    have hB_eq : ∀ x, B x = G.sub (N x) (A x) := fun x => by
      dsimp only [N]; rw [G.sub_eq, G.add_comm (A x) (B x), G.add_assoc, G.add_neg, G.add_zero]
    let e := star (star w w) (star w w)
    have he0 : e = G.zero := by
      change star (star w w) (star w w) = G.zero
      rw [hStar w w, hStar]; exact hN2 w
    let R : α → α := fun u => star u e
    let L : α → α := fun v => star e v
    have hRe : ∀ u, R u = A u := fun u => by change star u e = A u; rw [he0, hStar, hB.map_zero, G.add_zero]
    have hLe : ∀ v, L v = B v := fun v => by change star e v = B v; rw [he0, hStar, hA.map_zero, G.zero_add]
    have hiterR : ∀ k u, iter R k u = iter A k u := fun k u => by
      induction k with
      | zero => rfl
      | succ k ih => change R (iter R k u) = A (iter A k u); rw [ih, hRe]
    let op := mnZOp n star w
    have hop : ∀ a b : α, op a b = G.sub a b := fun a b => by
      change star (iter R (n - 1) a)
                  (iter R (n - 1) (star (iter R (n - 1) b)
                                        (iter R (n - 2) (L (star (iter R (n - 1) b) (iter R (n - 1) b)))))) = G.sub a b
      simp only [hiterR, hLe]
      have hAn1 : ∀ u, A (iter A (n - 1) u) = u := fun u => by
        change iter A ((n - 1) + 1) u = u; rw [hn1]; exact hAn u
      have hAn2 : ∀ u, iter A (n - 2) (A u) = iter A (n - 1) u := fun u => by
        rw [← iter_succ_right, hn2]
      have hx2 : star (iter A (n - 1) b) (iter A (n - 1) b) = N (iter A (n - 1) b) := hStar _ _
      rw [hx2]
      have hx3 : iter A (n - 2) (B (N (iter A (n - 1) b))) =
                 G.neg (iter A (n - 1) (N (iter A (n - 1) b))) := by
        rw [hB_eq, hN2, G.zero_sub, (iter_endo G hA (n - 2)).map_neg, hAn2]
      rw [hx3]
      have hx13 : star (iter A (n - 1) b) (G.neg (iter A (n - 1) (N (iter A (n - 1) b)))) =
                  G.add b (N (iter A (n - 1) b)) := by
        rw [hStar, hAn1, hB.map_neg, hB_eq, hNAkN' (n - 1) hnm1_lt hnm1_ne1, G.zero_sub, G.neg_neg, hAn1]
      rw [hx13, hStar, hAn1, iter_endo G hA (n - 1), hB, hB_eq, hB_eq,
          hNAkN' (n - 1) hnm1_lt hnm1_ne1, G.zero_sub, hAn1, hAn1,
          G.sub_eq (N (iter A (n - 1) b)) b, G.add_comm (N (iter A (n - 1) b)) (G.neg b),
          G.add_assoc (G.neg b), G.add_neg, G.add_zero, ← G.sub_eq]
    let T : α → α := fun u => sumFinG G (fun i => iter A i (N (iter A (n + 1 - i) u))) n
    have hT_eq : ∀ u, evalNCPoly G A B (polySumEiiAux n n) u = T u := fun u =>
      evalNCPoly_sumEiiAux G hA n n u
    have hT_poly_eq : ∀ (P : ZPoly) (x : α),
        evalNCPoly G A B (ncPolyOfZPoly (polySumEiiAux n n) P) x = evalPoly G T P x := fun P x => by
      rw [evalNCPoly_ofZPoly G hA hB]
      have heq_f : ∀ (Q' : ZPoly) (y : α),
          evalPoly G (evalNCPoly G A B (polySumEiiAux n n)) Q' y = evalPoly G T Q' y := fun Q' => by
        induction Q' with
        | nil => intro _; rfl
        | cons c' cs' ih =>
          intro y
          change G.add (zsmul G c' y) (evalPoly G _ cs' (evalNCPoly G A B (polySumEiiAux n n) y)) =
                 G.add (zsmul G c' y) (evalPoly G T cs' (T y))
          rw [hT_eq y, ih (T y)]
      exact heq_f P x
    have hT : TarskiLaw op := tarskiLaw_congr (fun a b => (hop a b).symm) (abGroup_to_tarski G)
    let D := mnUnitDefect n Q scalarRels star w
    refine (master_abelian_fusion op D.P D.Q D.s D.hs).mpr ⟨hT, ?_⟩
    have hz0 : op w w = G.zero := by rw [hop, G.sub_self]
    refine (foldDefects_iff (tarskiToAbGroup op w hT) w _).mpr ?_
    intro d hd
    cases hd with
    | head =>
      rintro ⟨a, b⟩
      change op (star a b) (op (R a) (op (op w w) (L b))) =
             op (star e e) (op (R e) (op (op w w) (L e)))
      simp only [hop, G.zero_sub, G.sub_neg, hRe, hLe, hStar, G.sub_self]
    | tail _ hd =>
      cases hd with
      | head =>
        rintro ⟨a, b⟩
        change op (R (op a b)) (R a) = op (R (op b b)) (R b)
        simp only [hop, hRe, hA.map_sub, G.sub_self, hA.map_zero, G.zero_sub]
        rw [G.sub_eq, G.sub_eq, G.add_comm (A a), G.add_assoc, G.add_neg, G.add_zero]
      | tail _ hd =>
        cases hd with
        | head =>
          rintro ⟨a, b⟩
          change op (L (op a b)) (L a) = op (L (op b b)) (L b)
          simp only [hop, hLe, hB.map_sub, G.sub_self, hB.map_zero, G.zero_sub]
          rw [G.sub_eq, G.sub_eq, G.add_comm (B a), G.add_assoc, G.add_neg, G.add_zero]
        | tail _ hd =>
          cases hd with
          | head =>
            intro a
            change op (R (op (R a) (op (op w w) (L a)))) (op (op w w) (L (op (R a) (op (op w w) (L a))))) =
                   op (R (op (R (op w w)) (op (op w w) (L (op w w)))))
                      (op (op w w) (L (op (R (op w w)) (op (op w w) (L (op w w))))))
            simp only [hop, G.sub_self, G.zero_sub, G.sub_neg, hRe, hLe]
            change N (N a) = N (N G.zero); rw [hN2 a, hN2 G.zero]
          | tail _ hd =>
            obtain ⟨p, hp, rfl⟩ := lmem_of_mem_map _ hd
            intro a
            change magmaEvalNCPoly op (op w w) R L p a = magmaEvalNCPoly op (op w w) R L p (op w w)
            rw [magmaEvalNCPoly_eq_evalNCPoly G (op := op) hop hz0 hRe hLe p a,
                magmaEvalNCPoly_eq_evalNCPoly G (op := op) hop hz0 hRe hLe p (op w w),
                hz0, evalNCPoly_zero_arg G hA hB p]
            cases lmem_append_iff hp with
            | inl hp_core =>
              cases lmem_append_iff hp_core with
              | inl hp_head =>
                cases hp_head with
                | head =>
                  rw [evalNCPoly_AnSubI, hAn a, G.sub_self]
                | tail _ hp_h2 =>
                  cases hp_h2 with
                  | head =>
                    rw [hT_poly_eq]
                    change G.add (zsmul G (-1) a) (evalPoly G T Q (T a)) = G.zero
                    rw [zsmul_neg_one_eq, hQT a, G.neg_add]
                  | tail _ h => cases h
              | inr hp_skip =>
                obtain ⟨k, hk, rfl⟩ := lmem_of_mem_map _ hp_skip
                obtain ⟨hk_lt, hk_ne⟩ := mem_natListSkip1_iff.mp hk
                rw [evalNCPoly_NAkN G hA hB k a]
                exact hNAkN k hk_lt hk_ne a
            | inr hp_sc =>
              obtain ⟨P, hP, rfl⟩ := lmem_of_mem_map _ hp_sc
              rw [hT_poly_eq]
              exact hScalars P hP a

private theorem sumFinG_succ_shift {α : Type} (G : AbGroup α) (f : Nat → α) :
    ∀ k : Nat, sumFinG G f (k + 1) = G.add (f 0) (sumFinG G (fun i => f (i + 1)) k)
  | 0 => by change G.add G.zero (f 0) = G.add (f 0) G.zero; rw [G.zero_add, G.add_zero]
  | k + 1 => by
    change G.add (sumFinG G f (k + 1)) (f (k + 1)) =
           G.add (f 0) (G.add (sumFinG G (fun i => f (i + 1)) k) (f (k + 1)))
    rw [sumFinG_succ_shift G f k, G.add_assoc]

private theorem iter_mod_of_period {α : Type} {A : α → α} {n : Nat}
    (_hn : 0 < n) (hAn : ∀ x, iter A n x = x) :
    ∀ (k : Nat) (x : α), iter A k x = iter A (k % n) x :=
  iter_mod hAn

/-- **THEOREM 1.14b (Automatic Centrality & ALL `n⁴` Matrix-Unit Equations for `M_n(R)`, `n ≥ 3`):**
    From `IsMnUnitOps n Q G A B` (`A^n = I`, `N A^k N = 0` for `k ≠ 1`, `Q(T) · T = I`),
    `T := ∑_{i<n} A^i N A^{n+1-i}` is AUTOMATICALLY central (`T A = A T`, `T B = B T`,
    `T N = N A N = N T`), and `E_{i, j} := Q(T) A^i N A^{n + 1 - j}` satisfy ALL `n⁴`
    matrix-unit equations `E_{ij} E_{kl} = δ_{jk} E_{il}`, `∑ E_{ii} = I`, `E_{ij} T = T E_{ij}`,
    and reconstruct `A` and `B`! -/
theorem mnUnit_matrix_units_from_AB {α : Type} {n : Nat} (hn : 3 ≤ n) (Q : ZPoly)
    (G : AbGroup α) {A B : α → α} (hA : IsAddEndo G A) (hB : IsAddEndo G B)
    (hOps : IsMnUnitOps n Q G A B) :
    let N : α → α := fun u => G.add (A u) (B u)
    let T : α → α := fun u => sumFinG G (fun i => iter A i (N (iter A (n + 1 - i) u))) n
    let U : α → α := evalPoly G T Q
    let E : Nat → Nat → α → α := fun i j x => U (iter A i (N (iter A (n + 1 - j) x)))
    IsAddEndo G T ∧
    (∀ x, T (A x) = A (T x)) ∧
    (∀ x, T (B x) = B (T x)) ∧
    (∀ i j, i < n → j < n → IsAddEndo G (E i j)) ∧
    (∀ i j, i < n → j < n → ∀ x, E i j (T x) = T (E i j x)) ∧
    (∀ i j k l, i < n → j < n → k < n → l < n → ∀ x, E i j (E k l x) = if j = k then E i l x else G.zero) ∧
    (∀ x, sumFinG G (fun i => E i i x) n = x) ∧
    (∀ x, A x = sumFinG G (fun j => E ((j + 1) % n) j x) n) ∧
    (∀ x, B x = G.sub (T (E 0 1 x)) (A x)) := by
  obtain ⟨hAn, hNAkN, hQT⟩ := hOps
  have hn_pos : 0 < n := Nat.lt_of_lt_of_le (by decide : 0 < 3) hn
  have h1_lt : 1 < n := Nat.lt_of_lt_of_le (by decide : 1 < 3) hn
  have hn1 : (n - 1) + 1 = n := Nat.sub_add_cancel (Nat.le_trans (by decide : 1 ≤ 3) hn)
  let N : α → α := fun u => G.add (A u) (B u)
  have hNAkN' : ∀ k, k < n → k ≠ 1 → ∀ y, N (iter A k (N y)) = G.zero := hNAkN
  have hN_endo : IsAddEndo G N := fun u v => by
    dsimp only [N]; rw [hA, hB]
    rw [G.add_assoc (A u) (A v), ← G.add_assoc (A v) (B u), G.add_comm (A v) (B u),
        G.add_assoc (B u) (A v), ← G.add_assoc (A u) (B u)]
  let T : α → α := fun u => sumFinG G (fun i => iter A i (N (iter A (n + 1 - i) u))) n
  have hT_endo : IsAddEndo G T := fun u v => by
    dsimp only [T]
    rw [← sumFinG_add]
    exact sumFinG_congr G n (fun i _ => by rw [iter_endo G hA (n + 1 - i), hN_endo, iter_endo G hA i])
  have hmodA : ∀ k x, iter A k x = iter A (k % n) x := iter_mod hAn
  have hAnp1 : ∀ x, iter A (n + 1) x = A x := fun x => by
    change A (iter A n x) = A x; rw [hAn x]
  have hTA : ∀ x, T (A x) = A (T x) := fun x => by
    dsimp only [T]
    rw [sumFinG_endo G hA _ n]
    have hsplit_lhs :
        sumFinG G (fun i => iter A i (N (iter A (n + 1 - i) (A x)))) n =
        G.add (iter A 0 (N (iter A (n + 1 - 0) (A x))))
              (sumFinG G (fun i => iter A (i + 1) (N (iter A (n + 1 - (i + 1)) (A x)))) (n - 1)) := by
      have h := sumFinG_succ_shift G (fun i => iter A i (N (iter A (n + 1 - i) (A x)))) (n - 1)
      rw [hn1] at h; exact h
    have hsplit_rhs :
        sumFinG G (fun i => A (iter A i (N (iter A (n + 1 - i) x)))) n =
        G.add (sumFinG G (fun i => A (iter A i (N (iter A (n + 1 - i) x)))) (n - 1))
              (A (iter A (n - 1) (N (iter A (n + 1 - (n - 1)) x)))) := by
      have h : sumFinG G (fun i => A (iter A i (N (iter A (n + 1 - i) x)))) ((n - 1) + 1) =
               G.add (sumFinG G (fun i => A (iter A i (N (iter A (n + 1 - i) x)))) (n - 1))
                     (A (iter A (n - 1) (N (iter A (n + 1 - (n - 1)) x)))) := rfl
      rw [hn1] at h; exact h
    rw [hsplit_lhs, hsplit_rhs, G.add_comm]
    have hmid :
        sumFinG G (fun i => iter A (i + 1) (N (iter A (n + 1 - (i + 1)) (A x)))) (n - 1) =
        sumFinG G (fun i => A (iter A i (N (iter A (n + 1 - i) x)))) (n - 1) := by
      apply sumFinG_congr G (n - 1)
      intro i hi
      have hi_le : i ≤ n := Nat.le_trans (Nat.le_of_lt hi) (Nat.sub_le n 1)
      have hsub : (n + 1 - (i + 1)) + 1 = n + 1 - i := by
        have h1 : n + 1 - (i + 1) = n - i := Nat.succ_sub_succ n i
        rw [h1, ← Nat.sub_add_comm hi_le]
      change A (iter A i (N (iter A (n + 1 - (i + 1)) (A x)))) = _
      rw [← iter_succ_right, hsub]
    have hlast :
        iter A 0 (N (iter A (n + 1 - 0) (A x))) =
        A (iter A (n - 1) (N (iter A (n + 1 - (n - 1)) x))) := by
      change N (iter A (n + 1) (A x)) = iter A ((n - 1) + 1) (N (iter A (n + 1 - (n - 1)) x))
      rw [hn1, hAn, hAnp1 (A x)]
      have hsub2 : n + 1 - (n - 1) = 2 := by
        have h1 : (n - 1) + 2 = n + 1 := by change (n - 1) + (1 + 1) = n + 1; rw [← Nat.add_assoc, hn1]
        rw [← h1, Nat.add_sub_cancel_left]
      rw [hsub2]
      change N (A (A x)) = N (A (A x)); rfl
    rw [hmid, hlast]
  have hNT : ∀ x, N (T x) = N (A (N x)) := fun x => by
    dsimp only [T]
    rw [sumFinG_endo G hN_endo _ n]
    rw [sumFinG_single G _ n 1 h1_lt (fun i hi hne => hNAkN' i hi hne _)]
    have hsub1 : n + 1 - 1 = n := Nat.add_sub_cancel n 1
    rw [hsub1, hAn x]; rfl
  have hTN : ∀ x, T (N x) = N (A (N x)) := fun x => by
    dsimp only [T]
    rw [sumFinG_single G _ n 0 hn_pos (fun i hi hne => by
      cases i with
      | zero => exact False.elim (hne rfl)
      | succ i' =>
        cases i' with
        | zero =>
          have hsub1 : n + 1 - 1 = n := Nat.add_sub_cancel n 1
          rw [hsub1, hAn (N x)]
          have hz : N (N x) = G.zero := hNAkN' 0 hn_pos (by decide) x
          change A (N (N x)) = G.zero
          rw [hz, hA.map_zero]
        | succ i'' =>
          have hk_lt : n + 1 - (i'' + 1 + 1) < n := by
            have h1 : n + 1 - (i'' + 1 + 1) = n - (i'' + 1) := Nat.succ_sub_succ n (i'' + 1)
            rw [h1]
            exact Nat.sub_lt hn_pos (Nat.zero_lt_succ i'')
          have hk_ne1 : n + 1 - (i'' + 1 + 1) ≠ 1 := by
            intro heq
            have h1 : n - (i'' + 1) = 1 := by rw [← Nat.succ_sub_succ n (i'' + 1)]; exact heq
            have hle : i'' + 1 ≤ n := Nat.le_of_lt (Nat.lt_trans (Nat.lt_succ_self _) hi)
            have h2 : n = (i'' + 1) + 1 := by
              calc n = (n - (i'' + 1)) + (i'' + 1) := (Nat.sub_add_cancel hle).symm
                _ = 1 + (i'' + 1) := by rw [h1]
                _ = (i'' + 1) + 1 := Nat.add_comm _ _
            rw [h2] at hi
            exact Nat.lt_irrefl _ hi
          rw [hNAkN' (n + 1 - (i'' + 1 + 1)) hk_lt hk_ne1 x, (iter_endo G hA (i'' + 1 + 1)).map_zero])]
    have hsub0 : n + 1 - 0 = n + 1 := rfl
    rw [hsub0, hAnp1 (N x)]; rfl
  have hTN_comm : ∀ x, T (N x) = N (T x) := fun x => by rw [hTN x, hNT x]
  have hTB : ∀ x, T (B x) = B (T x) := fun x => by
    have hB_sub : ∀ u, B u = G.sub (N u) (A u) := fun u => by
      dsimp only [N]; rw [G.sub_eq, G.add_comm (A u) (B u), G.add_assoc, G.add_neg, G.add_zero]
    rw [hB_sub x, hT_endo.map_sub, hTN_comm x, hTA x, ← hB_sub (T x)]
  let U : α → α := evalPoly G T Q
  have hU_endo : IsAddEndo G U := evalPoly_map_add G hT_endo Q
  have hUT : ∀ x, U (T x) = x := hQT
  have hTU : ∀ x, T (U x) = x := fun x => by
    dsimp only [U]; rw [evalPoly_comm_A G hT_endo Q x]; exact hQT x
  have hUA : ∀ x, U (A x) = A (U x) := fun x => (evalPoly_comm_other G hA (fun y => (hTA y).symm) Q x).symm
  have hUN : ∀ x, U (N x) = N (U x) := fun x => (evalPoly_comm_other G hN_endo (fun y => (hTN_comm y).symm) Q x).symm
  have hU_iterA : ∀ k x, U (iter A k x) = iter A k (U x) := fun k => by
    induction k with
    | zero => intro _; rfl
    | succ k ih => intro x; change U (A (iter A k x)) = A (iter A k (U x)); rw [hUA, ih]
  have hT_iterA : ∀ k x, T (iter A k x) = iter A k (T x) := fun k => by
    induction k with
    | zero => intro _; rfl
    | succ k ih => intro x; change T (A (iter A k x)) = A (iter A k (T x)); rw [hTA, ih]
  let E : Nat → Nat → α → α := fun i j x => U (iter A i (N (iter A (n + 1 - j) x)))
  have hE_endo : ∀ i j, i < n → j < n → IsAddEndo G (E i j) := fun i j _ _ u v => by
    dsimp only [E]; rw [iter_endo G hA (n + 1 - j), hN_endo, iter_endo G hA i, hU_endo]
  have hE_T : ∀ i j, i < n → j < n → ∀ x, E i j (T x) = T (E i j x) := fun i j _ _ x => by
    dsimp only [E]
    rw [← hT_iterA (n + 1 - j) x, ← hTN_comm, ← hT_iterA i, hUT, hTU]
  have hE_mul : ∀ i j k l, i < n → j < n → k < n → l < n → ∀ x,
      E i j (E k l x) = if j = k then E i l x else G.zero := fun i j k l _ hj hk _ x => by
    dsimp only [E]
    rw [← hU_iterA (n + 1 - j), ← hUN, ← hU_iterA i, ← iter_add_step]
    cases Nat.decEq j k with
    | isTrue heq =>
      rw [ite_pos heq]
      subst heq
      have hsum_j : (n + 1 - j) + j = n + 1 := Nat.sub_add_cancel (Nat.le_of_lt (Nat.lt_trans hj (Nat.lt_succ_self n)))
      rw [hsum_j, hAnp1, ← hTN, ← hT_iterA i, hUT]
    | isFalse hne =>
      rw [ite_neg hne]
      let r := ((n + 1 - j) + k) % n
      have hr_lt : r < n := Nat.mod_lt _ hn_pos
      have hr_ne1 : r ≠ 1 := by
        intro hr1
        have hle_j : j ≤ n + 1 := Nat.le_of_lt (Nat.lt_trans hj (Nat.lt_succ_self n))
        have h1 : ((n + 1 - j) + k + j) % n = (1 + j) % n := by
          rw [Nat.add_mod]
          change (r + j % n) % n = (1 + j) % n
          rw [hr1, Nat.add_mod_mod]
        have h2 : (n + 1 - j) + k + j = n + (1 + k) := by
          rw [Nat.add_right_comm, Nat.sub_add_cancel hle_j, Nat.add_assoc]
        rw [h2, Nat.add_mod_left] at h1
        have heq_mod : (1 + k) % n = (1 + j) % n := h1
        have hkj : k = j := by
          have hsub_n : ∀ a : Nat, a < n → ((1 + a) + (n - 1)) % n = a := fun a ha => by
            have hs : (1 + a) + (n - 1) = a + n := by
              rw [Nat.add_comm 1 a, Nat.add_assoc, Nat.add_comm 1 (n - 1), Nat.sub_add_cancel hn_pos]
            rw [hs, Nat.add_mod_right, Nat.mod_eq_of_lt ha]
          have h3 : ((1 + k) + (n - 1)) % n = ((1 + j) + (n - 1)) % n := by
            rw [Nat.add_mod, heq_mod, ← Nat.add_mod]
          rw [hsub_n k hk, hsub_n j hj] at h3; exact h3
        exact hne hkj.symm
      rw [hmodA ((n + 1 - j) + k), hNAkN' r hr_lt hr_ne1, (iter_endo G hA i).map_zero,
          hU_endo.map_zero, hU_endo.map_zero]
  have hE_sum : ∀ x, sumFinG G (fun i => E i i x) n = x := fun x => by
    dsimp only [E]
    rw [← sumFinG_endo G hU_endo _ n]
    exact hUT x
  have hA_rec : ∀ x, A x = sumFinG G (fun j => E ((j + 1) % n) j x) n := fun x => by
    have hcongr : sumFinG G (fun j => E ((j + 1) % n) j x) n =
                  sumFinG G (fun j => A (E j j x)) n := by
      apply sumFinG_congr G n
      intro j _
      dsimp only [E]
      rw [← hmodA (j + 1)]
      change U (A (iter A j (N (iter A (n + 1 - j) x)))) = A (U (iter A j (N (iter A (n + 1 - j) x))))
      exact hUA _
    rw [hcongr, ← sumFinG_endo G hA _ n, hE_sum x]
  have hB_rec : ∀ x, B x = G.sub (T (E 0 1 x)) (A x) := fun x => by
    dsimp only [E]
    have hsub1 : n + 1 - 1 = n := Nat.add_sub_cancel n 1
    rw [hsub1, hAn x]
    change B x = G.sub (T (U (G.add (A x) (B x)))) (A x)
    rw [hTU, G.add_comm (A x) (B x), G.sub_eq, G.add_assoc, G.add_neg, G.add_zero]
  exact ⟨hT_endo, hTA, hTB, hE_endo, hE_T, hE_mul, hE_sum, hA_rec, hB_rec⟩

/-! ### 1.6.4 Unified Artin–Wedderburn Realization for EVERY `M_n(𝔽_q)` (`n ≥ 2`, `q = p^r`) -/

/-- Additive `AbGroup (Fin q)` underlying a finite field `F : FinField q`. -/
def FinField.toAbGroup {q : Nat} (F : FinField q) : AbGroup (Fin q) where
  zero := F.zero
  add := F.add
  neg := F.neg
  sub := F.sub
  add_assoc := F.add_assoc
  add_comm := F.add_comm
  add_zero := F.add_zero
  zero_add := F.zero_add
  add_neg := F.add_neg
  sub_eq _ _ := rfl

/-- Powers `θ^k` in `F : FinField q`. -/
def powF {q : Nat} (F : FinField q) (θ : Fin q) : Nat → Fin q
  | 0     => F.one
  | k + 1 => F.mul θ (powF F θ k)

private theorem iter_smul {q : Nat} {F : FinField q} {α : Type} {G : AbGroup α}
    {smul : Fin q → α → α} (V : FinVecSpace F G smul) (θ : Fin q) :
    ∀ (k : Nat) (x : α), iter (smul θ) k x = smul (powF F θ k) x
  | 0, x => (V.smul_one x).symm
  | k + 1, x => by
    change smul θ (iter (smul θ) k x) = smul (F.mul θ (powF F θ k)) x
    rw [iter_smul V θ k x, V.smul_mul]

private theorem nsmul_eq_smul {q : Nat} {F : FinField q} {α : Type} {G : AbGroup α}
    {smul : Fin q → α → α} (V : FinVecSpace F G smul) :
    ∀ (k : Nat) (x : α), nsmul G k x = smul (nsmul F.toAbGroup k F.one) x
  | 0, x => (V.smul_zero x).symm
  | k + 1, x => by
    change G.add x (nsmul G k x) = smul (F.add F.one (nsmul F.toAbGroup k F.one)) x
    rw [V.smul_add_scalar, V.smul_one, nsmul_eq_smul V k x]

private theorem zsmul_eq_smul {q : Nat} {F : FinField q} {α : Type} {G : AbGroup α}
    {smul : Fin q → α → α} (V : FinVecSpace F G smul) (k : Int) (x : α) :
    zsmul G k x = smul (zsmul F.toAbGroup k F.one) x := by
  cases k with
  | ofNat n => exact nsmul_eq_smul V n x
  | negSucc n =>
    change G.neg (nsmul G (n + 1) x) = smul (F.neg (nsmul F.toAbGroup (n + 1) F.one)) x
    rw [nsmul_eq_smul V (n + 1) x, V.smul_neg_scalar]

private theorem evalPoly_smul {q : Nat} {F : FinField q} {α : Type} {G : AbGroup α}
    {smul : Fin q → α → α} (V : FinVecSpace F G smul) (θ : Fin q) :
    ∀ (P : ZPoly) (x : α),
      evalPoly G (smul θ) P x = smul (evalPoly F.toAbGroup (F.mul θ) P F.one) x
  | [], x => (V.smul_zero x).symm
  | c :: cs, x => by
    change G.add (zsmul G c x) (evalPoly G (smul θ) cs (smul θ x)) =
           smul (F.add (zsmul F.toAbGroup c F.one) (evalPoly F.toAbGroup (F.mul θ) cs (F.mul θ F.one))) x
    rw [V.smul_add_scalar, zsmul_eq_smul V c x, evalPoly_smul V θ cs (smul θ x), ← V.smul_mul]
    have hmul_endo : IsAddEndo F.toAbGroup (F.mul θ) := fun a b => F.left_distrib θ a b
    have hcomm : evalPoly F.toAbGroup (F.mul θ) cs (F.mul θ F.one) =
                 F.mul (evalPoly F.toAbGroup (F.mul θ) cs F.one) θ := by
      rw [← evalPoly_comm_A F.toAbGroup hmul_endo cs F.one, F.mul_comm]
    rw [hcomm]

private theorem powVecSpace {q : Nat} (F : FinField q) (d : Nat) :
    ∀ k : Nat, FinVecSpace F (powAbFin (nat_pow_pos F.q_pos d) (vecAbGroup F d) k) (powSmul F d k)
  | 0 =>
    { smul_one := fun u => Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ u.2)).symm
      smul_zero := fun _ => rfl
      smul_add_scalar := fun _ _ _ => rfl
      smul_add_vec := fun _ _ _ => rfl
      smul_mul := fun _ _ _ => rfl }
  | k + 1 =>
    let hqd : 0 < q ^ d := nat_pow_pos F.q_pos d
    let ih := powVecSpace F d k
    let Vd := vecSpace_canonical F d
    { smul_one := fun u => by
        change pairEnc (powSmul F d k F.one (pairFst hqd u)) (vecSmul F d F.one (pairSnd hqd u)) = u
        rw [ih.smul_one, Vd.smul_one]
        exact pairEnc_fst_snd hqd u
      smul_zero := fun u => by
        change pairEnc (powSmul F d k F.zero (pairFst hqd u)) (vecSmul F d F.zero (pairSnd hqd u)) =
               pairEnc (powAbFin hqd (vecAbGroup F d) k).zero (vecAbGroup F d).zero
        rw [ih.smul_zero, Vd.smul_zero]
      smul_add_scalar := fun a b u => by
        change pairEnc (powSmul F d k (F.add a b) (pairFst hqd u)) (vecSmul F d (F.add a b) (pairSnd hqd u)) =
               pairEnc ((powAbFin hqd (vecAbGroup F d) k).add (pairFst hqd (pairEnc _ _)) (pairFst hqd (pairEnc _ _)))
                       ((vecAbGroup F d).add (pairSnd hqd (pairEnc _ _)) (pairSnd hqd (pairEnc _ _)))
        rw [pairFst_enc, pairFst_enc, pairSnd_enc, pairSnd_enc, ih.smul_add_scalar, Vd.smul_add_scalar]
      smul_add_vec := fun a u v => by
        change pairEnc (powSmul F d k a (pairFst hqd (pairEnc _ _))) (vecSmul F d a (pairSnd hqd (pairEnc _ _))) =
               pairEnc ((powAbFin hqd (vecAbGroup F d) k).add (pairFst hqd (pairEnc _ _)) (pairFst hqd (pairEnc _ _)))
                       ((vecAbGroup F d).add (pairSnd hqd (pairEnc _ _)) (pairSnd hqd (pairEnc _ _)))
        rw [pairFst_enc, pairSnd_enc, pairFst_enc, pairFst_enc, pairSnd_enc, pairSnd_enc,
            ih.smul_add_vec, Vd.smul_add_vec]
      smul_mul := fun a b u => by
        change pairEnc (powSmul F d k (F.mul a b) (pairFst hqd u)) (vecSmul F d (F.mul a b) (pairSnd hqd u)) =
               pairEnc (powSmul F d k a (pairFst hqd (pairEnc _ _))) (vecSmul F d a (pairSnd hqd (pairEnc _ _)))
        rw [pairFst_enc, pairSnd_enc, ih.smul_mul, Vd.smul_mul] }

private theorem powGet_smul {q : Nat} (F : FinField q) (d : Nat) (c : Fin q) :
    ∀ (k : Nat) (u : Fin ((q ^ d) ^ k)) (j : Nat),
      powGet (nat_pow_pos F.q_pos d) (vecAbGroup F d).zero k (powSmul F d k c u) j =
      vecSmul F d c (powGet (nat_pow_pos F.q_pos d) (vecAbGroup F d).zero k u j)
  | 0, _, _ => ((vecSpace_canonical F d).smul_zero_vec c).symm
  | k + 1, u, j => by
    let hqd : 0 < q ^ d := nat_pow_pos F.q_pos d
    rw [powGet_succ, powGet_succ]
    change (if (j == k) = true then pairSnd hqd (pairEnc _ _)
            else powGet hqd (vecAbGroup F d).zero k (pairFst hqd (pairEnc _ _)) j) = _
    rw [pairSnd_enc, pairFst_enc]
    cases (j == k) with
    | true => rw [ite_bool_true, ite_bool_true]
    | false => rw [ite_bool_false, ite_bool_false]; exact powGet_smul F d c k (pairFst hqd u) j

private theorem powSingle_smul {q : Nat} (F : FinField q) (d : Nat) (c : Fin q) :
    ∀ (k r : Nat) (v : Fin (q ^ d)),
      powSingle (nat_pow_pos F.q_pos d) (vecAbGroup F d).zero k r (vecSmul F d c v) =
      powSmul F d k c (powSingle (nat_pow_pos F.q_pos d) (vecAbGroup F d).zero k r v)
  | 0, _, _ => rfl
  | k + 1, r, v => by
    let hqd : 0 < q ^ d := nat_pow_pos F.q_pos d
    have hV0 := (powVecSpace F d k).smul_zero_vec c
    have hVd0 := (vecSpace_canonical F d).smul_zero_vec c
    unfold powSingle
    cases (r == k) with
    | true =>
      change pairEnc (powSingle hqd (vecAbGroup F d).zero k (k + 1) (vecAbGroup F d).zero) (vecSmul F d c v) =
             pairEnc (powSmul F d k c (pairFst hqd (pairEnc _ _))) (vecSmul F d c (pairSnd hqd (pairEnc _ _)))
      rw [pairFst_enc, pairSnd_enc, powSingle_out_zero hqd (vecAbGroup F d) k (k + 1) (Nat.le_succ k), hV0]
    | false =>
      change pairEnc (powSingle hqd (vecAbGroup F d).zero k r (vecSmul F d c v)) (vecAbGroup F d).zero =
             pairEnc (powSmul F d k c (pairFst hqd (pairEnc _ _))) (vecSmul F d c (pairSnd hqd (pairEnc _ _)))
      rw [pairFst_enc, pairSnd_enc, hVd0, powSingle_smul F d c k r v]

private theorem powMatUnit_smul {q : Nat} (F : FinField q) (d n i j : Nat) (c : Fin q)
    (u : Fin ((q ^ d) ^ n)) :
    powMatUnit (nat_pow_pos F.q_pos d) (vecAbGroup F d).zero n i j (powSmul F d n c u) =
    powSmul F d n c (powMatUnit (nat_pow_pos F.q_pos d) (vecAbGroup F d).zero n i j u) := by
  unfold powMatUnit
  rw [powGet_smul, powSingle_smul]

/-- A finite field `F : FinField q` presented by a generator `θ ∈ F×` (`θ^{q-1} = 1`) and
    defining integer-polynomial relations `scalarRels : List ZPoly` such that ANY Abelian group `G`
    with an endomorphism `T` satisfying `scalarRels` inherits a canonical `F`-vector-space structure
    with `smul θ = T` commuting with all endomorphisms that commute with `T`! -/
structure GeneratedFinField {q : Nat} (F : FinField q) where
  θ : Fin q
  hθ_ne : θ ≠ F.zero
  hθ_pow : powF F θ (q - 1) = F.one
  scalarRels : List ZPoly
  hF_sat : ∀ P ∈ scalarRels, evalPoly F.toAbGroup (F.mul θ) P F.one = F.zero
  mkVecSpace : ∀ {α : Type} (G : AbGroup α) (T : α → α),
    IsAddEndo G T →
    (∀ P ∈ scalarRels, ∀ x : α, evalPoly G T P x = G.zero) →
    Σ' (smul : Fin q → α → α),
      FinVecSpace F G smul ∧
      (∀ x : α, smul θ x = T x) ∧
      (∀ f : α → α, IsAddEndo G f → (∀ x, f (T x) = T (f x)) → ∀ c x, f (smul c x) = smul c (f x))

/-- Canonical operator `A` for `M_n(𝔽_q)` on `((𝔽_q)^d)^n`. -/
def canonMnThetaA {q : Nat} (F : FinField q) (d n : Nat) (u : Fin ((q ^ d) ^ n)) : Fin ((q ^ d) ^ n) :=
  let hqd : 0 < q ^ d := nat_pow_pos F.q_pos d
  let GV := vecAbGroup F d
  let G := powAbFin hqd GV n
  if n == 2 then
    powMatUnit hqd GV.zero n 1 0 u
  else
    sumFinG G (fun i => powMatUnit hqd GV.zero n ((i + 1) % n) i u) n

/-- Canonical operator `B` for `M_n(𝔽_q)` with central unit `θ`:
    `B = θ E_{0,1} - E_{1,0}` for `n = 2`, `B = θ E_{0,1} - P` for `n ≥ 3`. -/
def canonMnThetaB {q : Nat} (F : FinField q) (θ : Fin q) (d n : Nat) (u : Fin ((q ^ d) ^ n)) : Fin ((q ^ d) ^ n) :=
  let hqd : 0 < q ^ d := nat_pow_pos F.q_pos d
  let GV := vecAbGroup F d
  let G := powAbFin hqd GV n
  G.sub (powSmul F d n θ (powMatUnit hqd GV.zero n 0 1 u)) (canonMnThetaA F d n u)

/-- Canonical `M_n(𝔽_q)` magma operation `a * b = A a + B b` on `Fin ((q ^ d) ^ n)`. -/
def canonMnThetaStar {q : Nat} (F : FinField q) (θ : Fin q) (d n : Nat)
    (a b : Fin ((q ^ d) ^ n)) : Fin ((q ^ d) ^ n) :=
  (powAbFin (nat_pow_pos F.q_pos d) (vecAbGroup F d) n).add
    (canonMnThetaA F d n a) (canonMnThetaB F θ d n b)

/-- **THE UNIFIED ARTIN–WEDDERBURN SINGLE PURE-MAGMA IDENTITY FOR EVERY `M_n(𝔽_q)` (`n ≥ 2`, `q = p^r`):**
    Uses `M2UnitSingleAxiom (q - 1)` for `n = 2` and `MnUnitSingleAxiom n (t^{q-2})` for `n ≥ 3`. -/
def AllMnFqSingleAxiom (n : Nat) {q : Nat} (F : FinField q) (gen : GeneratedFinField F)
    {α : Type} (star : α → α → α) : Prop :=
  if n == 2 then
    M2UnitSingleAxiom (q - 1) (gen.scalarRels.map (ncPolyOfZPoly polyM2T)) star
  else
    MnUnitSingleAxiom n (zpolyMonomial (q - 2)) gen.scalarRels star

/-- Canonical `M_n(𝔽_q)` models satisfy `AllMnFqSingleAxiom n F gen` for EVERY `n ≥ 2`,
    EVERY finite field `F : FinField q`, EVERY `gen : GeneratedFinField F`, and EVERY `d : Nat`! -/
theorem canonMnTheta_satisfies_AllMnFq {q : Nat} (F : FinField q) (gen : GeneratedFinField F)
    {n : Nat} (hn : 2 ≤ n) (d : Nat) :
    AllMnFqSingleAxiom n F gen (canonMnThetaStar F gen.θ d n) := by
  let hqd : 0 < q ^ d := nat_pow_pos F.q_pos d
  let GV := vecAbGroup F d
  let G := powAbFin hqd GV n
  let V := powVecSpace F d n
  let E : Nat → Nat → Fin ((q ^ d) ^ n) → Fin ((q ^ d) ^ n) := powMatUnit hqd GV.zero n
  have hE_endo : ∀ i j, IsAddEndo G (E i j) := fun i j => powMatUnit_endo hqd GV n i j
  have hE_smul : ∀ i j c u, E i j (powSmul F d n c u) = powSmul F d n c (E i j u) :=
    fun i j c u => powMatUnit_smul F d n i j c u
  have hSmul_endo : ∀ c, IsAddEndo G (powSmul F d n c) := fun c u v => V.smul_add_vec c u v
  have hT_pow : ∀ u, iter (powSmul F d n gen.θ) (q - 1) u = u := fun u => by
    rw [iter_smul V gen.θ (q - 1) u, gen.hθ_pow, V.smul_one]
  have hT_scalars : ∀ P ∈ gen.scalarRels, ∀ u, evalPoly G (powSmul F d n gen.θ) P u = G.zero := fun P hP u => by
    rw [evalPoly_smul V gen.θ P u, gen.hF_sat P hP, V.smul_zero]
  cases Nat.eq_or_lt_of_le hn with
  | inl hn2 =>
    subst hn2
    unfold AllMnFqSingleAxiom
    rw [nat_beq_refl 2, ite_bool_true]
    have hq1 : 1 ≤ q - 1 := by
      have h2q : 2 ≤ q := F.hq
      have h1 : (q - 1) + 1 = q := Nat.sub_add_cancel (Nat.le_trans (by decide : 1 ≤ 2) h2q)
      have h2 : 1 + 1 ≤ (q - 1) + 1 := by rw [h1]; exact h2q
      exact Nat.le_of_succ_le_succ h2
    have hA_eq : ∀ u, canonMnThetaA F d 2 u = E 1 0 u := fun _ => rfl
    have hB_eq : ∀ u, canonMnThetaB F gen.θ d 2 u = G.sub (powSmul F d 2 gen.θ (E 0 1 u)) (E 1 0 u) := fun _ => rfl
    have hA_endo : IsAddEndo G (canonMnThetaA F d 2) := hE_endo 1 0
    have hB_endo : IsAddEndo G (canonMnThetaB F gen.θ d 2) := fun u v => by
      simp only [hB_eq]
      rw [hE_endo 0 1, hSmul_endo gen.θ, hE_endo 1 0]
      rw [G.sub_eq, G.sub_eq, G.sub_eq, G.neg_add_distrib,
          G.add_assoc (powSmul F d 2 gen.θ (E 0 1 u)), ← G.add_assoc (powSmul F d 2 gen.θ (E 0 1 v)) (G.neg (E 1 0 u)),
          G.add_comm (powSmul F d 2 gen.θ (E 0 1 v)) (G.neg (E 1 0 u)), G.add_assoc (G.neg (E 1 0 u)),
          ← G.add_assoc (powSmul F d 2 gen.θ (E 0 1 u))]
    have hsum2 : ∀ u, G.add (E 0 0 u) (E 1 1 u) = u := fun u => by
      have hs := powMatUnit_sum hqd GV 2 u
      change G.add (G.add G.zero (E 0 0 u)) (E 1 1 u) = u at hs
      rw [G.zero_add] at hs; exact hs
    have hT_eq : ∀ u, G.add (canonMnThetaA F d 2 (canonMnThetaB F gen.θ d 2 u))
                            (canonMnThetaB F gen.θ d 2 (canonMnThetaA F d 2 u)) =
                      powSmul F d 2 gen.θ u := fun u => by
      simp only [hA_eq, hB_eq]
      rw [(hE_endo 1 0).map_sub, hE_smul 1 0]
      dsimp only [E]
      rw [powMatUnit_mul hqd GV 2 1 0 0 1 (by decide) u,
          powMatUnit_mul hqd GV 2 1 0 1 0 (by decide) u,
          powMatUnit_mul hqd GV 2 0 1 1 0 (by decide) u,
          ite_pos rfl, ite_neg (by decide), ite_pos rfl,
          G.sub_zero, G.sub_zero, G.add_comm, ← V.smul_add_vec, hsum2 u]
    apply (m2Unit_universal_realization G.zero hq1 _ (canonMnThetaStar F gen.θ d 2)).mpr
    refine ⟨G, canonMnThetaA F d 2, canonMnThetaB F gen.θ d 2, hA_endo, hB_endo, fun _ _ => rfl, ?_, ?_, ?_, ?_⟩
    · intro x
      simp only [hA_eq]; dsimp only [E]
      rw [powMatUnit_mul hqd GV 2 1 0 1 0 (by decide) x, ite_neg (by decide)]
    · intro x
      rw [hT_eq x]
      simp only [hB_eq]
      rw [(hE_endo 0 1).map_sub, (hSmul_endo gen.θ).map_sub, (hE_endo 1 0).map_sub,
          hE_smul 0 1, hE_smul 1 0]
      dsimp only [E]
      rw [powMatUnit_mul hqd GV 2 0 1 0 1 (by decide) x,
          powMatUnit_mul hqd GV 2 0 1 1 0 (by decide) x,
          powMatUnit_mul hqd GV 2 1 0 0 1 (by decide) x,
          powMatUnit_mul hqd GV 2 1 0 1 0 (by decide) x,
          ite_neg (by decide), ite_pos rfl, ite_pos rfl, ite_neg (by decide),
          V.smul_zero_vec, V.smul_zero_vec, G.zero_sub, G.sub_zero,
          G.sub_eq, ← G.neg_add_distrib, ← V.smul_add_vec, hsum2 x]
    · intro x
      have hiter_eq : ∀ k y,
          iter (fun u => G.add (canonMnThetaA F d 2 (canonMnThetaB F gen.θ d 2 u))
                               (canonMnThetaB F gen.θ d 2 (canonMnThetaA F d 2 u))) k y =
          iter (powSmul F d 2 gen.θ) k y := fun k => by
        induction k with
        | zero => intro _; rfl
        | succ k ih => intro y; change _ = powSmul F d 2 gen.θ (iter _ k y); rw [← ih y]; exact hT_eq _
      rw [hiter_eq, hT_pow x]
    · intro p hp x
      obtain ⟨P, hP, rfl⟩ := lmem_of_mem_map _ hp
      rw [evalNCPoly_ofZPoly G hA_endo hB_endo]
      have hpoly_eq : ∀ Q' y,
          evalPoly G (evalNCPoly G (canonMnThetaA F d 2) (canonMnThetaB F gen.θ d 2) polyM2T) Q' y =
          evalPoly G (powSmul F d 2 gen.θ) Q' y := fun Q' => by
        induction Q' with
        | nil => intro _; rfl
        | cons c' cs' ih =>
          intro y
          change G.add (zsmul G c' y) (evalPoly G _ cs' (evalNCPoly G _ _ polyM2T y)) =
                 G.add (zsmul G c' y) (evalPoly G _ cs' (powSmul F d 2 gen.θ y))
          rw [evalNCPoly_M2T, hT_eq y, ih]
      rw [hpoly_eq P x]
      exact hT_scalars P hP x
  | inr hgt2 =>
    have hn3 : 3 ≤ n := hgt2
    have hpos : 0 < n := Nat.lt_of_lt_of_le (by decide : 0 < 3) hn3
    have hne2 : (n == 2) = false := by
      cases h : (n == 2) with
      | false => rfl
      | true => rw [nat_beq_eq_true h] at hn3; exact False.elim ((by decide : ¬ (3 ≤ 2)) hn3)
    unfold AllMnFqSingleAxiom; rw [hne2, ite_bool_false]
    let A := canonMnThetaA F d n
    let B := canonMnThetaB F gen.θ d n
    have hA_def : ∀ u, A u = sumFinG G (fun i => E ((i + 1) % n) i u) n := fun u => by
      dsimp only [A, canonMnThetaA]; rw [hne2, ite_bool_false]
    have hA_endo : IsAddEndo G A := fun u v => by
      rw [hA_def, hA_def, hA_def, ← sumFinG_add]
      exact sumFinG_congr G n (fun i _ => hE_endo ((i + 1) % n) i u v)
    have hB_endo : IsAddEndo G B := fun u v => by
      change G.sub (powSmul F d n gen.θ (E 0 1 (G.add u v))) (A (G.add u v)) =
             G.add (G.sub (powSmul F d n gen.θ (E 0 1 u)) (A u))
                   (G.sub (powSmul F d n gen.θ (E 0 1 v)) (A v))
      rw [hE_endo 0 1, hSmul_endo gen.θ, hA_endo, G.sub_eq, G.sub_eq, G.sub_eq, G.neg_add_distrib,
          G.add_assoc (powSmul F d n gen.θ (E 0 1 u)), ← G.add_assoc (powSmul F d n gen.θ (E 0 1 v)) (G.neg (A u)),
          G.add_comm (powSmul F d n gen.θ (E 0 1 v)) (G.neg (A u)), G.add_assoc (G.neg (A u)),
          ← G.add_assoc (powSmul F d n gen.θ (E 0 1 u))]
    have hN_eq : ∀ u, G.add (A u) (B u) = powSmul F d n gen.θ (E 0 1 u) := fun u => by
      change G.add (A u) (G.sub (powSmul F d n gen.θ (E 0 1 u)) (A u)) = powSmul F d n gen.θ (E 0 1 u)
      rw [G.add_comm, G.sub_add_cancel]
    have hA_smul : ∀ c u, A (powSmul F d n c u) = powSmul F d n c (A u) := fun c u => by
      rw [hA_def, hA_def, sumFinG_endo G (hSmul_endo c) _ n]
      exact sumFinG_congr G n (fun i _ => hE_smul ((i + 1) % n) i c u)
    have hIterA_smul : ∀ k c u, iter A k (powSmul F d n c u) = powSmul F d n c (iter A k u) := fun k c => by
      induction k with
      | zero => intro _; rfl
      | succ k ih => intro u; change A (iter A k (powSmul F d n c u)) = powSmul F d n c (A (iter A k u)); rw [ih, hA_smul]
    -- Coordinate formula for `A`: `powGet (A u) j = powGet u ((j + (n - 1)) % n)`!
    have hA_get : ∀ (u : Fin ((q ^ d) ^ n)) (j : Nat), j < n →
        powGet hqd GV.zero n (A u) j = powGet hqd GV.zero n u ((j + (n - 1)) % n) := fun u j hj => by
      rw [hA_def]
      let target := (j + (n - 1)) % n
      have htarget_lt : target < n := Nat.mod_lt _ hpos
      have htarget_succ : (target + 1) % n = j := by
        change ((j + (n - 1)) % n + 1) % n = j
        rw [Nat.mod_add_mod, Nat.add_assoc, Nat.sub_add_cancel hpos, Nat.add_mod_right, Nat.mod_eq_of_lt hj]
      have huniq : ∀ i : Nat, i < n → ((i + 1) % n = j ↔ i = target) := fun i hi => by
        constructor
        · intro heq
          have hs : i + n = (i + 1) + (n - 1) := by
            calc i + n = i + ((n - 1) + 1) := by rw [Nat.sub_add_cancel hpos]
              _ = i + (1 + (n - 1)) := by rw [Nat.add_comm (n - 1) 1]
              _ = (i + 1) + (n - 1) := (Nat.add_assoc i 1 (n - 1)).symm
          have h1 : (i + n) % n = (j + (n - 1)) % n := by
            calc (i + n) % n = ((i + 1) + (n - 1)) % n := by rw [hs]
              _ = ((i + 1) % n + (n - 1) % n) % n := Nat.add_mod _ _ _
              _ = (j + (n - 1) % n) % n := by rw [heq]
              _ = (j + (n - 1)) % n := by rw [Nat.add_mod_mod]
          rw [Nat.add_mod_right, Nat.mod_eq_of_lt hi] at h1; exact h1
        · intro heq; rw [heq]; exact htarget_succ
      have hsum_get : ∀ (k : Nat), k ≤ n →
          powGet hqd GV.zero n (sumFinG G (fun i => E ((i + 1) % n) i u) k) j =
          if target < k then powGet hqd GV.zero n u target else GV.zero := by
        intro k hk
        induction k with
        | zero =>
          change powGet hqd GV.zero n (powAbFin hqd GV n).zero j = _
          rw [powGet_zero, ite_neg (Nat.not_lt_zero _)]
        | succ k ih =>
          have hk_lt : k < n := Nat.lt_of_succ_le hk
          change powGet hqd GV.zero n (G.add (sumFinG G _ k) (E ((k + 1) % n) k u)) j = _
          rw [powGet_add, ih (Nat.le_of_lt hk_lt)]
          dsimp only [E, powMatUnit]
          rw [powGet_single hqd GV n ((k + 1) % n) j _ (Nat.mod_lt _ hpos)]
          cases Nat.lt_or_ge target k with
          | inl hlt =>
            have hlt2 : target < k + 1 := Nat.lt_trans hlt (Nat.lt_succ_self k)
            rw [ite_pos hlt, ite_neg (fun heq => Nat.ne_of_lt hlt ((huniq k hk_lt).mp heq.symm).symm),
                ite_pos hlt2, GV.add_zero]
          | inr hge =>
            cases Nat.eq_or_lt_of_le hge with
            | inl heq =>
              rw [ite_neg (Nat.not_lt.mpr hge), ite_pos ((huniq k hk_lt).mpr heq).symm,
                  ite_pos (by rw [← heq]; exact Nat.lt_succ_self k), heq, GV.zero_add]
            | inr hgt =>
              rw [ite_neg (Nat.not_lt.mpr hge),
                  ite_neg (fun heq => Nat.ne_of_gt hgt ((huniq k hk_lt).mp heq.symm).symm),
                  ite_neg (Nat.not_lt.mpr hgt), GV.add_zero]
      rw [hsum_get n (Nat.le_refl n), ite_pos htarget_lt]
    have hIterA_get : ∀ (k : Nat) (u : Fin ((q ^ d) ^ n)) (j : Nat), j < n →
        powGet hqd GV.zero n (iter A k u) j = powGet hqd GV.zero n u ((j + k * (n - 1)) % n) := fun k => by
      induction k with
      | zero => intro u j hj; rw [Nat.zero_mul, Nat.add_zero, Nat.mod_eq_of_lt hj]; rfl
      | succ k ih =>
        intro u j hj
        change powGet hqd GV.zero n (A (iter A k u)) j = _
        rw [hA_get _ j hj, ih u _ (Nat.mod_lt _ hpos)]
        have hidx : ((j + (n - 1)) % n + k * (n - 1)) % n = (j + (k + 1) * (n - 1)) % n := by
          rw [Nat.mod_add_mod, Nat.succ_mul, Nat.add_comm (k * (n - 1)) (n - 1), Nat.add_assoc]
        rw [hidx]
    have hAn : ∀ u, iter A n u = u := fun u => by
      apply pow_ext hqd GV n; intro j hj
      rw [hIterA_get n u j hj, Nat.add_comm j (n * (n - 1)), Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
    have hIterA_single : ∀ (k r : Nat) (v : Fin (q ^ d)), r < n →
        iter A k (powSingle hqd GV.zero n r v) = powSingle hqd GV.zero n ((r + k) % n) v := by
      intro k r v hr
      apply pow_ext hqd GV n; intro j hj
      rw [hIterA_get k _ j hj, powGet_single hqd GV n r _ v hr,
          powGet_single hqd GV n ((r + k) % n) j v (Nat.mod_lt _ hpos)]
      have hsn : (n - 1).succ = n := Nat.sub_add_cancel hpos
      have hiff : (j + k * (n - 1)) % n = r ↔ j = (r + k) % n := by
        constructor
        · intro h
          have h1 : (j + k * n) % n = (r + k) % n := by
            have hs : j + k * n = (j + k * (n - 1)) + k := by
              rw [Nat.add_assoc, ← Nat.mul_succ, hsn]
            rw [hs, Nat.add_mod, h, Nat.add_mod_mod]
          rw [Nat.add_comm j (k * n), Nat.mul_comm k n, Nat.mul_add_mod, Nat.mod_eq_of_lt hj] at h1
          exact h1
        · intro h
          have h1 : (r + k * n) % n = (j + k * (n - 1)) % n := by
            have hs : r + k * n = (r + k) + k * (n - 1) := by
              rw [Nat.add_assoc, Nat.add_comm k (k * (n - 1)), ← Nat.mul_succ, hsn]
            rw [hs, Nat.add_mod, ← h, Nat.add_mod_mod]
          rw [Nat.add_comm r (k * n), Nat.mul_comm k n, Nat.mul_add_mod, Nat.mod_eq_of_lt hr] at h1
          exact h1.symm
      cases Nat.decEq ((j + k * (n - 1)) % n) r with
      | isTrue ht => rw [ite_pos ht, ite_pos (hiff.mp ht)]
      | isFalse hf => rw [ite_neg hf, ite_neg (fun ht => hf (hiff.mpr ht))]
    have hNAkN : ∀ k, k < n → k ≠ 1 → ∀ u,
        G.add (A (iter A k (G.add (A u) (B u)))) (B (iter A k (G.add (A u) (B u)))) = G.zero := fun k hk hne u => by
      rw [hN_eq, hN_eq, hIterA_smul, hE_smul 0 1]
      dsimp only [E, powMatUnit]
      rw [hIterA_single k 0 _ hpos, Nat.zero_add, Nat.mod_eq_of_lt hk,
          powGet_single hqd GV n k 1 _ hk, ite_neg (fun h => hne h.symm),
          powSingle_zero hqd GV n 0, V.smul_zero_vec, V.smul_zero_vec]
    have hT_eq : ∀ u,
        sumFinG G (fun i => iter A i (G.add (A (iter A (n + 1 - i) u)) (B (iter A (n + 1 - i) u)))) n =
        powSmul F d n gen.θ u := fun u => by
      have hsn : (n - 1).succ = n := Nat.sub_add_cancel hpos
      have hcongr :
          sumFinG G (fun i => iter A i (G.add (A (iter A (n + 1 - i) u)) (B (iter A (n + 1 - i) u)))) n =
          sumFinG G (fun i => powSmul F d n gen.θ (E i i u)) n := by
        apply sumFinG_congr G n
        intro i hi
        rw [hN_eq, hIterA_smul]
        congr 1
        dsimp only [E, powMatUnit]
        rw [hIterA_single i 0 _ hpos, Nat.zero_add, Nat.mod_eq_of_lt hi,
            hIterA_get (n + 1 - i) u 1 (Nat.lt_of_lt_of_le (by decide : 1 < 3) hn3)]
        have hidx : (1 + (n + 1 - i) * (n - 1)) % n = i := by
          have hle_i : i ≤ n + 1 := Nat.le_of_lt (Nat.lt_trans hi (Nat.lt_succ_self n))
          have h1 : (n + 1 - i) * (n - 1) + (n + 1 - i) = (n + 1 - i) * n := by
            rw [← Nat.mul_succ, hsn]
          have h2 : (1 + (n + 1 - i) * (n - 1)) + (n + 1 - i) = 1 + (n + 1 - i) * n := by
            rw [Nat.add_assoc, h1]
          have h3 : ((1 + (n + 1 - i) * (n - 1)) + (n + 1 - i) + i) % n = ((1 + (n + 1 - i) * n) + i) % n := by
            rw [h2]
          have hlhs : (1 + (n + 1 - i) * (n - 1)) + (n + 1 - i) + i =
                      (1 + (n + 1 - i) * (n - 1)) + (n + 1) := by
            rw [Nat.add_assoc, Nat.sub_add_cancel hle_i]
          have hrhs : (1 + (n + 1 - i) * n) + i = (i + 1) + n * (n + 1 - i) := by
            rw [Nat.mul_comm (n + 1 - i) n, Nat.add_right_comm, Nat.add_comm 1 i]
          rw [hlhs, hrhs, Nat.add_comm (i + 1) (n * (n + 1 - i)), Nat.mul_add_mod] at h3
          have hx1 : ((1 + (n + 1 - i) * (n - 1)) + 1) % n = (i + 1) % n := by
            have hadd_n : (1 + (n + 1 - i) * (n - 1)) + (n + 1) = ((1 + (n + 1 - i) * (n - 1)) + 1) + n := by
              calc (1 + (n + 1 - i) * (n - 1)) + (n + 1)
                  = (1 + (n + 1 - i) * (n - 1)) + (1 + n) := by rw [Nat.add_comm n 1]
                _ = ((1 + (n + 1 - i) * (n - 1)) + 1) + n := (Nat.add_assoc _ 1 n).symm
            rw [hadd_n, Nat.add_mod_right] at h3; exact h3
          have hcancel : ∀ a b : Nat, (a + 1) % n = (b + 1) % n → a % n = b % n := fun a b hab => by
            have h4 : ((a + 1) + (n - 1)) % n = ((b + 1) + (n - 1)) % n := by
              rw [Nat.add_mod, hab, ← Nat.add_mod]
            have hsa : (a + 1) + (n - 1) = a + n := by rw [Nat.add_assoc, Nat.add_comm 1 (n - 1), Nat.sub_add_cancel hpos]
            have hsb : (b + 1) + (n - 1) = b + n := by rw [Nat.add_assoc, Nat.add_comm 1 (n - 1), Nat.sub_add_cancel hpos]
            rw [hsa, hsb, Nat.add_mod_right, Nat.add_mod_right] at h4; exact h4
          rw [hcancel _ i hx1, Nat.mod_eq_of_lt hi]
        rw [hidx]
      rw [hcongr, ← sumFinG_endo G (hSmul_endo gen.θ) _ n, powMatUnit_sum hqd GV n u]
    have hPolyT_eq : ∀ (P : ZPoly) (u : Fin ((q ^ d) ^ n)),
        evalPoly G (fun x => sumFinG G (fun i => iter A i (G.add (A (iter A (n + 1 - i) x))
                                                                 (B (iter A (n + 1 - i) x)))) n) P u =
        evalPoly G (powSmul F d n gen.θ) P u := fun P => by
      induction P with
      | nil => intro _; rfl
      | cons c' cs' ih =>
        intro u
        change G.add (zsmul G c' u) (evalPoly G _ cs' _) =
               G.add (zsmul G c' u) (evalPoly G (powSmul F d n gen.θ) cs' (powSmul F d n gen.θ u))
        dsimp only
        rw [hT_eq u, ih]
    apply (mnUnit_universal_realization G.zero hn3 (zpolyMonomial (q - 2)) gen.scalarRels
            (canonMnThetaStar F gen.θ d n)).mpr
    refine ⟨G, A, B, hA_endo, hB_endo, fun _ _ => rfl, ⟨hAn, hNAkN, ?_⟩, ?_⟩
    · intro x
      dsimp only
      rw [hPolyT_eq, hT_eq x, evalPoly_monomial, ← iter_succ_right]
      have hq21 : (q - 2) + 1 = q - 1 := by
        have h1 : (q - 2) + 2 = q := Nat.sub_add_cancel F.hq
        have h2 : ((q - 2) + 1) + 1 = (q - 1) + 1 := by
          rw [Nat.add_assoc, h1, Nat.sub_add_cancel (Nat.le_trans (by decide : 1 ≤ 2) F.hq)]
        exact Nat.succ.inj h2
      rw [hq21, hT_pow x]
    · intro P hP x
      rw [hPolyT_eq]
      exact hT_scalars P hP x

/-- **THEOREM 1.15 (Artin–Wedderburn Universal Single-Axiom Realization, Exact Finite Spectrum,
    and Unconditional Finite Categoricity for EVERY `M_n(𝔽_q)`):**
    For EVERY `n ≥ 2`, EVERY finite field `F : FinField q` (`q = p^r`) equipped with a
    `GeneratedFinField F`, and EVERY `m ≥ 1`:
    1. **Exact Finite Spectrum:** `AllMnFqSingleAxiom n F gen` has a model on `Fin m`
       **if and only if** `∃ d : Nat, m = q ^ (n * d)`.
    2. **Unconditional Finite Categoricity:** ANY two models on `Fin m` are isomorphic as magmas! -/
theorem artin_wedderburn_exact_spectrum_and_categorical {q n m : Nat}
    (F : FinField q) (gen : GeneratedFinField F) (hn : 2 ≤ n) (hm : 1 ≤ m) :
    ((∃ star : Fin m → Fin m → Fin m, AllMnFqSingleAxiom n F gen star) ↔ ∃ d : Nat, m = q ^ (n * d)) ∧
    (∀ star₁ star₂ : Fin m → Fin m → Fin m,
      AllMnFqSingleAxiom n F gen star₁ → AllMnFqSingleAxiom n F gen star₂ → MagmaIso star₁ star₂) := by
  have hModelIso : ∀ (star : Fin m → Fin m → Fin m), AllMnFqSingleAxiom n F gen star →
      ∃ d : Nat, m = q ^ (n * d) ∧ MagmaIso (canonMnThetaStar F gen.θ d n) star := by
    intro star hAx
    cases Nat.eq_or_lt_of_le hn with
    | inl hn2 =>
      subst hn2
      unfold AllMnFqSingleAxiom at hAx
      rw [nat_beq_refl 2, ite_bool_true] at hAx
      have hq1 : 1 ≤ q - 1 := by
        have h1 : (q - 1).succ = q := Nat.sub_add_cancel (Nat.le_trans (by decide : 1 ≤ 2) F.hq)
        exact Nat.le_of_succ_le_succ (by rw [h1]; exact F.hq)
      obtain ⟨G, A, B, hA, hB, hStar, hA2, hB2, hTm, hExtras⟩ :=
        (m2Unit_universal_realization ⟨0, hm⟩ hq1 _ star).mp hAx
      obtain ⟨hT_endo, hTA, hTB, hE_endo, hE_T, hE_mul, hE_sum, hA_rec, hB_rec⟩ :=
        m2Unit_matrix_units_from_AB hq1 G hA hB hA2 hB2 hTm
      let T : Fin m → Fin m := fun u => G.add (A (B u)) (B (A u))
      have hT_sc : ∀ P ∈ gen.scalarRels, ∀ x, evalPoly G T P x = G.zero := fun P hP x => by
        have h := hExtras _ (lmem_map_of_mem _ hP) x
        rw [evalNCPoly_ofZPoly G hA hB] at h
        have heq_p : ∀ Q' y, evalPoly G (evalNCPoly G A B polyM2T) Q' y = evalPoly G T Q' y := fun Q' => by
          induction Q' with
          | nil => intro _; rfl
          | cons c' cs' ih =>
            intro y
            change G.add (zsmul G c' y) (evalPoly G _ cs' (evalNCPoly G A B polyM2T y)) =
                   G.add (zsmul G c' y) (evalPoly G T cs' (T y))
            rw [evalNCPoly_M2T, ih]
        rw [heq_p P x] at h; exact h
      obtain ⟨smul, V, hsmul_θ, hsmul_comm⟩ := gen.mkVecSpace G T hT_endo hT_sc
      have hE_smul : ∀ i j, i < 2 → j < 2 → ∀ c x, _ := fun i j hi hj c x =>
        hsmul_comm _ (hE_endo i j hi hj) (hE_T i j hi hj) c x
      obtain ⟨d, lift, unlift, hm_eq, hunlift_lift, hlift_unlift, hlift_add, hlift_smul, hlift_E⟩ :=
        morita_Mn_FinField_iso_and_card (by decide : 2 ≤ 2) F G V _ hE_endo hE_smul hE_mul hE_sum
      refine ⟨d, hm_eq, lift, unlift, hunlift_lift, hlift_unlift, fun x y => ?_⟩
      have hlift_neg : ∀ u, lift ((powAbFin (nat_pow_pos F.q_pos d) (vecAbGroup F d) 2).neg u) = G.neg (lift u) := by
        intro u
        let Gc := powAbFin (nat_pow_pos F.q_pos d) (vecAbGroup F d) 2
        have hz : lift Gc.zero = G.zero := by
          have h := hlift_add Gc.zero Gc.zero
          rw [Gc.add_zero] at h
          have h2 : G.add (lift Gc.zero) G.zero = G.add (lift Gc.zero) (lift Gc.zero) := by rw [G.add_zero]; exact h
          exact (G.add_left_cancel h2).symm
        have h : G.add (lift u) (lift (Gc.neg u)) = G.zero := by rw [← hlift_add, Gc.add_neg, hz]
        have h2 := congrArg (fun t => G.add (G.neg (lift u)) t) h
        rw [← G.add_assoc, G.neg_add, G.zero_add, G.add_zero] at h2; exact h2
      have hlift_sub' : ∀ u v, lift ((powAbFin (nat_pow_pos F.q_pos d) (vecAbGroup F d) 2).sub u v) =
                               G.sub (lift u) (lift v) := fun u v => by
        rw [(powAbFin (nat_pow_pos F.q_pos d) (vecAbGroup F d) 2).sub_eq, hlift_add, hlift_neg, ← G.sub_eq]
      have hlift_A : ∀ u, lift (canonMnThetaA F d 2 u) = A (lift u) := fun u => by
        change lift (powMatUnit (nat_pow_pos F.q_pos d) (vecAbGroup F d).zero 2 1 0 u) = A (lift u)
        rw [hlift_E 1 0 (by decide) (by decide) u]; rfl
      have hlift_B : ∀ u, lift (canonMnThetaB F gen.θ d 2 u) = B (lift u) := fun u => by
        change lift ((powAbFin (nat_pow_pos F.q_pos d) (vecAbGroup F d) 2).sub
                      (powSmul F d 2 gen.θ (powMatUnit (nat_pow_pos F.q_pos d) (vecAbGroup F d).zero 2 0 1 u))
                      (canonMnThetaA F d 2 u)) = B (lift u)
        rw [hlift_sub', hlift_smul, hsmul_θ, hlift_E 0 1 (by decide) (by decide) u, hlift_A u]
        exact (hB_rec (lift u)).symm
      change lift ((powAbFin (nat_pow_pos F.q_pos d) (vecAbGroup F d) 2).add
                    (canonMnThetaA F d 2 x) (canonMnThetaB F gen.θ d 2 y)) = star (lift x) (lift y)
      rw [hlift_add, hlift_A, hlift_B, hStar]
    | inr hgt2 =>
      have hn3 : 3 ≤ n := hgt2
      have hne2 : (n == 2) = false := by
        cases h : (n == 2) with
        | false => rfl
        | true => rw [nat_beq_eq_true h] at hn3; exact False.elim ((by decide : ¬ (3 ≤ 2)) hn3)
      unfold AllMnFqSingleAxiom at hAx
      rw [hne2, ite_bool_false] at hAx
      obtain ⟨G, A, B, hA, hB, hStar, hOps, hScalars⟩ :=
        (mnUnit_universal_realization ⟨0, hm⟩ hn3 (zpolyMonomial (q - 2)) gen.scalarRels star).mp hAx
      obtain ⟨hT_endo, hTA, hTB, hE_endo, hE_T, hE_mul, hE_sum, hA_rec, hB_rec⟩ :=
        mnUnit_matrix_units_from_AB hn3 (zpolyMonomial (q - 2)) G hA hB hOps
      let T : Fin m → Fin m := fun u => sumFinG G (fun i => iter A i (G.add (A (iter A (n + 1 - i) u))
                                                                            (B (iter A (n + 1 - i) u)))) n
      obtain ⟨smul, V, hsmul_θ, hsmul_comm⟩ := gen.mkVecSpace G T hT_endo hScalars
      have hE_smul : ∀ i j, i < n → j < n → ∀ c x, _ := fun i j hi hj c x =>
        hsmul_comm _ (hE_endo i j hi hj) (hE_T i j hi hj) c x
      obtain ⟨d, lift, unlift, hm_eq, hunlift_lift, hlift_unlift, hlift_add, hlift_smul, hlift_E⟩ :=
        morita_Mn_FinField_iso_and_card hn F G V _ hE_endo hE_smul hE_mul hE_sum
      let hqd : 0 < q ^ d := nat_pow_pos F.q_pos d
      let Gc := powAbFin hqd (vecAbGroup F d) n
      have hlift_zero : lift Gc.zero = G.zero := by
        have h := hlift_add Gc.zero Gc.zero
        rw [Gc.add_zero] at h
        have h2 : G.add (lift Gc.zero) G.zero = G.add (lift Gc.zero) (lift Gc.zero) := by rw [G.add_zero]; exact h
        exact (G.add_left_cancel h2).symm
      have hlift_neg : ∀ u, lift (Gc.neg u) = G.neg (lift u) := fun u => by
        have h : G.add (lift u) (lift (Gc.neg u)) = G.zero := by rw [← hlift_add, Gc.add_neg, hlift_zero]
        have h2 := congrArg (fun t => G.add (G.neg (lift u)) t) h
        rw [← G.add_assoc, G.neg_add, G.zero_add, G.add_zero] at h2; exact h2
      have hlift_sub : ∀ u v, lift (Gc.sub u v) = G.sub (lift u) (lift v) := fun u v => by
        rw [Gc.sub_eq, hlift_add, hlift_neg, ← G.sub_eq]
      have hlift_sum : ∀ (φ : Nat → Fin ((q ^ d) ^ n)) (k : Nat),
          lift (sumFinG Gc φ k) = sumFinG G (fun i => lift (φ i)) k := fun φ k => by
        induction k with
        | zero => exact hlift_zero
        | succ k ih => change lift (Gc.add (sumFinG Gc φ k) (φ k)) = _; rw [hlift_add, ih]; rfl
      have hpos : 0 < n := Nat.lt_of_lt_of_le (by decide : 0 < 3) hn3
      have hlift_A : ∀ u, lift (canonMnThetaA F d n u) = A (lift u) := fun u => by
        have hA_def : canonMnThetaA F d n u = sumFinG Gc (fun i => powMatUnit hqd (vecAbGroup F d).zero n ((i + 1) % n) i u) n := by
          dsimp only [canonMnThetaA]; rw [hne2, ite_bool_false]
        rw [hA_def, hlift_sum, hA_rec (lift u)]
        exact sumFinG_congr G n (fun i hi => hlift_E ((i + 1) % n) i (Nat.mod_lt _ hpos) hi u)
      have hlift_B : ∀ u, lift (canonMnThetaB F gen.θ d n u) = B (lift u) := fun u => by
        change lift (Gc.sub (powSmul F d n gen.θ (powMatUnit hqd (vecAbGroup F d).zero n 0 1 u))
                            (canonMnThetaA F d n u)) = B (lift u)
        rw [hlift_sub, hlift_smul, hsmul_θ, hlift_E 0 1 hpos (Nat.lt_of_lt_of_le (by decide : 1 < 3) hn3) u,
            hlift_A u, ← hB_rec]
      refine ⟨d, hm_eq, lift, unlift, hunlift_lift, hlift_unlift, fun x y => ?_⟩
      change lift (Gc.add (canonMnThetaA F d n x) (canonMnThetaB F gen.θ d n y)) = star (lift x) (lift y)
      rw [hlift_add, hlift_A, hlift_B, hStar]
  -- Transport `AllMnFqSingleAxiom` across any magma isomorphism (`finCast`)!
  have hIsoTransport : ∀ {α β : Type} (wβ : β) (s₁ : α → α → α) (s₂ : β → β → β),
      MagmaIso s₁ s₂ → AllMnFqSingleAxiom n F gen s₁ → AllMnFqSingleAxiom n F gen s₂ := by
    intro α β wβ s₁ s₂ ⟨f, g, hgf, hfg, hhom⟩ hAx₁
    cases Nat.eq_or_lt_of_le hn with
    | inl hn2 =>
      subst hn2
      unfold AllMnFqSingleAxiom at hAx₁ ⊢
      rw [nat_beq_refl 2, ite_bool_true] at hAx₁ ⊢
      have hq1 : 1 ≤ q - 1 := by
        have h1 : (q - 1).succ = q := Nat.sub_add_cancel (Nat.le_trans (by decide : 1 ≤ 2) F.hq)
        exact Nat.le_of_succ_le_succ (by rw [h1]; exact F.hq)
      obtain ⟨G, A, B, hA, hB, hStar, hA2, hB2, hTm, hExtras⟩ :=
        (m2Unit_universal_realization (g wβ) hq1 _ s₁).mp hAx₁
      let G' : AbGroup β :=
        { zero := f G.zero
          add x y := f (G.add (g x) (g y))
          neg x := f (G.neg (g x))
          sub x y := f (G.sub (g x) (g y))
          add_assoc x y z := by change f (G.add (g (f (G.add (g x) (g y)))) (g z)) = f (G.add (g x) (g (f (G.add (g y) (g z))))); rw [hgf, hgf, G.add_assoc]
          add_comm x y := by change f (G.add (g x) (g y)) = f (G.add (g y) (g x)); rw [G.add_comm]
          add_zero x := by change f (G.add (g x) (g (f G.zero))) = x; rw [hgf, G.add_zero, hfg]
          zero_add x := by change f (G.add (g (f G.zero)) (g x)) = x; rw [hgf, G.zero_add, hfg]
          add_neg x := by change f (G.add (g x) (g (f (G.neg (g x))))) = f G.zero; rw [hgf, G.add_neg]
          sub_eq x y := by change f (G.sub (g x) (g y)) = f (G.add (g x) (g (f (G.neg (g y))))); rw [hgf, G.sub_eq] }
      let A' : β → β := fun x => f (A (g x))
      let B' : β → β := fun x => f (B (g x))
      have hT'_eq : ∀ x, G'.add (A' (B' x)) (B' (A' x)) = f (G.add (A (B (g x))) (B (A (g x)))) := fun x => by
        change f (G.add (g (f (A (g (f (B (g x))))))) (g (f (B (g (f (A (g x)))))))) = _
        simp only [hgf]
      have hiterT' : ∀ k x, iter (fun u => G'.add (A' (B' u)) (B' (A' u))) k x =
                            f (iter (fun u => G.add (A (B u)) (B (A u))) k (g x)) := fun k => by
        induction k with
        | zero => intro x; exact (hfg x).symm
        | succ k ih =>
          intro x
          change G'.add (A' (B' (iter _ k x))) (B' (A' (iter _ k x))) = _
          rw [ih, hT'_eq, hgf]; rfl
      have hWord' : ∀ w x, evalNCWord A' B' w x = f (evalNCWord A B w (g x)) := fun w => by
        induction w with
        | nil => intro x; exact (hfg x).symm
        | cons c ws ih =>
          intro x
          cases c with
          | false => change f (A (g (evalNCWord A' B' ws x))) = _; rw [ih, hgf]; rfl
          | true  => change f (B (g (evalNCWord A' B' ws x))) = _; rw [ih, hgf]; rfl
      have hzsmul' : ∀ (c : Int) (x : β), zsmul G' c x = f (zsmul G c (g x)) := by
        have hns' : ∀ (k : Nat) (x : β), nsmul G' k x = f (nsmul G k (g x)) := fun k => by
          induction k with
          | zero => intro _; rfl
          | succ k ih => intro x; change f (G.add (g x) (g (nsmul G' k x))) = _; rw [ih, hgf]; rfl
        intro c x
        cases c with
        | ofNat n => exact hns' n x
        | negSucc n => change f (G.neg (g (nsmul G' (n + 1) x))) = _; rw [hns', hgf]; rfl
      have hPoly' : ∀ p x, evalNCPoly G' A' B' p x = f (evalNCPoly G A B p (g x)) := fun p => by
        induction p with
        | nil => intro _; rfl
        | cons cw ps ih =>
          intro x
          change f (G.add (g (zsmul G' cw.1 (evalNCWord A' B' cw.2 x))) (g (evalNCPoly G' A' B' ps x))) = _
          rw [hWord', hzsmul', ih, hgf, hgf, hgf]; rfl
      apply (m2Unit_universal_realization wβ hq1 _ s₂).mpr
      refine ⟨G', A', B',
        fun x y => by change f (A (g (f (G.add (g x) (g y))))) = f (G.add (g (f (A (g x)))) (g (f (A (g y))))); rw [hgf, hgf, hgf, hA],
        fun x y => by change f (B (g (f (G.add (g x) (g y))))) = f (G.add (g (f (B (g x)))) (g (f (B (g y))))); rw [hgf, hgf, hgf, hB],
        fun x y => by
          have h1 := hhom (g x) (g y); rw [hfg x, hfg y, hStar] at h1
          change s₂ x y = f (G.add (g (f (A (g x)))) (g (f (B (g y))))); simp only [hgf]; exact h1.symm,
        fun x => by change f (A (g (f (A (g x))))) = f G.zero; rw [hgf, hA2],
        fun x => by
          rw [hT'_eq]
          change f (B (g (f (B (g x))))) = f (G.neg (g (f (G.add (A (B (g x))) (B (A (g x)))))))
          rw [hgf, hgf, hB2],
        fun x => by rw [hiterT', hTm, hfg],
        fun p hp x => by rw [hPoly', hExtras p hp (g x)]⟩
    | inr hgt2 =>
      have hn3 : 3 ≤ n := hgt2
      have hne2 : (n == 2) = false := by
        cases h : (n == 2) with
        | false => rfl
        | true => rw [nat_beq_eq_true h] at hn3; exact False.elim ((by decide : ¬ (3 ≤ 2)) hn3)
      unfold AllMnFqSingleAxiom at hAx₁ ⊢
      rw [hne2, ite_bool_false] at hAx₁ ⊢
      obtain ⟨G, A, B, hA, hB, hStar, ⟨hAn, hNAkN, hQT⟩, hScalars⟩ :=
        (mnUnit_universal_realization (g wβ) hn3 (zpolyMonomial (q - 2)) gen.scalarRels s₁).mp hAx₁
      let G' : AbGroup β :=
        { zero := f G.zero
          add x y := f (G.add (g x) (g y))
          neg x := f (G.neg (g x))
          sub x y := f (G.sub (g x) (g y))
          add_assoc x y z := by change f (G.add (g (f (G.add (g x) (g y)))) (g z)) = f (G.add (g x) (g (f (G.add (g y) (g z))))); rw [hgf, hgf, G.add_assoc]
          add_comm x y := by change f (G.add (g x) (g y)) = f (G.add (g y) (g x)); rw [G.add_comm]
          add_zero x := by change f (G.add (g x) (g (f G.zero))) = x; rw [hgf, G.add_zero, hfg]
          zero_add x := by change f (G.add (g (f G.zero)) (g x)) = x; rw [hgf, G.zero_add, hfg]
          add_neg x := by change f (G.add (g x) (g (f (G.neg (g x))))) = f G.zero; rw [hgf, G.add_neg]
          sub_eq x y := by change f (G.sub (g x) (g y)) = f (G.add (g x) (g (f (G.neg (g y))))); rw [hgf, G.sub_eq] }
      let A' : β → β := fun x => f (A (g x))
      let B' : β → β := fun x => f (B (g x))
      have hiterA' : ∀ k x, iter A' k x = f (iter A k (g x)) := fun k => by
        induction k with
        | zero => intro x; exact (hfg x).symm
        | succ k ih => intro x; change f (A (g (iter A' k x))) = _; rw [ih, hgf]; rfl
      have hN' : ∀ x, G'.add (A' x) (B' x) = f (G.add (A (g x)) (B (g x))) := fun x => by
        change f (G.add (g (f (A (g x)))) (g (f (B (g x))))) = _; rw [hgf, hgf]
      have hsum' : ∀ (φ : Nat → α) (k : Nat), sumFinG G' (fun i => f (φ i)) k = f (sumFinG G φ k) := fun φ k => by
        induction k with
        | zero => rfl
        | succ k ih => change f (G.add (g (sumFinG G' _ k)) (g (f (φ k)))) = _; rw [ih, hgf, hgf]; rfl
      let T : α → α := fun u => sumFinG G (fun i => iter A i (G.add (A (iter A (n + 1 - i) u)) (B (iter A (n + 1 - i) u)))) n
      let T' : β → β := fun u => sumFinG G' (fun i => iter A' i (G'.add (A' (iter A' (n + 1 - i) u)) (B' (iter A' (n + 1 - i) u)))) n
      have hT' : ∀ x, T' x = f (T (g x)) := fun x => by
        dsimp only [T', T]
        rw [sumFinG_congr G' n (fun i _ => by rw [hN', hiterA', hiterA', hgf, hgf]), hsum']
      have hzsmul' : ∀ (c : Int) (x : β), zsmul G' c x = f (zsmul G c (g x)) := by
        have hns' : ∀ (k : Nat) (x : β), nsmul G' k x = f (nsmul G k (g x)) := fun k => by
          induction k with
          | zero => intro _; rfl
          | succ k ih => intro x; change f (G.add (g x) (g (nsmul G' k x))) = _; rw [ih, hgf]; rfl
        intro c x
        cases c with
        | ofNat k => exact hns' k x
        | negSucc k => change f (G.neg (g (nsmul G' (k + 1) x))) = _; rw [hns', hgf]; rfl
      have hEvalP' : ∀ P x, evalPoly G' T' P x = f (evalPoly G T P (g x)) := fun P => by
        induction P with
        | nil => intro _; rfl
        | cons c' cs' ih =>
          intro x
          change f (G.add (g (zsmul G' c' x)) (g (evalPoly G' T' cs' (T' x)))) = _
          rw [hzsmul', hT', ih, hgf, hgf, hgf]; rfl
      apply (mnUnit_universal_realization wβ hn3 (zpolyMonomial (q - 2)) gen.scalarRels s₂).mpr
      refine ⟨G', A', B',
        fun x y => by change f (A (g (f (G.add (g x) (g y))))) = f (G.add (g (f (A (g x)))) (g (f (A (g y))))); rw [hgf, hgf, hgf, hA],
        fun x y => by change f (B (g (f (G.add (g x) (g y))))) = f (G.add (g (f (B (g x)))) (g (f (B (g y))))); rw [hgf, hgf, hgf, hB],
        fun x y => by
          have h1 := hhom (g x) (g y); rw [hfg x, hfg y, hStar] at h1
          change s₂ x y = f (G.add (g (f (A (g x)))) (g (f (B (g y))))); simp only [hgf]; exact h1.symm,
        ⟨fun x => by rw [hiterA', hAn, hfg],
         fun k hk hne x => by dsimp only; rw [hN', hN', hiterA', hgf, hgf]; exact congrArg f (hNAkN k hk hne (g x)),
         fun x => by
           change evalPoly G' T' (zpolyMonomial (q - 2)) (T' x) = x
           rw [hT', hEvalP', hgf, hQT, hfg]⟩,
        fun P hP x => by
          change evalPoly G' T' P x = f G.zero
          rw [hEvalP', hScalars P hP (g x)]⟩
  constructor
  · constructor
    · rintro ⟨star, hAx⟩
      obtain ⟨d, hmeq, _⟩ := hModelIso star hAx
      exact ⟨d, hmeq⟩
    · rintro ⟨d, hmeq⟩
      have hdim : (q ^ d) ^ n = m := by rw [← Nat.pow_mul, Nat.mul_comm d n, ← hmeq]
      let starM : Fin m → Fin m → Fin m := fun u v =>
        finCast hdim (canonMnThetaStar F gen.θ d n (finCast hdim.symm u) (finCast hdim.symm v))
      have hiso : MagmaIso (canonMnThetaStar F gen.θ d n) starM :=
        ⟨finCast hdim, finCast hdim.symm, fun x => Fin.ext rfl, fun y => Fin.ext rfl,
         fun x y => by dsimp only [starM]; rfl⟩
      exact ⟨starM, hIsoTransport ⟨0, hm⟩ _ starM hiso (canonMnTheta_satisfies_AllMnFq F gen hn d)⟩
  · intro star₁ star₂ hAx₁ hAx₂
    obtain ⟨d₁, hm₁, hiso₁⟩ := hModelIso star₁ hAx₁
    obtain ⟨d₂, hm₂, hiso₂⟩ := hModelIso star₂ hAx₂
    have heq_nd : n * d₁ = n * d₂ := nat_pow_inj_exp F.hq (hm₁.symm.trans hm₂)
    have hd_eq : d₁ = d₂ := Nat.eq_of_mul_eq_mul_left (Nat.lt_of_lt_of_le (by decide : 0 < 2) hn) heq_nd
    subst hd_eq
    exact magmaIso_trans (magmaIso_symm hiso₁) hiso₂

/-! ### 1.6.5 Constructive Prime & Quadratic Finite-Field Builders + Concrete Flagship Instances -/

private theorem powF_one {q : Nat} (F : FinField q) : ∀ k : Nat, powF F F.one k = F.one
  | 0     => rfl
  | k + 1 => by change F.mul F.one (powF F F.one k) = F.one; rw [powF_one F k, F.mul_one]

/-- Every prime field `𝔽_p` is constructively a `GeneratedFinField` with `θ = 1` and
    `scalarRels = [p, t - 1]`. -/
def mkGeneratedFinFieldPrime (p : Nat) (hp : IsPrime p) : GeneratedFinField (finFieldPrime p hp) :=
  let F := finFieldPrime p hp
  have hp_pos : 0 < p := F.q_pos
  { θ := F.one
    hθ_ne := fun h => F.zero_ne_one h.symm
    hθ_pow := powF_one F (p - 1)
    scalarRels := [zpolyCharP p, [-1, 1]]
    hF_sat := fun P hP => by
      cases hP with
      | head =>
        change F.add (nsmul F.toAbGroup p F.one) F.zero = F.zero
        rw [F.add_zero]
        have hmul : ∀ k : Nat, (nsmul F.toAbGroup k F.one).1 = k % p := fun k => by
          induction k with
          | zero => change 0 = 0 % p; rw [Nat.zero_mod]
          | succ k ih =>
            change (1 + (nsmul F.toAbGroup k F.one).1) % p = (k + 1) % p
            rw [ih, Nat.add_mod_mod, Nat.add_comm]
        exact Fin.ext (by rw [hmul, Nat.mod_self]; rfl)
      | tail _ hP2 =>
        cases hP2 with
        | head =>
          change F.add (F.neg (F.add F.one F.zero)) (F.add (F.add (F.mul F.one F.one) F.zero) F.zero) = F.zero
          rw [F.add_zero, F.add_zero, F.add_zero, F.mul_one, F.neg_add]
        | tail _ h => cases h
    mkVecSpace := fun G T _ hRels =>
      have hExp : ∀ x, nsmul G p x = G.zero := fun x => by
        have h := hRels (zpolyCharP p) (.head _) x
        change G.add (nsmul G p x) G.zero = G.zero at h
        rw [G.add_zero] at h; exact h
      have hTid : ∀ x, T x = x := fun x => by
        have h := hRels [-1, 1] (.tail _ (.head _)) x
        change G.add (zsmul G (-1) x) (G.add (zsmul G 1 (T x)) G.zero) = G.zero at h
        rw [zsmul_neg_one_eq, zsmul_one_eq, G.add_zero] at h
        have h2 := congrArg (fun t => G.add x t) h
        rw [← G.add_assoc, G.add_neg, G.zero_add, G.add_zero] at h2; exact h2
      ⟨fun c x => nsmul G c.1 x,
       finVecSpace_of_prime_exp hp G hExp,
       fun x => by
         change nsmul G 1 x = T x
         rw [hTid x]; change G.add x G.zero = x; exact G.add_zero x,
       fun f hf _ c x => hf.map_nsmul c.1 x⟩ }

/-- Constructive quadratic finite field `𝔽_{p²} = 𝔽_p[θ]/(θ² - s θ - u)` on `Fin (p * p)`
    for EVERY prime `p` and EVERY irreducible quadratic `θ² = s θ + u` over `𝔽_p`!
    Element `pairEnc a b` encodes `a · θ + b` (`a, b ∈ Fin p`). -/
def mkQuadFinField (p : Nat) (hp : IsPrime p) (s u : Fin p)
    (hNorm : ∀ a b : Fin p,
      let Fp := finFieldPrime p hp
      (a ≠ Fp.zero ∨ b ≠ Fp.zero) →
      Fp.sub (Fp.add (Fp.mul b b) (Fp.mul s (Fp.mul a b))) (Fp.mul u (Fp.mul a a)) ≠ Fp.zero) :
    FinField (p * p) :=
  let Fp := finFieldPrime p hp
  have hp_pos : 0 < p := Fp.q_pos
  let Gp := Fp.toAbGroup
  let Gq := prodAbFin hp_pos Gp Gp
  let mulQ : Fin (p * p) → Fin (p * p) → Fin (p * p) := fun x y =>
    let a₁ := pairFst hp_pos x; let b₁ := pairSnd hp_pos x
    let a₂ := pairFst hp_pos y; let b₂ := pairSnd hp_pos y
    pairEnc (Fp.add (Fp.mul (Fp.mul a₁ a₂) s) (Fp.add (Fp.mul a₁ b₂) (Fp.mul b₁ a₂)))
            (Fp.add (Fp.mul (Fp.mul a₁ a₂) u) (Fp.mul b₁ b₂))
  let normQ : Fin (p * p) → Fin p := fun x =>
    let a := pairFst hp_pos x; let b := pairSnd hp_pos x
    Fp.sub (Fp.add (Fp.mul b b) (Fp.mul s (Fp.mul a b))) (Fp.mul u (Fp.mul a a))
  let invQ : Fin (p * p) → Fin (p * p) := fun x =>
    let a := pairFst hp_pos x; let b := pairSnd hp_pos x
    let n := normQ x
    if n.1 == Fp.zero.1 then Gq.zero
    else
      let ni := Fp.inv n
      pairEnc (Fp.mul ni (Fp.neg a)) (Fp.mul ni (Fp.add b (Fp.mul s a)))
  have hq_ge2 : 2 ≤ p * p := by
    calc 2 = 2 * 1 := (Nat.mul_one 2).symm
      _ ≤ p * p := Nat.mul_le_mul hp.1 (Nat.le_trans (by decide : 1 ≤ 2) hp.1)
  { hq := hq_ge2
    zero := Gq.zero
    one  := pairEnc Fp.zero Fp.one
    add  := Gq.add
    neg  := Gq.neg
    mul  := mulQ
    inv  := invQ
    zero_ne_one := fun h => by
      have h2 := congrArg (pairSnd hp_pos) h
      change pairSnd hp_pos (pairEnc Fp.zero Fp.zero) = pairSnd hp_pos (pairEnc Fp.zero Fp.one) at h2
      rw [pairSnd_enc, pairSnd_enc] at h2
      exact Fp.zero_ne_one h2
    add_assoc := Gq.add_assoc
    add_comm  := Gq.add_comm
    add_zero  := Gq.add_zero
    add_neg   := Gq.add_neg
    mul_assoc := fun x y z => by
      dsimp only [mulQ]
      rw [pairFst_enc, pairSnd_enc, pairFst_enc, pairSnd_enc]
      let a₁ := pairFst hp_pos x; let b₁ := pairSnd hp_pos x
      let a₂ := pairFst hp_pos y; let b₂ := pairSnd hp_pos y
      let a₃ := pairFst hp_pos z; let b₃ := pairSnd hp_pos z
      have hswap : ∀ p₁ p₂ q₁ q₂ : Fin p,
          Fp.add (Fp.add p₁ p₂) (Fp.add q₁ q₂) = Fp.add (Fp.add p₁ q₁) (Fp.add p₂ q₂) := fun p₁ p₂ q₁ q₂ => by
        rw [Fp.add_assoc p₁ p₂, ← Fp.add_assoc p₂ q₁ q₂, Fp.add_comm p₂ q₁, Fp.add_assoc q₁ p₂ q₂, ← Fp.add_assoc p₁ q₁]
      have hmul_rc : ∀ c d e : Fin p, Fp.mul (Fp.mul c d) e = Fp.mul (Fp.mul c e) d := fun c d e => by
        rw [Fp.mul_assoc, Fp.mul_comm d e, ← Fp.mul_assoc]
      congr 1
      · -- `θ`-coordinate
        simp only [Fp.right_distrib, Fp.left_distrib]
        -- Normalize every product to canonical left-associated order matching RHS!
        have t1 : Fp.mul (Fp.mul (Fp.mul (Fp.mul a₁ a₂) s) a₃) s = Fp.mul (Fp.mul a₁ (Fp.mul (Fp.mul a₂ a₃) s)) s := by
          rw [hmul_rc (Fp.mul a₁ a₂) s a₃, Fp.mul_assoc a₁ a₂ a₃, Fp.mul_assoc a₁ (Fp.mul a₂ a₃) s]
        have t2 : Fp.mul (Fp.mul (Fp.mul a₁ b₂) a₃) s = Fp.mul (Fp.mul a₁ (Fp.mul b₂ a₃)) s := by
          rw [Fp.mul_assoc a₁ b₂ a₃]
        have t3 : Fp.mul (Fp.mul (Fp.mul b₁ a₂) a₃) s = Fp.mul b₁ (Fp.mul (Fp.mul a₂ a₃) s) := by
          rw [Fp.mul_assoc b₁ a₂ a₃, Fp.mul_assoc b₁ (Fp.mul a₂ a₃) s]
        have t4 : Fp.mul (Fp.mul (Fp.mul a₁ a₂) s) b₃ = Fp.mul (Fp.mul a₁ (Fp.mul a₂ b₃)) s := by
          rw [hmul_rc (Fp.mul a₁ a₂) s b₃, Fp.mul_assoc a₁ a₂ b₃]
        have t5 : Fp.mul (Fp.mul a₁ b₂) b₃ = Fp.mul a₁ (Fp.mul b₂ b₃) := Fp.mul_assoc a₁ b₂ b₃
        have t6 : Fp.mul (Fp.mul b₁ a₂) b₃ = Fp.mul b₁ (Fp.mul a₂ b₃) := Fp.mul_assoc b₁ a₂ b₃
        have t7 : Fp.mul (Fp.mul (Fp.mul a₁ a₂) u) a₃ = Fp.mul a₁ (Fp.mul (Fp.mul a₂ a₃) u) := by
          rw [hmul_rc (Fp.mul a₁ a₂) u a₃, Fp.mul_assoc a₁ a₂ a₃, Fp.mul_assoc a₁ (Fp.mul a₂ a₃) u]
        have t8 : Fp.mul (Fp.mul b₁ b₂) a₃ = Fp.mul b₁ (Fp.mul b₂ a₃) := Fp.mul_assoc b₁ b₂ a₃
        rw [t1, t2, t3, t4, t5, t6, t7, t8]
        let x1 := Fp.mul (Fp.mul a₁ (Fp.mul (Fp.mul a₂ a₃) s)) s
        let x2 := Fp.mul (Fp.mul a₁ (Fp.mul b₂ a₃)) s
        let x3 := Fp.mul b₁ (Fp.mul (Fp.mul a₂ a₃) s)
        let x4 := Fp.mul (Fp.mul a₁ (Fp.mul a₂ b₃)) s
        let x5 := Fp.mul a₁ (Fp.mul b₂ b₃)
        let x6 := Fp.mul b₁ (Fp.mul a₂ b₃)
        let x7 := Fp.mul a₁ (Fp.mul (Fp.mul a₂ a₃) u)
        let x8 := Fp.mul b₁ (Fp.mul b₂ a₃)
        change Fp.add (Fp.add x1 (Fp.add x2 x3)) (Fp.add (Fp.add x4 (Fp.add x5 x6)) (Fp.add x7 x8)) =
               Fp.add (Fp.add x1 (Fp.add x4 x2)) (Fp.add (Fp.add x7 x5) (Fp.add x3 (Fp.add x6 x8)))
        rw [hswap x1 (Fp.add x2 x3) (Fp.add x4 (Fp.add x5 x6)) (Fp.add x7 x8),
            ← Fp.add_assoc x1 x4 (Fp.add x5 x6),
            hswap (Fp.add x1 x4) (Fp.add x5 x6) (Fp.add x2 x3) (Fp.add x7 x8),
            ← Fp.add_assoc (Fp.add x1 x4) x2 x3,
            Fp.add_assoc (Fp.add (Fp.add x1 x4) x2) x3,
            Fp.add_assoc x1 x4 x2,
            Fp.add_comm x5 x6, hswap x6 x5 x7 x8,
            Fp.add_comm x6 x7, hswap x7 x6 x5 x8,
            Fp.add_comm x3 (Fp.add (Fp.add x7 x5) (Fp.add x6 x8)),
            Fp.add_assoc (Fp.add x7 x5) (Fp.add x6 x8) x3,
            Fp.add_comm (Fp.add x6 x8) x3]
      · -- `1`-coordinate
        simp only [Fp.right_distrib, Fp.left_distrib]
        have t1 : Fp.mul (Fp.mul (Fp.mul (Fp.mul a₁ a₂) s) a₃) u = Fp.mul (Fp.mul a₁ (Fp.mul (Fp.mul a₂ a₃) s)) u := by
          rw [hmul_rc (Fp.mul a₁ a₂) s a₃, Fp.mul_assoc a₁ a₂ a₃, Fp.mul_assoc a₁ (Fp.mul a₂ a₃) s]
        have t2 : Fp.mul (Fp.mul (Fp.mul a₁ b₂) a₃) u = Fp.mul (Fp.mul a₁ (Fp.mul b₂ a₃)) u := by
          rw [Fp.mul_assoc a₁ b₂ a₃]
        have t3 : Fp.mul (Fp.mul (Fp.mul b₁ a₂) a₃) u = Fp.mul b₁ (Fp.mul (Fp.mul a₂ a₃) u) := by
          rw [Fp.mul_assoc b₁ a₂ a₃, Fp.mul_assoc b₁ (Fp.mul a₂ a₃) u]
        have t4 : Fp.mul (Fp.mul (Fp.mul a₁ a₂) u) b₃ = Fp.mul (Fp.mul a₁ (Fp.mul a₂ b₃)) u := by
          rw [hmul_rc (Fp.mul a₁ a₂) u b₃, Fp.mul_assoc a₁ a₂ b₃]
        have t5 : Fp.mul (Fp.mul b₁ b₂) b₃ = Fp.mul b₁ (Fp.mul b₂ b₃) := Fp.mul_assoc b₁ b₂ b₃
        rw [t1, t2, t3, t4, t5]
        let y1 := Fp.mul (Fp.mul a₁ (Fp.mul (Fp.mul a₂ a₃) s)) u
        let y2 := Fp.mul (Fp.mul a₁ (Fp.mul b₂ a₃)) u
        let y3 := Fp.mul b₁ (Fp.mul (Fp.mul a₂ a₃) u)
        let y4 := Fp.mul (Fp.mul a₁ (Fp.mul a₂ b₃)) u
        let y5 := Fp.mul b₁ (Fp.mul b₂ b₃)
        change Fp.add (Fp.add y1 (Fp.add y2 y3)) (Fp.add y4 y5) =
               Fp.add (Fp.add y1 (Fp.add y4 y2)) (Fp.add y3 y5)
        rw [← Fp.add_assoc y1 y2 y3, hswap (Fp.add y1 y2) y3 y4 y5,
            Fp.add_assoc y1 y2 y4, Fp.add_comm y2 y4]
    mul_comm := fun x y => by
      dsimp only [mulQ]
      congr 1
      · rw [Fp.mul_comm (pairFst hp_pos x) (pairFst hp_pos y),
            Fp.mul_comm (pairFst hp_pos x) (pairSnd hp_pos y),
            Fp.mul_comm (pairSnd hp_pos x) (pairFst hp_pos y),
            Fp.add_comm (Fp.mul (pairSnd hp_pos y) (pairFst hp_pos x))]
      · rw [Fp.mul_comm (pairFst hp_pos x) (pairFst hp_pos y),
            Fp.mul_comm (pairSnd hp_pos x) (pairSnd hp_pos y)]
    mul_one := fun x => by
      dsimp only [mulQ]
      rw [pairFst_enc, pairSnd_enc, Fp.mul_zero, Fp.zero_mul, Fp.mul_one, Fp.mul_zero,
          Fp.add_zero, Fp.zero_add, Fp.zero_mul, Fp.mul_one, Fp.zero_add, pairEnc_fst_snd]
    mul_zero := fun x => by
      dsimp only [mulQ, Gq, Gp, prodAbFin, FinField.toAbGroup]
      change pairEnc _ _ = pairEnc Fp.zero Fp.zero
      simp only [pairFst_enc, pairSnd_enc, Fp.mul_zero, Fp.zero_mul, Fp.add_zero]
    left_distrib := fun x y z => by
      dsimp only [mulQ, Gq, Gp, prodAbFin, FinField.toAbGroup]
      change pairEnc _ _ = pairEnc (Fp.add (pairFst hp_pos (pairEnc _ _)) (pairFst hp_pos (pairEnc _ _)))
                                   (Fp.add (pairSnd hp_pos (pairEnc _ _)) (pairSnd hp_pos (pairEnc _ _)))
      rw [pairFst_enc, pairSnd_enc, pairFst_enc, pairFst_enc, pairSnd_enc, pairSnd_enc]
      have hswap : ∀ p₁ p₂ q₁ q₂ : Fin p,
          Fp.add (Fp.add p₁ p₂) (Fp.add q₁ q₂) = Fp.add (Fp.add p₁ q₁) (Fp.add p₂ q₂) := fun p₁ p₂ q₁ q₂ => by
        rw [Fp.add_assoc p₁ p₂, ← Fp.add_assoc p₂ q₁ q₂, Fp.add_comm p₂ q₁, Fp.add_assoc q₁ p₂ q₂, ← Fp.add_assoc p₁ q₁]
      congr 1
      · simp only [Fp.left_distrib, Fp.right_distrib]
        rw [hswap (Fp.mul (pairFst hp_pos x) (pairSnd hp_pos y)), hswap]
      · simp only [Fp.left_distrib, Fp.right_distrib]
        rw [hswap]
    mul_inv := fun x hx => by
      dsimp only [mulQ, invQ, normQ]
      let a := pairFst hp_pos x; let b := pairSnd hp_pos x
      have hab_ne : a ≠ Fp.zero ∨ b ≠ Fp.zero := by
        cases Decidable.em (a = Fp.zero) with
        | inl ha0 =>
          cases Decidable.em (b = Fp.zero) with
          | inl hb0 =>
            have hx0 : x = Gq.zero := by
              rw [← pairEnc_fst_snd hp_pos x]
              change pairEnc a b = pairEnc Fp.zero Fp.zero
              rw [ha0, hb0]
            exact False.elim (hx hx0)
          | inr hbne => exact Or.inr hbne
        | inr hane => exact Or.inl hane
      let n := Fp.sub (Fp.add (Fp.mul b b) (Fp.mul s (Fp.mul a b))) (Fp.mul u (Fp.mul a a))
      have hn_ne : n ≠ Fp.zero := hNorm a b hab_ne
      have hbeq_f : (n.1 == Fp.zero.1) = false := by
        cases h : (n.1 == Fp.zero.1) with
        | false => rfl
        | true => exact False.elim (hn_ne (fin_beq_eq_true h))
      rw [hbeq_f, ite_bool_false, pairFst_enc, pairSnd_enc]
      let ni := Fp.inv n
      have hmul_neg : ∀ c d : Fin p, Fp.mul c (Fp.neg d) = Fp.neg (Fp.mul c d) := fun c d => by
        have h : Fp.add (Fp.mul c d) (Fp.mul c (Fp.neg d)) = Fp.zero := by
          rw [← Fp.left_distrib, Fp.add_neg, Fp.mul_zero]
        have h2 := congrArg (fun t => Fp.add (Fp.neg (Fp.mul c d)) t) h
        rw [← Fp.add_assoc, Fp.neg_add, Fp.zero_add, Fp.add_zero] at h2; exact h2
      have hneg_mul : ∀ c d : Fin p, Fp.mul (Fp.neg c) d = Fp.neg (Fp.mul c d) := fun c d => by
        rw [Fp.mul_comm, hmul_neg, Fp.mul_comm]
      congr 1
      · -- `θ`-coordinate = `0`
        have h1 : Fp.mul (Fp.mul a (Fp.mul ni (Fp.neg a))) s = Fp.mul ni (Fp.neg (Fp.mul a (Fp.mul s a))) := by
          rw [hmul_neg, hmul_neg, hneg_mul, Fp.mul_comm a (Fp.mul ni a), Fp.mul_assoc ni a a,
              Fp.mul_assoc ni (Fp.mul a a) s, ← hmul_neg, Fp.mul_assoc a a s, Fp.mul_comm a s]
        have h2 : Fp.mul a (Fp.mul ni (Fp.add b (Fp.mul s a))) = Fp.mul ni (Fp.add (Fp.mul a b) (Fp.mul a (Fp.mul s a))) := by
          rw [Fp.mul_comm a (Fp.mul ni _), Fp.mul_assoc ni _ a, Fp.mul_comm _ a, Fp.left_distrib]
        have h3 : Fp.mul b (Fp.mul ni (Fp.neg a)) = Fp.mul ni (Fp.neg (Fp.mul a b)) := by
          rw [hmul_neg, hmul_neg, Fp.mul_comm b (Fp.mul ni a), Fp.mul_assoc ni a b, ← hmul_neg]
        change Fp.add (Fp.mul (Fp.mul a (Fp.mul ni (Fp.neg a))) s)
                      (Fp.add (Fp.mul a (Fp.mul ni (Fp.add b (Fp.mul s a)))) (Fp.mul b (Fp.mul ni (Fp.neg a)))) = Fp.zero
        rw [h1, h2, h3, ← Fp.left_distrib, ← Fp.left_distrib,
            Fp.add_assoc (Fp.mul a b) (Fp.mul a (Fp.mul s a)) (Fp.neg (Fp.mul a b)),
            Fp.add_comm (Fp.mul a (Fp.mul s a)) (Fp.neg (Fp.mul a b)),
            ← Fp.add_assoc (Fp.mul a b) (Fp.neg (Fp.mul a b)), Fp.add_neg, Fp.zero_add,
            Fp.neg_add, Fp.mul_zero]
      · -- `1`-coordinate = `1`
        have h1 : Fp.mul (Fp.mul a (Fp.mul ni (Fp.neg a))) u = Fp.mul ni (Fp.neg (Fp.mul u (Fp.mul a a))) := by
          rw [hmul_neg, hmul_neg, hneg_mul, Fp.mul_comm a (Fp.mul ni a), Fp.mul_assoc ni a a,
              Fp.mul_assoc ni (Fp.mul a a) u, ← hmul_neg, Fp.mul_comm (Fp.mul a a) u]
        have h2 : Fp.mul b (Fp.mul ni (Fp.add b (Fp.mul s a))) = Fp.mul ni (Fp.add (Fp.mul b b) (Fp.mul s (Fp.mul a b))) := by
          rw [Fp.mul_comm b (Fp.mul ni _), Fp.mul_assoc ni _ b, Fp.mul_comm _ b, Fp.left_distrib,
              Fp.mul_comm b (Fp.mul s a), Fp.mul_assoc s a b]
        change Fp.add (Fp.mul (Fp.mul a (Fp.mul ni (Fp.neg a))) u)
                      (Fp.mul b (Fp.mul ni (Fp.add b (Fp.mul s a)))) = Fp.one
        rw [h1, h2, ← Fp.left_distrib, Fp.add_comm]
        change Fp.mul ni n = Fp.one
        rw [Fp.mul_comm]; exact Fp.mul_inv n hn_ne }

private theorem nsmul_add_nat {α : Type} (G : AbGroup α) :
    ∀ (a b : Nat) (x : α), nsmul G (a + b) x = G.add (nsmul G a x) (nsmul G b x)
  | 0, b, x => by rw [Nat.zero_add]; change nsmul G b x = G.add G.zero (nsmul G b x); rw [G.zero_add]
  | a + 1, b, x => by
    rw [Nat.succ_add]
    change G.add x (nsmul G (a + b) x) = G.add (G.add x (nsmul G a x)) (nsmul G b x)
    rw [nsmul_add_nat G a b x, G.add_assoc]

private theorem nsmul_mod_of_exp {α : Type} (G : AbGroup α) {p : Nat} (_hp : 0 < p)
    (hExp : ∀ x : α, nsmul G p x = G.zero) (k : Nat) (x : α) :
    nsmul G (k % p) x = nsmul G k x := by
  have hmul : ∀ q : Nat, nsmul G (p * q) x = G.zero := fun q => by
    induction q with
    | zero => rw [Nat.mul_zero]; rfl
    | succ q ih =>
      have hs : p * (q + 1) = p + p * q := by rw [Nat.mul_succ, Nat.add_comm]
      rw [hs, nsmul_add_nat, hExp x, ih, G.add_zero]
  have hdiv : p * (k / p) + k % p = k := Nat.div_add_mod k p
  have h1 : nsmul G k x = nsmul G (p * (k / p) + k % p) x := by rw [hdiv]
  rw [h1, nsmul_add_nat, hmul (k / p), G.zero_add]

private theorem nsmul_add_mod {α : Type} (G : AbGroup α) {p : Nat} (hp : 0 < p)
    (hExp : ∀ x : α, nsmul G p x = G.zero) (a b : Nat) (x : α) :
    nsmul G ((a + b) % p) x = G.add (nsmul G a x) (nsmul G b x) := by
  rw [nsmul_mod_of_exp G hp hExp (a + b) x, nsmul_add_nat]

private theorem nsmul_mul_mod {α : Type} (G : AbGroup α) {p : Nat} (hp : 0 < p)
    (hExp : ∀ x : α, nsmul G p x = G.zero) (a b : Nat) (x : α) :
    nsmul G ((a * b) % p) x = nsmul G a (nsmul G b x) := by
  have hnat : ∀ k : Nat, nsmul G (k * b) x = nsmul G k (nsmul G b x) := fun k => by
    induction k with
    | zero => rw [Nat.zero_mul]; rfl
    | succ k ih =>
      have hs : (k + 1) * b = b + k * b := by rw [Nat.succ_mul, Nat.add_comm]
      rw [hs, nsmul_add_nat, ih]; rfl
  rw [nsmul_mod_of_exp G hp hExp (a * b) x, hnat a]

/-- Constructive `GeneratedFinField` for EVERY irreducible quadratic extension
    `𝔽_{p²} = 𝔽_p[θ]/(θ² - s θ - u)`! -/
def mkGeneratedQuadFinField (p : Nat) (hp : IsPrime p) (s u : Fin p)
    (hNorm : ∀ a b : Fin p,
      let Fp := finFieldPrime p hp
      (a ≠ Fp.zero ∨ b ≠ Fp.zero) →
      Fp.sub (Fp.add (Fp.mul b b) (Fp.mul s (Fp.mul a b))) (Fp.mul u (Fp.mul a a)) ≠ Fp.zero)
    (hPow : powF (mkQuadFinField p hp s u hNorm) (pairEnc (finFieldPrime p hp).one (finFieldPrime p hp).zero) (p * p - 1) =
            (mkQuadFinField p hp s u hNorm).one) :
    GeneratedFinField (mkQuadFinField p hp s u hNorm) :=
  let Fp := finFieldPrime p hp
  let F := mkQuadFinField p hp s u hNorm
  have hp_pos : 0 < p := Fp.q_pos
  let θ : Fin (p * p) := pairEnc Fp.one Fp.zero
  let minP : ZPoly := [-(Int.ofNat u.1), -(Int.ofNat s.1), 1]
  have hθ_mul : ∀ x : Fin (p * p),
      F.mul θ x = pairEnc (Fp.add (Fp.mul (pairFst hp_pos x) s) (pairSnd hp_pos x))
                          (Fp.mul (pairFst hp_pos x) u) := fun x => by
    change pairEnc (Fp.add (Fp.mul (Fp.mul (pairFst hp_pos θ) (pairFst hp_pos x)) s)
                           (Fp.add (Fp.mul (pairFst hp_pos θ) (pairSnd hp_pos x))
                                   (Fp.mul (pairSnd hp_pos θ) (pairFst hp_pos x))))
                   (Fp.add (Fp.mul (Fp.mul (pairFst hp_pos θ) (pairFst hp_pos x)) u)
                           (Fp.mul (pairSnd hp_pos θ) (pairSnd hp_pos x))) = _
    dsimp only [θ]
    rw [pairFst_enc, pairSnd_enc, Fp.one_mul, Fp.one_mul, Fp.zero_mul, Fp.zero_mul, Fp.add_zero, Fp.add_zero]
  have hFp_nsmul : ∀ (k : Nat) (x : Fin p), (nsmul Fp.toAbGroup k x).1 = (k * x.1) % p := fun k x => by
    induction k with
    | zero => change 0 = (0 * x.1) % p; rw [Nat.zero_mul, Nat.zero_mod]
    | succ k ih =>
      change (x.1 + (nsmul Fp.toAbGroup k x).1) % p = ((k + 1) * x.1) % p
      rw [ih, Nat.add_mod_mod, Nat.succ_mul, Nat.add_comm]
  have hFp_p_zero : ∀ x : Fin p, nsmul Fp.toAbGroup p x = Fp.zero := fun x =>
    Fin.ext (by rw [hFp_nsmul, Nat.mul_mod_right]; rfl)
  { θ := θ
    hθ_ne := fun h => by
      have h1 := congrArg (pairFst hp_pos) h
      change pairFst hp_pos (pairEnc Fp.one Fp.zero) = pairFst hp_pos (pairEnc Fp.zero Fp.zero) at h1
      rw [pairFst_enc, pairFst_enc] at h1
      exact Fp.zero_ne_one h1.symm
    hθ_pow := hPow
    scalarRels := [zpolyCharP p, minP]
    hF_sat := fun P hP => by
      have h1_nsmul : ∀ (k : Nat) (x : Fin (p * p)),
          nsmul F.toAbGroup k x = pairEnc (nsmul Fp.toAbGroup k (pairFst hp_pos x))
                                          (nsmul Fp.toAbGroup k (pairSnd hp_pos x)) := fun k x => by
        induction k with
        | zero => rfl
        | succ k ih =>
          change pairEnc (Fp.add (pairFst hp_pos x) (pairFst hp_pos (nsmul F.toAbGroup k x)))
                         (Fp.add (pairSnd hp_pos x) (pairSnd hp_pos (nsmul F.toAbGroup k x))) = _
          rw [ih, pairFst_enc, pairSnd_enc]; rfl
      cases hP with
      | head =>
        change F.add (nsmul F.toAbGroup p F.one) F.zero = F.zero
        rw [F.add_zero, h1_nsmul p F.one]
        change pairEnc (nsmul Fp.toAbGroup p (pairFst hp_pos (pairEnc Fp.zero Fp.one)))
                       (nsmul Fp.toAbGroup p (pairSnd hp_pos (pairEnc Fp.zero Fp.one))) = pairEnc Fp.zero Fp.zero
        rw [pairFst_enc, pairSnd_enc, hFp_p_zero, hFp_p_zero]
      | tail _ hP2 =>
        cases hP2 with
        | head =>
          have h1_zsmul_neg : ∀ (k : Nat) (x : Fin (p * p)),
              zsmul F.toAbGroup (-(Int.ofNat k)) x = F.neg (nsmul F.toAbGroup k x) := fun k x => by
            rw [zsmul_neg_coeff]; rfl
          have hθ1 : F.mul θ F.one = θ := F.mul_one θ
          have hθ2 : F.mul θ θ = pairEnc s u := by
            rw [hθ_mul θ]; dsimp only [θ]; rw [pairFst_enc, pairSnd_enc, Fp.one_mul, Fp.add_zero, Fp.one_mul]
          change F.add (zsmul F.toAbGroup (-(Int.ofNat u.1)) F.one)
                (F.add (zsmul F.toAbGroup (-(Int.ofNat s.1)) (F.mul θ F.one))
                       (F.add (zsmul F.toAbGroup 1 (F.mul θ (F.mul θ F.one))) F.zero)) = F.zero
          rw [hθ1, hθ2, zsmul_one_eq, F.add_zero, h1_zsmul_neg, h1_zsmul_neg, h1_nsmul, h1_nsmul]
          dsimp only [θ]
          change F.add (F.neg (pairEnc (nsmul Fp.toAbGroup u.1 (pairFst hp_pos (pairEnc Fp.zero Fp.one)))
                                       (nsmul Fp.toAbGroup u.1 (pairSnd hp_pos (pairEnc Fp.zero Fp.one)))))
                 (F.add (F.neg (pairEnc (nsmul Fp.toAbGroup s.1 (pairFst hp_pos (pairEnc Fp.one Fp.zero)))
                                        (nsmul Fp.toAbGroup s.1 (pairSnd hp_pos (pairEnc Fp.one Fp.zero)))))
                        (pairEnc s u)) = pairEnc Fp.zero Fp.zero
          rw [pairFst_enc, pairSnd_enc, pairFst_enc, pairSnd_enc]
          have hns_zero : ∀ k : Nat, nsmul Fp.toAbGroup k Fp.zero = Fp.zero := fun k =>
            Fin.ext (by rw [hFp_nsmul]; change (k * 0) % p = 0; rw [Nat.mul_zero, Nat.zero_mod])
          have hns_one : ∀ c : Fin p, nsmul Fp.toAbGroup c.1 Fp.one = c := fun c =>
            Fin.ext (by rw [hFp_nsmul]; change (c.1 * 1) % p = c.1; rw [Nat.mul_one, Nat.mod_eq_of_lt c.2])
          rw [hns_zero, hns_zero, hns_one u, hns_one s]
          have hneg_enc : ∀ a b : Fin p, F.neg (pairEnc a b) = pairEnc (Fp.neg a) (Fp.neg b) := fun a b => by
            change pairEnc (Fp.neg (pairFst hp_pos (pairEnc a b))) (Fp.neg (pairSnd hp_pos (pairEnc a b))) = _
            rw [pairFst_enc, pairSnd_enc]
          have hadd_enc : ∀ a₁ b₁ a₂ b₂ : Fin p,
              F.add (pairEnc a₁ b₁) (pairEnc a₂ b₂) = pairEnc (Fp.add a₁ a₂) (Fp.add b₁ b₂) := fun a₁ b₁ a₂ b₂ => by
            change pairEnc (Fp.add (pairFst hp_pos (pairEnc a₁ b₁)) (pairFst hp_pos (pairEnc a₂ b₂)))
                           (Fp.add (pairSnd hp_pos (pairEnc a₁ b₁)) (pairSnd hp_pos (pairEnc a₂ b₂))) = _
            rw [pairFst_enc, pairFst_enc, pairSnd_enc, pairSnd_enc]
          have hFp_neg_zero : Fp.neg Fp.zero = Fp.zero := by
            have h := Fp.add_neg Fp.zero; rw [Fp.zero_add] at h; exact h
          rw [hneg_enc, hneg_enc, hadd_enc, hadd_enc]
          congr 1
          · rw [hFp_neg_zero, Fp.zero_add, Fp.neg_add]
          · rw [hFp_neg_zero, Fp.zero_add, Fp.neg_add]
        | tail _ h => cases h
    mkVecSpace := fun G T hT hRels =>
      have hExp : ∀ x, nsmul G p x = G.zero := fun x => by
        have h := hRels (zpolyCharP p) (.head _) x
        change G.add (nsmul G p x) G.zero = G.zero at h
        rw [G.add_zero] at h; exact h
      have hT2 : ∀ x, T (T x) = G.add (nsmul G s.1 (T x)) (nsmul G u.1 x) := fun x => by
        have h := hRels minP (.tail _ (.head _)) x
        change G.add (zsmul G (-(Int.ofNat u.1)) x)
              (G.add (zsmul G (-(Int.ofNat s.1)) (T x))
                     (G.add (zsmul G 1 (T (T x))) G.zero)) = G.zero at h
        rw [zsmul_one_eq, G.add_zero, zsmul_neg_coeff, zsmul_neg_coeff] at h
        change G.add (G.neg (nsmul G u.1 x)) (G.add (G.neg (nsmul G s.1 (T x))) (T (T x))) = G.zero at h
        have h2 := congrArg (fun t => G.add (G.add (nsmul G s.1 (T x)) (nsmul G u.1 x)) t) h
        rw [G.add_zero, G.add_assoc (nsmul G s.1 (T x)) (nsmul G u.1 x),
            ← G.add_assoc (nsmul G u.1 x) (G.neg (nsmul G u.1 x)), G.add_neg, G.zero_add,
            ← G.add_assoc (nsmul G s.1 (T x)) (G.neg (nsmul G s.1 (T x))), G.add_neg, G.zero_add] at h2
        exact h2
      let smul : Fin (p * p) → _ → _ := fun c x =>
        G.add (nsmul G (pairFst hp_pos c).1 (T x)) (nsmul G (pairSnd hp_pos c).1 x)
      have hV : FinVecSpace F G smul :=
        { smul_one := fun x => by
            dsimp only [smul]
            change G.add (nsmul G (pairFst hp_pos (pairEnc Fp.zero Fp.one)).1 (T x))
                         (nsmul G (pairSnd hp_pos (pairEnc Fp.zero Fp.one)).1 x) = x
            rw [pairFst_enc, pairSnd_enc]
            change G.add G.zero (G.add x G.zero) = x
            rw [G.zero_add, G.add_zero]
          smul_zero := fun x => by
            dsimp only [smul]
            change G.add (nsmul G (pairFst hp_pos (pairEnc Fp.zero Fp.zero)).1 (T x))
                         (nsmul G (pairSnd hp_pos (pairEnc Fp.zero Fp.zero)).1 x) = G.zero
            rw [pairFst_enc, pairSnd_enc]
            exact G.add_zero G.zero
          smul_add_scalar := fun a b x => by
            dsimp only [smul]
            change G.add (nsmul G ((pairFst hp_pos (pairEnc _ _)).1) (T x))
                         (nsmul G ((pairSnd hp_pos (pairEnc _ _)).1) x) = _
            rw [pairFst_enc, pairSnd_enc]
            change G.add (nsmul G (((pairFst hp_pos a).1 + (pairFst hp_pos b).1) % p) (T x))
                         (nsmul G (((pairSnd hp_pos a).1 + (pairSnd hp_pos b).1) % p) x) = _
            rw [nsmul_add_mod G hp_pos hExp, nsmul_add_mod G hp_pos hExp]
            rw [G.add_assoc (nsmul G (pairFst hp_pos a).1 (T x)),
                ← G.add_assoc (nsmul G (pairFst hp_pos b).1 (T x)) (nsmul G (pairSnd hp_pos a).1 x),
                G.add_comm (nsmul G (pairFst hp_pos b).1 (T x)) (nsmul G (pairSnd hp_pos a).1 x),
                G.add_assoc (nsmul G (pairSnd hp_pos a).1 x),
                ← G.add_assoc (nsmul G (pairFst hp_pos a).1 (T x))]
          smul_add_vec := fun c x y => by
            dsimp only [smul]
            rw [hT, nsmul_add, nsmul_add]
            rw [G.add_assoc (nsmul G (pairFst hp_pos c).1 (T x)),
                ← G.add_assoc (nsmul G (pairFst hp_pos c).1 (T y)) (nsmul G (pairSnd hp_pos c).1 x),
                G.add_comm (nsmul G (pairFst hp_pos c).1 (T y)) (nsmul G (pairSnd hp_pos c).1 x),
                G.add_assoc (nsmul G (pairSnd hp_pos c).1 x),
                ← G.add_assoc (nsmul G (pairFst hp_pos c).1 (T x))]
          smul_mul := fun c₁ c₂ x => by
            dsimp only [smul]
            let a₁ := (pairFst hp_pos c₁).1; let b₁ := (pairSnd hp_pos c₁).1
            let a₂ := (pairFst hp_pos c₂).1; let b₂ := (pairSnd hp_pos c₂).1
            change G.add (nsmul G (pairFst hp_pos (pairEnc _ _)).1 (T x))
                         (nsmul G (pairSnd hp_pos (pairEnc _ _)).1 x) = _
            rw [pairFst_enc, pairSnd_enc]
            change G.add (nsmul G (((((a₁ * a₂) % p) * s.1) % p + (((a₁ * b₂) % p) + ((b₁ * a₂) % p)) % p) % p) (T x))
                         (nsmul G (((((a₁ * a₂) % p) * u.1) % p + ((b₁ * b₂) % p)) % p) x) = _
            rw [nsmul_add_mod G hp_pos hExp, nsmul_add_mod G hp_pos hExp, nsmul_add_mod G hp_pos hExp,
                nsmul_mul_mod G hp_pos hExp, nsmul_mul_mod G hp_pos hExp, nsmul_mul_mod G hp_pos hExp,
                nsmul_mul_mod G hp_pos hExp, nsmul_mul_mod G hp_pos hExp, nsmul_mul_mod G hp_pos hExp,
                nsmul_mul_mod G hp_pos hExp]
            rw [hT, hT.map_nsmul, hT.map_nsmul, hT2 x, nsmul_add,
                nsmul_add, nsmul_add, nsmul_add]
            have hcomm_ns : ∀ k₁ k₂ y, nsmul G k₁ (nsmul G k₂ y) = nsmul G k₂ (nsmul G k₁ y) := fun k₁ k₂ y => by
              rw [← nsmul_mul_mod G hp_pos hExp k₁ k₂ y, Nat.mul_comm k₁ k₂, nsmul_mul_mod G hp_pos hExp]
            have h3assoc : ∀ k₁ k₂ k₃ y, nsmul G k₁ (nsmul G k₂ (nsmul G k₃ y)) =
                                         nsmul G k₁ (nsmul G k₃ (nsmul G k₂ y)) := fun k₁ k₂ k₃ y => by
              rw [hcomm_ns k₂ k₃ y]
            have hswap : ∀ p₁ p₂ q₁ q₂,
                G.add (G.add p₁ p₂) (G.add q₁ q₂) = G.add (G.add p₁ q₁) (G.add p₂ q₂) := fun p₁ p₂ q₁ q₂ => by
              rw [G.add_assoc p₁ p₂, ← G.add_assoc p₂ q₁ q₂, G.add_comm p₂ q₁, G.add_assoc q₁ p₂ q₂, ← G.add_assoc p₁ q₁]
            rw [hcomm_ns a₂ s.1 (T x), hcomm_ns a₁ s.1 (nsmul G a₂ (T x))]
            let z1 := nsmul G s.1 (nsmul G a₁ (nsmul G a₂ (T x)))
            let z2 := nsmul G a₁ (nsmul G b₂ (T x))
            let z3 := nsmul G b₁ (nsmul G a₂ (T x))
            let z4 := nsmul G a₁ (nsmul G a₂ (nsmul G u.1 x))
            let z5 := nsmul G b₁ (nsmul G b₂ x)
            change G.add (G.add z1 (G.add z2 z3)) (G.add z4 z5) =
                   G.add (G.add (G.add z1 z4) z2) (G.add z3 z5)
            rw [← G.add_assoc z1 z2 z3, hswap (G.add z1 z2) z3 z4 z5,
                G.add_assoc z1 z2 z4, G.add_comm z2 z4, ← G.add_assoc z1 z4 z2] }
      ⟨smul, hV,
       fun x => by
         dsimp only [smul, θ]
         rw [pairFst_enc, pairSnd_enc]
         change G.add (G.add (T x) G.zero) G.zero = T x
         rw [G.add_zero, G.add_zero],
       fun f hf hcomm c x => by
         dsimp only [smul]
         rw [hf, hf.map_nsmul, hf.map_nsmul, hcomm]⟩ }

/-! #### Concrete Prime-Power Finite Fields `𝔽_4` & `𝔽_9` and Artin–Wedderburn Flagships -/

private theorem isPrime_2 : IsPrime 2 :=
  ⟨Nat.le_refl 2, fun d hd => by
    obtain ⟨k, hk⟩ := hd
    cases d with
    | zero => rw [Nat.zero_mul] at hk; cases hk
    | succ d =>
      cases d with
      | zero => exact Or.inl rfl
      | succ d =>
        cases d with
        | zero => exact Or.inr rfl
        | succ d =>
          cases k with
          | zero => rw [Nat.mul_zero] at hk; cases hk
          | succ k =>
            have hge : 3 ≤ (d + 3) * (k + 1) := by
              calc 3 ≤ d + 3 := Nat.le_add_left 3 d
                _ = (d + 3) * 1 := (Nat.mul_one _).symm
                _ ≤ (d + 3) * (k + 1) := Nat.mul_le_mul_left _ (Nat.succ_le_succ (Nat.zero_le k))
            rw [← hk] at hge; exact False.elim ((by decide : ¬ (3 ≤ 2)) hge)⟩

private theorem isPrime_3 : IsPrime 3 :=
  ⟨by decide, fun d hd => by
    obtain ⟨k, hk⟩ := hd
    cases d with
    | zero => rw [Nat.zero_mul] at hk; cases hk
    | succ d =>
      cases d with
      | zero => exact Or.inl rfl
      | succ d =>
        cases d with
        | zero =>
          cases k with
          | zero => cases hk
          | succ k =>
            cases k with
            | zero => cases hk
            | succ k =>
              have hge : 4 ≤ 2 * (k + 2) := by
                have h1 : 2 ≤ k + 2 := Nat.le_add_left 2 k
                exact Nat.mul_le_mul_left 2 h1
              rw [← hk] at hge; exact False.elim ((by decide : ¬ (4 ≤ 3)) hge)
        | succ d =>
          cases d with
          | zero => exact Or.inr rfl
          | succ d =>
            cases k with
            | zero => rw [Nat.mul_zero] at hk; cases hk
            | succ k =>
              have hge : 4 ≤ (d + 4) * (k + 1) := by
                calc 4 ≤ d + 4 := Nat.le_add_left 4 d
                  _ = (d + 4) * 1 := (Nat.mul_one _).symm
                  _ ≤ (d + 4) * (k + 1) := Nat.mul_le_mul_left _ (Nat.succ_le_succ (Nat.zero_le k))
              rw [← hk] at hge; exact False.elim ((by decide : ¬ (4 ≤ 3)) hge)⟩

/-- Constructive finite field `𝔽_4 = 𝔽_2[θ]/(θ² + θ + 1)` on `Fin 4` (zero `Classical.choice`!). -/
def finField4 : FinField 4 :=
  mkQuadFinField 2 isPrime_2 ⟨1, by decide⟩ ⟨1, by decide⟩ (by decide)

/-- `𝔽_4` as a `GeneratedFinField` with primitive root `θ` (`θ³ = 1`, `θ² + θ + 1 = 0`). -/
def genFinField4 : GeneratedFinField finField4 :=
  mkGeneratedQuadFinField 2 isPrime_2 ⟨1, by decide⟩ ⟨1, by decide⟩ (by decide) (by decide)

/-- Constructive finite field `𝔽_9 = 𝔽_3[θ]/(θ² - 2θ - 1)` on `Fin 9` (the Silver polynomial mod 3!). -/
def finField9 : FinField 9 :=
  mkQuadFinField 3 isPrime_3 ⟨2, by decide⟩ ⟨1, by decide⟩ (by decide)

/-- `𝔽_9` as a `GeneratedFinField` with primitive root `θ = 1 + √2` (`θ⁸ = 1`, `θ² - 2θ - 1 = 0`). -/
def genFinField9 : GeneratedFinField finField9 :=
  mkGeneratedQuadFinField 3 isPrime_3 ⟨2, by decide⟩ ⟨1, by decide⟩ (by decide) (by decide)

/-- **COROLLARY 1.16a (`M_2(𝔽_4)` — Order 16, Characteristic 2 Prime-Power):**
    Exact finite spectrum `{4^(2d) = 16^d : d ∈ ℕ}`, unconditional finite categoricity,
    and an explicit order-16 non-commutative, non-medial witness! -/
theorem m2_F4_exact_spectrum_and_categorical {m : Nat} (hm : 1 ≤ m) :
    ((∃ star : Fin m → Fin m → Fin m, AllMnFqSingleAxiom 2 finField4 genFinField4 star) ↔
      ∃ d : Nat, m = 4 ^ (2 * d)) ∧
    (∀ star₁ star₂ : Fin m → Fin m → Fin m,
      AllMnFqSingleAxiom 2 finField4 genFinField4 star₁ →
      AllMnFqSingleAxiom 2 finField4 genFinField4 star₂ →
      MagmaIso star₁ star₂) :=
  artin_wedderburn_exact_spectrum_and_categorical finField4 genFinField4 (by decide) hm

/-- **COROLLARY 1.16b (`M_3(𝔽_4)` — Order 64, Characteristic 2 Prime-Power):**
    Exact finite spectrum `{4^(3d) = 64^d : d ∈ ℕ}` and unconditional finite categoricity! -/
theorem m3_F4_exact_spectrum_and_categorical {m : Nat} (hm : 1 ≤ m) :
    ((∃ star : Fin m → Fin m → Fin m, AllMnFqSingleAxiom 3 finField4 genFinField4 star) ↔
      ∃ d : Nat, m = 4 ^ (3 * d)) ∧
    (∀ star₁ star₂ : Fin m → Fin m → Fin m,
      AllMnFqSingleAxiom 3 finField4 genFinField4 star₁ →
      AllMnFqSingleAxiom 3 finField4 genFinField4 star₂ →
      MagmaIso star₁ star₂) :=
  artin_wedderburn_exact_spectrum_and_categorical finField4 genFinField4 (by decide) hm

/-- **COROLLARY 1.16c (`M_2(𝔽_9)` — Order 81, Odd Prime-Power):**
    Exact finite spectrum `{9^(2d) = 81^d : d ∈ ℕ}` and unconditional finite categoricity! -/
theorem m2_F9_exact_spectrum_and_categorical {m : Nat} (hm : 1 ≤ m) :
    ((∃ star : Fin m → Fin m → Fin m, AllMnFqSingleAxiom 2 finField9 genFinField9 star) ↔
      ∃ d : Nat, m = 9 ^ (2 * d)) ∧
    (∀ star₁ star₂ : Fin m → Fin m → Fin m,
      AllMnFqSingleAxiom 2 finField9 genFinField9 star₁ →
      AllMnFqSingleAxiom 2 finField9 genFinField9 star₂ →
      MagmaIso star₁ star₂) :=
  artin_wedderburn_exact_spectrum_and_categorical finField9 genFinField9 (by decide) hm

/-! #### Concrete Characteristic-0 Non-Commutative Witness: `M_3(ℤ[√2])`! -/

/-- Carrier `(ℤ[√2])³`, where each `Int × Int` entry `(a, b)` encodes `a + b√2`. -/
abbrev Vec3ZSqrt2 := (Int × Int) × (Int × Int) × (Int × Int)

private def z2Add (u v : Int × Int) : Int × Int := (u.1 + v.1, u.2 + v.2)
private def z2Neg (u : Int × Int) : Int × Int := (-u.1, -u.2)
private def z2Sub (u v : Int × Int) : Int × Int := (u.1 - v.1, u.2 - v.2)
private def z2MulSilver (u : Int × Int) : Int × Int := (u.1 + 2 * u.2, u.1 + u.2)

private def abVec3ZSqrt2 : AbGroup Vec3ZSqrt2 where
  zero := ((0, 0), (0, 0), (0, 0))
  add x y := (z2Add x.1 y.1, z2Add x.2.1 y.2.1, z2Add x.2.2 y.2.2)
  neg x   := (z2Neg x.1, z2Neg x.2.1, z2Neg x.2.2)
  sub x y := (z2Sub x.1 y.1, z2Sub x.2.1 y.2.1, z2Sub x.2.2 y.2.2)
  add_assoc := fun ⟨⟨a1,b1⟩,⟨a2,b2⟩,⟨a3,b3⟩⟩ ⟨⟨c1,d1⟩,⟨c2,d2⟩,⟨c3,d3⟩⟩ ⟨⟨e1,f1⟩,⟨e2,f2⟩,⟨e3,f3⟩⟩ => by
    simp only [z2Add, Int.add_assoc]
  add_comm := fun ⟨⟨a1,b1⟩,⟨a2,b2⟩,⟨a3,b3⟩⟩ ⟨⟨c1,d1⟩,⟨c2,d2⟩,⟨c3,d3⟩⟩ => by
    simp only [z2Add, Int.add_comm]
  add_zero := fun ⟨⟨a1,b1⟩,⟨a2,b2⟩,⟨a3,b3⟩⟩ => by simp only [z2Add, Int.add_zero]
  zero_add := fun ⟨⟨a1,b1⟩,⟨a2,b2⟩,⟨a3,b3⟩⟩ => by simp only [z2Add, Int.zero_add]
  add_neg := fun ⟨⟨a1,b1⟩,⟨a2,b2⟩,⟨a3,b3⟩⟩ => by simp only [z2Add, z2Neg, Int.add_right_neg]
  sub_eq := fun ⟨⟨a1,b1⟩,⟨a2,b2⟩,⟨a3,b3⟩⟩ ⟨⟨c1,d1⟩,⟨c2,d2⟩,⟨c3,d3⟩⟩ => by simp only [z2Add, z2Neg, z2Sub, Int.sub_eq_add_neg]

/-- Canonical `M_3(ℤ[√2])` operator `A = P` (cyclic shift) and `B = (1+√2) E_{0,1} - P`. -/
def m3ZSqrt2A (x : Vec3ZSqrt2) : Vec3ZSqrt2 := (x.2.2, x.1, x.2.1)
def m3ZSqrt2B (x : Vec3ZSqrt2) : Vec3ZSqrt2 :=
  (z2Sub (z2MulSilver x.2.1) x.2.2, z2Neg x.1, z2Neg x.2.1)
def m3ZSqrt2Star (x y : Vec3ZSqrt2) : Vec3ZSqrt2 :=
  abVec3ZSqrt2.add (m3ZSqrt2A x) (m3ZSqrt2B y)

/-- **THEOREM 1.17 (Characteristic-0 `M_3(ℤ[√2])` Single-Axiom Realization — Zero Obstruction!):**
    Even though scalar `ℤ[√2]` is OBSTRUCTED under `a * b = τ(a - b)` (Radius-`1/2` Obstruction),
    the non-commutative `3 × 3` matrix algebra `M_3(ℤ[√2])` IS single-axiom realizable in
    characteristic 0 via `MnUnitSingleAxiom 3 [-2, 1] [[-1, -2, 1]]` (`Q(t) = t - 2`,
    `t² - 2t - 1 = 0`), strictly infinite, non-commutative, and non-medial! -/
theorem m3_ZSqrt2_char0_single_axiom_realization :
    MnUnitSingleAxiom 3 [-2, 1] [[-1, -2, 1]] m3ZSqrt2Star ∧
    (∃ a b : Vec3ZSqrt2, m3ZSqrt2Star a b ≠ m3ZSqrt2Star b a) ∧
    (∃ a b c d : Vec3ZSqrt2,
      m3ZSqrt2Star (m3ZSqrt2Star a b) (m3ZSqrt2Star c d) ≠
      m3ZSqrt2Star (m3ZSqrt2Star a c) (m3ZSqrt2Star b d)) ∧
    (∃ f : Nat → Vec3ZSqrt2, ∀ j k : Nat, f j = f k → j = k) := by
  have hA : IsAddEndo abVec3ZSqrt2 m3ZSqrt2A := fun ⟨⟨_,_⟩,⟨_,_⟩,⟨_,_⟩⟩ ⟨⟨_,_⟩,⟨_,_⟩,⟨_,_⟩⟩ => rfl
  have hB : IsAddEndo abVec3ZSqrt2 m3ZSqrt2B := fun ⟨⟨a1,b1⟩,⟨a2,b2⟩,⟨a3,b3⟩⟩ ⟨⟨c1,d1⟩,⟨c2,d2⟩,⟨c3,d3⟩⟩ => by
    simp only [abVec3ZSqrt2, m3ZSqrt2B, z2Add, z2Neg, z2Sub, z2MulSilver]
    refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_)) <;> dsimp only
    · rw [Int.mul_add, Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.neg_add]
      rw [Int.add_assoc a2 c2, ← Int.add_assoc c2 (2 * b2), Int.add_comm c2 (2 * b2), Int.add_assoc (2 * b2),
          ← Int.add_assoc a2 (2 * b2), Int.add_assoc (a2 + 2 * b2) (c2 + 2 * d2),
          ← Int.add_assoc (c2 + 2 * d2) (-a3), Int.add_comm (c2 + 2 * d2) (-a3), Int.add_assoc (-a3),
          ← Int.add_assoc (a2 + 2 * b2)]
    · rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.neg_add]
      rw [Int.add_assoc a2 c2, ← Int.add_assoc c2 b2, Int.add_comm c2 b2, Int.add_assoc b2,
          ← Int.add_assoc a2 b2, Int.add_assoc (a2 + b2) (c2 + d2),
          ← Int.add_assoc (c2 + d2) (-b3), Int.add_comm (c2 + d2) (-b3), Int.add_assoc (-b3),
          ← Int.add_assoc (a2 + b2)]
    · exact Int.neg_add
    · exact Int.neg_add
    · exact Int.neg_add
    · exact Int.neg_add
  have hN : ∀ x : Vec3ZSqrt2, abVec3ZSqrt2.add (m3ZSqrt2A x) (m3ZSqrt2B x) = (z2MulSilver x.2.1, (0, 0), (0, 0)) :=
    fun ⟨⟨a1,b1⟩,⟨a2,b2⟩,⟨a3,b3⟩⟩ => by
      simp only [abVec3ZSqrt2, m3ZSqrt2A, m3ZSqrt2B, z2Add, z2Neg, z2Sub, z2MulSilver]
      refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_)) <;> dsimp only
      · rw [Int.sub_eq_add_neg, Int.add_comm (a2 + 2 * b2), ← Int.add_assoc, Int.add_right_neg, Int.zero_add]
      · rw [Int.sub_eq_add_neg, Int.add_comm (a2 + b2), ← Int.add_assoc, Int.add_right_neg, Int.zero_add]
      · exact Int.add_right_neg a1
      · exact Int.add_right_neg b1
      · exact Int.add_right_neg a2
      · exact Int.add_right_neg b2
  have hT_eq : ∀ x : Vec3ZSqrt2,
      sumFinG abVec3ZSqrt2 (fun i => iter m3ZSqrt2A i (abVec3ZSqrt2.add (m3ZSqrt2A (iter m3ZSqrt2A (3 + 1 - i) x))
                                                                       (m3ZSqrt2B (iter m3ZSqrt2A (3 + 1 - i) x)))) 3 =
      (z2MulSilver x.1, z2MulSilver x.2.1, z2MulSilver x.2.2) := fun ⟨⟨a1,b1⟩,⟨a2,b2⟩,⟨a3,b3⟩⟩ => by
    change abVec3ZSqrt2.add
            (abVec3ZSqrt2.add
              (abVec3ZSqrt2.add ((0, 0), (0, 0), (0, 0))
                (abVec3ZSqrt2.add (m3ZSqrt2A (iter m3ZSqrt2A 4 ((a1, b1), (a2, b2), (a3, b3))))
                                  (m3ZSqrt2B (iter m3ZSqrt2A 4 ((a1, b1), (a2, b2), (a3, b3))))))
              (m3ZSqrt2A (abVec3ZSqrt2.add (m3ZSqrt2A (iter m3ZSqrt2A 3 ((a1, b1), (a2, b2), (a3, b3))))
                                           (m3ZSqrt2B (iter m3ZSqrt2A 3 ((a1, b1), (a2, b2), (a3, b3)))))))
            (m3ZSqrt2A (m3ZSqrt2A (abVec3ZSqrt2.add (m3ZSqrt2A (iter m3ZSqrt2A 2 ((a1, b1), (a2, b2), (a3, b3))))
                                                    (m3ZSqrt2B (iter m3ZSqrt2A 2 ((a1, b1), (a2, b2), (a3, b3))))))) = _
    rw [hN, hN, hN]
    simp only [iter, m3ZSqrt2A, abVec3ZSqrt2, z2Add, z2MulSilver, Int.zero_add, Int.add_zero]
  have hT_silver : ∀ u : Int × Int,
      z2Add (z2Neg (z2Add (z2MulSilver u) (z2Add (z2MulSilver u) (0, 0)))) (z2MulSilver (z2MulSilver u)) = u :=
    fun ⟨a, b⟩ => by
      simp only [z2Add, z2Neg, z2MulSilver, Int.add_zero]
      have h2eq : (2 : Int) = 1 + 1 := rfl
      refine Prod.ext ?_ ?_ <;> dsimp only
      · have h2 : 2 * (a + b) = 2 * a + 2 * b := Int.mul_add 2 a b
        have h3 : 2 * a = a + a := by rw [h2eq, Int.add_mul, Int.one_mul]
        rw [h2, h3, Int.neg_add, Int.neg_add]
        rw [Int.add_assoc (-a) (-(2 * b)), ← Int.add_assoc (-(2 * b)) (-a), Int.add_comm (-(2 * b)) (-a),
            Int.add_assoc (-a) (-(2 * b)), ← Int.add_assoc (-a) (-a),
            Int.add_assoc (-a + -a) (-(2 * b) + -(2 * b)),
            ← Int.add_assoc (a + 2 * b) (a + a) (2 * b),
            Int.add_comm (a + 2 * b) (a + a),
            Int.add_assoc (a + a) (a + 2 * b) (2 * b),
            Int.add_assoc a (2 * b) (2 * b),
            ← Int.add_assoc (-(2 * b) + -(2 * b)) (a + a),
            Int.add_comm (-(2 * b) + -(2 * b)) (a + a),
            ← Int.add_assoc (-a + -a) (a + a + (-(2 * b) + -(2 * b))),
            ← Int.add_assoc (-a + -a) (a + a),
            Int.add_assoc (-a) (-a) (a + a), ← Int.add_assoc (-a) a a, Int.add_left_neg, Int.zero_add,
            Int.add_left_neg, Int.zero_add,
            ← Int.add_assoc (-(2 * b) + -(2 * b)) a (2 * b + 2 * b),
            Int.add_comm (-(2 * b) + -(2 * b)) a,
            Int.add_assoc a (-(2 * b) + -(2 * b)) (2 * b + 2 * b),
            Int.add_assoc (-(2 * b)) (-(2 * b)) (2 * b + 2 * b),
            ← Int.add_assoc (-(2 * b)) (2 * b) (2 * b), Int.add_left_neg, Int.zero_add,
            Int.add_left_neg, Int.add_zero]
      · have h2 : 2 * b = b + b := by rw [h2eq, Int.add_mul, Int.one_mul]
        rw [h2, Int.neg_add, Int.neg_add]
        rw [Int.add_assoc (-a) (-b), ← Int.add_assoc (-b) (-a), Int.add_comm (-b) (-a),
            Int.add_assoc (-a) (-b), ← Int.add_assoc (-a) (-a),
            ← Int.add_assoc (a + (b + b)) a b, Int.add_comm (a + (b + b)) a,
            ← Int.add_assoc a a (b + b),
            Int.add_assoc (-a + -a) (-b + -b), Int.add_assoc (a + a) (b + b) b,
            ← Int.add_assoc (-b + -b) (a + a), Int.add_comm (-b + -b) (a + a),
            Int.add_assoc (a + a) (-b + -b), ← Int.add_assoc (-a + -a) (a + a),
            Int.add_assoc (-a) (-a) (a + a), ← Int.add_assoc (-a) a a, Int.add_left_neg, Int.zero_add,
            Int.add_left_neg, Int.zero_add,
            ← Int.add_assoc (-b + -b) (b + b) b, Int.add_assoc (-b) (-b) (b + b),
            ← Int.add_assoc (-b) b b, Int.add_left_neg, Int.zero_add, Int.add_left_neg, Int.zero_add]
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply (mnUnit_universal_realization abVec3ZSqrt2.zero (by decide : 3 ≤ 3) [-2, 1] [[-1, -2, 1]] m3ZSqrt2Star).mpr
    refine ⟨abVec3ZSqrt2, m3ZSqrt2A, m3ZSqrt2B, hA, hB, fun _ _ => rfl, ⟨?_, ?_, ?_⟩, ?_⟩
    · intro ⟨_, _, _⟩; rfl
    · intro k hk hne x
      dsimp only
      rw [hN x]
      cases k with
      | zero => rw [hN]; rfl
      | succ k =>
        cases k with
        | zero => exact False.elim (hne rfl)
        | succ k =>
          cases k with
          | zero => rw [hN]; rfl
          | succ k' => exact False.elim (Nat.not_lt_zero k' (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hk))))
    · intro x
      change abVec3ZSqrt2.add (zsmul abVec3ZSqrt2 (-2) _)
             (abVec3ZSqrt2.add (zsmul abVec3ZSqrt2 1 _) abVec3ZSqrt2.zero) = x
      dsimp only
      rw [hT_eq x, hT_eq, zsmul_one_eq, abVec3ZSqrt2.add_zero]
      change (z2Add (z2Neg (z2Add (z2MulSilver x.1) (z2Add (z2MulSilver x.1) (0, 0)))) (z2MulSilver (z2MulSilver x.1)),
              z2Add (z2Neg (z2Add (z2MulSilver x.2.1) (z2Add (z2MulSilver x.2.1) (0, 0)))) (z2MulSilver (z2MulSilver x.2.1)),
              z2Add (z2Neg (z2Add (z2MulSilver x.2.2) (z2Add (z2MulSilver x.2.2) (0, 0)))) (z2MulSilver (z2MulSilver x.2.2))) = x
      rw [hT_silver x.1, hT_silver x.2.1, hT_silver x.2.2]
    · intro P hP x
      cases hP with
      | head =>
        change abVec3ZSqrt2.add (zsmul abVec3ZSqrt2 (-1) x)
               (abVec3ZSqrt2.add (zsmul abVec3ZSqrt2 (-2) _)
                 (abVec3ZSqrt2.add (zsmul abVec3ZSqrt2 1 _) abVec3ZSqrt2.zero)) = abVec3ZSqrt2.zero
        dsimp only
        rw [hT_eq x, hT_eq, zsmul_neg_one_eq, zsmul_one_eq, abVec3ZSqrt2.add_zero]
        have hqt : abVec3ZSqrt2.add (zsmul abVec3ZSqrt2 (-2) (z2MulSilver x.1, z2MulSilver x.2.1, z2MulSilver x.2.2))
                                    (z2MulSilver (z2MulSilver x.1), z2MulSilver (z2MulSilver x.2.1), z2MulSilver (z2MulSilver x.2.2)) = x := by
          change (z2Add (z2Neg (z2Add (z2MulSilver x.1) (z2Add (z2MulSilver x.1) (0, 0)))) (z2MulSilver (z2MulSilver x.1)),
                  z2Add (z2Neg (z2Add (z2MulSilver x.2.1) (z2Add (z2MulSilver x.2.1) (0, 0)))) (z2MulSilver (z2MulSilver x.2.1)),
                  z2Add (z2Neg (z2Add (z2MulSilver x.2.2) (z2Add (z2MulSilver x.2.2) (0, 0)))) (z2MulSilver (z2MulSilver x.2.2))) = x
          rw [hT_silver x.1, hT_silver x.2.1, hT_silver x.2.2]
        rw [hqt, abVec3ZSqrt2.neg_add]
      | tail _ h => cases h
  · exact ⟨((1, 0), (0, 0), (0, 0)), ((0, 0), (0, 0), (0, 0)), by decide⟩
  · exact ⟨((1, 0), (0, 0), (0, 0)), ((0, 0), (0, 0), (0, 0)),
           ((0, 0), (1, 0), (0, 0)), ((0, 0), (0, 0), (0, 0)), by decide⟩
  · refine ⟨fun k => ((Int.ofNat k, 0), (0, 0), (0, 0)), fun j k h => ?_⟩
    have h1 := congrArg (fun v : Vec3ZSqrt2 => v.1.1) h
    exact Int.ofNat.inj h1

/-!
================================================================================
PART II: THE COMPLEX ARCHIMEDEAN RADIUS-1/2 PHASE TRANSITION & EXACT SEPARATION
================================================================================

Section 2.1 extends the real Archimedean Radius-1/2 Obstruction of
`BeyondTorsionAndCommutativity` to the **COMPLEX PLANE `R[i]`** over ANY commutative
ordered-square ring `(R, P)` (`0, 1 ∈ P`, `+`, `*`, `x² ∈ P`) with **ZERO reals,
ZERO `sqrt`, ZERO axioms**! Using only the parallelogram law
`N(a - b) + N(a + b) = 2 N(a) + 2 N(b)` and Brahmagupta–Fibonacci `N(τ w) = N(τ) N(w)`,
we prove that whenever `4 N(τ) ≤ 1` (`|τ| ≤ 1/2`), NO pure magma term over
`a * b = τ(a - b)` can represent subtraction, and when `4 N(τ) < 1` (`|τ| < 1/2`),
NO unary magma term can represent `-u` or `τ⁻¹ u`. We instantiate this on the
**totally complex quartic `t⁴ + 6t² + 1`** in `ℤ[√2][i]` — proving simultaneously
that `t⁴ + 6t² + 1` has **ZERO roots in ANY ordered-square ring** (so the real
obstruction cannot even apply!), yet its complex magma `a * b = τ(a - b)` is
unconditionally obstructed!

Section 2.2 proves the **EXACT SEPARATION THEOREM**: stepping off the difference-magma
subspace `A + B = 0` to the affine-unit operation `a * b = A a - b` (i.e. `B = -I`)
**COMPLETELY BREAKS THE RADIUS-1/2 OBSTRUCTION**! Via the zero-axiom universal
polynomial identity `(2 - t) K_T(t) + P_T(t) = 1`, we build a universal single-axiom
compiler `AffineUnitSingleAxiom` and explicitly rescue **BOTH** obstructed real rings
from `BeyondTorsionAndCommutativity` — **Silver `ℤ[√2]`** (`t² - 2t - 1`) and
**`ℤ[φ²]`** (`t² - 3t + 1`) — in **characteristic 0 with ZERO extra relations**!
-/

/-!
================================================================================
SECTION 2.1: THE COMPLEX ARCHIMEDEAN RADIUS-1/2 OBSTRUCTION (ZERO AXIOMS!)
================================================================================
-/

/-- A commutative ring equipped with a positive cone `P : K → Prop` containing all squares
    (`∀ x, P (mul x x)`). Strictly generalizes ordered rings, `ℤ`, `ℤ[√D]`, `ℚ`, `ℝ` —
    with ZERO real analysis, ZERO `sqrt`, ZERO `Classical.choice`! -/
structure OrderedSqRing (K : Type) where
  zero : K
  one  : K
  add  : K → K → K
  neg  : K → K
  sub  : K → K → K
  mul  : K → K → K
  P    : K → Prop
  P_zero : P zero
  P_one  : P one
  P_add  : ∀ {a b}, P a → P b → P (add a b)
  P_mul  : ∀ {a b}, P a → P b → P (mul a b)
  P_sq   : ∀ x, P (mul x x)
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm  : ∀ a b, add a b = add b a
  add_zero  : ∀ a, add a zero = a
  add_neg   : ∀ a, add a (neg a) = zero
  sub_eq    : ∀ a b, sub a b = add a (neg b)
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_comm  : ∀ a b, mul a b = mul b a
  mul_one   : ∀ a, mul a one = a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)

namespace OrderedSqRing

variable {K : Type} (R : OrderedSqRing K)

theorem zero_add (a : K) : R.add R.zero a = a := by rw [R.add_comm, R.add_zero]
theorem neg_add (a : K) : R.add (R.neg a) a = R.zero := by rw [R.add_comm, R.add_neg]
theorem one_mul (a : K) : R.mul R.one a = a := by rw [R.mul_comm, R.mul_one]
theorem right_distrib (a b c : K) : R.mul (R.add a b) c = R.add (R.mul a c) (R.mul b c) := by
  rw [R.mul_comm, R.left_distrib, R.mul_comm c a, R.mul_comm c b]

theorem add_left_cancel {a b c : K} (h : R.add a b = R.add a c) : b = c := by
  have h1 := congrArg (fun t => R.add (R.neg a) t) h
  rw [← R.add_assoc, ← R.add_assoc, R.neg_add, R.zero_add, R.zero_add] at h1
  exact h1

theorem mul_zero (a : K) : R.mul a R.zero = R.zero := by
  have h : R.add (R.mul a R.zero) (R.mul a R.zero) = R.add (R.mul a R.zero) R.zero := by
    rw [← R.left_distrib, R.add_zero, R.add_zero]
  exact R.add_left_cancel h

theorem zero_mul (a : K) : R.mul R.zero a = R.zero := by rw [R.mul_comm, R.mul_zero]

theorem neg_zero : R.neg R.zero = R.zero := by
  have h := R.add_neg R.zero; rw [R.zero_add] at h; exact h

theorem neg_neg (a : K) : R.neg (R.neg a) = a := by
  have h : R.add (R.neg a) (R.neg (R.neg a)) = R.add (R.neg a) a := by rw [R.add_neg, R.neg_add]
  exact R.add_left_cancel h

theorem neg_add_distrib (a b : K) : R.neg (R.add a b) = R.add (R.neg a) (R.neg b) := by
  have h : R.add (R.add a b) (R.add (R.neg a) (R.neg b)) = R.add (R.add a b) (R.neg (R.add a b)) := by
    rw [R.add_neg, R.add_assoc a b, ← R.add_assoc b (R.neg a), R.add_comm b (R.neg a),
        R.add_assoc (R.neg a) b, R.add_neg, R.add_zero, R.add_neg]
  exact (R.add_left_cancel h).symm

theorem mul_neg (a b : K) : R.mul a (R.neg b) = R.neg (R.mul a b) := by
  have h : R.add (R.mul a b) (R.mul a (R.neg b)) = R.add (R.mul a b) (R.neg (R.mul a b)) := by
    rw [← R.left_distrib, R.add_neg, R.mul_zero, R.add_neg]
  exact R.add_left_cancel h

theorem neg_mul (a b : K) : R.mul (R.neg a) b = R.neg (R.mul a b) := by
  rw [R.mul_comm, R.mul_neg, R.mul_comm]

theorem neg_mul_neg (a b : K) : R.mul (R.neg a) (R.neg b) = R.mul a b := by
  rw [R.neg_mul, R.mul_neg, R.neg_neg]

theorem mul_sub (a b c : K) : R.mul a (R.sub b c) = R.sub (R.mul a b) (R.mul a c) := by
  rw [R.sub_eq, R.sub_eq, R.left_distrib, R.mul_neg]

theorem sub_mul (a b c : K) : R.mul (R.sub a b) c = R.sub (R.mul a c) (R.mul b c) := by
  rw [R.mul_comm, R.mul_sub, R.mul_comm c a, R.mul_comm c b]

theorem sub_self (a : K) : R.sub a a = R.zero := by rw [R.sub_eq, R.add_neg]
theorem sub_zero (a : K) : R.sub a R.zero = a := by rw [R.sub_eq, R.neg_zero, R.add_zero]

theorem add4_swap (a b c d : K) : R.add (R.add a b) (R.add c d) = R.add (R.add a c) (R.add b d) := by
  rw [R.add_assoc a b, ← R.add_assoc b c d, R.add_comm b c, R.add_assoc c b d, ← R.add_assoc a c]

theorem sub_add_sub (a b c : K) : R.add (R.sub a b) (R.sub b c) = R.sub a c := by
  rw [R.sub_eq, R.sub_eq, R.sub_eq, R.add_assoc, ← R.add_assoc (R.neg b) b, R.neg_add, R.zero_add]

def two : K := R.add R.one R.one
def four : K := R.add R.two R.two

theorem P_two : R.P R.two := R.P_add R.P_one R.P_one
theorem P_four : R.P R.four := R.P_add R.P_two R.P_two
theorem two_mul (a : K) : R.mul R.two a = R.add a a := by
  dsimp only [two]; rw [R.right_distrib, R.one_mul]
theorem four_mul (a : K) : R.mul R.four a = R.add (R.add a a) (R.add a a) := by
  dsimp only [four]; rw [R.right_distrib, R.two_mul]

theorem one_sub_four_add_two : R.add (R.sub R.one R.four) R.two = R.neg R.one := by
  dsimp only [four, two]
  rw [R.sub_eq, R.neg_add_distrib, R.add_assoc R.one, R.add_assoc (R.neg (R.add R.one R.one)),
      R.neg_add, R.add_zero, R.neg_add_distrib, ← R.add_assoc, R.add_neg, R.zero_add]

/-- Gaussian extension `R[i] = K × K` operations and exact algebraic squared norm `N(x, y) = x² + y²`. -/
def cZero : K × K := (R.zero, R.zero)
def cOne  : K × K := (R.one, R.zero)
def cNeg (u : K × K) : K × K := (R.neg u.1, R.neg u.2)
def cAdd (u v : K × K) : K × K := (R.add u.1 v.1, R.add u.2 v.2)
def cSub (u v : K × K) : K × K := (R.sub u.1 v.1, R.sub u.2 v.2)
def cMul (u v : K × K) : K × K :=
  (R.sub (R.mul u.1 v.1) (R.mul u.2 v.2), R.add (R.mul u.1 v.2) (R.mul u.2 v.1))
def cNorm (u : K × K) : K := R.add (R.mul u.1 u.1) (R.mul u.2 u.2)

/-- Complex disk `|u|² ≤ M` expressed purely via the positive cone `P`: `M - N(u) ∈ P`. -/
def cInDisk (M : K) (u : K × K) : Prop := R.P (R.sub M (R.cNorm u))

theorem P_cNorm (u : K × K) : R.P (R.cNorm u) := R.P_add (R.P_sq u.1) (R.P_sq u.2)

theorem cNorm_zero : R.cNorm R.cZero = R.zero := by
  dsimp only [cNorm, cZero]; rw [R.mul_zero, R.add_zero]

theorem cNorm_one : R.cNorm R.cOne = R.one := by
  dsimp only [cNorm, cOne]; rw [R.mul_one, R.mul_zero, R.add_zero]

theorem cNorm_neg (u : K × K) : R.cNorm (R.cNeg u) = R.cNorm u := by
  dsimp only [cNorm, cNeg]; rw [R.neg_mul_neg, R.neg_mul_neg]

/-- **Brahmagupta–Fibonacci Identity (Zero Axioms):** `N(u · v) = N(u) · N(v)` in `R[i]`. -/
theorem cNorm_mul (u v : K × K) : R.cNorm (R.cMul u v) = R.mul (R.cNorm u) (R.cNorm v) := by
  dsimp only [cNorm, cMul]
  let a := u.1; let b := u.2; let c := v.1; let d := v.2
  have h1 : R.mul (R.sub (R.mul a c) (R.mul b d)) (R.sub (R.mul a c) (R.mul b d)) =
            R.add (R.add (R.mul (R.mul a a) (R.mul c c)) (R.mul (R.mul b b) (R.mul d d)))
                  (R.neg (R.add (R.mul (R.mul a c) (R.mul b d)) (R.mul (R.mul a c) (R.mul b d)))) := by
    rw [R.sub_mul, R.mul_sub, R.mul_sub, R.sub_eq, R.sub_eq, R.sub_eq, R.neg_add_distrib, R.neg_neg]
    have hm1 : R.mul (R.mul a c) (R.mul a c) = R.mul (R.mul a a) (R.mul c c) := by
      rw [R.mul_assoc, ← R.mul_assoc c a c, R.mul_comm c a, R.mul_assoc a c c, ← R.mul_assoc]
    have hm2 : R.mul (R.mul b d) (R.mul b d) = R.mul (R.mul b b) (R.mul d d) := by
      rw [R.mul_assoc, ← R.mul_assoc d b d, R.mul_comm d b, R.mul_assoc b d d, ← R.mul_assoc]
    have hm3 : R.mul (R.mul b d) (R.mul a c) = R.mul (R.mul a c) (R.mul b d) := R.mul_comm _ _
    rw [hm1, hm2, hm3, R.neg_add_distrib, R.add4_swap,
        R.add_comm (R.neg (R.mul (R.mul a c) (R.mul b d))) (R.mul (R.mul b b) (R.mul d d)), R.add4_swap]
  have h2 : R.mul (R.add (R.mul a d) (R.mul b c)) (R.add (R.mul a d) (R.mul b c)) =
            R.add (R.add (R.mul (R.mul a a) (R.mul d d)) (R.mul (R.mul b b) (R.mul c c)))
                  (R.add (R.mul (R.mul a c) (R.mul b d)) (R.mul (R.mul a c) (R.mul b d))) := by
    rw [R.right_distrib, R.left_distrib, R.left_distrib]
    have hm1 : R.mul (R.mul a d) (R.mul a d) = R.mul (R.mul a a) (R.mul d d) := by
      rw [R.mul_assoc, ← R.mul_assoc d a d, R.mul_comm d a, R.mul_assoc a d d, ← R.mul_assoc]
    have hm2 : R.mul (R.mul b c) (R.mul b c) = R.mul (R.mul b b) (R.mul c c) := by
      rw [R.mul_assoc, ← R.mul_assoc c b c, R.mul_comm c b, R.mul_assoc b c c, ← R.mul_assoc]
    have hm3 : R.mul (R.mul a d) (R.mul b c) = R.mul (R.mul a c) (R.mul b d) := by
      rw [R.mul_assoc a d (R.mul b c), ← R.mul_assoc d b c, R.mul_comm d b, R.mul_assoc b d c,
          R.mul_comm d c, ← R.mul_assoc b c d, R.mul_comm b c, R.mul_assoc c b d, ← R.mul_assoc a c (R.mul b d)]
    have hm4 : R.mul (R.mul b c) (R.mul a d) = R.mul (R.mul a c) (R.mul b d) := by
      rw [R.mul_comm, hm3]
    rw [hm1, hm2, hm3, hm4, R.add4_swap,
        R.add_comm (R.mul (R.mul a c) (R.mul b d)) (R.mul (R.mul b b) (R.mul c c)), R.add4_swap]
  rw [h1, h2, R.add4_swap, R.neg_add, R.add_zero]
  rw [R.right_distrib, R.left_distrib, R.left_distrib, R.add4_swap,
      R.add_comm (R.mul (R.mul b b) (R.mul d d)) (R.mul (R.mul b b) (R.mul c c))]

/-- **Parallelogram Identity (Zero Axioms):** `N(a - b) + N(a + b) = 2 N(a) + 2 N(b)` in `R[i]`. -/
theorem cNorm_parallelogram (a b : K × K) :
    R.add (R.cNorm (R.cSub a b)) (R.cNorm (R.cAdd a b)) =
    R.add (R.mul R.two (R.cNorm a)) (R.mul R.two (R.cNorm b)) := by
  have h1d : ∀ x y : K,
      R.add (R.mul (R.sub x y) (R.sub x y)) (R.mul (R.add x y) (R.add x y)) =
      R.add (R.add (R.mul x x) (R.mul x x)) (R.add (R.mul y y) (R.mul y y)) := fun x y => by
    rw [R.sub_mul, R.mul_sub, R.mul_sub, R.right_distrib, R.left_distrib, R.left_distrib,
        R.sub_eq, R.sub_eq, R.sub_eq, R.neg_add_distrib, R.neg_neg, R.mul_comm y x]
    rw [R.add4_swap (R.mul x x) (R.neg (R.mul x y)) (R.neg (R.mul x y)) (R.mul y y)]
    rw [R.add4_swap (R.mul x x) (R.mul x y) (R.mul x y) (R.mul y y)]
    rw [R.add4_swap, R.add_comm (R.neg (R.mul x y)) (R.mul y y),
        R.add_comm (R.mul x y) (R.mul y y),
        R.add4_swap (R.mul y y) (R.neg (R.mul x y)) (R.mul y y) (R.mul x y),
        R.neg_add, R.add_zero]
    rw [R.add4_swap (R.mul x x) (R.neg (R.mul x y)) (R.mul x x) (R.mul x y),
        R.neg_add, R.add_zero]
  dsimp only [cNorm, cSub, cAdd]
  rw [R.two_mul, R.two_mul, R.add4_swap, h1d a.1 b.1, h1d a.2 b.2,
      R.add4_swap (R.mul a.1 a.1) (R.mul a.2 a.2) (R.mul a.1 a.1) (R.mul a.2 a.2),
      R.add4_swap (R.mul b.1 b.1) (R.mul b.2 b.2) (R.mul b.1 b.1) (R.mul b.2 b.2),
      R.add4_swap]

/-- Key disk-bound consequence of Parallelogram Law:
    `|a|² ≤ 1 ∧ |b|² ≤ 1 → |a - b|² ≤ 4` (purely in `P`, zero axioms!). -/
theorem cSub_norm_le_four {a b : K × K} (ha : R.cInDisk R.one a) (hb : R.cInDisk R.one b) :
    R.P (R.sub R.four (R.cNorm (R.cSub a b))) := by
  have h1 : R.sub R.four (R.cNorm (R.cSub a b)) =
            R.add (R.add (R.mul R.two (R.sub R.one (R.cNorm a)))
                         (R.mul R.two (R.sub R.one (R.cNorm b))))
                  (R.cNorm (R.cAdd a b)) := by
    have hpar := R.cNorm_parallelogram a b
    have h2 : R.add (R.cNorm (R.cSub a b))
                    (R.add (R.add (R.mul R.two (R.sub R.one (R.cNorm a)))
                                  (R.mul R.two (R.sub R.one (R.cNorm b))))
                           (R.cNorm (R.cAdd a b))) =
              R.add (R.cNorm (R.cSub a b)) (R.sub R.four (R.cNorm (R.cSub a b))) := by
      rw [R.sub_eq R.four, R.add_comm R.four,
          ← R.add_assoc (R.cNorm (R.cSub a b)) (R.neg (R.cNorm (R.cSub a b))) R.four,
          R.add_neg, R.zero_add]
      rw [R.add_comm (R.add (R.mul R.two (R.sub R.one (R.cNorm a)))
                            (R.mul R.two (R.sub R.one (R.cNorm b)))) (R.cNorm (R.cAdd a b)),
          ← R.add_assoc, hpar, R.mul_sub, R.mul_sub, R.mul_one,
          R.sub_eq, R.sub_eq, R.add4_swap,
          R.add_comm R.two (R.neg (R.mul R.two (R.cNorm a))),
          ← R.add_assoc (R.mul R.two (R.cNorm a)), R.add_neg, R.zero_add,
          R.add_comm R.two (R.neg (R.mul R.two (R.cNorm b))),
          ← R.add_assoc (R.mul R.two (R.cNorm b)), R.add_neg, R.zero_add]
      rfl
    exact (R.add_left_cancel h2).symm
  rw [h1]
  exact R.P_add (R.P_add (R.P_mul R.P_two ha) (R.P_mul R.P_two hb)) (R.P_cNorm _)

end OrderedSqRing

/-- **THEOREM 2.1 (Complex Archimedean Radius-1/2 Barrier — ZERO AXIOMS, ZERO REALS, ZERO `sqrt`!):**
    In `R[i]` with `a * b := τ (a - b)`, if `4 N(τ) ≤ 1` (`R.P (R.sub R.one (R.mul R.four (R.cNorm τ)))`),
    then EVERY pure magma term `T : MagmaTerm m` evaluated on inputs in the unit disk `|x_i|² ≤ 1`
    stays inside the unit disk `|T|² ≤ 1`! -/
theorem complex_archimedean_half_barrier {K : Type} (R : OrderedSqRing K) (τ : K × K)
    (h4N : R.P (R.sub R.one (R.mul R.four (R.cNorm τ))))
    {m : Nat} (env : Fin m → K × K) (henv : ∀ i : Fin m, R.cInDisk R.one (env i)) :
    ∀ T : MagmaTerm m, R.cInDisk R.one (evalMagmaTerm (fun a b => R.cMul τ (R.cSub a b)) env T)
  | .var i => henv i
  | .mul t₁ t₂ => by
    have h1 := complex_archimedean_half_barrier R τ h4N env henv t₁
    have h2 := complex_archimedean_half_barrier R τ h4N env henv t₂
    have hd : R.P (R.sub R.four (R.cNorm (R.cSub (evalMagmaTerm (fun a b => R.cMul τ (R.cSub a b)) env t₁)
                                                (evalMagmaTerm (fun a b => R.cMul τ (R.cSub a b)) env t₂)))) :=
      R.cSub_norm_le_four h1 h2
    have hmul : R.P (R.sub (R.mul R.four (R.cNorm τ))
                           (R.cNorm (R.cMul τ (R.cSub (evalMagmaTerm (fun a b => R.cMul τ (R.cSub a b)) env t₁)
                                                      (evalMagmaTerm (fun a b => R.cMul τ (R.cSub a b)) env t₂))))) := by
      have hp := R.P_mul (R.P_cNorm τ) hd
      rw [R.mul_sub, R.mul_comm (R.cNorm τ) R.four, ← R.cNorm_mul] at hp
      exact hp
    have hcomb := R.P_add h4N hmul
    rw [R.sub_add_sub] at hcomb
    exact hcomb

/-- **THEOREM 2.2 (Strict Complex Disk Contraction for Non-Variable Terms — ZERO AXIOMS):**
    Every non-variable magma term `T = t₁ * t₂` contracts strictly into the disk of radius-squared `4 N(τ)`! -/
theorem complex_archimedean_half_barrier_nonvar {K : Type} (R : OrderedSqRing K) (τ : K × K)
    (h4N : R.P (R.sub R.one (R.mul R.four (R.cNorm τ))))
    {m : Nat} (env : Fin m → K × K) (henv : ∀ i : Fin m, R.cInDisk R.one (env i))
    (t₁ t₂ : MagmaTerm m) :
    R.cInDisk (R.mul R.four (R.cNorm τ))
      (evalMagmaTerm (fun a b => R.cMul τ (R.cSub a b)) env (.mul t₁ t₂)) := by
  have h1 := complex_archimedean_half_barrier R τ h4N env henv t₁
  have h2 := complex_archimedean_half_barrier R τ h4N env henv t₂
  have hp := R.P_mul (R.P_cNorm τ) (R.cSub_norm_le_four h1 h2)
  rw [R.mul_sub, R.mul_comm (R.cNorm τ) R.four, ← R.cNorm_mul] at hp
  exact hp

/-- **THEOREM 2.3 (Complex Radius-1/2 Impossibility of Subtraction — ZERO AXIOMS):**
    If `4 N(τ) ≤ 1` (`|τ| ≤ 1/2`) and `-1 ∉ P`, then NO `MagmaTerm 2` of ANY depth represents
    subtraction `x - y` over `a * b := τ (a - b)` in `R[i]`! (Holds even at the boundary `|τ| = 1/2`!) -/
theorem complex_archimedean_no_subtraction {K : Type} (R : OrderedSqRing K) (τ : K × K)
    (h4N : R.P (R.sub R.one (R.mul R.four (R.cNorm τ))))
    (hneg1 : ¬ R.P (R.neg R.one)) :
    ¬ ∃ T : MagmaTerm 2,
        ∀ x y : K × K,
          evalMagmaTerm (fun a b => R.cMul τ (R.cSub a b))
            (fun i => if i.1 = 0 then x else y) T = R.cSub x y := by
  rintro ⟨T, hT⟩
  let env : Fin 2 → K × K := fun i => if i.1 = 0 then R.cOne else R.cNeg R.cOne
  have henv : ∀ i : Fin 2, R.cInDisk R.one (env i) := fun i => by
    dsimp only [env, OrderedSqRing.cInDisk]
    split
    · rw [R.cNorm_one, R.sub_self]; exact R.P_zero
    · rw [R.cNorm_neg, R.cNorm_one, R.sub_self]; exact R.P_zero
  have hbound := complex_archimedean_half_barrier R τ h4N env henv T
  rw [hT R.cOne (R.cNeg R.cOne)] at hbound
  -- `cSub cOne (cNeg cOne) = (2, 0)`, whose norm is `4`, so `1 - 4 ∈ P`, hence `-1 = (1 - 4) + 2 ∈ P`!
  have hnorm2 : R.cNorm (R.cSub R.cOne (R.cNeg R.cOne)) = R.four := by
    dsimp only [OrderedSqRing.cNorm, OrderedSqRing.cSub, OrderedSqRing.cOne, OrderedSqRing.cNeg,
                OrderedSqRing.four, OrderedSqRing.two]
    rw [R.sub_eq R.one, R.neg_neg, R.neg_zero, R.sub_self, R.mul_zero, R.add_zero,
        R.left_distrib, R.right_distrib, R.mul_one]
  dsimp only [OrderedSqRing.cInDisk] at hbound
  rw [hnorm2] at hbound
  have hneg1_P : R.P (R.neg R.one) := by
    have hsum := R.P_add hbound R.P_two
    rw [R.one_sub_four_add_two] at hsum; exact hsum
  exact hneg1 hneg1_P

private def invToMagmaTerm : UnaryInvTerm → MagmaTerm 2
  | .zero      => .var ⟨1, Nat.lt_succ_self 1⟩
  | .var       => .var ⟨0, Nat.zero_lt_succ 1⟩
  | .mul t₁ t₂ => .mul (invToMagmaTerm t₁) (invToMagmaTerm t₂)

/-- **THEOREM 2.4 (Complex Strict Radius-1/2 Impossibility of `-u` and `τ⁻¹ u` — ZERO AXIOMS):**
    If `4 N(τ) < 1` (i.e. `1 - 4 N(τ) ∈ P` and `4 N(τ) - 1 ∉ P`), `-1 ∉ P`, and `τ · τinv = 1`,
    then NO `UnaryInvTerm` of ANY depth represents `-u`, AND NO `UnaryInvTerm` represents `τinv · u`! -/
theorem complex_archimedean_no_neg_or_inv {K : Type} (R : OrderedSqRing K) (τ τinv : K × K)
    (h4N : R.P (R.sub R.one (R.mul R.four (R.cNorm τ))))
    (h4N_strict : ¬ R.P (R.sub (R.mul R.four (R.cNorm τ)) R.one))
    (hneg1 : ¬ R.P (R.neg R.one))
    (hinv : R.cMul τ τinv = R.cOne) :
    (¬ ∃ T : UnaryInvTerm, ∀ u : K × K, evalInv (fun a b => R.cMul τ (R.cSub a b)) R.cZero u T = R.cNeg u) ∧
    (¬ ∃ T : UnaryInvTerm, ∀ u : K × K, evalInv (fun a b => R.cMul τ (R.cSub a b)) R.cZero u T = R.cMul τinv u) := by
  let star : K × K → K × K → K × K := fun a b => R.cMul τ (R.cSub a b)
  let env1 : Fin 2 → K × K := fun i => if i.1 = 0 then R.cOne else R.cZero
  have henv1 : ∀ i : Fin 2, R.cInDisk R.one (env1 i) := fun i => by
    dsimp only [env1, OrderedSqRing.cInDisk]
    split
    · rw [R.cNorm_one, R.sub_self]; exact R.P_zero
    · rw [R.cNorm_zero, R.sub_zero]; exact R.P_one
  have htoMT : ∀ T : UnaryInvTerm, evalInv star R.cZero R.cOne T = evalMagmaTerm star env1 (invToMagmaTerm T) := by
    intro T
    induction T with
    | zero => rfl
    | var  => rfl
    | mul t₁ t₂ ih₁ ih₂ =>
      change star (evalInv star R.cZero R.cOne t₁) (evalInv star R.cZero R.cOne t₂) =
             star (evalMagmaTerm star env1 (invToMagmaTerm t₁)) (evalMagmaTerm star env1 (invToMagmaTerm t₂))
      rw [ih₁, ih₂]
  constructor
  · rintro ⟨T, hT⟩
    cases T with
    | zero =>
      have h := congrArg Prod.fst (hT R.cOne)
      change R.zero = R.neg R.one at h
      exact hneg1 (by rw [← h]; exact R.P_zero)
    | var =>
      have h := congrArg Prod.fst (hT R.cOne)
      change R.one = R.neg R.one at h
      exact hneg1 (by rw [← h]; exact R.P_one)
    | mul t₁ t₂ =>
      have hbd := complex_archimedean_half_barrier_nonvar R τ h4N env1 henv1 (invToMagmaTerm t₁) (invToMagmaTerm t₂)
      have hev : evalMagmaTerm star env1 (.mul (invToMagmaTerm t₁) (invToMagmaTerm t₂)) = R.cNeg R.cOne := by
        change evalMagmaTerm star env1 (invToMagmaTerm (.mul t₁ t₂)) = _
        rw [← htoMT (.mul t₁ t₂)]; exact hT R.cOne
      rw [hev] at hbd
      dsimp only [OrderedSqRing.cInDisk] at hbd
      rw [R.cNorm_neg, R.cNorm_one] at hbd
      exact h4N_strict hbd
  · rintro ⟨T, hT⟩
    have hNprod : R.mul (R.cNorm τ) (R.cNorm τinv) = R.one := by
      rw [← R.cNorm_mul, hinv, R.cNorm_one]
    have hmul_one : R.cMul τinv R.cOne = τinv := by
      dsimp only [OrderedSqRing.cMul, OrderedSqRing.cOne]
      exact Prod.ext (by dsimp only; rw [R.mul_one, R.mul_zero, R.sub_zero])
                     (by dsimp only; rw [R.mul_zero, R.mul_one, R.zero_add])
    cases T with
    | zero =>
      have h := hT R.cOne
      change R.cZero = R.cMul τinv R.cOne at h
      rw [hmul_one] at h
      have h1 : R.cNorm τinv = R.zero := by rw [← h, R.cNorm_zero]
      rw [h1, R.mul_zero] at hNprod
      exact hneg1 (by rw [← hNprod, R.neg_zero]; exact R.P_zero)
    | var =>
      have h := hT R.cOne
      change R.cOne = R.cMul τinv R.cOne at h
      rw [hmul_one] at h
      have h1 : R.cNorm τinv = R.one := by rw [← h, R.cNorm_one]
      rw [h1, R.mul_one] at hNprod
      rw [hNprod, R.mul_one] at h4N
      have hneg1_P : R.P (R.neg R.one) := by
        have hsum := R.P_add h4N R.P_two
        rw [R.one_sub_four_add_two] at hsum; exact hsum
      exact hneg1 hneg1_P
    | mul t₁ t₂ =>
      have hbd := complex_archimedean_half_barrier_nonvar R τ h4N env1 henv1 (invToMagmaTerm t₁) (invToMagmaTerm t₂)
      have hev : evalMagmaTerm star env1 (.mul (invToMagmaTerm t₁) (invToMagmaTerm t₂)) = τinv := by
        change evalMagmaTerm star env1 (invToMagmaTerm (.mul t₁ t₂)) = _
        rw [← htoMT (.mul t₁ t₂), hT R.cOne, hmul_one]
      rw [hev] at hbd
      dsimp only [OrderedSqRing.cInDisk] at hbd
      have h4N2_sub1 : R.P (R.sub (R.mul R.four (R.mul (R.cNorm τ) (R.cNorm τ))) R.one) := by
        have hp := R.P_mul (R.P_cNorm τ) hbd
        rw [R.mul_sub, hNprod, R.mul_comm (R.cNorm τ) (R.mul R.four (R.cNorm τ)),
            R.mul_assoc R.four (R.cNorm τ) (R.cNorm τ)] at hp
        exact hp
      let x := R.cNorm τ
      have h4x_P : R.P (R.mul R.four x) := R.P_mul R.P_four (R.P_cNorm τ)
      have h12x2_P : R.P (R.mul (R.add R.four (R.add R.four R.four)) (R.mul x x)) :=
        R.P_mul (R.P_add R.P_four (R.P_add R.P_four R.P_four)) (R.P_sq x)
      have hgap : R.P (R.sub (R.mul R.four x) (R.mul R.four (R.mul x x))) := by
        have hsum := R.P_add (R.P_mul h4x_P h4N) h12x2_P
        have heq : R.add (R.mul (R.mul R.four x) (R.sub R.one (R.mul R.four x)))
                         (R.mul (R.add R.four (R.add R.four R.four)) (R.mul x x)) =
                   R.sub (R.mul R.four x) (R.mul R.four (R.mul x x)) := by
          rw [R.mul_sub, R.mul_one, R.sub_eq, R.add_assoc]
          have h16 : R.mul (R.mul R.four x) (R.mul R.four x) =
                     R.mul (R.add R.four (R.add R.four (R.add R.four R.four))) (R.mul x x) := by
            have h4x4 : R.mul R.four R.four = R.add R.four (R.add R.four (R.add R.four R.four)) := by
              rw [R.four_mul R.four, R.add_assoc]
            rw [R.mul_assoc R.four x (R.mul R.four x), ← R.mul_assoc x R.four x,
                R.mul_comm x R.four, R.mul_assoc R.four x x, ← R.mul_assoc R.four R.four (R.mul x x), h4x4]
          rw [h16, R.right_distrib, R.neg_add_distrib, R.add_assoc, R.neg_add, R.add_zero, ← R.sub_eq]
        rw [heq] at hsum; exact hsum
      have hcontra := R.P_add hgap h4N2_sub1
      rw [R.sub_add_sub] at hcontra
      exact h4N_strict hcontra

/-- **THEOREM 2.5 (Zero Real Roots of `t⁴ + 6 t² + 1` in EVERY Ordered-Square Ring — ZERO AXIOMS!):**
    In ANY `OrderedSqRing K` with `-1 ∉ P`, the quartic `t⁴ + 6 t² + 1` has **NO ROOTS**!
    Hence the real `PositiveConeRing` obstruction cannot even be invoked for `t⁴ + 6 t² + 1`. -/
theorem totally_complex_quartic_no_real_roots {K : Type} (R : OrderedSqRing K)
    (hneg1 : ¬ R.P (R.neg R.one)) (x : K) :
    let x2 := R.mul x x
    let x4 := R.mul x2 x2
    let six_x2 := R.mul (R.add R.four R.two) x2
    R.add (R.add x4 six_x2) R.one ≠ R.zero := by
  dsimp only
  intro h
  let x2 := R.mul x x
  let x4 := R.mul x2 x2
  let six_x2 := R.mul (R.add R.four R.two) x2
  have hpos : R.P (R.add x4 six_x2) := R.P_add (R.P_sq x2) (R.P_mul (R.P_add R.P_four R.P_two) (R.P_sq x))
  have heq : R.add x4 six_x2 = R.neg R.one := by
    have h1 := congrArg (fun t => R.add t (R.neg R.one)) h
    rw [R.add_assoc, R.add_neg, R.add_zero, R.zero_add] at h1
    exact h1
  rw [heq] at hpos
  exact hneg1 hpos

/-- Exact `OrderedSqRing` structure on `ℤ[√2]` (`Int × Int`), proving `P_sq` constructively! -/
def zSqrt2OrderedSqRing : OrderedSqRing (Int × Int) where
  zero := (0, 0)
  one  := (1, 0)
  add u v := (u.1 + v.1, u.2 + v.2)
  neg u   := (-u.1, -u.2)
  sub u v := (u.1 - v.1, u.2 - v.2)
  mul u v := (u.1 * v.1 + 2 * u.2 * v.2, u.1 * v.2 + u.2 * v.1)
  P u     := quadNonneg 2 u.1 u.2
  P_zero  := zSqrt2Ring.P_zero
  P_one   := zSqrt2Ring.P_one
  P_add   := zSqrt2Ring.P_add
  P_mul   := zSqrt2Ring.P_mul
  P_sq := fun ⟨a, b⟩ => by
    have hsq_nonneg : ∀ z : Int, 0 ≤ z * z := fun z => by
      cases z with
      | ofNat n => exact Int.natCast_nonneg (n * n)
      | negSucc n =>
        change 0 ≤ Int.negSucc n * Int.negSucc n
        rw [Int.negSucc_mul_negSucc]
        exact Int.natCast_nonneg _
    have ha2 : 0 ≤ a * a := hsq_nonneg a
    have hb2 : 0 ≤ b * b := hsq_nonneg b
    have h2b2 : 0 ≤ 2 * b * b := by
      rw [Int.mul_assoc]; exact Int.mul_nonneg (by decide : (0 : Int) ≤ 2) hb2
    have hfst : 0 ≤ a * a + 2 * b * b := Int.add_nonneg ha2 h2b2
    cases Decidable.em (0 ≤ a * b + b * a) with
    | inl hpos => exact Or.inl ⟨hfst, hpos⟩
    | inr hnot =>
      have hneg : a * b + b * a < 0 := Int.not_le.mp hnot
      refine Or.inr (Or.inl ⟨hfst, hneg, ?_⟩)
      have hdiff : (a * a + 2 * b * b) * (a * a + 2 * b * b) - 2 * (a * b + b * a) * (a * b + b * a) =
                   (a * a - 2 * b * b) * (a * a - 2 * b * b) := by
        let A := a * a
        let B := 2 * b * b
        have hab : 2 * (a * b + b * a) * (a * b + b * a) = 4 * (A * B) := by
          have hba : b * a = a * b := Int.mul_comm b a
          have h1 : a * b + b * a = 2 * (a * b) := by
            have h2 : (2 : Int) = 1 + 1 := rfl
            rw [hba, h2, Int.add_mul, Int.one_mul]
          have h42 : (2 : Int) * 2 = 4 := rfl
          have h8 : (2 : Int) * (2 * (a * b)) * (2 * (a * b)) = 4 * ((a * a) * (2 * b * b)) := by
            have hsq : (a * b) * (a * b) = (a * a) * (b * b) := by
              rw [Int.mul_assoc, ← Int.mul_assoc b a b, Int.mul_comm b a, Int.mul_assoc a b b, ← Int.mul_assoc]
            calc 2 * (2 * (a * b)) * (2 * (a * b))
                = (2 * 2) * (a * b) * (2 * (a * b)) := by rw [← Int.mul_assoc 2 2 (a * b)]
              _ = 4 * ((a * b) * (2 * (a * b))) := by rw [h42, Int.mul_assoc]
              _ = 4 * (2 * ((a * b) * (a * b))) := by rw [← Int.mul_assoc (a * b) 2 (a * b), Int.mul_comm (a * b) 2, Int.mul_assoc]
              _ = 4 * (2 * ((a * a) * (b * b))) := by rw [hsq]
              _ = 4 * ((a * a) * (2 * b * b)) := by rw [← Int.mul_assoc 2 (a * a), Int.mul_comm 2 (a * a), Int.mul_assoc (a * a) 2 (b * b), Int.mul_assoc 2 b b]
          rw [h1, h8]
        have hsq_id : (A + B) * (A + B) - 4 * (A * B) = (A - B) * (A - B) := by
          have h4 : (4 : Int) = 2 + 2 := rfl
          have h2 : (2 : Int) = 1 + 1 := rfl
          rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.sub_mul, Int.mul_sub, Int.mul_sub,
              Int.mul_comm B A, h4, Int.add_mul, h2, Int.add_mul, Int.one_mul]
          rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.sub_eq_add_neg,
              Int.neg_add, Int.neg_add, Int.neg_add, Int.neg_neg]
          let X := A * A; let Y := A * B; let Z := B * B
          change X + Y + (Y + Z) + ((-Y + -Y) + (-Y + -Y)) = X + -Y + (-Y + Z)
          rw [Int.add_assoc X Y (Y + Z), ← Int.add_assoc Y Y Z,
              ← Int.add_assoc X (Y + Y) Z, Int.add_assoc (X + (Y + Y)) Z,
              Int.add_comm Z ((-Y + -Y) + (-Y + -Y)),
              ← Int.add_assoc (X + (Y + Y)) ((-Y + -Y) + (-Y + -Y)) Z,
              ← Int.add_assoc (X + (Y + Y)) (-Y + -Y),
              Int.add_assoc X (Y + Y) (-Y + -Y),
              Int.add_assoc Y Y (-Y + -Y), ← Int.add_assoc Y (-Y) (-Y), Int.add_right_neg, Int.zero_add,
              Int.add_right_neg, Int.add_zero,
              Int.add_assoc X (-Y + -Y) Z, Int.add_assoc (-Y) (-Y) Z, ← Int.add_assoc X (-Y) (-Y + Z)]
        rw [hab]; exact hsq_id
      have h0 : 0 ≤ (a * a + 2 * b * b) * (a * a + 2 * b * b) - 2 * (a * b + b * a) * (a * b + b * a) := by
        rw [hdiff]; exact hsq_nonneg _
      exact Int.le_of_sub_nonneg h0
  add_assoc := fun ⟨a1,a2⟩ ⟨b1,b2⟩ ⟨c1,c2⟩ => Prod.ext (Int.add_assoc a1 b1 c1) (Int.add_assoc a2 b2 c2)
  add_comm  := fun ⟨a1,a2⟩ ⟨b1,b2⟩ => Prod.ext (Int.add_comm a1 b1) (Int.add_comm a2 b2)
  add_zero  := fun ⟨a1,a2⟩ => Prod.ext (Int.add_zero a1) (Int.add_zero a2)
  add_neg   := fun ⟨a1,a2⟩ => Prod.ext (Int.add_right_neg a1) (Int.add_right_neg a2)
  sub_eq    := fun _ _ => Prod.ext Int.sub_eq_add_neg Int.sub_eq_add_neg
  mul_assoc := fun ⟨a1,a2⟩ ⟨b1,b2⟩ ⟨c1,c2⟩ => by
    refine Prod.ext ?_ ?_ <;> dsimp only
    · rw [Int.add_mul, Int.mul_add 2 (a1 * b2) (a2 * b1), Int.add_mul, Int.mul_add, Int.mul_add]
      have t1 : a1 * b1 * c1 = a1 * (b1 * c1) := Int.mul_assoc _ _ _
      have t2 : 2 * a2 * b2 * c1 = 2 * a2 * (b2 * c1) := Int.mul_assoc _ _ _
      have t3 : 2 * (a1 * b2) * c2 = a1 * (2 * b2 * c2) := by
        rw [← Int.mul_assoc 2 a1 b2, Int.mul_comm 2 a1, Int.mul_assoc a1 2 b2, Int.mul_assoc a1 (2 * b2) c2]
      have t4 : 2 * (a2 * b1) * c2 = 2 * a2 * (b1 * c2) := by
        rw [← Int.mul_assoc 2 a2 b1, Int.mul_assoc (2 * a2) b1 c2]
      rw [t1, t2, t3, t4]
      rw [Int.add_assoc (a1 * (b1 * c1)) (2 * a2 * (b2 * c1)),
          ← Int.add_assoc (2 * a2 * (b2 * c1)) (a1 * (2 * b2 * c2)),
          Int.add_comm (2 * a2 * (b2 * c1)) (a1 * (2 * b2 * c2)),
          Int.add_assoc (a1 * (2 * b2 * c2)), ← Int.add_assoc (a1 * (b1 * c1)),
          Int.add_comm (2 * a2 * (b2 * c1)) (2 * a2 * (b1 * c2))]
    · rw [Int.add_mul, Int.add_mul, Int.mul_add, Int.mul_add]
      have t1 : a1 * b1 * c2 = a1 * (b1 * c2) := Int.mul_assoc _ _ _
      have t2 : 2 * a2 * b2 * c2 = a2 * (2 * b2 * c2) := by
        rw [Int.mul_comm 2 a2, Int.mul_assoc a2 2 b2, Int.mul_assoc a2 (2 * b2) c2]
      have t3 : a1 * b2 * c1 = a1 * (b2 * c1) := Int.mul_assoc _ _ _
      have t4 : a2 * b1 * c1 = a2 * (b1 * c1) := Int.mul_assoc _ _ _
      rw [t1, t2, t3, t4]
      rw [Int.add_assoc (a1 * (b1 * c2)) (a2 * (2 * b2 * c2)),
          ← Int.add_assoc (a2 * (2 * b2 * c2)) (a1 * (b2 * c1)),
          Int.add_comm (a2 * (2 * b2 * c2)) (a1 * (b2 * c1)),
          Int.add_assoc (a1 * (b2 * c1)), ← Int.add_assoc (a1 * (b1 * c2)),
          Int.add_comm (a2 * (2 * b2 * c2)) (a2 * (b1 * c1))]
  mul_comm := fun ⟨a1,a2⟩ ⟨b1,b2⟩ => Prod.ext
    (by dsimp only; rw [Int.mul_comm a1 b1, Int.mul_assoc 2 a2 b2, Int.mul_comm a2 b2, ← Int.mul_assoc 2 b2 a2])
    (by dsimp only; rw [Int.mul_comm a1 b2, Int.mul_comm a2 b1, Int.add_comm])
  mul_one := fun ⟨a1,a2⟩ => Prod.ext
    (by dsimp only; rw [Int.mul_one, Int.mul_zero, Int.add_zero])
    (by dsimp only; rw [Int.mul_zero, Int.mul_one, Int.zero_add])
  left_distrib := fun ⟨a1,a2⟩ ⟨b1,b2⟩ ⟨c1,c2⟩ => Prod.ext
    (by dsimp only
        rw [Int.mul_add, Int.mul_add]
        rw [Int.add_assoc (a1 * b1) (a1 * c1), ← Int.add_assoc (a1 * c1) (2 * a2 * b2),
            Int.add_comm (a1 * c1) (2 * a2 * b2), Int.add_assoc (2 * a2 * b2),
            ← Int.add_assoc (a1 * b1)])
    (by dsimp only
        rw [Int.mul_add, Int.mul_add]
        rw [Int.add_assoc (a1 * b2) (a1 * c2), ← Int.add_assoc (a1 * c2) (a2 * b1),
            Int.add_comm (a1 * c2) (a2 * b1), Int.add_assoc (a2 * b1),
            ← Int.add_assoc (a1 * b2)])

/-- **THEOREM 2.6 (Totally Complex Quartic `t⁴ + 6t² + 1` Unconditional Obstruction in `ℤ[√2][i]`):**
    1. `t⁴ + 6t² + 1` has **ZERO roots** in ANY `OrderedSqRing` with `-1 ∉ P` (so no real embedding exists!).
    2. Yet in `ℤ[√2][i]` with `τ = (√2 - 1) i` (`τ⁴ + 6τ² + 1 = 0`, `4 N(τ) = 12 - 8√2 < 1` since `121 < 128`),
       the complex magma `a * b := τ (a - b)` **cannot** represent `a - b` by ANY `MagmaTerm 2`,
       nor `-u` or `τ⁻¹ u` by ANY `UnaryInvTerm`! -/
theorem totally_complex_quartic_impossibility :
    let R := zSqrt2OrderedSqRing
    let τ : (Int × Int) × (Int × Int) := ((0, 0), (-1, 1))       -- (√2 - 1) i
    let τinv : (Int × Int) × (Int × Int) := ((0, 0), (-1, -1))   -- -(√2 + 1) i = τ⁻¹
    let τ2 := R.cMul τ τ
    let τ4 := R.cMul τ2 τ2
    let six := R.cAdd (R.cAdd R.cOne R.cOne) (R.cAdd (R.cAdd R.cOne R.cOne) (R.cAdd R.cOne R.cOne))
    (∀ (K : Type) (S : OrderedSqRing K), ¬ S.P (S.neg S.one) →
      ∀ x : K, S.add (S.add (S.mul (S.mul x x) (S.mul x x)) (S.mul (S.add S.four S.two) (S.mul x x))) S.one ≠ S.zero) ∧
    R.cAdd (R.cAdd τ4 (R.cMul six τ2)) R.cOne = R.cZero ∧
    R.cMul τ τinv = R.cOne ∧
    (¬ ∃ T : MagmaTerm 2,
        ∀ x y : (Int × Int) × (Int × Int),
          evalMagmaTerm (fun a b => R.cMul τ (R.cSub a b))
            (fun i => if i.1 = 0 then x else y) T = R.cSub x y) ∧
    (¬ ∃ T : UnaryInvTerm,
        ∀ u : (Int × Int) × (Int × Int),
          evalInv (fun a b => R.cMul τ (R.cSub a b)) R.cZero u T = R.cNeg u) ∧
    (¬ ∃ T : UnaryInvTerm,
        ∀ u : (Int × Int) × (Int × Int),
          evalInv (fun a b => R.cMul τ (R.cSub a b)) R.cZero u T = R.cMul τinv u) := by
  let R := zSqrt2OrderedSqRing
  let τ : (Int × Int) × (Int × Int) := ((0, 0), (-1, 1))
  let τinv : (Int × Int) × (Int × Int) := ((0, 0), (-1, -1))
  have h4N : R.P (R.sub R.one (R.mul R.four (R.cNorm τ))) :=
    Or.inr (Or.inr ⟨by decide, by decide, by decide⟩)
  have h4N_strict : ¬ R.P (R.sub (R.mul R.four (R.cNorm τ)) R.one) := fun h => by
    change quadNonneg 2 11 (-8) at h
    rcases h with ⟨_, hb⟩ | ⟨_, _, hsq⟩ | ⟨ha, _, _⟩
    · exact (by decide : ¬ ((0 : Int) ≤ -8)) hb
    · exact (by decide : ¬ ((2 : Int) * (-8) * (-8) ≤ 11 * 11)) hsq
    · exact (by decide : ¬ ((11 : Int) < 0)) ha
  have hneg1 : ¬ R.P (R.neg R.one) := fun h => by
    change quadNonneg 2 (-1) 0 at h
    rcases h with ⟨ha, _⟩ | ⟨ha, _, _⟩ | ⟨_, _, hsq⟩
    · exact (by decide : ¬ ((0 : Int) ≤ -1)) ha
    · exact (by decide : ¬ ((0 : Int) ≤ -1)) ha
    · exact (by decide : ¬ ((-1 : Int) * (-1) ≤ 2 * 0 * 0)) hsq
  have hinv : R.cMul τ τinv = R.cOne := rfl
  have ⟨hNoNeg, hNoInv⟩ := complex_archimedean_no_neg_or_inv R τ τinv h4N h4N_strict hneg1 hinv
  exact ⟨fun _ S hS x => totally_complex_quartic_no_real_roots S hS x,
         rfl, hinv,
         complex_archimedean_no_subtraction R τ h4N hneg1,
         hNoNeg, hNoInv⟩

/-!
================================================================================
SECTION 2.2: THE EXACT SEPARATION THEOREM — RESCUING `ℤ[√2]` AND `ℤ[φ²]`
             UNDER `a * b = A a - b` (STEPPING OFF `A + B = 0`)
================================================================================
-/

/-- A 1-variable pure magma term `T(w)` built solely from `w` and `*`. -/
inductive SingleVarTerm where
  | var : SingleVarTerm
  | mul : SingleVarTerm → SingleVarTerm → SingleVarTerm

/-- Evaluate a `SingleVarTerm` in any magma `(α, star)` at element `w`. -/
def evalSingleVar {α : Type} (star : α → α → α) (w : α) : SingleVarTerm → α
  | .var       => w
  | .mul t₁ t₂ => star (evalSingleVar star w t₁) (evalSingleVar star w t₂)

/-- Linear coefficient polynomial `P_T(t) ∈ ℤ[t]` of `T(w)` on `a * b = t·a - b + c`:
    `P_var = 1`, `P_{t₁ * t₂} = t · P_{t₁} - P_{t₂}`. -/
def affineZeroPoly : SingleVarTerm → ZPoly
  | .var       => [1]
  | .mul t₁ t₂ => zpolySub (zpolyMulX (affineZeroPoly t₁)) (affineZeroPoly t₂)

/-- Shift coefficient polynomial `K_T(t) ∈ ℤ[t]` of `T(w)` on `a * b = t·a - b + c`:
    `K_var = 0`, `K_{t₁ * t₂} = t · K_{t₁} - K_{t₂} + 1`. -/
def affineShiftPoly : SingleVarTerm → ZPoly
  | .var       => []
  | .mul t₁ t₂ => zpolyAdd (zpolySub (zpolyMulX (affineShiftPoly t₁)) (affineShiftPoly t₂)) [1]

/-- Polynomial `Q_T(t) ∈ ℤ[t]` realized by `T : UnaryInvTerm` on `a * b = A a - b` with `e = 0`:
    `Q_zero = 0`, `Q_var = 1`, `Q_{t₁ * t₂} = t · Q_{t₁} - Q_{t₂}`. -/
def affineInvPoly : UnaryInvTerm → ZPoly
  | .zero      => []
  | .var       => [1]
  | .mul t₁ t₂ => zpolySub (zpolyMulX (affineInvPoly t₁)) (affineInvPoly t₂)

private theorem evalSingleVar_affine {α : Type} (G : AbGroup α) {A : α → α}
    (hA : IsAddEndo G A) (c : α) {star : α → α → α}
    (hStar : ∀ a b : α, star a b = G.add (G.sub (A a) b) c) (w : α) :
    ∀ T : SingleVarTerm,
      evalSingleVar star w T = G.add (evalPoly G A (affineZeroPoly T) w)
                                     (evalPoly G A (affineShiftPoly T) c)
  | .var => by
    change w = G.add (G.add (zsmul G 1 w) G.zero) G.zero
    rw [zsmul_one_eq, G.add_zero, G.add_zero]
  | .mul t₁ t₂ => by
    change star (evalSingleVar star w t₁) (evalSingleVar star w t₂) = _
    rw [hStar, evalSingleVar_affine G hA c hStar w t₁, evalSingleVar_affine G hA c hStar w t₂]
    change G.add (G.sub (A (G.add (evalPoly G A (affineZeroPoly t₁) w) (evalPoly G A (affineShiftPoly t₁) c)))
                        (G.add (evalPoly G A (affineZeroPoly t₂) w) (evalPoly G A (affineShiftPoly t₂) c))) c =
           G.add (evalPoly G A (zpolySub (zpolyMulX (affineZeroPoly t₁)) (affineZeroPoly t₂)) w)
                 (evalPoly G A (zpolyAdd (zpolySub (zpolyMulX (affineShiftPoly t₁)) (affineShiftPoly t₂)) [1]) c)
    rw [hA, evalPoly_sub, evalPoly_mulX, evalPoly_add, evalPoly_sub, evalPoly_mulX,
        evalPoly_comm_A G hA (affineZeroPoly t₁), evalPoly_comm_A G hA (affineShiftPoly t₁)]
    have hc1 : evalPoly G A [1] c = c := by change G.add (zsmul G 1 c) G.zero = c; rw [zsmul_one_eq, G.add_zero]
    rw [hc1, G.sub_eq, G.sub_eq, G.sub_eq, G.neg_add_distrib]
    let p1 := evalPoly G A (affineZeroPoly t₁) (A w)
    let k1 := evalPoly G A (affineShiftPoly t₁) (A c)
    let p2 := evalPoly G A (affineZeroPoly t₂) w
    let k2 := evalPoly G A (affineShiftPoly t₂) c
    change G.add (G.add (G.add p1 k1) (G.add (G.neg p2) (G.neg k2))) c =
           G.add (G.add p1 (G.neg p2)) (G.add (G.add k1 (G.neg k2)) c)
    rw [G.add_assoc p1 k1, ← G.add_assoc k1 (G.neg p2), G.add_comm k1 (G.neg p2),
        G.add_assoc (G.neg p2), ← G.add_assoc p1 (G.neg p2), G.add_assoc]

/-- **UNIVERSAL AFFINE ZERO-SHIFT IDENTITY (ZERO AXIOMS!):**
    For EVERY `T : SingleVarTerm`, EVERY Abelian group `G`, EVERY additive `A : α → α`, and EVERY `x : α`:
    `(2 - A) K_T(A) x + P_T(A) x = x`!
    Consequence: whenever `P_T(A) = 0`, `e := T(w)` is AUTOMATICALLY constant AND idempotent (`e * e = e`)! -/
theorem affine_zero_shift_identity {α : Type} (G : AbGroup α) {A : α → α} (hA : IsAddEndo G A) :
    ∀ (T : SingleVarTerm) (x : α),
      G.add (evalPoly G A [2, -1] (evalPoly G A (affineShiftPoly T) x))
            (evalPoly G A (affineZeroPoly T) x) = x
  | .var, x => by
    change G.add (evalPoly G A [2, -1] G.zero) (G.add (zsmul G 1 x) G.zero) = x
    rw [evalPoly_zero_arg G hA, zsmul_one_eq, G.add_zero, G.zero_add]
  | .mul t₁ t₂, x => by
    have ih₁ := affine_zero_shift_identity G hA t₁ (A x)
    have ih₂ := affine_zero_shift_identity G hA t₂ x
    have h2mA_endo : IsAddEndo G (evalPoly G A [2, -1]) := evalPoly_map_add G hA [2, -1]
    have h2mA_comm : ∀ y, evalPoly G A [2, -1] (A y) = A (evalPoly G A [2, -1] y) := fun y =>
      (evalPoly_comm_A G hA [2, -1] y).symm
    change G.add (evalPoly G A [2, -1] (evalPoly G A (zpolyAdd (zpolySub (zpolyMulX (affineShiftPoly t₁)) (affineShiftPoly t₂)) [1]) x))
                 (evalPoly G A (zpolySub (zpolyMulX (affineZeroPoly t₁)) (affineZeroPoly t₂)) x) = x
    rw [evalPoly_add, evalPoly_sub, evalPoly_mulX, evalPoly_sub, evalPoly_mulX]
    have hx1 : evalPoly G A [1] x = x := by change G.add (zsmul G 1 x) G.zero = x; rw [zsmul_one_eq, G.add_zero]
    rw [hx1, h2mA_endo, h2mA_endo.map_sub]
    let u1 := evalPoly G A [2, -1] (evalPoly G A (affineShiftPoly t₁) (A x))
    let u2 := evalPoly G A [2, -1] (evalPoly G A (affineShiftPoly t₂) x)
    let p1 := evalPoly G A (affineZeroPoly t₁) (A x)
    let p2 := evalPoly G A (affineZeroPoly t₂) x
    have hu1 : G.add u1 p1 = A x := ih₁
    have hu2 : G.add u2 p2 = x := ih₂
    have h2x : evalPoly G A [2, -1] x = G.sub (G.add x x) (A x) := by
      change G.add (zsmul G 2 x) (G.add (zsmul G (-1) (A x)) G.zero) = G.sub (G.add x x) (A x)
      rw [zsmul_neg_one_eq, G.add_zero]
      change G.add (G.add x (G.add x G.zero)) (G.neg (A x)) = G.sub (G.add x x) (A x)
      rw [G.add_zero, G.sub_eq]
    change G.add (G.add (G.sub u1 u2) (evalPoly G A [2, -1] x)) (G.sub p1 p2) = x
    rw [h2x, G.sub_eq u1 u2, G.sub_eq p1 p2, G.sub_eq (G.add x x) (A x)]
    rw [G.add_assoc (G.add u1 (G.neg u2)), G.add_comm (G.add (G.add x x) (G.neg (A x))) (G.add p1 (G.neg p2)),
        ← G.add_assoc (G.add u1 (G.neg u2)) (G.add p1 (G.neg p2)),
        G.add_assoc u1 (G.neg u2), ← G.add_assoc (G.neg u2) p1 (G.neg p2),
        G.add_comm (G.neg u2) p1, G.add_assoc p1 (G.neg u2) (G.neg p2),
        ← G.add_assoc u1 p1, hu1, ← G.neg_add_distrib u2 p2, hu2]
    rw [G.add_assoc (A x) (G.neg x), G.add_comm (G.neg x) (G.add (G.add x x) (G.neg (A x))),
        ← G.add_assoc (A x), G.add_comm (G.add x x) (G.neg (A x)),
        ← G.add_assoc (A x) (G.neg (A x)), G.add_neg, G.zero_add,
        G.add_assoc x x (G.neg x), G.add_neg, G.add_zero]

private theorem evalInv_affine_eq_evalPoly {α : Type} (G : AbGroup α) {A : α → α}
    (hA : IsAddEndo G A) {star : α → α → α} (hStar : ∀ a b : α, star a b = G.sub (A a) b)
    (u : α) :
    ∀ T : UnaryInvTerm, evalInv star G.zero u T = evalPoly G A (affineInvPoly T) u
  | .zero => rfl
  | .var => by change u = G.add (zsmul G 1 u) G.zero; rw [zsmul_one_eq, G.add_zero]
  | .mul t₁ t₂ => by
    change star (evalInv star G.zero u t₁) (evalInv star G.zero u t₂) =
           evalPoly G A (zpolySub (zpolyMulX (affineInvPoly t₁)) (affineInvPoly t₂)) u
    rw [hStar, evalInv_affine_eq_evalPoly G hA hStar u t₁, evalInv_affine_eq_evalPoly G hA hStar u t₂,
        evalPoly_sub, evalPoly_mulX, evalPoly_comm_A G hA (affineInvPoly t₁)]

private theorem evalPoly_affine_shift {α : Type} (G : AbGroup α) {A R : α → α}
    (hA : IsAddEndo G A) (r₀ : α) (hR : ∀ u, R u = G.add (A u) r₀) :
    ∀ (P : ZPoly) (x : α), evalPoly G R P x = G.add (evalPoly G A P x) (evalPoly G R P G.zero)
  | [], _ => (G.add_zero G.zero).symm
  | c :: cs, x => by
    change G.add (zsmul G c x) (evalPoly G R cs (R x)) =
           G.add (G.add (zsmul G c x) (evalPoly G A cs (A x)))
                 (G.add (zsmul G c G.zero) (evalPoly G R cs (R G.zero)))
    rw [zsmul_zero, G.zero_add, evalPoly_affine_shift G hA r₀ hR cs (R x),
        evalPoly_affine_shift G hA r₀ hR cs (R G.zero),
        hR x, hR G.zero, hA.map_zero, G.zero_add, evalPoly_map_add G hA cs (A x) r₀,
        G.add_assoc (evalPoly G A cs (A x)) (evalPoly G A cs r₀),
        G.add_assoc (zsmul G c x) (evalPoly G A cs (A x))]

/-- Folded defect list for `AffineUnitSingleAxiom zeroT invT extraRels` (for `a * b = A a - b`). -/
def affineUnitDefect {α : Type} (zeroT : SingleVarTerm) (invT : UnaryInvTerm)
    (extraRels : List ZPoly) (star : α → α → α) (w : α) : Defect α :=
  let e := evalSingleVar star w zeroT
  let R : α → α := fun u => star u e
  let L : α → α := fun v => star e v
  let op : α → α → α := fun a b => star (evalInv star e a invT) b
  let z₀ := op w w
  let dBilin : Defect α :=
    { ι := α × α
      P := fun ab => op (star ab.1 ab.2) (op (R ab.1) (op z₀ (L ab.2)))
      Q := fun _  => op (star e e) (op (R e) (op z₀ (L e)))
      s := (e, e), hs := rfl }
  let dAddR : Defect α :=
    { ι := α × α
      P := fun ab => op (R (op ab.1 ab.2)) (R ab.1)
      Q := fun ab => op (R (op ab.2 ab.2)) (R ab.2)
      s := (w, w), hs := rfl }
  let dAddL : Defect α :=
    { ι := α × α
      P := fun ab => op (L (op ab.1 ab.2)) (L ab.1)
      Q := fun ab => op (L (op ab.2 ab.2)) (L ab.2)
      s := (w, w), hs := rfl }
  let dBneg : Defect α :=
    { ι := α
      P := fun a => op (L a) (op z₀ a)
      Q := fun _ => op (L z₀) (op z₀ z₀)
      s := z₀, hs := rfl }
  let dZeroPoly : Defect α :=
    { ι := α
      P := fun a => magmaEvalPoly op z₀ R (affineZeroPoly zeroT) a
      Q := fun _ => magmaEvalPoly op z₀ R (affineZeroPoly zeroT) z₀
      s := z₀, hs := rfl }
  let dExtras : List (Defect α) := extraRels.map fun p =>
    { ι := α
      P := fun a => magmaEvalPoly op z₀ R p a
      Q := fun _ => magmaEvalPoly op z₀ R p z₀
      s := z₀, hs := rfl }
  foldDefects op w ([dBilin, dAddR, dAddL, dBneg, dZeroPoly] ++ dExtras)

/-- **THE UNIVERSAL AFFINE-UNIT SINGLE PURE-MAGMA IDENTITY (`a * b = A a - b`):** -/
def AffineUnitSingleAxiom (zeroT : SingleVarTerm) (invT : UnaryInvTerm)
    (extraRels : List ZPoly) {α : Type} (star : α → α → α) : Prop :=
  ∀ w : α,
    let e := evalSingleVar star w zeroT
    let op : α → α → α := fun a b => star (evalInv star e a invT) b
    let D := affineUnitDefect zeroT invT extraRels star w
    MasterAbelianFusionLaw op D.P D.Q

/-- **THEOREM 2.7 (Universal Affine-Unit Single-Axiom Realization for `a * b = A a - b`):**
    For EVERY `zeroT : SingleVarTerm`, EVERY `invT : UnaryInvTerm`, EVERY `extraRels : List ZPoly`,
    and EVERY nonempty set `α`:
    `AffineUnitSingleAxiom zeroT invT extraRels star` holds **if and only if** there exist
    `G : AbGroup α` and an additive endomorphism `A : α → α` with `star a b = A a - b`,
    `P_{zeroT}(A) = 0`, `A · Q_{invT}(A) = I`, and all `extraRels` vanishing! -/
theorem affine_unit_universal_realization {α : Type} (w₀ : α)
    (zeroT : SingleVarTerm) (invT : UnaryInvTerm) (extraRels : List ZPoly) (star : α → α → α) :
    AffineUnitSingleAxiom zeroT invT extraRels star ↔
    ∃ (G : AbGroup α) (A : α → α),
      IsAddEndo G A ∧
      (∀ a b : α, star a b = G.sub (A a) b) ∧
      (∀ x : α, evalPoly G A (affineZeroPoly zeroT) x = G.zero) ∧
      (∀ x : α, A (evalPoly G A (affineInvPoly invT) x) = x) ∧
      (∀ P ∈ extraRels, ∀ x : α, evalPoly G A P x = G.zero) := by
  constructor
  · intro hAx
    let e := evalSingleVar star w₀ zeroT
    let R : α → α := fun u => star u e
    let L : α → α := fun v => star e v
    let op : α → α → α := fun a b => star (evalInv star e a invT) b
    let D := affineUnitDefect zeroT invT extraRels star w₀
    have ⟨hT, hDef⟩ := (master_abelian_fusion op D.P D.Q D.s D.hs).mp (hAx w₀)
    let G := tarskiToAbGroup op w₀ hT
    let z₀ : α := op w₀ w₀
    have hz0 : z₀ = G.zero := rfl
    have hAll := (foldDefects_iff G w₀ _).mp hDef
    have hBilin : ∀ a b : α, G.sub (star a b) (G.add (R a) (L b)) = G.sub (star e e) (G.add (R e) (L e)) := by
      have hm := hAll _ (List.Mem.head _)
      intro a b
      have h := hm (a, b)
      change G.sub (star a b) (G.sub (R a) (G.sub G.zero (L b))) =
             G.sub (star e e) (G.sub (R e) (G.sub G.zero (L e))) at h
      rw [G.zero_sub, G.sub_neg, G.zero_sub, G.sub_neg] at h; exact h
    have hAddR : ∀ a b : α, G.sub (R (G.sub a b)) (R a) = G.sub (R (G.sub b b)) (R b) := by
      have hm := hAll _ (List.Mem.tail _ (List.Mem.head _))
      intro a b; exact hm (a, b)
    have hAddL : ∀ a b : α, G.sub (L (G.sub a b)) (L a) = G.sub (L (G.sub b b)) (L b) := by
      have hm := hAll _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
      intro a b; exact hm (a, b)
    have hBnegRaw : ∀ a : α, G.sub (L a) (G.sub G.zero a) = G.sub (L G.zero) (G.sub G.zero G.zero) := by
      have hm := hAll _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))
      exact hm
    have hZeroPolyRaw : ∀ a : α, magmaEvalPoly op z₀ R (affineZeroPoly zeroT) a =
                                 magmaEvalPoly op z₀ R (affineZeroPoly zeroT) z₀ := by
      have hm := hAll _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))
      exact hm
    let A₀ : α → α := fun u => G.sub (R u) (R G.zero)
    let B₀ : α → α := fun v => G.sub (L v) (L G.zero)
    have hA₀ : IsAddEndo G A₀ := isAddEndo_of_sub_def G R hAddR
    have hB₀ : IsAddEndo G B₀ := isAddEndo_of_sub_def G L hAddL
    have hR_eq : ∀ u : α, R u = G.add (A₀ u) (R G.zero) := fun u => (G.sub_add_cancel (R u) (R G.zero)).symm
    have hL_eq : ∀ v : α, L v = G.add (B₀ v) (L G.zero) := fun v => (G.sub_add_cancel (L v) (L G.zero)).symm
    have hB0_neg : ∀ x : α, B₀ x = G.neg x := fun x => by
      have h := hBnegRaw x
      rw [G.zero_sub, G.sub_self, G.sub_zero, hL_eq x, G.sub_neg, G.add_comm (B₀ x) (L G.zero), G.add_assoc] at h
      have h2 : G.add (L G.zero) (G.add (B₀ x) x) = G.add (L G.zero) G.zero := by rw [G.add_zero]; exact h
      have h3 : G.add (B₀ x) x = G.zero := G.add_left_cancel h2
      have h4 := congrArg (fun t => G.add t (G.neg x)) h3
      rw [G.add_assoc, G.add_neg, G.add_zero, G.zero_add] at h4; exact h4
    let k := G.sub (star e e) (G.add (R e) (L e))
    let c := G.add (G.add (R G.zero) (L G.zero)) k
    have hStarAff : ∀ a b : α, star a b = G.add (G.sub (A₀ a) b) c := fun a b => by
      have h1 := congrArg (fun t => G.add t (G.add (R a) (L b))) (hBilin a b)
      rw [G.sub_add_cancel, G.add_comm k] at h1
      rw [h1, hR_eq a, hL_eq b, hB0_neg b]
      rw [G.add_assoc (A₀ a) (R G.zero), ← G.add_assoc (R G.zero) (G.neg b),
          G.add_comm (R G.zero) (G.neg b), G.add_assoc (G.neg b) (R G.zero),
          ← G.add_assoc (A₀ a) (G.neg b), G.add_assoc (G.add (A₀ a) (G.neg b)), ← G.sub_eq]
    have hZeroPoly : ∀ x : α, evalPoly G A₀ (affineZeroPoly zeroT) x = G.zero := fun x => by
      have h := hZeroPolyRaw x
      rw [magmaEvalPoly_eq_evalPoly G (op := op) (fun _ _ => rfl) hz0 (fun _ => rfl),
          magmaEvalPoly_eq_evalPoly G (op := op) (fun _ _ => rfl) hz0 (fun _ => rfl), hz0] at h
      rw [evalPoly_affine_shift G hA₀ (R G.zero) hR_eq] at h
      have h2 : G.add (evalPoly G A₀ (affineZeroPoly zeroT) x) (evalPoly G R (affineZeroPoly zeroT) G.zero) =
                G.add G.zero (evalPoly G R (affineZeroPoly zeroT) G.zero) := by
        rw [G.zero_add]; exact h
      exact G.add_right_cancel h2
    -- Universal Zero-Shift Identity forces `star e e = e` AUTOMATICALLY!
    have he_eq : e = evalPoly G A₀ (affineShiftPoly zeroT) c := by
      dsimp only [e]
      rw [evalSingleVar_affine G hA₀ c hStarAff w₀ zeroT, hZeroPoly w₀, G.zero_add]
    have he_idemp : star e e = e := by
      have hid := affine_zero_shift_identity G hA₀ zeroT c
      rw [hZeroPoly c, G.add_zero, ← he_eq] at hid
      -- `evalPoly G A₀ [2, -1] e = c`, i.e. `2e - A₀ e = c`, hence `A₀ e - e + c = e`!
      have h2e : evalPoly G A₀ [2, -1] e = G.sub (G.add e e) (A₀ e) := by
        change G.add (zsmul G 2 e) (G.add (zsmul G (-1) (A₀ e)) G.zero) = G.sub (G.add e e) (A₀ e)
        rw [zsmul_neg_one_eq, G.add_zero]
        change G.add (G.add e (G.add e G.zero)) (G.neg (A₀ e)) = G.sub (G.add e e) (A₀ e)
        rw [G.add_zero, G.sub_eq]
      rw [h2e] at hid
      rw [hStarAff e e, ← hid, G.sub_eq, G.sub_eq,
          G.add_assoc (A₀ e) (G.neg e), G.add_comm (G.neg e) (G.add (G.add e e) (G.neg (A₀ e))),
          ← G.add_assoc (A₀ e), G.add_comm (G.add e e) (G.neg (A₀ e)),
          ← G.add_assoc (A₀ e) (G.neg (A₀ e)), G.add_neg, G.zero_add,
          G.add_assoc e e (G.neg e), G.add_neg, G.add_zero]
    -- 1-line collapse `e = G.zero` via `evalInv_idemp`!
    have he_zero : e = G.zero := by
      have h1 : op e e = G.zero := G.sub_self e
      have h2 : op e e = e := by
        change star (evalInv star e e invT) e = e
        rw [evalInv_idemp star e he_idemp invT, he_idemp]
      rw [← h2, h1]
    have hR0 : R G.zero = G.zero := by change star G.zero e = G.zero; rw [← he_zero, he_idemp]
    have hc0 : c = G.zero := by
      have h := hStarAff G.zero G.zero
      rw [hA₀.map_zero, G.sub_self, G.zero_add] at h
      rw [← h, ← he_zero, he_idemp]
    have hRe : ∀ u, R u = A₀ u := fun u => by rw [hR_eq u, hR0, G.add_zero]
    have hStarLin : ∀ a b, star a b = G.sub (A₀ a) b := fun a b => by
      rw [hStarAff a b, hc0, G.add_zero]
    -- Free extraction of `A₀ · Q_{invT}(A₀) = I` from `op x G.zero = x`!
    have hAInv : ∀ x : α, A₀ (evalPoly G A₀ (affineInvPoly invT) x) = x := fun x => by
      have h := G.sub_zero x
      change star (evalInv star e x invT) G.zero = x at h
      rw [he_zero, hStarLin, G.sub_zero, evalInv_affine_eq_evalPoly G hA₀ hStarLin x invT] at h
      exact h
    have hExtras : ∀ P ∈ extraRels, ∀ x : α, evalPoly G A₀ P x = G.zero := fun P hP x => by
      have hm := hAll _ (lmem_append_right [_, _, _, _, _] (lmem_map_of_mem _ hP))
      have h := hm x
      change magmaEvalPoly op z₀ R P x = magmaEvalPoly op z₀ R P z₀ at h
      rw [magmaEvalPoly_eq_evalPoly G (op := op) (fun _ _ => rfl) hz0 hRe P x,
          magmaEvalPoly_eq_evalPoly G (op := op) (fun _ _ => rfl) hz0 hRe P z₀,
          hz0, evalPoly_zero_arg G hA₀ P] at h
      exact h
    exact ⟨G, A₀, hA₀, hStarLin, hZeroPoly, hAInv, hExtras⟩
  · rintro ⟨G, A, hA, hStar, hZeroPoly, hAInv, hExtras⟩
    intro w
    have hStar0 : ∀ a b, star a b = G.add (G.sub (A a) b) G.zero := fun a b => by rw [hStar, G.add_zero]
    let e := evalSingleVar star w zeroT
    have he0 : e = G.zero := by
      dsimp only [e]
      rw [evalSingleVar_affine G hA G.zero hStar0 w zeroT, hZeroPoly w, evalPoly_zero_arg G hA, G.add_zero]
    let R : α → α := fun u => star u e
    let L : α → α := fun v => star e v
    have hRe : ∀ u, R u = A u := fun u => by change star u e = A u; rw [he0, hStar, G.sub_zero]
    have hLe : ∀ v, L v = G.neg v := fun v => by
      change star e v = G.neg v; rw [he0, hStar, hA.map_zero, G.zero_sub]
    let op : α → α → α := fun a b => star (evalInv star e a invT) b
    have hop : ∀ a b : α, op a b = G.sub a b := fun a b => by
      change star (evalInv star e a invT) b = G.sub a b
      rw [he0, hStar, evalInv_affine_eq_evalPoly G hA hStar a invT, hAInv a]
    have hT : TarskiLaw op := tarskiLaw_congr (fun a b => (hop a b).symm) (abGroup_to_tarski G)
    let D := affineUnitDefect zeroT invT extraRels star w
    refine (master_abelian_fusion op D.P D.Q D.s D.hs).mpr ⟨hT, ?_⟩
    have hz0 : op w w = G.zero := by rw [hop, G.sub_self]
    refine (foldDefects_iff (tarskiToAbGroup op w hT) w _).mpr ?_
    intro d hd
    cases hd with
    | head =>
      rintro ⟨a, b⟩
      change op (star a b) (op (R a) (op (op w w) (L b))) =
             op (star e e) (op (R e) (op (op w w) (L e)))
      simp only [hop, G.zero_sub, G.sub_neg, hRe, hLe, hStar, ← G.sub_eq, G.sub_self]
    | tail _ hd =>
      cases hd with
      | head =>
        rintro ⟨a, b⟩
        change op (R (op a b)) (R a) = op (R (op b b)) (R b)
        simp only [hop, hRe, hA.map_sub, G.sub_self, hA.map_zero, G.zero_sub]
        rw [G.sub_eq, G.sub_eq, G.add_comm (A a), G.add_assoc, G.add_neg, G.add_zero]
      | tail _ hd =>
        cases hd with
        | head =>
          rintro ⟨a, b⟩
          change op (L (op a b)) (L a) = op (L (op b b)) (L b)
          simp only [hop, hLe, G.sub_self, G.neg_zero, G.zero_sub, G.neg_neg]
          rw [G.sub_eq a b, G.neg_add_distrib, G.neg_neg, G.sub_eq, G.neg_neg,
              G.add_comm (G.neg a) b, G.add_assoc, G.neg_add, G.add_zero]
        | tail _ hd =>
          cases hd with
          | head =>
            intro a
            change op (L a) (op (op w w) a) = op (L (op w w)) (op (op w w) (op w w))
            simp only [hop, hLe, G.zero_sub, G.sub_self, G.neg_zero]
          | tail _ hd =>
            cases hd with
            | head =>
              intro a
              change magmaEvalPoly op (op w w) R (affineZeroPoly zeroT) a =
                     magmaEvalPoly op (op w w) R (affineZeroPoly zeroT) (op w w)
              rw [magmaEvalPoly_eq_evalPoly G (op := op) hop hz0 hRe _ a,
                  magmaEvalPoly_eq_evalPoly G (op := op) hop hz0 hRe _ (op w w),
                  hz0, hZeroPoly a, evalPoly_zero_arg G hA]
            | tail _ hd =>
              obtain ⟨p, hp, rfl⟩ := lmem_of_mem_map _ hd
              intro a
              change magmaEvalPoly op (op w w) R p a = magmaEvalPoly op (op w w) R p (op w w)
              rw [magmaEvalPoly_eq_evalPoly G (op := op) hop hz0 hRe p a,
                  magmaEvalPoly_eq_evalPoly G (op := op) hop hz0 hRe p (op w w),
                  hz0, hExtras p hp a, evalPoly_zero_arg G hA]

/-! #### Explicit Characteristic-0 Rescues of Silver `ℤ[√2]` and `ℤ[φ²]` (Zero Extra Relations!) -/

/-- Silver `ℤ[√2]` zero term `w * ((w * w) * w)` realizing `-(t² - 2t - 1)`. -/
def silverZeroT : SingleVarTerm := .mul .var (.mul (.mul .var .var) .var)

/-- Silver `ℤ[√2]` inversion term `a * ((a * a) * (a * a))` realizing `-t² + 3t - 1 ≡ t - 2 = (1+√2)⁻¹`. -/
def silverInvT : UnaryInvTerm := .mul .var (.mul (.mul .var .var) (.mul .var .var))

/-- Golden-Square `ℤ[φ²]` zero term `w * ((w * w) * (w * w))` realizing `-(t² - 3t + 1)`. -/
def goldenSqZeroT : SingleVarTerm := .mul .var (.mul (.mul .var .var) (.mul .var .var))

/-- Golden-Square `ℤ[φ²]` inversion term `a * (((a * a) * a) * (a * ((e * a) * a)))`
    realizing `-t³ + t² + 4t + 1 ≡ 3 - t = φ⁻²`. -/
def goldenSqInvT : UnaryInvTerm :=
  .mul .var (.mul (.mul (.mul .var .var) .var) (.mul .var (.mul (.mul .zero .var) .var)))

private def abIntPair : AbGroup (Int × Int) where
  zero := (0, 0)
  add u v := (u.1 + v.1, u.2 + v.2)
  neg u := (-u.1, -u.2)
  sub u v := (u.1 - v.1, u.2 - v.2)
  add_assoc := fun ⟨a1,a2⟩ ⟨b1,b2⟩ ⟨c1,c2⟩ => Prod.ext (Int.add_assoc a1 b1 c1) (Int.add_assoc a2 b2 c2)
  add_comm  := fun ⟨a1,a2⟩ ⟨b1,b2⟩ => Prod.ext (Int.add_comm a1 b1) (Int.add_comm a2 b2)
  add_zero  := fun ⟨a1,a2⟩ => Prod.ext (Int.add_zero a1) (Int.add_zero a2)
  zero_add  := fun ⟨a1,a2⟩ => Prod.ext (Int.zero_add a1) (Int.zero_add a2)
  add_neg   := fun ⟨a1,a2⟩ => Prod.ext (Int.add_right_neg a1) (Int.add_right_neg a2)
  sub_eq    := fun _ _ => Prod.ext Int.sub_eq_add_neg Int.sub_eq_add_neg

/-- Canonical affine-unit magma on `ℤ[√2]`: `a * b = (1 + √2) a - b`. -/
def silverAffineA (u : Int × Int) : Int × Int := (u.1 + 2 * u.2, u.1 + u.2)
def silverAffineStar (u v : Int × Int) : Int × Int := abIntPair.sub (silverAffineA u) v

/-- Canonical affine-unit magma on `ℤ[φ²]`: `a * b = φ² a - b`, where `φ²(a, b) = (3a - b, a)`
    in the basis `{1, φ⁻²}` (`φ⁴ - 3φ² + 1 = 0`). -/
def goldenSqAffineA (u : Int × Int) : Int × Int := (3 * u.1 - u.2, u.1)
def goldenSqAffineStar (u v : Int × Int) : Int × Int := abIntPair.sub (goldenSqAffineA u) v

/-- **THEOREM 2.8 (Characteristic-0 Single-Axiom Rescue of Silver `ℤ[√2]` — `extraRels = []`!):** -/
theorem silver_ZSqrt2_char0_rescue :
    AffineUnitSingleAxiom silverZeroT silverInvT [] silverAffineStar ∧
    (∀ u : Int × Int, silverAffineA (silverAffineA u) =
      abIntPair.add (abIntPair.add (silverAffineA u) (silverAffineA u)) u) ∧
    (∃ a b : Int × Int, silverAffineStar a b ≠ silverAffineStar b a) ∧
    (∃ f : Nat → Int × Int, ∀ j k : Nat, f j = f k → j = k) := by
  have hA : IsAddEndo abIntPair silverAffineA := fun ⟨a1, b1⟩ ⟨a2, b2⟩ => by
    refine Prod.ext ?_ ?_ <;> dsimp only [abIntPair, silverAffineA]
    · rw [Int.mul_add, Int.add_assoc a1 a2, ← Int.add_assoc a2 (2 * b1), Int.add_comm a2 (2 * b1),
          Int.add_assoc (2 * b1), ← Int.add_assoc a1 (2 * b1)]
    · rw [Int.add_assoc a1 a2, ← Int.add_assoc a2 b1, Int.add_comm a2 b1,
          Int.add_assoc b1, ← Int.add_assoc a1 b1]
  have hA2 : ∀ u : Int × Int, silverAffineA (silverAffineA u) =
      abIntPair.add (abIntPair.add (silverAffineA u) (silverAffineA u)) u := fun ⟨a, b⟩ => by
    have h2 : (2 : Int) = 1 + 1 := rfl
    refine Prod.ext ?_ ?_ <;> dsimp only [abIntPair, silverAffineA]
    · rw [Int.mul_add 2 a b, h2, Int.add_mul 1 1 a, Int.one_mul, ← h2]
      rw [Int.add_assoc (a + 2 * b) (a + 2 * b) a, Int.add_comm (a + 2 * b) a,
          Int.add_assoc a a (2 * b)]
    · rw [h2, Int.add_mul 1 1 b, Int.one_mul]
      rw [Int.add_assoc a (b + b) (a + b), ← Int.add_assoc (b + b) a b,
          Int.add_comm (b + b) a, Int.add_assoc a (b + b) b, ← Int.add_assoc a a,
          Int.add_assoc (a + b) (a + b) b, ← Int.add_assoc (a + a) (b + b) b,
          ← Int.add_assoc (a + b) (a + b) b]
      congr 1
      rw [Int.add_assoc a b (a + b), ← Int.add_assoc b a b, Int.add_comm b a,
          Int.add_assoc a b b, ← Int.add_assoc a a (b + b)]
  have hP0 : ∀ u : Int × Int, evalPoly abIntPair silverAffineA (affineZeroPoly silverZeroT) u = abIntPair.zero := by
    have hpoly : affineZeroPoly silverZeroT = [1, 2, -1] := rfl
    intro u
    rw [hpoly]
    change abIntPair.add (zsmul abIntPair 1 u)
           (abIntPair.add (zsmul abIntPair 2 (silverAffineA u))
             (abIntPair.add (zsmul abIntPair (-1) (silverAffineA (silverAffineA u))) abIntPair.zero)) = abIntPair.zero
    rw [zsmul_one_eq, zsmul_neg_one_eq, abIntPair.add_zero]
    change abIntPair.add u (abIntPair.add (abIntPair.add (silverAffineA u) (abIntPair.add (silverAffineA u) abIntPair.zero))
                                          (abIntPair.neg (silverAffineA (silverAffineA u)))) = abIntPair.zero
    rw [abIntPair.add_zero, hA2 u, ← abIntPair.add_assoc u, abIntPair.add_comm u, abIntPair.add_neg]
  have hQinv : ∀ u : Int × Int, silverAffineA (evalPoly abIntPair silverAffineA (affineInvPoly silverInvT) u) = u := by
    have hfac : zpolySub (zpolyMulX (affineInvPoly silverInvT)) [1] =
                zpolyMul [-1, 1] (affineZeroPoly silverZeroT) := rfl
    intro u
    have h1 := congrArg (fun p => evalPoly abIntPair silverAffineA p u) hfac
    rw [evalPoly_sub, evalPoly_mulX, ← evalPoly_comm_A abIntPair hA, evalPoly_mul abIntPair hA, hP0 u,
        evalPoly_zero_arg abIntPair hA] at h1
    have hu1 : evalPoly abIntPair silverAffineA [1] u = u := by
      change abIntPair.add (zsmul abIntPair 1 u) abIntPair.zero = u; rw [zsmul_one_eq, abIntPair.add_zero]
    rw [hu1] at h1
    exact eq_of_sub_eq_zero abIntPair h1
  refine ⟨?_, hA2, ?_, ?_⟩
  · apply (affine_unit_universal_realization abIntPair.zero silverZeroT silverInvT [] silverAffineStar).mpr
    exact ⟨abIntPair, silverAffineA, hA, fun _ _ => rfl, hP0, hQinv, fun _ h => nomatch h⟩
  · exact ⟨(1, 0), (0, 0), by decide⟩
  · exact ⟨fun k => (Int.ofNat k, 0), fun j k h => Int.ofNat.inj (congrArg Prod.fst h)⟩

/-- **THEOREM 2.9 (Characteristic-0 Single-Axiom Rescue of `ℤ[φ²]` — `extraRels = []`!):** -/
theorem goldenSq_ZPhi2_char0_rescue :
    AffineUnitSingleAxiom goldenSqZeroT goldenSqInvT [] goldenSqAffineStar ∧
    (∀ u : Int × Int, goldenSqAffineA (goldenSqAffineA u) =
      abIntPair.sub (abIntPair.add (goldenSqAffineA u) (abIntPair.add (goldenSqAffineA u) (goldenSqAffineA u))) u) ∧
    (∃ a b : Int × Int, goldenSqAffineStar a b ≠ goldenSqAffineStar b a) ∧
    (∃ f : Nat → Int × Int, ∀ j k : Nat, f j = f k → j = k) := by
  have hA : IsAddEndo abIntPair goldenSqAffineA := fun ⟨a1, b1⟩ ⟨a2, b2⟩ => by
    refine Prod.ext ?_ rfl
    dsimp only [abIntPair, goldenSqAffineA]
    rw [Int.mul_add, Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.neg_add]
    rw [Int.add_assoc (3 * a1) (3 * a2), ← Int.add_assoc (3 * a2) (-b1), Int.add_comm (3 * a2) (-b1),
        Int.add_assoc (-b1), ← Int.add_assoc (3 * a1)]
  have hA2 : ∀ u : Int × Int, goldenSqAffineA (goldenSqAffineA u) =
      abIntPair.sub (abIntPair.add (goldenSqAffineA u) (abIntPair.add (goldenSqAffineA u) (goldenSqAffineA u))) u :=
    fun ⟨a, b⟩ => by
      have h3 : ∀ z : Int, 3 * z = z + (z + z) := fun z => by
        have h3eq : (3 : Int) = 1 + (1 + 1) := rfl
        rw [h3eq, Int.add_mul, Int.add_mul, Int.one_mul]
      refine Prod.ext ?_ ?_ <;> dsimp only [abIntPair, goldenSqAffineA]
      · rw [h3 (3 * a - b)]
      · rw [h3 a]
  have hP0 : ∀ u : Int × Int, evalPoly abIntPair goldenSqAffineA (affineZeroPoly goldenSqZeroT) u = abIntPair.zero := by
    have hpoly : affineZeroPoly goldenSqZeroT = [-1, 3, -1] := rfl
    intro u
    rw [hpoly]
    change abIntPair.add (zsmul abIntPair (-1) u)
           (abIntPair.add (zsmul abIntPair 3 (goldenSqAffineA u))
             (abIntPair.add (zsmul abIntPair (-1) (goldenSqAffineA (goldenSqAffineA u))) abIntPair.zero)) = abIntPair.zero
    rw [zsmul_neg_one_eq, zsmul_neg_one_eq, abIntPair.add_zero]
    change abIntPair.add (abIntPair.neg u)
           (abIntPair.add (abIntPair.add (goldenSqAffineA u)
                            (abIntPair.add (goldenSqAffineA u) (abIntPair.add (goldenSqAffineA u) abIntPair.zero)))
                          (abIntPair.neg (goldenSqAffineA (goldenSqAffineA u)))) = abIntPair.zero
    rw [abIntPair.add_zero, hA2 u, abIntPair.sub_eq, abIntPair.neg_add_distrib, abIntPair.neg_neg,
        abIntPair.add_comm (abIntPair.neg _) u, ← abIntPair.add_assoc,
        abIntPair.add_comm (abIntPair.neg u) _, ← abIntPair.add_assoc,
        abIntPair.add_assoc _ (abIntPair.neg u) u, abIntPair.neg_add, abIntPair.add_zero, abIntPair.add_neg]
  have hQinv : ∀ u : Int × Int,
      goldenSqAffineA (evalPoly abIntPair goldenSqAffineA (affineInvPoly goldenSqInvT) u) = u := by
    have hfac : zpolySub (zpolyMulX (affineInvPoly goldenSqInvT)) [1] =
                zpolyMul [1, 2, 1] (affineZeroPoly goldenSqZeroT) := rfl
    intro u
    have h1 := congrArg (fun p => evalPoly abIntPair goldenSqAffineA p u) hfac
    rw [evalPoly_sub, evalPoly_mulX, ← evalPoly_comm_A abIntPair hA, evalPoly_mul abIntPair hA, hP0 u,
        evalPoly_zero_arg abIntPair hA] at h1
    have hu1 : evalPoly abIntPair goldenSqAffineA [1] u = u := by
      change abIntPair.add (zsmul abIntPair 1 u) abIntPair.zero = u; rw [zsmul_one_eq, abIntPair.add_zero]
    rw [hu1] at h1
    exact eq_of_sub_eq_zero abIntPair h1
  refine ⟨?_, hA2, ?_, ?_⟩
  · apply (affine_unit_universal_realization abIntPair.zero goldenSqZeroT goldenSqInvT [] goldenSqAffineStar).mpr
    exact ⟨abIntPair, goldenSqAffineA, hA, fun _ _ => rfl, hP0, hQinv, fun _ h => nomatch h⟩
  · exact ⟨(1, 0), (0, 0), by decide⟩
  · exact ⟨fun k => (Int.ofNat k, 0), fun j k h => Int.ofNat.inj (congrArg Prod.fst h)⟩

/-- **THEOREM 2.10 (THE EXACT SEPARATION THEOREM — DIFFERENCE MAGMA vs. AFFINE-UNIT MAGMA):**
    For BOTH real quadratic rings obstructed under `a * b = τ(a - b)` — Silver `ℤ[√2]` (`t² - 2t - 1`)
    and `ℤ[φ²]` (`t² - 3t + 1`):
    1. Under `a * b = τ(a - b)` (`A + B = 0`), subtraction, negation, and inversion are ALL
       **unconditionally impossible** by any magma term of any depth (`BeyondTorsionAndCommutativity`);
    2. Stepping off `A + B = 0` to `a * b = A a - b` (`B = -I`), BOTH rings are **single-axiom
       realizable in characteristic 0 with ZERO extra relations** (`extraRels = []`)! -/
theorem difference_vs_affine_separation :
    -- (1) Difference magma `τ(a - b)` obstruction on `ℤ[√2]` and `ℤ[φ²]`
    (¬ ∃ T : MagmaTerm 2,
        ∀ x y : Int × Int,
          evalMagmaTerm (fun a b => zSqrt2Ring.mul (1, -1) (zSqrt2Ring.sub a b))
            (fun i => if i.1 = 0 then x else y) T = zSqrt2Ring.sub x y) ∧
    (¬ ∃ T : MagmaTerm 2,
        ∀ x y : Int × Int,
          evalMagmaTerm (fun a b => zPhiRing.mul (2, -1) (zPhiRing.sub a b))
            (fun i => if i.1 = 0 then x else y) T = zPhiRing.sub x y) ∧
    -- (2) Affine-unit magma `A a - b` char-0 single-axiom rescue of BOTH `ℤ[√2]` and `ℤ[φ²]`!
    AffineUnitSingleAxiom silverZeroT silverInvT [] silverAffineStar ∧
    AffineUnitSingleAxiom goldenSqZeroT goldenSqInvT [] goldenSqAffineStar :=
  ⟨silver_ZSqrt2_impossibility.2.2.1,
   goldenSq_ZPhi2_impossibility.2.2.1,
   silver_ZSqrt2_char0_rescue.1,
   goldenSq_ZPhi2_char0_rescue.1⟩

/-!
================================================================================
## PART III — COMPLETE AXIOM PURITY AUDIT (100% OF ALL 82 PUBLIC THEOREMS)
================================================================================
-/

/-- info: 'UniversalMatrixAndPhaseTransition.origin_idemp_automatic_linearity' does not depend on any axioms -/
#guard_msgs in #print axioms origin_idemp_automatic_linearity
/-- info: 'UniversalMatrixAndPhaseTransition.magmaIso_refl' does not depend on any axioms -/
#guard_msgs in #print axioms magmaIso_refl
/-- info: 'UniversalMatrixAndPhaseTransition.magmaIso_symm' does not depend on any axioms -/
#guard_msgs in #print axioms magmaIso_symm
/-- info: 'UniversalMatrixAndPhaseTransition.magmaIso_trans' does not depend on any axioms -/
#guard_msgs in #print axioms magmaIso_trans
/-- info: 'UniversalMatrixAndPhaseTransition.FinField.zero_add' does not depend on any axioms -/
#guard_msgs in #print axioms FinField.zero_add
/-- info: 'UniversalMatrixAndPhaseTransition.FinField.neg_add' does not depend on any axioms -/
#guard_msgs in #print axioms FinField.neg_add
/-- info: 'UniversalMatrixAndPhaseTransition.FinField.one_mul' does not depend on any axioms -/
#guard_msgs in #print axioms FinField.one_mul
/-- info: 'UniversalMatrixAndPhaseTransition.FinField.zero_mul' does not depend on any axioms -/
#guard_msgs in #print axioms FinField.zero_mul
/-- info: 'UniversalMatrixAndPhaseTransition.FinField.right_distrib' does not depend on any axioms -/
#guard_msgs in #print axioms FinField.right_distrib
/-- info: 'UniversalMatrixAndPhaseTransition.FinField.sub_eq_zero_iff' does not depend on any axioms -/
#guard_msgs in #print axioms FinField.sub_eq_zero_iff
/-- info: 'UniversalMatrixAndPhaseTransition.FinField.q_pos' does not depend on any axioms -/
#guard_msgs in #print axioms FinField.q_pos
/-- info: 'UniversalMatrixAndPhaseTransition.FinVecSpace.smul_neg_scalar' does not depend on any axioms -/
#guard_msgs in #print axioms FinVecSpace.smul_neg_scalar
/-- info: 'UniversalMatrixAndPhaseTransition.FinVecSpace.smul_sub_scalar' does not depend on any axioms -/
#guard_msgs in #print axioms FinVecSpace.smul_sub_scalar
/-- info: 'UniversalMatrixAndPhaseTransition.FinVecSpace.smul_zero_vec' does not depend on any axioms -/
#guard_msgs in #print axioms FinVecSpace.smul_zero_vec
/-- info: 'UniversalMatrixAndPhaseTransition.FinVecSpace.smul_neg_vec' does not depend on any axioms -/
#guard_msgs in #print axioms FinVecSpace.smul_neg_vec
/-- info: 'UniversalMatrixAndPhaseTransition.FinVecSpace.smul_sub_vec' does not depend on any axioms -/
#guard_msgs in #print axioms FinVecSpace.smul_sub_vec
/-- info: 'UniversalMatrixAndPhaseTransition.vecSpace_canonical' depends on axioms: [propext] -/
#guard_msgs in #print axioms vecSpace_canonical
/-- info: 'UniversalMatrixAndPhaseTransition.finField_vec_iso_and_card' depends on axioms: [propext] -/
#guard_msgs in #print axioms finField_vec_iso_and_card
/-- info: 'UniversalMatrixAndPhaseTransition.finVecSpace_of_prime_exp' depends on axioms: [propext] -/
#guard_msgs in #print axioms finVecSpace_of_prime_exp
/-- info: 'UniversalMatrixAndPhaseTransition.m2_F2_quasigroup_no_constant_term' depends on axioms: [propext] -/
#guard_msgs in #print axioms m2_F2_quasigroup_no_constant_term
/-- info: 'UniversalMatrixAndPhaseTransition.m2Z_universal_single_axiom_realization' depends on axioms: [propext] -/
#guard_msgs in #print axioms m2Z_universal_single_axiom_realization
/-- info: 'UniversalMatrixAndPhaseTransition.m2Z_matrix_units_from_AB' does not depend on any axioms -/
#guard_msgs in #print axioms m2Z_matrix_units_from_AB
/-- info: 'UniversalMatrixAndPhaseTransition.m2Z_char0_noncomm_nonmedial' depends on axioms: [propext] -/
#guard_msgs in #print axioms m2Z_char0_noncomm_nonmedial
/-- info: 'UniversalMatrixAndPhaseTransition.m2_F2_order4_noncomm_nonmedial' depends on axioms: [propext] -/
#guard_msgs in #print axioms m2_F2_order4_noncomm_nonmedial
/-- info: 'UniversalMatrixAndPhaseTransition.mnZ_universal_single_axiom_realization' depends on axioms: [propext] -/
#guard_msgs in #print axioms mnZ_universal_single_axiom_realization
/-- info: 'UniversalMatrixAndPhaseTransition.mnZ_matrix_units_from_AB' depends on axioms: [propext] -/
#guard_msgs in #print axioms mnZ_matrix_units_from_AB
/-- info: 'UniversalMatrixAndPhaseTransition.all_MnZ_char0_witness' depends on axioms: [propext] -/
#guard_msgs in #print axioms all_MnZ_char0_witness
/-- info: 'UniversalMatrixAndPhaseTransition.morita_Mn_FinField_iso_and_card' depends on axioms: [propext] -/
#guard_msgs in #print axioms morita_Mn_FinField_iso_and_card
/-- info: 'UniversalMatrixAndPhaseTransition.canonMn_satisfies_AllMn_Fp' depends on axioms: [propext] -/
#guard_msgs in #print axioms canonMn_satisfies_AllMn_Fp
/-- info: 'UniversalMatrixAndPhaseTransition.all_Mn_Fp_exact_spectrum_and_categorical' depends on axioms: [propext] -/
#guard_msgs in #print axioms all_Mn_Fp_exact_spectrum_and_categorical
/-- info: 'UniversalMatrixAndPhaseTransition.m2Unit_universal_realization' depends on axioms: [propext] -/
#guard_msgs in #print axioms m2Unit_universal_realization
/-- info: 'UniversalMatrixAndPhaseTransition.m2Unit_matrix_units_from_AB' depends on axioms: [propext] -/
#guard_msgs in #print axioms m2Unit_matrix_units_from_AB
/-- info: 'UniversalMatrixAndPhaseTransition.mnUnit_universal_realization' depends on axioms: [propext] -/
#guard_msgs in #print axioms mnUnit_universal_realization
/-- info: 'UniversalMatrixAndPhaseTransition.mnUnit_matrix_units_from_AB' depends on axioms: [propext] -/
#guard_msgs in #print axioms mnUnit_matrix_units_from_AB
/-- info: 'UniversalMatrixAndPhaseTransition.canonMnTheta_satisfies_AllMnFq' depends on axioms: [propext] -/
#guard_msgs in #print axioms canonMnTheta_satisfies_AllMnFq
/-- info: 'UniversalMatrixAndPhaseTransition.artin_wedderburn_exact_spectrum_and_categorical' depends on axioms: [propext] -/
#guard_msgs in #print axioms artin_wedderburn_exact_spectrum_and_categorical
/-- info: 'UniversalMatrixAndPhaseTransition.m2_F4_exact_spectrum_and_categorical' depends on axioms: [propext] -/
#guard_msgs in #print axioms m2_F4_exact_spectrum_and_categorical
/-- info: 'UniversalMatrixAndPhaseTransition.m3_F4_exact_spectrum_and_categorical' depends on axioms: [propext] -/
#guard_msgs in #print axioms m3_F4_exact_spectrum_and_categorical
/-- info: 'UniversalMatrixAndPhaseTransition.m2_F9_exact_spectrum_and_categorical' depends on axioms: [propext] -/
#guard_msgs in #print axioms m2_F9_exact_spectrum_and_categorical
/-- info: 'UniversalMatrixAndPhaseTransition.m3_ZSqrt2_char0_single_axiom_realization' depends on axioms: [propext] -/
#guard_msgs in #print axioms m3_ZSqrt2_char0_single_axiom_realization
/-- info: 'UniversalMatrixAndPhaseTransition.OrderedSqRing.zero_add' does not depend on any axioms -/
#guard_msgs in #print axioms OrderedSqRing.zero_add
/-- info: 'UniversalMatrixAndPhaseTransition.OrderedSqRing.neg_add' does not depend on any axioms -/
#guard_msgs in #print axioms OrderedSqRing.neg_add
/-- info: 'UniversalMatrixAndPhaseTransition.OrderedSqRing.one_mul' does not depend on any axioms -/
#guard_msgs in #print axioms OrderedSqRing.one_mul
/-- info: 'UniversalMatrixAndPhaseTransition.OrderedSqRing.right_distrib' does not depend on any axioms -/
#guard_msgs in #print axioms OrderedSqRing.right_distrib
/-- info: 'UniversalMatrixAndPhaseTransition.OrderedSqRing.add_left_cancel' does not depend on any axioms -/
#guard_msgs in #print axioms OrderedSqRing.add_left_cancel
/-- info: 'UniversalMatrixAndPhaseTransition.OrderedSqRing.mul_zero' does not depend on any axioms -/
#guard_msgs in #print axioms OrderedSqRing.mul_zero
/-- info: 'UniversalMatrixAndPhaseTransition.OrderedSqRing.zero_mul' does not depend on any axioms -/
#guard_msgs in #print axioms OrderedSqRing.zero_mul
/-- info: 'UniversalMatrixAndPhaseTransition.OrderedSqRing.neg_zero' does not depend on any axioms -/
#guard_msgs in #print axioms OrderedSqRing.neg_zero
/-- info: 'UniversalMatrixAndPhaseTransition.OrderedSqRing.neg_neg' does not depend on any axioms -/
#guard_msgs in #print axioms OrderedSqRing.neg_neg
/-- info: 'UniversalMatrixAndPhaseTransition.OrderedSqRing.neg_add_distrib' does not depend on any axioms -/
#guard_msgs in #print axioms OrderedSqRing.neg_add_distrib
/-- info: 'UniversalMatrixAndPhaseTransition.OrderedSqRing.mul_neg' does not depend on any axioms -/
#guard_msgs in #print axioms OrderedSqRing.mul_neg
/-- info: 'UniversalMatrixAndPhaseTransition.OrderedSqRing.neg_mul' does not depend on any axioms -/
#guard_msgs in #print axioms OrderedSqRing.neg_mul
/-- info: 'UniversalMatrixAndPhaseTransition.OrderedSqRing.neg_mul_neg' does not depend on any axioms -/
#guard_msgs in #print axioms OrderedSqRing.neg_mul_neg
/-- info: 'UniversalMatrixAndPhaseTransition.OrderedSqRing.mul_sub' does not depend on any axioms -/
#guard_msgs in #print axioms OrderedSqRing.mul_sub
/-- info: 'UniversalMatrixAndPhaseTransition.OrderedSqRing.sub_mul' does not depend on any axioms -/
#guard_msgs in #print axioms OrderedSqRing.sub_mul
/-- info: 'UniversalMatrixAndPhaseTransition.OrderedSqRing.sub_self' does not depend on any axioms -/
#guard_msgs in #print axioms OrderedSqRing.sub_self
/-- info: 'UniversalMatrixAndPhaseTransition.OrderedSqRing.sub_zero' does not depend on any axioms -/
#guard_msgs in #print axioms OrderedSqRing.sub_zero
/-- info: 'UniversalMatrixAndPhaseTransition.OrderedSqRing.add4_swap' does not depend on any axioms -/
#guard_msgs in #print axioms OrderedSqRing.add4_swap
/-- info: 'UniversalMatrixAndPhaseTransition.OrderedSqRing.sub_add_sub' does not depend on any axioms -/
#guard_msgs in #print axioms OrderedSqRing.sub_add_sub
/-- info: 'UniversalMatrixAndPhaseTransition.OrderedSqRing.P_two' does not depend on any axioms -/
#guard_msgs in #print axioms OrderedSqRing.P_two
/-- info: 'UniversalMatrixAndPhaseTransition.OrderedSqRing.P_four' does not depend on any axioms -/
#guard_msgs in #print axioms OrderedSqRing.P_four
/-- info: 'UniversalMatrixAndPhaseTransition.OrderedSqRing.two_mul' does not depend on any axioms -/
#guard_msgs in #print axioms OrderedSqRing.two_mul
/-- info: 'UniversalMatrixAndPhaseTransition.OrderedSqRing.four_mul' does not depend on any axioms -/
#guard_msgs in #print axioms OrderedSqRing.four_mul
/-- info: 'UniversalMatrixAndPhaseTransition.OrderedSqRing.one_sub_four_add_two' does not depend on any axioms -/
#guard_msgs in #print axioms OrderedSqRing.one_sub_four_add_two
/-- info: 'UniversalMatrixAndPhaseTransition.OrderedSqRing.P_cNorm' does not depend on any axioms -/
#guard_msgs in #print axioms OrderedSqRing.P_cNorm
/-- info: 'UniversalMatrixAndPhaseTransition.OrderedSqRing.cNorm_zero' does not depend on any axioms -/
#guard_msgs in #print axioms OrderedSqRing.cNorm_zero
/-- info: 'UniversalMatrixAndPhaseTransition.OrderedSqRing.cNorm_one' does not depend on any axioms -/
#guard_msgs in #print axioms OrderedSqRing.cNorm_one
/-- info: 'UniversalMatrixAndPhaseTransition.OrderedSqRing.cNorm_neg' does not depend on any axioms -/
#guard_msgs in #print axioms OrderedSqRing.cNorm_neg
/-- info: 'UniversalMatrixAndPhaseTransition.OrderedSqRing.cNorm_mul' does not depend on any axioms -/
#guard_msgs in #print axioms OrderedSqRing.cNorm_mul
/-- info: 'UniversalMatrixAndPhaseTransition.OrderedSqRing.cNorm_parallelogram' does not depend on any axioms -/
#guard_msgs in #print axioms OrderedSqRing.cNorm_parallelogram
/-- info: 'UniversalMatrixAndPhaseTransition.OrderedSqRing.cSub_norm_le_four' does not depend on any axioms -/
#guard_msgs in #print axioms OrderedSqRing.cSub_norm_le_four
/-- info: 'UniversalMatrixAndPhaseTransition.complex_archimedean_half_barrier' does not depend on any axioms -/
#guard_msgs in #print axioms complex_archimedean_half_barrier
/-- info: 'UniversalMatrixAndPhaseTransition.complex_archimedean_half_barrier_nonvar' does not depend on any axioms -/
#guard_msgs in #print axioms complex_archimedean_half_barrier_nonvar
/-- info: 'UniversalMatrixAndPhaseTransition.complex_archimedean_no_subtraction' does not depend on any axioms -/
#guard_msgs in #print axioms complex_archimedean_no_subtraction
/-- info: 'UniversalMatrixAndPhaseTransition.complex_archimedean_no_neg_or_inv' does not depend on any axioms -/
#guard_msgs in #print axioms complex_archimedean_no_neg_or_inv
/-- info: 'UniversalMatrixAndPhaseTransition.totally_complex_quartic_no_real_roots' does not depend on any axioms -/
#guard_msgs in #print axioms totally_complex_quartic_no_real_roots
/-- info: 'UniversalMatrixAndPhaseTransition.totally_complex_quartic_impossibility' depends on axioms: [propext] -/
#guard_msgs in #print axioms totally_complex_quartic_impossibility
/-- info: 'UniversalMatrixAndPhaseTransition.affine_zero_shift_identity' depends on axioms: [propext] -/
#guard_msgs in #print axioms affine_zero_shift_identity
/-- info: 'UniversalMatrixAndPhaseTransition.affine_unit_universal_realization' depends on axioms: [propext] -/
#guard_msgs in #print axioms affine_unit_universal_realization
/-- info: 'UniversalMatrixAndPhaseTransition.silver_ZSqrt2_char0_rescue' depends on axioms: [propext] -/
#guard_msgs in #print axioms silver_ZSqrt2_char0_rescue
/-- info: 'UniversalMatrixAndPhaseTransition.goldenSq_ZPhi2_char0_rescue' depends on axioms: [propext] -/
#guard_msgs in #print axioms goldenSq_ZPhi2_char0_rescue
/-- info: 'UniversalMatrixAndPhaseTransition.difference_vs_affine_separation' depends on axioms: [propext] -/
#guard_msgs in #print axioms difference_vs_affine_separation

end UniversalMatrixAndPhaseTransition

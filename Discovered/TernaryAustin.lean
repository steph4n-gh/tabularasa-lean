/-!
# TabulaRasa v3 — Finite-vs-Infinite (Austin) Separation & Spectrum-Gap Theorems

100% standalone, **zero-Mathlib, zero-`sorry`, zero-`native_decide`** Lean 4 proofs of
finite-vs-infinite (Austin) separation laws, spectrum-gap models, and parity obstructions.
*Literature context:* Binary finite-trivial / infinite-nontrivial laws originate with
Austin (1966) and Kisielewicz (1997), and were systematically studied at order $\le 4$ and
order $5$ in Tao et al.'s Equational Theories Project (ETP, arXiv:2512.07087) and
Zhao et al. (arXiv:2609.05690).

1. **The Unique 2-Op Ternary Austin Law (modulo $S_3$):**
   `t x y (t x z x) = z`
   - Across all 117 $S_3$-equivalence classes of 2-op absorption laws (203 restricted-growth
     tuples across all variable counts $\le 6$, kernel-certified in `Discovered.TernaryLowerBounds`,
     with compound=compound balanced laws ruled out by `two_sided_app_app_impossible_idempotent`),
     this is the unique 2-op ternary class with no non-trivial finite models and an infinite model.
   - `ternary_2op_austin_finite_trivial`: every finite model (`Fin n`) satisfies `∀ a b, a = b`.
   - `ternary_2op_austin_infinite_model`: explicit 2-line infinite model on `Nat`.

2. **Two 3-Op Ternary Austin Laws (`[336]` and `[589]`):**
   - `[336]`: `t x (t x x y) (t x x z) = y` — fixed-coordinate independent of the 2-op law
     (while swapping slots `(1 2)` makes it a direct substitution instance of 2-op Austin;
     certified in `ternary_3op_336_from_2op_swap12`).
   - `[589]`: `t x y (t x z (t x x x)) = z` — with explicit witness of fixed-coordinate
     independence from the 2-op Austin law.

3. **Cyclic 3-Op Ternary Austin Law (`T796`):**
   `t x y (t y z (t z x x)) = z`
   - Non-overlapping 1-rule cyclic ternary law with zero trivial sub-projections.
   - `ternary_3op_T796_cyclic_austin_finite_trivial`: 12-line zero-axiom proof via Mal'cev left
     (`t a b b = a`) distilled from TabulaRasa completion.
   - `ternary_3op_T796_cyclic_austin_infinite_model`: unconditional infinite model on `TerNF`
     (zero subtypes, zero quotients) + witness of independence from the 2-op Austin law.

4. **Cyclotomic Spectrum-Gap Ternary Law (`T1054` — Order-9 $\mathbb{F}_9$ & Order-17 Prime Models):**
   `t x y (t y z (t z x y)) = z`
   - Differs from `T796` by a single leaf (`y` vs `x`). External Z3 finds no finite models at
     orders 2–5 (orders 6–8 remain open), while the affine equation $c^4 = -1$ ($8 \mid q - 1$)
     admits a verified **order-9** model over $\mathbb{F}_9$ (`ternary_3op_T1054_order9_model`)
     and a verified smallest **prime** cyclic model `10x + 6y + 2z (mod 17)` on `Fin 17`
     (`ternary_3op_T1054_order17_model`), both zero-axiom.

5. **Universal Odd-Operator Parity Obstruction (`even_op_parity_obstruction`):**
   - `tParity2(a,b,c) = (a + b + c + 1) mod 2` satisfies every parity-balanced identity valid
     in `tMin2(a,b,c) = (a + b + c) mod 2` (including every even-op single axiom `L = x` for
     Mal'cev, Minority, Abelian Heaps, and Non-Abelian Heaps), while violating `t x x x = x`.

6. **Order-5 Binary Magma Austin Law (`[6446]` = ETP `E20034`):**
   `op (op x x) (op (op y (op z z)) y) = z`
   - Known order-5 Austin law previously published as ETP `E20034` (ETP order-5 Austin catalog;
     Zhao et al., arXiv:2609.05690; see also Kisielewicz 1997).
   - Non-overlapping 1-rule rewrite system; formalized here via a zero-axiom finite-triviality
     proof (`binary_order5_6446_austin_finite_trivial`) and an independent, zero-Mathlib,
     unconditional normal-form tree model `BinNF` (zero subtypes, zero quotients).

7. **Order-5 Non-Commutative Quasigroup Law (`[6165]` = ETP `E19391`):**
   `op (op x y) (op (op y z) (op x x)) = z`
   - Universally implies idempotence, right-involutivity, and bijectivity of all left and right
     translations (quasigroup property; plus left-distributivity and mediality where synthesized),
     with zero axioms. External Z3 reports no models of orders 2–4 (so models of order $\le 4$
     are vacuously trivial/commutative), while `4x + 2y (mod 5)` gives a verified non-commutative
     order-5 model.

Every public theorem in this file is enforced at compile time via `#guard_msgs in #print axioms`:
zero axioms on all finite-triviality proofs, finite models, universal algebraic laws, and parity
theorems; core `[propext]` only on the 5 decidable infinite-model proofs (zero `Classical.choice`,
zero `Quot.sound`, zero `sorry`, zero `native_decide`).
-/

namespace TabulaRasa.Discovered.TernaryAustin

/-! ### Axiom-Free `ite` Lemmas & Constructive Pigeonhole Principle on `Fin n` -/

private theorem ite_pos {α : Sort u} {c : Prop} [d : Decidable c] {a b : α} (h : c) :
    (if c then a else b) = a := by
  cases d with
  | isTrue _   => rfl
  | isFalse hc => exact absurd h hc

private theorem ite_neg {α : Sort u} {c : Prop} [d : Decidable c] {a b : α} (h : ¬ c) :
    (if c then a else b) = b := by
  cases d with
  | isTrue hc => exact absurd hc h
  | isFalse _ => rfl

private def finSwap {n : Nat} (a b x : Fin n) : Fin n :=
  if x = a then b else if x = b then a else x

private theorem finSwap_involutive {n : Nat} (a b x : Fin n) :
    finSwap a b (finSwap a b x) = x := by
  unfold finSwap
  by_cases hxa : x = a
  · rw [ite_pos hxa]
    by_cases hba : b = a
    · rw [ite_pos hba]
      exact hba.trans hxa.symm
    · rw [ite_neg hba, ite_pos rfl]
      exact hxa.symm
  · rw [ite_neg hxa]
    by_cases hxb : x = b
    · rw [ite_pos hxb, ite_pos rfl]
      exact hxb.symm
    · rw [ite_neg hxb, ite_neg hxa, ite_neg hxb]

private theorem finSwap_inj {n : Nat} (a b x y : Fin n) (h : finSwap a b x = finSwap a b y) :
    x = y := by
  have h1 := congrArg (finSwap a b) h
  rw [finSwap_involutive, finSwap_involutive] at h1
  exact h1

private theorem finSwap_left {n : Nat} (a b : Fin n) : finSwap a b a = b := by
  unfold finSwap
  exact ite_pos rfl

/-- Every injective endofunction `f : Fin n → Fin n` is surjective (zero axioms!). -/
theorem fin_injective_surjective {n : Nat} {f : Fin n → Fin n}
    (hinj : ∀ a b : Fin n, f a = f b → a = b) :
    ∀ y : Fin n, ∃ x : Fin n, f x = y := by
  induction n with
  | zero =>
    intro y
    exact y.elim0
  | succ m ih =>
    intro y
    let last : Fin (m + 1) := ⟨m, Nat.lt_succ_self m⟩
    let fl := f last
    let f' : Fin (m + 1) → Fin (m + 1) := fun x => finSwap fl last (f x)
    have hf'_inj : ∀ a b : Fin (m + 1), f' a = f' b → a = b := fun a b hab =>
      hinj a b (finSwap_inj fl last (f a) (f b) hab)
    have hf'_last : f' last = last := finSwap_left fl last
    have hlt : ∀ x : Fin m, (f' ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩).val < m := by
      intro x
      have hne : f' ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩ ≠ last := by
        intro heq
        have hEqIdx := hf'_inj ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩ last (heq.trans hf'_last.symm)
        have hval : x.val = m := congrArg Fin.val hEqIdx
        exact Nat.ne_of_lt x.isLt hval
      have hvalNe : (f' ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩).val ≠ m := fun hv => hne (Fin.ext hv)
      have hle : (f' ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩).val ≤ m :=
        Nat.le_of_lt_succ (f' ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩).isLt
      exact Nat.lt_of_le_of_ne hle hvalNe
    let g : Fin m → Fin m := fun x => ⟨(f' ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩).val, hlt x⟩
    have hg_inj : ∀ a b : Fin m, g a = g b → a = b := by
      intro a b hab
      have hval : (g a).val = (g b).val := congrArg Fin.val hab
      have heq : (⟨a.val, Nat.lt_succ_of_lt a.isLt⟩ : Fin (m + 1)) =
          ⟨b.val, Nat.lt_succ_of_lt b.isLt⟩ :=
        hf'_inj ⟨a.val, Nat.lt_succ_of_lt a.isLt⟩ ⟨b.val, Nat.lt_succ_of_lt b.isLt⟩ (Fin.ext hval)
      have hval2 : a.val = b.val := congrArg (fun k : Fin (m + 1) => k.val) heq
      exact Fin.ext hval2
    let y' := finSwap fl last y
    by_cases hyLast : y' = last
    · refine ⟨last, ?_⟩
      exact finSwap_inj fl last (f last) y (hf'_last.trans hyLast.symm)
    · have hyValLt : y'.val < m := by
        have hvalNe : y'.val ≠ m := fun hv => hyLast (Fin.ext hv)
        exact Nat.lt_of_le_of_ne (Nat.le_of_lt_succ y'.isLt) hvalNe
      obtain ⟨x0, hx0⟩ := ih hg_inj ⟨y'.val, hyValLt⟩
      refine ⟨⟨x0.val, Nat.lt_succ_of_lt x0.isLt⟩, ?_⟩
      have hval : (g x0).val = y'.val := congrArg Fin.val hx0
      exact finSwap_inj fl last (f ⟨x0.val, Nat.lt_succ_of_lt x0.isLt⟩) y (Fin.ext hval)

/-! ### 1. The Unique 2-Op Ternary Austin Law (mod $S_3$): `t x y (t x z x) = z` -/

/-- Every finite model of `t x y (t x z x) = z` has at most one element. -/
theorem ternary_2op_austin_finite_trivial {n : Nat}
    (t : Fin n → Fin n → Fin n → Fin n)
    (ax : ∀ x y z : Fin n, t x y (t x z x) = z) :
    ∀ a b : Fin n, a = b := by
  intro a b
  let f : Fin n → Fin n := fun z => t a z a
  have hinj : ∀ z₁ z₂ : Fin n, f z₁ = f z₂ → z₁ = z₂ := by
    intro z₁ z₂ h
    calc z₁ = t a a (t a z₁ a) := (ax a a z₁).symm
         _  = t a a (t a z₂ a) := congrArg (t a a) h
         _  = z₂               := ax a a z₂
  have hsurj := fin_injective_surjective hinj
  obtain ⟨z, hz⟩ := hsurj a
  have hz' : t a z a = a := hz
  have hmid : t a a a = t a b a := by
    calc t a a a = t a a (t a z a) := congrArg (t a a) hz'.symm
         _       = z               := ax a a z
         _       = t a b (t a z a) := (ax a b z).symm
         _       = t a b a         := congrArg (t a b) hz'
  calc a = t a a (t a a a) := (ax a a a).symm
       _ = t a a (t a b a) := congrArg (t a a) hmid
       _ = b               := ax a a b

/-- Explicit 2-line infinite model on `Nat` for `t x y (t x z x) = z`. -/
def t2OpInf (x y z : Nat) : Nat :=
  if z ≤ x then x + y + 1 else z - x - 1

private theorem nat_not_le_add_succ (x z : Nat) : ¬ (x + z + 1 ≤ x) := by
  intro h
  have hlt : x < x + z + 1 := Nat.lt_succ_of_le (Nat.le_add_right x z)
  exact Nat.not_le_of_gt hlt h

private theorem nat_add_succ_sub_sub (x z : Nat) : x + z + 1 - x - 1 = z := by
  rw [Nat.add_assoc, Nat.add_sub_cancel_left, Nat.add_sub_cancel]

theorem ternary_2op_austin_infinite_model :
    (∀ x y z : Nat, t2OpInf x y (t2OpInf x z x) = z) ∧ (0 : Nat) ≠ 1 := by
  refine ⟨fun x y z => ?_, Nat.zero_ne_one⟩
  unfold t2OpInf
  rw [ite_pos (Nat.le_refl x), ite_neg (nat_not_le_add_succ x z)]
  exact nat_add_succ_sub_sub x z

/-! ### 2. 3-Op Ternary Austin Law (`[336]`): `t x (t x x y) (t x x z) = y` -/

/-- Under swapping the last two slots `(1 2)`, `[336]` is a direct substitution instance of
    the 2-op Austin law `t x y (t x z x) = z` (zero axioms). -/
theorem ternary_3op_336_from_2op_swap12 {α : Type} (t : α → α → α → α)
    (h : ∀ x y z : α, t x y (t x z x) = z) :
    let t' := fun a b c => t a c b
    ∀ x y z : α, t' x (t' x x y) (t' x x z) = y :=
  fun x y z => h x (t x z x) y

theorem ternary_3op_336_austin_finite_trivial {n : Nat}
    (t : Fin n → Fin n → Fin n → Fin n)
    (ax : ∀ x y z : Fin n, t x (t x x y) (t x x z) = y) :
    ∀ a b : Fin n, a = b := by
  intro a b
  let f : Fin n → Fin n := fun y => t a a y
  have hinj : ∀ y₁ y₂ : Fin n, f y₁ = f y₂ → y₁ = y₂ := by
    intro y₁ y₂ h
    calc y₁ = t a (t a a y₁) (t a a a) := (ax a y₁ a).symm
         _  = t a (t a a y₂) (t a a a) := congrFun (congrArg (t a) h) (t a a a)
         _  = y₂                       := ax a y₂ a
  have hsurj := fin_injective_surjective hinj
  obtain ⟨y0, hy0⟩ := hsurj a
  obtain ⟨z1, hz1⟩ := hsurj a
  obtain ⟨z2, hz2⟩ := hsurj b
  have hy0' : t a a y0 = a := hy0
  have hz1' : t a a z1 = a := hz1
  have hz2' : t a a z2 = b := hz2
  have hdrop : t a a a = t a a b := by
    calc t a a a = t a (t a a y0) (t a a z1) := by rw [hy0', hz1']
         _       = y0                        := ax a y0 z1
         _       = t a (t a a y0) (t a a z2) := (ax a y0 z2).symm
         _       = t a a b                   := by rw [hy0', hz2']
  exact hinj a b hdrop

def t336Inf (x y z : Nat) : Nat :=
  if y ≤ x then x + z + 1 else y - x - 1

theorem ternary_3op_336_austin_infinite_model :
    (∀ x y z : Nat, t336Inf x (t336Inf x x y) (t336Inf x x z) = y) ∧
    (0 : Nat) ≠ 1 ∧
    t336Inf 1 0 (t336Inf 1 0 1) ≠ 0 := by
  refine ⟨fun x y z => ?_, Nat.zero_ne_one, by decide⟩
  unfold t336Inf
  rw [ite_pos (Nat.le_refl x), ite_neg (nat_not_le_add_succ x y)]
  exact nat_add_succ_sub_sub x y

/-! ### 3. Independent 3-Op Ternary Austin Law (`[589]`): `t x y (t x z (t x x x)) = z` -/

theorem ternary_3op_589_austin_finite_trivial {n : Nat}
    (t : Fin n → Fin n → Fin n → Fin n)
    (ax : ∀ x y z : Fin n, t x y (t x z (t x x x)) = z) :
    ∀ a b : Fin n, a = b := by
  intro a b
  let f : Fin n → Fin n := fun z => t a z (t a a a)
  have hinj : ∀ z₁ z₂ : Fin n, f z₁ = f z₂ → z₁ = z₂ := by
    intro z₁ z₂ h
    calc z₁ = t a a (t a z₁ (t a a a)) := (ax a a z₁).symm
         _  = t a a (t a z₂ (t a a a)) := congrArg (t a a) h
         _  = z₂                       := ax a a z₂
  have hsurj := fin_injective_surjective hinj
  obtain ⟨z, hz⟩ := hsurj (t a a a)
  have hz' : t a z (t a a a) = t a a a := hz
  have hmid : t a a (t a a a) = t a b (t a a a) := by
    calc t a a (t a a a) = t a a (t a z (t a a a)) := congrArg (t a a) hz'.symm
         _               = z                       := ax a a z
         _               = t a b (t a z (t a a a)) := (ax a b z).symm
         _               = t a b (t a a a)         := congrArg (t a b) hz'
  exact hinj a b hmid

def t589Inf (x y z : Nat) : Nat :=
  if z % 2 = 1 then
    if 2 * x + 3 ≤ z then (z - 3) / 2 - x else 2 * x + 2
  else if z = 2 * x + 2 then 2 * (x + y) + 3
  else 2 * x + 2

private theorem nat_lt_two_mul_add_two (x : Nat) : x < 2 * x + 2 := by
  rw [Nat.two_mul]
  exact Nat.lt_of_le_of_lt (Nat.le_add_right x x) (Nat.lt_add_of_pos_right (by decide))

private theorem nat_not_two_mul_add_three_le (x : Nat) : ¬ (2 * x + 3 ≤ x) := by
  intro h
  have hlt : x < 2 * x + 3 := Nat.lt_succ_of_lt (nat_lt_two_mul_add_two x)
  exact Nat.not_le_of_gt hlt h

private theorem nat_two_mul_add_two_mod_two (x : Nat) : (2 * x + 2) % 2 = 0 := by
  have h : 2 * x + 2 = 2 * (x + 1) := by rw [Nat.mul_add, Nat.mul_one]
  rw [h, Nat.mul_mod_right]

private theorem nat_two_mul_add_three_mod_two (k : Nat) : (2 * k + 3) % 2 = 1 := by
  have h : 2 * k + 3 = 1 + 2 * (k + 1) := by
    rw [Nat.mul_add, Nat.mul_one, Nat.add_comm 1, Nat.add_assoc]
  rw [h, Nat.add_mul_mod_self_left]

private theorem nat_two_mul_le_add (x z : Nat) : 2 * x + 3 ≤ 2 * (x + z) + 3 := by
  rw [Nat.mul_add]
  exact Nat.add_le_add_right (Nat.le_add_right (2 * x) (2 * z)) 3

private theorem nat_decode_stage3 (x z : Nat) : (2 * (x + z) + 3 - 3) / 2 - x = z := by
  rw [Nat.add_sub_cancel, Nat.mul_div_cancel_left (x + z) (by decide), Nat.add_sub_cancel_left]

theorem ternary_3op_589_austin_infinite_model :
    (∀ x y z : Nat, t589Inf x y (t589Inf x z (t589Inf x x x)) = z) ∧
    (0 : Nat) ≠ 1 ∧
    t589Inf 0 0 (t589Inf 0 1 0) ≠ 1 := by
  refine ⟨fun x y z => ?_, Nat.zero_ne_one, by decide⟩
  have hStage1 : t589Inf x x x = 2 * x + 2 := by
    unfold t589Inf
    by_cases hmod : x % 2 = 1
    · rw [ite_pos hmod, ite_neg (nat_not_two_mul_add_three_le x)]
    · rw [ite_neg hmod, ite_neg (Nat.ne_of_lt (nat_lt_two_mul_add_two x))]
  have hStage2 : t589Inf x z (2 * x + 2) = 2 * (x + z) + 3 := by
    unfold t589Inf
    have hne : (2 * x + 2) % 2 ≠ 1 := by
      rw [nat_two_mul_add_two_mod_two]
      decide
    rw [ite_neg hne, ite_pos rfl]
  rw [hStage1, hStage2]
  unfold t589Inf
  rw [ite_pos (nat_two_mul_add_three_mod_two (x + z)), ite_pos (nat_two_mul_le_add x z)]
  exact nat_decode_stage3 x z

/-! ### 4. Order-5 Binary Magma Austin Law (`[6446]` = ETP `E20034`):
    `op (op x x) (op (op y (op z z)) y) = z` -/

/-- Every finite model of `op (op x x) (op (op y (op z z)) y) = z` has at most one element. -/
theorem binary_order5_6446_austin_finite_trivial {n : Nat}
    (op : Fin n → Fin n → Fin n)
    (ax : ∀ x y z : Fin n, op (op x x) (op (op y (op z z)) y) = z) :
    ∀ a b : Fin n, a = b := by
  intro a b
  let sq : Fin n → Fin n := fun z => op z z
  have hsq_inj : ∀ z₁ z₂ : Fin n, sq z₁ = sq z₂ → z₁ = z₂ := by
    intro z₁ z₂ h
    calc z₁ = op (op a a) (op (op a (op z₁ z₁)) a) := (ax a a z₁).symm
         _  = op (op a a) (op (op a (op z₂ z₂)) a) :=
                congrArg (op (op a a)) (congrFun (congrArg op (congrArg (op a) h)) a)
         _  = z₂ := ax a a z₂
  have hsq_surj := fin_injective_surjective hsq_inj
  let g : Fin n → Fin n := fun z => op (op a (op z z)) a
  have hg_inj : ∀ z₁ z₂ : Fin n, g z₁ = g z₂ → z₁ = z₂ := by
    intro z₁ z₂ h
    calc z₁ = op (op a a) (g z₁) := (ax a a z₁).symm
         _  = op (op a a) (g z₂) := congrArg (op (op a a)) h
         _  = z₂                 := ax a a z₂
  have hg_surj := fin_injective_surjective hg_inj
  have hleft_const : ∀ u v w : Fin n, op u w = op v w := by
    intro u v w
    obtain ⟨x₁, hx₁⟩ := hsq_surj u
    obtain ⟨x₂, hx₂⟩ := hsq_surj v
    obtain ⟨z, hz⟩ := hg_surj w
    have hx₁' : op x₁ x₁ = u := hx₁
    have hx₂' : op x₂ x₂ = v := hx₂
    have hz' : op (op a (op z z)) a = w := hz
    calc op u w = op (op x₁ x₁) (op (op a (op z z)) a) := by rw [← hx₁', ← hz']
         _      = z                                    := ax x₁ a z
         _      = op (op x₂ x₂) (op (op a (op z z)) a) := (ax x₂ a z).symm
         _      = op v w                               := by rw [← hx₂', ← hz']
  have hstep : op (op a (op a a)) a = op (op a (op b b)) a :=
    hleft_const (op a (op a a)) (op a (op b b)) a
  calc a = op (op a a) (op (op a (op a a)) a) := (ax a a a).symm
       _ = op (op a a) (op (op a (op b b)) a) := congrArg (op (op a a)) hstep
       _ = b                                  := ax a a b

/-- Unconditional infinite carrier for the non-overlapping 1-rule Order-5 Binary Austin Law
    `[6446]` (= ETP `E20034`). -/
inductive BinNF where
  | atom (b : Bool)
  | node (l r : BinNF)
  deriving DecidableEq

private def BinNF.size : BinNF → Nat
  | .atom _   => 1
  | .node l r => l.size + r.size + 1

private theorem BinNF.size_lt_node_left (a b : BinNF) : a.size < (BinNF.node a b).size := by
  change a.size < a.size + b.size + 1
  exact Nat.lt_succ_of_le (Nat.le_add_right a.size b.size)

/-- Unconditional binary operation on `BinNF` satisfying `op (op x x) (op (op y (op z z)) y) = z`
    with zero subtypes and zero quotients. -/
def op6446 : BinNF → BinNF → BinNF
  | .node x x', .node (.node y (.node z z')) y' =>
    if x = x' ∧ y = y' ∧ z = z' then z
    else .node (.node x x') (.node (.node y (.node z z')) y')
  | a, b => .node a b

private theorem op6446_diag (x : BinNF) : op6446 x x = .node x x := by
  cases x with
  | atom _ => rfl
  | node l r =>
    unfold op6446
    cases l with
    | atom _ => rfl
    | node ll lr =>
      cases lr with
      | atom _ => rfl
      | node lrl lrr =>
        have hne : ¬ (BinNF.node ll (BinNF.node lrl lrr) = r ∧ ll = r ∧ lrl = lrr) := by
          intro ⟨h1, h2, _⟩
          have hs := congrArg BinNF.size (h1.trans h2.symm)
          have hlt := BinNF.size_lt_node_left ll (BinNF.node lrl lrr)
          exact Nat.ne_of_lt hlt hs.symm
        exact ite_neg hne

private theorem op6446_step2 (y z : BinNF) : op6446 y (.node z z) = .node y (.node z z) := by
  cases y with
  | atom _ => rfl
  | node l r =>
    unfold op6446
    cases z with
    | atom _ => rfl
    | node zl zr =>
      cases zr with
      | atom _ => rfl
      | node zrl zrr =>
        have hne : ¬ (l = r ∧ zl = BinNF.node zl (BinNF.node zrl zrr) ∧ zrl = zrr) := by
          intro ⟨_, h2, _⟩
          have hs := congrArg BinNF.size h2
          have hlt := BinNF.size_lt_node_left zl (BinNF.node zrl zrr)
          exact Nat.ne_of_lt hlt hs
        exact ite_neg hne

private theorem op6446_step3 (y z : BinNF) :
    op6446 (.node y (.node z z)) y = .node (.node y (.node z z)) y := by
  unfold op6446
  cases y with
  | atom _ => rfl
  | node yl yr =>
    cases yl with
    | atom _ => rfl
    | node yll ylr =>
      cases ylr with
      | atom _ => rfl
      | node ylrl ylrr =>
        have hne : ¬ (BinNF.node (BinNF.node yll (BinNF.node ylrl ylrr)) yr = BinNF.node z z ∧
            yll = yr ∧ ylrl = ylrr) := by
          intro ⟨h1, h2, _⟩
          injection h1 with h1a h1b
          have hEq := h1a.trans h1b.symm
          rw [← h2] at hEq
          have hs := congrArg BinNF.size hEq
          have hlt := BinNF.size_lt_node_left yll (BinNF.node ylrl ylrr)
          exact Nat.ne_of_lt hlt hs.symm
        exact ite_neg hne

theorem binary_order5_6446_austin_infinite_model :
    (∀ x y z : BinNF, op6446 (op6446 x x) (op6446 (op6446 y (op6446 z z)) y) = z) ∧
    BinNF.atom true ≠ BinNF.atom false := by
  refine ⟨fun x y z => ?_, by decide⟩
  rw [op6446_diag x, op6446_diag z, op6446_step2 y z, op6446_step3 y z]
  unfold op6446
  exact ite_pos ⟨rfl, rfl, rfl⟩

/-! ### 5. Order-5 Non-Commutative Medial Distributive Quasigroup (`[6165]` = ETP `E19391`) -/

/-- Law `[6165]` (= ETP `E19391`) universally forces idempotence (9 steps, zero axioms). -/
theorem binary_order5_6165_idempotent (α : Type) (op : α → α → α)
    (ax : ∀ x y z : α, op (op x y) (op (op y z) (op x x)) = z) :
    ∀ x : α, op x x = x :=
  fun x =>
    let h := Eq.symm (ax (op x x) (op x (op x x)) (op x x))
    let h := h.trans (congrArg (op (op (op x x) (op x (op x x)))) (congrFun (congrArg op (Eq.symm (ax x (op x x) (op (op x (op x x)) (op x x))))) (op (op x x) (op x x))))
    let h := h.trans (ax (op x x) (op x (op x x)) (op (op (op x x) (op (op x (op x x)) (op x x))) (op x x)))
    let h := h.trans (congrFun (congrArg op (ax x x (op x x))) (op x x))
    let h := h.trans (congrArg (op (op x x)) (Eq.symm (ax (op x x) (op x (op x x)) (op x x))))
    let h := h.trans (congrArg (op (op x x)) (congrArg (op (op (op x x) (op x (op x x)))) (congrFun (congrArg op (Eq.symm (ax x (op x x) (op (op x (op x x)) (op x x))))) (op (op x x) (op x x)))))
    let h := h.trans (congrArg (op (op x x)) (ax (op x x) (op x (op x x)) (op (op (op x x) (op (op x (op x x)) (op x x))) (op x x))))
    let h := h.trans (congrArg (op (op x x)) (congrFun (congrArg op (ax x x (op x x))) (op x x)))
    let h := h.trans (ax x x x)
    h

/-- Law `[6165]` universally forces right-involutivity `op (op x y) y = x` (6 steps, zero axioms). -/
theorem binary_order5_6165_right_involutive (α : Type) (op : α → α → α)
    (ax : ∀ x y z : α, op (op x y) (op (op y z) (op x x)) = z) :
    ∀ x y : α, op (op x y) y = x :=
  fun x y =>
    let h := congrArg (op (op x y)) (Eq.symm (ax y x y))
    let h := h.trans (congrArg (op (op x y)) (congrArg (op (op y x)) (congrFun (congrArg op (Eq.symm (ax x y (op x y)))) (op y y))))
    let h := h.trans (congrArg (op (op x y)) (congrArg (op (op y x)) (Eq.symm (ax (op x y) (op y (op x y)) (op (op (op x y) (op (op y (op x y)) (op x x))) (op y y))))))
    let h := h.trans (congrArg (op (op x y)) (congrArg (op (op y x)) (congrArg (op (op (op x y) (op y (op x y)))) (congrFun (congrArg op (ax y (op x y) (op (op y (op x y)) (op x x)))) (op (op x y) (op x y))))))
    let h := h.trans (congrArg (op (op x y)) (congrArg (op (op y x)) (ax (op x y) (op y (op x y)) (op x x))))
    let h := h.trans (ax x y x)
    h

private theorem binary_order5_6165_outer_swap (α : Type) (op : α → α → α)
    (ax : ∀ x y z : α, op (op x y) (op (op y z) (op x x)) = z) :
    ∀ v u x : α, op v (op u x) = op x (op u v) := by
  have idem := binary_order5_6165_idempotent α op ax
  have rinv := binary_order5_6165_right_involutive α op ax
  intro v u x
  have h1 : op (op x (op u v)) (op u x) = v := by
    have h := ax x (op u v) v
    rw [idem x, rinv u v] at h
    exact h
  calc op v (op u x)
      = op (op (op x (op u v)) (op u x)) (op u x) := congrFun (congrArg op h1.symm) (op u x)
    _ = op x (op u v)                            := rinv (op x (op u v)) (op u x)

/-- Law `[6165]` universally forces left-distributivity `op x (op y z) = op (op x y) (op x z)` (zero axioms). -/
theorem binary_order5_6165_left_distributive (α : Type) (op : α → α → α)
    (ax : ∀ x y z : α, op (op x y) (op (op y z) (op x x)) = z) :
    ∀ x y z : α, op x (op y z) = op (op x y) (op x z) := by
  have idem := binary_order5_6165_idempotent α op ax
  have hSwap := binary_order5_6165_outer_swap α op ax
  intro x y z
  calc op x (op y z)
      = op z (op y x)        := hSwap x y z
    _ = op z (op y (op x x)) := congrArg (op z) (congrArg (op y) (idem x).symm)
    _ = op z (op x (op x y)) := congrArg (op z) (hSwap y x x)
    _ = op (op x y) (op x z) := hSwap z x (op x y)

/-- Law `[6165]` universally forces mediality `op (op a b) (op c d) = op (op a c) (op b d)` (zero axioms). -/
theorem binary_order5_6165_medial (α : Type) (op : α → α → α)
    (ax : ∀ x y z : α, op (op x y) (op (op y z) (op x x)) = z) :
    ∀ a b c d : α, op (op a b) (op c d) = op (op a c) (op b d) := by
  have hSwap := binary_order5_6165_outer_swap α op ax
  intro a b c d
  calc op (op a b) (op c d)
      = op d (op c (op a b)) := hSwap (op a b) c d
    _ = op d (op b (op a c)) := congrArg (op d) (hSwap c a b)
    _ = op (op a c) (op b d) := hSwap d b (op a c)

/-- Law `[6165]` universally forces every left and right translation to be bijective (quasigroup, zero axioms). -/
theorem binary_order5_6165_quasigroup (α : Type) (op : α → α → α)
    (ax : ∀ x y z : α, op (op x y) (op (op y z) (op x x)) = z) :
    ∀ a : α,
      ((∀ x y : α, op a x = op a y → x = y) ∧ (∀ z : α, ∃ u : α, op a u = z)) ∧
      ((∀ x y : α, op x a = op y a → x = y) ∧ (∀ z : α, ∃ u : α, op u a = z)) := by
  intro a
  have idem := binary_order5_6165_idempotent α op ax a
  have rinv := binary_order5_6165_right_involutive α op ax
  have hL (z : α) : op a (op (op a z) a) = z := by
    have hh := ax a a z
    rw [idem] at hh
    exact hh
  exact ⟨⟨fun x y e => (hL x).symm.trans ((congrArg (fun v => op a (op v a)) e).trans (hL y)),
           fun z => ⟨op (op a z) a, hL z⟩⟩,
          ⟨fun x y e => (rinv x a).symm.trans ((congrArg (fun v => op v a) e).trans (rinv y a)),
           fun z => ⟨op z a, rinv z a⟩⟩⟩

def op6165Fin5 (x y : Fin 5) : Fin 5 :=
  ⟨(4 * x.val + 2 * y.val) % 5, Nat.mod_lt _ (by decide)⟩

/-- Law `[6165]` (= ETP `E19391`) admits a verified non-commutative order-5 model
    `4x + 2y (mod 5)` (external Z3 finds no models of orders 2–4, so order ≤ 4 models are
    vacuously trivial/commutative). -/
theorem binary_order5_6165_noncomm_order5_model :
    (∀ x y z : Fin 5, op6165Fin5 (op6165Fin5 x y) (op6165Fin5 (op6165Fin5 y z) (op6165Fin5 x x)) = z) ∧
    op6165Fin5 ⟨0, by decide⟩ ⟨1, by decide⟩ ≠ op6165Fin5 ⟨1, by decide⟩ ⟨0, by decide⟩ := by
  decide

/-! ### 6. Cyclic 3-Op Ternary Austin Law (`T796`): `t x y (t y z (t z x x)) = z` -/

/-- Every finite model of `T796`: `t x y (t y z (t z x x)) = z` has at most one element.
    Distilled directly from TabulaRasa's completion collapse via Mal'cev Left (`t a b b = a`). -/
theorem ternary_3op_T796_cyclic_austin_finite_trivial {n : Nat}
    (t : Fin n → Fin n → Fin n → Fin n)
    (ax : ∀ x y z : Fin n, t x y (t y z (t z x x)) = z) :
    ∀ a b : Fin n, a = b := by
  let inv : Fin n → Fin n → Fin n → Fin n := fun x y z => t y z (t z x x)
  have linv : ∀ x y u : Fin n, inv x y (t x y u) = u := by
    intro x y u
    have hinj : ∀ z₁ z₂ : Fin n, inv x y z₁ = inv x y z₂ → z₁ = z₂ := by
      intro z₁ z₂ h
      calc z₁ = t x y (inv x y z₁) := (ax x y z₁).symm
           _  = t x y (inv x y z₂) := congrArg (t x y) h
           _  = z₂                 := ax x y z₂
    obtain ⟨v, hv⟩ := fin_injective_surjective hinj u
    calc inv x y (t x y u)
        = inv x y (t x y (inv x y v)) := congrArg (fun w => inv x y (t x y w)) hv.symm
      _ = inv x y v                   := congrArg (inv x y) (ax x y v)
      _ = u                           := hv
  have hL2 : ∀ x y z : Fin n, t z x x = inv y z (inv x y z) := by
    intro x y z
    exact (linv y z (t z x x)).symm
  have hmalL : ∀ a b : Fin n, t a b b = a := by
    intro a b
    let c := t a b a
    have h1 : t b c (t c a a) = a := linv a b a
    have h2 : t c a a = inv b c a := (linv b c (t c a a)).symm.trans (congrArg (inv b c) h1)
    calc t a b b
        = inv c a (inv b c a) := hL2 b c a
      _ = inv c a (t c a a)   := congrArg (inv c a) h2.symm
      _ = a                   := linv c a a
  intro a b
  calc a = t a a a                      := (hmalL a a).symm
       _ = t a a (t a b b)              := congrArg (t a a) (hmalL a b).symm
       _ = t a a (t a b (t b a a))      := congrArg (fun w => t a a (t a b w)) (hmalL b a).symm
       _ = b                            := ax a a b

/-- Unconditional infinite carrier for the non-overlapping 1-rule Cyclic 3-Op Austin Law `T796`. -/
inductive TerNF where
  | atom (b : Bool)
  | node (a b c : TerNF)
  deriving DecidableEq

private def TerNF.size : TerNF → Nat
  | .atom _       => 1
  | .node a b c   => a.size + b.size + c.size + 1

private theorem TerNF.size_lt_node_left (a b c : TerNF) : a.size < (TerNF.node a b c).size := by
  change a.size < a.size + b.size + c.size + 1
  exact Nat.lt_succ_of_le (Nat.le_trans (Nat.le_add_right a.size b.size) (Nat.le_add_right _ c.size))

/-- Unconditional ternary operation on `TerNF` satisfying `T796`: `t x y (t y z (t z x x)) = z`
    with zero subtypes and zero quotients. -/
def t796NF : TerNF → TerNF → TerNF → TerNF
  | x, y, .node y' z (.node z' x' x'') =>
    if y = y' ∧ z = z' ∧ x = x' ∧ x = x'' then z
    else .node x y (.node y' z (.node z' x' x''))
  | x, y, z => .node x y z

private theorem t796NF_step1 (z x : TerNF) : t796NF z x x = .node z x x := by
  cases x with
  | atom _ => rfl
  | node y' w r =>
    cases r with
    | atom _ => rfl
    | node w' z' z'' =>
      unfold t796NF
      have hne : ¬ (TerNF.node y' w (TerNF.node w' z' z'') = y' ∧ w = w' ∧ z = z' ∧ z = z'') := by
        intro ⟨h1, _⟩
        have hs := congrArg TerNF.size h1
        have hlt := TerNF.size_lt_node_left y' w (TerNF.node w' z' z'')
        exact Nat.ne_of_lt hlt hs.symm
      exact ite_neg hne

private theorem t796NF_step2 (y z x : TerNF) :
    t796NF y z (.node z x x) = .node y z (.node z x x) := by
  cases x with
  | atom _ => rfl
  | node w' y1 y2 =>
    unfold t796NF
    have hne : ¬ (z = z ∧ TerNF.node w' y1 y2 = w' ∧ y = y1 ∧ y = y2) := by
      intro ⟨_, h2, _⟩
      have hs := congrArg TerNF.size h2
      have hlt := TerNF.size_lt_node_left w' y1 y2
      exact Nat.ne_of_lt hlt hs.symm
    exact ite_neg hne

/-- Unconditional infinite model of `T796`, plus witness of independence from the 2-op Austin law. -/
theorem ternary_3op_T796_cyclic_austin_infinite_model :
    (∀ x y z : TerNF, t796NF x y (t796NF y z (t796NF z x x)) = z) ∧
    TerNF.atom true ≠ TerNF.atom false ∧
    t796NF (TerNF.atom true) (TerNF.atom true)
      (t796NF (TerNF.atom true) (TerNF.atom false) (TerNF.atom true)) ≠ TerNF.atom false := by
  refine ⟨fun x y z => ?_, by decide, by decide⟩
  rw [t796NF_step1 z x, t796NF_step2 y z x]
  unfold t796NF
  exact ite_pos ⟨rfl, rfl, rfl, rfl⟩

/-! ### 7. Cyclotomic Spectrum-Gap Law (`T1054` — Order-9 $\mathbb{F}_9$ & Order-17 Prime Models):
    `t x y (t y z (t z x y)) = z` -/

private def plusF9 (x y : Fin 9) : Fin 9 :=
  ⟨((x.val % 3 + y.val % 3) % 3 + 3 * ((x.val / 3 + y.val / 3) % 3)) % 9,
    Nat.mod_lt _ (by decide)⟩

private def timesF9 (x y : Fin 9) : Fin 9 :=
  ⟨(((x.val % 3) * (y.val % 3) + 2 * (x.val / 3) * (y.val / 3)) % 3 +
    3 * (((x.val % 3) * (y.val / 3) + (x.val / 3) * (y.val % 3)) % 3)) % 9,
    Nat.mod_lt _ (by decide)⟩

/-- Affine model of `T1054` over $\mathbb{F}_9 = \mathbb{F}_3[i]$ ($i^2 = -1$):
    $t(x, y, z) = 2x + i y + (2 + 2i) z = -x + i y - (1 + i) z$, where $a + 3b$ encodes $a + b i$. -/
def t1054Fin9 (x y z : Fin 9) : Fin 9 :=
  plusF9 (plusF9 (timesF9 ⟨2, by decide⟩ x) (timesF9 ⟨3, by decide⟩ y)) (timesF9 ⟨8, by decide⟩ z)

/-- Law `T1054`: `t x y (t y z (t z x y)) = z` admits a verified non-trivial **order-9**
    affine model over $\mathbb{F}_9$ (zero axioms). External Z3 finds no models of orders 2–5;
    orders 6–8 remain open. -/
theorem ternary_3op_T1054_order9_model :
    (∀ x y z : Fin 9, t1054Fin9 x y (t1054Fin9 y z (t1054Fin9 z x y)) = z) ∧
    (⟨0, by decide⟩ : Fin 9) ≠ ⟨1, by decide⟩ := by
  decide

def t1054Fin17 (x y z : Fin 17) : Fin 17 :=
  ⟨(10 * x.val + 6 * y.val + 2 * z.val) % 17, Nat.mod_lt _ (by decide)⟩

/-- Law `T1054` also admits a verified smallest **prime** cyclic affine model
    `10x + 6y + 2z (mod 17)` on `Fin 17` (zero axioms). -/
theorem ternary_3op_T1054_order17_model :
    (∀ x y z : Fin 17, t1054Fin17 x y (t1054Fin17 y z (t1054Fin17 z x y)) = z) ∧
    (⟨0, by decide⟩ : Fin 17) ≠ ⟨1, by decide⟩ := by
  decide

/-! ### 8. Universal Odd-Operator Parity Obstruction (Zero Axioms) -/

/-- Abstract ternary term over variables indexed by `Nat`. -/
inductive TerExpr where
  | var (i : Nat)
  | app (a b c : TerExpr)

def TerExpr.opCount : TerExpr → Nat
  | .var _     => 0
  | .app a b c => a.opCount + b.opCount + c.opCount + 1

def natIsOdd : Nat → Bool
  | 0     => false
  | n + 1 => !(natIsOdd n)

private theorem natIsOdd_add (m n : Nat) : natIsOdd (m + n) = xor (natIsOdd m) (natIsOdd n) := by
  induction n with
  | zero =>
    change natIsOdd m = xor (natIsOdd m) false
    cases natIsOdd m <;> rfl
  | succ k ih =>
    change (!(natIsOdd (m + k))) = xor (natIsOdd m) (!(natIsOdd k))
    rw [ih]
    cases natIsOdd m <;> cases natIsOdd k <;> rfl

def TerExpr.eval {α : Type} (t : α → α → α → α) (env : Nat → α) : TerExpr → α
  | .var i     => env i
  | .app a b c => t (a.eval t env) (b.eval t env) (c.eval t env)

def tMin2 (a b c : Fin 2) : Fin 2 :=
  ⟨(a.val + b.val + c.val) % 2, Nat.mod_lt _ (by decide)⟩

def tParity2 (a b c : Fin 2) : Fin 2 :=
  ⟨(a.val + b.val + c.val + 1) % 2, Nat.mod_lt _ (by decide)⟩

def flip2 (x : Fin 2) (b : Bool) : Fin 2 :=
  if b then ⟨(x.val + 1) % 2, Nat.mod_lt _ (by decide)⟩ else x

private theorem flip2_step (a b c : Fin 2) (pa pb pc : Bool) :
    tParity2 (flip2 a pa) (flip2 b pb) (flip2 c pc) =
    flip2 (tMin2 a b c) (!(xor (xor pa pb) pc)) := by
  revert a b c pa pb pc
  decide

/-- Exact parity relation between `tParity2` and `tMin2` on every ternary term `e` (zero axioms). -/
theorem eval_tParity2 (env : Nat → Fin 2) (e : TerExpr) :
    e.eval tParity2 env = flip2 (e.eval tMin2 env) (natIsOdd e.opCount) := by
  induction e with
  | var i => rfl
  | app a b c iha ihb ihc =>
    change tParity2 (a.eval tParity2 env) (b.eval tParity2 env) (c.eval tParity2 env) =
           flip2 (tMin2 (a.eval tMin2 env) (b.eval tMin2 env) (c.eval tMin2 env))
             (!(natIsOdd (a.opCount + b.opCount + c.opCount)))
    rw [iha, ihb, ihc, natIsOdd_add, natIsOdd_add]
    exact flip2_step _ _ _ _ _ _

/-- **Universal Odd-Operator Parity Theorem:**
    1. `tMin2` is a verified Abelian Heap (hence Mal'cev, Minority, and Non-Abelian Heap).
    2. For ANY parity-balanced ternary equation `lhs = rhs` (in particular ANY single axiom
       `lhs = var i` with an even number of `t` operators: 2, 4, 6, ...), if `lhs = rhs` holds
       in `tMin2`, then it ALSO holds in `tParity2`.
    3. Yet `tParity2` violates idempotence `t x x x = x` (hence violates Mal'cev, Minority,
       Abelian Heaps, and Non-Abelian Heaps).
    Therefore every single axiom `L = x` for Mal'cev, Minority, Abelian Heaps, or Non-Abelian
    Heaps MUST have an **odd** number of operators. -/
theorem even_op_parity_obstruction :
    ((∀ x y : Fin 2, tMin2 x y y = x) ∧
     (∀ x y : Fin 2, tMin2 x x y = y) ∧
     (∀ x y : Fin 2, tMin2 x y x = y) ∧
     (∀ x y z w u : Fin 2, tMin2 (tMin2 x y z) w u = tMin2 x y (tMin2 z w u)) ∧
     (∀ x y z : Fin 2, tMin2 x y z = tMin2 z y x)) ∧
    (∀ lhs rhs : TerExpr,
      natIsOdd lhs.opCount = natIsOdd rhs.opCount →
      (∀ env : Nat → Fin 2, lhs.eval tMin2 env = rhs.eval tMin2 env) →
      (∀ env : Nat → Fin 2, lhs.eval tParity2 env = rhs.eval tParity2 env)) ∧
    (tParity2 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ ≠ ⟨0, by decide⟩) := by
  refine ⟨by decide, ?_, by decide⟩
  intro lhs rhs hpar hmin env
  rw [eval_tParity2, eval_tParity2, hmin env, hpar]

/-! ### Compile-Time Zero-Axiom Verification (`#guard_msgs in #print axioms`) -/

/-- info: 'TabulaRasa.Discovered.TernaryAustin.fin_injective_surjective' does not depend on any axioms -/
#guard_msgs in
#print axioms fin_injective_surjective

/-- info: 'TabulaRasa.Discovered.TernaryAustin.ternary_2op_austin_finite_trivial' does not depend on any axioms -/
#guard_msgs in
#print axioms ternary_2op_austin_finite_trivial

/-- info: 'TabulaRasa.Discovered.TernaryAustin.ternary_2op_austin_infinite_model' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ternary_2op_austin_infinite_model

/-- info: 'TabulaRasa.Discovered.TernaryAustin.ternary_3op_336_austin_finite_trivial' does not depend on any axioms -/
#guard_msgs in
#print axioms ternary_3op_336_austin_finite_trivial

/-- info: 'TabulaRasa.Discovered.TernaryAustin.ternary_3op_336_austin_infinite_model' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ternary_3op_336_austin_infinite_model

/-- info: 'TabulaRasa.Discovered.TernaryAustin.ternary_3op_589_austin_finite_trivial' does not depend on any axioms -/
#guard_msgs in
#print axioms ternary_3op_589_austin_finite_trivial

/-- info: 'TabulaRasa.Discovered.TernaryAustin.ternary_3op_589_austin_infinite_model' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ternary_3op_589_austin_infinite_model

/-- info: 'TabulaRasa.Discovered.TernaryAustin.binary_order5_6446_austin_finite_trivial' does not depend on any axioms -/
#guard_msgs in
#print axioms binary_order5_6446_austin_finite_trivial

/-- info: 'TabulaRasa.Discovered.TernaryAustin.binary_order5_6446_austin_infinite_model' depends on axioms: [propext] -/
#guard_msgs in
#print axioms binary_order5_6446_austin_infinite_model

/-- info: 'TabulaRasa.Discovered.TernaryAustin.binary_order5_6165_idempotent' does not depend on any axioms -/
#guard_msgs in #print axioms binary_order5_6165_idempotent

/-- info: 'TabulaRasa.Discovered.TernaryAustin.binary_order5_6165_right_involutive' does not depend on any axioms -/
#guard_msgs in #print axioms binary_order5_6165_right_involutive

/-- info: 'TabulaRasa.Discovered.TernaryAustin.binary_order5_6165_left_distributive' does not depend on any axioms -/
#guard_msgs in #print axioms binary_order5_6165_left_distributive

/-- info: 'TabulaRasa.Discovered.TernaryAustin.binary_order5_6165_medial' does not depend on any axioms -/
#guard_msgs in #print axioms binary_order5_6165_medial

/-- info: 'TabulaRasa.Discovered.TernaryAustin.binary_order5_6165_quasigroup' does not depend on any axioms -/
#guard_msgs in #print axioms binary_order5_6165_quasigroup

/-- info: 'TabulaRasa.Discovered.TernaryAustin.binary_order5_6165_noncomm_order5_model' does not depend on any axioms -/
#guard_msgs in
#print axioms binary_order5_6165_noncomm_order5_model

/-- info: 'TabulaRasa.Discovered.TernaryAustin.ternary_3op_T796_cyclic_austin_finite_trivial' does not depend on any axioms -/
#guard_msgs in
#print axioms ternary_3op_T796_cyclic_austin_finite_trivial

/-- info: 'TabulaRasa.Discovered.TernaryAustin.ternary_3op_T796_cyclic_austin_infinite_model' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ternary_3op_T796_cyclic_austin_infinite_model

/-- info: 'TabulaRasa.Discovered.TernaryAustin.ternary_3op_336_from_2op_swap12' does not depend on any axioms -/
#guard_msgs in
#print axioms ternary_3op_336_from_2op_swap12

/-- info: 'TabulaRasa.Discovered.TernaryAustin.ternary_3op_T1054_order9_model' does not depend on any axioms -/
#guard_msgs in
#print axioms ternary_3op_T1054_order9_model

/-- info: 'TabulaRasa.Discovered.TernaryAustin.ternary_3op_T1054_order17_model' does not depend on any axioms -/
#guard_msgs in
#print axioms ternary_3op_T1054_order17_model

/-- info: 'TabulaRasa.Discovered.TernaryAustin.eval_tParity2' does not depend on any axioms -/
#guard_msgs in
#print axioms eval_tParity2

/-- info: 'TabulaRasa.Discovered.TernaryAustin.even_op_parity_obstruction' does not depend on any axioms -/
#guard_msgs in
#print axioms even_op_parity_obstruction

end TabulaRasa.Discovered.TernaryAustin

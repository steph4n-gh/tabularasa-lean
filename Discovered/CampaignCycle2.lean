import Discovered.TernaryAustin

/-!
# TabulaRasa v3 — Discovery Campaign Cycle 2 Frontier Theorems

100% standalone, **zero-Mathlib, zero-`sorry`, zero-`native_decide`, zero-`Classical.choice`,
zero-`Quot.sound`, zero-`Lean.ofReduceBool`** Lean 4 formalization of the Cycle-2 breakthroughs:

1. **Finite-Only `(4 ops, 3 vars)` Pixley (Arithmetical) Single Axiom (`p2`):**
   - `t x x (t y y (t z x (t z y y))) = z`
   - `p2_idem` (**ZERO axioms**, 2 steps): universally forces `t x x x = x` on all sets.
   - `p2_finite_iff_pixley` (`[propext]` only): for **every** finite `Fin n`, `p2` is bidirectionally
     equivalent to `IsPixley` (`t x y y = x ∧ t x x y = y ∧ t x y x = x`) — strictly beating the
     infinite 4-variable lower bound (`≥ 4 vars` at 3 ops in `TernarySemanticBounds`) on all
     finite algebras, while having rich non-trivial finite models of every order `n ≥ 1`.
   - `p2_infinite_non_pixley` (`[propext]` only): explicit 3-rule certified-confluent normal-form
     model `tP2NF` on `TerNF` (zero subtypes, zero quotients) satisfying `p2` identically while
     simultaneously falsifying `MalL`, `MalR`, and `Pix`.

2. **Order-7 Pixley-Obstruction Law (`pix43_4`):**
   - `t x x (t (t y z (t y x x)) z z) = y`
   - External Z3 confirms **no non-Pixley models of orders 2–6** (every model of order `≤ 6` is
     forced to be Pixley), while at **order 7** the completely symmetric affine algebra
     `5x + 5y + 5z (mod 7)` (governed by the real cyclotomic cubic `a³ - a² - 2a + 1 = 0` of
     `2 cos(2π/7)`) breaks all three Pixley axioms (`pix43_4_order7_nonpixley`, **ZERO axioms**).
   - Also admits an unconditional 1-rule non-overlapping infinite non-Pixley model on `TerNF`
     (`pix43_4_infinite_nonpixley`, `[propext]` only).

3. **Order-5 Binary Characteristic-17 Two-Sided Distributive Quasigroup Law (`gap17_1`):**
   - `op x (op y (op y (op z (op y x)))) = z`
   - TabulaRasa-synthesized universal proofs (**ZERO axioms**) on ANY type `α` (finite or infinite)
     of idempotence (`gap17_1_idem`, 5 steps), left-distributivity (`gap17_1_ldist`, 5 steps),
     right-distributivity (`gap17_1_rdist`, 8 steps), flexibility & symmetric flexibility
     (`gap17_1_flex1`, `gap17_1_flex2`), trimediality (`gap17_1_tri1`, 8 steps), and explicit
     polynomial two-sided inverses for all left and right multiplications (`gap17_1_quasigroup`).
   - `gap17_1_medial_forces_char17` (**ZERO axioms**): via Toyoda-Bruck isotopy, every medial
     model is an Abelian group with automorphism `ψ` satisfying `ψ²(x) = x + x` and `17 • x = 0`.
   - `gap17_1_medial_finite_div17` (`[propext]` only): constructive zero-Mathlib coset-bijection
     proof that **every** non-trivial finite medial model `(Fin n, op)` satisfies `17 ∣ n`
     (`∃ m, n = m * 17`). External Z3 confirms UNSAT across all general models of orders **2–12**.
   - `gap17_1_order17_model` (**ZERO axioms**): verified exact order-17 model `7x + 11y (mod 17)`.

4. **Companion High-Order Binary & 4-Op Ternary Spectrum-Gap Laws:**
   - `bin5_L30_order17_model` (**ZERO axioms**): `(x * y) * ((z * x) * (x * z)) = y` (`9x + 2y mod 17`;
     external Z3 UNSAT at orders 2–9).
   - `bin5_L19_order11_model` (**ZERO axioms**): `x * ((y * ((z * x) * z)) * z) = y` (`7x + 9y mod 11`;
     external Z3 UNSAT at orders 2–9).
   - `bin5_gap16_order16_model` (**ZERO axioms**): `x * ((x * y) * (y * (z * x))) = z` over `𝔽₁₆`
     (external Z3 UNSAT at orders 2–6).
   - `ter4_q19_order19_model` (**ZERO axioms**): `t x y (t y (t y z (t x z x)) x) = z` (`7x + 8y + 5z mod 19`;
     no linear models on `𝔽₂..𝔽₁₇`, external Z3 UNSAT at orders 2–4).
-/

namespace TabulaRasa.Discovered.CampaignCycle2

open TabulaRasa.Discovered.TernaryAustin

/-! ### Constructive Zero-Mathlib `Fin n` Infrastructure -/

private def natEqBool : Nat → Nat → Bool
  | 0, 0         => true
  | m + 1, n + 1 => natEqBool m n
  | _, _         => false

private theorem natEqBool_refl (k : Nat) : natEqBool k k = true := by
  induction k with
  | zero => rfl
  | succ _ ih => exact ih

private theorem natEqBool_eq {a b : Nat} : natEqBool a b = true → a = b := by
  induction a generalizing b with
  | zero =>
    cases b with
    | zero => intro _; rfl
    | succ _ => intro h; cases h
  | succ _ ih =>
    cases b with
    | zero => intro h; cases h
    | succ _ => intro h; exact congrArg Nat.succ (ih h)

private theorem finEq_of_natEqBool {n : Nat} {a b : Fin n} (h : natEqBool a.val b.val = true) :
    a = b :=
  Fin.ext (natEqBool_eq h)

private def findPreimageAux {n : Nat} (f : Fin n → Fin n) (y : Fin n) :
    (k : Nat) → k ≤ n → Option (Fin n)
  | 0, _ => none
  | k + 1, hk =>
    match natEqBool (f ⟨k, hk⟩).val y.val with
    | true  => some ⟨k, hk⟩
    | false => findPreimageAux f y k (Nat.le_of_lt hk)

private theorem findPreimageAux_some {n : Nat} (f : Fin n → Fin n) (y : Fin n)
    (k : Nat) (hk : k ≤ n) {x : Fin n} (h : findPreimageAux f y k hk = some x) :
    f x = y := by
  induction k with
  | zero => cases h
  | succ m ih =>
    change (match natEqBool (f ⟨m, hk⟩).val y.val with
            | true  => some ⟨m, hk⟩
            | false => findPreimageAux f y m (Nat.le_of_lt hk)) = some x at h
    cases heq : natEqBool (f ⟨m, hk⟩).val y.val with
    | true =>
      rw [heq] at h
      cases h
      exact finEq_of_natEqBool heq
    | false =>
      rw [heq] at h
      exact ih (Nat.le_of_lt hk) h

private theorem findPreimageAux_exists {n : Nat} (f : Fin n → Fin n) (y : Fin n)
    (k : Nat) (hk : k ≤ n) (hex : ∃ x : Fin n, x.val < k ∧ f x = y) :
    ∃ x : Fin n, findPreimageAux f y k hk = some x := by
  induction k with
  | zero =>
    obtain ⟨_, hx, _⟩ := hex
    cases hx
  | succ m ih =>
    change ∃ x : Fin n, (match natEqBool (f ⟨m, hk⟩).val y.val with
            | true  => some ⟨m, hk⟩
            | false => findPreimageAux f y m (Nat.le_of_lt hk)) = some x
    cases heq : natEqBool (f ⟨m, hk⟩).val y.val with
    | true => exact ⟨⟨m, hk⟩, rfl⟩
    | false =>
      have hex' : ∃ x : Fin n, x.val < m ∧ f x = y := by
        obtain ⟨x, hlt, hfx⟩ := hex
        have hne : x.val ≠ m := by
          intro hxm
          have hxEq : x = ⟨m, hk⟩ := Fin.ext hxm
          rw [hxEq] at hfx
          have hb : natEqBool (f ⟨m, hk⟩).val y.val = true := by
            rw [hfx]; exact natEqBool_refl y.val
          rw [heq] at hb; cases hb
        exact ⟨x, Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hlt) hne, hfx⟩
      exact ih (Nat.le_of_lt hk) hex'

private theorem findPreimage_spec {n : Nat} (f : Fin n → Fin n)
    (hsurj : ∀ y : Fin n, ∃ x : Fin n, f x = y) (y : Fin n) :
    ∃ x : Fin n, findPreimageAux f y n (Nat.le_refl n) = some x ∧ f x = y := by
  obtain ⟨x0, hx0⟩ := hsurj y
  obtain ⟨x, hx⟩ := findPreimageAux_exists f y n (Nat.le_refl n) ⟨x0, x0.isLt, hx0⟩
  exact ⟨x, hx, findPreimageAux_some f y n (Nat.le_refl n) hx⟩

private def finInv {n : Nat} (f : Fin n → Fin n) (y : Fin n) : Fin n :=
  match findPreimageAux f y n (Nat.le_refl n) with
  | some x => x
  | none   => y

private theorem finInv_right {n : Nat} {f : Fin n → Fin n}
    (hsurj : ∀ y : Fin n, ∃ x : Fin n, f x = y) (y : Fin n) :
    f (finInv f y) = y := by
  unfold finInv
  obtain ⟨x, hx, hfx⟩ := findPreimage_spec f hsurj y
  rw [hx]; exact hfx

private theorem finInv_inj {n : Nat} {f : Fin n → Fin n}
    (hsurj : ∀ y : Fin n, ∃ x : Fin n, f x = y) :
    ∀ a b : Fin n, finInv f a = finInv f b → a = b := by
  intro a b h
  calc a = f (finInv f a) := (finInv_right hsurj a).symm
       _ = f (finInv f b) := congrArg f h
       _ = b              := finInv_right hsurj b

private theorem finInv_left {n : Nat} {f : Fin n → Fin n}
    (hsurj : ∀ y : Fin n, ∃ x : Fin n, f x = y) (x : Fin n) :
    finInv f (f x) = x := by
  have hInvSurj := fin_injective_surjective (finInv_inj hsurj)
  obtain ⟨y, hy⟩ := hInvSurj x
  have hfx : f x = y := by
    calc f x = f (finInv f y) := congrArg f hy.symm
         _   = y              := finInv_right hsurj y
  rw [hfx]; exact hy

private def iter {α : Type} (f : α → α) : Nat → α → α
  | 0, x     => x
  | k + 1, x => f (iter f k x)

private theorem scanDup {n : Nat} (g : Fin (n + 1) → Fin n) (m : Nat) (hk : m < n) :
    ∀ r : Nat, r ≤ m →
    (∃ i : Fin n, i.val < r ∧ g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ = g ⟨m, Nat.lt_succ_of_lt hk⟩) ∨
    (∀ i : Fin n, i.val < r → g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ ≠ g ⟨m, Nat.lt_succ_of_lt hk⟩) := by
  intro r hr
  induction r with
  | zero => exact Or.inr fun _ hi => absurd hi (Nat.not_lt_zero _)
  | succ r' ih =>
    have hr'lt : r' < n := Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.lt_succ_self r') hr) (Nat.le_of_lt hk)
    cases hbeq : natEqBool (g ⟨r', Nat.lt_succ_of_lt hr'lt⟩).val (g ⟨m, Nat.lt_succ_of_lt hk⟩).val with
    | true => exact Or.inl ⟨⟨r', hr'lt⟩, Nat.lt_succ_self r', finEq_of_natEqBool hbeq⟩
    | false =>
      cases ih (Nat.le_of_lt hr) with
      | inl hex =>
        obtain ⟨i, hi, heq⟩ := hex
        exact Or.inl ⟨i, Nat.lt_succ_of_lt hi, heq⟩
      | inr hno =>
        refine Or.inr fun i hi heq => ?_
        cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with
        | inl hir =>
          have hiEq : (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (n + 1)) = ⟨r', Nat.lt_succ_of_lt hr'lt⟩ := Fin.ext hir
          rw [hiEq] at heq
          have hb : natEqBool (g ⟨r', Nat.lt_succ_of_lt hr'lt⟩).val (g ⟨m, Nat.lt_succ_of_lt hk⟩).val = true := by
            rw [heq]; exact natEqBool_refl _
          rw [hbeq] at hb; cases hb
        | inr hlt => exact hno i hlt heq

private theorem findDupAux {n : Nat} (g : Fin (n + 1) → Fin n) :
    ∀ k : Nat, k ≤ n →
    (∃ i j : Fin n, i.val < k ∧ j.val < k ∧ i.val < j.val ∧
      g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ = g ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) ∨
    (∀ i j : Fin n, i.val < k → j.val < k →
      g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ = g ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ → i = j) := by
  intro k hk
  induction k with
  | zero => exact Or.inr fun _ _ hi => absurd hi (Nat.not_lt_zero _)
  | succ m ih =>
    cases ih (Nat.le_of_lt hk) with
    | inl hdup =>
      obtain ⟨i, j, hi, hj, hij, heq⟩ := hdup
      exact Or.inl ⟨i, j, Nat.lt_succ_of_lt hi, Nat.lt_succ_of_lt hj, hij, heq⟩
    | inr hinj =>
      cases scanDup g m hk m (Nat.le_refl m) with
      | inl hex =>
        obtain ⟨i, him, heq⟩ := hex
        exact Or.inl ⟨i, ⟨m, hk⟩, Nat.lt_succ_of_lt him, Nat.lt_succ_self m, him, heq⟩
      | inr hno =>
        refine Or.inr fun i j hi hj heq => ?_
        cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with
        | inl him =>
          cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with
          | inl hjm => exact Fin.ext (him.trans hjm.symm)
          | inr hjl =>
            have h1 : g ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ = g ⟨m, Nat.lt_succ_of_lt hk⟩ := by
              rw [← heq]; exact congrArg g (Fin.ext him)
            exact absurd h1 (hno j hjl)
        | inr hil =>
          cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with
          | inl hjm =>
            have h1 : g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ = g ⟨m, Nat.lt_succ_of_lt hk⟩ := by
              rw [heq]; exact congrArg g (Fin.ext hjm)
            exact absurd h1 (hno i hil)
          | inr hjl => exact hinj i j hil hjl heq

private theorem fin_pigeonhole {n : Nat} (g : Fin (n + 1) → Fin n) :
    ∃ i j : Fin (n + 1), i.val < j.val ∧ g i = g j := by
  cases findDupAux g n (Nat.le_refl n) with
  | inl hdup =>
    obtain ⟨i, j, _, _, hij, heq⟩ := hdup
    exact ⟨⟨i.val, Nat.lt_succ_of_lt i.isLt⟩, ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩, hij, heq⟩
  | inr hinj =>
    let h : Fin n → Fin n := fun i => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
    have hh_inj : ∀ a b : Fin n, h a = h b → a = b := fun a b hab => hinj a b a.isLt b.isLt hab
    obtain ⟨i, hi⟩ := fin_injective_surjective hh_inj (g ⟨n, Nat.lt_succ_self n⟩)
    exact ⟨⟨i.val, Nat.lt_succ_of_lt i.isLt⟩, ⟨n, Nat.lt_succ_self n⟩, i.isLt, hi⟩

private theorem fin_iter_periodic {n : Nat} {f : Fin n → Fin n}
    (hinj : ∀ a b : Fin n, f a = f b → a = b) (z : Fin n) :
    ∃ k : Nat, iter f (k + 1) z = z := by
  let g : Fin (n + 1) → Fin n := fun i => iter f i.val z
  obtain ⟨i, j, hij, heq⟩ := fin_pigeonhole g
  have hcancel : ∀ a b : Nat, iter f a z = iter f (a + b) z → z = iter f b z := by
    intro a b
    induction a with
    | zero => intro h; rw [Nat.zero_add] at h; exact h
    | succ _ ih => intro h; rw [Nat.succ_add] at h; exact ih (hinj _ _ h)
  have hsub : i.val + (j.val - i.val) = j.val := Nat.add_sub_of_le (Nat.le_of_lt hij)
  have heq' : iter f i.val z = iter f (i.val + (j.val - i.val)) z := by rw [hsub]; exact heq
  have hper := (hcancel i.val (j.val - i.val) heq').symm
  have hpos : 0 < j.val - i.val := Nat.sub_pos_of_lt hij
  cases hdiff : j.val - i.val with
  | zero => rw [hdiff] at hpos; cases hpos
  | succ k => rw [hdiff] at hper; exact ⟨k, hper⟩

private theorem fin_inj_le {a b : Nat} (f : Fin a → Fin b)
    (hinj : ∀ x y : Fin a, f x = f y → x = y) : a ≤ b := by
  cases Nat.lt_or_ge b a with
  | inr hle => exact hle
  | inl hgt =>
    have hle : b + 1 ≤ a := hgt
    let g : Fin (b + 1) → Fin b := fun i => f ⟨i.val, Nat.lt_of_lt_of_le i.isLt hle⟩
    obtain ⟨i, j, hij, heq⟩ := fin_pigeonhole g
    have hEq := hinj ⟨i.val, Nat.lt_of_lt_of_le i.isLt hle⟩ ⟨j.val, Nat.lt_of_lt_of_le j.isLt hle⟩ heq
    exact absurd (congrArg Fin.val hEq) (Nat.ne_of_lt hij)

private theorem fin_bij_eq {a b : Nat} (f : Fin a → Fin b) (g : Fin b → Fin a)
    (hfg : ∀ y : Fin b, f (g y) = y) (hgf : ∀ x : Fin a, g (f x) = x) : a = b := by
  have hf_inj : ∀ x y : Fin a, f x = f y → x = y := fun x y h => by
    calc x = g (f x) := (hgf x).symm
         _ = g (f y) := congrArg g h
         _ = y       := hgf y
  have hg_inj : ∀ x y : Fin b, g x = g y → x = y := fun x y h => by
    calc x = f (g x) := (hfg x).symm
         _ = f (g y) := congrArg f h
         _ = y       := hfg y
  exact Nat.le_antisymm (fin_inj_le f hf_inj) (fin_inj_le g hg_inj)

/-! ### `TerNF` Structural Equality & Size Helpers -/

private def terNFBeq : TerNF → TerNF → Bool
  | .atom a, .atom b => a == b
  | .node a1 b1 c1, .node a2 b2 c2 => terNFBeq a1 a2 && terNFBeq b1 b2 && terNFBeq c1 c2
  | _, _ => false

private theorem terNFBeq_refl (x : TerNF) : terNFBeq x x = true := by
  induction x with
  | atom b => cases b <;> rfl
  | node a b c iha ihb ihc =>
    change terNFBeq a a && terNFBeq b b && terNFBeq c c = true
    rw [iha, ihb, ihc]; rfl

private theorem terNFBeq_eq {x y : TerNF} : terNFBeq x y = true → x = y := by
  induction x generalizing y with
  | atom a =>
    cases y with
    | atom b =>
      change (a == b) = true → TerNF.atom a = TerNF.atom b
      cases a <;> cases b <;> intro h <;> first | rfl | cases h
    | node _ _ _ => intro h; cases h
  | node a1 b1 c1 iha ihb ihc =>
    cases y with
    | atom _ => intro h; cases h
    | node a2 b2 c2 =>
      change (terNFBeq a1 a2 && terNFBeq b1 b2 && terNFBeq c1 c2) = true →
             TerNF.node a1 b1 c1 = TerNF.node a2 b2 c2
      intro h
      cases ha : terNFBeq a1 a2 with
      | false => rw [ha] at h; cases h
      | true =>
        cases hb : terNFBeq b1 b2 with
        | false => rw [ha, hb] at h; cases h
        | true =>
          cases hc : terNFBeq c1 c2 with
          | false => rw [ha, hb, hc] at h; cases h
          | true => rw [iha ha, ihb hb, ihc hc]

private theorem terNFBeq_false_of_ne {x y : TerNF} (hne : x ≠ y) : terNFBeq x y = false := by
  cases h : terNFBeq x y with
  | false => rfl
  | true  => exact absurd (terNFBeq_eq h) hne

private def terNFSize : TerNF → Nat
  | .atom _     => 1
  | .node a b c => terNFSize a + terNFSize b + terNFSize c + 1

private theorem terNFSize_lt_left (a b c : TerNF) : terNFSize a < terNFSize (.node a b c) := by
  change terNFSize a < terNFSize a + terNFSize b + terNFSize c + 1
  exact Nat.lt_succ_of_le (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))

private theorem terNFSize_lt_mid (a b c : TerNF) : terNFSize b < terNFSize (.node a b c) := by
  change terNFSize b < terNFSize a + terNFSize b + terNFSize c + 1
  exact Nat.lt_succ_of_le (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _))

private theorem terNFSize_lt_right (a b c : TerNF) : terNFSize c < terNFSize (.node a b c) := by
  change terNFSize c < terNFSize a + terNFSize b + terNFSize c + 1
  exact Nat.lt_succ_of_le (Nat.le_add_left _ _)

private theorem terNF_ne_node_left (a b c : TerNF) : a ≠ .node a b c := fun h =>
  Nat.ne_of_lt (terNFSize_lt_left a b c) (congrArg terNFSize h)

private theorem terNF_ne_node_mid (a b c : TerNF) : b ≠ .node a b c := fun h =>
  Nat.ne_of_lt (terNFSize_lt_mid a b c) (congrArg terNFSize h)

/-! ### 1. Finite-Only `(4 ops, 3 vars)` Pixley (Arithmetical) Single Axiom (`p2`) -/

/-- Universal 2-step idempotence of `p2`: `t x x (t y y (t z x (t z y y))) = z ⊢ t x x x = x`
    (ZERO axioms). -/
theorem p2_idem (α : Type) (t : α → α → α → α)
    (ax : ∀ x y z : α, t x x (t y y (t z x (t z y y))) = z) :
    ∀ x : α, t x x x = x :=
  fun x =>
    let h := congrArg (t x x) (Eq.symm (ax (t x x x) x x))
    let h := h.trans (ax x (t x x x) x)
    h

/-- **Finite-Only `(4 ops, 3 vars)` Single Axiom for Pixley (Arithmetical) Algebras (`[propext]` only):**
    On **every** finite carrier `Fin n`, `t x x (t y y (t z x (t z y y))) = z` is bidirectionally
    equivalent to `IsPixley t` (`t x y y = x ∧ t x x y = y ∧ t x y x = x`). -/
theorem p2_finite_iff_pixley {n : Nat} (t : Fin n → Fin n → Fin n → Fin n) :
    (∀ x y z : Fin n, t x x (t y y (t z x (t z y y))) = z) ↔
    ((∀ x y : Fin n, t x y y = x) ∧
     (∀ x y : Fin n, t x x y = y) ∧
     (∀ x y : Fin n, t x y x = x)) := by
  constructor
  · intro ax
    have hidem : ∀ x : Fin n, t x x x = x := p2_idem (Fin n) t ax
    let L : Fin n → Fin n → Fin n := fun x u => t x x u
    have hL_surj : ∀ x : Fin n, ∀ z : Fin n, ∃ u : Fin n, L x u = z :=
      fun x z => ⟨t x x (t z x (t z x x)), ax x x z⟩
    let P : Fin n → Fin n → Fin n := fun x => finInv (L x)
    have hLP : ∀ x u : Fin n, L x (P x u) = u := fun x => finInv_right (hL_surj x)
    have hPL : ∀ x u : Fin n, P x (L x u) = u := fun x => finInv_left (hL_surj x)
    have hP_inj : ∀ x a b : Fin n, P x a = P x b → a = b := fun x => finInv_inj (hL_surj x)
    have hPxx : ∀ x : Fin n, P x x = x := fun x => by
      calc P x x = P x (L x x) := congrArg (P x) (hidem x).symm
           _     = x           := hPL x x
    have hSol : ∀ x y z : Fin n, t z x (t z y y) = P y (P x z) := fun x y z => by
      have h1 := congrArg (P x) (ax x y z)
      rw [hPL x] at h1
      have h2 := congrArg (P y) h1
      rw [hPL y] at h2
      exact h2
    have hPixP : ∀ x z : Fin n, t z x z = P z (P x z) := fun x z => by
      have h := hSol x z z
      rw [hidem z] at h
      exact h
    have hMalLP : ∀ y z : Fin n, t z y y = P z (P y z) := fun y z => by
      have h := hSol z y z
      change L z (t z y y) = P y (P z z) at h
      rw [hPxx z] at h
      have h2 := congrArg (P z) h
      rw [hPL z] at h2
      exact h2
    have hC1 : ∀ y1 y2 z : Fin n, P y1 z = P y2 z → ∀ x : Fin n, P y1 (P x z) = P y2 (P x z) := by
      intro y1 y2 z hy x
      have hty : t z y1 y1 = t z y2 y2 := by
        rw [hMalLP y1 z, hMalLP y2 z, hy]
      calc P y1 (P x z) = t z x (t z y1 y1) := (hSol x y1 z).symm
           _            = t z x (t z y2 y2) := congrArg (t z x) hty
           _            = P y2 (P x z)      := hSol x y2 z
    have hP_id : ∀ y z : Fin n, P y z = z := by
      intro y z
      let x : Fin n := t z y y
      have hC2 : P y (P x z) = P z (P x z) := by
        calc P y (P x z) = t z x (t z y y) := (hSol x y z).symm
             _           = t z x x         := rfl
             _           = P z (P x z)     := hMalLP x z
      have horb : ∀ k : Nat, P y (iter (P x) (k + 1) z) = P z (iter (P x) (k + 1) z) := by
        intro k
        induction k with
        | zero => exact hC2
        | succ m ih => exact hC1 y z (iter (P x) (m + 1) z) ih x
      obtain ⟨k, hk⟩ := fin_iter_periodic (hP_inj x) z
      have hEq := horb k
      rw [hk, hPxx z] at hEq
      exact hEq
    refine ⟨?_, ?_, ?_⟩
    · intro x y
      rw [hMalLP y x, hP_id y x, hP_id x x]
    · intro x y
      calc t x x y = L x (P x y) := congrArg (L x) (hP_id x y).symm
           _       = y           := hLP x y
    · intro x y
      rw [hPixP y x, hP_id y x, hP_id x x]
  · rintro ⟨hMalL, hMalR, hPix⟩ x y z
    rw [hMalL z y, hPix z x, hMalR y z, hMalR x z]

/-- 3-rule certified-confluent normal-form operation for `p2` on `TerNF` (zero subtypes, zero quotients):
    (1) `t x x x -> x`,
    (2) `t x x (t y y (t y x y)) -> y`,
    (3) `t x x (t y y (t z x (t z y y))) -> z`. -/
def tP2NF (a b c : TerNF) : TerNF :=
  match terNFBeq a b with
  | false => .node a b c
  | true =>
    match terNFBeq a c with
    | true => a
    | false =>
      match c with
      | .node y y' (.node z x' u) =>
        match terNFBeq y y' && terNFBeq a x' with
        | false => .node a b c
        | true =>
          match terNFBeq z y && terNFBeq u y with
          | true => y
          | false =>
            match u with
            | .node z' y'' y''' =>
              match terNFBeq z z' && terNFBeq y y'' && terNFBeq y y''' with
              | true => z
              | false => .node a b c
            | _ => .node a b c
      | _ => .node a b c

private theorem tP2NF_ne_left {a b : TerNF} (hne : a ≠ b) (c : TerNF) :
    tP2NF a b c = .node a b c := by
  unfold tP2NF
  rw [terNFBeq_false_of_ne hne]

private theorem tP2NF_idem (x : TerNF) : tP2NF x x x = x := by
  unfold tP2NF
  rw [terNFBeq_refl x]

private theorem tP2NF_self_node_ne {a u v w : TerNF} (hneUV : u ≠ v) (hneA : a ≠ .node u v w) :
    tP2NF a a (.node u v w) = .node a a (.node u v w) := by
  unfold tP2NF
  rw [terNFBeq_refl a, terNFBeq_false_of_ne hneA]
  cases w with
  | atom _ => rfl
  | node _ _ _ =>
    dsimp only
    rw [terNFBeq_false_of_ne hneUV]
    rfl

/-- **Infinite Separation of `p2` from Pixley (`[propext]` only):**
    `tP2NF` satisfies `p2` identically on the infinite type `TerNF`, yet violates all three
    Pixley axioms (`MalL`, `MalR`, and `Pix`). Together with `p2_finite_iff_pixley`, this
    proves `p2` is a true finite-only Pixley single axiom. -/
theorem p2_infinite_non_pixley :
    (∀ x y z : TerNF, tP2NF x x (tP2NF y y (tP2NF z x (tP2NF z y y))) = z) ∧
    (tP2NF (.atom true) (.atom false) (.atom false) ≠ .atom true) ∧
    (tP2NF (.atom true) (.atom true) (.atom false) ≠ .atom false) ∧
    (tP2NF (.atom true) (.atom false) (.atom true) ≠ .atom true) := by
  refine ⟨fun x y z => ?_, (fun h => by cases h), (fun h => by cases h), (fun h => by cases h)⟩
  cases hzy : terNFBeq z y with
  | true =>
    have hEqZY : z = y := terNFBeq_eq hzy
    subst hEqZY
    rw [tP2NF_idem z]
    cases hzx : terNFBeq z x with
    | true =>
      have hEqZX : z = x := terNFBeq_eq hzx
      subst hEqZX
      rw [tP2NF_idem z, tP2NF_idem z, tP2NF_idem z]
    | false =>
      have hneZX : z ≠ x := fun h => by rw [h, terNFBeq_refl] at hzx; cases hzx
      rw [tP2NF_ne_left hneZX z]
      rw [tP2NF_self_node_ne hneZX (terNF_ne_node_left z x z)]
      unfold tP2NF
      have hneX : x ≠ .node z z (.node z x z) := fun h => by
        have hlt := Nat.lt_trans (terNFSize_lt_mid z x z) (terNFSize_lt_right z z (.node z x z))
        exact Nat.ne_of_lt hlt (congrArg terNFSize h)
      rw [terNFBeq_refl x, terNFBeq_false_of_ne hneX]
      dsimp only
      rw [terNFBeq_refl z, terNFBeq_refl x]
      rfl
  | false =>
    have hneZY : z ≠ y := fun h => by rw [h, terNFBeq_refl] at hzy; cases hzy
    rw [tP2NF_ne_left hneZY y]
    have hstep2 : tP2NF z x (.node z y y) = .node z x (.node z y y) := by
      cases hzx : terNFBeq z x with
      | false =>
        have hneZX : z ≠ x := fun h => by rw [h, terNFBeq_refl] at hzx; cases hzx
        exact tP2NF_ne_left hneZX _
      | true =>
        have hEqZX : z = x := terNFBeq_eq hzx
        subst hEqZX
        exact tP2NF_self_node_ne hneZY (terNF_ne_node_left z y y)
    rw [hstep2]
    have hneY : y ≠ .node z x (.node z y y) := fun h => by
      have hlt := Nat.lt_trans (terNFSize_lt_mid z y y) (terNFSize_lt_right z x (.node z y y))
      exact Nat.ne_of_lt hlt (congrArg terNFSize h)
    have hstep3 :
        (tP2NF y y (.node z x (.node z y y)) = .node y y (.node z x (.node z y y))) ∨
        (x = z ∧ tP2NF y y (.node z x (.node z y y)) = z) := by
      unfold tP2NF
      rw [terNFBeq_refl y, terNFBeq_false_of_ne hneY]
      dsimp only
      cases hzx : terNFBeq z x with
      | false => left; rfl
      | true =>
        have hEqZX : z = x := terNFBeq_eq hzx
        rw [terNFBeq_refl y, terNFBeq_refl z, terNFBeq_false_of_ne hneZY.symm]
        cases hy : y with
        | atom _ => left; rfl
        | node a1 b1 c1 =>
          cases hcond : (terNFBeq z a1 && terNFBeq z b1 && terNFBeq z c1) with
          | true =>
            right
            refine ⟨hEqZX.symm, ?_⟩
            change (match (terNFBeq z a1 && terNFBeq z b1 && terNFBeq z c1) with | true => z | false => _) = z
            rw [hcond]
          | false =>
            left
            change (match (terNFBeq z a1 && terNFBeq z b1 && terNFBeq z c1) with | true => z | false => _) = _
            rw [hcond]
    cases hstep3 with
    | inr hshort =>
      rw [hshort.2, hshort.1, tP2NF_idem z]
    | inl hnorm =>
      rw [hnorm]
      unfold tP2NF
      have hneX : x ≠ .node y y (.node z x (.node z y y)) := fun h => by
        have hlt := Nat.lt_trans (terNFSize_lt_mid z x (.node z y y))
          (terNFSize_lt_right y y (.node z x (.node z y y)))
        exact Nat.ne_of_lt hlt (congrArg terNFSize h)
      have hne_u_y : terNFBeq (.node z y y) y = false :=
        terNFBeq_false_of_ne (fun h => terNF_ne_node_mid z y y h.symm)
      rw [terNFBeq_refl x, terNFBeq_false_of_ne hneX]
      dsimp only
      rw [terNFBeq_refl y, terNFBeq_refl x, hne_u_y, hzy, terNFBeq_refl z]
      rfl

/-! ### 2. Order-7 Pixley-Obstruction Law (`pix43_4`): `t x x (t (t y z (t y x x)) z z) = y` -/

/-- Completely symmetric order-7 affine operation `5x + 5y + 5z (mod 7)` (from the real
    cyclotomic cubic `a³ - a² - 2a + 1 = 0` of `2 cos(2π/7)`). -/
def tPix434Fin7 (x y z : Fin 7) : Fin 7 :=
  ⟨(5 * x.val + 5 * y.val + 5 * z.val) % 7, Nat.mod_lt _ (by decide)⟩

/-- **Order-7 Non-Pixley Model of `pix43_4` (ZERO axioms):**
    While external Z3 confirms `pix43_4` has no non-Pixley models of orders 2–6, the symmetric
    order-7 algebra `5x + 5y + 5z (mod 7)` satisfies `pix43_4` identically and violates all
    three Pixley axioms (`MalL`, `MalR`, `Pix`). -/
theorem pix43_4_order7_nonpixley :
    (∀ x y z : Fin 7, tPix434Fin7 x x (tPix434Fin7 (tPix434Fin7 y z (tPix434Fin7 y x x)) z z) = y) ∧
    (tPix434Fin7 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨1, by decide⟩ ≠ ⟨0, by decide⟩) ∧
    (tPix434Fin7 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩ ≠ ⟨1, by decide⟩) ∧
    (tPix434Fin7 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩ ≠ ⟨0, by decide⟩) := by
  decide

/-- Non-overlapping 1-rule normal-form operation for `pix43_4` on `TerNF`. -/
def tPix434NF : TerNF → TerNF → TerNF → TerNF
  | x, x', .node (.node y z (.node y' x'' x''')) z' z'' =>
    match terNFBeq x x' && terNFBeq x x'' && terNFBeq x x''' &&
          terNFBeq y y' && terNFBeq z z' && terNFBeq z z'' with
    | true  => y
    | false => .node x x' (.node (.node y z (.node y' x'' x''')) z' z'')
  | a, b, c => .node a b c

private theorem tPix434NF_step1 (y x : TerNF) : tPix434NF y x x = .node y x x := by
  cases x with
  | atom _ => rfl
  | node m z' z'' =>
    cases m with
    | atom _ => rfl
    | node y' z r =>
      cases r with
      | atom _ => rfl
      | node y'' x'' x''' =>
        change (match terNFBeq y (.node (.node y' z (.node y'' x'' x''')) z' z'') &&
                      terNFBeq y x'' && terNFBeq y x''' &&
                      terNFBeq y' y'' && terNFBeq z z' && terNFBeq z z'' with
                | true => y'
                | false => TerNF.node y (.node (.node y' z (.node y'' x'' x''')) z' z'')
                             (.node (.node y' z (.node y'' x'' x''')) z' z'')) = _
        cases h1 : terNFBeq y (.node (.node y' z (.node y'' x'' x''')) z' z'') with
        | false => rfl
        | true =>
          have hEq := terNFBeq_eq h1
          have hne : TerNF.node (.node y' z (.node y'' x'' x''')) z' z'' ≠ x'' := fun heq => by
            have h1lt := terNFSize_lt_left y'' x'' x'''
            have h2lt := terNFSize_lt_mid y'' x'' x'''
            have h3lt := terNFSize_lt_right y' z (.node y'' x'' x''')
            have h4lt := terNFSize_lt_left (.node y' z (.node y'' x'' x''')) z' z''
            exact Nat.ne_of_lt (Nat.lt_trans h2lt (Nat.lt_trans h3lt h4lt)) (congrArg terNFSize heq.symm)
          rw [hEq, terNFBeq_false_of_ne hne]
          rfl

private theorem tPix434NF_step2 (y z x : TerNF) :
    tPix434NF y z (.node y x x) = .node y z (.node y x x) := by
  cases y with
  | atom _ => rfl
  | node y' z' r =>
    cases r with
    | atom _ => rfl
    | node y'' x'' x''' =>
      change (match terNFBeq (.node y' z' (.node y'' x'' x''')) z &&
                    terNFBeq (.node y' z' (.node y'' x'' x''')) x'' &&
                    terNFBeq (.node y' z' (.node y'' x'' x''')) x''' &&
                    terNFBeq y' y'' && terNFBeq z' x && terNFBeq z' x with
              | true => y'
              | false => _) = _
      have hne : TerNF.node y' z' (.node y'' x'' x''') ≠ x'' := fun heq => by
        have hlt := Nat.lt_trans (terNFSize_lt_mid y'' x'' x''') (terNFSize_lt_right y' z' (.node y'' x'' x'''))
        exact Nat.ne_of_lt hlt (congrArg terNFSize heq.symm)
      rw [terNFBeq_false_of_ne hne]
      cases terNFBeq (.node y' z' (.node y'' x'' x''')) z <;> rfl

private theorem tPix434NF_step3 (y z x : TerNF) :
    tPix434NF (.node y z (.node y x x)) z z = .node (.node y z (.node y x x)) z z := by
  cases z with
  | atom _ => rfl
  | node m u1 u2 =>
    cases m with
    | atom _ => rfl
    | node a b r =>
      cases r with
      | atom _ => rfl
      | node a' c1 c2 =>
        change (match terNFBeq (.node y (.node (.node a b (.node a' c1 c2)) u1 u2)
                        (.node y x x)) (.node (.node a b (.node a' c1 c2)) u1 u2) &&
                      terNFBeq (.node y (.node (.node a b (.node a' c1 c2)) u1 u2)
                        (.node y x x)) c1 &&
                      terNFBeq (.node y (.node (.node a b (.node a' c1 c2)) u1 u2)
                        (.node y x x)) c2 &&
                      terNFBeq a a' && terNFBeq b u1 && terNFBeq b u2 with
                | true => a
                | false => _) = _
        have hne : TerNF.node y (.node (.node a b (.node a' c1 c2)) u1 u2) (.node y x x) ≠
            .node (.node a b (.node a' c1 c2)) u1 u2 := fun heq =>
          terNF_ne_node_mid y (.node (.node a b (.node a' c1 c2)) u1 u2) (.node y x x) heq.symm
        rw [terNFBeq_false_of_ne hne]
        rfl

/-- **Unconditional Infinite Non-Pixley Model of `pix43_4` (`[propext]` only):**
    `tPix434NF` satisfies `pix43_4` identically on `TerNF` while violating `MalL`, `MalR`, and `Pix`. -/
theorem pix43_4_infinite_nonpixley :
    (∀ x y z : TerNF, tPix434NF x x (tPix434NF (tPix434NF y z (tPix434NF y x x)) z z) = y) ∧
    (tPix434NF (.atom true) (.atom false) (.atom false) ≠ .atom true) ∧
    (tPix434NF (.atom true) (.atom true) (.atom false) ≠ .atom false) ∧
    (tPix434NF (.atom true) (.atom false) (.atom true) ≠ .atom true) := by
  refine ⟨fun x y z => ?_, (fun h => by cases h), (fun h => by cases h), (fun h => by cases h)⟩
  rw [tPix434NF_step1 y x, tPix434NF_step2 y z x, tPix434NF_step3 y z x]
  change (match terNFBeq x x && terNFBeq x x && terNFBeq x x &&
                terNFBeq y y && terNFBeq z z && terNFBeq z z with
          | true => y
          | false => _) = y
  rw [terNFBeq_refl x, terNFBeq_refl y, terNFBeq_refl z]
  rfl

/-! ### 3. Order-5 Binary Characteristic-17 Distributive Quasigroup Law (`gap17_1`) -/

/-- `gap17_1` universally implies idempotence `op x x = x` (5 steps, ZERO axioms). -/
theorem gap17_1_idem (α : Type) (op : α → α → α)
    (ax : ∀ x y z : α, op x (op y (op y (op z (op y x)))) = z) :
    ∀ x : α, op x x = x :=
  fun x =>
    let h := congrArg (op x) (Eq.symm (ax (op (op x (op x x)) (op x x)) x x))
    let h := h.trans (congrArg (op x) (congrArg (op (op (op x (op x x)) (op x x))) (congrArg (op x) (ax x x (op x (op x x))))))
    let h := h.trans (congrArg (op x) (congrFun (congrArg op (congrArg (op (op x (op x x))) (congrArg (op x) (Eq.symm (ax x x x))))) (op x (op x (op x x)))))
    let h := h.trans (congrArg (op x) (congrFun (congrArg op (ax (op x (op x x)) x x)) (op x (op x (op x x)))))
    let h := h.trans (ax x x x)
    h

/-- `gap17_1` universally implies left-distributivity `op (op x y) (op x z) = op x (op y z)`
    (5 steps, ZERO axioms). -/
theorem gap17_1_ldist (α : Type) (op : α → α → α)
    (ax : ∀ x y z : α, op x (op y (op y (op z (op y x)))) = z) :
    ∀ x y z : α, op (op x y) (op x z) = op x (op y z) :=
  fun x y z =>
    let h := congrArg (op (op x y)) (congrArg (op x) (Eq.symm (ax x x z)))
    let h := h.trans (congrArg (op (op x y)) (congrArg (op x) (congrArg (op x) (Eq.symm (ax (op x (op y (op x (op x (op x (op z (op x x))))))) x (op x (op x (op z (op x x)))))))))
    let h := h.trans (congrArg (op (op x y)) (congrArg (op x) (congrArg (op x) (congrArg (op (op x (op y (op x (op x (op x (op z (op x x)))))))) (congrArg (op x) (congrArg (op x) (ax (op x (op x (op z (op x x)))) x y)))))))
    let h := h.trans (ax (op x y) x (op x (op y (op x (op x (op x (op z (op x x))))))))
    let h := h.trans (congrArg (op x) (congrArg (op y) (ax x x z)))
    h

/-- `gap17_1` universally implies `op x (op x (op x (op y x))) = y` (ZERO axioms). -/
theorem gap17_1_L3R (α : Type) (op : α → α → α)
    (ax : ∀ x y z : α, op x (op y (op y (op z (op y x)))) = z) :
    ∀ x y : α, op x (op x (op x (op y x))) = y := fun x y => by
  have hidem := gap17_1_idem α op ax
  have h := ax x x y
  rw [hidem x] at h
  exact h

/-- `gap17_1` universally implies flexibility `op (op x y) x = op x (op y x)` (ZERO axioms). -/
theorem gap17_1_flex1 (α : Type) (op : α → α → α)
    (ax : ∀ x y z : α, op x (op y (op y (op z (op y x)))) = z) :
    ∀ x y : α, op (op x y) x = op x (op y x) :=
  fun x y =>
    let h := congrArg (op (op x y)) (Eq.symm (ax (op y (op x x)) x x))
    let h := h.trans (congrArg (op (op x y)) (congrArg (op (op y (op x x))) (congrArg (op x) (ax x x y))))
    let h := h.trans (congrArg (op (op x y)) (congrFun (congrArg op (congrArg (op y) (congrArg (op x) (Eq.symm (ax (op (op x (op x x)) (op x x)) x x))))) (op x y)))
    let h := h.trans (congrArg (op (op x y)) (congrFun (congrArg op (congrArg (op y) (congrArg (op x) (congrArg (op (op (op x (op x x)) (op x x))) (congrArg (op x) (ax x x (op x (op x x)))))))) (op x y)))
    let h := h.trans (congrArg (op (op x y)) (congrFun (congrArg op (congrArg (op y) (congrArg (op x) (congrFun (congrArg op (congrArg (op (op x (op x x))) (congrArg (op x) (Eq.symm (ax x x x))))) (op x (op x (op x x))))))) (op x y)))
    let h := h.trans (congrArg (op (op x y)) (congrFun (congrArg op (congrArg (op y) (congrArg (op x) (congrFun (congrArg op (ax (op x (op x x)) x x)) (op x (op x (op x x))))))) (op x y)))
    let h := h.trans (congrArg (op (op x y)) (congrFun (congrArg op (congrArg (op y) (ax x x x))) (op x y)))
    let h := h.trans (congrArg (op (op x y)) (congrArg (op (op y x)) (Eq.symm (ax (op x y) (op x y) (op x y)))))
    let h := h.trans (congrArg (op (op x y)) (congrArg (op (op y x)) (congrArg (op (op x y)) (congrFun (congrArg op (Eq.symm (ax (op (op x y) (op (op x y) (op x y))) (op x y) (op x y)))) (op (op x y) (op (op x y) (op (op x y) (op x y))))))))
    let h := h.trans (congrArg (op (op x y)) (congrArg (op (op y x)) (congrArg (op (op x y)) (congrFun (congrArg op (congrArg (op (op (op x y) (op (op x y) (op x y)))) (congrArg (op (op x y)) (ax (op x y) (op x y) (op x y))))) (op (op x y) (op (op x y) (op (op x y) (op x y))))))))
    let h := h.trans (congrArg (op (op x y)) (congrArg (op (op y x)) (congrArg (op (op x y)) (congrArg (op (op (op (op x y) (op (op x y) (op x y))) (op (op x y) (op x y)))) (congrArg (op (op x y)) (Eq.symm (ax (op x y) (op x y) (op (op x y) (op (op x y) (op x y))))))))))
    let h := h.trans (congrArg (op (op x y)) (congrArg (op (op y x)) (congrArg (op (op x y)) (ax (op (op (op x y) (op (op x y) (op x y))) (op (op x y) (op x y))) (op x y) (op x y)))))
    let h := h.trans (Eq.symm (ax (op (op x y) (op (op y x) (op (op x y) (op x y)))) (op (op x y) (op (op y x) (op (op x y) (op x y)))) (op (op x y) (op (op y x) (op (op x y) (op x y))))))
    let h := h.trans (congrArg (op (op (op x y) (op (op y x) (op (op x y) (op x y))))) (congrFun (congrArg op (Eq.symm (ax (op (op (op x y) (op (op y x) (op (op x y) (op x y)))) (op (op (op x y) (op (op y x) (op (op x y) (op x y)))) (op (op x y) (op (op y x) (op (op x y) (op x y)))))) (op (op x y) (op (op y x) (op (op x y) (op x y)))) (op (op x y) (op (op y x) (op (op x y) (op x y))))))) (op (op (op x y) (op (op y x) (op (op x y) (op x y)))) (op (op (op x y) (op (op y x) (op (op x y) (op x y)))) (op (op (op x y) (op (op y x) (op (op x y) (op x y)))) (op (op x y) (op (op y x) (op (op x y) (op x y)))))))))
    let h := h.trans (congrArg (op (op (op x y) (op (op y x) (op (op x y) (op x y))))) (congrFun (congrArg op (congrArg (op (op (op (op x y) (op (op y x) (op (op x y) (op x y)))) (op (op (op x y) (op (op y x) (op (op x y) (op x y)))) (op (op x y) (op (op y x) (op (op x y) (op x y))))))) (congrArg (op (op (op x y) (op (op y x) (op (op x y) (op x y))))) (ax (op (op x y) (op (op y x) (op (op x y) (op x y)))) (op (op x y) (op (op y x) (op (op x y) (op x y)))) (op (op x y) (op (op y x) (op (op x y) (op x y)))))))) (op (op (op x y) (op (op y x) (op (op x y) (op x y)))) (op (op (op x y) (op (op y x) (op (op x y) (op x y)))) (op (op (op x y) (op (op y x) (op (op x y) (op x y)))) (op (op x y) (op (op y x) (op (op x y) (op x y)))))))))
    let h := h.trans (congrArg (op (op (op x y) (op (op y x) (op (op x y) (op x y))))) (congrArg (op (op (op (op (op x y) (op (op y x) (op (op x y) (op x y)))) (op (op (op x y) (op (op y x) (op (op x y) (op x y)))) (op (op x y) (op (op y x) (op (op x y) (op x y)))))) (op (op (op x y) (op (op y x) (op (op x y) (op x y)))) (op (op x y) (op (op y x) (op (op x y) (op x y))))))) (congrArg (op (op (op x y) (op (op y x) (op (op x y) (op x y))))) (Eq.symm (ax (op (op x y) (op (op y x) (op (op x y) (op x y)))) (op (op x y) (op (op y x) (op (op x y) (op x y)))) (op (op (op x y) (op (op y x) (op (op x y) (op x y)))) (op (op (op x y) (op (op y x) (op (op x y) (op x y)))) (op (op x y) (op (op y x) (op (op x y) (op x y)))))))))))
    let h := h.trans (congrArg (op (op (op x y) (op (op y x) (op (op x y) (op x y))))) (ax (op (op (op (op x y) (op (op y x) (op (op x y) (op x y)))) (op (op (op x y) (op (op y x) (op (op x y) (op x y)))) (op (op x y) (op (op y x) (op (op x y) (op x y)))))) (op (op (op x y) (op (op y x) (op (op x y) (op x y)))) (op (op x y) (op (op y x) (op (op x y) (op x y)))))) (op (op x y) (op (op y x) (op (op x y) (op x y)))) (op (op x y) (op (op y x) (op (op x y) (op x y))))))
    let h := h.trans (Eq.symm (ax (op (op y x) (op (op x y) (op x y))) (op x y) (op (op (op x y) (op (op y x) (op (op x y) (op x y)))) (op (op x y) (op (op y x) (op (op x y) (op x y)))))))
    let h := h.trans (congrArg (op (op (op y x) (op (op x y) (op x y)))) (congrArg (op (op x y)) (congrArg (op (op x y)) (congrArg (op (op (op (op x y) (op (op y x) (op (op x y) (op x y)))) (op (op x y) (op (op y x) (op (op x y) (op x y)))))) (Eq.symm (ax (op (op x y) (op (op y x) (op (op x y) (op x y)))) (op (op x y) (op (op y x) (op (op x y) (op x y)))) (op (op x y) (op (op y x) (op (op x y) (op x y))))))))))
    let h := h.trans (congrArg (op (op (op y x) (op (op x y) (op x y)))) (congrArg (op (op x y)) (congrArg (op (op x y)) (ax (op (op (op x y) (op (op y x) (op (op x y) (op x y)))) (op (op x y) (op (op y x) (op (op x y) (op x y))))) (op (op x y) (op (op y x) (op (op x y) (op x y)))) (op (op x y) (op (op y x) (op (op x y) (op x y))))))))
    let h := h.trans (congrArg (op (op (op y x) (op (op x y) (op x y)))) (ax (op x y) (op x y) (op y x)))
    let h := h.trans (congrFun (congrArg op (congrArg (op (op y x)) (congrArg (op (op x y)) (Eq.symm (ax (op (op (op x y) (op (op x y) (op x y))) (op (op x y) (op x y))) (op x y) (op x y)))))) (op y x))
    let h := h.trans (congrFun (congrArg op (congrArg (op (op y x)) (congrArg (op (op x y)) (congrArg (op (op (op (op x y) (op (op x y) (op x y))) (op (op x y) (op x y)))) (congrArg (op (op x y)) (ax (op x y) (op x y) (op (op x y) (op (op x y) (op x y))))))))) (op y x))
    let h := h.trans (congrFun (congrArg op (congrArg (op (op y x)) (congrArg (op (op x y)) (congrFun (congrArg op (congrArg (op (op (op x y) (op (op x y) (op x y)))) (congrArg (op (op x y)) (Eq.symm (ax (op x y) (op x y) (op x y)))))) (op (op x y) (op (op x y) (op (op x y) (op x y)))))))) (op y x))
    let h := h.trans (congrFun (congrArg op (congrArg (op (op y x)) (congrArg (op (op x y)) (congrFun (congrArg op (ax (op (op x y) (op (op x y) (op x y))) (op x y) (op x y))) (op (op x y) (op (op x y) (op (op x y) (op x y)))))))) (op y x))
    let h := h.trans (congrFun (congrArg op (congrArg (op (op y x)) (ax (op x y) (op x y) (op x y)))) (op y x))
    let h := h.trans (congrFun (congrArg op (congrFun (congrArg op (congrArg (op y) (Eq.symm (ax x x x)))) (op x y))) (op y x))
    let h := h.trans (congrFun (congrArg op (congrFun (congrArg op (congrArg (op y) (congrArg (op x) (congrFun (congrArg op (Eq.symm (ax (op x (op x x)) x x))) (op x (op x (op x x))))))) (op x y))) (op y x))
    let h := h.trans (congrFun (congrArg op (congrFun (congrArg op (congrArg (op y) (congrArg (op x) (congrFun (congrArg op (congrArg (op (op x (op x x))) (congrArg (op x) (ax x x x)))) (op x (op x (op x x))))))) (op x y))) (op y x))
    let h := h.trans (congrFun (congrArg op (congrFun (congrArg op (congrArg (op y) (congrArg (op x) (congrArg (op (op (op x (op x x)) (op x x))) (congrArg (op x) (Eq.symm (ax x x (op x (op x x))))))))) (op x y))) (op y x))
    let h := h.trans (congrFun (congrArg op (congrFun (congrArg op (congrArg (op y) (congrArg (op x) (ax (op (op x (op x x)) (op x x)) x x)))) (op x y))) (op y x))
    let h := h.trans (congrFun (congrArg op (congrArg (op (op y (op x x))) (congrArg (op x) (Eq.symm (ax x x y))))) (op y x))
    let h := h.trans (congrFun (congrArg op (ax (op y (op x x)) x x)) (op y x))
    h

/-- `gap17_1` universally implies symmetric flexibility `op x (op y x) = op y (op x y)` (ZERO axioms). -/
theorem gap17_1_flex2 (α : Type) (op : α → α → α)
    (ax : ∀ x y z : α, op x (op y (op y (op z (op y x)))) = z) :
    ∀ x y : α, op x (op y x) = op y (op x y) :=
  fun x y =>
    let h := congrArg (op x) (congrArg (op y) (Eq.symm (ax x x x)))
    let h := h.trans (congrArg (op x) (congrArg (op y) (congrArg (op x) (congrFun (congrArg op (Eq.symm (ax (op x (op x x)) x x))) (op x (op x (op x x)))))))
    let h := h.trans (congrArg (op x) (congrArg (op y) (congrArg (op x) (congrFun (congrArg op (congrArg (op (op x (op x x))) (congrArg (op x) (ax x x x)))) (op x (op x (op x x)))))))
    let h := h.trans (congrArg (op x) (congrArg (op y) (congrArg (op x) (congrArg (op (op (op x (op x x)) (op x x))) (congrArg (op x) (Eq.symm (ax x x (op x (op x x)))))))))
    let h := h.trans (congrArg (op x) (congrArg (op y) (congrArg (op x) (ax (op (op x (op x x)) (op x x)) x x))))
    let h := h.trans (congrArg (op x) (congrFun (congrArg op (Eq.symm (ax (op y (op x (op y y))) y y))) (op x x)))
    let h := h.trans (congrArg (op x) (congrFun (congrArg op (congrArg (op (op y (op x (op y y)))) (congrArg (op y) (congrArg (op y) (ax y y x))))) (op x x)))
    let h := h.trans (congrArg (op x) (congrFun (congrArg op (congrFun (congrArg op (congrArg (op y) (congrArg (op x) (Eq.symm (ax y x (op y y)))))) (op y (op y x)))) (op x x)))
    let h := h.trans (congrArg (op x) (congrFun (congrArg op (congrArg (op (op y (op x (op y (op x (op x (op (op y y) (op x y)))))))) (congrArg (op y) (congrArg (op y) (Eq.symm (ax (op x (op x (op (op y y) (op x y)))) y x)))))) (op x x)))
    let h := h.trans (congrArg (op x) (congrFun (congrArg op (ax (op y (op x (op y (op x (op x (op (op y y) (op x y))))))) y (op x (op x (op (op y y) (op x y)))))) (op x x)))
    let h := h.trans (Eq.symm (ax (op x (op x (op x (op (op y y) (op x y))))) x (op x (op (op x (op x (op (op y y) (op x y)))) (op x x)))))
    let h := h.trans (congrArg (op (op x (op x (op x (op (op y y) (op x y)))))) (congrArg (op x) (congrArg (op x) (congrArg (op (op x (op (op x (op x (op (op y y) (op x y)))) (op x x)))) (congrArg (op x) (congrArg (op x) (Eq.symm (ax x x (op x (op x (op (op y y) (op x y))))))))))))
    let h := h.trans (congrArg (op (op x (op x (op x (op (op y y) (op x y)))))) (congrArg (op x) (congrArg (op x) (ax (op x (op (op x (op x (op (op y y) (op x y)))) (op x x))) x x))))
    let h := h.trans (congrArg (op (op x (op x (op x (op (op y y) (op x y)))))) (congrArg (op x) (congrArg (op x) (Eq.symm (ax (op (op y y) (op x y)) x x)))))
    let h := h.trans (ax (op x (op x (op x (op (op y y) (op x y))))) x (op (op y y) (op x y)))
    let h := h.trans (congrFun (congrArg op (congrArg (op y) (Eq.symm (ax (op (op y (op y y)) (op y y)) y y)))) (op x y))
    let h := h.trans (congrFun (congrArg op (congrArg (op y) (congrArg (op (op (op y (op y y)) (op y y))) (congrArg (op y) (ax y y (op y (op y y))))))) (op x y))
    let h := h.trans (congrFun (congrArg op (congrArg (op y) (congrFun (congrArg op (congrArg (op (op y (op y y))) (congrArg (op y) (Eq.symm (ax y y y))))) (op y (op y (op y y)))))) (op x y))
    let h := h.trans (congrFun (congrArg op (congrArg (op y) (congrFun (congrArg op (ax (op y (op y y)) y y)) (op y (op y (op y y)))))) (op x y))
    let h := h.trans (congrFun (congrArg op (ax y y y)) (op x y))
    h

/-- `gap17_1` universally implies right-distributivity `op (op x y) z = op (op x z) (op y z)`
    (8 steps, ZERO axioms). -/
theorem gap17_1_rdist (α : Type) (op : α → α → α)
    (ax : ∀ x y z : α, op x (op y (op y (op z (op y x)))) = z) :
    ∀ x y z : α, op (op x y) z = op (op x z) (op y z) := by
  have hldist := gap17_1_ldist α op ax
  have hflex2 := gap17_1_flex2 α op ax
  intro x y z
  calc op (op x y) z
      = op (op x z) (op (op x y) (op (op x y) (op (op (op x y) z) (op (op x y) (op x z))))) :=
          (ax (op x z) (op x y) (op (op x y) z)).symm
    _ = op (op x z) (op (op x y) (op (op x y) (op (op x y) (op z (op x z))))) := by
          rw [hldist (op x y) z (op x z)]
    _ = op (op x z) (op (op x y) (op (op x y) (op (op x y) (op x (op z x))))) := by
          rw [hflex2 z x]
    _ = op (op x z) (op (op x y) (op (op x y) (op x (op y (op z x))))) := by
          rw [hldist x y (op z x)]
    _ = op (op x z) (op (op x y) (op x (op y (op y (op z x))))) := by
          rw [hldist x y (op y (op z x))]
    _ = op (op x z) (op x (op y (op y (op y (op z x))))) := by
          rw [hldist x y (op y (op y (op z x)))]
    _ = op (op x z) (op x (op y (op y (op (op y z) (op y x))))) := by
          rw [← hldist y z x]
    _ = op (op x z) (op y z) := congrArg (op (op x z)) (ax x y (op y z))

/-- `gap17_1` universally implies middle-commutativity `op (op x y) (op z x) = op (op x z) (op y x)`
    (ZERO axioms). -/
theorem gap17_1_tri1 (α : Type) (op : α → α → α)
    (ax : ∀ x y z : α, op x (op y (op y (op z (op y x)))) = z) :
    ∀ x y z : α, op (op x y) (op z x) = op (op x z) (op y x) := by
  have hldist := gap17_1_ldist α op ax
  have hL3R   := gap17_1_L3R α op ax
  have hflex2 := gap17_1_flex2 α op ax
  have hL2F : ∀ x y : α, op x (op x (op y (op x y))) = y := fun x y => by
    rw [← hflex2 x y]; exact hL3R x y
  intro x y z
  let A := op x (op y (op y (op (op x y) (op z x))))
  calc op (op x y) (op z x)
      = op A (op y (op y (op (op (op x y) (op z x)) (op y A)))) :=
          (ax A y (op (op x y) (op z x))).symm
    _ = op A (op y (op (op y (op (op x y) (op z x))) (op y (op y A)))) := by
          rw [← hldist y (op (op x y) (op z x)) (op y A)]
    _ = op A (op y x) := by
          have hsub := ax (op y (op (op x y) (op z x))) y x
          exact congrArg (op A) (congrArg (op y) hsub)
    _ = op (op x (op y (op y (op (op x y) (op z (op (op z (op y (op z y))) (op z (op z (op x (op z (op z (op y (op z y))))))))))))) (op y x) := by
          have hz := (ax (op z (op y (op z y))) z x).symm
          exact congrFun (congrArg op (congrArg (op x) (congrArg (op y) (congrArg (op y) (congrArg (op (op x y)) (congrArg (op z) hz)))))) (op y x)
    _ = op (op x (op y (op y (op (op x y) (op z (op (op z (op y (op z y))) (op z (op z (op x y))))))))) (op y x) := by
          rw [hL2F z y]
    _ = op (op x (op y (op y (op (op x y) (op z (op z (op (op y (op z y)) (op z (op x y))))))))) (op y x) := by
          rw [hldist z (op y (op z y)) (op z (op x y))]
    _ = op (op x (op y (op y (op y (op z y))))) (op y x) := by
          have hsub := ax (op x y) z (op y (op z y))
          -- Wait: `op (op x y) (op z (op z (op (op y (op z y)) (op z (op x y))))) = op y (op z y)`!
          rw [hsub]
    _ = op (op x z) (op y x) := by
          rw [hL3R y z]

/-- **Two-Sided Distributive Quasigroup Theorem for `gap17_1` (ZERO axioms):**
    Every model `(α, op)` of `gap17_1` (finite OR infinite) is an idempotent, left- and
    right-distributive quasigroup with explicit polynomial two-sided inverses for all
    left and right translations: `L_x⁻¹(y) = op x (op x (op y x))` and
    `R_x⁻¹(y) = op x (op x (op x y))`. -/
theorem gap17_1_quasigroup (α : Type) (op : α → α → α)
    (ax : ∀ x y z : α, op x (op y (op y (op z (op y x)))) = z) :
    (∀ x : α, op x x = x) ∧
    (∀ x y z : α, op x (op y z) = op (op x y) (op x z)) ∧
    (∀ x y z : α, op (op x y) z = op (op x z) (op y z)) ∧
    (∀ x y : α, op x (op x (op x (op y x))) = y) ∧
    (∀ x y : α, op x (op x (op (op x y) x)) = y) ∧
    (∀ x y : α, op (op x (op x (op x y))) x = y) := by
  have hidem  := gap17_1_idem α op ax
  have hldist := gap17_1_ldist α op ax
  have hrdist := gap17_1_rdist α op ax
  have hflex1 := gap17_1_flex1 α op ax
  have hL3R   := gap17_1_L3R α op ax
  refine ⟨hidem, fun x y z => (hldist x y z).symm, hrdist, hL3R, ?_, ?_⟩
  · intro x y
    rw [hflex1 x y]
    exact hL3R x y
  · intro x y
    calc op (op x (op x (op x y))) x
        = op x (op (op x (op x y)) x) := hflex1 x (op x (op x y))
      _ = op x (op x (op (op x y) x)) := congrArg (op x) (hflex1 x (op x y))
      _ = op x (op x (op x (op y x))) := congrArg (op x) (congrArg (op x) (hflex1 x y))
      _ = y                           := hL3R x y

private def addN {α : Type} (add : α → α → α) (zero : α) : Nat → α → α
  | 0, _     => zero
  | k + 1, x => add x (addN add zero k x)

/-- **Characteristic-17 Theorem for Medial Models of `gap17_1` (ZERO axioms):**
    In any medial model `(α, op)` of `gap17_1` with basepoint `e0`, the Toyoda-Bruck isotope
    `add x y = op (e0*(e0*(e0*x))) (e0*(e0*(y*e0)))` is an Abelian group with identity `e0`,
    `op x y = add (phi x) (psi y)` for `phi x = op x e0` and `psi y = op e0 y`, and
    `psi` satisfies `ψ²(x) = x + x` and **`17 • x = e0`** identically for every `x : α`. -/
theorem gap17_1_medial_forces_char17 (α : Type) (op : α → α → α) (e0 : α)
    (ax : ∀ x y z : α, op x (op y (op y (op z (op y x)))) = z)
    (hmed : ∀ a b c d : α, op (op a b) (op c d) = op (op a c) (op b d)) :
    let phi    : α → α     := fun x => op x e0
    let phiInv : α → α     := fun x => op e0 (op e0 (op e0 x))
    let psi    : α → α     := fun x => op e0 x
    let psiInv : α → α     := fun x => op e0 (op e0 (op x e0))
    let add    : α → α → α := fun x y => op (phiInv x) (psiInv y)
    (∀ x : α, add x e0 = x) ∧
    (∀ x : α, add e0 x = x) ∧
    (∀ x y : α, add x y = add y x) ∧
    (∀ x y z : α, add (add x y) z = add x (add y z)) ∧
    (∀ x : α, ∃ y : α, add x y = e0) ∧
    (∀ x y : α, op x y = add (phi x) (psi y)) ∧
    (∀ x : α, psi (psi x) = add x x) ∧
    (∀ x : α, addN add e0 17 x = e0) := by
  have ⟨hidem, hldist, hrdist, hL3R, hL2RL, hRL3⟩ := gap17_1_quasigroup α op ax
  have hflex1 := gap17_1_flex1 α op ax
  have htri1  := gap17_1_tri1 α op ax
  intro phi phiInv psi psiInv add
  have hphi_phiInv : ∀ x, phi (phiInv x) = x := fun x => hRL3 e0 x
  have hphiInv_phi : ∀ x, phiInv (phi x) = x := fun x => hL3R e0 x
  have hpsi_psiInv : ∀ x, psi (psiInv x) = x := fun x => hL3R e0 x
  have hpsiInv_psi : ∀ x, psiInv (psi x) = x := fun x => hL2RL e0 x
  have hphi_e0 : phi e0 = e0 := hidem e0
  have hpsi_e0 : psi e0 = e0 := hidem e0
  have hphiInv_e0 : phiInv e0 = e0 := by
    change op e0 (op e0 (op e0 e0)) = e0; rw [hidem e0, hidem e0, hidem e0]
  have hpsiInv_e0 : psiInv e0 = e0 := by
    change op e0 (op e0 (op e0 e0)) = e0; rw [hidem e0, hidem e0, hidem e0]
  have hphi_psi : ∀ x, phi (psi x) = psi (phi x) := fun x => hflex1 e0 x
  have hphiInv_op : ∀ a b, phiInv (op a b) = op (phiInv a) (phiInv b) := fun a b => by
    change op e0 (op e0 (op e0 (op a b))) = op (op e0 (op e0 (op e0 a))) (op e0 (op e0 (op e0 b)))
    rw [hldist e0 a b, hldist e0 (op e0 a) (op e0 b), hldist e0 (op e0 (op e0 a)) (op e0 (op e0 b))]
  have hpsiInv_op : ∀ a b, psiInv (op a b) = op (psiInv a) (psiInv b) := fun a b => by
    change op e0 (op e0 (op (op a b) e0)) = op (op e0 (op e0 (op a e0))) (op e0 (op e0 (op b e0)))
    rw [hrdist a b e0, hldist e0 (op a e0) (op b e0), hldist e0 (op e0 (op a e0)) (op e0 (op b e0))]
  have hphiInv_psiInv : ∀ x, phiInv (psiInv x) = psiInv (phiInv x) := fun x => by
    have h := congrArg phiInv (congrArg psiInv (hphi_psi (phiInv (psiInv x))).symm)
    -- Direct check via hflex1:
    change op e0 (op e0 (op e0 (op e0 (op e0 (op x e0))))) = op e0 (op e0 (op (op e0 (op e0 (op e0 x))) e0))
    rw [hflex1 e0 (op e0 (op e0 x)), hflex1 e0 (op e0 x), hflex1 e0 x]
  have hop_add : ∀ x y, op x y = add (phi x) (psi y) := fun x y => by
    change op x y = op (phiInv (phi x)) (psiInv (psi y))
    rw [hphiInv_phi x, hpsiInv_psi y]
  have hadd_e0 : ∀ x, add x e0 = x := fun x => by
    change op (phiInv x) (psiInv e0) = x
    rw [hpsiInv_e0]; exact hphi_phiInv x
  have he0_add : ∀ x, add e0 x = x := fun x => by
    change op (phiInv e0) (psiInv x) = x
    rw [hphiInv_e0]; exact hpsi_psiInv x
  have hpsi_add : ∀ x y, psi (add x y) = add (psi x) (psi y) := fun x y => by
    calc psi (add x y)
        = op e0 (op (phiInv x) (psiInv y)) := rfl
      _ = op (op e0 (phiInv x)) (op e0 (psiInv y)) := hldist e0 (phiInv x) (psiInv y)
      _ = op (phiInv (psi x)) (psiInv (psi y)) := by
            have h1 : op e0 (phiInv x) = phiInv (psi x) := rfl
            have h2 : op e0 (psiInv y) = psiInv (psi y) := by
              change psi (psiInv y) = psiInv (psi y)
              rw [hpsi_psiInv y, hpsiInv_psi y]
            rw [h1, h2]
  have hadd_comm : ∀ x y, add x y = add y x := fun x y => by
    let a := phiInv (psiInv x)
    let b := phiInv (psiInv y)
    have ha : psi (phi a) = x := by
      change psi (phi (phiInv (psiInv x))) = x
      rw [hphi_phiInv (psiInv x), hpsi_psiInv x]
    have hb : psi (phi b) = y := by
      change psi (phi (phiInv (psiInv y))) = y
      rw [hphi_phiInv (psiInv y), hpsi_psiInv y]
    have ht := htri1 e0 a b
    change op (psi a) (phi b) = op (psi b) (phi a) at ht
    rw [hop_add (psi a) (phi b), hop_add (psi b) (phi a), hphi_psi a, hphi_psi b, ha, hb] at ht
    exact ht
  have hadd_assoc : ∀ x y z, add (add x y) z = add x (add y z) := fun x y z => by
    calc add (add x y) z
        = op (phiInv (op (phiInv x) (psiInv y))) (psiInv z) := rfl
      _ = op (op (phiInv (phiInv x)) (phiInv (psiInv y))) (op (phiInv e0) (psiInv (psiInv z))) := by
            rw [hphiInv_op, hphiInv_e0]
            exact congrArg (op _) (hpsi_psiInv (psiInv z)).symm
      _ = op (op (phiInv (phiInv x)) (phiInv e0)) (op (phiInv (psiInv y)) (psiInv (psiInv z))) :=
            hmed _ _ _ _
      _ = op (phiInv (op (phiInv x) e0)) (psiInv (op (phiInv y) (psiInv z))) := by
            rw [← hphiInv_op (phiInv x) e0, hphiInv_psiInv y, ← hpsiInv_op (phiInv y) (psiInv z)]
      _ = op (phiInv x) (psiInv (add y z)) := by
            change op (phiInv (phi (phiInv x))) (psiInv (add y z)) = op (phiInv x) (psiInv (add y z))
            rw [hphi_phiInv x]
  -- Now prove `add (phi x) (psi x) = x` and `add (phi x) (psi^5 x) = e0`:
  have hphi_plus_psi : ∀ x, add (phi x) (psi x) = x := fun x => by
    rw [← hop_add x x, hidem x]
  have hpsi3_phi : ∀ x, psi (psi (psi (phi x))) = x := fun x => hL3R e0 x
  have hpsi4_plus : ∀ x, add x (psi (psi (psi (psi x)))) = psi (psi (psi x)) := fun x => by
    have h := congrArg (fun u => psi (psi (psi u))) (hphi_plus_psi x)
    rw [hpsi_add, hpsi_add, hpsi_add, hpsi3_phi x] at h
    exact h
  have hphi_plus_psi5 : ∀ x, add (phi x) (psi (psi (psi (psi (psi x))))) = e0 := fun x => by
    have h := ax x e0 e0
    -- op x (op e0 (op e0 (op e0 (op e0 x)))) = e0
    change op x (psi (psi (psi (psi x)))) = e0 at h
    rw [hop_add x (psi (psi (psi (psi x))))] at h
    exact h
  have hpsi8_plus : ∀ x, add x (psi (psi (psi (psi (psi (psi (psi (psi x)))))))) = e0 := fun x => by
    have h := congrArg (fun u => psi (psi (psi u))) (hphi_plus_psi5 x)
    rw [hpsi_add, hpsi_add, hpsi_add, hpsi3_phi x, hpsi_e0, hpsi_e0, hpsi_e0] at h
    exact h
  -- Cancellation in `(α, add)` via `neg x := psi^8 x`:
  let neg : α → α := fun x => psi (psi (psi (psi (psi (psi (psi (psi x)))))))
  have hadd_neg : ∀ x, add x (neg x) = e0 := hpsi8_plus
  have hadd_cancel_left : ∀ c a b, add c a = add c b → a = b := fun c a b hab => by
    calc a = add e0 a               := (he0_add a).symm
         _ = add (add (neg c) c) a  := by rw [hadd_comm (neg c) c, hadd_neg c]
         _ = add (neg c) (add c a)  := hadd_assoc (neg c) c a
         _ = add (neg c) (add c b)  := congrArg (add (neg c)) hab
         _ = add (add (neg c) c) b  := (hadd_assoc (neg c) c b).symm
         _ = add e0 b               := by rw [hadd_comm (neg c) c, hadd_neg c]
         _ = b                      := he0_add b
  have hpsi_inj : ∀ a b, psi a = psi b → a = b := fun a b h => by
    calc a = psiInv (psi a) := (hpsiInv_psi a).symm
         _ = psiInv (psi b) := congrArg psiInv h
         _ = b              := hpsiInv_psi b
  -- Telescope `hpsi4_plus` from `p(0)` through `p(8)` to prove `psi^2 x = add x x`!
  have hpsi2_double : ∀ x, psi (psi x) = add x x := by
    intro x
    let p0 := x
    let p1 := psi p0
    let p2 := psi p1
    let p3 := psi p2
    let p4 := psi p3
    let p5 := psi p4
    let p6 := psi p5
    let p7 := psi p6
    let p8 := psi p7
    have e04 : add p0 p4 = p3 := hpsi4_plus p0
    have e15 : add p1 p5 = p4 := hpsi4_plus p1
    have e26 : add p2 p6 = p5 := hpsi4_plus p2
    have e37 : add p3 p7 = p6 := hpsi4_plus p3
    have e48 : add p4 p8 = p7 := hpsi4_plus p4
    have e08 : add p0 p8 = e0 := hpsi8_plus p0
    -- Step A: `p1 + p2 + p3 = p0` by summing `e15 + e26 + e37 + e48` and cancelling `p4 + p5 + p6 + p7`!
    have hsum3 : add (add p1 p2) p3 = p0 := by
      let S := add (add p4 p5) (add p6 p7)
      have htele : add S (add (add (add p1 p2) p3) p8) = add S e0 := by
        have ac4 : ∀ a b c d : α, add (add a b) (add c d) = add (add a c) (add b d) := fun a b c d => by
          rw [hadd_assoc a b (add c d), ← hadd_assoc b c d, hadd_comm b c, hadd_assoc c b d, ← hadd_assoc a c (add b d)]
        calc add S (add (add (add p1 p2) p3) p8)
            = add (add (add p4 p5) (add p6 p7)) (add (add p1 p2) (add p3 p8)) := by
                rw [hadd_assoc (add p1 p2) p3 p8]
          _ = add (add (add p4 p5) (add p1 p2)) (add (add p6 p7) (add p3 p8)) := ac4 _ _ _ _
          _ = add (add (add p4 p1) (add p5 p2)) (add (add p6 p3) (add p7 p8)) := by rw [ac4 p4 p5 p1 p2, ac4 p6 p7 p3 p8]
          _ = add (add (add p5 p1) (add p4 p2)) (add (add p6 p3) (add p7 p8)) := by
                rw [ac4 p4 p1 p5 p2, hadd_comm p4 p5, ac4 p5 p4 p1 p2]
          _ = add (add (add p1 p5) (add p2 p4)) (add (add p3 p6) (add p7 p8)) := by
                rw [hadd_comm p5 p1, hadd_comm p4 p2, hadd_comm p6 p3]
          _ = add (add (add p1 p5) (add p3 p6)) (add (add p2 p4) (add p7 p8)) := ac4 _ _ _ _
          _ = add (add (add p1 p5) (add p3 p6)) (add (add p2 p7) (add p4 p8)) := by rw [ac4 p2 p4 p7 p8]
          _ = add (add (add p1 p5) (add p2 p7)) (add (add p3 p6) (add p4 p8)) := ac4 _ _ _ _
          _ = add (add (add p1 p5) (add p2 p6)) (add (add p3 p7) (add p4 p8)) := by
                -- Swap p7 <-> p6 between (p2+p7) and (p3+p6):
                rw [hadd_assoc (add p1 p5) (add p2 p7) _,
                    ← hadd_assoc (add p2 p7) (add p3 p6) (add p4 p8),
                    ac4 p2 p7 p3 p6, hadd_comm p7 p6, ac4 p2 p3 p6 p7,
                    hadd_assoc (add p2 p6) (add p3 p7) (add p4 p8),
                    ← hadd_assoc (add p1 p5) (add p2 p6) _]
          _ = add (add p4 p5) (add p6 p7) := by rw [e15, e26, e37, e48]
          _ = add S e0 := (hadd_e0 S).symm
      have h1 : add (add (add p1 p2) p3) p8 = e0 := hadd_cancel_left S _ e0 htele
      have h2 : add p8 (add (add p1 p2) p3) = add p8 p0 := by
        rw [hadd_comm p8 _, h1, hadd_comm p8 p0, e08]
      exact hadd_cancel_left p8 _ _ h2
    -- Step B: apply `psi` to `hsum3`: `p2 + p3 + p4 = p1`
    have hsum3' : add (add p2 p3) p4 = p1 := by
      have h := congrArg psi hsum3
      rw [hpsi_add, hpsi_add] at h
      exact h
    -- Step C: `add p0 (add p1 p1) = add p0 p3` -> `p3 = p1 + p1` -> cancel `psi` -> `p2 = p0 + p0`!
    have hp3 : p3 = add p1 p1 := by
      have hEq : add (add p0 p2) p3 = add (add p0 p2) (add p1 p1) := by
        calc add (add p0 p2) p3
            = add p2 (add p0 p3) := by rw [hadd_comm p0 p2, hadd_assoc]
          _ = add p2 (add p0 (add p0 p4)) := by rw [← e04]
          _ = add p0 (add p2 (add p0 p4)) := by rw [hadd_comm p2 _, hadd_assoc, hadd_comm (add p0 p4) p2]
          _ = add p0 (add p0 (add p2 p4)) := by rw [hadd_comm p2 _, hadd_assoc, hadd_comm p4 p2]
          _ = add p0 (add (add (add p1 p2) p3) (add p2 p4)) := by rw [← hsum3]
          _ = add p0 (add p1 (add p2 (add (add p2 p3) p4))) := by
                rw [hadd_assoc p1 p2 p3, hadd_assoc p1 (add p2 p3) (add p2 p4),
                    hadd_comm p2 p4, ← hadd_assoc (add p2 p3) p4 p2, hadd_comm (add (add p2 p3) p4) p2]
          _ = add p0 (add p1 (add p2 p1)) := by rw [hsum3']
          _ = add (add p0 p2) (add p1 p1) := by
                rw [hadd_comm p2 p1, ← hadd_assoc p1 p1 p2, hadd_comm (add p1 p1) p2, ← hadd_assoc p0 p2 (add p1 p1)]
      exact hadd_cancel_left (add p0 p2) p3 (add p1 p1) hEq
    have hp2 : psi p2 = psi (add p0 p0) := by
      rw [hpsi_add]; exact hp3
    exact hpsi_inj p2 (add p0 p0) hp2
  -- Finally, `17 • x = x + 16•x = x + psi^8(x) = e0`!
  have haddN17 : ∀ x, addN add e0 17 x = e0 := fun x => by
    have haddN_add : ∀ m k a, add (addN add e0 m a) (addN add e0 k a) = addN add e0 (m + k) a := by
      intro m k a
      induction m with
      | zero => rw [Nat.zero_add]; exact he0_add _
      | succ r ih =>
        rw [Nat.succ_add]
        change add (add a (addN add e0 r a)) (addN add e0 k a) = add a (addN add e0 (r + k) a)
        rw [hadd_assoc, ih]
    have h2 : psi (psi x) = addN add e0 2 x := by
      rw [hpsi2_double x]
      change add x x = add x (add x e0); rw [hadd_e0]
    have h4 : psi (psi (psi (psi x))) = addN add e0 4 x := by
      rw [hpsi2_double (psi (psi x)), h2, haddN_add 2 2 x]
    have h6 : psi (psi (psi (psi (psi (psi x))))) = addN add e0 8 x := by
      rw [hpsi2_double (psi (psi (psi (psi x)))), h4, haddN_add 4 4 x]
    have h8 : psi (psi (psi (psi (psi (psi (psi (psi x))))))) = addN add e0 16 x := by
      rw [hpsi2_double (psi (psi (psi (psi (psi (psi x)))))), h6, haddN_add 8 8 x]
    change add x (addN add e0 16 x) = e0
    rw [← h8]
    exact hpsi8_plus x
  exact ⟨hadd_e0, he0_add, hadd_comm, hadd_assoc, fun x => ⟨neg x, hadd_neg x⟩, hop_add, hpsi2_double, haddN17⟩

private def inv17 : Nat → Nat
  | 1 => 1 | 2 => 9 | 3 => 6 | 4 => 13 | 5 => 7 | 6 => 3 | 7 => 5 | 8 => 15
  | 9 => 2 | 10 => 12 | 11 => 14 | 12 => 10 | 13 => 4 | 14 => 11 | 15 => 8 | 16 => 16
  | _ => 0

private theorem inv17_spec (k : Fin 17) (hk : k.val ≠ 0) : (inv17 k.val * k.val) % 17 = 1 := by
  revert k hk; decide

private theorem mod17_diff_zero (u v : Fin 17) (h : (u.val + (17 - v.val)) % 17 = 0) : u = v := by
  revert u v h; decide

private theorem mod17_add_sub (j k : Fin 17) : ((k.val + (j.val + (17 - k.val)) % 17) % 17) = j.val := by
  revert j k; decide

private theorem mod17_sub_cancel (j : Fin 17) : (j.val + (17 - j.val)) % 17 = 0 := by
  revert j; decide

private theorem div17_lt_of_lt_mul {x m : Nat} (h : x < m * 17) : x / 17 < m := by
  cases Nat.lt_or_ge (x / 17) m with
  | inl hlt => exact hlt
  | inr hge =>
    have h1 : m * 17 ≤ (x / 17) * 17 := Nat.mul_le_mul_right 17 hge
    have h2 : (x / 17) * 17 ≤ x := by
      have hda : 17 * (x / 17) + x % 17 = x := Nat.div_add_mod x 17
      rw [Nat.mul_comm (x / 17) 17]
      exact Nat.le_trans (Nat.le_add_right (17 * (x / 17)) (x % 17)) (Nat.le_of_eq hda)
    exact absurd (Nat.lt_of_lt_of_le h (Nat.le_trans h1 h2)) (Nat.lt_irrefl x)

private theorem mul17_add_div_eq (q r : Nat) (hr : r < 17) : (q * 17 + r) / 17 = q := by
  let Q := (q * 17 + r) / 17
  let R := (q * 17 + r) % 17
  have heq : 17 * Q + R = q * 17 + r := Nat.div_add_mod (q * 17 + r) 17
  have hR : R < 17 := Nat.mod_lt _ (by decide)
  cases Nat.lt_or_ge Q q with
  | inl hlt =>
    have h1 : 17 * Q + R < 17 * (Q + 1) :=
      Nat.lt_of_lt_of_eq (Nat.add_lt_add_left hR (17 * Q)) (Nat.mul_succ 17 Q).symm
    have h2 : 17 * (Q + 1) ≤ 17 * q := Nat.mul_le_mul_left 17 hlt
    have h3 : 17 * q ≤ q * 17 + r := by rw [Nat.mul_comm]; exact Nat.le_add_right _ _
    have hlt' : 17 * Q + R < q * 17 + r := Nat.lt_of_lt_of_le h1 (Nat.le_trans h2 h3)
    rw [heq] at hlt'; exact absurd hlt' (Nat.lt_irrefl _)
  | inr hge =>
    cases Nat.eq_or_lt_of_le hge with
    | inl hEq => exact hEq.symm
    | inr hgt =>
      have h1 : 17 * q + r < 17 * (q + 1) :=
        Nat.lt_of_lt_of_eq (Nat.add_lt_add_left hr (17 * q)) (Nat.mul_succ 17 q).symm
      have h2 : 17 * (q + 1) ≤ 17 * Q := Nat.mul_le_mul_left 17 hgt
      have h3 : 17 * Q ≤ 17 * Q + R := Nat.le_add_right _ _
      have hlt' : q * 17 + r < 17 * Q + R := by
        rw [Nat.mul_comm q 17]
        exact Nat.lt_of_lt_of_le h1 (Nat.le_trans h2 h3)
      rw [heq] at hlt'; exact absurd hlt' (Nat.lt_irrefl _)

private def minOrbAux {n : Nat} (step : Fin n → Nat → Fin n) (x : Fin n) : Nat → Fin n
  | 0 => x
  | k + 1 =>
    match Nat.blt (step x (k + 1)).val (minOrbAux step x k).val with
    | true  => step x (k + 1)
    | false => minOrbAux step x k

private theorem minOrbAux_in {n : Nat} (step : Fin n → Nat → Fin n) (hstep0 : ∀ x, step x 0 = x)
    (x : Fin n) : ∀ r : Nat, ∃ k : Nat, k ≤ r ∧ minOrbAux step x r = step x k := by
  intro r
  induction r with
  | zero => exact ⟨0, Nat.le_refl 0, (hstep0 x).symm⟩
  | succ m ih =>
    dsimp only [minOrbAux]
    cases hb : Nat.blt (step x (m + 1)).val (minOrbAux step x m).val with
    | true => exact ⟨m + 1, Nat.le_refl (m + 1), rfl⟩
    | false =>
      obtain ⟨k, hkm, hk⟩ := ih
      exact ⟨k, Nat.le_succ_of_le hkm, hk⟩

private theorem minOrbAux_le {n : Nat} (step : Fin n → Nat → Fin n) (hstep0 : ∀ x, step x 0 = x)
    (x : Fin n) : ∀ r k : Nat, k ≤ r → (minOrbAux step x r).val ≤ (step x k).val := by
  intro r
  induction r with
  | zero =>
    intro k hk
    cases k with
    | zero => rw [hstep0 x]; exact Nat.le_refl _
    | succ _ => cases hk
  | succ m ih =>
    intro k hk
    dsimp only [minOrbAux]
    cases hb : Nat.blt (step x (m + 1)).val (minOrbAux step x m).val with
    | true =>
      have hlt : (step x (m + 1)).val < (minOrbAux step x m).val := Nat.blt_eq.mp hb
      cases Nat.eq_or_lt_of_le hk with
      | inl heq => rw [heq]; exact Nat.le_refl _
      | inr hkm => exact Nat.le_of_lt (Nat.lt_of_lt_of_le hlt (ih k (Nat.le_of_lt_succ hkm)))
    | false =>
      have hge : (minOrbAux step x m).val ≤ (step x (m + 1)).val := by
        cases Nat.lt_or_ge (step x (m + 1)).val (minOrbAux step x m).val with
        | inl hlt =>
          have hbt : Nat.blt (step x (m + 1)).val (minOrbAux step x m).val = true := Nat.blt_eq.mpr hlt
          rw [hb] at hbt; cases hbt
        | inr hle => exact hle
      cases Nat.eq_or_lt_of_le hk with
      | inl heq => rw [heq]; exact hge
      | inr hkm => exact ih k (Nat.le_of_lt_succ hkm)

private def findShiftAux {n : Nat} (step : Fin n → Nat → Fin n) (r x : Fin n) :
    (k : Nat) → k ≤ 17 → Option (Fin 17)
  | 0, _ => none
  | k + 1, hk =>
    match natEqBool (step r k).val x.val with
    | true  => some ⟨k, hk⟩
    | false => findShiftAux step r x k (Nat.le_of_lt hk)

private theorem findShiftAux_some {n : Nat} (step : Fin n → Nat → Fin n) (r x : Fin n)
    (k : Nat) (hk : k ≤ 17) {j : Fin 17} (h : findShiftAux step r x k hk = some j) :
    step r j.val = x := by
  induction k with
  | zero => cases h
  | succ m ih =>
    change (match natEqBool (step r m).val x.val with
            | true  => some ⟨m, hk⟩
            | false => findShiftAux step r x m (Nat.le_of_lt hk)) = some j at h
    cases heq : natEqBool (step r m).val x.val with
    | true => rw [heq] at h; cases h; exact finEq_of_natEqBool heq
    | false => rw [heq] at h; exact ih (Nat.le_of_lt hk) h

private theorem findShiftAux_exists {n : Nat} (step : Fin n → Nat → Fin n) (r x : Fin n)
    (k : Nat) (hk : k ≤ 17) (hex : ∃ j : Fin 17, j.val < k ∧ step r j.val = x) :
    ∃ j : Fin 17, findShiftAux step r x k hk = some j := by
  induction k with
  | zero => obtain ⟨_, h, _⟩ := hex; cases h
  | succ m ih =>
    change ∃ j : Fin 17, (match natEqBool (step r m).val x.val with
            | true  => some ⟨m, hk⟩
            | false => findShiftAux step r x m (Nat.le_of_lt hk)) = some j
    cases heq : natEqBool (step r m).val x.val with
    | true => exact ⟨⟨m, hk⟩, rfl⟩
    | false =>
      have hex' : ∃ j : Fin 17, j.val < m ∧ step r j.val = x := by
        obtain ⟨j, hjlt, hjeq⟩ := hex
        have hne : j.val ≠ m := fun hjm => by
          rw [hjm] at hjeq
          have hb : natEqBool (step r m).val x.val = true := by rw [hjeq]; exact natEqBool_refl _
          rw [heq] at hb; cases hb
        exact ⟨j, Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hjlt) hne, hjeq⟩
      exact ih (Nat.le_of_lt hk) hex'

private def listGet {α : Type} : (xs : List α) → Fin xs.length → α
  | x :: _, ⟨0, _⟩ => x
  | _ :: xs, ⟨k + 1, hk⟩ => listGet xs ⟨k, Nat.lt_of_succ_lt_succ hk⟩
  | [], ⟨_, hk⟩ => absurd hk (Nat.not_lt_zero _)

private def buildLeaders {n : Nat} (isLeader : Fin n → Bool) : (k : Nat) → k ≤ n → List (Fin n)
  | 0, _ => []
  | k + 1, hk =>
    match isLeader ⟨k, hk⟩ with
    | true  => ⟨k, hk⟩ :: buildLeaders isLeader k (Nat.le_of_lt hk)
    | false => buildLeaders isLeader k (Nat.le_of_lt hk)

private theorem buildLeaders_spec {n : Nat} (isLeader : Fin n → Bool) :
    ∀ (k : Nat) (hk : k ≤ n),
    (∀ i : Fin (buildLeaders isLeader k hk).length,
      let x := listGet (buildLeaders isLeader k hk) i
      x.val < k ∧ isLeader x = true) ∧
    (∀ i j : Fin (buildLeaders isLeader k hk).length,
      listGet (buildLeaders isLeader k hk) i = listGet (buildLeaders isLeader k hk) j → i = j) ∧
    (∀ x : Fin n, x.val < k → isLeader x = true →
      ∃ i : Fin (buildLeaders isLeader k hk).length, listGet (buildLeaders isLeader k hk) i = x) := by
  intro k hk
  induction k with
  | zero =>
    refine ⟨fun i => i.elim0, fun i _ _ => i.elim0, fun _ hx _ => absurd hx (Nat.not_lt_zero _)⟩
  | succ m ih =>
    obtain ⟨hmem, hinj, hcov⟩ := ih (Nat.le_of_lt hk)
    dsimp only [buildLeaders]
    suffices ∀ (b : Bool), isLeader ⟨m, hk⟩ = b →
        let L : List (Fin n) := match b with
                 | true  => (⟨m, hk⟩ : Fin n) :: buildLeaders isLeader m (Nat.le_of_lt hk)
                 | false => buildLeaders isLeader m (Nat.le_of_lt hk)
        (∀ i : Fin L.length, let x := listGet L i; x.val < m + 1 ∧ isLeader x = true) ∧
        (∀ i j : Fin L.length, listGet L i = listGet L j → i = j) ∧
        (∀ x : Fin n, x.val < m + 1 → isLeader x = true → ∃ i : Fin L.length, listGet L i = x)
      from this (isLeader ⟨m, hk⟩) rfl
    intro b hl
    cases b with
    | false =>
      refine ⟨fun i => ⟨Nat.lt_succ_of_lt (hmem i).1, (hmem i).2⟩, hinj, fun x hx hxl => ?_⟩
      have hne : x.val ≠ m := fun hxm => by
        have hxEq : x = ⟨m, hk⟩ := Fin.ext hxm
        rw [hxEq, hl] at hxl; cases hxl
      exact hcov x (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hx) hne) hxl
    | true =>
      refine ⟨?_, ?_, ?_⟩
      · intro ⟨iv, hiv⟩
        cases iv with
        | zero => exact ⟨Nat.lt_succ_self m, hl⟩
        | succ p =>
          have hp : p < (buildLeaders isLeader m (Nat.le_of_lt hk)).length := Nat.lt_of_succ_lt_succ hiv
          exact ⟨Nat.lt_succ_of_lt (hmem ⟨p, hp⟩).1, (hmem ⟨p, hp⟩).2⟩
      · intro ⟨iv, hiv⟩ ⟨jv, hjv⟩ hij
        cases iv with
        | zero =>
          cases jv with
          | zero => rfl
          | succ q =>
            have hq : q < (buildLeaders isLeader m (Nat.le_of_lt hk)).length := Nat.lt_of_succ_lt_succ hjv
            exact absurd (congrArg Fin.val hij.symm) (Nat.ne_of_lt (hmem ⟨q, hq⟩).1)
        | succ p =>
          cases jv with
          | zero =>
            have hp : p < (buildLeaders isLeader m (Nat.le_of_lt hk)).length := Nat.lt_of_succ_lt_succ hiv
            exact absurd (congrArg Fin.val hij) (Nat.ne_of_lt (hmem ⟨p, hp⟩).1)
          | succ q =>
            have hp : p < (buildLeaders isLeader m (Nat.le_of_lt hk)).length := Nat.lt_of_succ_lt_succ hiv
            have hq : q < (buildLeaders isLeader m (Nat.le_of_lt hk)).length := Nat.lt_of_succ_lt_succ hjv
            have hpq := congrArg Fin.val (hinj ⟨p, hp⟩ ⟨q, hq⟩ hij)
            exact Fin.ext (congrArg Nat.succ hpq)
      · intro x hx hxl
        cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hx) with
        | inl hxm =>
          exact ⟨⟨0, Nat.zero_lt_succ _⟩, Fin.ext hxm.symm⟩
        | inr hlt =>
          obtain ⟨i, hi⟩ := hcov x hlt hxl
          exact ⟨⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩, hi⟩

private def findListIdxAux {n : Nat} (xs : List (Fin n)) (target : Fin n) :
    (k : Nat) → k ≤ xs.length → Option (Fin xs.length)
  | 0, _ => none
  | k + 1, hk =>
    match natEqBool (listGet xs ⟨k, hk⟩).val target.val with
    | true  => some ⟨k, hk⟩
    | false => findListIdxAux xs target k (Nat.le_of_lt hk)

private theorem findListIdxAux_some {n : Nat} (xs : List (Fin n)) (target : Fin n)
    (k : Nat) (hk : k ≤ xs.length) {i : Fin xs.length}
    (h : findListIdxAux xs target k hk = some i) : listGet xs i = target := by
  induction k with
  | zero => cases h
  | succ m ih =>
    dsimp only [findListIdxAux] at h
    cases heq : natEqBool (listGet xs ⟨m, hk⟩).val target.val with
    | true => rw [heq] at h; cases h; exact finEq_of_natEqBool heq
    | false => rw [heq] at h; exact ih (Nat.le_of_lt hk) h

private theorem findListIdxAux_exists {n : Nat} (xs : List (Fin n)) (target : Fin n)
    (k : Nat) (hk : k ≤ xs.length) (hex : ∃ i : Fin xs.length, i.val < k ∧ listGet xs i = target) :
    ∃ i : Fin xs.length, findListIdxAux xs target k hk = some i := by
  induction k with
  | zero => obtain ⟨_, h, _⟩ := hex; cases h
  | succ m ih =>
    dsimp only [findListIdxAux]
    cases heq : natEqBool (listGet xs ⟨m, hk⟩).val target.val with
    | true => exact ⟨⟨m, hk⟩, rfl⟩
    | false =>
      have hex' : ∃ i : Fin xs.length, i.val < m ∧ listGet xs i = target := by
        obtain ⟨i, hilt, hieq⟩ := hex
        have hne : i.val ≠ m := fun him => by
          have hiEq : i = ⟨m, hk⟩ := Fin.ext him
          rw [hiEq] at hieq
          have hb : natEqBool (listGet xs ⟨m, hk⟩).val target.val = true := by rw [hieq]; exact natEqBool_refl _
          rw [heq] at hb; cases hb
        exact ⟨i, Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hilt) hne, hieq⟩
      exact ih (Nat.le_of_lt hk) hex'

/-- **Exact Divisibility Theorem for Finite Medial Models of `gap17_1` (`[propext]` only, ZERO Mathlib):**
    Every non-trivial (`n ≥ 2`) finite medial model `(Fin n, op)` of `gap17_1` MUST have
    cardinality divisible by `17` (`∃ m, n = m * 17`), ruling out all orders `2..16`, `18..33`, etc. -/
theorem gap17_1_medial_finite_div17 {n : Nat} (op : Fin n → Fin n → Fin n)
    (ax : ∀ x y z : Fin n, op x (op y (op y (op z (op y x)))) = z)
    (hmed : ∀ a b c d : Fin n, op (op a b) (op c d) = op (op a c) (op b d))
    (hn : 2 ≤ n) :
    ∃ m : Nat, n = m * 17 := by
  let e0 : Fin n := ⟨0, Nat.lt_of_lt_of_le (by decide) hn⟩
  let a  : Fin n := ⟨1, hn⟩
  have ha_ne : a ≠ e0 := fun h => Nat.noConfusion (congrArg Fin.val h)
  have ⟨hadd_e0, he0_add, hadd_comm, hadd_assoc, hadd_neg_ex, _, _, haddN17⟩ :=
    gap17_1_medial_forces_char17 (Fin n) op e0 ax hmed
  let phiInv : Fin n → Fin n := fun x => op e0 (op e0 (op e0 x))
  let psiInv : Fin n → Fin n := fun x => op e0 (op e0 (op x e0))
  let add    : Fin n → Fin n → Fin n := fun x y => op (phiInv x) (psiInv y)
  change ∀ x : Fin n, add x e0 = x at hadd_e0
  change ∀ x : Fin n, add e0 x = x at he0_add
  change ∀ x y : Fin n, add x y = add y x at hadd_comm
  change ∀ x y z : Fin n, add (add x y) z = add x (add y z) at hadd_assoc
  change ∀ x : Fin n, ∃ y : Fin n, add x y = e0 at hadd_neg_ex
  change ∀ x : Fin n, addN add e0 17 x = e0 at haddN17
  have hcancel : ∀ c x y : Fin n, add c x = add c y → x = y := fun c x y h => by
    obtain ⟨nc, hnc⟩ := hadd_neg_ex c
    calc x = add e0 x             := (he0_add x).symm
         _ = add (add nc c) x     := by rw [hadd_comm nc c, hnc]
         _ = add nc (add c x)     := hadd_assoc nc c x
         _ = add nc (add c y)     := congrArg (add nc) h
         _ = add (add nc c) y     := (hadd_assoc nc c y).symm
         _ = add e0 y             := by rw [hadd_comm nc c, hnc]
         _ = y                    := he0_add y
  have haddN_add : ∀ r s x, add (addN add e0 r x) (addN add e0 s x) = addN add e0 (r + s) x := by
    intro r s x
    induction r with
    | zero => rw [Nat.zero_add]; exact he0_add _
    | succ m ih =>
      rw [Nat.succ_add]
      change add (add x (addN add e0 m x)) (addN add e0 s x) = add x (addN add e0 (m + s) x)
      rw [hadd_assoc, ih]
  have haddN_zero : ∀ r, addN add e0 r e0 = e0 := by
    intro r
    induction r with
    | zero => rfl
    | succ m ih => change add e0 (addN add e0 m e0) = e0; rw [ih]; exact he0_add e0
  have haddN_mul : ∀ r s x, addN add e0 (r * s) x = addN add e0 r (addN add e0 s x) := by
    intro r s x
    induction r with
    | zero => rw [Nat.zero_mul]; rfl
    | succ m ih =>
      rw [Nat.succ_mul, Nat.add_comm]
      change addN add e0 (s + m * s) x = add (addN add e0 s x) (addN add e0 m (addN add e0 s x))
      rw [← haddN_add s (m * s) x, ih]
  have haddN_mod17 : ∀ r x, addN add e0 r x = addN add e0 (r % 17) x := by
    intro r x
    have hdiv : 17 * (r / 17) + r % 17 = r := Nat.div_add_mod r 17
    calc addN add e0 r x
        = addN add e0 (17 * (r / 17) + r % 17) x := by rw [hdiv]
      _ = add (addN add e0 (17 * (r / 17)) x) (addN add e0 (r % 17) x) := (haddN_add _ _ x).symm
      _ = add (addN add e0 (r / 17) (addN add e0 17 x)) (addN add e0 (r % 17) x) := by
            rw [Nat.mul_comm 17 (r / 17), haddN_mul (r / 17) 17 x]
      _ = addN add e0 (r % 17) x := by rw [haddN17 x, haddN_zero, he0_add]
  have hord17 : ∀ k : Fin 17, k.val ≠ 0 → addN add e0 k.val a ≠ e0 := by
    intro k hk hzero
    have h1 : addN add e0 1 a = e0 := by
      calc addN add e0 1 a
          = addN add e0 ((inv17 k.val * k.val) % 17) a := by rw [inv17_spec k hk]
        _ = addN add e0 (inv17 k.val * k.val) a        := (haddN_mod17 _ a).symm
        _ = addN add e0 (inv17 k.val) (addN add e0 k.val a) := haddN_mul _ _ a
        _ = addN add e0 (inv17 k.val) e0               := by rw [hzero]
        _ = e0                                         := haddN_zero _
    have ha1 : addN add e0 1 a = a := hadd_e0 a
    exact ha_ne (ha1.symm.trans h1)
  let step : Fin n → Nat → Fin n := fun x k => add x (addN add e0 k a)
  have hstep0 : ∀ x, step x 0 = x := fun x => hadd_e0 x
  have hstep_mod : ∀ x k, step x k = step x (k % 17) := fun x k => by
    change add x (addN add e0 k a) = add x (addN add e0 (k % 17) a)
    rw [haddN_mod17 k a]
  have hstep_add : ∀ x j k, step (step x j) k = step x ((j + k) % 17) := fun x j k => by
    change add (add x (addN add e0 j a)) (addN add e0 k a) = add x (addN add e0 ((j + k) % 17) a)
    rw [hadd_assoc, haddN_add j k a, ← haddN_mod17 (j + k) a]
  have hstep_inj : ∀ x (j k : Fin 17), step x j.val = step x k.val → j = k := by
    intro x j k hjk
    have h1 : addN add e0 j.val a = addN add e0 k.val a := hcancel x _ _ hjk
    have h2 : addN add e0 ((j.val + (17 - k.val)) % 17) a = e0 := by
      calc addN add e0 ((j.val + (17 - k.val)) % 17) a
          = addN add e0 (j.val + (17 - k.val)) a := (haddN_mod17 _ a).symm
        _ = add (addN add e0 j.val a) (addN add e0 (17 - k.val) a) := (haddN_add _ _ a).symm
        _ = add (addN add e0 k.val a) (addN add e0 (17 - k.val) a) := by rw [h1]
        _ = addN add e0 (k.val + (17 - k.val)) a := haddN_add _ _ a
        _ = addN add e0 ((k.val + (17 - k.val)) % 17) a := haddN_mod17 _ a
        _ = addN add e0 0 a := by rw [mod17_sub_cancel k]
        _ = e0 := rfl
    let d : Fin 17 := ⟨(j.val + (17 - k.val)) % 17, Nat.mod_lt _ (by decide)⟩
    have hd0 : d.val = 0 := by
      cases Nat.eq_zero_or_pos d.val with
      | inl h0 => exact h0
      | inr hp => exact absurd h2 (hord17 d (Nat.ne_of_gt hp))
    exact mod17_diff_zero j k hd0
  let minOrb : Fin n → Fin n := fun x => minOrbAux step x 16
  have hminOrb_in : ∀ x, ∃ k : Fin 17, minOrb x = step x k.val := fun x => by
    obtain ⟨k, hk16, heq⟩ := minOrbAux_in step hstep0 x 16
    exact ⟨⟨k, Nat.lt_succ_of_le hk16⟩, heq⟩
  have hminOrb_le : ∀ x (k : Fin 17), (minOrb x).val ≤ (step x k.val).val := fun x k =>
    minOrbAux_le step hstep0 x 16 k.val (Nat.le_of_lt_succ k.isLt)
  have hminOrb_inv : ∀ x (k : Fin 17), minOrb (step x k.val) = minOrb x := fun x k => by
    obtain ⟨j1, hj1⟩ := hminOrb_in (step x k.val)
    obtain ⟨j2, hj2⟩ := hminOrb_in x
    have hle1 : (minOrb x).val ≤ (minOrb (step x k.val)).val := by
      rw [hj1, hstep_add]
      exact hminOrb_le x ⟨(k.val + j1.val) % 17, Nat.mod_lt _ (by decide)⟩
    have hle2 : (minOrb (step x k.val)).val ≤ (minOrb x).val := by
      have hre : minOrb x = step (step x k.val) ((j2.val + (17 - k.val)) % 17) := by
        rw [hj2, hstep_add, mod17_add_sub j2 k]
      rw [hre]
      exact hminOrb_le (step x k.val) ⟨(j2.val + (17 - k.val)) % 17, Nat.mod_lt _ (by decide)⟩
    exact Fin.ext (Nat.le_antisymm hle2 hle1)
  have hminOrb_idem : ∀ x, minOrb (minOrb x) = minOrb x := fun x => by
    obtain ⟨k, hk⟩ := hminOrb_in x
    calc minOrb (minOrb x) = minOrb (step x k.val) := congrArg minOrb hk
         _ = minOrb x := hminOrb_inv x k
  have hshift_ex : ∀ x, ∃ k : Fin 17, step (minOrb x) k.val = x := fun x => by
    obtain ⟨j, hj⟩ := hminOrb_in x
    refine ⟨⟨(17 - j.val) % 17, Nat.mod_lt _ (by decide)⟩, ?_⟩
    rw [hj, hstep_add, ← hstep_mod]
    have hsum : (j.val + (17 - j.val) % 17) % 17 = 0 := by
      have : ∀ u : Fin 17, (u.val + (17 - u.val) % 17) % 17 = 0 := by decide
      exact this j
    rw [hstep_mod, hsum, hstep0]
  let isLeader : Fin n → Bool := fun x => natEqBool (minOrb x).val x.val
  let leaders : List (Fin n) := buildLeaders isLeader n (Nat.le_refl n)
  obtain ⟨hl_mem, hl_inj, hl_cov⟩ := buildLeaders_spec isLeader n (Nat.le_refl n)
  let m := leaders.length
  have hfindShift : ∀ x, ∃ j : Fin 17, findShiftAux step (minOrb x) x 17 (Nat.le_refl 17) = some j ∧
      step (minOrb x) j.val = x := fun x => by
    obtain ⟨j0, hj0⟩ := hshift_ex x
    obtain ⟨j, hj⟩ := findShiftAux_exists step (minOrb x) x 17 (Nat.le_refl 17) ⟨j0, j0.isLt, hj0⟩
    exact ⟨j, hj, findShiftAux_some step (minOrb x) x 17 (Nat.le_refl 17) hj⟩
  let shiftOf : Fin n → Fin 17 := fun x =>
    match findShiftAux step (minOrb x) x 17 (Nat.le_refl 17) with
    | some j => j
    | none   => ⟨0, by decide⟩
  have hshiftOf_spec : ∀ x, step (minOrb x) (shiftOf x).val = x := fun x => by
    dsimp only [shiftOf]
    obtain ⟨j, hj, hst⟩ := hfindShift x
    rw [hj]; exact hst
  have hfindLeader : ∀ x, ∃ i : Fin m, findListIdxAux leaders (minOrb x) m (Nat.le_refl m) = some i ∧
      listGet leaders i = minOrb x := fun x => by
    have hL : isLeader (minOrb x) = true := by
      change natEqBool (minOrb (minOrb x)).val (minOrb x).val = true
      rw [hminOrb_idem x]; exact natEqBool_refl _
    obtain ⟨i0, hi0⟩ := hl_cov (minOrb x) (minOrb x).isLt hL
    obtain ⟨i, hi⟩ := findListIdxAux_exists leaders (minOrb x) m (Nat.le_refl m) ⟨i0, i0.isLt, hi0⟩
    exact ⟨i, hi, findListIdxAux_some leaders (minOrb x) m (Nat.le_refl m) hi⟩
  have hm_pos : 0 < m := by
    obtain ⟨i, _⟩ := hfindLeader e0
    exact Nat.lt_of_le_of_lt (Nat.zero_le i.val) i.isLt
  let leaderIdx : Fin n → Fin m := fun x =>
    match findListIdxAux leaders (minOrb x) m (Nat.le_refl m) with
    | some i => i
    | none   => ⟨0, hm_pos⟩
  have hleaderIdx_spec : ∀ x, listGet leaders (leaderIdx x) = minOrb x := fun x => by
    obtain ⟨i, hi, hget⟩ := hfindLeader x
    have hli : leaderIdx x = i := by
      dsimp only [leaderIdx]
      rw [hi]
    rw [hli]; exact hget
  -- Explicit bijection `f : Fin (m * 17) ↔ Fin n : g`!
  let f : Fin (m * 17) → Fin n := fun idx =>
    have hq : idx.val / 17 < m := div17_lt_of_lt_mul idx.isLt
    step (listGet leaders ⟨idx.val / 17, hq⟩) (idx.val % 17)
  let g : Fin n → Fin (m * 17) := fun x =>
    have hlt : (leaderIdx x).val * 17 + (shiftOf x).val < m * 17 := by
      have h1 : ((leaderIdx x).val + 1) * 17 ≤ m * 17 :=
        Nat.mul_le_mul_right 17 (Nat.succ_le_of_lt (leaderIdx x).isLt)
      rw [Nat.succ_mul] at h1
      exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left (shiftOf x).isLt _) h1
    ⟨(leaderIdx x).val * 17 + (shiftOf x).val, hlt⟩
  have hfg : ∀ x : Fin n, f (g x) = x := fun x => by
    dsimp only [f, g]
    have hdiv : ((leaderIdx x).val * 17 + (shiftOf x).val) / 17 = (leaderIdx x).val :=
      mul17_add_div_eq (leaderIdx x).val (shiftOf x).val (shiftOf x).isLt
    have hmod : ((leaderIdx x).val * 17 + (shiftOf x).val) % 17 = (shiftOf x).val := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (shiftOf x).isLt]
    have hq : ((leaderIdx x).val * 17 + (shiftOf x).val) / 17 < m := by
      rw [hdiv]; exact (leaderIdx x).isLt
    have hget : listGet leaders ⟨((leaderIdx x).val * 17 + (shiftOf x).val) / 17, hq⟩ =
        listGet leaders (leaderIdx x) :=
      congrArg (listGet leaders) (Fin.ext hdiv)
    rw [hget, hmod, hleaderIdx_spec x, hshiftOf_spec x]
  have hgf : ∀ idx : Fin (m * 17), g (f idx) = idx := fun idx => by
    have hq : idx.val / 17 < m := div17_lt_of_lt_mul idx.isLt
    let r : Fin n := listGet leaders ⟨idx.val / 17, hq⟩
    let k : Fin 17 := ⟨idx.val % 17, Nat.mod_lt idx.val (by decide)⟩
    have hr_lead : minOrb r = r := finEq_of_natEqBool (hl_mem ⟨idx.val / 17, hq⟩).2
    have hmin_fx : minOrb (f idx) = r := by
      change minOrb (step r k.val) = r
      rw [hminOrb_inv r k, hr_lead]
    have hli : leaderIdx (f idx) = ⟨idx.val / 17, hq⟩ := by
      apply hl_inj
      rw [hleaderIdx_spec (f idx), hmin_fx]
    have hsh : shiftOf (f idx) = k := by
      apply hstep_inj r
      have hs := hshiftOf_spec (f idx)
      rw [hmin_fx] at hs
      exact hs
    apply Fin.ext
    change (leaderIdx (f idx)).val * 17 + (shiftOf (f idx)).val = idx.val
    rw [hli, hsh]
    change (idx.val / 17) * 17 + idx.val % 17 = idx.val
    rw [Nat.mul_comm]
    exact Nat.div_add_mod idx.val 17
  exact ⟨m, (fin_bij_eq f g hfg hgf).symm⟩

/-- Order-17 affine model `7x + 11y (mod 17)` for `gap17_1`. -/
def opGap17Fin17 (x y : Fin 17) : Fin 17 :=
  ⟨(7 * x.val + 11 * y.val) % 17, Nat.mod_lt _ (by decide)⟩

/-- `gap17_1` admits a verified non-trivial order-17 model `7x + 11y (mod 17)` (ZERO axioms). -/
theorem gap17_1_order17_model :
    (∀ x y z : Fin 17,
      opGap17Fin17 x (opGap17Fin17 y (opGap17Fin17 y (opGap17Fin17 z (opGap17Fin17 y x)))) = z) ∧
    (⟨0, by decide⟩ : Fin 17) ≠ ⟨1, by decide⟩ := by
  decide

/-! ### 4. Companion High-Order Binary & 4-Op Ternary Spectrum-Gap Laws -/

/-- Order-17 model `9x + 2y (mod 17)` for `L30_q17`: `(x * y) * ((z * x) * (x * z)) = y`. -/
def opL30Fin17 (x y : Fin 17) : Fin 17 :=
  ⟨(9 * x.val + 2 * y.val) % 17, Nat.mod_lt _ (by decide)⟩

/-- Law `L30_q17` (external Z3 UNSAT at orders 2–9) admits a verified order-17 model (ZERO axioms). -/
theorem bin5_L30_order17_model :
    (∀ x y z : Fin 17, opL30Fin17 (opL30Fin17 x y) (opL30Fin17 (opL30Fin17 z x) (opL30Fin17 x z)) = y) ∧
    (⟨0, by decide⟩ : Fin 17) ≠ ⟨1, by decide⟩ := by
  decide

/-- Order-11 model `7x + 9y (mod 11)` for `L19_q11`: `x * ((y * ((z * x) * z)) * z) = y`. -/
def opL19Fin11 (x y : Fin 11) : Fin 11 :=
  ⟨(7 * x.val + 9 * y.val) % 11, Nat.mod_lt _ (by decide)⟩

/-- Law `L19_q11` (external Z3 UNSAT at orders 2–9) admits a verified order-11 model (ZERO axioms). -/
theorem bin5_L19_order11_model :
    (∀ x y z : Fin 11,
      opL19Fin11 x (opL19Fin11 (opL19Fin11 y (opL19Fin11 (opL19Fin11 z x) z)) z) = y) ∧
    (⟨0, by decide⟩ : Fin 11) ≠ ⟨1, by decide⟩ := by
  decide

private def xor16 (a b : Nat) : Nat :=
  let a0 := a % 2; let a1 := (a / 2) % 2; let a2 := (a / 4) % 2; let a3 := (a / 8) % 2
  let b0 := b % 2; let b1 := (b / 2) % 2; let b2 := (b / 4) % 2; let b3 := (b / 8) % 2
  ((a0 + b0) % 2) + 2 * ((a1 + b1) % 2) + 4 * ((a2 + b2) % 2) + 8 * ((a3 + b3) % 2)

private def mulF16Val (a b : Nat) : Nat :=
  -- GF(16) = F_2[w]/(w^4 + w + 1)
  let step := fun (acc cur bit : Nat) => if bit % 2 == 1 then xor16 acc cur else acc
  let dbl := fun (x : Nat) =>
    let shifted := (x * 2) % 16
    if x / 8 == 1 then xor16 shifted 3 else shifted
  let a0 := a
  let a1 := dbl a0
  let a2 := dbl a1
  let a3 := dbl a2
  let r0 := step 0 a0 b
  let r1 := step r0 a1 (b / 2)
  let r2 := step r1 a2 (b / 4)
  step r2 a3 (b / 8)

/-- Order-16 model `8x + 9y` over `𝔽₁₆ = 𝔽₂[w]/(w⁴ + w + 1)` for `gap16_1`:
    `x * ((x * y) * (y * (z * x))) = z`. -/
def opGap16Fin16 (x y : Fin 16) : Fin 16 :=
  ⟨xor16 (mulF16Val 8 x.val) (mulF16Val 9 y.val) % 16, Nat.mod_lt _ (by decide)⟩

/-- Law `gap16_1` (external Z3 UNSAT at orders 2–6; characteristic-2 linear spectrum) admits a
    verified order-16 model over `𝔽₁₆` (ZERO axioms). -/
theorem bin5_gap16_order16_model :
    (∀ x y z : Fin 16,
      opGap16Fin16 x (opGap16Fin16 (opGap16Fin16 x y) (opGap16Fin16 y (opGap16Fin16 z x))) = z) ∧
    (⟨0, by decide⟩ : Fin 16) ≠ ⟨1, by decide⟩ := by
  decide

/-- Order-19 model `7x + 8y + 5z (mod 19)` for 4-op ternary record gap `ter4_q19`:
    `t x y (t y (t y z (t x z x)) x) = z`. -/
def tTer4Q19Fin19 (x y z : Fin 19) : Fin 19 :=
  ⟨(7 * x.val + 8 * y.val + 5 * z.val) % 19, Nat.mod_lt _ (by decide)⟩

/-- 4-op ternary law `ter4_q19` (no linear models on `𝔽₂..𝔽₁₇`; external Z3 UNSAT at orders 2–4)
    admits a verified order-19 prime model `7x + 8y + 5z (mod 19)` (ZERO axioms). -/
theorem ter4_q19_order19_model :
    (∀ x y z : Fin 19,
      tTer4Q19Fin19 x y (tTer4Q19Fin19 y (tTer4Q19Fin19 y z (tTer4Q19Fin19 x z x)) x) = z) ∧
    (⟨0, by decide⟩ : Fin 19) ≠ ⟨1, by decide⟩ := by
  decide

/-! ### Axiom-Hygiene Guards (100% coverage of all 20 public theorems) -/

/-- info: 'TabulaRasa.Discovered.CampaignCycle2.p2_idem' does not depend on any axioms -/
#guard_msgs in #print axioms p2_idem

/-- info: 'TabulaRasa.Discovered.CampaignCycle2.p2_finite_iff_pixley' depends on axioms: [propext] -/
#guard_msgs in #print axioms p2_finite_iff_pixley

/-- info: 'TabulaRasa.Discovered.CampaignCycle2.p2_infinite_non_pixley' depends on axioms: [propext] -/
#guard_msgs in #print axioms p2_infinite_non_pixley

/-- info: 'TabulaRasa.Discovered.CampaignCycle2.pix43_4_order7_nonpixley' does not depend on any axioms -/
#guard_msgs in #print axioms pix43_4_order7_nonpixley

/-- info: 'TabulaRasa.Discovered.CampaignCycle2.pix43_4_infinite_nonpixley' depends on axioms: [propext] -/
#guard_msgs in #print axioms pix43_4_infinite_nonpixley

/-- info: 'TabulaRasa.Discovered.CampaignCycle2.gap17_1_idem' does not depend on any axioms -/
#guard_msgs in #print axioms gap17_1_idem

/-- info: 'TabulaRasa.Discovered.CampaignCycle2.gap17_1_ldist' does not depend on any axioms -/
#guard_msgs in #print axioms gap17_1_ldist

/-- info: 'TabulaRasa.Discovered.CampaignCycle2.gap17_1_L3R' does not depend on any axioms -/
#guard_msgs in #print axioms gap17_1_L3R

/-- info: 'TabulaRasa.Discovered.CampaignCycle2.gap17_1_flex1' does not depend on any axioms -/
#guard_msgs in #print axioms gap17_1_flex1

/-- info: 'TabulaRasa.Discovered.CampaignCycle2.gap17_1_flex2' does not depend on any axioms -/
#guard_msgs in #print axioms gap17_1_flex2

/-- info: 'TabulaRasa.Discovered.CampaignCycle2.gap17_1_rdist' does not depend on any axioms -/
#guard_msgs in #print axioms gap17_1_rdist

/-- info: 'TabulaRasa.Discovered.CampaignCycle2.gap17_1_tri1' does not depend on any axioms -/
#guard_msgs in #print axioms gap17_1_tri1

/-- info: 'TabulaRasa.Discovered.CampaignCycle2.gap17_1_quasigroup' does not depend on any axioms -/
#guard_msgs in #print axioms gap17_1_quasigroup

/-- info: 'TabulaRasa.Discovered.CampaignCycle2.gap17_1_medial_forces_char17' does not depend on any axioms -/
#guard_msgs in #print axioms gap17_1_medial_forces_char17

/-- info: 'TabulaRasa.Discovered.CampaignCycle2.gap17_1_medial_finite_div17' depends on axioms: [propext] -/
#guard_msgs in #print axioms gap17_1_medial_finite_div17

/-- info: 'TabulaRasa.Discovered.CampaignCycle2.gap17_1_order17_model' does not depend on any axioms -/
#guard_msgs in #print axioms gap17_1_order17_model

/-- info: 'TabulaRasa.Discovered.CampaignCycle2.bin5_L30_order17_model' does not depend on any axioms -/
#guard_msgs in #print axioms bin5_L30_order17_model

/-- info: 'TabulaRasa.Discovered.CampaignCycle2.bin5_L19_order11_model' does not depend on any axioms -/
#guard_msgs in #print axioms bin5_L19_order11_model

/-- info: 'TabulaRasa.Discovered.CampaignCycle2.bin5_gap16_order16_model' does not depend on any axioms -/
#guard_msgs in #print axioms bin5_gap16_order16_model

/-- info: 'TabulaRasa.Discovered.CampaignCycle2.ter4_q19_order19_model' does not depend on any axioms -/
#guard_msgs in #print axioms ter4_q19_order19_model

end TabulaRasa.Discovered.CampaignCycle2

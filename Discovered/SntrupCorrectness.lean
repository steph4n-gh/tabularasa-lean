/-
# Streamlined NTRU Prime — Core PKE Zero Decryption Failure Formal Verification

Standalone, zero-Mathlib Lean 4 formalization proving **100% deterministic
zero decryption failures** (both constructive key-generation invertibility of `3f`
in `R/q` and exact round-trip decryption, including the Round 3 §2.3.4 weight-`w`
fallback check) for the **core deterministic public-key encryption (PKE) primitive**
of Streamlined NTRU Prime over `R = ℤ[t]/(t^p - t - 1)` on four of the six official
NIST Round 3 / OpenSSH parameter sets (`sntrup953` and `sntrup1013` are not included
here):

- **`sntrup653`**:  `(p = 653,  q = 4621, w = 288)`  (`16w + 1 = 4609 ≤ 4621`)
- **`sntrup761`**:  `(p = 761,  q = 4591, w = 286)`  (`16w + 1 = 4577 ≤ 4591`, OpenSSH 9.0–9.9 default)
- **`sntrup857`**:  `(p = 857,  q = 5167, w = 322)`  (`16w + 1 = 5153 ≤ 5167`)
- **`sntrup1277`**: `(p = 1277, q = 7879, w = 492)`  (`16w + 1 = 7873 ≤ 7879`, NIST Cat-5)

**Scope note:** This module formalizes the algebraic core PKE (coefficient rings,
KeyGen invertibility of `3f ∈ R/q`, rounding encryption, and Round 3 §2.3.4
decryption with weight-`w` fallback). Invertibility of `g` in `R/3` (`IsUnitMod3`)
is an explicit hypothesis matching KeyGen rejection sampling. The outer
Fujisaki–Okamoto KEM wrapper (hashing, confirmation hash, byte serialization, and
implicit rejection) is outside the scope of this module.

Every proof uses zero Mathlib, zero `sorry`, zero `native_decide`, zero `omega`,
zero `Classical.choice`, zero `Quot.sound`, zero `funext`, and zero `set_option`
overrides. Every public theorem is guarded by `#guard_msgs in #print axioms`
showing at most `[propext]` (zero axioms or `[propext]`).
-/

import Discovered.NonCyclotomicRingCertifier
import Discovered.PrimeDegreeIrreducibility

namespace SntrupCorrectness

open NonCyclotomicRingCertifier
open PrimeDegreeIrreducibility
open UniversalMagmaRealization
open UniversalMatrixAndPhaseTransition
open ExactPhaseBoundary
open BeyondTorsionAndCommutativity

/-! ============================================================================
## SECTION 1 — CONSTRUCTIVE INTEGER CONGRUENCE, CENTERED MOD, & `round3`
============================================================================ -/

private theorem ite_pos_local {P : Prop} [Decidable P] {α : Type} {a b : α} (h : P) :
    (if P then a else b) = a := ite_eq_left h

private theorem ite_neg_local {P : Prop} [Decidable P] {α : Type} {a b : α} (h : ¬ P) :
    (if P then a else b) = b := ite_eq_right h

/-- Exact divisibility congruence `a ≡ b (mod m)` in `ℤ`. -/
def zModEq (m : Nat) (a b : Int) : Prop :=
  ∃ k : Int, a - b = Int.ofNat m * k

private theorem int_add4_swap (a b c d : Int) : (a + b) + (c + d) = (a + c) + (b + d) := by
  rw [Int.add_assoc a b (c + d), ← Int.add_assoc b c d, Int.add_comm b c,
      Int.add_assoc c b d, ← Int.add_assoc a c (b + d)]

private theorem zModEq_refl (m : Nat) (a : Int) : zModEq m a a :=
  ⟨0, by rw [Int.sub_self, Int.mul_zero]⟩

private theorem zModEq_symm {m : Nat} {a b : Int} (h : zModEq m a b) : zModEq m b a := by
  obtain ⟨k, hk⟩ := h
  refine ⟨-k, ?_⟩
  rw [Int.mul_neg, ← hk, Int.neg_sub]

private theorem zModEq_trans {m : Nat} {a b c : Int}
    (h1 : zModEq m a b) (h2 : zModEq m b c) : zModEq m a c := by
  obtain ⟨k1, hk1⟩ := h1
  obtain ⟨k2, hk2⟩ := h2
  refine ⟨k1 + k2, ?_⟩
  rw [Int.mul_add, ← hk1, ← hk2]
  rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.sub_eq_add_neg,
      Int.add_assoc a (-b), ← Int.add_assoc (-b) b (-c), Int.add_left_neg, Int.zero_add]

private theorem zModEq_add {m : Nat} {a1 a2 b1 b2 : Int}
    (h1 : zModEq m a1 a2) (h2 : zModEq m b1 b2) : zModEq m (a1 + b1) (a2 + b2) := by
  obtain ⟨k1, hk1⟩ := h1
  obtain ⟨k2, hk2⟩ := h2
  refine ⟨k1 + k2, ?_⟩
  rw [Int.mul_add, ← hk1, ← hk2]
  rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.neg_add, int_add4_swap]

private theorem zModEq_sub {m : Nat} {a1 a2 b1 b2 : Int}
    (h1 : zModEq m a1 a2) (h2 : zModEq m b1 b2) : zModEq m (a1 - b1) (a2 - b2) := by
  obtain ⟨k1, hk1⟩ := h1
  obtain ⟨k2, hk2⟩ := h2
  refine ⟨k1 - k2, ?_⟩
  rw [Int.mul_sub, ← hk1, ← hk2]
  rw [Int.sub_eq_add_neg (a := a1 - b1), Int.sub_eq_add_neg (a := a1) (b := b1),
      Int.sub_eq_add_neg (a := a2) (b := b2),
      Int.sub_eq_add_neg (a := a1 - a2), Int.sub_eq_add_neg (a := a1) (b := a2),
      Int.sub_eq_add_neg (a := b1) (b := b2),
      Int.neg_add, Int.neg_neg, Int.neg_add, Int.neg_neg]
  exact int_add4_swap a1 (-b1) (-a2) b2

private theorem zModEq_mul_left {m : Nat} (c : Int) {a b : Int} (h : zModEq m a b) :
    zModEq m (c * a) (c * b) := by
  obtain ⟨k, hk⟩ := h
  refine ⟨c * k, ?_⟩
  rw [← Int.mul_sub, hk, ← Int.mul_assoc, Int.mul_comm c (Int.ofNat m), Int.mul_assoc]

private theorem zModEq_mul {m : Nat} {a1 a2 b1 b2 : Int}
    (h1 : zModEq m a1 a2) (h2 : zModEq m b1 b2) : zModEq m (a1 * b1) (a2 * b2) := by
  have hL : zModEq m (a1 * b1) (a1 * b2) := zModEq_mul_left a1 h2
  have hR : zModEq m (a1 * b2) (a2 * b2) := by
    rw [Int.mul_comm a1 b2, Int.mul_comm a2 b2]
    exact zModEq_mul_left b2 h1
  exact zModEq_trans hL hR

private theorem zModEq_zSum {m : Nat} : ∀ (n : Nat) (f g : Nat → Int),
    (∀ i, i < n → zModEq m (f i) (g i)) → zModEq m (zSum n f) (zSum n g)
  | 0, _, _, _ => zModEq_refl m 0
  | n + 1, f, g, h =>
    zModEq_add (zModEq_zSum n f g (fun i hi => h i (Nat.lt_succ_of_lt hi))) (h n (Nat.lt_succ_self n))

private theorem zSum_congr_local : ∀ (n : Nat) (f g : Nat → Int),
    (∀ i, i < n → f i = g i) → zSum n f = zSum n g
  | 0, _, _, _ => rfl
  | n + 1, f, g, h => by
    dsimp only [zSum]
    rw [zSum_congr_local n f g (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n)]

private theorem zSum_add_local : ∀ (n : Nat) (f g : Nat → Int),
    zSum n (fun i => f i + g i) = zSum n f + zSum n g
  | 0, _, _ => rfl
  | n + 1, f, g => by
    dsimp only [zSum]
    rw [zSum_add_local n f g, int_add4_swap]

private theorem zSum_scale_left_local (c : Int) : ∀ (n : Nat) (f : Nat → Int),
    zSum n (fun i => c * f i) = c * zSum n f
  | 0, _ => (Int.mul_zero c).symm
  | n + 1, f => by dsimp only [zSum]; rw [zSum_scale_left_local c n f, Int.mul_add]

private theorem zSum_zero_local : ∀ (n : Nat) (f : Nat → Int),
    (∀ i, i < n → f i = 0) → zSum n f = 0
  | 0, _, _ => rfl
  | n + 1, f, h => by
    dsimp only [zSum]
    rw [zSum_zero_local n f (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n), Int.add_zero]

private theorem zSum_single_local : ∀ (n idx : Nat), idx < n → ∀ (f : Nat → Int),
    (∀ i, i < n → i ≠ idx → f i = 0) → zSum n f = f idx
  | 0, _, h, _, _ => by cases h
  | n + 1, idx, hlt, f, hz => by
    dsimp only [zSum]
    cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hlt) with
    | inl hlt' =>
      rw [hz n (Nat.lt_succ_self n) (Nat.ne_of_gt hlt'), Int.add_zero]
      exact zSum_single_local n idx hlt' f (fun i hi hne => hz i (Nat.lt_succ_of_lt hi) hne)
    | inr heq =>
      rw [zSum_zero_local n f (fun i hi => hz i (Nat.lt_succ_of_lt hi) (by rw [heq]; exact Nat.ne_of_lt hi)),
          Int.zero_add, heq]

private theorem zSum_swap_local : ∀ (m n : Nat) (f : Nat → Nat → Int),
    zSum m (fun i => zSum n (fun j => f i j)) = zSum n (fun j => zSum m (fun i => f i j))
  | 0, n, f => (zSum_zero_local n _ (fun _ _ => rfl)).symm
  | m + 1, n, f => by
    dsimp only [zSum]
    rw [zSum_swap_local m n f, ← zSum_add_local]

/-- Centered modular reduction into `[-(q/2), q/2]` for odd `q`. -/
def centerMod (q : Nat) (x : Int) : Int :=
  let r : Int := x % Int.ofNat q
  if r ≤ Int.ofNat (q / 2) then r else r - Int.ofNat q

/-- Streamlined NTRU Prime `Round`: rounds `x` to the nearest multiple of `3`. -/
def round3 (x : Int) : Int :=
  x - centerMod 3 x

private theorem emod_sub_self (q : Nat) (x : Int) :
    x % Int.ofNat q - x = -(Int.ofNat q * (x / Int.ofNat q)) := by
  have hdm : Int.ofNat q * (x / Int.ofNat q) + x % Int.ofNat q = x := Int.mul_ediv_add_emod x (Int.ofNat q)
  have h1 : x % Int.ofNat q = x - Int.ofNat q * (x / Int.ofNat q) := by
    have h := congrArg (fun t => t - Int.ofNat q * (x / Int.ofNat q)) hdm
    rw [Int.add_comm (Int.ofNat q * (x / Int.ofNat q)), Int.add_sub_cancel] at h
    exact h
  rw [h1, Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.add_comm x, Int.add_assoc,
      Int.add_right_neg, Int.add_zero]

private theorem centerMod_zModEq (q : Nat) (x : Int) : zModEq q (centerMod q x) x := by
  unfold centerMod
  dsimp only
  by_cases hle : x % Int.ofNat q ≤ Int.ofNat (q / 2)
  · rw [ite_pos_local hle]
    exact ⟨-(x / Int.ofNat q), by rw [Int.mul_neg, emod_sub_self]⟩
  · rw [ite_neg_local hle]
    refine ⟨-(x / Int.ofNat q) - 1, ?_⟩
    rw [Int.mul_sub, Int.mul_neg, Int.mul_one, ← emod_sub_self q x]
    rw [Int.sub_eq_add_neg (a := x % Int.ofNat q - Int.ofNat q),
        Int.sub_eq_add_neg (a := x % Int.ofNat q) (b := Int.ofNat q),
        Int.sub_eq_add_neg (a := x % Int.ofNat q - x),
        Int.sub_eq_add_neg (a := x % Int.ofNat q) (b := x),
        Int.add_assoc, Int.add_comm (-Int.ofNat q) (-x), ← Int.add_assoc]

private theorem int_natAbs_of_le_bounds {x : Int} {B : Nat}
    (hlo : -(Int.ofNat B) ≤ x) (hhi : x ≤ Int.ofNat B) : x.natAbs ≤ B := by
  cases x with
  | ofNat n => exact Int.ofNat_le.mp hhi
  | negSucc n =>
    change n + 1 ≤ B
    have h1 : -(Int.ofNat B) ≤ -(Int.ofNat (n + 1)) := hlo
    have h2 : Int.ofNat (n + 1) ≤ Int.ofNat B := Int.le_of_neg_le_neg h1
    exact Int.ofNat_le.mp h2

theorem centerMod_natAbs_le {q : Nat} (hq : q % 2 = 1) (x : Int) :
    (centerMod q x).natAbs ≤ q / 2 := by
  have hq0 : 0 < q := by
    cases q with | zero => cases hq | succ _ => exact Nat.succ_pos _
  have hq_pos : (0 : Int) < Int.ofNat q := Int.ofNat_lt.mpr hq0
  have hdm : 2 * (q / 2) + 1 = q := by have h := Nat.div_add_mod q 2; rw [hq] at h; exact h
  unfold centerMod
  dsimp only
  have hr_nn : (0 : Int) ≤ x % Int.ofNat q := Int.emod_nonneg x (Int.ne_of_gt hq_pos)
  have hr_lt : x % Int.ofNat q < Int.ofNat q := Int.emod_lt_of_pos x hq_pos
  by_cases hle : x % Int.ofNat q ≤ Int.ofNat (q / 2)
  · rw [ite_pos_local hle]
    exact int_natAbs_of_le_bounds (Int.le_trans (Int.neg_nonpos_of_nonneg (Int.natCast_nonneg _)) hr_nn) hle
  · rw [ite_neg_local hle]
    have hr_ge : Int.ofNat (q / 2) + 1 ≤ x % Int.ofNat q := Int.not_le.mp hle
    have hlo : -(Int.ofNat (q / 2)) ≤ x % Int.ofNat q - Int.ofNat q := by
      have hq_nat : q = q / 2 + q / 2 + 1 := by rw [← Nat.two_mul]; exact hdm.symm
      have hq_eq : Int.ofNat q = Int.ofNat (q / 2) + Int.ofNat (q / 2) + 1 := congrArg Int.ofNat hq_nat
      have h1 := Int.sub_le_sub_right hr_ge (Int.ofNat q)
      have h2 : Int.ofNat (q / 2) + 1 - Int.ofNat q = -(Int.ofNat (q / 2)) := by
        rw [hq_eq, Int.sub_eq_add_neg, Int.neg_add, Int.neg_add]
        rw [Int.add_assoc (Int.ofNat (q / 2)) 1, Int.add_comm (1 : Int),
            Int.add_assoc _ (-1) 1, Int.add_left_neg, Int.add_zero,
            ← Int.add_assoc, Int.add_right_neg, Int.zero_add]
      rw [h2] at h1; exact h1
    have hhi : x % Int.ofNat q - Int.ofNat q ≤ Int.ofNat (q / 2) :=
      Int.le_trans (Int.sub_nonpos_of_le (Int.le_of_lt hr_lt)) (Int.natCast_nonneg _)
    exact int_natAbs_of_le_bounds hlo hhi

/-- Uniqueness of centered representatives: if `q` is odd, `x ≡ y (mod q)`, and `|y| ≤ q / 2`,
    then `centerMod q x = y` EXACTLY in `ℤ`! -/
theorem centerMod_eq_of_zModEq_bound {q : Nat} (hq : q % 2 = 1) {x y : Int}
    (heq : zModEq q x y) (hbd : y.natAbs ≤ q / 2) :
    centerMod q x = y := by
  have h1 : zModEq q (centerMod q x) y := zModEq_trans (centerMod_zModEq q x) heq
  obtain ⟨k, hk⟩ := h1
  have hcb : (centerMod q x).natAbs ≤ q / 2 := centerMod_natAbs_le hq x
  have hdiff_le : (centerMod q x - y).natAbs ≤ q / 2 + q / 2 := by
    rw [Int.sub_eq_add_neg]
    have htri := Int.natAbs_add_le (centerMod q x) (-y)
    rw [Int.natAbs_neg] at htri
    exact Nat.le_trans htri (Nat.add_le_add hcb hbd)
  have hlt_q : (centerMod q x - y).natAbs < q := by
    have hdm : q / 2 + q / 2 + 1 = q := by have h := Nat.div_add_mod q 2; rw [hq, Nat.two_mul] at h; exact h
    have hlt : (centerMod q x - y).natAbs < q / 2 + q / 2 + 1 := Nat.lt_succ_of_le hdiff_le
    rw [hdm] at hlt; exact hlt
  have hmul : q * k.natAbs < q := by
    have hna : (Int.ofNat q * k).natAbs = q * k.natAbs := by rw [Int.natAbs_mul]; rfl
    rw [← hna, ← hk]; exact hlt_q
  have hk0 : k.natAbs = 0 := by
    cases hkn : k.natAbs with
    | zero => rfl
    | succ m =>
      rw [hkn] at hmul
      exact False.elim (Nat.not_lt_of_ge (Nat.le_mul_of_pos_right q (Nat.succ_pos m)) hmul)
  rw [Int.natAbs_eq_zero.mp hk0, Int.mul_zero] at hk
  exact Int.eq_of_sub_eq_zero hk

/-- `round3 x` is always a multiple of `3`. -/
theorem round3_dvd3 (x : Int) : zModEq 3 (round3 x) 0 := by
  unfold round3
  have h := zModEq_sub (zModEq_refl 3 x) (centerMod_zModEq 3 x)
  rw [Int.sub_self] at h; exact h

/-- `round3 x` is always within distance `1` of `x`. -/
theorem round3_error_le_one (x : Int) : (round3 x - x).natAbs ≤ 1 := by
  unfold round3
  have h : x - centerMod 3 x - x = -(centerMod 3 x) := by
    rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.add_comm x (-centerMod 3 x),
        Int.add_assoc, Int.add_right_neg, Int.add_zero]
  rw [h, Int.natAbs_neg]
  exact centerMod_natAbs_le (by decide : 3 % 2 = 1) x

/-! ============================================================================
## SECTION 2 — RING LAWS ON `R = ℤ[t]/(t^p - t - 1)` (`trinomialMul`)
============================================================================ -/

/-- Pointwise polynomial addition in `R = ℤ[t]/(t^p - t - 1)`. -/
def ringAdd (u v : Nat → Int) : Nat → Int := fun k => u k + v k

/-- Scalar multiplication in `R`. -/
def ringScale (c : Int) (u : Nat → Int) : Nat → Int := fun k => c * u k

/-- Multiplicative identity `1 ∈ R`. -/
def ringOne : Nat → Int := fun k => if k = 0 then 1 else 0

/-- Coefficient-wise congruence modulo `m` on `R = ℤ[t]/(t^p - t - 1)`. -/
def ringModEq (p m : Nat) (u v : Nat → Int) : Prop :=
  ∀ k, k < p → zModEq m (u k) (v k)

/-- Multiplication by `t` in `ℤ[t]/(t^p - t - 1)` (using `t^p = t + 1`). -/
def tShift (p : Nat) (u : Nat → Int) : Nat → Int :=
  fun k => if k = 0 then u (p - 1) else if k = 1 then u 0 + u (p - 1) else u (k - 1)

/-- Repeated multiplication by `t`: `t^n · u` in `ℤ[t]/(t^p - t - 1)`. -/
def tShiftIter (p : Nat) : Nat → (Nat → Int) → (Nat → Int)
  | 0, u => u
  | n + 1, u => tShift p (tShiftIter p n u)

private theorem ringModEq_refl (p m : Nat) (u : Nat → Int) : ringModEq p m u u :=
  fun k _ => zModEq_refl m (u k)

private theorem ringModEq_trans {p m : Nat} {u v w : Nat → Int}
    (h1 : ringModEq p m u v) (h2 : ringModEq p m v w) : ringModEq p m u w :=
  fun k hk => zModEq_trans (h1 k hk) (h2 k hk)

private theorem polyConv_congr (p : Nat) {u1 u2 v1 v2 : Nat → Int}
    (hu : ∀ i, i < p → u1 i = u2 i) (hv : ∀ j, j < p → v1 j = v2 j) (m : Nat) :
    polyConv p u1 v1 m = polyConv p u2 v2 m := by
  dsimp only [polyConv]
  refine zSum_congr_local p _ _ (fun i hi => ?_)
  by_cases hc : i ≤ m ∧ m - i < p
  · rw [ite_pos_local hc, ite_pos_local hc, hu i hi, hv (m - i) hc.2]
  · rw [ite_neg_local hc, ite_neg_local hc]

private theorem polyConv_modEq (p modn : Nat) {u1 u2 v1 v2 : Nat → Int}
    (hu : ringModEq p modn u1 u2) (hv : ringModEq p modn v1 v2) (m : Nat) :
    zModEq modn (polyConv p u1 v1 m) (polyConv p u2 v2 m) := by
  dsimp only [polyConv]
  refine zModEq_zSum p _ _ (fun i hi => ?_)
  by_cases hc : i ≤ m ∧ m - i < p
  · rw [ite_pos_local hc, ite_pos_local hc]
    exact zModEq_mul (hu i hi) (hv (m - i) hc.2)
  · rw [ite_neg_local hc, ite_neg_local hc]; exact zModEq_refl modn 0

private theorem polyConv_add_left (p : Nat) (u1 u2 v : Nat → Int) (m : Nat) :
    polyConv p (ringAdd u1 u2) v m = polyConv p u1 v m + polyConv p u2 v m := by
  dsimp only [polyConv, ringAdd]
  rw [← zSum_add_local]
  refine zSum_congr_local p _ _ (fun i _ => ?_)
  by_cases hc : i ≤ m ∧ m - i < p
  · rw [ite_pos_local hc, ite_pos_local hc, ite_pos_local hc, Int.add_mul]
  · rw [ite_neg_local hc, ite_neg_local hc, ite_neg_local hc, Int.add_zero]

private theorem polyConv_add_right (p : Nat) (u v1 v2 : Nat → Int) (m : Nat) :
    polyConv p u (ringAdd v1 v2) m = polyConv p u v1 m + polyConv p u v2 m := by
  dsimp only [polyConv, ringAdd]
  rw [← zSum_add_local]
  refine zSum_congr_local p _ _ (fun i _ => ?_)
  by_cases hc : i ≤ m ∧ m - i < p
  · rw [ite_pos_local hc, ite_pos_local hc, ite_pos_local hc, Int.mul_add]
  · rw [ite_neg_local hc, ite_neg_local hc, ite_neg_local hc, Int.add_zero]

private theorem polyConv_scale_left (p : Nat) (c : Int) (u v : Nat → Int) (m : Nat) :
    polyConv p (ringScale c u) v m = c * polyConv p u v m := by
  dsimp only [polyConv, ringScale]
  rw [← zSum_scale_left_local]
  refine zSum_congr_local p _ _ (fun i _ => ?_)
  by_cases hc : i ≤ m ∧ m - i < p
  · rw [ite_pos_local hc, ite_pos_local hc, Int.mul_assoc]
  · rw [ite_neg_local hc, ite_neg_local hc, Int.mul_zero]

private theorem polyConv_comm (p : Nat) (u v : Nat → Int) (m : Nat) :
    polyConv p u v m = polyConv p v u m := by
  have hside : ∀ (a b : Nat → Int),
      polyConv p a b m = zSum p (fun i => zSum p (fun j => if i + j = m then a i * b j else 0)) := fun a b => by
    dsimp only [polyConv]
    refine zSum_congr_local p _ _ (fun i _ => ?_)
    by_cases hc : i ≤ m ∧ m - i < p
    · rw [ite_pos_local hc]
      have huniq := zSum_single_local p (m - i) hc.2 (fun j => if i + j = m then a i * b j else 0) (fun j _ hne => by
        have hneq : i + j ≠ m := fun heq => hne (by
          have h1 := congrArg (fun t => t - i) heq
          rw [Nat.add_sub_cancel_left] at h1; exact h1)
        rw [ite_neg_local hneq])
      rw [huniq, ite_pos_local (Nat.add_sub_of_le hc.1)]
    · rw [ite_neg_local hc]
      refine (zSum_zero_local p _ (fun j hj => ?_)).symm
      have hneq : i + j ≠ m := fun heq => hc ⟨by rw [← heq]; exact Nat.le_add_right i j, by
        have h1 := congrArg (fun t => t - i) heq
        rw [Nat.add_sub_cancel_left] at h1; rw [← h1]; exact hj⟩
      rw [ite_neg_local hneq]
  rw [hside u v, hside v u, zSum_swap_local p p]
  refine zSum_congr_local p _ _ (fun j _ => zSum_congr_local p _ _ (fun i _ => ?_))
  by_cases h : i + j = m
  · have h' : j + i = m := by rw [Nat.add_comm]; exact h
    rw [ite_pos_local h, ite_pos_local h', Int.mul_comm]
  · have h' : j + i ≠ m := fun heq => h (by rw [Nat.add_comm]; exact heq)
    rw [ite_neg_local h, ite_neg_local h']

theorem trinomialMul_congr (p : Nat) {u1 u2 v1 v2 : Nat → Int}
    (hu : ∀ i, i < p → u1 i = u2 i) (hv : ∀ j, j < p → v1 j = v2 j) (k : Nat) :
    trinomialMul p u1 v1 k = trinomialMul p u2 v2 k := by
  dsimp only [trinomialMul]
  rw [polyConv_congr p hu hv k, polyConv_congr p hu hv (p + k)]
  by_cases hk : k = 0
  · rw [ite_pos_local hk, ite_pos_local hk]
  · rw [ite_neg_local hk, ite_neg_local hk, polyConv_congr p hu hv (p + k - 1)]

theorem trinomialMul_comm (p : Nat) (u v : Nat → Int) (k : Nat) :
    trinomialMul p u v k = trinomialMul p v u k := by
  dsimp only [trinomialMul]
  rw [polyConv_comm p u v k, polyConv_comm p u v (p + k)]
  by_cases hk : k = 0
  · rw [ite_pos_local hk, ite_pos_local hk]
  · rw [ite_neg_local hk, ite_neg_local hk, polyConv_comm p u v (p + k - 1)]

theorem trinomialMul_modEq {p m : Nat} {u1 u2 v1 v2 : Nat → Int}
    (hu : ringModEq p m u1 u2) (hv : ringModEq p m v1 v2) :
    ringModEq p m (trinomialMul p u1 v1) (trinomialMul p u2 v2) := by
  intro k _
  dsimp only [trinomialMul]
  refine zModEq_add (zModEq_add (polyConv_modEq p m hu hv k) (polyConv_modEq p m hu hv (p + k))) ?_
  by_cases hk : k = 0
  · rw [ite_pos_local hk, ite_pos_local hk]; exact zModEq_refl m 0
  · rw [ite_neg_local hk, ite_neg_local hk]; exact polyConv_modEq p m hu hv (p + k - 1)

theorem trinomialMul_add_left (p : Nat) (u1 u2 v : Nat → Int) (k : Nat) :
    trinomialMul p (ringAdd u1 u2) v k = trinomialMul p u1 v k + trinomialMul p u2 v k := by
  dsimp only [trinomialMul]
  rw [polyConv_add_left, polyConv_add_left]
  by_cases hk : k = 0
  · rw [ite_pos_local hk, ite_pos_local hk, ite_pos_local hk, Int.add_zero, Int.add_zero, Int.add_zero, int_add4_swap]
  · rw [ite_neg_local hk, ite_neg_local hk, ite_neg_local hk, polyConv_add_left]
    rw [int_add4_swap (polyConv p u1 v k) (polyConv p u2 v k) (polyConv p u1 v (p + k)) (polyConv p u2 v (p + k))]
    exact int_add4_swap _ _ _ _

theorem trinomialMul_add_right (p : Nat) (u v1 v2 : Nat → Int) (k : Nat) :
    trinomialMul p u (ringAdd v1 v2) k = trinomialMul p u v1 k + trinomialMul p u v2 k := by
  rw [trinomialMul_comm p u, trinomialMul_add_left, trinomialMul_comm p v1, trinomialMul_comm p v2]

theorem trinomialMul_scale_left (p : Nat) (c : Int) (u v : Nat → Int) (k : Nat) :
    trinomialMul p (ringScale c u) v k = c * trinomialMul p u v k := by
  dsimp only [trinomialMul]
  rw [polyConv_scale_left, polyConv_scale_left, Int.mul_add, Int.mul_add]
  by_cases hk : k = 0
  · rw [ite_pos_local hk, ite_pos_local hk, Int.mul_zero]
  · rw [ite_neg_local hk, ite_neg_local hk, polyConv_scale_left]

theorem trinomialMul_scale_right (p : Nat) (c : Int) (u v : Nat → Int) (k : Nat) :
    trinomialMul p u (ringScale c v) k = c * trinomialMul p u v k := by
  rw [trinomialMul_comm p u, trinomialMul_scale_left, trinomialMul_comm p v]

private theorem trinomialMul_zSum_left (p : Nat) : ∀ (n : Nat) (F : Nat → Nat → Int) (v : Nat → Int) (k : Nat),
    trinomialMul p (fun i => zSum n (fun r => F r i)) v k = zSum n (fun r => trinomialMul p (F r) v k)
  | 0, _, v, k => by
    dsimp only [trinomialMul, polyConv, zSum]
    have hz : ∀ m, zSum p (fun i => if i ≤ m ∧ m - i < p then 0 * v (m - i) else 0) = 0 := fun m =>
      zSum_zero_local p _ (fun i _ => by
        by_cases hc : i ≤ m ∧ m - i < p
        · rw [ite_pos_local hc, Int.zero_mul]
        · rw [ite_neg_local hc])
    rw [hz k, hz (p + k), Int.add_zero]
    by_cases hk : k = 0
    · rw [ite_pos_local hk, Int.add_zero]
    · rw [ite_neg_local hk, hz (p + k - 1), Int.add_zero]
  | n + 1, F, v, k => by
    change trinomialMul p (ringAdd (fun i => zSum n (fun r => F r i)) (F n)) v k = _
    rw [trinomialMul_add_left, trinomialMul_zSum_left p n F v k]; rfl

theorem trinomialMul_one_left {p : Nat} (hp : 1 ≤ p) (u : Nat → Int) {k : Nat} (hk : k < p) :
    trinomialMul p ringOne u k = u k := by
  have hpc : ∀ m, polyConv p ringOne u m = if m < p then u m else 0 := fun m => by
    dsimp only [polyConv]
    have h1 := zSum_single_local p 0 hp (fun i => if i ≤ m ∧ m - i < p then ringOne i * u (m - i) else 0) (fun i _ hi0 => by
      by_cases hc : i ≤ m ∧ m - i < p
      · rw [ite_pos_local hc]; dsimp only [ringOne]; rw [ite_neg_local hi0, Int.zero_mul]
      · rw [ite_neg_local hc])
    rw [h1]
    by_cases hm : m < p
    · have hc : 0 ≤ m ∧ m - 0 < p := ⟨Nat.zero_le m, hm⟩
      rw [ite_pos_local hm, ite_pos_local hc]; dsimp only [ringOne]; rw [ite_pos_local rfl, Int.one_mul, Nat.sub_zero]
    · have hnc : ¬ (0 ≤ m ∧ m - 0 < p) := fun h => hm h.2
      rw [ite_neg_local hm, ite_neg_local hnc]
  dsimp only [trinomialMul]
  rw [hpc k, hpc (p + k), ite_pos_local hk, ite_neg_local (Nat.not_lt_of_ge (Nat.le_add_right p k)), Int.add_zero]
  by_cases hk0 : k = 0
  · rw [ite_pos_local hk0, Int.add_zero]
  · rw [ite_neg_local hk0, hpc (p + k - 1)]
    have hge : p ≤ p + k - 1 := by
      cases k with
      | zero => exact False.elim (hk0 rfl)
      | succ k' => rw [← Nat.add_assoc, Nat.add_sub_cancel]; exact Nat.le_add_right p k'
    rw [ite_neg_local (Nat.not_lt_of_ge hge), Int.add_zero]

theorem trinomialMul_one_right {p : Nat} (hp : 1 ≤ p) (u : Nat → Int) {k : Nat} (hk : k < p) :
    trinomialMul p u ringOne k = u k := by
  rw [trinomialMul_comm, trinomialMul_one_left hp u hk]

/-- Clean algebraic cancellation proof that `trinomialMul` commutes with `tShift` (`t · (u · v) = u · (t · v)`). -/
private theorem polyConv_tShift {p : Nat} (hp : 3 ≤ p) (u v : Nat → Int) :
    ∀ k, k < p → trinomialMul p u (tShift p v) k = tShift p (trinomialMul p u v) k := by
  have hp0 : 0 < p := Nat.lt_of_lt_of_le (by decide : 0 < 3) hp
  have hp1 : 1 ≤ p := hp0
  have hpm1_lt : p - 1 < p := Nat.sub_lt hp0 (by decide : 0 < 1)
  have hpm1_ne0 : p - 1 ≠ 0 := by
    cases p with | zero => cases hp | succ p1 =>
      cases p1 with
      | zero => exact False.elim (Nat.not_lt_of_ge hp (by decide : 1 < 3))
      | succ p2 => exact Nat.succ_ne_zero p2
  -- Split `tShift p v = shiftUp + wrapTerm`!
  let shiftUp : Nat → Int := fun j => if j = 0 then 0 else v (j - 1)
  let wrapTerm : Nat → Int := fun j => if j = 0 ∨ j = 1 then v (p - 1) else 0
  have ht_eq : ∀ j, j < p → tShift p v j = ringAdd shiftUp wrapTerm j := fun j _ => by
    dsimp only [tShift, ringAdd, shiftUp, wrapTerm]
    cases j with
    | zero => rw [ite_pos_local rfl, ite_pos_local rfl, ite_pos_local (Or.inl rfl), Int.zero_add]
    | succ j' =>
      cases j' with
      | zero =>
        rw [ite_neg_local (by decide : 0 + 1 ≠ 0), ite_pos_local rfl,
            ite_neg_local (by decide : 0 + 1 ≠ 0), ite_pos_local (Or.inr rfl), Nat.succ_sub_one]
      | succ j'' =>
        have hne : ¬ (j'' + 2 = 0 ∨ j'' + 2 = 1) := by
          intro h; cases h with
          | inl h0 => exact Nat.succ_ne_zero _ h0
          | inr h1 => exact Nat.succ_ne_zero _ (Nat.succ.inj h1)
        rw [ite_neg_local (Nat.succ_ne_zero _), ite_neg_local (fun h => Nat.succ_ne_zero j'' (Nat.succ.inj h)),
            ite_neg_local (Nat.succ_ne_zero _), ite_neg_local hne, Int.add_zero]
  -- Formula 1: `polyConv p u shiftUp m` for `m = 0`, `1 ≤ m < p`, and `p ≤ m < 2p`!
  have hconv_shift_0 : polyConv p u shiftUp 0 = 0 := by
    dsimp only [polyConv]
    refine zSum_zero_local p _ (fun i _ => ?_)
    by_cases hc : i ≤ 0 ∧ 0 - i < p
    · rw [ite_pos_local hc, Nat.zero_sub]; dsimp only [shiftUp]; rw [ite_pos_local rfl, Int.mul_zero]
    · rw [ite_neg_local hc]
  have hconv_shift_lt : ∀ m, 1 ≤ m → m < p → polyConv p u shiftUp m = polyConv p u v (m - 1) := fun m hm1 hmp => by
    dsimp only [polyConv]
    refine zSum_congr_local p _ _ (fun i hi => ?_)
    cases Nat.lt_or_ge i m with
    | inl him =>
      have h1 : i ≤ m ∧ m - i < p := ⟨Nat.le_of_lt him, Nat.lt_of_le_of_lt (Nat.sub_le m i) hmp⟩
      have hle' : i ≤ m - 1 := Nat.le_sub_one_of_lt him
      have h2 : i ≤ m - 1 ∧ m - 1 - i < p := ⟨hle', Nat.lt_of_le_of_lt (Nat.sub_le (m - 1) i) (Nat.lt_of_le_of_lt (Nat.sub_le m 1) hmp)⟩
      rw [ite_pos_local h1, ite_pos_local h2]
      dsimp only [shiftUp]
      rw [ite_neg_local (Nat.ne_of_gt (Nat.sub_pos_of_lt him)), Nat.sub_right_comm]
    | inr him =>
      cases Nat.eq_or_lt_of_le him with
      | inl heq =>
        have h1 : i ≤ m ∧ m - i < p := ⟨Nat.le_of_eq heq.symm, by rw [← heq, Nat.sub_self]; exact hp0⟩
        have hnot : ¬ (i ≤ m - 1 ∧ m - 1 - i < p) := fun h =>
          Nat.not_lt_of_ge h.1 (by rw [← heq]; exact Nat.sub_lt (Nat.lt_of_lt_of_le (by decide : 0 < 1) hm1) (by decide : 0 < 1))
        rw [ite_pos_local h1, ite_neg_local hnot]; dsimp only [shiftUp]
        rw [← heq, Nat.sub_self, ite_pos_local rfl, Int.mul_zero]
      | inr hgt =>
        have hnot1 : ¬ (i ≤ m ∧ m - i < p) := fun h => Nat.not_lt_of_ge h.1 hgt
        have hnot2 : ¬ (i ≤ m - 1 ∧ m - 1 - i < p) := fun h =>
          Nat.not_lt_of_ge (Nat.le_trans h.1 (Nat.sub_le m 1)) hgt
        rw [ite_neg_local hnot1, ite_neg_local hnot2]
  have hconv_shift_ge : ∀ r, r < p → polyConv p u shiftUp (p + r) + u r * v (p - 1) = polyConv p u v (p + r - 1) := fun r hr => by
    -- Every `i < p` with `i ≠ r` matches identically; at `i = r`, `shiftUp` gives `0` while RHS gives `u r * v (p - 1)`!
    have hdiff : polyConv p u v (p + r - 1) =
        zSum p (fun i => (if i ≤ p + r ∧ p + r - i < p then u i * shiftUp (p + r - i) else 0) +
                         (if i = r then u r * v (p - 1) else 0)) := by
      dsimp only [polyConv]
      refine zSum_congr_local p _ _ (fun i hi => ?_)
      have hpr1 : p + r - 1 = (p - 1) + r := by rw [Nat.add_comm p r, Nat.add_sub_assoc hp1, Nat.add_comm]
      cases Nat.lt_or_ge i r with
      | inl hir =>
        -- `p + r - i > p` and `p + r - 1 - i ≥ p`!
        have hnot1 : ¬ (i ≤ p + r ∧ p + r - i < p) := fun h => by
          have hge : p ≤ p + r - i := by rw [Nat.add_sub_assoc (Nat.le_of_lt hir)]; exact Nat.le_add_right p _
          exact Nat.not_lt_of_ge hge h.2
        have hnot2 : ¬ (i ≤ p + r - 1 ∧ p + r - 1 - i < p) := fun h => by
          have hge : p ≤ p + r - 1 - i := by
            have h1 : i + p ≤ p + r - 1 := by
              rw [hpr1, Nat.add_comm (p - 1) r]
              have h2 : i + 1 ≤ r := hir
              have h3 := Nat.add_le_add_right h2 (p - 1)
              rw [Nat.add_assoc, Nat.add_comm 1 (p - 1), Nat.sub_add_cancel hp1] at h3; exact h3
            have h2 := Nat.sub_le_sub_right h1 i
            rw [Nat.add_sub_cancel_left] at h2; exact h2
          exact Nat.not_lt_of_ge hge h.2
        rw [ite_neg_local hnot2, ite_neg_local hnot1, ite_neg_local (Nat.ne_of_lt hir), Int.add_zero]
      | inr hir =>
        cases Nat.eq_or_lt_of_le hir with
        | inl heq =>
          subst heq
          have hnot1 : ¬ (r ≤ p + r ∧ p + r - r < p) := fun h => by
            rw [Nat.add_sub_cancel] at h; exact Nat.lt_irrefl p h.2
          have hyes2 : r ≤ p + r - 1 ∧ p + r - 1 - r < p := by
            rw [hpr1, Nat.add_sub_cancel]
            exact ⟨Nat.le_add_left r (p - 1), hpm1_lt⟩
          rw [ite_pos_local hyes2, ite_neg_local hnot1, ite_pos_local rfl, Int.zero_add, hpr1, Nat.add_sub_cancel]
        | inr hgt =>
          -- `r < i < p` => both `p + r - i < p` and `p + r - 1 - i < p` and `p + r - i ≥ 1`!
          have hle1 : i ≤ p + r := Nat.le_trans (Nat.le_of_lt hi) (Nat.le_add_right p r)
          have hlt1 : p + r - i < p := by
            have h1 : p + r < p + i := Nat.add_lt_add_left hgt p
            have h2 := Nat.sub_lt_sub_right hle1 h1
            rw [Nat.add_sub_cancel] at h2; exact h2
          have hle2 : i ≤ p + r - 1 := by
            have h1 : i + 1 ≤ p + r := Nat.le_trans hi (Nat.le_add_right p r)
            have h2 := Nat.sub_le_sub_right h1 1
            rw [Nat.add_sub_cancel] at h2; exact h2
          have hlt2 : p + r - 1 - i < p := by
            rw [Nat.sub_right_comm]; exact Nat.lt_of_le_of_lt (Nat.sub_le _ 1) hlt1
          have hne0 : p + r - i ≠ 0 := Nat.ne_of_gt (Nat.sub_pos_of_lt (Nat.lt_of_lt_of_le hi (Nat.le_add_right p r)))
          rw [ite_pos_local ⟨hle2, hlt2⟩, ite_pos_local ⟨hle1, hlt1⟩, ite_neg_local (Nat.ne_of_gt hgt), Int.add_zero]
          dsimp only [shiftUp]; rw [ite_neg_local hne0, Nat.sub_right_comm]
    rw [hdiff, zSum_add_local, zSum_single_local p r hr _ (fun i _ hne => ite_neg_local hne), ite_pos_local rfl]
    rfl
  -- Formula 2: `polyConv p u wrapTerm m`!
  have hconv_wrap : ∀ m,
      polyConv p u wrapTerm m =
      (if m < p then u m * v (p - 1) else 0) +
      (if 1 ≤ m ∧ m - 1 < p then u (m - 1) * v (p - 1) else 0) := fun m => by
    -- Split `wrapTerm j = (if j = 0 then v (p - 1) else 0) + (if j = 1 then v (p - 1) else 0)`!
    let w0 : Nat → Int := fun j => if j = 0 then v (p - 1) else 0
    let w1 : Nat → Int := fun j => if j = 1 then v (p - 1) else 0
    have hw_eq : ∀ j, j < p → wrapTerm j = ringAdd w0 w1 j := fun j _ => by
      dsimp only [wrapTerm, ringAdd, w0, w1]
      cases j with
      | zero => rw [ite_pos_local (Or.inl rfl), ite_pos_local rfl, ite_neg_local (by decide : 0 ≠ 1), Int.add_zero]
      | succ j' =>
        cases j' with
        | zero => rw [ite_pos_local (Or.inr rfl), ite_neg_local (by decide : 1 ≠ 0), ite_pos_local rfl, Int.zero_add]
        | succ j'' =>
          have hne : ¬ (j'' + 2 = 0 ∨ j'' + 2 = 1) := by
            intro h; cases h with | inl h0 => exact Nat.succ_ne_zero _ h0 | inr h1 => exact Nat.succ_ne_zero _ (Nat.succ.inj h1)
          rw [ite_neg_local hne, ite_neg_local (Nat.succ_ne_zero _),
              ite_neg_local (fun h => Nat.succ_ne_zero j'' (Nat.succ.inj h)), Int.add_zero]
    rw [polyConv_congr p (fun _ _ => rfl) hw_eq, polyConv_add_right]
    have hw0_c : polyConv p u w0 m = if m < p then u m * v (p - 1) else 0 := by
      dsimp only [polyConv, w0]
      by_cases hm : m < p
      · rw [ite_pos_local hm, zSum_single_local p m hm _ (fun i _ hne => by
          by_cases hc : i ≤ m ∧ m - i < p
          · rw [ite_pos_local hc, ite_neg_local (Nat.ne_of_gt (Nat.sub_pos_of_lt (Nat.lt_of_le_of_ne hc.1 hne))), Int.mul_zero]
          · rw [ite_neg_local hc])]
        rw [ite_pos_local ⟨Nat.le_refl m, by rw [Nat.sub_self]; exact hp0⟩, Nat.sub_self, ite_pos_local rfl]
      · rw [ite_neg_local hm]
        refine zSum_zero_local p _ (fun i hi => ?_)
        by_cases hc : i ≤ m ∧ m - i < p
        · have hne : m - i ≠ 0 := Nat.ne_of_gt (Nat.sub_pos_of_lt (Nat.lt_of_lt_of_le hi (Nat.le_of_not_lt hm)))
          rw [ite_pos_local hc, ite_neg_local hne, Int.mul_zero]
        · rw [ite_neg_local hc]
    have hw1_c : polyConv p u w1 m = if 1 ≤ m ∧ m - 1 < p then u (m - 1) * v (p - 1) else 0 := by
      dsimp only [polyConv, w1]
      by_cases hm : 1 ≤ m ∧ m - 1 < p
      · rw [ite_pos_local hm, zSum_single_local p (m - 1) hm.2 _ (fun i _ hne => by
          by_cases hc : i ≤ m ∧ m - i < p
          · have hne1 : m - i ≠ 1 := fun h1 => hne (by
              have h2 := Nat.sub_add_cancel hc.1; rw [h1, Nat.add_comm] at h2
              have h3 := congrArg (fun t => t - 1) h2; rw [Nat.add_sub_cancel] at h3; exact h3)
            rw [ite_pos_local hc, ite_neg_local hne1, Int.mul_zero]
          · rw [ite_neg_local hc])]
        have hsub1 : m - (m - 1) = 1 := by
          have := Nat.sub_add_cancel hm.1
          exact Nat.sub_eq_of_eq_add (by rw [Nat.add_comm]; exact this.symm)
        rw [ite_pos_local ⟨Nat.sub_le m 1, by rw [hsub1]; exact Nat.lt_of_lt_of_le (by decide : 1 < 3) hp⟩, hsub1, ite_pos_local rfl]
      · rw [ite_neg_local hm]
        refine zSum_zero_local p _ (fun i hi => ?_)
        by_cases hc : i ≤ m ∧ m - i < p
        · have hne1 : m - i ≠ 1 := fun h1 => hm ⟨by
              have h2 := Nat.sub_add_cancel hc.1; rw [h1] at h2; rw [← h2]; exact Nat.le_add_right 1 i, by
              have h2 := Nat.sub_add_cancel hc.1; rw [h1, Nat.add_comm] at h2
              have h3 := congrArg (fun t => t - 1) h2; rw [Nat.add_sub_cancel] at h3; rw [← h3]; exact hi⟩
          rw [ite_pos_local hc, ite_neg_local hne1, Int.mul_zero]
        · rw [ite_neg_local hc]
    rw [hw0_c, hw1_c]
  -- Also `polyConv p u v (p + (p - 1)) = 0` and `polyConv p u v (p + (p - 1) - 1) = u (p - 1) * v (p - 1)`!
  have hconv_2pm1 : polyConv p u v (p + (p - 1)) = 0 := by
    dsimp only [polyConv]
    refine zSum_zero_local p _ (fun i hi => ?_)
    have hnot : ¬ (i ≤ p + (p - 1) ∧ p + (p - 1) - i < p) := fun h => by
      have hge : p ≤ p + (p - 1) - i := by
        rw [Nat.add_sub_assoc (Nat.le_sub_one_of_lt hi)]; exact Nat.le_add_right p _
      exact Nat.not_lt_of_ge hge h.2
    rw [ite_neg_local hnot]
  have hconv_2pm2 : polyConv p u v (p + (p - 1) - 1) = u (p - 1) * v (p - 1) := by
    have h2 : p + (p - 1) - 1 = (p - 1) + (p - 1) := by
      rw [Nat.add_comm p (p - 1), ← Nat.add_sub_assoc hp1 (p - 1)]
    rw [h2]; dsimp only [polyConv]
    rw [zSum_single_local p (p - 1) hpm1_lt _ (fun i hi hne => by
      have hlt : i < p - 1 := Nat.lt_of_le_of_ne (Nat.le_sub_one_of_lt hi) hne
      have hnot : ¬ (i ≤ (p - 1) + (p - 1) ∧ (p - 1) + (p - 1) - i < p) := fun h => by
        have hge : p ≤ (p - 1) + (p - 1) - i := by
          rw [Nat.add_sub_assoc (Nat.le_of_lt hlt)]
          have h1 : 1 ≤ p - 1 - i := Nat.sub_pos_of_lt hlt
          have h2 := Nat.add_le_add_left h1 (p - 1)
          rw [Nat.sub_add_cancel hp1] at h2; exact h2
        exact Nat.not_lt_of_ge hge h.2
      rw [ite_neg_local hnot])]
    rw [ite_pos_local ⟨Nat.le_add_right _ _, by rw [Nat.add_sub_cancel]; exact hpm1_lt⟩, Nat.add_sub_cancel]
  -- Now finish all 3 cases `k = 0`, `k = 1`, `k ≥ 2` in 5 lines each!
  intro k hk
  rw [trinomialMul_congr p (fun _ _ => rfl) ht_eq, trinomialMul_add_right]
  dsimp only [trinomialMul, tShift]
  cases k with
  | zero =>
    rw [ite_pos_local rfl, ite_pos_local rfl, ite_pos_local rfl, ite_neg_local hpm1_ne0,
        Int.add_zero, Int.add_zero, hconv_shift_0, Int.zero_add, hconv_wrap 0, hconv_wrap (p + 0),
        ite_pos_local hp0, ite_neg_local (fun h => Nat.not_lt_of_ge h.1 (by decide : 0 < 1)), Int.add_zero,
        Nat.add_zero, ite_neg_local (Nat.lt_irrefl p), Int.zero_add,
        ite_pos_local ⟨hp1, hpm1_lt⟩, hconv_2pm1, Int.add_zero, hconv_2pm2]
    have hsh := hconv_shift_ge 0 hp0
    rw [Nat.add_zero] at hsh
    -- Goal: `polyConv p u shiftUp p + (u 0 * v (p - 1) + u (p - 1) * v (p - 1)) = polyConv p u v (p - 1) + u (p - 1) * v (p - 1)`
    rw [← Int.add_assoc, hsh]
  | succ k' =>
    cases k' with
    | zero =>
      -- k = 1!
      have h1_lt : 1 < p := Nat.lt_of_lt_of_le (by decide : 1 < 3) hp
      rw [ite_neg_local (by decide : 0 + 1 ≠ 0), ite_neg_local (by decide : 0 + 1 ≠ 0),
          ite_neg_local (by decide : 0 + 1 ≠ 0), ite_pos_local rfl, ite_pos_local rfl,
          ite_neg_local hpm1_ne0, Int.add_zero, hconv_shift_lt 1 (Nat.le_refl 1) h1_lt, Nat.sub_self,
          hconv_wrap 1, hconv_wrap (p + 1), hconv_wrap (p + 1 - 1),
          ite_pos_local h1_lt, ite_pos_local ⟨Nat.le_refl 1, by rw [Nat.sub_self]; exact hp0⟩, Nat.sub_self,
          ite_neg_local (Nat.not_lt_of_ge (Nat.le_add_right p 1)),
          ite_neg_local (fun h => Nat.not_lt_of_ge (by rw [Nat.add_sub_cancel]; exact Nat.le_refl p) h.2),
          Int.add_zero, Int.add_zero, Nat.add_sub_cancel,
          ite_neg_local (Nat.lt_irrefl p), Int.zero_add, ite_pos_local ⟨hp1, hpm1_lt⟩,
          Nat.add_zero, hconv_2pm1, Int.add_zero, hconv_2pm2]
      have hsh1 := hconv_shift_ge 1 h1_lt
      rw [Nat.add_sub_cancel] at hsh1
      have hsh0 := hconv_shift_ge 0 hp0
      rw [Nat.add_zero] at hsh0
      -- Cancel `u 1 * v (p - 1)` with `hsh1` and `u 0 * v (p - 1)` with `hsh0`!
      have hclean : ∀ a b c x y z : Int,
          (a + b + c) + ((x + y) + z) = (a + (b + x)) + ((c + y) + z) := fun a b c x y z => by
        rw [int_add4_swap (a + b) c (x + y) z]
        have h1 : (a + b) + (x + y) = (a + (b + x)) + y := by
          rw [Int.add_assoc a b, ← Int.add_assoc b x y, ← Int.add_assoc a (b + x) y]
        rw [h1, Int.add_assoc (a + (b + x)) y (c + z), Int.add_comm y (c + z),
            Int.add_assoc c z y, Int.add_comm z y, ← Int.add_assoc c y z]
      rw [hclean, hsh1, hsh0, Nat.add_zero]
    | succ k'' =>
      -- k = k'' + 2 ≥ 2!
      have hk1_lt : k'' + 1 < p := Nat.lt_of_succ_lt hk
      have hne0 : k'' + 2 ≠ 0 := Nat.succ_ne_zero _
      have hne1 : k'' + 2 ≠ 1 := fun h => Nat.succ_ne_zero k'' (Nat.succ.inj h)
      have hne0' : k'' + 1 ≠ 0 := Nat.succ_ne_zero _
      have hsub1 : p + (k'' + 2) - 1 = p + (k'' + 1) := by
        change (p + (k'' + 1)) + 1 - 1 = p + (k'' + 1); exact Nat.add_sub_cancel _ 1
      rw [ite_neg_local hne0, ite_neg_local hne0, ite_neg_local hne0, ite_neg_local hne1, Nat.succ_sub_one, ite_neg_local hne0',
          hconv_shift_lt (k'' + 2) (Nat.succ_pos _) hk, Nat.succ_sub_one, hsub1,
          hconv_wrap (k'' + 2), hconv_wrap (p + (k'' + 2)), hconv_wrap (p + (k'' + 1)),
          ite_pos_local hk, ite_pos_local ⟨Nat.succ_pos _, hk1_lt⟩, Nat.succ_sub_one,
          ite_neg_local (Nat.not_lt_of_ge (Nat.le_add_right p (k'' + 2))),
          ite_neg_local (fun h => Nat.not_lt_of_ge (by rw [hsub1]; exact Nat.le_add_right p (k'' + 1)) h.2),
          ite_neg_local (Nat.not_lt_of_ge (Nat.le_add_right p (k'' + 1))),
          ite_neg_local (fun h => Nat.not_lt_of_ge (by rw [← Nat.add_assoc, Nat.add_sub_cancel]; exact Nat.le_add_right p k'') h.2),
          Int.add_zero, Int.add_zero, Int.add_zero]
      have hsh2 := hconv_shift_ge (k'' + 2) hk
      rw [hsub1] at hsh2
      have hsh1 := hconv_shift_ge (k'' + 1) hk1_lt
      have hclean : ∀ a b c x y : Int,
          (a + b + c) + (x + y) = (a + (b + x)) + (c + y) := fun a b c x y => by
        rw [int_add4_swap (a + b) c x y, Int.add_assoc a b x]
      rw [hclean, hsh2, hsh1]

private theorem tShift_congr {p : Nat} (hp : 3 ≤ p) {u v : Nat → Int}
    (h : ∀ i, i < p → u i = v i) (k : Nat) (hk : k < p) :
    tShift p u k = tShift p v k := by
  have hpm1 : p - 1 < p := Nat.sub_lt (Nat.lt_of_lt_of_le (by decide : 0 < 3) hp) (by decide : 0 < 1)
  have h0 : 0 < p := Nat.lt_of_lt_of_le (by decide : 0 < 3) hp
  dsimp only [tShift]
  by_cases hk0 : k = 0
  · rw [ite_pos_local hk0, ite_pos_local hk0, h (p - 1) hpm1]
  · rw [ite_neg_local hk0, ite_neg_local hk0]
    by_cases hk1 : k = 1
    · rw [ite_pos_local hk1, ite_pos_local hk1, h 0 h0, h (p - 1) hpm1]
    · rw [ite_neg_local hk1, ite_neg_local hk1, h (k - 1) (Nat.lt_of_le_of_lt (Nat.sub_le k 1) hk)]

private theorem tShiftIter_congr {p : Nat} (hp : 3 ≤ p) : ∀ (n : Nat) {u v : Nat → Int},
    (∀ i, i < p → u i = v i) → ∀ k, k < p → tShiftIter p n u k = tShiftIter p n v k
  | 0, _, _, h, k, hk => h k hk
  | n + 1, _, _, h, k, hk => tShift_congr hp (tShiftIter_congr hp n h) k hk

private theorem trinomialMul_tShiftIter_right {p : Nat} (hp : 3 ≤ p) (u v : Nat → Int) :
    ∀ (n k : Nat), k < p →
      trinomialMul p u (tShiftIter p n v) k = tShiftIter p n (trinomialMul p u v) k
  | 0, _, _ => rfl
  | n + 1, k, hk => by
    change trinomialMul p u (tShift p (tShiftIter p n v)) k = tShift p (tShiftIter p n (trinomialMul p u v)) k
    rw [polyConv_tShift hp u (tShiftIter p n v) k hk]
    exact tShift_congr hp (fun j hj => trinomialMul_tShiftIter_right hp u v n j hj) k hk

private theorem trinomialMul_tShiftIter_left {p : Nat} (hp : 3 ≤ p) (u v : Nat → Int) (n k : Nat) (hk : k < p) :
    trinomialMul p (tShiftIter p n u) v k = tShiftIter p n (trinomialMul p u v) k := by
  rw [trinomialMul_comm, trinomialMul_tShiftIter_right hp v u n k hk]
  exact tShiftIter_congr hp n (fun j _ => trinomialMul_comm p v u j) k hk

private theorem tShiftIter_ringOne {p : Nat} (hp : 3 ≤ p) : ∀ (a : Nat), a < p →
    ∀ k, k < p → tShiftIter p a ringOne k = (if k = a then 1 else 0)
  | 0, _, _, _ => rfl
  | a + 1, ha, k, hk => by
    change tShift p (tShiftIter p a ringOne) k = if k = a + 1 then 1 else 0
    have ha' : a < p := Nat.lt_trans (Nat.lt_succ_self a) ha
    have ih := tShiftIter_ringOne hp a ha'
    have hpm1_lt : p - 1 < p := Nat.sub_lt (Nat.lt_of_lt_of_le (by decide : 0 < 3) hp) (by decide : 0 < 1)
    have hpm1_ne_a : p - 1 ≠ a := Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.lt_succ_self a) (Nat.le_sub_one_of_lt ha))
    dsimp only [tShift]
    by_cases hk0 : k = 0
    · rw [ite_pos_local hk0, ih (p - 1) hpm1_lt, ite_neg_local hpm1_ne_a, ite_neg_local (by rw [hk0]; exact (Nat.succ_ne_zero a).symm)]
    · rw [ite_neg_local hk0]
      by_cases hk1 : k = 1
      · rw [ite_pos_local hk1, ih 0 (Nat.lt_of_lt_of_le (by decide : 0 < 3) hp), ih (p - 1) hpm1_lt,
            ite_neg_local hpm1_ne_a, Int.add_zero]
        cases a with
        | zero => rw [ite_pos_local rfl, ite_pos_local hk1]
        | succ a' =>
          rw [ite_neg_local (Nat.succ_ne_zero a').symm,
              ite_neg_local (by rw [hk1]; exact fun h => Nat.succ_ne_zero a' (Nat.succ.inj h).symm)]
      · rw [ite_neg_local hk1, ih (k - 1) (Nat.lt_of_le_of_lt (Nat.sub_le k 1) hk)]
        cases k with
        | zero => exact False.elim (hk0 rfl)
        | succ k' =>
          rw [Nat.succ_sub_one]
          by_cases hka : k' = a
          · rw [ite_pos_local hka, ite_pos_local (congrArg Nat.succ hka)]
          · rw [ite_neg_local hka, ite_neg_local (fun h => hka (Nat.succ.inj h))]

private theorem trinomialMul_eq_tShiftIter_sum {p : Nat} (hp : 3 ≤ p) (u v : Nat → Int) (k : Nat) (hk : k < p) :
    trinomialMul p u v k = zSum p (fun a => u a * tShiftIter p a v k) := by
  have hp1 : 1 ≤ p := Nat.le_trans (by decide : 1 ≤ 3) hp
  have hu_exp : ∀ i, i < p → u i = zSum p (fun a => u a * tShiftIter p a ringOne i) := fun i hi => by
    rw [zSum_single_local p i hi _ (fun a ha hne => by
      rw [tShiftIter_ringOne hp a ha i hi, ite_neg_local (Ne.symm hne), Int.mul_zero])]
    rw [tShiftIter_ringOne hp i hi i hi, ite_pos_local rfl, Int.mul_one]
  rw [trinomialMul_congr p hu_exp (fun _ _ => rfl), trinomialMul_zSum_left]
  refine zSum_congr_local p _ _ (fun a _ => ?_)
  change trinomialMul p (ringScale (u a) (tShiftIter p a ringOne)) v k = _
  rw [trinomialMul_scale_left, trinomialMul_tShiftIter_left hp ringOne v a k hk]
  exact congrArg (u a * ·) (tShiftIter_congr hp a (fun j hj => trinomialMul_one_left hp1 v hj) k hk)

/-- **Associativity of multiplication in `R = ℤ[t]/(t^p - t - 1)`** (`[propext]`-only!). -/
theorem trinomialMul_assoc {p : Nat} (hp : 3 ≤ p) (u v w : Nat → Int) {k : Nat} (hk : k < p) :
    trinomialMul p (trinomialMul p u v) w k = trinomialMul p u (trinomialMul p v w) k := by
  have h1 : ∀ i, i < p → trinomialMul p u v i = zSum p (fun a => u a * tShiftIter p a v i) :=
    fun i hi => trinomialMul_eq_tShiftIter_sum hp u v i hi
  rw [trinomialMul_congr p h1 (fun _ _ => rfl), trinomialMul_zSum_left, trinomialMul_eq_tShiftIter_sum hp u (trinomialMul p v w) k hk]
  refine zSum_congr_local p _ _ (fun a _ => ?_)
  change trinomialMul p (ringScale (u a) (tShiftIter p a v)) w k = _
  rw [trinomialMul_scale_left, trinomialMul_tShiftIter_left hp v w a k hk]

/-! ============================================================================
## SECTION 3 — `PolyMod` BRIDGE & CONSTRUCTIVE KEYGEN INVERTIBILITY IN `𝔽_q[t]/(t^p - t - 1)`
============================================================================ -/

/-- Canonical non-negative residue in `[0, q)` of an integer `x`. -/
def intModNat (q : Nat) (x : Int) : Nat :=
  (x % Int.ofNat q).toNat

private theorem intModNat_ofNat {q : Nat} (n : Nat) : intModNat q (Int.ofNat n) = n % q := by
  unfold intModNat
  change (Int.ofNat (n % q)).toNat = n % q
  rfl

private theorem intModNat_lt {q : Nat} (hq : 0 < q) (x : Int) : intModNat q x < q := by
  unfold intModNat
  have hq_pos : (0 : Int) < Int.ofNat q := Int.ofNat_lt.mpr hq
  have hnn : (0 : Int) ≤ x % Int.ofNat q := Int.emod_nonneg x (Int.ne_of_gt hq_pos)
  have hlt : x % Int.ofNat q < Int.ofNat q := Int.emod_lt_of_pos x hq_pos
  have hto : Int.ofNat (x % Int.ofNat q).toNat = x % Int.ofNat q := Int.toNat_of_nonneg hnn
  exact Int.ofNat_lt.mp (hto.symm ▸ hlt)

private theorem intModNat_zModEq {q : Nat} (hq : 0 < q) (x : Int) :
    zModEq q (Int.ofNat (intModNat q x)) x := by
  unfold intModNat
  have hq_pos : (0 : Int) < Int.ofNat q := Int.ofNat_lt.mpr hq
  have hnn : (0 : Int) ≤ x % Int.ofNat q := Int.emod_nonneg x (Int.ne_of_gt hq_pos)
  have hto : Int.ofNat (x % Int.ofNat q).toNat = x % Int.ofNat q := Int.toNat_of_nonneg hnn
  rw [hto]
  exact ⟨-(x / Int.ofNat q), by rw [Int.mul_neg, emod_sub_self]⟩

private theorem intModNat_eq_of_zModEq {q : Nat} (hq : 0 < q) {x y : Int} (h : zModEq q x y) :
    intModNat q x = intModNat q y := by
  have h1 := zModEq_trans (intModNat_zModEq hq x) (zModEq_trans h (zModEq_symm (intModNat_zModEq hq y)))
  obtain ⟨k, hk⟩ := h1
  have hx := intModNat_lt hq x
  have hy := intModNat_lt hq y
  have hlt : (Int.ofNat (intModNat q x) - Int.ofNat (intModNat q y)).natAbs < q := by
    cases Nat.le_total (intModNat q y) (intModNat q x) with
    | inl hle =>
      have hsub : Int.ofNat (intModNat q x) - Int.ofNat (intModNat q y) = Int.ofNat (intModNat q x - intModNat q y) :=
        (Int.ofNat_sub hle).symm
      rw [hsub]; exact Nat.lt_of_le_of_lt (Nat.sub_le _ _) hx
    | inr hle =>
      have hsub : Int.ofNat (intModNat q x) - Int.ofNat (intModNat q y) = -(Int.ofNat (intModNat q y - intModNat q x)) := by
        have hso : Int.ofNat (intModNat q y - intModNat q x) = Int.ofNat (intModNat q y) - Int.ofNat (intModNat q x) :=
          Int.ofNat_sub hle
        rw [← Int.neg_sub, hso]
      rw [hsub, Int.natAbs_neg]; exact Nat.lt_of_le_of_lt (Nat.sub_le _ _) hy
  have hmul : q * k.natAbs < q := by
    have hna : (Int.ofNat q * k).natAbs = q * k.natAbs := by rw [Int.natAbs_mul]; rfl
    rw [← hna, ← hk]; exact hlt
  have hk0 : k.natAbs = 0 := by
    cases hkn : k.natAbs with
    | zero => rfl
    | succ m =>
      rw [hkn] at hmul
      exact False.elim (Nat.not_lt_of_ge (Nat.le_mul_of_pos_right q (Nat.succ_pos m)) hmul)
  rw [Int.natAbs_eq_zero.mp hk0, Int.mul_zero] at hk
  exact Int.ofNat.inj (Int.eq_of_sub_eq_zero hk)

private theorem intModNat_add {q : Nat} (hq : 0 < q) (x y : Int) :
    intModNat q (x + y) = (intModNat q x + intModNat q y) % q := by
  have h1 : zModEq q (x + y) (Int.ofNat ((intModNat q x + intModNat q y) % q)) := by
    have ha := zModEq_symm (zModEq_add (intModNat_zModEq hq x) (intModNat_zModEq hq y))
    have hdm := Nat.div_add_mod (intModNat q x + intModNat q y) q
    have hb : zModEq q (Int.ofNat (intModNat q x) + Int.ofNat (intModNat q y))
                       (Int.ofNat ((intModNat q x + intModNat q y) % q)) := by
      refine ⟨Int.ofNat ((intModNat q x + intModNat q y) / q), ?_⟩
      exact Eq.trans (congrArg (fun t => Int.ofNat t - Int.ofNat ((intModNat q x + intModNat q y) % q)) hdm.symm)
        (Int.add_sub_cancel (Int.ofNat q * Int.ofNat ((intModNat q x + intModNat q y) / q))
                            (Int.ofNat ((intModNat q x + intModNat q y) % q)))
    exact zModEq_trans ha hb
  rw [intModNat_eq_of_zModEq hq h1, intModNat_ofNat, Nat.mod_mod]

private theorem intModNat_mul {q : Nat} (hq : 0 < q) (x y : Int) :
    intModNat q (x * y) = (intModNat q x * intModNat q y) % q := by
  have h1 : zModEq q (x * y) (Int.ofNat ((intModNat q x * intModNat q y) % q)) := by
    have ha := zModEq_symm (zModEq_mul (intModNat_zModEq hq x) (intModNat_zModEq hq y))
    have hdm := Nat.div_add_mod (intModNat q x * intModNat q y) q
    have hb : zModEq q (Int.ofNat (intModNat q x) * Int.ofNat (intModNat q y))
                       (Int.ofNat ((intModNat q x * intModNat q y) % q)) := by
      refine ⟨Int.ofNat ((intModNat q x * intModNat q y) / q), ?_⟩
      exact Eq.trans (congrArg (fun t => Int.ofNat t - Int.ofNat ((intModNat q x * intModNat q y) % q)) hdm.symm)
        (Int.add_sub_cancel (Int.ofNat q * Int.ofNat ((intModNat q x * intModNat q y) / q))
                            (Int.ofNat ((intModNat q x * intModNat q y) % q)))
    exact zModEq_trans ha hb
  rw [intModNat_eq_of_zModEq hq h1, intModNat_ofNat, Nat.mod_mod]

/-- Raw list conversion of a degree `< p` element of `R` into `PolyMod` over `𝔽_q`. -/
def ringToPMRaw (q : Nat) (u : Nat → Int) : Nat → Nat → PolyMod
  | 0, _ => []
  | n + 1, off => intModNat q (u off) :: ringToPMRaw q u n (off + 1)

/-- Canonical trimmed `PolyMod` image of `u ∈ R` in `𝔽_q[t]` (degree `< p`). -/
def ringToPM (p q : Nat) (u : Nat → Int) : PolyMod :=
  pmTrim q (ringToPMRaw q u p 0)

private theorem pmTrim_ringToPM (p q : Nat) (u : Nat → Int) :
    pmTrim q (ringToPM p q u) = ringToPM p q u := pmTrim_idem q _

/-- Fold ANY `PolyMod` of arbitrary degree directly into `R = ℤ[t]/(t^p - t - 1)` via `tShift`. -/
def pmFoldTrinom (p : Nat) : PolyMod → Nat → Int
  | [] => fun _ => 0
  | c :: cs => ringAdd (ringScale (Int.ofNat c) ringOne) (tShift p (pmFoldTrinom p cs))

private theorem pmCoeff_ringToPMRaw {q : Nat} (u : Nat → Int) :
    ∀ (n off j : Nat), pmCoeff (ringToPMRaw q u n off) j = if j < n then intModNat q (u (off + j)) else 0
  | 0, _, j => by rw [ite_neg_local (Nat.not_lt_zero j)]; rfl
  | n + 1, off, 0 => by rw [ite_pos_local (Nat.succ_pos n), Nat.add_zero]; rfl
  | n + 1, off, j + 1 => by
    change pmCoeff (ringToPMRaw q u n (off + 1)) j = _
    rw [pmCoeff_ringToPMRaw u n (off + 1) j]
    have hadd : off + 1 + j = off + (j + 1) := by rw [Nat.add_assoc, Nat.add_comm 1 j]
    rw [hadd]
    by_cases h : j < n
    · rw [ite_pos_local h, ite_pos_local (Nat.succ_lt_succ h)]
    · rw [ite_neg_local h, ite_neg_local (fun hs => h (Nat.lt_of_succ_lt_succ hs))]

private theorem pmCoeff_pmTrim_local (q : Nat) : ∀ (P : PolyMod) (j : Nat),
    pmCoeff (pmTrim q P) j = pmCoeff P j % q
  | [], j => by change 0 = 0 % q; exact (Nat.zero_mod q).symm
  | c :: cs, j => by
    have hcons : pmTrim q (c :: cs) =
        match pmTrim q cs with
        | [] => match c % q with | 0 => [] | r + 1 => [r + 1]
        | t  => (c % q) :: t := rfl
    rw [hcons]
    cases htl : pmTrim q cs with
    | nil =>
      cases j with
      | zero =>
        cases hcm : c % q with
        | zero => change 0 = c % q; exact hcm.symm
        | succ r => change r + 1 = c % q; exact hcm.symm
      | succ j' =>
        have hih := pmCoeff_pmTrim_local q cs j'
        rw [htl] at hih
        change pmCoeff (match c % q with | 0 => [] | r + 1 => [r + 1]) (j' + 1) = pmCoeff cs j' % q
        rw [← hih]; cases c % q with | zero => rfl | succ _ => rfl
    | cons d ds =>
      cases j with
      | zero => rfl
      | succ j' => have hih := pmCoeff_pmTrim_local q cs j'; rw [htl] at hih; exact hih

private theorem pmCoeff_pmNeg_local (q : Nat) : ∀ (P : PolyMod) (j : Nat),
    pmCoeff (pmNeg q P) j = (q - pmCoeff P j % q) % q
  | [], j => by change 0 = (q - 0 % q) % q; rw [Nat.zero_mod, Nat.sub_zero, Nat.mod_self]
  | a :: as, j => by
    change pmCoeff (pmTrim q ((q - a % q) % q :: pmNeg q as)) j = _
    rw [pmCoeff_pmTrim_local]
    cases j with
    | zero => change ((q - a % q) % q) % q = (q - a % q) % q; exact Nat.mod_mod _ _
    | succ j' =>
      change pmCoeff (pmNeg q as) j' % q = (q - pmCoeff as j' % q) % q
      rw [pmCoeff_pmNeg_local q as j', Nat.mod_mod]

private theorem pmCoeff_ringToPM {p q : Nat} (hq : 0 < q) (u : Nat → Int) (j : Nat) :
    pmCoeff (ringToPM p q u) j = if j < p then intModNat q (u j) else 0 := by
  unfold ringToPM
  rw [pmCoeff_pmTrim_local, pmCoeff_ringToPMRaw, Nat.zero_add]
  by_cases hj : j < p
  · rw [ite_pos_local hj, Nat.mod_eq_of_lt (intModNat_lt hq (u j))]
  · rw [ite_neg_local hj, Nat.zero_mod]

private theorem pmCoeff_trinomPM {p q : Nat} (hp : 3 ≤ p) (hq : 2 ≤ q) (j : Nat) :
    pmCoeff (trinomPM p q) j = if j = p then 1 else if j = 0 ∨ j = 1 then q - 1 else 0 := by
  have hq0 : 0 < q := Nat.lt_of_lt_of_le (by decide : 0 < 2) hq
  have hcoeff_t : ∀ P k, pmCoeff (pmMul q pmT P) k = if k = 0 then 0 else pmCoeff P (k - 1) % q := fun P k => by
    rw [pmCoeff_pmMul]
    cases k with
    | zero => change (0 + 0 * pmCoeff P 0) % q = 0; rw [Nat.zero_mul, Nat.add_zero, Nat.zero_mod]
    | succ k' =>
      have haux : ∀ m : Nat, nSum (m + 2) (fun i => pmCoeff pmT i * pmCoeff P (k' + 1 - i)) = pmCoeff P k' := fun m => by
        induction m with
        | zero =>
          change (0 + 0 * pmCoeff P (k' + 1 - 0)) + 1 * pmCoeff P (k' + 1 - 1) = pmCoeff P k'
          rw [Nat.zero_mul, Nat.add_zero, Nat.zero_add, Nat.one_mul, Nat.succ_sub_one]
        | succ r ihr => change nSum (r + 2) _ + 0 * _ = _; rw [ihr, Nat.zero_mul, Nat.add_zero]
      rw [haux k', ite_neg_local (Nat.succ_ne_zero k'), Nat.succ_sub_one]
  have hpow_c : ∀ m k, pmCoeff (pmPow q pmT m) k = if k = m then 1 else 0 := fun m => by
    induction m with
    | zero =>
      intro k; cases k with
      | zero => rfl
      | succ k' => change 0 = if k' + 1 = 0 then 1 else 0; rw [ite_neg_local (Nat.succ_ne_zero k')]
    | succ m' ihm =>
      intro k; change pmCoeff (pmMul q (pmPow q pmT m') pmT) k = _
      rw [pmMul_comm, hcoeff_t, ihm]
      cases k with
      | zero => rw [ite_pos_local rfl, ite_neg_local (Nat.succ_ne_zero m').symm]
      | succ k' =>
        rw [ite_neg_local (Nat.succ_ne_zero k'), Nat.succ_sub_one]
        by_cases hkm : k' = m'
        · rw [ite_pos_local hkm, ite_pos_local (congrArg Nat.succ hkm), Nat.mod_eq_of_lt hq]
        · rw [ite_neg_local hkm, ite_neg_local (fun h => hkm (Nat.succ.inj h)), Nat.zero_mod]
  unfold trinomPM pmSub
  rw [pmCoeff_pmAdd, pmCoeff_pmNeg_local, hpow_c p j, pmCoeff_pmAdd]
  by_cases hjp : j = p
  · have hjne0 : j ≠ 0 := by rw [hjp]; exact Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide : 0 < 3) hp)
    have hjne1 : j ≠ 1 := by rw [hjp]; exact Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide : 1 < 3) hp)
    have ht0 : pmCoeff pmT j = 0 := by
      cases j with | zero => exact False.elim (hjne0 rfl) | succ j' =>
        cases j' with | zero => exact False.elim (hjne1 rfl) | succ _ => rfl
    have h10 : pmCoeff [1] j = 0 := by
      cases j with | zero => exact False.elim (hjne0 rfl) | succ _ => rfl
    rw [ite_pos_local hjp, ite_pos_local hjp, ht0, h10, Nat.add_zero, Nat.zero_mod, Nat.zero_mod, Nat.sub_zero,
        Nat.mod_self, Nat.add_zero, Nat.mod_eq_of_lt hq]
  · rw [ite_neg_local hjp, ite_neg_local hjp, Nat.zero_add]
    cases j with
    | zero =>
      rw [ite_pos_local (Or.inl rfl)]
      change ((q - (0 + 1) % q % q) % q) % q = q - 1
      rw [Nat.zero_add, Nat.mod_eq_of_lt hq, Nat.mod_eq_of_lt hq, Nat.mod_mod,
          Nat.mod_eq_of_lt (Nat.sub_lt hq0 (by decide : 0 < 1))]
    | succ j' =>
      cases j' with
      | zero =>
        rw [ite_pos_local (Or.inr rfl)]
        change ((q - (1 + 0) % q % q) % q) % q = q - 1
        rw [Nat.add_zero, Nat.mod_eq_of_lt hq, Nat.mod_eq_of_lt hq, Nat.mod_mod,
            Nat.mod_eq_of_lt (Nat.sub_lt hq0 (by decide : 0 < 1))]
      | succ j'' =>
        have hnot : ¬ (j'' + 2 = 0 ∨ j'' + 2 = 1) := by
          intro h; cases h with
          | inl h0 => exact Nat.succ_ne_zero _ h0
          | inr h1 => exact Nat.succ_ne_zero _ (Nat.succ.inj h1)
        rw [ite_neg_local hnot]
        change ((q - (0 + 0) % q % q) % q) % q = 0
        rw [Nat.add_zero, Nat.zero_mod, Nat.zero_mod, Nat.sub_zero, Nat.mod_self, Nat.zero_mod]

/-- Direct coefficient-based degree bound: if `pmMul q Q (trinomPM p q)` vanishes for all `j ≥ p`,
    then `pmTrim q Q = []`! (Avoids needing private `pmMul_monic_right_len`.) -/
private theorem pmTrim_eq_nil_of_mul_trinom_deg_lt {p q : Nat} (hp : 3 ≤ p) (hq : 2 ≤ q) {Q : PolyMod}
    (hvan : ∀ j, p ≤ j → pmCoeff (pmMul q Q (trinomPM p q)) j = 0) :
    pmTrim q Q = [] := by
  have hq0 : 0 < q := Nat.lt_of_lt_of_le (by decide : 0 < 2) hq
  cases hqt : pmTrim q Q with
  | nil => rfl
  | cons a as =>
    have htr : pmTrim q (a :: as) = a :: as := by rw [← hqt, pmTrim_idem]
    -- Leading coefficient `c := pmCoeff (a :: as) dQ` is nonzero and `< q`, and all higher coeffs are 0!
    have hlead : ∀ L : PolyMod, pmTrim q L = L → L ≠ [] →
        pmCoeff L (L.length - 1) ≠ 0 ∧ pmCoeff L (L.length - 1) < q := fun L => by
      induction L with
      | nil => intro _ hne; exact False.elim (hne rfl)
      | cons x xs ihx =>
        intro ht _
        cases xs with
        | nil =>
          have h1 : pmTrim q [x] = match x % q with | 0 => [] | r + 1 => [r + 1] := rfl
          rw [h1] at ht
          cases hxm : x % q with
          | zero => rw [hxm] at ht; cases ht
          | succ r =>
            rw [hxm] at ht; injection ht with hxr
            have hlt : x % q < q := Nat.mod_lt x hq0
            rw [hxm] at hlt
            exact ⟨by change x ≠ 0; rw [← hxr]; exact Nat.succ_ne_zero r, by change x < q; rw [← hxr]; exact hlt⟩
        | cons y ys =>
          have hcons : pmTrim q (x :: y :: ys) =
              match pmTrim q (y :: ys) with
              | [] => match x % q with | 0 => [] | r + 1 => [r + 1]
              | t  => (x % q) :: t := rfl
          rw [hcons] at ht
          cases htb : pmTrim q (y :: ys) with
          | nil =>
            rw [htb] at ht
            cases hxm : x % q with
            | zero => rw [hxm] at ht; cases ht
            | succ _ => rw [hxm] at ht; cases ht
          | cons d ds =>
            rw [htb] at ht; injection ht with _ htail
            exact ihx (htb.trans htail) (fun h => by cases h)
    have ⟨hl_ne, hl_lt⟩ := hlead (a :: as) htr (fun h => by cases h)
    let dQ := (a :: as).length - 1
    have hzero_hi : ∀ L : PolyMod, ∀ i, L.length ≤ i → pmCoeff L i = 0 := fun L => by
      induction L with
      | nil => intro _ _; rfl
      | cons _ xs ihx => intro i hi; cases i with | zero => cases hi | succ i' => exact ihx i' (Nat.le_of_succ_le_succ hi)
    -- Evaluate `pmCoeff (pmMul q (pmTrim q Q) (trinomPM p q)) (dQ + p)`: only `i = dQ` survives!
    have hmul_eq : pmMul q (a :: as) (trinomPM p q) = pmMul q Q (trinomPM p q) := by
      rw [← hqt, pmMul_trim_left]
    have hcj := hvan (dQ + p) (Nat.le_add_left p dQ)
    rw [← hmul_eq, pmCoeff_pmMul] at hcj
    have hsingle : nSum (dQ + p + 1) (fun i => pmCoeff (a :: as) i * pmCoeff (trinomPM p q) (dQ + p - i)) =
        pmCoeff (a :: as) dQ := by
      have hsum_single : ∀ (n idx : Nat), idx < n → ∀ (f : Nat → Nat),
          (∀ i, i < n → i ≠ idx → f i = 0) → nSum n f = f idx := fun n => by
        induction n with
        | zero => intro _ h; cases h
        | succ m ihm =>
          intro idx hlt f hz
          dsimp only [nSum]
          cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hlt) with
          | inl hlt' =>
            rw [hz m (Nat.lt_succ_self m) (Nat.ne_of_gt hlt'), Nat.add_zero]
            exact ihm idx hlt' f (fun i hi hne => hz i (Nat.lt_succ_of_lt hi) hne)
          | inr heq =>
            have hzm : ∀ k, (∀ i, i < k → f i = 0) → nSum k f = 0 := fun k => by
              induction k with
              | zero => intro _; rfl
              | succ r ihr => intro h; dsimp only [nSum]; rw [ihr (fun i hi => h i (Nat.lt_succ_of_lt hi)), h r (Nat.lt_succ_self r)]
            rw [hzm m (fun i hi => hz i (Nat.lt_succ_of_lt hi) (by rw [heq]; exact Nat.ne_of_lt hi)),
                Nat.zero_add, heq]
      rw [hsum_single (dQ + p + 1) dQ (Nat.lt_succ_of_le (Nat.le_add_right dQ p)) _ (fun i _ hne => by
        cases Nat.lt_or_ge i dQ with
        | inl hlt =>
          -- `dQ + p - i > p` => `pmCoeff (trinomPM p q) (dQ + p - i) = 0`!
          have hgt : p < dQ + p - i := by
            have h1 : i + p < dQ + p := Nat.add_lt_add_right hlt p
            have h2 := Nat.sub_lt_sub_right (Nat.le_add_right i p) h1
            rw [Nat.add_sub_cancel_left] at h2; exact h2
          rw [pmCoeff_trinomPM hp hq, ite_neg_local (Nat.ne_of_gt hgt)]
          have hne01 : ¬ (dQ + p - i = 0 ∨ dQ + p - i = 1) := by
            intro h; cases h with
            | inl h0 => rw [h0] at hgt; cases hgt
            | inr h1 => rw [h1] at hgt; exact Nat.not_lt_of_ge (Nat.le_trans (by decide : 1 ≤ 3) hp) hgt
          rw [ite_neg_local hne01, Nat.mul_zero]
        | inr hge =>
          have hgt : dQ < i := Nat.lt_of_le_of_ne hge (Ne.symm hne)
          have hlen_le : (a :: as).length ≤ i := by
            have h1 : dQ + 1 = (a :: as).length := Nat.sub_add_cancel (Nat.succ_pos _)
            rw [← h1]; exact hgt
          rw [hzero_hi (a :: as) i hlen_le, Nat.zero_mul])]
      rw [Nat.add_sub_cancel_left, pmCoeff_trinomPM hp hq, ite_pos_local rfl, Nat.mul_one]
    rw [hsingle, Nat.mod_eq_of_lt hl_lt] at hcj
    exact False.elim (hl_ne hcj)

private theorem ringToPM_ringAdd {p q : Nat} (hq : 0 < q) (u v : Nat → Int) :
    ringToPM p q (ringAdd u v) = pmAdd q (ringToPM p q u) (ringToPM p q v) := by
  refine pmEq_of_trim_coeff (pmTrim_idem q _) (pmTrim_pmAdd q _ _) (fun j => ?_)
  rw [pmCoeff_ringToPM hq, pmCoeff_pmAdd, pmCoeff_ringToPM hq, pmCoeff_ringToPM hq]
  by_cases hj : j < p
  · dsimp only [ringAdd]
    rw [ite_pos_local hj, ite_pos_local hj, ite_pos_local hj, intModNat_add hq, Nat.mod_mod]
  · rw [ite_neg_local hj, ite_neg_local hj, ite_neg_local hj, Nat.add_zero, Nat.zero_mod, Nat.zero_mod]

private theorem ringToPM_ringScale {p q : Nat} (hq : 0 < q) (c : Int) (u : Nat → Int) :
    ringToPM p q (ringScale c u) = pmMul q [intModNat q c] (ringToPM p q u) := by
  refine pmEq_of_trim_coeff (pmTrim_idem q _) (pmTrim_pmMul q _ _) (fun j => ?_)
  rw [pmCoeff_ringToPM hq, pmCoeff_pmMul]
  have hsum0 : nSum (j + 1) (fun i => pmCoeff [intModNat q c] i * pmCoeff (ringToPM p q u) (j - i)) =
               intModNat q c * pmCoeff (ringToPM p q u) j := by
    have haux : ∀ m : Nat, nSum (m + 1) (fun i => pmCoeff [intModNat q c] i * pmCoeff (ringToPM p q u) (j - i)) =
        intModNat q c * pmCoeff (ringToPM p q u) j := fun m => by
      induction m with
      | zero => change 0 + intModNat q c * pmCoeff (ringToPM p q u) (j - 0) = _; rw [Nat.zero_add, Nat.sub_zero]
      | succ r ihr => change nSum (r + 1) _ + 0 * _ = _; rw [ihr, Nat.zero_mul, Nat.add_zero]
    exact haux j
  rw [hsum0, pmCoeff_ringToPM hq]
  by_cases hj : j < p
  · dsimp only [ringScale]
    rw [ite_pos_local hj, ite_pos_local hj, intModNat_mul hq, Nat.mod_mod]
  · rw [ite_neg_local hj, ite_neg_local hj, Nat.mul_zero, Nat.zero_mod, Nat.zero_mod]

private theorem ringToPM_ringOne {p q : Nat} (hp : 1 ≤ p) (hq : 2 ≤ q) :
    ringToPM p q ringOne = [1] := by
  have hq0 : 0 < q := Nat.lt_of_lt_of_le (by decide : 0 < 2) hq
  have h1_tr : pmTrim q [1] = [1] := by
    change (match 1 % q with | 0 => [] | r + 1 => [r + 1]) = [1]
    rw [Nat.mod_eq_of_lt hq]
  refine pmEq_of_trim_coeff (pmTrim_idem q _) h1_tr (fun j => ?_)
  rw [pmCoeff_ringToPM hq0]
  cases j with
  | zero =>
    rw [ite_pos_local (Nat.lt_of_lt_of_le (by decide : 0 < 1) hp)]
    dsimp only [ringOne]; rw [ite_pos_local rfl]
    change intModNat q (Int.ofNat 1) % q = 1 % q
    rw [intModNat_ofNat, Nat.mod_mod]
  | succ j' =>
    by_cases hlt : j' + 1 < p
    · rw [ite_pos_local hlt]; dsimp only [ringOne]; rw [ite_neg_local (Nat.succ_ne_zero j')]
      change intModNat q (Int.ofNat 0) % q = 0 % q; rw [intModNat_ofNat, Nat.zero_mod, Nat.zero_mod]
    · rw [ite_neg_local hlt]; rfl

private theorem ringToPM_tShift_cong {p q : Nat} (hp : 3 ≤ p) (hq : 2 ≤ q) (u : Nat → Int) :
    pmCong q (trinomPM p q) (ringToPM p q (tShift p u)) (pmMul q pmT (ringToPM p q u)) := by
  have hq0 : 0 < q := Nat.lt_of_lt_of_le (by decide : 0 < 2) hq
  have hpm1_lt : p - 1 < p := Nat.sub_lt (Nat.lt_of_lt_of_le (by decide : 0 < 3) hp) (by decide : 0 < 1)
  have htop_eq : pmMul q pmT (ringToPM p q u) =
      pmAdd q (ringToPM p q (tShift p u)) (pmMul q [intModNat q (u (p - 1))] (trinomPM p q)) := by
    have hcoeff_t : ∀ P j, pmCoeff (pmMul q pmT P) j = if j = 0 then 0 else pmCoeff P (j - 1) % q := fun P j => by
      rw [pmCoeff_pmMul]
      cases j with
      | zero => change (0 + 0 * pmCoeff P 0) % q = 0; rw [Nat.zero_mul, Nat.add_zero, Nat.zero_mod]
      | succ j' =>
        have haux : ∀ m : Nat, nSum (m + 2) (fun i => pmCoeff pmT i * pmCoeff P (j' + 1 - i)) = pmCoeff P j' := fun m => by
          induction m with
          | zero =>
            change (0 + 0 * pmCoeff P (j' + 1 - 0)) + 1 * pmCoeff P (j' + 1 - 1) = pmCoeff P j'
            rw [Nat.zero_mul, Nat.add_zero, Nat.zero_add, Nat.one_mul, Nat.succ_sub_one]
          | succ r ihr => change nSum (r + 2) _ + 0 * _ = _; rw [ihr, Nat.zero_mul, Nat.add_zero]
        rw [haux j', ite_neg_local (Nat.succ_ne_zero j'), Nat.succ_sub_one]
    have hcoeff_sc : ∀ (c : Nat) (P : PolyMod) (j : Nat), pmCoeff (pmMul q [c] P) j = (c * pmCoeff P j) % q := fun c P j => by
      rw [pmCoeff_pmMul]
      have haux : ∀ m : Nat, nSum (m + 1) (fun i => pmCoeff [c] i * pmCoeff P (j - i)) = c * pmCoeff P j := fun m => by
        induction m with
        | zero => change 0 + c * pmCoeff P (j - 0) = _; rw [Nat.zero_add, Nat.sub_zero]
        | succ r ihr => change nSum (r + 1) _ + 0 * _ = _; rw [ihr, Nat.zero_mul, Nat.add_zero]
      rw [haux j]
    refine pmEq_of_trim_coeff (pmTrim_pmMul q _ _) (pmTrim_pmAdd q _ _) (fun j => ?_)
    rw [hcoeff_t, pmCoeff_pmAdd, pmCoeff_ringToPM hq0, pmCoeff_ringToPM hq0, hcoeff_sc, pmCoeff_trinomPM hp hq]
    have hq_sub1_add : ∀ c : Nat, (c + (c * (q - 1)) % q) % q = 0 := fun c => by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have h1 : c + c * (q - 1) = c * q := by
        have := Nat.sub_add_cancel (Nat.le_trans (by decide : 1 ≤ 2) hq)
        have h2 : c * 1 + c * (q - 1) = c * q := by rw [← Nat.mul_add, Nat.add_comm 1, this]
        rw [Nat.mul_one] at h2; exact h2
      rw [h1, Nat.mul_mod_left]
    cases j with
    | zero =>
      rw [ite_pos_local rfl, ite_pos_local (Nat.lt_of_lt_of_le (by decide : 0 < 3) hp),
          ite_neg_local (Nat.ne_of_lt (Nat.lt_of_lt_of_le (by decide : 0 < 3) hp)),
          ite_pos_local (Or.inl rfl)]
      dsimp only [tShift]; rw [ite_pos_local rfl, Nat.zero_mod, Nat.mod_mod]; exact (hq_sub1_add _).symm
    | succ j' =>
      cases j' with
      | zero =>
        have h1_lt : 1 < p := Nat.lt_of_lt_of_le (by decide : 1 < 3) hp
        have h0_lt : 0 < p := Nat.lt_of_lt_of_le (by decide : 0 < 3) hp
        rw [ite_neg_local (by decide : 1 ≠ 0), Nat.succ_sub_one, ite_pos_local h0_lt,
            ite_pos_local h1_lt, ite_neg_local (Nat.ne_of_lt h1_lt), ite_pos_local (Or.inr rfl)]
        dsimp only [tShift]; rw [ite_neg_local (by decide : 1 ≠ 0), ite_pos_local rfl, intModNat_add hq0]
        have hmod_r : (intModNat q (u (p - 1)) + intModNat q (u (p - 1)) * (q - 1)) % q = 0 := by
          rw [Nat.add_mod, ← Nat.mod_mod (intModNat q (u (p - 1)) * (q - 1)) q, ← Nat.add_mod]
          exact hq_sub1_add _
        rw [Nat.mod_mod, Nat.mod_mod, Nat.mod_eq_of_lt (intModNat_lt hq0 _), Nat.add_mod, Nat.mod_mod, Nat.mod_mod, ← Nat.add_mod,
            Nat.add_assoc, Nat.add_mod (intModNat q (u 0)),
            hmod_r, Nat.add_zero, Nat.mod_mod, Nat.mod_eq_of_lt (intModNat_lt hq0 _)]
      | succ j'' =>
        have hne01 : ¬ (j'' + 2 = 0 ∨ j'' + 2 = 1) := by
          intro h; cases h with | inl h0 => exact Nat.succ_ne_zero _ h0 | inr h1 => exact Nat.succ_ne_zero _ (Nat.succ.inj h1)
        rw [ite_neg_local (Nat.succ_ne_zero _), Nat.succ_sub_one, ite_neg_local hne01]
        cases Nat.lt_or_ge (j'' + 2) p with
        | inl hlt =>
          have hlt' : j'' + 1 < p := Nat.lt_trans (Nat.lt_succ_self _) hlt
          rw [ite_pos_local hlt', ite_pos_local hlt, ite_neg_local (Nat.ne_of_lt hlt),
              Nat.mul_zero, Nat.zero_mod, Nat.add_zero]
          dsimp only [tShift]
          rw [ite_neg_local (Nat.succ_ne_zero _), ite_neg_local (fun h => Nat.succ_ne_zero j'' (Nat.succ.inj h)),
              Nat.succ_sub_one, Nat.mod_mod, Nat.mod_mod, Nat.mod_eq_of_lt (intModNat_lt hq0 _)]
          exact (by rw [Nat.add_zero]; exact Nat.mod_eq_of_lt (intModNat_lt hq0 _) :
            (intModNat q (u (j'' + 1)) + 0) % q = intModNat q (u (j'' + 1))).symm
        | inr hge =>
          rw [ite_neg_local (Nat.not_lt_of_ge hge), Nat.zero_add]
          cases Nat.eq_or_lt_of_le hge with
          | inl heq =>
            have heq' : j'' + 1 = p - 1 := by rw [heq]; rfl
            rw [ite_pos_local heq.symm, heq', ite_pos_local hpm1_lt, Nat.mul_one,
                Nat.mod_mod, Nat.mod_mod]
          | inr hgt =>
            have hge' : p ≤ j'' + 1 := Nat.le_of_lt_succ hgt
            rw [ite_neg_local (Nat.not_lt_of_ge hge'), ite_neg_local (Nat.ne_of_gt hgt),
                Nat.mul_zero, Nat.zero_mod, Nat.zero_mod, Nat.zero_mod]
  have ⟨hmon, hdeg⟩ := trinomPM_monic_deg hp hq
  have hd1 : 1 ≤ pmDeg (trinomPM p q) := by rw [hdeg]; exact Nat.le_trans (by decide : 1 ≤ 3) hp
  have hmul0 : pmCong q (trinomPM p q) (pmMul q [intModNat q (u (p - 1))] (trinomPM p q)) [] := by
    rw [pmCong_iff_dvd_sub hq hmon hd1]
    have hsub0 : pmSub q (pmMul q [intModNat q (u (p - 1))] (trinomPM p q)) [] =
                 pmMul q [intModNat q (u (p - 1))] (trinomPM p q) := by
      unfold pmSub; change pmAdd q _ [] = _; rw [pmAdd_zero_right, pmTrim_pmMul]
    rw [hsub0, pmDvd_iff_exists_mul hq hmon hd1]
    exact ⟨[intModNat q (u (p - 1))], by rw [pmTrim_pmMul]⟩
  have ha := pmCong_add hq0 (pmCong_refl hq0 (trinomPM p q) (ringToPM p q (tShift p u))) hmul0
  rw [pmAdd_zero_right, pmTrim_ringToPM, ← htop_eq] at ha
  exact pmCong_symm hq0 ha

private theorem ringToPM_pmFoldTrinom_cong {p q : Nat} (hp : 3 ≤ p) (hq : 2 ≤ q) :
    ∀ P : PolyMod, pmCong q (trinomPM p q) (ringToPM p q (pmFoldTrinom p P)) P
  | [] => by
    have hq0 : 0 < q := Nat.lt_of_lt_of_le (by decide : 0 < 2) hq
    have hz : ringToPM p q (fun _ => 0) = [] := by
      refine pmEq_of_trim_coeff (pmTrim_idem q _) rfl (fun j => ?_)
      rw [pmCoeff_ringToPM hq0]
      by_cases hj : j < p
      · rw [ite_pos_local hj]; change intModNat q (Int.ofNat 0) % q = 0 % q; rw [intModNat_ofNat, Nat.zero_mod, Nat.zero_mod]
      · rw [ite_neg_local hj]; rfl
    exact by change pmCong q (trinomPM p q) (ringToPM p q (fun _ => 0)) []; rw [hz]; exact pmCong_refl hq0 _ _
  | c :: cs => by
    have hq0 : 0 < q := Nat.lt_of_lt_of_le (by decide : 0 < 2) hq
    have hp1 : 1 ≤ p := Nat.le_trans (by decide : 1 ≤ 3) hp
    change pmCong q (trinomPM p q) (ringToPM p q (ringAdd (ringScale (Int.ofNat c) ringOne) (tShift p (pmFoldTrinom p cs)))) (c :: cs)
    rw [ringToPM_ringAdd hq0, ringToPM_ringScale hq0, ringToPM_ringOne hp1 hq, intModNat_ofNat]
    have h1 := ringToPM_tShift_cong hp hq (pmFoldTrinom p cs)
    have h2 := pmCong_mul hq0 (pmCong_refl hq0 (trinomPM p q) pmT) (ringToPM_pmFoldTrinom_cong hp hq cs)
    have h3 := pmCong_add hq0 (pmCong_refl hq0 (trinomPM p q) (pmMul q [c % q] [1])) (pmCong_trans hq0 h1 h2)
    -- Show `pmAdd q (pmMul q [c % q] [1]) (pmMul q pmT cs) = pmTrim q (c :: cs)`!
    have hcons_eq : pmAdd q (pmMul q [c % q] [1]) (pmMul q pmT cs) = pmTrim q (c :: cs) := by
      refine pmEq_of_trim_coeff (pmTrim_pmAdd q _ _) (pmTrim_idem q _) (fun j => ?_)
      rw [pmCoeff_pmAdd, pmCoeff_pmTrim_local]
      have hsc1 : pmCoeff (pmMul q [c % q] [1]) j = if j = 0 then c % q else 0 := by
        rw [pmMul_one_right, pmCoeff_pmTrim_local]
        cases j with
        | zero => change c % q % q = c % q; rw [Nat.mod_mod]
        | succ j' => rw [ite_neg_local (Nat.succ_ne_zero j')]; change 0 % q = 0; exact Nat.zero_mod q
      have htmul : pmCoeff (pmMul q pmT cs) j = if j = 0 then 0 else pmCoeff cs (j - 1) % q := by
        rw [pmCoeff_pmMul]
        cases j with
        | zero => change (0 + 0 * pmCoeff cs 0) % q = 0; rw [Nat.zero_mul, Nat.add_zero, Nat.zero_mod]
        | succ j' =>
          have haux : ∀ m : Nat, nSum (m + 2) (fun i => pmCoeff pmT i * pmCoeff cs (j' + 1 - i)) = pmCoeff cs j' := fun m => by
            induction m with
            | zero =>
              change (0 + 0 * pmCoeff cs (j' + 1 - 0)) + 1 * pmCoeff cs (j' + 1 - 1) = pmCoeff cs j'
              rw [Nat.zero_mul, Nat.add_zero, Nat.zero_add, Nat.one_mul, Nat.succ_sub_one]
            | succ r ihr => change nSum (r + 2) _ + 0 * _ = _; rw [ihr, Nat.zero_mul, Nat.add_zero]
          rw [haux j', ite_neg_local (Nat.succ_ne_zero j'), Nat.succ_sub_one]
      rw [hsc1, htmul]
      cases j with
      | zero => rw [ite_pos_local rfl, ite_pos_local rfl, Nat.add_zero, Nat.mod_mod]; rfl
      | succ j' => rw [ite_neg_local (Nat.succ_ne_zero j'), ite_neg_local (Nat.succ_ne_zero j'), Nat.zero_add, Nat.succ_sub_one, Nat.mod_mod]; rfl
    have h4' : pmCong q (trinomPM p q) (pmAdd q (pmMul q [c % q] [1]) (pmMul q pmT cs)) (c :: cs) :=
      pmCong_of_trim_eq hq0 (trinomPM p q) (by rw [pmTrim_pmAdd, hcons_eq])
    exact pmCong_trans hq0 h3 h4'

private theorem ringToPM_tShiftIter_cong {p q : Nat} (hp : 3 ≤ p) (hq : 2 ≤ q) (u : Nat → Int) :
    ∀ n : Nat, pmCong q (trinomPM p q) (ringToPM p q (tShiftIter p n u)) (pmMul q (pmPow q pmT n) (ringToPM p q u))
  | 0 => by
    have hq0 : 0 < q := Nat.lt_of_lt_of_le (by decide : 0 < 2) hq
    change pmCong q (trinomPM p q) (ringToPM p q u) (pmMul q [1] (ringToPM p q u))
    rw [pmMul_one_left, pmTrim_ringToPM]; exact pmCong_refl hq0 _ _
  | n + 1 => by
    have hq0 : 0 < q := Nat.lt_of_lt_of_le (by decide : 0 < 2) hq
    change pmCong q (trinomPM p q) (ringToPM p q (tShift p (tShiftIter p n u)))
           (pmMul q (pmMul q (pmPow q pmT n) pmT) (ringToPM p q u))
    have h1 := ringToPM_tShift_cong hp hq (tShiftIter p n u)
    have h2 := pmCong_mul hq0 (pmCong_refl hq0 (trinomPM p q) pmT) (ringToPM_tShiftIter_cong hp hq u n)
    have h3 := pmCong_trans hq0 h1 h2
    rw [← pmMul_assoc, pmMul_comm q pmT (pmPow q pmT n)] at h3; exact h3

private def pmSumFun (q : Nat) (G : Nat → PolyMod) : Nat → PolyMod
  | 0 => []
  | m + 1 => pmAdd q (pmSumFun q G m) (G m)

private theorem ringToPM_trinomialMul_cong {p q : Nat} (hp : 3 ≤ p) (hq : 2 ≤ q) (u v : Nat → Int) :
    pmCong q (trinomPM p q) (ringToPM p q (trinomialMul p u v)) (pmMul q (ringToPM p q u) (ringToPM p q v)) := by
  have hq0 : 0 < q := Nat.lt_of_lt_of_le (by decide : 0 < 2) hq
  have hsum_pm : ∀ (n : Nat) (F : Nat → Nat → Int) (G : Nat → PolyMod),
      (∀ a, a < n → pmCong q (trinomPM p q) (ringToPM p q (F a)) (G a)) →
      pmCong q (trinomPM p q) (ringToPM p q (fun k => zSum n (fun a => F a k))) (pmSumFun q G n) := by
    intro n; induction n with
    | zero =>
      intro F G _
      have hz : ringToPM p q (fun _ => 0) = [] := by
        refine pmEq_of_trim_coeff (pmTrim_idem q _) rfl (fun j => ?_)
        rw [pmCoeff_ringToPM hq0]
        by_cases hj : j < p
        · rw [ite_pos_local hj]; change intModNat q (Int.ofNat 0) = 0; rw [intModNat_ofNat, Nat.zero_mod]
        · rw [ite_neg_local hj]; rfl
      change pmCong q (trinomPM p q) (ringToPM p q (fun _ => 0)) []
      rw [hz]; exact pmCong_refl hq0 _ _
    | succ m ihm =>
      intro F G hFG
      change pmCong q (trinomPM p q) (ringToPM p q (ringAdd (fun k => zSum m (fun a => F a k)) (F m))) (pmAdd q (pmSumFun q G m) (G m))
      rw [ringToPM_ringAdd hq0]
      exact pmCong_add hq0 (ihm F G (fun a ha => hFG a (Nat.lt_succ_of_lt ha))) (hFG m (Nat.lt_succ_self m))
  have hcongr_u : ringToPM p q (trinomialMul p u v) = ringToPM p q (fun k => zSum p (fun a => u a * tShiftIter p a v k)) := by
    refine pmEq_of_trim_coeff (pmTrim_idem q _) (pmTrim_idem q _) (fun j => ?_)
    rw [pmCoeff_ringToPM hq0, pmCoeff_ringToPM hq0]
    by_cases hj : j < p
    · rw [ite_pos_local hj, ite_pos_local hj, trinomialMul_eq_tShiftIter_sum hp u v j hj]
    · rw [ite_neg_local hj, ite_neg_local hj]
  rw [hcongr_u]
  let QG : Nat → PolyMod := fun a => pmMul q [intModNat q (u a)] (pmPow q pmT a)
  let G : Nat → PolyMod := fun a => pmMul q (QG a) (ringToPM p q v)
  have hstep := hsum_pm p (fun a k => u a * tShiftIter p a v k) G (fun a _ => by
    change pmCong q (trinomPM p q) (ringToPM p q (ringScale (u a) (tShiftIter p a v))) _
    rw [ringToPM_ringScale hq0]
    have h1 := pmCong_mul hq0 (pmCong_refl hq0 (trinomPM p q) [intModNat q (u a)]) (ringToPM_tShiftIter_cong hp hq v a)
    dsimp only [G, QG]; rw [pmMul_assoc]; exact h1)
  have hfac : ∀ n : Nat, pmSumFun q G n = pmMul q (pmSumFun q QG n) (ringToPM p q v) := fun n => by
    induction n with
    | zero => rfl
    | succ m ihm => change pmAdd q (pmSumFun q G m) (G m) = pmMul q (pmAdd q (pmSumFun q QG m) (QG m)) _; rw [ihm, pmMul_add_left]
  have hqsum_trim : ∀ n : Nat, pmTrim q (pmSumFun q QG n) = pmSumFun q QG n := fun n => by
    cases n with | zero => rfl | succ m => exact pmTrim_pmAdd q _ _
  have hqsum_coeff : ∀ n j : Nat, pmCoeff (pmSumFun q QG n) j = if j < n then intModNat q (u j) else 0 := fun n => by
    induction n with
    | zero => intro j; rw [ite_neg_local (Nat.not_lt_zero j)]; rfl
    | succ m ihm =>
      intro j; change pmCoeff (pmAdd q (pmSumFun q QG m) (QG m)) j = _
      rw [pmCoeff_pmAdd, ihm j]
      have hterm : pmCoeff (QG m) j = if j = m then intModNat q (u m) else 0 := by
        have hpow_c : ∀ r k, pmCoeff (pmPow q pmT r) k = if k = r then 1 else 0 := fun r => by
          induction r with
          | zero => intro k; cases k with | zero => rfl | succ k' => rw [ite_neg_local (Nat.succ_ne_zero k')]; rfl
          | succ r' ihr =>
            intro k; change pmCoeff (pmMul q (pmPow q pmT r') pmT) k = _
            rw [pmMul_comm, pmCoeff_pmMul]
            cases k with
            | zero =>
              change (0 + 0 * pmCoeff (pmPow q pmT r') 0) % q = if 0 = r' + 1 then 1 else 0
              rw [Nat.zero_mul, Nat.add_zero, Nat.zero_mod, ite_neg_local (Nat.succ_ne_zero r').symm]
            | succ k' =>
              have haux : ∀ t : Nat, nSum (t + 2) (fun i => pmCoeff pmT i * pmCoeff (pmPow q pmT r') (k' + 1 - i)) =
                  pmCoeff (pmPow q pmT r') k' := fun t => by
                induction t with
                | zero =>
                  change (0 + 0 * _) + 1 * pmCoeff (pmPow q pmT r') (k' + 1 - 1) = _
                  rw [Nat.zero_mul, Nat.add_zero, Nat.zero_add, Nat.one_mul, Nat.succ_sub_one]
                | succ s ihs => change nSum (s + 2) _ + 0 * _ = _; rw [ihs, Nat.zero_mul, Nat.add_zero]
              rw [haux k', ihr k']
              by_cases hkr : k' = r'
              · rw [ite_pos_local hkr, ite_pos_local (congrArg Nat.succ hkr), Nat.mod_eq_of_lt hq]
              · rw [ite_neg_local hkr, ite_neg_local (fun h => hkr (Nat.succ.inj h)), Nat.zero_mod]
        dsimp only [QG]; rw [pmCoeff_pmMul]
        have haux : ∀ t : Nat, nSum (t + 1) (fun i => pmCoeff [intModNat q (u m)] i * pmCoeff (pmPow q pmT m) (j - i)) =
            intModNat q (u m) * pmCoeff (pmPow q pmT m) j := fun t => by
          induction t with
          | zero => change 0 + intModNat q (u m) * pmCoeff (pmPow q pmT m) (j - 0) = _; rw [Nat.zero_add, Nat.sub_zero]
          | succ s ihs => change nSum (s + 1) _ + 0 * _ = _; rw [ihs, Nat.zero_mul, Nat.add_zero]
        rw [haux j, hpow_c m j]
        by_cases hjm : j = m
        · rw [ite_pos_local hjm, ite_pos_local hjm, Nat.mul_one, Nat.mod_eq_of_lt (intModNat_lt hq0 _)]
        · rw [ite_neg_local hjm, ite_neg_local hjm, Nat.mul_zero, Nat.zero_mod]
      rw [hterm]
      cases Nat.lt_or_ge j m with
      | inl hlt =>
        rw [ite_pos_local hlt, ite_neg_local (Nat.ne_of_lt hlt), ite_pos_local (Nat.lt_succ_of_lt hlt),
            Nat.add_zero, Nat.mod_eq_of_lt (intModNat_lt hq0 _)]
      | inr hge =>
        rw [ite_neg_local (Nat.not_lt_of_ge hge), Nat.zero_add]
        cases Nat.eq_or_lt_of_le hge with
        | inl heq =>
          rw [ite_pos_local heq.symm, ite_pos_local (by rw [← heq]; exact Nat.lt_succ_self m),
              Nat.mod_eq_of_lt (intModNat_lt hq0 _), heq]
        | inr hgt =>
          rw [ite_neg_local (Nat.ne_of_gt hgt), ite_neg_local (Nat.not_lt_of_ge hgt), Nat.zero_mod]
  have hsum_u : pmSumFun q QG p = ringToPM p q u :=
    pmEq_of_trim_coeff (hqsum_trim p) (pmTrim_idem q _) (fun j => by rw [hqsum_coeff p j, pmCoeff_ringToPM hq0])
  rw [hfac p, hsum_u] at hstep
  exact hstep

private theorem ringModEq_of_ringToPM_cong {p q : Nat} (hp : 3 ≤ p) (hq : 2 ≤ q) {u v : Nat → Int}
    (hc : pmCong q (trinomPM p q) (ringToPM p q u) (ringToPM p q v)) :
    ringModEq p q u v := by
  have hq0 : 0 < q := Nat.lt_of_lt_of_le (by decide : 0 < 2) hq
  have ⟨hmon, hdeg⟩ := trinomPM_monic_deg hp hq
  have hd1 : 1 ≤ pmDeg (trinomPM p q) := by rw [hdeg]; exact Nat.le_trans (by decide : 1 ≤ 3) hp
  have hdvd : pmDvd q (trinomPM p q) (pmSub q (ringToPM p q u) (ringToPM p q v)) :=
    (pmCong_iff_dvd_sub hq hmon hd1).mp hc
  obtain ⟨Q, hQ⟩ := (pmDvd_iff_exists_mul hq hmon hd1).mp hdvd
  rw [pmTrim_pmSub] at hQ
  have hvan : ∀ j, p ≤ j → pmCoeff (pmMul q Q (trinomPM p q)) j = 0 := fun j hj => by
    rw [hQ]; unfold pmSub
    rw [pmCoeff_pmAdd, pmCoeff_pmNeg_local, pmCoeff_ringToPM hq0, pmCoeff_ringToPM hq0,
        ite_neg_local (Nat.not_lt_of_ge hj), ite_neg_local (Nat.not_lt_of_ge hj),
        Nat.zero_mod, Nat.sub_zero, Nat.mod_self, Nat.add_zero, Nat.zero_mod]
  have hQ0 : pmTrim q Q = [] := pmTrim_eq_nil_of_mul_trinom_deg_lt hp hq hvan
  have hsub0 : pmSub q (ringToPM p q u) (ringToPM p q v) = [] := by
    rw [← hQ, ← pmMul_trim_left, hQ0]; rfl
  intro k hk
  have hcoeff_eq : intModNat q (u k) = intModNat q (v k) := by
    have hck := congrArg (fun P => pmCoeff P k) hsub0
    unfold pmSub at hck
    rw [pmCoeff_pmAdd, pmCoeff_pmNeg_local, pmCoeff_ringToPM hq0, pmCoeff_ringToPM hq0,
        ite_pos_local hk, ite_pos_local hk] at hck
    change (intModNat q (u k) + (q - intModNat q (v k) % q) % q) % q = 0 at hck
    have hu_lt := intModNat_lt hq0 (u k)
    have hv_lt := intModNat_lt hq0 (v k)
    rw [Nat.mod_eq_of_lt hv_lt] at hck
    have hadd_v : ((intModNat q (u k) + (q - intModNat q (v k)) % q) + intModNat q (v k)) % q = intModNat q (v k) := by
      rw [Nat.add_mod, hck, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hv_lt]
    have hadd_u : ((intModNat q (u k) + (q - intModNat q (v k)) % q) + intModNat q (v k)) % q = intModNat q (u k) := by
      have hsub_add : ((q - intModNat q (v k)) % q + intModNat q (v k)) % q = 0 := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.sub_add_cancel (Nat.le_of_lt hv_lt), Nat.mod_self]
      rw [Nat.add_assoc, Nat.add_mod (intModNat q (u k)), hsub_add, Nat.add_zero, Nat.mod_mod,
          Nat.mod_eq_of_lt hu_lt]
    exact hadd_u.symm.trans hadd_v
  have h1 := intModNat_zModEq hq0 (u k)
  have h2 := intModNat_zModEq hq0 (v k)
  rw [hcoeff_eq] at h1
  exact zModEq_trans (zModEq_symm h1) h2

/-! ============================================================================
## SECTION 4 — STREAMLINED NTRU PRIME SPECIFICATION & ZERO DECRYPTION FAILURE
============================================================================ -/

/-- A polynomial in `R = ℤ[t]/(t^p - t - 1)` is **Small** if every coefficient is in `{-1, 0, 1}`. -/
def IsSmall (p : Nat) (u : Nat → Int) : Prop :=
  ∀ i, i < p → (u i).natAbs ≤ 1

/-- A polynomial in `R` is **Short** of weight `w` if it is Small and has exact `L¹` weight `w`. -/
def IsShort (p w : Nat) (u : Nat → Int) : Prop :=
  IsSmall p u ∧ l1Norm p u = w

/-- `v` is the multiplicative inverse of `g` in `R/3 = (ℤ/3ℤ)[t]/(t^p - t - 1)`. -/
def IsUnitMod3 (p : Nat) (g v : Nat → Int) : Prop :=
  ringModEq p 3 (trinomialMul p v g) ringOne

/-- `h` is a valid Streamlined NTRU Prime public key `h = g / (3f)` in `R/q = 𝔽_q[t]/(t^p - t - 1)`. -/
def IsPubKey (p q : Nat) (f g h : Nat → Int) : Prop :=
  ringModEq p q (trinomialMul p (ringScale 3 f) h) g

/-- Streamlined NTRU Prime core encryption: `c = Round_3(centerMod_q(h · r))`. -/
def sntrupEncrypt (p q : Nat) (h r : Nat → Int) : Nat → Int :=
  fun k => round3 (centerMod q (trinomialMul p h r k))

/-- Mod-`q` centered ciphertext variant: `c = centerMod_q(Round_3(centerMod_q(h · r)))`.
    No byte serialization is modeled; for `q ≡ 1 (mod 6)` (including all four NIST parameter
    sets below), `centerMod q` leaves rounded coefficients unchanged. -/
def sntrupEncryptModQ (p q : Nat) (h r : Nat → Int) : Nat → Int :=
  fun k => centerMod q (sntrupEncrypt p q h r k)

/-- Raw Streamlined NTRU Prime core decryption before the Round 3 §2.3.4 weight-`w` fallback:
    `e = centerMod_q(3 · f · c)`, then `r' = centerMod_3(v · e)`. -/
def sntrupDecryptRaw (p q : Nat) (f v c : Nat → Int) : Nat → Int :=
  fun k => centerMod 3 (trinomialMul p v (fun j => centerMod q (3 * trinomialMul p f c j)) k)

/-- Fixed Round 3 §2.3.4 fallback short polynomial: `(1, ..., 1, 0, ..., 0)` of weight `w`. -/
def sntrupFallbackShort (w : Nat) : Nat → Int :=
  fun k => if k < w then 1 else 0

/-- Streamlined NTRU Prime Round 3 §2.3.4 core decryption with exact weight-`w` fallback:
    computes `r' = sntrupDecryptRaw p q f v c`; returns `r'` when `l1Norm p r' = w`
    (exact Hamming weight `w`, since `centerMod 3` outputs lie in `{-1, 0, 1}`),
    and otherwise returns `sntrupFallbackShort w`. -/
def sntrupDecrypt (p q w : Nat) (f v c : Nat → Int) : Nat → Int :=
  let r' := sntrupDecryptRaw p q f v c
  if l1Norm p r' == w then r' else sntrupFallbackShort w

/-- **THEOREM 1 (Constructive KeyGen Invertibility in `R/q`):**
    Whenever `t^p - t - 1` is irreducible over `𝔽_q` (`q ≥ 5` prime), EVERY short secret key `f`
    of weight `1 ≤ w` is nonzero in `R/q`, hence `3f` is invertible in the finite field `R/q`,
    and a centered public key `h` satisfying `3 f h ≡ g (mod t^p - t - 1, q)` ALWAYS EXISTS! -/
theorem sntrup_pubkey_exists {p q w : Nat} (hp3 : 3 ≤ p) (hq : IsPrimeNat q) (hq5 : 5 ≤ q)
    (hw1 : 1 ≤ w)
    (hirr : fpIsIrred q (pmOfPoly q (monicZPoly (ntruPrimeVecZ p hp3))))
    (f g : Nat → Int) (hf : IsShort p w f) :
    ∃ h : Nat → Int, (∀ k, k < p → (h k).natAbs ≤ q / 2) ∧ IsPubKey p q f g h := by
  have hq0 : 0 < q := Nat.lt_of_lt_of_le (by decide : 0 < 5) hq5
  have hq2 : 2 ≤ q := hq.1
  have hq_odd : q % 2 = 1 := by
    cases hrem : q % 2 with
    | zero =>
      have hdvd : 2 ∣ q := ⟨q / 2, by have h := Nat.div_add_mod q 2; rw [hrem, Nat.add_zero] at h; exact h.symm⟩
      cases hq.2 2 hdvd with
      | inl h1 => cases h1
      | inr h2 => rw [← h2] at hq5; exact False.elim (Nat.not_lt_of_ge hq5 (by decide : 2 < 5))
    | succ r =>
      have hlt := Nat.mod_lt q (by decide : 0 < 2); rw [hrem] at hlt
      rw [Nat.lt_one_iff.mp (Nat.lt_of_succ_lt_succ hlt)]
  have hex_nz : ∃ k0 : Nat, k0 < p ∧ (f k0).natAbs = 1 := by
    have haux : ∀ n : Nat, 1 ≤ nSum n (fun i => (f i).natAbs) → ∃ k0, k0 < n ∧ 1 ≤ (f k0).natAbs := fun n => by
      induction n with
      | zero => intro h; cases h
      | succ m ihm =>
        intro h
        cases hfm : (f m).natAbs with
        | zero =>
          dsimp only [nSum] at h; rw [hfm, Nat.add_zero] at h
          obtain ⟨k0, hk0, hge⟩ := ihm h
          exact ⟨k0, Nat.lt_succ_of_lt hk0, hge⟩
        | succ r => exact ⟨m, Nat.lt_succ_self m, by rw [hfm]; exact Nat.succ_pos r⟩
    have hw_norm : 1 ≤ nSum p (fun i => (f i).natAbs) := by rw [← l1Norm, hf.2]; exact hw1
    obtain ⟨k0, hk0, hge1⟩ := haux p hw_norm
    exact ⟨k0, hk0, Nat.le_antisymm (hf.1 k0 hk0) hge1⟩
  obtain ⟨k0, hk0, hfk0⟩ := hex_nz
  have h3fk0_ne : intModNat q (3 * f k0) ≠ 0 := by
    intro hz
    have hmod0 : zModEq q (3 * f k0) 0 := by
      have h1 := intModNat_zModEq hq0 (3 * f k0)
      rw [hz] at h1; exact zModEq_symm h1
    obtain ⟨m, hm⟩ := hmod0
    rw [Int.sub_zero] at hm
    have hna : (3 * f k0).natAbs = 3 := by rw [Int.natAbs_mul, hfk0]; rfl
    have hqm : q * m.natAbs = 3 := by
      have h1 : (Int.ofNat q * m).natAbs = q * m.natAbs := by rw [Int.natAbs_mul]; rfl
      rw [← h1, ← hm, hna]
    cases hmn : m.natAbs with
    | zero => rw [hmn, Nat.mul_zero] at hqm; cases hqm
    | succ r =>
      rw [hmn] at hqm
      have hge : 5 ≤ q * (r + 1) := Nat.le_trans hq5 (Nat.le_mul_of_pos_right q (Nat.succ_pos r))
      rw [hqm] at hge; exact False.elim (Nat.not_lt_of_ge hge (by decide : 3 < 5))
  let F3 := ringToPM p q (ringScale 3 f)
  have hF3_ne : F3 ≠ [] := by
    intro h0
    have hck := congrArg (fun P => pmCoeff P k0) h0
    dsimp only [F3] at hck
    rw [pmCoeff_ringToPM hq0, ite_pos_local hk0] at hck
    exact h3fk0_ne hck
  have ⟨htmon, htdeg⟩ := trinomPM_monic_deg hp3 hq2
  have htd1 : 1 ≤ pmDeg (trinomPM p q) := by rw [htdeg]; exact Nat.le_trans (by decide : 1 ≤ 3) hp3
  have hndvd : ¬ pmDvd q (trinomPM p q) F3 := by
    intro hdvd
    obtain ⟨Q, hQ⟩ := (pmDvd_iff_exists_mul hq2 htmon htd1).mp hdvd
    have hF3_tr : pmTrim q F3 = F3 := pmTrim_ringToPM _ _ _
    rw [hF3_tr] at hQ
    have hvan : ∀ j, p ≤ j → pmCoeff (pmMul q Q (trinomPM p q)) j = 0 := fun j hj => by
      rw [hQ]; dsimp only [F3]; rw [pmCoeff_ringToPM hq0, ite_neg_local (Nat.not_lt_of_ge hj)]
    have hQ0 : pmTrim q Q = [] := pmTrim_eq_nil_of_mul_trinom_deg_lt hp3 hq2 hvan
    have hF3_0 : F3 = [] := by rw [← hQ, ← pmMul_trim_left, hQ0]; rfl
    exact hF3_ne hF3_0
  have hirr_tr : fpIsIrred q (trinomPM p q) := by
    rw [← trinomPM_eq_ntruPrime hp3 hq2]; exact hirr
  obtain ⟨U, V, hbez⟩ := fpBezout_of_irred hirr_tr hndvd
  let hRaw : Nat → Int := pmFoldTrinom p (pmMul q U (ringToPM p q g))
  let h : Nat → Int := fun k => centerMod q (hRaw k)
  refine ⟨h, fun k _ => centerMod_natAbs_le hq_odd _, ?_⟩
  have hring_h_eq : ringToPM p q h = ringToPM p q hRaw := by
    refine pmEq_of_trim_coeff (pmTrim_idem q _) (pmTrim_idem q _) (fun j => ?_)
    rw [pmCoeff_ringToPM hq0, pmCoeff_ringToPM hq0]
    by_cases hj : j < p
    · rw [ite_pos_local hj, ite_pos_local hj]
      rw [intModNat_eq_of_zModEq hq0 (centerMod_zModEq q (hRaw j))]
    · rw [ite_neg_local hj, ite_neg_local hj]
  have hUF3_cong : pmCong q (trinomPM p q) (pmMul q U F3) [1] := by
    have hV0 : pmCong q (trinomPM p q) (pmMul q V (trinomPM p q)) [] := by
      rw [pmCong_iff_dvd_sub hq2 htmon htd1]
      have hsub0 : pmSub q (pmMul q V (trinomPM p q)) [] = pmMul q V (trinomPM p q) := by
        unfold pmSub; change pmAdd q _ [] = _; rw [pmAdd_zero_right, pmTrim_pmMul]
      rw [hsub0, pmDvd_iff_exists_mul hq2 htmon htd1]
      exact ⟨V, by rw [pmTrim_pmMul]⟩
    have ha := pmCong_add hq0 (pmCong_refl hq0 (trinomPM p q) (pmMul q U F3)) hV0
    rw [hbez, pmAdd_zero_right, pmTrim_pmMul] at ha
    exact pmCong_symm hq0 ha
  have hc1 := ringToPM_trinomialMul_cong hp3 hq2 (ringScale 3 f) h
  rw [hring_h_eq] at hc1
  have hc2 := pmCong_mul hq0 (pmCong_refl hq0 (trinomPM p q) F3) (ringToPM_pmFoldTrinom_cong hp3 hq2 (pmMul q U (ringToPM p q g)))
  have hc3 : pmCong q (trinomPM p q) (pmMul q F3 (pmMul q U (ringToPM p q g))) (ringToPM p q g) := by
    rw [← pmMul_assoc, pmMul_comm q F3 U]
    have h1 := pmCong_mul hq0 hUF3_cong (pmCong_refl hq0 (trinomPM p q) (ringToPM p q g))
    rw [pmMul_one_left, pmTrim_ringToPM] at h1; exact h1
  exact ringModEq_of_ringToPM_cong hp3 hq2 (pmCong_trans hq0 hc1 (pmCong_trans hq0 hc2 hc3))

/-- **THEOREM 2 (Exact Round-Trip Decryption Core):**
    Given ANY `(p, q, w)` with `3 ≤ p`, odd `q`, `16 * w + 1 ≤ q`, and ANY valid key pair
    `(f, g, v, h)` and plaintext `r` (`IsShort p w f`, `IsSmall p g`, `IsUnitMod3 p g v`,
    `IsPubKey p q f g h`, `IsShort p w r`), Round 3 §2.3.4 decryption (`sntrupDecrypt`,
    including the weight-`w` check) recovers `r` **EXACTLY** for every ciphertext `c`
    satisfying `c ≡ h · r + m (mod q)` with `IsSmall p m`. -/
theorem sntrup_decrypt_exact_of_small_err {p q w : Nat} (hp3 : 3 ≤ p) (hq_odd : q % 2 = 1)
    (hq_gap : 16 * w + 1 ≤ q)
    {f g v h r c m : Nat → Int}
    (hf : IsShort p w f) (hg : IsSmall p g) (hv : IsUnitMod3 p g v)
    (hpub : IsPubKey p q f g h) (hr : IsShort p w r) (hm : IsSmall p m)
    (hc : ringModEq p q c (ringAdd (trinomialMul p h r) m)) :
    ∀ k, k < p → sntrupDecrypt p q w f v c k = r k := by
  have hp1 : 1 ≤ p := Nat.le_trans (by decide : 1 ≤ 3) hp3
  let e : Nat → Int := ringAdd (trinomialMul p g r) (ringScale 3 (trinomialMul p f m))
  have h3fc_cong : ringModEq p q (fun j => 3 * trinomialMul p f c j) e := by
    have h1 : ringModEq p q (fun j => 3 * trinomialMul p f c j)
                            (trinomialMul p (ringScale 3 f) c) := fun j _ => by
      rw [trinomialMul_scale_left]; exact zModEq_refl q _
    have h2 : ringModEq p q (trinomialMul p (ringScale 3 f) c)
                            (trinomialMul p (ringScale 3 f) (ringAdd (trinomialMul p h r) m)) :=
      trinomialMul_modEq (ringModEq_refl p q _) hc
    have h3 : ringModEq p q (trinomialMul p (ringScale 3 f) (ringAdd (trinomialMul p h r) m)) e := by
      intro j hj
      rw [trinomialMul_add_right, ← trinomialMul_assoc hp3 (ringScale 3 f) h r hj, trinomialMul_scale_left]
      exact zModEq_add (trinomialMul_modEq hpub (ringModEq_refl p q r) j hj) (zModEq_refl q _)
    exact ringModEq_trans h1 (ringModEq_trans h2 h3)
  have h8w_le : 8 * w ≤ q / 2 := by
    have hdm : 2 * (q / 2) + 1 = q := by have h := Nat.div_add_mod q 2; rw [hq_odd] at h; exact h
    rw [← hdm] at hq_gap
    have h1 : 16 * w ≤ 2 * (q / 2) := Nat.le_of_succ_le_succ hq_gap
    have h2 : 2 * (8 * w) ≤ 2 * (q / 2) := by rw [← Nat.mul_assoc]; exact h1
    exact Nat.le_of_mul_le_mul_left h2 (by decide : 0 < 2)
  have he_bound : ∀ j, j < p → (e j).natAbs ≤ q / 2 := fun j _ => by
    dsimp only [e, ringAdd, ringScale]
    have hgr : (trinomialMul p g r j).natAbs ≤ 2 * w := by
      rw [trinomialMul_comm p g r j]
      have h := trinomial_ring_mul_linf_bound p 1 r g hg j
      rw [hr.2, Nat.mul_one] at h; exact h
    have h3fm : (3 * trinomialMul p f m j).natAbs ≤ 6 * w := by
      rw [Int.natAbs_mul]
      have h := trinomial_ring_mul_linf_bound p 1 f m hm j
      rw [hf.2, Nat.mul_one] at h
      have h3 := Nat.mul_le_mul_left 3 h
      rw [← Nat.mul_assoc] at h3; exact h3
    have htri := Int.natAbs_add_le (trinomialMul p g r j) (3 * trinomialMul p f m j)
    have hsum : 2 * w + 6 * w = 8 * w := by rw [← Nat.add_mul]
    exact Nat.le_trans htri (Nat.le_trans (Nat.add_le_add hgr h3fm) (by rw [hsum]; exact h8w_le))
  have hlift : ∀ j, j < p → centerMod q (3 * trinomialMul p f c j) = e j := fun j hj =>
    centerMod_eq_of_zModEq_bound hq_odd (h3fc_cong j hj) (he_bound j hj)
  have he_mod3 : ringModEq p 3 e (trinomialMul p g r) := fun j _ => by
    dsimp only [e, ringAdd, ringScale]
    refine ⟨trinomialMul p f m j, ?_⟩
    rw [Int.add_comm, Int.add_sub_cancel]; rfl
  have hve_mod3 : ringModEq p 3 (trinomialMul p v (fun j => centerMod q (3 * trinomialMul p f c j))) r := by
    have h1 : ∀ k, k < p →
        trinomialMul p v (fun j => centerMod q (3 * trinomialMul p f c j)) k = trinomialMul p v e k :=
      fun k _ => trinomialMul_congr p (fun _ _ => rfl) hlift k
    have h2 : ringModEq p 3 (trinomialMul p v e) (trinomialMul p v (trinomialMul p g r)) :=
      trinomialMul_modEq (ringModEq_refl p 3 v) he_mod3
    have h3 : ringModEq p 3 (trinomialMul p v (trinomialMul p g r)) r := fun k hk => by
      rw [← trinomialMul_assoc hp3 v g r hk]
      have h4 := trinomialMul_modEq hv (ringModEq_refl p 3 r) k hk
      rw [trinomialMul_one_left hp1 r hk] at h4; exact h4
    intro k hk
    rw [h1 k hk]
    exact zModEq_trans (h2 k hk) (h3 k hk)
  have hraw : ∀ k, k < p → sntrupDecryptRaw p q f v c k = r k := fun k hk =>
    centerMod_eq_of_zModEq_bound (by decide : 3 % 2 = 1) (hve_mod3 k hk) (hr.1 k hk)
  have hnorm_eq : l1Norm p (sntrupDecryptRaw p q f v c) = w := by
    unfold l1Norm
    have haux : ∀ n : Nat, (∀ i, i < n → sntrupDecryptRaw p q f v c i = r i) →
        nSum n (fun i => (sntrupDecryptRaw p q f v c i).natAbs) = nSum n (fun i => (r i).natAbs) := fun n => by
      induction n with
      | zero => intro _; rfl
      | succ m ihm =>
        intro hm
        dsimp only [nSum]
        rw [ihm (fun i hi => hm i (Nat.lt_succ_of_lt hi)), hm m (Nat.lt_succ_self m)]
    rw [haux p hraw]
    exact hr.2
  have hbeq : (l1Norm p (sntrupDecryptRaw p q f v c) == w) = true := by
    rw [hnorm_eq]
    have hself : ∀ n : Nat, (n == n) = true := fun n => by
      induction n with
      | zero => rfl
      | succ m ihm => exact ihm
    exact hself w
  intro k hk
  dsimp only [sntrupDecrypt]
  rw [hbeq]
  exact hraw k hk

/-- **THEOREM 2b (Round 3 §2.3.4 Fallback Shortness):**
    For any `w ≤ p`, the fixed fallback polynomial `sntrupFallbackShort w = (1,...,1,0,...,0)`
    is a valid `Short` polynomial of exact weight `w`. -/
theorem sntrupFallbackShort_isShort {p w : Nat} (hw : w ≤ p) :
    IsShort p w (sntrupFallbackShort w) := by
  refine ⟨fun i _ => ?_, ?_⟩
  · dsimp only [sntrupFallbackShort]
    by_cases hi : i < w
    · rw [ite_pos_local hi]; exact Nat.le_refl 1
    · rw [ite_neg_local hi]; exact Nat.zero_le 1
  · unfold l1Norm
    have haux : ∀ n : Nat,
        nSum n (fun i => (sntrupFallbackShort w i).natAbs) = if n ≤ w then n else w := fun n => by
      induction n with
      | zero =>
        change 0 = if 0 ≤ w then 0 else w
        rw [ite_pos_local (Nat.zero_le w)]
      | succ m ihm =>
        dsimp only [nSum]
        rw [ihm]
        dsimp only [sntrupFallbackShort]
        by_cases hmw : m < w
        · have hle1 : m ≤ w := Nat.le_of_lt hmw
          have hle2 : m + 1 ≤ w := hmw
          rw [ite_pos_local hle1, ite_pos_local hmw, ite_pos_local hle2]; rfl
        · have hge : w ≤ m := Nat.le_of_not_lt hmw
          have hnle2 : ¬ (m + 1 ≤ w) := Nat.not_le_of_gt (Nat.lt_succ_of_le hge)
          rw [ite_neg_local hmw, ite_neg_local hnle2]
          by_cases hmw_eq : m ≤ w
          · have heq : m = w := Nat.le_antisymm hmw_eq hge
            rw [ite_pos_local hmw_eq, heq]; rfl
          · rw [ite_neg_local hmw_eq]; rfl
    rw [haux p]
    by_cases hpw : p ≤ w
    · rw [ite_pos_local hpw]; exact Nat.le_antisymm hpw hw
    · rw [ite_neg_local hpw]

/-- **THEOREM 2c (Round 3 §2.3.4 Wrong-Weight Fallback on Zero Ciphertext):**
    When `1 ≤ w`, decrypting the all-zero ciphertext `c = 0` yields weight `0 ≠ w` and
    therefore triggers the exact Round 3 §2.3.4 fallback `sntrupFallbackShort w`. -/
theorem sntrup_decrypt_zero_fallback {p q w : Nat} (hw1 : 1 ≤ w) (f v : Nat → Int) :
    ∀ k : Nat, sntrupDecrypt p q w f v (fun _ => 0) k = sntrupFallbackShort w k := by
  have hcm0 : ∀ m : Nat, centerMod m 0 = 0 := fun m => by
    unfold centerMod
    dsimp only
    rw [Int.zero_emod]
    exact ite_pos_local (Int.ofNat_le.mpr (Nat.zero_le (m / 2)))
  have hconv0 : ∀ (u : Nat → Int) (m : Nat), polyConv p u (fun _ => 0) m = 0 := fun u m => by
    unfold polyConv
    refine zSum_zero_local p _ (fun i _ => ?_)
    by_cases hc : i ≤ m ∧ m - i < p
    · rw [ite_pos_local hc, Int.mul_zero]
    · rw [ite_neg_local hc]
  have hmul0 : ∀ (u : Nat → Int) (k : Nat), trinomialMul p u (fun _ => 0) k = 0 := fun u k => by
    unfold trinomialMul
    rw [hconv0 u k, hconv0 u (p + k)]
    by_cases hk : k = 0
    · rw [ite_pos_local hk]; rfl
    · rw [ite_neg_local hk, hconv0 u (p + k - 1)]; rfl
  have hraw0 : ∀ k : Nat, sntrupDecryptRaw p q f v (fun _ => 0) k = 0 := fun k => by
    unfold sntrupDecryptRaw
    have hpt : ∀ j : Nat, j < p → centerMod q (3 * trinomialMul p f (fun _ => 0) j) = 0 := fun j _ => by
      rw [hmul0 f j, Int.mul_zero, hcm0 q]
    rw [trinomialMul_congr p (fun _ _ => rfl) hpt k, hmul0 v k, hcm0 3]
  have hnorm0 : l1Norm p (sntrupDecryptRaw p q f v (fun _ => 0)) = 0 := by
    unfold l1Norm
    have haux : ∀ n : Nat, nSum n (fun i => (sntrupDecryptRaw p q f v (fun _ => 0) i).natAbs) = 0 := fun n => by
      induction n with
      | zero => rfl
      | succ m ihm => dsimp only [nSum]; rw [ihm, hraw0 m]; rfl
    exact haux p
  have hbeq : (l1Norm p (sntrupDecryptRaw p q f v (fun _ => 0)) == w) = false := by
    rw [hnorm0]
    cases w with
    | zero => cases hw1
    | succ _ => rfl
  intro k
  dsimp only [sntrupDecrypt]
  rw [hbeq]
  rfl

/-- **THEOREM 2d (Non-Vacuity / Joint Satisfiability of Core PKE Key & Plaintext Hypotheses):**
    For any `(p, q, w)` with `3 ≤ p`, `q ≥ 5` prime, `1 ≤ w ≤ p`, and `t^p - t - 1` irreducible
    over `𝔽_q`, there exist explicit polynomials `(f, g, v, h, r)` jointly satisfying all key,
    public-key, and plaintext hypotheses (`IsShort`, `IsSmall`, `IsUnitMod3`, centered `h`,
    `IsPubKey`) of `sntrup_zero_decryption_failure`. (When the parameter tuple also satisfies
    `16 * w + 1 ≤ q`, as all four covered NIST sets do, this proves the decryption theorem is
    non-vacuous.) -/
theorem sntrup_hypotheses_inhabited {p q w : Nat} (hp3 : 3 ≤ p)
    (hq : IsPrimeNat q) (hq5 : 5 ≤ q) (hw1 : 1 ≤ w) (hw_le : w ≤ p)
    (hirr : fpIsIrred q (pmOfPoly q (monicZPoly (ntruPrimeVecZ p hp3)))) :
    ∃ f g v h r : Nat → Int,
      IsShort p w f ∧ IsSmall p g ∧ IsUnitMod3 p g v ∧
      (∀ k, k < p → (h k).natAbs ≤ q / 2) ∧ IsPubKey p q f g h ∧ IsShort p w r := by
  have hp1 : 1 ≤ p := Nat.le_trans (by decide : 1 ≤ 3) hp3
  have hf : IsShort p w (sntrupFallbackShort w) := sntrupFallbackShort_isShort hw_le
  have hg : IsSmall p ringOne := fun i _ => by
    dsimp only [ringOne]
    cases i with
    | zero => exact Nat.le_refl 1
    | succ _ => exact Nat.zero_le 1
  have hv : IsUnitMod3 p ringOne ringOne := fun k hk => by
    rw [trinomialMul_one_left hp1 ringOne hk]
    exact zModEq_refl 3 (ringOne k)
  obtain ⟨h, hbd, hpub⟩ := sntrup_pubkey_exists hp3 hq hq5 hw1 hirr (sntrupFallbackShort w) ringOne hf
  exact ⟨sntrupFallbackShort w, ringOne, ringOne, h, sntrupFallbackShort w, hf, hg, hv, hbd, hpub, hf⟩

/-- **MASTER THEOREM — DETERMINISTIC ZERO DECRYPTION FAILURES FOR STREAMLINED NTRU PRIME CORE PKE:**
    For ANY parameter set `(p, q, w)` satisfying:
    - `3 ≤ p`, `q` prime with `5 ≤ q`, `1 ≤ w`, `16 * w + 1 ≤ q`, and
    - `t^p - t - 1` irreducible over `𝔽_q` (`fpIsIrred q`),
    simultaneously certifies:
    1. **Constructive KeyGen (`3f` invertibility in `R/q`):** Every short `f` of weight `w` and
       small `g` admits a centered public key `h = g / (3f) ∈ R/q`. (`g` invertibility in `R/3`
       is assumed via `IsUnitMod3`, matching KeyGen rejection sampling.)
    2. **Zero Decryption Failures (direct `sntrupEncrypt`):** Every valid `(f, g, v, h)` and short
       plaintext `r` decrypts back to `r` identically under Round 3 §2.3.4 `sntrupDecrypt`.
    3. **Zero Decryption Failures (mod-`q` centered `sntrupEncryptModQ`):** Same exact recovery
       after centering ciphertext coefficients modulo `q` into `[-(q-1)/2, (q-1)/2]`. -/
theorem sntrup_zero_decryption_failure {p q w : Nat} (hp3 : 3 ≤ p)
    (hq : IsPrimeNat q) (hq5 : 5 ≤ q) (hw1 : 1 ≤ w) (hq_gap : 16 * w + 1 ≤ q)
    (hirr : fpIsIrred q (pmOfPoly q (monicZPoly (ntruPrimeVecZ p hp3)))) :
    (∀ f g : Nat → Int, IsShort p w f → IsSmall p g →
      ∃ h : Nat → Int, (∀ k, k < p → (h k).natAbs ≤ q / 2) ∧ IsPubKey p q f g h) ∧
    (∀ f g v h r : Nat → Int, IsShort p w f → IsSmall p g →
      IsUnitMod3 p g v → IsPubKey p q f g h → IsShort p w r →
      ∀ k : Nat, k < p → sntrupDecrypt p q w f v (sntrupEncrypt p q h r) k = r k) ∧
    (∀ f g v h r : Nat → Int, IsShort p w f → IsSmall p g →
      IsUnitMod3 p g v → IsPubKey p q f g h → IsShort p w r →
      ∀ k : Nat, k < p → sntrupDecrypt p q w f v (sntrupEncryptModQ p q h r) k = r k) := by
  have hq_odd : q % 2 = 1 := by
    cases hrem : q % 2 with
    | zero =>
      have hdvd : 2 ∣ q := ⟨q / 2, by have h := Nat.div_add_mod q 2; rw [hrem, Nat.add_zero] at h; exact h.symm⟩
      cases hq.2 2 hdvd with
      | inl h1 => cases h1
      | inr h2 => rw [← h2] at hq5; exact False.elim (Nat.not_lt_of_ge hq5 (by decide : 2 < 5))
    | succ r =>
      have hlt := Nat.mod_lt q (by decide : 0 < 2); rw [hrem] at hlt
      rw [Nat.lt_one_iff.mp (Nat.lt_of_succ_lt_succ hlt)]
  refine ⟨fun f g hf _ => sntrup_pubkey_exists hp3 hq hq5 hw1 hirr f g hf, ?_, ?_⟩
  · intro f g v h r hf hg hv hpub hr
    let m : Nat → Int := fun k => sntrupEncrypt p q h r k - centerMod q (trinomialMul p h r k)
    have hm : IsSmall p m := fun k _ => round3_error_le_one (centerMod q (trinomialMul p h r k))
    have hc : ringModEq p q (sntrupEncrypt p q h r) (ringAdd (trinomialMul p h r) m) := fun k _ => by
      dsimp only [m, ringAdd]
      have heq : sntrupEncrypt p q h r k =
          centerMod q (trinomialMul p h r k) + (sntrupEncrypt p q h r k - centerMod q (trinomialMul p h r k)) := by
        rw [Int.add_comm, Int.sub_add_cancel]
      have h1 := zModEq_add (centerMod_zModEq q (trinomialMul p h r k)) (zModEq_refl q (sntrupEncrypt p q h r k - centerMod q (trinomialMul p h r k)))
      rw [← heq] at h1; exact h1
    exact sntrup_decrypt_exact_of_small_err hp3 hq_odd hq_gap hf hg hv hpub hr hm hc
  · intro f g v h r hf hg hv hpub hr
    let m : Nat → Int := fun k => sntrupEncrypt p q h r k - centerMod q (trinomialMul p h r k)
    have hm : IsSmall p m := fun k _ => round3_error_le_one (centerMod q (trinomialMul p h r k))
    have hc : ringModEq p q (sntrupEncryptModQ p q h r) (ringAdd (trinomialMul p h r) m) := fun k _ => by
      have h1 := centerMod_zModEq q (sntrupEncrypt p q h r k)
      have heq : sntrupEncrypt p q h r k =
          centerMod q (trinomialMul p h r k) + (sntrupEncrypt p q h r k - centerMod q (trinomialMul p h r k)) := by
        rw [Int.add_comm, Int.sub_add_cancel]
      have h2 := zModEq_add (centerMod_zModEq q (trinomialMul p h r k)) (zModEq_refl q (sntrupEncrypt p q h r k - centerMod q (trinomialMul p h r k)))
      rw [← heq] at h2
      exact zModEq_trans h1 h2
    exact sntrup_decrypt_exact_of_small_err hp3 hq_odd hq_gap hf hg hv hpub hr hm hc

/-! ============================================================================
## SECTION 5 — FOUR NIST ROUND 3 STREAMLINED NTRU PRIME PARAMETER SETS
##             (`sntrup653`, `sntrup761`, `sntrup857`, `sntrup1277`;
##              `sntrup953` and `sntrup1013` are not included here)
============================================================================ -/

/-- **NIST ZERO-DECRYPTION-FAILURE CERTIFICATE 1 — `sntrup653` (`p = 653, q = 4621, w = 288`).** -/
theorem sntrup653_zero_decryption_failure :
    (∀ f g : Nat → Int, IsShort 653 288 f → IsSmall 653 g →
      ∃ h : Nat → Int, (∀ k, k < 653 → (h k).natAbs ≤ 2310) ∧ IsPubKey 653 4621 f g h) ∧
    (∀ f g v h r : Nat → Int, IsShort 653 288 f → IsSmall 653 g →
      IsUnitMod3 653 g v → IsPubKey 653 4621 f g h → IsShort 653 288 r →
      ∀ k : Nat, k < 653 → sntrupDecrypt 653 4621 288 f v (sntrupEncrypt 653 4621 h r) k = r k) ∧
    (∀ f g v h r : Nat → Int, IsShort 653 288 f → IsSmall 653 g →
      IsUnitMod3 653 g v → IsPubKey 653 4621 f g h → IsShort 653 288 r →
      ∀ k : Nat, k < 653 → sntrupDecrypt 653 4621 288 f v (sntrupEncryptModQ 653 4621 h r) k = r k) := by
  have hq : IsPrimeNat 4621 := isPrimeNat_of_tree_check (bound := 68) (by decide) (by decide) (by decide) (by rfl)
  exact sntrup_zero_decryption_failure (p := 653) (q := 4621) (w := 288)
    (by decide) hq (by decide) (by decide) (by decide) sntrup653_irred_certified.1

/-- **NIST ZERO-DECRYPTION-FAILURE CERTIFICATE 2 — `sntrup761` (`p = 761, q = 4591, w = 286`, OpenSSH 9.0–9.9 Default).** -/
theorem sntrup761_zero_decryption_failure :
    (∀ f g : Nat → Int, IsShort 761 286 f → IsSmall 761 g →
      ∃ h : Nat → Int, (∀ k, k < 761 → (h k).natAbs ≤ 2295) ∧ IsPubKey 761 4591 f g h) ∧
    (∀ f g v h r : Nat → Int, IsShort 761 286 f → IsSmall 761 g →
      IsUnitMod3 761 g v → IsPubKey 761 4591 f g h → IsShort 761 286 r →
      ∀ k : Nat, k < 761 → sntrupDecrypt 761 4591 286 f v (sntrupEncrypt 761 4591 h r) k = r k) ∧
    (∀ f g v h r : Nat → Int, IsShort 761 286 f → IsSmall 761 g →
      IsUnitMod3 761 g v → IsPubKey 761 4591 f g h → IsShort 761 286 r →
      ∀ k : Nat, k < 761 → sntrupDecrypt 761 4591 286 f v (sntrupEncryptModQ 761 4591 h r) k = r k) := by
  have hq : IsPrimeNat 4591 := isPrimeNat_of_tree_check (bound := 68) (by decide) (by decide) (by decide) (by rfl)
  exact sntrup_zero_decryption_failure (p := 761) (q := 4591) (w := 286)
    (by decide) hq (by decide) (by decide) (by decide) sntrup761_irred_certified.1

/-- **NIST ZERO-DECRYPTION-FAILURE CERTIFICATE 3 — `sntrup857` (`p = 857, q = 5167, w = 322`).** -/
theorem sntrup857_zero_decryption_failure :
    (∀ f g : Nat → Int, IsShort 857 322 f → IsSmall 857 g →
      ∃ h : Nat → Int, (∀ k, k < 857 → (h k).natAbs ≤ 2583) ∧ IsPubKey 857 5167 f g h) ∧
    (∀ f g v h r : Nat → Int, IsShort 857 322 f → IsSmall 857 g →
      IsUnitMod3 857 g v → IsPubKey 857 5167 f g h → IsShort 857 322 r →
      ∀ k : Nat, k < 857 → sntrupDecrypt 857 5167 322 f v (sntrupEncrypt 857 5167 h r) k = r k) ∧
    (∀ f g v h r : Nat → Int, IsShort 857 322 f → IsSmall 857 g →
      IsUnitMod3 857 g v → IsPubKey 857 5167 f g h → IsShort 857 322 r →
      ∀ k : Nat, k < 857 → sntrupDecrypt 857 5167 322 f v (sntrupEncryptModQ 857 5167 h r) k = r k) := by
  have hq : IsPrimeNat 5167 := isPrimeNat_of_tree_check (bound := 72) (by decide) (by decide) (by decide) (by rfl)
  exact sntrup_zero_decryption_failure (p := 857) (q := 5167) (w := 322)
    (by decide) hq (by decide) (by decide) (by decide) sntrup857_irred_certified.1

/-- **NIST ZERO-DECRYPTION-FAILURE CERTIFICATE 4 — `sntrup1277` (`p = 1277, q = 7879, w = 492`, NIST Cat-5).** -/
theorem sntrup1277_zero_decryption_failure :
    (∀ f g : Nat → Int, IsShort 1277 492 f → IsSmall 1277 g →
      ∃ h : Nat → Int, (∀ k, k < 1277 → (h k).natAbs ≤ 3939) ∧ IsPubKey 1277 7879 f g h) ∧
    (∀ f g v h r : Nat → Int, IsShort 1277 492 f → IsSmall 1277 g →
      IsUnitMod3 1277 g v → IsPubKey 1277 7879 f g h → IsShort 1277 492 r →
      ∀ k : Nat, k < 1277 → sntrupDecrypt 1277 7879 492 f v (sntrupEncrypt 1277 7879 h r) k = r k) ∧
    (∀ f g v h r : Nat → Int, IsShort 1277 492 f → IsSmall 1277 g →
      IsUnitMod3 1277 g v → IsPubKey 1277 7879 f g h → IsShort 1277 492 r →
      ∀ k : Nat, k < 1277 → sntrupDecrypt 1277 7879 492 f v (sntrupEncryptModQ 1277 7879 h r) k = r k) := by
  have hq : IsPrimeNat 7879 := isPrimeNat_of_tree_check (bound := 89) (by decide) (by decide) (by decide) (by rfl)
  exact sntrup_zero_decryption_failure (p := 1277) (q := 7879) (w := 492)
    (by decide) hq (by decide) (by decide) (by decide) sntrup1277_irred_certified.1

/-- **UNIFIED ZERO-DECRYPTION-FAILURE CERTIFICATE — FOUR NIST ROUND 3 STREAMLINED NTRU PRIME RINGS
    (`sntrup653`, `sntrup761`, `sntrup857`, `sntrup1277`).** -/
theorem nist_sntrup_all_four_zero_decryption_failure :
    ((∀ f g : Nat → Int, IsShort 653 288 f → IsSmall 653 g →
        ∃ h : Nat → Int, (∀ k, k < 653 → (h k).natAbs ≤ 2310) ∧ IsPubKey 653 4621 f g h) ∧
     (∀ f g v h r : Nat → Int, IsShort 653 288 f → IsSmall 653 g →
        IsUnitMod3 653 g v → IsPubKey 653 4621 f g h → IsShort 653 288 r →
        ∀ k : Nat, k < 653 → sntrupDecrypt 653 4621 288 f v (sntrupEncryptModQ 653 4621 h r) k = r k)) ∧
    ((∀ f g : Nat → Int, IsShort 761 286 f → IsSmall 761 g →
        ∃ h : Nat → Int, (∀ k, k < 761 → (h k).natAbs ≤ 2295) ∧ IsPubKey 761 4591 f g h) ∧
     (∀ f g v h r : Nat → Int, IsShort 761 286 f → IsSmall 761 g →
        IsUnitMod3 761 g v → IsPubKey 761 4591 f g h → IsShort 761 286 r →
        ∀ k : Nat, k < 761 → sntrupDecrypt 761 4591 286 f v (sntrupEncryptModQ 761 4591 h r) k = r k)) ∧
    ((∀ f g : Nat → Int, IsShort 857 322 f → IsSmall 857 g →
        ∃ h : Nat → Int, (∀ k, k < 857 → (h k).natAbs ≤ 2583) ∧ IsPubKey 857 5167 f g h) ∧
     (∀ f g v h r : Nat → Int, IsShort 857 322 f → IsSmall 857 g →
        IsUnitMod3 857 g v → IsPubKey 857 5167 f g h → IsShort 857 322 r →
        ∀ k : Nat, k < 857 → sntrupDecrypt 857 5167 322 f v (sntrupEncryptModQ 857 5167 h r) k = r k)) ∧
    ((∀ f g : Nat → Int, IsShort 1277 492 f → IsSmall 1277 g →
        ∃ h : Nat → Int, (∀ k, k < 1277 → (h k).natAbs ≤ 3939) ∧ IsPubKey 1277 7879 f g h) ∧
     (∀ f g v h r : Nat → Int, IsShort 1277 492 f → IsSmall 1277 g →
        IsUnitMod3 1277 g v → IsPubKey 1277 7879 f g h → IsShort 1277 492 r →
        ∀ k : Nat, k < 1277 → sntrupDecrypt 1277 7879 492 f v (sntrupEncryptModQ 1277 7879 h r) k = r k)) :=
  ⟨⟨sntrup653_zero_decryption_failure.1, sntrup653_zero_decryption_failure.2.2⟩,
   ⟨sntrup761_zero_decryption_failure.1, sntrup761_zero_decryption_failure.2.2⟩,
   ⟨sntrup857_zero_decryption_failure.1, sntrup857_zero_decryption_failure.2.2⟩,
   ⟨sntrup1277_zero_decryption_failure.1, sntrup1277_zero_decryption_failure.2.2⟩⟩

/-- **NON-VACUITY WITNESSES FOR ALL FOUR COVERED NIST PARAMETER SETS:**
    Exhibits valid key/plaintext bundles `(f, g, v, h, r)` jointly satisfying every hypothesis of
    `sntrup653/761/857/1277_zero_decryption_failure`. -/
theorem nist_sntrup_all_four_hypotheses_inhabited :
    (∃ f g v h r : Nat → Int, IsShort 653 288 f ∧ IsSmall 653 g ∧ IsUnitMod3 653 g v ∧
      (∀ k, k < 653 → (h k).natAbs ≤ 2310) ∧ IsPubKey 653 4621 f g h ∧ IsShort 653 288 r) ∧
    (∃ f g v h r : Nat → Int, IsShort 761 286 f ∧ IsSmall 761 g ∧ IsUnitMod3 761 g v ∧
      (∀ k, k < 761 → (h k).natAbs ≤ 2295) ∧ IsPubKey 761 4591 f g h ∧ IsShort 761 286 r) ∧
    (∃ f g v h r : Nat → Int, IsShort 857 322 f ∧ IsSmall 857 g ∧ IsUnitMod3 857 g v ∧
      (∀ k, k < 857 → (h k).natAbs ≤ 2583) ∧ IsPubKey 857 5167 f g h ∧ IsShort 857 322 r) ∧
    (∃ f g v h r : Nat → Int, IsShort 1277 492 f ∧ IsSmall 1277 g ∧ IsUnitMod3 1277 g v ∧
      (∀ k, k < 1277 → (h k).natAbs ≤ 3939) ∧ IsPubKey 1277 7879 f g h ∧ IsShort 1277 492 r) := by
  have hq653 : IsPrimeNat 4621 := isPrimeNat_of_tree_check (bound := 68) (by decide) (by decide) (by decide) (by rfl)
  have hq761 : IsPrimeNat 4591 := isPrimeNat_of_tree_check (bound := 68) (by decide) (by decide) (by decide) (by rfl)
  have hq857 : IsPrimeNat 5167 := isPrimeNat_of_tree_check (bound := 72) (by decide) (by decide) (by decide) (by rfl)
  have hq1277 : IsPrimeNat 7879 := isPrimeNat_of_tree_check (bound := 89) (by decide) (by decide) (by decide) (by rfl)
  exact ⟨sntrup_hypotheses_inhabited (p := 653) (q := 4621) (w := 288) (by decide) hq653 (by decide) (by decide) (by decide) sntrup653_irred_certified.1,
         sntrup_hypotheses_inhabited (p := 761) (q := 4591) (w := 286) (by decide) hq761 (by decide) (by decide) (by decide) sntrup761_irred_certified.1,
         sntrup_hypotheses_inhabited (p := 857) (q := 5167) (w := 322) (by decide) hq857 (by decide) (by decide) (by decide) sntrup857_irred_certified.1,
         sntrup_hypotheses_inhabited (p := 1277) (q := 7879) (w := 492) (by decide) hq1277 (by decide) (by decide) (by decide) sntrup1277_irred_certified.1⟩

/-! ============================================================================
## AXIOM AUDIT — ALL 26 PUBLIC THEOREMS (AT MOST `[propext]`: 2 ZERO-AXIOM, 24 `[propext]`-ONLY)
============================================================================ -/

/-- info: 'SntrupCorrectness.centerMod_natAbs_le' depends on axioms: [propext] -/
#guard_msgs in #print axioms centerMod_natAbs_le

/-- info: 'SntrupCorrectness.centerMod_eq_of_zModEq_bound' depends on axioms: [propext] -/
#guard_msgs in #print axioms centerMod_eq_of_zModEq_bound

/-- info: 'SntrupCorrectness.round3_dvd3' depends on axioms: [propext] -/
#guard_msgs in #print axioms round3_dvd3

/-- info: 'SntrupCorrectness.round3_error_le_one' depends on axioms: [propext] -/
#guard_msgs in #print axioms round3_error_le_one

/-- info: 'SntrupCorrectness.trinomialMul_congr' does not depend on any axioms -/
#guard_msgs in #print axioms trinomialMul_congr

/-- info: 'SntrupCorrectness.trinomialMul_comm' depends on axioms: [propext] -/
#guard_msgs in #print axioms trinomialMul_comm

/-- info: 'SntrupCorrectness.trinomialMul_modEq' depends on axioms: [propext] -/
#guard_msgs in #print axioms trinomialMul_modEq

/-- info: 'SntrupCorrectness.trinomialMul_add_left' depends on axioms: [propext] -/
#guard_msgs in #print axioms trinomialMul_add_left

/-- info: 'SntrupCorrectness.trinomialMul_add_right' depends on axioms: [propext] -/
#guard_msgs in #print axioms trinomialMul_add_right

/-- info: 'SntrupCorrectness.trinomialMul_scale_left' depends on axioms: [propext] -/
#guard_msgs in #print axioms trinomialMul_scale_left

/-- info: 'SntrupCorrectness.trinomialMul_scale_right' depends on axioms: [propext] -/
#guard_msgs in #print axioms trinomialMul_scale_right

/-- info: 'SntrupCorrectness.trinomialMul_one_left' depends on axioms: [propext] -/
#guard_msgs in #print axioms trinomialMul_one_left

/-- info: 'SntrupCorrectness.trinomialMul_one_right' depends on axioms: [propext] -/
#guard_msgs in #print axioms trinomialMul_one_right

/-- info: 'SntrupCorrectness.trinomialMul_assoc' depends on axioms: [propext] -/
#guard_msgs in #print axioms trinomialMul_assoc

/-- info: 'SntrupCorrectness.sntrup_pubkey_exists' depends on axioms: [propext] -/
#guard_msgs in #print axioms sntrup_pubkey_exists

/-- info: 'SntrupCorrectness.sntrup_decrypt_exact_of_small_err' depends on axioms: [propext] -/
#guard_msgs in #print axioms sntrup_decrypt_exact_of_small_err

/-- info: 'SntrupCorrectness.sntrupFallbackShort_isShort' does not depend on any axioms -/
#guard_msgs in #print axioms sntrupFallbackShort_isShort

/-- info: 'SntrupCorrectness.sntrup_decrypt_zero_fallback' depends on axioms: [propext] -/
#guard_msgs in #print axioms sntrup_decrypt_zero_fallback

/-- info: 'SntrupCorrectness.sntrup_hypotheses_inhabited' depends on axioms: [propext] -/
#guard_msgs in #print axioms sntrup_hypotheses_inhabited

/-- info: 'SntrupCorrectness.sntrup_zero_decryption_failure' depends on axioms: [propext] -/
#guard_msgs in #print axioms sntrup_zero_decryption_failure

/-- info: 'SntrupCorrectness.sntrup653_zero_decryption_failure' depends on axioms: [propext] -/
#guard_msgs in #print axioms sntrup653_zero_decryption_failure

/-- info: 'SntrupCorrectness.sntrup761_zero_decryption_failure' depends on axioms: [propext] -/
#guard_msgs in #print axioms sntrup761_zero_decryption_failure

/-- info: 'SntrupCorrectness.sntrup857_zero_decryption_failure' depends on axioms: [propext] -/
#guard_msgs in #print axioms sntrup857_zero_decryption_failure

/-- info: 'SntrupCorrectness.sntrup1277_zero_decryption_failure' depends on axioms: [propext] -/
#guard_msgs in #print axioms sntrup1277_zero_decryption_failure

/-- info: 'SntrupCorrectness.nist_sntrup_all_four_zero_decryption_failure' depends on axioms: [propext] -/
#guard_msgs in #print axioms nist_sntrup_all_four_zero_decryption_failure

/-- info: 'SntrupCorrectness.nist_sntrup_all_four_hypotheses_inhabited' depends on axioms: [propext] -/
#guard_msgs in #print axioms nist_sntrup_all_four_hypotheses_inhabited

end SntrupCorrectness

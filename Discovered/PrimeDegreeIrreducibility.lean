import Discovered.NonCyclotomicRingCertifier

/-!
# Fast Prime-Degree Irreducibility Certifier (Zero-Mathlib Lean 4)

Extends `Discovered.NonCyclotomicRingCertifier` with an elementary, zero-Mathlib,
minimal-axiom (`[propext]`-only) proof of **Rabin's Irreducibility Theorem at Prime Degree `p`**
and a verified **Kronecker-packed polynomial Frobenius engine** that certifies both:
- **`𝔽_q[t]`-irreducibility** (proving the ciphertext ring `𝔽_q[t]/(t^p - t - 1)` is a finite field), and
- **`ℤ[t]`-irreducibility** among monic polynomials (together with prime degree
  `∀ m, 1 < m → m < p → ¬ m ∣ p`, which classically implies zero proper intermediate subfields
  of `ℚ[t]/(t^p - t - 1)` by the Tower Law)

for **NTRU-11** (`t¹¹ - t - 1` mod `7`) AND **four of the six NIST Round 3 Streamlined NTRU Prime
parameter sets at their actual NIST moduli** (`sntrup953` and `sntrup1013` are not included here):
- **`sntrup653`**: `t⁶⁵³ - t - 1` mod `q = 4621`
- **`sntrup761`**: `t⁷⁶¹ - t - 1` mod `q = 4591` (OpenSSH 9.0–9.9 default post-quantum key exchange; still supported in OpenSSH 10.0+)
- **`sntrup857`**: `t⁸⁵⁷ - t - 1` mod `q = 5167`
- **`sntrup1277`**: `t¹²⁷⁷ - t - 1` mod `q = 7879` (NIST Category 5)

All proofs use zero Mathlib, zero `sorry`, zero `native_decide`, zero `omega`,
zero `Classical.choice`, zero `Quot.sound`, zero `funext`, and zero `set_option` overrides.
Every public theorem in this module is guarded by `#guard_msgs in #print axioms` showing at most
`[propext]` (zero axioms or `[propext]`).
-/

namespace PrimeDegreeIrreducibility

open BeyondTorsionAndCommutativity
open UniversalMatrixAndPhaseTransition
open ExactPhaseBoundary
open UniversalMagmaRealization
open NonCyclotomicRingCertifier

/-! ============================================================================
## SECTION 1: SELF-CONTAINED `PolyMod` RING & CONGRUENCE ALGEBRA (`[propext]`-ONLY)
============================================================================ -/

private theorem ite_pos {α : Sort _} {c : Prop} [hdec : Decidable c] {a b : α} (h : c) :
    (if c then a else b) = a := by
  cases hdec with
  | isTrue _ => rfl
  | isFalse hn => exact False.elim (hn h)

private theorem ite_neg {α : Sort _} {c : Prop} [hdec : Decidable c] {a b : α} (h : ¬ c) :
    (if c then a else b) = b := by
  cases hdec with
  | isTrue hp => exact False.elim (h hp)
  | isFalse _ => rfl

private theorem dite_pos {α : Sort _} {c : Prop} [hdec : Decidable c] {t : c → α} {e : ¬ c → α} (h : c) :
    (if hc : c then t hc else e hc) = t h := by
  cases hdec with
  | isTrue _ => rfl
  | isFalse hn => exact False.elim (hn h)

private theorem dite_neg {α : Sort _} {c : Prop} [hdec : Decidable c] {t : c → α} {e : ¬ c → α} (h : ¬ c) :
    (if hc : c then t hc else e hc) = e h := by
  cases hdec with
  | isTrue hp => exact False.elim (h hp)
  | isFalse _ => rfl

private theorem nat_lt_of_mul_lt_mul_left {a b c : Nat} (h : a * b < a * c) : b < c := by
  cases Nat.lt_or_ge b c with
  | inl hlt => exact hlt
  | inr hge => exact False.elim (Nat.not_lt_of_ge (Nat.mul_le_mul_left a hge) h)

private theorem nat_beq_refl (a : Nat) : (a == a) = true := by
  induction a with
  | zero => rfl
  | succ n ih => exact ih

private theorem nat_beq_eq_true_iff {a b : Nat} : (a == b) = true ↔ a = b := by
  constructor
  · intro h
    have : Nat.beq a b = true := h
    exact Nat.eq_of_beq_eq_true this
  · intro h; subst h; exact nat_beq_refl a

private theorem nat_beq_false_of_ne {a b : Nat} (h : a ≠ b) : (a == b) = false := by
  cases hb : (a == b) with
  | false => rfl
  | true => exact False.elim (h (nat_beq_eq_true_iff.mp hb))

private theorem mod_add_neg_zero {M a : Nat} (hM : 0 < M) :
    (a + (M - a % M) % M) % M = 0 := by
  rw [Nat.add_mod, Nat.mod_mod]
  cases ha : a % M with
  | zero => rw [Nat.sub_zero, Nat.mod_self, Nat.add_zero, Nat.zero_mod]
  | succ r =>
    have hrlt : r + 1 < M := ha ▸ Nat.mod_lt a hM
    have hsub : M - (r + 1) < M := Nat.sub_lt hM (Nat.succ_pos r)
    rw [Nat.mod_eq_of_lt hsub, Nat.add_sub_of_le (Nat.le_of_lt hrlt), Nat.mod_self]

private theorem natSum_add (n : Nat) (f g : Nat → Nat) :
    nSum n (fun i => f i + g i) = nSum n f + nSum n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    change nSum k (fun i => f i + g i) + (f k + g k) = (nSum k f + f k) + (nSum k g + g k)
    rw [ih]
    rw [Nat.add_assoc, Nat.add_assoc]
    apply congrArg (nSum k f + ·)
    rw [← Nat.add_assoc (nSum k g), Nat.add_comm (nSum k g) (f k), Nat.add_assoc]

private theorem natSum_mul_left (n c : Nat) (f : Nat → Nat) :
    nSum n (fun i => c * f i) = c * nSum n f := by
  induction n with
  | zero => exact (Nat.mul_zero c).symm
  | succ k ih =>
    change nSum k (fun i => c * f i) + c * f k = c * (nSum k f + f k)
    rw [ih, Nat.mul_add]

private theorem natSum_mul_right (n c : Nat) (f : Nat → Nat) :
    nSum n (fun i => f i * c) = nSum n f * c := by
  induction n with
  | zero => exact (Nat.zero_mul c).symm
  | succ k ih =>
    change nSum k (fun i => f i * c) + f k * c = (nSum k f + f k) * c
    rw [ih, Nat.add_mul]

private theorem natSum_congr (n : Nat) (f g : Nat → Nat) (h : ∀ i, i < n → f i = g i) :
    nSum n f = nSum n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    change nSum k f + f k = nSum k g + g k
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h k (Nat.lt_succ_self k)]

private theorem natSum_zero (n : Nat) (f : Nat → Nat) (h : ∀ i, i < n → f i = 0) :
    nSum n f = 0 := by
  induction n with
  | zero => rfl
  | succ k ih =>
    change nSum k f + f k = 0
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h k (Nat.lt_succ_self k)]

private theorem natSum_mod (M n : Nat) (f : Nat → Nat) :
    nSum n (fun i => f i % M) % M = nSum n f % M := by
  induction n with
  | zero => rfl
  | succ k ih =>
    change (nSum k (fun i => f i % M) + f k % M) % M = (nSum k f + f k) % M
    rw [Nat.add_mod, ih, Nat.mod_mod, ← Nat.add_mod]

private theorem natSum_single (n idx : Nat) (hidx : idx < n) (f : Nat → Nat)
    (hz : ∀ i, i < n → i ≠ idx → f i = 0) :
    nSum n f = f idx := by
  induction n with
  | zero => exact False.elim (Nat.not_lt_zero _ hidx)
  | succ k ih =>
    change nSum k f + f k = f idx
    cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hidx) with
    | inr hlt =>
      have hk0 : f k = 0 := hz k (Nat.lt_succ_self k) (Nat.ne_of_gt hlt)
      rw [hk0, Nat.add_zero]
      exact ih hlt (fun i hi hne => hz i (Nat.lt_succ_of_lt hi) hne)
    | inl heq =>
      subst heq
      have hs0 : nSum idx f = 0 :=
        natSum_zero idx f (fun i hi => hz i (Nat.lt_succ_of_lt hi) (Nat.ne_of_lt hi))
      rw [hs0, Nat.zero_add]

private theorem natSum_succ_first (n : Nat) (f : Nat → Nat) :
    nSum (n + 1) f = f 0 + nSum n (fun i => f (i + 1)) := by
  induction n with
  | zero =>
    change (0 + f 0) = f 0 + 0
    rw [Nat.zero_add, Nat.add_zero]
  | succ k ih =>
    change nSum (k + 1) f + f (k + 1) = f 0 + (nSum k (fun i => f (i + 1)) + f (k + 1))
    rw [ih, Nat.add_assoc]

private theorem natSum_swap (m n : Nat) (f : Nat → Nat → Nat) :
    nSum m (fun i => nSum n (fun j => f i j)) = nSum n (fun j => nSum m (fun i => f i j)) := by
  induction m with
  | zero =>
    symm
    exact natSum_zero n _ (fun _ _ => rfl)
  | succ k ih =>
    change nSum k (fun i => nSum n (fun j => f i j)) + nSum n (fun j => f k j) =
           nSum n (fun j => nSum k (fun i => f i j) + f k j)
    rw [ih, natSum_add]

/-! ### Core `PolyMod` coefficient & ring lemmas -/

private theorem pmCoeff_ge_len : ∀ (P : PolyMod) (j : Nat), P.length ≤ j → pmCoeff P j = 0
  | [], _, _ => rfl
  | _ :: cs, 0, h => False.elim (Nat.not_succ_le_zero cs.length h)
  | _ :: cs, j + 1, h => pmCoeff_ge_len cs j (Nat.le_of_succ_le_succ h)

private theorem pmTrim_cons (M c : Nat) (cs : PolyMod) :
    pmTrim M (c :: cs) =
      match pmTrim M cs with
      | [] => (match c % M with | 0 => [] | r + 1 => [r + 1])
      | ts => (c % M) :: ts := rfl

private theorem pmCoeff_pmTrim (M : Nat) : ∀ (P : PolyMod) (j : Nat),
    pmCoeff (pmTrim M P) j = pmCoeff P j % M
  | [], _ => (Nat.zero_mod M).symm
  | c :: cs, j => by
    rw [pmTrim_cons]
    cases hcs : pmTrim M cs with
    | nil =>
      cases j with
      | zero =>
        cases hc : c % M with
        | zero => exact hc.symm
        | succ r => exact hc.symm
      | succ j' =>
        have ih := pmCoeff_pmTrim M cs j'
        rw [hcs] at ih
        cases hc : c % M with
        | zero => exact ih
        | succ r => exact ih
    | cons t ts =>
      cases j with
      | zero => rfl
      | succ j' =>
        have ih := pmCoeff_pmTrim M cs j'
        rw [hcs] at ih
        exact ih

theorem pmTrim_idem (M : Nat) : ∀ P : PolyMod, pmTrim M (pmTrim M P) = pmTrim M P
  | [] => rfl
  | c :: cs => by
    rw [pmTrim_cons]
    have ih := pmTrim_idem M cs
    cases hcs : pmTrim M cs with
    | nil =>
      cases hc : c % M with
      | zero => rfl
      | succ r =>
        rw [pmTrim_cons]
        have hmod : (r + 1) % M = r + 1 := by
          have : (c % M) % M = c % M := Nat.mod_mod c M
          rw [hc] at this; exact this
        change (match ([] : PolyMod) with | [] => (match (r + 1) % M with | 0 => [] | k + 1 => [k + 1]) | ts => ((r + 1) % M) :: ts) = [r + 1]
        rw [hmod]
    | cons t ts =>
      rw [hcs] at ih
      rw [pmTrim_cons, ih, Nat.mod_mod]

private theorem pmTrim_nil_of_coeff_zero {M : Nat} : ∀ (P : PolyMod),
    (∀ j, pmCoeff P j % M = 0) → pmTrim M P = []
  | [], _ => rfl
  | c :: cs, h => by
    have hcs : pmTrim M cs = [] := pmTrim_nil_of_coeff_zero cs (fun j => h (j + 1))
    rw [pmTrim_cons, hcs]
    have h0 : c % M = 0 := h 0
    rw [h0]

private theorem pmTrim_eq_of_coeff {M : Nat} : ∀ (P Q : PolyMod),
    (∀ j, pmCoeff P j % M = pmCoeff Q j % M) → pmTrim M P = pmTrim M Q
  | [], Q, h => (pmTrim_nil_of_coeff_zero Q (fun j => (h j).symm.trans (Nat.zero_mod M))).symm
  | P, [], h => pmTrim_nil_of_coeff_zero P (fun j => (h j).trans (Nat.zero_mod M))
  | a :: as, b :: bs, h => by
    have ih : pmTrim M as = pmTrim M bs := pmTrim_eq_of_coeff as bs (fun j => h (j + 1))
    have h0 : a % M = b % M := h 0
    rw [pmTrim_cons, pmTrim_cons, ih, h0]

theorem pmEq_of_trim_coeff {M : Nat} {P Q : PolyMod}
    (hP : pmTrim M P = P) (hQ : pmTrim M Q = Q)
    (h : ∀ j, pmCoeff P j % M = pmCoeff Q j % M) : P = Q := by
  rw [← hP, ← hQ]
  exact pmTrim_eq_of_coeff P Q h

private theorem pmTrim_len_le (M : Nat) : ∀ P : PolyMod, (pmTrim M P).length ≤ P.length
  | [] => Nat.le_refl 0
  | c :: cs => by
    have ih := pmTrim_len_le M cs
    rw [pmTrim_cons]
    cases hcs : pmTrim M cs with
    | nil =>
      cases c % M with
      | zero => exact Nat.zero_le _
      | succ _ => exact Nat.succ_le_succ (Nat.zero_le _)
    | cons t ts =>
      rw [hcs] at ih
      exact Nat.succ_le_succ ih

private theorem pmTrim_len_le_of_zero_above {M : Nat} : ∀ (P : PolyMod) (d : Nat),
    (∀ j, d ≤ j → pmCoeff P j % M = 0) → (pmTrim M P).length ≤ d
  | [], _, _ => Nat.zero_le _
  | c :: cs, 0, h => by
    rw [pmTrim_nil_of_coeff_zero (c :: cs) (fun j => h j (Nat.zero_le j))]
    exact Nat.le_refl 0
  | c :: cs, d + 1, h => by
    have ih : (pmTrim M cs).length ≤ d :=
      pmTrim_len_le_of_zero_above cs d (fun j hj => h (j + 1) (Nat.succ_le_succ hj))
    rw [pmTrim_cons]
    cases hcs : pmTrim M cs with
    | nil =>
      cases c % M with
      | zero => exact Nat.zero_le _
      | succ _ => exact Nat.succ_le_succ (Nat.zero_le _)
    | cons t ts =>
      rw [hcs] at ih
      exact Nat.succ_le_succ ih

private theorem pmTrim_last_ne_zero {M : Nat} : ∀ (P : PolyMod),
    pmTrim M P = P → P ≠ [] → pmLead P ≠ 0
  | [], _, hne => False.elim (hne rfl)
  | c :: cs, htr, _ => by
    rw [pmTrim_cons] at htr
    cases hcs : pmTrim M cs with
    | nil =>
      rw [hcs] at htr
      cases hc : c % M with
      | zero => rw [hc] at htr; cases htr
      | succ r =>
        rw [hc] at htr
        injection htr with hc_eq hcs_eq
        subst hc_eq; subst hcs_eq
        exact Nat.succ_ne_zero r
    | cons t ts =>
      rw [hcs] at htr
      injection htr with _ hcs_eq
      have hcs_tr : pmTrim M cs = cs := hcs.trans hcs_eq
      have hcs_ne : cs ≠ [] := fun h => by rw [h] at hcs_eq; cases hcs_eq
      have ih := pmTrim_last_ne_zero cs hcs_tr hcs_ne
      unfold pmLead pmDeg at ih ⊢
      cases cs with
      | nil => exact False.elim (hcs_ne rfl)
      | cons _ _ => exact ih

private theorem pmCoeff_lt_of_trim {M : Nat} (hM : 0 < M) {P : PolyMod}
    (hP : pmTrim M P = P) (j : Nat) : pmCoeff P j < M := by
  have hc : pmCoeff P j = pmCoeff P j % M := by
    have := pmCoeff_pmTrim M P j
    rw [hP] at this
    exact this
  rw [hc]
  exact Nat.mod_lt _ hM

theorem pmCoeff_pmAdd (M : Nat) : ∀ (P Q : PolyMod) (j : Nat),
    pmCoeff (pmAdd M P Q) j = (pmCoeff P j + pmCoeff Q j) % M
  | [], Q, j => by
    change pmCoeff (pmTrim M Q) j = (0 + pmCoeff Q j) % M
    rw [pmCoeff_pmTrim, Nat.zero_add]
  | c :: cs, [], j => by
    change pmCoeff (pmTrim M (c :: cs)) j = (pmCoeff (c :: cs) j + 0) % M
    rw [pmCoeff_pmTrim, Nat.add_zero]
  | a :: as, b :: bs, j => by
    change pmCoeff (pmTrim M (((a + b) % M) :: pmAdd M as bs)) j = (pmCoeff (a :: as) j + pmCoeff (b :: bs) j) % M
    rw [pmCoeff_pmTrim]
    cases j with
    | zero => exact Nat.mod_mod (a + b) M
    | succ j' =>
      change pmCoeff (pmAdd M as bs) j' % M = (pmCoeff as j' + pmCoeff bs j') % M
      rw [pmCoeff_pmAdd M as bs j', Nat.mod_mod]

theorem pmTrim_pmAdd (M : Nat) : ∀ P Q : PolyMod, pmTrim M (pmAdd M P Q) = pmAdd M P Q
  | [], Q => pmTrim_idem M Q
  | c :: cs, [] => pmTrim_idem M (c :: cs)
  | a :: as, b :: bs => pmTrim_idem M (((a + b) % M) :: pmAdd M as bs)

private theorem pmCoeff_pmScale (M c : Nat) : ∀ (P : PolyMod) (j : Nat),
    pmCoeff (pmScale M c P) j = (c * pmCoeff P j) % M
  | [], _ => by change 0 = (c * 0) % M; rw [Nat.mul_zero, Nat.zero_mod]
  | a :: as, j => by
    change pmCoeff (pmTrim M (((c * a) % M) :: pmScale M c as)) j = (c * pmCoeff (a :: as) j) % M
    rw [pmCoeff_pmTrim]
    cases j with
    | zero => exact Nat.mod_mod (c * a) M
    | succ j' =>
      change pmCoeff (pmScale M c as) j' % M = (c * pmCoeff as j') % M
      rw [pmCoeff_pmScale M c as j', Nat.mod_mod]

private theorem pmTrim_pmScale (M c : Nat) : ∀ P : PolyMod, pmTrim M (pmScale M c P) = pmScale M c P
  | [] => rfl
  | a :: as => pmTrim_idem M (((c * a) % M) :: pmScale M c as)

private theorem pmCoeff_pmNeg (M : Nat) : ∀ (P : PolyMod) (j : Nat),
    pmCoeff (pmNeg M P) j = (M - pmCoeff P j % M) % M
  | [], _ => by
    change 0 = (M - 0 % M) % M
    rw [Nat.zero_mod, Nat.sub_zero, Nat.mod_self]
  | a :: as, j => by
    change pmCoeff (pmTrim M (((M - a % M) % M) :: pmNeg M as)) j = (M - pmCoeff (a :: as) j % M) % M
    rw [pmCoeff_pmTrim]
    cases j with
    | zero => exact Nat.mod_mod _ M
    | succ j' =>
      change pmCoeff (pmNeg M as) j' % M = (M - pmCoeff as j' % M) % M
      rw [pmCoeff_pmNeg M as j', Nat.mod_mod]

private theorem pmTrim_pmNeg (M : Nat) : ∀ P : PolyMod, pmTrim M (pmNeg M P) = pmNeg M P
  | [] => rfl
  | a :: as => pmTrim_idem M (((M - a % M) % M) :: pmNeg M as)

private theorem pmCoeff_pmSub (M : Nat) (P Q : PolyMod) (j : Nat) :
    pmCoeff (pmSub M P Q) j = (pmCoeff P j + (M - pmCoeff Q j % M) % M) % M := by
  unfold pmSub
  rw [pmCoeff_pmAdd, pmCoeff_pmNeg]

theorem pmTrim_pmSub (M : Nat) (P Q : PolyMod) : pmTrim M (pmSub M P Q) = pmSub M P Q :=
  pmTrim_pmAdd M P (pmNeg M Q)

theorem pmCoeff_pmMul (M : Nat) : ∀ (P Q : PolyMod) (j : Nat),
    pmCoeff (pmMul M P Q) j = nSum (j + 1) (fun i => pmCoeff P i * pmCoeff Q (j - i)) % M
  | [], Q, j => by
    symm
    have hz : nSum (j + 1) (fun i => pmCoeff [] i * pmCoeff Q (j - i)) = 0 :=
      natSum_zero (j + 1) _ (fun i _ => Nat.zero_mul _)
    rw [hz, Nat.zero_mod]; rfl
  | a :: as, Q, j => by
    change pmCoeff (pmAdd M (pmScale M a Q) (pmTrim M (0 :: pmMul M as Q))) j =
           nSum (j + 1) (fun i => pmCoeff (a :: as) i * pmCoeff Q (j - i)) % M
    rw [pmCoeff_pmAdd, pmCoeff_pmScale, pmCoeff_pmTrim]
    cases j with
    | zero =>
      change ((a * pmCoeff Q 0) % M + 0 % M) % M = (0 + a * pmCoeff Q 0) % M
      rw [Nat.zero_mod, Nat.add_zero, Nat.mod_mod, Nat.zero_add]
    | succ j' =>
      rw [natSum_succ_first (j' + 1)]
      have hsub : nSum (j' + 1) (fun i => pmCoeff (a :: as) (i + 1) * pmCoeff Q (j' + 1 - (i + 1))) =
                  nSum (j' + 1) (fun i => pmCoeff as i * pmCoeff Q (j' - i)) :=
        natSum_congr (j' + 1) _ _ (fun i _ => by rw [Nat.succ_sub_succ]; rfl)
      rw [hsub]
      change ((a * pmCoeff Q (j' + 1)) % M + pmCoeff (pmMul M as Q) j' % M) % M =
             (a * pmCoeff Q (j' + 1) + nSum (j' + 1) (fun i => pmCoeff as i * pmCoeff Q (j' - i))) % M
      rw [pmCoeff_pmMul M as Q j', Nat.mod_mod, ← Nat.add_mod]

theorem pmTrim_pmMul (M : Nat) : ∀ P Q : PolyMod, pmTrim M (pmMul M P Q) = pmMul M P Q
  | [], _ => rfl
  | a :: as, Q => pmTrim_pmAdd M (pmScale M a Q) (pmTrim M (0 :: pmMul M as Q))

theorem pmAdd_comm (M : Nat) (P Q : PolyMod) : pmAdd M P Q = pmAdd M Q P :=
  pmEq_of_trim_coeff (pmTrim_pmAdd M P Q) (pmTrim_pmAdd M Q P) (fun j => by
    rw [pmCoeff_pmAdd, pmCoeff_pmAdd, Nat.add_comm])

theorem pmAdd_assoc (M : Nat) (P Q R : PolyMod) :
    pmAdd M (pmAdd M P Q) R = pmAdd M P (pmAdd M Q R) :=
  pmEq_of_trim_coeff (pmTrim_pmAdd M _ R) (pmTrim_pmAdd M P _) (fun j => by
    rw [pmCoeff_pmAdd, pmCoeff_pmAdd, pmCoeff_pmAdd, pmCoeff_pmAdd]
    rw [Nat.mod_mod, Nat.mod_mod, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    conv => rhs; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    rw [Nat.add_assoc])

theorem pmAdd_zero_left (M : Nat) (P : PolyMod) : pmAdd M [] P = pmTrim M P := rfl

theorem pmAdd_zero_right (M : Nat) (P : PolyMod) : pmAdd M P [] = pmTrim M P := by
  rw [pmAdd_comm]; rfl

private theorem pmAdd_trim_left (M : Nat) (P Q : PolyMod) : pmAdd M (pmTrim M P) Q = pmAdd M P Q :=
  pmEq_of_trim_coeff (pmTrim_pmAdd M _ Q) (pmTrim_pmAdd M P Q) (fun j => by
    rw [pmCoeff_pmAdd, pmCoeff_pmAdd, pmCoeff_pmTrim, Nat.mod_mod, Nat.mod_mod]
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod])

private theorem pmAdd_trim_right (M : Nat) (P Q : PolyMod) : pmAdd M P (pmTrim M Q) = pmAdd M P Q := by
  rw [pmAdd_comm, pmAdd_trim_left, pmAdd_comm]

private theorem pmAdd_neg_self {M : Nat} (hM : 0 < M) (P : PolyMod) :
    pmAdd M P (pmNeg M P) = [] :=
  pmEq_of_trim_coeff (pmTrim_pmAdd M P (pmNeg M P)) rfl (fun j => by
    rw [pmCoeff_pmAdd, pmCoeff_pmNeg, Nat.mod_mod, mod_add_neg_zero hM]
    exact (Nat.zero_mod M).symm)

private theorem pmSub_self {M : Nat} (hM : 0 < M) (P : PolyMod) : pmSub M P P = [] :=
  pmAdd_neg_self hM P

private theorem pmAdd_sub_cancel {M : Nat} (hM : 0 < M) (P Q : PolyMod) :
    pmAdd M (pmSub M P Q) Q = pmTrim M P := by
  unfold pmSub
  rw [pmAdd_assoc, pmAdd_comm M (pmNeg M Q) Q, pmAdd_neg_self hM Q, pmAdd_zero_right]

private theorem pmSub_add_cancel {M : Nat} (hM : 0 < M) (P Q : PolyMod) :
    pmSub M (pmAdd M P Q) Q = pmTrim M P := by
  unfold pmSub
  rw [pmAdd_assoc, pmAdd_neg_self hM Q, pmAdd_zero_right]

private theorem pmSub_eq_zero_iff {M : Nat} (hM : 0 < M) (P Q : PolyMod) :
    pmSub M P Q = [] ↔ pmTrim M P = pmTrim M Q := by
  constructor
  · intro h
    have h1 := pmAdd_sub_cancel hM P Q
    rw [h, pmAdd_zero_left] at h1
    exact h1.symm
  · intro h
    have h1 : pmSub M P Q = pmSub M (pmTrim M P) (pmTrim M Q) := by
      unfold pmSub
      rw [pmAdd_trim_left]
      apply pmEq_of_trim_coeff (pmTrim_pmAdd M _ _) (pmTrim_pmAdd M _ _)
      intro j
      rw [pmCoeff_pmAdd, pmCoeff_pmAdd, pmCoeff_pmNeg, pmCoeff_pmNeg, pmCoeff_pmTrim, Nat.mod_mod, Nat.mod_mod, Nat.mod_mod]
    rw [h1, h]
    exact pmSub_self hM (pmTrim M Q)

private theorem pmNeg_add {M : Nat} (hM : 0 < M) (P Q : PolyMod) :
    pmNeg M (pmAdd M P Q) = pmAdd M (pmNeg M P) (pmNeg M Q) := by
  have h1 : pmAdd M (pmAdd M P Q) (pmAdd M (pmNeg M P) (pmNeg M Q)) = [] := by
    rw [pmAdd_assoc, ← pmAdd_assoc M Q (pmNeg M P), pmAdd_comm M Q (pmNeg M P),
        pmAdd_assoc M (pmNeg M P) Q (pmNeg M Q), pmAdd_neg_self hM Q, pmAdd_zero_right,
        pmTrim_pmNeg, pmAdd_neg_self hM P]
  have h2 := pmAdd_sub_cancel hM (pmAdd M (pmNeg M P) (pmNeg M Q)) (pmNeg M (pmAdd M P Q))
  -- Simpler: directly add pmNeg (P+Q) to h1!
  have h3 := congrArg (pmAdd M (pmNeg M (pmAdd M P Q))) h1
  rw [pmAdd_zero_right, pmTrim_pmNeg, ← pmAdd_assoc, pmAdd_comm M (pmNeg M (pmAdd M P Q)),
      pmAdd_neg_self hM, pmAdd_zero_left, pmTrim_pmAdd] at h3
  exact h3.symm

private theorem pmNeg_neg {M : Nat} (hM : 0 < M) (P : PolyMod) :
    pmNeg M (pmNeg M P) = pmTrim M P := by
  have h1 := congrArg (pmAdd M P) (pmAdd_neg_self hM (pmNeg M P))
  rw [pmAdd_zero_right, ← pmAdd_assoc, pmAdd_neg_self hM P, pmAdd_zero_left, pmTrim_pmNeg] at h1
  exact h1

theorem pmMul_comm (M : Nat) (P Q : PolyMod) : pmMul M P Q = pmMul M Q P :=
  pmEq_of_trim_coeff (pmTrim_pmMul M P Q) (pmTrim_pmMul M Q P) (fun j => by
    rw [pmCoeff_pmMul, pmCoeff_pmMul, Nat.mod_mod, Nat.mod_mod]
    apply congrArg (· % M)
    have hrev : ∀ (n : Nat) (f : Nat → Nat),
        nSum n (fun i => f (n - 1 - i)) = nSum n f := by
      intro n
      induction n with
      | zero => intro _; rfl
      | succ k ih =>
        intro f
        rw [natSum_succ_first k]
        change f (k - 0) + nSum k (fun i => f (k - (i + 1))) = nSum k f + f k
        rw [Nat.sub_zero, Nat.add_comm]
        apply congrArg (· + f k)
        have heq : nSum k (fun i => f (k - (i + 1))) = nSum k (fun i => f (k - 1 - i)) :=
          natSum_congr k _ _ (fun i _ => by rw [Nat.sub_sub, Nat.add_comm 1 i])
        rw [heq]
        exact ih f
    have hsub := hrev (j + 1) (fun i => pmCoeff P i * pmCoeff Q (j - i))
    rw [← hsub]
    refine natSum_congr (j + 1) _ _ (fun i hi => ?_)
    have hile : i ≤ j := Nat.le_of_lt_succ hi
    have hji : j + 1 - 1 - i = j - i := rfl
    rw [hji, Nat.sub_sub_self hile, Nat.mul_comm])

theorem pmMul_trim_left (M : Nat) (P Q : PolyMod) :
    pmMul M (pmTrim M P) Q = pmMul M P Q :=
  pmEq_of_trim_coeff (pmTrim_pmMul M _ Q) (pmTrim_pmMul M P Q) (fun j => by
    rw [pmCoeff_pmMul, pmCoeff_pmMul, Nat.mod_mod, Nat.mod_mod]
    rw [← natSum_mod M (j + 1) (fun i => pmCoeff (pmTrim M P) i * pmCoeff Q (j - i))]
    rw [← natSum_mod M (j + 1) (fun i => pmCoeff P i * pmCoeff Q (j - i))]
    apply congrArg (· % M)
    refine natSum_congr (j + 1) _ _ (fun i _ => ?_)
    rw [pmCoeff_pmTrim, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod])

theorem pmMul_trim_right (M : Nat) (P Q : PolyMod) :
    pmMul M P (pmTrim M Q) = pmMul M P Q := by
  rw [pmMul_comm, pmMul_trim_left, pmMul_comm]

private theorem pmMul_zero_left (M : Nat) (Q : PolyMod) : pmMul M [] Q = [] := rfl

private theorem pmMul_zero_right (M : Nat) (P : PolyMod) : pmMul M P [] = [] := by
  rw [pmMul_comm]; rfl

theorem pmMul_one_left (M : Nat) (P : PolyMod) : pmMul M [1] P = pmTrim M P :=
  pmEq_of_trim_coeff (pmTrim_pmMul M [1] P) (pmTrim_idem M P) (fun j => by
    rw [pmCoeff_pmMul, pmCoeff_pmTrim, Nat.mod_mod, Nat.mod_mod]
    rw [natSum_single (j + 1) 0 (Nat.zero_lt_succ j) _ (fun i _ hi => by
      cases i with | zero => exact False.elim (hi rfl) | succ _ => exact Nat.zero_mul _)]
    change (1 * pmCoeff P (j - 0)) % M = pmCoeff P j % M
    rw [Nat.one_mul, Nat.sub_zero])

theorem pmMul_one_right (M : Nat) (P : PolyMod) : pmMul M P [1] = pmTrim M P := by
  rw [pmMul_comm]; exact pmMul_one_left M P

theorem pmMul_add_left (M : Nat) (P Q R : PolyMod) :
    pmMul M (pmAdd M P Q) R = pmAdd M (pmMul M P R) (pmMul M Q R) :=
  pmEq_of_trim_coeff (pmTrim_pmMul M _ R) (pmTrim_pmAdd M _ _) (fun j => by
    rw [pmCoeff_pmMul, pmCoeff_pmAdd, pmCoeff_pmMul, pmCoeff_pmMul, Nat.mod_mod, Nat.mod_mod]
    rw [Nat.add_mod, Nat.mod_mod, Nat.mod_mod, ← Nat.add_mod, ← natSum_add]
    rw [← natSum_mod M (j + 1) (fun i => pmCoeff (pmAdd M P Q) i * pmCoeff R (j - i))]
    rw [← natSum_mod M (j + 1) (fun i => pmCoeff P i * pmCoeff R (j - i) + pmCoeff Q i * pmCoeff R (j - i))]
    apply congrArg (· % M)
    refine natSum_congr (j + 1) _ _ (fun i _ => ?_)
    rw [pmCoeff_pmAdd, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Nat.add_mul])

theorem pmMul_add_right (M : Nat) (P Q R : PolyMod) :
    pmMul M P (pmAdd M Q R) = pmAdd M (pmMul M P Q) (pmMul M P R) := by
  rw [pmMul_comm, pmMul_add_left, pmMul_comm M Q P, pmMul_comm M R P]

private theorem pmMul_neg_right {M : Nat} (hM : 0 < M) (P Q : PolyMod) :
    pmMul M P (pmNeg M Q) = pmNeg M (pmMul M P Q) := by
  have h1 : pmAdd M (pmMul M P Q) (pmMul M P (pmNeg M Q)) = [] := by
    rw [← pmMul_add_right, pmAdd_neg_self hM Q, pmMul_zero_right]
  have h2 := congrArg (pmAdd M (pmNeg M (pmMul M P Q))) h1
  rw [pmAdd_zero_right, pmTrim_pmNeg, ← pmAdd_assoc, pmAdd_comm M (pmNeg M (pmMul M P Q)),
      pmAdd_neg_self hM, pmAdd_zero_left, pmTrim_pmMul] at h2
  exact h2

private theorem pmMul_neg_left {M : Nat} (hM : 0 < M) (P Q : PolyMod) :
    pmMul M (pmNeg M P) Q = pmNeg M (pmMul M P Q) := by
  rw [pmMul_comm, pmMul_neg_right hM, pmMul_comm]

private theorem pmMul_sub_right {M : Nat} (hM : 0 < M) (P Q R : PolyMod) :
    pmMul M P (pmSub M Q R) = pmSub M (pmMul M P Q) (pmMul M P R) := by
  unfold pmSub
  rw [pmMul_add_right, pmMul_neg_right hM]

private theorem pmMul_sub_left {M : Nat} (hM : 0 < M) (P Q R : PolyMod) :
    pmMul M (pmSub M P Q) R = pmSub M (pmMul M P R) (pmMul M Q R) := by
  unfold pmSub
  rw [pmMul_add_left, pmMul_neg_left hM]

theorem pmMul_assoc (M : Nat) (P Q R : PolyMod) :
    pmMul M (pmMul M P Q) R = pmMul M P (pmMul M Q R) :=
  pmEq_of_trim_coeff (pmTrim_pmMul M _ R) (pmTrim_pmMul M P _) (fun j => by
    rw [pmCoeff_pmMul, pmCoeff_pmMul, Nat.mod_mod, Nat.mod_mod]
    rw [← natSum_mod M (j + 1) (fun k => pmCoeff (pmMul M P Q) k * pmCoeff R (j - k))]
    rw [← natSum_mod M (j + 1) (fun a => pmCoeff P a * pmCoeff (pmMul M Q R) (j - a))]
    have hL : nSum (j + 1) (fun k => pmCoeff (pmMul M P Q) k * pmCoeff R (j - k) % M) % M =
              nSum (j + 1) (fun k => nSum (j + 1) (fun a => if a ≤ k then pmCoeff P a * pmCoeff Q (k - a) * pmCoeff R (j - k) else 0)) % M := by
      rw [← natSum_mod M (j + 1) (fun k => nSum (j + 1) (fun a => if a ≤ k then pmCoeff P a * pmCoeff Q (k - a) * pmCoeff R (j - k) else 0))]
      apply congrArg (· % M)
      refine natSum_congr (j + 1) _ _ (fun k hk => ?_)
      rw [pmCoeff_pmMul, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← natSum_mul_right]
      apply congrArg (· % M)
      have hsplit : ∀ m, k < m →
          nSum (k + 1) (fun a => pmCoeff P a * pmCoeff Q (k - a) * pmCoeff R (j - k)) =
          nSum m (fun a => if a ≤ k then pmCoeff P a * pmCoeff Q (k - a) * pmCoeff R (j - k) else 0) := by
        intro m; induction m with
        | zero => intro h; exact False.elim (Nat.not_lt_zero _ h)
        | succ r ihr =>
          intro hkr
          change _ = nSum r _ + (if r ≤ k then _ else 0)
          cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hkr) with
          | inr hlt =>
            rw [ite_neg (Nat.not_le_of_gt hlt), Nat.add_zero]
            exact ihr hlt
          | inl heq =>
            subst heq
            rw [ite_pos (Nat.le_refl k)]
            change nSum k _ + _ = nSum k _ + _
            apply congrArg (· + _)
            exact natSum_congr k _ _ (fun a ha => (ite_pos (Nat.le_of_lt ha)).symm)
      exact hsplit (j + 1) hk
    have hR : nSum (j + 1) (fun a => pmCoeff P a * pmCoeff (pmMul M Q R) (j - a) % M) % M =
              nSum (j + 1) (fun a => nSum (j + 1) (fun k => if a ≤ k then pmCoeff P a * pmCoeff Q (k - a) * pmCoeff R (j - k) else 0)) % M := by
      rw [← natSum_mod M (j + 1) (fun a => nSum (j + 1) (fun k => if a ≤ k then pmCoeff P a * pmCoeff Q (k - a) * pmCoeff R (j - k) else 0))]
      apply congrArg (· % M)
      refine natSum_congr (j + 1) _ _ (fun a ha => ?_)
      rw [pmCoeff_pmMul, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← natSum_mul_left]
      apply congrArg (· % M)
      have hale : a ≤ j := Nat.le_of_lt_succ ha
      have hshift : ∀ r,
          nSum r (fun b => pmCoeff P a * (pmCoeff Q b * pmCoeff R (j - a - b))) =
          nSum (a + r) (fun k => if a ≤ k then pmCoeff P a * pmCoeff Q (k - a) * pmCoeff R (j - k) else 0) := by
        intro r; induction r with
        | zero =>
          rw [Nat.add_zero]
          symm
          exact natSum_zero a _ (fun k hk => ite_neg (Nat.not_le_of_gt hk))
        | succ s ihs =>
          rw [Nat.add_succ]
          change nSum s _ + pmCoeff P a * (pmCoeff Q s * pmCoeff R (j - a - s)) =
                 nSum (a + s) _ + (if a ≤ a + s then pmCoeff P a * pmCoeff Q (a + s - a) * pmCoeff R (j - (a + s)) else 0)
          rw [ihs, ite_pos (Nat.le_add_right a s), Nat.add_sub_cancel_left, Nat.sub_sub, Nat.mul_assoc]
      have hja : a + (j - a + 1) = j + 1 := by
        rw [← Nat.add_assoc, Nat.add_sub_of_le hale]
      have hs := hshift (j - a + 1)
      rw [hja] at hs
      exact hs
    rw [hL, hR, natSum_swap])

private theorem pmScale_eq_mul_const (M c : Nat) (P : PolyMod) :
    pmScale M c P = pmMul M [c] P :=
  pmEq_of_trim_coeff (pmTrim_pmScale M c P) (pmTrim_pmMul M [c] P) (fun j => by
    rw [pmCoeff_pmScale, pmCoeff_pmMul, Nat.mod_mod, Nat.mod_mod]
    rw [natSum_single (j + 1) 0 (Nat.zero_lt_succ j) _ (fun i _ hi => by
      cases i with | zero => exact False.elim (hi rfl) | succ _ => exact Nat.zero_mul _)]
    change (c * pmCoeff P j) % M = (c * pmCoeff P (j - 0)) % M
    rw [Nat.sub_zero])

private theorem pmCoeff_pmShift : ∀ (n : Nat) (P : PolyMod) (j : Nat),
    pmCoeff (pmShift n P) j = if j < n then 0 else pmCoeff P (j - n)
  | 0, P, j => by
    rw [ite_neg (Nat.not_lt_zero j), Nat.sub_zero]; rfl
  | k + 1, P, 0 => by
    rw [ite_pos (Nat.zero_lt_succ k)]; rfl
  | k + 1, P, j + 1 => by
    change pmCoeff (pmShift k P) j = if j + 1 < k + 1 then 0 else pmCoeff P (j + 1 - (k + 1))
    rw [pmCoeff_pmShift k P j, Nat.succ_sub_succ]
    cases Nat.lt_or_ge j k with
    | inl hlt => rw [ite_pos hlt, ite_pos (Nat.succ_lt_succ hlt)]
    | inr hge => rw [ite_neg (Nat.not_lt_of_ge hge), ite_neg (Nat.not_lt_of_ge (Nat.succ_le_succ hge))]

/-! ### Degree & monic multiplication + Euclidean division (`pmDivMod_spec`) -/

private theorem pmMul_monic_right_len {M : Nat} (hM : 2 ≤ M) {A B : PolyMod}
    (hAtr : pmTrim M A = A) (hAne : A ≠ []) (hB : pmIsMonic M B) :
    (pmMul M A B).length = A.length + B.length - 1 ∧
    pmLead (pmMul M A B) = pmLead A := by
  have hM0 : 0 < M := Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) hM
  have hAlen : 1 ≤ A.length := by cases A with | nil => exact False.elim (hAne rfl) | cons _ _ => exact Nat.succ_pos _
  have hBlen : 1 ≤ B.length := hB.2.1
  have hleadB : pmCoeff B (B.length - 1) = 1 := hB.2.2.trans (Nat.mod_eq_of_lt hM)
  have hleadA_ne : pmCoeff A (A.length - 1) ≠ 0 := pmTrim_last_ne_zero A hAtr hAne
  have hleadA_lt : pmCoeff A (A.length - 1) < M := pmCoeff_lt_of_trim hM0 hAtr (A.length - 1)
  let top := A.length - 1 + (B.length - 1)
  have htop_eq : top + 1 = A.length + B.length - 1 := by
    cases hA : A.length with
    | zero => rw [hA] at hAlen; cases hAlen
    | succ a =>
      cases hB' : B.length with
      | zero => rw [hB'] at hBlen; cases hBlen
      | succ b =>
        dsimp only [top]; rw [hA, hB', Nat.succ_sub_one, Nat.succ_sub_one]
        rw [Nat.add_succ, Nat.succ_add, Nat.succ_sub_one, Nat.add_assoc, Nat.add_zero]; rfl
  have hzero_above : ∀ j, top + 1 ≤ j → pmCoeff (pmMul M A B) j = 0 := by
    intro j hj
    rw [pmCoeff_pmMul]
    have hz : nSum (j + 1) (fun i => pmCoeff A i * pmCoeff B (j - i)) = 0 := by
      refine natSum_zero (j + 1) _ (fun i _ => ?_)
      cases Nat.lt_or_ge i A.length with
      | inr hge => rw [pmCoeff_ge_len A i hge, Nat.zero_mul]
      | inl hlt =>
        have hile : i ≤ A.length - 1 := Nat.le_sub_one_of_lt hlt
        have hBge : B.length ≤ j - i := by
          have : i + B.length ≤ j := by
            have h1 : i + B.length ≤ (A.length - 1) + B.length := Nat.add_le_add_right hile B.length
            have h2 : (A.length - 1) + B.length = top + 1 := by
              dsimp only [top]
              rw [Nat.add_assoc, Nat.sub_add_cancel hBlen]
            exact Nat.le_trans h1 (h2.symm ▸ hj)
          exact Nat.le_sub_of_add_le' this
        rw [pmCoeff_ge_len B (j - i) hBge, Nat.mul_zero]
    rw [hz, Nat.zero_mod]
  have hcoeff_top : pmCoeff (pmMul M A B) top = pmCoeff A (A.length - 1) := by
    rw [pmCoeff_pmMul]
    rw [natSum_single (top + 1) (A.length - 1) (Nat.lt_succ_of_le (Nat.le_add_right _ _)) _ (fun i hi hne => ?_)]
    · have hsub : top - (A.length - 1) = B.length - 1 := Nat.add_sub_cancel_left (A.length - 1) (B.length - 1)
      rw [hsub, hleadB, Nat.mul_one, Nat.mod_eq_of_lt hleadA_lt]
    · cases Nat.lt_or_ge i (A.length - 1) with
      | inr hge =>
        have hgt : A.length - 1 < i := Nat.lt_of_le_of_ne hge hne.symm
        have hgeA : A.length ≤ i := by
          have h1 : (A.length - 1) + 1 ≤ i := Nat.succ_le_of_lt hgt
          rw [Nat.sub_add_cancel hAlen] at h1
          exact h1
        rw [pmCoeff_ge_len A i hgeA, Nat.zero_mul]
      | inl hlt =>
        have hBge : B.length ≤ top - i := by
          have : i + B.length ≤ top := by
            have h1 : i + 1 ≤ A.length - 1 := hlt
            have h2 : (i + 1) + (B.length - 1) ≤ top := Nat.add_le_add_right h1 (B.length - 1)
            rw [Nat.add_assoc, Nat.add_comm 1 (B.length - 1), Nat.sub_add_cancel hBlen] at h2
            exact h2
          exact Nat.le_sub_of_add_le' this
        rw [pmCoeff_ge_len B (top - i) hBge, Nat.mul_zero]
  have hlen_le : (pmMul M A B).length ≤ top + 1 := by
    rw [← pmTrim_pmMul M A B]
    exact pmTrim_len_le_of_zero_above (pmMul M A B) (top + 1) (fun j hj => by rw [hzero_above j hj, Nat.zero_mod])
  have hlen_ge : top + 1 ≤ (pmMul M A B).length := by
    cases Nat.lt_or_ge (pmMul M A B).length (top + 1) with
    | inr hge => exact hge
    | inl hlt =>
      have h0 : pmCoeff (pmMul M A B) top = 0 := pmCoeff_ge_len _ top (Nat.le_of_lt_succ hlt)
      rw [hcoeff_top] at h0
      exact False.elim (hleadA_ne h0)
  have hlen_eq : (pmMul M A B).length = top + 1 := Nat.le_antisymm hlen_le hlen_ge
  refine ⟨hlen_eq.trans htop_eq, ?_⟩
  unfold pmLead pmDeg
  rw [hlen_eq, Nat.succ_sub_one, hcoeff_top]

private theorem pmMul_monic_monic {M : Nat} (hM : 2 ≤ M) {A B : PolyMod}
    (hA : pmIsMonic M A) (hB : pmIsMonic M B) :
    pmIsMonic M (pmMul M A B) ∧ (pmMul M A B).length = A.length + B.length - 1 := by
  have hAne : A ≠ [] := fun h => by rw [h] at hA; cases hA.2.1
  have ⟨hlen, hlead⟩ := pmMul_monic_right_len hM hA.1 hAne hB
  refine ⟨⟨pmTrim_pmMul M A B, ?_, hlead.trans hA.2.2⟩, hlen⟩
  rw [hlen]
  have hge2 : 2 ≤ A.length + B.length := Nat.add_le_add hA.2.1 hB.2.1
  exact Nat.le_sub_of_add_le hge2

private theorem pmDivMod_spec {M : Nat} (hM : 2 ≤ M) {B : PolyMod}
    (hB : pmIsMonic M B) (hBd : 1 ≤ B.length - 1) :
    ∀ (fuel : Nat) (A : PolyMod), (pmTrim M A).length ≤ fuel + (B.length - 1) →
      let (Q, R) := pmDivModAux M B fuel A
      pmAdd M (pmMul M Q B) R = pmTrim M A ∧ pmTrim M R = R ∧ R.length ≤ B.length - 1 := by
  have hM0 : 0 < M := Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) hM
  have hleadB : pmCoeff B (B.length - 1) = 1 := hB.2.2.trans (Nat.mod_eq_of_lt hM)
  intro fuel
  induction fuel with
  | zero =>
    intro A hlen
    rw [Nat.zero_add] at hlen
    refine ⟨?_, pmTrim_idem M A, hlen⟩
    change pmAdd M [] (pmTrim M A) = pmTrim M A
    exact pmTrim_idem M A
  | succ f ih =>
    intro A hlen
    unfold pmDivModAux
    dsimp only
    let A' := pmTrim M A
    let d := B.length - 1
    cases Nat.lt_or_ge d A'.length with
    | inr hle =>
      rw [ite_pos hle]
      refine ⟨?_, pmTrim_idem M A, hle⟩
      change pmAdd M [] (pmTrim M A) = pmTrim M A
      exact pmTrim_idem M A
    | inl hgt =>
      rw [ite_neg (Nat.not_le_of_gt hgt)]
      let shift := A'.length - 1 - d
      let lc := pmLead A'
      let term := pmShift shift [lc]
      let A1 := pmSub M A' (pmMul M term B)
      have hA'_pos : 1 ≤ A'.length := Nat.le_trans hBd (Nat.le_of_lt hgt)
      have hshift_add : shift + d = A'.length - 1 :=
        Nat.sub_add_cancel (Nat.le_sub_of_add_le hgt)
      have hA1_zero_above : ∀ j, A'.length - 1 ≤ j → pmCoeff A1 j = 0 := by
        intro j hj
        have hsub_c : pmCoeff A1 j = (pmCoeff A' j + (M - pmCoeff (pmMul M term B) j % M) % M) % M :=
          pmCoeff_pmSub M A' (pmMul M term B) j
        rw [hsub_c]
        have hshift_le_j : shift ≤ j :=
          Nat.le_trans (Nat.le_trans (Nat.le_add_right shift d) (Nat.le_of_eq hshift_add)) hj
        have hmul_c : pmCoeff (pmMul M term B) j = (lc * pmCoeff B (j - shift)) % M := by
          rw [pmCoeff_pmMul]
          rw [natSum_single (j + 1) shift (Nat.lt_succ_of_le hshift_le_j) _ (fun i _ hne => ?_)]
          · have ht : pmCoeff term shift = lc := by
              unfold term; rw [pmCoeff_pmShift, ite_neg (Nat.lt_irrefl shift), Nat.sub_self]; rfl
            rw [ht]
          · have ht : pmCoeff term i = 0 := by
              unfold term; rw [pmCoeff_pmShift]
              cases Nat.lt_or_ge i shift with
              | inl hlt => rw [ite_pos hlt]
              | inr hge =>
                rw [ite_neg (Nat.not_lt_of_ge hge)]
                cases hsub : i - shift with
                | zero =>
                  exact False.elim (hne (Nat.le_antisymm (Nat.le_of_sub_eq_zero hsub) hge))
                | succ _ => rfl
            rw [ht, Nat.zero_mul]
        rw [hmul_c, Nat.mod_mod]
        cases Nat.eq_or_lt_of_le hj with
        | inl heq =>
          subst heq
          have hjs : A'.length - 1 - shift = d := by
            rw [← hshift_add, Nat.add_sub_cancel_left]
          rw [hjs, hleadB, Nat.mul_one]
          have hlc : pmCoeff A' (A'.length - 1) = lc := rfl
          rw [hlc]
          exact mod_add_neg_zero hM0
        | inr hlt =>
          have hA'0 : pmCoeff A' j = 0 := by
            apply pmCoeff_ge_len A' j
            have h1 : (A'.length - 1) + 1 ≤ j := Nat.succ_le_of_lt hlt
            rw [Nat.sub_add_cancel hA'_pos] at h1
            exact h1
          have hB0 : pmCoeff B (j - shift) = 0 := by
            apply pmCoeff_ge_len B (j - shift)
            have : shift + B.length ≤ j := by
              have h1 : shift + B.length = A'.length := by
                have hBlen : 1 ≤ B.length := hB.2.1
                have := congrArg (· + 1) hshift_add
                rw [Nat.add_assoc, Nat.sub_add_cancel hBlen, Nat.sub_add_cancel hA'_pos] at this
                exact this
              rw [h1]
              have h2 : (A'.length - 1) + 1 ≤ j := Nat.succ_le_of_lt hlt
              rw [Nat.sub_add_cancel hA'_pos] at h2
              exact h2
            exact Nat.le_sub_of_add_le' this
          rw [hA'0, hB0, Nat.mul_zero, Nat.zero_mod, Nat.sub_zero, Nat.mod_self, Nat.add_zero, Nat.zero_mod]
      have hA1_len : (pmTrim M A1).length ≤ f + d := by
        have hle1 : (pmTrim M A1).length ≤ A'.length - 1 :=
          pmTrim_len_le_of_zero_above A1 (A'.length - 1) (fun j hj => by rw [hA1_zero_above j hj, Nat.zero_mod])
        have hle2 : A'.length - 1 ≤ f + d := by
          have : A'.length ≤ (f + d) + 1 := by rw [Nat.add_right_comm]; exact hlen
          exact Nat.sub_le_of_le_add this
        exact Nat.le_trans hle1 hle2
      have ⟨hrec_eq, hR_tr, hR_len⟩ := ih A1 hA1_len
      refine ⟨?_, hR_tr, hR_len⟩
      have h1 : pmAdd M (pmMul M (pmAdd M term (pmDivModAux M B f A1).1) B) (pmDivModAux M B f A1).2 =
                pmAdd M (pmMul M term B) (pmTrim M A1) := by
        rw [pmMul_add_left, pmAdd_assoc, hrec_eq]
      rw [h1, pmAdd_trim_right]
      unfold A1
      rw [pmAdd_comm, pmAdd_sub_cancel hM0, pmTrim_idem]

private theorem pmDivMod_correct {M : Nat} (hM : 2 ≤ M) {B : PolyMod}
    (hB : pmIsMonic M B) (hBd : 1 ≤ pmDeg B) (A : PolyMod) :
    pmAdd M (pmMul M (pmDiv M A B) B) (pmMod M A B) = pmTrim M A ∧
    pmTrim M (pmMod M A B) = pmMod M A B ∧
    (pmMod M A B).length ≤ pmDeg B :=
  pmDivMod_spec hM hB hBd A.length A (Nat.le_trans (pmTrim_len_le M A) (Nat.le_add_right A.length (B.length - 1)))

theorem pmDvd_iff_exists_mul {M : Nat} (hM : 2 ≤ M) {g f : PolyMod}
    (hg : pmIsMonic M g) (hgd : 1 ≤ pmDeg g) :
    pmDvd M g f ↔ ∃ Q : PolyMod, pmMul M Q g = pmTrim M f := by
  have hM0 : 0 < M := Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) hM
  constructor
  · intro hdvd
    have ⟨heq, _, _⟩ := pmDivMod_correct hM hg hgd f
    rw [hdvd, pmAdd_zero_right, pmTrim_pmMul] at heq
    exact ⟨pmDiv M f g, heq⟩
  · intro ⟨Q, hQ⟩
    have ⟨heq, hRtr, hRlen⟩ := pmDivMod_correct hM hg hgd f
    -- pmMod M f g = pmMul M (Q - pmDiv M f g) g!
    have hdiff : pmMul M (pmSub M Q (pmDiv M f g)) g = pmMod M f g := by
      rw [pmMul_sub_left hM0, hQ, ← heq]
      unfold pmSub
      rw [pmAdd_comm M (pmMul M (pmDiv M f g) g) (pmMod M f g), pmAdd_assoc,
          pmAdd_neg_self hM0, pmAdd_zero_right, hRtr]
    cases hR : pmMod M f g with
    | nil => exact hR
    | cons c cs =>
      have hSne : pmSub M Q (pmDiv M f g) ≠ [] := by
        intro h0
        rw [h0, pmMul_zero_left] at hdiff
        rw [hR] at hdiff; cases hdiff
      have ⟨hlen, _⟩ := pmMul_monic_right_len hM (pmTrim_pmSub M Q (pmDiv M f g)) hSne hg
      rw [hdiff] at hlen
      have hge : g.length ≤ (pmMod M f g).length := by
        rw [hlen]
        have hSpos : 1 ≤ (pmSub M Q (pmDiv M f g)).length := by
          cases hS : pmSub M Q (pmDiv M f g) with
          | nil => exact False.elim (hSne hS)
          | cons _ _ => exact Nat.succ_pos _
        have h1 : 1 + g.length ≤ (pmSub M Q (pmDiv M f g)).length + g.length := Nat.add_le_add_right hSpos g.length
        rw [Nat.add_comm] at h1
        exact Nat.le_sub_of_add_le h1
      have hlt : (pmMod M f g).length < g.length := by
        have h1 : (pmMod M f g).length < (g.length - 1) + 1 := Nat.lt_succ_of_le hRlen
        rw [Nat.sub_add_cancel hg.2.1] at h1
        exact h1
      exact False.elim (Nat.not_lt_of_ge hge hlt)

/-! ### Congruence Modulo `g` (`pmCong`) and Polynomial Power / Evaluation -/

/-- Congruence modulo `g` in `ℤ/Mℤ[t]`: `A ≡ B (mod g)` iff `∃ Q, A - B = Q · g`. -/
def pmCong (M : Nat) (g A B : PolyMod) : Prop :=
  ∃ Q : PolyMod, pmSub M A B = pmMul M Q g

theorem pmCong_refl {M : Nat} (hM : 0 < M) (g A : PolyMod) : pmCong M g A A :=
  ⟨[], pmSub_self hM A⟩

theorem pmCong_symm {M : Nat} (hM : 0 < M) {g A B : PolyMod}
    (h : pmCong M g A B) : pmCong M g B A := by
  obtain ⟨Q, hQ⟩ := h
  refine ⟨pmNeg M Q, ?_⟩
  rw [pmMul_neg_left hM, ← hQ]
  unfold pmSub
  rw [pmNeg_add hM, pmNeg_neg hM, pmAdd_comm, pmAdd_trim_right]

theorem pmCong_trans {M : Nat} (hM : 0 < M) {g A B C : PolyMod}
    (h1 : pmCong M g A B) (h2 : pmCong M g B C) : pmCong M g A C := by
  obtain ⟨Q1, hQ1⟩ := h1
  obtain ⟨Q2, hQ2⟩ := h2
  refine ⟨pmAdd M Q1 Q2, ?_⟩
  rw [pmMul_add_left, ← hQ1, ← hQ2]
  unfold pmSub
  rw [pmAdd_assoc, ← pmAdd_assoc M (pmNeg M B) B (pmNeg M C),
      pmAdd_comm M (pmNeg M B) B, pmAdd_neg_self hM B, pmAdd_zero_left, pmTrim_pmNeg]

theorem pmCong_of_trim_eq {M : Nat} (hM : 0 < M) (g : PolyMod) {A B : PolyMod}
    (h : pmTrim M A = pmTrim M B) : pmCong M g A B :=
  ⟨[], (pmSub_eq_zero_iff hM A B).mpr h⟩

theorem pmCong_add {M : Nat} (hM : 0 < M) {g A1 A2 B1 B2 : PolyMod}
    (hA : pmCong M g A1 A2) (hB : pmCong M g B1 B2) :
    pmCong M g (pmAdd M A1 B1) (pmAdd M A2 B2) := by
  obtain ⟨Q1, hQ1⟩ := hA
  obtain ⟨Q2, hQ2⟩ := hB
  refine ⟨pmAdd M Q1 Q2, ?_⟩
  rw [pmMul_add_left, ← hQ1, ← hQ2]
  unfold pmSub
  rw [pmNeg_add hM, pmAdd_assoc, pmAdd_assoc]
  apply congrArg (pmAdd M A1)
  rw [← pmAdd_assoc M B1 (pmNeg M A2), pmAdd_comm M B1 (pmNeg M A2), pmAdd_assoc]

theorem pmCong_mul {M : Nat} (hM : 0 < M) {g A1 A2 B1 B2 : PolyMod}
    (hA : pmCong M g A1 A2) (hB : pmCong M g B1 B2) :
    pmCong M g (pmMul M A1 B1) (pmMul M A2 B2) := by
  obtain ⟨Q1, hQ1⟩ := hA
  obtain ⟨Q2, hQ2⟩ := hB
  refine ⟨pmAdd M (pmMul M Q1 B1) (pmMul M A2 Q2), ?_⟩
  rw [pmMul_add_left, pmMul_assoc, pmMul_comm M B1 g, ← pmMul_assoc M Q1 g B1, ← hQ1,
      pmMul_assoc M A2 Q2 g, ← hQ2, pmMul_sub_left hM, pmMul_sub_right hM]
  unfold pmSub
  rw [pmAdd_assoc, ← pmAdd_assoc M (pmNeg M (pmMul M A2 B1)),
      pmAdd_comm M (pmNeg M (pmMul M A2 B1)), pmAdd_neg_self hM, pmAdd_zero_left, pmTrim_pmNeg]

theorem pmCong_of_dvd {M : Nat} {F g A B : PolyMod}
    (hDvd : ∃ H : PolyMod, pmMul M H g = F)
    (hC : pmCong M F A B) : pmCong M g A B := by
  obtain ⟨H, hH⟩ := hDvd
  obtain ⟨Q, hQ⟩ := hC
  refine ⟨pmMul M Q H, ?_⟩
  rw [pmMul_assoc, hH, hQ]

private theorem pmCong_mod {M : Nat} (hM : 2 ≤ M) {g : PolyMod}
    (hg : pmIsMonic M g) (hgd : 1 ≤ pmDeg g) (A : PolyMod) :
    pmCong M g A (pmMod M A g) := by
  have hM0 : 0 < M := Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) hM
  have ⟨heq, _, _⟩ := pmDivMod_correct hM hg hgd A
  refine ⟨pmDiv M A g, ?_⟩
  have h1 : pmSub M A (pmMod M A g) = pmSub M (pmTrim M A) (pmMod M A g) := by
    unfold pmSub; rw [pmAdd_trim_left]
  rw [h1, ← heq, pmSub_add_cancel hM0, pmTrim_pmMul]

theorem pmCong_iff_dvd_sub {M : Nat} (hM : 2 ≤ M) {g A B : PolyMod}
    (hg : pmIsMonic M g) (hgd : 1 ≤ pmDeg g) :
    pmCong M g A B ↔ pmDvd M g (pmSub M A B) := by
  rw [pmDvd_iff_exists_mul hM hg hgd, pmTrim_pmSub]
  constructor
  · intro ⟨Q, hQ⟩; exact ⟨Q, hQ.symm⟩
  · intro ⟨Q, hQ⟩; exact ⟨Q, hQ.symm⟩

private theorem pmEq_of_cong_short {M : Nat} (hM : 2 ≤ M) {g A B : PolyMod}
    (hg : pmIsMonic M g) (_hgd : 1 ≤ pmDeg g)
    (hAtr : pmTrim M A = A) (hBtr : pmTrim M B = B)
    (hAlen : A.length ≤ pmDeg g) (hBlen : B.length ≤ pmDeg g)
    (hc : pmCong M g A B) : A = B := by
  have hM0 : 0 < M := Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) hM
  obtain ⟨Q, hQ⟩ := hc
  cases hSub : pmSub M A B with
  | nil =>
    have htr := (pmSub_eq_zero_iff hM0 A B).mp hSub
    rw [hAtr, hBtr] at htr
    exact htr
  | cons _ _ =>
    rw [hSub] at hQ
    have hQne : pmTrim M Q ≠ [] := by
      intro h0
      rw [← pmMul_trim_left, h0, pmMul_zero_left] at hQ
      cases hQ
    have hSubLen : (pmSub M A B).length ≤ pmDeg g := by
      rw [← pmTrim_pmSub M A B]
      refine pmTrim_len_le_of_zero_above (pmSub M A B) (pmDeg g) (fun j hj => ?_)
      rw [pmCoeff_pmSub, pmCoeff_ge_len A j (Nat.le_trans hAlen hj),
          pmCoeff_ge_len B j (Nat.le_trans hBlen hj), Nat.zero_mod, Nat.sub_zero,
          Nat.mod_self, Nat.add_zero, Nat.zero_mod, Nat.zero_mod]
    have ⟨hlen, _⟩ := pmMul_monic_right_len hM (pmTrim_idem M Q) hQne hg
    rw [pmMul_trim_left, ← hQ, ← hSub] at hlen
    have hge : g.length ≤ (pmSub M A B).length := by
      rw [hlen]
      have hQpos : 1 ≤ (pmTrim M Q).length := by
        cases hQt : pmTrim M Q with
        | nil => exact False.elim (hQne hQt)
        | cons _ _ => exact Nat.succ_pos _
      have h1 : g.length + 1 ≤ (pmTrim M Q).length + g.length := by
        rw [Nat.add_comm g.length 1]; exact Nat.add_le_add_right hQpos g.length
      exact Nat.le_sub_of_add_le h1
    have hlt : (pmSub M A B).length < g.length := by
      have h1 : (pmSub M A B).length < (g.length - 1) + 1 := Nat.lt_succ_of_le hSubLen
      rw [Nat.sub_add_cancel hg.2.1] at h1
      exact h1
    exact False.elim (Nat.not_lt_of_ge hge hlt)

/-! ### Polynomial Power `pmPow`, Indeterminate `pmT`, Evaluation & Freshman's Dream -/

/-- The indeterminate `t` in `ℤ/Mℤ[t]`. -/
def pmT : PolyMod := [0, 1]

/-- Polynomial power `A^n` in `ℤ/Mℤ[t]`. -/
def pmPow (M : Nat) (A : PolyMod) : Nat → PolyMod
  | 0 => [1]
  | n + 1 => pmMul M (pmPow M A n) A

/-- Substitute polynomial `B` into polynomial `A` over `ℤ/Mℤ[t]`: computes `A(B)`. -/
def pmEvalPoly (M : Nat) : PolyMod → PolyMod → PolyMod
  | [], _ => []
  | c :: cs, B => pmAdd M [c % M] (pmMul M B (pmEvalPoly M cs B))

/-- Evaluate polynomial `P` at a scalar `a : Nat` modulo `M`: computes `P(a) mod M`. -/
def pmEvalNat (M : Nat) : PolyMod → Nat → Nat
  | [], _ => 0
  | c :: cs, a => (c + a * pmEvalNat M cs a) % M

private theorem pmTrim_one {M : Nat} (hM : 2 ≤ M) : pmTrim M [1] = [1] := by
  rw [pmTrim_cons]
  change (match 1 % M with | 0 => [] | r + 1 => [r + 1]) = [1]
  rw [Nat.mod_eq_of_lt hM]

private theorem pmTrim_pmT {M : Nat} (hM : 2 ≤ M) : pmTrim M pmT = pmT := by
  unfold pmT
  rw [pmTrim_cons, pmTrim_one hM, Nat.zero_mod]

private theorem pmTrim_pmPow {M : Nat} (hM : 2 ≤ M) (A : PolyMod) : ∀ n, pmTrim M (pmPow M A n) = pmPow M A n
  | 0 => pmTrim_one hM
  | n + 1 => pmTrim_pmMul M (pmPow M A n) A

private theorem pmPow_add {M : Nat} (hM : 2 ≤ M) (A : PolyMod) (m n : Nat) :
    pmPow M A (m + n) = pmMul M (pmPow M A m) (pmPow M A n) := by
  induction n with
  | zero =>
    rw [Nat.add_zero]
    change pmPow M A m = pmMul M (pmPow M A m) [1]
    rw [pmMul_one_right, pmTrim_pmPow hM]
  | succ k ih =>
    rw [Nat.add_succ]
    change pmMul M (pmPow M A (m + k)) A = pmMul M (pmPow M A m) (pmMul M (pmPow M A k) A)
    rw [ih, pmMul_assoc]

private theorem pmPow_mul {M : Nat} (hM : 2 ≤ M) (A : PolyMod) (m n : Nat) :
    pmPow M A (m * n) = pmPow M (pmPow M A m) n := by
  induction n with
  | zero => rw [Nat.mul_zero]; rfl
  | succ k ih =>
    rw [Nat.mul_succ, pmPow_add hM, ih]; rfl

private theorem pmPow_mul_base {M : Nat} (hM : 2 ≤ M) (A B : PolyMod) (n : Nat) :
    pmPow M (pmMul M A B) n = pmMul M (pmPow M A n) (pmPow M B n) := by
  induction n with
  | zero =>
    change [1] = pmMul M [1] [1]
    rw [pmMul_one_left, pmTrim_one hM]
  | succ k ih =>
    change pmMul M (pmPow M (pmMul M A B) k) (pmMul M A B) =
           pmMul M (pmMul M (pmPow M A k) A) (pmMul M (pmPow M B k) B)
    rw [ih, pmMul_assoc, pmMul_assoc]
    apply congrArg (pmMul M (pmPow M A k))
    rw [← pmMul_assoc M (pmPow M B k) A B, pmMul_comm M (pmPow M B k) A, pmMul_assoc]

private theorem pmPow_one {M : Nat} (A : PolyMod) : pmPow M A 1 = pmTrim M A := by
  change pmMul M [1] A = pmTrim M A
  exact pmMul_one_left M A

private theorem pmPow_zero_base {M : Nat} {n : Nat} (hn : 1 ≤ n) : pmPow M [] n = [] := by
  cases n with
  | zero => cases hn
  | succ k => exact pmMul_zero_right M (pmPow M [] k)

private theorem pmPow_trim {M : Nat} (hM : 2 ≤ M) (A : PolyMod) : ∀ n,
    pmPow M (pmTrim M A) n = pmPow M A n
  | 0 => rfl
  | n + 1 => by
    change pmMul M (pmPow M (pmTrim M A) n) (pmTrim M A) = pmMul M (pmPow M A n) A
    rw [pmPow_trim hM A n, pmMul_trim_right]

private theorem pmCong_pow {M : Nat} (hM : 0 < M) {g A B : PolyMod}
    (h : pmCong M g A B) : ∀ n, pmCong M g (pmPow M A n) (pmPow M B n)
  | 0 => pmCong_refl hM g [1]
  | n + 1 => pmCong_mul hM (pmCong_pow hM h n) h

private theorem pmCoeff_pmPow_pmT {M : Nat} (hM : 2 ≤ M) : ∀ (n j : Nat),
    pmCoeff (pmPow M pmT n) j = if j = n then 1 else 0
  | 0, 0 => rfl
  | 0, j + 1 => (ite_neg (Nat.succ_ne_zero j)).symm
  | n + 1, j => by
    change pmCoeff (pmMul M (pmPow M pmT n) [0, 1]) j = if j = n + 1 then 1 else 0
    rw [pmCoeff_pmMul]
    cases j with
    | zero =>
      rw [ite_neg (Nat.ne_of_lt (Nat.zero_lt_succ n))]
      change (0 + pmCoeff (pmPow M pmT n) 0 * 0) % M = 0
      rw [Nat.mul_zero, Nat.add_zero, Nat.zero_mod]
    | succ j' =>
      have hsingle : nSum (j' + 2) (fun i => pmCoeff (pmPow M pmT n) i * pmCoeff [0, 1] (j' + 1 - i)) =
                     pmCoeff (pmPow M pmT n) j' * 1 := by
        rw [natSum_single (j' + 2) j' (Nat.lt_succ_of_lt (Nat.lt_succ_self j')) _ (fun i hi hne => ?_)]
        · rw [Nat.add_sub_cancel_left]; rfl
        · cases Nat.lt_or_ge i j' with
          | inl hlt =>
            have hge2 : 2 ≤ j' + 1 - i := by
              have : i + 2 ≤ j' + 1 := Nat.succ_le_succ hlt
              exact Nat.le_sub_of_add_le' this
            rw [pmCoeff_ge_len [0, 1] (j' + 1 - i) hge2, Nat.mul_zero]
          | inr hge =>
            have hgt : j' < i := Nat.lt_of_le_of_ne hge hne.symm
            have hEq : i = j' + 1 := Nat.le_antisymm (Nat.le_of_lt_succ hi) hgt
            rw [hEq, Nat.sub_self]; exact Nat.mul_zero _
      rw [hsingle, Nat.mul_one, pmCoeff_pmPow_pmT hM n j']
      cases Nat.decEq j' n with
      | isTrue heq =>
        subst heq
        rw [ite_pos rfl, ite_pos rfl, Nat.mod_eq_of_lt hM]
      | isFalse hne =>
        have hne' : j' + 1 ≠ n + 1 := fun h => hne (Nat.succ.inj h)
        rw [ite_neg hne, ite_neg hne', Nat.zero_mod]

/-- Binomial coefficient `C(n, k)` (pure structural recursion, zero axioms). -/
private def natChoose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => natChoose n k + natChoose n (k + 1)

private theorem natChoose_self : ∀ n, natChoose n n = 1
  | 0 => rfl
  | n + 1 => by
    have hgt : ∀ m r, m < r → natChoose m r = 0 := by
      intro m; induction m with
      | zero => intro r hr; cases r with | zero => cases hr | succ _ => rfl
      | succ m' ih =>
        intro r hr
        cases r with
        | zero => cases hr
        | succ r' =>
          have hlt := Nat.lt_of_succ_lt_succ hr
          change natChoose m' r' + natChoose m' (r' + 1) = 0
          rw [ih r' hlt, ih (r' + 1) (Nat.lt_succ_of_lt hlt)]
    change natChoose n n + natChoose n (n + 1) = 1
    rw [natChoose_self n, hgt n (n + 1) (Nat.lt_succ_self n)]

private theorem natChoose_zero : ∀ n, natChoose n 0 = 1
  | 0 => rfl
  | _ + 1 => rfl

private theorem natChoose_absorb : ∀ n k, (k + 1) * natChoose (n + 1) (k + 1) = (n + 1) * natChoose n k
  | 0, 0 => rfl
  | 0, k + 1 => by
    change (k + 2) * (0 + 0) = 1 * 0
    rw [Nat.add_zero, Nat.mul_zero, Nat.mul_zero]
  | n + 1, 0 => by
    change 1 * (1 + natChoose (n + 1) 1) = (n + 2) * 1
    rw [Nat.one_mul, Nat.mul_one]
    have ih := natChoose_absorb n 0
    rw [Nat.one_mul, natChoose_zero n, Nat.mul_one] at ih
    rw [ih, Nat.add_comm]
  | n + 1, k + 1 => by
    change (k + 2) * (natChoose (n + 1) (k + 1) + natChoose (n + 1) (k + 2)) =
           (n + 2) * (natChoose n k + natChoose n (k + 1))
    rw [Nat.mul_add, natChoose_absorb n (k + 1)]
    have h1 : (k + 2) * natChoose (n + 1) (k + 1) = (k + 1) * natChoose (n + 1) (k + 1) + natChoose (n + 1) (k + 1) := by
      rw [Nat.succ_mul]
    rw [h1, natChoose_absorb n k]
    have hC : natChoose (n + 1) (k + 1) = natChoose n k + natChoose n (k + 1) := rfl
    rw [hC]
    have hL : (n + 1) * natChoose n k + (natChoose n k + natChoose n (k + 1)) + (n + 1) * natChoose n (k + 1) =
              (n + 1) * (natChoose n k + natChoose n (k + 1)) + (natChoose n k + natChoose n (k + 1)) := by
      rw [Nat.mul_add, Nat.add_right_comm ((n + 1) * natChoose n k)]
    rw [hL, ← Nat.succ_mul]

private theorem prime_dvd_natChoose {q k : Nat} (hq : IsPrimeNat q) (hk1 : 1 ≤ k) (hkq : k < q) :
    q ∣ natChoose q k := by
  cases q with
  | zero => cases hq.1
  | succ q' =>
    cases k with
    | zero => cases hk1
    | succ k' =>
      have habs := natChoose_absorb q' k'
      have hdvd : (q' + 1) ∣ (k' + 1) * natChoose (q' + 1) (k' + 1) := ⟨natChoose q' k', habs⟩
      cases prime_dvd_mul hq hdvd with
      | inr h => exact h
      | inl hk_dvd =>
        obtain ⟨m, hm⟩ := hk_dvd
        cases m with
        | zero => rw [Nat.mul_zero] at hm; cases hm
        | succ m' =>
          have hge : q' + 1 ≤ k' + 1 := by
            rw [hm]; exact Nat.le_mul_of_pos_right (q' + 1) (Nat.succ_pos m')
          exact False.elim (Nat.not_lt_of_ge hge hkq)

/-- Finite sum of `PolyMod`s over `0..n-1`. -/
private def pmSum (M : Nat) : Nat → (Nat → PolyMod) → PolyMod
  | 0, _ => []
  | n + 1, f => pmAdd M (pmSum M n f) (f n)

private theorem pmTrim_pmSum (M : Nat) : ∀ n f, pmTrim M (pmSum M n f) = pmSum M n f
  | 0, _ => rfl
  | n + 1, f => pmTrim_pmAdd M (pmSum M n f) (f n)

private theorem pmSum_congr (M : Nat) : ∀ (n : Nat) (f g : Nat → PolyMod),
    (∀ i, i < n → f i = g i) → pmSum M n f = pmSum M n g
  | 0, _, _, _ => rfl
  | n + 1, f, g, h => by
    change pmAdd M (pmSum M n f) (f n) = pmAdd M (pmSum M n g) (g n)
    rw [pmSum_congr M n f g (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n)]

private theorem pmSum_add (M : Nat) : ∀ (n : Nat) (f g : Nat → PolyMod),
    pmSum M n (fun i => pmAdd M (f i) (g i)) = pmAdd M (pmSum M n f) (pmSum M n g)
  | 0, _, _ => rfl
  | n + 1, f, g => by
    change pmAdd M (pmSum M n (fun i => pmAdd M (f i) (g i))) (pmAdd M (f n) (g n)) =
           pmAdd M (pmAdd M (pmSum M n f) (f n)) (pmAdd M (pmSum M n g) (g n))
    rw [pmSum_add M n f g, pmAdd_assoc, pmAdd_assoc]
    apply congrArg (pmAdd M (pmSum M n f))
    rw [← pmAdd_assoc M (pmSum M n g), pmAdd_comm M (pmSum M n g) (f n), pmAdd_assoc]

private theorem pmSum_mul_right (M : Nat) (R : PolyMod) : ∀ (n : Nat) (f : Nat → PolyMod),
    pmMul M (pmSum M n f) R = pmSum M n (fun i => pmMul M (f i) R)
  | 0, _ => rfl
  | n + 1, f => by
    change pmMul M (pmAdd M (pmSum M n f) (f n)) R = pmAdd M (pmSum M n (fun i => pmMul M (f i) R)) (pmMul M (f n) R)
    rw [pmMul_add_left, pmSum_mul_right M R n f]

private theorem pmSum_zero (M : Nat) : ∀ (n : Nat) (f : Nat → PolyMod),
    (∀ i, i < n → f i = []) → pmSum M n f = []
  | 0, _, _ => rfl
  | n + 1, f, h => by
    change pmAdd M (pmSum M n f) (f n) = []
    rw [pmSum_zero M n f (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n)]
    rfl

private theorem pmSum_succ_first (M : Nat) : ∀ (n : Nat) (f : Nat → PolyMod),
    pmSum M (n + 1) f = pmAdd M (f 0) (pmSum M n (fun i => f (i + 1)))
  | 0, f => by
    change pmAdd M [] (f 0) = pmAdd M (f 0) []
    rw [pmAdd_zero_left, pmAdd_zero_right]
  | n + 1, f => by
    change pmAdd M (pmSum M (n + 1) f) (f (n + 1)) = pmAdd M (f 0) (pmAdd M (pmSum M n (fun i => f (i + 1))) (f (n + 1)))
    rw [pmSum_succ_first M n f, pmAdd_assoc]

private theorem pmScale_add_left (M c1 c2 : Nat) (P : PolyMod) :
    pmScale M (c1 + c2) P = pmAdd M (pmScale M c1 P) (pmScale M c2 P) :=
  pmEq_of_trim_coeff (pmTrim_pmScale M _ P) (pmTrim_pmAdd M _ _) (fun j => by
    rw [pmCoeff_pmScale, pmCoeff_pmAdd, pmCoeff_pmScale, pmCoeff_pmScale, Nat.mod_mod, Nat.mod_mod]
    rw [Nat.add_mod, Nat.mod_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_mul])

private theorem pmScale_mul_right (M c : Nat) (P Q : PolyMod) :
    pmMul M (pmScale M c P) Q = pmScale M c (pmMul M P Q) := by
  rw [pmScale_eq_mul_const, pmScale_eq_mul_const, pmMul_assoc]

private theorem pmScale_zero_of_dvd {M c : Nat} (h : M ∣ c) (P : PolyMod) :
    pmScale M c P = [] :=
  pmEq_of_trim_coeff (pmTrim_pmScale M c P) rfl (fun j => by
    rw [pmCoeff_pmScale, Nat.mod_mod]
    obtain ⟨m, hm⟩ := h
    rw [hm, Nat.mul_assoc, Nat.mul_mod_right]
    exact (Nat.zero_mod M).symm)

/-- Binomial theorem in `ℤ/Mℤ[t]`. -/
private theorem pmPow_add_binomial {M : Nat} (hM : 2 ≤ M) (A B : PolyMod) : ∀ n : Nat,
    pmPow M (pmAdd M A B) n =
      pmSum M (n + 1) (fun k => pmScale M (natChoose n k) (pmMul M (pmPow M A k) (pmPow M B (n - k))))
  | 0 => by
    change [1] = pmAdd M [] (pmScale M 1 (pmMul M [1] [1]))
    rw [pmAdd_zero_left, pmTrim_pmScale, pmScale_eq_mul_const, pmMul_one_left, pmMul_one_left, pmTrim_one hM]
    exact (pmTrim_one hM).symm
  | n + 1 => by
    change pmMul M (pmPow M (pmAdd M A B) n) (pmAdd M A B) = _
    rw [pmPow_add_binomial hM A B n, pmMul_add_right, pmSum_mul_right, pmSum_mul_right]
    have hA : pmSum M (n + 1) (fun k => pmMul M (pmScale M (natChoose n k) (pmMul M (pmPow M A k) (pmPow M B (n - k)))) A) =
              pmAdd M (pmSum M n (fun k => pmScale M (natChoose n k) (pmMul M (pmPow M A (k + 1)) (pmPow M B (n - k)))))
                      (pmScale M 1 (pmMul M (pmPow M A (n + 1)) [1])) := by
      have hlast : pmMul M (pmScale M (natChoose n n) (pmMul M (pmPow M A n) (pmPow M B (n - n)))) A =
                   pmScale M 1 (pmMul M (pmPow M A (n + 1)) [1]) := by
        rw [natChoose_self, Nat.sub_self, pmScale_mul_right]
        change pmScale M 1 (pmMul M (pmMul M (pmPow M A n) [1]) A) = pmScale M 1 (pmMul M (pmPow M A (n + 1)) [1])
        rw [pmMul_one_right, pmTrim_pmPow hM, pmMul_one_right, pmTrim_pmPow hM]; rfl
      change pmAdd M (pmSum M n (fun k => pmMul M (pmScale M (natChoose n k) (pmMul M (pmPow M A k) (pmPow M B (n - k)))) A))
                     (pmMul M (pmScale M (natChoose n n) (pmMul M (pmPow M A n) (pmPow M B (n - n)))) A) = _
      rw [hlast]
      apply congrArg (pmAdd M · _)
      refine pmSum_congr M n _ _ (fun k _ => ?_)
      rw [pmScale_mul_right, pmMul_assoc, pmMul_comm M (pmPow M B (n - k)) A, ← pmMul_assoc]; rfl
    have hB : pmSum M (n + 1) (fun k => pmMul M (pmScale M (natChoose n k) (pmMul M (pmPow M A k) (pmPow M B (n - k)))) B) =
              pmAdd M (pmScale M 1 (pmMul M [1] (pmPow M B (n + 1))))
                      (pmSum M n (fun k => pmScale M (natChoose n (k + 1)) (pmMul M (pmPow M A (k + 1)) (pmPow M B (n - k))))) := by
      rw [pmSum_succ_first M n]
      have hfirst : pmMul M (pmScale M (natChoose n 0) (pmMul M (pmPow M A 0) (pmPow M B (n - 0)))) B =
                    pmScale M 1 (pmMul M [1] (pmPow M B (n + 1))) := by
        rw [natChoose_zero n, Nat.sub_zero, pmScale_mul_right, pmMul_assoc]; rfl
      rw [hfirst]
      apply congrArg (pmAdd M _)
      refine pmSum_congr M n _ _ (fun k hk => ?_)
      have hsub : n - (k + 1) + 1 = n - k := by
        have hle : 1 ≤ n - k := Nat.le_sub_of_add_le' (Nat.succ_le_of_lt hk)
        rw [← Nat.sub_sub, Nat.sub_add_cancel hle]
      rw [pmScale_mul_right, pmMul_assoc]
      change pmScale M (natChoose n (k + 1)) (pmMul M (pmPow M A (k + 1)) (pmPow M B (n - (k + 1) + 1))) = _
      rw [hsub]
    rw [hA, hB]
    rw [pmSum_succ_first M (n + 1)]
    have hR0 : pmScale M (natChoose (n + 1) 0) (pmMul M (pmPow M A 0) (pmPow M B (n + 1 - 0))) =
               pmScale M 1 (pmMul M [1] (pmPow M B (n + 1))) := rfl
    have hRlast : pmSum M (n + 1) (fun i => pmScale M (natChoose (n + 1) (i + 1)) (pmMul M (pmPow M A (i + 1)) (pmPow M B (n + 1 - (i + 1))))) =
                  pmAdd M (pmSum M n (fun k => pmScale M (natChoose (n + 1) (k + 1)) (pmMul M (pmPow M A (k + 1)) (pmPow M B (n - k)))))
                          (pmScale M 1 (pmMul M (pmPow M A (n + 1)) [1])) := by
      change pmAdd M (pmSum M n (fun i => pmScale M (natChoose (n + 1) (i + 1)) (pmMul M (pmPow M A (i + 1)) (pmPow M B (n + 1 - (i + 1))))))
                     (pmScale M (natChoose (n + 1) (n + 1)) (pmMul M (pmPow M A (n + 1)) (pmPow M B (n + 1 - (n + 1))))) = _
      rw [natChoose_self, Nat.sub_self]
      apply congrArg (pmAdd M · _)
      refine pmSum_congr M n _ _ (fun k _ => by rw [Nat.succ_sub_succ])
    rw [hR0, hRlast]
    have hmid : pmSum M n (fun k => pmScale M (natChoose (n + 1) (k + 1)) (pmMul M (pmPow M A (k + 1)) (pmPow M B (n - k)))) =
                pmAdd M (pmSum M n (fun k => pmScale M (natChoose n k) (pmMul M (pmPow M A (k + 1)) (pmPow M B (n - k)))))
                        (pmSum M n (fun k => pmScale M (natChoose n (k + 1)) (pmMul M (pmPow M A (k + 1)) (pmPow M B (n - k))))) := by
      rw [← pmSum_add]
      refine pmSum_congr M n _ _ (fun k _ => pmScale_add_left M (natChoose n k) (natChoose n (k + 1)) _)
    rw [hmid]
    rw [pmAdd_comm M (pmAdd M _ _) (pmAdd M _ _), pmAdd_assoc]
    apply congrArg (pmAdd M _)
    rw [pmAdd_comm M _ (pmAdd M _ _), pmAdd_assoc, pmAdd_comm M (pmScale M 1 _) _, ← pmAdd_assoc]

/-- **Freshman's Dream in `𝔽_q[t]` (`q` prime):** `(A + B)^q = A^q + B^q`. -/
theorem pmPow_add_prime {q : Nat} (hq : IsPrimeNat q) (A B : PolyMod) :
    pmPow q (pmAdd q A B) q = pmAdd q (pmPow q A q) (pmPow q B q) := by
  have hq2 : 2 ≤ q := hq.1
  rw [pmPow_add_binomial hq2 A B q]
  cases hq_eq : q with
  | zero => rw [hq_eq] at hq2; cases hq2
  | succ q' =>
    rw [← hq_eq]
    change pmAdd q (pmSum q q (fun k => pmScale q (natChoose q k) (pmMul q (pmPow q A k) (pmPow q B (q - k)))))
                   (pmScale q (natChoose q q) (pmMul q (pmPow q A q) (pmPow q B (q - q)))) = _
    rw [natChoose_self, Nat.sub_self]
    change pmAdd q (pmSum q q (fun k => pmScale q (natChoose q k) (pmMul q (pmPow q A k) (pmPow q B (q - k)))))
                   (pmScale q 1 (pmMul q (pmPow q A q) [1])) = _
    rw [pmMul_one_right, pmTrim_pmPow hq2, pmScale_eq_mul_const, pmMul_one_left, pmTrim_pmPow hq2]
    rw [hq_eq, pmSum_succ_first (q' + 1) q']
    rw [← hq_eq]
    have hmid0 : pmSum q q' (fun i => pmScale q (natChoose q (i + 1)) (pmMul q (pmPow q A (i + 1)) (pmPow q B (q - (i + 1))))) = [] := by
      refine pmSum_zero q q' _ (fun i hi => ?_)
      have hlt : i + 1 < q := by rw [hq_eq]; exact Nat.succ_lt_succ hi
      exact pmScale_zero_of_dvd (prime_dvd_natChoose hq (Nat.succ_pos i) hlt) _
    rw [hmid0, pmAdd_zero_right, natChoose_zero q, Nat.sub_zero]
    change pmAdd q (pmTrim q (pmScale q 1 (pmMul q [1] (pmPow q B q)))) (pmPow q A q) = _
    rw [pmTrim_pmScale, pmScale_eq_mul_const, pmMul_one_left, pmMul_one_left, pmTrim_pmPow hq2, pmAdd_comm, pmAdd_trim_right]

/-- **Fermat's Little Theorem in `𝔽_q` (`q` prime):** `c^q ≡ c (mod q)`. -/
theorem fermat_little_mod_prime {q : Nat} (hq : IsPrimeNat q) (c : Nat) :
    (c ^ q) % q = c % q := by
  have hq2 : 2 ≤ q := hq.1
  have hpoly : ∀ n : Nat, pmPow q [n] q = pmTrim q [n] := by
    intro n; induction n with
    | zero =>
      have h0 : pmTrim q [0] = [] := by
        rw [pmTrim_cons]
        change (match 0 % q with | 0 => [] | r + 1 => [r + 1]) = []
        rw [Nat.zero_mod]
      rw [← pmPow_trim hq2 [0] q, h0]
      exact pmPow_zero_base (Nat.le_trans (by decide : 1 ≤ 2) hq2)
    | succ k ih =>
      have hadd : pmTrim q [k + 1] = pmAdd q [k] [1] :=
        pmEq_of_trim_coeff (pmTrim_idem q [k + 1]) (pmTrim_pmAdd q [k] [1]) (fun j => by
          rw [pmCoeff_pmTrim, pmCoeff_pmAdd, Nat.mod_mod, Nat.mod_mod]
          cases j with | zero => rfl | succ _ => rfl)
      rw [← pmPow_trim hq2 [k + 1] q, hadd, pmPow_add_prime hq, ih]
      have h1 : pmPow q [1] q = [1] := by
        have hpow1 : ∀ m, pmPow q [1] m = [1] := by
          intro m; induction m with
          | zero => rfl
          | succ r ihr =>
            change pmMul q (pmPow q [1] r) [1] = [1]
            rw [ihr, pmMul_one_right, pmTrim_one hq2]
        exact hpow1 q
      rw [h1, pmAdd_trim_left]
  have hpow_const : ∀ n k, pmCoeff (pmPow q [n] k) 0 = (n ^ k) % q := by
    intro n k; induction k with
    | zero => exact (Nat.mod_eq_of_lt hq2).symm
    | succ m ihm =>
      change pmCoeff (pmMul q (pmPow q [n] m) [n]) 0 = (n ^ m * n) % q
      rw [pmCoeff_pmMul]
      change (0 + pmCoeff (pmPow q [n] m) 0 * n) % q = (n ^ m * n) % q
      rw [Nat.zero_add, ihm, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
  have h0 := congrArg (fun P => pmCoeff P 0) (hpoly c)
  rw [hpow_const c q, pmCoeff_pmTrim] at h0
  exact h0

private theorem pmEvalPoly_trim (M : Nat) (A B : PolyMod) :
    pmTrim M (pmEvalPoly M A B) = pmEvalPoly M A B := by
  cases A with
  | nil => rfl
  | cons _ _ => exact pmTrim_pmAdd M _ _

private theorem pmEvalPoly_t {M : Nat} (hM : 2 ≤ M) : ∀ A : PolyMod,
    pmEvalPoly M A pmT = pmTrim M A
  | [] => rfl
  | c :: cs => by
    change pmAdd M [c % M] (pmMul M [0, 1] (pmEvalPoly M cs pmT)) = pmTrim M (c :: cs)
    rw [pmEvalPoly_t hM cs]
    refine pmEq_of_trim_coeff (pmTrim_pmAdd M _ _) (pmTrim_idem M _) (fun j => ?_)
    rw [pmCoeff_pmAdd, pmCoeff_pmMul, pmCoeff_pmTrim, Nat.mod_mod, Nat.mod_mod]
    cases j with
    | zero =>
      change (c % M + (0 + 0 * pmCoeff (pmTrim M cs) 0) % M) % M = c % M
      rw [Nat.zero_mul, Nat.add_zero, Nat.zero_mod, Nat.add_zero, Nat.mod_mod]
    | succ j' =>
      change (0 + nSum (j' + 2) (fun i => pmCoeff [0, 1] i * pmCoeff (pmTrim M cs) (j' + 1 - i)) % M) % M = pmCoeff cs j' % M
      rw [Nat.zero_add, Nat.mod_mod]
      rw [natSum_single (j' + 2) 1 (Nat.succ_lt_succ (Nat.zero_lt_succ j')) _ (fun i _ hne => ?_)]
      · change (1 * pmCoeff (pmTrim M cs) j') % M = pmCoeff cs j' % M
        rw [Nat.one_mul, pmCoeff_pmTrim, Nat.mod_mod]
      · cases i with
        | zero => exact Nat.zero_mul _
        | succ i' =>
          cases i' with
          | zero => exact False.elim (hne rfl)
          | succ _ => exact Nat.zero_mul _

private theorem pmEvalPoly_cong {M : Nat} (hM : 0 < M) {g B1 B2 : PolyMod}
    (hB : pmCong M g B1 B2) : ∀ A : PolyMod,
    pmCong M g (pmEvalPoly M A B1) (pmEvalPoly M A B2)
  | [] => pmCong_refl hM g []
  | c :: cs =>
    pmCong_add hM (pmCong_refl hM g [c % M]) (pmCong_mul hM hB (pmEvalPoly_cong hM hB cs))

private theorem pmEvalPoly_frob_one {q : Nat} (hq : IsPrimeNat q) (B : PolyMod) : ∀ A : PolyMod,
    pmPow q (pmEvalPoly q A B) q = pmEvalPoly q A (pmPow q B q)
  | [] => pmPow_zero_base (Nat.le_trans (by decide : 1 ≤ 2) hq.1)
  | c :: cs => by
    have hq2 := hq.1
    change pmPow q (pmAdd q [c % q] (pmMul q B (pmEvalPoly q cs B))) q =
           pmAdd q [c % q] (pmMul q (pmPow q B q) (pmEvalPoly q cs (pmPow q B q)))
    rw [pmPow_add_prime hq, pmPow_mul_base hq2, pmEvalPoly_frob_one hq B cs]
    have hc : pmPow q [c % q] q = pmTrim q [c % q] := by
      have hpow_c : ∀ k, pmPow q [c % q] k = pmTrim q [(c % q) ^ k] := by
        intro k; induction k with
        | zero => exact (pmTrim_one hq2).symm
        | succ m ihm =>
          change pmMul q (pmPow q [c % q] m) [c % q] = pmTrim q [(c % q) ^ m * (c % q)]
          rw [ihm, pmMul_trim_left]
          refine pmEq_of_trim_coeff (pmTrim_pmMul q _ _) (pmTrim_idem q _) (fun j => ?_)
          rw [pmCoeff_pmMul, pmCoeff_pmTrim, Nat.mod_mod, Nat.mod_mod]
          cases j with
          | zero =>
            change (0 + (c % q) ^ m * (c % q)) % q = ((c % q) ^ m * (c % q)) % q
            rw [Nat.zero_add]
          | succ j' =>
            have hz : nSum (j' + 2) (fun i => pmCoeff [(c % q) ^ m] i * pmCoeff [c % q] (j' + 1 - i)) = 0 :=
              natSum_zero (j' + 2) _ (fun i _ => by
                cases i with
                | zero => rw [Nat.sub_zero]; exact Nat.mul_zero _
                | succ _ => exact Nat.zero_mul _)
            rw [hz, Nat.zero_mod]; rfl
      rw [hpow_c q]
      refine pmTrim_eq_of_coeff _ _ (fun j => ?_)
      cases j with
      | zero => exact fermat_little_mod_prime hq (c % q)
      | succ _ => rfl
    rw [hc, pmAdd_trim_left]

private theorem pmEvalPoly_frob_pow {q : Nat} (hq : IsPrimeNat q) (A B : PolyMod) : ∀ e : Nat,
    pmPow q (pmEvalPoly q A B) (q ^ e) = pmEvalPoly q A (pmPow q B (q ^ e))
  | 0 => by
    rw [Nat.pow_zero, pmPow_one, pmPow_one, pmEvalPoly_trim]
    -- pmEvalPoly q A (pmTrim q B) = pmEvalPoly q A B
    induction A with
    | nil => rfl
    | cons c cs ih =>
      change pmAdd q [c % q] (pmMul q B (pmEvalPoly q cs B)) =
             pmAdd q [c % q] (pmMul q (pmTrim q B) (pmEvalPoly q cs (pmTrim q B)))
      rw [← ih, pmMul_trim_left]
  | e + 1 => by
    rw [Nat.pow_succ, pmPow_mul hq.1, pmEvalPoly_frob_pow hq A B e,
        pmEvalPoly_frob_one hq, ← pmPow_mul hq.1]

/-- **Frobenius Composition Rule:** If `A ≡ t^(q^e1) (mod F)` and `B ≡ t^(q^e2) (mod F)`
    over prime `q`, then `A(B) ≡ t^(q^(e1 + e2)) (mod F)`. -/
theorem frob_compose_step {q : Nat} (hq : IsPrimeNat q) {F A B : PolyMod} {e1 e2 : Nat}
    (hA : pmCong q F A (pmPow q pmT (q ^ e1)))
    (hB : pmCong q F B (pmPow q pmT (q ^ e2))) :
    pmCong q F (pmEvalPoly q A B) (pmPow q pmT (q ^ (e1 + e2))) := by
  have hq0 : 0 < q := Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) hq.1
  have h1 : pmCong q F (pmEvalPoly q A B) (pmEvalPoly q A (pmPow q pmT (q ^ e2))) :=
    pmEvalPoly_cong hq0 hB A
  have h2 : pmEvalPoly q A (pmPow q pmT (q ^ e2)) = pmPow q (pmTrim q A) (q ^ e2) := by
    rw [← pmEvalPoly_frob_pow hq A pmT e2, pmEvalPoly_t hq.1 A]
  have h3 : pmCong q F (pmPow q (pmTrim q A) (q ^ e2)) (pmPow q (pmPow q pmT (q ^ e1)) (q ^ e2)) := by
    rw [pmPow_trim hq.1]
    exact pmCong_pow hq0 hA (q ^ e2)
  have h4 : pmPow q (pmPow q pmT (q ^ e1)) (q ^ e2) = pmPow q pmT (q ^ (e1 + e2)) := by
    rw [← pmPow_mul hq.1, ← Nat.pow_add]
  rw [h2] at h1
  rw [h4] at h3
  exact pmCong_trans hq0 h1 h3

/-- **Frobenius `q`-Power Step:** If `A ≡ t^(q^e) (mod F)`, then `A^q ≡ t^(q^(e + 1)) (mod F)`. -/
theorem frob_pow_q_step {q : Nat} (hq : IsPrimeNat q) {F A : PolyMod} {e : Nat}
    (hA : pmCong q F A (pmPow q pmT (q ^ e))) :
    pmCong q F (pmPow q A q) (pmPow q pmT (q ^ (e + 1))) := by
  have hq0 : 0 < q := Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) hq.1
  have h := pmCong_pow hq0 hA q
  rw [← pmPow_mul hq.1, ← Nat.pow_succ] at h
  exact h

/-! ### Scalar Evaluation `pmEvalNat` & Factor Theorem -/

theorem pmEvalNat_trim {M : Nat} (hM : 0 < M) : ∀ (P : PolyMod) (a : Nat),
    pmEvalNat M (pmTrim M P) a = pmEvalNat M P a
  | [], _ => rfl
  | c :: cs, a => by
    rw [pmTrim_cons]
    have ih := pmEvalNat_trim hM cs a
    cases hcs : pmTrim M cs with
    | nil =>
      rw [hcs] at ih
      have h0 : pmEvalNat M cs a = 0 := ih.symm
      change pmEvalNat M (match c % M with | 0 => [] | r + 1 => [r + 1]) a = (c + a * pmEvalNat M cs a) % M
      rw [h0, Nat.mul_zero, Nat.add_zero]
      cases hc : c % M with
      | zero => rfl
      | succ r =>
        change (r + 1 + a * 0) % M = r + 1
        rw [Nat.mul_zero, Nat.add_zero, ← hc, Nat.mod_mod, hc]
    | cons t ts =>
      rw [hcs] at ih
      change (c % M + a * pmEvalNat M (t :: ts) a) % M = (c + a * pmEvalNat M cs a) % M
      rw [ih, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]

theorem pmEvalNat_add {M : Nat} (hM : 0 < M) : ∀ (P Q : PolyMod) (a : Nat),
    pmEvalNat M (pmAdd M P Q) a = (pmEvalNat M P a + pmEvalNat M Q a) % M
  | [], Q, a => by
    change pmEvalNat M (pmTrim M Q) a = (0 + pmEvalNat M Q a) % M
    rw [pmEvalNat_trim hM, Nat.zero_add]
    cases Q with
    | nil => exact (Nat.zero_mod M).symm
    | cons _ _ => exact (Nat.mod_mod _ M).symm
  | c :: cs, [], a => by
    change pmEvalNat M (pmTrim M (c :: cs)) a = (pmEvalNat M (c :: cs) a + 0) % M
    rw [pmEvalNat_trim hM, Nat.add_zero]
    exact (Nat.mod_mod _ M).symm
  | c1 :: cs1, c2 :: cs2, a => by
    change pmEvalNat M (pmTrim M (((c1 + c2) % M) :: pmAdd M cs1 cs2)) a = _
    rw [pmEvalNat_trim hM]
    change ((c1 + c2) % M + a * pmEvalNat M (pmAdd M cs1 cs2) a) % M =
           ((c1 + a * pmEvalNat M cs1 a) % M + (c2 + a * pmEvalNat M cs2 a) % M) % M
    rw [pmEvalNat_add hM cs1 cs2 a]
    rw [Nat.add_mod, Nat.mod_mod, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod]
    conv => rhs; rw [Nat.add_mod, Nat.mod_mod, Nat.mod_mod, ← Nat.add_mod]
    rw [Nat.mul_add, Nat.add_assoc, Nat.add_assoc]
    apply congrArg (· % M)
    apply congrArg (c1 + ·)
    rw [← Nat.add_assoc, Nat.add_comm c2 (a * pmEvalNat M cs1 a), Nat.add_assoc]

private theorem pmEvalNat_scale {M : Nat} (hM : 0 < M) (c : Nat) : ∀ (P : PolyMod) (a : Nat),
    pmEvalNat M (pmScale M c P) a = (c * pmEvalNat M P a) % M
  | [], _ => by change 0 = (c * 0) % M; rw [Nat.mul_zero, Nat.zero_mod]
  | b :: bs, a => by
    change pmEvalNat M (pmTrim M (((c * b) % M) :: pmScale M c bs)) a = _
    rw [pmEvalNat_trim hM]
    change ((c * b) % M + a * pmEvalNat M (pmScale M c bs) a) % M =
           (c * ((b + a * pmEvalNat M bs a) % M)) % M
    rw [pmEvalNat_scale hM c bs a]
    rw [Nat.add_mod, Nat.mod_mod, Nat.mul_mod a, Nat.mod_mod, ← Nat.mul_mod a, ← Nat.add_mod]
    rw [Nat.mul_mod c, Nat.mod_mod, ← Nat.mul_mod c, Nat.mul_add]
    rw [← Nat.mul_assoc a c, Nat.mul_comm a c, Nat.mul_assoc c a]

theorem pmEvalNat_mul {M : Nat} (hM : 0 < M) : ∀ (P Q : PolyMod) (a : Nat),
    pmEvalNat M (pmMul M P Q) a = (pmEvalNat M P a * pmEvalNat M Q a) % M
  | [], _, _ => by change 0 = (0 * _) % M; rw [Nat.zero_mul, Nat.zero_mod]
  | c :: cs, Q, a => by
    change pmEvalNat M (pmAdd M (pmScale M c Q) (pmTrim M (0 :: pmMul M cs Q))) a = _
    rw [pmEvalNat_add hM, pmEvalNat_scale hM, pmEvalNat_trim hM]
    change ((c * pmEvalNat M Q a) % M + (0 + a * pmEvalNat M (pmMul M cs Q) a) % M) % M =
           (((c + a * pmEvalNat M cs a) % M) * pmEvalNat M Q a) % M
    rw [pmEvalNat_mul hM cs Q a, Nat.zero_add]
    rw [Nat.add_mod, Nat.mod_mod, Nat.mod_mod, ← Nat.add_mod]
    rw [Nat.add_mod, Nat.mul_mod a, Nat.mod_mod, ← Nat.mul_mod a, ← Nat.add_mod]
    rw [Nat.mul_mod ((c + _) % M), Nat.mod_mod, ← Nat.mul_mod, Nat.add_mul, Nat.mul_assoc]

private theorem pmEvalNat_neg {M : Nat} (hM : 0 < M) (P : PolyMod) (a : Nat) :
    pmEvalNat M (pmNeg M P) a = (M - pmEvalNat M P a % M) % M := by
  have h1 := pmEvalNat_add hM P (pmNeg M P) a
  rw [pmAdd_neg_self hM P] at h1
  have hlt : pmEvalNat M (pmNeg M P) a < M := by
    cases hN : pmNeg M P with
    | nil => exact hM
    | cons _ _ => exact Nat.mod_lt _ hM
  have hsum : (pmEvalNat M P a % M + pmEvalNat M (pmNeg M P) a) % M = 0 := by
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]; exact h1.symm
  cases hP0 : pmEvalNat M P a % M with
  | zero =>
    rw [hP0, Nat.zero_add, Nat.mod_eq_of_lt hlt] at hsum
    rw [hsum, Nat.sub_zero, Nat.mod_self]
  | succ r =>
    rw [hP0] at hsum
    have hrlt : r + 1 < M := hP0 ▸ Nat.mod_lt _ hM
    have hlt2M : (r + 1) + pmEvalNat M (pmNeg M P) a < M + M := Nat.add_lt_add hrlt hlt
    have hpos : 0 < (r + 1) + pmEvalNat M (pmNeg M P) a := Nat.add_pos_left (Nat.succ_pos r) _
    have heqM : (r + 1) + pmEvalNat M (pmNeg M P) a = M := by
      have hdiv := Nat.div_add_mod ((r + 1) + pmEvalNat M (pmNeg M P) a) M
      rw [hsum, Nat.add_zero] at hdiv
      cases hq : ((r + 1) + pmEvalNat M (pmNeg M P) a) / M with
      | zero => rw [hq, Nat.mul_zero] at hdiv; rw [← hdiv] at hpos; cases hpos
      | succ k =>
        cases k with
        | zero => rw [hq, Nat.mul_one] at hdiv; exact hdiv.symm
        | succ k' =>
          have hge2M : M + M ≤ (r + 1) + pmEvalNat M (pmNeg M P) a := by
            rw [← hdiv, hq]
            have hle2 : 2 ≤ k' + 2 := Nat.le_add_left 2 k'
            have hmul := Nat.mul_le_mul_left M hle2
            rw [Nat.mul_two] at hmul; exact hmul
          exact False.elim (Nat.not_lt_of_ge hge2M hlt2M)
    have hsub : pmEvalNat M (pmNeg M P) a = M - (r + 1) := by
      have := congrArg (· - (r + 1)) heqM
      rw [Nat.add_sub_cancel_left] at this
      exact this
    rw [hsub, Nat.mod_eq_of_lt (Nat.sub_lt hM (Nat.succ_pos r))]

theorem pmEvalNat_sub {M : Nat} (hM : 0 < M) (P Q : PolyMod) (a : Nat) :
    pmEvalNat M (pmSub M P Q) a = (pmEvalNat M P a + (M - pmEvalNat M Q a % M) % M) % M := by
  unfold pmSub
  rw [pmEvalNat_add hM, pmEvalNat_neg hM]

theorem pmEvalNat_pow {M : Nat} (hM : 2 ≤ M) (P : PolyMod) (a : Nat) : ∀ n,
    pmEvalNat M (pmPow M P n) a = (pmEvalNat M P a ^ n) % M
  | 0 => by
    change (1 + a * 0) % M = 1 % M
    rw [Nat.mul_zero, Nat.add_zero]
  | n + 1 => by
    have hM0 : 0 < M := Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) hM
    change pmEvalNat M (pmMul M (pmPow M P n) P) a = (pmEvalNat M P a ^ n * pmEvalNat M P a) % M
    rw [pmEvalNat_mul hM0, pmEvalNat_pow hM P a n, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]

theorem pmEvalNat_pmT {M : Nat} (a : Nat) : pmEvalNat M pmT a = a % M := by
  change (0 + a * ((1 + a * 0) % M)) % M = a % M
  rw [Nat.zero_add, Nat.mul_zero, Nat.add_zero, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Nat.mul_one]

/-- Linear monic factor `t - a` over `ℤ/Mℤ[t]`. -/
def pmLin (M a : Nat) : PolyMod := [(M - a % M) % M, 1]

private theorem pmLin_monic {M : Nat} (hM : 2 ≤ M) (a : Nat) :
    pmIsMonic M (pmLin M a) ∧ pmDeg (pmLin M a) = 1 := by
  have h1 : pmTrim M (pmLin M a) = pmLin M a := by
    unfold pmLin
    rw [pmTrim_cons, pmTrim_one hM, Nat.mod_mod]
  refine ⟨⟨h1, Nat.succ_le_succ (Nat.zero_le 1), ?_⟩, rfl⟩
  unfold pmLead pmDeg pmLin
  exact (Nat.mod_eq_of_lt hM).symm

theorem pmEvalNat_pmLin {M : Nat} (hM : 0 < M) (a : Nat) :
    pmEvalNat M (pmLin M a) a = 0 := by
  unfold pmLin
  change ((M - a % M) % M + a * ((1 + a * 0) % M)) % M = 0
  rw [Nat.mul_zero, Nat.add_zero]
  have h1 : (a * (1 % M)) % M = a % M := by
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Nat.mul_one]
  rw [Nat.add_mod, h1, ← Nat.add_mod, Nat.add_comm]
  exact mod_add_neg_zero hM

/-- **Factor Theorem in `ℤ/Mℤ[t]`:** `(t - a) ∣ P ↔ P(a) = 0`. -/
theorem pmDvd_pmLin_iff {M : Nat} (hM : 2 ≤ M) (P : PolyMod) (a : Nat) :
    pmDvd M (pmLin M a) P ↔ pmEvalNat M P a = 0 := by
  have hM0 : 0 < M := Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) hM
  have ⟨hLmon, hLdeg⟩ := pmLin_monic hM a
  have hLd : 1 ≤ pmDeg (pmLin M a) := by rw [hLdeg]; exact Nat.le_refl 1
  constructor
  · intro hdvd
    obtain ⟨Q, hQ⟩ := (pmDvd_iff_exists_mul hM hLmon hLd).mp hdvd
    have h1 := congrArg (fun X => pmEvalNat M X a) hQ
    rw [pmEvalNat_mul hM0, pmEvalNat_pmLin hM0 a, Nat.mul_zero, Nat.zero_mod, pmEvalNat_trim hM0] at h1
    exact h1.symm
  · intro heval
    have ⟨heq, hRtr, hRlen⟩ := pmDivMod_correct hM hLmon hLd P
    rw [hLdeg] at hRlen
    have hR0 : pmEvalNat M (pmMod M P (pmLin M a)) a = 0 := by
      have h1 := congrArg (fun X => pmEvalNat M X a) heq
      rw [pmEvalNat_add hM0, pmEvalNat_mul hM0, pmEvalNat_pmLin hM0 a, Nat.mul_zero,
          Nat.zero_mod, Nat.zero_add, pmEvalNat_trim hM0, heval] at h1
      have hRlt : pmEvalNat M (pmMod M P (pmLin M a)) a < M := by
        cases hR : pmMod M P (pmLin M a) with
        | nil => exact hM0
        | cons _ _ => exact Nat.mod_lt _ hM0
      rw [Nat.mod_eq_of_lt hRlt] at h1
      exact h1
    cases hR : pmMod M P (pmLin M a) with
    | nil => exact hR
    | cons c cs =>
      cases cs with
      | cons _ _ => rw [hR] at hRlen; cases hRlen with | step h => cases h
      | nil =>
        rw [hR] at hR0 hRtr
        have hc0 : c % M = 0 := by
          change (c + a * 0) % M = 0 at hR0
          rw [Nat.mul_zero, Nat.add_zero] at hR0
          exact hR0
        change (match c % M with | 0 => [] | r + 1 => [r + 1]) = [c] at hRtr
        rw [hc0] at hRtr; cases hRtr

/-! ============================================================================
## SECTION 2: FINITE-FIELD FERMAT & RABIN'S PRIME-DEGREE IRREDUCIBILITY THEOREM
============================================================================ -/

/-! ### Constructive Pigeonhole & Multiplicative Product over `Fin n` -/

private def finSwap {n : Nat} (a b : Fin n) (i : Fin n) : Fin n :=
  if i.1 = a.1 then b else if i.1 = b.1 then a else i

private theorem finSwap_self {n : Nat} (a b : Fin n) (i : Fin n) :
    finSwap a b (finSwap a b i) = i := by
  unfold finSwap
  cases Nat.decEq i.1 a.1 with
  | isTrue hia =>
    rw [ite_pos hia]
    cases Nat.decEq b.1 a.1 with
    | isTrue hba => rw [ite_pos hba]; exact Fin.ext (hba.trans hia.symm)
    | isFalse hba => rw [ite_neg hba, ite_pos rfl]; exact Fin.ext hia.symm
  | isFalse hia =>
    rw [ite_neg hia]
    cases Nat.decEq i.1 b.1 with
    | isTrue hib => rw [ite_pos hib, ite_pos rfl]; exact Fin.ext hib.symm
    | isFalse hib => rw [ite_neg hib, ite_neg hia, ite_neg hib]

private theorem fin_surj_of_inj : ∀ {n : Nat} (f : Fin n → Fin n),
    (∀ x y, f x = f y → x = y) → ∀ y, ∃ x, f x = y
  | 0, _, _, y => Fin.elim0 y
  | n + 1, f, hinj, y => by
    let last : Fin (n + 1) := ⟨n, Nat.lt_succ_self n⟩
    let b := f last
    cases Nat.decEq y.1 b.1 with
    | isTrue hyb => exact ⟨last, Fin.ext hyb.symm⟩
    | isFalse hyb =>
      let g : Fin (n + 1) → Fin (n + 1) := fun i => finSwap b last (f i)
      have hg_last : g last = last := by
        dsimp only [g, finSwap]; rw [ite_pos rfl]
      have hg_inj : ∀ x1 x2, g x1 = g x2 → x1 = x2 := by
        intro x1 x2 h
        have h1 := congrArg (finSwap b last) h
        rw [finSwap_self, finSwap_self] at h1
        exact hinj x1 x2 h1
      have hg_lt : ∀ i : Fin n, (g ⟨i.1, Nat.lt_succ_of_lt i.2⟩).1 < n := by
        intro i
        have hne : g ⟨i.1, Nat.lt_succ_of_lt i.2⟩ ≠ last := by
          intro heq
          have := hg_inj ⟨i.1, Nat.lt_succ_of_lt i.2⟩ last (heq.trans hg_last.symm)
          have hval := congrArg (fun z : Fin (n + 1) => z.1) this
          exact Nat.ne_of_lt i.2 hval
        exact Nat.lt_of_le_of_ne (Nat.le_of_lt_succ (g ⟨i.1, Nat.lt_succ_of_lt i.2⟩).2)
          (fun h => hne (Fin.ext h))
      let g' : Fin n → Fin n := fun i => ⟨(g ⟨i.1, Nat.lt_succ_of_lt i.2⟩).1, hg_lt i⟩
      have hg'_inj : ∀ i j, g' i = g' j → i = j := by
        intro i j h
        have h1 : g ⟨i.1, Nat.lt_succ_of_lt i.2⟩ = g ⟨j.1, Nat.lt_succ_of_lt j.2⟩ :=
          Fin.ext (congrArg (fun z : Fin n => z.1) h)
        exact Fin.ext (congrArg (fun z : Fin (n + 1) => z.1) (hg_inj _ _ h1))
      let y' : Fin (n + 1) := finSwap b last y
      have hy'_lt : y'.1 < n := by
        have hne : y' ≠ last := by
          intro h
          have h1 := congrArg (finSwap b last) h
          rw [finSwap_self] at h1
          dsimp only [finSwap] at h1
          cases Nat.decEq last.1 b.1 with
          | isTrue hlb =>
            rw [ite_pos hlb] at h1
            exact hyb ((congrArg (fun z : Fin (n + 1) => z.1) h1).trans hlb)
          | isFalse hlb =>
            rw [ite_neg hlb, ite_pos rfl] at h1
            exact hyb (congrArg (fun z : Fin (n + 1) => z.1) h1)
        exact Nat.lt_of_le_of_ne (Nat.le_of_lt_succ y'.2) (fun h => hne (Fin.ext h))
      obtain ⟨x0, hx0⟩ := fin_surj_of_inj g' hg'_inj ⟨y'.1, hy'_lt⟩
      refine ⟨⟨x0.1, Nat.lt_succ_of_lt x0.2⟩, ?_⟩
      have hgx : g ⟨x0.1, Nat.lt_succ_of_lt x0.2⟩ = y' :=
        Fin.ext (congrArg (fun z : Fin n => z.1) hx0)
      have h2 := congrArg (finSwap b last) hgx
      rw [finSwap_self, finSwap_self] at h2
      exact h2

private theorem exists_mod_inv_of_prime {p r : Nat} (hp : IsPrimeNat p) (hr1 : 1 ≤ r) (hrp : r < p) :
    ∃ m : Nat, (m * r) % p = 1 := by
  have hp0 : 0 < p := Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) hp.1
  let f : Fin p → Fin p := fun x => ⟨(x.1 * r) % p, Nat.mod_lt _ hp0⟩
  have hinj : ∀ x y : Fin p, f x = f y → x = y := by
    intro x y h
    have heq : (x.1 * r) % p = (y.1 * r) % p := congrArg (fun z : Fin p => z.1) h
    have hge_case : ∀ a b : Nat, a < p → b < p → b ≤ a → (a * r) % p = (b * r) % p → a = b := by
      intro a b hap _ hba hm
      have hdvd : p ∣ (a - b) * r := by
        have hsub : (a - b) * r = a * r - b * r := Nat.sub_mul a b r
        rw [hsub]
        have hda := Nat.div_add_mod (a * r) p
        have hdb := Nat.div_add_mod (b * r) p
        have hle : b * r ≤ a * r := Nat.mul_le_mul_right r hba
        have hdiv_le : b * r / p ≤ a * r / p := Nat.div_le_div_right hle
        refine ⟨a * r / p - b * r / p, ?_⟩
        rw [Nat.mul_sub, ← Nat.sub_add_cancel hle]
        have h1 : p * (a * r / p) + (a * r) % p - (p * (b * r / p) + (b * r) % p) =
                  p * (a * r / p) - p * (b * r / p) := by
          rw [hm, Nat.add_sub_add_right]
        rw [hda, hdb] at h1
        rw [Nat.sub_add_cancel hle]
        exact h1
      cases prime_dvd_mul hp hdvd with
      | inr hr_dvd =>
        obtain ⟨k, hk⟩ := hr_dvd
        cases k with
        | zero => rw [Nat.mul_zero] at hk; rw [hk] at hr1; cases hr1
        | succ k' =>
          have : p ≤ r := by rw [hk]; exact Nat.le_mul_of_pos_right p (Nat.succ_pos k')
          exact False.elim (Nat.not_lt_of_ge this hrp)
      | inl hab_dvd =>
        obtain ⟨k, hk⟩ := hab_dvd
        cases k with
        | zero =>
          rw [Nat.mul_zero] at hk
          exact Nat.le_antisymm (Nat.le_of_sub_eq_zero hk) hba
        | succ k' =>
          have hge : p ≤ a - b := by rw [hk]; exact Nat.le_mul_of_pos_right p (Nat.succ_pos k')
          exact False.elim (Nat.not_lt_of_ge (Nat.le_trans hge (Nat.sub_le a b)) hap)
    cases Nat.le_total y.1 x.1 with
    | inl hle => exact Fin.ext (hge_case x.1 y.1 x.2 y.2 hle heq)
    | inr hle => exact Fin.ext (hge_case y.1 x.1 y.2 x.2 hle heq.symm).symm
  obtain ⟨m, hm⟩ := fin_surj_of_inj f hinj ⟨1, Nat.lt_of_lt_of_le (by decide : 1 < 2) hp.1⟩
  exact ⟨m.1, congrArg (fun z : Fin p => z.1) hm⟩

/-- Product of `PolyMod`s over `Fin n`. -/
private def pmProdFin (M : Nat) : ∀ n : Nat, (Fin n → PolyMod) → PolyMod
  | 0, _ => [1]
  | n + 1, f => pmMul M (pmProdFin M n (fun i => f ⟨i.1, Nat.lt_succ_of_lt i.2⟩)) (f ⟨n, Nat.lt_succ_self n⟩)

private theorem pmTrim_pmProdFin {M : Nat} (hM : 2 ≤ M) : ∀ (n : Nat) (f : Fin n → PolyMod),
    pmTrim M (pmProdFin M n f) = pmProdFin M n f
  | 0, _ => pmTrim_one hM
  | _ + 1, _ => pmTrim_pmMul M _ _

private theorem pmProdFin_congr (M : Nat) : ∀ (n : Nat) (f g : Fin n → PolyMod),
    (∀ i, f i = g i) → pmProdFin M n f = pmProdFin M n g
  | 0, _, _, _ => rfl
  | n + 1, f, g, h => by
    change pmMul M (pmProdFin M n _) (f ⟨n, _⟩) = pmMul M (pmProdFin M n _) (g ⟨n, _⟩)
    rw [pmProdFin_congr M n _ _ (fun i => h ⟨i.1, Nat.lt_succ_of_lt i.2⟩), h ⟨n, Nat.lt_succ_self n⟩]

private theorem pmProdFin_cong {M : Nat} (hM : 0 < M) {g : PolyMod} :
    ∀ (n : Nat) (f h : Fin n → PolyMod),
    (∀ i, pmCong M g (f i) (h i)) → pmCong M g (pmProdFin M n f) (pmProdFin M n h)
  | 0, _, _, _ => pmCong_refl hM g [1]
  | n + 1, _, _, hc =>
    pmCong_mul hM (pmProdFin_cong hM n _ _ (fun i => hc ⟨i.1, Nat.lt_succ_of_lt i.2⟩))
      (hc ⟨n, Nat.lt_succ_self n⟩)

private theorem pmProdFin_scale {M : Nat} (hM : 2 ≤ M) (a : PolyMod) :
    ∀ (n : Nat) (f : Fin n → PolyMod),
    pmProdFin M n (fun i => pmMul M a (f i)) = pmMul M (pmPow M a n) (pmProdFin M n f)
  | 0, _ => by
    change [1] = pmMul M [1] [1]
    rw [pmMul_one_left, pmTrim_one hM]
  | n + 1, f => by
    change pmMul M (pmProdFin M n (fun i => pmMul M a (f ⟨i.1, Nat.lt_succ_of_lt i.2⟩))) (pmMul M a (f ⟨n, _⟩)) =
           pmMul M (pmMul M (pmPow M a n) a) (pmMul M (pmProdFin M n _) (f ⟨n, _⟩))
    rw [pmProdFin_scale hM a n _, pmMul_assoc, pmMul_assoc]
    apply congrArg (pmMul M (pmPow M a n))
    rw [← pmMul_assoc M (pmProdFin M n _) a _, pmMul_comm M (pmProdFin M n _) a, pmMul_assoc]

private theorem pmProdFin_pull_last {M : Nat} (hM : 2 ≤ M) :
    ∀ (n : Nat) (f : Fin (n + 1) → PolyMod) (j : Fin (n + 1)),
    pmProdFin M (n + 1) f =
      pmMul M (pmProdFin M n (fun i => f (finSwap j ⟨n, Nat.lt_succ_self n⟩ ⟨i.1, Nat.lt_succ_of_lt i.2⟩))) (f j)
  | 0, f, j => by
    have hj0 : j = ⟨0, Nat.zero_lt_succ 0⟩ := Fin.ext (Nat.lt_one_iff.mp j.2)
    subst hj0
    rfl
  | 1, f, j => by
    cases hj : j.1 with
    | zero =>
      have hj0 : j = ⟨0, Nat.zero_lt_succ 1⟩ := Fin.ext hj
      subst hj0
      change pmMul M (pmMul M [1] (f ⟨0, Nat.zero_lt_succ 1⟩)) (f ⟨1, Nat.lt_succ_self 1⟩) =
             pmMul M (pmMul M [1] (f (finSwap ⟨0, Nat.zero_lt_succ 1⟩ ⟨1, Nat.lt_succ_self 1⟩ ⟨0, Nat.zero_lt_succ 1⟩))) (f ⟨0, Nat.zero_lt_succ 1⟩)
      have hsw : finSwap ⟨0, Nat.zero_lt_succ 1⟩ ⟨1, Nat.lt_succ_self 1⟩ ⟨0, Nat.zero_lt_succ 1⟩ = ⟨1, Nat.lt_succ_self 1⟩ := rfl
      rw [hsw, pmMul_one_left, pmMul_one_left, pmMul_trim_left, pmMul_trim_left, pmMul_comm]
    | succ k =>
      cases k with
      | zero =>
        have hj1 : j = ⟨1, Nat.lt_succ_self 1⟩ := Fin.ext hj
        subst hj1
        apply congrArg (pmMul M · (f ⟨1, Nat.lt_succ_self 1⟩))
        refine pmProdFin_congr M 1 _ _ (fun i => ?_)
        have hi0 : i.1 = 0 := Nat.lt_one_iff.mp i.2
        have hne : i.1 ≠ 1 := by rw [hi0]; exact Nat.zero_ne_one
        dsimp only [finSwap]; rw [ite_neg hne, ite_neg hne]
      | succ k' =>
        have hlt := j.2
        rw [hj] at hlt
        cases Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hlt)
  | m + 2, f, j => by
    let last : Fin (m + 3) := ⟨m + 2, Nat.lt_succ_self (m + 2)⟩
    cases Nat.decEq j.1 (m + 2) with
    | isTrue hjl =>
      have hj : j = last := Fin.ext hjl
      subst hj
      apply congrArg (pmMul M · (f last))
      refine pmProdFin_congr M (m + 2) _ _ (fun i => ?_)
      have hne : i.1 ≠ m + 2 := Nat.ne_of_lt i.2
      dsimp only [finSwap]; rw [ite_neg hne, ite_neg hne]
    | isFalse hjl =>
      have hjlt : j.1 < m + 2 := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ j.2) hjl
      let j' : Fin (m + 2) := ⟨j.1, hjlt⟩
      let f0 : Fin (m + 2) → PolyMod := fun i => f ⟨i.1, Nat.lt_succ_of_lt i.2⟩
      change pmMul M (pmProdFin M (m + 2) f0) (f last) = _
      rw [pmProdFin_pull_last hM (m + 1) f0 j', pmMul_assoc, pmMul_comm M (f0 j') (f last), ← pmMul_assoc]
      have hf0j : f0 j' = f j := rfl
      rw [hf0j]
      apply congrArg (pmMul M · (f j))
      change pmMul M (pmProdFin M (m + 1) (fun i => f0 (finSwap j' ⟨m + 1, Nat.lt_succ_self (m + 1)⟩ ⟨i.1, Nat.lt_succ_of_lt i.2⟩))) (f last) =
             pmMul M (pmProdFin M (m + 1) (fun i => f (finSwap j last ⟨i.1, Nat.lt_succ_of_lt (Nat.lt_succ_of_lt i.2)⟩)))
                     (f (finSwap j last ⟨m + 1, Nat.lt_succ_of_lt (Nat.lt_succ_self (m + 1))⟩))
      have hlast_val : f (finSwap j last ⟨m + 1, Nat.lt_succ_of_lt (Nat.lt_succ_self (m + 1))⟩) =
                       if m + 1 = j.1 then f last else f ⟨m + 1, Nat.lt_succ_of_lt (Nat.lt_succ_self (m + 1))⟩ := by
        dsimp only [finSwap]
        have hnn1 : m + 1 ≠ m + 2 := Nat.ne_of_lt (Nat.lt_succ_self (m + 1))
        cases Nat.decEq (m + 1) j.1 with
        | isTrue h => rw [ite_pos h, ite_pos h]
        | isFalse h => rw [ite_neg h, ite_neg h, ite_neg hnn1]
      cases Nat.decEq (m + 1) j.1 with
      | isTrue hnj =>
        rw [hlast_val, ite_pos hnj]
        apply congrArg (pmMul M · (f last))
        refine pmProdFin_congr M (m + 1) _ _ (fun i => ?_)
        have hlt_n : i.1 < m + 1 := i.2
        have hne_j : i.1 ≠ j.1 := by rw [← hnj]; exact Nat.ne_of_lt hlt_n
        have hne_n : i.1 ≠ m + 1 := Nat.ne_of_lt hlt_n
        have hne_n1 : i.1 ≠ m + 2 := Nat.ne_of_lt (Nat.lt_succ_of_lt hlt_n)
        dsimp only [f0, finSwap]
        rw [ite_neg hne_j, ite_neg hne_n, ite_neg hne_j, ite_neg hne_n1]
      | isFalse hnj =>
        rw [hlast_val, ite_neg hnj]
        have hjlt_n : j.1 < m + 1 := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hjlt) (fun h => hnj h.symm)
        let gR : Fin (m + 1) → PolyMod := fun i => f (finSwap j last ⟨i.1, Nat.lt_succ_of_lt (Nat.lt_succ_of_lt i.2)⟩)
        let gL : Fin (m + 1) → PolyMod := fun i => f0 (finSwap j' ⟨m + 1, Nat.lt_succ_self (m + 1)⟩ ⟨i.1, Nat.lt_succ_of_lt i.2⟩)
        change pmMul M (pmProdFin M (m + 1) gL) (f last) =
               pmMul M (pmProdFin M (m + 1) gR) (f ⟨m + 1, Nat.lt_succ_of_lt (Nat.lt_succ_self (m + 1))⟩)
        let jj : Fin (m + 1) := ⟨j.1, hjlt_n⟩
        rw [pmProdFin_pull_last hM m gL jj, pmProdFin_pull_last hM m gR jj, pmMul_assoc, pmMul_assoc]
        have hLjj : gL jj = f ⟨m + 1, Nat.lt_succ_of_lt (Nat.lt_succ_self (m + 1))⟩ := by
          dsimp only [gL, f0, finSwap, jj]; rw [ite_pos rfl]
        have hRjj : gR jj = f last := by
          dsimp only [gR, finSwap, jj]; rw [ite_pos rfl]
        rw [hLjj, hRjj, pmMul_comm M (f ⟨m + 1, _⟩) (f last)]
        apply congrArg (pmMul M · _)
        refine pmProdFin_congr M m _ _ (fun i => ?_)
        dsimp only [gL, gR, f0]
        have hne_jj : (finSwap jj ⟨m, Nat.lt_succ_self m⟩ ⟨i.1, Nat.lt_succ_of_lt i.2⟩).1 ≠ j.1 := by
          intro h
          have heq : finSwap jj ⟨m, Nat.lt_succ_self m⟩ ⟨i.1, Nat.lt_succ_of_lt i.2⟩ = jj := Fin.ext h
          have h1 := congrArg (finSwap jj ⟨m, Nat.lt_succ_self m⟩) heq
          rw [finSwap_self] at h1
          dsimp only [finSwap] at h1
          rw [ite_pos rfl] at h1
          exact Nat.ne_of_lt i.2 (congrArg (fun z : Fin (m + 1) => z.1) h1)
        have hlt_n' : (finSwap jj ⟨m, Nat.lt_succ_self m⟩ ⟨i.1, Nat.lt_succ_of_lt i.2⟩).1 < m + 1 :=
          (finSwap jj ⟨m, Nat.lt_succ_self m⟩ ⟨i.1, Nat.lt_succ_of_lt i.2⟩).2
        have hne_n' : (finSwap jj ⟨m, Nat.lt_succ_self m⟩ ⟨i.1, Nat.lt_succ_of_lt i.2⟩).1 ≠ m + 1 := Nat.ne_of_lt hlt_n'
        have hne_n1' : (finSwap jj ⟨m, Nat.lt_succ_self m⟩ ⟨i.1, Nat.lt_succ_of_lt i.2⟩).1 ≠ m + 2 :=
          Nat.ne_of_lt (Nat.lt_succ_of_lt hlt_n')
        have hfinSwap_ne : ∀ {k : Nat} (a b x : Fin k), x.1 ≠ a.1 → x.1 ≠ b.1 → (finSwap a b x).1 = x.1 := by
          intro k a b x ha hb
          unfold finSwap
          rw [ite_neg ha, ite_neg hb]
        apply congrArg f
        apply Fin.ext
        have hL_val := hfinSwap_ne j' ⟨m + 1, Nat.lt_succ_self (m + 1)⟩
          ⟨(finSwap jj ⟨m, Nat.lt_succ_self m⟩ ⟨i.1, Nat.lt_succ_of_lt i.2⟩).1, Nat.lt_succ_of_lt hlt_n'⟩
          hne_jj hne_n'
        have hR_val := hfinSwap_ne j last
          ⟨(finSwap jj ⟨m, Nat.lt_succ_self m⟩ ⟨i.1, Nat.lt_succ_of_lt i.2⟩).1, Nat.lt_succ_of_lt (Nat.lt_succ_of_lt hlt_n')⟩
          hne_jj hne_n1'
        exact hL_val.trans hR_val.symm

private theorem pmProdFin_bij {M : Nat} (hM : 2 ≤ M) :
    ∀ (n : Nat) (π : Fin n → Fin n), (∀ x y, π x = π y → x = y) →
    ∀ (f : Fin n → PolyMod), pmProdFin M n (fun i => f (π i)) = pmProdFin M n f
  | 0, _, _, _ => rfl
  | n + 1, π, hinj, f => by
    let last : Fin (n + 1) := ⟨n, Nat.lt_succ_self n⟩
    let j := π last
    rw [pmProdFin_pull_last hM n f j]
    change pmMul M (pmProdFin M n (fun i => f (π ⟨i.1, Nat.lt_succ_of_lt i.2⟩))) (f j) = _
    apply congrArg (pmMul M · (f j))
    let τ : Fin (n + 1) → Fin (n + 1) := fun i => finSwap j last (π i)
    have hτ_lt : ∀ i : Fin n, (τ ⟨i.1, Nat.lt_succ_of_lt i.2⟩).1 < n := by
      intro i
      have hne : τ ⟨i.1, Nat.lt_succ_of_lt i.2⟩ ≠ last := by
        intro h
        have h1 := congrArg (finSwap j last) h
        rw [finSwap_self] at h1
        have h2 : finSwap j last last = j := by
          dsimp only [finSwap]
          cases Nat.decEq last.1 j.1 with
          | isTrue hlj => rw [ite_pos hlj]; exact Fin.ext hlj
          | isFalse hlj => rw [ite_neg hlj, ite_pos rfl]
        rw [h2] at h1
        have := hinj ⟨i.1, Nat.lt_succ_of_lt i.2⟩ last h1
        exact Nat.ne_of_lt i.2 (congrArg (fun z : Fin (n + 1) => z.1) this)
      exact Nat.lt_of_le_of_ne (Nat.le_of_lt_succ (τ ⟨i.1, Nat.lt_succ_of_lt i.2⟩).2)
        (fun h => hne (Fin.ext h))
    let π' : Fin n → Fin n := fun i => ⟨(τ ⟨i.1, Nat.lt_succ_of_lt i.2⟩).1, hτ_lt i⟩
    have hπ'_inj : ∀ x y, π' x = π' y → x = y := by
      intro x y h
      have h1 : τ ⟨x.1, Nat.lt_succ_of_lt x.2⟩ = τ ⟨y.1, Nat.lt_succ_of_lt y.2⟩ :=
        Fin.ext (congrArg (fun z : Fin n => z.1) h)
      have h2 := congrArg (finSwap j last) h1
      rw [finSwap_self, finSwap_self] at h2
      exact Fin.ext (congrArg (fun z : Fin (n + 1) => z.1) (hinj _ _ h2))
    let f' : Fin n → PolyMod := fun i => f (finSwap j last ⟨i.1, Nat.lt_succ_of_lt i.2⟩)
    have heq1 : pmProdFin M n (fun i => f (π ⟨i.1, Nat.lt_succ_of_lt i.2⟩)) = pmProdFin M n (fun i => f' (π' i)) := by
      refine pmProdFin_congr M n _ _ (fun i => ?_)
      dsimp only [f', π', τ]
      have hswap : finSwap j last ⟨(finSwap j last (π ⟨i.1, Nat.lt_succ_of_lt i.2⟩)).1, Nat.lt_succ_of_lt (hτ_lt i)⟩ =
                   π ⟨i.1, Nat.lt_succ_of_lt i.2⟩ := by
        have hfin : (⟨(finSwap j last (π ⟨i.1, Nat.lt_succ_of_lt i.2⟩)).1, Nat.lt_succ_of_lt (hτ_lt i)⟩ : Fin (n + 1)) =
                    finSwap j last (π ⟨i.1, Nat.lt_succ_of_lt i.2⟩) := Fin.ext rfl
        rw [hfin, finSwap_self]
      rw [hswap]
    rw [heq1]
    exact pmProdFin_bij hM n π' hπ'_inj f'

/-! ### Primality of Irreducible Polynomials over `𝔽_q` -/

private theorem fpIrred_dvd_mul {q : Nat} {g A B : PolyMod}
    (hg : fpIsIrred q g) (hdvd : pmDvd q g (pmMul q A B)) :
    pmDvd q g A ∨ pmDvd q g B := by
  have hq2 := hg.1.1
  cases hA : pmMod q A g with
  | nil => exact Or.inl hA
  | cons _ _ =>
    have hAndvd : ¬ pmDvd q g A := fun h => by unfold pmDvd at h; rw [hA] at h; cases h
    obtain ⟨U, V, hbez⟩ := fpBezout_of_irred hg hAndvd
    obtain ⟨Q, hQ⟩ := (pmDvd_iff_exists_mul hq2 hg.2.1 hg.2.2.1).mp hdvd
    rw [pmTrim_pmMul] at hQ
    refine Or.inr ((pmDvd_iff_exists_mul hq2 hg.2.1 hg.2.2.1).mpr ⟨pmAdd q (pmMul q U Q) (pmMul q V B), ?_⟩)
    rw [pmMul_add_left, pmMul_assoc, hQ, ← pmMul_assoc q U A B, pmMul_assoc q V B g,
        pmMul_comm q B g, ← pmMul_assoc q V g B, ← pmMul_add_left, hbez, pmMul_one_left]

private theorem fpIrred_dvd_prodFin {q : Nat} {g : PolyMod} (hg : fpIsIrred q g) :
    ∀ (n : Nat) (f : Fin n → PolyMod),
    pmDvd q g (pmProdFin q n f) → ∃ i : Fin n, pmDvd q g (f i)
  | 0, _, hdvd => by
    have hq2 := hg.1.1
    obtain ⟨Q, hQ⟩ := (pmDvd_iff_exists_mul hq2 hg.2.1 hg.2.2.1).mp hdvd
    change pmMul q Q g = pmTrim q [1] at hQ
    rw [pmTrim_one hq2] at hQ
    have hQne : pmTrim q Q ≠ [] := by
      intro h0
      rw [← pmMul_trim_left, h0, pmMul_zero_left] at hQ; cases hQ
    have ⟨hlen, _⟩ := pmMul_monic_right_len hq2 (pmTrim_idem q Q) hQne hg.2.1
    rw [pmMul_trim_left, hQ] at hlen
    have hge2 : 2 ≤ g.length := by
      have h1 := hg.2.2.1
      unfold pmDeg at h1
      have := Nat.add_le_add_right h1 1
      rw [Nat.sub_add_cancel hg.2.1.2.1] at this; exact this
    have hQpos : 1 ≤ (pmTrim q Q).length := by
      cases hQt : pmTrim q Q with | nil => exact False.elim (hQne hQt) | cons _ _ => exact Nat.succ_pos _
    have hge2' : 2 ≤ (pmTrim q Q).length + g.length - 1 := by
      have : 3 ≤ (pmTrim q Q).length + g.length := Nat.add_le_add hQpos hge2
      exact Nat.le_sub_of_add_le this
    rw [← hlen] at hge2'
    cases hge2' with | step h => cases h
  | n + 1, f, hdvd => by
    change pmDvd q g (pmMul q (pmProdFin q n (fun i => f ⟨i.1, Nat.lt_succ_of_lt i.2⟩)) (f ⟨n, Nat.lt_succ_self n⟩)) at hdvd
    cases fpIrred_dvd_mul hg hdvd with
    | inr hlast => exact ⟨⟨n, Nat.lt_succ_self n⟩, hlast⟩
    | inl hrest =>
      obtain ⟨i, hi⟩ := fpIrred_dvd_prodFin hg n _ hrest
      exact ⟨⟨i.1, Nat.lt_succ_of_lt i.2⟩, hi⟩

/-! ### Base-`q` Bijection Between Reduced `PolyMod`s (Length `≤ d`) and `Fin (q ^ d)` -/

private def encodePM (q : Nat) : Nat → PolyMod → Nat
  | 0, _ => 0
  | _ + 1, [] => 0
  | d + 1, c :: cs => c % q + q * encodePM q d cs

private theorem encodePM_nil (q : Nat) : ∀ d, encodePM q d [] = 0
  | 0 => rfl
  | _ + 1 => rfl

private def decodePMRaw (q : Nat) : Nat → Nat → PolyMod
  | 0, _ => []
  | d + 1, x => (x % q) :: decodePMRaw q d (x / q)

private def decodePM (q d x : Nat) : PolyMod := pmTrim q (decodePMRaw q d x)

private theorem encodePM_lt {q : Nat} (hq : 0 < q) : ∀ (d : Nat) (P : PolyMod),
    encodePM q d P < q ^ d
  | 0, _ => Nat.zero_lt_one
  | d + 1, [] => by
    have : 0 < q ^ (d + 1) := by
      rw [Nat.pow_succ]; exact Nat.mul_pos (Nat.pow_pos hq) hq
    exact this
  | d + 1, c :: cs => by
    change c % q + q * encodePM q d cs < q ^ d * q
    have h1 : c % q < q := Nat.mod_lt c hq
    have h2 : encodePM q d cs + 1 ≤ q ^ d := encodePM_lt hq d cs
    have h3 : c % q + q * encodePM q d cs < q + q * encodePM q d cs := Nat.add_lt_add_right h1 _
    have h4 : q + q * encodePM q d cs = q * (encodePM q d cs + 1) := by
      rw [Nat.mul_succ, Nat.add_comm]
    rw [h4] at h3
    rw [Nat.mul_comm (q ^ d) q]
    exact Nat.lt_of_lt_of_le h3 (Nat.mul_le_mul_left q h2)

private theorem add_mul_mod_local {q a b : Nat} (ha : a < q) :
    (a + q * b) % q = a := by
  rw [Nat.add_comm, Nat.mul_add_mod]
  exact Nat.mod_eq_of_lt ha

private theorem decodePM_len_le (q d x : Nat) : (decodePM q d x).length ≤ d := by
  have hraw : ∀ k y, (decodePMRaw q k y).length = k := by
    intro k; induction k with
    | zero => intro _; rfl
    | succ m ih => intro y; exact congrArg Nat.succ (ih (y / q))
  exact Nat.le_trans (pmTrim_len_le q (decodePMRaw q d x)) (Nat.le_of_eq (hraw d x))

private theorem encodePM_trim {q : Nat} (hq : 0 < q) : ∀ (d : Nat) (P : PolyMod),
    encodePM q d (pmTrim q P) = encodePM q d P
  | 0, _ => rfl
  | _ + 1, [] => rfl
  | d + 1, c :: cs => by
    rw [pmTrim_cons]
    have ih := encodePM_trim hq d cs
    cases hcs : pmTrim q cs with
    | nil =>
      rw [hcs, encodePM_nil] at ih
      have h0 : encodePM q d cs = 0 := ih.symm
      change encodePM q (d + 1) (match c % q with | 0 => [] | r + 1 => [r + 1]) = c % q + q * encodePM q d cs
      rw [h0, Nat.mul_zero, Nat.add_zero]
      cases hc : c % q with
      | zero => rfl
      | succ r =>
        change (r + 1) % q + q * encodePM q d [] = r + 1
        rw [encodePM_nil, Nat.mul_zero, Nat.add_zero, ← hc, Nat.mod_mod, hc]
    | cons t ts =>
      rw [hcs] at ih
      change (c % q) % q + q * encodePM q d (t :: ts) = c % q + q * encodePM q d cs
      rw [Nat.mod_mod, ih]

private theorem encodePM_decodePM {q : Nat} (hq : 0 < q) : ∀ (d x : Nat),
    x < q ^ d → encodePM q d (decodePM q d x) = x
  | 0, x, hx => (Nat.lt_one_iff.mp hx).symm
  | d + 1, x, hx => by
    rw [decodePM, encodePM_trim hq]
    change (x % q) % q + q * encodePM q d (decodePMRaw q d (x / q)) = x
    rw [Nat.mod_mod]
    have hdiv_lt : x / q < q ^ d := by
      apply nat_lt_of_mul_lt_mul_left (a := q)
      have hle : q * (x / q) ≤ x := by
        have hdm := Nat.div_add_mod x q
        have h1 : q * (x / q) ≤ q * (x / q) + x % q := Nat.le_add_right _ _
        rw [hdm] at h1; exact h1
      rw [Nat.mul_comm q (q ^ d)]
      exact Nat.lt_of_le_of_lt hle hx
    have ih := encodePM_decodePM hq d (x / q) hdiv_lt
    unfold decodePM at ih
    rw [encodePM_trim hq] at ih
    rw [ih, Nat.add_comm]
    exact Nat.div_add_mod x q

private theorem decodePM_encodePM {q : Nat} (hq : 0 < q) : ∀ (d : Nat) (P : PolyMod),
    pmTrim q P = P → P.length ≤ d → decodePM q d (encodePM q d P) = P
  | 0, [], _, _ => rfl
  | 0, _ :: _, _, hlen => False.elim (Nat.not_succ_le_zero _ hlen)
  | d + 1, [], _, _ => by
    rw [encodePM_nil]
    unfold decodePM
    refine pmTrim_nil_of_coeff_zero _ (fun j => ?_)
    have hzero : ∀ k i, pmCoeff (decodePMRaw q k 0) i = 0 := by
      intro k; induction k with
      | zero => intro _; rfl
      | succ m ihm =>
        intro i; cases i with
        | zero => exact Nat.zero_mod q
        | succ i' => change pmCoeff (decodePMRaw q m (0 / q)) i' = 0; rw [Nat.zero_div]; exact ihm i'
    rw [hzero (d + 1) j, Nat.zero_mod]
  | d + 1, c :: cs, htr, hlen => by
    have hclt : c < q := pmCoeff_lt_of_trim hq htr 0
    have hcmod : c % q = c := Nat.mod_eq_of_lt hclt
    have henc : encodePM q (d + 1) (c :: cs) = c + q * encodePM q d cs := by
      change c % q + q * encodePM q d cs = c + q * encodePM q d cs
      rw [hcmod]
    have hmod : (c + q * encodePM q d cs) % q = c := add_mul_mod_local hclt
    have hdiv : (c + q * encodePM q d cs) / q = encodePM q d cs := by
      have := Nat.div_add_mod (c + q * encodePM q d cs) q
      rw [hmod] at this
      have h1 : q * ((c + q * encodePM q d cs) / q) = q * encodePM q d cs := by
        have h2 : q * ((c + q * encodePM q d cs) / q) + c = q * encodePM q d cs + c := by
          rw [this, Nat.add_comm]
        exact Nat.add_right_cancel h2
      cases Nat.lt_or_ge ((c + q * encodePM q d cs) / q) (encodePM q d cs) with
      | inl hlt => exact False.elim (Nat.ne_of_lt (Nat.mul_lt_mul_of_pos_left hlt hq) h1)
      | inr hge =>
        cases Nat.eq_or_lt_of_le hge with
        | inl heq => exact heq.symm
        | inr hgt => exact False.elim (Nat.ne_of_gt (Nat.mul_lt_mul_of_pos_left hgt hq) h1)
    have hcs_tr : pmTrim q cs = cs := by
      rw [pmTrim_cons] at htr
      cases hcs : pmTrim q cs with
      | nil =>
        rw [hcs] at htr
        cases hc : c % q with
        | zero => rw [hc] at htr; cases htr
        | succ _ => rw [hc] at htr; injection htr with _ hcs0
      | cons t ts =>
        rw [hcs] at htr; injection htr with _ hcs1
    have ih := decodePM_encodePM hq d cs hcs_tr (Nat.le_of_succ_le_succ hlen)
    unfold decodePM at ih ⊢
    rw [henc]
    change pmTrim q (((c + q * encodePM q d cs) % q) :: decodePMRaw q d ((c + q * encodePM q d cs) / q)) = c :: cs
    rw [hmod, hdiv, pmTrim_cons, ih]
    rw [pmTrim_cons, hcs_tr] at htr
    exact htr

/-- **Finite-Field Fermat's Little Theorem in `𝔽_q[t]/(g)` (`g` irreducible of degree `d`):**
    For EVERY `a : PolyMod`, `a^(q^d) ≡ a (mod g)`! -/
theorem fp_field_fermat {q : Nat} {g : PolyMod} (hg : fpIsIrred q g) (a : PolyMod) :
    pmCong q g (pmPow q a (q ^ pmDeg g)) a := by
  have hq := hg.1
  have hq2 : 2 ≤ q := hq.1
  have hq0 : 0 < q := Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) hq2
  let d := pmDeg g
  have hd1 : 1 ≤ d := hg.2.2.1
  have hqd_ge2 : 2 ≤ q ^ d := by
    have h1 : q ^ 1 ≤ q ^ d := Nat.pow_le_pow_right hq0 hd1
    rw [Nat.pow_one] at h1
    exact Nat.le_trans hq2 h1
  let N := q ^ d - 1
  have hN_add : N + 1 = q ^ d := Nat.sub_add_cancel (Nat.le_trans (by decide : 1 ≤ 2) hqd_ge2)
  cases hMod : pmMod q a g with
  | nil =>
    have ha0 : pmCong q g a [] := by
      have h1 := pmCong_mod hq2 hg.2.1 hd1 a
      rw [hMod] at h1; exact h1
    have hpow0 : pmCong q g (pmPow q a (q ^ d)) (pmPow q [] (q ^ d)) := pmCong_pow hq0 ha0 (q ^ d)
    rw [pmPow_zero_base (Nat.le_trans (by decide : 1 ≤ 2) hqd_ge2)] at hpow0
    exact pmCong_trans hq0 hpow0 (pmCong_symm hq0 ha0)
  | cons _ _ =>
    have handvd : ¬ pmDvd q g a := fun h => by unfold pmDvd at h; rw [hMod] at h; cases h
    let elem : Fin N → PolyMod := fun i => decodePM q d (i.1 + 1)
    have helem_tr : ∀ i : Fin N, pmTrim q (elem i) = elem i := fun _ => pmTrim_idem q _
    have helem_len : ∀ i : Fin N, (elem i).length ≤ d := fun _ => decodePM_len_le q d _
    have helem_ne : ∀ i : Fin N, elem i ≠ [] := by
      intro i h0
      have h1 := encodePM_decodePM hq0 d (i.1 + 1) (by rw [← hN_add]; exact Nat.succ_lt_succ i.2)
      change encodePM q d (elem i) = i.1 + 1 at h1
      rw [h0, encodePM_nil] at h1
      cases h1
    have helem_ndvd : ∀ i : Fin N, ¬ pmDvd q g (elem i) := by
      intro i hdvd
      have hc : pmCong q g (elem i) [] := by
        obtain ⟨Q, hQ⟩ := (pmDvd_iff_exists_mul hq2 hg.2.1 hd1).mp hdvd
        refine ⟨Q, ?_⟩
        change pmAdd q (elem i) [] = pmMul q Q g
        rw [pmAdd_zero_right, hQ]
      exact helem_ne i (pmEq_of_cong_short hq2 hg.2.1 hd1 (helem_tr i) rfl (helem_len i) (Nat.zero_le d) hc)
    have hmul_ne : ∀ i : Fin N, pmMod q (pmMul q a (elem i)) g ≠ [] := by
      intro i h0
      cases fpIrred_dvd_mul hg h0 with
      | inl h => exact handvd h
      | inr h => exact helem_ndvd i h
    have hmul_enc_pos : ∀ i : Fin N, 1 ≤ encodePM q d (pmMod q (pmMul q a (elem i)) g) := by
      intro i
      have ⟨_, hRtr, hRlen⟩ := pmDivMod_correct hq2 hg.2.1 hd1 (pmMul q a (elem i))
      cases hE : encodePM q d (pmMod q (pmMul q a (elem i)) g) with
      | succ _ => exact Nat.succ_pos _
      | zero =>
        have hdec := decodePM_encodePM hq0 d _ hRtr hRlen
        rw [hE] at hdec
        have h0 : decodePM q d 0 = [] := by
          have hde := decodePM_encodePM hq0 d [] rfl (Nat.zero_le d)
          rw [encodePM_nil] at hde; exact hde
        rw [h0] at hdec
        exact False.elim (hmul_ne i hdec.symm)
    let mulMap : Fin N → Fin N := fun i =>
      ⟨encodePM q d (pmMod q (pmMul q a (elem i)) g) - 1, by
        have hlt := encodePM_lt hq0 d (pmMod q (pmMul q a (elem i)) g)
        rw [← hN_add] at hlt
        have hpos := hmul_enc_pos i
        have := Nat.sub_lt_sub_right hpos hlt
        rw [Nat.add_sub_cancel] at this; exact this⟩
    have hmulMap_elem : ∀ i : Fin N, elem (mulMap i) = pmMod q (pmMul q a (elem i)) g := by
      intro i
      have ⟨_, hRtr, hRlen⟩ := pmDivMod_correct hq2 hg.2.1 hd1 (pmMul q a (elem i))
      dsimp only [elem, mulMap]
      rw [Nat.sub_add_cancel (hmul_enc_pos i)]
      exact decodePM_encodePM hq0 d _ hRtr hRlen
    have hmulMap_inj : ∀ i j : Fin N, mulMap i = mulMap j → i = j := by
      intro i j hij
      have hmod_eq : pmMod q (pmMul q a (elem i)) g = pmMod q (pmMul q a (elem j)) g := by
        rw [← hmulMap_elem i, ← hmulMap_elem j, hij]
      have hc1 := pmCong_mod hq2 hg.2.1 hd1 (pmMul q a (elem i))
      have hc2 := pmCong_mod hq2 hg.2.1 hd1 (pmMul q a (elem j))
      rw [hmod_eq] at hc1
      have hcmul : pmCong q g (pmMul q a (elem i)) (pmMul q a (elem j)) :=
        pmCong_trans hq0 hc1 (pmCong_symm hq0 hc2)
      obtain ⟨U, V, hbez⟩ := fpBezout_of_irred hg handvd
      have hcU : pmCong q g (pmMul q U (pmMul q a (elem i))) (pmMul q U (pmMul q a (elem j))) :=
        pmCong_mul hq0 (pmCong_refl hq0 g U) hcmul
      have hUa : ∀ X, pmCong q g (pmMul q U (pmMul q a X)) X := by
        intro X
        rw [← pmMul_assoc]
        refine ⟨pmNeg q (pmMul q V X), ?_⟩
        have h1 : pmAdd q (pmMul q (pmMul q U a) X) (pmMul q (pmMul q V X) g) = pmTrim q X := by
          rw [pmMul_assoc q V X g, pmMul_comm q X g, ← pmMul_assoc q V g X, ← pmMul_add_left, hbez, pmMul_one_left]
        rw [pmMul_neg_left hq0]
        have h3 : pmAdd q (pmSub q (pmMul q (pmMul q U a) X) X) (pmMul q (pmMul q V X) g) = [] := by
          unfold pmSub
          rw [pmAdd_assoc, pmAdd_comm q (pmNeg q X), ← pmAdd_assoc, h1, pmAdd_trim_left, pmAdd_neg_self hq0]
        have h4 := congrArg (pmAdd q (pmNeg q (pmMul q (pmMul q V X) g))) h3
        rw [pmAdd_zero_right, pmTrim_pmNeg, pmAdd_comm q (pmNeg q _), pmAdd_assoc,
            pmAdd_neg_self hq0, pmAdd_zero_right, pmTrim_pmSub] at h4
        exact h4
      have hcel : pmCong q g (elem i) (elem j) :=
        pmCong_trans hq0 (pmCong_symm hq0 (hUa (elem i))) (pmCong_trans hq0 hcU (hUa (elem j)))
      have heq_el := pmEq_of_cong_short hq2 hg.2.1 hd1 (helem_tr i) (helem_tr j) (helem_len i) (helem_len j) hcel
      have henc_eq := congrArg (encodePM q d) heq_el
      rw [encodePM_decodePM hq0 d (i.1 + 1) (by rw [← hN_add]; exact Nat.succ_lt_succ i.2),
          encodePM_decodePM hq0 d (j.1 + 1) (by rw [← hN_add]; exact Nat.succ_lt_succ j.2)] at henc_eq
      exact Fin.ext (Nat.succ.inj henc_eq)
    -- Product over all nonzero elements:
    let P_all := pmProdFin q N elem
    have hP_ndvd : ¬ pmDvd q g P_all := by
      intro hdvd
      obtain ⟨i, hi⟩ := fpIrred_dvd_prodFin hg N elem hdvd
      exact helem_ndvd i hi
    have hbij : pmProdFin q N (fun i => elem (mulMap i)) = P_all :=
      pmProdFin_bij hq2 N mulMap hmulMap_inj elem
    have hcong_prod : pmCong q g (pmProdFin q N (fun i => pmMul q a (elem i))) P_all := by
      rw [← hbij]
      refine pmProdFin_cong hq0 N _ _ (fun i => ?_)
      rw [hmulMap_elem i]
      exact pmCong_mod hq2 hg.2.1 hd1 (pmMul q a (elem i))
    rw [pmProdFin_scale hq2 a N elem] at hcong_prod
    -- Multiply by Bézout inverse of P_all mod g:
    obtain ⟨U, V, hbez⟩ := fpBezout_of_irred hg hP_ndvd
    have hc1 : pmCong q g (pmMul q (pmPow q a N) (pmMul q P_all U)) (pmMul q P_all U) := by
      rw [← pmMul_assoc]
      exact pmCong_mul hq0 hcong_prod (pmCong_refl hq0 g U)
    have hPU : pmCong q g (pmMul q P_all U) [1] := by
      refine ⟨pmNeg q V, ?_⟩
      rw [pmMul_neg_left hq0, pmMul_comm q P_all U]
      have h3 : pmAdd q (pmSub q (pmMul q U P_all) [1]) (pmMul q V g) = [] := by
        unfold pmSub
        rw [pmAdd_assoc, pmAdd_comm q (pmNeg q [1]), ← pmAdd_assoc, hbez, pmAdd_neg_self hq0]
      have h4 := congrArg (pmAdd q (pmNeg q (pmMul q V g))) h3
      rw [pmAdd_zero_right, pmTrim_pmNeg, pmAdd_comm q (pmNeg q _), pmAdd_assoc,
          pmAdd_neg_self hq0, pmAdd_zero_right, pmTrim_pmSub] at h4
      exact h4
    have hc2 : pmCong q g (pmPow q a N) [1] := by
      have hL : pmCong q g (pmPow q a N) (pmMul q (pmPow q a N) (pmMul q P_all U)) := by
        have := pmCong_mul hq0 (pmCong_refl hq0 g (pmPow q a N)) (pmCong_symm hq0 hPU)
        rw [pmMul_one_right, pmTrim_pmPow hq2] at this
        exact this
      exact pmCong_trans hq0 hL (pmCong_trans hq0 hc1 hPU)
    have hfinal := pmCong_mul hq0 hc2 (pmCong_refl hq0 g a)
    rw [pmMul_one_left] at hfinal
    have hpow_eq : pmMul q (pmPow q a N) a = pmPow q a (q ^ d) := by
      rw [← hN_add]; rfl
    rw [hpow_eq] at hfinal
    exact pmCong_trans hq0 hfinal (pmCong_of_trim_eq hq0 g (pmTrim_idem q a))

/-! ### Factorization of `t^q - t = ∏_{a=0}^{q-1} (t - a)` in `𝔽_q[t]` -/

private theorem pmEvalNat_pmProdFin {M : Nat} (hM : 2 ≤ M) :
    ∀ (n : Nat) (f : Fin n → PolyMod) (a : Nat),
    pmEvalNat M (pmProdFin M n f) a =
      match n with
      | 0 => 1
      | k + 1 => (pmEvalNat M (pmProdFin M k (fun i => f ⟨i.1, Nat.lt_succ_of_lt i.2⟩)) a *
                  pmEvalNat M (f ⟨k, Nat.lt_succ_self k⟩) a) % M
  | 0, _, a => by
    change (1 + a * 0) % M = 1
    rw [Nat.mul_zero, Nat.add_zero, Nat.mod_eq_of_lt hM]
  | k + 1, f, a => pmEvalNat_mul (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) hM) _ _ a

private theorem pmEvalNat_pmLin_ne_zero {q : Nat} (hq : 2 ≤ q) {i a : Nat}
    (hia : i < a) (haq : a < q) : pmEvalNat q (pmLin q i) a ≠ 0 := by
  have hiq : i < q := Nat.lt_trans hia haq
  have h1 : pmEvalNat q (pmLin q i) a = ((q - i) + a) % q := by
    unfold pmLin
    change ((q - i % q) % q + a * ((1 + a * 0) % q)) % q = ((q - i) + a) % q
    rw [Nat.mod_eq_of_lt hiq, Nat.mul_zero, Nat.add_zero, Nat.mod_eq_of_lt hq, Nat.mul_one]
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  rw [h1]
  have h2 : (q - i) + a = q + (a - i) := by
    have hle1 : i ≤ q := Nat.le_of_lt hiq
    have hle2 : i ≤ a := Nat.le_of_lt hia
    have hs1 := Nat.sub_add_cancel hle1
    have hs2 := Nat.sub_add_cancel hle2
    -- (q - i) + a + i = q + a = q + (a - i) + i
    have h3 : ((q - i) + a) + i = (q + (a - i)) + i := by
      rw [Nat.add_right_comm, hs1, Nat.add_assoc, hs2]
    exact Nat.add_right_cancel h3
  rw [h2, Nat.add_mod_left]
  have hlt : a - i < q := Nat.lt_of_le_of_lt (Nat.sub_le a i) haq
  rw [Nat.mod_eq_of_lt hlt]
  intro h0
  exact Nat.not_le_of_gt hia (Nat.le_of_sub_eq_zero h0)

private theorem pmProdFin_pmLin_monic {M : Nat} (hM : 2 ≤ M) :
    ∀ n : Nat, pmIsMonic M (pmProdFin M n (fun i => pmLin M i.1)) ∧
               (pmProdFin M n (fun i => pmLin M i.1)).length = n + 1
  | 0 => by
    refine ⟨⟨pmTrim_one hM, Nat.le_refl 1, ?_⟩, rfl⟩
    unfold pmLead pmDeg; exact (Nat.mod_eq_of_lt hM).symm
  | n + 1 => by
    have ⟨hPmon, hPlen⟩ := pmProdFin_pmLin_monic hM n
    have ⟨hLmon, _⟩ := pmLin_monic hM n
    have ⟨hm, hl⟩ := pmMul_monic_monic hM hPmon hLmon
    refine ⟨hm, ?_⟩
    change (pmMul M (pmProdFin M n (fun i => pmLin M i.1)) (pmLin M n)).length = n + 1 + 1
    rw [hl, hPlen]; rfl

private theorem pmLin_prod_exists_mul_tq_sub_t {q : Nat} (hq : IsPrimeNat q) :
    ∀ n : Nat, n ≤ q →
      ∃ Q : PolyMod, pmMul q Q (pmProdFin q n (fun i => pmLin q i.1)) = pmSub q (pmPow q pmT q) pmT := by
  have hq2 := hq.1
  have hq0 : 0 < q := Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) hq2
  intro n; induction n with
  | zero =>
    intro _
    refine ⟨pmSub q (pmPow q pmT q) pmT, ?_⟩
    change pmMul q (pmSub q (pmPow q pmT q) pmT) [1] = _
    rw [pmMul_one_right, pmTrim_pmSub]
  | succ k ih =>
    intro hk1
    obtain ⟨Q, hQ⟩ := ih (Nat.le_of_lt hk1)
    let Pk := pmProdFin q k (fun i => pmLin q i.1)
    have hFq_eval : pmEvalNat q (pmSub q (pmPow q pmT q) pmT) k = 0 := by
      rw [pmEvalNat_sub hq0, pmEvalNat_pow hq2, pmEvalNat_pmT, fermat_little_mod_prime hq (k % q),
          Nat.mod_mod]
      have hmn := mod_add_neg_zero hq0 (a := k % q)
      rw [Nat.mod_mod] at hmn
      exact hmn
    have hPk_ne : pmEvalNat q Pk k ≠ 0 := by
      have hgen : ∀ m : Nat, m ≤ k →
          pmEvalNat q (pmProdFin q m (fun i => pmLin q i.1)) k ≠ 0 := by
        intro m; induction m with
        | zero =>
          intro _
          rw [pmEvalNat_pmProdFin hq2 0]
          exact Nat.one_ne_zero
        | succ r ihr =>
          intro hrk h0
          rw [pmEvalNat_pmProdFin hq2 (r + 1)] at h0
          have hdvd : q ∣ pmEvalNat q (pmProdFin q r (fun i => pmLin q i.1)) k * pmEvalNat q (pmLin q r) k :=
            Nat.dvd_of_mod_eq_zero h0
          cases prime_dvd_mul hq hdvd with
          | inl h1 =>
            have hlt : pmEvalNat q (pmProdFin q r (fun i => pmLin q i.1)) k < q := by
              cases hP : pmProdFin q r (fun i => pmLin q i.1) with
              | nil => exact hq0
              | cons _ _ => exact Nat.mod_lt _ hq0
            have hm0 := Nat.mod_eq_zero_of_dvd h1
            rw [Nat.mod_eq_of_lt hlt] at hm0
            exact ihr (Nat.le_of_lt hrk) hm0
          | inr h2 =>
            have hlt : pmEvalNat q (pmLin q r) k < q := Nat.mod_lt _ hq0
            have hm0 := Nat.mod_eq_zero_of_dvd h2
            rw [Nat.mod_eq_of_lt hlt] at hm0
            exact pmEvalNat_pmLin_ne_zero hq2 hrk hk1 hm0
      exact hgen k (Nat.le_refl k)
    have hQ_eval : pmEvalNat q Q k = 0 := by
      have hev := congrArg (fun X => pmEvalNat q X k) hQ
      rw [pmEvalNat_mul hq0, hFq_eval] at hev
      have hdvd : q ∣ pmEvalNat q Q k * pmEvalNat q Pk k := Nat.dvd_of_mod_eq_zero hev
      cases prime_dvd_mul hq hdvd with
      | inr hPk_dvd =>
        have hlt : pmEvalNat q Pk k < q := by
          cases hP : Pk with | nil => exact hq0 | cons _ _ => exact Nat.mod_lt _ hq0
        have hm0 := Nat.mod_eq_zero_of_dvd hPk_dvd
        rw [Nat.mod_eq_of_lt hlt] at hm0
        exact False.elim (hPk_ne hm0)
      | inl hQ_dvd =>
        have hlt : pmEvalNat q Q k < q := by
          cases Q with | nil => exact hq0 | cons _ _ => exact Nat.mod_lt _ hq0
        have hm0 := Nat.mod_eq_zero_of_dvd hQ_dvd
        rw [Nat.mod_eq_of_lt hlt] at hm0
        exact hm0
    have hdvdQ : pmDvd q (pmLin q k) Q := (pmDvd_pmLin_iff hq2 Q k).mpr hQ_eval
    have ⟨hLmon, hLdeg⟩ := pmLin_monic hq2 k
    obtain ⟨Q', hQ'⟩ := (pmDvd_iff_exists_mul hq2 hLmon (by rw [hLdeg]; exact Nat.le_refl 1)).mp hdvdQ
    refine ⟨Q', ?_⟩
    change pmMul q Q' (pmMul q Pk (pmLin q k)) = _
    rw [pmMul_comm q Pk (pmLin q k), ← pmMul_assoc, hQ', pmMul_trim_left, hQ]

private theorem tq_sub_t_eq_prod_pmLin {q : Nat} (hq : IsPrimeNat q) :
    pmSub q (pmPow q pmT q) pmT = pmProdFin q q (fun i => pmLin q i.1) := by
  have hq2 := hq.1
  have hq0 : 0 < q := Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) hq2
  obtain ⟨Q, hQ⟩ := pmLin_prod_exists_mul_tq_sub_t hq q (Nat.le_refl q)
  have ⟨hPmon, hPlen⟩ := pmProdFin_pmLin_monic hq2 q
  -- Compute coeff q and coeffs > q of Fq = t^q - t:
  have hFq_coeff_q : pmCoeff (pmSub q (pmPow q pmT q) pmT) q = 1 := by
    rw [pmCoeff_pmSub, pmCoeff_pmPow_pmT hq2 q q, ite_pos rfl,
        pmCoeff_ge_len pmT q hq2, Nat.zero_mod, Nat.sub_zero, Nat.mod_self,
        Nat.add_zero, Nat.mod_eq_of_lt hq2]
  have hFq_zero_above : ∀ j, q + 1 ≤ j → pmCoeff (pmSub q (pmPow q pmT q) pmT) j = 0 := by
    intro j hj
    rw [pmCoeff_pmSub, pmCoeff_pmPow_pmT hq2 q j, ite_neg (Nat.ne_of_gt hj),
        pmCoeff_ge_len pmT j (Nat.le_trans hq2 (Nat.le_trans (Nat.le_succ q) hj)),
        Nat.zero_mod, Nat.sub_zero, Nat.mod_self, Nat.add_zero, Nat.zero_mod]
  have hFq_len_le : (pmSub q (pmPow q pmT q) pmT).length ≤ q + 1 := by
    rw [← pmTrim_pmSub q (pmPow q pmT q) pmT]
    exact pmTrim_len_le_of_zero_above _ (q + 1) (fun j hj => by rw [hFq_zero_above j hj, Nat.zero_mod])
  have hFq_len_ge : q + 1 ≤ (pmSub q (pmPow q pmT q) pmT).length := by
    cases Nat.lt_or_ge (pmSub q (pmPow q pmT q) pmT).length (q + 1) with
    | inr hge => exact hge
    | inl hlt =>
      have h0 := pmCoeff_ge_len (pmSub q (pmPow q pmT q) pmT) q (Nat.le_of_lt_succ hlt)
      rw [hFq_coeff_q] at h0; cases h0
  have hFq_len : (pmSub q (pmPow q pmT q) pmT).length = q + 1 := Nat.le_antisymm hFq_len_le hFq_len_ge
  have hQne : pmTrim q Q ≠ [] := by
    intro h0
    rw [← pmMul_trim_left, h0, pmMul_zero_left] at hQ
    rw [← hQ] at hFq_len; cases hFq_len
  have ⟨hlen, hlead⟩ := pmMul_monic_right_len hq2 (pmTrim_idem q Q) hQne hPmon
  rw [pmMul_trim_left, hQ, hFq_len, hPlen] at hlen
  have hQlen : (pmTrim q Q).length = 1 := by
    have h1 := congrArg (· + 1) hlen
    have hpos : 1 ≤ (pmTrim q Q).length + (q + 1) := Nat.le_add_left 1 _
    rw [Nat.sub_add_cancel hpos] at h1
    have h2 : (q + 1) + 1 = 1 + (q + 1) := Nat.add_comm (q + 1) 1
    rw [h2] at h1
    exact Nat.add_right_cancel h1.symm
  have hQeq1 : pmTrim q Q = [1] := by
    cases hQt : pmTrim q Q with
    | nil => exact False.elim (hQne hQt)
    | cons c cs =>
      cases cs with
      | cons _ _ => rw [hQt] at hQlen; cases hQlen
      | nil =>
        rw [pmMul_trim_left, hQ, hQt] at hlead
        have hc1 : c = 1 := by
          change pmLead (pmSub q (pmPow q pmT q) pmT) = c at hlead
          rw [← hlead]; unfold pmLead pmDeg; rw [hFq_len, Nat.succ_sub_one]; exact hFq_coeff_q
        rw [hc1]
  rw [← hQ, ← pmMul_trim_left, hQeq1, pmMul_one_left, hPmon.1]

/-! ### Main Theorem 1: Rabin's Prime-Degree Irreducibility Theorem (`fpIsIrred_of_rabin_prime`) -/

/-- **THEOREM (Rabin's Irreducibility Theorem at Prime Degree `p`):**
    Let `q` be prime, `p` be prime, and `F ∈ 𝔽_q[t]` be monic of degree `p`. If:
    1. `F` has NO root in `𝔽_q`: `∀ a < q, pmEvalNat q F a ≠ 0`, and
    2. `t^(q^p) ≡ t (mod F)` in `𝔽_q[t]` (`pmCong q F (pmPow q pmT (q ^ p)) pmT`),

    then **`F` is irreducible over `𝔽_q`** (`fpIsIrred q F`)! -/
theorem fpIsIrred_of_rabin_prime {q p : Nat} {F : PolyMod}
    (hq : IsPrimeNat q) (hp : IsPrimeNat p)
    (hFmon : pmIsMonic q F) (hFdeg : pmDeg F = p)
    (hNoRoot : ∀ a : Nat, a < q → pmEvalNat q F a ≠ 0)
    (hFrob : pmCong q F (pmPow q pmT (q ^ p)) pmT) :
    fpIsIrred q F := by
  have hq2 := hq.1
  have hq0 : 0 < q := Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) hq2
  have hp1 : 1 ≤ p := Nat.le_trans (by decide : 1 ≤ 2) hp.1
  refine ⟨hq, hFmon, by rw [hFdeg]; exact hp1, ?_⟩
  intro A B hAmon hBmon hAB
  cases hAl : A.length with
  | zero => have hA0 := hAmon.2.1; rw [hAl] at hA0; cases hA0
  | succ a' =>
    cases a' with
    | zero =>
      cases A with
      | nil => cases hAl
      | cons c cs =>
        cases cs with
        | cons _ _ => cases hAl
        | nil =>
          have hc : c = 1 := hAmon.2.2.trans (Nat.mod_eq_of_lt hq2)
          exact Or.inl (by rw [hc])
    | succ a'' =>
      cases hBl : B.length with
      | zero => have hB0 := hBmon.2.1; rw [hBl] at hB0; cases hB0
      | succ b' =>
        cases b' with
        | zero =>
          cases B with
          | nil => cases hBl
          | cons c cs =>
            cases cs with
            | cons _ _ => cases hBl
            | nil =>
              have hc : c = 1 := hBmon.2.2.trans (Nat.mod_eq_of_lt hq2)
              exact Or.inr (by rw [hc])
        | succ b'' =>
          exfalso
          have hAdeg1 : 1 ≤ pmDeg A := by unfold pmDeg; rw [hAl]; exact Nat.succ_pos a''
          have hBdeg1 : 1 ≤ pmDeg B := by unfold pmDeg; rw [hBl]; exact Nat.succ_pos b''
          have ⟨_, hABlen⟩ := pmMul_monic_monic hq2 hAmon hBmon
          rw [hAB] at hABlen
          have hdeg_sum : pmDeg A + pmDeg B = p := by
            rw [← hFdeg]; unfold pmDeg
            rw [hABlen, hAl, hBl]
            change (a'' + 1) + (b'' + 1) = (a'' + 2 + (b'' + 2) - 1) - 1
            rw [Nat.add_succ (a'' + 2), Nat.succ_sub_one, Nat.add_succ (a'' + 2), Nat.succ_sub_one,
                Nat.add_succ, Nat.succ_add, Nat.add_assoc, Nat.add_comm 2 b'', ← Nat.add_assoc]
          have hAdeg_lt : pmDeg A < p := by
            rw [← hdeg_sum]
            exact Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right hBdeg1) (Nat.le_refl _)
          obtain ⟨g, hgirr, hgdvdA⟩ := fpIrred_factor_exists hq A hAmon hAdeg1
          obtain ⟨QA, hQA⟩ := (pmDvd_iff_exists_mul hq2 hgirr.2.1 hgirr.2.2.1).mp hgdvdA
          rw [hAmon.1] at hQA
          have hgdvdF_mul : pmMul q (pmMul q QA B) g = F := by
            rw [pmMul_assoc, pmMul_comm q B g, ← pmMul_assoc, hQA, hAB]
          have hd_le_A : pmDeg g ≤ pmDeg A := by
            have hQAne : pmTrim q QA ≠ [] := by
              intro h0; rw [← pmMul_trim_left, h0, pmMul_zero_left] at hQA
              rw [← hQA] at hAl; cases hAl
            have ⟨hlen, _⟩ := pmMul_monic_right_len hq2 (pmTrim_idem q QA) hQAne hgirr.2.1
            rw [pmMul_trim_left, hQA] at hlen
            have hQpos : 1 ≤ (pmTrim q QA).length := by
              cases hQt : pmTrim q QA with | nil => exact False.elim (hQAne hQt) | cons _ _ => exact Nat.succ_pos _
            unfold pmDeg
            rw [hlen]
            have : g.length ≤ (pmTrim q QA).length + g.length - 1 := by
              have h1 : g.length + 1 ≤ (pmTrim q QA).length + g.length := by
                rw [Nat.add_comm g.length 1]; exact Nat.add_le_add_right hQpos g.length
              exact Nat.le_sub_of_add_le h1
            exact Nat.sub_le_sub_right this 1
          let d := pmDeg g
          have hd1 : 1 ≤ d := hgirr.2.2.1
          have hdp : d < p := Nat.lt_of_le_of_lt hd_le_A hAdeg_lt
          have hFrob_g : pmCong q g (pmPow q pmT (q ^ p)) pmT :=
            pmCong_of_dvd ⟨pmMul q QA B, hgdvdF_mul⟩ hFrob
          have hiter : ∀ e : Nat, pmCong q g (pmPow q pmT (q ^ e)) pmT →
              ∀ m : Nat, pmCong q g (pmPow q pmT (q ^ (m * e))) pmT := by
            intro e he m
            induction m with
            | zero =>
              rw [Nat.zero_mul, Nat.pow_zero, pmPow_one]
              exact pmCong_of_trim_eq hq0 g (pmTrim_idem q pmT)
            | succ k ih =>
              rw [Nat.succ_mul, Nat.pow_add, pmPow_mul hq2]
              exact pmCong_trans hq0 (pmCong_pow hq0 ih (q ^ e)) he
          have hkp : ∀ k, pmCong q g (pmPow q pmT (q ^ (k * p))) pmT := hiter p hFrob_g
          have hmd : ∀ m, pmCong q g (pmPow q pmT (q ^ (m * d))) pmT :=
            hiter d (fp_field_fermat hgirr pmT)
          obtain ⟨m, hm⟩ := exists_mod_inv_of_prime hp hd1 hdp
          let k := (m * d) / p
          have hmd_eq : m * d = k * p + 1 := by
            have h1 := Nat.div_add_mod (m * d) p
            rw [hm, Nat.mul_comm] at h1
            exact h1.symm
          have htq_cong : pmCong q g (pmPow q pmT q) pmT := by
            have h1 : pmCong q g (pmPow q pmT (q ^ (m * d))) pmT := hmd m
            rw [hmd_eq, Nat.pow_succ, pmPow_mul hq2] at h1
            have h2 : pmCong q g (pmPow q (pmPow q pmT (q ^ (k * p))) q) (pmPow q pmT q) :=
              pmCong_pow hq0 (hkp k) q
            exact pmCong_trans hq0 (pmCong_symm hq0 h2) h1
          have hgdvd_tq : pmDvd q g (pmSub q (pmPow q pmT q) pmT) :=
            (pmCong_iff_dvd_sub hq2 hgirr.2.1 hd1).mp htq_cong
          rw [tq_sub_t_eq_prod_pmLin hq] at hgdvd_tq
          obtain ⟨a, ha_dvd⟩ := fpIrred_dvd_prodFin hgirr q (fun i => pmLin q i.1) hgdvd_tq
          obtain ⟨QL, hQL⟩ := (pmDvd_iff_exists_mul hq2 hgirr.2.1 hd1).mp ha_dvd
          have ⟨hLmon, _⟩ := pmLin_monic hq2 a.1
          rw [hLmon.1] at hQL
          -- Evaluate hQL at a.1: (pmEvalNat q QL a.1 * pmEvalNat q g a.1) % q = 0!
          -- Better: since g has length ≥ 2 and pmLin has length 2, QL is a nonzero constant => g = pmLin q a.1!
          have hQLne : pmTrim q QL ≠ [] := by
            intro h0
            rw [← pmMul_trim_left, h0, pmMul_zero_left] at hQL
            cases hQL
          have ⟨hlenL, hleadL⟩ := pmMul_monic_right_len hq2 (pmTrim_idem q QL) hQLne hgirr.2.1
          rw [pmMul_trim_left, hQL] at hlenL
          have hgle2 : 2 ≤ g.length := by
            have := Nat.add_le_add_right hd1 1
            unfold d pmDeg at this
            rw [Nat.sub_add_cancel hgirr.2.1.2.1] at this; exact this
          have hQLpos : 1 ≤ (pmTrim q QL).length := by
            cases hQt : pmTrim q QL with | nil => exact False.elim (hQLne hQt) | cons _ _ => exact Nat.succ_pos _
          have hQLlen1 : (pmTrim q QL).length = 1 := by
            have h2 : (pmTrim q QL).length + 2 - 1 ≤ (pmTrim q QL).length + g.length - 1 :=
              Nat.sub_le_sub_right (Nat.add_le_add_left hgle2 _) 1
            rw [← hlenL] at h2
            change (pmTrim q QL).length + 1 ≤ 2 at h2
            exact Nat.le_antisymm (Nat.le_of_succ_le_succ h2) hQLpos
          have hQL1 : pmTrim q QL = [1] := by
            cases hQt : pmTrim q QL with
            | nil => exact False.elim (hQLne hQt)
            | cons c cs =>
              cases cs with
              | cons _ _ => rw [hQt] at hQLlen1; cases hQLlen1
              | nil =>
                rw [pmMul_trim_left, hQL, hQt] at hleadL
                have hc1 : c = 1 := by
                  change pmLead (pmLin q a.1) = c at hleadL
                  rw [← hleadL]; rfl
                rw [hc1]
          have hg_eq_L : g = pmLin q a.1 := by
            rw [← hQL, ← pmMul_trim_left, hQL1, pmMul_one_left, hgirr.2.1.1]
          -- Evaluate F = (QA * B) * g at a.1:
          have hFa0 : pmEvalNat q F a.1 = 0 := by
            rw [← hgdvdF_mul, hg_eq_L, pmEvalNat_mul hq0, pmEvalNat_pmLin hq0 a.1,
                Nat.mul_zero, Nat.zero_mod]
          exact hNoRoot a.1 a.2 hFa0

/-- **COROLLARY (Prime-Degree Rabin Lifting to `ℤ[t]`):**
    Under the hypotheses of `fpIsIrred_of_rabin_prime` applied to `pmOfPoly q F` (with `F : ZPoly` monic),
    `F` is BOTH `𝔽_q[t]`-irreducible AND monic `ℤ[t]`-irreducible (with zero nontrivial intermediate
    subfield degrees)! -/
theorem int_monic_irred_of_rabin_prime {q p : Nat} {F : ZPoly}
    (hq : IsPrimeNat q) (hp : IsPrimeNat p)
    (hFmon : pmIsMonic q (pmOfPoly q F)) (hFdeg : pmDeg (pmOfPoly q F) = p)
    (hNoRoot : ∀ a : Nat, a < q → pmEvalNat q (pmOfPoly q F) a ≠ 0)
    (hFrob : pmCong q (pmOfPoly q F) (pmPow q pmT (q ^ p)) pmT) :
    fpIsIrred q (pmOfPoly q F) ∧
    (∀ A B : ZPoly, zPolyIsMonic A → zPolyIsMonic B → polyMul A B = F → A = [1] ∨ B = [1]) ∧
    (∀ m : Nat, 1 < m → m < p → ¬ (m ∣ p)) := by
  have hirr := fpIsIrred_of_rabin_prime hq hp hFmon hFdeg hNoRoot hFrob
  exact ⟨hirr,
         fun A B hA hB hM => int_monic_irred_of_fpIsIrred hirr A B hA hB hM,
         no_intermediate_subfield_degree_of_prime hp⟩

/-! ============================================================================
## SECTION 3: VERIFIED KRONECKER-PACKED `Nat` FROBENIUS ENGINE (`[propext]`-ONLY)
============================================================================ -/

/-- Limb bit-width `W = 60` (`KBase = 2^60 ≈ 1.15 × 10^18`), giving > 19× carry headroom
    even for degree-1277 Brent–Kung compositions at `q = 7879` with zero leaf reductions. -/
def KWidth : Nat := 60
def KBase  : Nat := 2 ^ KWidth
def KBase2 : Nat := KBase * KBase
def KBase3 : Nat := KBase2 * KBase
def KBase4 : Nat := KBase2 * KBase2
def KBase5 : Nat := KBase4 * KBase
def KBase6 : Nat := KBase4 * KBase2
def KBase7 : Nat := KBase4 * KBase3
def KBase8 : Nat := KBase4 * KBase4

/-- Compact 16-bit packing base (`2^16 = 0x10000`, 4 hex digits per coefficient) for checkpoints. -/
def PBase : Nat := 2 ^ 16

/-- Tail-recursive binary exponentiation (never hits Lean's `Nat.pow` 256 threshold). -/
def fastPowLoop : Nat → Nat → Nat → Nat → Nat
  | 0, _, _, acc => acc
  | fuel + 1, b, e, acc =>
    match e == 0 with
    | true => acc
    | false =>
      let acc' := match e % 2 == 1 with | true => acc * b | false => acc
      fastPowLoop fuel (b * b) (e / 2) acc'

def fastPow (b e : Nat) : Nat := fastPowLoop 20 b e 1

/-- Build descending squaring list `[cur^(2^(k-1)), ..., cur^2, cur]` prefixed onto `acc`. -/
def buildSplitPows : Nat → Nat → List Nat → List Nat
  | 0, _, acc => acc
  | k + 1, cur, acc => buildSplitPows k (cur * cur) (cur :: acc)

/-- Unpack a compact base-`2^16` hex literal into base-`KBase` (`2^60`) in `O(log p)` depth. -/
def unpackTree : List Nat → List Nat → Nat → Nat
  | [], [], x => x
  | ps :: pss, ks :: kss, x =>
    match x == 0 with
    | true => 0
    | false => unpackTree pss kss (x % ps) + ks * unpackTree pss kss (x / ps)
  | _, _, _ => 0

/-- Flat 8-limb modular reduction (zero recursion, zero `Nat.land`). -/
def mod8 (q x : Nat) : Nat :=
  match x == 0 with
  | true => 0
  | false =>
    (x % KBase % q) +
    KBase * ((x / KBase % KBase % q) +
    KBase * ((x / KBase2 % KBase % q) +
    KBase * ((x / KBase3 % KBase % q) +
    KBase * ((x / KBase4 % KBase % q) +
    KBase * ((x / KBase5 % KBase % q) +
    KBase * ((x / KBase6 % KBase % q) +
    KBase * (x / KBase7 % q)))))))

/-- Balanced binary-tree reduction of all base-`KBase` limbs modulo `q` with `mod8` leaves. -/
def modLimbs8 (q : Nat) : List Nat → Nat → Nat
  | [], x => mod8 q x
  | sp :: sps, x =>
    match x == 0 with
    | true => 0
    | false => modLimbs8 q sps (x % sp) + sp * modLimbs8 q sps (x / sp)

/-- Fold a degree `< 2p - 1` Kronecker product modulo `t^p - t - 1` (so `t^p ≡ t + 1`). -/
def foldTrinom (bp prod : Nat) : Nat :=
  (prod % bp) + (prod / bp) * (KBase + 1)

/-- Kronecker-packed multiplication modulo `(t^p - t - 1, q)`. -/
def kronMul8 (bp q : Nat) (splits : List Nat) (a b : Nat) : Nat :=
  modLimbs8 q splits (foldTrinom bp (a * b))

/-- Tail-recursive binary powering modulo `(t^p - t - 1, q)`. -/
def kronPowLoop8 (bp q : Nat) (splits : List Nat) : Nat → Nat → Nat → Nat → Nat
  | 0, _, _, acc => acc
  | fuel + 1, e, base, acc =>
    match e == 0 with
    | true => acc
    | false =>
      let acc' := match e % 2 == 1 with | true => kronMul8 bp q splits acc base | false => acc
      let base' := kronMul8 bp q splits base base
      kronPowLoop8 bp q splits fuel (e / 2) base' acc'

/-- Balanced binary tree storing `2^kb` baby-step powers of `B`. -/
inductive BTree where
  | leaf (val : Nat)
  | node (l r : BTree)

/-- Build `[cur^(2^(k-1)), ..., cur^2, cur]` prefixed onto `acc`, also returning `cur^(2^k)`. -/
def buildPowRev (bp q : Nat) (splits : List Nat) : Nat → Nat → List Nat → (List Nat × Nat)
  | 0, cur, acc => (acc, cur)
  | k + 1, cur, acc =>
    buildPowRev bp q splits k (kronMul8 bp q splits cur cur) (cur :: acc)

/-- Build balanced baby-step tree of `2^kb` powers from descending squaring list. -/
def buildBabyTree (bp q : Nat) (splits : List Nat) : List Nat → Nat → BTree
  | [], cur => BTree.leaf cur
  | p :: ps, cur =>
    BTree.node (buildBabyTree bp q splits ps cur)
               (buildBabyTree bp q splits ps (kronMul8 bp q splits cur p))

/-- Balanced dot product of a `2^kb`-limb chunk of `a` against the baby-step tree (no intermediate mod). -/
def dotBTree : List Nat → Nat → BTree → Nat
  | [], a, BTree.leaf b => (a % KBase) * b
  | sp :: sps, a, BTree.node l r =>
    match a == 0 with
    | true => 0
    | false => dotBTree sps (a % sp) l + dotBTree sps (a / sp) r
  | _, _, _ => 0

/-- Balanced giant-step modular composition tree (zero leaf reductions!). -/
def compTreeNoLeafMod (bp q : Nat) (splits : List Nat) (babySplits : List Nat) (bt : BTree) :
    List Nat → List Nat → Nat → Nat
  | [], [], a =>
    match a == 0 with
    | true => 0
    | false => dotBTree babySplits a bt
  | asp :: asps, gp :: gps, a =>
    match a == 0 with
    | true => 0
    | false =>
      let lo := compTreeNoLeafMod bp q splits babySplits bt asps gps (a % asp)
      let hi := compTreeNoLeafMod bp q splits babySplits bt asps gps (a / asp)
      match hi == 0 with
      | true => lo
      | false => modLimbs8 q splits (lo + foldTrinom bp (hi * gp))
  | _, _, _ => 0

/-- Brent–Kung balanced-tree modular composition `a(b) mod (t^p - t - 1, q)`. -/
def kronComp8 (bp q : Nat) (splits : List Nat) (kb kg : Nat) (a b : Nat) : Nat :=
  let (babyPowsRev, bGiant) := buildPowRev bp q splits kb b []
  let (giantPowsRev, _) := buildPowRev bp q splits kg bGiant []
  let bt := buildBabyTree bp q splits babyPowsRev 1
  let babySplits := buildSplitPows kb KBase []
  let giantSplits := buildSplitPows kg (fastPow KBase (2 ^ kb)) []
  modLimbs8 q splits (compTreeNoLeafMod bp q splits babySplits bt giantSplits giantPowsRev a)

/-- Balanced-tree range check (`O(log len)` depth — never hits `maxRecDepth` even for `q = 7879`!). -/
def allRangeTreeFuel : Nat → Nat → Nat → (Nat → Bool) → Bool
  | 0, _, _, _ => false
  | fuel + 1, lo, len, f =>
    match len with
    | 0 => true
    | 1 => f lo
    | _ =>
      let half := len / 2
      allRangeTreeFuel fuel lo half f && allRangeTreeFuel fuel (lo + half) (len - half) f

/-- Fast modular exponentiation `b^e mod q` for checking roots of `t^p - t - 1` in `𝔽_q`. -/
def natPowModLoop (q : Nat) : Nat → Nat → Nat → Nat → Nat
  | 0, _, _, acc => acc
  | fuel + 1, b, e, acc =>
    match e == 0 with
    | true => acc
    | false =>
      let acc' := match e % 2 == 1 with | true => (acc * b) % q | false => acc
      natPowModLoop q fuel ((b * b) % q) (e / 2) acc'

/-- Verified no-root checker for `t^p - t - 1` over `𝔽_q` (`p < 2^12`, `q < 2^14`). -/
def checkNoRootTrinom (p q : Nat) : Bool :=
  allRangeTreeFuel 15 0 q (fun a => ((natPowModLoop q 12 (a % q) p 1 + (q - a % q) + (q - 1)) % q) != 0)

/-! ### Soundness of Base-`KBase` Limb Extraction & No-Carry Arithmetic -/

/-- Extract the `j`-th base-`KBase` limb of `x`. -/
def limb (x j : Nat) : Nat := (x / KBase ^ j) % KBase

/-- Every base-`KBase` limb of `x` at index `< p` is `< bound`, and `x < KBase ^ p`. -/
def LimbsBounded (bound p x : Nat) : Prop :=
  x < KBase ^ p ∧ ∀ j, j < p → limb x j < bound

/-- Raw `p`-limb extraction of `x` modulo `q` as a `PolyMod`. -/
def kronToPMRaw (q : Nat) : Nat → Nat → PolyMod
  | 0, _ => []
  | k + 1, x => (x % KBase % q) :: kronToPMRaw q k (x / KBase)

/-- Trimmed `PolyMod` modulo `q` represented by a Kronecker-packed `Nat` of degree `< p`. -/
def kronToPM (q p x : Nat) : PolyMod := pmTrim q (kronToPMRaw q p x)

/-- Canonical `PolyMod` of the NTRU Prime trinomial `t^p - t - 1` modulo `q`. -/
def trinomPM (p q : Nat) : PolyMod := pmSub q (pmPow q pmT p) (pmAdd q pmT [1])

theorem KBase_pos : 0 < KBase := by decide
theorem KBase_ge2 : 2 ≤ KBase := by decide

private theorem add_mul_div_local {B a b : Nat} (hB : 0 < B) (ha : a < B) :
    (a + B * b) / B = b := by
  have hdm := Nat.div_add_mod (a + B * b) B
  rw [add_mul_mod_local ha] at hdm
  have h1 : B * ((a + B * b) / B) = B * b := by
    have h2 : B * ((a + B * b) / B) + a = B * b + a := by rw [hdm, Nat.add_comm]
    exact Nat.add_right_cancel h2
  cases Nat.lt_or_ge ((a + B * b) / B) b with
  | inl hlt => exact False.elim (Nat.ne_of_lt (Nat.mul_lt_mul_of_pos_left hlt hB) h1)
  | inr hge =>
    cases Nat.eq_or_lt_of_le hge with
    | inl heq => exact heq.symm
    | inr hgt => exact False.elim (Nat.ne_of_gt (Nat.mul_lt_mul_of_pos_left hgt hB) h1)

private theorem div_pow_mul_local (x B m n : Nat) :
    (x / B ^ m) / B ^ n = x / B ^ (m + n) := by
  rw [Nat.div_div_eq_div_mul, ← Nat.pow_add]

private theorem mod_pow_div_local {B : Nat} (hB : 0 < B) (x : Nat) : ∀ m j,
    ((x % B ^ m) / B ^ j) % B = if j < m then (x / B ^ j) % B else 0 := by
  intro m j
  cases Nat.lt_or_ge j m with
  | inr hge =>
    rw [ite_neg (Nat.not_lt_of_ge hge)]
    have hlt : x % B ^ m < B ^ j :=
      Nat.lt_of_lt_of_le (Nat.mod_lt x (Nat.pow_pos hB)) (Nat.pow_le_pow_right hB hge)
    rw [Nat.div_eq_of_lt hlt, Nat.zero_mod]
  | inl hlt =>
    rw [ite_pos hlt]
    have hdm := Nat.div_add_mod x (B ^ m)
    have hm_eq : m = j + (m - j) := (Nat.add_sub_of_le (Nat.le_of_lt hlt)).symm
    have hmj_pos : 1 ≤ m - j := Nat.le_sub_of_add_le' hlt
    have hmj_eq : m - j = 1 + (m - j - 1) := by
      rw [Nat.add_comm]; exact (Nat.sub_add_cancel hmj_pos).symm
    have hdiv : x / B ^ j = (x % B ^ m) / B ^ j + B ^ (m - j) * (x / B ^ m) := by
      have h1 : x = x % B ^ m + B ^ j * (B ^ (m - j) * (x / B ^ m)) := by
        rw [← Nat.mul_assoc, ← Nat.pow_add, ← hm_eq, Nat.add_comm]; exact hdm.symm
      have hBj : 0 < B ^ j := Nat.pow_pos hB
      have h2 : x = x % B ^ m % B ^ j + B ^ j * ((x % B ^ m) / B ^ j + B ^ (m - j) * (x / B ^ m)) := by
        rw [Nat.mul_add, ← Nat.add_assoc, Nat.add_comm (x % B ^ m % B ^ j), Nat.div_add_mod]; exact h1
      conv => lhs; rw [h2]
      exact add_mul_div_local hBj (Nat.mod_lt _ hBj)
    rw [hdiv, hmj_eq, Nat.pow_add, Nat.pow_one, Nat.mul_assoc]
    rw [Nat.add_comm, Nat.mul_add_mod]

theorem limb_zero (j : Nat) : limb 0 j = 0 := by
  unfold limb; rw [Nat.zero_div, Nat.zero_mod]

theorem limb_ge_zero {p x : Nat} (hx : x < KBase ^ p) {j : Nat} (hj : p ≤ j) :
    limb x j = 0 := by
  unfold limb
  have hlt : x < KBase ^ j := Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right KBase_pos hj)
  rw [Nat.div_eq_of_lt hlt, Nat.zero_mod]

theorem limb_div_pow (x m j : Nat) : limb (x / KBase ^ m) j = limb x (m + j) := by
  unfold limb; rw [div_pow_mul_local]

theorem limb_mod_pow (x m j : Nat) :
    limb (x % KBase ^ m) j = if j < m then limb x j else 0 :=
  mod_pow_div_local KBase_pos x m j

private theorem limb_recombine {lo hi m : Nat} (hlo : lo < KBase ^ m) (j : Nat) :
    limb (lo + KBase ^ m * hi) j = if j < m then limb lo j else limb hi (j - m) := by
  have hBm : 0 < KBase ^ m := Nat.pow_pos KBase_pos
  cases Nat.lt_or_ge j m with
  | inl hlt =>
    rw [ite_pos hlt]
    have hmod := limb_mod_pow (lo + KBase ^ m * hi) m j
    rw [ite_pos hlt, add_mul_mod_local hlo] at hmod
    exact hmod.symm
  | inr hge =>
    rw [ite_neg (Nat.not_lt_of_ge hge)]
    have hdiv := limb_div_pow (lo + KBase ^ m * hi) m (j - m)
    rw [add_mul_div_local hBm hlo, Nat.add_sub_of_le hge] at hdiv
    exact hdiv.symm

theorem limb_eq_lt_pow : ∀ (m a : Nat), (∀ j, m ≤ j → limb a j = 0) → a < KBase ^ m
  | 0, a, h => by
    have hlt_pow : ∀ n, n < KBase ^ n := by
      intro n; induction n with
      | zero => exact Nat.zero_lt_one
      | succ k ih =>
        rw [Nat.pow_succ]
        have h2 : KBase ^ k * 2 ≤ KBase ^ k * KBase := Nat.mul_le_mul_left (KBase ^ k) KBase_ge2
        have h1 : k + 1 < KBase ^ k + KBase ^ k := Nat.add_lt_add_of_lt_of_le ih (Nat.pow_pos KBase_pos)
        rw [← Nat.mul_two] at h1
        exact Nat.lt_of_lt_of_le h1 h2
    have hall : ∀ n x, x < KBase ^ n → (∀ j, limb x j = 0) → x = 0 := by
      intro n; induction n with
      | zero => intro x hx _; exact Nat.lt_one_iff.mp hx
      | succ k ih =>
        intro x hx hz
        have hdiv_lt : x / KBase < KBase ^ k := by
          apply nat_lt_of_mul_lt_mul_left (a := KBase)
          have hle : KBase * (x / KBase) ≤ x := by
            have hdm := Nat.div_add_mod x KBase
            have h1 : KBase * (x / KBase) ≤ KBase * (x / KBase) + x % KBase := Nat.le_add_right _ _
            rw [hdm] at h1; exact h1
          rw [Nat.mul_comm KBase (KBase ^ k)]
          exact Nat.lt_of_le_of_lt hle hx
        have hdiv_z : ∀ j, limb (x / KBase) j = 0 := by
          intro j
          have h2 := limb_div_pow x 1 j
          rw [Nat.pow_one] at h2; rw [h2]; exact hz (1 + j)
        have hdiv0 := ih (x / KBase) hdiv_lt hdiv_z
        have hm0 : x % KBase = 0 := by
          have := hz 0; unfold limb at this; rw [Nat.pow_zero, Nat.div_one] at this; exact this
        have hdm := Nat.div_add_mod x KBase
        rw [hdiv0, hm0, Nat.mul_zero, Nat.add_zero] at hdm
        exact hdm.symm
    have ha0 := hall a a (hlt_pow a) (fun j => h j (Nat.zero_le j))
    rw [ha0]; exact Nat.zero_lt_one
  | m + 1, a, h => by
    have hdiv_z : ∀ j, m ≤ j → limb (a / KBase) j = 0 := by
      intro j hj
      have h1 := limb_div_pow a 1 j
      rw [Nat.pow_one] at h1; rw [h1]
      rw [Nat.add_comm]
      exact h (j + 1) (Nat.succ_le_succ hj)
    have hdiv_lt : a / KBase < KBase ^ m := limb_eq_lt_pow m (a / KBase) hdiv_z
    have hdm := Nat.div_add_mod a KBase
    rw [← hdm]
    have h1 : KBase * (a / KBase) + a % KBase < KBase * (a / KBase) + KBase :=
      Nat.add_lt_add_left (Nat.mod_lt a KBase_pos) _
    have h2 : KBase * (a / KBase) + KBase = KBase * (a / KBase + 1) := (Nat.mul_succ KBase (a / KBase)).symm
    rw [h2] at h1
    rw [Nat.pow_succ, Nat.mul_comm (KBase ^ m) KBase]
    exact Nat.lt_of_lt_of_le h1 (Nat.mul_le_mul_left KBase hdiv_lt)

theorem limb_add_no_carry : ∀ (j a b : Nat),
    (∀ i, i ≤ j → limb a i + limb b i < KBase) →
    limb (a + b) j = limb a j + limb b j
  | 0, a, b, h => by
    have h0 := h 0 (Nat.le_refl 0)
    unfold limb at h0 ⊢
    rw [Nat.pow_zero, Nat.div_one, Nat.div_one] at h0
    rw [Nat.pow_zero, Nat.div_one, Nat.div_one, Nat.div_one]
    rw [Nat.add_mod, Nat.mod_eq_of_lt h0]
  | j + 1, a, b, h => by
    have h0 : a % KBase + b % KBase < KBase := by
      have := h 0 (Nat.zero_le (j + 1))
      unfold limb at this; rw [Nat.pow_zero, Nat.div_one, Nat.div_one] at this; exact this
    have hdiv_add : (a + b) / KBase = a / KBase + b / KBase := by
      have h1 : a + b = (a % KBase + b % KBase) + KBase * (a / KBase + b / KBase) := by
        rw [Nat.mul_add]
        have ha := Nat.div_add_mod a KBase
        have hb := Nat.div_add_mod b KBase
        have hstep : (a % KBase + b % KBase) + (KBase * (a / KBase) + KBase * (b / KBase)) =
                     (KBase * (a / KBase) + a % KBase) + (KBase * (b / KBase) + b % KBase) := by
          rw [Nat.add_assoc, ← Nat.add_assoc (b % KBase), Nat.add_comm (b % KBase) (KBase * (a / KBase)),
              ← Nat.add_assoc, ← Nat.add_assoc, Nat.add_comm (a % KBase) (KBase * (a / KBase)),
              Nat.add_assoc, Nat.add_comm (b % KBase) (KBase * (b / KBase))]
        rw [hstep, ha, hb]
      rw [h1, add_mul_div_local KBase_pos h0]
    have hshift : limb (a + b) (j + 1) = limb ((a + b) / KBase) j := by
      have := limb_div_pow (a + b) 1 j
      rw [Nat.pow_one, Nat.add_comm 1 j] at this; exact this.symm
    have ha_s : limb a (j + 1) = limb (a / KBase) j := by
      have := limb_div_pow a 1 j; rw [Nat.pow_one, Nat.add_comm 1 j] at this; exact this.symm
    have hb_s : limb b (j + 1) = limb (b / KBase) j := by
      have := limb_div_pow b 1 j; rw [Nat.pow_one, Nat.add_comm 1 j] at this; exact this.symm
    rw [hshift, hdiv_add, ha_s, hb_s]
    refine limb_add_no_carry j (a / KBase) (b / KBase) (fun i hi => ?_)
    have ha' : limb (a / KBase) i = limb a (i + 1) := by
      have := limb_div_pow a 1 i; rw [Nat.pow_one, Nat.add_comm 1 i] at this; exact this
    have hb' : limb (b / KBase) i = limb b (i + 1) := by
      have := limb_div_pow b 1 i; rw [Nat.pow_one, Nat.add_comm 1 i] at this; exact this
    rw [ha', hb']
    exact h (i + 1) (Nat.succ_le_succ hi)

private theorem limb_scale_no_carry : ∀ (j c a : Nat),
    (∀ i, i ≤ j → c * limb a i < KBase) →
    limb (c * a) j = c * limb a j
  | 0, c, a, h => by
    have h0 := h 0 (Nat.le_refl 0)
    unfold limb at h0 ⊢
    rw [Nat.pow_zero, Nat.div_one] at h0
    rw [Nat.pow_zero, Nat.div_one, Nat.div_one]
    rw [Nat.mul_mod, ← Nat.mod_mod a KBase, ← Nat.mul_mod c (a % KBase), Nat.mod_eq_of_lt h0, Nat.mod_mod]
  | j + 1, c, a, h => by
    have h0 : c * (a % KBase) < KBase := by
      have := h 0 (Nat.zero_le (j + 1))
      unfold limb at this; rw [Nat.pow_zero, Nat.div_one] at this; exact this
    have hdiv_sc : (c * a) / KBase = c * (a / KBase) := by
      have h1 : c * a = c * (a % KBase) + KBase * (c * (a / KBase)) := by
        have ha := Nat.div_add_mod a KBase
        rw [← Nat.mul_assoc, Nat.mul_comm KBase c, Nat.mul_assoc, Nat.add_comm, ← Nat.mul_add, ha]
      rw [h1, add_mul_div_local KBase_pos h0]
    have hshift : limb (c * a) (j + 1) = limb ((c * a) / KBase) j := by
      have := limb_div_pow (c * a) 1 j; rw [Nat.pow_one, Nat.add_comm] at this; exact this.symm
    have ha_s : limb a (j + 1) = limb (a / KBase) j := by
      have := limb_div_pow a 1 j; rw [Nat.pow_one, Nat.add_comm] at this; exact this.symm
    rw [hshift, hdiv_sc, ha_s]
    refine limb_scale_no_carry j c (a / KBase) (fun i hi => ?_)
    have ha' : limb (a / KBase) i = limb a (i + 1) := by
      have := limb_div_pow a 1 i; rw [Nat.pow_one, Nat.add_comm] at this; exact this
    rw [ha']
    exact h (i + 1) (Nat.succ_le_succ hi)

theorem limb_mul_no_carry : ∀ (n1 a b : Nat),
    a < KBase ^ n1 →
    (∀ j, nSum (j + 1) (fun i => limb a i * limb b (j - i)) < KBase) →
    ∀ j, limb (a * b) j = nSum (j + 1) (fun i => limb a i * limb b (j - i))
  | 0, a, b, ha, _, j => by
    have ha0 : a = 0 := Nat.lt_one_iff.mp ha
    rw [ha0, Nat.zero_mul, limb_zero]
    symm
    exact natSum_zero (j + 1) _ (fun i _ => by rw [limb_zero, Nat.zero_mul])
  | n1 + 1, a, b, ha, hbound, j => by
    have hdiv_lt : a / KBase < KBase ^ n1 := by
      apply nat_lt_of_mul_lt_mul_left (a := KBase)
      have hle : KBase * (a / KBase) ≤ a := by
        have hdm := Nat.div_add_mod a KBase
        have h1 : KBase * (a / KBase) ≤ KBase * (a / KBase) + a % KBase := Nat.le_add_right _ _
        rw [hdm] at h1; exact h1
      rw [Nat.mul_comm KBase (KBase ^ n1)]
      exact Nat.lt_of_le_of_lt hle ha
    have ha_decomp : a = a % KBase + KBase * (a / KBase) := by
      rw [Nat.add_comm]; exact (Nat.div_add_mod a KBase).symm
    have hmul_decomp : a * b = (a % KBase) * b + KBase * ((a / KBase) * b) := by
      conv => lhs; rw [ha_decomp]
      rw [Nat.add_mul, Nat.mul_assoc]
    have hrec_bound : ∀ k, nSum (k + 1) (fun i => limb (a / KBase) i * limb b (k - i)) < KBase := by
      intro k
      have hle : nSum (k + 1) (fun i => limb (a / KBase) i * limb b (k - i)) ≤
                 nSum (k + 2) (fun i => limb a i * limb b (k + 1 - i)) := by
        rw [natSum_succ_first (k + 1)]
        have heq : nSum (k + 1) (fun i => limb (a / KBase) i * limb b (k - i)) =
                   nSum (k + 1) (fun i => limb a (i + 1) * limb b (k + 1 - (i + 1))) := by
          refine natSum_congr (k + 1) _ _ (fun i _ => ?_)
          have h1 := limb_div_pow a 1 i; rw [Nat.pow_one, Nat.add_comm] at h1
          rw [h1, Nat.succ_sub_succ]
        rw [heq]; exact Nat.le_add_left _ _
      exact Nat.lt_of_le_of_lt hle (hbound (k + 1))
    have ih := limb_mul_no_carry n1 (a / KBase) b hdiv_lt hrec_bound
    have hsc_bound : ∀ k, (a % KBase) * limb b k < KBase := by
      intro k
      have hle : (a % KBase) * limb b k ≤ nSum (k + 1) (fun i => limb a i * limb b (k - i)) := by
        rw [natSum_succ_first k]
        have h0 : limb a 0 * limb b (k - 0) = (a % KBase) * limb b k := by
          unfold limb; rw [Nat.pow_zero, Nat.div_one, Nat.sub_zero]
        rw [h0]; exact Nat.le_add_right _ _
      exact Nat.lt_of_le_of_lt hle (hbound k)
    have hsc : ∀ k, limb ((a % KBase) * b) k = (a % KBase) * limb b k := fun k =>
      limb_scale_no_carry k (a % KBase) b (fun i _ => hsc_bound i)
    have hshift : ∀ k, limb (KBase * ((a / KBase) * b)) k = if k = 0 then 0 else limb ((a / KBase) * b) (k - 1) := by
      intro k
      have hre := limb_recombine (lo := 0) (hi := (a / KBase) * b) (m := 1) (by rw [Nat.pow_one]; exact KBase_pos) k
      rw [Nat.zero_add, Nat.pow_one] at hre
      rw [hre]
      cases k with
      | zero => rw [ite_pos (Nat.zero_lt_one), ite_pos rfl, limb_zero]
      | succ k' => rw [ite_neg (Nat.not_lt_of_ge (Nat.succ_pos k')), ite_neg (Nat.succ_ne_zero k')]
    have hsum_limb : ∀ k, limb ((a % KBase) * b) k + limb (KBase * ((a / KBase) * b)) k =
                          nSum (k + 1) (fun i => limb a i * limb b (k - i)) := by
      intro k
      rw [hsc k, hshift k]
      cases k with
      | zero =>
        rw [ite_pos rfl, Nat.add_zero]
        change (a % KBase) * limb b 0 = 0 + limb a 0 * limb b 0
        rw [Nat.zero_add]; unfold limb; rw [Nat.pow_zero, Nat.div_one, Nat.div_one]
      | succ k' =>
        rw [ite_neg (Nat.succ_ne_zero k'), Nat.succ_sub_one, ih k', natSum_succ_first (k' + 1)]
        have h0 : limb a 0 * limb b (k' + 1 - 0) = (a % KBase) * limb b (k' + 1) := by
          unfold limb; rw [Nat.pow_zero, Nat.div_one, Nat.sub_zero]
        rw [h0]
        apply congrArg ((a % KBase) * limb b (k' + 1) + ·)
        refine natSum_congr (k' + 1) _ _ (fun i _ => ?_)
        have h1 := limb_div_pow a 1 i; rw [Nat.pow_one, Nat.add_comm] at h1
        rw [h1, Nat.succ_sub_succ]
    rw [hmul_decomp, limb_add_no_carry j _ _ (fun i _ => by rw [hsum_limb i]; exact hbound i)]
    exact hsum_limb j

/-! ### Soundness of `kronToPM`, `mod8`, `modLimbs8`, `foldTrinom`, `kronMul8`, `kronPowLoop8`, `kronComp8` -/

theorem pmCoeff_kronToPMRaw (q : Nat) : ∀ (p x j : Nat),
    pmCoeff (kronToPMRaw q p x) j = if j < p then limb x j % q else 0
  | 0, _, j => (ite_neg (Nat.not_lt_zero j)).symm
  | p + 1, x, 0 => by
    rw [ite_pos (Nat.zero_lt_succ p)]
    unfold kronToPMRaw pmCoeff limb
    rw [Nat.pow_zero, Nat.div_one]
  | p + 1, x, j + 1 => by
    change pmCoeff (kronToPMRaw q p (x / KBase)) j = if j + 1 < p + 1 then limb x (j + 1) % q else 0
    rw [pmCoeff_kronToPMRaw q p (x / KBase) j]
    have h1 := limb_div_pow x 1 j; rw [Nat.pow_one, Nat.add_comm] at h1
    cases Nat.lt_or_ge j p with
    | inl hlt => rw [ite_pos hlt, ite_pos (Nat.succ_lt_succ hlt), h1]
    | inr hge => rw [ite_neg (Nat.not_lt_of_ge hge), ite_neg (Nat.not_lt_of_ge (Nat.succ_le_succ hge))]

private theorem pmCoeff_kronToPM (q p x j : Nat) :
    pmCoeff (kronToPM q p x) j = if j < p then limb x j % q else 0 := by
  unfold kronToPM
  rw [pmCoeff_pmTrim, pmCoeff_kronToPMRaw]
  cases Nat.lt_or_ge j p with
  | inl hlt => rw [ite_pos hlt, Nat.mod_mod]
  | inr hge => rw [ite_neg (Nat.not_lt_of_ge hge), Nat.zero_mod]

theorem pmTrim_kronToPM (q p x : Nat) : pmTrim q (kronToPM q p x) = kronToPM q p x :=
  pmTrim_idem q (kronToPMRaw q p x)

theorem kronToPM_zero (q p : Nat) : kronToPM q p 0 = [] :=
  pmEq_of_trim_coeff (pmTrim_idem q _) rfl (fun j => by
    rw [pmCoeff_kronToPM]
    cases Nat.lt_or_ge j p with
    | inl hlt => rw [ite_pos hlt, limb_zero, Nat.zero_mod, Nat.zero_mod]; rfl
    | inr hge => rw [ite_neg (Nat.not_lt_of_ge hge)]; rfl)

theorem kronToPM_one {q p : Nat} (hq : 2 ≤ q) (hp : 1 ≤ p) : kronToPM q p 1 = [1] :=
  pmEq_of_trim_coeff (pmTrim_idem q _) (pmTrim_one hq) (fun j => by
    rw [pmCoeff_kronToPM]
    cases j with
    | zero =>
      rw [ite_pos (Nat.lt_of_lt_of_le (by decide : 0 < 1) hp)]
      have h1 : limb 1 0 = 1 := by unfold limb; rw [Nat.pow_zero, Nat.div_one, Nat.mod_eq_of_lt KBase_ge2]
      rw [h1, Nat.mod_mod]; rfl
    | succ j' =>
      have h0 : limb 1 (j' + 1) = 0 := by
        unfold limb
        have hlt : 1 < KBase ^ (j' + 1) := by
          have := Nat.pow_le_pow_right KBase_pos (Nat.succ_pos j')
          rw [Nat.pow_one] at this; exact Nat.lt_of_lt_of_le (by decide : 1 < 2) (Nat.le_trans KBase_ge2 this)
        rw [Nat.div_eq_of_lt hlt, Nat.zero_mod]
      cases Nat.lt_or_ge (j' + 1) p with
      | inl hlt => rw [ite_pos hlt, h0, Nat.zero_mod]; rfl
      | inr hge => rw [ite_neg (Nat.not_lt_of_ge hge)]; rfl)

theorem kronToPM_KBase {q p : Nat} (hq : 2 ≤ q) (hp : 2 ≤ p) : kronToPM q p KBase = pmT :=
  pmEq_of_trim_coeff (pmTrim_idem q _) (pmTrim_pmT hq) (fun j => by
    rw [pmCoeff_kronToPM]
    cases j with
    | zero =>
      rw [ite_pos (Nat.lt_of_lt_of_le (by decide : 0 < 2) hp)]
      have h0 : limb KBase 0 = 0 := by unfold limb; rw [Nat.pow_zero, Nat.div_one, Nat.mod_self]
      rw [h0, Nat.zero_mod]; rfl
    | succ j' =>
      cases j' with
      | zero =>
        rw [ite_pos (Nat.lt_of_lt_of_le (by decide : 1 < 2) hp)]
        have h1 : limb KBase 1 = 1 := by unfold limb; rw [Nat.pow_one, Nat.div_self KBase_pos, Nat.mod_eq_of_lt KBase_ge2]
        rw [h1, Nat.mod_mod]; rfl
      | succ j'' =>
        have h0 : limb KBase (j'' + 2) = 0 := by
          unfold limb
          have hlt : KBase < KBase ^ (j'' + 2) := by
            have h1 : KBase * 1 < KBase * KBase ^ (j'' + 1) := by
              apply Nat.mul_lt_mul_of_pos_left _ KBase_pos
              have := Nat.pow_le_pow_right KBase_pos (Nat.succ_pos j'')
              rw [Nat.pow_one] at this; exact Nat.lt_of_lt_of_le (by decide : 1 < 2) (Nat.le_trans KBase_ge2 this)
            rw [Nat.mul_one, Nat.mul_comm, ← Nat.pow_succ] at h1; exact h1
          rw [Nat.div_eq_of_lt hlt, Nat.zero_mod]
        cases Nat.lt_or_ge (j'' + 2) p with
        | inl hlt => rw [ite_pos hlt, h0, Nat.zero_mod]; rfl
        | inr hge => rw [ite_neg (Nat.not_lt_of_ge hge)]; rfl)

theorem kronToPM_enlarge {q p1 p2 x : Nat} (hle : p1 ≤ p2) (hx : x < KBase ^ p1) :
    kronToPM q p2 x = kronToPM q p1 x :=
  pmEq_of_trim_coeff (pmTrim_idem q _) (pmTrim_idem q _) (fun j => by
    rw [pmCoeff_kronToPM, pmCoeff_kronToPM]
    cases Nat.lt_or_ge j p1 with
    | inl hlt => rw [ite_pos hlt, ite_pos (Nat.lt_of_lt_of_le hlt hle)]
    | inr hge =>
      rw [ite_neg (Nat.not_lt_of_ge hge)]
      cases Nat.lt_or_ge j p2 with
      | inr hge2 => rw [ite_neg (Nat.not_lt_of_ge hge2)]
      | inl hlt2 => rw [ite_pos hlt2, limb_ge_zero hx hge, Nat.zero_mod, Nat.zero_mod])

private theorem fastPowLoop_eq : ∀ (fuel b e acc : Nat), e < 2 ^ fuel →
    fastPowLoop fuel b e acc = acc * b ^ e
  | 0, b, e, acc, he => by
    have h0 : e = 0 := Nat.lt_one_iff.mp he
    rw [h0, Nat.pow_zero, Nat.mul_one]; rfl
  | fuel + 1, b, e, acc, he => by
    unfold fastPowLoop
    cases he0 : (e == 0) with
    | true =>
      have h0 : e = 0 := nat_beq_eq_true_iff.mp he0
      rw [h0, Nat.pow_zero, Nat.mul_one]
    | false =>
      have hdiv_lt : e / 2 < 2 ^ fuel := by
        apply nat_lt_of_mul_lt_mul_left (a := 2)
        have hle : 2 * (e / 2) ≤ e := by
          have hdm := Nat.div_add_mod e 2
          have h1 : 2 * (e / 2) ≤ 2 * (e / 2) + e % 2 := Nat.le_add_right _ _
          rw [hdm] at h1; exact h1
        rw [Nat.mul_comm 2 (2 ^ fuel)]
        exact Nat.lt_of_le_of_lt hle he
      dsimp only
      rw [fastPowLoop_eq fuel (b * b) (e / 2) _ hdiv_lt]
      have hsq : (b * b) ^ (e / 2) = b ^ (2 * (e / 2)) := by
        rw [← Nat.pow_two, ← Nat.pow_mul]
      rw [hsq]
      cases hrem : e % 2 with
      | zero =>
        change acc * b ^ (2 * (e / 2)) = acc * b ^ e
        have hdm := Nat.div_add_mod e 2
        rw [hrem, Nat.add_zero] at hdm
        rw [hdm]
      | succ r =>
        have hr0 : r = 0 := by
          have hlt := Nat.mod_lt e (by decide : 0 < 2)
          rw [hrem] at hlt
          exact Nat.lt_one_iff.mp (Nat.lt_of_succ_lt_succ hlt)
        subst hr0
        change acc * b * b ^ (2 * (e / 2)) = acc * b ^ e
        have hdm := Nat.div_add_mod e 2
        rw [hrem] at hdm
        rw [Nat.mul_assoc, Nat.mul_comm b (b ^ (2 * (e / 2))), ← Nat.pow_succ]
        change acc * b ^ (2 * (e / 2) + 1) = acc * b ^ e
        rw [hdm]

theorem fastPow_eq {b e : Nat} (he : e < 2 ^ 20) : fastPow b e = b ^ e := by
  unfold fastPow
  rw [fastPowLoop_eq 20 b e 1 he, Nat.one_mul]

private theorem KBase2_eq : KBase2 = KBase ^ 2 := by unfold KBase2; rw [Nat.pow_two]
private theorem KBase3_eq : KBase3 = KBase ^ 3 := by unfold KBase3; rw [KBase2_eq, ← Nat.pow_succ]
private theorem KBase4_eq : KBase4 = KBase ^ 4 := by unfold KBase4; rw [KBase2_eq, ← Nat.pow_add]
private theorem KBase5_eq : KBase5 = KBase ^ 5 := by unfold KBase5; rw [KBase4_eq, ← Nat.pow_succ]
private theorem KBase6_eq : KBase6 = KBase ^ 6 := by unfold KBase6; rw [KBase4_eq, KBase2_eq, ← Nat.pow_add]
private theorem KBase7_eq : KBase7 = KBase ^ 7 := by unfold KBase7; rw [KBase4_eq, KBase3_eq, ← Nat.pow_add]
private theorem KBase8_eq : KBase8 = KBase ^ 8 := by unfold KBase8; rw [KBase4_eq, ← Nat.pow_add]

private theorem limb_mod8 {q x : Nat} (hq : 0 < q) (hqK : q ≤ KBase) (hx : x < KBase ^ 8) :
    mod8 q x < KBase ^ 8 ∧ ∀ j, limb (mod8 q x) j = limb x j % q := by
  have hc_lt : ∀ v, v % q < KBase := fun v => Nat.lt_of_lt_of_le (Nat.mod_lt v hq) hqK
  have hcons_limb : ∀ (c r : Nat), c < KBase →
      ∀ j, limb (c + KBase * r) j = if j = 0 then c else limb r (j - 1) := by
    intro c r hc j
    have hre := limb_recombine (lo := c) (hi := r) (m := 1) (by rw [Nat.pow_one]; exact hc) j
    rw [Nat.pow_one] at hre; rw [hre]
    cases j with
    | zero =>
      rw [ite_pos Nat.zero_lt_one, ite_pos rfl]
      unfold limb; rw [Nat.pow_zero, Nat.div_one, Nat.mod_eq_of_lt hc]
    | succ j' => rw [ite_neg (Nat.not_lt_of_ge (Nat.succ_pos j')), ite_neg (Nat.succ_ne_zero j')]
  unfold mod8
  cases hx0 : (x == 0) with
  | true =>
    have h0 : x = 0 := nat_beq_eq_true_iff.mp hx0
    rw [h0]
    refine ⟨Nat.pow_pos KBase_pos, fun j => by rw [limb_zero, Nat.zero_mod]⟩
  | false =>
    dsimp only
    have h7 : x / KBase7 = limb x 7 := by
      unfold limb; rw [KBase7_eq]
      have hlt : x / KBase ^ 7 < KBase := by
        apply nat_lt_of_mul_lt_mul_left (a := KBase ^ 7)
        have hle : KBase ^ 7 * (x / KBase ^ 7) ≤ x := by
          have hdm := Nat.div_add_mod x (KBase ^ 7)
          have h1 : KBase ^ 7 * (x / KBase ^ 7) ≤ KBase ^ 7 * (x / KBase ^ 7) + x % KBase ^ 7 := Nat.le_add_right _ _
          rw [hdm] at h1; exact h1
        exact Nat.lt_of_le_of_lt hle hx
      exact (Nat.mod_eq_of_lt hlt).symm
    have hlimbs : ∀ j, limb ((x % KBase % q) +
        KBase * ((x / KBase % KBase % q) +
        KBase * ((x / KBase2 % KBase % q) +
        KBase * ((x / KBase3 % KBase % q) +
        KBase * ((x / KBase4 % KBase % q) +
        KBase * ((x / KBase5 % KBase % q) +
        KBase * ((x / KBase6 % KBase % q) +
        KBase * (x / KBase7 % q)))))))) j = limb x j % q := by
      intro j
      rw [hcons_limb _ _ (hc_lt _)]
      cases j with
      | zero => rw [ite_pos rfl]; unfold limb; rw [Nat.pow_zero, Nat.div_one]
      | succ j1 =>
        rw [ite_neg (Nat.succ_ne_zero _), Nat.succ_sub_one, hcons_limb _ _ (hc_lt _)]
        cases j1 with
        | zero => rw [ite_pos rfl]; unfold limb; rw [Nat.pow_one]
        | succ j2 =>
          rw [ite_neg (Nat.succ_ne_zero _), Nat.succ_sub_one, hcons_limb _ _ (hc_lt _)]
          cases j2 with
          | zero => rw [ite_pos rfl]; unfold limb; rw [KBase2_eq]
          | succ j3 =>
            rw [ite_neg (Nat.succ_ne_zero _), Nat.succ_sub_one, hcons_limb _ _ (hc_lt _)]
            cases j3 with
            | zero => rw [ite_pos rfl]; unfold limb; rw [KBase3_eq]
            | succ j4 =>
              rw [ite_neg (Nat.succ_ne_zero _), Nat.succ_sub_one, hcons_limb _ _ (hc_lt _)]
              cases j4 with
              | zero => rw [ite_pos rfl]; unfold limb; rw [KBase4_eq]
              | succ j5 =>
                rw [ite_neg (Nat.succ_ne_zero _), Nat.succ_sub_one, hcons_limb _ _ (hc_lt _)]
                cases j5 with
                | zero => rw [ite_pos rfl]; unfold limb; rw [KBase5_eq]
                | succ j6 =>
                  rw [ite_neg (Nat.succ_ne_zero _), Nat.succ_sub_one, hcons_limb _ _ (hc_lt _)]
                  cases j6 with
                  | zero => rw [ite_pos rfl]; unfold limb; rw [KBase6_eq]
                  | succ j7 =>
                    rw [ite_neg (Nat.succ_ne_zero _), Nat.succ_sub_one]
                    cases j7 with
                    | zero =>
                      rw [h7]
                      unfold limb; rw [Nat.pow_zero, Nat.div_one, Nat.mod_eq_of_lt (hc_lt _)]
                    | succ j8 =>
                      have hhi0 : limb (x / KBase7 % q) (j8 + 1) = 0 := by
                        unfold limb
                        have hlt1 : x / KBase7 % q < KBase ^ (j8 + 1) := by
                          have h1 := Nat.pow_le_pow_right KBase_pos (Nat.succ_pos j8)
                          rw [Nat.pow_one] at h1
                          exact Nat.lt_of_lt_of_le (hc_lt _) h1
                        rw [Nat.div_eq_of_lt hlt1, Nat.zero_mod]
                      rw [hhi0, limb_ge_zero hx (Nat.le_add_left 8 j8), Nat.zero_mod]
    refine ⟨limb_eq_lt_pow 8 _ (fun j hj => by rw [hlimbs j, limb_ge_zero hx hj, Nat.zero_mod]), hlimbs⟩

/-- Structural spec for `buildSplitPows k (B ^ 2^r) acc`: descending powers `[B^(2^(k-1)), ..., B]`. -/
inductive IsSplitChain (B : Nat) : Nat → List Nat → Prop
  | zero : IsSplitChain B 0 []
  | succ {k : Nat} {tl : List Nat} : IsSplitChain B k tl → IsSplitChain B (k + 1) ((B ^ (2 ^ k)) :: tl)

private theorem buildSplitPows_spec (B : Nat) : ∀ (k r : Nat) (acc : List Nat),
    IsSplitChain B r acc → IsSplitChain B (k + r) (buildSplitPows k (B ^ (2 ^ r)) acc)
  | 0, r, acc, hacc => by rw [Nat.zero_add]; exact hacc
  | k + 1, r, acc, hacc => by
    unfold buildSplitPows
    have hsq : B ^ (2 ^ r) * B ^ (2 ^ r) = B ^ (2 ^ (r + 1)) := by
      rw [← Nat.pow_add, ← Nat.two_mul, Nat.mul_comm 2, ← Nat.pow_succ]
    rw [hsq]
    have hstep := buildSplitPows_spec B k (r + 1) ((B ^ (2 ^ r)) :: acc) (IsSplitChain.succ hacc)
    rw [Nat.add_succ, ← Nat.succ_add] at hstep
    exact hstep

theorem buildSplitPows_chain (B k : Nat) :
    IsSplitChain B k (buildSplitPows k B []) := by
  have h := buildSplitPows_spec B k 0 [] IsSplitChain.zero
  rw [Nat.pow_zero, Nat.pow_one, Nat.add_zero] at h
  exact h

private theorem limb_modLimbs8 {q : Nat} (hq : 0 < q) (hqK : q ≤ KBase) :
    ∀ (k : Nat) {splits : List Nat}, IsSplitChain KBase8 k splits →
    ∀ x : Nat, x < KBase ^ (8 * 2 ^ k) →
      modLimbs8 q splits x < KBase ^ (8 * 2 ^ k) ∧
      ∀ j, limb (modLimbs8 q splits x) j = limb x j % q := by
  intro k
  induction k with
  | zero =>
    intro splits hsp x hx
    cases hsp
    rw [Nat.pow_zero, Nat.mul_one] at hx ⊢
    exact limb_mod8 hq hqK hx
  | succ k ih =>
    intro splits hsp x hx
    cases hsp with
    | succ htl =>
      rename_i tl
      cases hx0 : (x == 0) with
      | true =>
        have h0 : x = 0 := nat_beq_eq_true_iff.mp hx0
        have hm : modLimbs8 q (KBase8 ^ (2 ^ k) :: tl) x = 0 := by
          change (match x == 0 with | true => 0 | false => _) = 0; rw [hx0]
        refine ⟨by rw [hm]; exact Nat.pow_pos KBase_pos, fun j => by rw [hm, h0, limb_zero, Nat.zero_mod]⟩
      | false =>
        have hm : modLimbs8 q (KBase8 ^ (2 ^ k) :: tl) x =
            modLimbs8 q tl (x % KBase8 ^ (2 ^ k)) + KBase8 ^ (2 ^ k) * modLimbs8 q tl (x / KBase8 ^ (2 ^ k)) := by
          change (match x == 0 with | true => 0 | false => _) = _; rw [hx0]
        have hsp : KBase8 ^ (2 ^ k) = KBase ^ (8 * 2 ^ k) := by rw [KBase8_eq, ← Nat.pow_mul]
        have hsp2 : 8 * 2 ^ (k + 1) = 8 * 2 ^ k + 8 * 2 ^ k := by
          rw [Nat.pow_succ, Nat.mul_two, Nat.mul_add]
        have hlo_lt : x % KBase8 ^ (2 ^ k) < KBase ^ (8 * 2 ^ k) := by
          rw [hsp]; exact Nat.mod_lt x (Nat.pow_pos KBase_pos)
        have hhi_lt : x / KBase8 ^ (2 ^ k) < KBase ^ (8 * 2 ^ k) := by
          rw [hsp]
          apply nat_lt_of_mul_lt_mul_left (a := KBase ^ (8 * 2 ^ k))
          have hle : KBase ^ (8 * 2 ^ k) * (x / KBase ^ (8 * 2 ^ k)) ≤ x := by
            have hdm := Nat.div_add_mod x (KBase ^ (8 * 2 ^ k))
            have h1 : KBase ^ (8 * 2 ^ k) * (x / KBase ^ (8 * 2 ^ k)) ≤
                      KBase ^ (8 * 2 ^ k) * (x / KBase ^ (8 * 2 ^ k)) + x % KBase ^ (8 * 2 ^ k) := Nat.le_add_right _ _
            rw [hdm] at h1; exact h1
          rw [← Nat.pow_add, ← hsp2]
          exact Nat.lt_of_le_of_lt hle hx
        have ⟨hlo_bd, hlo_l⟩ := ih htl (x % KBase8 ^ (2 ^ k)) hlo_lt
        have ⟨hhi_bd, hhi_l⟩ := ih htl (x / KBase8 ^ (2 ^ k)) hhi_lt
        have hlimbs : ∀ j, limb (modLimbs8 q tl (x % KBase8 ^ (2 ^ k)) + KBase8 ^ (2 ^ k) * modLimbs8 q tl (x / KBase8 ^ (2 ^ k))) j = limb x j % q := by
          intro j
          have hlo_bd' := hlo_bd; rw [hsp] at hlo_bd'
          rw [hsp, limb_recombine hlo_bd' j]
          cases Nat.lt_or_ge j (8 * 2 ^ k) with
          | inl hlt =>
            have hlo_j := hlo_l j; rw [hsp] at hlo_j
            rw [ite_pos hlt, hlo_j, limb_mod_pow x (8 * 2 ^ k) j, ite_pos hlt]
          | inr hge =>
            have hhi_j := hhi_l (j - 8 * 2 ^ k); rw [hsp] at hhi_j
            rw [ite_neg (Nat.not_lt_of_ge hge), hhi_j,
                limb_div_pow x (8 * 2 ^ k) (j - 8 * 2 ^ k), Nat.add_sub_of_le hge]
        refine ⟨by rw [hm]; exact limb_eq_lt_pow (8 * 2 ^ (k + 1)) _ (fun j hj => by rw [hlimbs j, limb_ge_zero hx hj, Nat.zero_mod]),
                fun j => by rw [hm]; exact hlimbs j⟩

theorem modLimbs8_sound {p q k : Nat} {splits : List Nat}
    (hq : 0 < q) (hqK : q ≤ KBase) (hpk : p ≤ 8 * 2 ^ k)
    (hsp : IsSplitChain KBase8 k splits) {x : Nat} (hx : x < KBase ^ p) :
    LimbsBounded q p (modLimbs8 q splits x) ∧
    kronToPM q p (modLimbs8 q splits x) = kronToPM q p x := by
  have hx' : x < KBase ^ (8 * 2 ^ k) :=
    Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right KBase_pos hpk)
  have ⟨_, hlimbs⟩ := limb_modLimbs8 hq hqK k hsp x hx'
  have hltp : modLimbs8 q splits x < KBase ^ p :=
    limb_eq_lt_pow p _ (fun j hj => by rw [hlimbs j, limb_ge_zero hx hj, Nat.zero_mod])
  refine ⟨⟨hltp, fun j _ => by rw [hlimbs j]; exact Nat.mod_lt _ hq⟩, ?_⟩
  refine pmEq_of_trim_coeff (pmTrim_idem q _) (pmTrim_idem q _) (fun j => ?_)
  rw [pmCoeff_kronToPM, pmCoeff_kronToPM]
  cases Nat.lt_or_ge j p with
  | inl hlt => rw [ite_pos hlt, ite_pos hlt, hlimbs j, Nat.mod_mod]
  | inr hge => rw [ite_neg (Nat.not_lt_of_ge hge), ite_neg (Nat.not_lt_of_ge hge)]

/-! ### Trinomial Folding Soundness & Valid Parameter Pack -/

/-- Numeric preconditions guaranteeing zero carries across all Kronecker ops at `(p, q, k)`. -/
def ValidKronParams (p q k : Nat) : Prop :=
  3 ≤ p ∧ 2 ≤ q ∧ p ≤ 8 * 2 ^ k ∧ 32 * q * q + 96 * p * q * q * q < KBase

private theorem validKron_q_lt_KBase {p q k : Nat} (hv : ValidKronParams p q k) : q < KBase := by
  have h1 : q ≤ 32 * q * q := by
    have hq2 := hv.2.1
    have hq1 : 1 ≤ q := Nat.le_trans (by decide : 1 ≤ 2) hq2
    have h32 : 1 ≤ 32 * q := Nat.le_trans (by decide : 1 ≤ 32) (Nat.le_mul_of_pos_right 32 hq1)
    have := Nat.mul_le_mul_right q h32
    rw [Nat.one_mul] at this; exact this
  exact Nat.lt_of_le_of_lt (Nat.le_trans h1 (Nat.le_add_right _ _)) hv.2.2.2

private theorem pmCoeff_trinomPM {p q : Nat} (hp : 3 ≤ p) (hq : 2 ≤ q) (j : Nat) :
    pmCoeff (trinomPM p q) j = if j = p then 1 else if j = 0 ∨ j = 1 then q - 1 else 0 := by
  have hq0 : 0 < q := Nat.lt_of_lt_of_le (by decide : 0 < 2) hq
  have hp2 : 2 ≤ p := Nat.le_trans (by decide : 2 ≤ 3) hp
  unfold trinomPM
  rw [pmCoeff_pmSub, pmCoeff_pmPow_pmT hq p j, pmCoeff_pmAdd]
  cases Nat.decEq j p with
  | isTrue hjp =>
    rw [hjp, ite_pos rfl, ite_pos rfl, pmCoeff_ge_len pmT p hp2,
        pmCoeff_ge_len [1] p (Nat.le_trans (by decide : 1 ≤ 3) hp),
        Nat.add_zero, Nat.zero_mod, Nat.zero_mod, Nat.sub_zero, Nat.mod_self, Nat.add_zero, Nat.mod_eq_of_lt hq]
  | isFalse hjp =>
    rw [ite_neg hjp, ite_neg hjp]
    cases j with
    | zero =>
      rw [ite_pos (Or.inl rfl)]
      change (0 + (q - (0 + 1) % q % q) % q) % q = q - 1
      rw [Nat.zero_add, Nat.zero_add, Nat.mod_eq_of_lt hq, Nat.mod_eq_of_lt hq,
          Nat.mod_eq_of_lt (Nat.sub_lt hq0 Nat.zero_lt_one), Nat.mod_eq_of_lt (Nat.sub_lt hq0 Nat.zero_lt_one)]
    | succ j1 =>
      cases j1 with
      | zero =>
        rw [ite_pos (Or.inr rfl)]
        change (0 + (q - (1 + 0) % q % q) % q) % q = q - 1
        rw [Nat.zero_add, Nat.add_zero, Nat.mod_eq_of_lt hq, Nat.mod_eq_of_lt hq,
            Nat.mod_eq_of_lt (Nat.sub_lt hq0 Nat.zero_lt_one), Nat.mod_eq_of_lt (Nat.sub_lt hq0 Nat.zero_lt_one)]
      | succ j2 =>
        have hnot : ¬ (j2 + 2 = 0 ∨ j2 + 2 = 1) := by
          intro h; cases h with | inl h0 => cases h0 | inr h1 => cases h1
        rw [ite_neg hnot]
        rw [pmCoeff_ge_len pmT (j2 + 2) (Nat.le_add_left 2 j2),
            pmCoeff_ge_len [1] (j2 + 2) (Nat.le_add_left 1 (j2 + 1)),
            Nat.add_zero, Nat.zero_mod, Nat.zero_mod, Nat.sub_zero, Nat.mod_self, Nat.add_zero, Nat.zero_mod]

theorem trinomPM_monic_deg {p q : Nat} (hp : 3 ≤ p) (hq : 2 ≤ q) :
    pmIsMonic q (trinomPM p q) ∧ pmDeg (trinomPM p q) = p := by
  have hlen_le : (trinomPM p q).length ≤ p + 1 := by
    have htr : pmTrim q (trinomPM p q) = trinomPM p q := pmTrim_pmSub q _ _
    rw [← htr]
    refine pmTrim_len_le_of_zero_above _ (p + 1) (fun j hj => ?_)
    rw [pmCoeff_trinomPM hp hq j, ite_neg (Nat.ne_of_gt hj)]
    have hnot : ¬ (j = 0 ∨ j = 1) := by
      intro h; cases h with
      | inl h0 => rw [h0] at hj; cases hj
      | inr h1 => rw [h1] at hj; have := Nat.le_trans (Nat.succ_le_succ hp) hj; cases this with | step h => cases h
    rw [ite_neg hnot, Nat.zero_mod]
  have hlen_ge : p + 1 ≤ (trinomPM p q).length := by
    cases Nat.lt_or_ge (trinomPM p q).length (p + 1) with
    | inr hge => exact hge
    | inl hlt =>
      have h0 := pmCoeff_ge_len (trinomPM p q) p (Nat.le_of_lt_succ hlt)
      rw [pmCoeff_trinomPM hp hq p, ite_pos rfl] at h0; cases h0
  have hlen : (trinomPM p q).length = p + 1 := Nat.le_antisymm hlen_le hlen_ge
  refine ⟨⟨pmTrim_pmSub q _ _, by rw [hlen]; exact Nat.succ_pos p, ?_⟩, ?_⟩
  · unfold pmLead pmDeg; rw [hlen, Nat.succ_sub_one, pmCoeff_trinomPM hp hq p, ite_pos rfl, Nat.mod_eq_of_lt hq]
  · unfold pmDeg; rw [hlen, Nat.succ_sub_one]

theorem trinomPM_eq_ntruPrime {p q : Nat} (hp : 3 ≤ p) (hq : 2 ≤ q) :
    pmOfPoly q (monicZPoly (ntruPrimeVecZ p hp)) = trinomPM p q := by
  have hq0 : 0 < q := Nat.lt_of_lt_of_le (by decide : 0 < 2) hq
  have hcoeff_z : ∀ j, pmCoeff (pmOfPoly q (monicZPoly (ntruPrimeVecZ p hp))) j =
      if j = p then 1 else if j = 0 ∨ j = 1 then q - 1 else 0 := by
    intro j
    unfold pmOfPoly
    rw [pmCoeff_pmTrim]
    have hvec : ∀ {d : Nat} (f : Fin d → Int) (i : Nat),
        pmCoeff ((vecZToList (vecZOfFn d f)).map (fun c => (c % Int.ofNat q).toNat)) i =
        if h : i < d then ((f ⟨i, h⟩) % Int.ofNat q).toNat else 0 := by
      intro d; induction d with
      | zero => intro f i; rw [dite_neg (Nat.not_lt_zero i)]; rfl
      | succ m ih =>
        intro f i; cases i with
        | zero => rw [dite_pos (Nat.zero_lt_succ m)]; rfl
        | succ i' =>
          change pmCoeff ((vecZToList (vecZOfFn m (fun k => f ⟨k.1 + 1, Nat.succ_lt_succ k.2⟩))).map _) i' = _
          rw [ih]
          cases Nat.lt_or_ge i' m with
          | inl hlt => rw [dite_pos hlt, dite_pos (Nat.succ_lt_succ hlt)]
          | inr hge => rw [dite_neg (Nat.not_lt_of_ge hge), dite_neg (Nat.not_lt_of_ge (Nat.succ_le_succ hge))]
    have hlen_vec : ∀ {d : Nat} (v : VecZ d), (vecZToList v).length = d := by
      intro d; induction d with
      | zero => intro v; cases v; rfl
      | succ m ih => intro v; cases v with | cons _ tl => exact congrArg Nat.succ (ih tl)
    have happ : ∀ (L1 L2 : PolyMod) (i : Nat),
        pmCoeff (L1 ++ L2) i = if i < L1.length then pmCoeff L1 i else pmCoeff L2 (i - L1.length) := by
      intro L1; induction L1 with
      | nil =>
        intro L2 i
        change pmCoeff L2 i = if i < 0 then pmCoeff [] i else pmCoeff L2 (i - 0)
        rw [ite_neg (Nat.not_lt_zero i), Nat.sub_zero]
      | cons a as ih =>
        intro L2 i; cases i with
        | zero =>
          change a = if 0 < as.length + 1 then a else pmCoeff L2 (0 - (as.length + 1))
          rw [ite_pos (Nat.zero_lt_succ as.length)]
        | succ i' =>
          change pmCoeff (as ++ L2) i' = if i' + 1 < as.length + 1 then pmCoeff as i' else pmCoeff L2 (i' + 1 - (as.length + 1))
          rw [ih L2 i', Nat.succ_sub_succ]
          cases Nat.lt_or_ge i' as.length with
          | inl hlt => rw [ite_pos hlt, ite_pos (Nat.succ_lt_succ hlt)]
          | inr hge => rw [ite_neg (Nat.not_lt_of_ge hge), ite_neg (Nat.not_lt_of_ge (Nat.succ_le_succ hge))]
    unfold monicZPoly ntruPrimeVecZ
    rw [List.map_append, happ, List.length_map, hlen_vec]
    have hneg1 : ((-1 : Int) % Int.ofNat q).toNat = q - 1 := by
      cases hq_eq : q with
      | zero => rw [hq_eq] at hq; cases hq
      | succ q' =>
        have h1 : Int.emod (Int.negSucc 0) (Int.ofNat (q' + 1)) = Int.ofNat q' := by
          change Int.subNatNat (q' + 1) (Nat.succ (0 % (q' + 1))) = Int.ofNat q'
          rw [Nat.zero_mod]
          unfold Int.subNatNat
          change (match (1 : Nat) - (q' + 1) with | 0 => Int.ofNat ((q' + 1) - 1) | Nat.succ k => Int.negSucc k) = Int.ofNat q'
          have hsub0 : 1 - (q' + 1) = 0 := Nat.sub_eq_zero_of_le (Nat.succ_pos q')
          rw [hsub0, Nat.succ_sub_one]
        change (Int.emod (Int.negSucc 0) (Int.ofNat (q' + 1))).toNat = q' + 1 - 1
        rw [h1, Nat.succ_sub_one]; rfl
    have hpos1 : ((1 : Int) % Int.ofNat q).toNat = 1 := by
      have : ((1 : Int) % Int.ofNat q) = Int.ofNat (1 % q) := rfl
      rw [this, Nat.mod_eq_of_lt hq]; rfl
    have hzero : ((0 : Int) % Int.ofNat q).toNat = 0 := by
      have : ((0 : Int) % Int.ofNat q) = Int.ofNat (0 % q) := rfl
      rw [this, Nat.zero_mod]; rfl
    cases Nat.lt_or_ge j p with
    | inl hlt =>
      rw [ite_pos hlt, ite_neg (Nat.ne_of_lt hlt), hvec, dite_pos hlt]
      cases Nat.decEq j 0 with
      | isTrue hj0 =>
        rw [ite_pos (Or.inl hj0), ite_pos (Or.inl hj0), hneg1, Nat.mod_eq_of_lt (Nat.sub_lt hq0 Nat.zero_lt_one)]
      | isFalse hj0 =>
        cases Nat.decEq j 1 with
        | isTrue hj1 =>
          rw [ite_pos (Or.inr hj1), ite_pos (Or.inr hj1), hneg1, Nat.mod_eq_of_lt (Nat.sub_lt hq0 Nat.zero_lt_one)]
        | isFalse hj1 =>
          have hnot : ¬ (j = 0 ∨ j = 1) := fun h => h.elim hj0 hj1
          rw [ite_neg hnot, ite_neg hnot, hzero, Nat.zero_mod]
    | inr hge =>
      rw [ite_neg (Nat.not_lt_of_ge hge)]
      cases Nat.eq_or_lt_of_le hge with
      | inl heq =>
        rw [heq, ite_pos rfl, Nat.sub_self]
        change ((1 : Int) % Int.ofNat q).toNat % q = 1
        rw [hpos1, Nat.mod_eq_of_lt hq]
      | inr hgt =>
        rw [ite_neg (Nat.ne_of_gt hgt)]
        have hnot : ¬ (j = 0 ∨ j = 1) := by
          intro h; cases h with
          | inl h0 => rw [h0] at hgt; cases hgt
          | inr h1 => rw [h1] at hgt; have := Nat.lt_of_le_of_lt hp hgt; cases this with | step h => cases h
        rw [ite_neg hnot]
        cases hsub : j - p with
        | zero => exact False.elim (Nat.not_le_of_gt hgt (Nat.le_of_sub_eq_zero hsub))
        | succ _ => change 0 % q = 0; exact Nat.zero_mod q
  refine pmEq_of_trim_coeff (pmTrim_idem q _) (pmTrim_pmSub q _ _) (fun j => ?_)
  rw [hcoeff_z j, pmCoeff_trinomPM hp hq j]

private theorem pmCoeff_pmMul_pmPow_pmT {M : Nat} (hM : 2 ≤ M) (P : PolyMod) (m j : Nat) :
    pmCoeff (pmMul M P (pmPow M pmT m)) j = if j < m then 0 else pmCoeff P (j - m) % M := by
  rw [pmCoeff_pmMul]
  cases Nat.lt_or_ge j m with
  | inl hlt =>
    rw [ite_pos hlt]
    have hz : nSum (j + 1) (fun i => pmCoeff P i * pmCoeff (pmPow M pmT m) (j - i)) = 0 := by
      refine natSum_zero (j + 1) _ (fun i _ => ?_)
      rw [pmCoeff_pmPow_pmT hM m (j - i)]
      have hne : j - i ≠ m := Nat.ne_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le j i) hlt)
      rw [ite_neg hne, Nat.mul_zero]
    rw [hz, Nat.zero_mod]
  | inr hge =>
    rw [ite_neg (Nat.not_lt_of_ge hge)]
    have hidx : j - m < j + 1 := Nat.lt_succ_of_le (Nat.sub_le j m)
    rw [natSum_single (j + 1) (j - m) hidx _ (fun i hi hne => ?_)]
    · rw [Nat.sub_sub_self hge, pmCoeff_pmPow_pmT hM m m, ite_pos rfl, Nat.mul_one]
    · rw [pmCoeff_pmPow_pmT hM m (j - i)]
      have hne2 : j - i ≠ m := by
        intro heq
        have hile : i ≤ j := Nat.le_of_lt_succ hi
        have h1 : j = m + i := by rw [← heq, Nat.sub_add_cancel hile]
        have h2 : j - m = i := by rw [h1, Nat.add_sub_cancel_left]
        exact hne h2.symm
      rw [ite_neg hne2, Nat.mul_zero]

private theorem pmCong_trinom_pow_p {p q : Nat} :
    pmCong q (trinomPM p q) (pmPow q pmT p) (pmAdd q pmT [1]) := by
  refine ⟨[1], ?_⟩
  unfold trinomPM
  rw [pmMul_one_left, pmTrim_pmSub]

private theorem foldTrinom_mul_sound {p q B1 B2 a b : Nat}
    (hp : 3 ≤ p) (hq : 2 ≤ q)
    (ha : LimbsBounded B1 p a) (hb : LimbsBounded B2 p b)
    (hcarry : 3 * (p * (B1 * B2)) < KBase) :
    foldTrinom (KBase ^ p) (a * b) < KBase ^ p ∧
    (∀ j, j < p → limb (foldTrinom (KBase ^ p) (a * b)) j ≤ 3 * (p * (B1 * B2))) ∧
    pmCong q (trinomPM p q) (kronToPM q p (foldTrinom (KBase ^ p) (a * b)))
                            (pmMul q (kronToPM q p a) (kronToPM q p b)) := by
  have hq0 : 0 < q := Nat.lt_of_lt_of_le (by decide : 0 < 2) hq
  -- Step 1: Convolution upper bound ≤ p * (B1 * B2) < KBase:
  have hconv_le : ∀ j, nSum (j + 1) (fun i => limb a i * limb b (j - i)) ≤ p * (B1 * B2) := by
    intro j
    have hterm : ∀ i, limb a i * limb b (j - i) ≤ if i < p then B1 * B2 else 0 := by
      intro i
      cases Nat.lt_or_ge i p with
      | inr hge => rw [ite_neg (Nat.not_lt_of_ge hge), limb_ge_zero ha.1 hge, Nat.zero_mul]; exact Nat.le_refl 0
      | inl hlt =>
        rw [ite_pos hlt]
        cases Nat.lt_or_ge (j - i) p with
        | inr hge => rw [limb_ge_zero hb.1 hge, Nat.mul_zero]; exact Nat.zero_le _
        | inl hlt2 => exact Nat.mul_le_mul (Nat.le_of_lt (ha.2 i hlt)) (Nat.le_of_lt (hb.2 (j - i) hlt2))
    have hsum_le : ∀ n, nSum n (fun i => limb a i * limb b (j - i)) ≤
                        nSum n (fun i => if i < p then B1 * B2 else 0) := by
      intro n; induction n with
      | zero => exact Nat.le_refl 0
      | succ m ih => exact Nat.add_le_add ih (hterm m)
    have hgen : ∀ n, nSum n (fun i => if i < p then B1 * B2 else 0) ≤ (if n ≤ p then n else p) * (B1 * B2) := by
      intro n; induction n with
      | zero => exact Nat.zero_le _
      | succ m ih =>
        change nSum m _ + (if m < p then B1 * B2 else 0) ≤ _
        cases Nat.lt_or_ge m p with
        | inl hlt =>
          rw [ite_pos (Nat.le_of_lt hlt)] at ih
          rw [ite_pos hlt, ite_pos (Nat.succ_le_of_lt hlt), Nat.succ_mul]
          exact Nat.add_le_add_right ih (B1 * B2)
        | inr hge =>
          rw [ite_neg (Nat.not_lt_of_ge hge), Nat.add_zero]
          rw [ite_neg (Nat.not_le_of_gt (Nat.lt_succ_of_le hge))]
          cases Nat.eq_or_lt_of_le hge with
          | inl heq =>
            have hite : (if m ≤ p then m else p) = p := by
              rw [ite_pos (by rw [heq]; exact Nat.le_refl _)]; exact heq.symm
            rw [hite] at ih; exact ih
          | inr hgt => rw [ite_neg (Nat.not_le_of_gt hgt)] at ih; exact ih
    have h1 := hgen (j + 1)
    cases Nat.le_total (j + 1) p with
    | inl hle =>
      rw [ite_pos hle] at h1
      exact Nat.le_trans (hsum_le (j + 1)) (Nat.le_trans h1 (Nat.mul_le_mul_right _ hle))
    | inr hge =>
      cases Nat.eq_or_lt_of_le hge with
      | inl heq =>
        have hite : (if j + 1 ≤ p then j + 1 else p) = p := by
          rw [ite_pos (by rw [heq]; exact Nat.le_refl _)]; exact heq.symm
        rw [hite] at h1
        exact Nat.le_trans (hsum_le (j + 1)) h1
      | inr hgt =>
        rw [ite_neg (Nat.not_le_of_gt hgt)] at h1
        exact Nat.le_trans (hsum_le (j + 1)) h1
  have hL_lt : ∀ j, nSum (j + 1) (fun i => limb a i * limb b (j - i)) < KBase := fun j =>
    Nat.lt_of_le_of_lt (Nat.le_trans (hconv_le j) (Nat.le_mul_of_pos_left _ (by decide : 0 < 3))) hcarry
  have hprod_limb : ∀ j, limb (a * b) j = nSum (j + 1) (fun i => limb a i * limb b (j - i)) :=
    limb_mul_no_carry p a b ha.1 hL_lt
  have hprod_le : ∀ j, limb (a * b) j ≤ p * (B1 * B2) := fun j => by rw [hprod_limb j]; exact hconv_le j
  -- Product has zero limbs for j ≥ 2 * p - 1:
  have hprod_zero_hi : ∀ j, 2 * p - 1 ≤ j → limb (a * b) j = 0 := by
    intro j hj
    rw [hprod_limb j]
    refine natSum_zero (j + 1) _ (fun i _ => ?_)
    cases Nat.lt_or_ge i p with
    | inr hge => rw [limb_ge_zero ha.1 hge, Nat.zero_mul]
    | inl hlt =>
      have hge_b : p ≤ j - i := by
        have h1 : i + p ≤ j := by
          have hp1 : 1 ≤ p := Nat.le_trans (by decide : 1 ≤ 3) hp
          have h2 : i + 1 ≤ p := hlt
          have h3 : i + 1 + p ≤ p + p := Nat.add_le_add_right h2 p
          rw [← Nat.two_mul] at h3
          have h4 : i + p ≤ 2 * p - 1 := by
            rw [Nat.add_right_comm] at h3; exact Nat.le_sub_of_add_le h3
          exact Nat.le_trans h4 hj
        exact Nat.le_sub_of_add_le' h1
      rw [limb_ge_zero hb.1 hge_b, Nat.mul_zero]
  let lo := (a * b) % KBase ^ p
  let hi := (a * b) / KBase ^ p
  have hlo_limb : ∀ j, limb lo j = if j < p then limb (a * b) j else 0 := limb_mod_pow (a * b) p
  have hhi_limb : ∀ j, limb hi j = limb (a * b) (p + j) := limb_div_pow (a * b) p
  have hhi_zero : ∀ j, p - 1 ≤ j → limb hi j = 0 := by
    intro j hj
    rw [hhi_limb j]
    apply hprod_zero_hi
    have hp1 : 1 ≤ p := Nat.le_trans (by decide : 1 ≤ 3) hp
    have h1 : p + (p - 1) ≤ p + j := Nat.add_le_add_left hj p
    have h2 : 2 * p - 1 = p + (p - 1) := by
      rw [Nat.two_mul, Nat.add_sub_assoc hp1]
    rw [h2]; exact h1
  have hhi_lt : hi < KBase ^ (p - 1) := limb_eq_lt_pow (p - 1) hi hhi_zero
  -- Compute limbs of hi * (KBase + 1) = hi + KBase * hi:
  have hhi_mul_eq : hi * (KBase + 1) = hi + KBase * hi := by
    rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm hi KBase, Nat.add_comm]
  have hKhi_limb : ∀ j, limb (KBase * hi) j = if j = 0 then 0 else limb hi (j - 1) := by
    intro j
    have hre := limb_recombine (lo := 0) (hi := hi) (m := 1) (by rw [Nat.pow_one]; exact KBase_pos) j
    rw [Nat.zero_add, Nat.pow_one] at hre; rw [hre]
    cases j with
    | zero => rw [ite_pos Nat.zero_lt_one, ite_pos rfl, limb_zero]
    | succ j' => rw [ite_neg (Nat.not_lt_of_ge (Nat.succ_pos j')), ite_neg (Nat.succ_ne_zero j')]
  have hhi_sum_le : ∀ j, limb hi j + limb (KBase * hi) j ≤ 2 * (p * (B1 * B2)) := by
    intro j
    rw [Nat.two_mul]
    apply Nat.add_le_add (by rw [hhi_limb]; exact hprod_le (p + j))
    rw [hKhi_limb]
    cases j with
    | zero => rw [ite_pos rfl]; exact Nat.zero_le _
    | succ j' => rw [ite_neg (Nat.succ_ne_zero j'), Nat.succ_sub_one, hhi_limb]; exact hprod_le (p + j')
  have h2lt3 : 2 * (p * (B1 * B2)) ≤ 3 * (p * (B1 * B2)) := Nat.mul_le_mul_right _ (by decide : 2 ≤ 3)
  have hhi_fold_limb : ∀ j, limb (hi * (KBase + 1)) j = limb hi j + limb (KBase * hi) j := by
    intro j; rw [hhi_mul_eq]
    exact limb_add_no_carry j hi (KBase * hi) (fun i _ => Nat.lt_of_le_of_lt (Nat.le_trans (hhi_sum_le i) h2lt3) hcarry)
  have hfold_le : ∀ j, limb lo j + limb (hi * (KBase + 1)) j ≤ 3 * (p * (B1 * B2)) := by
    intro j
    rw [hhi_fold_limb j]
    have h1 : limb lo j ≤ p * (B1 * B2) := by
      rw [hlo_limb j]
      cases Nat.lt_or_ge j p with
      | inl hlt => rw [ite_pos hlt]; exact hprod_le j
      | inr hge => rw [ite_neg (Nat.not_lt_of_ge hge)]; exact Nat.zero_le _
    have h3 : 3 * (p * (B1 * B2)) = p * (B1 * B2) + 2 * (p * (B1 * B2)) := by
      rw [Nat.succ_mul 2, Nat.add_comm]
    rw [h3]
    exact Nat.add_le_add h1 (hhi_sum_le j)
  have hfold_limb : ∀ j, limb (foldTrinom (KBase ^ p) (a * b)) j = limb lo j + limb hi j + limb (KBase * hi) j := by
    intro j
    change limb (lo + hi * (KBase + 1)) j = _
    rw [limb_add_no_carry j lo (hi * (KBase + 1)) (fun i _ => Nat.lt_of_le_of_lt (hfold_le i) hcarry),
        hhi_fold_limb j, Nat.add_assoc]
  have hfold_zero : ∀ j, p ≤ j → limb (foldTrinom (KBase ^ p) (a * b)) j = 0 := by
    intro j hj
    rw [hfold_limb j, hlo_limb j, ite_neg (Nat.not_lt_of_ge hj), Nat.zero_add]
    have hge1 : p - 1 ≤ j := Nat.le_trans (Nat.sub_le p 1) hj
    rw [hhi_zero j hge1, Nat.zero_add, hKhi_limb j]
    cases j with
    | zero => rw [ite_pos rfl]
    | succ j' =>
      rw [ite_neg (Nat.succ_ne_zero j'), Nat.succ_sub_one]
      exact hhi_zero j' (Nat.sub_le_of_le_add hj)
  refine ⟨limb_eq_lt_pow p _ hfold_zero, fun j _ => by rw [hfold_limb j, Nat.add_assoc, ← hhi_fold_limb j]; exact hfold_le j, ?_⟩
  -- Step 2: PolyMod congruence using P_lo and P_hi:
  let Plo := kronToPM q p lo
  let Phi := kronToPM q (p - 1) hi
  have hAB_eq : pmMul q (kronToPM q p a) (kronToPM q p b) = pmAdd q Plo (pmMul q Phi (pmPow q pmT p)) := by
    refine pmEq_of_trim_coeff (pmTrim_pmMul q _ _) (pmTrim_pmAdd q _ _) (fun j => ?_)
    rw [pmCoeff_pmMul, pmCoeff_pmAdd, pmCoeff_kronToPM, pmCoeff_pmMul_pmPow_pmT hq, Nat.mod_mod, Nat.mod_mod]
    have hconv_mod : nSum (j + 1) (fun i => pmCoeff (kronToPM q p a) i * pmCoeff (kronToPM q p b) (j - i)) % q =
                     limb (a * b) j % q := by
      rw [hprod_limb j, ← natSum_mod q (j + 1) (fun i => pmCoeff (kronToPM q p a) i * pmCoeff (kronToPM q p b) (j - i)),
          ← natSum_mod q (j + 1) (fun i => limb a i * limb b (j - i))]
      apply congrArg (· % q)
      refine natSum_congr (j + 1) _ _ (fun i _ => ?_)
      rw [pmCoeff_kronToPM, pmCoeff_kronToPM]
      cases Nat.lt_or_ge i p with
      | inr hge => rw [ite_neg (Nat.not_lt_of_ge hge), limb_ge_zero ha.1 hge, Nat.zero_mul, Nat.zero_mul]
      | inl hlt =>
        rw [ite_pos hlt]
        cases Nat.lt_or_ge (j - i) p with
        | inr hge => rw [ite_neg (Nat.not_lt_of_ge hge), limb_ge_zero hb.1 hge, Nat.mul_zero, Nat.mul_zero]
        | inl hlt2 => rw [ite_pos hlt2, ← Nat.mul_mod]
    rw [hconv_mod]
    cases Nat.lt_or_ge j p with
    | inl hlt =>
      rw [ite_pos hlt, ite_pos hlt, hlo_limb j, ite_pos hlt, Nat.add_zero, Nat.mod_mod]
    | inr hge =>
      rw [ite_neg (Nat.not_lt_of_ge hge), ite_neg (Nat.not_lt_of_ge hge), Nat.zero_add, pmCoeff_kronToPM]
      cases Nat.lt_or_ge (j - p) (p - 1) with
      | inl hlt2 =>
        rw [ite_pos hlt2, hhi_limb (j - p), Nat.add_sub_of_le hge, Nat.mod_mod, Nat.mod_mod]
      | inr hge2 =>
        rw [ite_neg (Nat.not_lt_of_ge hge2), Nat.zero_mod, Nat.zero_mod]
        have hj2 : 2 * p - 1 ≤ j := by
          have hp1 : 1 ≤ p := Nat.le_trans (by decide : 1 ≤ 3) hp
          have h1 := Nat.add_le_add_left hge2 p
          rw [Nat.add_sub_of_le hge] at h1
          have h2 : 2 * p - 1 = p + (p - 1) := by rw [Nat.two_mul, Nat.add_sub_assoc hp1]
          rw [h2]; exact h1
        rw [hprod_zero_hi j hj2, Nat.zero_mod]
  have hfold_eq : kronToPM q p (foldTrinom (KBase ^ p) (a * b)) = pmAdd q Plo (pmMul q Phi (pmAdd q pmT [1])) := by
    refine pmEq_of_trim_coeff (pmTrim_idem q _) (pmTrim_pmAdd q _ _) (fun j => ?_)
    rw [pmCoeff_kronToPM, pmCoeff_pmAdd, pmCoeff_kronToPM, pmMul_add_right, pmMul_one_right,
        pmTrim_kronToPM, pmCoeff_pmAdd]
    have ht1 : pmMul q Phi pmT = pmMul q Phi (pmPow q pmT 1) := by rw [pmPow_one, pmMul_trim_right]
    rw [ht1, pmCoeff_pmMul_pmPow_pmT hq Phi 1 j, pmCoeff_kronToPM, pmCoeff_kronToPM]
    cases Nat.lt_or_ge j p with
    | inr hge =>
      rw [ite_neg (Nat.not_lt_of_ge hge), ite_neg (Nat.not_lt_of_ge hge), Nat.zero_add]
      have hge_m1 : p - 1 ≤ j := Nat.le_trans (Nat.sub_le p 1) hge
      rw [ite_neg (Nat.not_lt_of_ge hge_m1), Nat.add_zero]
      have hj1 : ¬ j < 1 := Nat.not_lt_of_ge (Nat.le_trans (Nat.le_trans (by decide : 1 ≤ 3) hp) hge)
      rw [ite_neg hj1]
      have hjm1 : p - 1 ≤ j - 1 := Nat.sub_le_sub_right hge 1
      rw [ite_neg (Nat.not_lt_of_ge hjm1), Nat.zero_mod, Nat.zero_mod, Nat.zero_mod, Nat.zero_mod]
    | inl hlt =>
      rw [ite_pos hlt, ite_pos hlt, Nat.mod_mod, hfold_limb j]
      have hhi_j : (if j < p - 1 then limb hi j % q else 0) = limb hi j % q := by
        cases Nat.lt_or_ge j (p - 1) with
        | inl h1 => rw [ite_pos h1]
        | inr h1 => rw [ite_neg (Nat.not_lt_of_ge h1), hhi_zero j h1, Nat.zero_mod]
      have hKhi_j : (if j < 1 then 0 else (if j - 1 < p - 1 then limb hi (j - 1) % q else 0) % q) = limb (KBase * hi) j % q := by
        rw [hKhi_limb j]
        cases j with
        | zero => rw [ite_pos Nat.zero_lt_one, ite_pos rfl, Nat.zero_mod]
        | succ j' =>
          rw [ite_neg (Nat.not_lt_of_ge (Nat.succ_pos j')), ite_neg (Nat.succ_ne_zero j'), Nat.succ_sub_one]
          have hlt' : j' < p - 1 := Nat.lt_sub_of_add_lt hlt
          rw [ite_pos hlt', Nat.mod_mod]
      rw [hhi_j, hKhi_j, Nat.mod_mod, Nat.add_comm (limb (KBase * hi) j % q),
          ← Nat.add_mod (limb hi j), ← Nat.add_mod (limb lo j), ← Nat.add_assoc]
  rw [hfold_eq, hAB_eq]
  exact pmCong_add hq0 (pmCong_refl hq0 _ Plo)
    (pmCong_mul hq0 (pmCong_refl hq0 _ Phi) (pmCong_symm hq0 pmCong_trinom_pow_p))

/-- Soundness of `kronMul8`: maintains `LimbsBounded q p` and multiplies modulo `(t^p - t - 1, q)`. -/
theorem kronMul8_sound {p q k : Nat} {splits : List Nat}
    (hv : ValidKronParams p q k) (hsp : IsSplitChain KBase8 k splits)
    {a b : Nat} (ha : LimbsBounded q p a) (hb : LimbsBounded q p b) :
    LimbsBounded q p (kronMul8 (KBase ^ p) q splits a b) ∧
    pmCong q (trinomPM p q) (kronToPM q p (kronMul8 (KBase ^ p) q splits a b))
                            (pmMul q (kronToPM q p a) (kronToPM q p b)) := by
  have hq0 : 0 < q := Nat.lt_of_lt_of_le (by decide : 0 < 2) hv.2.1
  have hqK : q ≤ KBase := Nat.le_of_lt (validKron_q_lt_KBase hv)
  have hcarry : 3 * (p * (q * q)) < KBase := by
    have h1 : 3 * (p * (q * q)) ≤ 96 * p * q * q * q := by
      have hq1 : 1 ≤ q := Nat.le_trans (by decide : 1 ≤ 2) hv.2.1
      have h3 : 3 ≤ 96 := by decide
      have ha1 : 3 * p * q * q ≤ 96 * p * q * q := Nat.mul_le_mul_right q (Nat.mul_le_mul_right q (Nat.mul_le_mul_right p h3))
      have ha2 : 96 * p * q * q ≤ 96 * p * q * q * q := Nat.le_mul_of_pos_right _ hq1
      have hrew : 3 * (p * (q * q)) = 3 * p * q * q := by rw [← Nat.mul_assoc 3 p, ← Nat.mul_assoc (3 * p) q]
      rw [hrew]; exact Nat.le_trans ha1 ha2
    exact Nat.lt_of_le_of_lt (Nat.le_trans h1 (Nat.le_add_left _ _)) hv.2.2.2
  have ⟨hfold_lt, _, hfold_cong⟩ := foldTrinom_mul_sound hv.1 hv.2.1 ha hb hcarry
  have ⟨hbd, hpm⟩ := modLimbs8_sound hq0 hqK hv.2.2.1 hsp hfold_lt
  refine ⟨hbd, ?_⟩
  unfold kronMul8
  rw [hpm]
  exact hfold_cong

/-- Soundness of `kronPowLoop8`: computes `acc · base^e mod (t^p - t - 1, q)`. -/
theorem kronPowLoop8_sound {p q k : Nat} {splits : List Nat}
    (hv : ValidKronParams p q k) (hsp : IsSplitChain KBase8 k splits) :
    ∀ (fuel e base acc : Nat), e < 2 ^ fuel →
      LimbsBounded q p base → LimbsBounded q p acc →
      LimbsBounded q p (kronPowLoop8 (KBase ^ p) q splits fuel e base acc) ∧
      pmCong q (trinomPM p q)
        (kronToPM q p (kronPowLoop8 (KBase ^ p) q splits fuel e base acc))
        (pmMul q (kronToPM q p acc) (pmPow q (kronToPM q p base) e))
  | 0, e, base, acc, he, _, hacc => by
    have hq0 : 0 < q := Nat.lt_of_lt_of_le (by decide : 0 < 2) hv.2.1
    have h0 : e = 0 := Nat.lt_one_iff.mp he
    rw [h0]
    refine ⟨hacc, ?_⟩
    change pmCong q (trinomPM p q) (kronToPM q p acc) (pmMul q (kronToPM q p acc) [1])
    rw [pmMul_one_right, pmTrim_kronToPM]
    exact pmCong_refl hq0 _ _
  | fuel + 1, e, base, acc, he, hbase, hacc => by
    have hq0 : 0 < q := Nat.lt_of_lt_of_le (by decide : 0 < 2) hv.2.1
    unfold kronPowLoop8
    cases he0 : (e == 0) with
    | true =>
      have h0 : e = 0 := nat_beq_eq_true_iff.mp he0
      rw [h0]
      refine ⟨hacc, ?_⟩
      change pmCong q (trinomPM p q) (kronToPM q p acc) (pmMul q (kronToPM q p acc) [1])
      rw [pmMul_one_right, pmTrim_kronToPM]
      exact pmCong_refl hq0 _ _
    | false =>
      have hdiv_lt : e / 2 < 2 ^ fuel := by
        apply nat_lt_of_mul_lt_mul_left (a := 2)
        have hle : 2 * (e / 2) ≤ e := by
          have hdm := Nat.div_add_mod e 2
          have h1 : 2 * (e / 2) ≤ 2 * (e / 2) + e % 2 := Nat.le_add_right _ _
          rw [hdm] at h1; exact h1
        rw [Nat.mul_comm 2 (2 ^ fuel)]
        exact Nat.lt_of_le_of_lt hle he
      dsimp only
      have ⟨hsq_bd, hsq_cong⟩ := kronMul8_sound hv hsp hbase hbase
      cases hrem : e % 2 with
      | zero =>
        change LimbsBounded q p (kronPowLoop8 (KBase ^ p) q splits fuel (e / 2) (kronMul8 (KBase ^ p) q splits base base) acc) ∧ _
        have ⟨hbd, hrec⟩ := kronPowLoop8_sound hv hsp fuel (e / 2) _ acc hdiv_lt hsq_bd hacc
        refine ⟨hbd, ?_⟩
        have hpow_sq : pmCong q (trinomPM p q)
            (pmPow q (kronToPM q p (kronMul8 (KBase ^ p) q splits base base)) (e / 2))
            (pmPow q (kronToPM q p base) e) := by
          have h1 := pmCong_pow hq0 hsq_cong (e / 2)
          have h2 : pmPow q (pmMul q (kronToPM q p base) (kronToPM q p base)) (e / 2) =
                    pmPow q (kronToPM q p base) e := by
            have hdm := Nat.div_add_mod e 2
            rw [hrem, Nat.add_zero] at hdm
            have hsq2 : pmMul q (kronToPM q p base) (kronToPM q p base) = pmPow q (kronToPM q p base) 2 := by
              change pmMul q (kronToPM q p base) (kronToPM q p base) = pmMul q (pmMul q [1] (kronToPM q p base)) (kronToPM q p base)
              rw [pmMul_one_left, pmTrim_kronToPM]
            rw [hsq2, ← pmPow_mul hv.2.1, hdm]
          rw [h2] at h1; exact h1
        exact pmCong_trans hq0 hrec (pmCong_mul hq0 (pmCong_refl hq0 _ _) hpow_sq)
      | succ r =>
        have hr0 : r = 0 := by
          have hlt := Nat.mod_lt e (by decide : 0 < 2)
          rw [hrem] at hlt
          exact Nat.lt_one_iff.mp (Nat.lt_of_succ_lt_succ hlt)
        subst hr0
        change LimbsBounded q p (kronPowLoop8 (KBase ^ p) q splits fuel (e / 2)
                  (kronMul8 (KBase ^ p) q splits base base) (kronMul8 (KBase ^ p) q splits acc base)) ∧ _
        have ⟨hacc'_bd, hacc'_cong⟩ := kronMul8_sound hv hsp hacc hbase
        have ⟨hbd, hrec⟩ := kronPowLoop8_sound hv hsp fuel (e / 2) _ _ hdiv_lt hsq_bd hacc'_bd
        refine ⟨hbd, ?_⟩
        have hpow_sq : pmCong q (trinomPM p q)
            (pmPow q (kronToPM q p (kronMul8 (KBase ^ p) q splits base base)) (e / 2))
            (pmPow q (kronToPM q p base) (2 * (e / 2))) := by
          have h1 := pmCong_pow hq0 hsq_cong (e / 2)
          have hsq2 : pmMul q (kronToPM q p base) (kronToPM q p base) = pmPow q (kronToPM q p base) 2 := by
            change pmMul q (kronToPM q p base) (kronToPM q p base) = pmMul q (pmMul q [1] (kronToPM q p base)) (kronToPM q p base)
            rw [pmMul_one_left, pmTrim_kronToPM]
          rw [hsq2, ← pmPow_mul hv.2.1] at h1; exact h1
        have hcomb := pmCong_mul hq0 hacc'_cong hpow_sq
        have hdm := Nat.div_add_mod e 2
        rw [hrem] at hdm
        have heq_mul : pmMul q (pmMul q (kronToPM q p acc) (kronToPM q p base)) (pmPow q (kronToPM q p base) (2 * (e / 2))) =
                       pmMul q (kronToPM q p acc) (pmPow q (kronToPM q p base) e) := by
          rw [pmMul_assoc, pmMul_comm q (kronToPM q p base)]
          change pmMul q (kronToPM q p acc) (pmPow q (kronToPM q p base) (2 * (e / 2) + 1)) = _
          rw [hdm]
        rw [heq_mul] at hcomb
        exact pmCong_trans hq0 hrec hcomb

/-! ### Soundness of Balanced-Tree Brent–Kung Modular Composition (`kronComp8_sound`) -/

private theorem pmEvalPoly_kron_split {q : Nat} (hq : 2 ≤ q) (B : PolyMod) :
    ∀ (m1 m2 a : Nat),
      pmEvalPoly q (kronToPM q (m1 + m2) a) B =
      pmAdd q (pmEvalPoly q (kronToPM q m1 (a % KBase ^ m1)) B)
              (pmMul q (pmPow q B m1) (pmEvalPoly q (kronToPM q m2 (a / KBase ^ m1)) B)) := by
  have hq0 : 0 < q := Nat.lt_of_lt_of_le (by decide : 0 < 2) hq
  -- First prove pmEvalPoly q (pmTrim q P) B = pmEvalPoly q P B!
  have heval_trim : ∀ P : PolyMod, pmEvalPoly q (pmTrim q P) B = pmEvalPoly q P B := by
    intro P; induction P with
    | nil => rfl
    | cons c cs ih =>
      rw [pmTrim_cons]
      cases hcs : pmTrim q cs with
      | nil =>
        rw [hcs] at ih
        have hcs0 : pmEvalPoly q cs B = [] := ih.symm
        change pmEvalPoly q (match c % q with | 0 => [] | r + 1 => [r + 1]) B =
               pmAdd q [c % q] (pmMul q B (pmEvalPoly q cs B))
        rw [hcs0, pmMul_zero_right, pmAdd_zero_right]
        cases hc : c % q with
        | zero =>
          change [] = pmTrim q [0]
          rw [pmTrim_cons]; change [] = (match 0 % q with | 0 => [] | r + 1 => [r + 1]); rw [Nat.zero_mod]
        | succ r =>
          change pmAdd q [(r + 1) % q] (pmMul q B []) = pmTrim q [r + 1]
          rw [pmMul_zero_right, pmAdd_zero_right, pmTrim_cons, pmTrim_cons]
          change (match (r + 1) % q % q with | 0 => [] | k + 1 => [k + 1]) = (match (r + 1) % q with | 0 => [] | k + 1 => [k + 1])
          rw [Nat.mod_mod]
      | cons t ts =>
        rw [hcs] at ih
        change pmAdd q [c % q % q] (pmMul q B (pmEvalPoly q (t :: ts) B)) =
               pmAdd q [c % q] (pmMul q B (pmEvalPoly q cs B))
        rw [Nat.mod_mod, ih]
  intro m1; induction m1 with
  | zero =>
    intro m2 a
    rw [Nat.zero_add, Nat.pow_zero, Nat.div_one]
    change pmEvalPoly q (kronToPM q m2 a) B = pmAdd q [] (pmMul q [1] (pmEvalPoly q (kronToPM q m2 a) B))
    rw [pmMul_one_left, pmAdd_zero_left, pmTrim_idem, pmEvalPoly_trim]
  | succ k ih =>
    intro m2 a
    unfold kronToPM
    rw [heval_trim, heval_trim, heval_trim]
    rw [Nat.succ_add]
    change pmAdd q [a % KBase % q % q] (pmMul q B (pmEvalPoly q (kronToPMRaw q (k + m2) (a / KBase)) B)) =
           pmAdd q (pmAdd q [a % KBase ^ (k + 1) % KBase % q % q] (pmMul q B (pmEvalPoly q (kronToPMRaw q k (a % KBase ^ (k + 1) / KBase)) B)))
                   (pmMul q (pmMul q (pmPow q B k) B) (pmEvalPoly q (kronToPMRaw q m2 (a / KBase ^ (k + 1))) B))
    have hrec := ih m2 (a / KBase)
    unfold kronToPM at hrec
    rw [heval_trim, heval_trim, heval_trim] at hrec
    have hmod0 : a % KBase ^ (k + 1) % KBase = a % KBase := by
      have h1 := limb_mod_pow a (k + 1) 0
      rw [ite_pos (Nat.zero_lt_succ k)] at h1
      unfold limb at h1; rw [Nat.pow_zero, Nat.div_one, Nat.div_one] at h1; exact h1
    have hdiv_mod : a % KBase ^ (k + 1) / KBase = (a / KBase) % KBase ^ k := by
      have h1 : ∀ j, limb (a % KBase ^ (k + 1) / KBase) j = limb ((a / KBase) % KBase ^ k) j := by
        intro j
        have hL := limb_div_pow (a % KBase ^ (k + 1)) 1 j
        rw [Nat.pow_one] at hL; rw [hL, limb_mod_pow, limb_mod_pow]
        have hR := limb_div_pow a 1 j; rw [Nat.pow_one] at hR; rw [hR]
        cases Nat.lt_or_ge j k with
        | inl hlt =>
          have hlt' : 1 + j < k + 1 := by rw [Nat.add_comm]; exact Nat.succ_lt_succ hlt
          rw [ite_pos hlt, ite_pos hlt']
        | inr hge =>
          have hge' : k + 1 ≤ 1 + j := by rw [Nat.add_comm 1 j]; exact Nat.succ_le_succ hge
          rw [ite_neg (Nat.not_lt_of_ge hge), ite_neg (Nat.not_lt_of_ge hge')]
      -- Equal limbs and both < KBase ^ k => equal!
      have heq_limbs : ∀ n x y, x < KBase ^ n → y < KBase ^ n → (∀ j, limb x j = limb y j) → x = y := by
        intro n; induction n with
        | zero => intro x y hx hy _; exact (Nat.lt_one_iff.mp hx).trans (Nat.lt_one_iff.mp hy).symm
        | succ r ihr =>
          intro x y hx hy hl
          have hdm_x := Nat.div_add_mod x KBase
          have hdm_y := Nat.div_add_mod y KBase
          have hm : x % KBase = y % KBase := by
            have := hl 0; unfold limb at this; rw [Nat.pow_zero, Nat.div_one, Nat.div_one] at this; exact this
          have hdx_lt : x / KBase < KBase ^ r := by
            apply nat_lt_of_mul_lt_mul_left (a := KBase)
            have hle : KBase * (x / KBase) ≤ x := by
              have hle1 : KBase * (x / KBase) ≤ KBase * (x / KBase) + x % KBase := Nat.le_add_right _ _
              rw [hdm_x] at hle1; exact hle1
            rw [Nat.mul_comm KBase (KBase ^ r), ← Nat.pow_succ]; exact Nat.lt_of_le_of_lt hle hx
          have hdy_lt : y / KBase < KBase ^ r := by
            apply nat_lt_of_mul_lt_mul_left (a := KBase)
            have hle : KBase * (y / KBase) ≤ y := by
              have hle1 : KBase * (y / KBase) ≤ KBase * (y / KBase) + y % KBase := Nat.le_add_right _ _
              rw [hdm_y] at hle1; exact hle1
            rw [Nat.mul_comm KBase (KBase ^ r), ← Nat.pow_succ]; exact Nat.lt_of_le_of_lt hle hy
          have hd : x / KBase = y / KBase := ihr _ _ hdx_lt hdy_lt (fun j => by
            have h1 := limb_div_pow x 1 j; have h2 := limb_div_pow y 1 j
            rw [Nat.pow_one] at h1 h2; rw [h1, h2]; exact hl (1 + j))
          rw [← hdm_x, ← hdm_y, hd, hm]
      have hL_lt : a % KBase ^ (k + 1) / KBase < KBase ^ k := by
        apply nat_lt_of_mul_lt_mul_left (a := KBase)
        have hdm := Nat.div_add_mod (a % KBase ^ (k + 1)) KBase
        have hle : KBase * (a % KBase ^ (k + 1) / KBase) ≤ a % KBase ^ (k + 1) := by
          have h1 : KBase * (a % KBase ^ (k + 1) / KBase) ≤ KBase * (a % KBase ^ (k + 1) / KBase) + a % KBase ^ (k + 1) % KBase := Nat.le_add_right _ _
          rw [hdm] at h1; exact h1
        rw [Nat.mul_comm KBase (KBase ^ k), ← Nat.pow_succ]
        exact Nat.lt_of_le_of_lt hle (Nat.mod_lt a (Nat.pow_pos KBase_pos))
      exact heq_limbs k _ _ hL_lt (Nat.mod_lt _ (Nat.pow_pos KBase_pos)) h1
    have hdiv_div : a / KBase / KBase ^ k = a / KBase ^ (k + 1) := by
      have := div_pow_mul_local a KBase 1 k
      rw [Nat.pow_one, Nat.add_comm] at this; exact this
    rw [hdiv_div] at hrec
    rw [hrec, hmod0, hdiv_mod, pmMul_add_right, pmAdd_assoc]
    apply congrArg (pmAdd q _ )
    apply congrArg (pmAdd q _)
    rw [← pmMul_assoc, pmMul_comm q B (pmPow q B k)]

/-- Structural spec for descending squaring list `[B^(2^(k-1)), ..., B^2, B]` modulo `F`. -/
private inductive IsPowChain (p q : Nat) (F B : PolyMod) : Nat → List Nat → Prop
  | zero : IsPowChain p q F B 0 []
  | succ {k hd : Nat} {tl : List Nat} :
      LimbsBounded q p hd →
      pmCong q F (kronToPM q p hd) (pmPow q B (2 ^ k)) →
      IsPowChain p q F B k tl →
      IsPowChain p q F B (k + 1) (hd :: tl)

private theorem buildPowRev_spec {p q k_sp : Nat} {splits : List Nat}
    (hv : ValidKronParams p q k_sp) (hsp : IsSplitChain KBase8 k_sp splits) (B : PolyMod) :
    ∀ (m r cur : Nat) (acc : List Nat),
      LimbsBounded q p cur →
      pmCong q (trinomPM p q) (kronToPM q p cur) (pmPow q B (2 ^ r)) →
      IsPowChain p q (trinomPM p q) B r acc →
      let res := buildPowRev (KBase ^ p) q splits m cur acc
      IsPowChain p q (trinomPM p q) B (m + r) res.1 ∧
      LimbsBounded q p res.2 ∧
      pmCong q (trinomPM p q) (kronToPM q p res.2) (pmPow q B (2 ^ (m + r)))
  | 0, r, cur, acc, hcur_bd, hcur_c, hacc => by
    rw [Nat.zero_add]; exact ⟨hacc, hcur_bd, hcur_c⟩
  | m + 1, r, cur, acc, hcur_bd, hcur_c, hacc => by
    have hq0 : 0 < q := Nat.lt_of_lt_of_le (by decide : 0 < 2) hv.2.1
    unfold buildPowRev
    have ⟨hsq_bd, hsq_c⟩ := kronMul8_sound hv hsp hcur_bd hcur_bd
    have hsq_pow : pmCong q (trinomPM p q) (kronToPM q p (kronMul8 (KBase ^ p) q splits cur cur)) (pmPow q B (2 ^ (r + 1))) := by
      have h1 := pmCong_trans hq0 hsq_c (pmCong_mul hq0 hcur_c hcur_c)
      rw [← pmPow_add hv.2.1, ← Nat.two_mul, Nat.mul_comm 2, ← Nat.pow_succ] at h1
      exact h1
    have hrec := buildPowRev_spec hv hsp B m (r + 1) _ (cur :: acc) hsq_bd hsq_pow
      (IsPowChain.succ hcur_bd hcur_c hacc)
    rw [Nat.add_succ, ← Nat.succ_add] at hrec
    exact hrec

/-- Structural spec for a balanced baby-step `BTree` rooted at `base` with `2^k` powers `base · B^0 .. base · B^(2^k-1)`. -/
private inductive IsBabyTree (p q : Nat) (F B : PolyMod) : Nat → PolyMod → BTree → Prop
  | leaf {v : Nat} {base : PolyMod} :
      LimbsBounded q p v →
      pmCong q F (kronToPM q p v) base →
      IsBabyTree p q F B 0 base (BTree.leaf v)
  | node {k : Nat} {base : PolyMod} {l r : BTree} :
      IsBabyTree p q F B k base l →
      IsBabyTree p q F B k (pmMul q base (pmPow q B (2 ^ k))) r →
      IsBabyTree p q F B (k + 1) base (BTree.node l r)

private theorem buildBabyTree_spec {p q k_sp : Nat} {splits : List Nat}
    (hv : ValidKronParams p q k_sp) (hsp : IsSplitChain KBase8 k_sp splits) (B : PolyMod) :
    ∀ {kb : Nat} {pows : List Nat}, IsPowChain p q (trinomPM p q) B kb pows →
    ∀ (cur : Nat) (base : PolyMod),
      LimbsBounded q p cur →
      pmCong q (trinomPM p q) (kronToPM q p cur) base →
      IsBabyTree p q (trinomPM p q) B kb base (buildBabyTree (KBase ^ p) q splits pows cur)
  | 0, _, IsPowChain.zero, cur, base, hbd, hc => IsBabyTree.leaf hbd hc
  | k + 1, _, IsPowChain.succ hhd_bd hhd_c htl, cur, base, hbd, hc => by
    have hq0 : 0 < q := Nat.lt_of_lt_of_le (by decide : 0 < 2) hv.2.1
    unfold buildBabyTree
    have ⟨hmul_bd, hmul_c⟩ := kronMul8_sound hv hsp hbd hhd_bd
    have hmul_base : pmCong q (trinomPM p q) (kronToPM q p (kronMul8 (KBase ^ p) q splits cur _)) (pmMul q base (pmPow q B (2 ^ k))) :=
      pmCong_trans hq0 hmul_c (pmCong_mul hq0 hc hhd_c)
    exact IsBabyTree.node (buildBabyTree_spec hv hsp B htl cur base hbd hc)
      (buildBabyTree_spec hv hsp B htl _ _ hmul_bd hmul_base)

private theorem dotBTree_sound {p q : Nat} (hq : 2 ≤ q) (B : PolyMod) :
    ∀ {kb : Nat} {spList : List Nat} {base : PolyMod} {bt : BTree},
      IsSplitChain KBase kb spList →
      IsBabyTree p q (trinomPM p q) B kb base bt →
      ∀ (a : Nat), (∀ j, j < 2 ^ kb → limb a j < q) →
      2 ^ kb * (q * q) < KBase →
      LimbsBounded (2 ^ kb * (q * q)) p (dotBTree spList a bt) ∧
      pmCong q (trinomPM p q) (kronToPM q p (dotBTree spList a bt))
                              (pmMul q base (pmEvalPoly q (kronToPM q (2 ^ kb) a) B))
  | 0, _, base, _, IsSplitChain.zero, @IsBabyTree.leaf _ _ _ _ v _ hv_bd hv_c, a, ha_bd, hbound => by
    have hq0 : 0 < q := Nat.lt_of_lt_of_le (by decide : 0 < 2) hq
    rw [Nat.pow_zero, Nat.one_mul] at hbound ⊢
    have ha0 : a % KBase < q := by
      have := ha_bd 0 Nat.zero_lt_one; unfold limb at this; rw [Nat.pow_zero, Nat.div_one] at this; exact this
    have hsc_lt : ∀ j, (a % KBase) * limb v j < q * q := by
      intro j
      cases Nat.lt_or_ge j p with
      | inr hge => rw [limb_ge_zero hv_bd.1 hge, Nat.mul_zero]; exact Nat.mul_pos hq0 hq0
      | inl hlt =>
        have h1 : (a % KBase) * limb v j ≤ (a % KBase) * (q - 1) :=
          Nat.mul_le_mul_left _ (Nat.le_sub_one_of_lt (hv_bd.2 j hlt))
        have h2 : (a % KBase) * (q - 1) < q * q := by
          have h3 : (a % KBase) * (q - 1) ≤ (a % KBase) * q := Nat.mul_le_mul_left _ (Nat.sub_le q 1)
          exact Nat.lt_of_le_of_lt h3 (Nat.mul_lt_mul_of_pos_right ha0 hq0)
        exact Nat.lt_of_le_of_lt h1 h2
    have hsc_limb : ∀ j, limb ((a % KBase) * v) j = (a % KBase) * limb v j := fun j =>
      limb_scale_no_carry j (a % KBase) v (fun i _ => Nat.lt_trans (hsc_lt i) hbound)
    have hltp : (a % KBase) * v < KBase ^ p :=
      limb_eq_lt_pow p _ (fun j hj => by rw [hsc_limb j, limb_ge_zero hv_bd.1 hj, Nat.mul_zero])
    unfold dotBTree
    refine ⟨⟨hltp, fun j _ => by rw [hsc_limb j]; exact hsc_lt j⟩, ?_⟩
    have hkron_sc : kronToPM q p ((a % KBase) * v) = pmMul q (kronToPM q p v) [a % KBase % q] := by
      refine pmEq_of_trim_coeff (pmTrim_idem q _) (pmTrim_pmMul q _ _) (fun j => ?_)
      rw [pmCoeff_kronToPM, pmCoeff_pmMul, Nat.mod_mod]
      rw [natSum_single (j + 1) j (Nat.lt_succ_self j) _ (fun i hi hne => ?_)]
      · rw [Nat.sub_self]
        change (if j < p then limb ((a % KBase) * v) j % q else 0) % q =
               (pmCoeff (kronToPM q p v) j * (a % KBase % q)) % q
        rw [pmCoeff_kronToPM, hsc_limb j]
        cases Nat.lt_or_ge j p with
        | inr hge => rw [ite_neg (Nat.not_lt_of_ge hge), ite_neg (Nat.not_lt_of_ge hge), Nat.zero_mul, Nat.zero_mod]
        | inl hlt =>
          rw [ite_pos hlt, ite_pos hlt, Nat.mod_mod, Nat.mul_comm (a % KBase), Nat.mul_mod]
      · have hgt : 0 < j - i := by
          cases hsub : j - i with
          | zero => exact False.elim (hne (Nat.le_antisymm (Nat.le_of_lt_succ hi) (Nat.le_of_sub_eq_zero hsub)))
          | succ _ => exact Nat.succ_pos _
        cases hsub : j - i with
        | zero => rw [hsub] at hgt; cases hgt
        | succ _ => exact Nat.mul_zero _
    have heval1 : pmEvalPoly q (kronToPM q 1 a) B = pmTrim q [a % KBase % q] := by
      unfold kronToPM kronToPMRaw
      rw [pmTrim_cons]
      change pmEvalPoly q (match a % KBase % q % q with | 0 => [] | r + 1 => [r + 1]) B = pmTrim q [a % KBase % q]
      rw [Nat.mod_mod]
      cases hc : a % KBase % q with
      | zero =>
        rw [pmTrim_cons]; change [] = (match 0 % q with | 0 => [] | r + 1 => [r + 1]); rw [Nat.zero_mod]
      | succ r =>
        change pmAdd q [(r + 1) % q] (pmMul q B []) = pmTrim q [r + 1]
        rw [pmMul_zero_right, pmAdd_zero_right, pmTrim_cons, pmTrim_cons]
        change (match (r + 1) % q % q with | 0 => [] | k + 1 => [k + 1]) = (match (r + 1) % q with | 0 => [] | k + 1 => [k + 1])
        rw [Nat.mod_mod]
    rw [hkron_sc, heval1, pmMul_trim_right]
    exact pmCong_mul hq0 hv_c (pmCong_refl hq0 _ _)
  | k + 1, _ :: spTl, base, BTree.node bl br, IsSplitChain.succ hsp_tl, IsBabyTree.node hl_bt hr_bt, a, ha_bd, hbound => by
    have hq0 : 0 < q := Nat.lt_of_lt_of_le (by decide : 0 < 2) hq
    unfold dotBTree
    cases ha0 : (a == 0) with
    | true =>
      have h0 : a = 0 := nat_beq_eq_true_iff.mp ha0
      rw [h0, kronToPM_zero]
      refine ⟨⟨Nat.pow_pos KBase_pos, fun j _ => by rw [limb_zero]; exact Nat.mul_pos (Nat.pow_pos (by decide : 0 < 2)) (Nat.mul_pos hq0 hq0)⟩, ?_⟩
      rw [kronToPM_zero]; change pmCong q _ [] (pmMul q base []); rw [pmMul_zero_right]
      exact pmCong_refl hq0 _ _
    | false =>
      dsimp only
      have hhalf_bd : 2 ^ k * (q * q) < KBase :=
        Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_succ k))) hbound
      have hlo_a : ∀ j, j < 2 ^ k → limb (a % KBase ^ (2 ^ k)) j < q := by
        intro j hj
        rw [limb_mod_pow, ite_pos hj]
        exact ha_bd j (Nat.lt_of_lt_of_le hj (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_succ k)))
      have hhi_a : ∀ j, j < 2 ^ k → limb (a / KBase ^ (2 ^ k)) j < q := by
        intro j hj
        rw [limb_div_pow]
        have hlt2 : 2 ^ k + j < 2 ^ (k + 1) := by
          rw [Nat.pow_succ, Nat.mul_two]; exact Nat.add_lt_add_left hj (2 ^ k)
        exact ha_bd (2 ^ k + j) hlt2
      have ⟨hlo_bd, hlo_c⟩ := dotBTree_sound hq B hsp_tl hl_bt (a % KBase ^ (2 ^ k)) hlo_a hhalf_bd
      have ⟨hhi_bd, hhi_c⟩ := dotBTree_sound hq B hsp_tl hr_bt (a / KBase ^ (2 ^ k)) hhi_a hhalf_bd
      have hsum_bd : ∀ j, limb (dotBTree spTl (a % KBase ^ (2 ^ k)) bl) j + limb (dotBTree spTl (a / KBase ^ (2 ^ k)) br) j < 2 ^ (k + 1) * (q * q) := by
        intro j
        rw [Nat.pow_succ, Nat.mul_two, Nat.add_mul]
        cases Nat.lt_or_ge j p with
        | inl hlt => exact Nat.add_lt_add (hlo_bd.2 j hlt) (hhi_bd.2 j hlt)
        | inr hge =>
          rw [limb_ge_zero hlo_bd.1 hge, limb_ge_zero hhi_bd.1 hge, Nat.add_zero]
          exact Nat.add_pos_left (Nat.mul_pos (Nat.pow_pos (by decide : 0 < 2)) (Nat.mul_pos hq0 hq0)) _
      have hadd_limb : ∀ j, limb (dotBTree spTl (a % KBase ^ (2 ^ k)) bl + dotBTree spTl (a / KBase ^ (2 ^ k)) br) j =
                            limb (dotBTree spTl (a % KBase ^ (2 ^ k)) bl) j + limb (dotBTree spTl (a / KBase ^ (2 ^ k)) br) j := fun j =>
        limb_add_no_carry j _ _ (fun i _ => Nat.lt_trans (hsum_bd i) hbound)
      have hltp : dotBTree spTl (a % KBase ^ (2 ^ k)) bl + dotBTree spTl (a / KBase ^ (2 ^ k)) br < KBase ^ p :=
        limb_eq_lt_pow p _ (fun j hj => by rw [hadd_limb j, limb_ge_zero hlo_bd.1 hj, limb_ge_zero hhi_bd.1 hj])
      refine ⟨⟨hltp, fun j _ => by rw [hadd_limb j]; exact hsum_bd j⟩, ?_⟩
      have hkron_add : kronToPM q p (dotBTree spTl (a % KBase ^ (2 ^ k)) bl + dotBTree spTl (a / KBase ^ (2 ^ k)) br) =
                       pmAdd q (kronToPM q p (dotBTree spTl (a % KBase ^ (2 ^ k)) bl))
                               (kronToPM q p (dotBTree spTl (a / KBase ^ (2 ^ k)) br)) := by
        refine pmEq_of_trim_coeff (pmTrim_idem q _) (pmTrim_pmAdd q _ _) (fun j => ?_)
        rw [pmCoeff_kronToPM, pmCoeff_pmAdd, pmCoeff_kronToPM, pmCoeff_kronToPM, Nat.mod_mod]
        cases Nat.lt_or_ge j p with
        | inr hge => rw [ite_neg (Nat.not_lt_of_ge hge), ite_neg (Nat.not_lt_of_ge hge), ite_neg (Nat.not_lt_of_ge hge), Nat.add_zero, Nat.zero_mod]
        | inl hlt => rw [ite_pos hlt, ite_pos hlt, ite_pos hlt, hadd_limb j, Nat.mod_mod, Nat.add_mod]
      rw [hkron_add]
      have hsplit := pmEvalPoly_kron_split hq B (2 ^ k) (2 ^ k) a
      have h2k : 2 ^ k + 2 ^ k = 2 ^ (k + 1) := by rw [Nat.pow_succ, Nat.mul_two]
      rw [h2k] at hsplit
      rw [hsplit, pmMul_add_right, ← pmMul_assoc]
      exact pmCong_add hq0 hlo_c hhi_c

private theorem nat_mul_96 (p q : Nat) : 3 * (p * (32 * q * q * q)) = 96 * p * q * q * q := by
  rw [Nat.mul_assoc 32 q q, Nat.mul_assoc 32 (q * q) q]
  rw [← Nat.mul_assoc p 32, Nat.mul_comm p 32, ← Nat.mul_assoc 3 (32 * p), ← Nat.mul_assoc 3 32 p]
  change (96 * p) * ((q * q) * q) = 96 * p * q * q * q
  rw [← Nat.mul_assoc (96 * p) (q * q) q, ← Nat.mul_assoc (96 * p) q q]

private theorem compTreeNoLeafMod_sound {p q k_sp kb : Nat} {splits babySplits : List Nat}
    (hv : ValidKronParams p q k_sp) (hsp : IsSplitChain KBase8 k_sp splits)
    (hkb5 : kb ≤ 5) (hBS : IsSplitChain KBase kb babySplits)
    {B : PolyMod} {bt : BTree} (hbt : IsBabyTree p q (trinomPM p q) B kb [1] bt) :
    ∀ {kg : Nat} {gSplits gPows : List Nat},
      IsSplitChain (KBase ^ (2 ^ kb)) kg gSplits →
      IsPowChain p q (trinomPM p q) (pmPow q B (2 ^ kb)) kg gPows →
      ∀ (a : Nat), (∀ j, j < 2 ^ (kb + kg) → limb a j < q) →
      LimbsBounded (32 * q * q) p (compTreeNoLeafMod (KBase ^ p) q splits babySplits bt gSplits gPows a) ∧
      pmCong q (trinomPM p q)
        (kronToPM q p (compTreeNoLeafMod (KBase ^ p) q splits babySplits bt gSplits gPows a))
        (pmEvalPoly q (kronToPM q (2 ^ (kb + kg)) a) B)
  | 0, _, _, IsSplitChain.zero, IsPowChain.zero, a, ha_bd => by
    have hq0 : 0 < q := Nat.lt_of_lt_of_le (by decide : 0 < 2) hv.2.1
    rw [Nat.add_zero] at ha_bd ⊢
    unfold compTreeNoLeafMod
    cases ha0 : (a == 0) with
    | true =>
      have h0 : a = 0 := nat_beq_eq_true_iff.mp ha0
      rw [h0, kronToPM_zero, kronToPM_zero]
      refine ⟨⟨Nat.pow_pos KBase_pos, fun j _ => by rw [limb_zero]; exact Nat.mul_pos (Nat.mul_pos (by decide : 0 < 32) hq0) hq0⟩, ?_⟩
      exact pmCong_refl hq0 _ _
    | false =>
      dsimp only
      have h2kb_le : 2 ^ kb ≤ 32 := Nat.pow_le_pow_right (by decide : 0 < 2) hkb5
      have hbound : 2 ^ kb * (q * q) < KBase := by
        have h1 : 2 ^ kb * (q * q) ≤ 32 * q * q := by
          rw [Nat.mul_assoc 32]; exact Nat.mul_le_mul_right (q * q) h2kb_le
        exact Nat.lt_of_le_of_lt (Nat.le_trans h1 (Nat.le_add_right _ _)) hv.2.2.2
      have ⟨hbd, hc⟩ := dotBTree_sound hv.2.1 B hBS hbt a ha_bd hbound
      rw [pmMul_one_left, pmEvalPoly_trim] at hc
      refine ⟨⟨hbd.1, fun j hj => ?_⟩, hc⟩
      have h1 : 2 ^ kb * (q * q) ≤ 32 * q * q := by
        rw [Nat.mul_assoc 32]; exact Nat.mul_le_mul_right (q * q) h2kb_le
      exact Nat.lt_of_lt_of_le (hbd.2 j hj) h1
  | kg + 1, _ :: gSpTl, gPowHd :: gPowTl, IsSplitChain.succ hgsp_tl, IsPowChain.succ hgp_bd hgp_c hgp_tl, a, ha_bd => by
    have hq0 : 0 < q := Nat.lt_of_lt_of_le (by decide : 0 < 2) hv.2.1
    have hqK : q ≤ KBase := Nat.le_of_lt (validKron_q_lt_KBase hv)
    unfold compTreeNoLeafMod
    cases ha0 : (a == 0) with
    | true =>
      have h0 : a = 0 := nat_beq_eq_true_iff.mp ha0
      rw [h0, kronToPM_zero, kronToPM_zero]
      refine ⟨⟨Nat.pow_pos KBase_pos, fun j _ => by rw [limb_zero]; exact Nat.mul_pos (Nat.mul_pos (by decide : 0 < 32) hq0) hq0⟩, ?_⟩
      exact pmCong_refl hq0 _ _
    | false =>
      dsimp only
      have hasp : (KBase ^ (2 ^ kb)) ^ (2 ^ kg) = KBase ^ (2 ^ (kb + kg)) := by
        rw [← Nat.pow_mul, ← Nat.pow_add]
      have hpow_succ : 2 ^ (kb + (kg + 1)) = 2 ^ (kb + kg) + 2 ^ (kb + kg) := by
        rw [← Nat.add_assoc, Nat.pow_succ, Nat.mul_two]
      have hlo_a : ∀ j, j < 2 ^ (kb + kg) → limb (a % (KBase ^ (2 ^ kb)) ^ (2 ^ kg)) j < q := by
        intro j hj
        rw [hasp, limb_mod_pow, ite_pos hj]
        exact ha_bd j (by rw [hpow_succ]; exact Nat.lt_of_lt_of_le hj (Nat.le_add_right _ _))
      have hhi_a : ∀ j, j < 2 ^ (kb + kg) → limb (a / (KBase ^ (2 ^ kb)) ^ (2 ^ kg)) j < q := by
        intro j hj
        rw [hasp, limb_div_pow]
        exact ha_bd (2 ^ (kb + kg) + j) (by rw [hpow_succ]; exact Nat.add_lt_add_left hj _)
      have ⟨hlo_bd, hlo_c⟩ := compTreeNoLeafMod_sound hv hsp hkb5 hBS hbt hgsp_tl hgp_tl _ hlo_a
      have ⟨hhi_bd, hhi_c⟩ := compTreeNoLeafMod_sound hv hsp hkb5 hBS hbt hgsp_tl hgp_tl _ hhi_a
      have hsplit := pmEvalPoly_kron_split hv.2.1 B (2 ^ (kb + kg)) (2 ^ (kb + kg)) a
      rw [← hpow_succ, ← hasp] at hsplit
      cases hhi0 : (compTreeNoLeafMod (KBase ^ p) q splits babySplits bt gSpTl gPowTl (a / (KBase ^ (2 ^ kb)) ^ (2 ^ kg)) == 0) with
      | true =>
        have hz : compTreeNoLeafMod (KBase ^ p) q splits babySplits bt gSpTl gPowTl (a / (KBase ^ (2 ^ kb)) ^ (2 ^ kg)) = 0 :=
          nat_beq_eq_true_iff.mp hhi0
        refine ⟨hlo_bd, ?_⟩
        rw [hz, kronToPM_zero] at hhi_c
        rw [hsplit]
        have hmul0 : pmCong q (trinomPM p q) [] (pmMul q (pmPow q B (2 ^ (kb + kg))) (pmEvalPoly q (kronToPM q (2 ^ (kb + kg)) (a / (KBase ^ (2 ^ kb)) ^ (2 ^ kg))) B)) := by
          have := pmCong_mul hq0 (pmCong_refl hq0 _ (pmPow q B (2 ^ (kb + kg)))) hhi_c
          rw [pmMul_zero_right] at this; exact this
        have hadd0 := pmCong_add hq0 hlo_c hmul0
        rw [pmAdd_zero_right, pmTrim_kronToPM] at hadd0
        exact hadd0
      | false =>
        dsimp only
        have hcarry : 3 * (p * (32 * q * q * q)) < KBase := by
          rw [nat_mul_96]
          exact Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hv.2.2.2
        have ⟨hfold_lt, hfold_le, hfold_c⟩ := foldTrinom_mul_sound hv.1 hv.2.1 hhi_bd hgp_bd hcarry
        have hsum_lt : ∀ j, limb (compTreeNoLeafMod (KBase ^ p) q splits babySplits bt gSpTl gPowTl (a % (KBase ^ (2 ^ kb)) ^ (2 ^ kg))) j +
                            limb (foldTrinom (KBase ^ p) (compTreeNoLeafMod (KBase ^ p) q splits babySplits bt gSpTl gPowTl (a / (KBase ^ (2 ^ kb)) ^ (2 ^ kg)) * gPowHd)) j < KBase := by
          intro j
          cases Nat.lt_or_ge j p with
          | inr hge => rw [limb_ge_zero hlo_bd.1 hge, limb_ge_zero hfold_lt hge, Nat.add_zero]; exact KBase_pos
          | inl hlt =>
            have h1 := Nat.add_le_add (Nat.le_of_lt (hlo_bd.2 j hlt)) (hfold_le j hlt)
            rw [nat_mul_96] at h1
            exact Nat.lt_of_le_of_lt h1 hv.2.2.2
        have hadd_limb : ∀ j, limb (compTreeNoLeafMod (KBase ^ p) q splits babySplits bt gSpTl gPowTl (a % (KBase ^ (2 ^ kb)) ^ (2 ^ kg)) +
                                    foldTrinom (KBase ^ p) (compTreeNoLeafMod (KBase ^ p) q splits babySplits bt gSpTl gPowTl (a / (KBase ^ (2 ^ kb)) ^ (2 ^ kg)) * gPowHd)) j =
                              limb (compTreeNoLeafMod (KBase ^ p) q splits babySplits bt gSpTl gPowTl (a % (KBase ^ (2 ^ kb)) ^ (2 ^ kg))) j +
                              limb (foldTrinom (KBase ^ p) (compTreeNoLeafMod (KBase ^ p) q splits babySplits bt gSpTl gPowTl (a / (KBase ^ (2 ^ kb)) ^ (2 ^ kg)) * gPowHd)) j := fun j =>
          limb_add_no_carry j _ _ (fun i _ => hsum_lt i)
        have hsum_ltp : compTreeNoLeafMod (KBase ^ p) q splits babySplits bt gSpTl gPowTl (a % (KBase ^ (2 ^ kb)) ^ (2 ^ kg)) +
                        foldTrinom (KBase ^ p) (compTreeNoLeafMod (KBase ^ p) q splits babySplits bt gSpTl gPowTl (a / (KBase ^ (2 ^ kb)) ^ (2 ^ kg)) * gPowHd) < KBase ^ p :=
          limb_eq_lt_pow p _ (fun j hj => by rw [hadd_limb j, limb_ge_zero hlo_bd.1 hj, limb_ge_zero hfold_lt hj])
        have ⟨hmod_bd, hmod_pm⟩ := modLimbs8_sound hq0 hqK hv.2.2.1 hsp hsum_ltp
        have hq_le_32q2 : q ≤ 32 * q * q := by
          have hq1 : 1 ≤ q := Nat.le_trans (by decide : 1 ≤ 2) hv.2.1
          have h1 : 1 ≤ 32 * q := Nat.le_trans (by decide : 1 ≤ 32) (Nat.le_mul_of_pos_right 32 hq1)
          have h2 := Nat.mul_le_mul_right q h1
          rw [Nat.one_mul] at h2; exact h2
        refine ⟨⟨hmod_bd.1, fun j hj => Nat.lt_of_lt_of_le (hmod_bd.2 j hj) hq_le_32q2⟩, ?_⟩
        rw [hmod_pm]
        have hkron_add : kronToPM q p (compTreeNoLeafMod (KBase ^ p) q splits babySplits bt gSpTl gPowTl (a % (KBase ^ (2 ^ kb)) ^ (2 ^ kg)) +
                                       foldTrinom (KBase ^ p) (compTreeNoLeafMod (KBase ^ p) q splits babySplits bt gSpTl gPowTl (a / (KBase ^ (2 ^ kb)) ^ (2 ^ kg)) * gPowHd)) =
                         pmAdd q (kronToPM q p (compTreeNoLeafMod (KBase ^ p) q splits babySplits bt gSpTl gPowTl (a % (KBase ^ (2 ^ kb)) ^ (2 ^ kg))))
                                 (kronToPM q p (foldTrinom (KBase ^ p) (compTreeNoLeafMod (KBase ^ p) q splits babySplits bt gSpTl gPowTl (a / (KBase ^ (2 ^ kb)) ^ (2 ^ kg)) * gPowHd))) := by
          refine pmEq_of_trim_coeff (pmTrim_idem q _) (pmTrim_pmAdd q _ _) (fun j => ?_)
          rw [pmCoeff_kronToPM, pmCoeff_pmAdd, pmCoeff_kronToPM, pmCoeff_kronToPM, Nat.mod_mod]
          cases Nat.lt_or_ge j p with
          | inr hge => rw [ite_neg (Nat.not_lt_of_ge hge), ite_neg (Nat.not_lt_of_ge hge), ite_neg (Nat.not_lt_of_ge hge), Nat.add_zero, Nat.zero_mod]
          | inl hlt => rw [ite_pos hlt, ite_pos hlt, ite_pos hlt, hadd_limb j, Nat.mod_mod, Nat.add_mod]
        rw [hkron_add, hsplit]
        have hgp_pow : pmPow q (pmPow q B (2 ^ kb)) (2 ^ kg) = pmPow q B (2 ^ (kb + kg)) := by
          rw [← pmPow_mul hv.2.1, ← Nat.pow_add]
        rw [hgp_pow] at hgp_c
        have hhi_mul : pmCong q (trinomPM p q)
            (kronToPM q p (foldTrinom (KBase ^ p) (compTreeNoLeafMod (KBase ^ p) q splits babySplits bt gSpTl gPowTl (a / (KBase ^ (2 ^ kb)) ^ (2 ^ kg)) * gPowHd)))
            (pmMul q (pmPow q B (2 ^ (kb + kg))) (pmEvalPoly q (kronToPM q (2 ^ (kb + kg)) (a / (KBase ^ (2 ^ kb)) ^ (2 ^ kg))) B)) := by
          have h1 := pmCong_trans hq0 hfold_c (pmCong_mul hq0 hhi_c hgp_c)
          rw [pmMul_comm q _ (pmPow q B (2 ^ (kb + kg)))] at h1
          exact h1
        exact pmCong_add hq0 hlo_c hhi_mul

/-- **Soundness of `kronComp8`:** Brent–Kung balanced-tree composition computes `a(b) mod (t^p - t - 1, q)`. -/
theorem kronComp8_sound {p q k_sp kb kg : Nat} {splits : List Nat}
    (hv : ValidKronParams p q k_sp) (hsp : IsSplitChain KBase8 k_sp splits)
    (hkb5 : kb ≤ 5) (hdeg : p ≤ 2 ^ (kb + kg))
    {a b : Nat} (ha : LimbsBounded q p a) (hb : LimbsBounded q p b) :
    LimbsBounded q p (kronComp8 (KBase ^ p) q splits kb kg a b) ∧
    pmCong q (trinomPM p q)
      (kronToPM q p (kronComp8 (KBase ^ p) q splits kb kg a b))
      (pmEvalPoly q (kronToPM q p a) (kronToPM q p b)) := by
  have hq0 : 0 < q := Nat.lt_of_lt_of_le (by decide : 0 < 2) hv.2.1
  have hqK : q ≤ KBase := Nat.le_of_lt (validKron_q_lt_KBase hv)
  have h1_bd : LimbsBounded q p 1 := by
    refine ⟨?_, fun j _ => ?_⟩
    · have h1 : 1 < KBase := Nat.lt_of_lt_of_le (by decide : 1 < 2) KBase_ge2
      have h2 := Nat.pow_le_pow_right KBase_pos (Nat.le_trans (by decide : 1 ≤ 3) hv.1)
      rw [Nat.pow_one] at h2; exact Nat.lt_of_lt_of_le h1 h2
    · cases j with
      | zero =>
        unfold limb; rw [Nat.pow_zero, Nat.div_one, Nat.mod_eq_of_lt KBase_ge2]
        exact Nat.lt_of_lt_of_le (by decide : 1 < 2) hv.2.1
      | succ j' =>
        unfold limb
        have hlt : 1 < KBase ^ (j' + 1) := by
          have := Nat.pow_le_pow_right KBase_pos (Nat.succ_pos j')
          rw [Nat.pow_one] at this; exact Nat.lt_of_lt_of_le (by decide : 1 < 2) (Nat.le_trans KBase_ge2 this)
        rw [Nat.div_eq_of_lt hlt, Nat.zero_mod]; exact hq0
  have hb_pow0 : pmCong q (trinomPM p q) (kronToPM q p b) (pmPow q (kronToPM q p b) (2 ^ 0)) := by
    rw [Nat.pow_zero, pmPow_one, pmTrim_kronToPM]; exact pmCong_refl hq0 _ _
  have ⟨hbp_chain, hbg_bd, hbg_c⟩ := buildPowRev_spec hv hsp (kronToPM q p b) kb 0 b [] hb hb_pow0 IsPowChain.zero
  rw [Nat.add_zero] at hbp_chain hbg_c
  have hbg_pow0 : pmCong q (trinomPM p q) (kronToPM q p (buildPowRev (KBase ^ p) q splits kb b []).2)
                         (pmPow q (pmPow q (kronToPM q p b) (2 ^ kb)) (2 ^ 0)) := by
    rw [Nat.pow_zero, pmPow_one, pmTrim_pmPow hv.2.1]; exact hbg_c
  have ⟨hgp_chain, _, _⟩ := buildPowRev_spec hv hsp (pmPow q (kronToPM q p b) (2 ^ kb)) kg 0 _ [] hbg_bd hbg_pow0 IsPowChain.zero
  rw [Nat.add_zero] at hgp_chain
  have hbt := buildBabyTree_spec hv hsp (kronToPM q p b) hbp_chain 1 [1] h1_bd
    (by rw [kronToPM_one hv.2.1 (Nat.le_trans (by decide : 1 ≤ 3) hv.1)]; exact pmCong_refl hq0 _ _)
  have h2kb_lt : 2 ^ kb < 2 ^ 20 :=
    Nat.lt_of_le_of_lt (Nat.pow_le_pow_right (by decide : 0 < 2) hkb5) (by decide : 2 ^ 5 < 2 ^ 20)
  have hfp : fastPow KBase (2 ^ kb) = KBase ^ (2 ^ kb) := fastPow_eq h2kb_lt
  have ha_all : ∀ j, j < 2 ^ (kb + kg) → limb a j < q := by
    intro j _
    cases Nat.lt_or_ge j p with
    | inl hlt => exact ha.2 j hlt
    | inr hge => rw [limb_ge_zero ha.1 hge]; exact hq0
  unfold kronComp8
  dsimp only
  rw [hfp]
  have ⟨hcomp_bd, hcomp_c⟩ := compTreeNoLeafMod_sound hv hsp hkb5 (buildSplitPows_chain KBase kb) hbt
    (buildSplitPows_chain (KBase ^ (2 ^ kb)) kg) hgp_chain a ha_all
  have ⟨hmod_bd, hmod_pm⟩ := modLimbs8_sound hq0 hqK hv.2.2.1 hsp hcomp_bd.1
  refine ⟨hmod_bd, ?_⟩
  rw [hmod_pm, ← kronToPM_enlarge hdeg ha.1]
  exact hcomp_c

/-! ### High-Level Frobenius Chain Interface & End-to-End Trinomial Irreducibility Theorem -/

/-- Valid Frobenius trace invariant: `x` has `< p` limbs all `< q` and represents `t^(q^e) mod (t^p - t - 1, q)`. -/
def FrobValid (p q e x : Nat) : Prop :=
  LimbsBounded q p x ∧ pmCong q (trinomPM p q) (kronToPM q p x) (pmPow q pmT (q ^ e))

theorem frobValid_base {p q k_sp : Nat} {splits : List Nat}
    (hv : ValidKronParams p q k_sp) (hsp : IsSplitChain KBase8 k_sp splits)
    (hq14 : q < 2 ^ 14) {x : Nat}
    (hx : kronPowLoop8 (KBase ^ p) q splits 14 q KBase 1 = x) :
    FrobValid p q 1 x := by
  have hq0 : 0 < q := Nat.lt_of_lt_of_le (by decide : 0 < 2) hv.2.1
  have hp1 : 1 ≤ p := Nat.le_trans (by decide : 1 ≤ 3) hv.1
  have hp2 : 2 ≤ p := Nat.le_trans (by decide : 2 ≤ 3) hv.1
  have h1_bd : LimbsBounded q p 1 := by
    refine ⟨?_, fun j _ => ?_⟩
    · have h1 : 1 < KBase := Nat.lt_of_lt_of_le (by decide : 1 < 2) KBase_ge2
      have h2 := Nat.pow_le_pow_right KBase_pos hp1; rw [Nat.pow_one] at h2; exact Nat.lt_of_lt_of_le h1 h2
    · cases j with
      | zero => unfold limb; rw [Nat.pow_zero, Nat.div_one, Nat.mod_eq_of_lt KBase_ge2]; exact Nat.lt_of_lt_of_le (by decide : 1 < 2) hv.2.1
      | succ j' =>
        unfold limb
        have hlt : 1 < KBase ^ (j' + 1) := by
          have := Nat.pow_le_pow_right KBase_pos (Nat.succ_pos j'); rw [Nat.pow_one] at this
          exact Nat.lt_of_lt_of_le (by decide : 1 < 2) (Nat.le_trans KBase_ge2 this)
        rw [Nat.div_eq_of_lt hlt, Nat.zero_mod]; exact hq0
  have hK_bd : LimbsBounded q p KBase := by
    refine ⟨?_, fun j _ => ?_⟩
    · have h1 : KBase < KBase ^ 2 := by
        rw [Nat.pow_two]; have := Nat.mul_lt_mul_of_pos_left KBase_ge2 KBase_pos; rw [Nat.mul_one] at this; exact this
      exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right KBase_pos hp2)
    · cases j with
      | zero => unfold limb; rw [Nat.pow_zero, Nat.div_one, Nat.mod_self]; exact hq0
      | succ j' =>
        cases j' with
        | zero => unfold limb; rw [Nat.pow_one, Nat.div_self KBase_pos, Nat.mod_eq_of_lt KBase_ge2]; exact Nat.lt_of_lt_of_le (by decide : 1 < 2) hv.2.1
        | succ j'' =>
          unfold limb
          have hlt : KBase < KBase ^ (j'' + 2) := by
            have h1 : KBase * 1 < KBase * KBase ^ (j'' + 1) := by
              apply Nat.mul_lt_mul_of_pos_left _ KBase_pos
              have := Nat.pow_le_pow_right KBase_pos (Nat.succ_pos j''); rw [Nat.pow_one] at this
              exact Nat.lt_of_lt_of_le (by decide : 1 < 2) (Nat.le_trans KBase_ge2 this)
            rw [Nat.mul_one, Nat.mul_comm, ← Nat.pow_succ] at h1; exact h1
          rw [Nat.div_eq_of_lt hlt, Nat.zero_mod]; exact hq0
  have ⟨hbd, hc⟩ := kronPowLoop8_sound hv hsp 14 q KBase 1 hq14 hK_bd h1_bd
  rw [hx, kronToPM_one hv.2.1 hp1, kronToPM_KBase hv.2.1 hp2, pmMul_one_left, pmTrim_pmPow hv.2.1] at hc
  rw [hx] at hbd
  unfold FrobValid
  rw [Nat.pow_one]
  exact ⟨hbd, hc⟩

theorem frobValid_comp {p q k_sp kb kg e1 e2 a b c : Nat} {splits : List Nat}
    (hq : IsPrimeNat q) (hv : ValidKronParams p q k_sp) (hsp : IsSplitChain KBase8 k_sp splits)
    (hkb5 : kb ≤ 5) (hdeg : p ≤ 2 ^ (kb + kg))
    (ha : FrobValid p q e1 a) (hb : FrobValid p q e2 b)
    (hc : kronComp8 (KBase ^ p) q splits kb kg a b = c) :
    FrobValid p q (e1 + e2) c := by
  have hq0 : 0 < q := Nat.lt_of_lt_of_le (by decide : 0 < 2) hv.2.1
  have ⟨hbd, hcc⟩ := kronComp8_sound hv hsp hkb5 hdeg ha.1 hb.1
  rw [hc] at hbd hcc
  exact ⟨hbd, pmCong_trans hq0 hcc (frob_compose_step hq ha.2 hb.2)⟩

theorem frobValid_pow_q {p q k_sp e a c : Nat} {splits : List Nat}
    (hq : IsPrimeNat q) (hv : ValidKronParams p q k_sp) (hsp : IsSplitChain KBase8 k_sp splits)
    (hq14 : q < 2 ^ 14)
    (ha : FrobValid p q e a)
    (hc : kronPowLoop8 (KBase ^ p) q splits 14 q a 1 = c) :
    FrobValid p q (e + 1) c := by
  have hq0 : 0 < q := Nat.lt_of_lt_of_le (by decide : 0 < 2) hv.2.1
  have hp1 : 1 ≤ p := Nat.le_trans (by decide : 1 ≤ 3) hv.1
  have h1_bd : LimbsBounded q p 1 := by
    refine ⟨?_, fun j _ => ?_⟩
    · have h1 : 1 < KBase := Nat.lt_of_lt_of_le (by decide : 1 < 2) KBase_ge2
      have h2 := Nat.pow_le_pow_right KBase_pos hp1; rw [Nat.pow_one] at h2; exact Nat.lt_of_lt_of_le h1 h2
    · cases j with
      | zero => unfold limb; rw [Nat.pow_zero, Nat.div_one, Nat.mod_eq_of_lt KBase_ge2]; exact Nat.lt_of_lt_of_le (by decide : 1 < 2) hv.2.1
      | succ j' =>
        unfold limb
        have hlt : 1 < KBase ^ (j' + 1) := by
          have := Nat.pow_le_pow_right KBase_pos (Nat.succ_pos j'); rw [Nat.pow_one] at this
          exact Nat.lt_of_lt_of_le (by decide : 1 < 2) (Nat.le_trans KBase_ge2 this)
        rw [Nat.div_eq_of_lt hlt, Nat.zero_mod]; exact hq0
  have ⟨hbd, hcc⟩ := kronPowLoop8_sound hv hsp 14 q a 1 hq14 ha.1 h1_bd
  rw [hc, kronToPM_one hv.2.1 hp1, pmMul_one_left, pmTrim_pmPow hv.2.1] at hcc
  rw [hc] at hbd
  exact ⟨hbd, pmCong_trans hq0 hcc (frob_pow_q_step hq ha.2)⟩

/-- Fast-`bp` base step: takes explicit `bp` with `hbp : bp = KBase ^ p` so elaborator unification never unfolds `kronPowLoop8`. -/
theorem frobValid_base_fast {p q k_sp bp x : Nat} {splits : List Nat}
    (hbp : bp = KBase ^ p) (hv : ValidKronParams p q k_sp) (hsp : IsSplitChain KBase8 k_sp splits)
    (hq14 : q < 2 ^ 14)
    (hx : kronPowLoop8 bp q splits 14 q KBase 1 = x) :
    FrobValid p q 1 x := by
  rw [hbp] at hx
  exact frobValid_base hv hsp hq14 hx

/-- Fast-`bp` composition step `e1 + e2`. -/
theorem frobValid_comp_fast {p q k_sp kb kg e1 e2 bp a b c : Nat} {splits : List Nat}
    (hbp : bp = KBase ^ p) (hq : IsPrimeNat q) (hv : ValidKronParams p q k_sp)
    (hsp : IsSplitChain KBase8 k_sp splits) (hkb5 : kb ≤ 5) (hdeg : p ≤ 2 ^ (kb + kg))
    (ha : FrobValid p q e1 a) (hb : FrobValid p q e2 b)
    (hc : kronComp8 bp q splits kb kg a b = c) :
    FrobValid p q (e1 + e2) c := by
  rw [hbp] at hc
  exact frobValid_comp hq hv hsp hkb5 hdeg ha hb hc

/-- Fast-`bp` single `+1` step `x ↦ x^q` (only 14 Kronecker multiplications). -/
theorem frobValid_pow_q_fast {p q k_sp e bp a c : Nat} {splits : List Nat}
    (hbp : bp = KBase ^ p) (hq : IsPrimeNat q) (hv : ValidKronParams p q k_sp)
    (hsp : IsSplitChain KBase8 k_sp splits) (hq14 : q < 2 ^ 14)
    (ha : FrobValid p q e a)
    (hc : kronPowLoop8 bp q splits 14 q a 1 = c) :
    FrobValid p q (e + 1) c := by
  rw [hbp] at hc
  exact frobValid_pow_q hq hv hsp hq14 ha hc

/-- Combined double-and-`+1` step `e + e + 1` in a single `by rfl` kernel check. -/
theorem frobValid_double_pow_q_fast {p q k_sp kb kg e bp a c : Nat} {splits : List Nat}
    (hbp : bp = KBase ^ p) (hq : IsPrimeNat q) (hv : ValidKronParams p q k_sp)
    (hsp : IsSplitChain KBase8 k_sp splits) (hkb5 : kb ≤ 5) (hdeg : p ≤ 2 ^ (kb + kg))
    (hq14 : q < 2 ^ 14) (ha : FrobValid p q e a)
    (hc : kronPowLoop8 bp q splits 14 q (kronComp8 bp q splits kb kg a a) 1 = c) :
    FrobValid p q (e + e + 1) c :=
  frobValid_pow_q_fast hbp hq hv hsp hq14
    (frobValid_comp_fast hbp hq hv hsp hkb5 hdeg ha ha rfl) hc

/-! ### Verified No-Root Checker Soundness (`checkNoRootTrinom_sound`) -/

theorem allRangeTreeFuel_sound : ∀ (fuel lo len : Nat) (f : Nat → Bool),
    allRangeTreeFuel fuel lo len f = true →
    ∀ a : Nat, lo ≤ a → a < lo + len → f a = true
  | 0, _, _, _, h => by cases h
  | fuel + 1, lo, len, f, h => by
    unfold allRangeTreeFuel at h
    cases len with
    | zero =>
      intro a hlo hlt
      rw [Nat.add_zero] at hlt
      exact False.elim (Nat.not_lt_of_ge hlo hlt)
    | succ len' =>
      cases len' with
      | zero =>
        intro a hlo hlt
        have ha : a = lo := Nat.le_antisymm (Nat.le_of_lt_succ hlt) hlo
        rw [ha]; exact h
      | succ len'' =>
        dsimp only at h
        have hpair := Bool.and_eq_true_iff.mp h
        intro a hlo hlt
        let half := (len'' + 2) / 2
        cases Nat.lt_or_ge a (lo + half) with
        | inl hlt1 => exact allRangeTreeFuel_sound fuel lo half f hpair.1 a hlo hlt1
        | inr hge1 =>
          have hadd : lo + half + ((len'' + 2) - half) = lo + (len'' + 2) := by
            rw [Nat.add_assoc, Nat.add_sub_of_le (Nat.div_le_self (len'' + 2) 2)]
          exact allRangeTreeFuel_sound fuel (lo + half) ((len'' + 2) - half) f hpair.2 a hge1 (hadd.symm ▸ hlt)

theorem natPowModLoop_eq {q : Nat} (hq : 0 < q) :
    ∀ (fuel b e acc : Nat), e < 2 ^ fuel →
      natPowModLoop q fuel (b % q) e (acc % q) = (acc * b ^ e) % q
  | 0, b, e, acc, he => by
    have h0 : e = 0 := Nat.lt_one_iff.mp he
    rw [h0, Nat.pow_zero, Nat.mul_one]; rfl
  | fuel + 1, b, e, acc, he => by
    unfold natPowModLoop
    cases he0 : (e == 0) with
    | true =>
      have h0 : e = 0 := nat_beq_eq_true_iff.mp he0
      rw [h0, Nat.pow_zero, Nat.mul_one]
    | false =>
      have hdiv_lt : e / 2 < 2 ^ fuel := by
        apply nat_lt_of_mul_lt_mul_left (a := 2)
        have hle : 2 * (e / 2) ≤ e := by
          have hdm := Nat.div_add_mod e 2
          have h1 : 2 * (e / 2) ≤ 2 * (e / 2) + e % 2 := Nat.le_add_right _ _
          rw [hdm] at h1; exact h1
        rw [Nat.mul_comm 2 (2 ^ fuel)]
        exact Nat.lt_of_le_of_lt hle he
      dsimp only
      have hb2 : (b % q * (b % q)) % q = (b * b) % q := by rw [← Nat.mul_mod]
      rw [hb2]
      cases hrem : e % 2 with
      | zero =>
        change natPowModLoop q fuel ((b * b) % q) (e / 2) (acc % q) = (acc * b ^ e) % q
        rw [natPowModLoop_eq hq fuel (b * b) (e / 2) acc hdiv_lt]
        have hsq : (b * b) ^ (e / 2) = b ^ (2 * (e / 2)) := by rw [← Nat.pow_two, ← Nat.pow_mul]
        have hdm := Nat.div_add_mod e 2
        rw [hrem, Nat.add_zero] at hdm
        rw [hsq, hdm]
      | succ r =>
        have hr0 : r = 0 := by
          have hlt := Nat.mod_lt e (by decide : 0 < 2)
          rw [hrem] at hlt
          exact Nat.lt_one_iff.mp (Nat.lt_of_succ_lt_succ hlt)
        subst hr0
        change natPowModLoop q fuel ((b * b) % q) (e / 2) (((acc % q) * (b % q)) % q) = (acc * b ^ e) % q
        have hab : ((acc % q) * (b % q)) % q = (acc * b) % q := by rw [← Nat.mul_mod]
        rw [hab, natPowModLoop_eq hq fuel (b * b) (e / 2) (acc * b) hdiv_lt]
        have hsq : (b * b) ^ (e / 2) = b ^ (2 * (e / 2)) := by rw [← Nat.pow_two, ← Nat.pow_mul]
        have hdm := Nat.div_add_mod e 2
        rw [hrem] at hdm
        rw [hsq, Nat.mul_assoc, Nat.mul_comm b (b ^ (2 * (e / 2))), ← Nat.pow_succ]
        change (acc * b ^ (2 * (e / 2) + 1)) % q = (acc * b ^ e) % q
        rw [hdm]

theorem checkNoRootTrinom_sound {p q : Nat}
    (hp12 : p < 2 ^ 12) (hq : 2 ≤ q) (hck : checkNoRootTrinom p q = true) :
    ∀ a : Nat, a < q → pmEvalNat q (trinomPM p q) a ≠ 0 := by
  have hq0 : 0 < q := Nat.lt_of_lt_of_le (by decide : 0 < 2) hq
  intro a ha
  have hbool := allRangeTreeFuel_sound 15 0 q _ hck a (Nat.zero_le a) (by rw [Nat.zero_add]; exact ha)
  have hne : ((natPowModLoop q 12 (a % q) p 1 + (q - a % q) + (q - 1)) % q) ≠ 0 := by
    intro h0
    have h1 : ((natPowModLoop q 12 (a % q) p 1 + (q - a % q) + (q - 1)) % q == 0) = true := by
      rw [h0]; rfl
    change (!(natPowModLoop q 12 (a % q) p 1 + (q - a % q) + (q - 1)) % q == 0) = true at hbool
    rw [h1] at hbool; cases hbool
  have hpow : natPowModLoop q 12 (a % q) p 1 = (a ^ p) % q := by
    have h1 : (1 : Nat) = 1 % q := (Nat.mod_eq_of_lt hq).symm
    conv => lhs; rw [h1]
    rw [natPowModLoop_eq hq0 12 a p 1 hp12, Nat.one_mul]
  have heval : pmEvalNat q (trinomPM p q) a = (natPowModLoop q 12 (a % q) p 1 + (q - a % q) + (q - 1)) % q := by
    unfold trinomPM
    rw [pmEvalNat_sub hq0, pmEvalNat_pow hq, pmEvalNat_pmT, pmEvalNat_add hq0, pmEvalNat_pmT]
    have h1eval : pmEvalNat q [1] a = 1 := by
      change (1 + a * 0) % q = 1; rw [Nat.mul_zero, Nat.add_zero, Nat.mod_eq_of_lt hq]
    rw [h1eval, hpow, Nat.mod_eq_of_lt ha, Nat.mod_mod]
    have hmod_neg : (q - (a + 1) % q) % q = ((q - a) + (q - 1)) % q := by
      have hsum : ((a + 1) + ((q - a) + (q - 1))) % q = 0 := by
        have hle_a : a ≤ q := Nat.le_of_lt ha
        have hle_1 : 1 ≤ q := Nat.le_trans (by decide : 1 ≤ 2) hq
        have heq : (a + 1) + ((q - a) + (q - 1)) = q + q := by
          rw [Nat.add_assoc, ← Nat.add_assoc 1 (q - a), Nat.add_comm 1 (q - a), Nat.add_assoc,
              Nat.add_sub_of_le hle_1, ← Nat.add_assoc, Nat.add_sub_of_le hle_a]
        rw [heq, ← Nat.mul_two, Nat.mul_mod_right]
      have huniq : ∀ x y, x < q → y < q → ((a + 1) + x) % q = 0 → ((a + 1) + y) % q = 0 → x = y := by
        intro x y hx hy h1 h2
        have hdiff : ∀ u v, u < q → v < q → v ≤ u → ((a + 1) + u) % q = 0 → ((a + 1) + v) % q = 0 → u = v := by
          intro u v hu _ hvu hu0 hv0
          have hdvd : q ∣ (u - v) := by
            have hdu := Nat.div_add_mod ((a + 1) + u) q
            have hdv := Nat.div_add_mod ((a + 1) + v) q
            rw [hu0, Nat.add_zero] at hdu
            rw [hv0, Nat.add_zero] at hdv
            refine ⟨((a + 1) + u) / q - ((a + 1) + v) / q, ?_⟩
            rw [Nat.mul_sub, hdu, hdv, Nat.add_sub_add_left]
          obtain ⟨k, hk⟩ := hdvd
          cases k with
          | zero => rw [Nat.mul_zero] at hk; exact Nat.le_antisymm (Nat.le_of_sub_eq_zero hk) hvu
          | succ k' =>
            have hge : q ≤ u - v := by rw [hk]; exact Nat.le_mul_of_pos_right q (Nat.succ_pos k')
            exact False.elim (Nat.not_lt_of_ge (Nat.le_trans hge (Nat.sub_le u v)) hu)
        cases Nat.le_total y x with
        | inl hle => exact hdiff x y hx hy hle h1 h2
        | inr hle => exact (hdiff y x hy hx hle h2 h1).symm
      refine huniq _ _ (Nat.mod_lt _ hq0) (Nat.mod_lt _ hq0) (mod_add_neg_zero hq0) ?_
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]; exact hsum
    rw [hmod_neg]
    have hfin : ∀ x y z : Nat, (x + (y + z) % q) % q = (x + y + z) % q := fun x y z => by
      rw [Nat.add_mod x ((y + z) % q), Nat.mod_mod, ← Nat.add_mod, ← Nat.add_assoc]
    exact hfin _ _ _
  rw [heval]; exact hne

/-- **MASTER BRIDGE THEOREM (`trinom_irred_of_frob_cert`):**
    From a completed Frobenius chain `FrobValid p q p KBase` (i.e. `t^(q^p) ≡ t (mod t^p - t - 1, q)`),
    primality of `p` and `q`, and `checkNoRootTrinom p q = true`, certifies simultaneously:
    1. **`fpIsIrred q (pmOfPoly q (monicZPoly (ntruPrimeVecZ p hp3)))`** (`𝔽_q[t]/(t^p - t - 1)` is a finite field),
    2. **Monic `ℤ[t]`-irreducibility** (`∀ A B, zPolyIsMonic A → zPolyIsMonic B → polyMul A B = F → A = [1] ∨ B = [1]`),
    3. **Prime-degree divisor condition** (`∀ 1 < m < p, ¬ m ∣ p`), which classically rules out
       proper intermediate subfields of `ℚ[t]/(t^p - t - 1)` by the Tower Law. -/
theorem trinom_irred_of_frob_cert {p q : Nat} (hp3 : 3 ≤ p)
    (hp12 : p < 2 ^ 12) (hp : IsPrimeNat p) (hq : IsPrimeNat q)
    (hNoRoot : checkNoRootTrinom p q = true)
    (hFrob : FrobValid p q p KBase) :
    fpIsIrred q (pmOfPoly q (monicZPoly (ntruPrimeVecZ p hp3))) ∧
    (∀ A B : ZPoly, zPolyIsMonic A → zPolyIsMonic B →
      polyMul A B = monicZPoly (ntruPrimeVecZ p hp3) → A = [1] ∨ B = [1]) ∧
    (∀ m : Nat, 1 < m → m < p → ¬ (m ∣ p)) := by
  have hq0 : 0 < q := Nat.lt_of_lt_of_le (by decide : 0 < 2) hq.1
  have hp2 : 2 ≤ p := Nat.le_trans (by decide : 2 ≤ 3) hp3
  have ⟨hmon, hdeg⟩ := trinomPM_monic_deg hp3 hq.1
  have hnr := checkNoRootTrinom_sound hp12 hq.1 hNoRoot
  have hcong : pmCong q (trinomPM p q) (pmPow q pmT (q ^ p)) pmT := by
    have h1 := hFrob.2
    rw [kronToPM_KBase hq.1 hp2] at h1
    exact pmCong_symm hq0 h1
  have heq := trinomPM_eq_ntruPrime hp3 hq.1
  rw [← heq] at hmon hdeg hnr hcong
  exact int_monic_irred_of_rabin_prime hq hp hmon hdeg hnr hcong

/-- Balanced binary-tree trial-division primality check (depth `O(log √p)`, zero `maxRecDepth`!). -/
def checkPrimeTree (p bound : Nat) : Bool :=
  allRangeTreeFuel 10 2 (bound - 2) (fun d => !(p % d == 0))

/-- Soundness of `checkPrimeTree`: certifies `IsPrimeNat p` for any `p < bound^2` in `O(log bound)` depth. -/
theorem isPrimeNat_of_tree_check {p bound : Nat}
    (hp2 : 2 ≤ p) (hb2 : 2 ≤ bound) (hbd : p < bound * bound)
    (hck : checkPrimeTree p bound = true) :
    IsPrimeNat p := by
  refine ⟨hp2, fun d hdvd => ?_⟩
  obtain ⟨k, hk⟩ := hdvd
  have hno_small : ∀ x, 2 ≤ x → x < bound → p % x ≠ 0 := by
    intro x hx2 hxb hmod0
    have hlt : x < 2 + (bound - 2) := by rw [Nat.add_sub_of_le hb2]; exact hxb
    have ht := allRangeTreeFuel_sound 10 2 (bound - 2) _ hck x hx2 hlt
    change (!(p % x == 0)) = true at ht
    have hbeq : (p % x == 0) = true := by rw [hmod0]; rfl
    rw [hbeq] at ht; cases ht
  have hp0 : 0 < p := Nat.lt_of_lt_of_le (by decide : 0 < 2) hp2
  cases d with
  | zero => rw [Nat.zero_mul] at hk; rw [hk] at hp0; cases hp0
  | succ d' =>
    cases d' with
    | zero => exact Or.inl rfl
    | succ d'' =>
      cases k with
      | zero => rw [Nat.mul_zero] at hk; rw [hk] at hp0; cases hp0
      | succ k' =>
        cases k' with
        | zero => rw [Nat.mul_one] at hk; exact Or.inr hk.symm
        | succ k'' =>
          cases Nat.lt_or_ge (d'' + 2) bound with
          | inl hlt =>
            have hmod : p % (d'' + 2) = 0 := by rw [hk, Nat.mul_mod_right]
            exact False.elim (hno_small (d'' + 2) (Nat.le_add_left 2 d'') hlt hmod)
          | inr hge =>
            cases Nat.lt_or_ge (k'' + 2) bound with
            | inl hlt =>
              have hmod : p % (k'' + 2) = 0 := by rw [hk, Nat.mul_comm, Nat.mul_mod_right]
              exact False.elim (hno_small (k'' + 2) (Nat.le_add_left 2 k'') hlt hmod)
            | inr hge2 =>
              have hprod : bound * bound ≤ (d'' + 2) * (k'' + 2) := Nat.mul_le_mul hge hge2
              rw [← hk] at hprod
              exact False.elim (Nat.not_lt_of_ge hprod hbd)

/-! ============================================================================
## SECTION 4 — KERNEL-VERIFIED PRIME-DEGREE IRREDUCIBILITY CERTIFICATES
##             (`NTRU-11` AND FOUR NIST ROUND 3 STREAMLINED NTRU PRIME RINGS)
============================================================================ -/

private def sp1 : List Nat := buildSplitPows 1 KBase8 []
private def sp7 : List Nat := buildSplitPows 7 KBase8 []
private def sp8 : List Nat := buildSplitPows 8 KBase8 []
private def pSplits10 : List Nat := buildSplitPows 10 PBase []
private def kSplits10 : List Nat := buildSplitPows 10 KBase []
private def pSplits11 : List Nat := buildSplitPows 11 PBase []
private def kSplits11 : List Nat := buildSplitPows 11 KBase []

/-! ### Certificate 1: `NTRU-11` (`t¹¹ - t - 1` mod `q = 7`, Zero Stored Checkpoints!) -/

private def ntru11_bp : Nat := fastPow KBase 11
private def ntru11_f1 : Nat := kronPowLoop8 ntru11_bp 7 sp1 14 7 KBase 1
private def ntru11_f2 : Nat := kronComp8 ntru11_bp 7 sp1 2 2 ntru11_f1 ntru11_f1
private def ntru11_f5 : Nat :=
  kronPowLoop8 ntru11_bp 7 sp1 14 7 (kronComp8 ntru11_bp 7 sp1 2 2 ntru11_f2 ntru11_f2) 1

/-- **CERTIFICATE 1 — `NTRU-11` (`t¹¹ - t - 1` mod `q = 7`, Zero Stored Checkpoints):**
    Kernel-verifies via Rabin's prime-degree Frobenius theorem (`t^(7^11) ≡ t (mod t^11 - t - 1, 7)`
    and no root in `𝔽_7`) that:
    1. `𝔽_7[t]/(t^11 - t - 1)` is a finite field (`fpIsIrred 7`),
    2. `t^11 - t - 1` is irreducible over `ℤ[t]` among monic polynomials,
    3. `11` has no proper divisors (`∀ m, 1 < m → m < 11 → ¬ m ∣ 11`), which classically implies
       zero proper intermediate subfields of `ℚ[t]/(t^11 - t - 1)` by the Tower Law. -/
theorem ntru11_irred_certified :
    fpIsIrred 7 (pmOfPoly 7 (monicZPoly (ntruPrimeVecZ 11 (by decide)))) ∧
    (∀ A B : ZPoly, zPolyIsMonic A → zPolyIsMonic B →
      polyMul A B = monicZPoly (ntruPrimeVecZ 11 (by decide)) → A = [1] ∨ B = [1]) ∧
    (∀ m : Nat, 1 < m → m < 11 → ¬ (m ∣ 11)) := by
  have hp : IsPrimeNat 11 := isPrimeNat_of_check (p := 11) (bound := 4) (by decide)
  have hq : IsPrimeNat 7 := isPrimeNat_of_check (p := 7) (bound := 3) (by decide)
  have hv : ValidKronParams 11 7 1 := ⟨by decide, by decide, by decide, by decide⟩
  have hsp : IsSplitChain KBase8 1 sp1 := buildSplitPows_chain KBase8 1
  have hbp : ntru11_bp = KBase ^ 11 := @fastPow_eq KBase 11 (by decide)
  have hkb5 : 2 ≤ 5 := by decide
  have hdeg : 11 ≤ 2 ^ (2 + 2) := by decide
  have hf1 := frobValid_base_fast hbp hv hsp (by decide)
    (rfl : kronPowLoop8 ntru11_bp 7 sp1 14 7 KBase 1 = ntru11_f1)
  have hf2 := frobValid_comp_fast hbp hq hv hsp hkb5 hdeg hf1 hf1
    (rfl : kronComp8 ntru11_bp 7 sp1 2 2 ntru11_f1 ntru11_f1 = ntru11_f2)
  have hf5 := frobValid_double_pow_q_fast hbp hq hv hsp hkb5 hdeg (by decide) hf2
    (rfl : kronPowLoop8 ntru11_bp 7 sp1 14 7 (kronComp8 ntru11_bp 7 sp1 2 2 ntru11_f2 ntru11_f2) 1 = ntru11_f5)
  have hf11 := frobValid_double_pow_q_fast hbp hq hv hsp hkb5 hdeg (by decide) hf5
    (by rfl : kronPowLoop8 ntru11_bp 7 sp1 14 7 (kronComp8 ntru11_bp 7 sp1 2 2 ntru11_f5 ntru11_f5) 1 = KBase)
  exact trinom_irred_of_frob_cert (by decide) (by decide) hp hq (by rfl) hf11

/-- **FULL `NTRU-11` CERTIFICATE (Parts I + II + IV Combined):**
    Combines the Rump–SDD Schur–Cohn root annulus `0.87 < |λ| < 1.07` (`polyNtru11`) with
    finite-field `𝔽_7`-irreducibility, monic `ℤ[t]`-irreducibility, and the prime-degree divisor
    condition `∀ m, 1 < m → m < 11 → ¬ m ∣ 11` (classically ruling out proper intermediate
    subfields of `ℚ[t]/(t^11 - t - 1)` via the Tower Law). -/
theorem ntru11_full_certified :
    (∀ {K : Type} (R : OrderedSqRing K), ¬ R.P (R.neg R.one) →
      (∀ x : K, R.P x → R.P (R.neg x) → x = R.zero) →
      ∀ lam : K × K, cEvalZPoly R polyNtru11 lam = R.cZero →
        (¬ R.P (R.sub (rNat R (87 * 87)) (R.mul (rNat R (100 * 100)) (R.cNorm lam)))) ∧
        (¬ R.P (R.sub (R.mul (rNat R (100 * 100)) (R.cNorm lam)) (rNat R (107 * 107))))) ∧
    fpIsIrred 7 (pmOfPoly 7 polyNtru11) ∧
    (∀ A B : ZPoly, zPolyIsMonic A → zPolyIsMonic B → polyMul A B = polyNtru11 → A = [1] ∨ B = [1]) ∧
    (∀ m : Nat, 1 < m → m < 11 → ¬ (m ∣ 11)) := by
  have hirr := ntru11_irred_certified
  exact ⟨fun R hN hA lam hR => ntru11_rumpSDD_annulus R hN hA lam hR, hirr.1, hirr.2.1, hirr.2.2⟩

/-! ### Frobenius Certificate Chain for `s653` (`p = 653`, `q = 4621`) -/

private def s653_bp : Nat := fastPow KBase 653
private def s653_f1 : Nat := unpackTree pSplits10 kSplits10 0x1000700150023002300150007000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def s653_f2 : Nat := unpackTree pSplits10 kSplits10 0xa1b03a909950dd9106d0f750c71072502c80ed50e6e0ca80d1310e903c5072f10e8049b0ab706a111f5096901f4035c054f01d30afe006c0baa06c90fff00960832003b0eb003e604a609df0fe61019026a055109f20b6611280e120ba60c160c5e08960a2d02b107c900e108f40f670e63038a0da50ee905ff01f910dc002d054e02841168028004fb06a2089305df0c841172075106cc0039070d042c0cd7049406a30fee0f5c114c00d80c2306e7064004620ad60847075b0fb104fd0a93003c0e1111bc0fed0fbc107b0ed103d7079f01130bb70a9a05e50d5d04510c5a0d480fc1029b0d350a7a04eb084c08b504cd0fd00c24015c004e00d502af0de1075307520f1a09bb0a9701050fde099805f1009a059c0f3509630019061e00f80789007f06670e420c9207da0a7810250ce0114504c90db307681101069207e706cc061a0553064f051d0ee6073203e511100bbe09f00b1f0012079c0b6310f60bf7054202ea09630f770fe6002c100304690050070302700afd10290f830367076200e10bf2029806ad03bc0d74015c04eb0f9404f9114811d20d5a00f00c0f0481041a03790ffe041e06c2038d03140d12094c0a3e00eb0ee90cb2050a0006007a10550bbc01f0079900770a6c02f010620f3406310913023f08d10e11021e100110630375096e080010d50e92024a117a061303c7047e093e0265008e0a7b0f4b01770af8005d0a9a0f4302f205c90a84096507f507fc11df05bf0d09038e079a03e40dda01f00dd602670f8707ad07210569009a110409d9103908500557100604d50a6105ed106a0abb00e50090098908e10d39001d095c0c28047b09d404f50ece04bc11950978107b0c620ef70726029f05a511a601920ebc0f660a230bfb0102117c02a9021a0372000807df0d1f01e9099d08df0b5c0bfb0a960d5f0aa7113307e0119104950b6704d30d6c0f5a05c40ef4008e0da808ee08f40e8109390da30c940b7211bb028b092d034809310d460093039f10e700b70abb08630cbf071e090b07ea071d0834032f0d420a180fbd09ea071b0b5408ae10cb044f06f104bf10d10b79096500ef09f7036003a404de0a000ac504a60c65046a0294083e038f0dd20bc70c64064d0eed02c6084806d806eb10740d59058506b0003c00480df80d9a010a083f10d30a600994061708540ebe09c801fc069803bb01aa0b11061004eb010d0b1900bc078f032c066800a801fe0e590814047a11e20aca060b005e0916085d032e104408a80a380a230dfb04980966082b01460e940c0c03ce052d0c8510a706810079018e08cb0542046f0c910f2c0399014b0d05042907bd01151049085711960bd706c411d70ab8116b0cad05e211c707670a1f0caa10090a150eec01a20e5e02f711fc02120f2e0c2003d00c5000120d350ee10c3c084c0721073310b10856023a0bc906e3087306e2111c06d30682067109810901079a0f950d100ae210300be30b71006b02a7053809430e3803d7010608a601e10f5a088f06ab01ac0e13104f073b029f0e350fb204170b170a58101003ad0353051a11f50bbf0d66092a036f0d4705f803a306760937079210db07420c4906d306cf053611ac0a280bff004511e30b5e11c00f9d0aa30f1b079f075e05e20dfc02c0013e119106080a2204390eb80843108c0e3d090809c0001701b2060308c80d3a05c502250ffa0226024800f910350d0b02290eaa0fba0b5b0905065007e3085c0143114d08670d3902010737059f0d7a0910109f0f2f0910044e04ab03dd0ba210e9107e103707870dc702990adc06bd0524077b05a41100
private def s653_f4 : Nat := unpackTree pSplits10 kSplits10 0x7ef0be407bf049d0bf1116710e40ca70130073305950c3a036d0e090d2c01a10ec40fa90eb510270e890424076f0b5905ee0ca50da504c708d20dc7100700b601e20fee000d0d460dde04400e1a008d0a43070b04bf055b118b0d49068508bd079c0ddf082d03e0081f0fe9117c041d02100bd10faf0844035b0ad304fd0fb206f609000fde0c500e8f05440c9e01d10e1e104700fc02960b3c0d681065015b032d1057080806540919012f084603ab0c190fac0e7208cc058502710f9a0bb80be210bb0a4210860358016102fb11bf0738036511010c1f0d231205018d0114104f02b90f52114d0a4810460683036f0fb40988119206e50e49053a0ed310a5028f117f1049086c053d0a30120902070c9b0593057402ac058210710891076e04d3072f09cd045e0f350f1b0e5a0cc70805095b0db0116d0e4005c90d67047a05ea013e0d400dee03eb11bf02a80c6409d200c5010710c3096011320f5e087406080ecc0a5c017a019f112003f605df09a607a7068a06ec08af1089031f0a800f2b03fd049d016501950652016a0df3114a05260a10057106e60b1c071a0fae08b9067809540fb70440110e02fc02770d2c094f036d10140d6c11830dcc01df00e40aea11050584120908660bfa0f1a02e20daf00b603180a3011860727110c074111af04ef08990a310c780dad061609b700ac047707f604b003d904b0051c01a8065500bc0ac303d50569098502b101c6022510380d410af50b530d020c4d057c11f50023083b04ce02c506e4072a03a1050a1160055200a708310a710b1502bc11dd08d40bf80a8b08840bbc06b9114a0b840def068003110ebc00710ee10cc7099f0b390846038e120c0fd6085103b311ae02860b38037b00c607be113409ad08500f5010fb06170e0c1014092f07d208b8053c0e9103e900c80bc00a190a380f8710830ace01ff0c5103720351103e00d409ce0d09065b0bc70b8910ce029c088b0fec0b2608fc0b00090d07290ea607c60fa5046a008a0694013c021a062f004c013e11b80422047b04180f3306b60be60edf0d9b055e10ef0c27080406350c44098a0a0c04ac0de311d600240b6b08d10e76012f02270b6f11ae06f30d0b07f70a64114f0fc1069506ab04cd07f210af06bc09bb0691055a0b350732021e0c2109d308b10098093a055f09cf022b09b107250c4a0d3b014b06250ca20efa096b10a009b103e304a00da90b2c083c0f8e11120db809db033b08f90fbb0fed049a056c0ead09da084104c409f6044d106d074901bb0583039d056006bd0f3e0e030b8b0630016f03a80aed027a06c60be809f4009d06941207029608fd09d409e101fb00150ba40a64089902b1110d04550a670fed070d081f0a8703c409fa0f2b1099019710f10aaf032501890a9c0db3018711fa02a703f70e3b01ac0a5d0b69106a0b7e113e05ab107f03680e6208ff045d11290bd411b006240b4d097d118a0830057010b20c230b380ee104480f6e0d6a0a330cbd0dc90dda001201b30a8d00cc03890ba3036c05d6026c0ab20c2101d80625069e05fc046a11b30b9f098f1165004809f907d901010d950f300196074b011403cd07c801bb04ea11bf021c00030af1088b0a26083d05ec096101070b1d0d8d0b280de80ea807a1023d0a44025c076104e607490149017506f507a302090f240fd4045f10e810911076111010a503520875005d012f0da808d60b0c115b0dec07060e05050700e906a401ca05f107f60aff012209610f8a11cf039002550848108a0dae02fb116a0cf802c5024000e805d7081f11de07e80e6f03cf024f0c1f00b4
private def s653_f5 : Nat := unpackTree pSplits10 kSplits10 0x35d06ea0d9d05110f3d09970fa009540c3e074b00ed07501094037d0b8307b20fa20087022b066103a40bb6030d054c0d130ec20f06103a0b1803b50dfb112104ee1024047a010c0e1204d30c1e114d0432037c055a0854089d08350d140fc3087c11c601a50e73049c01fc04730a63043c04220d690a4d0edd01130d50049209f702840d8106170df610d1025a0e951110028b04dc07c70a8004b30925028e0cca02eb01370b9f06a80ba90334100c01ba0dcd11ce032c085b0b9704a60db504af0c3e0970042b09e50db603680df7007310c7043a045003060f1d0d430e3d010702ee11540ff806e4043902160a92087f01dd00810f6d0d120b7008200b22080e0ce70a460a3d08f1074c0c3309710b44118500320ec30551107b00db06eb06410c1e11d20506028304320515096d0e2c0a9f10410619065d10ab0e310a9d035b0882093f08140ced11cc07770fbf0ead11250a1a029908f00832088c06ba05d80ab9112409cb10680ea804fd07c10e3f04ae00860126057f03f80712039211180a79001807700f99047f0385101c096d01ae114401d00f5f112011ee0c4f0b94079b0c520014108b114000fa0aea0cb40b050da811cb0ffb0f580791120a0da80a74033703d50bc70fad066f08af02ab0ea7017e0c190d5d02b0080f0f0811ab0f5d05620e7b068208b90d7d08ce06ad0c67024a089806be07000bf404cb098c058710ed0ffc0ef202f608880e1904d509e70d1b012208ac06d10d080fe2120101b30e6e063b054e020a0ec109ca0e5d08d9060e0f2c064d0c0509e802180a1d0cca051d0b5c087f099f0bbc029603b306180b8d0f7903ae042c0d5f10260f6a09ed037305d007e60321060a0cd70db708340ee200cc01f603430f5900530ff503b307f909b5026909bf0b85051308b205fe05be00be0abe03d0044d0b7b03e60a620fd70940043a0a4211510d44032b07b60f8c06de0f3b0c4f0376047a091f01b102af03fc0be011120e751165031a07fa1048005a021f0d39020f04d901d5048d00ae0f960e92090201af0f980bff01a0002d024008370e8211c109e3050d0342099811b3088e10d8020c0cab09830bdc05820a1e000511a707050da8091b0f5c111106ce111905f7050802fa0beb0bfd101c05720ef202a410e3091b027c1184072a113702af020106220f5008010c0900d802720b190c170c2004ec02f7086f0bb6104709000b0b0a65036506ce0a6a007200fa05fb0c6108be10f80c620a82092300b8068605f40db70fb20b570dc2110e01530cad06380bde0d1107ee01970bd00c730ca40b1303c00ee90e2e093805870cbf0e7306a90be30c140db6091c082002090d39015406a10a0a016f0a4709690a1400ec0781083f109f01270e7208e7120103490a0009b8050f05710c8e11c30e75003f014010d710db0f4604d207ba0e08014d02ab03060db7024600b9081d059c0e3e10e5023b0ede016801b707160017041c0dbf09bb08b100440722119d0b690d910edd027b1037039e01e80a9507b002a2062808d00352024d0ce506620148088b0b97027d0362076510c103470a9a0941083a00410cd70f97053705f910ab03b107a10762090a038508860b6006ef04b2075301e010ab0c2a0c89034011ee06b0111c02330f3e043d0b9411670d01022606220a2908f20aa10381094c0cab0e1e09e10458096c0ce80f6e117b04d1079704960b0f11e900530cfa0fdd05d50a4603d106e30a7705590c1b073e027c03050f3106e5036704a50796030506b100f401eb0f38061509671131076a06bd0a2b114305e40931081c085e022602c30986
private def s653_f10 : Nat := unpackTree pSplits10 kSplits10 0x9e0c9608420b2d0b0502f2007407f700cc04a010700723076710cf067e086604920f4f04800e6f0390009f0fc4052a018902240b030f4404ab0cc60b680ef8081c0c800916082d0f850e630f0602fb10da0273054d09790d320e7f01dd095708f60f090db803ed018f07cb10e7073804c70c58090608fa0224005805b5018c053a0d880f9510780128011f0eb201c70c5606140d620f970a000a4700910ffa111d0dbe0d8e0bc601fb0518085f012a1078116f055f11a20f030083065b10b90d180cbc0dbe0d04063300381018002c06140dab02190182106c1121103903d30d0010a70177056d0ba70a8901ee01b00492065f03871103027e02de0e2511590c63120a086f0c6e093301ba07d404fd0bf50387107f00fd0a990a930a7300c80c4a0e6c101f0ec80f3f0f1b0ae006220706119b0be307bc09500444001510b408140d540d87011705ad0193064d0b1f05740e370fc10a3b10fa118110bb0db60c070f8f0d8b11180e9b093f09d50c20053006000f540d950991090d0dbe03ed00f708e0111711d808c003e603d1078003f50564024a0bc0051807c8022e0fb7090e11b510a30a3e0219056704050481070a01be0d9707960baa0d7c00c50a6903370745042c030b0f7a108b0e47060406cd0824095a0540106a0342001b0ac30a3500d609850eaf069801590b80025e081e06140aa6105a0cfb117a0102031b0422013805190bc900180709077b0ec7037d006f07c600960c9100d8084c076a0afd02420d0501660426061107160d2002920f6403d102860c51081908fb0f071097090f04a80053082706dc069909ae0db01138092d0f300649078d096d10400df80fa80dcc0edc0a010e6e066004230ddd079f1025004c0a2f00ef045d0fce0d8a0ecf10250c2a0cdd02b30f8c044408f50e7a04a70a9706680b430edb080507a2045a014910a20bbb0dc504330f04111407ad041f02e10b0302ac094110b30c9601450a7504350f2802ba0f160d6508430db90552003205c10c49015c034a0745029202f611f109c009460d500605050e022a0b7a094403f105150ed511ed0f1e10bb108d050709bd05e10f4e01ea0b30064a07180f540fa00c6b00370b8106980d8011c008e4051806d311830013103b0d410e2505530a8a03840b69079111c50f9f0ece0f6b0807077006d9006c07e508a4028106e700640e6c059407600295044e03850e770b300d310e55108f00100d1506f710cb0ac009000ee002e2029101a6000306d20d610c0611060df1087502310c5d0396022102c7059d0fcd0e57041b0b32111606b80547012904150c3c092b0dfd03250968011a098009c603930b7c096010050e76092805fb0add095506510ecb0c4d095e04910f51097e03a209530efb119b035e0130051210470c66097f0f5001f50527051201f3066f112a0a4c0be003dd114f11a40bd20f34066007470f1406d80ccb059c0e480934040c069603a2120702ad0e2408db0399085a06ce0dce01f2115c0b800da60ee311b20a6605b80b930abe05d30a5e01970f600e0012060962110f0a0307f70cc101410e6e007605bf0af20589053c05d507bd1061119805c4012c02da089e052604040c0a10d300e6048b0fc0038d09b8069607f80ec3003108030fda009d06e5056004a909070e7807900ca50b050cf80dfa064b0fae00810d8d0b500fdf11f70ef8042f01330fc5078e058001de111407a00c2f0e3f05df0d3a0bcb0df30040030802be0af40aee0b33092f07b90a290fca0bba119307e30b20051810020fa508be0f6500070cef047e068c0e9f094b0bf604cd0c9f03d10c4b
private def s653_f20 : Nat := unpackTree pSplits10 kSplits10 0x111f0b36090d0be9021c0e48009d06a6092d036811900f0c0a54074c10b30bd20a5c0d21084701c4039f0e7206a0085411d405600b08051500d003c200da0baf060403dd020703b60267077307560c940d4d01b610750814041a0fd603e10cba099c01f9053d03d10d5706d801550760097b05ef08790c4a03ff08900e86021907e80c8903210f9a007c0f2f0b690bb9002901fc01610dda03180d6c07130f530098020302770b2b033f0335099a0a6003e508f803400296046305690c8b102d025211dd02b50c741032084c066b03ea00e90c3504d1058c00d80c7e0bcf029811fc0d6f0fa506bd0af6032502880cb00b89021d05a7070301e009ff0a26069c10ce01790c2c117b028d0b9d02f5012701040c3e017909f7016d0a9907e7036b0b4d043c0d120046119f01070bdc06ed10ad017b07840d6f0e86045d0c190d4b093411810b77048804ff0593002c04b709e5102205500d2c097e0ffe03c510610f4a10cf0fa20c67055d052803f302420a910c8a0c5a03180d5e083a0b470ff200ed0e0b006c0d8a0fb60a8101b80e6e04ad0f4901b4079901e808ff02a50c43072e0a4d0ba705de112d09b51130055203e605f50d72072806220e3f119407190fb403520f5910be02c301501144104b0e05036c10900a3a0fa909fd10b502d80fcb0c29076f0cf30dc20ac709210e67118b10010e35007310c5026007070d45013905750cea10d6054e00530c0005660e8a0a020cf9098601430b8b102303c1038b0c890fc80d0c01250bcd0ed504b00896087c038a0f500c3a01f0037f056702a30acc03e507cd03f101410b1c02ab04170bb807900f4b0fb90b010158012a0da911fa08fe0cad0d440a8f034e0d2a069c0b800a210f3508240296093c0a8600e40766033a0aab0a320d6b0ff30128034f08ae05bc05340757105f09fe0fea01a4041506a808a403d803ea040b0e060e670f130b0d00060ce806cb0fc30ede0781099106410e770af801bf01190fa30b4901d7095503270aed009c0c0f0c11018111b5116309fb052b0af103110f0403600f8b0b560cf1039004b709750d680be91153113900a8065c0a73009e104d0b6a009e0a05032503200d6b0ff3013e0c040eff0a4901b703b40e0707870563051d1080017305da0c9403790e1109ee0d6701a610cd070908500f110cfd00cd11f8090d0a9c07e20a6510fc0552008e04d1091e0225054202e2091800d106e508a80544068502ca0867016e06c8071004bf08000a5e04ac0f55014a0840092d05e40477044a0ad104ac013d0dfd10a00b400b7d04ac0af601b1055604fd032110b804330332024e0a430e22055602130025086207ea0d5109b60c1b01e3094a0c4d018d03f40abb09d00e47002a0f0710a50eae0b8305980bde0f9f0dce0a6c04f40cdd0f360ac80b3304ac062404aa107c0d6310c108e20f2010cb0a1d026e087507cd0f92067809bb061402b910f0102206f9086e01130100039606540e4111720fa10f290f9e11660e6210080bf110670582105e0cc311f40a620135057201cd041808ac06bb0940087e08f40da0041b0f480bc30cda1168119a07da0d9803e700920c510b3c0598106401ba0b6b05eb073c0198118f0cf10266072a028811940c230c6501611054031600df06e10c9d0e9c02fb02c70a2703d602fc0ba00f8c020f0b58007810700e5502610229064606960ea004610cff0f8509ae0abd0e8a06a907ec071308d1093103cd0ae90f770b2e079511d900670bce04d90f0502750853054b062d0c880c980af004bf035408200d82089e0ef9028502d4043e0d700f8505fd0cf70281
private def s653_f40 : Nat := unpackTree pSplits10 kSplits10 0xe720299003706e40d5102ab0895033603ae011a078e006307ad0bb10df00eeb061e0b49025105fb00c51167070c070008da03480a630b6001420fa30dae072f10fd0e26002306a6042f01250e7e0f17065007bf0de40b900f930f0e016911f003b906e30b6f0cf3091a1196073c06910e5e0fe301f8043911c10e120ac40575018a0787018706141192052608dc05a00cc40f9e03890f24119508fa018003fa0218016f020c05f0061607fc061c09430f280bb802f8114d0bd10c79063c0bff04de0e8f007b0ad5041704b806ef0c6f0d930d0c02870af804c210ea089b03b60e580a19065606e707d10eb40eb00c24120a0d6f04140103033910e3050801f105c40fc21101003904410830101e02310c5400a20a8a0332022107040d970fb30bad00dd0e0506cb081910ed05fa08cc000e0a1303780b9e0dd7090e066d01330f760f1d0bc70b5a042b07a70950026b0367063404c702fc0a2a0a820ff20a06012506db0bbc03d001c3071211d401230c53039a039508320c6710260e990e110c780fcd0c300c8b01850eab06c10f800b600f9c08c306130be208e609850947067005fd0cc411f00a950b9902e50b7e0037110b0fde087504500e9506780f21069a013c024207050103068c0e2c0e31028d0cb609f906d40f46091308b200880f3b02e2032507ee1021024b05630d12095d0c4904ec0efe0eed0af70de011f9106e05240725110d11050b880f5b11db091710490034020b0cd6108204780741094207f10216110c0e4f0a250d13100705e51033060c01f001e009a011bc0f3c070c0a0a0b0706f1076c01e102920ce10cbb10f90b71083d0f63032b01cb06bc0553065e01ef00af08f1090804e10849038b02ba0f11001401ae020400950079033309b70c94115e0b9e0946004c08fa091d0fa100e000b30b200fe50d7c004d10d50d87095607e8117c106f08ac0265088b0d5e0f490ce805a5001708c500510cc50e2800d40438006f04e2105e0dea0c7506c9074e0bf50c6502c200bc05400386104a0e35111b0ad110b0029209120a8c0b0b0e0210ab0afa0a7b04b60be0074005760dff06b8000408a401b40ba705b3057d0fdf0cbd06ff0b58112d06e8009102b302d70cf204510e6f0a980db004140d9a0d000e870189049d040500860063051f11820c700e770973098c0fa1101c0851055c0ad70ec603ac069103ef0b8d064211bc0b2f01bc0c3408a70be80dfc0e690f63105d102d0f8a06ca11470e7a080b07dd0c5e00a404250f7f0473019805370aad02010f5211c8113210c603bd0bbc0ce60d3100d0061e095805dc044a077a0afd04cc0aa508ae11510e5908200b8b0861104803820e2801b00b95033a0743077c11df0882112e00e6024710830d300b8f1174007900831073104c040804ee097300ad10bb0cf7108d0691031c0cc7036e0db902680ed60b930c75079110b204e40ba705e7024603c010960b9a008e11e608da06cc061102f709a800b50b4e002800fc10e510be039411f1086a01ec0c320b700b8002400fef01680e3a0844033912060bfb03bc10350f98057e0881068209d2089b021302f2036d00010b4901491085012401f106960eec00900994055e0530098e07b50f7f0cc0098204e510bb02ea06d605aa0b670be50bb9006402f7073a0a1104c202da0bd70051079c07b51141007f096c060d045003a60274108502800b5d079c06f60f0105fe119306dd046709a0075c0fb3077102ff0f71097908da08390abb040111c704d000ed03740941010d060a0f8910380c0f10ac04c30da709300fb5004f01ae05a7112903f10f33075c
private def s653_f80 : Nat := unpackTree pSplits10 kSplits10 0xbb90fc304e00d500d9b00630866005f0d1a0cbb0ad30b6f0fe406000ee605d7113f04420bff109f0fdb0de000200951042e014902b90898114b10a605ea0d0208af0883052202e800ad0b570e670b0305f40c2911490a6b000705e010b00b5f0cd50c89011b0e4907e808bb0a84012f076f00fc03da087701440c6105f702770b7e0166097f07cd03a50c3b08f907fd00f409710b980e3a0e020dd3029303170eb1038a0f8111ea110d05490d16002f101b009a0b7e04610d7b0c310d1d0f620b8109cb0203039e0db20129036f050a0ae50a7f070b0d0d10df007a09570df110cd10ac049003fc10e500f70f7a0a6401c903a904250ae304a402e808ff010d058a10410bd600740914098d0fd90ba902100fea068a09f60d060f1b006a02310ce20dc0097b030b0f1d08230c07048b093609ad09540f2c11b702fb0baf03c50bc60a79038f0e62066f0ad500bc0c6e0b78075a0b0904e504680cd60a1904080a700032113e079210f50ac00deb0e2e0c90001904e20dda040a02720e46045b0f1b0e620a2710360dbc0bd40b2b0cd204580e690f94002b026301ab103f0f6b06300414054e0bbd0d18079809820fb8067909d4007f105c06410fd90f1910550f5001e605710b8900e70e310033027e0bc409b20a2808960fa5081c0d540432114811470a830f4604b80a61073c0c960c2004640e90096b03b805e4004b0fed0e7802600fde0a700945082301ad01000e7903bf033407ec0e1a02200847046c08240a090f0210070917049908dd07050c4c06ff11180e86003200a70ac702ba0408081d034d00cb117405dc041401d504ff111701710c61074e014b0bd711700aa102771159030d03560bc409ad02a70ff311250ab2006a024f0fe50e380623036007e707af0d040f610fc104e60a4f084d09de045101750f610d730ffc0314076e0f9d03bd00bd08130c740fd102640333103e0ce90f91097f0bb10de00ccf0d4203b00d4b0fb906f310fb0929006206010332035e0d880f8a0d8b09110a5903e70087056209030bea0e15019e11450a9400d60c1411ce0ab700fb0e910572069206d806820cbe0b4e03a30f31018c0eec119a063e00910d1a0b910e9507980e030d3f03e6066007e1089c002e0c240b7909a407c0114c018d043f04ed0dc60d3200ca037805410d9608030bb506640a5f0fb605b2060805a00f0d0f7f0b8c03750f2c03aa0357114c0ac90bf30a99110c04780ee110950e400f5e06530c890bd2108d05dc0e640cfb09d707c2044204010d1305e5055f116e00050cc70e800ea8027107e909d0063810011031063f084f0a94033001d705830ea7015501f60d4703480b4402cd0d7104ac11780b3302820e780bd009210ec710310a480f16074500ed003804e801410d9905d10de60e6603aa062b000f0e3b0c8211d30967005401bb0ba50d5b025107e31074070e0c9f0fd504220da302250e960a5b0d950e4710d50bc3082104d507420e4002f20d9c068411e9052e0a69075f04e0024a11c50d360c6c110605501106037601de0aad0f7b0a09094b06a30f3909210bd302fe00ab0426021407d40dce0e40048200bc069b0bc5049800800f2108b006c80f55110202eb01d10723001600f609d5093810d209010de4067a025d015a0047090b0a760634026900d701cb07f60750035c08af098e060d0c750eee09d507b90dda080e0b6c0ab201b30c2b04e20a2d08fe060306250dc300680284024e0bcd0f720b6c06dd045b0cc204780cdf0c670f4811cf0ef311e7021e0ec5069e06a70c3909b0030c061d0bfa038711750b2403850a09088c10110ad3
private def s653_f81 : Nat := unpackTree pSplits10 kSplits10 0xcc3098e0878070c00220c4e0f27007d0f8d0b4311520eda03ec07870d68100f0ad604ed00bf05280901078a0a4a0116054201260941042a09bf0bed0a1005e5105e07ef0c94070a0a3b06d9020a114403230fcf0ffc021e0c8d04960141011807860ec90a7006e70a690a890045002b050f01dc0e710ab2100805df104b08c10e4400a6020207b10661020604c4008d0f7903300b50007f09b50f34010007bf11100a47077206371062033a018111ab0bc60be3060c11e70365105f096a07e40151088f09900b9210f80f250f8f0dce0be9050310dc036001450f7a0c5c102905ad00950d0d026a113006350e280ce608570aa511f50b8e0d8700d304d8100a0a2205ea06720c3b0686015b114f0fc708e207220f6c0a0d08d1093010dc07f50e780ad205760999077f0bb205ee0b3907190c1611c907ae0e6f10fb0aac0a3103d8102e05ec02ee0669108211bc056d0f0804d507e00c0006d202ad063210810b0c0a4b0526119e04b60b3303de1137108a0c0c0d9f030a0d500f5d0ea801ec0298080c072c034f08fa0ec70d090d000beb0b240735008902910b990d6e014b004a0ff605a505250092055d08310e590e4e0fd4025711a50f240b9c003c060a0fcc0af6043702230ca1078f015c094708f6019f06690b880890031604d702f70297075609fe0b840183114d0eac0428093f0f7f11450f1e06070e87109f017505f60f3b0d660cbb0ac5116e09c20c880dcf05f405d5025f01f00bd3044a0eea113606ad0c8001a310e80641014a0b220b191198015c0e240cba018d0c89065111d50c9405f4091709bf05220d4404d4048e018c0107023d08290dde0da4117d11770dcf0b850257083210e60dab10b1049e05df06ab09e40ff0055a02930ff6103c0a110af70a29042d024502d90c8f0c39093a007e02420dac0bc80b9808e9063703840b540f3301a107320eaa0d9b09de045a11a10dec0814061a0aaf0b1700ef038d0cd100850e030068031b06f401b40396090a0c4f0ff70a37079f0d82019d016d00d007b400b10b2a0dc10da7092810090026050e010e089306af01d1113e10ff0d4711350b5011db04f301c2034b097208bf0c9d0bb1048b0df010bd0c5b092b09280d5d0192005d09fd0d43051805db0d3b08ba05bc06280c120ba60b7401220a1609dd0cd200ab08220eaa0336100803c9101d06c6057f0b940f7e095401880e520a300b95109f08ef0d100dee0b980f1e03fe1003109f020005be0e6405380153101602f30ac211050d03052709100a39049d020f061201ac0b4d10220624046d09e205dd0be30b4b08df06d6107a10b30cfd0a1b0a6001b80f8c0324001703c70de10d520dba0fcc071c01a402a2014b0bfb01790c2810c80eae0df90d4b003f0ec907660b830aa70db9059f0a9e0398114e07b609e80a54032010c50d741206010506350571102b02ab00b5074a0ac60e310e8c0b100fd00b3c118e05180f88008c0fdb01e2086e10e103e208b702e70e640a1f0d9c0b040be5067b08ad00c70ee8097008b60a5f11d3108e004110fe0c3b09860cbc0e9600d80be100440d5c0fc6065e0ca303ee026a04cb0c640dff014f05990f340cb00bf60afc04560830052805dd05a30ae903be02cd0b90113d0ed40c7d047c004e00080e0e0a300403025d0193079902080085092d099c078401f4052e0c8c08ed0eaf092d07410a180b45088c078f022a04850f7b088008e60dc9079f0bfa0bab043f0bac0aeb11780f7f0fe602a71042063904670a720f3c02a2067509ae09000753016110f00e00029d023a1064057207e50b00003507cd02e51195
private def s653_f162 : Nat := unpackTree pSplits10 kSplits10 0x10202f105fc0b63007e063a08ae03980d020da5069c0541002a0650024f12030d260e5b110807b105000e20080d0bf808b51000067b0bb90e850cb208f60e2b0cd310670d7f0e17093a08b211cd086c0bb6054c077c0d240dce05220403026e0d1a0f920ab305bd0b3804100f1d050304220b240e8811840b1b0b800ec40c3a0bfa00b9107b053e006305dd07bf029c021e0b4a0fd7094e0534000903070c8e0d1f0cab0d35116008f3098309570d290c160d3c1172102309e10ccc011207030fa105eb0c03120611820637030209ed0f27093505900e820dc511b0108a07b00ad603da061704bc069408991194004d08d106390fd90a2600e006730b77093b0091069a0ec411e505200bdb0ab801cf09870337074f019001ea0fe40acb00d40fd90b91032f0cc908de018011390cff00840c1d01f901e400fb01780c090dbb07860ef50df71209030805760d2402a411b505940db607330f7c065609e00cd2081303eb0bbb09e311090c8a0f43096310100487034f04b90fae0c6c0db807f108cb0d2300ab04ba0fc209420942071a11890c5b0757092c078c0d530b8f05b707140c23025611740bb506a10b3f0e9700ea05b911970b5a12040d390499019a0a4907430db7111c0cc900d10549033301ad09f003d10b100a4d039e11660750012e0090111807ea075101f208700bcc108e054a01940693026706a6082b06db06ea0e6600d50a45009b04b710841179055a069405a6096202870d690301038011660621044e0b7102b30478120902c409200c7e007f069e0e2d017c062e0fa502660cfb0f0c0702084c0b6808c5020108850d4b0178104a11a7103503500845032a0126081d090608f0050b0011110d0f9206af03ad00a404ba03e6032502f90f8902850d8b10bd07d803fb0f57066f07c4069a0fe70b7f098a0d350a2b05c1027b115402410533070202c90d5d11db025a11430a2e0c6b06b303ee11ee0b6e0c5311100069019609fc0993118804d90a7509470f1502ab0300097503d905d203da11be0d9e0f4a05160452007705ab09e20afa10e9096901b50d7f014e04df0bf8056d03f60114028e01890b7b049f088a09f20b4f0e01022b0536050700ee00100a99084c0a88119f05dc0b9d0cb60ba20d6800370f370de70aa70d5209fd0afb0f1311f7001d018208c309eb0e150ddf0cac0fbc1066109401b508b9109101b70ddf030006560a2900b7007200dd04f30d7f029b105e0ed908580cab0a5c0ad204dc003e03f10e060d3604ed0eee03810b7b0f4c088c05660a9c02d808550e3e0fc1017700f00ecd06c00f8f00a309fd00010284009a032e0ad60cd40cfd0d960a950c1309bd027306d407621175040106880b35109807aa03b10e7c0805059b0ba1037708cb0f4203400e040329049d0a3d09d60e3a109001fd0aa00015037909450e0901e1073a020f0b750c38070d06c10e7904090cd100ea05db0e670c0e09080c8a049a0c230814113f01570a1508d409f30d9510f00b5e07090a9904f60fd00dd0063c0a1a0abf01e5049001a60db201f905f00e1a031507f6015a0a2906840c1600b301a4115305ab10460d590ec004df113407f70b5c0a140ff90ede10ce01e50c5e0bd3039a067402500c0a0a0f0a0b0c8a00af0ee7102c10d8079908d106ef0dba10130fa304df0bc310cd09a708320bd9093301110bd60f1a0fc9115e0274012f089e0d6f0723114911e901b20656013a0cf70553076b06bf0c851024042305660cf301880996101a0bd00ddc10e90d0d0cd603780d1e0ea60f4602f800a40bd70412035f0a9309e10c1203b7056707e10bd9
private def s653_f163 : Nat := unpackTree pSplits10 kSplits10 0x17708110ea107df0d080dcc103309f7107602d10f140f6f006f03d404b800af090804c10add00df0bd10ad00fe905a80ffa0413038b11950e4d100e01850c21051d0f61050d081c0998027a0d510f3f04d60bba024907b80846117c0c8e02f411cf0f3e08150cef010405d80e9b1080050803d809530d5904400d7302c70519023d11930a75025f101902b00f4a037407ff11220a510d7b01ba0a8e048409e809480a230efe094d0ffa077602bb095a07b30f8003150f20052e048b0bda05430eb601fb054302e20ad000460df800840c3e04000c080fe506c20e520e3b0cec02e106f50e6f089001d50f970a68015b0eae030d11130b23080b0b3a0dc80f9410410d980827041d0f0606a2054c067810eb11950b2103320a4105b0062f008901a605e40da10e270e930efc0f81026f03d904c7059702ce10c311af113505120ad8077506de106a0b2203d20480096e022808070a050a0e010400800c5305ad07870ac111bb03ea043a004d069f068608fa0aec0b240a200a9300150a9807a50d380137100a115e07c70f8e0f5c03f80a84119e050507e704ce0a59109304950e4c06050e3e111506a005040146023a0e2b0a8706130f190312068e0634038507e80f2e079611f6062b08f30b810b2c0cfa0f0007f0064301810b1d084d0fb9060708fc0698036d01a305c40aff01fb062e0d750f6a084407630cfc0acb01230fbe04a80995033e00d20a1102ed06ad01870722003e092d002805a30fa611200cb302ce0b1c103108100e03022000fe044e0d790b6d11570716038208d30fb1108b02860c0503ba108f06720a41029b05f103c8071d0d050ba60d5b04b600950b2e0c610c1d03610bf2032f106a05470a0c01130663058e06c80f2e0e160f3b0d550968117e07980864006606080ae602bc0aca11b20f4504ab0c280d4a05b4101a0edf10430eb30ad20c2107f8052100b411a6011f0fe610840bcb118e0c5d08d704cd0a23040c0963000c0bdc0eae01b804970a490efd0379031c057000560b3e0dd80a970b5e0cdf115004dc07c402e30be40f1b08310d4c0a520dab077509d600da0ba7010711020265065109f611df0e7c02e90d6c069b013c04640454077709350909100a04540e6d0ff80375028002640f4103350a9902dd02a910350ff703d406200a8a0f820653042f0ab500b810bf0ac407a30b7402ac01a5076104df0a8802ec017405980313053903e8075e0c7a0c120efc0f90093d042b070e0fe605ba0d7f0bd60a66082308f60d9803160ac20a3505b6068d0f4609930b490be404ad0c5e039b0de511ad0e120ed9037905af0a0810ec043f04730ade0468046b03cd1012066e02a80d26096607540af303a710a10b0300200f940d3606130f7c04e401d106be078f0da5046e0e5b066b08cf00c801a20d080e390383055e0bea11620b7609e306a2107608360ca0019905fe0f1809a80d210f5803ad10c7023f05b6077d0ab2071a0fc110dd0fe907b30b270bdc0ae1036d079b060f062f0e870fcc0ae5077f0f3911d501fd0ce111cc118c064610d00da8094700be03dc0585021f10cf0dac0d000d6002f10f870c8503d80ca510040c5404e001750bc90d8408ee05dd0cea110a06a407a40dfe064903d608ca08ba0a480683040e067505c70ba5057601e4109509550fbf0cbb0f820f280fb805d1101e08eb0b930d2910d402c506c106a707c3032a0e7006a6119f0a6b041103d604da00d5087906dc01f4055508620c0e04630a5e07c40bed0f1a10c40f800e8109550ee201ea0f4b009f0a8b04aa06790b8c10730a97046c0161032311d20aef075b
private def s653_f326 : Nat := unpackTree pSplits10 kSplits10 0x14a022c07f909ba062a00220b71089906370b7907c70e510e4411d50ef20899023500aa09c00d3c054904340cdb09d8091307b50e87070c0b9b032f0fca0c24020200c102f0103e04af0f7f0dad0a33057d04eb11db11350d840827107101cc01c409270b680dff0f420b53003e0c07071f088d070607ab0a2e0ff501cb0c6508a402dd0489108b0fbe10ac0a1908330c920d3d0eed0b00009f00050c2b0c7c033d026308280a4b00b102b2018f0d4e101b09860a320dc4118c0cb509890ac90c310d4900d8077f102d0003089008c306520bb60d97109511d9073d11a80b87004c0eae0ac004a80a6c097c0c0b031a08d60e2904ca0211006e0a0a0614032a0b030e8f055a11300bd305ed0efc0b2b027d11a705780fff0b07111e06110b7e03c80eb40b070e7a10b307d711b906e1048708b208be086502fd066d0500070d0161068807a800b50a0b05a1092908db049a0bfb079c0cda01a80fc00fec05c90b6e08fd0c000ab501d7017c0e3506b609b4069b0b8f0b3703a608230d9110c707a20901108710010b0e105c09df1047002f056b107008670dd90a2f07930a11088506b401fe0e84015702d6009c089203d8059a074e0d4502de104d07d7006b058900290de000ae0047081f0d2806c4081d03ad08960db9056911bf11c60e3800790fa50e7509c2115902e10f4b01330c1c051305b410c00af503770bb90b5e0d4d0bf6069206f311ab01a509ae009e03d4073e08320e680bb80b8010600aa504d10e920c19091f08580faa09af045e00bb056611ab106d03410a3805d20d2905c7021c03630f6705980e370f900b96006d1091003405a707700a0700c40c1d10090c180992108603dc094f0a9b0c920fb00a710ea600d704100a8d0f12067a04c107610d040edd085e082a036a0bd30b1c0b6b026111a6101201640cc905a310740fd70812075600bc0cbd0ee00e25051e0be00df70d780b3c068c062607c409be0eb309d00d040e9a05a3107d076a0d3b09e509ae0ee2035f0d5106d90d1b0c7510ba0aa10a9f116002df02380bb904b808220f4c0b940d5405e50e7f07f8034d09710ac80f87034f0e6f114803c60b8d0536012d0d7d0ff001480952058d0de20bcf09a4105b0f5b10f707f6053110ce09490ee0093909ee08960c3308ed041e1133048602f6012600910c9d0eff0ec60fa50a4110a704180f7e0ed60b99067b0cb60b9705d108f60cc009710b91024f05d70ee908ec09fa03730ef00caa0b7207990027046711c70c3d0a0305af0aa306580a85117d05070c3004db037a04d30084035d057f024f09e8066e0e3a0c820a6a02630c6b08ba011601c804c60012114a107c08db07e60e5b0625022e02a20e50028f0de708df0d890a380d2a07dc0fb30ef506960fc705f5013904ae102a015910c005e301ce060b0d77062c00f402ef01f2041c08a1076a07fc0514084c008d07c500ee0e45071b0de20d6804ab097b00ff05870862008608110c7b03020a510c4e10e707a503d707eb0a8e0bc9008f098d08ae01eb029d02f901fd09e7088c0c10047702ca0de90331082e0b360a07079e105609d01126010210d011f9079c0a7a108b0b3f006311b50ae501aa10250eb90b700a1a088d015e03050c15013805ee07b4042a038e0f0b0d5709600a030e1b01410c94012c06c802bc0c830bc30810066006110cd702330bb90e2c06ab076107040f000c7101250c94101507b0072e029c08260f520b50093311a607750983012c0d94099f11390cd10f4d044a0d6807de052d00c70b560643080f01d90a40092d0f0c0579070a0570022009cb0ce003500224
private def s653_f652 : Nat := unpackTree pSplits10 kSplits10 0xad103d00f5710f208e3118a0e620dab02e50f830a760df111ff03ab04620f28028a0797041c091005fc0c2b006911c011b909fb0e6403870668061909890634110b087c104f11b80def0334115a11f3057908800e140c090a580398111104d204930bcb0cab11bf11ed11d8100406380ed00f8204080231000e04190d7b0868070205f303a60baf0f6710c20d6a0e37012902e6071e08d310760a1e101e00bf065000b20c2509fc03c3021906d00d3202fb0f330e9c0fd00e74055800dc0a70031506bf0559095c01ca0b88047e0f1f0621097808bf0dc20c3c0ac00b0c050a11f805580fd800d50c910e3210c9046101e504110a940f0e027e079c08470a2b03b500bd03cd0a160b2c01b60870032708310c91019207920c050e5d048005380e2705480e580b900c3e07c00b4b0e0a00a905bf0ae006d00d5e0fd802e90ab401c80310112c0356039b078909e30431083c0dee03d60fd509ac0bd40a320eef01a40aca0139106c00ff04f8026e0fe500a30f16062e0f700ca70cc703e81201033c051e0471015c00e308a20c6507ae08af0076032107b80e43015405a20bf405ae0d9e083c111c0bd511e509b908fa0ec20f150b2b0c1c106c0ab5011904e9114208400311109a04920c8e0ef903070c4403c1011703c6073c0241097c0b720dad0b7b0b9004160dad01c10e4e0a3e11760ab206a40d170ea40cf70c3e0cbb0e470854062005cd02e605e30fab0b4303170c320c7700060b780747058f07b210e011170de30c4a0b83081008aa011209670fa80255038201490f2808ea06710d5202b9073810eb04510b84075b11a60b2c02110782011411a20b9506f708dc013202510ae70cc90d41094800eb106601b50fe00dfb0db403cd1032040f0c1a10150192096011bc005411de0c5d067b0dcb09b7091a081f0aee07d70d060ddb04b3017200700c9e10470e910b55069f0007114c08bc0224016501fa02fa03bf04cb10c40d370bbd08c009a20b7d02e009fd049309820cf8039510eb067408c60f14113b006703d10b5a0dff104f03f10a1401b705cb011f0f460265106304430e370f6f0ebd0bc80f5209240123070d0d9f099c0306047d02c108cd11da0424056807bb03be06d4047d0f8f0d4c0de7025c10380d8a04c4014401910e9f11ce005b0ee707330d490691027407e80e78016402c3074911ec006601680f980626076110aa06e90b0c034a0e6410d403d309a801a507c405b0034f0df709320c6e008201e7075f04d30e6204a3101f0510043409730bc800010db8093104df011f001106a7100a0eb904d10f3c06ec08700fae048d05990c660228025e04e9120b0123051610fe02a305510cf80627039e065a0991066f0e180e470f0b08660b3f105509d8022309190b8600fc067202bf0d8e023e026d02b001900b4f11aa02c505a20d1306770725026e08ed0e8d07310b790ce90c65013f0d7a05280979030802ed09d30e3f0311070706c310210dd90bbc0383086200b50e400efa0c1507e60443094910fd0cf708900de30e9c10b006de0165050f0c4e0e3c010103ab0263049f0dfe061809d0118b0c940f000482052e0ba4058411a90dc6040c05750c0709f20b490adc02d30cc4057c02890a49107f03010535054b0c1f0bfb038b0a55023110aa0cae0f7302c20c9b049b0f3a08cc0d8a056007da09c702db00bb062303ac1102069c07a40d9104f200430a16039410b211c0082703a307e60af70e380be4006904350eac0abb0f74110a014d0c51030503cf034c03420e5e110f03090942002f0335052b0a9405eb0bc105e909c9021d0f790d3b0e06

private theorem s653_step_1 : kronPowLoop8 s653_bp 4621 sp7 14 4621 KBase 1 = s653_f1 := by rfl
private theorem s653_step_2 : kronComp8 s653_bp 4621 sp7 5 5 s653_f1 s653_f1 = s653_f2 := by rfl
private theorem s653_step_4 : kronComp8 s653_bp 4621 sp7 5 5 s653_f2 s653_f2 = s653_f4 := by rfl
private theorem s653_step_5 : kronPowLoop8 s653_bp 4621 sp7 14 4621 s653_f4 1 = s653_f5 := by rfl
private theorem s653_step_10 : kronComp8 s653_bp 4621 sp7 5 5 s653_f5 s653_f5 = s653_f10 := by rfl
private theorem s653_step_20 : kronComp8 s653_bp 4621 sp7 5 5 s653_f10 s653_f10 = s653_f20 := by rfl
private theorem s653_step_40 : kronComp8 s653_bp 4621 sp7 5 5 s653_f20 s653_f20 = s653_f40 := by rfl
private theorem s653_step_80 : kronComp8 s653_bp 4621 sp7 5 5 s653_f40 s653_f40 = s653_f80 := by rfl
private theorem s653_step_81 : kronPowLoop8 s653_bp 4621 sp7 14 4621 s653_f80 1 = s653_f81 := by rfl
private theorem s653_step_162 : kronComp8 s653_bp 4621 sp7 5 5 s653_f81 s653_f81 = s653_f162 := by rfl
private theorem s653_step_163 : kronPowLoop8 s653_bp 4621 sp7 14 4621 s653_f162 1 = s653_f163 := by rfl
private theorem s653_step_326 : kronComp8 s653_bp 4621 sp7 5 5 s653_f163 s653_f163 = s653_f326 := by rfl
private theorem s653_step_652 : kronComp8 s653_bp 4621 sp7 5 5 s653_f326 s653_f326 = s653_f652 := by rfl
private theorem s653_step_653 : kronPowLoop8 s653_bp 4621 sp7 14 4621 s653_f652 1 = KBase := by rfl
private theorem s653_no_root : checkNoRootTrinom 653 4621 = true := by rfl

private theorem s653_frob_chain (hq : IsPrimeNat 4621) : FrobValid 653 4621 653 KBase := by
  have hv : ValidKronParams 653 4621 7 := ⟨by decide, by decide, by decide, by decide⟩
  have hsp : IsSplitChain KBase8 7 sp7 := buildSplitPows_chain KBase8 7
  have hbp : s653_bp = KBase ^ 653 := @fastPow_eq KBase 653 (by decide)
  have hq14 : 4621 < 2 ^ 14 := by decide
  have hkb5 : 5 ≤ 5 := by decide
  have hdeg : 653 ≤ 2 ^ (5 + 5) := by decide
  have hf1 := frobValid_base_fast hbp hv hsp hq14 s653_step_1
  have hf2 := frobValid_comp_fast hbp hq hv hsp hkb5 hdeg hf1 hf1 s653_step_2
  have hf4 := frobValid_comp_fast hbp hq hv hsp hkb5 hdeg hf2 hf2 s653_step_4
  have hf5 := frobValid_pow_q_fast hbp hq hv hsp hq14 hf4 s653_step_5
  have hf10 := frobValid_comp_fast hbp hq hv hsp hkb5 hdeg hf5 hf5 s653_step_10
  have hf20 := frobValid_comp_fast hbp hq hv hsp hkb5 hdeg hf10 hf10 s653_step_20
  have hf40 := frobValid_comp_fast hbp hq hv hsp hkb5 hdeg hf20 hf20 s653_step_40
  have hf80 := frobValid_comp_fast hbp hq hv hsp hkb5 hdeg hf40 hf40 s653_step_80
  have hf81 := frobValid_pow_q_fast hbp hq hv hsp hq14 hf80 s653_step_81
  have hf162 := frobValid_comp_fast hbp hq hv hsp hkb5 hdeg hf81 hf81 s653_step_162
  have hf163 := frobValid_pow_q_fast hbp hq hv hsp hq14 hf162 s653_step_163
  have hf326 := frobValid_comp_fast hbp hq hv hsp hkb5 hdeg hf163 hf163 s653_step_326
  have hf652 := frobValid_comp_fast hbp hq hv hsp hkb5 hdeg hf326 hf326 s653_step_652
  have hf653 := frobValid_pow_q_fast hbp hq hv hsp hq14 hf652 s653_step_653
  exact hf653

/-! ### Frobenius Certificate Chain for `s761` (`p = 761`, `q = 4591`) -/

private def s761_bp : Nat := fastPow KBase 761
private def s761_f1 : Nat := unpackTree pSplits10 kSplits10 0x10006000f0014000f000600010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def s761_f2 : Nat := unpackTree pSplits10 kSplits10 0xddb05280b4b0d1b04dd0f7b0b7d0bfc03c0093107d90a4003fb0c2a080103c90630107d05f2100b09451153067e036110d9105e118a0f94010b07fe01f311aa0cfd0f2e05dd0a37039000c208af097d05690ccc112d038a053e048109c104650c3e080102d100b100bf016f0069065106a50cd311bd034b0db50f33039809620ccc0306098a0d3f01c80a4500391168026a11310399110d087a088310c10e370f710ef90fa701e507a60c2e05b904360d9d0fff01d2109d0b1d018b0ad60980025c0dff0c1b10520d7c00ea0b550a8f04f5057607a50a830e0b001e0fee0bfb10cf044804c307ce041109250d3d054b07ef053a0fb800f60c78049105cb11ec0e8c092d0eba00c0017c07c900960001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100bb0e220ab6087f0616113a0f060f390fd310410dbb10111040022203140f2804c4052802720d5e0588043d03e50bab0acc0eda0d810a8e0f330f7d07e30d6f082604900e0108de0397059c0fed09f307080e18059d0ba811be0c410666060f119c041703c10fdd0c130d0601d1006a002709450fa4003e00d50e4d0066023e06bd002e07cf06f003ba07a80cb8091804a405b80c60027b074a0e600159105d0478062c0a7b0a2c0adc0f57045d08d311d80e0001c10d9b11400e2a0d9600cb00d60c760c86057706bd01c4091602010ca90a0d0e1e0d1f0c5508a80c4302bf0ade04d308ab0a0c06a704600151001400f405aa06d90224068705a508140ff1111b03a802c60b4208b408c10967059d0e6402f811b903d5116f0dea08250f68007302bd0ac50bec060809690cab10dc03ee0fc2084e035310ff0c04042706450c4407e0079808da09ae0c3604360f550bfc07c50e8d034f0c390f13005e0e0105170f240bc8033a0bd5019d092111780a7d06980431116e08b311b7010004f908470e4601d50e6f01c8052603db04b00230
private def s761_f4 : Nat := unpackTree pSplits10 kSplits10 0x196091e0db202dd052201460a9e042d0ade05000f1f07f003d30c4a09980a98113d0de805b1087601820f450d47095b099401fa0ba60e660bf30951054611e20980041e035107ed0c4810cb0dc203d003a50d280bd4031b0711088b02b70969018c06480c280ce201910a020e7c04fc08b4071c0cba08d500fc0064016b0c8302a511470ba10394095004460b6b116d0b7104e1019d078b0a010ea7057d02b0026405de049d0fad02c407970f3206d701b20a1f0b9001f8021e10070a7904d40527044d097300991117034d01ca077902960dec02df03ee115c0361086801e907660fb10d1104810ce8032a00200df6072e09310d14056101a10d360cd90dea027300660181019b0bd4018f07e204fb03c2082c106611df0e400d420b1a06b1001c03320d6707cf054b110f044e117c0bb10b5a04c10dd811d000810ee50c8009241198062b0b9403590f9d081e09f607ee064d046510c011ac054801e70e2a0b3207f40b30117e0d0205f703a3052f08b205c30796053f05e10587115b0444005b07870f7e0a7502b906fe0d8d0e7606750723061904f80be70317038a0532072c01db085f0a160b24096f03570d860d700c67059b09f30f7511070d4900c1062f0f320a7311b0041302db0aec019c0776082708350e80041c0db3107a11e8109a0a070c700fa103cd11ec032f0dff031c0dee05680a6f07900e320a0908db01d205010e370c6208a80a84094c07cc03eb0b2201e0047d07e2079b0d060a7900000f8e0bb1053905300e4404ca052a06a60c45101d01d305c30dbf087705a50a0f0bf90a23099208a50fea08830cf00b5c096b030108860b850cb4092001700ee206e903aa0cd40bdb083b0d570f7306220a74042e036902f205d9069a0a1b068402f20f310aea06740ece043410ed00c80c7f00b005ee04d000630e01006e063209d209860a3404a309d70bf00f230a6b0b2f062f00670fa10119088b020b10d806d506380c370ec70eff11500f0e11b20152117b10cd06210f670b8110be081a056c0fec0ef20f4d092b06560c18101502270fa110b60a2c0d88028a0b1b084600620cda0aa10f3a026b05cd095a0c090197076703fd0f460b850b4801580b360bab075102db0a410c09052b03590f4a0e9d03e2024f0af1040c10ee0b2705f202c007f6074404220af70cf008130081052009b702241101030310f70af1049706700517062b107502ee105c05fb108804810ae50eaa0696014110400e760db1035e019f007906ed0a8406790f0701fa0c720d550de911340810008d0a4309d90c550a1e05a70d9e0fa304d20d2502e6008800730caa067e0167006810c0023c100e089706a80b27002008d404e10975026d0f6500b304510ffd09bc036710510fd60f710f490fd702dc08200e6e05f008a208ce072d0c1706520e54073b0c5a0d150b7700ca02ef027605220abd0d1301580abd035911380f500b30013d055c01d801aa04ed02b500270baa03ed03b10afa01a202a10bdb004a0fcc1015054205970b590309114801950c4211d00f680876065304b60a260fb1077809f70146034402ff101e0a8b09990c82068e0acf09a50e2609a007980120051301460c4a0e0e11de0ab5022b03f30580066b0a9a0cb003b907030f93009500c30c870d2b0bb10252017e11ba083b00460627075d048a0e600029101301150a3e0ab10a0003ee115907fa06fb05351116032503a90cc207b202cc0ef800160b5300fb0f56071f0762025d111c084d07320eed072b02300d3e0820109e077a01c6105b11b502ec0a84070b02c00546096508b1044a050f0a17011e08990f4d0f2606de097a0dd703440356019d054e0226010309f10126084103f4000202ee0f9a06cd082c11a20db90a7e0f290cc0025c03a208f80d76000a0cfe00fe083105290a000fdc0bc30b13057701ab06bc0bc01166010903de04100087014c036e06470cdb05b507a7010801b5048a110602190ed901240ee90b4605440690067c0e8b077611d40bb305a90eaf0044017d0e3c0e4208ca00bd026a0899100c094102590c720d390e770aee0da20afd04690006040c07ab0d72117e085707c305c00d0705330433060401a40e8e08c507180bb308170d19
private def s761_f5 : Nat := unpackTree pSplits10 kSplits10 0xc2004d80d7c04990d41112e0e250e96010f0238051c0dff01b70a780b880e6a06da0409111e0b210abd0d67055a083b07e30f9e04b706fc0bb1072e05e500770bf3074a09970044054710ae07c404c80e300450115f08e8087d06520af80e1e1151063111e90ccb02be079b033006b902b211b9091503ca0843080804840dbd028309ec067c0ad3118404f20c3e02591154001903b00ee310ee0a3e090e0d910fe4084a0bc203300a2e0af20427064010c900ac009a11c004fe01f60ec009f7090901900b620f4404ce000109dd02de10210c000c16065f084b01af02ec036a099d0c840965055204b806770eac055f08a80bee0ccc0eb900a50fc8103801990ae00abb097e070e06770bfd0f50093f114a06e807eb067905eb0b72025f0520067a090100f5098f05370dfb015c032b04840c930d8c06950b8609b806c6107e065e0b8c0a5602870b4f0479048907ff0b0c0c3102ae0ae00d53044c05790a0e02fe112e0edd0a380b6b0a6a0a780a20072406a60bbe0fc2067f06d4016900351021114911640a9c0f7c07f208be00b902d501b408c2087e04ca0a1d09bb08df05c810461120021711e205f500c201a204ff11a10a3805010f8b026309520f130de20ce20b3609240e9b11c70cfb0f7f0ee1011a11ad0abc03c006760f640ffb0c290dbb05460870002f04f10ba70659021c0b42117010e20e00090f099107060bc504840ffa036703310c1a00b6101410f2029d096d0d27055811bb0f800f8a0bca0f7d00b604b90b4f0ae20ce00d201134047c10f80cd906600162011a11830cb5102b04320e960e871044041704170f84078a0ab30e2e01b810d90555043a0eda0f950816034d00b5002f09fb040d060d026505cc0c6610de01eb0abe0887062501b806a006c20d7e062709ce059a061d0c6d039011bd10120367112108340a2005fb0d3504c20ab7059e047b11580945102706570f09029f057c00d906fa0e1004570bd70cc0072b0a480ebb0eb010f402580cac0a020ef40a4a07a30835032610d00dd9010302b5082b05500275016111ca03550e6a114b0ef30e8e0e850e5b03f508870a3d0b3c065c10200faf06d711de11d80bbb0ee70bd605ef09ae0d8e09530a440c7208da06c30d3409fb004403c202d80201018b113d10d4083a04c0041b0b200f3f076b011b000304fd0c76059e0d0d02f0063e075a07530ef3073903ac0ed604090cb00c6e0b620c421136103b0d25042f0d1e0cff03af084211090ab002fd092d043101400ca50818017d08c406e102970cfd037c09b70cf10961016c0b2206350e920e7900750a940093098d0e46012400d00d0d08f80633004b0a5107ec0dc109ef05fa08330ae6021b0de00bda07bb0208070e06bf10e006f30331109a03060ac404880d820b6f080506891106094b10120894058502eb097800fd0705032d01e2091c049f030c087d01510ad30b47022d07c90ddb01fc0f3c0acd06f802a101ba058504310bf1032104ea0996092f01e20662038d0fd70a0709c810820d5c0a7c01f90f9a0590066f0565037202dd112b0762057c04c20d2e11330f1a019c05200f42082610940b800be21078026d083e05900d800244056f0f210829075c11a705540751114604a802e705c50ca80a230fee0dcd04d903090a800a5e02b10fb20c320c13101f0ad0106308b904ca078f11c7053305b003f10c2b0bbf053701a8058a0c9b056b02b80d7c0fb80017007f06130f6c11c30f710d3c077b014803cd029c03f40f830a1b024f10e40c03008a0cbd0d6d04a8051105d302970b310ff30ebf01e9061f00c306880e3a004f0d1a0d4a059210a408f110e4015d0e1c10840be70a680c6207ad0f320cab0e910e0d047a02ce032e022f08770dc5044c0aef08100ba60ee8119a101502d30d4708551079088604480e5e064805ea04040cb10be011d30f3e113a0760090d07720f1c0aa9111701a908ef036301990ec90c62111002a303d30c9707c8086a07d0001e064b092f0bbc04a1021e09f90fde053d078c10a80da30f8b04920697108301eb02a4072311ee11430bf911d10e8f0fae00a70f4c10e105b009ea0e9f0ff800af10c6061102cc0e76042d027a01fe07cc0f4b07820baf0cf1
private def s761_f10 : Nat := unpackTree pSplits10 kSplits10 0x1220dd40acb044106930abb0d4c064604cc0e1b08d30a890f2d03a408680ad302d2016a08a101be0dcd05c202b10a6d11030a130f070845091611560b3d08b704b00639025a011400ca0c0c0da70ce2058805370524018308ec00db023d0ef601cf0abe040104b2058305c002da096308560b270e840c360401032a03eb0f7e051c0e3f05aa0ce30c540cf803b802620ccf0155052a07c0028309da0c2010bb0ebc0b4e0a18096008ef043e03d30ad505ae0b13113f0c5f118e0f9604a70be806db0b3a11dd0c31042d10c10ffd09d0004301790ff203c6080b00bf01720d8a07ef0d1e0b8f0c9c03630e3a08bf0f8004f00e6a0dbd07f10bac082e09070302072608080d3f028911b80ab0084d0d880b1502c40d6c00400bd20810042b031f0fa9024911cd01ec09180e93094b033e001902ef0d9406bf095205f80742001001910b0a07eb05cb04e8005f0e31103c0cdd033a0c8002de0f7b0f060380071d0cd0046e0c0808780305035711010cda004908350679066c027204100baa08b100491101076f0bad0f2709b610d80eef00dd0e900202108a05d90b260ec806bc11b2063a013d062a0de406a90a3f033e0b1d11c00f3b0ed602990e6c0c740dd5092f0d760f550f59040e071402d80cc60c330b7a0e6d029c04de0cb91153003304f7060c06ff11e90aae11e2109704ed04fb09f30c6908cc0cfe05180e650fa410b8032a02630c260dc70aaf01ce02c2019305d50b380e630c8f0c80096405e308fd0a0e0c4005f605e401bc026800380889118601ab108101c70fa60eab05dd0850088d061103e505fc03fb0648052e08120125033602ce0349092b0211110107c2047a0552101f086f0881003e066109c90e0206ff03470f8709380ad3088810fc0d3c0373098307640c5b11ec0d01028a06a80a1301b011260c970cc3112b02c101d711340a5a055104d6001607870031063705d608b10f690a31049703810e7a04a903a70ed309830b2c05bb09e705d40ddc0f5502f30b850b1a03f505700fa61004071d04250a5703d101b20b2507700e7102ef0e8e0f9f00350abc04bb08ad119a035909bd087c0cf30ca50d870dc90d8506f40cab0eb40de20a310b411015068f02b2050e0a120dd80ce608d811e311c207d70fb902e403e700d901ce0255001e020611820fe210a0026b00c60d46029006db08cd07c101ac0d4d0bd0037209fc086008af119206ac0d05032810200a3408ea082d0c7601b903b004f1062c063400ba10fe0e8207390e3c0a6200630d0f0fb60497115001f2040701dd00970c720e9e0e910e2a0e1409fe0a920a1308c50a0101a40bda03a0022d01f00b5110870b7406820eed0b3a0703101c091e04d200310a5803a30dd307920ee0102007611025000b000604f50c70057501e90e2302aa102100880e7f0f8c0acb04a202f50ef0006501c003120f8e0c9a07c00607011909c40cbf08ed0ee70ff0057106640a8500470b380ff50d1e0a8d0575096a0993110f0da50375072308780a1b07d60b8c047b0bc901f50f6709b40c0403c50e070d370031107300f007bd0f580611077e11970ab70e070179095207bf10100bef06fc0d0d05f5105b043b04250224098010f7062b0b170ead01971097049401470b39057406320ef90b3d02100dfc0d5909cf0bfb0a200394047311d0077b0fc4084e0094076e0318108c0c680274023507ea08cc030208900c12040504ab080a02dd0faf084d109f10ac0b1d04ef08650778048d0df70bbe02390cb1044b08830c070cc010ed014811cd0947039905f101250ef3046f0d6e0351067902ac038b003d0ef3096904c0021d09c10a750a73016610aa11130ead0a8e0e0f02f50884068e083902c8026608b702a90032072f10300702104f11c7012302990c7f068408fc04fe115f0949108c06d2102508850c3a1178019409921160104e086600700ed004fc0455001e0bf80b6802dd0c0205c20a2b06bd065d0b1810ca0a6108b4106308e608bb0bc80cdb1011103b0e300c41076a0c7e05fe09dd031d0a5403fd0a7508850ec7112307900be30d0310ce03530ede03fc0780036303280d5402d90e150fa604ab033809ba0b0d01b4115b0c6c04870a4d0a24028c095b
private def s761_f11 : Nat := unpackTree pSplits10 kSplits10 0x10230dc5048001b61052029b05a9115d0e5003e60a3c01700e3d0dd50f310b480f1e0f12041901cd0f680f7c11440b3106510ab9078d0af5092106770f57053208e70b4f0c34119b0cdd0d5e110205ca057d10d60ad801c70fbb0c0509d208d00ef7001810320fdc0709027903d10482037d0f61115d06751071059f016a076b0eff096c0d4107d40c4c09540d5c0beb00280d4110d20e2f07be043e01c207050cba08de0219082304df0d810c6001fe09220e0b097d0f79026109f105f800430652051901f400770d780a1b0ee70ee309a90b830fa000290284056a04fa05aa08ee0e5b0e890d8006f302830c3802b70b760b5c0989097009441117113000480c9f09ef0dd1008f019c0d780a4f00a601860e7102540c7b07d207e50f6d03e40a8b02a303540d1800500731043907c6039b103d05a20afe090201da0c640d2f0dfb112e063f0c440569039a08680f2508a00597015903820fbd05730ce00c3509c503ad04e708f40dd40c7f10c505c0052d04a70e240b7502981022109110af093209e3089b091c083e03c70ded0c3710b105ad0a8c0c5906060f3f007708b60083105807cc0ee700be000b119709c00fb40f370fbb0c970c8903d60a630b420637054f04910e5200b602e8044d036f096b096a0c460668001a07fe027e058101100736088e10760f9e075f08d80e4901a7104607a20e5a097600c10651007404ba11a60677040b0a010fcb0f290c750b2c01d006f508750b7f10c1072906a1019001970a5111e4036e0b7e06240a1009b903b50ace04eb0d35029205790e7c078903eb024e01140973054901e0039d0da200c811b1038b058c06d20de00814061e0d63090c0eb50cce05bd01510e9f08ee0d3d0b11088e02250f940e8a0e9c115d0a50073f071807bf098402cf09380d0f05b400610c4b085f0a6d0b5e0ae906c80c200bfa0963057c0ad8107a07bd06e8026310250b6c00c2036100a310520e7105f3112a0b1b0f460b630587004e01ac0f060f0e00de04790afd0da507120e650a7b07ec0e0c06ee02eb0b2110b703c01167022e0cd7035b0a2b02ec0e5111ed10e907d1070b01ab117f0398064b055e11030a1f08ef1168038604b0061c028c04f70c1011600a00077702cd089d062d0cec0fb6081410f3084602060038098f024b02400a9b04db025d07f30a7605460dba051c02910e990de103c8036402dc08811193102d078e11730ecb056d004d084f09fc025b0bf3062c0ffe00d90e490dea0e62005b0d2b0a880bf8062105fe0cdb0bb203c809bc03790562066d0a1706d905dc0063058c000b0cd7073407e5102a012a019e0b1602e702750cca0c170bda0c6407ee0cd40003040901340cd2006d07b901570ea70ac4059209630625067c01970c950b2108d80af003d511b610f5044703eb0ad301ea0d510fdc008c11ad01f6078508bc0ad60e2a0ba40e0d0d350a1711d504aa01a30fed010a016b0a190c9f00ef0d2f103d091d0298034f02300a4303af05e70bb40a040bc70ae5085e097a109e0e1901bc055803db09120b7a051b10830d72065804ae022510870ef80c5a0fab03f60b8d025710810241006f06dc07180d2d0fd30fa70bc50bcb0e8910c10cc502f60e570890117606a90b7500ad0cd406480c290cdd07a50ef111590d9b0e2f0e8a07d10d1e11e40bf2062d01a00cf807ae05200f7800f002530d6505b107951112113b0c080676074a0eef105604e102130ca808400c92068703a504260f0c0f32020911620e310eeb06dd03a406400acd02ef05df082003ea0e7311b011c010e80a9511da067e0cba0a3d0e77094b000900840ab211260ac90fc905810c9c0224053604cb0df509b10960003207070dd10f4f038e0a69048e078011d40f2b05f40c0b0d6007550a31007d0d5d0baa0d5f0a4b11660ed811430c3c11ce0ccd0e50054a0f3b028410d9112d008e086d0978062a0bcd06d70714106c04a5111d0e46072102180e14106902e806ab060c00c40dda082d10d90b25048b119a08d0015f06020646116511b800920591073f0261013111d40c700d5504cb0fdc09610517045f0f610f4c114b0f6003db0b7b101f0b1f0e930d7300c60260043c0b6b085f076b01a103d20cfd
private def s761_f22 : Nat := unpackTree pSplits10 kSplits10 0xfc307430eaf0a591088071c10bc00a30ed7088e0632110f11e8011903ee0836088f11ae0daa042c028200f9016606e000a00cdb0b51106f11d50115049508cb0093100706870da70e38024e103a09db0c3f1120068c078201b6052c09770c7c0a3b0eec049a070d065702a80dc801ac0d640baa053b0431115c09d6111e014c0f740ad8052307490ba5049b01c50a75117a06d4099d02a80795087b0d030188043507b0117c04100e9e0eef0f1101ad04c50b440f07112502b3118808e70ba405710251077e0c9a077b073204b0092d07b701e50c9d11620941097711b501010a7e02cf104f091f0eab001d08ca09a500180ba5116306240ff608f7079703550e5a0ce606cf0d8002c30d36029e102c0df90e2106f102aa057708e008f102f90a73094904460db30335078a0d7101a80f320a7d0cba0b9d0df0104c0fdf0ce70b6f08a40f570672046b092f0fd9077b0a7a065c0ae8073c00e611360d4301c11030000907650e00099b0b36035c05650f9b11750e890e5309d1015a085d09600db30d7509a600e0110a09dd031009f608e8115b0e1b050510ee07f10ff10a60004105c600410649081b0c9808b511780f3d0f04065b077d105600e009a506eb000c0cbe049b0474060e04ad030d109a0b2100e50ca301ef11140ce10dde01600573105b000b0f43113c053c07110a11006000af0913027711e400a1008e07b70f7501f903210f9d0e8001da0b1a103a04c70f16112d0f7508780b510b8705770aef10010ece0a1c07530d1e0d8b0a010010094609f3062a10140e9a0d7f106201ad0af410ab0a0711bc06a80c120d2509f106f30b51063b00e20ac10410054c02ea040a0e040ec80fe105d8047b09470e3701d203f1071209400ac70f7e0eda028f033f043f0b6f01ff0476118c069a046710cc08ba02be01b90eca0fa006190472041e0a7a0eda09e6088e0dad086e06eb04e1027510e3093a0b73095001ca006108bf112108150028082f04000c9009ed021103d5022910350c32076a031205b405fb0f5a0d9b1153019810c308840ff7107e0b2b0ab809920877084900a1042201260b6b028f00120e66088c11ae0c9f07810c840d8a0c9b012a03b709f708910cc20dd50db90f83107b098f0d53096a0e900632037800b80ecf063b0923030a0e560c600dd10a130741031d013907a611b30a6a09f60d090068030f0ea006210c8b113403810da90d660140066b0dfb07a50f41110108ef00fb119b07c00e7108720bbb03a807f80f7505c30934115002460ad80dc00d4e042e0173035f0cf00a6403a80b1b11ce074c09b1111c1114030611be0bdc116607cf07b10e811195019c005f043b0eac09cc114400b70bab04fc008e049d06d0017b044c01b7008607c70ed711cd001602da094310b307d3044407ce09560a70068701aa1173048d0fa107240b200e18057108a6096011240cf009dd06e81033104c010f0f1d02f3019d03320e2b0ee010a80889045c0c9e0cef057709310c7109730caa114f009110980bf30b5f0a370403093b05bd014d09d004b5006b031001e90e920a170a190f730e1909a50a5108e10f4101bb0d9708730f0e019c02df09bc04fc046a02a009d602a1079a09fc10de09e00e2d0a11020904fc0c89065109f2110c05ef013d0581041b041b0736080004b50dde0dd005ba074700020afd008d04ac029b091500e9007c114b02f909db039c0d25063906c10e7700f70ddf024f07df035d0ac90b8410d200ac021608af0eec0fa7048e08ba09ec0fad0ab7048d07fc02a2032001f205a202db006005c004a904490a310c5a00c003d90345106c0a3203d80e1d0879019010c804da0cd60d1a08170d13020f084107c00def0a6709b00b9405950b7003510f720daa0b38010205080475026c02a2034f047305d40b44070709e403930c830aae0fb00fc001540ccc05bc0ad10a9b0e19084004dc0139107406ed03d801b00e6c07380dbf0d9f01a8080403c802cb10e50ee211dc0d5a0981007d07ea06e108eb0c070c3f09cb1168099910df062e0b02111f02e70a5d0e82016a0e6d0b070c220cbc0a0f03150e8202c80aad056c02780d0300040f16112a02c20d2f06b1105d0b53077a0d3111d20590
private def s761_f23 : Nat := unpackTree pSplits10 kSplits10 0x3fe0b720a080f6002ce012005e60f0f04f301a607ef09ca0c8d10d008d50d3f077f102f03690426072402690c930e420ac207a2094e03cc04390c8a079f02fc083f0988071e0b5e0c9e09aa0d630f2d0a970b560ae710da06b6052608af0f6000c901750ef502bc0e1a0bdb102611390b3e0b8e048f0d880b450f8101301036104404e106680b60080e009a058104320f9807560bd10bdd08640ab800ce0f6f00bd0973020002ab058f05520e530c37068f114606ea08c30b341022062b11a104bf0ae70a910a93119203830ba20f8903cd096700a10c3e0c850a4b09d9088e08f8118e0c810c7a100105810c8c0b2600130f490dc4038b0bd7053d031a064c06a808fb0f860caa02f807dc002e02740edc04e1056011ce0e8f0bad0dbc06af079010ea03cb0f850fd1089f00d303e306400274057a07010da7039507d20a3e01da0dff0dc80b1a0806112e05ec0d4106f4002502190fb90fd008560f840e6c019209ae0ae50d2d004a0b7f0b36028d10950a63076306a70fb00e7f0d2a116111e708f7091509c00c7805a4060005010cdc0477007906e00e76063201330e27087a0c6a070908df02d7030f0c5c0d02087100d502ae10bd00b109f70c9711e800c90918050e0ef1118704180bcc0b3502f00dcb056d02d211c20be603f1115e049201240cc400950a690d170361094701be06980a9d076e03d90576030e112f059205730bba0a7005330a6111790f08043c088202250bf80bc507ba0fc2045508b507a707c20972057c10d504550f5c05060a4106440e9c0a3b06060ea40c1a00e0107b0e770cc00b8807010af1037306ea112d08f1092b10720dfc10031109073907f80e8911330dbb075b086e0d8f01cf09a20fe209f207f609a31159089100780234013804cd029a0bf70cc70d3f00ea09730b980b2405790ecb020503e80dbf11a00bd900b604c50bf30a0a020408c003ec11650674107c0b6a089304d30885040d092708d1043308bb0de004e209eb0e99017e0e900cfb0b5a072b09e9109d023b046a0f4e04bc02dc037a0fc6024600510f3506ec11770f5900200a4c07b21031055d0dc31108008001cb0f96094400080d470f9510d611300f0b012c0bb1108601ca07790879051f1072040804140d86083c00660729031b0dec07de100900ce04950b250e2e02c70258065d086d05000f14037c110800fb0e48016802da060e0563050c04cd064c116c0ae1035c03360abb08200c4903d501ae02180611085305b406ea041601fd076b0dbd0f45099008920e40015610de0f3c08cd055700b405bc0f79006e0f4d08b0027c0eb407d500310ed0002d0ca80104096a111f06450af506d00d620679038f0f06024b0f0f0fe907bf107f11c800860770078d03b4048f0f5f071b05a50e2a02950f2806e91003023a06a708990c9d07630de810350ee40a400696060703aa029f0d340c44044006b611400e2c0bf900ae101e0dfe019d04390e7b08e10d4e0818072c0d400b16041511eb08640978044a055905d8042c050b04a50c2a00640ec7012003d007ff065901e200fa0acb01b909810b73025b0b35105109f70e28005b0df9060708ed07810338035c07da09d103bd087d033e0aa80c86117208170fff110c0f670ffa0b800e730b300bf2011206041128027907380851112b0ee30ec801d30ff10ccd070204a703db0f0800eb0805007b0b7d06f1055b0d510574095a08d411a70ec40a9c0ccf04b80108008108ca08c00b200c0c007801560df208a700c60c31080c003d01aa0a020a6610b40dc403da08c10de30ba9115304d900200c3d08fc0b61012f010101a7038d0ac00a6011d40a5610040c4010790bd00fb2111e0af70da2093f0130038d104c07c303b400e80beb10b0053100b107d2000908c60dde0eed0f6c00c00428047807f303260f93013f0b740ad50a6c06370ef30918097e06b403ef0851058b108b0f4606920c1b096010d9071f0148030805840d14108c1098040701e703d107a311cf0fd608190e5603ee09e308ce007011761153050501210526072a09140ed004ac06190829002e07db0f8f104b080e04730eba0e760f9e0e0f002f0a8a05190434076d0d1904a80f800907078f066f04c00e6b
private def s761_f46 : Nat := unpackTree pSplits10 kSplits10 0x10bc045703cc04830c2b116f0efd086c077b0b09063d011b01d6052406d511690abd000d03e101910a3407c30cf409b10d7e05e90ca400a302560a5b10e00dab06a00f9c05e50f500711088e03b70845050d0c5a055007f70db711ca11a20a3d0b280e5500700108086211a9056b09300d6f011f0b1c108a07af08f00e4a083a074706b008d40165101c0aef00260ab4066c0dc707d60db900a6094c0c87066d059205650d600b9b031b03e209d800ee0e6d0f90021c04d50a301192038d0e820de7013f08c1076a05ba007908ea03c9116c0f960d8107a205050677072b10710e44073f092a036c03630e1611b60acb0ec002940f5a00e110e20fd50ae70d1c09d2099a01ae097f06760c7307871115020900790d9b0d8c04be10600bfc0f4c11d102c70d0301a90fc608e9047a07df0ea7037c0248053510bd04e31008019805530a2d089a07b611d60e1909360e72015d08aa01430c6f04d611bf0ee303ce0c9e04390bd30ab90273052c0af50d18089a061e054b1198005302b001c00d9a00870d9f05640e740a62117409aa092d08370b9e10eb06280c110f43051907cf077506c7020f02d706b70e99051b0a990e2706a3029504260b920b8705dc0cce04e70597068f07b7079b03fc071e0301116f05ca0929073803e40cf102bc074601c30c6e110003ed0c06007805e507360d6607b3012d10940dc003210b570e0c02f00be308f410e21048076111640ba302530aec10a2075701a80f090e970e8f0553065009820f9b09600adc0a590209089805c503330c2101c10e9b0f23105f0cb800a305420c5e11b60f1a0bf009380d100bd30b5a0cde0b930a8b067b0d88088b0d680a200b2a053106830ca700d305200fee0a76034601a50c3e04ce00240cb0043101aa0dc904820a0c02611178062c075c0cdc0f3410a003d90588080809c307cd0c1301b603300c9c0fa6040207fd050d00de0b6f0eaa039c06a30a8a0ac80ca608a90bfa0f51033201b20db709070bb40e22116e06c108ca0c870b29084c09530d0104e5022b066605ee0acb0b010b8f0a23011e08c00d3b0c890f53035b071c079d0b61056811e00f8a0cbb017300e71131056706320f3902d70adb083105830ef4075700dd052304b90a25023811461120037e0f35109a05291180055a0de7023d09d5079f069900b400ce01350f740a9203e4096a109f0fec07890cea11e50af109a306a805a60e3a0c52109100620cd6076a01c20d981162099f0e9f0f48043d0ad4094e07a10abf09ca09050cec035d0fb60e820cb3007f012d0bc10d5e01c70732007903bf085f0af210e40dfc028d06370a84014d088109260cca0aa406391043081310b405a410710d7909cb09f801260f7d0a1b0ca408bb10830ba60f0108bd11e60367059b01180c3a09fe0cbd08ec0859047807fa018d048c03e50a7c003b0dff1119071c0c5e0c5809f811480140028105700258013a062a005901a605960e6c09ab091704910f550f5d028c0e0b057604200e89043d08dd02af0279096805fb0caf0c6f017d00830a280b8d11d501c811190933112710a506ab119300240ffb0da5111300cd03070de00b3b055f0bde07b911670257097d04c1072e0bb10fff0e6a00e8092d01b902b5058f106f0a1b05cf110103bf091f0e6d0cc006e1070c039310c50dfa116d096c02190281060e009d0e0c113f05760765083f1052068c10bc06b9107911d4107e06a308150972059002bb0ee50c8209eb093f0524017f06580c40110206450e3204c1010e033b01d702de09e90ed609f410e80b5c076a11770d0f0b860630042e0a720d3a0b4d090509b70eb908af0d3c04500e820eee097a0aee06b4015c0c61010f08b81032017f03220be80b5b0b0c07ea032a0daf006802b101160d160a6308710b50067d06b7087808f4046a0ff6074b0784075200190e0209ab011810c2113608f0051e06350f450b22074e01d708930c701026101c00ce08c20adb01de0692063305330e8102f706b5082006320d05062902280b8e10fb04060f0002bf00bd05f7015b044511ac0d730e780b32018c0cb711a10b7a070b0d3a01a410f304830c01055b0ba0117602ee09e911780ae90f9b06651046107a074c0ad0
private def s761_f47 : Nat := unpackTree pSplits10 kSplits10 0x11cc00d209e2014b01e60640050a0e3e0be80ca6052e0a14111d0ecd0c87061a0d000c690c5b0cb905b201030b3b10d00f200f3b0805076d098d08901099063a02c60bed04060f3b0239110204e907e7110f02fe0fa60e9d096b03f7077405b90aec06a60db110db0b5106820bbf09f9000b0597048c032207db041305860a1b0ff1060f05ab01e801e3051c0b96027102af058f1192099e0e1e04e2113a05a403e70f2402920b47042304e907c0102c0475008302dd11400f6e0723013e05dc021210960c670d88036404a010ec11da007b0fa50fb51162082b0860086c092d10bd06e40f9502b4032a06c00a530aca06f50bd9109b11910e7402dd07410fcf11bd03871146049d0bed0a06004200130d65100503d905320b0007ad085c0896048d0f450dd50a840a35006c0aae07210387119a115d045005f4105a008f08640113095708d3095103e004360b3802dc0a0e079407c908320d4210740aad0c270a27051d0eca076e0b86079702b90575096f10b30cfb0ee109e30fec0ead0ff10ef504a1068e0120006a0b72027b093603860eca06fa0cc1015808460afc078105e403e50fcc0ecf026506d90b22010f10ed0db50069107008f8106f0d650f5605dc07ff0d200e6a10690aa210fa03e110140c0706b711db110c102e00d304f205bd03d511c30de210ac0b6d033a097e0b560b9902c8105e0a0907ff08e8034a068e000c0bd405490275000a052d0d9b09cd06c303b4041800110b500b8004a408d211120a1c0cbe0d1002ab0a790cc804b7024e0efc105c0e6a1174073e05920a4a0db30c0d10b411750fa40656077c0d900acb051c1121021c10d00f2705cb02ef028b099007ed0d3a101106de044e0b700bd806570d52004e07030afa03dd0c120b280e0e0ce20cb00ce70d3a0c720a0907e408e906970bc20e660ec4063c08e60f46027a07ae11a1046a0be4012f10a4025b069d0aa10f710307041e07540bc209e511a108a9021f07e20d050e4301530e70078f00930a42023e047e08f50d8a1062040008ab042f03760f0f066d0138022f0e3f081c116001a002bf097e033f004c1010025e024f0e5e003a0d3f01c70394001c098106ac06640ab910e50252076c0bc40f7307c402130573017b11330da3097907910bde11e2000d0861077b068211770d9c111903c202f5114e012810f50eba018304ff0790055310b200b302580aa60de6041d005a0e3200cc024f10e608d207140fec088c0d40043c009c10e1087a07eb0c2807b203bd03e310db021c00de013200ab04870fc0107203f2043a00af10e609c00a600b770d2c11a60f580634031f087803fd0b3a0cc60fb1015a056f0601072d0bcc06cd00e80a0e080b082c0a6a112402b811850dc707a102380b78069b09cd056d07b70ba110db06520e3009030cb50d710842101905670ff60a5704a401f206d60034019a0a7e05730b2a019908d009f70fa003430ae60a4505f5003c00df03b803ac01a30aa8096503e600e4095b0da00857052102df01fd060e10ad11e40bd911830c1d04b300d20b800f310f6607cc0438087f01c1063a0475012906e906f80d06025202e005ab04a106ab018f0424021e104a01bf0aac10b10a030faa1074055806e21121000f028304d00f01075e08dd04e309f502250a210a9e07fd0d620c5a014508c0051810cd0ebb0c530ff70b590f0a033b07c804ee07520d6f0dbc0d6803eb05f702d0002c097f0e5b0b120de60c2f00ec0735050811cf0d600ea4062801220346083501f4008d0a8c03d707ce077e08ad08830b6f01c000d90c3105af0f6407c9099609dd103c0549027a0bd2059a0e06112f113a00550b97066b04b9082807320a2e0e5d0b620d1d0b2e0c740a900c420ec004190995085803a4050a0bf5095402c30855099f0764093f018b07590b980486107301210c54045700210b1b10f2073909aa0bd30a5d0416093410de0923087c1043052e0b9f04601086027b048200dd06a803d70c6c01ef033d00aa01ac0ac60aae00c710ff006d08e30d90056e047e096d112211990d430728032209e40597057e04130165035107060c9f05a4051500f70e3303d90b620f4a113702030016052b0b0d04fb0ab6042106e80aee
private def s761_f94 : Nat := unpackTree pSplits10 kSplits10 0xfae065601d1098509580611094d00350a430324094b116c0da407770cee034e0e4510df08bb03c503a203eb0c450fe711e60aa7105c0aa80af20f2100cf062304a5010e088d006c0ff6046a0d260e2b04cb090510130c8b0ee111cd049b022b0f6500cd0de308430f9600c2014b018504c80c580dd60d490bfc0d4204a80bbb0d2e0a550a7a0c5b07fe0a9a02d40b50036d07f1097702cd0f4b0c67108300ac0bf705880df502fb094f03280975116f02750d89102307a3013e05300c4506dd0b1c0770015b10c60c770ec00a980eb30c86059c018104aa04570fa70dd1102d01b005c6041001630e160df00768028602b307b40e4203c30357067c012603a610ab034803cc115b0dc00f840e37004509a10cfb107e10770fb50f4c0d17051a093c08660f7d0f4c084909e20c0102c6000b109611e90aa407e1052102c601d405010e2c0f1d042508960dd10d47081201f80ab50543085601f701b804df112b045f04a608bf107b0f3108be0bf3083103cf10b6113207af0a1f03c10bc20ca30c5202a2104b10b50f9c09070e3e112304ba09d7114500120e3e11ba0fd206f80e5704f403cf02bc09dc1064068c0491057b0ccc06c30388014c08590af003a10a7e0a4708410c5a075d07e6087e065a09cb062311010aed00870a7f0a9604de01a003700af6019306140bab05f00bf30963102905e007700c7f0f2a09880cdc0bd210d60c1805af08d20e3f03070f57024808b208de10f007a0049b11a805820c640b5d02cc096c09ba05920b670de300a300c20f9f0fd004bf0e83017907b90ae4015207800b16087411ad0e900af2082e0a2310db0b8d05ca0bee04b60e8400a70ab108e906880534077f06b50d060c8700d70c3308ba0d0601e600820c57111f03dd032f0e810446002100da0f6d0ded0cf20f3e017c0c4908660a8000950be311a20300066c05b30c6905c906e10ad80289034700c80fa803570b3e032302160252038e11470b770f26107105e40e230205034500ed0e63091902ba054307f008d8092d099507010048026a0dda08d40ad806d9028d03a0111d0815036b0883071302cc10c7015b1114037010100d0703210e120c5603360340025e0b24034903df09580d8f0d990981022407f505c101bd0e950feb0f690cb806cc098d0e6f094910c70817031b0468047a02de0de410b108ab065a0594022105c6068e0fb303de0e6a117b0a0c0b9c003b0f5409f1074910c20d4604dd04440ec503b607ff0e56026e021e0e3f04b8082b062402bb117c115b0c2a0977052d05cc0eca0c6308a102c00f941122111d0e3a0260056006ed0e3c08d80b121094118f064c044f08dc02df095302dc064a09b6074d04770bdd111e045c07900c8e029a0e000a6509ed0cd701e6015c0a27046f00eb116009980de900950c8501ab026c0073079c0d6d03d400f910ce0a3b086e07ee0ae9071808b00a49016b040202d801830bc7108009d710b704610cfc02190896072607af05730d5100240d2a03580edf07d102891010005e0e2f0d2d03110bca0e830f2c110501d805300ca0030110630f940a960c28015908800ba60f9606c606a5027210f90404050f02e70c0507ea0d4f0a060ce0043e083010a502ed002e0d2b0b4d05dc113008730ed905ab0551118d0040110e0cdf024f0cc70d8b0832043b10740a22020104ad11ce0cac07d80ec508be0a010188027411ec0ffa08df06c50f5c0e2302850f0e0d9c04980a440ad3078401f30ed511a611750a370ad6113301a7059d0d8603a00f450c5000f7013109760e4f047609ec0f3e04ea024b06900998103c09d601df0a8e0ccf007b085c071507ee10f111dc0c6702c008ea07dd0fe00a360cf302f903af0d720a470e680da5098f0df208f202f90e4b04b9104b0b590e7106650c760b8d0415040d0d4a0056110b00110a6302850dc00a1b0cdb0fed06240c0c03d00937032d11ba02310b180f5008c90ab2029100e10ace0efb09e0028f07b402ba060d11770cd7111b0de2083f0a9d0a580c8507f511000759005f0a2f055308e30dfb0946003d07e90d8f000b0e4707ba10fc070a047f07af10b7096301d50c26049102a5078f03790a170fba0244087f023203af08d90fb5
private def s761_f95 : Nat := unpackTree pSplits10 kSplits10 0x9e30ae5083a075310a0035304e6072002260cda027903ee05c4116609700e9d0ac202b1013911950d62116d0f78101f10be0daf03320bdf03480b0804990d6a0941031906c3039905990e4d0a7f0547088e1163102308a60ba60f3106ab048209cb0276027303f60efc071508f6031d065f054301bc0d360e0b0c04115d0f4d10fc062f10110e1e035d0eab0f380a2700a40501055d1163048c0ad60a390185065500660f10042c08e104b201c10fe004230b260518045a07ed00060bf610210ba810b404dc0b320b2f0fbe0cc90cef09120eac0e67001c025c0e2a04cc099a01e401ae0cf90afd069a11690b2202db00d505f60461047f08951145039a08d705eb035d068a112d0f1e082c0e630b450e8d0a2b0fde0a50017810e50b7b0ae0011b0f3d0f8d0882015f0a320be5067209080a6e0e410e890dab0d550ca00bb60c8104060e9a07be0b8a0ee8075e01250b7a0a0410ac09cc0d0b08940814010e0fe307870c020d460d4b10cb02ef098d0f81092b0ec10a9104031173008d107103a90c28098e014701dd004808d301e107cc084d0f72014811d10bf70bbb1042030708fc0b940e5d0e0508cc0b6703e0000708d70e41114401d30d8910a50b7a03700ea204080e75005e0348091706fc11c8091e0b0e07340c0600a60210080b10a2091206b403a400c10fe903440c6104140e6907160af101ea0a40076f08840d3e009009e20b140b780110045e11b30a360ae20e6204b6090f08d60d56098e033406ea08f8036201790f230e780ccd06590335055708230955019311550486051e011d07cc1134006f0044051403800f1b08cb09980e3001f804360d7104a50e7b005a055d007905560ba210800e520f6002010fcd041c00d202ff05230ce70e62012b002408ad0b8610d309b60a3511c9051309f5069e116b019f097100bb01cf0d2d0bbb11110e2902cb06f510330f8e0b2c0b220f380d2f00a3042e0eef09bf08690a750f2304ab10c302c0010d0f32103a07350fa5076a0c18108f0af60884037210ee005e08f10ee9018a018f002f0bb4082b0b1210a502a7040e0f040045040f0e900d8e06c904370c41088502ca039502610eae03c9108c10a80b66086c0b370c79048b083e0fdf0e8705fe0adb0b2310820c8c0ede0f6b05bc0df1001f10cc07300df400eb01da017c11d20ff80e350f3c0d0f0741119510560c0d04890ca500b20f3d0fe2023601da0c35077f030e01db0895024808d10ae303b2050210ab11df0f7405250c360c8d0ec10661031c0c10074709d1110b07d21047109f039a0c5603b20a2710960180093308010b5d0f3e03c8024604180f1e0515032904b203f00bca0e0d03dc0209034b0a9c04b9009802fc002c01a806aa026b052803ea07f002ac06950e3e019506fa0ac4099b04c20266026e08ea0a7f0afc104001df07cd073009880eee01cb0bba00fc02f40dfe04fa0c770bf604870a52073c07c0050804dd0f6f04430bd20b9b0b01117301b00d3703ad00ad0a780ef80ee304e60f77018b0ffc10e5059e091b06d511d204310dda001a097c018105ee109f03fd0c0d01da09af00da00cb04ae011605770025047a048401ee01270b2f074603f201d9081807f5109f011500e402ae0ff309110889093b02c80dbd1048090a00aa11b8042d08720d180cad00f90f1a026f0f8e043c031a07d407de06d90af40bc81046038f021c03320a6505b901c5046b042402b900ae069c0aea00d20c3a0193089d08000382071f05db06cc0bcd0eb90f860465103307dc04420d67036f09030c880d720fcd116d0db00bc8019807310ab8081302b701e00ff80bd708090dde081206fd09580d7e0af209410370012c03b910bd0f1009cf10da03ec0c88076504a50f5d060a06d7050405a50f000c8e0604027401a0008c053a0a6d0bba05d1006f049a0a2d02370a9807fa0444086305fc03fc091e065f08b801b411e707c01155079011380ffc037000e00fa20c2b04dd009b0de8052507660d2000850d36085b042f10c30b6509e50dbd0a6d00a50e940d1200971095032b0fc209640b0c02bb00380289099907df06e004750bdb03bf011e09a60819061f118003cd039e0b1904ac068407ae0f75100002ce
private def s761_f190 : Nat := unpackTree pSplits10 kSplits10 0xcf108d064010c811c6092401e1103105300b2a016902f60e64086106f4088a11320c320415045d0bb200b50bb2113a094e040701f3004d05500c510b530f4a0dbc0b7d0cef01db09760dd0062e06b608b70dcf0f5401400c2f007807c6014407070ffd04110c590e19022e016d0fa010460891080f08c90f490913000d10a207810df407e8072f08a60ae8081a09370430099f06330b4910550b4f00a00a88059103320a60068e106b0053018f03060947039605570a7a079803001109034a107c040a0f940ce10fe6106705ce0f9008a108000d9b001a10400c1f09e902e2105f038a046a084505cf056807050799059a03220ce2042f05f400b1021d09c20172056406921041027b040c03380990049f018807320f5d0107065808ff0c8308bf04310b5811c50acf0291009f03b1006b0dbd11da03450a48058c08880f5f0ef5075e108109ff06960abc0e34099706c10572033609500b6a08c2073411df0f360b10067507820f31080a0f8509bf049411071084084802aa074607f60ca60b7d0c8f1093044605bd05f3013c0a180c240cca024c02730cb8012c003809210a4b0c080e45046809300f530a4c0d2207f5004f0c40000e093101670ad7108f06f0022708fe0d6e0b2d0afd0dc00cc602060571086206290ba302700218019a058406b311d0092c0ded112c0411051501800efe00c6075409a30b9d118108d70bfd05f80e1d0e761003037c05c50b1503c10558004610d000b10d9303b80c730990083e113b0110016d0a8208c708aa007c097711e50e660f9a01290ef7061905ef045f0e9e002b05b60dac07a606f80fec0842115a06c10a0911c8077605e8040802960eeb030a0f8a04f70902102f04a70f8403690e020a400ab707e304530ad010bb0e1a0da20fc60a8207ec0b490b8a10520aa20d1c01400f9d0fa800090312100108ed07c00d0b081405c1074f004602c107ff01f5091e037b01db09a3094904bf096909a502d3023c092908bc100f035b04690a550e5603c300ea0d000c380f3f04990f0d112e0998071706f30427117e0cd505cd0f5604311001115511a403d6019d07500029040902860aed10a6113d09230aa611860f3b0307001b09c90236023c017c08f80378114d0bcc06c8064208060cd50b34084106d7008008e904de071602a00ec1000a04d10b80106a0bb508110ab1109e001702c30e6a0b100e1a069509fb053f10650673117d03a90bc50ff30c5a01020a4a045908590afc020006bb0ad20a87042a065e0ed410480a0e027d0b940d0901060e81059501c5021310e70533022404200c4e0451055f0d16039f04af02f506cc004d06f401e40c660b4101be05310e650b49088c0a420f720f2505b60c0c101f031f0cae0ecc031b0bc30e0500ee114d0e430c800f360da20cdf07a202ee0a250a44115a0ffa104d10770c240cf10b4d0f5f021f0f3b043e0bc310bd0182016e0a4f03740ad101e91125036302c50cc20c1a0701041a0e1903d908340a5f099d055e003c0dca02010f3e09e106ee0f5b08300402117f0dd3087606990597069b00710cc10e5b010b0e091026053c09ff05060a2f071811a506a80b240b7a05e2076306f911da11730ecc013a0eb403ce094a065d06920ae2102c07d007a30d990bdc00d80ff5070d00380ca60f2c0f100fe205a50359038900b503de0f18046a05b0056311dd0b8e10570a860937072b0a8100bc01020d3702e0050b0d17046d06a21078075c08800f670c4e0382097b111e04b610fb05eb0a1e018808bf11560a760914015b057702d206ee0f26075c06c80de110de074a07f30602030e10f805680f58076408cf0516118a0f4303510ff4096d099809fc0e2c013800820ac2027c002801fd08e4029c0fae0b7803ea028f0de5092201890f4109d90e540fa30e7b0613077502070ab5088304dd01270d8506b40c4910ac011c0cb10e05106003d80ac40ec30a990a6502ee095811c903640fe008b611301117009103ac071b00310c760301027504f30a7806a70258021307c4020d0d33012f07cc033d07f8052504760e6b0bf00d800b1c034806ce0ad510ce03aa0e6b0c960fc703410afb0e6a046800fc0a9809cc11ce0d7811ee0c19106c079b
private def s761_f380 : Nat := unpackTree pSplits10 kSplits10 0xfe802e8015a0f4c114e112d09eb0090064e012310ac025205ed03600fc00b630d2c0497055b0b61059e0852094c0c1d0362084f0a900a2603fa0ea20b0d00f7011b101e01850547080b00000f5111890bd10a14037c09b8026c106d0fb103cb1108000901de11b006960a2c082e065a0c36089e05de0378108d0d75056908d20b030e0900330aa601cf04a80a250e0e05c504130e380e24039d0b3702260e7608820e7e0c450ff90fb60b6306be04df10d60664042106bd01f20bb402f505da078d0f0e10140c40098b0e7e08300d860c660aef0fc2056a11bd02bb05ba10b80904008506bb080c086a0fc7070a0f4d105e0ccf0692072407cf06c7070e11cc11a904f30748011f0f140e19072a0355001b0b810f2a11df09f7008f08a2067207610bad0c7a08a80491092a048d0cd904050c9b00ff0f3408a70401021010a30bd706ac0dcf078c1142005f0e570f9e09c409ad02ff0afc0c380dbf00b80b7509330dde11cb102d0a830c9d03c8020804ad004d07fe0cdf08b005c0051b09980cdf008303700d3e02f8104501b311b802d1098a05350c420fab049d04b2019d05c7081402990c760869072c010d096b0bc50b70054c10900eee100c0a3400540af80e3a082707100b2c105f04960b580356098210b20acb0e17072009e6022a088c06110e43022e0b7807640c7101731081081402e3075008d70bde0f66012500e10a26086c010a0fbe04bf06a303440eb807570779097c009f014601f80489045c026d00fc0833032f008205d706b80f92007c105d08bf0f5108de0ffe088d09470fd405ab0c1e03db10960fa904b902dc071705540e0b069b02e706410a7b11e60518000409bc0a9a030a0ad70f4f0f2a0f310a7305d407ea0cb502b107ff06d70c1d0142096104e40a5e11c6029608ef092800600b7800a610bb05a605cc10c00a2109a705e9103407dd020905c7038e0ba3111a0b510dcd11d0033d04cd0ebf0f351188001d0c100ae9087407fd0dbd10860cf607870548096c0aad02c803200dba0be90ea701e10aeb109800c80e7c05610afd10da010e117d0d8c100c0aaf0e0d030e0b430b36102e0c110a26039d010f020408820cb401d00665065b01c9096c059f03e31063093f04d910d2067c0e0b077305800eca03820e5c056008a00c5f035809f80563005c0659097e1112027a0cea092002f000d20769043911a1074a009e030711a90b18040e0f660e5e0093035a09100587022f0295118c0f990f9f0fbb0fa50d0b044b0e1a046903720d230a1b100b03ac0f5f01c211980dae0d5e0c3005f60be0085e0e8b10630b2209520b3909190f8010fa040a0ea71145039507840a8208791045054204b30d9611770a71017a091e102510f80a750c93089201410f670018096f0fd908080f6f108f0c2f11a00ca000fb07450e6e08610b24110602810f8e01660cb410010488048803c30588095c0d0407d60c6f045f032a115705590537070c00b5024a0c5e0cee11e00e33005308f809a3025e09d403280ca80cab0cc50496027f0b4d03f404920df808f4007600cf02e308210bb0024409ff0c2a02720d0210c60e6107bc0fbd0fd603ad010303c30044075d0cf1089f0018111c116a0d390aac066a02ee01d4078e036809440402005709fc03d0019a0b30072408dd05ad10df083405500e470b2107970f970cbb0d65082f01b510790d6f070f0ee20c3a0194046406e30ce1015e03610b3b01270ef6055505420c990cba0bb40ee51034051d062a10d500a8023a07c308bf0c8b0dcc05680b210fec10680f8e0601002200ac109f037a0e030d9306a30de20a9807c8015f01e9047c0d910e610d170b5e01bf0d8508d911480cf802ca091f0b130cd4024909a705070df406e7032b07e40e9109f9089310ec0391062b07e1009b02fa02c9085a0d10044b022e0fc509ff0d2205a107460e2f094109420e2601d501e50f0e096f0a120c14005705ea0cab04ac11d00eb9017a0cbf02cf0ebc0a6b08fe0b85112900080e150f2402040a96022d0a6b0f770461022b073106dd10c70d0c0f0908ad05370f5c11440dbc07371060039e0b4e08ee01fe011805ff063809c90493036f09cf08e807c209ea0a4b10f90bce1194
private def s761_f760 : Nat := unpackTree pSplits10 kSplits10 0x35e043a0010114e07730b59014301e01100084611a001fc027307dc0f1108ad05bb01be02a503a709340a831066079a01f8016d0a920f520a0d099a05070d4d0cfe0efa116d075a047c0d2900f502b3055808ff00440ac7093e10d800e107f8008408440296117000c7078c11110e1a020802e10de0048b0ffb063404d5118200ec0d2406c2017e052909b9119d057708e60b560371029e1078041007930f9901d2074b0c52069b0ac80580040108a400870aeb071606db085b0b320aa40dfb086511870d0e086c020501070c690b6a0bff090d0ac30a3805c7032b08870615032b0a5d0300119503f507f001b2119c034911870d0e0fb203e502391055035102f402d0015c0544016707310ec40b0e046404aa099c0e3101780b2b04d2062d0e9107ae071e0fc30363053302fe01540aac031a065806ed08140acb00e1005f05900aa710340e6606670cac0bbe0659045b0844107205f40266056a09eb05bc110003f70e3400dc10e803c508e200f5001b035911eb0acc012c03f410be025001de10da0083033b0a390b3a0665023e021207cc0dca0a14066c0d16041f0ce005f607d802c5106b080006f7014a0f410e2a0dcd088f00c50b9c00b50643107011670a1f0a5408430bae0ddc056c00d20b720f0a0ef0025b0924086903b500380d5b08ee027d0b1c06f903f510ea11ce03a102860d810e661113108a09dd0bb7030d0a0b0af110a405f711020b3203ac0d3b06d00f8501d302a605270bbc0daa00b000ac0ee602b7091b063d02c90ae5042d10bf0f440882021c0f5907c80183053109f508b20bdb06e711480a330f3009f505dc078f040c0c5c022811020a6809410c2007e306270680105d01ca0b7b0aca02c903900c580ce40c5e05da0c9c0e23033806740c3905a503780fba0f290cd8053409ee077611ab0678072206840e510db70f0303c20c5a0cbe08a90dc800ea0a66115f103f090f09cd067b047711e60ba60b730f820a6210c41059031d0e05059508400f7611050f920080000d09360b5c093a114e1169070b01ed0714101b110d0c9b109304f5104a0d3e01b805010af801ca08270d9c07f702130bdc0b3208e6080e0087058f080702d30c2b031e0b5e082d01650bb2029d06510fcd0ab210d910170b5b0ba409390691066d05c603530d380b6b09140b9e02b7086311ae077b00d70a5a0d1405640e220fa40ed4038300d40c1f04aa11b211bc0a610bfb05370ec90f8204ed01a40c910e7d0c50018705fe0f8c06eb0e540ba20770006310b70b33046d04c90d6a093c04f708d104e60038112d1044106204040a450e14064a0a5f02a10024020e00c409500e710cdc0c8f0f3c09c70ef20a9110e60cd00e430ebc0426093d0a570ce60556008f093309a0104a03db0ad80c5510cb065c071f0df3026d060510cd0ad507220d8e0be7064d0a0f0c310ae7005c0ea20a550c460414016e0f0b108308730d3004b5098c11b305dc013e0f110a170eb5041408980c53116e10e3023003770b220ea90bd008440dd30a13014c044708df0dc50000064c076b0ad710310916049c03c905520bab0aa205250429074b03180ced0df0075d0e4210f901cf099a0d9d0da0086303ce0f1c0d4b02040ca004be114404d903b6108b0b1302e410ff0bc2054308c3063c11320d8d078e011f0b3804f305a80873040100410a460fc40e4d0a6f05a9033f08b006d20bea061f08e306dd03af09760fb607a606bc08970fc5039205dc074e0d5501cf102f0501114a0809116a0afe0835103602a607a90b0511d3105911af07c307fd0c0401740581006f0c8909350b8b0c09085907510a5c09380a480f23023604af0f1c112b039d04130dc0053600a404e50c2406430af711130cbc1157063b067a05750f54002408d00ae40c9a01f711a809be0a3308ac112905a50c3b00dd10a10a040d1b05b611eb0ab411e201df0f890e4d0ef610fb016b093a071100e306141015093d0f8c06a40571052f069a0e23091504860d8e113d0be70d5f09950ee70b4d081003ac0f300e110c3700c903170333059e02d108f3042801cc0ca007ea103f0477029d115c052d0d5f0b5d08ad10940742066a00040c4f00750c6f02340c0502e710eb0805

private theorem s761_step_1 : kronPowLoop8 s761_bp 4591 sp7 14 4591 KBase 1 = s761_f1 := by rfl
private theorem s761_step_2 : kronComp8 s761_bp 4591 sp7 5 5 s761_f1 s761_f1 = s761_f2 := by rfl
private theorem s761_step_4 : kronComp8 s761_bp 4591 sp7 5 5 s761_f2 s761_f2 = s761_f4 := by rfl
private theorem s761_step_5 : kronPowLoop8 s761_bp 4591 sp7 14 4591 s761_f4 1 = s761_f5 := by rfl
private theorem s761_step_10 : kronComp8 s761_bp 4591 sp7 5 5 s761_f5 s761_f5 = s761_f10 := by rfl
private theorem s761_step_11 : kronPowLoop8 s761_bp 4591 sp7 14 4591 s761_f10 1 = s761_f11 := by rfl
private theorem s761_step_22 : kronComp8 s761_bp 4591 sp7 5 5 s761_f11 s761_f11 = s761_f22 := by rfl
private theorem s761_step_23 : kronPowLoop8 s761_bp 4591 sp7 14 4591 s761_f22 1 = s761_f23 := by rfl
private theorem s761_step_46 : kronComp8 s761_bp 4591 sp7 5 5 s761_f23 s761_f23 = s761_f46 := by rfl
private theorem s761_step_47 : kronPowLoop8 s761_bp 4591 sp7 14 4591 s761_f46 1 = s761_f47 := by rfl
private theorem s761_step_94 : kronComp8 s761_bp 4591 sp7 5 5 s761_f47 s761_f47 = s761_f94 := by rfl
private theorem s761_step_95 : kronPowLoop8 s761_bp 4591 sp7 14 4591 s761_f94 1 = s761_f95 := by rfl
private theorem s761_step_190 : kronComp8 s761_bp 4591 sp7 5 5 s761_f95 s761_f95 = s761_f190 := by rfl
private theorem s761_step_380 : kronComp8 s761_bp 4591 sp7 5 5 s761_f190 s761_f190 = s761_f380 := by rfl
private theorem s761_step_760 : kronComp8 s761_bp 4591 sp7 5 5 s761_f380 s761_f380 = s761_f760 := by rfl
private theorem s761_step_761 : kronPowLoop8 s761_bp 4591 sp7 14 4591 s761_f760 1 = KBase := by rfl
private theorem s761_no_root : checkNoRootTrinom 761 4591 = true := by rfl

private theorem s761_frob_chain (hq : IsPrimeNat 4591) : FrobValid 761 4591 761 KBase := by
  have hv : ValidKronParams 761 4591 7 := ⟨by decide, by decide, by decide, by decide⟩
  have hsp : IsSplitChain KBase8 7 sp7 := buildSplitPows_chain KBase8 7
  have hbp : s761_bp = KBase ^ 761 := @fastPow_eq KBase 761 (by decide)
  have hq14 : 4591 < 2 ^ 14 := by decide
  have hkb5 : 5 ≤ 5 := by decide
  have hdeg : 761 ≤ 2 ^ (5 + 5) := by decide
  have hf1 := frobValid_base_fast hbp hv hsp hq14 s761_step_1
  have hf2 := frobValid_comp_fast hbp hq hv hsp hkb5 hdeg hf1 hf1 s761_step_2
  have hf4 := frobValid_comp_fast hbp hq hv hsp hkb5 hdeg hf2 hf2 s761_step_4
  have hf5 := frobValid_pow_q_fast hbp hq hv hsp hq14 hf4 s761_step_5
  have hf10 := frobValid_comp_fast hbp hq hv hsp hkb5 hdeg hf5 hf5 s761_step_10
  have hf11 := frobValid_pow_q_fast hbp hq hv hsp hq14 hf10 s761_step_11
  have hf22 := frobValid_comp_fast hbp hq hv hsp hkb5 hdeg hf11 hf11 s761_step_22
  have hf23 := frobValid_pow_q_fast hbp hq hv hsp hq14 hf22 s761_step_23
  have hf46 := frobValid_comp_fast hbp hq hv hsp hkb5 hdeg hf23 hf23 s761_step_46
  have hf47 := frobValid_pow_q_fast hbp hq hv hsp hq14 hf46 s761_step_47
  have hf94 := frobValid_comp_fast hbp hq hv hsp hkb5 hdeg hf47 hf47 s761_step_94
  have hf95 := frobValid_pow_q_fast hbp hq hv hsp hq14 hf94 s761_step_95
  have hf190 := frobValid_comp_fast hbp hq hv hsp hkb5 hdeg hf95 hf95 s761_step_190
  have hf380 := frobValid_comp_fast hbp hq hv hsp hkb5 hdeg hf190 hf190 s761_step_380
  have hf760 := frobValid_comp_fast hbp hq hv hsp hkb5 hdeg hf380 hf380 s761_step_760
  have hf761 := frobValid_pow_q_fast hbp hq hv hsp hq14 hf760 s761_step_761
  exact hf761

/-! ### Frobenius Certificate Chain for `s857` (`p = 857`, `q = 5167`) -/

private def s857_bp : Nat := fastPow KBase 857
private def s857_f1 : Nat := unpackTree pSplits10 kSplits10 0x10006000f0014000f000600010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def s857_f2 : Nat := unpackTree pSplits10 kSplits10 0x2d813560c79117d058c06fa03b60ec302ce09ed0a3f011601fb002c0d0b0e090e2113c10b210d1f0a3b03b800980c6d0bb00f5d069a09500405070a017e0277022c09160b780a380f4c12a113e40e26005c022003470fb7065511ea12f1098c11a207db12e810150ffd09b013a3100b0cf704b205900715039a0e760e180e3501d6056311f71104103a04510f1509130461062e07e10a2005e113b3099a0f5b0e1a076a053d05500603129108d401ca132901ec023910ad06d0002e0d2c0b7c052d02d70cc104da0d4c084810961375084a054b0e510d5a138000360fb6107e00730d4612360eba112305df07dc07dd0655112d12060d6807690858051d0e3c036501370b1b0aa201760bee05da0c2a06cf00de0587033811ba104200e4011f06bc048f09b1076e0ed30f3f03bb071f0ab206c0134405fc12000e8c13ac026c0e1d01fd109b0aeb03730b3609560dab0e1f138d026f0163005f049314040302036d14140284040e0416017003dd036a0d4206ab1351066c0ef803500b8705830ab306220eae045f0e4a054b0e4c042b060d132202ad069b04490bbe082a0bde014a0b450a870595101b11c30fe903fa08d80f3908ec03c40b120377119108140837127b110d01d40e0e034900960001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100bb07620b3c0c31063413f70e870e050bf60f1b04870c940e1010310bd100e10d9702c3101101bf13a7017f07390c5a05730aaa05480fc30e0912c00d99024c0204125f0e140b2013f604460fac073f0b28086a06c006690b5e03de0365007d12370c19107106b504aa03c70fc50dd511a600570a19067b078313590b7505290ad30e9f09440f6a10910bc604c0085f0cb610f801df00d40fed115f04e1135f105e0b210ca70a1803f208820dda096f0ed5044b119e13d00db4030503fa06ee08190b85057308ed08c8017f02a0020a13e3
private def s857_f3 : Nat := unpackTree pSplits10 kSplits10 0x12170ae512220a1a106610e707fb0c5f0dc70de90f220e7813510e78110713bd119502360d0312bf010c139204a708400f960c1705d3017506bd03d004de011f12f6125101ea067d04dd08aa01dc091612e503b3096104b1095a018f0b210a18021c03a203a004880eb1090f02060e26140a0d5804d9072f100012c406fd0ec9072a0a32135a06c20dfe039002f30c1201a007e70e710be313ef0b3e0ca80f94062612e812980128119008da103b11f404fc04a80a54084102ea021c0fd7048608a1031913cd1115036a04aa1055100d00a00b8f004d01590f820adc016908bc12e81055043c06240f300fb001650d3111240c4d107b0eb8106905c213d70e6e120f0f66016409120a1201510dcb0a5e121b00f100930d7c097c112011140e9a0c3c0f7002270a890b2d0cb506a20f690f650e4b06770f9d06030c8b069600f1103e106510f1020f098208800ef200c812b4056007a80ae4108f01740f2c0c660a0a00c911f00131028c05c808d613d206cb11d80347068b0e930ba50c72077905cf0cdb0b2002e80a81101d07ba0ba912560c6900b010d1012b004211eb12ea0b9b0781092110540520106d09280ce705480a09118d101404dc092813f0115111c306140c2e08070cd30bf6111b08cc118f093d10c006631197021c06e411380de012f0008d04430f5112d411f2097e13ab045711a80295016a0fc6066a0c64059f05131081140807e20f1d012a0fb10e8c0e0a0bb901950fc8135911970f3f1076065d120f0df40f391079063b01c210580408122805dd05fc0cb0122f122b03860a3e004705b6122704d50d7505450b3d0ce6136e10fe089f0320124c03ce0b870a8106a001f80aeb0aa90d3b0f4a01a1054204ab09830dc3125409b609d611af0e670144045b11c508f2024b10b40fc711540e2b139109840dec003c03af088004e1084108b31304122e0e770da40d0313de059a0e60077301b708c313650b4601cc006c137a03870cd0031405aa10e6061811d913a0003012a811d80caa082b03bd10f00f7c0db80c5e05c50d6e04a20bb509711102019e0b1611d002a2109c0ae2055b00c70f17082d01b506cd0c411012026e03aa073308ef0a5b04b7134e06c20c9003870f48048b0b550f970cf30f750bdd011e08b111c0055106df085f025b049f102e0236071311d505f1122e06cf073007c0019208e101160e4505e805b70aae09b70a07077a0fd3002412911108133102a907300b94102401cf05e401f60692140911850e99023212bf0c3c0f601153122905160801019d05ff03da0fba040705cd004b0f59128d08c3061800100ad0001c01a301d4119105400c7707f406080a370611055f13b0087612880e431291063c048f0428126a13c807a9009f082e0270011902b20faf029b0638125c12db092009960535057b12b2126f14260a110a0f0b6700950cb205a902db0f32087701710c4f01de0be3124401cd136304b1122a03c51296040712120eda0f2701f30a500f74019e11cc044e0d660b650ca913df130801d901140ccc02280e81073d01e105340810014e06200e5407650f9e02c3031609ea086d0abd09b412fa02c0136f0fbf0c7609f008d512ff040910340b9f13f9046e04510858089500ff135b0db312830330061d066001a207ab04c30de502d508e30e4c0b9403a70cfa0460132f03ad0e160b6d016805e80fdc0dd100470fe80acc0dfb102e075807bb032400ee05da13d00b06059f04990fd90ecb07b8030b00fa006a01e00df408ff139d024c133200b406f20038000f030d10da0f5102a005fc140411000c0b03f708c410090fc506dc0a90046c02fc104f10cf0a120e1a05e706a10c020ed403ce103e000003fa0cf70ed7085c0a8f024f05970fcd10730b5308d70175074c011e08730db105560d1f04760c5d00120ec71354125307cc128e13ee086f0e7a0b4006bd0eeb040e02d105140e83105507c10f3f09381033029304240c8d107e0b910fb5088502a409c810d213c805640c960cbb0b24000e006e030e0e54023708cf07150dd50cba008f12e8121208550d3809aa0d2708c308da093d0c20083e0cd312570f18042e063613ba029701f60763071405930fbc01cb0ced0c590e71141b13ae04620f1f0cee11340cac0f060634095907650e5800f301d5058a0005051d1278012d0afc0d2004da05ac13f10af30f3d0d3c10d1095f038b0d0b0122084d0cf4140d00ea0daa030c10b504f30319116e0576058f10f70185135101f2000b1218032a1068108a0ddb0e2a0dd6071b0a4f04b0026605ae032e0a5d0a0604fd07b90cc300ad07660bf51286027b000f09450703069a0d9e101f0f1b024301fa1392118211f61388124f0a180d8d022c07f306b209d60b7110bd109c0436
private def s857_f6 : Nat := unpackTree pSplits10 kSplits10 0x82512700487052908870f76057c05c80f5c0c5b02550038085c11ac05e40695051704d9126a0abc0f21134b064d040d116000b5044311a3120c01d6056b0c42126a0a27004d050505680afa091813df140905740a36115207b2135607d0074b015f09c009740cd808a10d1a08d0026e0fa60a2e097909b70d40050a0fe50aa20b0807300815065901ad03950e640d9712500d6d1360114308eb0be3090605580d8402e005ed01130aca1011114d02e3035e0c320634062d06c80024109a11e3104f01f5128f0230030b09b600a3121c031e134608c30a310f3e100a08c30164139c009009a9046108eb13d602e006f0089e0fc106aa09880ee80dc4017512e40a81138f012e0a6a012412730f2910bd12a60385071b08bf121c097b09aa06c004ae028e081a01450ec5063213c80c260049045a016508cc13c1041b005d02a80b0b07de0d8707eb11b406fd05df0372027406cd03c3120c13590f64129e0a4a032c0f02021a04b01192138f0c9608bb094f0d7f0ae7138e062e13d004fc0cfc0f41060f06f91295138b0d8e0a9a0b5508b205990b85043e0834011b0dfe0e7a0cf7043612c60bb912790941024d071f140b05bf0fff02f9051306110aad0ea40e6c04610b731042029d0e3f029c023f034905a7075003250360004f08750a8b0a2606b1123e01c208ac037608cf06ae081a0612015110ab03b40194095e136f136802c309cf083905a0092d0ece11ea13ab03c400b60c460c130380132402ee0510100002db0d8e12270724101e0b9a0a0901f311cc0aba0f01057a10d91393077510ad100c0513133b0c2d0ec20bbf0ba3004706d412340bda05581393059f08d605d90b2d0daa12b3059308330226111608121179105011d2090d098a11150dac0c2b141407370fbf1102066c07f8079d0ed2128e070f05c7031c07b10fa70c580914085100270234054309ec0aa404a00c6609080aa9041111de01010ea406a302790b870b6f100008d809ae04670bc4130c095b0fae0a9003d00186058b00131250029e0f2412a90a760bab051408580a57126c0824013b0e4208d10c22091701a9131c0d21052603e30bde06920dbd05c20af8034d043b0411074808df027805f913310aca0ce10e7607f40cd208650932034206a8031c07ad0d800b8308bd04e403e705ff09df0eb803ae073706f50e410cb900920cf207380eb80da3133503f6046e0dc60c5004c0105412510a730930096f141f13c7105e0c4b08bf00f8113409ee12980503025b01bd0295055f0bc51423018b0fd10c08132905391127108e12030d1004fc0d29025e0524008c032e016e0e1e0ec105d61013139e025f12e50343025e1058078007f701f9063b095204e6014e0af2095e0317070910a30f0214150e4c06360fa30ea20e8111de12e006d805430634027012e411360eb709960ede0e57038e0dea0f130ca41275138e139e085b019b0fa90ea3030e13b70b1e084811a30a9e042002ea03700bd202180aee0d1205ee0f680afb020e0d7611e4049310b206d90ae712340857049412811377123004d40e5b040d0cca0fa50c30026f07dc086514190dbe0109050d0c2e04ae087105990a200d9b0d000a90076709d20e500053108e0ac4062701770cfb0fa40edd071f00ed08db142210e3009b017a01fe0758072e01970b7607bf01820c5913da0bd80f5d060b0f5102e80370031c10290bdf12f8032100fe021d02b60d7a0652097204e80bc00d3a09990fd408dd0416051f08e6036d0005009101800614019310e90f020c9303210ec411911060041b1335064b035f0b5a0f24091109f812aa0f6e0dfc11da071a0f2f058b03eb0ea20575001704a4030f005b03df0a2302330cbc1218119a13950311057f09480b1a04ee108404aa13e0076c08af04940b8b052a0f9e045b137608af0e7c01f200b60dd1065f0a430c80062103d80a060f2c04f70cee07820c9f07e106240b5213c40bf7012b095d10310ea9011305c70486097612c210380cf5006b13f612560b2507e510fa0303091912a8060c050c01d4074401d802e6075b02eb073907aa116e00330c101216057f06c10f9a01e712b612b00365125206260e110550097e1259014c0f5f0871079a0e3a05fc09c3127a12c000d602610d100ed50bb90e10129e0ce304850c0c12520eab0f75005e0b400aec062e07d610d4111d00510e0d0758066713250f3a08150c4902260415057811c303cf118002a00c3f0c340989061508fb0d4d06b905150b1b02960c4303e90e8108040ce70e65000407b0137705bb02a813da0cc70617137f124401460d3e1267063802d30aca0f3608f90a6f04cc051f121f1065136d09ad06a10135036001240900122d0d79141106f705f700c7066f0afd02a40cfd0e1f
private def s857_f12 : Nat := unpackTree pSplits10 kSplits10 0x6c05cd06f701ed04aa073a13920925042603720ab814180d850beb0c080cab0e1d13c50eb5097001660ec70a9a054b01a407260d5b033f0eca13c7111a0397032408f30f4d13e8087003d0021c132e02f6086b12480cff050308270c050105138b13cb127006ba12090085097e0c5c0b3d05b406d1044006590929083303a70f2c08510e560cd3106a10ef0929081e13410c9d0922127d027409900f6f07350df90c5a0827104009280cef0f6a0382125505ba09930a8300ce081a041e008504750e420dfc138e0e070a2f047407440e2b01a60c1b0663006b08b00c3a05560e0e0e3211b80cb704d910c603d313b90f9305ba137f0cd70aca0cbb0ba6061e09880c8d009f0ef00c730cc00bc80e87123c06aa00360387088f0b6903d70d8b0019032700e30a2e09ec13cd0b120c1f09c607960e3613100f1410ec0a210ae1081d0d5d060906b202ae08fe0693065a10a2117f074011f911f2050605ad1374030f0dc005c40dda05d31108111e0fef0ab8004612c207c402e7046a11ca0d731406116a134d04410fde0f2f0f3d04ae07b90d9d1297142b053813e7052a0fc9045e03e40496054e087c134411ce03690adf06030e920f3406770aef135402e6071403b8017002ed0f110965030b09f90c870ba101e20f0b10a6021c13bc111408e70ccf0cd002300a61077506320acf06c303460c550bdb024408d801780a170c8311b00cd70ae7122511c60f6d1225121a0677090404de0834097701c6040001bc0d390a030c5e102a08bd0f4e0414068213520ddd0123019e03e908cf04bb0b47022401d70dd5101e10b408c0088d0429129404a10048034d035b013a0d30002807be01050c0908b312f90e58055214250eb404cb0a1d0d2300a80c5009dc060d01a60778087111060d580fab052b0ea90c6200ce0ba60d33011c099e0b841257080710720ebc0b98138f0dd8022c0ba60181044207d40b09055903b2102f0fc801bd0de713f90b9612c31201091b12b20c6b100e031c05c402100abe0feb134f069d055d08dc103c0d88035e0b8b0f5107bb125e1286138a01a005160b370ad20e4106ea0ed005ee0dc80d1d098b141a055902fc05900a760e8f12be063503ba0c4210d70f35131705e708d009f80ca202d4032110ba01a9141d069613e70e68080f0b7b08b70a690ca8078004be088f093d0e5108a000c60de80b2411cc0a8e137913880bff078d0bac0c6107ef10db07fb01b50fe408b6061109930d420094128409400d9e05c70399103702ef0aad060609500428070812b400cf1206101a022a0bca13170bf10176041d0b16119310ad11cd07d31412099f0a9101580f510c3c0b3d0cfd07ed10a8064a102203bf0bcd1110058f0c861351028a112e078f0c1806f00f9b10ef07eb0f3212f007bf09810f3d0a6c05d908e707340abd04c802220ff108eb1405008311170326109707e810c6030b0e1c083a08840daa0336077c07550d5d10c3079f0a3c131f0ba304590e640ae906700a080e5005730628130710b80fdf133507b201eb06240303117808b913210bff0c7b046108ec0a6f0cca0bdb04ba008e0f1506f10d3a0e270b3705b90cd804120dc103f503cc00ce0de00b990dd410190da309fc07820f0710c1141c0015022602731367027710690052009f0c0d00e30945120707700328014204370d5d051f13f108e30fab113b0ea70d7c0fb7048d0ffa0124043613c4094000a300a6131f0a57008911ed09fb06d5054009f00d2a09a1020306a20145109a0ba9138a06f90f8813210f460d2e10ed0406035608d002130a01090209ae0ea411ae0bad0bae047a0f670868083d0d550fe206e60cc30fd211760ccf125d0adf04b1058d02e00df5006c0d32102d0ad102430ef70c2c02f00baf0d5807300a5606ae0a1d0601023b02400a770574097605940b2d02c605090f2712910ab1105c13370431138e00b00f9c113c102f101a09e005cd01bf0b2f0cbc124f073f00180dfe032101f30ba30b5d0f6003dc0dd40dbe0875097b08460cfd08e807fd08da11b0068709fd109f07ba03f102d911610b6702e6032e0803024e0e3c0c7f022f0cf40ee904fe09b800ca0f5f05f202d50b5802a60cb70bf90dd302ff0e6509fd132011400e6d095d0a1b13640a810c30043313c00c8511ff0e9b128408861022096d03a10e5c0ee80d1f0ee50a5104160c980d1c06000dae11dd0f6011570f4809fa03b8001c05ed02b611c11124005a098500fc03c307d3080a003f121502230d510cc6039c09b7071308fc029b03d813150c9610cd0338078d0cb802c00d671234033d076b08a701fa10df0880118b0ed6001d06380ed30a6d00d009c3021102b90e3905810f830ecc141e094113c209ee068c087b052c09c107790ed1
private def s857_f13 : Nat := unpackTree pSplits10 kSplits10 0x107e0d36061c10ad04e010de0dd213a9030912b706d105f20cb4115a07a4037612fd0b70053a008d044512a70e98075f13141359044c0cdf00f50484043e0231075d13ec06410c0811001117001b12d3098e09251158018e12930c2a00ea01c20de5110b11d60bf8086c073e13e500a304a207ae0c57005b0778023c0af10fca13800b6213a913b510e001240258108d062508f91052096f0b12043a084d0108102703d505b9015811720ccd094c0c0d0d73034212bf121f0f140d26068b109601a311b906980695102012200ab80b8208d8058213d5114b131601ba00c50d5f054811300e24020f12710f3a0c0e00b206e211e912770409006a106e11840e2413af04cc141812aa130805e20e5909fb0a0210ba07a306e500f207550df200020dee019c06cc02e308f80fa4110e067b05130c3e0c7a051711e005d7051b0e6e09cf0d720fcb0973059f0854114f10ce04690b5a0ee610750a46047008f7045a03970b50112a0f330af313390f5d094b099503d810710fcf11e6092e0fb3124702b108fc0e1e0ae4081d0bd002380b3c03bb02fa08f208f311760c57059109b013f907a0054404720d7902b2081e0c62124211a510330cf306c1101e09c9123a13670e7312f10e8505820f5306a0040c009c0ca600210c9f08a70d1f0ec508b30536040e0b730f2304230cab0b9106b304a50bef030403260bb506fd04cd0953079a10c5043b0e610295054c0d5f015f06c5003514000f9909df0e43007d0b700cf3110f0355128b007a019c102e11360e7100bd018608a50d890d0f051312e513b001e608e710ad007704ce0d510dad1373022f02141151090310a907841155109612c604f503ca0b97029008650b670b540c0701a300ef048704fc06040442038a0ddf0a3307fa04990e35045d125f12bf09fd1088014a11e40c2d033e05241372011c121d134412ef00b6128603ba1343003711c00d210bc706e70b530de705d7125b04811013068d0b1c128a022b0ef91400063b0fb80b740905066b0aa80da20c50095b00280aa60fcc0ee50b9509f703f80b24142b0a540b3e0ac40d1d0d45023f05140769139d06a812cd016e01650e3c0cca05fa0c6808a2097a05060ddf0ef4001a06a4081b029110230c8709e90fd4078e109b0c1e00f212ed0e50002b032309590f9b03e60c3e131f088102b111aa03630312057803cc123b00ab040b026f04750a6e040211e301cb11c7115503460a980cbf122405d107060d5b133a08620997098b14140d3a11af0755014b09160fa6092d0cff0bca034c13d30a840b84025a019d12160eae12cb0efd08370d580a640aa30a5d0d96061a13e712b4077f02e50a94099f1006116e099508b202880d800ab904ca0cb10071060202220ce8105a0cf8048a0d8b0892023f0cf6023e061d0b0203ea006a031f034d08780e6b07b4097b0dae079b07ab0ee4025110b4085e0ce109ed0192000e0e30068608270e4213560c520bc912e708980d40043108420a4513230a1e09ea0e4f13f812c50cef05250c04114c0cb6066c0b060251112c0602141d129a0dbb13e10ebf004d0ba206e10d32090f005d01f3037f0e650ab0065d0f4a08b008de0cd80eb7029b107000810bcf0c0c088f01a1020a084a05f0048d084f114a085708430eb513a508c510a80e3e0ba60ef905490c6e12c5113004cd0fde08e607610f071056140807f601a9061605af11390c600b9a130209350a5f0e990175110300e700110ee513a302af0e9511b20409062e10400a27115c0ef401050a47036a10430b7c08690fc80bb10f33017b08e00d1b0d8912bb02f7064d123510c40bc10f2a02290e130897019205e60d3c07060e6d06e100030e9b0ce408fd064a04330eba0a6612ad072613bd00f1083211dc0ac5016600ff02a010df07f901730fc00c9b0996053b00900738044d0bd804a906cf0a1e0767088102a809660d470b130753054e13ab108d137511c20b1906f400e1016b0f62020a0d9309a90fe7083b0e4d06c90026039f024d060f12ef04dc0510026009f507bc03de11050d7f13b5006b051103ca0a8a023d0f9b05260d190a370e9c11a003c1000411290b8b132008e0071f08040d7b0fb2063d015807690e7312630aad09660e57138e09330114123a104d0d6d10500d7a01c00a5b0820126606b1089c0af2030202a40e7f05300bdf0a5413f304390937075b0efb02ce07920726140b0edf07ea03ba112a0f4b0d4a0f7d0831077702dd0ce30d6e093c0f2d00b6098103eb0d9707c8024213f307e40339057a141501ce0dfa04880ad90f660ab4045b0fe60df907e405860725039d03630c8a047c02b111ff0f3a0ba806140e5711d106c70710046f1000142c02050fdd05b102fc063c064a0bdb042406d110b0
private def s857_f26 : Nat := unpackTree pSplits10 kSplits10 0x373044102ce0c1a00b010e5077d037500970793103b038c0fa20d5d06ee120113ef03980a4d105408aa07a102ce12b608cf02860173101b0de30eae0583098e04e5097a0d7813590cc4101610f601a10681031a004f08a2021609aa1091024113d10a8b0ab513c30e6506710a0d08080d16026c025200a50d730ed704e213d005611330006802ab098a04b911320dbd0d130aa10db3101c06160f0b12600b010a7c0d420dfe08cf1370101f0e9f022c0ee3031d0c3009a708a4034a031302e207680ff70a770006020d102c042c086112070b230bdb0a880e1305d8127a066e0e1608f11139082d0d0a1246129503f4115d01320e140d68114309fb044608a70b2f0fbb05040dc50ee106780afd09b8001c023d03a002090485022e0f9e07c201ef06ef09270cee022c0bd5099b04c1082503750b8e13460fb70b7b0b8206fe065010e310cb020213bd0e46067b048d047a01101332029913eb06aa0aab07ce0afd0ea30a7b0dc307a30e5612f1094b04de108302c505d500a3081f001706f61087024711090fb102560a8403bc060a023e0d67111307ff08b813f1075902990d4f0b6001c8044e053d01941186015112460965013800f806c30f0f0284055607560af902210174047c0fe500420c180cfd0fbd083d12440dd212c403d8064f09e006150bc509280920045a080b097c036413ef06130bfa10751047110a01c50a110d4b048f09db0cc40749030c101001fa07db01fe1233031b070212de0ed9121911860804086d019708da0dce142e0c201012051600a4018004a80236021b11430de50b7208a20adc118103b60ffa054f1363044e0e650186128b02d40444132f0cd80e94095a0c950ea208770561071c03f81368054b12c50f3709eb03570da40f9c07cb027903ea10d702c0122d10b3053601f11258042b0b6f0ae20fda054e0fc507d70b3703e10ca40b9707380c8c0ed7005f0886024b12e90329018210570a380044141301f4083d027c120802e611a800570be212b30eb7079208290b1311560ad3064b02020be40c2004f5007d05b006f00a37111008dc0cf113920c8f0e6b0a440a4f0d6907d413c711b7012c014a02a912f80b3d05f3087c0189133604150ab108ee0999004f077e05790d8302a0037e10d502b50e04055a13ab12010cb40b3602f90f58030901e40e6d059f0edc0a570e31045f060204fc0f8c0aa011ed13b4001a0c5d0abc033a023302f505a7070a004413c9113b07fc02aa0456096505fe103a113c05c102a20ec413300bfe05850fe913d6066200d006ee0faa08f20f4600c2010f03f205330d8c0b7b06c70c870f1a0ccf09ae02e204c710f1034d0511056905f113d30fb70e750fa302fa0836016f1059068502120aa002740d0b104e0cff11510a8311cd059f07210f7902f506c20a65091413b207de095b00a10853116906ba01af08e600660f41116f13790d1d10ec03c40cae010f13a0057d02ba0b220a1b0384056603cd133509d50a79028b03030d5d0ea9023302d909fe06fb05f5119801f60d6007300a76031901fb04be0e2f11930628038b07cc131c0e2805c30d6f0d860c00046402480ffe09dd11c7076f0aeb07ed0f2c0ab204250b641143002c0d10121612d809330076030e06bb0a970c3500d70bbf08b311a212250ac70c0401fb09280fe6089a11a10ca9052b09e10642111610ab087a0198142704bc11fb0604000e0796021c04de11d4116813330af200050eb005110cc900100038085406a007910e3c04a00545140d0da80a280f1c04200c800fa20418116a0ad0052211520b3a0ff00ac90d74104e043413b30e150c6d08bb09820f570eba06990d930c97039a1242032f126f1056062306ba0bcc03d9013c10a90017066711140fa911570f111210136800590886065708c901160f3c048310ff07ff08230c441014119e076513cd0907124b047e12c708660ca2032d0a1e052701700a760f5c07bf0424087b024b0ad60e1a0d740eb90254069b12ea0c9610690eee04bf05b604a107d905870a42012400c40dad0366022c0d540f3303be109f01eb0f99023711c2058309ef078306d410f40fc10b6707df017a0611026009e60a100288059e0933039002f306da0dfb079d0dba113212c10f620f260bd0077109f400d0024005b1111f11b60e0f0a9a0195112d048703420cf10ed607a506bb0cb50c3e131502fd0e7c07bc024a058c11750619004210d80e4601e6078f0ec1125b084413400beb0bd4110d0e79079401780f9000cd10ba0f660811003c03b201360bb204c811ac02ae07a40ec001e10b83139d0acf0b4904be03c204e90ef40b900096055d0f8809b80ea00ac4007804d007df10a90ec60d11142008b307ea077a0702050303a50e980f9913740b10
private def s857_f52 : Nat := unpackTree pSplits10 kSplits10 0x32406c80d44109501b00fd9020413d403620e6901fa06b50c73065401e606b2088d0e9008b803800983019e06b400790b89038a0753135000ee0e6a05b50ad501a60ccd0f780520107d0a6b050c116600cc03a9011906560e810eb901d00ef604a408fc0b6010b713eb082800cc0c4e0a340a8c03700bea100c072a11e9128502c30c080d23060e0f710aa908c900e7121c11b8038308710b0f04d112ff066011d512ef09f7141103090abc0e4c07fd13c60136078106a50a69127200ab14150ce7129111f80ea609a005c1103e0a110d7807de039b0ff7050311ff0f640dc90e031299084a00cb100b08cf0aac01e911ac02f7132d0eae14060d160f8c10620c61080900e10709024603e810580efe0f440afe0eda11ec03820eb7055408dd060302790f1011480e21000e125c130a04cd1193080c072a0ac704bc069b06e1094f131d110d07921203067d120406f209ff086502a4100c08b90477013000d812a50efc131f00f3086e0fb8055e095e0fbf104d06b70f3003be0a93073809ba09f2052f0fd205380df50bc7040c130413cd0ff00dca10f40a2813e01312070f1099084d09e903360f6c00db08b20b3903d711a210cf0de50f920fcb075705ef118402db136c0cba09fb083a0f3a00b90bb7117d04e605b510e809e70595063f031611c2113c026403250dd102a813a1037e08cf0aaf0042020e00de07dd0c3101f4036b00f20ca012f4036613830d0f014b124b130c0f76141306dc0202123300350bc3053709b61360007b03d511fc13d611d113db1251064e0adb0ea6067f113d06d707000edb01490e0a04ae08260c43126c0c5b0e5a02a6077a0eff03c701740d870f4d12660bec0e4e0e6f01b801f90ae60b580381008b007408ba114a043e020d0e1010d508c508b70f8408a1137d11b4049b1352091407930f420fb80141067a12dc06dc11b50ca5035a050d047205920a1f13b00cf0110800700be902e912a90b15075c036709fa09340f090a66018307f809db06490f59042308e602050f710656027d133011c307b310150d59047008e30482108c08070ee70d750b640dbc132c05ed101e06fd068102d7031d0e5b0ac5075f06fb0a2b0298040b0abc09e6067c03630f240363032110a6058e0fc3108503330e780375141205b40fab1082030603c7008403650c12141f0a9111700feb0ca0114f079b03b8001f02ec050b12130349048705da0b5e0f45106e0b3204120fb80bf013c40139007e05560eae08de11ac07f513a10f8901340b0600cc138b13dc11170f9505f505df0d9c06190220127302430ce50cd0022911a0128f138c02b50486109703b203c80a5012cf127a01ae05710f930959071900d10d1800870b26123c131a0f6a01c000310c450fc80abd09a900f20cc30b040dec09c7046e038f135b0e6d0eb8076d0770095d103c10341104107e117904f510a80b800645134f0822099508110f64101406fc057a03080233095500ca0afe116c11a80c13130f067d01c104300e550a2a098a0336008b03dd0db903f7064b1143074b10560c7a06e00ebc0b880edb07ce12080aaf086f058c04911189111a0748119e103806d3133e0d18070e005c07ba0a2d007c06000f42118b0511130d0f0200b50e1405750361052903700ebf0e770ade042a081405ae06a004a3043802390dd2032f06100d74080b0def0b540fd902040b820c510525015409430c210d3414090fb70752079a0bac10b50b3b00e50e8706bd03581273033a006d091b00b2070808fe13a9109c02760a9710451095072c0ca607631141130a0cfa0ff20849033803d50f8507980b4f0e4e000709ad07ba0e611218131a0f7607ce01890bec055309580afc0e1906fe03cb09ae05bc0d300ffd03480c9b01ef083203620100088207c31362067310f30c66124a009312d2029d01f51277135d055d06b302b912780fc104301195123101c6000806ff0f540ece043206eb0efb0ff412f6016110ed06d10bdc09bf01be0405127e0c4713690bf412ab02fa01cd0f860c6504a71324019d077f0293057a0a2513ed0af3124913ee0ec204bd068c07a70ac2009303880f11088c03f90eee0b810a78089210f012ca0f4b0b5d0098110d12a3054c13f0083e053907720ff504f40410109b03a2125d12b004840ee40a8811a910c503de01a80cfd01e601940c84020f001f12b30fc7040b1335062c02e6035f08510f8713f712c405820a7b0e65129d0f2309ea083e038b110a1416037502fe1079026608bd0a5205fd083f0930043210d003a6049c0e420494110e06dd0af80dbf038e0e4e082f0ada0fa7118504e102620b2d085c017e136c018200c60bf41022103d075e0d1f11b60e2e0501074510120d68133b023b001212fc0f6406c50dde
private def s857_f53 : Nat := unpackTree pSplits10 kSplits10 0x81b0e220fba131c0cd80b57087d109010650bed0ef80ddf124e0fe3066f045a0ef211e10e4e08a30e5113d00b1a142d00b9078102960a8f039302c00a7800a503200e420723103901ce021105340160139110aa0eaa0581092704d90ed1099f05b207570c240b5f050a12ad129c0c730beb003d0ce003ab08de122013d70c1710240fe501e808dc033c03f409060a990e6e134506931341106f0f2f027600cb12e00e390d080e89139f10ee0c2e08a00a96046801200082082100121254124413b3135902a1103e02a6094c0ec31288040f042709df06bc04e013db0fc80e510cd5139a03d10e290b0c13350e70107e0acb13ec06f602271243099d0e87056e03fd0fec01330da211e509810ea8009f0b6003700ed407d9048f126912f410da0b7d110e0a811302093f1131073a0ba9064a0053055301a31016060513c20be101d9092001f91167083e02af123f107f0a910755134b0c0b0100034800e104ee028611b012260ec5109d07eb053c1266065b0a1e041a09be1235070e079e1252093d0293081f070b10e8103609fc0b7711510ee801ce13fd01cc10ec0e6b05af115e07ee099f007508070a4a14140b1a05a61208112005d10acf0d6912c9057107ba0c5210090e8f05a5117d13680ea00650136510e311c409f50e76041212ad039b033809ec0c62014d06a7111900b00872133a10c00b870a01017e09bc063609c60b2d0d78002a06f906af0160067c12a40b5b128e0d1c069c0e2e0dd7079f062c068511e80ff50399070803c00ff60ce410680b6f0df403e9107e068212610feb10f60c200d5f12d50849082511cb102b0c9211a100b40411050b0ed800b60b0d0ce009b90773125c0bb70a9a04c3103200fd0642002810cf0b5105410e0b0f6205fb0b1d0d97117c0e6b0efe0aa7062b100313cb0e9f0e110fca065d0ace13690b8911e40d170ff8106313a410f10d7509e5094a0b22097b11760ff901d6036807ea08bc015d02540bb608c7027b06c11119082a1343068e11340ae0050d0a3f11290f65008d09960a25141809f503a901db12300ccc041b0de410fd00ea08751426119e1112100803bd06b90a1f06a0062c05f2113f0a2510bc10330f4d047712a80ae3099213350c74002910e808d7121b00b2011c0047042f1384126c136005da0e5d040f13760ae712200ebf0fb30d3000f705a6142d046f0f4d0bc80837085e09d40e77093f02d2008805c50f960d7b0ffb0be40322030e08d102a50d380b1a01c70c6411a70e48095f05d7061911d8032e00780d36017d02fb05b90abf0bb2090f0f370a3a028106b70ef4110103db051010080d26108012de0c4a0d7504cd02d40c1804700e8212000130102a096810e10c2604d60143107f0df411f70edd0f7a07b3042e0ae60a02116e0846002409b20c90065708fd0a9a005101ab065108ce086b10d00f93065003ff04fc0f9f0953043e01bf0e57101406b504b1101a12b6070e03a20960084507a613020e7c01ae108203580b60004a080e0463029205b3063404f80484025e0fea0ae609bc005f0598043710a90ad00a9e13c0065d06870d8a0a1608fe1421072211ae08760b770dbb02f8103002dd0ce60b660ee512c4128a0e39103f088f06eb003f07b40be508df0deb08950a960f5b0941136e0bce02e8140f0c3a0e380d4c0b1700ad0c7c10af042f0a34057d12f605a90f27017812b90e290ab209a1104504d2000a13dd0b1c104c0fd707fb12d900d80746135004ca0fce12af0d76134f044d0b2b08b2087a09d8062807f813dc1089141808ef014613d20d680a220a1308f40dc308d10ae2015f04ec11c709d90a631403103a127c0a8301880b2b0e220df3078a04e70432087a02990f2701b212290c6f035a05680865124f0a63018807a50c8b12c701cc0bb10e47120f0cf30908072809a510db01c40d570d580ea40496127c0db907710996055708600ee70fb80901119b05831250131a03a7107f03e7000d1039097a0d440b96091508df0196007f070e0484018b047a140701840d340def103411fa015c11d50f2e05131323015e09ba0c8808180ffe13090e520fbd0f8c005c00f1026f0ad8114612630b680f9d10a405200f700b0b094205c80fa3043809e104230f1d01b801e4109e029e087b083212dc04c8133a09da06b10c53022f11d900d00216048a0a2e133710641184008e0a93035a01c205b6075b0691015f0ffa0218040a03fa0a240c7913f10be901ce130e005e003309c313440be00a8004a809c40b190f1f0e6b059408ec071608490152021910d8107104ff11c20fc707130d560af104e7137e12100db504980595096b117208130639054500ae0d2605d605c5084802a00d6b06b60a5d04b809ad039c09ef0dad04560e4d0a22
private def s857_f106 : Nat := unpackTree pSplits10 kSplits10 0x869005e01ee057f08060f580b9e0deb08070d540afc03180c510dbe035d072801eb0c3611f60d4c0402101e13cf10be0dca04bb1390127200460ef611cc0c0c021108cf0c910e8205c40aee129c055000360487122b0829140907e902e107140e970c0e0c22072a039a07780e40060614120c560c8801dd13fb08e9052104440895099a0035129e0dcd10a1091312dd0aef0da310ea09090ac9113e03fb0bd6118802a3077b0e1006fa007e0f2a037709ab10e0138907b60dc513f001f90e1a0e440db7059406e71116098e000d0d6403930a4c07880fc70dbf00d40e330bfd0236128f04410cf706a0087913a80cca00c71017094206fb0b5b11010599115e11f00e72084f0c5c0e1303d401030d5e11f30a3609100028049607001167106804631025106a0fbf091d01dd095600df118c141b000f0a130ecb00c807c2087b12ed099d04e7042703e60b6300b80adb0b940671085a018a11640226080b082d0c2b0865040c0453012b0d4a0b9509f9115610a4011b0257050d1036107d07c60f4b0b1b0f6b04d90be20af90a1911c20a4405e10f53081101490ee111ce07b80890044810210fe502230c5b142904931247085703fc074e06e711c20fd3054e08fa0d7e11a90bd713250a27061f012b0935021c0545044311c403d108f50def0d9a09a712e2007d08320c0a127711f6042e095411d906420d75078a06340d7e099c0a9c06c209950101075912e500db074e0b6412f408c205190c820f6105830bb30fb2081e0a9e11a10cb10cf505ab04411217098601d5061a015104da056d029b0df002120f7f0583031a0a80025911c60fc111840c4512be0a6905590b8d13f10c0d0b791118081f05b2102d0a6d0dd50d460bc512131200026910ff03e50aeb1144123d13bb094b124f10690795016d0619068511650d260ece0478093410cf0eb40e0307c6013611970fdb0e9e06e0079802dc10c812030171044e0ec20a710f5613e406a40e270641089406cd0d8c08ae042e109d03d6039807a30ece05b4101b0a65020d03dc048f11870ead09d0086d09e0009313d303350b3102be0870102712ed09e10553004313dc0af0127212340e8408c009460019063f13bf1163076a08780bc800440bcd050f101a10b1096f1356073d031913b500400a92125301970ac30014036a13a604750bfb04b6043c02e210e5066e01150c7406ce06d605590c790673045f0410124603e012af10bc0d7c0b210543032c07530bb80d6a050b0ef201fc0c7d13bd0f93071e0b7301990ff203da08a702e50ee70cff0c5606170c8c04be0744028102c905c002350994014e01c10e0c032a057a0c470d3c0a0a09910fdc08b704b713e1116203a2067509e30e0905dd06c91123014c0912116f0a8b12b305670ea810d7080c08de104211e5124d02e10eec0720027d039e0bfd0950043401b102cf026113d4140802020f8c041005a406cb11620cd612ac028606200d1310100a3c051a11a311c412d0002414250ff606b61239038e02b612f509780f1607c600e208b812fc02e50c3f11db06c50926130b0ccb0f62095013cc0f2a0fde00b20486082f138706fe0f7b012402710a230c2a08cb0ddf01b8013c07830f190a111316062c07ed0302133a102308aa086309ad12410d5003330e930e60044212b00f4913530b9d03d3078211b30f54088113b70c5007810bc803790d6d019d138b00b4010d0d1f06c40217045a11c90b1e0d530d5306c108640383055410c810ff06b20b7207a909990d4810190dfe095505100d750cd9006801070c7900eb0540061804fc09320b45077e0113028e048c0abf0b2f0b2c0f9c0227120e0f0c0d8e07eb0d5f03f906c30f17029103880cf1046504b2099f0066050200a50e1d05080acf0152094d0dba0d8400820748048709400120136d0f32049b1337111d111405fe0b370da607f8120a07750af201f6114011740104054707700d0306340d4506b906610e6303121003062a00cf071608271205107a0cb60d5c0743006108d20a74064b123112ea069d087708f9017a07ee0ee100b607410d5510ba06b00d160d7f0eca116001cd09d808f105cb00d30ae9123501de085c035213f5033c0b570e8d0a381154012b07250bc90f4d00dd113d048e09f70b5a0f7907a102221074089c0c990720024b12c006bc1043040412560776135c0af00bb900640d45071400941139123104181203003f089b038b01850c4a043606830af90c8510500add055a0f78131b0c52079e08430e700ea202d80e4501f008060753076706f7131000b10a53038c0522049609eb04f508be0006050706c50a4b07ca1152068005120a1505800c2212e9021e06630a2413f8136c05180c27088b074912621167116d0aac05e1132f0cfc
private def s857_f107 : Nat := unpackTree pSplits10 kSplits10 0x76a0423113e0fe80f12058d0e3306be0787134400590b0200a308ce0215042a0cc1106f12111049067d10e608e5069807e61276009908e611ae05c60943037111e10956105a0ad800480647019900b5001c0eb60cac084e07f507d8097d08270b5d12380b0006e010c00b920f57134313430d5d0900072c142902591317133e0a950df605ef0d59015b020c08ea0b93099b111a119509890b8207750bd90662132a0225079605dd0e6306e9114303470959080a010911c60b910484006806ed001103550c1500e409ed0da6038009d608ad0d3d12ff077a09150093124a07720c6f0dd00bab035505eb10f202070b4411da085708e400450bc10393023610bc059304a50b380d610e91102f01a110fa00e2104c03ec0bbd02700deb06f6115f060600aa0a6b0da106cc07620e3112820c7c0b240375131f132603bc02e305810c00119a013e0af400e301f80a6e016b12420c5a0e9b070f04ee02470b17012e01c704600e7907dd0c15001e0e3601ea066f0a580bd604310b3c03e70fee100301a706810f0e04c813e9131d026a109a060a036c00c5137c01ad11420b590b820d9010b0036e034b0e3a0a7311ce0545020204510559023f01a812bd018b0308126903cb11cd0f2909c30cc90f8508810c8f005704f6066311da08e4132b0dda10c60b4810f4134f0faf02f0093913280fa312500b1e0036056c0d6312f41142063c0d1a08dc127f027d11c80bc3042813740bbb07bc07a701c00bf2103a00900c8a11c30aea0e360b7603ec023e070100a403f00ad301fd0c8d0f5e0e67012f0c5906f8052913fa07241374007900ed042c092f1238013c1187042711d509a711cc0ed5131b081a003d095401900ded05f6083b08320d8c09a209bc11c0111d1197105e00e704ab0a3d04e403a2085c015f09ae012c03a812ca066511900ac7020a0b9f13ed026f112f0d420582051109a0066f0b2304af061f0c670f9f13030383102601df0f1603d0085611b109dd003d0ba2045d09a50ecc0ff20f491390000b02b80bd0020c0422128f02640ba9063c0521044e0e4c07280e230b4307df024e08cf01db0e340c30064804770e1f113407da11520d5c098d10d70812129b0c501023106b0bae0d250ac60dd008161150088710a50ff810750ff306ac0b4c12421210100211e9140b0ca90f1d006a008905110ca5118f092c119e016a0bd60cd203900d62047411b5043c0b5f0f2308c4061a10e6053700880e3d02b60eae12f0078a0b8810ec0515018c0ad90a03127c12cb11e20a76009f10ec00ba0d9d09dc00fb048b01020b720b3006e300aa1028142008bd0169124f0ae507a90a82024012a200370dbb03830d7a0a3c03ed10de12c907dd02dc047a06930358122e007901500402075707890c1f11a506240a880d200c6f052d045b02260e0f0a820ef611af09c50e9906e213440ddf04e1075a084400db07bf037201ea0e4b06e907b802da05f2019a057c0b9109810f20055f08de0f920dff0d9e0b370a0406f200250573071903620c8a0b6003eb0c0507490b160ebd12d50944103d02aa084513e3118b01a60aa30ec40c69074404a91345127b012f0d36067a0b7110ed118f0e051116135f11b4138c0f3d08c40fe302e9112a030f06670d3f02ba0f6f059d0da50e9e0a0602600a13006110d307160e30058100a400440ec00e20013e018200c10e3b0cd70bc20a1c0b380e4313c210a200b40f0200a30a890e6b05de02fd0cc101c7123100bd10ec03d5076e0e83050d069e0d9106640d750503027411650757097a07850b50002413c1033210260b55004300420607030a0e76017c140f092e0c970c930aba0e970888010a13b30c2c078a0afd0f3c09c60fef0d870a991306076d13a4046710430cb30b9c10580c7a02f401c20a210c7b0a210eb90c31041d0f6011a601ef071305e6128311240ac9090d01560c2712ce07430c5f0ac3034b073d043c0ab20c130f620d01086d0f8b0c75116f060310b103d009d8063c091100690d4f11fc000a017f064d024d0b1f10da114812601393063a0ab30349060103b60b67021511840ba5052f12410fbf057107020b4a05e00f4611da096609950ede09c4091c02180b6805aa0b6503b508fd087512b513d90793068e0bf309fe05d90f53117d0f8e0f5b0877062208fc134c02fb0258014d03770341083d0360052f10040938133f060810500f000feb1238056e10b807a711a905cd0bf10eb9136f0e130fd30489072012c0037906fd0af4064511cf096b0706086d109d040b075e02870ae70d950f910be705b312270b5b0d590ef90c6f0da5005c04660181027a07fe133302fa077708ce11f906210a8e037b1080110f125e119b004b061d049006f010b6006c05d803c20f4c021c
private def s857_f214 : Nat := unpackTree pSplits10 kSplits10 0x4770eda09f40cbe038f10010016096611ef049e02ae08110f650a860f0e12540daf046a00b70da30ad0094203681112031c0a7208e402e0038c00cb10c2052e09e20f6004b601b411040eb70d680e950a48136b0b270dea11a901e10e74021e0a250364086c019b0241129f102f001809ac0e9104f0138a076203a00c0402e9017e086a0745037e044e122a12cb07910b26029c0af90b44014e00e50c01049004c5071103270d500d4506a6052710bc00b413d3137e03e012bb0efc0c7804cd096a081609560864049b0ea911a206df0091111e1003055f125b0db30e4d016d041302b8034712a1033012ae091f089704af122306600b45044e037f08d012d107770ff1043e0eed09e814071389012f10380ad10aff00500b3c050e04140c84057913960c68090b07e407de0db1011308c2039c03e50beb030b13620442066303450f550e26086d006f07600bcb05f30e82059d01180bf20a3c07bf12fd00340fe211a40a4d013013c30021002d004b11bf03ca094301dd0ff0119000f108f410420df60b900d6f02d6010c0b6e12d70a7107e10b71122e07a50609013508fb07ff0fde03570f3102ce12270f41108109c80e8b0695029a094207f206bd0dd2098d05b2002608a60a4c09c8049d03b50c3a034f056d142407710bbc0bd407ab08290a5804110efc0294096a0da0010a03750072127402df1170066809cd0f9e07ad073a04b609b011bb07200d530fee0f8d134102150e99085912a6142311f20bc1127f00c300d005e701961012050a087213b609790964063f019f12710070105d0633004f12a2130a096c0ea60e90037613b500dd0869093613c109b312090d090c210c1203f7044708970ea300cf10230ac00d2c004e11c101e90a2e0a77125304bb10e9098709e7092a0f0e117c06f50d68122903ca02df0dec00ed1113011512830b7211d80ab21034027608d70c2d08d908c90a3e003800230e3610c2112a06530e081355061d131b01f1111806ef029f07e7025102840d130eb30de90a29093c0564081a06460c4108701350029602e7102e08640fc8130e04ca0e5a04fd0227028805711095109a04520f03108e057200330487000313c30fdd0fb612ee111b0782074708570b87116610c506c2103502100db00cb0132a137f13860787100b0c92131f077504800fee00a00f610c110445000d0d5a065a105e0ecc08460fa605050cfd028b10390c4300fa102c0b8d025f13a1093b108407e502de0c9e05d10f12058009ab125601be0b3b078608190b4d04f31410042d0a370d50064401530d790b74035a02ae081f0c3c02710e6e0f26088a0e9406ff118d015c00e903950bde00fd0b2601f9014112ee078000c80a3809040da71077102b0cbc09a00e4e0afd0a1c10340fd00acd06fd085110380e9a128f0d56073d022201e3018306c90229086200b002c805fb058f0ff70848115308c10f1208570f290f540e7e0d880e2b07a401a507b41298010111e00e4a123506f40faf12d311290794028013740ae5100904ff0e0b119a0e280497118d06b2135806fb09e50f910b7a0db30753058705ca08fc0c39096d00dd11de0c14054b113f135a0dc90e7a0f7f0fd913f60904090a087412cb09e71238011f0c3a0406111408ce09d20d4c0f6701a00b500e27065b09eb08190f970beb054f0a9f141300f307a712aa136b101702ab104f11a011270d310eb010f001ca04ae104f042c12670479108913ac0bb00af606450e9d0cb60e7610850eda02bc0db200030534137a01f213a805ac10d90d290ef011d40a63036f0ce50af20c9e0d670f770627021d0bd005ef0f55105f06e509d609be13c100cf002c0c7805190620038f024e0ab813dd020f11a60b100d880b5f0df60e1d08980f931423033411bb0a75010e129210ef03b10d8b07570d4f127c062c110e000411490ac911030d34027c13c512fe0be3074709270ee00d750f2f038f0e310abc12ab0a3803a005a906d10c540be60fd811b5030405e9016804b211ed08f4064602e700a20d430de205960313048a0c2a010404c30cb113e7099b095b026c03f203820af805440a9904200dc71198099401b9007702460d8a0fb00351065713f504320feb07bd1248017813ad058b12991258038003f404130f11112a0cd214200c9b0054061302ae12321056121811e90ff50d6709f8111605de02fc05d406000ada0d100f6b0da01015045d037e02961190007b0ef000bd122c13d70de6065d0aec0cbe033f0615044b0af112ca045f05480517021610050ddb08690f39109a05f80fd80f3313f71160075e08470b3508b912bf098f0384081a05cf09730f9f08210dd7098d0d8e10db0bb80cf90b2a0e9a106e0c4700c5132a1257043a06d20752065f10210dd7
private def s857_f428 : Nat := unpackTree pSplits10 kSplits10 0xbef096301740c810910000d0754073008640c4f04360207130e0c181182052b11500dac0a660c1a1088094a13dd023b0fa00ed201df066012e307d809de00fd1218106206c70da20acd09510fd00ce006000de11161034500db12c20627053813b903ba0479010e02ef0c51090103450b76031a13b404c20a840317131300cc0c67061604ae137c0c54016b02c313460f1713b9057b115512920fbb02960ed40360081b0bed02b0110808900d7d0584011412691081073100aa06ce0a66079808570cdd0da00466053608650bac0ee904d5086e0e50130811de068f0a1e09b00a5311bf0583044d10d80b9212220a7e014603140e1705d21273098e081b0d75007d07c0021f00ea073001be046002c00f320d17102b0a9d0b000a4b093512c203ca017b0e03080d080f0025066d0bcf0ce00d9f0c2b030f05880379082a0c2a093704a1033e11440b4b0843018404270f47041b07db0e0812e812f501b50905114408a10c8102ff09c108b0127a0b330dec13c105820f3d0cf10e2b009912600f8f0def00fb139a07740d6b07b804ae04bc09e404f20be2095f141e0845076b01f5087b0ab7068a09f5061911d8120303fe0c770a730a5109bc06090dde03bc065e01bb03750d4d0bf605e103090743061511d70720031508091283049e06f2132e12640bda13ed052c001e03ea09e801d20f810db11094077809c900e80e7b08bc0d9d0ffe08b802a308f508ee09a303a508f0009f13ed08d906c50d630fb3100201e1087208be0eb407a1006511190f2b0bb30f680e43066604d31274039a07850eb50ecd0dae0f07062107030ce510ac020b0f8a0e6c0c94109a05a6065a00b100fd076b02410e3d12f206d60a7b026b0ea80ecd08790bc300af02a7002c0b080c8412b60f210c0f01860ef800910e5c0e470123102c0e8d12f607120b8e0eba10880b880fd50d7d0072053a12030b6d0eaa0ad2128d095810f00b0908d3021a00b4110d0c880f810244125d13920cf705580a9009180a170c591311033b014c0723005c0021065813eb0a2a140f11fa12310f53122401950f3f0fa9006906c90d9704ae124c0dbf0e0a02a603000d910f25120e055012440ab7101506aa07ae10990ea80da906d6101c0ca7043a086d0bbb132513610bfd03e3015e103d13e80cf20c960ffc01b0092b0e1d100c041a123702620ff41110062107280e450964130505de0aeb03a405d800a103330247084f12f0115e009604020de311a7117a12c606d700b504fe093a0caf096e12730ca610780c8f0e960e7103fc11910006075b12800dce10a2098b11fe1281010b088f04800d09099c048112700cc404110f5e0b250851124608030cac005906f6071305d508b008cc0ff0090906ca007b1072081e09090a2103dc070d136412b305d70c1513c00e08034e059211c21276128005800a2c0cd411dd05240eec09850f54095e052a11520de80a2e13a013890ca910b105ab0ae8003d12f50c07034611c503320d3d0ae9007d0fa40a50085f07180ba3130c0e010662034c0458100f0dc4062c1167111503de0db304ed04f002270f36111d0f2a00ee000b058d01f00459050d06f9083f069909c2039107f2046013d50d2a0bbf05e70829034a0979003a1135142d01660dd307e0015811a811a00cb2115705e802bd140b0db50f43016f0f720ac90f9f13950773037f04e80dd2137a0ac00c170d2d091605de07a60c9005c80dda0e43022f01fa07950f1305e00e490ea60fbd013e0d960db60c3b0a6a13980e1810ed0a1908bf06e10df8017b0445071a0ebf079013b60dd5089212b1133510f70946038d0d480629131c0601070811d708230f45120d08780bdc116103d903fc02f800be11320d8d0fbf0d29046911e803c8012e0d0d01820e950246022101c30cfa08f8125407ba132a0ef40cce02b601b9048702510b73130610220b6b059011620f4f125d0ebb103f0d9a072905390d29093101be095b00b712510b900c6a07c10f9804ad075706750c3212180c5911280d421135095109140a9d0c110b7501ca030709bf109e107611560337109d1080004110cd0d41065b13f001660faa09f600310e0d06d8086107e5089a06c10dd705af01cd0e4313a6089b109202970cda0cda06560f0f13610b67026112ef0b11050d045a0252001b05d511390f670e2a08e60c7f0d120d240843071210d90dd4128800f00e97112808f40c3513df00c4035b00401133044f04131429057a112612e812f6010b0f04101b06b60e1b0cd604960dce0dd7044900d006980f2b02440163127f0a1d0d56087f01e312760a8d081e02e20e13083708e41036026a0348126a0e090cd003500331109404f00dc605580aea0c4a0f33033303f304020fb401b41317020f117f
private def s857_f856 : Nat := unpackTree pSplits10 kSplits10 0x119313af06ea13d10c04093107900b7b00820a0213ed06b800710775050e08f2137b0afc0fe2095400f1008b056c111d0a4a036c046708d201520424061d01aa0eff0394106d0ec0120e0ad508d80155131c0e8a05340786079b03a211410c210c5b12af008f13150fdd076402810e420a4408c705ce0f7c005d006d02e0111e0a1a0bdb04930df9062a0a010b7707080b4202a407a30ac50ec106550a851236062610870cb7007213fa01d30b6010450664106b048b0dc304a6135d03590c1207d90d6d0b0801ed0cd40d3e07a10e080f6107c800e3033109cc071303690a45031d0595081e0c8f092911c70485108f08370b7e04c00c1211df089113a90a0204d30913130f019f09ab0275070105910cbe12b6136b127808b108a8089f09040e110987031d03b9095f0eb70bd50b1a061905d101c0042c09450bd2091e12e30576028206a00f3a0e6f08fb0a71135c012b01090c1101b60fbd09e30e4a01e30ea10c5a0cdf005e036201a505be13c303f40d5706e30eee0a5310c306aa071704b505020a1109da07ae06ec048110ad09201293050b07a103d804d313e011a205d305010b360f1e0753128211c011ad04c5086f0b861076115c1059028c06310db2075307f10b9d0376037f08df098800ae11a10dae03d406b10c49094f089a11bb03de0a7b0c0c0b8e06360a8510660bcc0b4e02b413ad0bb605be058e0b920c8e10fe033711bf065a11a30d8409ad0bc80b4704370e050ba3048e08830a1c0012022a033d05f0062608d0095a055b01d20b9a039f0c2d01fc0079047c03b105d20d7e024f10d80b4a0b44117a103a07b50cfb0457061b00a301bc13a703c105e40383088907e801740a0511c50a00139302dc0fa501a7095b099106ce08c000880a570143101d04cd09fb0ae00f840517014111cf06820f1b0bc406410139033d078d0bb706c10abc0e3904ee02a206f50981018c03cc0b18040d05940b4b059b0a5a0b77120c08120e6901740e84055102d20349028b0c640f5d09dd0af60da70c601263132d0f6d06e302490dee079d0fe80c0301070c3e133710140b56071001380c0b11670a7b123d10580d00117602bc0de20663008d011c08b00b66076711f10fa9119b08dd08c9112512600043141b0e3d061d12250a4410280b1610b807e808b60cf90616012b0e1b0db41154002607180c7c11e90b8c101700b40966088801df0e7a02e4081006f705a20fa013a9027e108306d409b80b4000e3092011b0081a0b98008d120b10200fc60153097807f5068903f50b560c66071c099f03f707a601130a1000100840041506e3076303ef0dc60b1311860bb212fa054b133405ac011107cc026e02ed003c006c07fe063402a204a908d60ef9005f0afe097710ff1146029708600de410ee0b6e0b75032c116d0f45054b0fba04af092d02a1089204cc0b4b0fc909d011d10f0011a80cc501d713f7068900b90db2024006f30f0d13ea00d80b39058f1005003f070c0d5f037d12480b5c11b002f40b1307530e500e7f005305c207dd02fb0b0a0c57093600f908a309900af50e7813c306ee06b90106024a0e740ce712ca009a02ed0adb03a601850ff602470ee90c3504de0bbb0ad6006e055f0db1137510ad098313760dcd03a000660f1d0a2111a50fdc0aab130c077a031502500a4505e9018609f30a34125f0e770b41003e02df13540b9a0d570a8110d40d8f12a706140b010db00f6610b502dd02c7142a0c4b04f408dd02f50b620ed907150c6c089d005010e30f9601a60ac908b40c880d0f11c6026f135a0b4c101b026200c4052412190fd00b0a11bf02c60e7104c70fa60ea9014700c50a590af009f60b3f04eb0a09119104c80b760581121601480df70ccc122812bb0aa30de6051d110c0b7811ad02c60bc1036a133711c90727065e03991245034a0aa60e8306fc0c6c07c60659063e0dd20ba70ff60d2c0f6e12c90b6e0a6f00ef0a0501db115a0a5e03b200fa127e09c70b620db8007602b109850f9b040d01b50234016310fe082f034e054a0b24018f05fa0f4a008f009d047703690fb50e90124c11d2129a0238135a070702100c750c610c4f016709400d2500950792080d0a3101420b7b133806e301990bdf0f24104810620c80126a08e100ca0623070c0eb7112113ed07070feb101e013a048d0535078d12ae11e9088e0ce004be101209b00a7111b5069e12cf084e027f0df00b4d03ee13a90d2e03b110c9013b039d0a771039113a1350065610fe077e0ef200df0bbc020807610f140967092504580bbe0c8e06bb10cf120b081d136e04f2031f08fc0c050e5d0be0114a013202bf09e20f0612f1086111be0ae80f86025713400bce03b210df08a70dad096205df023507d10dc30e73040b

private theorem s857_step_1 : kronPowLoop8 s857_bp 5167 sp7 14 5167 KBase 1 = s857_f1 := by rfl
private theorem s857_step_2 : kronComp8 s857_bp 5167 sp7 5 5 s857_f1 s857_f1 = s857_f2 := by rfl
private theorem s857_step_3 : kronPowLoop8 s857_bp 5167 sp7 14 5167 s857_f2 1 = s857_f3 := by rfl
private theorem s857_step_6 : kronComp8 s857_bp 5167 sp7 5 5 s857_f3 s857_f3 = s857_f6 := by rfl
private theorem s857_step_12 : kronComp8 s857_bp 5167 sp7 5 5 s857_f6 s857_f6 = s857_f12 := by rfl
private theorem s857_step_13 : kronPowLoop8 s857_bp 5167 sp7 14 5167 s857_f12 1 = s857_f13 := by rfl
private theorem s857_step_26 : kronComp8 s857_bp 5167 sp7 5 5 s857_f13 s857_f13 = s857_f26 := by rfl
private theorem s857_step_52 : kronComp8 s857_bp 5167 sp7 5 5 s857_f26 s857_f26 = s857_f52 := by rfl
private theorem s857_step_53 : kronPowLoop8 s857_bp 5167 sp7 14 5167 s857_f52 1 = s857_f53 := by rfl
private theorem s857_step_106 : kronComp8 s857_bp 5167 sp7 5 5 s857_f53 s857_f53 = s857_f106 := by rfl
private theorem s857_step_107 : kronPowLoop8 s857_bp 5167 sp7 14 5167 s857_f106 1 = s857_f107 := by rfl
private theorem s857_step_214 : kronComp8 s857_bp 5167 sp7 5 5 s857_f107 s857_f107 = s857_f214 := by rfl
private theorem s857_step_428 : kronComp8 s857_bp 5167 sp7 5 5 s857_f214 s857_f214 = s857_f428 := by rfl
private theorem s857_step_856 : kronComp8 s857_bp 5167 sp7 5 5 s857_f428 s857_f428 = s857_f856 := by rfl
private theorem s857_step_857 : kronPowLoop8 s857_bp 5167 sp7 14 5167 s857_f856 1 = KBase := by rfl
private theorem s857_no_root : checkNoRootTrinom 857 5167 = true := by rfl

private theorem s857_frob_chain (hq : IsPrimeNat 5167) : FrobValid 857 5167 857 KBase := by
  have hv : ValidKronParams 857 5167 7 := ⟨by decide, by decide, by decide, by decide⟩
  have hsp : IsSplitChain KBase8 7 sp7 := buildSplitPows_chain KBase8 7
  have hbp : s857_bp = KBase ^ 857 := @fastPow_eq KBase 857 (by decide)
  have hq14 : 5167 < 2 ^ 14 := by decide
  have hkb5 : 5 ≤ 5 := by decide
  have hdeg : 857 ≤ 2 ^ (5 + 5) := by decide
  have hf1 := frobValid_base_fast hbp hv hsp hq14 s857_step_1
  have hf2 := frobValid_comp_fast hbp hq hv hsp hkb5 hdeg hf1 hf1 s857_step_2
  have hf3 := frobValid_pow_q_fast hbp hq hv hsp hq14 hf2 s857_step_3
  have hf6 := frobValid_comp_fast hbp hq hv hsp hkb5 hdeg hf3 hf3 s857_step_6
  have hf12 := frobValid_comp_fast hbp hq hv hsp hkb5 hdeg hf6 hf6 s857_step_12
  have hf13 := frobValid_pow_q_fast hbp hq hv hsp hq14 hf12 s857_step_13
  have hf26 := frobValid_comp_fast hbp hq hv hsp hkb5 hdeg hf13 hf13 s857_step_26
  have hf52 := frobValid_comp_fast hbp hq hv hsp hkb5 hdeg hf26 hf26 s857_step_52
  have hf53 := frobValid_pow_q_fast hbp hq hv hsp hq14 hf52 s857_step_53
  have hf106 := frobValid_comp_fast hbp hq hv hsp hkb5 hdeg hf53 hf53 s857_step_106
  have hf107 := frobValid_pow_q_fast hbp hq hv hsp hq14 hf106 s857_step_107
  have hf214 := frobValid_comp_fast hbp hq hv hsp hkb5 hdeg hf107 hf107 s857_step_214
  have hf428 := frobValid_comp_fast hbp hq hv hsp hkb5 hdeg hf214 hf214 s857_step_428
  have hf856 := frobValid_comp_fast hbp hq hv hsp hkb5 hdeg hf428 hf428 s857_step_856
  have hf857 := frobValid_pow_q_fast hbp hq hv hsp hq14 hf856 s857_step_857
  exact hf857

/-! ### Frobenius Certificate Chain for `s1277` (`p = 1277`, `q = 7879`) -/

private def s1277_bp : Nat := fastPow KBase 1277
private def s1277_f1 : Nat := unpackTree pSplits11 kSplits11 0x10006000f0014000f000600010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def s1277_f2 : Nat := unpackTree pSplits11 kSplits11 0x87b1c3f0c6c044c0f3d02c4076b0be709961c8705bd05f813bc17c70546007301411bc51968038f1dcd16df0c12081312c90ef618cb1c601bd206b6146d168c136c025908240517037501e6022a034c1abf0c4f01c407ec108312d510e3156c0d53038d13db0c8d1a851444000c0dcb0878052a0d5e14830962116c01d81af40c781c9805c0100a084f169b157a0a591611141419f01c3c1ae10eec1d260aa801d7085d150f00810b3113f80a930db30983123e1030106f081f1ccf13f316ef0758185218d313b0181219e90c2201b406c8147b0d1b0624154c14540c19142317870996028102aa0db10890064b159a0ff811861c5a120819981008034c1c4003441b1606d70a491a950b4e1cdd1cb91df014170c73103401cc081a1ec417a207281a730f41099b0739046901b41239139d08481dde18681e4708620d3e01e91b081ce318bf1db5180a0eac0ab01a071e620876154a0b9f01b1006e1dfd0a941c201eb512281328042f1b270ce810bd1b7218191c32125b01b50b9006a1028910741cf103720a811d420bc70f791bc00cc01b5b0e83082400d4086e13e200130c871c9418e8167e15d501990f28062c12ea03b01a2f120005100e1f022809a415a3120f03bb06c704a3023e0ce5182716fe0bae065e02130331000f1449091f1a5b08ab194500e911001a5f16d10aa10d741e86081a0dbf04c10fb509c415a40d8503111585077419b81dde117d0ba50f7a196f1968172900f4156908900c8f03fe0b2f1b9a14b70ec815640c150c491121192418bd153919d71001006313351d78196d102d07c70081149b1507011d14660127048a0eef1c2e08ab16ac1816122e146007aa0367140107d31da90d75022e0c411c7d1cff0cbb0ece075e03880f4d0d9d0d500d4704ae1ea713f51da306bd11150cdd11161680115c1aad164c15b002770b160abb021f0ca714dc0480020e07080066162e1bcd04cb0b941a76042917b4008813e5185713c0171e1436133809701ceb083a04640971181c0dbe08a000930f531a7f058d1e9c0b75030d0dfb12eb14fd034a12f5138f0c5a01631c0d1d1911710abb18691dda08320a011882124c140b19ba155b083c19ad181a1b2509f701de1613187517f009600c321d620d4b09f80fe6004218be14ea1d2300961cd306f315ef1e96119f080009f41da503db177f0acd17090677176f1a9b1b900c84093c1de1109700ac19be14ed106606b21719095500141a21074d090304a114f31d2e199200191c890ca0024916790d1f004d04dc079f0b2f12c40314072f0c46061a159712d803cf0f801a25081503141e1e13e30540079f00ae1c3010921dea16a01b021c7a09e9159d0fd2118a17b503ea0ee30d27016c03a70ef51d6119bc18771bb903771ebf1207010b0ef806800fb915c303c30f0017790da6187a1c740b7a0fce1de300f8044a110719960ddb09ee098a13ca151b19310479199d0b83110707240f8e03d70a0e082d081302d10fed0c411eb005120e8503cd0cab0f5110ee0d4a0a19062703140d270031027b0103185112020fb01d230f901207138200091a671740073b1336196b048006c408d10692124505e21505148a180b1e7d096d034a04ba0c520cbf143f02820a2b152d1bf9100d053710d806110eea0b3a1c4316f00d970ebe0bab1689195705c603721214000e18581dab13271c870d2c199013a311ec086c1bfb1b041dd6037c0ec60373115a18a317f505ca12d70e851a5f0b8a037f125514391c0c0bc21d2412cd02db195913d313720022020418ec175601ff0d5c136e141d159c0aa3044d036c1b9a0f1d1ab110640f481b7a11e1150217c80a6100a0143c15d9045c07f61e9602ed1da611b51a0908c8184617b10166136f00b907bf02a81c6e08bc065a059309c01c320c0608511229195f06940e5100ef06cd184d1c58168f0d941cb90f5c11d70a1d0d2e0cae14a21c4c015d16f41a331c7c023f1bba070f0ca610d007990d9d0eb109c1108e11c0152f16790c870d1f15971bbe070914f312bc0ade0324103d0e0a04a91574094c19f71dda12050c1b0c1d13e0015f19b70db816301b221a63122016a607e21572182901370a0c0fd00f7d0a201e6b13df0d081b5f162d0904124318c51d4b06f9146c193e1d6e01621e1f15fd11530d8411e1077d15de1a5c058b182d0f8b1d0914fd162208de165b15b81e9212d50871167217450be516350bad0ef518ad163613f608460def0ba617b01c6306521d470e741a4407bb06510a7b0a6e0613139a1d1416e10d5f1b241927111f1e620a070b6312a91b841174121b10fb174109e503ad189a1cf31486013d1e2202180b31097909e81e5a014f1d2305940a8e1cd1098a1e2914a20a8013c2029b041c1c891299105c177a1d3f17cc02de198113d30d3905ba158f0dc61d4f096e06e413fa16c7066d1bfa17ff19fc1c85193914381bf802c3008e069414f6008d10e0024c096606200e8116130cd918d40b44154518ce09ce1373100505bc1e7317fc111a18971e9404f70238128b1c460fdf021207e7134717811e731c000974064719fe1a940d8619ce02480b4d0c8906aa13c909a004c907b813fc0954049d1ce70f2719cd0c441a601df102c91b9112090b41034d1d5c1d861992070e06090e9614cc067a1440051100010c3719720f671bfd10421726133f0a160a52032419d00a7618d3183518381545062a0c91121f0b251c82171005a60b831b860f3a03ca09d01597168012db16a90248086514e6015d16cf16250061015e151217bc08c411761d1b16aa19e9051d0dc20aa90013147c036d047e020305fd07ab05a017771a3600c108971e3e0b8c0cd21cc6099710b216950534137716e91c6b03c011860a59130815e8110500231bb5180c1b7d08c20f04182a0207165f08f807ed01c90fa31e36096902bd0ee1092015bf000e1881139e08b30b330d8a0f331276154e06240d8c146609ef117d126c12921c1716a208320fa40fca19731a7e04741ae206c811d90a9e17eb15001115064c03ec07750fa81e5510d1084106a4044c1e6213e70eb606a617a1060704960ff619a20e03160718b813ad12cc07ad08ed1e8e1044014b1a951bd31bdd0e821d011ca2054602f31bd009aa1ca811cd0b8b1c6206d60bfb122507bf07f50f5214491b8706b9157e0a5511971bf6011c13910b3c034012e803200727154716e31d5018ea04970a2e09851513142b00a906b2095b19f4196f0c6a099a1c111a5419eb112511a011b800fe06770eb403e612cd1e1d0f7d02cb085e15da19f1125a106f17e50483197d02b61c4a0198022818e616e205a50adb04aa17d30f3114751ab116031dd607d906740b77137f1c7d18de1e3210f908cf16d304ee10831d161c5a038c1bd80b120e700d04038704011c5c0ec217720496147d07ef1a6a1afd07691b951af50e61196906a315bc1e51074a1eae0dca03ba062c0d050c36019f1801167019b30fc2136b04c714bf10dd1d3c17bc1ba10eae06401b75035704b21a80050f1dad014f01900c7406980b7813731bb018de0cdc112418df07fc19c0
private def s1277_f4 : Nat := unpackTree pSplits11 kSplits11 0x32517d31238171107800c7f1339027f156e1cb413f10d0308310c6c0540009d1cdf1af3101305b8135e0ddf11cb18fc09971eb80fb21cab1a2f038d09f306fd174a1e030fde080c00020b9f16ad0e16065e1dcf0ecd17c4145e01b3012610f20a161ce41e4a1ce803861b6f1ec60b1d011317c112a31b1e04c60a3e16341c49148d09a301200f39035611f90e4009b711441db10da4038215700ddf01da0e4d14fc146d0c0f003c0b581dc10d140a411b130e1d123c0e9c1a341cd712421c4a093f0fb2074f0911065f06e307030b4f1e7f1c91197907ba1c2219fc010a154114fd03670dc8042d1414154f0d3d0c180f7d034a1b180b5708df0ab10ded0c1f172e00091c3b0fc61e4b04360c6711ec1b5c096b06921ba2125008cf1cbd0470020300ed0c4d08bb18f6174a0576175d149606ad0a0310ef19020b83190600c3110e044b17550ae102e50ed51ac806b10e4018ce0ba117d514db12b2186002d618d31860115f1e32106c0495041a1a9012790cb11c2d0ef30c260ec407d405cd015b19bf05d103200ab514fb17a6107d01c71d9f0b5e0d3b06e008960ec0029a019b0e18194d0b6113a00d7213700b920c2413570f1c01b01c410e4913f703a61d690bb509fb104816750f2009b40e3b1d941aa9085514211e82103a0be513aa1cc8070119d7081b07e81b4d0b411d8311920951067e149c17801c740e6a150d1098154e1a6e170b0ded060109f80630127300e40ff719bd0d8d08ce00d41db41ea30b8b1a9c1a87096e1e3c027a159d1c5b012a04e81b86122d1698175204a91a60142217e50e5c127c083917b3014f1ab4155e02fb1884007807961be4170514b0054a037506b60b540f22000e18e2141906ff1c0b08021e0f129e0f640d840a7c1344093910500ad212af1b031e97087f0488093617211bf4009f116715360ea8166704d100611e800c790add100a14450ed61de411230b36159c138b08470dbd1d7d0ad5066c03920ad905481ab318e6154803de1533115d16a30f7401171e6e142f00d60dfd078e0b8405230e11104a02141d9603e4184d0c81114b1c3a0d8c0c801e90192407af15a40aec15170bc603e01c32026c14f2138f159e13801d8305c818c41b351aa200651b070f980c4012b3065a07ba1cc50dc719c601cd0dc51db91e4200321da11c3417311214160203990a97058a11a31a7c06b301dc020112741c7409700cc10be2115306da15701555161a03200574093c157b0bd503381c411e2211710d3c04350ffa01c408dc126e04ab0d5201b71e33164b1af202d51ac418d911d407151a8e0445194c09af16101b810a5108e711911d5f1cfb0adc02770c1516ae1c4207200e9b03e3117b004717790c3708d910931c68044903e31bf318a20f920ca907300f871d2613c7090c1dfd0f84139306fe00220ba9099906ff0d181e7f02c30f391a910e881b7406cb0a0a12ea07a802f9133101fb017403870d3a13471e7d116d1be104bb04a504e81aa0083e1979117e181803531c171d0d0420038313870aef1b2b01fa10680d7f0d5a05ff09fb14a71b86070a1be00f0115b300bb157b1ab814ab0cc71805004d11800047120e15a407450e5f0e93144f00b8052705cc08291ad30c65135403b415d91a891c4e18620a53030d0b2e15c2082f10080fff0154132e11ec0c31182b0c7511eb13bc16861d2a171b05a7117805dc0211196e075a10c01cca1ad311420f9b19c90e4f014a0a2d12331c0a021b0d4b037503ee08b713b31d4301c90242032012330cd9170d0aac056518340561156c04a802371e45150e0b9b061206fd1038183c022808ef161d0bba0ab118dc06481a6e1d901c5705fd001e10fa19a80d2e1d79139e172f1b490cfd0b19020b02be02020bf40206154b00eb1da01516009107cb077f085603f00d60100f0e1c004915411b150b2512a01a3312741d4103711914162e15a109cd1616106a060109450aac01f81ae404fb02b4034b13cf0d840a3311031d690e3c1d0a1d3707ad0fbf1c5c154e05af1b7f012215aa15f90abb0775020f133208531b6305561d4c099d133f172b155e09570c6310e60afe1d17097f0efc0f521079115d0b0c06cc063c12aa13d919e809070ccc15791d3003671b110ffa015a06fe1e54070d1c5c00f80ccb180e083712c604e3043f0f7c01fc1b69181a1b4219831661167d0a2003860b1d1ca819f516a4079314ce06dd0a78100514c91325025c169f07f81b15000c1e6c07e8092c02d6103001120b741a1a0ac6084e1d2c17f80a2016f51712179112881e020d180ab11c2b03ce001a170d0b42183a06b60c31164903121d9d1aab036711db19480b34155507351e77000019fb095c11680b5515521ccc044817350e3d162f121b13581c5708e8095a13cb0f6a1b7c035203901bc01d041d0e15cf19df108604f4042711b8014d1a860aba01a9076404ac177712d606181a7c069601a9117808c20ace075a13970c9c034f022b1b7414e600f000080d68083414d817ac1e0e08fe043509f80d2e0a9c03ea1e221be2026c08a602441b2501ae1bab08b5037402311de7006712dd0e160d4e121f12e81eba08aa16e9077b05d1114a17b01c0d0380129f0b8500ae0bb414d901021763001f157a192b0e20196217b80d00126506f510d60d1e16e011d3017d17c91e920c84062a06811c7b0ed50e9b19aa01290ea9035a1a1918fc19f602ee07c80fb307d41ebc1c2907d01a3a061e02761242066117d4063d0fe303a9131e180810fc04101190188c054302a40782181c001319f6188f1445008a08301ad21c87086f0284109f0f1d0dad09d209f41afe0a1c0cda030d1a13187712ec12aa1b350b02195204b00cb91afe1bd2167d043b18ea048017b8197515d4121f045e04720f8900ea1a5f0e7812eb038018b60f660f1400b109841b8f1a840c290e350149193614131085080c133b0f5c13031dfb197417c10a820a091cb01451004d1cab1dd41c1d105f072b13230c180c0f15b91109129d0d8c0da61582085b091a12a501c00ec712e90039078402701cab058a0e5310a308410bfe15e900910cf0081f057b0ade07a4110908ea0ae6002c118a13d504970fe000de192808031d591a8411290c3b1c5300d90e0c0bb718ec0c6219861e9c043c0aee12850bd2142b147912ac09a90df901ef0c6e07a614a510b2111d0fe414a718ac0247176f0a2f00b60ea90297172d19331de703f60d1b156b1a3c0b2a148210130e2502f110c50fc509b205a61625096c18cd18de157b0daa0ccd102b1ac904e00ee107390f3714681e13154d0f971c5007030b3c192a1042158105da05931805127d0801088508dd00de0ece15701a4f13e81ab90865139b1d1412fa07d411331ec01e0602ec1e32147f02801745178717f6156c0604130b0dcb0e610b281caa1c5b1c3813dd040d132d1be602ea0c061ac400a804c8002f1caa1e8008461364137c004514db10fd11520cbe0eb81503127f00e509e208d810a11a6f020707801b051af200dd0ae415590a8e03191e621138068a00a4114907600fea0b2109b30d7a0757036311430aab
private def s1277_f8 : Nat := unpackTree pSplits11 kSplits11 0x1220fc513e30bb103780cd6150a1e620b32127c0a7905f31790013b1c3900b404101b7105d8184a139313a6112018b50ac31bba14c515360599096d0c5c117418ca0e640e1700c014f410a519071a9e04890c4718e0107203191acf0f1006e9113019dc04a00d6d1a3310610657043d08b402da1022195704af058800ba10590c2b150d01d81842013b041918de01cb16111850084d129d13bc1e24123f15270e5c1bdd16ea1998170710c7177904ae17e81c9e071807e903940a7a1df714320fa0100309f800c9186a047b1a8d003c02f01404124f134b14d509971e630e81184e1de0003909bf02871a0911a0035d182e02d1074705ff140e0a3f03730dc718cd00181d9c0e9305e810fb0435090d04d717b3172313711c510bb013cd06c3136111251ad11744022800230c5f103203b800fb1e22058c01e00f82140c08050e570cb409e31d340700053900b9078614800d15099511d71d400b0e123f0c00108e076403bb11700a321a23191f18ac083718a1074808ef0b2f043818aa15df155f0f930c96014c13831b0610341e3e0be0125217f612c304ac00e11c700fa91142109910ef09231c9e03de030e094a02321c180d03186311910abb0ff10a3405e705a7101e1c5f0ec003db0b0c080f0a750b0509bb157709170c4d16ce1e9804230e920f4806a600c7158d0fea1a510c8905ec0b5513c90c400ad0046b012b14dd013606001c7c0ef01cd91c710a9711210f6206981cae098c1522016b0caa125a0f5b0a19033619f517fd019c177c08330f841c1d15cd185012b605ac0a4d1a2e1d0d1db417e005ed15f50fe7179709f71aad17c31e820ea712561dba0126046d14671daa171a1ccd10c311f7074412a9048d011c0bf3010e147d193414fa1bd20fa10fcf0fda1a5f139f04860dc0038c1de70a2c17ee0bf91e2207e30b1713f71e620fbf190b08dc0358083319bf1cc205ac0ce816a418aa13fe07b9199e15760acc1db210e800fc013709a10b73055b192d19310b5215c7104919180dfd11ca0fd81c6f1b7c14d502af0e731d8a171201681ab40b0606ff0378088f1b0c1ae514fe0b481e3305421ea7023b064e0576010015770e3a041b0d241e981ac309c610281e9d0dd213e40a310a881a7606df0a9c03cc1052015f1b54061600a005351446015b180a09240b91157d014a0dae060004941d770de80d911a9c1a1c10aa016c1d2e009700940e8900970629052d0ba30fec143002801d9917511abd091a1d5b10491c9703d00d811e9e1de61a9f00b01b6503c50a6613dc0be90d4f129215a606560164146106f61eba0316084f07da027b0297120216b019200759010b1059145413ef015a1ea1017a167414da0cd01b4804dc1ab51744099f099203d71ada11e40d58126605c111491d0804430f2f07b308cf0cc7012a01280ee009f7148d03be1418008000c7195f0617056809270e361e6f17f51ab617c81d021b16019a15781b2d12b707d800d10a95108a116803fd01660ba70e850f0306ef1abf0cec04880e650d021b4b0fb10c730b450d84135e0e2607700c6718e50d8e03d415f61c91158704d1194c166306e901940d3e07ff08f8024102ce0d2115321cdf121c038901bc1ab408c9092804740777016d19f61a04081c14f5043007d3085e06d915550a1400e60e9312570cbb124301d4059118f702fe130e169f01bb11461aef0fd11a5b029915410f3505a8178713311c3619b80d20054a04d515c91e4402700f8f1b630aa818c6198c15e804ad0222085415211baf0d6116d90a8208e011470e5511bf1bef1bad0de502a112671c72182013c801f31923044a102416351dbe0693156419b21e541ddb0b1911690c0507bc13df0eae025b030c0e2d1ad51e6318651d011cbd0f79174c071617a40465062700f11ea51a7807a6187705fd00840ab806ba161002581016037c10a31aca14111c1c0d9c0f9013880b201e0a0dcc09df083114a6187d0eed1aac1e2c00ef1db0002211fb045a1ac502991a1701500b1c0f130ca81212092c13ef0652160b086811610b6b0ff318e11c1e0638089b16e21a1109c519170a46131d02160db80d1d13481c3512341c281a640dc51bb910b816f30d051b9c1d1418b7089f13d40493132f0a7a0e23061c0caf0475104001b80468108a00c6049a00c1052d1ae30d8f18dd06260f6a0ded18ff02b41be50ad305b60e5c1df91a1a1aa004210031134a0a6509eb1dd21a87059e09d8065f088c1b891ebb1a39051e1953084404fd0b3f09fa13ca08c604a20c7f0dbb14a60bce1b1a08b7180b1e64166a05270c021e360a680d8d057d14e910fc11430bc71ad20f8b163c12c511ce1bca1e0919dc10bf031f1b801be615730a3c156019a01ad312700cae06311bb809e60a9005ca122a199f1d01175c163c1b9303ff1a4408aa1c67052c122c19931ada13831695136e0d4a0cbc02cd16f610c91e5d13c90a840ec30bb111c619e80247083019b31cc607090f7e001d01261b8301f90a0b0e53173501c01958124917f3067c00d910c80d700a200eb00b5e00ca061611c7039e1e6109dd159e0f7e00e81b0c0bae1e0112e600d2092013af1c241acd1e91044e10b60ad813a309db0f850cf01cc7070f0c0c1ccf1e5a0b4115e4193c12250fd315da04e801f01d6e0525031402a81c3f090207f50d730b5a0dc112341e971d711937195b0ddb0940097c1b4f07091ccc00771e4a0910180808760b2f068f1bb71677103119ed02da0eda001616f0043210e513af187c05be03af0fc0081e0225071e0822185c04971b04034a1053154d02a3013d1d9e19920f4501d11c4d07f7102406d00e1112f90310127012b5085502820f72041000141a4f18650b1915ec056e09ec18251c9814e20a48025601c40d761be1012d15ef033e10c819f41d7a0bfc003e019906100d5f0115120d0883048a1e5e10ca117f165801501b171e0718ac1a2710b7147d14a5149e0b4e029d1410137f1ea2007f05590e5319360ebf01e819b508d714cb16c81e4717bc056115a4089d1de5109f06f20b72126c132d1a021719185f09bb14f81d660229013a14bc04da03c108120501093d08dd085713f3128701be0e4004340b9816c11e1d111701fc0c5a17ab10c4162104f31bdc07390b4f0fe71cac0e6a068718ef19e2083a1b5c006a0c4702bb0f7414571b43189f123e14a815260acb0fb51234057310b90caa050f1e86013814671112012d106a059f1176053318b40e801b5d1b470f6600b2004e097c0fb21671173804180a0f05ab11f70d060ec50a8d15e10ea005ae0827166a02bb004d008302ff03cf080a1cbb08ca036a0f8a1bf70a760f5d0cec0f780ac300780936006e111217881d1410eb16470d50016b06d402c10cab0e701ab2032c00f8021504d213950ed60b61088c11ad10411d5b1bfa06530d751ca20784116b181e153f07e806a90384037509a008a915d911da0b2f07900d4616b8009010a102f610331dd613d415041087074713990fd01bc111d91d181d960b4503ce1ddd17250c3613b61c3c027e13340fa40bbb1d161959080c054308f8050315d0
private def s1277_f9 : Nat := unpackTree pSplits11 kSplits11 0x1da519f90adc079b0f4b1417128112670ee902241c360d9906fd19ef077d1c70180210ba1bf60b970f460c851aa61694198c0ae611db088618dc1aa00fb1033f1b9908f6106a0b040fb2151e10eb130512571e190a440ae6179008cd00f709c0115c06771e4f01f905a808eb10ed0f360c250f6e16980fdf098706e513e71df10f13148b0b1b1411095512fa1cc0027f1d7f124b16bf009312081b1b1c6f06fc194305570756068c085e183609460bbc15850eee0e3b035a0f4e1e770a8806210c2907030ba01c3d09ee0bc41282072715ed1d98108c07c615e419b109f61e571877153f120612de02781bf61d06004a018c150010c509bd112f033e19631ad10d9c0ef707e5137905e51ba71e641151026b0e9114de069d0d32017805ae0b2a1ac40e4f06b1004004cb118d198e0a081cd71796112d0ea40dd20a3e02ce011c1e1e19ad1a2a018d0e2f1e810d27156516f703a212f403f806180ca4132b0302163215610250013d089b1658104416631928101311af1d1b197b18860ef304ff14aa0b1819ce00c60cd80a3a0c8f14e50d0c13d4063d0be80da415361ac91a49132e120909e01c1e1d6f185a03810c260b6315470d860b9b02000c930d9111fe033809d01024017c0403116d0e650579013415cf04170dc213371a580f211b931a021832008f086e059f026b06111dc907c60e3c0e9e129b18b504711423112b1c3b06300d7b114c10451c4012a4116603e306a30c470e761c0603e51cd113560be30e65149a1b54044409fb07fc1e0406fc10c7078404bc1400028e15450034007e1889036e1caa122c16a70a80117d182c028419ff1187009715f7142d039f0f27134713431a2e174117d60815091b003e18f81b291d551697081c174e15051a8218db08280d44059a089c136d12941ad6191012e50b130119056d1275096d06790cfe0c230af0130c15a314de1415106e1454171a1b7013b91a0d18f201660e65080c01df11211be40b990b140eba0c3b11800bd00935133e150b15c915f40ca310121b7f15cc1a25147d13b2185f02471252168d0cd90b710e8e01960d4c1e4a18350ef718b905fb0b120820165e1acc1301177d03ee18d41e3e169c15c002e5074a19ee07f81b85127d04b903711d750866018b0dae072a0f9a0752089505a717cc130d1bdb070e1a6f1aad0285096d126a1ec00db20bd60a96062a147d07d21d9412b8137f02e408fe024719601e381a3315f40f9604de099c01040e530fe60c7a03fd01e907f91d4b02880bfc0ae207030cdc0329003d01fd0b281e621c4001921bf100d40d351172045202c81c951d220edd1cb912fa1c8000eb169e042015a30a0315710a5802681cea0eca023c103200e6179205b6000e17cc16c614ee1e940c7409fa19e100441c3c01b00daf0e9d1ec10e72174e1acb16cb0009161a1bd9159b196b0ce41b831b0f102402d10791123215d701130957029405c716b51d8103e5199117b70e7f07d21714143205391cf7197b0b5112c4003a05c30bfd14110b120fd41a461d60014a186b12fc05050e121c460c54067c18c11e0e09d80eea19101746076903ea1ea80bd61a2308171ba41e0318f01a931bb106cd129202b405dc1e440b0c14e001da09dd035f05240c8604fb011812fa1bf91d0a16b60dd808b91d81071a16b010c512c5080201f8079d0e620cc908bd0417139e05d70cf014b60a4c15e308c21871022117a2140116cf024e0cc807620ecb06041db311c31351081602750d31187914f413161b08038302020ff607df03890a28159f01bc15b4008912991d860e3e0aea0b9816330b15141c1a5202fe02a809a9112c00aa080e0a7a0fd3115a18dc168c157d15db18151c9d198901bf1dbd12da1da6197218761742070f06d6143d16af1c050c13188c0f3c02f907d7133d0e700e86156c1025005904ff1b431bdf0b2c1e671bff129005d31c7c0b380b200fb80d120f761c0c13290668031e00f503b503a81adb0122080600731dc30e0701e10c7913780f8018f60bb20050083d0b5706870d3d086503b21a1d0ae811fe1c7518c201450a9c1ad119581015003e04e101390ede0dbd09e80d450d44098d14b0125b0ecb023d09a50933193614cd0ee2149a1c1c04d908d609dc18e21829174900ab1b32195b16800fb41b800fdd113b1dbb0a290c4d0fbc117804cb012f1845159b1b2103a80f970e890e16134b194c166503d608c70c7c1b9216c801fa1315009c027405da1df1097a110c14cc077008d7091f0c41020e016502a418a704b00ecf047d01e6138f190a01d0057e17f71a230b890d99032b1039195511391d0c0ac70a250e6a12810f710c090c411e6e02010b8e064d07831c6a0f6b0e881d0e07361b1f0c6f0a48057c1a01053007e109551c7e12d618c4170f165c192505f11d5015dd1d10195e11ab0fe60b051e3c1c5f087211e1126e061d00f0059b103e1c9e07951dfc005a04bf0259194518ea0ea3173e0eff04ce127d13391119041005420bc90c1713d90965016c16da00111b2a1c1f13b607121a5a164a1ab5184a129f18230dc406ed0f25051e13aa0d24046819b1144917e51d63056812850937053a193813fa1afa01e2083019971bfd005104cb11380a560e22161e0f471a6e1df40eaa10ca001a0aa517871e9d087615d0022d1214102704cc166b0be5147706891a311e6f1bee15de04ac17f21cbb1dda0fec04bd01eb12f602b3050001d3026e1751156806611bd00e570bd9198b03c2142101fb1b0d14e6199002dd0c0c166e19db06641de708cc0e8d1df616af198f0d561bee09f30d070b250c66119107191d8103d211ac10ca056d087d16690883163111f412e01ddc092901a41ca20aec11fc1e1013bd024b032d13d918d2081713d010580e5005071ea312fc1b801a6200b11e9117c7038b06b70fc60e6a0cc605331cdd056d0b880f5f1ba30272109907d8017a1c09034c1e4616341af8010f028b09b50c610fe40542068d07980e630b6e0387025c1ccb17860cd615c9140313bd0e4e0e6611d81be319bb1e7212a0155717560235129b04960ac315f510e703b018a61a0d167216021e1412a0184b1cc21b6901fa05200d2a188a0cb901fc0b3a031c05b8164809fc195614371ae41e6615c611a80110001c0fa309f3198e11f3180515e5073c07ad117f166b12f70e9c1dd4024414f519830b97129c1a881500157002de12061a4707491b7c0a9b00a308690b370c70108e039e14aa0697006e0a31085405ba1b3818b1147c15ad1e1311d715aa15610bda06e00a6310fb03f6051906ce0c6a05fc0585079b1d9a05e9071a199317a91545098c11be0e0117a5088b1dad13a4015d033517bb118117581b6b15b215a6177a15a91d4013d80bac087e0e4b051e150a150903d21d041d531b5e0485118008f002cb0ccb12a900c719af0f781a2315070b7416c4122519a909bb1107046c193600f503d01967001f1df008be03d60a940c69089e15510ec6196f173f1b4f00230e8700ab0acd161b0ee01e16090a1a7f1b3e099e00b7032b0fac07b115ca0ac71b8e0b2c11d806d50f00179008f7
private def s1277_f18 : Nat := unpackTree pSplits11 kSplits11 0x19c2012907e312aa0d730911062707b30efa08eb11a211ce1d4f175d119f0f610d670aff16040cd1080b0f5613130e0f1e0818ac1ccc190f151000180f9713200dfd1798025b07b40c7f0198060404530ef01a510d3811f81c6703c5070c0a2101a10ad61c4f0606066813de087604da047007b10b1a00a0173a01a0035b03980239037b11ee00dc0fdf071d10960b9502801d7e10dd04951a1509511ab707b2043d0441094e00bb0ea80b73134f166e0d4e134d0d35043d15ec08d10a1e17d9009308dd054c1aae1a6a1de600eb049a0167129c07fe1b1804761ae91a951e5b0bfa1dfc0db41ac70ed400d80d121eb317a81da117f3046e18d7073f154c06061ad419ea1bc01d9703880c051d0a0f2804920dae07a3173d0ba714520df01c5913a40e1e0a2d1834198a19b405d1116009a71c1d1cf119bf1dda18c1164c05df14f71bf81445086e1bd409de08a0016713e707e70d6517be07cc08a1115c10f7017902611c140efd09ed1c27130f06f80bd516ed1d6617c517df11f70f951660187018e500d30448028a0bdd162a078f0f7e184615071910121b133102240bb7112614e50c4918800514086918280b1e0fcc0ec60444196e04d2132d1ab612150306090a094800e80faa065d0f4c08061cec0b69173c099318df15ff18ec08d304c1071807d61b8e151b184e0684135f11881e3b195a0e87165006e6062f05af0f471ebd029311f1079815fa12c60b5813dd140c0981116915c80ab60f171b190ffc17b11a8214101a040c74133717ba12a01687134219390b501d54048e14830b111d32169f08bd1431179004be18c8033001671b01000d08660c9102fe0f99005303050d6c0bcc034117f31022037b168b088f133c1aba1b83086e0b641e561ae313c90054148a11380b70048e06851d181c4c17f5111703ff022b15410a6d009e11b01afd02d81cd008de05f408171bcc1a6214621c46141e1c411af814aa0a491d040cc719811e541241082f199d067b12f5006f07bf182200ea0bc518c80c6a080a0c401beb19a10a7d16a50ff905bd0b1f1be8031a12d1130518da1e550731046511fb1cf50aac0b330080088515d81b9118e01c0718d00ab605e81a1810cb18bf1af811eb16fa169e077a0c440f37159812fc1117094e084c1b26015b1b7716160d450408125009f4095b16e405b700d40b930215103b101809fb1d6317f90eb61eb9129c157903f4092705f41c46139d0ad0017613a11d93133b00fb0dc50e1b03210be81a76150f1a020b4702db0e1f01611b571cb205d715681972124d19480e2d0af0169f0de01eaa080d1cd813f40742163b0b0918f712de0d6d17860a31095f078f05ae04c819a2130e0666130e18270a3e1dec06e007d91447041318930a2e1e171d2919bd1ded0d3f10b100e91a1213ad020b0368004004db078d1c1f064c139a1412013b1503158414d0040b02d809111c2d15e811c9103c0e6d17bb0d0807a711cd1af7176518ce1d6806db100a0d26082b09831687183d0efa18900aee0f790cef13ac14240b6e097a1b1b037505001de00042062509b50e090aff00ea175212200cd10b131837075a100702d80fdb1e670a5f0a01091915b405c21e7a1187174117331554088c151708bd1b0401b315c818120ae00f961c3d035e090514e00de509b00c4d0cba0bcf1d9f06261caf11490d2f13ea19dc16ec188d105517d8058c154a0a5a10361d5e0037035e0b4b182a00180d7f093713a81c3a10d80e731bce0c33114a1553005e0a3e0e8d157b183b1851020517eb090b06541a8301850d020b041c6a07b514bd0d091c20085418811cc40a0013981c31081102f5188408270124008617671d4d09480bc0132516b113be11650b5b0ff615971a3e143b023f1eac177a0d93060b0ef713781391116e01af0d850a810ae60c2009fa00a10b2f0d3e0ed815e21e9a0f1212fd0b5406a3011405090a4105eb17001d191a791ae51ae00b5a17fe104d13bf0d4c18e109a41d1906221c4318370ca8006002c31b0f1ac2143a164d118c1e1610a40ecb02d80d300c9b0db716fd13aa12570ce306d71b981b820f810e9612f610ae0b641e4417b903301afa028c0367016d0a500a7c155d02991167106818691263160e1cac08060504039c0f3403051b930d460a8416d905b117d80c3d04631e7d00351e4001aa13c003ee162d08e80cfb060d086b0a7001920534067708b618c71bf100ef0cc9085516b008d8077d160708941896130c1e000b88021a06a30f091bfe089d00ef1d830cde05a00e20102a00691d7e1cf91ade1d5a06901d4609e91d5e17e5067c0059032816a704460ad508da0b51088903ee0797145108ab054e0ec9010f18d2144d0596134d12c010e709ac07961bb406270fd705221c1213ea1eb012a70e2d177b1ac814b81c600995079f179507a5111118cd0e8c17fe09191eb802261cc803d21973141107ea013d158913041a8c0ff102a3073f1e5a0d171d98181014f61d2809d41df11448075d0b9b0e4113c714691579121714ae088510651db316281e24193d115700f81a0613a40d0318561c24074810b40a8d145c1ad50f2819da08b0145b049e09a113fd18780d37191000331bfa141506be163a14d71b2a0df1052011540bf004d0184e050006a219b11318065d09a30c65062d13c81b5206ad0ad81d30145a1a4e08fb14fe06f810d5076f1a2e120d099f1b87100b11c102441093078703080a411d981d0d1b0a18aa0d4d03c21a8a016818f5014508611e840c390cfd154f1a440be608c71530149a17eb1ea207671ddc0b38078f0c141678116300290e0c09241c7e16631ddf1d6514e807021ca004091ab112431a7e10c316d2075a07a413fd13140960010503760939031700ed1da61026197603a51be618ff0aeb0b8d0c5e1e56052d05151ba115130435143a0e300d2d0000129700141b4319d902bb12671a9f0509016e1e1b049e0a251bde161211e5128b03280bb71d0612290fb30c78142b13af1dff02b00017121b001b1d5b008a0c4008461bed040c1b8e064b038906140f041af81cce14411bed0bdc04251e7915191a390269066d04980b38126c1317115411dc093d1bca06490cbb1db711c7197e1d910343126f05b1095c03271835075409750521059e07f21b081e8115f40bc500f412c6051b17ec1a9d0cf013b61c081cee156d067804631cc5117d0fb50fc704250f4f165f1baa148108c70522046f067b172d063b0e15114013f817970e73030900e71c1a00b604e01573006c093e0490113e014a12eb122c053e0e1300c8018913e812de099419b409850f29075e0fe518cf187212720911099e15fb145f0f2b1be7144f072003b40ec10ec51e480b720a6d0bb50ba70dff08831c5d0f9c0f44093b1d1206601b5c186a130f08bc1e8f15b8177c054d19ea09cf105f0a041ddd01691cb9135502d807810cff1d6301281ec2175813221d6b1446042517911cc30f1913c80b9500ad0405042c0e1214c90f07024e142309080ca4029012290b200dc70b811e740e6c1dff01e01be00ba90311144903d808891d6209da013a064b
private def s1277_f19 : Nat := unpackTree pSplits11 kSplits11 0x1cd40a8f077d1a2917e30bee129003cb0ad4152518bc0bf419ba1ada03d502190e1311e1053d023c0c3e06f00c4711d61e6f16a41d9f159f177202c904ba1d6b1d541bbc0a101e7b19fb03fd018712e4115d06521ca10ca509110cfe085a0afe19ac15be1a590020130b01280548003f0d461b2a054c00ca157d139c1cc00f54017502580ffc14c9190b1e4f00841c400931014e14dc054e00b01b591e7004290081199e044500b1196a1536140b15800ba30164130104fc124d045807a414280a8b10d7175402ff0391054603500ae6136d0cf01adc092c160005b10ff908230ca3193e06720bbf0b32105d07d7105004260d1513ea12f4145a13d101ca1c821b101e9005d91dea0efe1ab8125200e408ec0e151d2f153913f504f41605024009d61b82012a12820790057514f413b108f4140f0b8a1ea114150ee0048a055307bb1d3514ae15cf198f1dc3035b0ddc1c7f040401951acf006419ce02c000fc1c7517d2156c127014750c4109740e7206130e061e30066202c21b120a7f0ff1167d0a9c02130c88107101e31b3115be1b7208de01960dbc1247083a10f50fb5163300cf0186091e1da906a701ec0f681bdf119616bb1e3d04e0164a19ee1d00022e1c9f1127143d111a1e791a4e1bf00533076d052005601494112314fa1dfe05b919e90fec0d601ac405390d5b157716f91c9f0afc0a7a086b01a91832093219b01bab06d0093e1aee0b581325153e07a2004718c5004511af131c08bd00ac002102d610f71ea4047d156b1e79182a06940c3f1bd415ff1ba01d1c1b2e075c102304bc14f9025c0f3a10f316ed174400d201d81e790c9006670be704ef07c20096085318931b47100e0fb716e1195d1c381d4d0da907e916020d6b197009d0014804b607e80f8c04dd050019200507008c17fa18c0057012f806a6023b08f3069610ec07ab13c01e780ec205be05e807af083c15300b8f1ae71b450c2d081706e110b807021c681ebf087e1eae090506e814b8050e0674017706e416010986072c0d500bd20d9701b41e70093001121cef1c1c02a41cf00efd0207024c07331a3104071bd205141619066809cf1140170e1d6e0ac616c500751df11bb51c450d73097b0e930c7a0f011a83174003121904032913bd059012950b2d15c81c7b15ac042114c216341b370f94089b109e11630610113b16e618321dea04c8012210e1011b17f51cbc126614cd0fcc02561ac90765151d080108790df215fb06f00c651cf7102e13c8093d0aad1aca173f0afc0b1c1498107604cf14370e110ab2087f0d6403550f9207740b4e17aa044c0b94039305cb07871bed0810184614ed117311931a5904b819620a8316a502e9102b17c31a841dec0ae401e50d95075b12ff08eb18dc1a6701830619030f0fe410d818091d531ca5066d03fc16d71a3d1bea1c020dc41a96097515e203fc1099078308cd1bf6184a1e44169a1e051cec14fe0f2b15f2197106d91ca705430faf11dc15640e2b1647038a1d281d4c1d9303740bd003c91b4106b202f709230daf195c14040b7214211e291a2905eb113a1c290aab0f8904910c5c07b11aa20926189005fe020c022b062b1930005b09551589115804eb152c15da0f8810411adc180c1abc13290b320ea41e5213ee1e6a024e144508080af206bb05a51e521af213330c950bf902ed09f70ddf1c4f0df419bc17640db3117e185404b30274099606290643120d14d71de70b4b19de00951dd00fe80a4217511a330fd913bb07440b341e961a0a05b714d5065b10d318970359171e08f10dc31e940adf18c208e30cc5184d01bb1ba90f180f8a0eca1a4e17ef12ba1241025916f611dc1a2205e90ac414f61ad404e116c00a9f072016b717cb06791b9802cd0c1c1c4b0bb614a10fcf11f81da10fba1756135a05ae1b7012460bb509bd02ec0b6514ad02ae1d3d127e1b7b136a096202830f161e1b107e0dfa189916581c0009271db91e7817e71ddb00fe17d10d2002f0042c1a5f113a148f18be056517b908bd0aa8136802021ea301ae068d1e051472109411a606f50880127a1ac1069f147611eb0d5210dc05b70c111afe04761af8166f0a920c0604ef166f02a9177b1db404e01abc0b6107d113ea0b3a1c4315f2151201d6031509f602261b7c09cb039b0ac61cb3075d01ed07d0089304c70bf70694107416d619bc135117ef03c4109116fb102b0d49121512e01883013a017c0f7b15370fe30182067e0143065f0cf305fa13941c58162a1e3c0fbe03a01a9d1df2184404cf152d03730db0158605181e331658058d10770d2c0c1017ec051c10571e5b1bd40982106903651a8c099c160c128a17ea154515ef08ef08851c4f0ee913721e6f1cb408af02d102bf0a2b16661a54129b0b25186d0a930970131c0c91108c1e8104720a9f0b440a0817870b681d3014840459051200d81bfa0c56160b1e6619a206ee1b670bab15661b2a1e0b0166144f0051048a167b041905130e8b1a10056b12691334083900eb101a07e1011d0388000408e0116a0429048c065911eb018808291a241d4519b31d4a0bf609eb176d1a95079f156d01480b5908e819fb167819611b46145912a305500529144e1b041e4c1dbb06ea13850f4103781ae913910bd21c480f3a05d405580d9e18700eea04ee18e51349140a08500e9708ed155819281a490add0a3f09ac12c30a77065e1dc705b919e11b5303ce123d0be81a031b1f0a041a7e00cd150c01121af20551084b13cc0cf1068d01f21c0603e51d0508e60a8c0a0c012d1ab9005f1c37002512df1520190a08c00702046e070011c010ac17d111100ee7045a0ebb10a11ae70b430d6c000d03c4021901fa11fb0e080cf910b706671e3016cf1b190d0000d40e1e11711e9e02f91a601a0318b0126201b5156e1b46012711920ee909730251088a1d60104703df057b0ffb15de16dc1869154017a611f50d7f0c7f005e12d61bbb04411af51565188f12020c9210320d7f0eba18c8029d098611d705c4015f0811069e006712d60289077f020b10490f3b000d1a68062d1d491ec60e1f0b92078d08050fcd03e60c6f0fcd165114a4099219281a8a183518cb00bb1d0e033c02d901ed12651771160d1cfb1dad08661c750c0b1a5c179414d70372014211e810c31300129904c319a6050f0cb807da0d7b0c45069310df078119481b5107551e701e6d0c3505e903120eb20cd0091e024c123d17260ea51daf0bd81a6319801441045a140a11891c9415060f730dc8058406af115204741b3e192c077d0d9a17520b83087d03d506411bdb18cd1356111e06a505671d2606f90d2a0cb403170c8004ad0bf908800e0307d61574145f19f31c06070f0d83105909b0018a0b7017e311ca01460ad21e1f0dc80a1a036704eb09110e060562157f1087071b09c71974064d186f11de116d00ce1470086505ba114e18bf1bfe1ad60fa406e41a1d15b4096b0000054d1cba13ba1383049906671e93198812a00dac0e391c790c3a117009140d9e18b310d900d017ca034c1d1b036c0a5a0af21db30d4d0c781aac0929100a0e3303650887
private def s1277_f38 : Nat := unpackTree pSplits11 kSplits11 0x1244003514970bf8027905211bdd07491df6180e1835155918c005f916b91e3a072e1973094e00420df904a116680b6000200fdb07fd09601e5f023914b609110c420b55118d07b6084b018d0e1f1d311666166b1ca318d20a661a5e0f2b022300b1193f0b9401b40a340783092204710bcd13611def019a1bde16be052614ed063502660e36184c08e00801195116eb0b251a521cfc11751805120d141716ff1021006a056a02f601e514ef18aa1d9f152e1a6211c30434064e0df90c8617b0098d16530aea1d3b063d155e185e15a9076803eb1541191718f012b610871d501a2b187f1bc61937155b09a319c61a011db404431eb5070b08f615920f3b072c07b011b71929142906660d1f1a80085d171b0fb611b31cb3005e0e2f1b880bd114b50a5309a31d81023b0f2408b4102505af1db715b602b6031e0dd313381d890bfe12411c111c7a19980d4b127c061c19ab106f17b919a913f401421e2e019500a512841ad5108513e210cf00e812460fa80ea11b3d145e19b01acc112a0e6b0c330d3a043a14f015de193909141b6e1064147e1cd10fdf1e340ae51e1a19cd03d81d151a281c350e7413fb1b780271037c06e4171a1c270fe01117063415251dfe105803171736179e14f20fe302c0013b14881bfb0e90180b0b0d151d0be80b800d67033f003a013a0e551a1a0b6a0c3808ca00c906821d240cf908c418010deb0ca7033e0d6613f6185c187e195f187811280a550072046517750fdd146817bb08a906f20fc911a9004207e50a18164212e206821991148e05b614f706de01c608001580169b161b0cd4177607d908b0033f1a7904fe10ec0191154c121a19a11c530f210fdc15750e5b05f909c61a370bf409710ab60b4e1a9415b418f8088908dc0e5803c4153f01e312da0fe3132b03e21cfa05950b9b041302b70585043a05a0005702c41b920e4f0ed719a51c6b17f51a83086b1bd919e70db2196e1d3f161a0a1e1dcc0ff80d6704810ea0034013a8112a138c1aa80f6b17d71846175b17311c8b148004fb0ef107ec1b431651132e194d1d7917de14460c3c134002d41311055e0d851601134c108f0d971bde0d890c4d14d108580e730a750d660e6708b90ebc1b62066719391d84059500f8037c0dd0027c18e70cf000bb024c0a06014b19121b29198d002c0e2a156e0350197115510e93000012cf12ad195705de0c7d0c7f0a7c1cee18740406101c015509060975052015c60dd803bb133705ea16c71d030c9a1de702b1126313a9050a1b3414a90b98157a083e084013c00ed6157c02d6114719ad0cea02760bcd0369042b0c6f085d1a4c146614d205ad133718a018bf012c01820b7c070a10da1b4b01cf198116ed182e0c16078f193a032a088d131f0dc317d01c900d3e08ec0b541cbf0d230964039708910ce70cb9080c11961ca10ea0037503370a821281138418cc044c138a0fad0a37071f16561d8a17e21a1d0507124506200d7006db16f909800aed14c70c8e16f91e270d3c095c19c015dc11ac1470054c193905a000dd06d817da0a801afb1caf012c11af1d421aea0a1e16110e801c75097c17671bbd198508e4169107741c4806a60f6f09c306b5029618f81e3917150ccd09f508b2088c1ead0e7e1ab811e710831b8413bc0acb079c03cf11ad1caf0a2613ed07051ea60ae708771e84111515e010de1ab105460fc90b9b1ce704770d3901560dc00b470690072100e503e80ba6065808b119551ccd000f149612c900bb00ff19af0997004f0d211af809ce144702530db81c3f051819f50e04199b0f74114f04f20b53084a0114073b1a60142a080d19b7172e11d51c45178214181eb6031f051800d704f30c220bd01398193c1020142d18eb07f8013f01260e9f1394069a0150106411bd169e175700a2196d0e1a031304700adf06a10e721e1a0f631b9b03e00aed153c07f30b00063714f001f71c141d4709261e520c1a14411bd709dc13c6049d11cd106e19ba1e0101ec09480b611673131008b51a0e076319a20f410e831593133d0ee90c5b0a5e0e6b06800193111d0f120195102b0d6610c104d21d271d6c0ddd09d716a716a90b3708cb0ece133801e50f8d0e9710ff12e7101a0f97064a00bf12a91af21ec205bf0ea712670ac1122a012812fd060118f61c2703b615dc18190b3a18970c2607e6090e096014610c4b0cf01c4d0a6b0b781d7c162a1e090c611acc1d71035f1b9e1b780f0515fe0967004610520a2d1aee1c93135809d40e4805bf0a6116af185306cb024f045a0fab0aeb1cc611590a31117b01cf10f615cc10e2166802d4183a00f209be1a4b18c51baa0c601cf0156c11f30b321261012e187a06d5018a19020396032708dd03c3107e11351d0b0c6716a31a860578116e012401f804cb19f302100f731ac4134f0afe10e709b80aad090f08b50fb41d811a29178f055307ff1647055f0dc6052e062002ce072a01ea0f2a166f1d7011f0078a15e30c5d040308721a821cf708dd042419e4168c07f605c70136135005f60e9519d611570346198e101d17210cc9143c10971cba1a9c1a491810020505351e3a00ae053d1c110b49156f18061e930928164c141813a0008e101d184c104609b90872093317f30db2051b04ad0e3b1724123c00670ea6018317f804c915cd0b411bbe1d751d160ce80eff1229110911d408ee004713eb0c4111da038d17071eb41c7b0e80173c1e8f031c1a8a10a0089b1d0f18ca0d240577160c1a4d01610c7000950b811d7b187d07410caa054f078206481c591ea71896183202740bbf108406c607890e7619311d4d144f05ea160f119909711c1a021b03b313741300056c02791475191a117017760ca3047f1bd0142c125b14861a83095402261ea3142d1ba3018918710a9a0f5f017606d203850a8c12a603590db6154212d313e300201b8f10f8184c16591dde05231c6211a711c700b5187d005c16541271099402fd03150edb0dd91ec408980860009f06c9148d0fa31c7005eb1c9711df05e80c781cb51049037e1b98028f061310500a36126f169d035f15d0167d13e003ba0764097a107c0b5811f50c9619a3125e122d158c06351bdb08c009db05ce06e9005d1ccd195b0a2f06340cab09060d76002b067207a611a507481a70111f03960db41e0201c40ea20dde08760b681b39026e0e4d07a701a901951bd7013a1b95144f17881b92125914cb05ea0e9b06120f3113240bca06021aac1c730df70a8c0b20108e01980aef177411a50f0606db1d8a085709f30ad805101cd7069d11a100bd09481b30189b079b1e61000212e9157b057b083b04010e2118960af218b10bd8104d00161e080c1719460cc903a208c90d8c0beb03de0cad1eaf0d9914071d3f19da1de710d408c418571cd112081e01004b044d1c4d1c021878023515ae109f09161043031616190a3208280445142d0857095b19de1223115a155c1925082c13ab02ed182a1346033a1b0d1a231db512900d411623028c01d6025607a5116519f212031b6e0d7f01cc07f602d61561030d029403cf0d840a921a0c09850b1913f3
private def s1277_f39 : Nat := unpackTree pSplits11 kSplits11 0x173103f40aec1334172c1e5810ca194611ad03f208bc048d00f918ef07041c190918062b0fcc02ee18a1174c13cb193c134401641cd31a860f0110761a67015019fc0f4e066c1e360a0a0fdf098b002f021c04c5122519630548014a0beb1711022e1cb7020a176f158e084717e60d170dc41aef08a1068607f207fd00e70dbb092718df0569008c087b033b184c01d00fc305cb13bf06e105f51d0414b61a460748022a030a0e5f0e1f165f19b6119503e312ac1a69121411bf173d010815e419f40e320c7c04111b5b1b940eef10e00ca8028e01e8052a13d9160413c71e561deb0ab2104402e618ec15370e260ef1110d0c3f0452061007dc0fa20fe60cd205f311e008bb09cc077f1b3017e1197c140219a00449066916630e8f133200c11bcc0904037014ae02560cb119be0c280c2b072b0610177508c01dc300e6168c1c370e850794020108380e631cf20da511670a8e0aad06381a7719db0f2803c2160c07b20996048212f614460b72153a0eea136a0e780c86056c1ace0c0c0aa41a7108df19b51bd1015f19a604930a1b1a531a29184a02c2194b13b70bd7056d05440f2d0d1402bf0d1c00c006fd03771e9b095518f904ad0c0718600ac814f60f9b114b154e06ca05af15fe15bd0838026b12e8159b0af106820dbd07920e5103fa0d200b51098c095c0b0006e010eb0fa00b251a3c143e0712146e16ca15ba036f1baf14250d670ec50646185619ca097717d504741086169c089b1a5116810cd814640d961e380b4a1d740053180d0c8912a911510853038f0c73043710a412c70f0504f71dda15421cb20e910ecf098f18f316dc0fb31aef112e0391049e0d53188803fc1a180f561d2b0d4a0149062c0a7f176010610dda00e4076a0b0c161a0ea71cfc1d6d072f0b2802771a3e0fca141517160a41152005f800ac12bd15f31b32088a17671d9c19241241082805fc0ca1159903fb17f90bdf1ba410201ad70ed719c119f003d4170e0e5208880962126c0b35028f1aed13021c280d7610ae1552061208d21ebf1da110de1cd418de071e0ac61a4508fc17c81d261023065907d402ce03ff17b2023d192b0af3109c14b0107a091814be0dd30ff2033f1b81057e1a03034b029d0b0100ac050d178b1e5f19ca0c1009a60d8c1325018005e901aa158f02ad01101ec319f10383060900050c9a12510a4a12a50c9519bd1ac205230e26097d182f02261e960b3c1a54099019941c81082f0d4f01151561038c05da1dcf0ea70dea13f2134308a91787135f006a1dfd114c052201910f3d0add058e1bcf07f614ee17b51be2103b15ed1a93009a1cba02f302fd0fee05f107fc0d0a17210fc61c4e0941116a0bb20c38092e00a7187a1563153319460f151c2400ff01b803ed122404eb04021dc710aa1bac0cf21ad1068214681b06079017b10f0508ac0dcc17440b9b1537069f17e903c80a0c0edf168f06e60c920dc9020114fb0ed707bb1d1217e81d6d0f8910730f9a12b3133410a2159f0e6012211bed176e08270bc105aa19a716eb000e1e2b0e6505b5004702e500e60586174f060213f90e24073019da129a14501b660e0511ad113316a91d5d149d14d707c3047700561987142b0caa06e512fd0c3c0f910c76080b1aed0d901de115e81cd9188011dc1a2413fa061300fc077c1e0516e303d51d800075168e0bce1cbb11600ecd1c8e1cf411f711ec13fc1916050908af04a816d516e212191c440eb40bed0de311ba00270e5d03e30f7b01ef167f0c8c1c2c0f0d0d7c13c004df1dbe1108046612791a971e081ce21c8c0c5f0f8b052f0bf6046616780aa7086d184c13b516b70d9414fd177f0f071187166f03a30c5c0ae814c9063504ea0fae1ada1812056a008217c5004a03f515d50cd41e1a07bc07bb19ec11451bf717701761124c07090d7b07fb02e2142601311e6714a9018d18020fe501cb12af0baa0ee5120502ad09c503a01144013f1cfd083e0f5b135c1dee1ba9184d1ac418030d2012e80bd10908064010e109410ed81dd31b7d075d1281118012a302340588133e19421a770b600ec70d2006d209c602f10edb13241bfd095200671c951a840295010e0f9d14eb1852009c16c70aac13330e0a000d1bab091801851738166d15070c9f126d03eb0ad3194b114c022f13e00e4d13be0db0037414eb1b0115ec016b1e970fa81c34064205770b831e7c077f0cb304da1571105804c10e921d75061c0fcb18860d3a0ff61286065401b10d1110f512c50cba04520dd10df9107516600001064c15ce0e250fd612c91b3806dd1655056f14c810050db809ce08561a971dff06fb1a0908da08a700c419b31ba603090d9303a216320f44082f08371da919100103118608a314110a840781022a1b4a019910161a9a165906ad04ec1a8901e716431889068d166b09cf11731dc917ae1d3e113a08ce10480fcf170f03b4091012391cff0ccc14a20520103404280cb701c9097a00820bd614e60c1e047b1973104d02c61cda05be19b4042900330e09040b1d3c18a7195807260e9a056010ae166310d2052518d8090d0659097e136308851cef0e520a09024601c612d804e21d590fe4134c09ec13df0e3c17e4062a045d1c680bcb147313fb114d0e8319030f770e920332029e0df10e6d043e055e046f066418b6031218920c871d190e7e0b2e1bbe08f40c1e172513c818990599099003d805e914d50c5d0d691a4e1e2716851a9f07cc0e1205950bce1de31acf1a9d0ed5121c0db603d4002b19cd089113a006eb0f58121c10aa1cde194312c709fc1e8b019a1ab3179315a71a1b05f3000e195f175d14d903f5012d1ec1022214b31bbe122718ea18de12b919a51c3f1851010107ea11b30be800e41e7401bd04ed11ba15251cf7187804aa05fc1abb071601be1546182011e603bd17ee091a0d94117402ee0b1703141e23057014f007310c640f800aa200e207cf134e0101182b01cc0ede0b99194b1ceb085f026319720eaa0bba1646037919a8030413071b6f0fe20eea05570f820c4317c011cc0c661e2708520e1e1c19131e16c60b100ad11c7801cf1bf60230066c0ff50a6717261bfc04360cdb0bb01154102500760cd609421cd30c9715b101e305dd00af0f430df7191f154d011b004a192903d31521109c04d403cf12921c460daf0c0911661b1b171b17df1bc30ab3008f062e12801bd91b1e04dd09950d1f0b2802b51d6500570da403a71ba811700bd31bc509b909311748130d1ba91663154f0e5b06070f85040c1463040802390c2d17da145f0c3203811dd2063608940e4a00f6054f1bdb12471b460d39177716d10e5807d819d00d8811a8172f1978031909e10f4b13ea19b60a0f0cb50f7b103805d51ca41828164d0e8b1745032111970c1d14820f7f1a8d0c3408521e6618a71eb600d306621094120e024e190c02a61cd21ca607b2112900841cad0a5b1a07045c15d00131152e008014d81d0610f21b94008807bb194c014b0dde0fd3096a0c8308e400ed0077048d17df1bd90c6105fd15b205f20b5f051f0d38173f1182172114eb0c46029c0fad1195
private def s1277_f78 : Nat := unpackTree pSplits11 kSplits11 0x10f3059f06f7082e0b6105a20233147d09f70bd0113f016d0a5b09571a5217f4063d08fa086f114a124306430e9a010a0fb700850b7f16771034158819be123f062b054d06761af0146705451156007a193611b814461bd8011407ef104716ba1e43069d07ff169609bc1b20182c0b8d104712a71212184b1d77198c074e161d0c6107c80b740c14162900081db50e6a0953151d16100fcd05c90a531de6017206a01d9103e706a009b503f7080d00ba17900e350821019f130f0e5219d21e6608390d360b1d108e10e81d4c1899000714621dcd127d1d0216bf1a040cf6110e065c0a8402a0122018f2194515b4115b08ba079a026a0a66030f0f3d19c8046c108d1acf079e15c10534179915311237131c1ba6001a1b50027714621a080ede0c311d8d0aab0b7c00881e03093118111ec1143113a11e6f1bfa199a123017151b120f2805040abd060b07831d9803891aae16b00222131c0901054400c40763195712ae130a05da1d9300f81adb168e07ed1aa2033d13cf11ed138e16fb0e77161b08c41e6b0fd207cd1e4a0f2e1e1108900719072400220c550a24127204c818a3106e143c0985005a17c01c7b182d1e1f104c1bf60c88008a0e0e117d16ef106c1d711bf317db1b2419080ba816ee011603bb1ebe1ab30993199b090a0d0e03a102d6157f0b0b0c1e12c41afc053000b104e202fe17e20a0a01ee1b84179b06271e171ddf008c07ab039c1a620c30187811e100eb0b450fbe06fc126b03211e8405a414b908190622188c0bc01b0f06a519f6076b0efb0f541df2090116b80111157904211afc1c3f0fa31b1006bf0a7007d414b000b20e2517201b5a18a70d52102001b9017305b70e7d013508bd097519a81815181901da12b10eb706e8100508f512b7094c013f065a095411fe010b0ae00cdc13401adb167e1d361d8d06f00a3816a7016d03d600a30f8204131bd215fa117203d003901c4216f404601cd41b2107f504e3125b18d001b208ca135e03a506bc011d0f620bc511cd02160261014418aa15ca08f61b9618a5058b0f6f1c4d0682162d04d506150cba12f9016217140c04197a02be1850013f0e9f0aec14aa076e028f0c25149211b0153318d91e4d1b630554195b04e5169e1a24021110f90efa191b03d908e3198d129313b40cbe11b90e5a003a02f804f60925191a02fc15871b390716091107b90cb810f511420a01163f1b8a1d9d1e4d1ad40c50184007da00c70da412231b1212131c6c0eee16560ed61da301d71dec1b6d041f18e11d8a012115e716a7063201540b9904640ebe1c48028406140f8e14200198128e1d3017900ae20f04108001db12450b6c0a5105ba197d08891de308410f63091f0c32123c1e2d09bf13820faa118206b60d3612d3008e0dfe06fc1942176a01d7123d02be07041e821e5517c803381aa6042612a0028603951c6e07cd002606f61bb90172088e1bfe00f205b70b2816fd1b3e04d807461b4f13191b971e4903f5018114dc02580299198107b61c281ddf02eb0227182b0b7205d6121d12ea07b805db00f601a71453176e00e413b7183e1413186d1107179703e6042304ff0c1106db12c30d7f08e41aeb10b5131f1e5f12ef1df20a3c04680e041b5504641d3c18f405190934098e01b00710031d072f1bab05af170f18120b60098216030b730ca605c317fb059d19d703d01b8e0dd20fdf11cd170c0ef712b902e700341c770bc81585075914b70b67078814451e4a1c09147c0f1419301d950a77163304c4159e007f1a6f137309570f5e0f5415fb1210188519e100b00e6c09cb11dd0899019501ad18e70bd919ed1c7c01880d5f025f0d6f19921b1116b4079b0d0b06220e480ff70872090201200034135809231d72127912dd0ca904ec130400230c5e0bb216ef08581eba0623174902f317cf1d8106e2032f0bcf124d0f4711511b120bb3091c02ae0e9517f71a14162a12340f08073b032313691e260b2e0bec0f6f0d520c101eb70d990ca9165512910f9f1de10eb91c9c1692164609fe19a0056d055210c91994014b19671271139d14ad18ca03b916811eb70ed417dd084602d0087900ad070c1bf00f33190e138108f801271e11011b01230fc7055811691b7b01aa121303750fb7135e0281157d1934012408660fb218eb08e40f811dae1b8218920c800eec0f190ded1dfc181613561c9516281e671132141f043b0cdd0c8b12bb1a4a128911311e4c0b2715a307d3099815e015d20f6604b000f80895196d0e36167c107307bd15a209961c4a0cdb0c9b1062073e1b9c159a197a14f80b6405ea19b40a460f8c091914510c9b16d30298114411a01ce01c23079619860b1f10fb078e122011ca096a07b319001c4a1df4053209281e3005500ed5071f06eb19e70a2d0d0000270eff08f91457117219f1057c1d780b50032905ee1baf045c17b21af718511c710df50f9708ee1a93011f078804e20c1512db04071c561dca0bc903010323022a15b9186902a8016616f10cb50c131afe073218c70fff010a0256190001ae12960b25077206d10e6919fb0dd412aa13e81b4717d2129b01060d9505ef12f7071209fc0d221d1c0cf40e7a05891be40c6503851c4e1d0d08e90cb31c7900991dd70d69145215c818b40a4c1353135e0d5b0ce61cd30bac17bb10c11caf11570c0217650b0b049113ff0122167018c405e111b8116616cf1d8a1a51180506f40b581bde05a21cbd0050167e141913ea1e820eb0082f0ef40f9e09b7032c1e56165d0ff10b5015b1107f1482027b024b1582083e15ab16b81b55023f09f81c7e0a94186b03a911c51eb408700b580e1f04621c3e1ac6186d00f31a3c19ef12051d0d17ff02d500641be515290aa507e4045e0add13f5167e0a7f1e5d062006c1068e069e19f114d112e311c20ae104101d73146403f11b151637129c023605dd12ec070601b8106815010b1b005f01fc122e0aa11a2e1d5a0ade0f64007414f7021a0195101f182e1bfb05311c511d051c2806e409a31e3a0a041aa50dbe182c014e0b4d10b2065a07481dd8032802b316f510dd01440374151d01f00fef1476003d1b541e4b19e903e8103b085f082e000a06470e8b0f870aa210d50d95119e01b90aea0d1e1ba717db09220e2502b21de70c950efc023d11bc1458080d182f1e1a00ce0fb51b6a0b1d190506840ae21c610d570ea8004f05511ab00c3f02670dc31d7b147e1e1e1444087315e10e5d0cd013561ac51b0e100c1b52053b095202e3176a039d0d95089b1a0708531c831b350f04012e15ef0ebf0d2d040318a11bb6076f04c11b6e0643096801501e4d17c904c611d01c8d17780cc7018712111eae15e707f50d8a0f021af411f30d10160d03201533165e10cf022504310ae6141b06d4133f1dc80e2916ff1aad16ee1747146111410eea095d1260196a17d3037e16160c230f1a00b1172608f605aa0d3d10d30b5105ed198d02981e0702d8069c02a815aa17a91891098805ee03bb1c0e16be15fb01b018b1124a03be16e7180a10610fd803fe157716de000b02810556042c01ab104c07e016301e2609ac
private def s1277_f79 : Nat := unpackTree pSplits11 kSplits11 0x128105f207980b90017e1a1108531a340deb1ebe11f904b715e31cf70ba30ab809e9173a1df7161602ca10a212fe0dcd193b16ed008602f8137a050302e0050e18c01d790d2f066604e316f4143e0e8b0f7a02571cfc1c2505c20dcc0aa60d4d02d20e951b8e01be1d06182e1b6c156b13190faa122c0fd60ecd19f70c230f2e0f2b0ae10a4815ef0844003f1ea101c402191d3615250a561b1c06050af319a71503018a1bfb12050155030d1df304be099a19491c1d05ba1df11883106d0488152b0eb0087118fa00ca0d7004a3077c07b8086b18111c0f09b50fe51cb413f701681d88055e1c271d9d1c370c5415bb17f31cd11213114006ab139e09dc12a419f01d4919fc09ee13530eeb01a411a81548000903cb0b75063c1190155f05ba14201bd91b5f07461ca207e31adc17b509720c2907cb0e851282060516431b8d091b04830d6e18c5178704eb141b1a8b06f51166072604451ac7028c1c501602072a07620657177f0ec815540d6e1d350721148809de09e81e880f6c17f6184d018d1e0a0c2f084106d7062809ee18a91bcc15760e3f1ca407461e9e0f1907de121705191bcd111d1e8412a30b0a0b890d5814d41bbd194a073b002a19230e771a4f183d142b176e1dc80c171e7d0c300574085b048601af032f0309163f0c260f2f0e4f1791029c05021dba11cd1dec159b00421dd9177300a1009912c6141719e9155707a718a609b816e00d1803eb11e10d8c025108250e9c0c891d0e1a160a0c144801de180203380f9217be11bd14d407a50cbc1d9707b4100f16b71b270f5b1506038c00f716ef1cab032810db085c161f06560ba30db914f21a1508bf10fa0df51d1009dc06b80b871d5c04a90dd506ae005d02a8028415ca1056058f046616ab1e3417ea0885164b1794057d093701ac1645151608a21505146e1bf71d47198d14480fb51b061878014400bb127a0d6a1bd60162147f160b16f40e060e361a62154e15c319511429068505dc1bfb01150bc216b110e215d41e380d310d26054914d618560dc515d804300bed065819650d8612470cf309aa145213df0220153f02dd1a64071a1d9a1610046713e009851c7a10c502341d630416102201e8144009650f1b147f1e420af905dc195e168e19da0525120a00a211b80fc51c5002e50f7c1163085f15720c3f0d2c0d21107512890f4202a8150d17511be418411b800e150d091b1d0cb516a60ad014b2177f0edf005719c417db155110781aa317061de6154b00210ede072f0e3f0d40058e03431842016007431b0a0b421141013f1d900db9148915050de2028411f202410155142401521297038604bc085318bd069c0fdb062e15760b9c07f61cbc04ae09d4112b0a981ad41b991134181f0001063804e6018b0d22113a04000496086c096b07e001db18730e4616f10dce1d3b13ff0889193c159807fe0ed900ae04ad1e9412631c16014b04040b5208f5097e175b048b08121e300b6b13ff08cf178702e109920dbf10d813fe012b18400e6a1a72166604a004b3189013bd0b5c06480fd40d9810180e8a011f1a771cb21a6819030e0d0cb311271728059601920bc2108505b11c2016ee03581349165511441bac044d0c8c1be700571c16049b1506049804600bbb0f1f058f0dfc06c50b3a005d023017fa164f143e1d1507fc112a070211791a7d016204451148187e03dc016d0780001b0e9117eb152c03a81384038d07e90fa017e711fd002a000c0d6005b00a7d04c516bb0bc4117f1b4b124f062900f61aed08490a23033906d507f5033d070412b21415066d0e9018da11fb007a1060149309f50fdf0a19088518680365081016660bfc104e03450192059e02cf0efb12b80cfa0a4c1959162a06b81ac8091013ce055207d906bd1796121306d6147b069f054e098312c301741897040b1c3a06ca0add0b090753004d1216196c0c331acf192019e502fe11391c0312361bf0162c0f280c381df51db21d01104010e60a8a179c1c4b0b8215a21dba16621e3d094404550461167809d613e00a8c1cfc00fd012211af180e1dc30e0609a716790b1315401bbb0b680f3015b610f812981eae0d78181203420ebd00141ad013221b63176c058b076805e1008b0f4b083700ff15180adc12cb0cb60ec8193b08800ae11bac0a42080105930ac8191c18cf10fd0ed915fe1a36059c1bc0079208f214e2009117c2114a042e19190daa13e300a915841a0610c5106c0a471a30094f109019151669171914630ce214dc00c808491c3712b7176d092a1ae1103509fb135916a6063010a0194912c21949007d0c8010e70f8a066417e909dc14c615d80e171a9a10761d1a0e4d06d40e8110821d2417ec10891bcb10741489140f04fc0d951bf50026116d0a3511250a1a0d0906ee028612c2001418cd02ea1a7809c318a51a6f18e5098b0d8e15731bb9040209f012160e02078d0f6008ff02150b75130f15700b4909db19810f5e1dbc0b77018600e519f0152d18bf0a2d1b430d0e15f50b7512da070312d51af11bbc1d3d1de41d971cbf0b760f2713b511b11e6103c5191c18000b1d062c16b30fbb08281d27034010e105fa06220791079110ea012f101c1a420c090fad164c010010761a0203f20d92189c100718cf0cc202fd199407430a09131c14371e49008f02131cc818ed088f0409191006c8159b16021ebd1562148e0bb6016e11ec081315710104095f13a40334075f1c430c390450057a19e70f1d0c51163b07a316111c2810720423067a15d80861015c00330fd409dc0e4f1c240cca18b90d50083909b1172412fe16530b3912b404d1116a1be8078b07b501e41c8a0118198b11fd15851b17176101941e9d047106c20671103a1dd202bf095b159613b2109d05fe0a5d1091121b03a71dec188e08cf048909dc00a701d10d261253071c1ce8123401d31a131ab5042e19a00c850d1916dd107c134605d204141c2a142c099b09710fb7038b05d3052a19811ac0129312a7152807c7112c0aee1b8602b800be0fb3047710551dac141e03ed08511194134c18d81bb60d8809070d5314571785197f1b81001c0b710259189006080c48129d11fb10ac117707b51aca09ea0e1f00f507a61baa142907ad06140de718e9030214e813e00eac189716d30425010f0ae803f9034c0368022b03d01324081816ec177a12d0107207d207a011db108213e100790dae158513c309eb082c097419381a460f05111817cf19010cbc04b009ad17b809150c4f1b0718290cdd1e970de5111b1a2a192403d312500dd90ac21e8d14e911d1105603de1d290bc10cd51978105d041c1ae7159609c80fb8004805791d981d381e5a12911896110104e81b770e281a091a5d04ef025704cd1b86068f018f12a50017071b03ca00c307af13120238036c1207106603700ab40a9a1e1c12630a1805771196175c077604ea1a32081614f01dab02101619085d012002830169052010011dbf19f8085719bc0f6602400fdd075e19880ab8084016600b5014b305421e6414a112390ad31c9b01ed1d5117e20f26052005270dae1810083d15921d35
private def s1277_f158 : Nat := unpackTree pSplits11 kSplits11 0x186b041319a518411a8e0e5811561e561c4f048a16d211310bc918fc05f9014e07120dd60eae134f10cd05a4172b1cdb188019d40fc51ce50137169e026319b606d8013402f709491d471a0e0984045802d61cb61db81c2c05ef177f16760c3c17e218b702bd18520bb91ddb11d605cb1eb40591041f087a1dc4128c1e5516ba0fa002a411891b8f173416d008e00db00b150d611753097d028a142a0ef608c61be50e6108c9128408bf1171184709740e431afe1b2205ea1c3412c20c511562074708570bf606cb0f4a10ab1de812db0cbf174c055611d80973135303a519ef1653124d009f134c1b4a04cf1c110dc809a80cbf1b8406b7142e1e7d037d048811e302691c8812d911d201541a8c16d70a38188a0bb10167094002990abd1e3e03d2063c0d240a101375001c1b7a19f5096e0e4d1704181710201b1100c814d712ea0f58000c17921b211a1a11a113621e4f087e11bf03cf0aea18f7171b16d315c10c5307040fc80c8b10421c3106b71d2d1de91d901638035d12921c3b0db115731c0d115c028f0bec03c7031e1d2018fc1cf9145300ec09bc12ce02bc1d4505ea0b7105a90eb6134f1aef0842010512ab0ca01cb80848081e05b418211dfd029b072406e7179e19a0092105a4108f144911fc19480ff20ec605940bdb007f0c4107af04441c2118c40fb806a919390ae41405145f082d1039018a16211c6f0e2c14f11abf13a902e01b5e070e0a890e7116811cd809e7124a1aa50d110bbd14d816ff11fe18240f50173012c311fb0459071a15a006250b211aa904da089817a405b6081415e10df5060e0586084808da1d2a09c8096f09270a540ea109051de8062508311d140cfe053b1b6c0b250b0e0d38158501de0cc31e8f140609480d2a0acf19c91556111f0ba1082a031d0b6a02aa1aa71999073611821bcc017709bd0eda00f01e080ea417a80b6d184b09fd05fd0eed176c064e00550c2c05bc1bd3110e10980c5002fd1e070c7218cb0ff00e9715c21c1b01640a4b09ef154e1c280da817af0bf60c2210f80e1807b519670bc210ea095a1ce00f4c0fb60ef30fdd19f91b3d06a3006e03001a340f0c02301adc087c09b315501ea604d41e990058006405a2143b1b0e15550c35064e0429087d0550134103541b9a0fb70a8a10a8178f0b6e02ec0bff1a4f0f7b194504db134802541da61d070d891c500a4104b00d571bfe1374147616b81bd4046e1228157c02bd04600b9319111a1f064201ff1d4b067a12d41ad50b8415ad1b5e044618ad185712ed04640f360a97077c005d0d0b1b2818cb05c900d216ee1974124b156a02351a25023609ec17401aaf1a9f06021b7b15d217840120179a108c11510d131d80101318021b9416dc18d206f00a800dce10791b2602c409200425014b17451be3141619ba12730ee9013307a309d101e30d981494107e01ab07cf004d1eb9176c02cb19081d4b15de00a201bc0607009f024506f91e33076b170716b8193b0b7507ca04500fbe0883135a01ee121c03b40cca0f0411840ea4128b0f6e17ab081d1326031c0a0c14c5068e004f00a60a320d6c056d1821064a0d3614301b0a1b631c7912ba003419540b0512380b2e076507c61779009d0dfd16240fc71a7f1d3413a40a1511d600e312f202400d121358120d126f1cc1076b09140f9f12d2110c1082189211d50e0a01f2105c0d85055e11731d80061f065007c402650f24090a06ef178b0fec0a1618320ab8034c065a1e8b045708b51c3c04d3176f18081908023d166d15bb09590de004fd1d6913e7159005371bce1468036418cd1a7903670b680ba9092912570aa90e1102220f34009e06090f2f17ff0e2b09f4100900240585081e0176008618140171028b0c6508f3068907ac1e3c153102df19551ab118370c4b17e50a3c173b09d5179d029e0192125a016f15c51d9a04720b6e08f011a91c2b19b5112016361d9a165c1c3900c9176716200990104e18090d4f0772069503fd147702811dc90a0c11e013c204310a8b1ccd1a6c079510e1195e16570a8301490b7f1dbd13d112fe17b10dee08e90154114017871ac11d2d02a01117055216bb06aa17ad05010afd10470cd813c103d50738069d07f51def1ac61c8f035d1e6f19d10bb10ccb105b1a730fed1c9f03e208f00f9f0b9616f811641b1a1a600f1b0a2f13db015503cb00551db10a8a1cf5034f03e715e7072a0acc0a561ab7177b00fd0d2d108012fb197b0ded0f9e19210b6117b91b520f9a008d03960c2001e000cb096a0df507901261019313250fa1034515121b5212af17690d990c291b0306540c7008201729021c05621e280d26158e174a15ba147d0eb505f30d1401b217c708ab14e110130f8c1c4202b70c5c040c169c160d19040d8e140c01f11e641562101901b40c5c01ac0206193100fd0620159f179811e410891aae14c412ad04921d5813e009eb11e215c11e3b0e1f022909321841101a1d60151d05d818c514a700a012631a6a030d0c190e5b092b152c07581271148a07630082067b184d1e9e02a1186f1d651c28101f0aac075f1c7f0cf908480941137012d804ac13550b411c9c0a5b1ddb14791e2d17b719d00de20fb119570d91047c0dd50e9811700792140910ea11541e9f0da41508015c095e00d61c93060806e213171605118007aa150610721a0a0d68076b108a0d44109614620e461d751d8f040c028916e6065602a605fa1844044d117f02a913c80e9b16ed0b7d0f78095b1c1618da15dd0a521bbf021f053f09070c5b007108f011290edb0fbf1d441d24157a1d170c6304f31dac0d7809a40717038904051d170385160f033f08fb18021e191e6b16e213080bf51968184d1a801e5215af13b201851c950b2510c00e690ab5158d033e040f1bda079a11f90a5a103d18d107e412250a111d571e0817b703f0130d14a410e51e221e451e9a02e914a2028a0e230238188800ef1d5c102308081ac9009603d51375090e174c0e09139703ab014411a71aa1145718321b7310fe09ef07621c810b030e0c03a504500d5304bf02c6137919b30e2a1a18072d05690d9d096015ff05eb1b31142d100d064910690b08083e10a910cf162c071c1dc808e80ea104a2044f1b0b018a0121017d01b1058703e817f9171f0ee00696153d0cff05090bed049e106612831d290cb60eae1531093a011b07570f99052211cd028b0bbc17b71b1512220d8806ee16420eb800900cdf0baf0a3d11a3092103bb076b0bb2180b14560e26026a1223008f0f12180a0018141b12fb08dc048516401c3e02f30bb80be717280d9b01ef0a75098a151d09091a51097709d80b0103820cfd005f172518310e600f7f19eb1da00d8a1c5d1e5e0c0c07bf1848170d15110aec01ec1a1b0bd108e91ba5055b020f03cf16020c750d34148d0e7f04d91ce00f3b1173106301aa1a8e12dc0d1e19e11d5c0ff1198410651ac40e9004f311cc18ca0cec11340cb404140f8214080b691ceb18d305a304a21e1a19ae12de056915f11de500a7197c08541cb302360fa112630e541462169e16d219c70c631781192d04b1
private def s1277_f159 : Nat := unpackTree pSplits11 kSplits11 0x183f13a313ce170410e80d4b13d3145f15870b8000721be31ad116e700f2122300760d1e092e08bf0948196b0164042a1e250b7f12781384094f1cbc02e814fb1910082b149f1c801b4b059e117d164d16da10be0ec41d5a12e00c9a0ccb10a50d5b0d9107b0084f1aac0a431cd605a50acb1c231a400fb70abc136c0a6f0b4c19ec121216e902901d4e1dcd0b6814470ee31a591b0609e91cc301ee1831006d1c70054f12aa054512a219d60f6a03c5056f0925087612ab09bc1ea30e4b1c8d1e8c1a0e175802030ead133404da13940c450c4a1121071b06fa0f860ccc1cbe02170ec00a3903db0d201d3d0ec81a900a49055a138609c5107d053e111c0491003306330194044b1e34191f0182038e046f1cfd1be61e2901c8160604b215710b190df708eb0cbe108e091c08fe15df1a5713ea146105650b2301be0c5915dd161a1abf15e010a60f2f024015291dd914f517851afc16a6016d102c1d380f85161a1e611eb71c7c1e7213260efb164708c2188b091004b80912105f0aff0e15091519b517cd0c6b095e030b16ba08b811640b281be4158f0bcf1355011301ad03571ccf0a4619030b0e14550faf1473017c1695037701a2131c0c2e0801086a1d501b7500f60ef70bf1003b1224162f056119e01ce41571094806b5023d14f50be11bec1ad5109103251c16073f06b71a9c0e9f18d1079e17ca035a098017d70904197c16631ba907b800040d5d12380d6704f319091b4901c408c80b15145d132e040700f11a2411cd11ec01481d4e047e0ba1076c0638038808bc1397038f1c7715c202e4120701ee0d4b0b9501fd10f418af187b0ddc0fae05fd119111841c851b17108802ee0ab8137214ca101a1c3e0e85182c0cb505281ac20c1b0425161d1de4155f173503b906c01c900ab70c711c66017d0fd81139139a08db18f51c1f0f371c8b1ade019614361a4a094811c30492013a027d044d0d2e1d841e49010b0f7319eb132803e7181412431d9e16521d361d451c3d019f193a091219ba1258053109ae119a01c70b640a41193d1b6a1e4504591b2e0f3618411b3d054f1e72133f125f091a08341329176a1e461c8e058f01f31979190c00dd05fb1d070bfc1e251e361a46113912c81da5118519b9149413a61b8e048c1b3f0516177617270a3715f100e30e8019eb099b1a700c2a1b4704a81c7b0b8d1a640bb40aa509f119fc1e5005a219441cd6092b1c480b220dc30870001515551cde08a0183814ab0e2b17c11c7203e1095f00c207110418159506211b550f751bb012aa0b980320135b01200cd006cb15ab18f3000a0385007f145009bb0d890ea91bef1a7105840d5414521dfd0d9c18f000b61c3b19490b5d05631bdb1841179c0d30106211941b121504054518330afc041612a7074f067e1b4a1a9e00bb10f115161ea2108e05db1ab60f9913150db51ba6003701be106c12610d1609540e2e153615ab1ba00186113b068a1b2c0ad30f8c07db0253162c10670166052415aa0cf107771051083d1119153f01c310da1dce104511ff01d3011b1a3a0fa10ac200c118d0028e0de100fe01601d6f137b1e2b193e06b606bc0d3b18a00fdc1aae05c40ad815cd133203c713691dbf04140fc803730a491ad60182069a0e800d3f08d71a1d005304c803e3186e07a71e1d0ce71d9d156a0dae10520cb818be1aa715e410be0962193d0cca068817a311c9190a0eb6185004f1070b065211cd18d3199e0214088409a911aa0d2a0466171506d100ef165b1b511be5020d1b5b19f40852154a077301320051128b006509300df41d4203d00ab0079614bf0e9208a80291155c05890ebb0d9d128508771b0b1c1414ac19b71b150319065006a40f0e0617108611a916cf039402d812b014cb069a19a715d104a2172009161b37105c0d5114d90b10052b147112c71b6a10e115bf03180e230efe1d7a037d126d1a021de517cd17a00cc30f15130b17b80e6c0d80000704a002e810ed086a12ed1be3057b14f90f960edc024d0dcf164609cb11071dd012c61c0f180a08a0140d174a1bf006f50dbc1d2b0c150dde1896177d0432161f06f602f0078a01411bdb121214890fc312960cbb02a0028a0ab50c6a07bb078719551c3305d207b81cb50b81094c08eb02db1adb1b421ddd05321a3115e01b131c9813041b6901e401c80bcd1e6e193c0b010624015003b309a214a30e861e2701fc1614137505ab12021c4716e007ae15cd004b00e2013b060b09a8074416281dd2053817560ce508a903bc0a3519e702031d0e0126120704120209036f1bdb0c1013541539139f174706b01b0b1e061238102a1a9413a80a3101891b211b8b193a0707044c1c7e03910ab70cc40d8402d4154a1699027711c014bf01451e3c1b731a4d00090e6b12ea030f01ee08a4118c0490014b0e2610ab06ad139117e90f2809b21a64107f01d318c50906104a0d571d500a6303510c841cf6033c141b17870f471c6008fc16ad1cda0726018b18d6135614b50a16131012a604f609ac13e4052b1315121c086a1473055f15901c5e1d991315125d048a1b3d0b32093c11cf1aba128305ac18f10d42148f1b0205680901197614e50bf70d741379053603ef03270990174902f709cd178419fa06e00e5d1cb818e017700f880eeb0002029e17ff151f058d188f1e0a1aa60b9806fe0abb188b0a5f07460d3e08ec186605b20a1a00b20d43096a0c9f12771d6e08c70d9e133b096f01f511030fd5057b0bd0019004351d40057810410dc316c31619050713731a210c97181d1b8d16d51a861b4313d411bf171e0b0a1a750643135f01bc02d615791c4a0b7a1ba51b231db40c4d0c71159209de044b063c0c7d199b0e0511d71d0d157f019600ac0a931b0314ff0dc11d651af9198215941cc70b3f0a341e490dcc15af0d1e01a60f7e034906300af80a4409a402c3073b01581314095d1d3f052809af128e09d009c417ee17730e1606610b85050105831e1114f40e02047d102d05bc01eb00701a4c05e40c170b2305ac197208b619fa094d158a16c71c3712fb05630f9c056c16dd0731104c083a0303012a12da14411b6609650ac71c2a17640e1b1c740a4e010b18590ded07b5153a124010bb1456001f184511e006bd05a010920c751d75089e05a91b351b8a02eb0d4319eb18ab0cbc0e8c06aa15b8153d131310fa1cf9132909f313d90c7b01911d5d1581194e007d1a0411650b9d0f421df5020d1d591171144000d20e1a00440e7f1138160f0712044c0c9f1a6603d01129067b16890864162007360ff30b1a03d3031f07ba08f902071dc71d680f1a156d1b160873169210b51c7506681717056c11f903161dbe05f7077a04a20f721c73107c17a90d1a0aa616901e170f4313ab11ea19dd06a10dd100ab1cfa16531b50117f0754015c006812de168317d4017b067604921cac03ea1b71048a192d15a21bb1009f15be08ca138b01f41eb91001094513931bc00a45184a00dc0ef311391cc90eb310660df5006b109c10cb14dc17e90f31142c1ca10a57042c0237075b152c0910163a06ff14fc1ec01bef1b47
private def s1277_f318 : Nat := unpackTree pSplits11 kSplits11 0x60a0b2b017008d0168107550df40fca042917c11c5810df19530fa81b001c2b09d218830da0140a1626188d15e8187a0a5919d311fa1cf515e40f770e450a791e6b0cd30737185806321a3703e8188714351a9b0c4c1e460de512cc03bd0fa017fe148d068a00d81a4908d51b581b771c910e68137213321ccc147c06c30da313a7165312a701ea1553050b0a8f0c750c66062801f103ed06721887041a06940e611e7b0b881bed097b0a570029158617f21bb801fb106a01a418ec1b260bea028802d61b2f134b0d07084f197f05fa0c600bb51cec19011a9e0ddc041a0ed60b0107f608f31cd202ba093e06ed02251a6d0abe044e1b780f4c131617b8060c15af1e301c7a14af08390bc21ab41c16056c0e88030f0f290ae20ba20bdd026212c5140a048a08b915c413b91c0d179118ab15280e890aa918f407c41e501b510f0315621bc01d231cd410201c94160918471c6204a609a30f76169405fb16e4175e02d505bc1d2510e21a7802d00bbf05c70e040e2f0009176600090c4c1bdd032e107c029a1b060070004317ad0905129d0aee0f041b821e5a0fc600581daa172d066c0dae1b7e1ce519dd02ab05f8074810b70f2b113c1b9a090111690cb00da5177f02c41d71153d01f400c2190d19240597123a0ff31bcf083e19341cce0f8401841aca0cd3174a16cc056c1be81c510f741d5f01e51ad814e5019a0c5f096918a811a215b70cd80c190eb01a490d2719611bec0e730d0a071d1626110206661bf712bd16821a9301cb194102221e181b9e1535050c06471b640d5607a518c200c306e51d461085183c1b3a0b1b1e8a0b960204005812dc14fc0619178a138612220cbd0a4a02f41ad314ee1b5c1a741e5310971e1b01c60be50e0511800f4601271918071f1c12103a1a24150116f50cf706bc0fde0fdc180203ac1ad500330a5b1620021001d21e4b147004de186e076602e21604187b1db00c7614250de311ec0d2f02370ffd0e801b3404fb03d506e21571129618080c1119ea15cf1105094d0ef508a3140202cf06dc1e37076f02831a4a1ced11fd14a6166b065308a3196001170e45064c069b0d3008610400004e03af15741b6e076a0d811bbe0f011ab4080a06bd1bc70e9e131617731d4616fb182b0f7d108004bc15cc0a5b1c401444165d1c9715f4056008ed0bc01d641dac0ae803ed1ab8173a00980f5b0e1c148503220cbb137f1e830d271b001b4f038e0841084d1d57011a0a8e19cf1c1d10f41e120a3209940a83137c011309c713920ff20f961c5910e2083f048b10af10e30aa91a891ac4107e00190f5517931e3601d10dbd19da0dd70b3e0a4303a807bb1e241cf10fc906340d5c0a291c6a0ce717190e60164d00a50f510020089f18360de10eb10c2d124012db0a3d1ccd15a6035d18dc1d1902b809d3105a01010b2100fe010c0ea9015216bf0db41648197a15aa00db128b0bd714c504b0139a03f31d1c096d14860b330d2503fb0c7d106d1af21dfa0be10e5c174c0923135016f702981da001441d3d154e1c2e1a4c0b600e4c1b5116f316e011010e4d1e18118b0dde045e120412b8035f07a3119a096a190505ed10dc1c6d19110bb903da0b721358008f166f0d23086f017d02ad13370ce203af179d055d0cd7135911871d1e04e0173a0a65067615ca0850125c13c013810f4209101bd3054e1154093f09f71465143f042100460d54150a109f0e1c15151da212a50eee137b0c5804561c06151500f3177909c0039e140b10671e9913a317d316240d6000c409e404b10866092113b208fb0c46023d19af16291c78175a082702520bd80a9410aa1d5f07080da5112c1d16019811c80b49097f0fe80e8a070d196d02290b7d119810a7004d03a51c3114e2018d08b3102b050d04f00865174c03841166123d1d8a041d0fa3175f1c06160917ce09800a4f17b50a260780046c153e177c0a880f8206f503c5112a14bc199f1dfd152b1d1f18f6080f0e831cb115701dea0c7005d81ac10b81037c0f191dd41ba10dd1069d1c280cdc03ea144a0514027a01ec12090e48179116320b3d15b1065b1c8d186d1b6302ec13040b3b09d51cc31b08145a021d07aa0f1c0789059e011e02e40df50ec10f6316080ead1613150c12ba17ab1b9519a51c3a01840c7008611df70c130e7503571e25044e0584109d1d9906890d8714bc107e03380adf07c714270da90ef11d62001213a50892096015a30f400f4c0b1f0551190400e6138d0f3214bc004e13e30f1204dc12b60475073c14000d101019055402860d12063913d013fa10eb0daa09861b7e0f6809b606b318c60d1308221c500fc8179d127c1d9413581e9a17bf0571061e173218081b751be519500b7e08b50254147e0a1510020bcf1cd811bc17150914141c1582172c0cba111d148419bf0cb1196913db13d20052099d1d0e164109b516cd00200069045101f21ca50fe31cba1db61493171e113c127315b8160f1ebc19eb06fd190a09cd0ff21d820f6c117d0578073e0128043210b60bc01b151a311b6e07d60c6f09940f320cff0af601f90e36154714270db1171212761da6068e14360c781a9917c4067c0bfa060d0ecf0b42131f05081b7716bc1ac7185c0d7b1307159e109f122408040dfd09ca1ea01809054607ab0cb30fae0f4614fa1e1c0c6d0aa2058e0b4c1786106b1036050f17b50fe911490e5c16e40258152f0baf0ab9149402ff06d61ccc1dbf0a970d211778180a176b0ab51b1d01bf15a1153c133a1afb08b9042c19ae1aa518e50de51c1918e716110816041900d30c030cff13f914f813590b550fee1870099a18e0063601aa082709bf141c0de002310cc0082d012813cb06e6097c180406b71133111c105d1d2812550e220e04127610ed010e13770d47118f13b3021d16a503ad077207210dff12ee1c6b18ac1a3f0e8a10e0003009e90de60f57021108b214700c38109119170c4706cb097c1b601e141abc038c15d2022e0a0e0b33100410e31082077e1366061503271394156f1b0c07a104a21b86055a06810fc41b3502101e320c8a03b306ca108d116209d3094f02c8049508931bab181a15ba050706b515631e011a00060706ee00cd0413113a1de319fb0bf61da61cbf134c0b3d0fd70c2a05a601190fed1db10d0e083c1af302c8039318dd005212351804014c0fae1c871ba9076a079a09a6125c1ba20a7d12e304830c58153a0a550a0913ff02e81653033d19751ebf02ee14d50a700ac20b5c050b10c01d8217560ac318950786028c03e11e2a17ce105402b916e50d4000a81c390fb40436053d1579017416f6013205fe114606e21bf309ae1aba0150086a0cb915c601c9010e026f1d091abb1058024f10871e6a028f017606f80e3308ca1d87071b085f0aed0b851dd305eb1cd7045e0d6c13630fc0056c02181d661b5817aa166a0c94137512f51c6803bf1a0f11971d0707e7038d1cf3027c0d830a590b420028176804a6125417a013f71b5b0c9f0c4006861525092207d6148c1deb16fe021210b10b2e132216ce1b8101cc09960e1f08e4153a0fc3098812dd0107
private def s1277_f319 : Nat := unpackTree pSplits11 kSplits11 0x3921a9a07d518c819e71db111f40b57121f113c17471e610fcf124e0a070090041b163d1a300daa0ea60ef60d10122500d91c6a0e9e000619ac00ff140712ed161e09780b14186d1020086116eb11ab019f02da09ff0c43174c10d417a819880b0e1924105010fd00c105b40bf11381130e11b2077a0db4002d0ed014870b891a4905d013d917501516080010f90bbf1cfc0f7a12c70d64144b1287000318cd1559067b1c391b2208da18420a2a0d7b18a2094514a809ff0a6d1a8018eb06b51ad810ce18bc1c81028802d01c851b2f1d5a024105f4133f14971996091008651b14175f02cd12c9004b12a302870c6705861c1712c11dc4195418d308dd1bd003cf16c7006218620a0b025917f70bbb103f0a980b001c140777178d1385089100be1e1e1ebd017711fb1da00b6c1e8e1d5911c306a310d812221de215aa0f0c0f8209f7019b1a610dc9174612bf10e10d3205b8012e105217b21cb707cb0fef1b890d85182e169c15040db21cca1e43018617b017a5064d186203ea133f06a7061e16f8115c1d0e000c077d15d4141502ef1919180300d90f6d11bf0abb1846025514121ebe0df705420725048a1cca043e03141ea70aa40f0a1da909fa193212eb15f210bd0dcf17fc1aff001317e21e5208f0156614741c06183c13640ba4125908cd017d18da172a0e7d0dce1c3511800ef602950d29194010bb0d2d0a1409fd0b6a0394121706ee14af07f701c8169311d71b49024910ba1bb9087c1a49153d187301ba1e000a1417d406b61db2109604251c1b170913dc1ba514b801df12700ba11c5518830b47164810641cb91ce61ae9175615a011300d340b72088213fe0dbc1b99022b1a72141b123100a9073e0f8101401cfb013f175d0d2a04051d100ef00d8d0fde0bc60807053a1a4102c70d0e08830f7e169d10a3148d08a70a1719c214010e1814ec00c0105b080c17820cf015041b4713f5010a1e4a1692113f1b3a172e001e0ec112cf0a870c360ad418cd014f157e0292015d04490c1b11ff03b508bd09b5154a0548048018b10a5d0935021314b8109409550ad91781035215fe076f06d101c20e930ffc06b50bce18f2137b18ed14541e9517ad03451d7211a40528059d0a2e12d7154613720c76067606ea048b055e130a104d15860762005311d30b2d0350181c1ad711b219f105f102ba08b3112a028c15d501f116f51a3211f3171d0b9c14a00740005f13d711130c96178711bd080f029e023318a6025e146b0d150e3d0d2507a513a60dcf069400bd1871012211db0d191186074010300c9912220bd61cac1c0903f9137d092511f1187f10f0129a1e661a5d019318f91e6108ea195513601d19118e049e17f30195102711c61ae21e72076312bc0bd602d4181b023108ae0fe1143e15ca04780c76049101910c81108815e71dd8126018de09ff04df07010ed614d719db0fd11da205f1096d139404d40ce60e490caa12a90e350e8e007b03f2005208ba0bfc01f011e2014516ce0a7a0aab12ba10440b2c1ca806d610bf0f9715c713ba0a221e96053201f01c8810470f5e0da1136802d809ec0c91130e0f8f1c50179b17bb09af05b50ecf105005621e98079f0ffc07ac107608cc1c26085405531b9502470717102519771d55138a18e409b416410084022917330aed05190bea0f66028c12c5053f0f0e199500ba1479055707590ac511a41e68160b06c01d181ad405540bb01d8f178a0fc81d1305521255166c03461b1c13dd17bf17351470019a0cf401f306de026015d90b3a043b05e5030e0a2311d91e8110180767152c19bf00701e6311c306570e3903b3088e097c13b300bb07040d4314f10a581074111e060a0af3024506b40b98146811e90af408431e830ba80d4713621e6209101e6902cd1ea207b006ae118310ff02af0bd6132b17a21ac919d013f71db913f8131d1dcb0f661a01147f14d31e7a128f178e11e6081106c71370088f05360bd6116c1cdc0a9f12a5012b00940bf000f203e10693056a04a00f8c0f9b018e04b30d810278068b09ea06760f60124604ae122618f516091b6814dd00f80ade09dc1e0b1dbd16f31d5a14d21c3f1158082b115b093f1e62096f04d117cf06501916021d16921d260f2005dc090c005613931b09019711b31bb401bd0b7214a10f70046c00410de1141811c10d61058403001e0c1c131af3065718390c2405c60fa71875101715201c900f03015b169311ad1d1c14e319ec1c8414f0190b1b5512c0079816c510b41b130d0d1d750e6e1bc906dd0d0a02d119fe164b0ab30ce40f32020108300fe61d8f154805770833122a0dd91800179207bf078501e11eb2003d0e621ba41a5006b51a2e06eb017306000559141f0b6916f709000b2b0e071bfe0f3b0f38165b1b761a5c100a07f11a840e571cf214fa0053055d1d131a2605d118601ae81dab160109271d8202840cc51af20a9713760aa90986034d16051dba0a0a1aa30d440032199c1d9c15171db41ae4042b1633123d18371d3417a407170c150423063304ca00841bf9140d113717000f2404ad1a6e023e103e03c3058d06a01e4815080909197c0b891b310692087a1ead12e81c0718df0693198b194018e016e60ee710cd1687017e0cdf040000f60b71095214f60218075e10be060c19bd068305eb1e9d01e916f0023719da07e91c361dd10b8f04d8023a1b161b1012fe0ee2034d046c0616070817251ea51c790495054a043715f8082900071502121112371051048602931272188305ee193806b80b470fa107ed0a4702ad127a0fa8076d0a03113d118e18d610ec0a2803c1165805b01da5141f0eb00d1f0d790d9d0e9308c913f70e4a00c81def077d137e1c8a01f105a00a8415390b551a5e13df171b185c088912720a1414b80a1a1a1011131260109f15c11d2519401826139a0a63156416120663020e19a10e0a0cf502e5093f080e1b400fa5003d018b0cf0114e0c4a14101e3a1b6d09d70c0203d10c10067e1cab02fb0a691dc316270e411be10a970ced0de31896105301be0b8e1cfc13290dd90ff01dde129b07f502830ec4031d1d2e16bf05cd1bb502490f7415d1199609440cec0bb10e710e65142f0ad811e307860be91de013a005d60b7f17e41d2c00910f2d0d0a1c280a2401cf19be17b5107312291c1b18e7034105600b5f1d3e16b80bc0108c1bbf06f61bf60830130418bc068514c503390359001a08aa1b36154e0ac005bd04ac0db314620dd6028c063b003d13b21a511bd2001b161d093f09100ef31c940c7b0ee203020e440fd60aed0a5b10ea0b84161517ff096f0ac1049a143c171b19be035301d501d204f00f2e06c50a5d0c9d0903146205fd1469045a0d8210df0dd40cf70ebd0f9100da1177012b1a3112ac1b4008fb0e2e0f1508d6042d0e83133a064b12d902b2012308e70fcb05a91c09111c038319801e6014ef12f7040014c0054e1d9f1cee1d030f031ec6013c186c04040f1b197c0dec1b8017e70e9404ef080f196117301aba1a160db60f1e0a2e18570ab80ac709ac01c50a940f06094517d306ab1d3710670f7c0c13
private def s1277_f638 : Nat := unpackTree pSplits11 kSplits11 0x13a3028c0fa6136213c20b1916b51a941e7815550c2b03d817e510a616fd1d1a1e7303e715ee1ba7029b014f1228097f192813ca028b0b080e010a31086b09f60e031a32010104c31b701e9b1a8c0e61044a1af10a501d77143e17310d57033a0ddc104b068912c31080010b144d06ab1d9916b00951007600351e7217140af302c817ef1bd301da10f215e81b6b0300025816721a1a02f90ce4179906e201501a3e1d620d3e09f607c80c6a07df10061a6111880e0e1c721aef17cc00b002821e650e7a13060d700ecb165704a114cf0afe144301740a9e196d1c9214e51ea1147010291b4518ac160917521df41deb108715ad04b81ad21a03071405ee1832059900520af10ed4068b015c07b40f300e2208160c6716d31634143f06980fb402820f9e00bf04e1094307610fa41aa60d97032008600d4a185300960057173a03fc1c7512220a15002d18160078161314cb13ce12981a1d0e421c2f04d416d201b110cc1bcb02cf1bcd0d9b0c10021d18db09f01ca000200d9f1c381ea30d7210da025e0b5d1e921b871d220e8d1d3f1a881a9d177112e31d6909c605a8060a19061c730d0f051d0f02071007be0bdc078813fe04fd0c301a780e38101f1b1f18c108541c8808f80ded132816ee0bd20f9e12d518311e5f0edb01770b3d063100cf027f0176055e13b519680c6316cb07c9120a15cb1ce514c50a63065a0aef0e201412090605f30cba072f103811d2144c11911d61122507a7109705db0719060a01b500d20e5b063a1051183b050310150b260ab70fd31b521b110c88170006d417d606a110bb1dc202ed0f0d09e50aa00eb402791841067e17a214ed02b314ce177f03b10c0d0f240af61b1904040b36082806ec059904201d5e1bab0e520d9c03e50b49086e17e1101218771439112d116d0cec1d9805bc03d908d80a31115d05fe1c7a1e1d0e7616e7022415ff1ab6076e1b511a930f4a094c052e180209fa0ac010700e750c0013e90c2a12b50c0f19ae0b6311ee160910d019941b7713d61d1c10e8143a112c16360b5d059017b418be03171a2e01381843099715b30a5313bf1de70a2f083c1ad10b021846057c10dd18270d8e172b1526078e1aad19591c8117c50c1508dd17d109d31bbb00d21e9c184a1cf2191d0e7d1a940bfb1b7d152b1eaf07ae0fc518bc19700578168c085d008f0fe90bbf1c3f1cd1003d068405b20813028e19981ab7119719c0112806ae020013eb028d0976115d059710f0190d11a305e708b20b5f10f412450dab13f61851059211640d2706a718b2004b028218251e420076113503211b6e1e4c1a3f154d133808c0057c132406941de40db5148c1b6f0ce60c850a6b0092124e083212800a6312db121306240f2813c2114f18ea1dd7106b04a9106a078811b711c81047079f1c2311ee0279022e1b70169d0b8f09dc1c7a014a03e10eae01740c9518580b530fa016dc17fe0638179006581a0b0d960f0f1d4115b714ca1da61c4517590fe102160eb802ad186e13ef1c5c0b6b179900181a8d123a0e061b1214790af9056014a20d0a14f71afe04340fbd1a69019b03370b591db10dda18690d0d10590f0b0960003518f804001bb11b81130c196c15bf007a011a0119126c1e7b1bba1c591c96069a1a3b13fe1b371d431d3b1e3d138c165b0a700bc8192a1c2c1cc9028b1cf90f2f072415830871083b14150eba0b300898169e0feb182400a21dec10a115b90a0507a509ce144b19e315851b23152d1d271e77153d19060de115f707a50d2017070d34124202d3024c15b6177417d51d370b8e1534065d1c821c1404e00e91026b0d1b00f211dd197808d412851672100b02e519cc0b7c0079029c0bab014715310d1307de0f421cbf1c0d18010fc01c89084c131506b516c7141d0d3c02c00a780d8b1e8507e3118e044b0f5a062209061d6e084e111f13d51496188e1c24113d0b3c088009a30c110b8e000104011a14150610de06b90c6e126e1a1216cd17340ab91106125e01f7132f0402087806fb069709b21e620bd804a6168215d9176d0c0c01660e3706a01bec0232028101960c1e03961be30cb717471bea1322061e176a1d350f05026706f5146a1973136c19a012e517230661148c169e16b102f50542196018190b24088c0859070112c60c4c03ef17100129140018d41966038a134a055715bf0be9080e100f1b89181907020f8016771dc9167c0457032a16c8194d14740bd2104803ea168f118113f813fc1836061719bc09961c2e032c1bfd100a1cc00eb91b2206f110010bd40f581afb06c2047115c0111311cb0272027b17f508701ac609570d3a07bd06411cc60bf011f10e4b01d105551614165e15ea121e18c317da115f15310cbe17b41bd40f5a06fc12180bf217d501db05e914e9189b0104103b0928107007771d9d1ca1181c080711e518150af20626185c0a9f1a091bc81b52046609d91121040108bb11be068503bf0a650deb063218d40bfa16700e0c0839142c079b072300f301dd1dd11e6d14ca04a316f6057510de05be1beb05ec01ce00ef03840b49059916bd19d31b9e165305920df6004015dc16bb190116791a190e9a15c60db80078146208530fd007fa15eb112e135517cc15411158120c0b5305280c5a10a301b205e91ccf170502ab04540ea708c10168117616fc0cee107f12980adb07ed13eb060404c70b0a1cdf00951a6f09d5183b13eb0a9315590e5e167e183e025600830296030e03bd045c13351dab0aee10cf1e3809830a861e741753102719b31e161a280f241c3c026f05e20feb09a605041c9807a2063d145a0d780e3311c005b5148e0b51051b0abf10a60fe804e20efa112b0fd717130e8308830a681287018900b319ab05a712181bd7033d0c940cc60cc711a61c3b05841979155a137d0c6d115007d80c7d1681140801120d50069a07b100430590096e17d71b3b0cd71cc2125017ad0bb71c451c781cd50a86046a0a5003f70cbb1db9014d059809f009f118c718ca1bb10fce171519b8039e121f01d0107d0ac01c101bee02340e67133a0b060c67158015ce1d461954185e091c002012a00886066f1023107016dc19c90f8f047302cf194011fa08ac08750ce216e90cee0e3619cd19720337122b0f4d122110030935017700c40d6b083508c9195f18fe1eaa174c14741b9a0b4a1bd606b400c51c090e17085817e00b15102d0d8f054a037c1a830f6104e719ed0f320ba90f7a079607dd1cbe1a2404910bbf172308cd060117c40b7d01060635064c179a01e706181d3915fc03a319c00fdd189013fe142d03470e1f006f02fc060c0703085f1b681c3f152a0dff1bf505f40a5a09af096211bd0b4c1b6f101407f51d1a164a0e86054e14820c541795081e17011d7c0ef803d51eb51e88163300a703be06ac1be81a2b17f31aa71260068d05b81d34160912e81c5913711b5d0684128110ac089119591e710cd1140a1deb1e990c0210121b29188e1ce7056810b708ab122a054712870b461665145d04fc0d3d059c04281a67070f14421c391e941a181a311d6a1aca16d218030ef4143e
private def s1277_f1276 : Nat := unpackTree pSplits11 kSplits11 0x1962158909af1864070b09920e0302ca10bf0f96118b1d2a15ff1962158909af1864070b09920e0302ca10bf0f9617600872078401ef1b8415ab0053153715ba081e0e9905881bc51d0311971c2719e11cc80de0084e0a8d1510115214b409a807071e6d16fa01a8147604a80218061b1dce1cb00da50fd81b5e13be09e917e7161005ff15e81de3133906651a381d24071d177113d603400178095613120e271e8809a412190c101ae8040b11bb144910d201291cd2132816480b8b16cd0d25061e067815821c85046a0231069017ab162c1a02124e146b082614da086f1d010ca1113f1950169e02900df908c317c50cc10cbe191c02a30c57125b1b7302ea0dcc041506cb04b500cf17631d471b1e0ee11e3d0461044b15fb11011969081f02d6086e198318ff163015500061082e160a13690e83118501a709e50bcb09a41be201c40dab0aef0457109e1c041a051c0f12ea11e11b0b1d2f01950c6806e60341042602e41a030344136c132909a602f00d680cb216ae0c3502f40306141f0cfe0dea11ac145b090a197513891c1111fe1bfa1e5004ac09df0d941cc3082a011e14240c620f2903501202144e0f1506b112350564004a01661b1009d50dd00e560a2c07591d8507c406fc1e35064414f9199b189e058804381d240ef91a5e00470ec306f0186a08b204a50235146e1c5911941afb045b0221049c10fd13361b340bc60021071b0b4f037f003e044b00d70ce61d69010806e8019507fa15b6170a0b04186d1a2910ec057c189f18f5133b0a4d1bf807b509fd079413a907400f191b3f08990b96178a145104ea19a3151509ba10b508670dc7007515401ebc041e1576184106e7035e11bb1cd00d4a11da0752169b1e3414bf1b4314dc1945046d1e7d0019135a14d51a87132a159e1a8f0e49136a037f171e083703c4160b091e183b0e210876082012871ddd00e901d01d9b0dec1a7f0e371020141a09d91be216591e3a11931ccd095317950e4300bd1c4e07c70cb912090ff60fc71e310e4d0f0c1daf1cea13411e06193318d903ba1dbe094f137a068b06b00c8512c11bf8108413a90d2c086f002b05581d2616d10772171e079d11bb002d09b110550e0b056b062f11491d3e1e5f04d20e8706220e5b106206da000605bc05100f7b141c151610461a931a080fef07ca0944162f080815031391102c0de305d70141128c1aa60cf901b6014915f704440b240ef7080b058214a0132f0fcd0b5b0fb51db8130017200ffb05c318ed153d137704f41e7413b10ef818a81ce113a0196503e21b710ffc16f319d0092718b6051c0cad1dda009713d20fea0f9906ff007e056b1479014f02c41bab1a971dc80b17156808ca1cef1676127a0bde1cc115a11d3c1be503ea0830182a0c13002802d61c380f9815eb1106115b13ad18320b8910ed0a831c9a11b506921689180f0b0b02651572047907db1914022411a111061cfb15391525111213ba073d105b190c189b044307c81dae18d405570bd608f41c181d53041d0c0c07d11ba2143b15740f4901780c82124b066502950b3f10b9105e1d0415600f1d07fe062c1db21c1e0130158805a003d912c300c818810c84037711f11585064407120a9e019b17950deb0084097410a716610e5f0e310ac701ae0327157313bb16e41d741cf017b911fd1864062c101600e91a4b096e1b6018d2104c1dc216021c65107612780291071309040f5213ee061f15c308a41b221bb608f208f610ee06d60c821780193403ae1a1b02c514ec05251db7100b123c003000a918cb0ab703240e3c0b7a1e9907c719fd1c100342044f08fe08e000781898043d0eac0e8f1d000fab12b51be10b920eb207d913c50b780292058817341912000a0b74162b1a2b065b04c70fee1e780fac094016cd0efc10d11b540f9d0d78118f06a41201174e194a0b4b0eee11361ca914b50b29090b16970e6a1857051b11d61e2f1331141c0e7c032c15561c92124418361121073413ed07fc0f7f10eb1cb716af0ff807be09f012270d91174516de1c5a1c770a3008d208f11da810381bb008c80e2e0e331ba8144b17c407b01032046e183708910cda132d12600105127711950bf9013f1aab1c7412e50eb719ca03c206500a0a1116034c116e1bc10fa60e22094b07fc16c106b71b24167a092810b219b41281033f127a1a3e009e1a330d25106208250b6d0e7d0e63118602771d42085116691bb501e2190f13ca1ead19cc15af0c50177c013d1d3c0a670b9302dc048409511c7b0a08024514f20d6305d40d0014fa081803b81b7d03a11c761d9a1bbd0fa515e5078c160d12d7135e0c9313af1e5a07d611b606ae01d2021c043c018f079d0198141406d516bf0dee06180214129e11e10af81c2c18e2134316550e26189e1971048a19e015af14191a5e1e3b17440b0c17561abe09d9059d1e671b8d021a0abc1e8c0bc80dad0264076314fc1c691dc50a230c501cea19c41dd102f60a7717d711210918150f18e102980fad0d85034810050cd11479196000a402d907961e7514b20ed81d750ebe0b4801790f250f0f046518df122610290eda08420dd703a80ff6196212bd0b6217d41d4f06831d34066e12f110590605112a0175146e0f161100014710c309e50ab405f4169b1314086e08770f13001d193a023703a61d460971124611370caf13d109c4165416d406ca16f802021419009100cd156700350fd319dd1816048c1d1e0464174e056a1d890311179b02341c0916da00df0a500f3102f0102d179c06bd015204f41447107a129110ba0bec1ec115d7060f1a2d00f802351d6007990d9a158507ab03560576020c12d20dcc163f138e10b110150ef3141d04d8063504961af001061059051d0ecd01ff13061c621726103c07a2001511500c6c127f03e5010a022d1691130a009605e71a260fc60c2e098b196d0e020f4816b507c6101e14271448010f062a05db08c418aa18ad125a078915ac1c6319b21d490e771b100ebb076008390840166b08800e0b1c6a037a1717114805ad075a1775100714f30fa11ba6036f04cd0f7c0028051e01510ee00039136901ed18ef1c5e133c1a27103617200495070c0c1f03000a970a9815fd12c403401a970664050f049816e3102104691616194d1cde1135033602b1156d0077121b160710400d7d046f1a161413017109660cc905d418da0257130d169319380bf9125b0d2a10e6142c1c1a0efc05ab1d7a02b70c4c09a70fe4164c01de02351bff18dd1e8c1e060280060c119911a816531e641d7d05f215ca03750d5e12bf1c200fc70fa40020189e091f0994073612210ed900f401d507be101517e20d070e9804ae1ae6094b1df6143b11fb1e18154c19eb06f3050019ab0c29186f0a80031d0de91d6800df1dde134c165d0ec013f11243097517eb12900fcb0ea20f9f09f3157e154c03a308c9006a13e0189c01161dd10a2115d511011b61013d17f71eb2080805fe0769101803c11d2908c81864156500ec1d34089f123a0cfc0d3f1a7814211bb107d814fc09530fd719f113050bb80d310d78031315ee048115ff

private theorem s1277_step_1 : kronPowLoop8 s1277_bp 7879 sp8 14 7879 KBase 1 = s1277_f1 := by rfl
private theorem s1277_step_2 : kronComp8 s1277_bp 7879 sp8 5 6 s1277_f1 s1277_f1 = s1277_f2 := by rfl
private theorem s1277_step_4 : kronComp8 s1277_bp 7879 sp8 5 6 s1277_f2 s1277_f2 = s1277_f4 := by rfl
private theorem s1277_step_8 : kronComp8 s1277_bp 7879 sp8 5 6 s1277_f4 s1277_f4 = s1277_f8 := by rfl
private theorem s1277_step_9 : kronPowLoop8 s1277_bp 7879 sp8 14 7879 s1277_f8 1 = s1277_f9 := by rfl
private theorem s1277_step_18 : kronComp8 s1277_bp 7879 sp8 5 6 s1277_f9 s1277_f9 = s1277_f18 := by rfl
private theorem s1277_step_19 : kronPowLoop8 s1277_bp 7879 sp8 14 7879 s1277_f18 1 = s1277_f19 := by rfl
private theorem s1277_step_38 : kronComp8 s1277_bp 7879 sp8 5 6 s1277_f19 s1277_f19 = s1277_f38 := by rfl
private theorem s1277_step_39 : kronPowLoop8 s1277_bp 7879 sp8 14 7879 s1277_f38 1 = s1277_f39 := by rfl
private theorem s1277_step_78 : kronComp8 s1277_bp 7879 sp8 5 6 s1277_f39 s1277_f39 = s1277_f78 := by rfl
private theorem s1277_step_79 : kronPowLoop8 s1277_bp 7879 sp8 14 7879 s1277_f78 1 = s1277_f79 := by rfl
private theorem s1277_step_158 : kronComp8 s1277_bp 7879 sp8 5 6 s1277_f79 s1277_f79 = s1277_f158 := by rfl
private theorem s1277_step_159 : kronPowLoop8 s1277_bp 7879 sp8 14 7879 s1277_f158 1 = s1277_f159 := by rfl
private theorem s1277_step_318 : kronComp8 s1277_bp 7879 sp8 5 6 s1277_f159 s1277_f159 = s1277_f318 := by rfl
private theorem s1277_step_319 : kronPowLoop8 s1277_bp 7879 sp8 14 7879 s1277_f318 1 = s1277_f319 := by rfl
private theorem s1277_step_638 : kronComp8 s1277_bp 7879 sp8 5 6 s1277_f319 s1277_f319 = s1277_f638 := by rfl
private theorem s1277_step_1276 : kronComp8 s1277_bp 7879 sp8 5 6 s1277_f638 s1277_f638 = s1277_f1276 := by rfl
private theorem s1277_step_1277 : kronPowLoop8 s1277_bp 7879 sp8 14 7879 s1277_f1276 1 = KBase := by rfl
private theorem s1277_no_root : checkNoRootTrinom 1277 7879 = true := by rfl

private theorem s1277_frob_chain (hq : IsPrimeNat 7879) : FrobValid 1277 7879 1277 KBase := by
  have hv : ValidKronParams 1277 7879 8 := ⟨by decide, by decide, by decide, by decide⟩
  have hsp : IsSplitChain KBase8 8 sp8 := buildSplitPows_chain KBase8 8
  have hbp : s1277_bp = KBase ^ 1277 := @fastPow_eq KBase 1277 (by decide)
  have hq14 : 7879 < 2 ^ 14 := by decide
  have hkb5 : 5 ≤ 5 := by decide
  have hdeg : 1277 ≤ 2 ^ (5 + 6) := by decide
  have hf1 := frobValid_base_fast hbp hv hsp hq14 s1277_step_1
  have hf2 := frobValid_comp_fast hbp hq hv hsp hkb5 hdeg hf1 hf1 s1277_step_2
  have hf4 := frobValid_comp_fast hbp hq hv hsp hkb5 hdeg hf2 hf2 s1277_step_4
  have hf8 := frobValid_comp_fast hbp hq hv hsp hkb5 hdeg hf4 hf4 s1277_step_8
  have hf9 := frobValid_pow_q_fast hbp hq hv hsp hq14 hf8 s1277_step_9
  have hf18 := frobValid_comp_fast hbp hq hv hsp hkb5 hdeg hf9 hf9 s1277_step_18
  have hf19 := frobValid_pow_q_fast hbp hq hv hsp hq14 hf18 s1277_step_19
  have hf38 := frobValid_comp_fast hbp hq hv hsp hkb5 hdeg hf19 hf19 s1277_step_38
  have hf39 := frobValid_pow_q_fast hbp hq hv hsp hq14 hf38 s1277_step_39
  have hf78 := frobValid_comp_fast hbp hq hv hsp hkb5 hdeg hf39 hf39 s1277_step_78
  have hf79 := frobValid_pow_q_fast hbp hq hv hsp hq14 hf78 s1277_step_79
  have hf158 := frobValid_comp_fast hbp hq hv hsp hkb5 hdeg hf79 hf79 s1277_step_158
  have hf159 := frobValid_pow_q_fast hbp hq hv hsp hq14 hf158 s1277_step_159
  have hf318 := frobValid_comp_fast hbp hq hv hsp hkb5 hdeg hf159 hf159 s1277_step_318
  have hf319 := frobValid_pow_q_fast hbp hq hv hsp hq14 hf318 s1277_step_319
  have hf638 := frobValid_comp_fast hbp hq hv hsp hkb5 hdeg hf319 hf319 s1277_step_638
  have hf1276 := frobValid_comp_fast hbp hq hv hsp hkb5 hdeg hf638 hf638 s1277_step_1276
  have hf1277 := frobValid_pow_q_fast hbp hq hv hsp hq14 hf1276 s1277_step_1277
  exact hf1277


/-- **NIST CERTIFICATE 1 (`sntrup653` — `t⁶⁵³ - t - 1` mod ACTUAL NIST `q = 4621`):**
    Kernel-verifies in Lean 4's core typechecker (zero Mathlib, zero `native_decide`, zero `set_option`):
    1. `𝔽_4621[t]/(t^653 - t - 1)` is a finite field (so every nonzero ciphertext polynomial is invertible),
    2. `t^653 - t - 1` is irreducible over `ℤ[t]` among monic polynomials,
    3. `653` has no proper divisors (`∀ m, 1 < m → m < 653 → ¬ m ∣ 653`), classically ruling out
       proper intermediate subfields of `ℚ[t]/(t^653 - t - 1)` by the Tower Law. -/
theorem sntrup653_irred_certified :
    fpIsIrred 4621 (pmOfPoly 4621 (monicZPoly (ntruPrimeVecZ 653 (by decide)))) ∧
    (∀ A B : ZPoly, zPolyIsMonic A → zPolyIsMonic B →
      polyMul A B = monicZPoly (ntruPrimeVecZ 653 (by decide)) → A = [1] ∨ B = [1]) ∧
    (∀ m : Nat, 1 < m → m < 653 → ¬ (m ∣ 653)) := by
  have hp : IsPrimeNat 653 := isPrimeNat_of_check (p := 653) (bound := 26) (by decide)
  have hq : IsPrimeNat 4621 := isPrimeNat_of_tree_check (bound := 68) (by decide) (by decide) (by decide) (by rfl)
  exact trinom_irred_of_frob_cert (by decide) (by decide) hp hq s653_no_root (s653_frob_chain hq)

/-- **NIST CERTIFICATE 2 (`sntrup761` — `t⁷⁶¹ - t - 1` mod ACTUAL OpenSSH/NIST `q = 4591`):**
    Kernel-verifies for the OpenSSH 9.0–9.9 default (still supported in 10.0+) key-exchange ring:
    1. `𝔽_4591[t]/(t^761 - t - 1)` is a finite field,
    2. `t^761 - t - 1` is irreducible over `ℤ[t]` among monic polynomials,
    3. `761` has no proper divisors (`∀ m, 1 < m → m < 761 → ¬ m ∣ 761`), classically ruling out
       proper intermediate subfields of `ℚ[t]/(t^761 - t - 1)` by the Tower Law. -/
theorem sntrup761_irred_certified :
    fpIsIrred 4591 (pmOfPoly 4591 (monicZPoly (ntruPrimeVecZ 761 (by decide)))) ∧
    (∀ A B : ZPoly, zPolyIsMonic A → zPolyIsMonic B →
      polyMul A B = monicZPoly (ntruPrimeVecZ 761 (by decide)) → A = [1] ∨ B = [1]) ∧
    (∀ m : Nat, 1 < m → m < 761 → ¬ (m ∣ 761)) := by
  have hp : IsPrimeNat 761 := isPrimeNat_of_check (p := 761) (bound := 28) (by decide)
  have hq : IsPrimeNat 4591 := isPrimeNat_of_tree_check (bound := 68) (by decide) (by decide) (by decide) (by rfl)
  exact trinom_irred_of_frob_cert (by decide) (by decide) hp hq s761_no_root (s761_frob_chain hq)

/-- **NIST CERTIFICATE 3 (`sntrup857` — `t⁸⁵⁷ - t - 1` mod ACTUAL NIST `q = 5167`):**
    Kernel-verifies for `sntrup857`:
    1. `𝔽_5167[t]/(t^857 - t - 1)` is a finite field,
    2. `t^857 - t - 1` is irreducible over `ℤ[t]` among monic polynomials,
    3. `857` has no proper divisors (`∀ m, 1 < m → m < 857 → ¬ m ∣ 857`), classically ruling out
       proper intermediate subfields of `ℚ[t]/(t^857 - t - 1)` by the Tower Law. -/
theorem sntrup857_irred_certified :
    fpIsIrred 5167 (pmOfPoly 5167 (monicZPoly (ntruPrimeVecZ 857 (by decide)))) ∧
    (∀ A B : ZPoly, zPolyIsMonic A → zPolyIsMonic B →
      polyMul A B = monicZPoly (ntruPrimeVecZ 857 (by decide)) → A = [1] ∨ B = [1]) ∧
    (∀ m : Nat, 1 < m → m < 857 → ¬ (m ∣ 857)) := by
  have hp : IsPrimeNat 857 := isPrimeNat_of_check (p := 857) (bound := 30) (by decide)
  have hq : IsPrimeNat 5167 := isPrimeNat_of_tree_check (bound := 72) (by decide) (by decide) (by decide) (by rfl)
  exact trinom_irred_of_frob_cert (by decide) (by decide) hp hq s857_no_root (s857_frob_chain hq)

/-- **NIST CERTIFICATE 4 (`sntrup1277` — `t¹²⁷⁷ - t - 1` mod ACTUAL NIST Cat-5 `q = 7879`):**
    Kernel-verifies for the highest-security Category-5 Streamlined NTRU Prime ring:
    1. `𝔽_7879[t]/(t^1277 - t - 1)` is a finite field,
    2. `t^1277 - t - 1` is irreducible over `ℤ[t]` among monic polynomials,
    3. `1277` has no proper divisors (`∀ m, 1 < m → m < 1277 → ¬ m ∣ 1277`), classically ruling out
       proper intermediate subfields of `ℚ[t]/(t^1277 - t - 1)` by the Tower Law. -/
theorem sntrup1277_irred_certified :
    fpIsIrred 7879 (pmOfPoly 7879 (monicZPoly (ntruPrimeVecZ 1277 (by decide)))) ∧
    (∀ A B : ZPoly, zPolyIsMonic A → zPolyIsMonic B →
      polyMul A B = monicZPoly (ntruPrimeVecZ 1277 (by decide)) → A = [1] ∨ B = [1]) ∧
    (∀ m : Nat, 1 < m → m < 1277 → ¬ (m ∣ 1277)) := by
  have hp : IsPrimeNat 1277 := isPrimeNat_of_check (p := 1277) (bound := 36) (by decide)
  have hq : IsPrimeNat 7879 := isPrimeNat_of_tree_check (bound := 89) (by decide) (by decide) (by decide) (by rfl)
  exact trinom_irred_of_frob_cert (by decide) (by decide) hp hq s1277_no_root (s1277_frob_chain hq)

/-- **UNIFIED MASTER CERTIFICATE — FOUR NIST ROUND 3 STREAMLINED NTRU PRIME RINGS
    (`sntrup653 / 4621`, `sntrup761 / 4591`, `sntrup857 / 5167`, `sntrup1277 / 7879`;
    `sntrup953` and `sntrup1013` are not included here):**
    Simultaneously certifies Parts II + III + IV for these four NIST Streamlined NTRU Prime
    parameter sets in one `[propext]`-only Lean 4 theorem:
    - **Part II:** Exact complex root annulus, ring multiplication expansion `≤ 2`, and exact `k* = 2`
      contraction `𝒩_F(2) ≤ 3` (torsion-free single-axiom realizability is proved separately in
      `NonCyclotomicRingCertifier.ntruPrime_single_axiom_realizable`);
    - **Part III:** Prime degree (`IsPrimeNat p`), no proper divisors of `p` (classically ruling out
      proper intermediate subfields by the Tower Law), and a non-commuting pair of permutations in
      `S_p` (classically witnessing non-Abelian `S_p`, and non-cyclotomicity via Kronecker–Weber
      once `Gal = S_p` is deduced from `NistSpGaloisRigidity` + Dedekind's theorem);
    - **Part IV:** Finite-field ciphertext-ring irreducibility (`𝔽_q[t]/(t^p - t - 1)` is a field at
      each ring's actual NIST prime `q`) AND monic `ℤ[t]`-irreducibility. -/
theorem nist_sntrup_all_four_complete_certified :
    -- (1) sntrup653 (q = 4621)
    ((∀ {K : Type} (R : OrderedSqRing K), ¬ R.P (R.neg R.one) →
        ∀ lam : K × K, cEvalZPoly R (monicZPoly (ntruPrimeVecZ 653 (by decide))) lam = R.cZero →
          (¬ R.P (R.sub (rNat R (9925 * 9925)) (R.mul (rNat R (10000 * 10000)) (R.cNorm lam)))) ∧
          (¬ R.P (R.sub (R.mul (rNat R (10000 * 10000)) (R.cNorm lam)) (rNat R (10011 * 10011)))) ∧
          (∀ u v : Nat → Int, l1Norm 653 (trinomialMul 653 u v) ≤ 2 * (l1Norm 653 u * l1Norm 653 v)) ∧
          (matInvNorm1 (by decide) (ntruPrimeVecZ 653 (by decide)) 2 ≤ 3)) ∧
      fpIsIrred 4621 (pmOfPoly 4621 (monicZPoly (ntruPrimeVecZ 653 (by decide)))) ∧
      (∀ A B : ZPoly, zPolyIsMonic A → zPolyIsMonic B →
        polyMul A B = monicZPoly (ntruPrimeVecZ 653 (by decide)) → A = [1] ∨ B = [1]) ∧
      IsPrimeNat 653 ∧ (∀ m, 1 < m → m < 653 → ¬ (m ∣ 653)) ∧
      (∃ σ τ : Perm 653, ¬ PermEq (permMul σ τ) (permMul τ σ))) ∧
    -- (2) sntrup761 (q = 4591, OpenSSH 9.0–9.9 default)
    ((∀ {K : Type} (R : OrderedSqRing K), ¬ R.P (R.neg R.one) →
        ∀ lam : K × K, cEvalZPoly R (monicZPoly (ntruPrimeVecZ 761 (by decide))) lam = R.cZero →
          (¬ R.P (R.sub (rNat R (9934 * 9934)) (R.mul (rNat R (10000 * 10000)) (R.cNorm lam)))) ∧
          (¬ R.P (R.sub (R.mul (rNat R (10000 * 10000)) (R.cNorm lam)) (rNat R (10010 * 10010)))) ∧
          (∀ u v : Nat → Int, l1Norm 761 (trinomialMul 761 u v) ≤ 2 * (l1Norm 761 u * l1Norm 761 v)) ∧
          (matInvNorm1 (by decide) (ntruPrimeVecZ 761 (by decide)) 2 ≤ 3)) ∧
      fpIsIrred 4591 (pmOfPoly 4591 (monicZPoly (ntruPrimeVecZ 761 (by decide)))) ∧
      (∀ A B : ZPoly, zPolyIsMonic A → zPolyIsMonic B →
        polyMul A B = monicZPoly (ntruPrimeVecZ 761 (by decide)) → A = [1] ∨ B = [1]) ∧
      IsPrimeNat 761 ∧ (∀ m, 1 < m → m < 761 → ¬ (m ∣ 761)) ∧
      (∃ σ τ : Perm 761, ¬ PermEq (permMul σ τ) (permMul τ σ))) ∧
    -- (3) sntrup857 (q = 5167)
    ((∀ {K : Type} (R : OrderedSqRing K), ¬ R.P (R.neg R.one) →
        ∀ lam : K × K, cEvalZPoly R (monicZPoly (ntruPrimeVecZ 857 (by decide))) lam = R.cZero →
          (¬ R.P (R.sub (rNat R (9940 * 9940)) (R.mul (rNat R (10000 * 10000)) (R.cNorm lam)))) ∧
          (¬ R.P (R.sub (R.mul (rNat R (10000 * 10000)) (R.cNorm lam)) (rNat R (10009 * 10009)))) ∧
          (∀ u v : Nat → Int, l1Norm 857 (trinomialMul 857 u v) ≤ 2 * (l1Norm 857 u * l1Norm 857 v)) ∧
          (matInvNorm1 (by decide) (ntruPrimeVecZ 857 (by decide)) 2 ≤ 3)) ∧
      fpIsIrred 5167 (pmOfPoly 5167 (monicZPoly (ntruPrimeVecZ 857 (by decide)))) ∧
      (∀ A B : ZPoly, zPolyIsMonic A → zPolyIsMonic B →
        polyMul A B = monicZPoly (ntruPrimeVecZ 857 (by decide)) → A = [1] ∨ B = [1]) ∧
      IsPrimeNat 857 ∧ (∀ m, 1 < m → m < 857 → ¬ (m ∣ 857)) ∧
      (∃ σ τ : Perm 857, ¬ PermEq (permMul σ τ) (permMul τ σ))) ∧
    -- (4) sntrup1277 (q = 7879, Category-5)
    ((∀ {K : Type} (R : OrderedSqRing K), ¬ R.P (R.neg R.one) →
        ∀ lam : K × K, cEvalZPoly R (monicZPoly (ntruPrimeVecZ 1277 (by decide))) lam = R.cZero →
          (¬ R.P (R.sub (rNat R (9957 * 9957)) (R.mul (rNat R (10000 * 10000)) (R.cNorm lam)))) ∧
          (¬ R.P (R.sub (R.mul (rNat R (10000 * 10000)) (R.cNorm lam)) (rNat R (10006 * 10006)))) ∧
          (∀ u v : Nat → Int, l1Norm 1277 (trinomialMul 1277 u v) ≤ 2 * (l1Norm 1277 u * l1Norm 1277 v)) ∧
          (matInvNorm1 (by decide) (ntruPrimeVecZ 1277 (by decide)) 2 ≤ 3)) ∧
      fpIsIrred 7879 (pmOfPoly 7879 (monicZPoly (ntruPrimeVecZ 1277 (by decide)))) ∧
      (∀ A B : ZPoly, zPolyIsMonic A → zPolyIsMonic B →
        polyMul A B = monicZPoly (ntruPrimeVecZ 1277 (by decide)) → A = [1] ∨ B = [1]) ∧
      IsPrimeNat 1277 ∧ (∀ m, 1 < m → m < 1277 → ¬ (m ∣ 1277)) ∧
      (∃ σ τ : Perm 1277, ¬ PermEq (permMul σ τ) (permMul τ σ))) := by
  have ⟨h653_p, h761_p, h857_p, h1277_p⟩ := nist_sntrup_primes_zero_subfields_and_Sp_rigidity
  have h653_i := sntrup653_irred_certified
  have h761_i := sntrup761_irred_certified
  have h857_i := sntrup857_irred_certified
  have h1277_i := sntrup1277_irred_certified
  exact ⟨⟨fun R hN lam hR => sntrup653_certified R hN lam hR,
          h653_i.1, h653_i.2.1, h653_p.1, h653_p.2.1, h653_p.2.2⟩,
         ⟨fun R hN lam hR => sntrup761_certified R hN lam hR,
          h761_i.1, h761_i.2.1, h761_p.1, h761_p.2.1, h761_p.2.2⟩,
         ⟨fun R hN lam hR => sntrup857_certified R hN lam hR,
          h857_i.1, h857_i.2.1, h857_p.1, h857_p.2.1, h857_p.2.2⟩,
         ⟨fun R hN lam hR => sntrup1277_certified R hN lam hR,
          h1277_i.1, h1277_i.2.1, h1277_p.1, h1277_p.2.1, h1277_p.2.2⟩⟩

/-! ============================================================================
## AXIOM AUDIT — ALL 85 PUBLIC THEOREMS (AT MOST `[propext]`: 2 ZERO-AXIOM, 83 `[propext]`-ONLY)
============================================================================ -/

/-- info: 'PrimeDegreeIrreducibility.pmTrim_idem' depends on axioms: [propext] -/
#guard_msgs in #print axioms pmTrim_idem

/-- info: 'PrimeDegreeIrreducibility.pmEq_of_trim_coeff' depends on axioms: [propext] -/
#guard_msgs in #print axioms pmEq_of_trim_coeff

/-- info: 'PrimeDegreeIrreducibility.pmCoeff_pmAdd' depends on axioms: [propext] -/
#guard_msgs in #print axioms pmCoeff_pmAdd

/-- info: 'PrimeDegreeIrreducibility.pmTrim_pmAdd' depends on axioms: [propext] -/
#guard_msgs in #print axioms pmTrim_pmAdd

/-- info: 'PrimeDegreeIrreducibility.pmTrim_pmSub' depends on axioms: [propext] -/
#guard_msgs in #print axioms pmTrim_pmSub

/-- info: 'PrimeDegreeIrreducibility.pmCoeff_pmMul' depends on axioms: [propext] -/
#guard_msgs in #print axioms pmCoeff_pmMul

/-- info: 'PrimeDegreeIrreducibility.pmTrim_pmMul' depends on axioms: [propext] -/
#guard_msgs in #print axioms pmTrim_pmMul

/-- info: 'PrimeDegreeIrreducibility.pmAdd_comm' depends on axioms: [propext] -/
#guard_msgs in #print axioms pmAdd_comm

/-- info: 'PrimeDegreeIrreducibility.pmAdd_assoc' depends on axioms: [propext] -/
#guard_msgs in #print axioms pmAdd_assoc

/-- info: 'PrimeDegreeIrreducibility.pmAdd_zero_left' depends on axioms: [propext] -/
#guard_msgs in #print axioms pmAdd_zero_left

/-- info: 'PrimeDegreeIrreducibility.pmAdd_zero_right' depends on axioms: [propext] -/
#guard_msgs in #print axioms pmAdd_zero_right

/-- info: 'PrimeDegreeIrreducibility.pmMul_comm' depends on axioms: [propext] -/
#guard_msgs in #print axioms pmMul_comm

/-- info: 'PrimeDegreeIrreducibility.pmMul_trim_left' depends on axioms: [propext] -/
#guard_msgs in #print axioms pmMul_trim_left

/-- info: 'PrimeDegreeIrreducibility.pmMul_trim_right' depends on axioms: [propext] -/
#guard_msgs in #print axioms pmMul_trim_right

/-- info: 'PrimeDegreeIrreducibility.pmMul_one_left' depends on axioms: [propext] -/
#guard_msgs in #print axioms pmMul_one_left

/-- info: 'PrimeDegreeIrreducibility.pmMul_one_right' depends on axioms: [propext] -/
#guard_msgs in #print axioms pmMul_one_right

/-- info: 'PrimeDegreeIrreducibility.pmMul_add_left' depends on axioms: [propext] -/
#guard_msgs in #print axioms pmMul_add_left

/-- info: 'PrimeDegreeIrreducibility.pmMul_add_right' depends on axioms: [propext] -/
#guard_msgs in #print axioms pmMul_add_right

/-- info: 'PrimeDegreeIrreducibility.pmMul_assoc' depends on axioms: [propext] -/
#guard_msgs in #print axioms pmMul_assoc

/-- info: 'PrimeDegreeIrreducibility.pmDvd_iff_exists_mul' depends on axioms: [propext] -/
#guard_msgs in #print axioms pmDvd_iff_exists_mul

/-- info: 'PrimeDegreeIrreducibility.pmCong_refl' depends on axioms: [propext] -/
#guard_msgs in #print axioms pmCong_refl

/-- info: 'PrimeDegreeIrreducibility.pmCong_symm' depends on axioms: [propext] -/
#guard_msgs in #print axioms pmCong_symm

/-- info: 'PrimeDegreeIrreducibility.pmCong_trans' depends on axioms: [propext] -/
#guard_msgs in #print axioms pmCong_trans

/-- info: 'PrimeDegreeIrreducibility.pmCong_of_trim_eq' depends on axioms: [propext] -/
#guard_msgs in #print axioms pmCong_of_trim_eq

/-- info: 'PrimeDegreeIrreducibility.pmCong_add' depends on axioms: [propext] -/
#guard_msgs in #print axioms pmCong_add

/-- info: 'PrimeDegreeIrreducibility.pmCong_mul' depends on axioms: [propext] -/
#guard_msgs in #print axioms pmCong_mul

/-- info: 'PrimeDegreeIrreducibility.pmCong_of_dvd' depends on axioms: [propext] -/
#guard_msgs in #print axioms pmCong_of_dvd

/-- info: 'PrimeDegreeIrreducibility.pmCong_iff_dvd_sub' depends on axioms: [propext] -/
#guard_msgs in #print axioms pmCong_iff_dvd_sub

/-- info: 'PrimeDegreeIrreducibility.pmEvalNat_trim' depends on axioms: [propext] -/
#guard_msgs in #print axioms pmEvalNat_trim

/-- info: 'PrimeDegreeIrreducibility.pmEvalNat_add' depends on axioms: [propext] -/
#guard_msgs in #print axioms pmEvalNat_add

/-- info: 'PrimeDegreeIrreducibility.pmEvalNat_mul' depends on axioms: [propext] -/
#guard_msgs in #print axioms pmEvalNat_mul

/-- info: 'PrimeDegreeIrreducibility.pmEvalNat_sub' depends on axioms: [propext] -/
#guard_msgs in #print axioms pmEvalNat_sub

/-- info: 'PrimeDegreeIrreducibility.pmEvalNat_pow' depends on axioms: [propext] -/
#guard_msgs in #print axioms pmEvalNat_pow

/-- info: 'PrimeDegreeIrreducibility.pmEvalNat_pmT' depends on axioms: [propext] -/
#guard_msgs in #print axioms pmEvalNat_pmT

/-- info: 'PrimeDegreeIrreducibility.pmEvalNat_pmLin' depends on axioms: [propext] -/
#guard_msgs in #print axioms pmEvalNat_pmLin

/-- info: 'PrimeDegreeIrreducibility.pmDvd_pmLin_iff' depends on axioms: [propext] -/
#guard_msgs in #print axioms pmDvd_pmLin_iff

/-- info: 'PrimeDegreeIrreducibility.KBase_pos' does not depend on any axioms -/
#guard_msgs in #print axioms KBase_pos

/-- info: 'PrimeDegreeIrreducibility.KBase_ge2' does not depend on any axioms -/
#guard_msgs in #print axioms KBase_ge2

/-- info: 'PrimeDegreeIrreducibility.limb_zero' depends on axioms: [propext] -/
#guard_msgs in #print axioms limb_zero

/-- info: 'PrimeDegreeIrreducibility.limb_ge_zero' depends on axioms: [propext] -/
#guard_msgs in #print axioms limb_ge_zero

/-- info: 'PrimeDegreeIrreducibility.limb_div_pow' depends on axioms: [propext] -/
#guard_msgs in #print axioms limb_div_pow

/-- info: 'PrimeDegreeIrreducibility.limb_mod_pow' depends on axioms: [propext] -/
#guard_msgs in #print axioms limb_mod_pow

/-- info: 'PrimeDegreeIrreducibility.limb_eq_lt_pow' depends on axioms: [propext] -/
#guard_msgs in #print axioms limb_eq_lt_pow

/-- info: 'PrimeDegreeIrreducibility.limb_add_no_carry' depends on axioms: [propext] -/
#guard_msgs in #print axioms limb_add_no_carry

/-- info: 'PrimeDegreeIrreducibility.limb_mul_no_carry' depends on axioms: [propext] -/
#guard_msgs in #print axioms limb_mul_no_carry

/-- info: 'PrimeDegreeIrreducibility.pmCoeff_kronToPMRaw' depends on axioms: [propext] -/
#guard_msgs in #print axioms pmCoeff_kronToPMRaw

/-- info: 'PrimeDegreeIrreducibility.pmTrim_kronToPM' depends on axioms: [propext] -/
#guard_msgs in #print axioms pmTrim_kronToPM

/-- info: 'PrimeDegreeIrreducibility.kronToPM_zero' depends on axioms: [propext] -/
#guard_msgs in #print axioms kronToPM_zero

/-- info: 'PrimeDegreeIrreducibility.kronToPM_one' depends on axioms: [propext] -/
#guard_msgs in #print axioms kronToPM_one

/-- info: 'PrimeDegreeIrreducibility.kronToPM_KBase' depends on axioms: [propext] -/
#guard_msgs in #print axioms kronToPM_KBase

/-- info: 'PrimeDegreeIrreducibility.kronToPM_enlarge' depends on axioms: [propext] -/
#guard_msgs in #print axioms kronToPM_enlarge

/-- info: 'PrimeDegreeIrreducibility.fastPow_eq' depends on axioms: [propext] -/
#guard_msgs in #print axioms fastPow_eq

/-- info: 'PrimeDegreeIrreducibility.buildSplitPows_chain' depends on axioms: [propext] -/
#guard_msgs in #print axioms buildSplitPows_chain

/-- info: 'PrimeDegreeIrreducibility.modLimbs8_sound' depends on axioms: [propext] -/
#guard_msgs in #print axioms modLimbs8_sound

/-- info: 'PrimeDegreeIrreducibility.trinomPM_monic_deg' depends on axioms: [propext] -/
#guard_msgs in #print axioms trinomPM_monic_deg

/-- info: 'PrimeDegreeIrreducibility.trinomPM_eq_ntruPrime' depends on axioms: [propext] -/
#guard_msgs in #print axioms trinomPM_eq_ntruPrime

/-- info: 'PrimeDegreeIrreducibility.allRangeTreeFuel_sound' depends on axioms: [propext] -/
#guard_msgs in #print axioms allRangeTreeFuel_sound

/-- info: 'PrimeDegreeIrreducibility.natPowModLoop_eq' depends on axioms: [propext] -/
#guard_msgs in #print axioms natPowModLoop_eq

/-- info: 'PrimeDegreeIrreducibility.pmPow_add_prime' depends on axioms: [propext] -/
#guard_msgs in #print axioms pmPow_add_prime

/-- info: 'PrimeDegreeIrreducibility.fermat_little_mod_prime' depends on axioms: [propext] -/
#guard_msgs in #print axioms fermat_little_mod_prime

/-- info: 'PrimeDegreeIrreducibility.frob_compose_step' depends on axioms: [propext] -/
#guard_msgs in #print axioms frob_compose_step

/-- info: 'PrimeDegreeIrreducibility.frob_pow_q_step' depends on axioms: [propext] -/
#guard_msgs in #print axioms frob_pow_q_step

/-- info: 'PrimeDegreeIrreducibility.fp_field_fermat' depends on axioms: [propext] -/
#guard_msgs in #print axioms fp_field_fermat

/-- info: 'PrimeDegreeIrreducibility.fpIsIrred_of_rabin_prime' depends on axioms: [propext] -/
#guard_msgs in #print axioms fpIsIrred_of_rabin_prime

/-- info: 'PrimeDegreeIrreducibility.int_monic_irred_of_rabin_prime' depends on axioms: [propext] -/
#guard_msgs in #print axioms int_monic_irred_of_rabin_prime

/-- info: 'PrimeDegreeIrreducibility.kronMul8_sound' depends on axioms: [propext] -/
#guard_msgs in #print axioms kronMul8_sound

/-- info: 'PrimeDegreeIrreducibility.kronPowLoop8_sound' depends on axioms: [propext] -/
#guard_msgs in #print axioms kronPowLoop8_sound

/-- info: 'PrimeDegreeIrreducibility.kronComp8_sound' depends on axioms: [propext] -/
#guard_msgs in #print axioms kronComp8_sound

/-- info: 'PrimeDegreeIrreducibility.frobValid_base' depends on axioms: [propext] -/
#guard_msgs in #print axioms frobValid_base

/-- info: 'PrimeDegreeIrreducibility.frobValid_comp' depends on axioms: [propext] -/
#guard_msgs in #print axioms frobValid_comp

/-- info: 'PrimeDegreeIrreducibility.frobValid_pow_q' depends on axioms: [propext] -/
#guard_msgs in #print axioms frobValid_pow_q

/-- info: 'PrimeDegreeIrreducibility.frobValid_base_fast' depends on axioms: [propext] -/
#guard_msgs in #print axioms frobValid_base_fast

/-- info: 'PrimeDegreeIrreducibility.frobValid_comp_fast' depends on axioms: [propext] -/
#guard_msgs in #print axioms frobValid_comp_fast

/-- info: 'PrimeDegreeIrreducibility.frobValid_pow_q_fast' depends on axioms: [propext] -/
#guard_msgs in #print axioms frobValid_pow_q_fast

/-- info: 'PrimeDegreeIrreducibility.frobValid_double_pow_q_fast' depends on axioms: [propext] -/
#guard_msgs in #print axioms frobValid_double_pow_q_fast

/-- info: 'PrimeDegreeIrreducibility.checkNoRootTrinom_sound' depends on axioms: [propext] -/
#guard_msgs in #print axioms checkNoRootTrinom_sound

/-- info: 'PrimeDegreeIrreducibility.trinom_irred_of_frob_cert' depends on axioms: [propext] -/
#guard_msgs in #print axioms trinom_irred_of_frob_cert

/-- info: 'PrimeDegreeIrreducibility.isPrimeNat_of_tree_check' depends on axioms: [propext] -/
#guard_msgs in #print axioms isPrimeNat_of_tree_check

/-- info: 'PrimeDegreeIrreducibility.ntru11_irred_certified' depends on axioms: [propext] -/
#guard_msgs in #print axioms ntru11_irred_certified

/-- info: 'PrimeDegreeIrreducibility.ntru11_full_certified' depends on axioms: [propext] -/
#guard_msgs in #print axioms ntru11_full_certified

/-- info: 'PrimeDegreeIrreducibility.sntrup653_irred_certified' depends on axioms: [propext] -/
#guard_msgs in #print axioms sntrup653_irred_certified

/-- info: 'PrimeDegreeIrreducibility.sntrup761_irred_certified' depends on axioms: [propext] -/
#guard_msgs in #print axioms sntrup761_irred_certified

/-- info: 'PrimeDegreeIrreducibility.sntrup857_irred_certified' depends on axioms: [propext] -/
#guard_msgs in #print axioms sntrup857_irred_certified

/-- info: 'PrimeDegreeIrreducibility.sntrup1277_irred_certified' depends on axioms: [propext] -/
#guard_msgs in #print axioms sntrup1277_irred_certified

/-- info: 'PrimeDegreeIrreducibility.nist_sntrup_all_four_complete_certified' depends on axioms: [propext] -/
#guard_msgs in #print axioms nist_sntrup_all_four_complete_certified

end PrimeDegreeIrreducibility

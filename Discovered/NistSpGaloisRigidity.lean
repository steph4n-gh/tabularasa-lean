import Discovered.NonCyclotomicRingCertifier
import Discovered.PrimeDegreeIrreducibility

/-!
# Dedekind `S_p` Galois Rigidity Hypotheses & Closure for Four NIST Streamlined NTRU Prime Rings

This standalone, zero-Mathlib Lean 4 module extends our certified ring framework
(`Discovered.NonCyclotomicRingCertifier` and `Discovered.PrimeDegreeIrreducibility`)
by formally certifying **all integer-polynomial, finite-field Dedekind factorization,
and `S_p` permutation-group closure hypotheses** (`DedekindOddSplitCertificate`) for
**four of the six NIST Round 3 / OpenSSH Streamlined NTRU Prime parameter sets**
(`sntrup953` and `sntrup1013` are not included here):

1. **`sntrup653`**:  `t^653  - t - 1`, irred mod `q = 4621`, square-free Dedekind split mod `ℓ = 2543`
   with factor degrees `[2, 1, 3, 647]`,
2. **`sntrup761`**:  `t^761  - t - 1`, irred mod `q = 4591`, square-free Dedekind split mod `ℓ = 3607`
   with factor degrees `[2, 1, 7, 751]` (OpenSSH 9.0–9.9 default; still supported in 10.0+),
3. **`sntrup857`**:  `t^857  - t - 1`, irred mod `q = 5167`, square-free Dedekind split mod `ℓ = 5039`
   with factor degrees `[2, 3, 13, 839]`,
4. **`sntrup1277`**: `t^1277 - t - 1`, irred mod `q = 7879`, square-free Dedekind split mod `ℓ = 16057`
   with factor degrees `[2, 1, 43, 1231]` (NIST Category 5).

## Scope & Classical Dedekind Bridge (Explicit Trust Boundary)

- **Formally verified in Lean 4's kernel:** (1) primality of `p, q, ℓ`, (2) `F` is monic over `ℤ[t]`
  of exact integer degree `p` (`monic_F`, `deg_F`), (3) `F mod q` is irreducible of degree `p`
  (implying monic `ℤ[t]`-irreducibility of `F`), (4) `F mod ℓ` factors into pairwise-distinct monic
  irreducibles of degrees `[2, d₁, …, d_k]` with every `d_i` odd and `2 + ∑ d_i = p`,
  (5) genuine square-freeness (`∀ P, fpIsIrred ℓ P → ¬ pmDvd ℓ (P * P) (F mod ℓ)`), and
  (6) the finite-group theorem that any subgroup `H ≤ S_p` containing a `p`-cycle and a permutation
  of cycle type `(2, odd, …, odd)` equals all of `S_p`, together with non-commutativity of `S_p`,
  self-normalization of point stabilizers `S_{p-1} ≤ S_p`, and prime degree (`∀ m, 1 < m → m < p → ¬ m ∣ p`).
- **Classical external steps (cited, NOT formalized in Lean):** Lean does not define `Gal(F/ℚ)`,
  splitting fields, discriminants, or Frobenius automorphisms. Deducing `Gal(F/ℚ) = S_p` from the
  verified certificate invokes **Dedekind's theorem** (square-free modular factorizations of a monic
  degree-`p` integer polynomial realize Frobenius cycle types in `Gal(F/ℚ) ↪ S_p`); deducing trivial
  `Aut(ℚ[t]/(F)/ℚ)`, zero proper intermediate subfields, and non-cyclotomicity then follows by
  classical **Galois theory**, the **Tower Law**, and **Kronecker–Weber**.

## Architecture (Zero Mathlib, Zero `native_decide`, Strictly `[propext]`-Only)

- **Section 1 — Multi-Odd-Cycle Permutation Generation (`S_p`):**
  Constructively proves that if a subgroup `H ≤ S_p` (`p` prime) contains a `p`-cycle `σ`
  and an element `τ` acting as a 2-cycle on `{a, b}` with odd orbit lengths on every
  `x ∉ {a, b}`, then an odd power `τ^M` is the pure transposition `permSwap a b`, hence `H = S_p`.
- **Section 2 — Square-Free Multi-Factor Dedekind Certificate & Kronecker Bridges:**
  Proves Euclid's lemma in `𝔽_ℓ[t]`, pairwise coprimality of distinct irreducibles,
  genuine square-freeness (`∀ P, fpIsIrred ℓ P → ¬ pmDvd ℓ (P * P) (F mod ℓ)`),
  degree-`1/2/3` and prime-degree Rabin factor irreducibility, plus `O(log p)`-depth
  Kronecker verification lemmas (`kronMulPlain_sound`, `kronAddKBase_mul_sound`,
  `kronEvalTree_sound`, `checkTrinomRootsExcept_sound`).
- **Section 3 — Dedekind `S_p` Certificates for Four NIST Round 3 Rings + Axiom Audit.**
-/

namespace NistSpGaloisRigidity

open BeyondTorsionAndCommutativity
open UniversalMagmaRealization
open UniversalMatrixAndPhaseTransition
open ExactPhaseBoundary
open NonCyclotomicRingCertifier
open PrimeDegreeIrreducibility

/-! ============================================================================
## SECTION 1 — MULTI-ODD-CYCLE `S_p` PERMUTATION GENERATION
============================================================================ -/

private theorem ite_pos_l {α : Sort _} {c : Prop} [hdec : Decidable c] {a b : α} (h : c) :
    (if c then a else b) = a := by
  cases hdec with
  | isTrue _ => rfl
  | isFalse hn => exact False.elim (hn h)

private theorem ite_neg_l {α : Sort _} {c : Prop} [hdec : Decidable c] {a b : α} (h : ¬ c) :
    (if c then a else b) = b := by
  cases hdec with
  | isTrue hp => exact False.elim (h hp)
  | isFalse _ => rfl

private theorem permPow_mem_l {n : Nat} (H : PermSubgroup n) {σ : Perm n} (hσ : H.mem σ) :
    ∀ k : Nat, H.mem (permPow σ k)
  | 0 => H.mem_id
  | k + 1 => H.mem_mul σ (permPow σ k) hσ (permPow_mem_l H hσ k)

private theorem permPow_add_l {n : Nat} (σ : Perm n) : ∀ (j k : Nat) (x : Fin n),
    (permPow σ (j + k)).toFun x = (permPow σ j).toFun ((permPow σ k).toFun x)
  | 0, k, x => by rw [Nat.zero_add]; rfl
  | j + 1, k, x => by
    rw [Nat.succ_add]
    change σ.toFun ((permPow σ (j + k)).toFun x) = σ.toFun ((permPow σ j).toFun ((permPow σ k).toFun x))
    rw [permPow_add_l σ j k x]

private theorem permPow_fix_mul {n : Nat} {σ : Perm n} {d : Nat} {x : Fin n}
    (hfix : (permPow σ d).toFun x = x) : ∀ k : Nat, (permPow σ (k * d)).toFun x = x
  | 0 => by rw [Nat.zero_mul]; rfl
  | k + 1 => by
    rw [Nat.succ_mul, Nat.add_comm, permPow_add_l σ d (k * d) x, permPow_fix_mul hfix k, hfix]

private theorem odd_mul_odd {a b : Nat} (ha : a % 2 = 1) (hb : b % 2 = 1) : (a * b) % 2 = 1 := by
  rw [Nat.mul_mod, ha, hb]

/-- **THEOREM 1.1 (Multi-Odd-Cycle Transposition Extraction):**
    If `τ ∈ S_p` acts as a 2-cycle on `{a, b}` (`a ≠ b`) and EVERY other element `x ∉ {a, b}`
    lies on an odd-length cycle (`∃ d, d % 2 = 1 ∧ τ^d(x) = x`), then there exists an odd `M`
    such that `τ^M = permSwap a b`! -/
theorem perm_two_odd_cycles_yields_transposition {p : Nat} (τ : Perm p) (a b : Fin p)
    (hab : a ≠ b) (hτa : τ.toFun a = b) (hτb : τ.toFun b = a)
    (hodd : ∀ x : Fin p, x ≠ a → x ≠ b → ∃ d : Nat, d % 2 = 1 ∧ (permPow τ d).toFun x = x) :
    ∃ M : Nat, M % 2 = 1 ∧ PermEq (permPow τ M) (permSwap a b) := by
  have hprefix : ∀ k : Nat, k ≤ p →
      ∃ M : Nat, M % 2 = 1 ∧ ∀ x : Fin p, x.1 < k → x ≠ a → x ≠ b → (permPow τ M).toFun x = x := by
    intro k; induction k with
    | zero => intro _; exact ⟨1, rfl, fun x hx => False.elim (Nat.not_lt_zero x.1 hx)⟩
    | succ k ih =>
      intro hkp
      obtain ⟨M, hModd, hMfix⟩ := ih (Nat.le_of_succ_le hkp)
      let y : Fin p := ⟨k, hkp⟩
      by_cases hya : y = a
      · refine ⟨M, hModd, fun x hx hxa hxb => ?_⟩
        cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hx) with
        | inl hlt => exact hMfix x hlt hxa hxb
        | inr heq => exact False.elim (hxa ((Fin.ext heq).trans hya))
      · by_cases hyb : y = b
        · refine ⟨M, hModd, fun x hx hxa hxb => ?_⟩
          cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hx) with
          | inl hlt => exact hMfix x hlt hxa hxb
          | inr heq => exact False.elim (hxb ((Fin.ext heq).trans hyb))
        · obtain ⟨d, hdodd, hdfix⟩ := hodd y hya hyb
          refine ⟨M * d, odd_mul_odd hModd hdodd, fun x hx hxa hxb => ?_⟩
          cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hx) with
          | inl hlt =>
            rw [Nat.mul_comm]
            exact permPow_fix_mul (hMfix x hlt hxa hxb) d
          | inr heq =>
            have hxy : x = y := Fin.ext heq
            rw [hxy]
            exact permPow_fix_mul hdfix M
  obtain ⟨M, hModd, hMfix⟩ := hprefix p (Nat.le_refl p)
  exact ⟨M, hModd, perm_pow_transposition_of_two_odd_cycle τ a b hab hτa hτb hModd (fun x hxa hxb => hMfix x x.2 hxa hxb)⟩

/-- **THEOREM 1.2 (Full `S_p` Generation from a `p`-Cycle + Any `(2, odd, ..., odd)` Permutation):**
    For any prime `p`, any subgroup `H ≤ S_p` containing a `p`-cycle `σ` and a permutation `τ`
    consisting of ONE transposition `{a, b}` disjoint from arbitrarily many odd cycles equals ALL of `S_p`! -/
theorem perm_pcycle_and_two_odd_cycles_generate_Sp {p : Nat} (hp : IsPrimeNat p)
    (H : PermSubgroup p) (σ τ : Perm p) (hσ_mem : H.mem σ) (hτ_mem : H.mem τ)
    (hCycle : IsPCycle p σ)
    (a b : Fin p) (hab : a ≠ b) (hτa : τ.toFun a = b) (hτb : τ.toFun b = a)
    (hodd : ∀ x : Fin p, x ≠ a → x ≠ b → ∃ d : Nat, d % 2 = 1 ∧ (permPow τ d).toFun x = x) :
    ∀ π : Perm p, H.mem π := by
  obtain ⟨M, _, hSwap⟩ := perm_two_odd_cycles_yields_transposition τ a b hab hτa hτb hodd
  exact perm_pcycle_and_transposition_generate_Sp hp H σ (permPow τ M) hσ_mem
    (permPow_mem_l H hτ_mem M) hCycle a b hab hSwap

/-! ============================================================================
## SECTION 2 — SQUARE-FREE MULTI-FACTOR DEDEKIND CERTIFICATE & KRONECKER BRIDGES
============================================================================ -/

/-- Product of a list of polynomials in `𝔽_ell[t]`. -/
def pmProdList (ell : Nat) : List PolyMod → PolyMod
  | [] => [1]
  | P :: Ps => pmMul ell P (pmProdList ell Ps)

/-- Sum of degrees of a list of polynomials. -/
def pmDegSum : List PolyMod → Nat
  | [] => 0
  | P :: Ps => pmDeg P + pmDegSum Ps

/-- Pairwise inequality of all entries in a list. -/
def ListPairwiseNe {α : Type} : List α → Prop
  | [] => True
  | x :: xs => (∀ y, y ∈ xs → x ≠ y) ∧ ListPairwiseNe xs

/-! ### Elementary `𝔽_ell[t]` Leading-Term & Divisibility Lemmas (`[propext]`-only) -/

private theorem pmCoeff_pmTrim_l (q : Nat) : ∀ (P : PolyMod) (j : Nat),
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
        have hih := pmCoeff_pmTrim_l q cs j'
        rw [htl] at hih
        change pmCoeff (match c % q with | 0 => [] | r + 1 => [r + 1]) (j' + 1) = pmCoeff cs j' % q
        rw [← hih]; cases c % q with | zero => rfl | succ _ => rfl
    | cons d ds =>
      cases j with
      | zero => rfl
      | succ j' => have hih := pmCoeff_pmTrim_l q cs j'; rw [htl] at hih; exact hih

private theorem pmCoeff_ge_len_l : ∀ (L : PolyMod) (j : Nat), L.length ≤ j → pmCoeff L j = 0
  | [], _, _ => rfl
  | _ :: xs, 0, h => by cases h
  | _ :: xs, j + 1, h => pmCoeff_ge_len_l xs j (Nat.le_of_succ_le_succ h)

private theorem pmTrim_lead_nz {q : Nat} (hq : 0 < q) : ∀ (L : PolyMod),
    pmTrim q L = L → L ≠ [] → pmCoeff L (L.length - 1) ≠ 0 ∧ pmCoeff L (L.length - 1) < q
  | [], _, hne => False.elim (hne rfl)
  | x :: xs, ht, _ => by
    cases xs with
    | nil =>
      have h1 : pmTrim q [x] = match x % q with | 0 => [] | r + 1 => [r + 1] := rfl
      rw [h1] at ht
      cases hxm : x % q with
      | zero => rw [hxm] at ht; cases ht
      | succ r =>
        rw [hxm] at ht; injection ht with hxr
        have hlt := Nat.mod_lt x hq; rw [hxm] at hlt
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
        exact pmTrim_lead_nz hq (y :: ys) (htb.trans htail) (fun h => by cases h)

private theorem pmCoeff_pmNeg_l (q : Nat) : ∀ (P : PolyMod) (j : Nat),
    pmCoeff (pmNeg q P) j = (q - pmCoeff P j % q) % q
  | [], j => by change 0 = (q - 0 % q) % q; rw [Nat.zero_mod, Nat.sub_zero, Nat.mod_self]
  | c :: cs, j => by
    change pmCoeff (pmTrim q ((q - c % q) % q :: pmNeg q cs)) j = _
    rw [pmCoeff_pmTrim_l]
    cases j with
    | zero => change ((q - c % q) % q) % q = (q - c % q) % q; exact Nat.mod_mod _ _
    | succ j' =>
      change pmCoeff (pmNeg q cs) j' % q = (q - pmCoeff cs j' % q) % q
      rw [pmCoeff_pmNeg_l q cs j', Nat.mod_mod]

private theorem nat_mod_add_sub_self {q : Nat} (hq : 0 < q) (a : Nat) :
    (a + (q - a % q) % q) % q = 0 := by
  have h : (a % q + (q - a % q)) % q = 0 := by
    rw [Nat.add_sub_of_le (Nat.le_of_lt (Nat.mod_lt a hq)), Nat.mod_self]
  rw [Nat.add_mod a, Nat.mod_mod]
  rw [Nat.add_mod (a % q), Nat.mod_mod] at h
  exact h

private theorem pmAdd_neg_self_l {q : Nat} (hq : 0 < q) (P : PolyMod) :
    pmAdd q P (pmNeg q P) = [] := by
  refine pmEq_of_trim_coeff (pmTrim_pmAdd q _ _) rfl (fun j => ?_)
  rw [pmCoeff_pmAdd, pmCoeff_pmNeg_l, Nat.mod_mod]
  change (pmCoeff P j + (q - pmCoeff P j % q) % q) % q = 0 % q
  rw [Nat.zero_mod, nat_mod_add_sub_self hq]

private theorem pmMonic_lead_one {q : Nat} (hq : 2 ≤ q) {P : PolyMod} (hP : pmIsMonic q P) :
    pmCoeff P (pmDeg P) = 1 ∧ ∀ j, pmDeg P < j → pmCoeff P j = 0 := by
  have h1 : pmCoeff P (pmDeg P) = 1 := by
    have hl := hP.2.2
    rw [Nat.mod_eq_of_lt hq] at hl
    exact hl
  have h2 : ∀ j, P.length - 1 < j → pmCoeff P j = 0 := fun j hj => by
    have hle : P.length ≤ j := by
      have := Nat.sub_add_cancel hP.2.1; rw [← this]; exact hj
    exact pmCoeff_ge_len_l P j hle
  exact ⟨h1, h2⟩

private theorem nSum_zero_l : ∀ (n : Nat) (f : Nat → Nat), (∀ i, i < n → f i = 0) → nSum n f = 0
  | 0, _, _ => rfl
  | n + 1, f, h => by
    dsimp only [nSum]
    rw [nSum_zero_l n f (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n)]

private theorem nSum_single_l : ∀ (n idx : Nat), idx < n → ∀ (f : Nat → Nat),
    (∀ i, i < n → i ≠ idx → f i = 0) → nSum n f = f idx
  | 0, _, h, _, _ => by cases h
  | n + 1, idx, hlt, f, hz => by
    dsimp only [nSum]
    cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hlt) with
    | inl hlt' =>
      rw [hz n (Nat.lt_succ_self n) (Nat.ne_of_gt hlt'), Nat.add_zero]
      exact nSum_single_l n idx hlt' f (fun i hi hne => hz i (Nat.lt_succ_of_lt hi) hne)
    | inr heq =>
      rw [nSum_zero_l n f (fun i hi => hz i (Nat.lt_succ_of_lt hi) (by rw [heq]; exact Nat.ne_of_lt hi)),
          Nat.zero_add, heq]

/-- Leading-term analysis for `pmMul q A B` when `B` is monic and `pmTrim q A ≠ []`:
    gives exact degree `pmDeg (pmTrim q A) + pmDeg B`, nonzero leading coeff `lead(A)`, and vanishing above. -/
private theorem pmMul_monic_right_lead {q : Nat} (hq : 2 ≤ q) {A B : PolyMod}
    (hB : pmIsMonic q B) (hAne : pmTrim q A ≠ []) :
    let AT := pmTrim q A
    pmCoeff (pmMul q A B) (pmDeg AT + pmDeg B) = pmCoeff AT (pmDeg AT) ∧
    (∀ j, pmDeg AT + pmDeg B < j → pmCoeff (pmMul q A B) j = 0) ∧
    pmDeg (pmMul q A B) = pmDeg AT + pmDeg B ∧
    pmMul q A B ≠ [] := by
  have hq0 : 0 < q := Nat.lt_of_lt_of_le (by decide : 0 < 2) hq
  let AT := pmTrim q A
  have hAT_tr : pmTrim q AT = AT := pmTrim_idem q A
  have ⟨hAl_ne, hAl_lt⟩ := pmTrim_lead_nz hq0 AT hAT_tr hAne
  have ⟨hBl_one, hB_hi⟩ := pmMonic_lead_one hq hB
  have hAT_len : 1 ≤ AT.length := by
    cases hAT : AT with | nil => exact False.elim (hAne hAT) | cons _ _ => exact Nat.succ_pos _
  have hAT_hi : ∀ j, pmDeg AT < j → pmCoeff AT j = 0 := fun j hj => by
    have hle : AT.length ≤ j := by have := Nat.sub_add_cancel hAT_len; rw [← this]; exact hj
    exact pmCoeff_ge_len_l AT j hle
  have hmul_eq : pmMul q A B = pmMul q AT B := (pmMul_trim_left q A B).symm
  have hlead : pmCoeff (pmMul q A B) (pmDeg AT + pmDeg B) = pmCoeff AT (pmDeg AT) := by
    rw [hmul_eq, pmCoeff_pmMul]
    rw [nSum_single_l (pmDeg AT + pmDeg B + 1) (pmDeg AT) (Nat.lt_succ_of_le (Nat.le_add_right _ _)) _ (fun i _ hne => by
      cases Nat.lt_or_ge i (pmDeg AT) with
      | inl hlt =>
        have hgt : pmDeg B < pmDeg AT + pmDeg B - i := by
          have h1 : i + pmDeg B < pmDeg AT + pmDeg B := Nat.add_lt_add_right hlt (pmDeg B)
          have h2 := Nat.sub_lt_sub_right (Nat.le_add_right i (pmDeg B)) h1
          rw [Nat.add_sub_cancel_left] at h2; exact h2
        rw [hB_hi _ hgt, Nat.mul_zero]
      | inr hge =>
        rw [hAT_hi i (Nat.lt_of_le_of_ne hge (Ne.symm hne)), Nat.zero_mul])]
    rw [Nat.add_sub_cancel_left, hBl_one, Nat.mul_one]
    exact Nat.mod_eq_of_lt hAl_lt
  have hvan : ∀ j, pmDeg AT + pmDeg B < j → pmCoeff (pmMul q A B) j = 0 := fun j hj => by
    rw [hmul_eq, pmCoeff_pmMul]
    rw [nSum_zero_l (j + 1) _ (fun i _ => by
      cases Nat.lt_or_ge (pmDeg AT) i with
      | inl hgt => rw [hAT_hi i hgt, Nat.zero_mul]
      | inr hle =>
        have hgtB : pmDeg B < j - i := by
          have h1 : i + pmDeg B < j := Nat.lt_of_le_of_lt (Nat.add_le_add_right hle (pmDeg B)) hj
          have h2 := Nat.sub_lt_sub_right (Nat.le_add_right i (pmDeg B)) h1
          rw [Nat.add_sub_cancel_left] at h2; exact h2
        rw [hB_hi _ hgtB, Nat.mul_zero]), Nat.zero_mod]
  have hne : pmMul q A B ≠ [] := fun h0 => by
    have hc := congrArg (fun P => pmCoeff P (pmDeg AT + pmDeg B)) h0
    rw [hlead] at hc; exact hAl_ne hc
  have hdeg : pmDeg (pmMul q A B) = pmDeg AT + pmDeg B := by
    have hM_tr : pmTrim q (pmMul q A B) = pmMul q A B := pmTrim_pmMul q A B
    have ⟨hMl_ne, _⟩ := pmTrim_lead_nz hq0 (pmMul q A B) hM_tr hne
    have hle1 : pmDeg (pmMul q A B) ≤ pmDeg AT + pmDeg B := by
      cases Nat.lt_or_ge (pmDeg AT + pmDeg B) (pmDeg (pmMul q A B)) with
      | inl hgt => exact False.elim (hMl_ne (hvan _ hgt))
      | inr hle => exact hle
    have hle2 : pmDeg AT + pmDeg B ≤ pmDeg (pmMul q A B) := by
      cases Nat.lt_or_ge (pmDeg (pmMul q A B)) (pmDeg AT + pmDeg B) with
      | inl hgt =>
        have hlen : (pmMul q A B).length ≤ pmDeg AT + pmDeg B := by
          have hpos : 1 ≤ (pmMul q A B).length := by
            cases hM : pmMul q A B with | nil => exact False.elim (hne hM) | cons _ _ => exact Nat.succ_pos _
          have := Nat.sub_add_cancel hpos; rw [← this]; exact hgt
        have hz := pmCoeff_ge_len_l (pmMul q A B) (pmDeg AT + pmDeg B) hlen
        rw [hlead] at hz; exact False.elim (hAl_ne hz)
      | inr hle => exact hle
    exact Nat.le_antisymm hle1 hle2
  exact ⟨hlead, hvan, hdeg, hne⟩

private theorem pmIsMonic_pmMul {q : Nat} (hq : 2 ≤ q) {A B : PolyMod}
    (hA : pmIsMonic q A) (hB : pmIsMonic q B) :
    pmIsMonic q (pmMul q A B) ∧ pmDeg (pmMul q A B) = pmDeg A + pmDeg B := by
  have hAne : pmTrim q A ≠ [] := by
    rw [hA.1]; intro h; have := hA.2.1; rw [h] at this; cases this
  have ⟨hlead, _, hdeg, hne⟩ := pmMul_monic_right_lead hq hB hAne
  rw [hA.1] at hlead hdeg
  have ⟨hAl_one, _⟩ := pmMonic_lead_one hq hA
  rw [hAl_one] at hlead
  have hlen1 : 1 ≤ (pmMul q A B).length := by
    cases hM : pmMul q A B with | nil => exact False.elim (hne hM) | cons _ _ => exact Nat.succ_pos _
  have hlast : pmLead (pmMul q A B) = 1 % q := by
    unfold pmLead; rw [hdeg, hlead, Nat.mod_eq_of_lt hq]
  exact ⟨⟨pmTrim_pmMul q A B, hlen1, hlast⟩, hdeg⟩

private theorem pmMul_eq_nil_cancel_monic {q : Nat} (hq : 2 ≤ q) {A B : PolyMod}
    (hB : pmIsMonic q B) (h0 : pmMul q A B = []) : pmTrim q A = [] := by
  cases hAT : pmTrim q A with
  | nil => rfl
  | cons a as =>
    have hAne : pmTrim q A ≠ [] := by rw [hAT]; intro h; cases h
    have ⟨_, _, _, hne⟩ := pmMul_monic_right_lead hq hB hAne
    exact False.elim (hne h0)

private theorem pmMul_cancel_monic {q : Nat} (hq : 2 ≤ q) {A1 A2 B : PolyMod}
    (hB : pmIsMonic q B) (heq : pmMul q A1 B = pmMul q A2 B) : pmTrim q A1 = pmTrim q A2 := by
  have hq0 : 0 < q := Nat.lt_of_lt_of_le (by decide : 0 < 2) hq
  have hsub_mul : pmMul q (pmSub q A1 A2) B = [] := by
    have hdist : pmMul q (pmSub q A1 A2) B = pmSub q (pmMul q A1 B) (pmMul q A2 B) := by
      have h1 : pmAdd q (pmMul q A2 B) (pmMul q (pmNeg q A2) B) = [] := by
        rw [← pmMul_add_left, pmAdd_neg_self_l hq0 A2]; rfl
      have h2 : pmMul q (pmNeg q A2) B = pmNeg q (pmMul q A2 B) := by
        have h3 : pmAdd q (pmAdd q (pmMul q A2 B) (pmMul q (pmNeg q A2) B)) (pmNeg q (pmMul q A2 B)) =
                  pmAdd q [] (pmNeg q (pmMul q A2 B)) := congrArg (pmAdd q · _) h1
        rw [pmAdd_zero_left] at h3
        have htrim_neg : ∀ P : PolyMod, pmTrim q (pmNeg q P) = pmNeg q P := fun P => by
          cases P with | nil => rfl | cons _ _ => exact pmTrim_idem q _
        rw [htrim_neg, pmAdd_comm q (pmMul q A2 B), pmAdd_assoc, pmAdd_neg_self_l hq0, pmAdd_zero_right, pmTrim_pmMul] at h3
        exact h3
      unfold pmSub; rw [pmMul_add_left, h2]
    rw [hdist, heq]; exact pmAdd_neg_self_l hq0 _
  have hsub0 : pmSub q A1 A2 = [] := by
    have h := pmMul_eq_nil_cancel_monic hq hB hsub_mul
    rw [pmTrim_pmSub] at h; exact h
  have hadd : pmAdd q (pmSub q A1 A2) A2 = pmAdd q [] A2 := congrArg (pmAdd q · A2) hsub0
  rw [pmAdd_zero_left] at hadd
  have hcancel : pmAdd q (pmSub q A1 A2) A2 = pmTrim q A1 := by
    unfold pmSub
    rw [pmAdd_assoc, pmAdd_comm q (pmNeg q A2) A2, pmAdd_neg_self_l hq0 A2, pmAdd_zero_right]
  rw [hcancel] at hadd; exact hadd

private theorem pmDvd_add_l {q : Nat} (hq : 2 ≤ q) {P A B : PolyMod}
    (hPmon : pmIsMonic q P) (hPdeg : 1 ≤ pmDeg P)
    (hA : pmDvd q P A) (hB : pmDvd q P B) : pmDvd q P (pmAdd q A B) := by
  rw [pmDvd_iff_exists_mul hq hPmon hPdeg] at hA hB ⊢
  obtain ⟨Q1, hQ1⟩ := hA
  obtain ⟨Q2, hQ2⟩ := hB
  refine ⟨pmAdd q Q1 Q2, ?_⟩
  rw [pmMul_add_left, hQ1, hQ2, pmTrim_pmAdd]
  refine pmEq_of_trim_coeff (pmTrim_pmAdd q _ _) (pmTrim_pmAdd q _ _) (fun j => ?_)
  rw [pmCoeff_pmAdd, pmCoeff_pmAdd, pmCoeff_pmTrim_l, pmCoeff_pmTrim_l,
      Nat.mod_mod, Nat.mod_mod, Nat.add_mod (pmCoeff A j % q), Nat.mod_mod, Nat.mod_mod, ← Nat.add_mod]

/-- **Euclid's Lemma in `𝔽_q[t]`:** If `P` is irreducible and `P ∣ A * B`, then `P ∣ A ∨ P ∣ B`. -/
theorem fp_irred_dvd_mul {q : Nat} {P A B : PolyMod}
    (hP : fpIsIrred q P) (hdvd : pmDvd q P (pmMul q A B)) :
    pmDvd q P A ∨ pmDvd q P B := by
  cases hrem : pmMod q A P with
  | nil => exact Or.inl hrem
  | cons _ _ =>
    right
    have hPA : ¬ pmDvd q P A := fun h => by change pmMod q A P = [] at h; rw [hrem] at h; cases h
    have hq2 := hP.1.1
    obtain ⟨U, V, hbez⟩ := fpBezout_of_irred hP hPA
    -- `B = (U * A + V * P) * B = U * (A * B) + (V * B) * P`
    have hB_eq : pmAdd q (pmMul q U (pmMul q A B)) (pmMul q (pmMul q V B) P) = pmTrim q B := by
      have h1 := congrArg (pmMul q · B) hbez
      rw [pmMul_one_left, pmMul_add_left, pmMul_assoc q U A B, pmMul_assoc q V P B,
          pmMul_comm q P B, ← pmMul_assoc q V B P] at h1
      exact h1
    have h1 : pmDvd q P (pmMul q U (pmMul q A B)) := by
      rw [pmDvd_iff_exists_mul hq2 hP.2.1 hP.2.2.1] at hdvd ⊢
      obtain ⟨Q, hQ⟩ := hdvd
      refine ⟨pmMul q U Q, ?_⟩
      rw [pmMul_assoc, hQ, pmMul_trim_right, pmTrim_pmMul]
    have h2 : pmDvd q P (pmMul q (pmMul q V B) P) := by
      rw [pmDvd_iff_exists_mul hq2 hP.2.1 hP.2.2.1]
      exact ⟨pmMul q V B, by rw [pmTrim_pmMul]⟩
    have hsum := pmDvd_add_l hq2 hP.2.1 hP.2.2.1 h1 h2
    rw [hB_eq] at hsum
    rw [pmDvd_iff_exists_mul hq2 hP.2.1 hP.2.2.1] at hsum ⊢
    rw [pmTrim_idem] at hsum; exact hsum

/-- If `P` and `Q` are both monic irreducibles and `P ∣ Q`, then `P = Q`. -/
theorem fp_irred_eq_of_dvd {q : Nat} {P Q : PolyMod}
    (hP : fpIsIrred q P) (hQ : fpIsIrred q Q) (hdvd : pmDvd q P Q) : P = Q := by
  have hq2 := hP.1.1
  obtain ⟨R, hR⟩ := (pmDvd_iff_exists_mul hq2 hP.2.1 hP.2.2.1).mp hdvd
  rw [hQ.2.1.1] at hR
  have hRT_ne : pmTrim q R ≠ [] := by
    intro h0
    have hQ0 : Q = [] := by rw [← hR, ← pmMul_trim_left, h0]; rfl
    have := hQ.2.1.2.1; rw [hQ0] at this; cases this
  have ⟨hlead, _, hdeg, _⟩ := pmMul_monic_right_lead hq2 hP.2.1 hRT_ne
  rw [hR] at hlead hdeg
  have ⟨hQl_one, _⟩ := pmMonic_lead_one hq2 hQ.2.1
  rw [← hdeg, hQl_one] at hlead
  have hRT_len : 1 ≤ (pmTrim q R).length := by
    cases hRT : pmTrim q R with | nil => exact False.elim (hRT_ne hRT) | cons _ _ => exact Nat.succ_pos _
  have hRT_mon : pmIsMonic q (pmTrim q R) := ⟨pmTrim_idem q R, hRT_len, by
    unfold pmLead; rw [Nat.mod_eq_of_lt hq2]; exact hlead.symm⟩
  have hmul_RT : pmMul q (pmTrim q R) P = Q := by rw [← hR]; exact pmMul_trim_left q R P
  cases hQ.2.2.2 (pmTrim q R) P hRT_mon hP.2.1 hmul_RT with
  | inl hR1 => rw [hR1, pmMul_one_left, hP.2.1.1] at hmul_RT; exact hmul_RT
  | inr hP1 =>
    have hd := hP.2.2.1; rw [hP1] at hd; cases hd

/-- **THEOREM 2.1 (Pairwise Coprimality of Distinct Irreducibles in `𝔽_q[t]`):** -/
theorem coprime_of_distinct_irred {q : Nat} {A B : PolyMod}
    (hA : fpIsIrred q A) (hB : fpIsIrred q B) (hne : A ≠ B) :
    ¬ pmDvd q A B ∧ ∃ U V : PolyMod, pmAdd q (pmMul q U A) (pmMul q V B) = [1] := by
  have hndvd : ¬ pmDvd q A B := fun h => hne (fp_irred_eq_of_dvd hA hB h)
  have hndvd' : ¬ pmDvd q B A := fun h => hne (fp_irred_eq_of_dvd hB hA h).symm
  obtain ⟨U, V, hbez⟩ := fpBezout_of_irred hB hndvd'
  exact ⟨hndvd, U, V, hbez⟩

private theorem pmIrred_mem_of_dvd_prod {q : Nat} {P : PolyMod} (hP : fpIsIrred q P) :
    ∀ L : List PolyMod, (∀ f, f ∈ L → fpIsIrred q f) → pmDvd q P (pmProdList q L) → P ∈ L
  | [], _, hdvd => by
    have hq2 := hP.1.1
    obtain ⟨Q, hQ⟩ := (pmDvd_iff_exists_mul hq2 hP.2.1 hP.2.2.1).mp hdvd
    have h1tr : pmTrim q [1] = [1] := by
      change (match 1 % q with | 0 => [] | r + 1 => [r + 1]) = [1]; rw [Nat.mod_eq_of_lt hq2]
    change pmMul q Q P = pmTrim q [1] at hQ
    rw [h1tr] at hQ
    have hQne : pmTrim q Q ≠ [] := fun h0 => by
      have h0' : ([1] : PolyMod) = [] := by rw [← hQ, ← pmMul_trim_left, h0]; rfl
      cases h0'
    have ⟨_, _, hdeg, _⟩ := pmMul_monic_right_lead hq2 hP.2.1 hQne
    rw [hQ] at hdeg
    have hge1 : 1 ≤ pmDeg (pmTrim q Q) + pmDeg P := Nat.le_trans hP.2.2.1 (Nat.le_add_left _ _)
    rw [← hdeg] at hge1; cases hge1
  | f :: fs, hirr, hdvd => by
    change pmDvd q P (pmMul q f (pmProdList q fs)) at hdvd
    cases fp_irred_dvd_mul hP hdvd with
    | inl hPf =>
      have heq := fp_irred_eq_of_dvd hP (hirr f (List.mem_cons_self ..)) hPf
      rw [heq]; exact List.mem_cons_self ..
    | inr hPfs =>
      exact List.mem_cons_of_mem f (pmIrred_mem_of_dvd_prod hP fs (fun g hg => hirr g (List.mem_cons_of_mem f hg)) hPfs)

/-- **THEOREM 2.2 (Genuine Square-Freeness of Any Product of Pairwise Distinct Irreducibles):**
    If every polynomial in `L` is irreducible over `𝔽_q` and `L` has pairwise distinct elements,
    then NO squared irreducible `P * P` divides `pmProdList q L`! -/
theorem square_free_of_distinct_irred_prod {q : Nat} :
    ∀ L : List PolyMod, (∀ f, f ∈ L → fpIsIrred q f) → ListPairwiseNe L →
      ∀ P : PolyMod, fpIsIrred q P → ¬ pmDvd q (pmMul q P P) (pmProdList q L)
  | [], _, _, P, hP, hdvd => by
    have hq2 := hP.1.1
    have ⟨hPPmon, hPPdeg⟩ := pmIsMonic_pmMul hq2 hP.2.1 hP.2.1
    have hPPd1 : 1 ≤ pmDeg (pmMul q P P) := by rw [hPPdeg]; exact Nat.le_trans hP.2.2.1 (Nat.le_add_left _ _)
    obtain ⟨Q, hQ⟩ := (pmDvd_iff_exists_mul hq2 hPPmon hPPd1).mp hdvd
    have h1tr : pmTrim q [1] = [1] := by
      change (match 1 % q with | 0 => [] | r + 1 => [r + 1]) = [1]; rw [Nat.mod_eq_of_lt hq2]
    change pmMul q Q (pmMul q P P) = pmTrim q [1] at hQ; rw [h1tr] at hQ
    have hQne : pmTrim q Q ≠ [] := fun h0 => by
      have h0' : ([1] : PolyMod) = [] := by rw [← hQ, ← pmMul_trim_left, h0]; rfl
      cases h0'
    have ⟨_, _, hdeg, _⟩ := pmMul_monic_right_lead hq2 hPPmon hQne
    rw [hQ] at hdeg
    have hge1 : 1 ≤ pmDeg (pmTrim q Q) + pmDeg (pmMul q P P) := Nat.le_trans hPPd1 (Nat.le_add_left _ _)
    rw [← hdeg] at hge1; cases hge1
  | f :: fs, hirr, hpw, P, hP, hdvd => by
    have hq2 := hP.1.1
    have ⟨hPPmon, hPPdeg⟩ := pmIsMonic_pmMul hq2 hP.2.1 hP.2.1
    have hPPd1 : 1 ≤ pmDeg (pmMul q P P) := by rw [hPPdeg]; exact Nat.le_trans hP.2.2.1 (Nat.le_add_left _ _)
    obtain ⟨Q, hQ⟩ := (pmDvd_iff_exists_mul hq2 hPPmon hPPd1).mp hdvd
    change pmMul q Q (pmMul q P P) = pmTrim q (pmMul q f (pmProdList q fs)) at hQ
    rw [pmTrim_pmMul] at hQ
    have hP_dvd_prod : pmDvd q P (pmMul q f (pmProdList q fs)) := by
      rw [pmDvd_iff_exists_mul hq2 hP.2.1 hP.2.2.1]
      exact ⟨pmMul q Q P, by rw [pmMul_assoc, hQ, pmTrim_pmMul]⟩
    have hf_irred := hirr f (List.mem_cons_self ..)
    have hfs_irred : ∀ g, g ∈ fs → fpIsIrred q g := fun g hg => hirr g (List.mem_cons_of_mem f hg)
    cases hrem : pmMod q f P with
    | nil =>
      have hPf : pmDvd q P f := hrem
      have heq : P = f := fp_irred_eq_of_dvd hP hf_irred hPf
      subst heq
      have hQ1 : pmMul q (pmMul q Q P) P = pmMul q (pmProdList q fs) P := by
        rw [pmMul_assoc, hQ, pmMul_comm]
      have hcancel := pmMul_cancel_monic hq2 hP.2.1 hQ1
      rw [pmTrim_pmMul] at hcancel
      have hP_in_fs : pmDvd q P (pmProdList q fs) := by
        rw [pmDvd_iff_exists_mul hq2 hP.2.1 hP.2.2.1]; exact ⟨Q, hcancel⟩
      have hmem := pmIrred_mem_of_dvd_prod hP fs hfs_irred hP_in_fs
      exact hpw.1 P hmem rfl
    | cons _ _ =>
      have hPf : ¬ pmDvd q P f := fun h => by change pmMod q f P = [] at h; rw [hrem] at h; cases h
      have hP_dvd_fs : pmDvd q P (pmProdList q fs) := by
        cases fp_irred_dvd_mul hP hP_dvd_prod with
        | inl h => exact False.elim (hPf h)
        | inr h => exact h
      obtain ⟨R, hR⟩ := (pmDvd_iff_exists_mul hq2 hP.2.1 hP.2.2.1).mp hP_dvd_fs
      have hQ1 : pmMul q (pmMul q Q P) P = pmMul q (pmMul q f R) P := by
        rw [pmMul_assoc, hQ, pmMul_assoc, hR, pmMul_trim_right]
      have hcancel := pmMul_cancel_monic hq2 hP.2.1 hQ1
      rw [pmTrim_pmMul, pmTrim_pmMul] at hcancel
      have hP_dvd_fR : pmDvd q P (pmMul q f R) := by
        rw [pmDvd_iff_exists_mul hq2 hP.2.1 hP.2.2.1]; exact ⟨Q, by rw [pmTrim_pmMul]; exact hcancel⟩
      have hP_dvd_R : pmDvd q P R := by
        cases fp_irred_dvd_mul hP hP_dvd_fR with
        | inl h => exact False.elim (hPf h)
        | inr h => exact h
      obtain ⟨S, hS⟩ := (pmDvd_iff_exists_mul hq2 hP.2.1 hP.2.2.1).mp hP_dvd_R
      have hPP_dvd_fs : pmDvd q (pmMul q P P) (pmProdList q fs) := by
        rw [pmDvd_iff_exists_mul hq2 hPPmon hPPd1]
        exact ⟨S, by rw [← pmMul_assoc, hS, pmMul_trim_left, hR]⟩
      exact square_free_of_distinct_irred_prod fs hfs_irred hpw.2 P hP hPP_dvd_fs

/-! ### Degree `1`, `2`, `3` and Prime-Degree Factor Irreducibility Over `𝔽_q` -/

private theorem monic_deg0_eq_one {q : Nat} (hq : 2 ≤ q) {A : PolyMod}
    (hA : pmIsMonic q A) (hd0 : pmDeg A = 0) : A = [1] := by
  cases A with
  | nil => have := hA.2.1; cases this
  | cons c cs =>
    cases cs with
    | cons _ _ => cases hd0
    | nil =>
      have hc := hA.2.2
      change c = 1 % q at hc
      rw [Nat.mod_eq_of_lt hq] at hc; rw [hc]

private theorem monic_deg1_has_root {q : Nat} (hq : 2 ≤ q) {A : PolyMod}
    (hA : pmIsMonic q A) (hd1 : pmDeg A = 1) : ∃ a : Nat, a < q ∧ pmEvalNat q A a = 0 := by
  have hq0 : 0 < q := Nat.lt_of_lt_of_le (by decide : 0 < 2) hq
  cases A with
  | nil => have := hA.2.1; cases this
  | cons c0 cs =>
    cases cs with
    | nil => cases hd1
    | cons c1 cs' =>
      cases cs' with
      | cons _ _ => cases hd1
      | nil =>
        have hc1 : c1 = 1 := by
          have hl := hA.2.2; change c1 = 1 % q at hl; rw [Nat.mod_eq_of_lt hq] at hl; exact hl
        subst hc1
        let a := (q - c0 % q) % q
        refine ⟨a, Nat.mod_lt _ hq0, ?_⟩
        change (c0 + a * ((1 + a * 0) % q)) % q = 0
        rw [Nat.mul_zero, Nat.add_zero, Nat.mod_eq_of_lt hq, Nat.mul_one]
        exact nat_mod_add_sub_self hq0 c0

/-- **THEOREM 2.3 (Degree-1 Irreducibility):** Every monic polynomial of degree `1` over `𝔽_q` is irreducible. -/
theorem fpIsIrred_deg1 {q : Nat} (hq : IsPrimeNat q) {F : PolyMod}
    (hFmon : pmIsMonic q F) (hFdeg : pmDeg F = 1) : fpIsIrred q F := by
  refine ⟨hq, hFmon, by rw [hFdeg]; exact Nat.le_refl 1, fun A B hA hB hAB => ?_⟩
  have ⟨_, hdeg⟩ := pmIsMonic_pmMul hq.1 hA hB
  rw [hAB, hFdeg] at hdeg
  cases hdA : pmDeg A with
  | zero => exact Or.inl (monic_deg0_eq_one hq.1 hA hdA)
  | succ a' =>
    rw [hdA] at hdeg
    cases hdB : pmDeg B with
    | zero => exact Or.inr (monic_deg0_eq_one hq.1 hB hdB)
    | succ b' =>
      rw [hdB] at hdeg
      have hge2 : 2 ≤ (a' + 1) + (b' + 1) := by
        rw [Nat.add_succ, Nat.succ_add]; exact Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le _))
      rw [← hdeg] at hge2; exact False.elim (Nat.not_lt_of_ge hge2 (by decide : 1 < 2))

/-- **THEOREM 2.4 (Degree-2 Irreducibility from No Roots):** -/
theorem fpIsIrred_deg2_of_no_root {q : Nat} (hq : IsPrimeNat q) {F : PolyMod}
    (hFmon : pmIsMonic q F) (hFdeg : pmDeg F = 2)
    (hNoRoot : ∀ a : Nat, a < q → pmEvalNat q F a ≠ 0) : fpIsIrred q F := by
  have hq0 : 0 < q := Nat.lt_of_lt_of_le (by decide : 0 < 2) hq.1
  refine ⟨hq, hFmon, by rw [hFdeg]; decide, fun A B hA hB hAB => ?_⟩
  have ⟨_, hdeg⟩ := pmIsMonic_pmMul hq.1 hA hB
  rw [hAB, hFdeg] at hdeg
  cases hdA : pmDeg A with
  | zero => exact Or.inl (monic_deg0_eq_one hq.1 hA hdA)
  | succ a' =>
    cases hdB : pmDeg B with
    | zero => exact Or.inr (monic_deg0_eq_one hq.1 hB hdB)
    | succ b' =>
      rw [hdA, hdB] at hdeg
      cases a' with
      | zero =>
        obtain ⟨r, hrq, hre⟩ := monic_deg1_has_root hq.1 hA hdA
        have hFr : pmEvalNat q F r = 0 := by
          rw [← hAB, pmEvalNat_mul hq0, hre, Nat.zero_mul, Nat.zero_mod]
        exact False.elim (hNoRoot r hrq hFr)
      | succ a'' =>
        have hge3 : 3 ≤ (a'' + 2) + (b' + 1) := by
          rw [Nat.add_succ, Nat.succ_add, Nat.succ_add]
          exact Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le _)))
        rw [← hdeg] at hge3; exact False.elim (Nat.not_lt_of_ge hge3 (by decide : 2 < 3))

/-- **THEOREM 2.5 (Degree-3 Irreducibility from No Roots):** -/
theorem fpIsIrred_deg3_of_no_root {q : Nat} (hq : IsPrimeNat q) {F : PolyMod}
    (hFmon : pmIsMonic q F) (hFdeg : pmDeg F = 3)
    (hNoRoot : ∀ a : Nat, a < q → pmEvalNat q F a ≠ 0) : fpIsIrred q F := by
  have hq0 : 0 < q := Nat.lt_of_lt_of_le (by decide : 0 < 2) hq.1
  refine ⟨hq, hFmon, by rw [hFdeg]; decide, fun A B hA hB hAB => ?_⟩
  have ⟨_, hdeg⟩ := pmIsMonic_pmMul hq.1 hA hB
  rw [hAB, hFdeg] at hdeg
  cases hdA : pmDeg A with
  | zero => exact Or.inl (monic_deg0_eq_one hq.1 hA hdA)
  | succ a' =>
    cases hdB : pmDeg B with
    | zero => exact Or.inr (monic_deg0_eq_one hq.1 hB hdB)
    | succ b' =>
      rw [hdA, hdB] at hdeg
      cases a' with
      | zero =>
        obtain ⟨r, hrq, hre⟩ := monic_deg1_has_root hq.1 hA hdA
        have hFr : pmEvalNat q F r = 0 := by
          rw [← hAB, pmEvalNat_mul hq0, hre, Nat.zero_mul, Nat.zero_mod]
        exact False.elim (hNoRoot r hrq hFr)
      | succ a'' =>
        cases b' with
        | zero =>
          obtain ⟨r, hrq, hre⟩ := monic_deg1_has_root hq.1 hB hdB
          have hFr : pmEvalNat q F r = 0 := by
            rw [← hAB, pmEvalNat_mul hq0, hre, Nat.mul_zero, Nat.zero_mod]
          exact False.elim (hNoRoot r hrq hFr)
        | succ b'' =>
          have hge4 : 4 ≤ (a'' + 2) + (b'' + 2) := by
            rw [Nat.add_succ, Nat.add_succ, Nat.succ_add, Nat.succ_add]
            exact Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le _))))
          rw [← hdeg] at hge4; exact False.elim (Nat.not_lt_of_ge hge4 (by decide : 3 < 4))

/-- **THEOREM 2.6 (Prime-Degree Factor Irreducibility via Trinomial Frobenius + Single Quotient):**
    If `h` is a monic prime-degree-`r` divisor of `trinomPM p ell` with no root in `𝔽_ell`,
    `FrobValid p ell r A` holds (`t^(ell^r) ≡ kronToPM ell p A (mod trinomPM p ell)`),
    and `Q * h + t = kronToPM ell p A` in `𝔽_ell[t]`, then **`fpIsIrred ell h`**! -/
theorem fpIsIrred_factor_of_trinom_frob {p ell r A : Nat} {h Q : PolyMod}
    (hp3 : 3 ≤ p) (hell : IsPrimeNat ell) (hr : IsPrimeNat r)
    (hh_mon : pmIsMonic ell h) (hh_deg : pmDeg h = r)
    (hh_dvd : pmDvd ell h (trinomPM p ell))
    (hNoRoot : ∀ a : Nat, a < ell → pmEvalNat ell h a ≠ 0)
    (hfrob : FrobValid p ell r A)
    (hdiv : pmAdd ell (pmMul ell Q h) pmT = kronToPM ell p A) :
    fpIsIrred ell h := by
  have hell0 : 0 < ell := Nat.lt_of_lt_of_le (by decide : 0 < 2) hell.1
  have ⟨htmon, _⟩ := trinomPM_monic_deg hp3 hell.1
  have hhd1 : 1 ≤ pmDeg h := by rw [hh_deg]; exact Nat.le_trans (by decide : 1 ≤ 2) hr.1
  have hdvd_ex : ∃ H : PolyMod, pmMul ell H h = trinomPM p ell := by
    obtain ⟨H, hH⟩ := (pmDvd_iff_exists_mul hell.1 hh_mon hhd1).mp hh_dvd
    rw [htmon.1] at hH; exact ⟨H, hH⟩
  have hc1 : pmCong ell h (pmPow ell pmT (ell ^ r)) (kronToPM ell p A) :=
    pmCong_of_dvd hdvd_ex (pmCong_symm hell0 hfrob.2)
  have hQh0 : pmCong ell h (pmMul ell Q h) [] := by
    rw [pmCong_iff_dvd_sub hell.1 hh_mon hhd1]
    have hsub0 : pmSub ell (pmMul ell Q h) [] = pmMul ell Q h := by
      unfold pmSub; change pmAdd ell _ [] = _; rw [pmAdd_zero_right, pmTrim_pmMul]
    rw [hsub0, pmDvd_iff_exists_mul hell.1 hh_mon hhd1]
    exact ⟨Q, by rw [pmTrim_pmMul]⟩
  have hc2 : pmCong ell h (kronToPM ell p A) pmT := by
    have ha := pmCong_add hell0 hQh0 (pmCong_refl hell0 h pmT)
    rw [hdiv, pmAdd_zero_left] at ha
    have ht_tr : pmTrim ell pmT = pmT := by
      change (match (match 1 % ell with | 0 => [] | r + 1 => [r + 1]) with
        | [] => match 0 % ell with | 0 => [] | r + 1 => [r + 1]
        | t  => (0 % ell) :: t) = [0, 1]
      rw [Nat.mod_eq_of_lt hell.1, Nat.zero_mod]
    rw [ht_tr] at ha; exact ha
  exact fpIsIrred_of_rabin_prime hell hr hh_mon hh_deg hNoRoot (pmCong_trans hell0 hc1 hc2)

/-! ### Verified Multi-Odd-Factor Dedekind `S_p` Certificate Structure -/

/-- A verified **Dedekind odd-split hypothesis & `S_p`-closure certificate** for a monic integer
    polynomial `F ∈ ℤ[t]` of exact degree `p` whose mod-`ℓ` factorization consists of ONE
    irreducible quadratic `g2` and a list `oddFactors` of pairwise-distinct odd-degree irreducibles
    (e.g. `[1, 3, 647]`, `[1, 7, 751]`, `[3, 13, 839]`, `[1, 43, 1231]`):

    **`F`-specific integer and finite-field hypotheses formally proved in Lean:**
    1. `p, q, ℓ` prime with `3 ≤ p`,
    2. `monic_F` (`zPolyIsMonic F`) and `deg_F` (`F.length = p + 1`): `F ∈ ℤ[t]` is monic of exact
       integer degree `p` (ruling out non-monic or higher-degree polynomials whose extra factors
       vanish mod `q` and `ℓ`),
    3. `irred_mod_q` and `int_irred`: `F mod q` is irreducible of degree `p` (implying `F` has no
       non-trivial monic factorization in `ℤ[t]`),
    4. `factor_prod`, `g2_irred`, `g2_deg`, `odd_irred`, `odd_degs`, `deg_sum`:
       `F mod ℓ = g2 · ∏_{f ∈ oddFactors} f` in `𝔽_ℓ[t]` with `deg(g2) = 2`, every odd factor
       irreducible of odd degree, and `2 + ∑_{f ∈ oddFactors} deg(f) = p`,
    5. `pairwise_distinct` and `square_free`: all factors in `g2 :: oddFactors` are pairwise
       distinct and `∀ P, fpIsIrred ℓ P → ¬ pmDvd ℓ (P * P) (pmOfPoly ℓ F)` (classically implying
       `ℓ ∤ disc(F)`).

    **Bundled prime-degree / `S_p` combinatorial closure facts (`F`-independent, formally proved):**
    6. `no_subfields` (`∀ m, 1 < m → m < p → ¬ m ∣ p`), `Sp_generated_from_odd_split` (any
       `H ≤ S_p` containing a `p`-cycle and a `(2, odd, …, odd)` permutation equals `S_p`),
       `Sp_nonabelian_cert`, and `Sp_trivial_aut` (self-normalization of point stabilizers).

    **Classical external deduction (cited, not formalized in Lean):** Combining items 1–5 with
    **Dedekind's theorem** supplies a `p`-cycle and a `(2, odd, …, odd)` permutation in
    `Gal(F/ℚ) ↪ S_p`; item 6 then yields `Gal(F/ℚ) = S_p` (and hence non-Abelian Galois group,
    trivial `Aut(ℚ[t]/(F)/ℚ)`, zero proper intermediate subfields, and non-cyclotomicity by
    classical Galois theory, the Tower Law, and Kronecker–Weber). -/
structure DedekindOddSplitCertificate (p : Nat) (F : BeyondTorsionAndCommutativity.ZPoly) (q ell : Nat)
    (g2 : PolyMod) (oddFactors : List PolyMod) : Prop where
  prime_p : IsPrimeNat p
  deg_ge_3 : 3 ≤ p
  prime_q : IsPrimeNat q
  prime_ell : IsPrimeNat ell
  monic_F : zPolyIsMonic F
  deg_F : F.length = p + 1
  irred_mod_q : fpIsIrred q (pmOfPoly q F)
  int_irred : ∀ A B : BeyondTorsionAndCommutativity.ZPoly,
    zPolyIsMonic A → zPolyIsMonic B → polyMul A B = F → A = [1] ∨ B = [1]
  no_subfields : ∀ m : Nat, 1 < m → m < p → ¬ (m ∣ p)
  factor_prod : pmProdList ell (g2 :: oddFactors) = pmOfPoly ell F
  g2_irred : fpIsIrred ell g2
  g2_deg : pmDeg g2 = 2
  odd_irred : ∀ f, f ∈ oddFactors → fpIsIrred ell f
  odd_degs : ∀ f, f ∈ oddFactors → pmDeg f % 2 = 1
  deg_sum : pmDegSum (g2 :: oddFactors) = p
  pairwise_distinct : ListPairwiseNe (g2 :: oddFactors)
  square_free : ∀ P : PolyMod, fpIsIrred ell P → ¬ pmDvd ell (pmMul ell P P) (pmOfPoly ell F)
  Sp_generated_from_odd_split : ∀ (H : PermSubgroup p) (σ τ : Perm p),
    H.mem σ → H.mem τ → IsPCycle p σ →
    ∀ a b : Fin p, a ≠ b → τ.toFun a = b → τ.toFun b = a →
    (∀ x : Fin p, x ≠ a → x ≠ b → ∃ d : Nat, d % 2 = 1 ∧ (permPow τ d).toFun x = x) →
    ∀ π : Perm p, H.mem π
  Sp_nonabelian_cert : ∃ σ τ : Perm p, ¬ PermEq (permMul σ τ) (permMul τ σ)
  Sp_trivial_aut : ∀ σ : Perm p,
    (∀ τ : Perm p,
      τ.toFun ⟨0, Nat.lt_of_lt_of_le (by decide : 0 < 3) deg_ge_3⟩ =
        ⟨0, Nat.lt_of_lt_of_le (by decide : 0 < 3) deg_ge_3⟩ →
      (permMul σ (permMul τ (permInv σ))).toFun ⟨0, Nat.lt_of_lt_of_le (by decide : 0 < 3) deg_ge_3⟩ =
        ⟨0, Nat.lt_of_lt_of_le (by decide : 0 < 3) deg_ge_3⟩) →
    σ.toFun ⟨0, Nat.lt_of_lt_of_le (by decide : 0 < 3) deg_ge_3⟩ =
      ⟨0, Nat.lt_of_lt_of_le (by decide : 0 < 3) deg_ge_3⟩

/-! ### Fast Kronecker Verification Bridges (`trinomKron`, `kronMulPlain`, `kronEvalTree`, `checkTrinomRootsExcept`) -/

/-- Packed Kronecker representation of `t^p + (ell - 1) * t + (ell - 1) ≡ t^p - t - 1 (mod ell)`. -/
def trinomKron (p ell : Nat) : Nat :=
  fastPow KBase p + (ell - 1) * KBase + (ell - 1)

/-- Balanced-tree root checker for `t^p - t - 1` over `𝔽_q` on `[lo, lo + len)` excluding a single
    known root `root`. Fails closed (`false`) if `p ≥ 4096` (outside the 12-bit powering fuel). -/
def checkTrinomRootsExcept (p q root fuel lo len : Nat) : Bool :=
  if p < 4096 then
    allRangeTreeFuel fuel lo len (fun a =>
      (a == root) || (((natPowModLoop q 12 (a % q) p 1 + (q - a % q) + (q - 1)) % q) != 0))
  else false

/-- Build descending modular squaring chain `[r^(2^(k-1)) % q, ..., r^2 % q, r % q]` prefixed onto `acc`. -/
def buildModPowChain (q : Nat) : Nat → Nat → List Nat → List Nat
  | 0, _, acc => acc
  | k + 1, cur, acc =>
    let c := cur % q
    buildModPowChain q k ((c * c) % q) (c :: acc)

/-- Evaluate a base-`KBase` packed polynomial `x` at `r` modulo `q` in `O(log p)` binary-tree depth. -/
def kronEvalTree (q : Nat) : List Nat → List Nat → Nat → Nat
  | [], [], x => x % q
  | ks :: kss, rp :: rps, x =>
    match x == 0 with
    | true => 0
    | false => (kronEvalTree q kss rps (x % ks) + rp * kronEvalTree q kss rps (x / ks)) % q
  | _, _, _ => 0

private def IsModPowChain (q r : Nat) : Nat → List Nat → Prop
  | 0, [] => True
  | k + 1, h :: tl => h = (r ^ (2 ^ k)) % q ∧ IsModPowChain q r k tl
  | _, _ => False

private theorem buildModPowChain_spec (q r : Nat) (hq : 0 < q) :
    ∀ (k t : Nat) (acc : List Nat), IsModPowChain q r t acc →
      IsModPowChain q r (k + t) (buildModPowChain q k ((r ^ (2 ^ t)) % q) acc)
  | 0, t, acc, hacc => by rw [Nat.zero_add]; exact hacc
  | k + 1, t, acc, hacc => by
    unfold buildModPowChain
    dsimp only
    rw [Nat.mod_mod]
    have hsq : ((r ^ (2 ^ t)) % q * ((r ^ (2 ^ t)) % q)) % q = (r ^ (2 ^ (t + 1))) % q := by
      rw [← Nat.mul_mod, ← Nat.pow_add, ← Nat.mul_two, ← Nat.pow_succ]
    rw [hsq]
    have hnext : IsModPowChain q r (t + 1) (((r ^ (2 ^ t)) % q) :: acc) := ⟨rfl, hacc⟩
    have hstep := buildModPowChain_spec q r hq k (t + 1) (((r ^ (2 ^ t)) % q) :: acc) hnext
    rw [Nat.add_succ, ← Nat.succ_add] at hstep
    exact hstep

private theorem buildModPowChain_chain (q r k : Nat) (hq : 0 < q) :
    IsModPowChain q r k (buildModPowChain q k r []) := by
  have h := buildModPowChain_spec q r hq k 0 [] trivial
  rw [Nat.pow_zero, Nat.pow_one, Nat.add_zero] at h
  cases k with
  | zero => exact h
  | succ k' =>
    unfold buildModPowChain at h ⊢
    dsimp only at h ⊢
    rw [Nat.mod_mod] at h; exact h

private theorem pmCoeff_kronToPM_l (q p x j : Nat) :
    pmCoeff (kronToPM q p x) j = if j < p then limb x j % q else 0 := by
  unfold kronToPM
  rw [pmCoeff_pmTrim_l, pmCoeff_kronToPMRaw]
  cases Nat.lt_or_ge j p with
  | inl hlt => rw [ite_pos_l hlt, Nat.mod_mod]
  | inr hge => rw [ite_neg_l (Nat.not_lt_of_ge hge), Nat.zero_mod]

private theorem limb_recombine_l {lo hi m : Nat} (hlo : lo < KBase ^ m) (j : Nat) :
    limb (lo + KBase ^ m * hi) j = if j < m then limb lo j else limb hi (j - m) := by
  cases Nat.lt_or_ge j m with
  | inl hlt =>
    rw [ite_pos_l hlt]
    have h1 := limb_mod_pow (lo + KBase ^ m * hi) m j
    rw [ite_pos_l hlt] at h1
    have hmod : (lo + KBase ^ m * hi) % KBase ^ m = lo := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlo]
    rw [hmod] at h1; exact h1.symm
  | inr hge =>
    rw [ite_neg_l (Nat.not_lt_of_ge hge)]
    have h1 := limb_div_pow (lo + KBase ^ m * hi) m (j - m)
    rw [Nat.add_sub_of_le hge] at h1
    have hdiv : (lo + KBase ^ m * hi) / KBase ^ m = hi := by
      rw [Nat.add_mul_div_left _ _ (Nat.pow_pos KBase_pos), Nat.div_eq_of_lt hlo, Nat.zero_add]
    rw [hdiv] at h1; exact h1.symm

private theorem nat_beq_eq_true_l {a b : Nat} : (a == b) = true ↔ a = b :=
  ⟨Nat.eq_of_beq_eq_true, fun h => h ▸ Nat.beq_refl a⟩

private theorem pmCoeff_pmPow_pmT_l {q : Nat} (hq : 2 ≤ q) : ∀ (m j : Nat),
    pmCoeff (pmPow q pmT m) j = if j = m then 1 else 0
  | 0, j => by
    cases j with
    | zero => rfl
    | succ j' => change 0 = if j' + 1 = 0 then 1 else 0; rw [ite_neg_l (Nat.succ_ne_zero j')]
  | m + 1, j => by
    change pmCoeff (pmMul q (pmPow q pmT m) pmT) j = _
    rw [pmMul_comm, pmCoeff_pmMul]
    cases j with
    | zero =>
      change (0 + 0 * pmCoeff (pmPow q pmT m) 0) % q = if 0 = m + 1 then 1 else 0
      rw [Nat.zero_mul, Nat.add_zero, Nat.zero_mod, ite_neg_l (Nat.succ_ne_zero m).symm]
    | succ j' =>
      have haux : ∀ t : Nat, nSum (t + 2) (fun i => pmCoeff pmT i * pmCoeff (pmPow q pmT m) (j' + 1 - i)) =
          pmCoeff (pmPow q pmT m) j' := fun t => by
        induction t with
        | zero =>
          change (0 + 0 * _) + 1 * pmCoeff (pmPow q pmT m) (j' + 1 - 1) = _
          rw [Nat.zero_mul, Nat.add_zero, Nat.zero_add, Nat.one_mul, Nat.succ_sub_one]
        | succ s ihs => change nSum (s + 2) _ + 0 * _ = _; rw [ihs, Nat.zero_mul, Nat.add_zero]
      rw [haux j', pmCoeff_pmPow_pmT_l hq m j']
      by_cases hjm : j' = m
      · rw [ite_pos_l hjm, ite_pos_l (congrArg Nat.succ hjm), Nat.mod_eq_of_lt hq]
      · rw [ite_neg_l hjm, ite_neg_l (fun h => hjm (Nat.succ.inj h)), Nat.zero_mod]

private theorem kronToPM_split_pow {q m x : Nat} (hq : 2 ≤ q) :
    kronToPM q (m + m) x =
    pmAdd q (kronToPM q m (x % KBase ^ m))
            (pmMul q (pmPow q pmT m) (kronToPM q m (x / KBase ^ m))) := by
  have hlo_lt : x % KBase ^ m < KBase ^ m := Nat.mod_lt x (Nat.pow_pos KBase_pos)
  have hdm : x % KBase ^ m + KBase ^ m * (x / KBase ^ m) = x := by
    rw [Nat.add_comm]; exact Nat.div_add_mod x (KBase ^ m)
  refine pmEq_of_trim_coeff (pmTrim_kronToPM q _ _) (pmTrim_pmAdd q _ _) (fun j => ?_)
  rw [pmCoeff_kronToPM_l, pmCoeff_pmAdd, pmCoeff_kronToPM_l, pmCoeff_pmMul]
  have hshift : nSum (j + 1) (fun i => pmCoeff (pmPow q pmT m) i * pmCoeff (kronToPM q m (x / KBase ^ m)) (j - i)) =
      if m ≤ j then pmCoeff (kronToPM q m (x / KBase ^ m)) (j - m) else 0 := by
    cases Nat.lt_or_ge j m with
    | inl hlt =>
      rw [ite_neg_l (Nat.not_le_of_gt hlt)]
      exact nSum_zero_l (j + 1) _ (fun i hi => by
        rw [pmCoeff_pmPow_pmT_l hq m i, ite_neg_l (Nat.ne_of_lt (Nat.lt_of_le_of_lt (Nat.le_of_lt_succ hi) hlt)), Nat.zero_mul])
    | inr hge =>
      rw [ite_pos_l hge]
      rw [nSum_single_l (j + 1) m (Nat.lt_succ_of_le hge) _ (fun i _ hne => by
        rw [pmCoeff_pmPow_pmT_l hq m i, ite_neg_l hne, Nat.zero_mul])]
      rw [pmCoeff_pmPow_pmT_l hq m m, ite_pos_l rfl, Nat.one_mul]
  rw [hshift]
  have hlj : limb x j = if j < m then limb (x % KBase ^ m) j else limb (x / KBase ^ m) (j - m) := by
    conv => lhs; rw [← hdm]
    exact limb_recombine_l hlo_lt j
  cases Nat.lt_or_ge j m with
  | inl hlt =>
    have hlt2 : j < m + m := Nat.lt_of_lt_of_le hlt (Nat.le_add_right m m)
    rw [ite_pos_l hlt2, ite_pos_l hlt, ite_neg_l (Nat.not_le_of_gt hlt), hlj, ite_pos_l hlt,
        Nat.zero_mod, Nat.add_zero, Nat.mod_mod, Nat.mod_mod]
  | inr hge =>
    rw [ite_neg_l (Nat.not_lt_of_ge hge), ite_pos_l hge, hlj, ite_neg_l (Nat.not_lt_of_ge hge),
        pmCoeff_kronToPM_l, Nat.zero_add]
    cases Nat.lt_or_ge j (m + m) with
    | inl hlt2 =>
      have hsub : j - m < m := by
        have h1 := Nat.sub_lt_sub_right hge hlt2
        rw [Nat.add_sub_cancel_left] at h1; exact h1
      rw [ite_pos_l hlt2, ite_pos_l hsub, Nat.mod_mod, Nat.mod_mod, Nat.mod_mod]
    | inr hge2 =>
      have hsub : m ≤ j - m := by
        have h1 := Nat.sub_le_sub_right hge2 m
        rw [Nat.add_sub_cancel_left] at h1; exact h1
      rw [ite_neg_l (Nat.not_lt_of_ge hge2), ite_neg_l (Nat.not_lt_of_ge hsub), Nat.zero_mod, Nat.zero_mod, Nat.zero_mod]

private theorem nat_lt_of_mul_lt_mul_left_l {a b c : Nat} (h : a * b < a * c) : b < c := by
  cases Nat.lt_or_ge b c with
  | inl hlt => exact hlt
  | inr hge => exact False.elim (Nat.not_lt_of_ge (Nat.mul_le_mul_left a hge) h)

/-- **THEOREM 2.7 (`O(log p)`-Depth Kronecker Evaluation Soundness):** -/
private theorem kronEvalTree_sound {q r : Nat} (hq : 2 ≤ q) :
    ∀ (k : Nat) {kss rps : List Nat},
      IsSplitChain KBase k kss → IsModPowChain q r k rps →
      ∀ x : Nat, x < KBase ^ (2 ^ k) →
        kronEvalTree q kss rps x = pmEvalNat q (kronToPM q (2 ^ k) x) r
  | 0, kss, rps, hsp, hrp, x, hx => by
    cases hsp
    cases rps with
    | cons _ _ => cases hrp
    | nil =>
      have hq0 : 0 < q := Nat.lt_of_lt_of_le (by decide : 0 < 2) hq
      rw [Nat.pow_zero, Nat.pow_one] at hx
      change x % q = pmEvalNat q (pmTrim q [x % KBase % q]) r
      rw [pmEvalNat_trim hq0]
      change x % q = (x % KBase % q + r * 0) % q
      rw [Nat.mul_zero, Nat.add_zero, Nat.mod_eq_of_lt hx, Nat.mod_mod]
  | k + 1, kss, rps, hsp, hrp, x, hx => by
    cases hsp with
    | succ hsp_tl =>
      cases rps with
      | nil => cases hrp
      | cons rp rps_tl =>
        have hq0 : 0 < q := Nat.lt_of_lt_of_le (by decide : 0 < 2) hq
        have hrp_eq : rp = r ^ (2 ^ k) % q := hrp.1
        have hrp_tl : IsModPowChain q r k rps_tl := hrp.2
        cases hx0 : (x == 0) with
        | true =>
          have h0 : x = 0 := nat_beq_eq_true_l.mp hx0
          change (match x == 0 with | true => 0 | false => _) = _
          rw [hx0, h0, kronToPM_zero]; rfl
        | false =>
          change (match x == 0 with | true => 0 | false => _) = _
          rw [hx0]
          have h2k : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ, Nat.mul_two]
          have hlo_lt : x % KBase ^ (2 ^ k) < KBase ^ (2 ^ k) := Nat.mod_lt x (Nat.pow_pos KBase_pos)
          have hhi_lt : x / KBase ^ (2 ^ k) < KBase ^ (2 ^ k) := by
            apply nat_lt_of_mul_lt_mul_left_l (a := KBase ^ (2 ^ k))
            have hle : KBase ^ (2 ^ k) * (x / KBase ^ (2 ^ k)) ≤ x := by
              have hdm := Nat.div_add_mod x (KBase ^ (2 ^ k))
              have h1 : KBase ^ (2 ^ k) * (x / KBase ^ (2 ^ k)) ≤
                        KBase ^ (2 ^ k) * (x / KBase ^ (2 ^ k)) + x % KBase ^ (2 ^ k) := Nat.le_add_right _ _
              rw [hdm] at h1; exact h1
            rw [← Nat.pow_add, ← h2k]; exact Nat.lt_of_le_of_lt hle hx
          rw [kronEvalTree_sound hq k hsp_tl hrp_tl _ hlo_lt,
              kronEvalTree_sound hq k hsp_tl hrp_tl _ hhi_lt,
              h2k, kronToPM_split_pow hq, pmEvalNat_add hq0, pmEvalNat_mul hq0,
              pmEvalNat_pow hq, pmEvalNat_pmT, hrp_eq]
          have hrmod : (r % q) ^ (2 ^ k) % q = r ^ (2 ^ k) % q := by
            have haux : ∀ n : Nat, (r % q) ^ n % q = r ^ n % q := fun n => by
              induction n with
              | zero => rfl
              | succ n' ihn => rw [Nat.pow_succ, Nat.pow_succ, Nat.mul_mod, ihn, Nat.mod_mod, ← Nat.mul_mod]
            exact haux (2 ^ k)
          dsimp only
          rw [hrmod]
          conv => rhs; rw [Nat.add_mod, Nat.mod_mod]
          exact Nat.add_mod _ _ q

private theorem kronEvalTree_ne_zero {q r k d x : Nat} {kss : List Nat}
    (hq : 2 ≤ q) (hsp : IsSplitChain KBase k kss)
    (hd : d ≤ 2 ^ k) (hx : x < KBase ^ d)
    (hck : (kronEvalTree q kss (buildModPowChain q k r []) x == 0) = false) :
    pmEvalNat q (kronToPM q d x) r ≠ 0 := by
  have hq0 : 0 < q := Nat.lt_of_lt_of_le (by decide : 0 < 2) hq
  have hx2 : x < KBase ^ (2 ^ k) := Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right KBase_pos hd)
  have hev := kronEvalTree_sound hq k hsp (buildModPowChain_chain q r k hq0) x hx2
  rw [kronToPM_enlarge hd hx] at hev
  intro hz
  rw [hz] at hev
  rw [hev] at hck
  cases hck

/-- **THEOREM 2.8 (Except-One-Root Checker Soundness for `t^p - t - 1`):** -/
private theorem checkTrinomRootsExcept_sound {p q root fuel lo len : Nat}
    (hp12 : p < 2 ^ 12) (hq : 2 ≤ q)
    (hck : checkTrinomRootsExcept p q root fuel lo len = true) :
    ∀ a : Nat, lo ≤ a → a < lo + len → a ≠ root → pmEvalNat q (trinomPM p q) a ≠ 0 := by
  have hq0 : 0 < q := Nat.lt_of_lt_of_le (by decide : 0 < 2) hq
  have hck' : allRangeTreeFuel fuel lo len (fun a =>
      (a == root) || (((natPowModLoop q 12 (a % q) p 1 + (q - a % q) + (q - 1)) % q) != 0)) = true := by
    unfold checkTrinomRootsExcept at hck
    rw [ite_pos_l (hp12 : p < 4096)] at hck
    exact hck
  intro a hlo hhi hne hz
  have hpred := allRangeTreeFuel_sound fuel lo len _ hck' a hlo hhi
  have hbeq_f : (a == root) = false := by
    cases h : (a == root) with
    | false => rfl
    | true => exact False.elim (hne (nat_beq_eq_true_l.mp h))
  rw [hbeq_f] at hpred
  have hpow : natPowModLoop q 12 (a % q) p 1 = (a ^ p) % q := by
    have h1 := natPowModLoop_eq hq0 12 a p 1 hp12
    rw [Nat.mod_eq_of_lt hq, Nat.one_mul] at h1; exact h1
  have heval : pmEvalNat q (trinomPM p q) a = (a ^ p % q + (q - a % q) + (q - 1)) % q := by
    unfold trinomPM
    rw [pmEvalNat_sub hq0, pmEvalNat_pow hq, pmEvalNat_pmT, pmEvalNat_add hq0, pmEvalNat_pmT]
    have he1 : pmEvalNat q [1] a = 1 % q := by
      change (1 + a * 0) % q = 1 % q; rw [Nat.mul_zero, Nat.add_zero]
    rw [he1, Nat.mod_eq_of_lt hq]
    have hrmod : (a % q) ^ p % q = a ^ p % q := by
      have haux : ∀ n : Nat, (a % q) ^ n % q = a ^ n % q := fun n => by
        induction n with
        | zero => rfl
        | succ n' ihn => rw [Nat.pow_succ, Nat.pow_succ, Nat.mul_mod, ihn, Nat.mod_mod, ← Nat.mul_mod]
      exact haux p
    rw [hrmod]
    -- Show `(A + (q - (B + 1) % q)) % q = (A + (q - B) + (q - 1)) % q` for `B = a % q < q`!
    have hB : a % q < q := Nat.mod_lt a hq0
    have h1 : (q - (a % q + 1) % q) % q = ((q - a % q) + (q - 1)) % q := by
      have hsum : ((a % q + 1) % q + ((q - a % q) + (q - 1))) % q = 0 := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        have hrearr : (a % q + 1) + ((q - a % q) + (q - 1)) = q + q := by
          have hq1 : 1 ≤ q := Nat.le_trans (by decide : 1 ≤ 2) hq
          have ha1 : a % q + (q - a % q) = q := Nat.add_sub_of_le (Nat.le_of_lt hB)
          have h1q : 1 + (q - 1) = q := Nat.add_sub_of_le hq1
          rw [Nat.add_assoc (a % q) 1, ← Nat.add_assoc 1 (q - a % q),
              Nat.add_comm 1 (q - a % q), Nat.add_assoc (q - a % q) 1 (q - 1),
              ← Nat.add_assoc (a % q), ha1, h1q]
        rw [hrearr, ← Nat.two_mul, Nat.mul_mod_left]
      have hle_m : (a % q + 1) % q ≤ q := Nat.le_of_lt (Nat.mod_lt _ hq0)
      have hadd_cancel : ∀ x y : Nat, x < q → y < q → ((a % q + 1) % q + x) % q = 0 → ((a % q + 1) % q + y) % q = 0 → x = y := by
        intro x y hx hy h0x h0y
        have hs1 : ((q - (a % q + 1) % q) + ((a % q + 1) % q + x)) % q = x := by
          rw [← Nat.add_assoc, Nat.sub_add_cancel hle_m, Nat.add_mod, Nat.mod_self, Nat.zero_add,
              Nat.mod_mod, Nat.mod_eq_of_lt hx]
        have hs2 : ((q - (a % q + 1) % q) + ((a % q + 1) % q + x)) % q = (q - (a % q + 1) % q) % q := by
          rw [Nat.add_mod, h0x, Nat.add_zero, Nat.mod_mod]
        have ht1 : ((q - (a % q + 1) % q) + ((a % q + 1) % q + y)) % q = y := by
          rw [← Nat.add_assoc, Nat.sub_add_cancel hle_m, Nat.add_mod, Nat.mod_self, Nat.zero_add,
              Nat.mod_mod, Nat.mod_eq_of_lt hy]
        have ht2 : ((q - (a % q + 1) % q) + ((a % q + 1) % q + y)) % q = (q - (a % q + 1) % q) % q := by
          rw [Nat.add_mod, h0y, Nat.add_zero, Nat.mod_mod]
        exact (hs1.symm.trans hs2).trans (ht2.symm.trans ht1)
      refine hadd_cancel _ _ (Nat.mod_lt _ hq0) (Nat.mod_lt _ hq0) ?_ ?_
      · have h0 := nat_mod_add_sub_self hq0 ((a % q + 1) % q)
        rw [Nat.mod_mod] at h0; exact h0
      · rw [Nat.add_mod ((a % q + 1) % q), Nat.mod_mod] at hsum
        rw [Nat.add_mod ((a % q + 1) % q), Nat.mod_mod, Nat.mod_mod]; exact hsum
    rw [Nat.mod_mod, Nat.add_mod (a ^ p % q), Nat.mod_mod, h1, Nat.add_assoc, Nat.mod_mod]
    conv => rhs; rw [Nat.add_mod, Nat.mod_mod]
  rw [hpow, ← heval, hz] at hpred
  cases hpred

/-- Soundness of `trinomKron p ell`: unpacks identically to `trinomPM p ell`! -/
private theorem kronToPM_trinomKron {p ell : Nat} (hp : 3 ≤ p) (hp20 : p < 2 ^ 20)
    (hell : 2 ≤ ell) (hellK : ell ≤ KBase) :
    trinomKron p ell < KBase ^ (p + 1) ∧ kronToPM ell (p + 1) (trinomKron p ell) = trinomPM p ell := by
  have hell0 : 0 < ell := Nat.lt_of_lt_of_le (by decide : 0 < 2) hell
  have hlt1 : ell - 1 < KBase := Nat.lt_of_lt_of_le (Nat.sub_lt hell0 (by decide : 0 < 1)) hellK
  have hfp : fastPow KBase p = KBase ^ p := fastPow_eq hp20
  have htk : trinomKron p ell = ((ell - 1) + KBase * (ell - 1)) + KBase ^ p * 1 := by
    unfold trinomKron; rw [hfp, Nat.mul_one, Nat.mul_comm (ell - 1) KBase,
      Nat.add_comm (KBase ^ p + KBase * (ell - 1)) (ell - 1),
      ← Nat.add_assoc, Nat.add_comm (ell - 1) (KBase ^ p), Nat.add_assoc,
      Nat.add_comm (KBase ^ p)]
  have hlo2 : (ell - 1) + KBase * (ell - 1) < KBase ^ 2 := by
    have h1 : (ell - 1) + KBase * (ell - 1) < KBase + KBase * (ell - 1) := Nat.add_lt_add_right hlt1 _
    have h2 : KBase + KBase * (ell - 1) = KBase * (1 + (ell - 1)) := by rw [Nat.mul_add, Nat.mul_one]
    have h3 : 1 + (ell - 1) ≤ KBase := by rw [Nat.add_comm, Nat.sub_add_cancel (Nat.le_trans (by decide : 1 ≤ 2) hell)]; exact hellK
    rw [Nat.pow_two]; exact Nat.lt_of_lt_of_le h1 (by rw [h2]; exact Nat.mul_le_mul_left KBase h3)
  have hlo_p : (ell - 1) + KBase * (ell - 1) < KBase ^ p :=
    Nat.lt_of_lt_of_le hlo2 (Nat.pow_le_pow_right KBase_pos (Nat.le_trans (by decide : 2 ≤ 3) hp))
  have hlt_p1 : trinomKron p ell < KBase ^ (p + 1) := by
    rw [htk, Nat.mul_one, Nat.pow_succ, Nat.mul_comm (KBase ^ p) KBase]
    have h1 : ((ell - 1) + KBase * (ell - 1)) + KBase ^ p < KBase ^ p + KBase ^ p := Nat.add_lt_add_right hlo_p _
    have h2 : KBase ^ p + KBase ^ p = 2 * KBase ^ p := (Nat.two_mul _).symm
    exact Nat.lt_of_lt_of_le h1 (by rw [h2]; exact Nat.mul_le_mul_right _ KBase_ge2)
  have hlimb : ∀ j, limb (trinomKron p ell) j = if j = p then 1 else if j = 0 ∨ j = 1 then ell - 1 else 0 := fun j => by
    rw [htk, limb_recombine_l hlo_p j]
    cases Nat.lt_or_ge j p with
    | inl hlt =>
      rw [ite_pos_l hlt, ite_neg_l (Nat.ne_of_lt hlt)]
      have hlo1 : ell - 1 < KBase ^ 1 := by rw [Nat.pow_one]; exact hlt1
      have hr1 := limb_recombine_l (lo := ell - 1) (hi := ell - 1) (m := 1) hlo1 j
      rw [Nat.pow_one] at hr1; rw [hr1]
      cases j with
      | zero =>
        rw [ite_pos_l (by decide : 0 < 1), ite_pos_l (Or.inl rfl)]
        unfold limb; rw [Nat.pow_zero, Nat.div_one, Nat.mod_eq_of_lt hlt1]
      | succ j' =>
        rw [ite_neg_l (Nat.not_lt_of_ge (Nat.succ_pos j')), Nat.succ_sub_one]
        cases j' with
        | zero =>
          rw [ite_pos_l (Or.inr rfl)]
          unfold limb; rw [Nat.pow_zero, Nat.div_one, Nat.mod_eq_of_lt hlt1]
        | succ j'' =>
          have hne01 : ¬ (j'' + 2 = 0 ∨ j'' + 2 = 1) := by
            intro h; cases h with | inl h0 => exact Nat.succ_ne_zero _ h0 | inr h1 => exact Nat.succ_ne_zero _ (Nat.succ.inj h1)
          rw [ite_neg_l hne01]
          exact limb_ge_zero (p := 1) (by rw [Nat.pow_one]; exact hlt1) (Nat.succ_pos j'')
    | inr hge =>
      rw [ite_neg_l (Nat.not_lt_of_ge hge)]
      cases Nat.eq_or_lt_of_le hge with
      | inl heq =>
        rw [ite_pos_l heq.symm, ← heq, Nat.sub_self]
        unfold limb; rw [Nat.pow_zero, Nat.div_one, Nat.mod_eq_of_lt KBase_ge2]
      | inr hgt =>
        have hne01 : ¬ (j = 0 ∨ j = 1) := by
          intro h; cases h with
          | inl h0 => rw [h0] at hgt; cases hgt
          | inr h1 => rw [h1] at hgt; exact Nat.not_lt_of_ge (Nat.le_trans (by decide : 1 ≤ 3) hp) hgt
        rw [ite_neg_l (Nat.ne_of_gt hgt), ite_neg_l hne01]
        exact limb_ge_zero (p := 1) (by rw [Nat.pow_one]; exact KBase_ge2) (Nat.sub_pos_of_lt hgt)
  refine ⟨hlt_p1, pmEq_of_trim_coeff (pmTrim_kronToPM ell _ _) (pmTrim_pmSub ell _ _) (fun j => ?_)⟩
  rw [pmCoeff_kronToPM_l, hlimb j]
  -- Compare with `pmCoeff (trinomPM p ell) j`:
  have htc : pmCoeff (trinomPM p ell) j = if j = p then 1 else if j = 0 ∨ j = 1 then ell - 1 else 0 := by
    unfold trinomPM pmSub
    rw [pmCoeff_pmAdd, pmCoeff_pmPow_pmT_l hell p j, pmCoeff_pmNeg_l, pmCoeff_pmAdd]
    by_cases hjp : j = p
    · have hne0 : j ≠ 0 := by rw [hjp]; exact Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide : 0 < 3) hp)
      have hne1 : j ≠ 1 := by rw [hjp]; exact Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide : 1 < 3) hp)
      have ht0 : pmCoeff pmT j = 0 := by
        cases j with | zero => exact False.elim (hne0 rfl) | succ j' =>
          cases j' with | zero => exact False.elim (hne1 rfl) | succ _ => rfl
      have h10 : pmCoeff [1] j = 0 := by cases j with | zero => exact False.elim (hne0 rfl) | succ _ => rfl
      rw [ite_pos_l hjp, ite_pos_l hjp, ht0, h10, Nat.add_zero, Nat.zero_mod, Nat.zero_mod,
          Nat.sub_zero, Nat.mod_self, Nat.add_zero, Nat.mod_eq_of_lt hell]
    · rw [ite_neg_l hjp, ite_neg_l hjp, Nat.zero_add]
      cases j with
      | zero =>
        rw [ite_pos_l (Or.inl rfl)]
        change ((ell - (0 + 1) % ell % ell) % ell) % ell = ell - 1
        rw [Nat.zero_add, Nat.mod_eq_of_lt hell, Nat.mod_eq_of_lt hell, Nat.mod_mod,
            Nat.mod_eq_of_lt (Nat.sub_lt hell0 (by decide : 0 < 1))]
      | succ j' =>
        cases j' with
        | zero =>
          rw [ite_pos_l (Or.inr rfl)]
          change ((ell - (1 + 0) % ell % ell) % ell) % ell = ell - 1
          rw [Nat.add_zero, Nat.mod_eq_of_lt hell, Nat.mod_eq_of_lt hell, Nat.mod_mod,
              Nat.mod_eq_of_lt (Nat.sub_lt hell0 (by decide : 0 < 1))]
        | succ j'' =>
          have hne01 : ¬ (j'' + 2 = 0 ∨ j'' + 2 = 1) := by
            intro h; cases h with | inl h0 => exact Nat.succ_ne_zero _ h0 | inr h1 => exact Nat.succ_ne_zero _ (Nat.succ.inj h1)
          rw [ite_neg_l hne01]
          change ((ell - (0 + 0) % ell % ell) % ell) % ell = 0
          rw [Nat.add_zero, Nat.zero_mod, Nat.zero_mod, Nat.sub_zero, Nat.mod_self, Nat.zero_mod]
  rw [htc]
  cases Nat.lt_or_ge j (p + 1) with
  | inl hlt => rw [ite_pos_l hlt, Nat.mod_mod]
  | inr hge =>
    have hgt : p < j := hge
    have hne01 : ¬ (j = 0 ∨ j = 1) := by
      intro h; cases h with
      | inl h0 => rw [h0] at hgt; cases hgt
      | inr h1 => rw [h1] at hgt; exact Nat.not_lt_of_ge (Nat.le_trans (by decide : 1 ≤ 3) hp) hgt
    rw [ite_neg_l (Nat.not_lt_of_ge hge), ite_neg_l (Nat.ne_of_gt hgt), ite_neg_l hne01]

/-- Any `x` with `modLimbs8 ell sp x = x` and `x / fastPow KBase d = 1` unpacks to a monic
    polynomial of exact degree `d` with `LimbsBounded ell (d + 1) x`! -/
private theorem kron_monic_deg_of_div_one {ell d k x : Nat} {splits : List Nat}
    (hell : 2 ≤ ell) (hellK : ell ≤ KBase) (hd20 : d < 2 ^ 20) (hdk : d + 1 ≤ 8 * 2 ^ k)
    (hsp : IsSplitChain KBase8 k splits)
    (hmod : modLimbs8 ell splits x = x) (htop : x / fastPow KBase d = 1) :
    LimbsBounded ell (d + 1) x ∧ pmIsMonic ell (kronToPM ell (d + 1) x) ∧ pmDeg (kronToPM ell (d + 1) x) = d := by
  have hell0 : 0 < ell := Nat.lt_of_lt_of_le (by decide : 0 < 2) hell
  rw [fastPow_eq hd20] at htop
  have hlt : x < KBase ^ (d + 1) := by
    have hdm := Nat.div_add_mod x (KBase ^ d)
    rw [htop, Nat.mul_one] at hdm
    have hmod_lt : x % KBase ^ d < KBase ^ d := Nat.mod_lt x (Nat.pow_pos KBase_pos)
    have h1 : x < KBase ^ d + KBase ^ d := by rw [← hdm]; exact Nat.add_lt_add_left hmod_lt _
    have h2 : KBase ^ d + KBase ^ d = 2 * KBase ^ d := (Nat.two_mul _).symm
    rw [Nat.pow_succ, Nat.mul_comm (KBase ^ d) KBase]
    exact Nat.lt_of_lt_of_le h1 (by rw [h2]; exact Nat.mul_le_mul_right _ KBase_ge2)
  have ⟨hbd, _⟩ := modLimbs8_sound hell0 hellK hdk hsp hlt
  rw [hmod] at hbd
  have hcd : pmCoeff (kronToPM ell (d + 1) x) d = 1 := by
    rw [pmCoeff_kronToPM_l, ite_pos_l (Nat.lt_succ_self d)]
    unfold limb; rw [htop, Nat.mod_eq_of_lt KBase_ge2, Nat.mod_eq_of_lt hell]
  have hhi : ∀ j, d < j → pmCoeff (kronToPM ell (d + 1) x) j = 0 := fun j hj => by
    rw [pmCoeff_kronToPM_l, ite_neg_l (Nat.not_lt_of_ge hj)]
  have hne : kronToPM ell (d + 1) x ≠ [] := fun h0 => by
    have hc := congrArg (fun P => pmCoeff P d) h0; rw [hcd] at hc; cases hc
  have htr : pmTrim ell (kronToPM ell (d + 1) x) = kronToPM ell (d + 1) x := pmTrim_kronToPM ell _ _
  have ⟨hl_ne, _⟩ := pmTrim_lead_nz hell0 _ htr hne
  have hdeg : pmDeg (kronToPM ell (d + 1) x) = d := by
    have hle1 : pmDeg (kronToPM ell (d + 1) x) ≤ d := by
      cases Nat.lt_or_ge d (pmDeg (kronToPM ell (d + 1) x)) with
      | inl hgt => exact False.elim (hl_ne (hhi _ hgt))
      | inr h => exact h
    have hle2 : d ≤ pmDeg (kronToPM ell (d + 1) x) := by
      cases Nat.lt_or_ge (pmDeg (kronToPM ell (d + 1) x)) d with
      | inl hgt =>
        have hpos : 1 ≤ (kronToPM ell (d + 1) x).length := by
          cases hP : kronToPM ell (d + 1) x with | nil => exact False.elim (hne hP) | cons _ _ => exact Nat.succ_pos _
        have hlen : (kronToPM ell (d + 1) x).length ≤ d := by have := Nat.sub_add_cancel hpos; rw [← this]; exact hgt
        have hz := pmCoeff_ge_len_l _ d hlen; rw [hcd] at hz; cases hz
      | inr h => exact h
    exact Nat.le_antisymm hle1 hle2
  have hlen1 : 1 ≤ (kronToPM ell (d + 1) x).length := by
    cases hP : kronToPM ell (d + 1) x with | nil => exact False.elim (hne hP) | cons _ _ => exact Nat.succ_pos _
  have hlast : pmLead (kronToPM ell (d + 1) x) = 1 % ell := by
    unfold pmLead; rw [hdeg, hcd, Nat.mod_eq_of_lt hell]
  exact ⟨hbd, ⟨htr, hlen1, hlast⟩, hdeg⟩

/-- Any `x` with `modLimbs8 ell sp x = x` and `x / fastPow KBase d = 0` satisfies `LimbsBounded ell d x`. -/
private theorem kron_bounded_of_div_zero {ell d k x : Nat} {splits : List Nat}
    (hell : 2 ≤ ell) (hellK : ell ≤ KBase) (hd20 : d < 2 ^ 20) (hdk : d ≤ 8 * 2 ^ k)
    (hsp : IsSplitChain KBase8 k splits)
    (hmod : modLimbs8 ell splits x = x) (hdiv0 : x / fastPow KBase d = 0) :
    LimbsBounded ell d x := by
  have hell0 : 0 < ell := Nat.lt_of_lt_of_le (by decide : 0 < 2) hell
  rw [fastPow_eq hd20] at hdiv0
  have hlt : x < KBase ^ d := by
    have hdm := Nat.div_add_mod x (KBase ^ d)
    rw [hdiv0, Nat.mul_zero, Nat.zero_add] at hdm
    rw [← hdm]; exact Nat.mod_lt x (Nat.pow_pos KBase_pos)
  have ⟨hbd, _⟩ := modLimbs8_sound hell0 hellK hdk hsp hlt
  rw [hmod] at hbd; exact hbd

private theorem nSum_bound_l : ∀ (n bound : Nat) (f : Nat → Nat),
    (∀ i, i < n → f i ≤ bound) → nSum n f ≤ n * bound
  | 0, _, _, _ => by rw [Nat.zero_mul]; exact Nat.le_refl 0
  | n + 1, bound, f, h => by
    dsimp only [nSum]
    rw [Nat.succ_mul]
    exact Nat.add_le_add (nSum_bound_l n bound f (fun i hi => h i (Nat.lt_succ_of_lt hi))) (h n (Nat.lt_succ_self n))

private theorem mul_lt_mul_of_lt_lt {a b c d : Nat} (h1 : a < c) (h2 : b < d) : a * b < c * d := by
  cases b with
  | zero => rw [Nat.mul_zero]; exact Nat.mul_pos (Nat.lt_of_le_of_lt (Nat.zero_le a) h1) h2
  | succ b' => exact Nat.mul_lt_mul_of_lt_of_le' h1 (Nat.le_of_lt h2) (Nat.succ_pos b')

private theorem limb_mul_bound_l {ell n1 n2 a b : Nat}
    (ha : LimbsBounded ell n1 a) (hb : LimbsBounded ell n2 b) (j : Nat) :
    nSum (j + 1) (fun i => limb a i * limb b (j - i)) ≤ n1 * (ell * ell) := by
  have haux : ∀ m : Nat, nSum m (fun i => limb a i * limb b (j - i)) ≤ n1 * (ell * ell) := fun m => by
    cases Nat.lt_or_ge n1 m with
    | inr hle =>
      have h1 := nSum_bound_l m (ell * ell) (fun i => limb a i * limb b (j - i)) (fun i hi => by
        have hai : limb a i < ell := ha.2 i (Nat.lt_of_lt_of_le hi hle)
        have hbi : limb b (j - i) ≤ ell := by
          cases Nat.lt_or_ge (j - i) n2 with
          | inl hlt => exact Nat.le_of_lt (hb.2 _ hlt)
          | inr hge => rw [limb_ge_zero hb.1 hge]; exact Nat.zero_le ell
        exact Nat.mul_le_mul (Nat.le_of_lt hai) hbi)
      exact Nat.le_trans h1 (Nat.mul_le_mul_right _ hle)
    | inl hgt =>
      have hsplit : ∀ k : Nat, nSum (n1 + k) (fun i => limb a i * limb b (j - i)) =
                               nSum n1 (fun i => limb a i * limb b (j - i)) := fun k => by
        induction k with
        | zero => rfl
        | succ k' ihk =>
          change nSum (n1 + k') _ + limb a (n1 + k') * limb b (j - (n1 + k')) = _
          rw [ihk, limb_ge_zero ha.1 (Nat.le_add_right n1 k'), Nat.zero_mul, Nat.add_zero]
      have hm_eq : m = n1 + (m - n1) := (Nat.add_sub_of_le (Nat.le_of_lt hgt)).symm
      rw [hm_eq, hsplit]
      exact nSum_bound_l n1 (ell * ell) _ (fun i hi => by
        have hai : limb a i < ell := ha.2 i hi
        have hbi : limb b (j - i) ≤ ell := by
          cases Nat.lt_or_ge (j - i) n2 with
          | inl hlt => exact Nat.le_of_lt (hb.2 _ hlt)
          | inr hge => rw [limb_ge_zero hb.1 hge]; exact Nat.zero_le ell
        exact Nat.mul_le_mul (Nat.le_of_lt hai) hbi)
  exact haux (j + 1)

private theorem nSum_mod_congr_l (ell : Nat) : ∀ (n : Nat) (f g : Nat → Nat),
    (∀ i, i < n → f i % ell = g i % ell) → nSum n f % ell = nSum n g % ell
  | 0, _, _, _ => rfl
  | n + 1, f, g, h => by
    dsimp only [nSum]
    rw [Nat.add_mod, nSum_mod_congr_l ell n f g (fun i hi => h i (Nat.lt_succ_of_lt hi)),
        h n (Nat.lt_succ_self n), ← Nat.add_mod]

/-- **THEOREM 2.9 (Plain Kronecker Polynomial Multiplication Soundness):**
    Proves that `modLimbs8 ell splits (a * b) = c` faithfully computes `pmMul ell (kronToPM ell n1 a) (kronToPM ell n2 b)`
    with zero limb carries! -/
private theorem kronMulPlain_sound {ell n1 n2 k a b c : Nat} {splits : List Nat}
    (hell : 2 ≤ ell) (hellK : ell ≤ KBase)
    (hsp : IsSplitChain KBase8 k splits)
    (ha : LimbsBounded ell n1 a) (hb : LimbsBounded ell n2 b)
    (hnc : n1 * (ell * ell) < KBase) (hsumk : n1 + n2 ≤ 8 * 2 ^ k)
    (hres : modLimbs8 ell splits (a * b) = c) :
    LimbsBounded ell (n1 + n2) c ∧
    kronToPM ell (n1 + n2) c = pmMul ell (kronToPM ell n1 a) (kronToPM ell n2 b) := by
  have hell0 : 0 < ell := Nat.lt_of_lt_of_le (by decide : 0 < 2) hell
  have hab_lt : a * b < KBase ^ (n1 + n2) := by
    rw [Nat.pow_add]; exact mul_lt_mul_of_lt_lt ha.1 hb.1
  have hlimbs : ∀ j, limb (a * b) j = nSum (j + 1) (fun i => limb a i * limb b (j - i)) :=
    limb_mul_no_carry n1 a b ha.1 (fun j => Nat.lt_of_le_of_lt (limb_mul_bound_l ha hb j) hnc)
  have ⟨hcbd, hcpm⟩ := modLimbs8_sound hell0 hellK hsumk hsp hab_lt
  rw [hres] at hcbd hcpm
  refine ⟨hcbd, hcpm.trans (pmEq_of_trim_coeff (pmTrim_kronToPM ell _ _) (pmTrim_pmMul ell _ _) (fun j => ?_))⟩
  rw [pmCoeff_kronToPM_l, pmCoeff_pmMul]
  cases Nat.lt_or_ge j (n1 + n2) with
  | inl hlt =>
    rw [ite_pos_l hlt, hlimbs j, Nat.mod_mod, Nat.mod_mod]
    refine nSum_mod_congr_l ell (j + 1) _ _ (fun i _ => ?_)
    rw [pmCoeff_kronToPM_l, pmCoeff_kronToPM_l]
    have ha_c : (if i < n1 then limb a i % ell else 0) = limb a i % ell := by
      cases Nat.lt_or_ge i n1 with
      | inl hi => rw [ite_pos_l hi]
      | inr hi => rw [ite_neg_l (Nat.not_lt_of_ge hi), limb_ge_zero ha.1 hi, Nat.zero_mod]
    have hb_c : (if j - i < n2 then limb b (j - i) % ell else 0) = limb b (j - i) % ell := by
      cases Nat.lt_or_ge (j - i) n2 with
      | inl hi => rw [ite_pos_l hi]
      | inr hi => rw [ite_neg_l (Nat.not_lt_of_ge hi), limb_ge_zero hb.1 hi, Nat.zero_mod]
    rw [ha_c, hb_c, ← Nat.mul_mod]
  | inr hge =>
    rw [ite_neg_l (Nat.not_lt_of_ge hge), Nat.zero_mod, Nat.mod_mod]
    symm
    have hz : nSum (j + 1) (fun i => pmCoeff (kronToPM ell n1 a) i * pmCoeff (kronToPM ell n2 b) (j - i)) = 0 := by
      refine nSum_zero_l (j + 1) _ (fun i _ => ?_)
      rw [pmCoeff_kronToPM_l, pmCoeff_kronToPM_l]
      cases Nat.lt_or_ge i n1 with
      | inr hi => rw [ite_neg_l (Nat.not_lt_of_ge hi), Nat.zero_mul]
      | inl hi =>
        have hj_ge : n2 ≤ j - i := by
          have h1 : i + n2 ≤ j := Nat.le_trans (Nat.add_le_add_right (Nat.le_of_lt hi) n2) hge
          have h2 := Nat.sub_le_sub_right h1 i
          rw [Nat.add_sub_cancel_left] at h2; exact h2
        rw [ite_neg_l (Nat.not_lt_of_ge hj_ge), Nat.mul_zero]
    rw [hz, Nat.zero_mod]

/-- **THEOREM 2.10 (`Q * h + t = A` Kronecker Quotient Check Soundness):**
    Proves that `modLimbs8 ell splits (Q * h + KBase) = A` (with `A < KBase^p`, `p ≤ n1 + n2`)
    certifies `pmAdd ell (pmMul ell (kronToPM ell n1 Q) (kronToPM ell n2 h)) pmT = kronToPM ell p A`! -/
private theorem kronAddKBase_mul_sound {p ell n1 n2 k Q h A : Nat} {splits : List Nat}
    (hell : 2 ≤ ell) (hellK : ell ≤ KBase)
    (hsp : IsSplitChain KBase8 k splits)
    (hQ : LimbsBounded ell n1 Q) (hh : LimbsBounded ell n2 h)
    (hnc : n1 * (ell * ell) + 1 < KBase) (h2le : 2 ≤ n1 + n2)
    (hp_le : p ≤ n1 + n2) (hsumk : n1 + n2 ≤ 8 * 2 ^ k)
    (hA_lt : A < KBase ^ p)
    (hres : modLimbs8 ell splits (Q * h + KBase) = A) :
    pmAdd ell (pmMul ell (kronToPM ell n1 Q) (kronToPM ell n2 h)) pmT = kronToPM ell p A := by
  have hell0 : 0 < ell := Nat.lt_of_lt_of_le (by decide : 0 < 2) hell
  have hnc_mul : n1 * (ell * ell) < KBase := Nat.lt_trans (Nat.lt_succ_self _) hnc
  have hQh_limbs : ∀ j, limb (Q * h) j = nSum (j + 1) (fun i => limb Q i * limb h (j - i)) :=
    limb_mul_no_carry n1 Q h hQ.1 (fun j => Nat.lt_of_le_of_lt (limb_mul_bound_l hQ hh j) hnc_mul)
  have hKB_limb : ∀ j, limb KBase j = if j = 1 then 1 else 0 := fun j => by
    cases j with
    | zero => unfold limb; rw [Nat.pow_zero, Nat.div_one, Nat.mod_self]; rfl
    | succ j' =>
      cases j' with
      | zero => unfold limb; rw [Nat.pow_one, Nat.div_self KBase_pos, Nat.mod_eq_of_lt KBase_ge2]; rfl
      | succ j'' =>
        rw [ite_neg_l (fun e => Nat.succ_ne_zero j'' (Nat.succ.inj e))]
        have hlt : KBase < KBase ^ (j'' + 2) := by
          have hpow_ge : 2 ≤ KBase ^ (j'' + 1) := Nat.le_trans KBase_ge2 (Nat.le_self_pow (Nat.succ_ne_zero j'') KBase)
          have h2 : KBase * 1 < KBase * KBase ^ (j'' + 1) := Nat.mul_lt_mul_of_pos_left hpow_ge KBase_pos
          rw [Nat.mul_one, Nat.mul_comm] at h2
          exact h2
        unfold limb; rw [Nat.div_eq_of_lt hlt, Nat.zero_mod]
  have hadd_limb : ∀ j, limb (Q * h + KBase) j = limb (Q * h) j + limb KBase j := fun j =>
    limb_add_no_carry j (Q * h) KBase (fun i _ => by
      have h1 : limb (Q * h) i ≤ n1 * (ell * ell) := by rw [hQh_limbs i]; exact limb_mul_bound_l hQ hh i
      have h2 : limb KBase i ≤ 1 := by
        rw [hKB_limb i]
        by_cases hi1 : i = 1
        · rw [ite_pos_l hi1]; exact Nat.le_refl 1
        · rw [ite_neg_l hi1]; exact Nat.zero_le 1
      exact Nat.lt_of_le_of_lt (Nat.add_le_add h1 h2) hnc)
  have hQh_lt : Q * h < KBase ^ (n1 + n2) := by
    rw [Nat.pow_add]; exact mul_lt_mul_of_lt_lt hQ.1 hh.1
  have htot_lt : Q * h + KBase < KBase ^ (n1 + n2) :=
    limb_eq_lt_pow (n1 + n2) (Q * h + KBase) (fun j hj => by
      rw [hadd_limb j, limb_ge_zero hQh_lt hj, hKB_limb j,
          ite_neg_l (Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide : 1 < 2) (Nat.le_trans h2le hj)))])
  have ⟨_, hApm⟩ := modLimbs8_sound hell0 hellK hsumk hsp htot_lt
  rw [hres, kronToPM_enlarge hp_le hA_lt] at hApm
  rw [hApm]
  refine pmEq_of_trim_coeff (pmTrim_pmAdd ell _ _) (pmTrim_kronToPM ell _ _) (fun j => ?_)
  rw [pmCoeff_pmAdd, pmCoeff_pmMul, pmCoeff_kronToPM_l]
  have ht_c : pmCoeff pmT j = if j = 1 then 1 else 0 := by
    cases j with | zero => rfl | succ j' => cases j' with | zero => rfl | succ j'' =>
      rw [ite_neg_l (fun e => Nat.succ_ne_zero j'' (Nat.succ.inj e))]; rfl
  rw [ht_c]
  cases Nat.lt_or_ge j (n1 + n2) with
  | inl hlt =>
    rw [ite_pos_l hlt, hadd_limb j, hQh_limbs j, hKB_limb j, Nat.mod_mod, Nat.mod_mod]
    rw [Nat.add_mod (nSum (j + 1) _ % ell), Nat.mod_mod]
    have hsum_eq : nSum (j + 1) (fun i => pmCoeff (kronToPM ell n1 Q) i * pmCoeff (kronToPM ell n2 h) (j - i)) % ell =
                   nSum (j + 1) (fun i => limb Q i * limb h (j - i)) % ell := by
      refine nSum_mod_congr_l ell (j + 1) _ _ (fun i _ => ?_)
      rw [pmCoeff_kronToPM_l, pmCoeff_kronToPM_l]
      have hQ_c : (if i < n1 then limb Q i % ell else 0) = limb Q i % ell := by
        cases Nat.lt_or_ge i n1 with
        | inl hi => rw [ite_pos_l hi]
        | inr hi => rw [ite_neg_l (Nat.not_lt_of_ge hi), limb_ge_zero hQ.1 hi, Nat.zero_mod]
      have hh_c : (if j - i < n2 then limb h (j - i) % ell else 0) = limb h (j - i) % ell := by
        cases Nat.lt_or_ge (j - i) n2 with
        | inl hi => rw [ite_pos_l hi]
        | inr hi => rw [ite_neg_l (Nat.not_lt_of_ge hi), limb_ge_zero hh.1 hi, Nat.zero_mod]
      rw [hQ_c, hh_c, ← Nat.mul_mod]
    rw [hsum_eq, ← Nat.add_mod]
  | inr hge =>
    have hne1 : j ≠ 1 := Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide : 1 < 2) (Nat.le_trans h2le hge))
    rw [ite_neg_l (Nat.not_lt_of_ge hge), ite_neg_l hne1, Nat.add_zero, Nat.zero_mod, Nat.mod_mod]
    have hz : nSum (j + 1) (fun i => pmCoeff (kronToPM ell n1 Q) i * pmCoeff (kronToPM ell n2 h) (j - i)) = 0 := by
      refine nSum_zero_l (j + 1) _ (fun i _ => ?_)
      rw [pmCoeff_kronToPM_l, pmCoeff_kronToPM_l]
      cases Nat.lt_or_ge i n1 with
      | inr hi => rw [ite_neg_l (Nat.not_lt_of_ge hi), Nat.zero_mul]
      | inl hi =>
        have hj_ge : n2 ≤ j - i := by
          have h1 : i + n2 ≤ j := Nat.le_trans (Nat.add_le_add_right (Nat.le_of_lt hi) n2) hge
          have h2 := Nat.sub_le_sub_right h1 i
          rw [Nat.add_sub_cancel_left] at h2; exact h2
        rw [ite_neg_l (Nat.not_lt_of_ge hj_ge), Nat.mul_zero]
    rw [hz, Nat.zero_mod, Nat.zero_mod]

/-! ### Reusable 4-Factor Dedekind Certificate Assembler -/

private theorem pmDvd_of_mul_eq {ell : Nat} (hell : 2 ≤ ell) {A B F : PolyMod}
    (hAmon : pmIsMonic ell A) (hAd1 : 1 ≤ pmDeg A) (heq : pmMul ell A B = F) :
    pmDvd ell A F := by
  rw [pmDvd_iff_exists_mul hell hAmon hAd1]
  refine ⟨B, ?_⟩
  rw [pmMul_comm, heq, ← heq, pmTrim_pmMul]

private theorem no_root_of_dvd_except {p ell r : Nat} {h : PolyMod}
    (hell : 2 ≤ ell) (hh_mon : pmIsMonic ell h) (hh_d1 : 1 ≤ pmDeg h)
    (hh_dvd : pmDvd ell h (trinomPM p ell))
    (hOther : ∀ a : Nat, a < ell → a ≠ r → pmEvalNat ell (trinomPM p ell) a ≠ 0)
    (hAtR : pmEvalNat ell h r ≠ 0) :
    ∀ a : Nat, a < ell → pmEvalNat ell h a ≠ 0 := by
  have hell0 : 0 < ell := Nat.lt_of_lt_of_le (by decide : 0 < 2) hell
  obtain ⟨Q, hQ⟩ := (pmDvd_iff_exists_mul hell hh_mon hh_d1).mp hh_dvd
  intro a ha hz
  by_cases har : a = r
  · rw [har] at hz; exact hAtR hz
  · have htr0 : pmEvalNat ell (trinomPM p ell) a = 0 := by
      have h1 := congrArg (fun P => pmEvalNat ell P a) hQ
      rw [pmEvalNat_mul hell0, pmEvalNat_trim hell0, hz, Nat.mul_zero, Nat.zero_mod] at h1
      exact h1.symm
    exact hOther a ha har htr0

private theorem no_root_of_dvd_all {p ell : Nat} {h : PolyMod}
    (hell : 2 ≤ ell) (hh_mon : pmIsMonic ell h) (hh_d1 : 1 ≤ pmDeg h)
    (hh_dvd : pmDvd ell h (trinomPM p ell))
    (hAll : ∀ a : Nat, a < ell → pmEvalNat ell (trinomPM p ell) a ≠ 0) :
    ∀ a : Nat, a < ell → pmEvalNat ell h a ≠ 0 := by
  have hell0 : 0 < ell := Nat.lt_of_lt_of_le (by decide : 0 < 2) hell
  obtain ⟨Q, hQ⟩ := (pmDvd_iff_exists_mul hell hh_mon hh_d1).mp hh_dvd
  intro a ha hz
  have htr0 : pmEvalNat ell (trinomPM p ell) a = 0 := by
    have h1 := congrArg (fun P => pmEvalNat ell P a) hQ
    rw [pmEvalNat_mul hell0, pmEvalNat_trim hell0, hz, Nat.mul_zero, Nat.zero_mod] at h1
    exact h1.symm
  exact hAll a ha htr0

private theorem vecZToList_length_l : ∀ {d : Nat} (v : VecZ d), (vecZToList v).length = d
  | 0, .nil => rfl
  | _ + 1, .cons _ as => congrArg Nat.succ (vecZToList_length_l as)

private theorem zPolyCoeff_append_one : ∀ (xs : List Int),
    zPolyCoeff (xs ++ [1]) xs.length = 1
  | [] => rfl
  | _ :: tl => zPolyCoeff_append_one tl

private theorem monicZPoly_deg_and_monic {d : Nat} (v : VecZ d) :
    zPolyIsMonic (monicZPoly v) ∧ (monicZPoly v).length = d + 1 := by
  have hlen : (monicZPoly v).length = d + 1 := by
    unfold monicZPoly
    rw [List.length_append, vecZToList_length_l v]; rfl
  refine ⟨⟨by rw [hlen]; exact Nat.succ_pos d, ?_⟩, hlen⟩
  rw [hlen, Nat.add_sub_cancel]
  unfold monicZPoly
  have h := zPolyCoeff_append_one (vecZToList v)
  rw [vecZToList_length_l v] at h
  exact h

private theorem build_four_factor_dedekind_cert {p q ell : Nat} {g2 o0 o1 o2 : PolyMod}
    (hp : IsPrimeNat p) (hp3 : 3 ≤ p) (hq : IsPrimeNat q) (hell : IsPrimeNat ell)
    (hirr_q : fpIsIrred q (pmOfPoly q (monicZPoly (ntruPrimeVecZ p hp3))))
    (hprod : pmMul ell (pmMul ell (pmMul ell o0 o1) g2) o2 = trinomPM p ell)
    (hg2_irred : fpIsIrred ell g2) (hg2_deg : pmDeg g2 = 2)
    (ho0_irred : fpIsIrred ell o0) (ho0_odd : pmDeg o0 % 2 = 1)
    (ho1_irred : fpIsIrred ell o1) (ho1_odd : pmDeg o1 % 2 = 1)
    (ho2_irred : fpIsIrred ell o2) (ho2_odd : pmDeg o2 % 2 = 1)
    (hd_sum : 2 + (pmDeg o0 + (pmDeg o1 + (pmDeg o2 + 0))) = p)
    (hne_g2_o0 : pmDeg g2 ≠ pmDeg o0) (hne_g2_o1 : pmDeg g2 ≠ pmDeg o1) (hne_g2_o2 : pmDeg g2 ≠ pmDeg o2)
    (hne_o0_o1 : pmDeg o0 ≠ pmDeg o1) (hne_o0_o2 : pmDeg o0 ≠ pmDeg o2) (hne_o1_o2 : pmDeg o1 ≠ pmDeg o2) :
    DedekindOddSplitCertificate p (monicZPoly (ntruPrimeVecZ p hp3)) q ell g2 [o0, o1, o2] := by
  have ⟨hmon_F, hdeg_F⟩ := monicZPoly_deg_and_monic (ntruPrimeVecZ p hp3)
  have hprod_list : pmProdList ell [g2, o0, o1, o2] = pmOfPoly ell (monicZPoly (ntruPrimeVecZ p hp3)) := by
    rw [trinomPM_eq_ntruPrime hp3 hell.1, ← hprod]
    dsimp only [pmProdList]
    rw [pmMul_one_right, ho2_irred.2.1.1]
    -- `g2 * (o0 * (o1 * o2)) = ((o0 * o1) * g2) * o2`
    rw [pmMul_comm ell (pmMul ell o0 o1) g2, pmMul_assoc, pmMul_assoc]
  have hodd_irred : ∀ f, f ∈ [o0, o1, o2] → fpIsIrred ell f := fun f hf => by
    cases hf with
    | head => exact ho0_irred
    | tail _ hf1 =>
      cases hf1 with
      | head => exact ho1_irred
      | tail _ hf2 =>
        cases hf2 with
        | head => exact ho2_irred
        | tail _ hf3 => cases hf3
  have hodd_degs : ∀ f, f ∈ [o0, o1, o2] → pmDeg f % 2 = 1 := fun f hf => by
    cases hf with
    | head => exact ho0_odd
    | tail _ hf1 =>
      cases hf1 with
      | head => exact ho1_odd
      | tail _ hf2 =>
        cases hf2 with
        | head => exact ho2_odd
        | tail _ hf3 => cases hf3
  have hall_irred : ∀ f, f ∈ [g2, o0, o1, o2] → fpIsIrred ell f := fun f hf => by
    cases hf with
    | head => exact hg2_irred
    | tail _ hf' => exact hodd_irred f hf'
  have hpw : ListPairwiseNe [g2, o0, o1, o2] := by
    refine ⟨fun y hy heq => ?_, fun y hy heq => ?_, fun y hy heq => ?_, ⟨(fun _ hy => by cases hy), trivial⟩⟩
    · cases hy with
      | head => exact hne_g2_o0 (congrArg pmDeg heq)
      | tail _ hy1 =>
        cases hy1 with
        | head => exact hne_g2_o1 (congrArg pmDeg heq)
        | tail _ hy2 =>
          cases hy2 with
          | head => exact hne_g2_o2 (congrArg pmDeg heq)
          | tail _ hy3 => cases hy3
    · cases hy with
      | head => exact hne_o0_o1 (congrArg pmDeg heq)
      | tail _ hy1 =>
        cases hy1 with
        | head => exact hne_o0_o2 (congrArg pmDeg heq)
        | tail _ hy2 => cases hy2
    · cases hy with
      | head => exact hne_o1_o2 (congrArg pmDeg heq)
      | tail _ hy1 => cases hy1
  have hsqf : ∀ P : PolyMod, fpIsIrred ell P →
      ¬ pmDvd ell (pmMul ell P P) (pmOfPoly ell (monicZPoly (ntruPrimeVecZ p hp3))) := fun P hP => by
    rw [← hprod_list]
    exact square_free_of_distinct_irred_prod [g2, o0, o1, o2] hall_irred hpw P hP
  exact ⟨hp, hp3, hq, hell, hmon_F, hdeg_F, hirr_q,
    fun A B hA hB hM => int_monic_irred_of_fpIsIrred hirr_q A B hA hB hM,
    no_intermediate_subfield_degree_of_prime hp,
    hprod_list, hg2_irred, hg2_deg, hodd_irred, hodd_degs,
    by dsimp only [pmDegSum]; rw [hg2_deg]; exact hd_sum,
    hpw, hsqf,
    fun H σ τ hσ hτ hC a b hab hτa hτb hodd =>
      perm_pcycle_and_two_odd_cycles_generate_Sp hp H σ τ hσ hτ hC a b hab hτa hτb hodd,
    Sp_nonabelian hp3,
    fun σ hN => Sp_point_stabilizer_self_normalizing hp3 σ hN⟩

/-! ============================================================================
## SECTION 3 — DEDEKIND `S_p` CERTIFICATES FOR FOUR NIST ROUND 3 RINGS
##             (`sntrup653`, `sntrup761`, `sntrup857`, `sntrup1277`;
##              `sntrup953` and `sntrup1013` are not included here)
============================================================================ -/

private def sp7 : List Nat := buildSplitPows 7 KBase8 []
private def sp8 : List Nat := buildSplitPows 8 KBase8 []
private def pSplits10 : List Nat := buildSplitPows 10 PBase []
private def kSplits10 : List Nat := buildSplitPows 10 KBase []
private def pSplits11 : List Nat := buildSplitPows 11 PBase []
private def kSplits11 : List Nat := buildSplitPows 11 KBase []


/-! ### Dedekind `S_653` Splitting Witness for `sp653` (`ell = 2543`, degrees `[2, 1, 3, 647]`) -/

private def sp653_bp : Nat := fastPow KBase 653
private def sp653_g2 : Nat := unpackTree pSplits10 kSplits10 0x1099e0215
private def sp653_o0 : Nat := unpackTree pSplits10 kSplits10 0x1015d
private def sp653_o1 : Nat := unpackTree pSplits10 kSplits10 0x106d8027901f0
private def sp653_o2 : Nat := unpackTree pSplits10 kSplits10 0x1020b05c50507025306c107de00e702c7039b0990040e09c1019403bb04bb08b6052e03f7041d03020749063708ab0952087506e900960641025c003601a708de02dd0084004e077d04f5003a05bf00b0053d035e0663093001fd036c02d3069602780299023404080841017201e10868099b0086094802cd041c072c0307083c0756054404040311017c021907d6082708ea02bc01cc047a082701f206ab0164074a08ee0500073700a1066007ab08ef03dc0271061c02a5016906d5088b09b2018902de040f0345069904e005be086609ee0009014e06410112019d05d9062b0196091800fe048900a903e0027109c0093808f3050c01d104f3048901ff036202d6027c03de08b40015062e07d8023f04a104e9061301a4056504890362062102050495080101ee094f0314013b092c07f2068a039e07d8040a0909042604e3070d027003f809d60166018d07a200ae09b805b609cb03680828098905210173006d013202f902f106700393013709c20807037c05fc08f505e807180017027c048100ea04a508bb050600ff076e044705450993098600380943055308da051608b0007403e008c300a4010602ea048707b8043f00ce085e01e9096001c5020401c8007e04fa0599099d03e807900250001400050950014c04b706c00835004f06010287045a08a0022e07460848022f075003d704f90686032308110956054b0776076b04520673051008f007a107ca083f0746056706d5014902c400f60866014a015c050105fc050a006a05ea0704031600540184047802ca07a6082a01580404078e06aa065207b203d40657002602bb07390883045406c802dd04c7065c02a90843051907c9003d006f06ee007a0530021301e20407099003eb00b5022607b705f304ce00770315032b09e0000401ee03a0066901e40565072f07ce038608a004c5096b07e60400091805e102fa03aa076e06b6007f097d06c409e20968085a09d703c8011a097c0532001c02bc0934077b04f309730932021c00b5043401720226031a062c043503be007301be08cb084b062f004005c002450250034606d20543062c05140593048d05a4052309b800fa014a04070822058e056b044b022705e1086f073b064c029f0837056404ae03500535095500b6055005fc035106c4060305d90917055f052e010406da01c30168091f010c080609e009c5045d014e076b09d90832022901db0889008901d30690062e09b9067b009d03ff0895084e0115008105980343000a08f40969032309220859012d050e011304bb01c802c40229028f023303270438072c04a7080b00d1066c05b909a802ab030d0250022003c9050404c8055802e401e304b0018f09ce08d007c807da06c3041f04b2011802b3087c010b02e2046d07c906b6081808c900e5016a026a0060026904b80189019d094405110841042f05f2009c00d706bc008e07f4068301bc07300277045603a003bb0682055a0960069e042208a40728007f04ae008f044a072701a10605068a080c067f070b078808410870091e07dd05170111087e06c10292059709e104fd08d108dc077c076e06f4040905d702f6033d044c063f018702e504b2047709ce049207a906d101af05b706c7019609340784069b016a00a703000043035b0362097f087d018405d506040263051f08cc040807f8035e0560016501ac00cc012a09d8019b04ad066204d104d004a5020507a9027f085a01e902aa06df074509d7021f015c0571000904cf024809df07e0087b06690791017603f8070a076c033b00a0083d08b3087e05f8
private def sp653_p01 : Nat := unpackTree pSplits10 kSplits10 0x1083506e100ac00b4
private def sp653_p012 : Nat := unpackTree pSplits10 kSplits10 0x107e409be035406d803260739
private def sp653_f1 : Nat := unpackTree pSplits10 kSplits10 0x100030003000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def sp653_f2 : Nat := unpackTree pSplits10 kSplits10 0x7110238060701e101060957034907b203c1067d08dc04e1011001df0529001e0334050001a30795010903d307cd08fd062b0417024c083b04d30031042e02d603b008cc09ae02f201a6090107a8035a08f605f60141005d0643005c097900f005b5059201a7012307230527037a05be00650168011c031605dc0857069801aa05280771075f00fe00a2019307cc094b04320237007f0026021700cd048605a2007e08d6015904200818085602da020b00ca0993017e0002061b07040418039a05a7046b035405e803b6015903a209050678070a09da07970943056007b0070404e0026002d8037306f7082a050f061b0382008a0463071508e60862071208a5021400a00951094e002700b30793093608aa074d083c018307fc094006e6030c043b0493086f092b09600383079202c807fc02e209e2087d06cf00ae00e902e305ef098403630453076a076606a30549063a08e308d901cd02be08c8040402050833055a0606055200a90413080f09c901e305b5051a02d7039e059502a1093a064000db075a00c002a0026900210820057900d705ed09a40307023e01ad095908c001b30799054a07b907fd02cf018600cf0061085d07f809b206c4008107870273096c0472095d076c013d08d3092708ca039101f30536054a034b072309e308e6064707ed082a01940007041f08f1061402da02540520073e0399026e085d073604b3036602830982014002f502b009c0035b03ab072c001e045f090a00fd062c0506018204cb031e072f034406f8090c00b0094a03110987084601f9083b074b09b3053909500105052607ac018c003d06d604c2098a039304b10126031c0599097e032b003603550524089a0468044d012d0967022c011d022708e2035308ec059d070502e702c4020105d0011706920125041a09d509a106760572055408a600e00129070e02060832091b01b603c20060022b023f0588076b0845063b002c05cd0441096c044b063a031c007006f704670343022201fe039f0679025a0295042301fe050605e6024b0580061a000e07db040004f90011048703fd051304f901000448003a0320022802ac091d018501900808006b028900fd02af044704bb003f028a03a0012c01a604c50695041e00b202090794098b0260007f02f608700261058c030f068605b7069f029e006809c70988074d0107049d06bf08d00304046305a20270075a018c01af0486075405e602f8040504da054a066c093d07a40348008905020847006a083e009b056e0193064501c3072405f800510489053c05e9068f09cf095e036c0246027d052505a8046c003900e50844067107ca013f064306d404a402b309a0055f089a053605a401aa09dc03ab03c606e6068105f2077d062d01b203af0197085702c4048a055d033405180644010c06c0098d034f03cd018402e7021d088600db046909660599041f07b201d6042e0718011c043c057d07fb0826057e093906ec0367034403f504af01f1027401e80419040e03e308a000c100d8034408d3048f005208c2096306bc07d602de05f1003f0080061608b8072d094c03540100044400cc099b00c207cf017902f3016e079d0764064908b409390317054d0179095f051601a1054a05ec01040451037c051a088c0241012504b9036a06af074607c80060012a06f306c5011d0576041c05c207bd076e056e012803ef08e7027b072c03090676081304cd056406f5007e0397009d003408ca069d021903a902f2057608cf08bd071b021701fe03b50763009c094f09d909a409bb0469058507dc01b504c804b30193073b050e0424
private def sp653_f4 : Nat := unpackTree pSplits10 kSplits10 0x1fb004a089202ea02e705bd025c04af02820173029b0392000e09a407b8045e038d09a806fa091f025407ef05e0099c011c05b30572088509ee043201a70726021206f7014a07a203be0567063800ac04420515001f0947093e02f1098d075e031505e704ca007f070502a8074002c8059407ed039d08a7037c050903cc0421023602ae063100e508cc069708dd08a70006085204c508b6053f065f053d0719089007160449009d09cf01b105e404840131016208520478070c07fb032e097e038a0048096700150311085709c20252047b06f0059c07520780057108380769056e023d000d097006a30641025c002104f903da08f0077a00fd0214045f0353096202fb01ca01be01b600f101bf0214097000a6042e049b02be05a407bd09d806aa03d50215027d04060462028608d100740715096f0002033a034f088e07f4050c03ad05d1069f01aa08b1004603ce0225016402b5066105cb0458038c0081023d06ee0571013205200810048100900873039c050008f707d0026a04e0041a03940727015707070674033c01ad018e03f903dc045203610316074e025609c704cf045f05a20547080e080e04bf00bf0140009504a4029f024107d8086e034d046000f106a7048602f6074d001706a606ce029c025b042a01fd074102330777025a08a7059d0130070e098d017908c3026408a002d603e9041207b705980182017f028d080705650913033101c6046c048a024b016b025c025005f9044c0482048e08d2022a01560539015e00470117072603080892012907f1034403bb016f0621086207c904820408058706780822033c048b04c1034b008e0979004308a4096f069f057609860057093d03d303b205d8081e0125056609170694031b0092093c0023087e02340943055a06bb05bc00f3045d008c032c08b0063c0150032009e501280665005e05700881035704040998072e0248020804dd001d01850161052b02db00ed063800ef004002d70533008a0803078a03a4038706ef053507ed04e9032508150828089102c80098033509cb0140084c072d021f0396074e013e05df0197046109e6087008f102fa01a107bd01390953090a074e065a085b03de06a606bf0609061f02ad04e001e004a6056e09da075906570997031905380614027f03b602060999039505fa093c077c02e40993028b035401f1047204fb099607c203280493063a05bf086c039002c90560085304c504bc008205ba04430544072107d804b0071d09b105b6094503120641011508ad08cd047108580637024502d9099907c10875083603c702e6084707ec075401c1082e015c03f300880268075305b3087e06cf07d10366035302dc009f078a086b07390179038001ae03b80276081a027d037b0679083e03f00895071401bf04f30108087007e302b7050805e708df05b809ad0325033f055e03a8033e062e08c900c206e303b302320071016f04c0014d091e036d0169012c08f40585055109cf042b095004c808130786057006f70774030c07a0097209730228007e099409c507b1040808bc02a004e70623070904be04d80927071a09e6014f04fd08e901ad013204ba00f9008b04a108f105ac07cc08e3063c007b07d700c8063f0504017100cb0609096e081f081705260156004f07a902a400ef084a03f809a8021805af0279083d008e09780111064f05e9078b030409e4063a01fa0615017b065605b506bf047906a00516034200b200d40008000a07d1036b0318030603a605050752098e069509d402de040b048f0566099d068301bb0507057c076307c0016101a905d1057a
private def sp653_f5 : Nat := unpackTree pSplits10 kSplits10 0x8b90804085009150524056c081103d50240038003040515099909c504a80606060e01090509043b07e806ad053a00c604160319006a038a000b0999031f089a0518008a08f307d303ab070a0666028102bb052406db00cf054c08fa06ba01ea056e0542076d08b40219055105d806d20140081f0037082a07410571091d0651066d0224064409e0046f05ad0952057e094c05e903f9006f01b90060093107d001fe022909e2056a009b0015098902cb08f1066008310258098707b303e8016400ab06640477013f014a00410574077001fd098f078e09250881075200a4096e040900020192087c08f403eb002800ce069207cd05b6044803f10370038a0592061202220456053a002f022f050f093e0839037d060c03e207690787008000c7063c00e708e4050c04b30539081e047f057c0926014c009709dd07e709e403b400d2063604e301340083083e04bd078307a9007a03cd009103b503d50192059f05f8041c06ee03f101b005d901b9090704630779050806d108e8070300590005054e027f0276069903c5062a07cd031a0615081007a100ec09b40379068b012404b002eb06a70836002802d4045607a402d6038b039e04c206ef0609098507ec02e20696043207eb050a066c076703e8089f02ff029202b0072d0728007203680500029604e206da094f00ee052903be03840103088403bb07750291063d095001e806ae06d600140349061a0051001105b700f7030a025a004c000e069b01ca0862026203f203d10834008d0566042204ec09690861080709ee004f020f065604a7084c06a002c204ff002b084a03fb092d044e0048087600eb02a8086b025e0730005a09c70386087d09ed026608550313056403d4042504bc081c024b00c707ea07cb06b901ac051502da089c057d06ce06ac0491057d0924016a030702e9096909a9089604f1045602e9049500fe04a109a803bc053006f8070d04b9085d055e000207ea02ee09ab058b094a0071051208b309660549043809c8071d091f068d06f20426098609990908055404b3045007c0067e065a07ed0454083108c9022305b106fe02c904bf020200fd0580096e029c02d1031402600356063c06f7029a028e03430064032502870471029708c508df00df01c8034d02f4089702d70132011708e20044054a09230694065708a702a507a803080707037d01210638073904e00739008d0226099301a7074e0870019f03e103180202052d090c040c04bb06fc0857040808c5001f057d054d052900ff08c607690336086a02cb084205c9074c03b0076008130214028506ba0649045e0374005400c603b8032e019d01ce07a000fa04dd0570079d075900f504e20231063c02e9088109de041e009101ca069903ab0528016401cf088b091f02440658010f00490124020e0194072b0657014800f603b906420728091d00ef03050174076400c9065a04ac005902510874018006a80491069f049100ac039d07fa0794006100c108530122032409ca051905a409d708f107fb061a02ea04ec063b0447083a06b70075049e02d509cc05da058a02e20974039304580650033d048b01d2091006d4065d029f0974086f00ff094a011b004400d2055804db03cc057c00e3051105e507c400ea0407036004b60627008b0887002f05fb07dd01500679011c07b506c303ba0688067700b2003a040805f6093b035702cf003208aa08c50562003009a00509046d066e0013009b09ca038003bb01330784035501b2082209bc04a4016d08fa042f01d7077201e4015905460594002c0507000902890827064507f904e50328
private def sp653_f10 : Nat := unpackTree pSplits10 kSplits10 0x24508f802c10236019006840616006005c6055d068a0067024e054b020e092d0427088e01f609eb00ac00b808ce008b0103055602440243095f0105082b00ff037701fc06ef06f20502004f0200033204ea08cf00df019c051305890076028109ea035b012207db064504f7027d089903ac0868083907c608f30943002901b1001f085c08d506ee0887004802ac062004900032099c0896009b084e0076082b02a30778095809c7068e04600862036207b80035063e07570433035302100979031e07a50890035b03f40335039a06e1091203ff02c6027b051a03ab007d06a405e705f002fb07fd071d02ee06cd07b805e809dd03e80483080602f801ff041b047a05a5044e015d098207b403e9065c05390409094306ac062501ae062a00be051e00160642074900b806ae0157000d03920774024c067806fb08090636040800b90932074809570215056b04e802a20928012101db07e9002f06c808cb06b105cb051e070103580399065f06cb0204088f027a03da0874066104ef02d005780851015e062505e7087207d9026f034c069f026406a0074e00ce0358061b034a063f08e706d1013a0608064e0813075307f903470671040002cd028b07c00668061c05fd08cb03a808b806c90317027e069f0352004502ca0726033f043a06ee03ec054709e8059002ff07fb02a503f103ed051106a904cc0158019c00d101a3024600e907d4040308e60636035600dc01f6065e034309eb06ab0500094008b1042a08ee05cf064d01230128019d03b30292070d07fe033b0065096e08dc0668014e011d016a03aa039a07ac086508ec05d00449049a096707bc01b0074700c603380215027706da003509cd071e08b8006306e8089d02d0072a049c02fa00b20306070f02c602c80812059a018e04640006011202b806ae06eb00c0080204a40863039906a002f600c101cb07c203cd080f075808560166081f06080915012705ee04ab06520971026a022f07f701030306090208e008b6058f01a400c504990562024b03c8084405a706160563070701ac00fd01170149078e05a90451038b0630025403d00122095f0095008e05f80972007402450114028f025b081605c708cc03bf03f702d108f804e9034d076a044105bc056900150260093d051a08b9016303b00761062a00b30259080c09a2078905c6015d083c099604640018087f044a085709cc06c80632014004da037f05b6003d0336070e0750066e050d0665057c016000ae0747071503b00264050705f4066c076c01b0005600d103be0592009d065804ae05d807a505bc0672009d0067013c00b7096a000301e2048607bf02d90729019403320165060e061107e2081a0852001104600558062d01fe00a108a60657005900e908ea006207e009a20414011c09eb0407096409e40303022d0096082e005806c9034809c504f9079309e401580238081a02a609cf09ec030601c2024c068203a209a1050101130521046305db065c001b086609010652054c061003f303fa077c00a804440344054407dd00710874097e001d01e50545068504b1096b08d204120874046b070f019d02d7067e06cd08e409ce09df0183075505f2098b09d5010e0997014905b103d3048e06370147037f0259093d010e08ec055102a204af09c9082e09af072d007103b0062806a5067d09d9021f005f03ae0689027a08eb08f004ca03e3017d0654018a076e009704fc041f093109b60824077401fc0927025802eb079e07cc010004f20983086302b101bc011203ce013100a2070b066d048501ce076e033d034b04680561005c024e057e
private def sp653_f20 : Nat := unpackTree pSplits10 kSplits10 0x950028e0059026309b2027d083d0198089d00c5095d02e409a50055071700060297085307c706da0861064f099804c70953009a0460028908e4076c02080598092b009503a700420552091a06e606eb08a403ff015e009e05a106cf047307cf009f05ba02d7032d094c08c8072b023c0549075702550654078c01fa0160050f07e60830028104e9077502fe001007bd049a00460624045b05bb0761026600b306ba04f6088e00d6009408ec060f07e4047b040103a4094e02fa07f002e1046f073e079309d707c501620414047c006a03ba027909db09a901eb03e30261007200b8008708690079083008eb083707c80438015d048b039004c4050c0595079e084a00c603520664015503b00055047c08a6033c04eb06bc03ad07c905a602cb06a4043b00bf03db03d401ba02ae099f07eb034e031909d5092600750417078105f70945053d0179049005d9063d06be064000e1088a09ad02f104ba07de0770092e075d07a50388003800b406b705a5042a059402f102b909de033b00b1007606c4043206fc06850821094301cd08be027601e804b30847022602a9045d066004ec023c0412043c042202120621050009a4065604f9096f01050434013705d405de09ec04ff0640055905a705ae07aa02c009b20312006a07350828026b089c06b001030881042808d20480081c099101be0950017305f805bd01d808be0442060109e007bd002501bd0837005e023806700590051b067701f1056600480686026f01a8001a080503e608a101e6085e018909ab081b073f017a01c805d607f303d70586017e00320205022c03dc00ac071e01cc01eb03a204b500cc067e00ef05e40185037a073903ce070a00f900680766049e012606a80092055a075b0551013d06790968028607c9025e025a022303d6035e036b00d90500045b0467052b083103fa082d073300070867006909120208061902b903e8062d0780028b008900fa00f6054e026707b802ee05f002a305fd00ce075b02ec01a7052f0593025303930057047b016603a6087f07ca063e07af06c108840510042e04bf0072080f03390816041506d701f8066f0073045f082701ff01c106ff04e4055d08b004b7041000c0039602d7052a06f004ba0174003f07d40960007e0924000107e301f101cd02e00579000206a306a3068f0001093a08c3020c002a08bd06390782043b05cc024007d70071071a075d074104b201b803e10937052f004e075402b700b9075d04a70002090c05c207dc0049099900d309660545098205e8000c07260006043b032600bc03ee025d0771058001d900fa088a029e088f08940487092f07e30953076e08e907210204049306ff0872013d066007a3035b02ce01d40931002305fe03c2001105e9019502fd088b001207dc01e400530361061702d802c0083d08a7019e078c093804cf038c06b5005b04ab083507db074b030904e3073a04c806cd03a409ae082d038c046e02d7026904dd01af03c2005307fe07090530043b05e50983084c06980007022a05fb076a025e0064006903d607a1023b00310178009d0206064101c2096805e50938043c053a09ce083506c906e5044b06b0058808f60899005303ca045303d2001a03650932073002cf094706cf03e905e6005705a9083c09800029094106c201b9079e021e0954040a061506c309a8024e04cd0824002c056c0585024604ff08ab013207cf0021086c02fb0951064a095405de084f080f06dc005e0216085106980729062f0290047d0828033603270483047a0618046e073f08b002e601eb006a04f9059a0371083c09ad0556
private def sp653_f40 : Nat := unpackTree pSplits10 kSplits10 0x509074d08ec057602fd01fb055c090d07ae077b080e08b001a3014b004b002201d2000c087100730778047309b1079a01760660054d076f03e30820070e03f109a80951072e05a4009403fb09a404ca07c506da00f407d50728086804a2023f02600501054c02880124052d03f504a907a00868038e07860928007f000208630371058506e8021b0797086a0340052404d606bb090c02ad00c2067203fd06c300ca0381008e05a9010d02bd018c059e069c00f705c804d9087f01530403058309e306d3034c068408ff00a40835093f04e2020e008002b507b600e4033b02fd08fb04af02e203000246095e044b09b606ec0527044c027801e7035802c3082608bb07cf060f01fb05ce00b9079207d9053609bc036000bd0543022504aa04eb04cb028b05560595017b03e905e60758057104b203da09e6095d0048038108e403c5061608080298059f03cc0582001906ef0881018d09410878017c08a909dd07bd0080079a08ae05ca02190834010502a7058a066408f105ab06bb08e707f904db05e1088204f80725051501ae014200ce0816048b09c0065f0499085002c00358037f05260834058a070105a2049a095b01f4074f07200714003e08f607ed08c204ce08fb089704e304c9046405f505e7014e041a029508e901cf01f5095006a6058d091505b900d004b40511072001d9003507ea091e051e09210344047508140936016b080d01090317099b04cc0366084b02f505780827065804e404ad00320349026f09ca0668061306c90562075b075f00a4062a02a602f307d000af0012048407a300460065045703a7026607730059076602a90560077401020208073b0668066906b80649003c013a09ec06b6041b0323084204a8051b05940265012801fa07e3055b08dc05b103c2075206e90517053103e709e5090007aa039c078307710640079a016f09ae03e1039c0808085204b6014f04990510053304f50044088309ce0017033f029207b80983047702de05b006f5099008cd00e204d308ee06e50516067c0167003c009b06cb022101d304c400de01b00860067a02fc019107a609db015e012e0906006402fd05a108c2097c05eb0442012e04bf07bc097a094302ef075c019b01cb052503670573033b02d3031f019e058f08ec023c00d8018f02370935007d018009d50929020802c1072e084000980799020403a609e705ac06fc06f5091804b905f1050901ec0105062901c30908076d054106450946044304f709be04d006c60994039b08480339093f095f05aa06f601060670000900de060406d307d106db006903a402c70294082a0240083e0580051302ab033d056403420858041608ea035107aa098401290423056b094704c0005b0615020b01af05ed0314072003fa0452090906b00025097508f804870824033400ba051d073403450432066608120495011d05e001c4038c029f045809a709410198054607eb05a503d705eb051e0064094006c5036e07e0029c06aa00dd04f6067f040b0634049505ab0404092407b706c0046005c0009009dc012a067b003206890169026d019a015e0833098f0335044808d903e8026c0694081802e704eb084303e2043603b403f407a3002e0977034706ac08b209a903e50228024b04c8030904a609df07a90865032202250378012301df014400a101f003170155092903750507098604fa07af019f053b04920170092d047209df03bb053a025b01e800b6075308f9007e092f01df001605580542066e05a2028400ce0662080902b0088e015e08e40895067b032a00b20659098a08e609180281040105e9
private def sp653_f80 : Nat := unpackTree pSplits10 kSplits10 0x906098509a9004203ca0179019d029d08ae0570068e032c009606ea02ea06710470058605f203b90940087506e503bd0386098301c1085408d101340498079a098401980453031a06d3096502fa07a601e0070d04890003049706d400220843078003b4028c05500325055706f705c500c5034100c30933060b074e0520090a01c800ef004c05d3043e08dd0892011802dd05af05b001cc005706490387073609b901310464055200f4040f051e0363007504b8038a038d090d048308bb02e7026107e5046c06b1031e094a022403a80225072e0090029002cf0734033206b002dd02df031f0538057a06e806c7075805bd0466003f08f406140836068607f70029013a0940009b02b9084807f2071f062a0868074703df04f403ec00f801b502ac020606af050b0597042d076e02730587036906ca02d40482089d06d8084907b5057e015e01fa04fe01ad049f055201f306ee05510312071603ca08240737065702a104fa01cb03b600e301cc071d06f006f6068d06ad091009ec08c6076d07df03ac018600ee02ae002b0164040c078f05be00ee05740594089b037904ca081f086406170860098401b7071109df03f309540820048f07a5064103aa09a2017c004f01ad02a607840400099b06a9085309960333097d06fc03c109a9014407f0029f03ee0067045704e0024309e603b20395021108d1074701a40353064b012b0586013b008d080700d8092f08840063048c02c502e50458010509b404450649052d07c0012d0643005d066905c105d505e704ae069207ab06b200a001c6017802610303067a039502e5082008b702ad04c60316076800d10172079708b802d306dd0553002c04640398090a015802ee09a401af031b01f705e7062d02f701b503df03e709e90714016803cf061a0909008e048e06d00150051008b006f003920554062b051a085b0189019d063506c203ad036a04200210064f02d3080c057708cb00fb09c8093506af04490512035204060393040707bc096b0906029309db09ab026d065908f900d100e309a303e9050b03b3003101d200e7019a026302ae05e306c602ca06bf045102180473049309e10919088a017505ed02c9054e03b30193014a05560818037e012f015a075a029408db00ce05a6081905c609a604f5061b02a502ab095b020d09e707ac033b0631053d02e20067097e06e4033009750723094903ff033f01510818084803cc07130719089a01a101ca06710430021506b70949080f0367055b06d60179080201cc071d09b7078800fa04fc013e0841046f032d082f093307ac067902fb0864086e0916058e06d803f40975061603be04b300cb09ea0705073c00830244058305070436061c0834003201980410038804aa04ec029007f102b20919058801a4019303200196076f053c00b808b402a405ea0769032808b1099d054c00ec02fd057602bd03b50735083d064006cc01a604700432019909e7007f04ed0177071406e607db061c0697023801cb003c0390020308d704f4021102e60282041c048a096504f604ed01e10644035509ab0760056b02e001320599065309d802f70368073f03e0089803e6003a093e054103e8089c0880026f03a8045800d60793071e051301f106eb00fa02930247023703d5077c01c505db06cf007c073e0381063f05d807fe008207b40019014c02390756059207170822095101e107b1036c08e20613049b01e304d204b2008201970089089a004f07ed08e50133073d046905e703d9087203f308b6058b009e04a4029e01c701820289026a057306dd047908ad06f7066406790552
private def sp653_f160 : Nat := unpackTree pSplits10 kSplits10 0x7ef05fa07120274077a033607710338090709e904ac063407680841085c08ae09310571047e018900e4027706d4092a0030058505b6027a032c051d04e7050f087e049a02ac062d035e075b01ab075c08de07e701f9028609c4048f01f6072f098606ac06c4066a0064098e072c0358020504e907010216055409bc05fd00ea0629062c092104180022035f02d7037a0090030602df07ac099e008c04a7031c008703e806e50474063801d40788015301d507d4062909930646098e071803a004a1062200f9010c08690708071901e703af06b60673027a064000c600fc05e80555013d051d08b8049c07ae071f098e039809ae024101cf053009d50413061c01ce049702d805e002fc027502fd05b8060707b30713091e046e012b068f02d805b904c606ef06ad02d409120024047808f60352000e059300cf01df087d0208095902af097a0655058d095a00f7015400e000f904ff08e606ea085808eb08e2075e050c083c05c501e5017f099606e500eb02d107e7063903e109440215066502af00b300dd022e029d008908860823027007d8010d080d010b07db064d06c102be03ef00e102b20593011502ce02250783036303e407bd092601c003b708b107e3095f010c00d4064c04bc09de040f04da04a5037906940972062b05b203b5084708b205e50553071507ef039c0804049f041b04570771007705600730010a012107de03fe07c4015202b30425080f09b3055202fc008d07550119026c009b057703d407b5077e0467057309d703a70255004902b0085404bf037d08a70801078706bb02e0092401240889014602d203a503b802f7056d0714063906c70212042d031506c407bf05c6001a013f08110259005f01d2060c013c003f02fa0070069305dc048902c109de00da018106550811096703b00507031903b704fd035d01a502a90372012a00ad0786076a099b037107ea003a00b601960085031407bc01e90704034b07940894072604aa009b06080507030d02c409d408ef09e7077a0957041905a307ed051d02f904eb004e0617081e03e8056504560861008e0820055e0832079a02d205e606b501f10230033d0079019b089608c90889034c04fc056a079408ae02ee07c103d809a002a8023402d501ba064908ab05070878057509bd004f0308086d077700bf08eb02d900e00850089308e703f7033709920258043f0129014f057e05f7051b06e005aa05d503bc02e6098d028701e3014c00c0099f023602bc090a004801a309c604e70801038f090c03f207910313015807ae02490038003707d0030003850747093b04bb0883054204ae069e0605064b087c06bd051202c00947046207830964030c067902f3033808f604920360056109be073601e8099702c500d7082302d307d6091804e2000b03a207a606fa06a307d405bb0564075b089c00070320011103ee0862035902fe033e0071004e00a909b8007f005d072103c20154071b062306c9084d024b099f051301ef07b6065500da032b097f05fb0365088f06a2044b081200a709b502c9034002360593000400c4077e047a05d3091d07c60825079507970689029509bb08c508f5059d095609150279018704b6011f07c803ef082c02770641072d058b022901bf00ab03f104390254094a04e8060703c107c400d9063200870553057d058f00710763015d012e0436095201ec05bc046d00ae08170368052208b50947084404ae04c701fd091d009d009f02f501d2072d005a03c102ec0318018708ba086700e5035a048d02f3012b06d109aa081a05b60352015f013d02cc090d039f00c50430
private def sp653_f161 : Nat := unpackTree pSplits10 kSplits10 0x9e0591007505370543056605a2097c00cb045808dc00b70562021703b80098072b0908039907610624088203c30523020a049003ea063609ea008c00f20954031c033d0067029800b602f20532003500d306480327075e0571070b048600b7072a0562026f074b09e4097503b30749008c07970611094907f504a0014209c7080702d109e70020047d082309ba00c204d904c909bc037c07db002a078b0072069809e304740607009105d80333030101f609d5081c03d60278068f02d405b608bb08c103c403a208920500062806ce055605e9090902c101d1062d09300722066c015a043302ea09da052e084002ab096108f30615013c025b0390010e00f800ea029a07d003b508b8041b082508f8077c08e806ff08e601b7038f03b1092d063b01c902150920018100dc023d048d042d019700f608be00ac0318092802cd019d08d0011e02b309b706df04650771086c039f0514069800da06f5007505d609330727010a032f03620127052501430256068a09d3019909bd06480930096108d2043308420987033b0793017306fc077907e106dc06f2018503e40473059902b4081008ed04c7049c06d101b8039504e900a1052205b402550660088e041a0282029b06b6001100c30203042c03610030089e03c3042108fc08b2011f048d0468081000d2011d05ad00b600e605a8041f085109b5012a005f03e004b00432054e039206cc005a068e05f00236070502a6088509a1098f00b80772016707be08cb067e08e1002b01ac0835081b00a507b405d3078e08d107dd084304b4066f09c0068c01fc043807f8071700d8090b018203aa020304c8089502e3004806ac02ee06e50612087c08bd02dc0954051a00f30700035900be09a30615089008c400530503046e08530687072b007308d1063904a201d003e205060878055e055103ad083a095703dc06540211037c0452073303ef0624055d094703c207da04c80701070103ef015709a1061c09a30902058b08ad066c08ca03fb044508ea0233066e0315078a0927015403a7021b0546055409a0020b05ba034d0178042e043a0717041100330980023208d4067805fb039d056a064202690809089b05270207026f044101ab06cb07f2057407fd037c00f0036804bd04e50158043509c3098d011a009008fa02ea008303ac08e6039403a8087e051a068005ef00e70520065007fd0725021e062a023b00360330025d06aa01f5050900a708a104e90509026100ce056502fa040505b7071c03af078e07e7066404980837061c079806db06fe086905a40319054b0822022703d402e705d600490241064a03db07c906c808fb081c01ad048c09a80199070503d508ee013c020c010a07e405a9040a065b025e048b05cc03fa03ed053703fa05c500d508ba0004060d07ff03e6082203ec037a06dc092b014c032e05ac074d04a50748016b02c8011408b9016606400201032006810676008c0142032a017b00c5099c03700313001e08e802f5037907e1008b02080370065a0168047b0393028307ce00cb055a020f094c00cd018401f0003201c003a0015808e80070064a06b104da01d1065b0525091306e800c900140023010701f704d309ca078c052606db09ae05a8049701ae07990132013e07b3055f058b062c0903091a05a803fd01c002b209d9073f06cb011307c2081906ca00f40989098707dd0548053f047e0023092e0287055207b6009b02b6068c0810038406c9066503ec07a4088401e8066908ef0430082405d5052d08ff047609a6066f013806f2052f01bf067d034f0813044f047206330034052f0092
private def sp653_f322 : Nat := unpackTree pSplits10 kSplits10 0x60e04680085035d0422014403d80767092406db063e051b03240954047a0919016e04af03bb027f05cc096901cd0918090402b1013301bf065303c2028005b9053106510989007202a204db07c20246045b084701fa0181010102a8009d032306b207fc019f04ca000a021008bc08b3058607e4006509bd018308d70465082308e4029d07c009be09450245004601b8006604bf059907d4045909a404aa00f4022903030590026b01ee083100c3097a04b407e3036703e404f6013c07a803f9090c047609c601de02560906002c01b1098c076006660762093b07d2004206e2078f07a902db09ab035606c507f206ed034a07d2068101e805e00199024c00860861080602ed07f303e703e2037105b000e4086e038906c208ab08c804a309b7028e02df092a027903ed06f9075404af04e401cf00dd000f0621088108cb03eb042609c702f201df01fa059a039900b807f505b808cd006a06ab02da081f0229063f0133053005b7089b0132031907b803e80427029c044c099305ff010b0013077309b2075b00b1086e035802d209df04f006e8013c027c012b003607b205b600710968016c0582004302a6058503cb076e061701c603ef064301d803db06b7091a00c5031b06be01e80023072f096403f3072f09c30735098a03aa0401097902d501ac068502e4060908100618073e048400cd045c03a1026a0598040e08f2044c03b90801019b047f0538047003e208350974028d014907d001cc06c2066f0601040203f808aa054d02e109570310086401410273098e027c06df03b30929013e03f508d4069d070301e802380033093d046a01fd041503f807e10765059903f10824051206e308c901840531086204d7014d062e036704a109ae074e0853035506610837028105ab019e00d40326015606ee0053038004c20748080b034f08d4073f040f0805093202dc087a0865025605e1025b08260845034404d3095d0475073207740056059205400640041d0909085009b7022202c208bd00bc09de031b051907e50549048f03aa057b07db03000290016e09eb0988081606a904e0095e08a90937001009e807090364085c09e1024c030701ed00b905b104670741065604f90289072a0137002c051600b205e408850898090a003a072104f40065079005830085007602ce04d202b80822028e08a3076f09e6080d07df02a002eb032b0724059a06a509eb013801e607ec01f10437099a0165002c001b029501c20743068f095b074d0894066601a4021f061d023403a7075f022b07a1075c07be08270986019b040608a50585061001ab025007d203d808cf026a039908020033020507a50423028809a70506056606fe07cc07ac003c071405fd066c01e4078100f800600096023503bd050a018e05b109d500fd07e0033300f6085007f602dd093c0635051f09d5062507ed0900031c03c6011804a5016d046b015e0317082804060044090709a5064106a603a5088605f3056507df000e05ca0328074007f7077f082204c2073b0105041b056d054809a2097b0386012b06880733075f005a01630748036d04c000bb029f08eb07b7028e00b604070488016200ef018c01700585098309e902950134016208a50138090602a507cf09da07df092d05eb0018004e02ce05140917098a053205f20660055303e70368084508db02ff083f099c078b092d0018089e09de01a401a004620859098a001b02000813041005f307c307d2092107f10070011e09a602ad070d022d05b0036e091601d602bd09b504d0040e051907600716098b07f8030e065d040a010a086306dd0416
private def sp653_f323 : Nat := unpackTree pSplits10 kSplits10 0x132058603b4021001e409d900410450018b0213057c09cd032c0738041803640739095f099a06e504a508da064708b104ed0986069a01d5071908f200f20259095905630968077208f008a00654042e06cf073b08dc05e109630524020d000b08ce047e044305bc0491053f03a404bc067001e504a105e70461086b06d30025037b073102e205d40590050d05ee044605cc06bf065d034802a706fc0725087a0823044e001805d509ab01f706ef02fe012e017007f701d401a100b2033f00e100d60938065101c704df04350920038507bf09000254094e0829052a0944091d002f017c051f05b103810428012d03d407bd015201df03be033a022905ad069f078301f809a0033e028c025b02ec05db075303e10643061805ea08f7045f00d2067e00e406c20585094b09af08c10787084b06730159095e06a403ed0007086a0901096e09ac079808b708f705bd086e039407a10882039109a200890682087c03e503f506c204db0678031300f606a708c4001706f208250709060f0806033601b806c7023e07f307dc086606e807ce00f2097a06f9005109d902c507f1094708fd06f6025802950782007a0994096f01e1042c0915055d0385090d00ba015f077f034808cb06ef07a309030267031f0256089a0941009908db036c05d503bf05cc035905e202e201700690046801bc0889070f03d5030f02b805b60557096108240488020a08e904fb088e00a0087607580725071309e104ea03d20009023408d60445097502560070004f0517034801af04ee06220011001b0906066809a1009b076e03a905fb02b6051400cf033d030c097f02d4040203cd068500dc0297059e0581095301dc09960037001903d005e90234003c056506ce003305bb05a508d407340993093a0509099e006e035106aa0509073f072306e701dc00960541069202d104ba025701090410091103ba042e02900485091a04f30912070109b009ec08200401067100c900b607fb023404d0037903bf02da0723069c05af0720003d01e0035a03a20169045608f1077004bf0915029c049d04770240084807d205ba017c03d207ac00ee01f3006d04b7037e0812026c08a5059500cc01a2052202b303d801bf04ff04e3043f051a0288038c081b07680713089903ab06310994025702db092100bc01ac056608e900750415020807cd052d011e04c3037d010a0058070308bb026f080905d2021d011f03040036000907b90038055a063504c503a4002b03f604fa080f094b022703f903c502e3093e057205f3083e08b8060403740716010c05670913012b05f1050b0695047e02e803f4038b082001e1004a04aa067c05d704ed045f075706b003b7034a09cd06f207470383036e0895050103c802e705f002da05d8021607e7093605d405d60256021802be041e02cc05c204240030095a06260973034f05a8035301290747003108fa08ba0251006f072900fa0769065c06ea096f05540673045a03a406dc00f700ea002e05cb07fc0797054509de0187086404050493002b0191017503ee085d06a90095006306020947022209d8041c09370928085e098a03a202de040a054b06a00580035901a0038405d306bd06b0057006c902a905b903840383081207e6048e0471083703aa04b407c2022f03e706c100af09aa00f404f501dd04d302c1021407a4034409cd009d089e09ab030e00e908f601400678096005ff028a075803690634089a01b70807010803600241058105e8013c068e040c08980614073004ff0877000b055b06f7097a071a056c062a04ae03f701d1072101ee058608ca04d0009a
private def sp653_f646 : Nat := unpackTree pSplits10 kSplits10 0x5e9007209cd00f7069b00fe012a00ed0078036304f102a402d4072f0413056d017a05ce072c063103ec08c5066e036d0926007b01d6099400af050c065f06bf07d501c9025b088506aa03d7006407ee08ff01f900dd0954048d0846068203db065f041706be022608ec074300f700580031055409e80605042004ee05d808fb06cc06db0020003c047a0398062a06da03eb014605340946096309e7049908a9022802d3005700ac01460574044601ac032808de02a101a702cf062e055f093807ff086109dc0644023e068606a0086607a6012b020c03fa0603009e06dc02bd036101c303d4065e034c0034042b067a07d8027c026d06bb01ab04d6056d0016018c04560899008305990925076d0403068409d606c501f205b90048087602680519049c060e074809ba0776061103e5091e09230058024009a8032b0149025302a908b103ca001508ae013c083f064306550528028c00c804a703c009a603ef055e01d6030900fe0465030f00f0091e07bd06b802090164061307ef012909eb040c007004e704db021002eb046f00170756083905ea07bb0054092008370133019e0224084103f0042b00110744024c00f903390997078604f30835083f00e606d603d5013b09ee08b107ee053a09b302d10332041906c0073001380566038c075d01f80570023707260728076d08490339091d08920732011f0098055307d406a90686019e07c008a80047025c057807d30699057a08f5052706a002600818064f047c089c041702b807bc06a005f908f507ba024508c004700307028302e7084e011d03df066f02ca0284070604c406ea004d05080511052b0454004b033903f703b404bf002c00a10742011407e501b9071e0663069e04e5099b079301a2021e03fc012b007b07cd049701bb060b05330171087b08c7034c04d1029009e7055e0384028f00d806a909a7083b09ce08820421016104af04130459000d069e061a01b804de058b056f052b093504ec02a705a404d8017b085c0352069f0127074b063a058c01bf080a01ed050e08e1010704bb0832083d03c602cf056c01bc012707ef0468040c0363093a063a050b088001d609da037405d407f506dd063f02f3025904b50490012e091a026e07c8061101d6094d038c044f04e2034c0592081a02c3073d0084085b091305bb099d0228056f068501a500ed058009c207dd03f309a60866084e039303c2051402cf01fa04da09b108a500c909ea03b9033a068207c50832097a00d50722022d094a083409c0055a049f08ec074508ec02d3074f013e04b4049b07af042402dc01d40057069600df05c807490714089d096e08e208fb00d1049604e204500315015d0346099a0090083a00460040091d07a100210434078b0913077e037f084806c30065052f019b06e206b806c704f5066904e000b504a705c603ac08cc01fb088b0674014706d20565092200c8093d01b20835094601b10868037601fd087a07480653029d02b200040960067f092102a10697089704d709df072f09000280084c065405df086a08fe0926062e003d024f026000ce0630005e035903cf080f046701ac02640737067c080909df06b002d9018604ff0353000102e50149057d0592016a090d0944072a058e045505c20662002f03f2088309c20866044103ac03ac04d6043e01450625047a08de076209270831055d08c2058a0792074302b40691001705720360042e06cc03690435027a03d40441065306a7051402230795017806c60947082609be093408f103b2099c08eb0175017a01c5004e0681072e01d608750551067e09330414
private def sp653_f647 : Nat := unpackTree pSplits10 kSplits10 0x2960507032a010405fc05a002a3069f033e0517073b09c005fa0414023203f2072a035100340568091202420525076c02bf04c80872001803e505da0676028f023f0249072102c3021808d005ff071604f4026208450724076d0818051904f80228068f07af04750722095801bc030a02f209ab01c002b2045a04f00926088a02ef030f09cc08da091e04fc00fb086e03cc0952006407fe01c6031c00fd014c04ed0066037201e7004f07d4068b03fa0175037b07a105300724097a0109004f024906e603da04a204cf0158073a0031058c06a8077b06dd03ca00da09a607dc07fb029409310631006b0093052e0071060604230711081502a3011d02e1013d07d8050b0131065601bf06620924017b07a306260389061508cb0147014203bb0726009609b602d4098208ea07f4042f001803d006580394034e07f302d10606027207340843028e01f101fb09d50243022902910664057603330384008b018400b7044303fe016f0537049d06eb06cc016407ac06f10271033d0100063e001e091201ce08970908093c093305540153066c089907aa095804f007b908b1008104fd07ad096408c6044a0360081d08ab066c06bd088006a108c2083d017e09c00489041706bd083c02a609c5073a01ff035f086409a909c9053d05bd063d00520537062600cb006a0487025c064d02780011072104ff06e2077a0842038a0574024005ef09100428059a0058064e03b3034f094607af0545075c089108ff074b08a802d108f6052c09c6093909b8044f042301df078b0415045f06b401e60876075c068c09a3048b035d027e049c075402aa002009d60633077c07a9072c0763044202c302e2068901b707a207690156093509df00ec094003a803aa02f30188091c057100b902040179066402fd05ab026c03b604f202e90096003b031804fd0189020d02e2051c09ab020205c404a0042d056b0808018703db04200867056008140505085c048d0491068409d4071d055e099f08b8036809ed01c505a0053c06d505cc0760094403220073062708550403056402eb07eb016f0122084605ab063d08850244044f01bc04a004db019c07eb095304bd0671091407df06600741054006110367005007c802b403da03a70404080701cb0771063c071707b100f2054407f1078f004400d703e405fd012004a8030b053002c900de05a50089010c012808360438074f08ac0940042901ee001607b604c2051709ed04b9029600da0337097f0994033603dc034505ab04d702fa09c107d8070509cc09bc08e90840097009e908520584007a044b00cc072b082b05aa014b04e70192004402dc0365066c085c04e407b7005405fe02450440085d0177030007ad099009e204ab04c8037c09dd02f8053d0105060c066809e10670096f084a0128029b0996076302f404ee027b009005750351013e067202240589027103cc04b4031d02f8024c056b052d05ea0740043e089f04d7055e0774059709d00946035100d809100659072d07fb000408070745070805ed0684084b03c803c602df01750676017900950473067b007904d804b1007207f30465099403aa0880015b05290974061402f3023f0258001c07b708f10897013205ed07f4094008c205ce0465011104500290053201c508ef013202ed00f806b100d10046078c02f60436005e096303ce046800e809af03b807bc048301580374016e059b02d400b40747067d048f09b500cc01800308003a056a01550765041a06c3061a07e708c6081303b9090e02c10541083c0315096000700742055b09ac062f036a082e081d04a8046f03e6
private def sp653_Q2 : Nat := unpackTree pSplits10 kSplits10 0x296038d08b1051507f40394

private theorem sp653_step_1 : kronPowLoop8 sp653_bp 2543 sp7 14 2543 KBase 1 = sp653_f1 := by rfl
private theorem sp653_step_2 : kronComp8 sp653_bp 2543 sp7 5 5 sp653_f1 sp653_f1 = sp653_f2 := by rfl
private theorem sp653_step_4 : kronComp8 sp653_bp 2543 sp7 5 5 sp653_f2 sp653_f2 = sp653_f4 := by rfl
private theorem sp653_step_5 : kronPowLoop8 sp653_bp 2543 sp7 14 2543 sp653_f4 1 = sp653_f5 := by rfl
private theorem sp653_step_10 : kronComp8 sp653_bp 2543 sp7 5 5 sp653_f5 sp653_f5 = sp653_f10 := by rfl
private theorem sp653_step_20 : kronComp8 sp653_bp 2543 sp7 5 5 sp653_f10 sp653_f10 = sp653_f20 := by rfl
private theorem sp653_step_40 : kronComp8 sp653_bp 2543 sp7 5 5 sp653_f20 sp653_f20 = sp653_f40 := by rfl
private theorem sp653_step_80 : kronComp8 sp653_bp 2543 sp7 5 5 sp653_f40 sp653_f40 = sp653_f80 := by rfl
private theorem sp653_step_160 : kronComp8 sp653_bp 2543 sp7 5 5 sp653_f80 sp653_f80 = sp653_f160 := by rfl
private theorem sp653_step_161 : kronPowLoop8 sp653_bp 2543 sp7 14 2543 sp653_f160 1 = sp653_f161 := by rfl
private theorem sp653_step_322 : kronComp8 sp653_bp 2543 sp7 5 5 sp653_f161 sp653_f161 = sp653_f322 := by rfl
private theorem sp653_step_323 : kronPowLoop8 sp653_bp 2543 sp7 14 2543 sp653_f322 1 = sp653_f323 := by rfl
private theorem sp653_step_646 : kronComp8 sp653_bp 2543 sp7 5 5 sp653_f323 sp653_f323 = sp653_f646 := by rfl
private theorem sp653_step_647 : kronPowLoop8 sp653_bp 2543 sp7 14 2543 sp653_f646 1 = sp653_f647 := by rfl
private theorem sp653_g2_mod : modLimbs8 2543 sp7 sp653_g2 = sp653_g2 := by rfl
private theorem sp653_g2_top : sp653_g2 / fastPow KBase 2 = 1 := by rfl
private theorem sp653_o0_mod : modLimbs8 2543 sp7 sp653_o0 = sp653_o0 := by rfl
private theorem sp653_o0_top : sp653_o0 / fastPow KBase 1 = 1 := by rfl
private theorem sp653_o1_mod : modLimbs8 2543 sp7 sp653_o1 = sp653_o1 := by rfl
private theorem sp653_o1_top : sp653_o1 / fastPow KBase 3 = 1 := by rfl
private theorem sp653_o2_mod : modLimbs8 2543 sp7 sp653_o2 = sp653_o2 := by rfl
private theorem sp653_o2_top : sp653_o2 / fastPow KBase 647 = 1 := by rfl
private theorem sp653_mul_01 : modLimbs8 2543 sp7 (sp653_o0 * sp653_o1) = sp653_p01 := by rfl
private theorem sp653_mul_012 : modLimbs8 2543 sp7 (sp653_p01 * sp653_g2) = sp653_p012 := by rfl
private theorem sp653_mul_full : modLimbs8 2543 sp7 (sp653_p012 * sp653_o2) = trinomKron 653 2543 := by rfl
private theorem sp653_Q2_mod : modLimbs8 2543 sp7 sp653_Q2 = sp653_Q2 := by rfl
private theorem sp653_Q2_div0 : sp653_Q2 / fastPow KBase 6 = 0 := by rfl
private theorem sp653_div2 : modLimbs8 2543 sp7 (sp653_Q2 * sp653_o2 + KBase) = sp653_f647 := by rfl
private theorem sp653_roots_ck : checkTrinomRootsExcept 653 2543 2194 14 0 2543 = true := by rfl
private theorem sp653_g2_ne_r : (kronEvalTree 2543 kSplits10 (buildModPowChain 2543 10 2194 []) sp653_g2 == 0) = false := by rfl
private theorem sp653_o1_ne_r : (kronEvalTree 2543 kSplits10 (buildModPowChain 2543 10 2194 []) sp653_o1 == 0) = false := by rfl
private theorem sp653_o2_ne_r : (kronEvalTree 2543 kSplits10 (buildModPowChain 2543 10 2194 []) sp653_o2 == 0) = false := by rfl

private theorem sp653_frob_valid (hell : IsPrimeNat 2543) : FrobValid 653 2543 647 sp653_f647 := by
  have hv : ValidKronParams 653 2543 7 := ⟨by decide, by decide, by decide, by decide⟩
  have hsp : IsSplitChain KBase8 7 sp7 := buildSplitPows_chain KBase8 7
  have hbp : sp653_bp = KBase ^ 653 := @fastPow_eq KBase 653 (by decide)
  have hq14 : 2543 < 2 ^ 14 := by decide
  have hkb5 : 5 ≤ 5 := by decide
  have hdeg : 653 ≤ 2 ^ (5 + 5) := by decide
  have hf1 := frobValid_base_fast hbp hv hsp hq14 sp653_step_1
  have hf2 := frobValid_comp_fast hbp hell hv hsp hkb5 hdeg hf1 hf1 sp653_step_2
  have hf4 := frobValid_comp_fast hbp hell hv hsp hkb5 hdeg hf2 hf2 sp653_step_4
  have hf5 := frobValid_pow_q_fast hbp hell hv hsp hq14 hf4 sp653_step_5
  have hf10 := frobValid_comp_fast hbp hell hv hsp hkb5 hdeg hf5 hf5 sp653_step_10
  have hf20 := frobValid_comp_fast hbp hell hv hsp hkb5 hdeg hf10 hf10 sp653_step_20
  have hf40 := frobValid_comp_fast hbp hell hv hsp hkb5 hdeg hf20 hf20 sp653_step_40
  have hf80 := frobValid_comp_fast hbp hell hv hsp hkb5 hdeg hf40 hf40 sp653_step_80
  have hf160 := frobValid_comp_fast hbp hell hv hsp hkb5 hdeg hf80 hf80 sp653_step_160
  have hf161 := frobValid_pow_q_fast hbp hell hv hsp hq14 hf160 sp653_step_161
  have hf322 := frobValid_comp_fast hbp hell hv hsp hkb5 hdeg hf161 hf161 sp653_step_322
  have hf323 := frobValid_pow_q_fast hbp hell hv hsp hq14 hf322 sp653_step_323
  have hf646 := frobValid_comp_fast hbp hell hv hsp hkb5 hdeg hf323 hf323 sp653_step_646
  have hf647 := frobValid_pow_q_fast hbp hell hv hsp hq14 hf646 sp653_step_647
  exact hf647

/-! ### Dedekind `S_761` Splitting Witness for `sp761` (`ell = 3607`, degrees `[2, 1, 7, 751]`) -/

private def sp761_bp : Nat := fastPow KBase 761
private def sp761_g2 : Nat := unpackTree pSplits10 kSplits10 0x107330be7
private def sp761_o0 : Nat := unpackTree pSplits10 kSplits10 0x10b39
private def sp761_o1 : Nat := unpackTree pSplits10 kSplits10 0x108f10978057a05df015a046b0139
private def sp761_o2 : Nat := unpackTree pSplits10 kSplits10 0x100d10c2005a1019a069d054c044e07c702be0c0b0c2b04e901da0305031f03d0086b051f019304530d0403290cd30c250811010d094e0c9301ef070d00bd060c062e014600d5011503410d090a1e05cf0ad80caf0c2e0b3d001508b0083e01e20688014d0a0605b504d80df708d302f003d007300d640dda04b00e0807eb0cbc0b320e0f09310d000bd30882086004c90c8f0bd608b40239052d09e2096c0175009d0213072f02fe0b4f0c5f0af5056300c8064706730ab80646088c055503160013005f04700805001606c70076053f04ee0ba9074c0cfb0b5f091805d000d0040e099405f60dc304430288025e067d061d035100ef06b10c030136078f0d71069603fa014909aa02fe049c04030bb00b6a011b0a440e0d0a9a00d90251021208480ba2022102020916072500170a09088009d50ddf0bce0afd0d37066802cf0cd7055f0c1f0df90ad605770b7509520a4408f404bd03aa076808f805310c5d033206ef0c31028f0865026803cc054e02c200440c6c0ddf03fb08920cca083c08cb0db803230c16059d0b7603db01020dd40cfd01b3080604bb09fa03730c9a0dec0c6f058105b80db505c10c4d02da0dd80813025907ff08eb08720aff0b290a8e00c60df207eb0b95030408d70dba09590a4901e10b3d068407ff01a800e702c808730dc7078a05a90da60bc40b3c0e0605260d590c2a000000100bc30b0b0a8e00b40d4408fd0c0d07f80aa204d105af0be90af60a3304c608e4057705cd0152084c012205ed0bff08df06460d140c7a045a07b30a280a8808740adc0d46096c0b3d026a00d8031607e905c9029d096509db02810725012a09d508bf01ff06ac04850d710a930daa05160b3c05c6059e044f076f097204e4025501a0023b0d720be606e408a0045b018807cc0c07046104f60c910cb8057005de09a2017906b50c600c660539028107db00f507920d4408f10e0f0ccc0aa107a3099a050706d8096308ec0552049e07df0c46015500ab022500af07a60c56029306ff0318030509a70d5f0b1f095004ec0695033903fc004b0a6c095f0bdc0c6b0553063405480cd1060d087408d90814095d005104d8034d0dc50d0f02fa0d4f099905bf05750a650ba505730da5018e018c06bd084607d2007807e109e205940cc4021800a308f80691097e0d9d04ab0d090b9b0d9501b1068005940ca6041f038300b403310c3109be06bf03e601fc0419097709d101b907960b4904fe0ad7049804460c84021a00650bb70d0a024e0a7b029b039908ce0001066d0ca10131040804bb0b320c030bf5005504840d0b059d047a02d60ca2097e0073020609da0d690be3050d03b80830019c07ed08850bc706740888091303c001eb0a4c06480a8c0a9d0238070308cc09b5070a032b075808c20da60ac60981097105a40c740e1602150366008702c108170c27004b0a1d05fa033302fd0a5503b8031d025400f204960d5408d702ba052d03b80b4c0c21056209eb0e13052808f904be099b089d031208b503450b230aaf0269075702b80d760c6d0d04074d05090bdd096201310ad507390b6004f80391070401dd00db048705fd039a0bdf099f06030b0e05c30589067e066908940b5a04e10c720be90c6b041006f60b360285074d050e08db020c0db008f10c170d4e085e0da70b240a090690076102c005e409a5063b06590a110a0706130aea07b701d10ccc05d006b2012707b10b5a0196086506be0cbb0ccd05f0027203a308d404b50670073b077c0c7d037b0c440c6e042f03110bcd060e072a03e304f90684089900f80c1a0a490c0c06f40a020af508c400b20d820b3306fa066b064b0d83066b030108be0c9109a301a20442017d01cc025004440cfd06d5079a03840a980daf0cf4073508a40b6c0d3005f1050d003e07510cb807dc0d20036a0bf9023f0a6a088e08b80c4302390cb305ad01d10cb1092a0ce00913023007760dbc0d6a086909e80afe014300f10df20427073f0afa05cd060f02250bca095401f2097405100c300b4d0b8e019308b1098e0d340b1a06c4048c00450aef09a703fd029807e501df084b030c04af0810045501d106b1042f02d9
private def sp761_p01 : Nat := unpackTree pSplits10 kSplits10 0x106130c5801b501ae03760cc00d300452
private def sp761_p012 : Nat := unpackTree pSplits10 kSplits10 0x10d46038404520b5101880bf401c307740dbe0414
private def sp761_g2o0 : Nat := unpackTree pSplits10 kSplits10 0x104550b5e0d79
private def sp761_co1 : Nat := unpackTree pSplits10 kSplits10 0x105260d0c047c02db018607cf019102960e1609ad0c8f083c08e3088203430b3505ee04c3003306d10dcb0189041f0d9608df059d021c0b940ae7049b050b00ee0b3701250b0b03d90d7e028d088905d10452089908c405de0b9907d2041502bc073708670c910aa101900759028408c50519048e01e5090e080108140a6c06680111061e082c05490a3b01b4078a00f70ba309b204460bdb00ce0792081c0acb0b8709ad0150020009cd0590076a002f040f086606e7012d09a70ba307ed0a95040f05eb037b092e079c0ae0041c05fe068b0230084802510ade09fb017f02ae0a48065008bc0c5702b5000c03ab0ae608f50ca60d0e04e6022f008608a604050d3e0db507e303d809cf052109cf003e0835048e00a10474067704760c660937064a03760c7905780ced06730528069b0cb1042e0be30d1a06d3046608fe06f90c64031b0d7504f409f2021c032e084603f9016309bd02be01cf02a50baf0ad40d5902a40ca50d2501fe08b109fe00d20ce601500c6308f1086c061a003a088c0de8045509e8071109620840021108ee00e0034900e30a70021a011e07330b6a04dd08890061060c0591095207fc009e05b702de0c6209bf048a091c099a072406f805fc086a080007430ab1038c09cc0d8d048004aa010a0a6205a002060b6508c4043804520b050723007e07cb03280260067006cb072405b4085804ec064d05a108e504a208cc02de099700a20cc8022609e900b107a004b80c970940030108f203db0ab004df02a40df70b5a04e20632006502e607b406ab0aaa039f05e505fb0e0e0b4006b502a309110c9c08ca06a60dea0c1609f500980b7a0b240196098809000390048b09370071085c0bd7009e0bf5008d08ef0a64070f0b8c0c130dc007cf0c5c08750c6f0df50cb10d62017808920c5306c802cf04520c5a012401120cdf088d0c21021b03830d3002ad051c07980927054a03bc0648069401bb081a0da60779075c06b20a6b04b30dd406c502dc0c270ade0030019a017f02d90ad80c0c08a50c4a045c037c06c9058001fd05a007e70b2108640c71008a03200de4006d056808cb0d080d690040026e06b70bba08b9019e0c4f0bbe072a01690901055f0843076603e20cef05a504790e0b01080a480b900d88038c0a1e02360b3d006305d109e309ac08d0069b035a03820c55080900690627002805340aa208fb0ca1072c05ae08ad00470dd404710a0308830580084a0045054e003f095c064c04aa058908210ccb07550aaa0c3c007e055b0b990c3a0a64028703db011904e30b7405f305cc03ba0bd10ca1040208910a1b071a060d03eb043003320474017105d301df0d590739002703f001ad056d0bd1016b0a7606110dba03ba09dd04e80be10a6804df0a6706070b5f0e0106c9062903d00a2a0814033803cc07cc0958081a036201ea068606560cbe096300ed0d8e09490b1f04460578087c092a00710305032e032409020c890067070d09ed04dd021d00830976039006450b8906cc01330dd30d4c06e80bd30c5a0bb10834080904c30b37009f068f03ef05130d3d01560cd109160c0c029809810b6907d4008004830a5300ed0cbc035508c701ff00590cf601270856024c0ab90d8b0d920599069a0999029a091200f7035404b005c008280a2c068c0b6e0385059601bd09e70b7e039d07b8047d09be0db00232076b0d71094a04d70bf503e807f400690c20017e029108e806740772039708780756068a048c0c310658050d05a301860c41019b01370bd301370c06093e0cef04550ddd03890c5909ed0a530cad0c7702d30a08062000050a5802c5041e0db0015a0ca007cf0995059900be05d808df0d4a02b2059d04af032f0a6e01b30bcb0d450d550b7c090e069104d2094c01e609b106d507d90ad1017302250e03047a0c7b024f06540dc20cf9086f021c0082072c07010a5209bf011e0045054d0a09063e038a052004980110007f0cfb076605c102d30d2c049304f90aac0dc10c5207a9019d01f608110c7d08e808e50c5102ee049905500c5f0e0708910a3b02c50d3901bb001a028906aa03790c250d1606fa009f0a710a5707990187020e031100f2
private def sp761_f1 : Nat := unpackTree pSplits10 kSplits10 0x1000400060004000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def sp761_f2 : Nat := unpackTree pSplits10 kSplits10 0xaea02160ab30d4e028e0c8f0394030c020c0d400b410bce0ade019106ca063602050a4f04a6048b00000b2501a50081043403bc0e0903be04d107e60d30006a045705c608d203b3074c0ca106f302bc06dc0ac403bb09b101be040f000b08690cd009e607400628071009f504210caa00e40d51009207b805e60c7e08630a6c077c053d04330085077009f7053d097405e7038b01960ab60a7a07ec0b53007608cf01c307db09ac066b04a507eb088e0c5c0dc8049e0a3c01ab03e80b7d0cc3040604d205fb020c095204bb06a50b61020b05e60a6e04310caa030e07ce06be017a06fd06d601c7011706d307fb06de0ca7019e0ab80a0d062800820149045605ec0cdb060401ba0ba0070c03a90d87025f05740b3e0c470c450c05020f0ce6073f011c094c075303c5062f07af0cb1021007e4081d0555043307170a33080401bb090d06980a04004704230d330e0e0b7308cf032401c4098b022b009e0170071d021b0a110b6c04fa0ad203de0463027803e0020c017b0b0b0cad07b7032905fd0738045b06a901e40b9c060201c400ff08d10df40b3e0843093a05c40d6a073a063f038504cc07e10a390d6401c20180084b042e0b6a08790d65033e098a06b80ace02b1052d09ae0251018307a6014e043b0a9106bc0dbc01de0b5c00fd050d029905ec07e7070309e1072b004007b70ab709eb01c10d5c016b03bf0d640d9006e303c404e4021505d900c10ccf0a470db707d8064609cc00f50cf4031201f209ac00da049303a200a8011d055a0ca2069504d70ac0045f030a059e01c8074d0ac90738014f04cc0274054a072709e600aa03ca05550aa20c1d07d6095709de0af4080809f9061c09b305d50e0e0ba40a6a0609033108a900980a29082e0b1e0d6f0c9601ce0bca049108c704c603e80330051409c002fa092b0b9f0c74065d0e0b0a100d3004f2029f09f1044c00860aac0c6a068408bb073d0b940cb40b84039003c10456059806f806bf02d2094300c5015b00d406ab048a0339027f084e02ce066b036005e8009f08630d040ae70163070702260b9c037906280d54068e070c088700d204e3055c0a0a01f908220b2d02bf0abe07da0aed023f0614084a0ce702d804e0073a0688090d09d601df031c09f6078b092d054d09e0046601910c8e04290c25002706800c960d9c007f046b03e706590dd005510740030a00dd02c702500604092f0b0c02980635013b0ce9023603f2027c00ef027c03dd0355071a0d04089c05460db50366069f007509b40c67095b0dc20c40065908ac087c042709c909280ac00ca701ca0bb7051d003e0a7b02ba005a029f02710b5b0d3608e304020c790261078c033609e001020a4309c00cf1056101c408cc0072036e0de70c34074a085702170400042d0b740b510cc90542040300f401f10c05002601870bb90562018c0a6d01b804f8043908a40770028e072000fb03f30be308e505430adf01e3045b01ce072206c505c60c5a0afa09d20b8b071c027f0b0a03290a24004401f7008802e1015e03d201230b4106120c3d07c00acb08bb033d05a9079c0d4901120b16026008910adf056502720c260dab05c40bce06e30c7c02e0019105d4037b057c015c043008380bb40168063302950b2c0dff0645038c021f08cb09950a440c2004b005aa07df0d0d0a250d540c180178050b0593049105e40a7c063200a9081502af0728019f008704b70a990ab50821057e090002410b3d01db0bf204ad078308500555035a0153000105ed0bdd01850746019c037c08630a5209bd0ad406c10da90d4a05750dd200580948037a07e50e0306e505e80a710b9b0d98049b010c090c023905c10d8d0a8102540a6d09f804d904c800650dda0ca601d90d3e0d4a0db700f10d96049e0809001b09dc04e60c1f030d05b80c2500ff0aa70d620d620b3a089508cb09e500ba0807079204ce0a59028b0c4b0b51018208f605b0029f0bf90a920c6206ea0ac80d0509240aef09cd083e03b00681011b0bd907a505740cb6038d06040ac508330893027b00860cbb09160c4105550b320a0708d30329065c0ace0751041404050c6e0b600cdf0435032906a1025d0cb003f8052b08600654048002b20052
private def sp761_f3 : Nat := unpackTree pSplits10 kSplits10 0x40905a302080a6b0d7803fa07d902a503310d850a3a0400047708d7077708830b510727092f0527083c005f029b090c000305b30dca0ab009ba070b075903570257073f005003d50c36050802c006c909fe02390069057f0a62056b02370a13034303d3006e02bc05f605f106d8026a05cb00f4075f00f00cba063b09f90caa06640a33022a0a8c06ea0c7c097008cc028105e502c9034203590de50b2008b40a050cc9066a0cc4009a01d3019e00770296055905f30c090ade083b019e033a07520b6808e20dc109ca0bca07f505550d89066b02e70a8105110c250c8c08660ab80d200bc30a2f0c6102750be20369031c04cf04f603760c620759007404960dd5033c09bc057504b80ba40661095b08e50d54046a0b6301af01da0cde09a104210434075103180433075c07ef079901ef08c00d980cf3040306a6024c012902d2009a0bf00364073f04f90d610b2e06ff006b03c20d2b0427017d05b00c7b0d7908b10641003c067806fa056302f5048b0a49093d0c410443037a00310914000c0155058d064a08dc0af10a3d0a3f01b30cda0d0e0d12045502d500aa041905a900eb06060ce003ce02980a940aa2072603230c2c0d34091409f8071f0a500abf0dcc06ee07c20a760da800a10a2c08ad0173038909c60c6300970b8900e605730d1e05da07ef0dd1035405f300ea00fa04e2023401b009b002b70de00d2805910c77077805410121063f0237022a01af057400d608e20b02082b0b8f0a10012000b1096104950d0e0cb80aab03b60d88011703380db2094e08c609d2009e0adb079701f3062c08ef0cb90717056c03360c53070e03c401fd05a305b701e403520a450a210a350d6e017105f2058507e208f408130d040d3701650d390c290afe047600a10add0a9f0563024008a40d0d0e0a013e0c6f08a10c5c03c4061907b10024083408a0011f0d3301990c480d9b07cf017400f20a100d1202bc03030b780825034a0cd60004009305fb048d0408088804860dd1056d0adb0a9702d3090f084f055d013f0a3601d30bbd05f902200a0900560b94095403b90929099b063606c304be024c032b081205d709a107ea03290aad058f08a60bc905550cf5081200d509ed09ed000707ed02e20b53060e04f80b9c030b07cb04b9085602d40a8e041002fd0bd90dbc0e120124038e0d590df60018013c04e5028f09ff01080310023506510da306d8021206c6068806dd078a0b6b06c700580ab80828028e023f00f101c7086807e70c820a15002002a0042002ae07b805e701930305032a05360c740abd0dca099d0be70759063709380462098f08a401c50df90d420526072b00780ac805ab0ceb06c40569009904500a5d0077011f01f6074e076706470009053b068e03d607b50188090e083407f902b6025c039e0dfb064804af0584054600f80d330334042f00770d500984071c06bf0b780c0f046705c206210cc103ba0252021d02fa06ea08390da50c8000bb082f0174014a00af00a00215027b024f054807480d6e013a083c08b807eb02240d280d920db203040dc50bd90c430657010b0d930bca0a8e0150032c0ddb06f506b3063901ea093405ea01c4009c01f006da01f805800cbf0ac70d440858069a0bed096601e20d0900270c86094208c00917081a0ab5072e05ff0bb102080dbf02c207a50c9a0da409550454086305ff03a305b907eb02ff0bbd0aed035801b60a5201d6011204aa09f502b003e40a900c9a0bb6026b01250cf006b3071702210c7502130d5506410b480311052c055303140a22042c03e50c5904a908a403d008d3017308d30b7f04960af608c60d8706fb02ad01f0034e0e0a07be0c79092a023c0c9f08020d5105ed0c4709600b7900570c0f05260c7008590da509160d7c0d1201250bf6043b030206ae0c0203820a4f0a5b09a10785042a0a8f0c70053101ea0b9602de0ac101d0020300da08b905510a570c0502040697004903c008170cc505680c5a069901400127000f023807f809150cd4040900f105330105038d07ac098005de076808ed01bb002000d10379020d0d280218020c037403a605b20888032502aa0db60b0605970149046102da0dec06770367091001090af809cd
private def sp761_f6 : Nat := unpackTree pSplits10 kSplits10 0xbc605070d39038e05400d520b2402b408ad0683089a0bca01ad05e604cf02fb096803da0ab9061e067c02d708ce03ba0a3f0ae508c505980d440137069801cf01ff0c380112095e013706ae0be507f4024108a3050003d80c2c025507950b000bd7041d0ba808330dc80db9061d0cbe06e8027200f402f20515068900d70cc209740c36096406d50a0409a200d3092409c201d801aa0cf709b30b470c6506740056045b003401d70a4a076906fc0a6f053203c205e9092b08b00be101c90cfe0979045806c70bd009b6030808bb0664087001ab0101008d0de0071308c70b1a0280023e0d3b01e7018a055507310c940bb403ff059e01b0026e0d1e08d50be301230cd107b905b30a0503bf0ad902e30c3c0dbd0ab10d4a0994088c080e0a4a0109039e084b083103c204410dc30ccd08350aa6098e0b0307300d940c9c0a2e051f00b409c50b5a054206f30d0509b0081102f800660c1e00da017a09770b1f0ca9055505600e0a031d06dd082800a100660b660d5006f50ba800440ab0012206930bca082004bf079405b60332038c07750bff09de07b105bc031c0d1b0953009d05be069d057405c605c409ea06650c3c09530131025005a3085f016802c90bef065d032a05990c33067b0039013205b9070c0cea08c202c40c2009f809e2008c0a600ce70a9a0a620a4c0bf70a8d0b7503af0dd4071504a10b3d04af065c05790800075108420d4f044f0bfc04cb0832022008480366097e04c00a620d280d7003d6082e039c02ed0c610bca0cb70cc6039e0e120bbc0d740d0f043102fc0a4a0552046e02030379032f00ed0aa3020b076c020101c4098500e60d12099601a402b20ca70c4e03670a000c35060f090b0545063a0d6702f2086c06e20df20d9a065004860d430661013406d40ba305d90b05084f06280abd06f802b301bf0d4005cc0bb4069709c506830a2a03c304d60c9509e200df0d4c0b920ba4019201970e080a0304570d6b05390d1f05ad0c01005a083b076205ec075000d80c200cb5098e0bf200f7001e0c8b0001012b094305000c5f031f04920d40042400290c38004d00a90433038800d2018404b705b905530d8c0118088a0641013f025502af0b3c0cb909ed044c01220c8f0bfe0529032905fd089902180408031404340d200bac096605fc06f10c6100e10cf109ab0241075605c90d76048305e006ed063d02e60dd40de1067c0d7d024d0127016b09bd05c80b1d0d840daa0ba10b2109970b5706640a07074302a70d5303830bfb06f60b9504f70221096e043408870c33047b0b750dbf097b0caa08d902d507f2010303fc0277038e02eb0bce0abd03470c390ca4056101020bd407150a4f089b0a0106c60cc1001202080ac201cc06f00de8094904a809f504e7096001940d3508470b1902e8060501d2027309360579072b0cac05dc00bf091f074602cd0c7902ea046f0d770a7806a2052a02c5060f08a20274065e00d1025406fb057f06d60170073307a005be078004d7026809c7063603ce0dd607e801b30b84088409ed0c3804880b1507df0b5f079a0c580bb40dfd069809cb017b016102e80c0b0841024402c00d4b04c60dee0bf60510036b069e04a4023c00530374077f0a5f078d03f70cfa04b40147061507c800180c9100e606b30d2e0aae07ac00470df803c20de70b6905b80841061a0797043700290634070105890128056406f90be404c306e005ba00d206d30c1705c803c1044f0c3205cf0396029f09f006cf0a3c0d350d380c2b0da90b1f06840cc70b4c06a904e006f0099c06cb07e90df000de0c8f066d013807470bc703f7047d06ad04fe0dc1002600e407e80254010e0ad707370192077f02ba013e0362027807460c9208c202be093105a705d407cf07420dcf04b504250168033c07030d3908b202fa016505a107fd08d20ac206400dfb0c4a06d1076f062b007e0c2a0c700c440653057703d50021080702ea0cb5021f01380d5b021302130c400aed0951044704c103ac0d6107be03980953018803e6015c0d300bf30a430481016e01e002880514017c0624094b05b400fa00a209de031003b602b60138039e09f004b508fa0a7e0cf00b85058e08ce0273004a04700a71
private def sp761_f7 : Nat := unpackTree pSplits10 kSplits10 0x72e046e0d930abd0b8b0a610d810a8a0a210ba002cd0996009f066f09be07180195049b009109860aa8038604d70e0606b50c0f0941076a0a9a095d0a9c056f08770ca3005508300c7f0e050b00067c000209dc09150a8b06d206a906dc0a51025e02c501b40d3201960ca90bb10bf001750d2708e501be071c0a3b0b3f01fe09150cce063802b606f20158082a069d0590024a06290816097802610a39067a06f0079b0ca0032b0a6302f20ab30ae3093b0d6a0849015d0611056605210473043c048c09420cc308100544002d021201730b89071e08220a5c0db90389049003cb084009a30bb3079a01b7094b058404ca05890d7308390a4501f4068705b203c50088007e07690001090a052a07a004240521088e04bb05340e030b8800ff091f09fd086a07bc0ba60c45066208ce004208eb0b8f0c9e0e1304dc05410166048e0bad01a90ddb0762039009d00bac00bb0c5806170d5f072e0ac205cd0b8e03a805cc06e307f20857067c0bfc09ee058c02520456010f005404070acf07ac0d7d081a0c2e0a5b0d010bca02b5027105a20b470a880851098f02d109b20e01095701ca06cb04b3082706f804f40b8d0e0c07cf0aa302060d15010e04420ac507c5070003dd03f204dd0171088d035403180cbc0771017a053302ea087402db043e085a077a083e00a4099101050071019a061b00b50b66022b013501080a48045b044209460db805850a270d21068502450dec01590b0007fa00eb0412092a0d3700290a860bd306c20a290d6c0ccf071e0b2c0b360cf1065303320a33085d08ff005e02b707590b7704aa0a2905020b350a9205aa065507ea05f609f7000601e904710a6e04f40d440aa305a70c380638026d032e05ab0a2b03100807070e098f073d0a9c01a30c8c033a0a5803cd05e800550ca40b0c0b5e04610c960862083405cd025106b000630cb40cef03e20d9e069809d20c280baf0c920ad905a20a1306a4053402de068b04f701e7039b0b48050205fb081405af05d300b7026e0b870180032808370813029902c20e0a074f01a70859061c0c4106840839019b07b20d19034d04ce05af0cb70a93037d00d4095f076c040403cb038e0e08069c08010de1037607f703c4097309a80c4b0c0d0740012a0a0f094408d20bfa00b204e500fe0d76047508c80c60054e036b018e093f004c06ee02ea03630d610c92023504cb01b40ded0c5405d500de046c0ccd077608340cef0b6d002e03ac0c5e091c05ee0b01070505e2026b05890d970a7204c00adb000509ca060f0dae0346036e0b6d0c540aea0b680ae109e706ff06c1071505470b5c09f904eb00720a6d0338058c0dce07ea0c660cc5049a01aa081209cf0553021c0c0b06f70324075c0cc4014e023603230cf308c10cd205860479057d032d0b6705cc024108f70bfa063003520c2d00090893061a03af07630c2c06bf064606d30286061e09a009f50b2202c30afd02800c41012200ff068b05b70b5e06950cd0080e096203f5068b0b740b33070102b50da6067c0ae601df0bb407270bfd0af4048702ec075c01000388032f0df30849019b0ccf0c3c05f90b6006e1098a0a6500de0cba08450d080714038b037b0c210d3807900ceb06ac0c41069d08cb0a1708550b0308950489048d05380607011701ec07bf0a8f04e3088d081a074904c50de909bc0da405790d1d0be80dfe03420ae408f40dff0b5b002301bd0d8a019208080c560007038d07e307ab00ff0b7e07f60dc602e30aca0334053808c00c9e092a0087031f002808900d2f0aed033f01be091f03ca070d03cd055c0611008d01360198021c0b5f09800b5e0a010d4f0a2609660a42095b05e40cd307ae000c00780a3308300a5102cc0c4d039b0d4c0a9e0647095503dc0714000401f0011b08190acd0e0a03f0064f04f4077500f40747062d05430c6e06dc07ff0190003e065b0578032f04750aa10c540b94074b037a0d6903b3049d01dc0d5307ff0d7605df09bd001c00ec07e50c1606d606f20b66049d0aae055e0ba00a1e02e901f704a007f8019709ea04fb051f0d5c02ed06c2037f0025029b09e908e403f30a090a2001100ce40bd905f701b20627097207900b6302b609870067
private def sp761_f4 : Nat := unpackTree pSplits10 kSplits10 0xcaa076e063804fd02b00cf309f9031d0c910cea0c50053b0a65079f041900bf01a5097002ab0c7a0b710ced067800060d700ab40088019d069a01fd04f10cd70b7103ca031606e004350466005707db08bd0b6a082b0b0509f3080404e409e004b600d809aa074505b80612004407f200b8037a09ff0a1b03560d070445056802f20cea05930be500fc0c9e0a5405bf0d540d0e044f06ed02e4002b01b50350008500120d6303ff0113026502d7093d07e0043a03e20a3c04600bda05da064e0af405ff05a60d780d300dfc003b0b060d1c08eb0ba60b690b7a08400b3a002e085c0ba9087b0542043c09e20bc30cb6033a02a50a9d03d2002d0a4209f300a40adc060b0bd0084407860a130702028f0416019d086b029902dd078d04220cf105d3013d01a501da04920bc20926097705f50c6b08fa00ec072902690bc806150690050603e405100c5805b003c8004d06820bca024b02770c5f0cb6071506ee043302da096a063f0919000208dd05c8034904350b580b6a0808052e063b03aa09ca0af30b63001703d002290a0d0aa503ab075d06b2008608590da00735075803e80b670372093f0469055b0b2e09af0ab307bb0b0b093d09fd0c6a0b480905068b0c3f0dcf07f707570d1c0aa4032e04dc01cc0ace04dc0b4f06c500f7085f06b90a76031c0ac905eb05ca0b8b03eb05d909a702ea0b1e0a420069069e04800946056b09680b1606b308c0025501e305ef09ca0a0d0b4006ae0c8405fc01ae06dd02b0074503490b89071f000a03030d77071b0af909db03b50dff02a406230c920153008808350a8b04000036067803ab03dd0b120c9c0a0d061b0ba9058407ca058705ba01d9012e06fc08130550006406f503f70c3000450291036d0825057202c70cf7045a03020aa908af0a170af3090d08e907cf02e60618040d00870bef045e0c3d011102f80bf406ee01e905c1073a02a508500b550af6074b0ca902a509a907710d24084a040a0b7d06a700a30b74037205d80c8d0d4508c40a5f0c9a054e01690cd2079406f3095f0e0c0cce02f2086b0380007f0c490a8e013a0db401d909400b100d230dfb01900d7408da01090537069002af073003c402b301dd0adf0414037203de076502fe04c50b5d09a50a6b02250b440a8f0c9202b205b704e50dbe02f0091d037602e4077b0c8a04d105c60c8b01e10ca00be70aa1097801c40d7d0c3107b90442053e01a106240029048507650ca70d8007b90ded07ba038a0ac30c2a0de90b5a07eb07b7008707b00de006ec00e305100525056f084d070c006e096407eb0a950c8007c207fb00820df205da0b8e05f1047d04cf0ba70b58097a09c409d10ade0e080d4e075a0425079b00e205b604ed033d02500301089c02fc004600c20dc104f506f105cb00580b1204ad05a80aea04fd0074022d06f90165028a026c02ea011c08d8093203d903400df5060c02160008040b01d507f00c560c7406c908ac0779041f07f80a12071905c902e6058c07f5091708c80aa50cc10d17004c0172009e04660ce009d60dbc02760e1101bd007d0b2b02b509a40dc30a5609ce01bd068f05b104290100088301960e010022003d0c3800d5040e046606a7099400e00707064603b6094a08d902bf0def07df02d300e80ce704db04b900b903560bf30665061c096801d10853008e0555003e088f063309480b6a04f40c470b7206820b32092c0d3409ce023300060b7e04da028b01a6063001dd027d0c4909a6002205400d130cdb06cb079201810a7d038d02d2050d05e007bc0b73045408a60a4e085c07160a03086104fc0aa3070b016a0c42036604eb0bda006e091a08db06b3056002d2051506b201ff07380a2a025f03fa00d206c703b00a02065c00e90d7e029409560bf50a9406240d1b0dde00f802b200260ac50d3a0bba09c00b7506ed03a009bf074103530d3901cb06750ac4000d05650b990cdc0118063d0273030302ed06ef0b6a04be0a940b9f006e067208db01e4046701700ac60ab004e9089f03c803350cc9082900150bff0b8b0369029d0d4a0995005e00720a2005a50d850acd084403620823049c0a2402ee04a309f00b17084107c9082003e300b302c604a004e00176
private def sp761_f5 : Nat := unpackTree pSplits10 kSplits10 0xa4306c802f107b5039a02ea02a302060a0308d1068f0b840c510d20050103200747003a06dc0bd601ed05010bb00dde019602a504610959015309f70b420584002c0635038705e20c7b06c605300dff03b00231056e08b40c35076505cc05ec02200bca08540a5d03920a8808020d7c06b808240c0c061603b70a4802ab01f806330c5905e502cb0df805f4036a0514052e0133060a007206c9086d077808e507930162071b01660163002105890ac3080107750289036603ee028e026a099f0d0907160271075c00950185096b0666050905f00a61062709af0b190be80067023a04c809070d4a0dd50bcf0dad04e00b5f0a820d640b74091303c808330ba5062401e405c40c830aa90c0b087309dd0a9502840118047e05d70b6f05990d8208640d0104f206a801f50d4a00f509f50ae7072d006f080408c108920000055f04bf0b8601c90479040800f70be1015300470020073c0a6b01420869097303d9087c00cf0cec062708280899099d0ac109a207be021908ae03420e0b0d7a02ea07d3077804c4043c08070be606fe0dd5054d0a7e0da504910dba0a0200830e1505c101bd0c6c08b207a1009e08030d5c0c530b51063e010403780a4d041b0a7b01a9004d074e0a110cd703cf0224033f053908970c0e0d9a019a032f05d50d9001ba0ad4008e024701a90a1b00ce049b0520020800af0ab70b3007a502da03e10bb00bcc046c0bdc0d310c500cf9018b03d5024f037b0451018207880a1b078c00be034f0b740a4701d90d640c9a096e00aa075b06000371035b060807f904a408da0a3a026c0479078c01710acc07b9091c05b7038504590ceb0d0200c5080d0a7309540abf0a580b7406ad0a2a090802180cd609ed0b64038200a700e509bb06690b1b0d910d010c1b07bc0c8102cd0c77033b0bdf086c042e0c2202970b510d4b090809230b1603f708230de40d79028e0433040307a40a150cc106a6061001250ba3063e0c60084e03ce0c0e06ad03df04db09d10c1701200b1503c9039a0a4c022e091b06e50c76003e05750578092e00fb04120c98083e04110b76060f0420072c0d93036107d004d203a403db0df706f2006f0d5c08a001270c9d0956076c04ec00f004d508830b6501810ab10ba105b70d4c04fc041401a8079f09510a9f01a0075d07d103df0c1e0cf109be0cc60dec09430001037b0b120c1d0a820c3306fb050307c403e0086d0b0603b007f2032b0e0208ec016e0b5900d60744035c0b4d06030ddb077801300c34081b09d201bb05a1090f02b1079b08240ad00d8c06790c9105f1019b0606020000430280064b0d91048a09e806820548008b00f20c1901c00d1000ec0b7b069e0b3a0d470b360b2506cb0223057800c709a20db50d78069a0723063c061609fe088504110919088303ff0a980cf80ae60714018305ae088006f6050003640470002604c209420b2b05f308b90b3c096d060a039e086b03b203c101a302dc05890df408ed02ba07c50d050c9e02ff0b7808670779055e0c9c0d86072f0a51081f048003e902eb0af3081a005905300c0703ad0407061a0cae0772029609bf0d140c6c086f08eb0bda06a50696056d07a002190c410b3704430278076c087305bb07400b470866085f0d710886080003c70b9a02b206dd035808bf01c008240d6306b102f70d070ca208c107530b5c03b20dc1076208cc0b6006ff04d30ca305060d9d01a401d60843085a0200014f0be80d93022a044e0a920a7001530ccb0c0601a005c40b58065f019608cd053204270d9d07fd04d70a15075203ca0d75038908a400ac05bf076805f500c5078406f90a810b46025d022808af03120b9b05f2099a06be02600393084a086803820b2e0b2e0917014906780a4303f407d90d0900ce035e07ab09620af9050a0d540b2f026a02a50603069005fb07a708f7013603a10aad0b9c06cf035902ae0835026f088109160986020101fb02a507590b090b08012f07210821006502fd0a1c03850ced01ab038c0433034c0c55031b09570ccb046700e30bd7046208430b120722029104db00280a930ac107b80df50a680db2074e03d301ad0e110d9a0d9002b708ac0e0a028c03b5063e020d036d082707270107
private def sp761_f10 : Nat := unpackTree pSplits10 kSplits10 0x2490d060b860b0f04f907f20b4805d7053e057906030cba01910bb902ca09d40a7c0c100a320bff04a503ff05c6029501370bd108a003730c490b4806a3032d0c810bef043e0e110a970c5709400cf708bd01e2045d0ca600a402d10c78038202370637033a0259079a037e0081077b0c7e0c29065b00770a5e08be0d0c0dad043b0806072706a80771064206050dbf083a0c920e0806200496034d06430ab10593066505b601b8045f091f0aee03520b310d1a06c30b1904e5004f02c90134069006c80c6500fb00bc0168010e03d102af0c8d07770010024c0b4d098503070c10039306340d9d046d09cc086306ed010b06dd068203ab039308e20bf90bdf0b700d2a087d001f09530137064a03c50843053a06b7004a040b079d047f07490bc30bda07d40b03012b05310cc2062307c5047e046f07f003da0d79070b08eb013307f007d10140060b0595077702f00b1c034a03f8002d0d7607cc04ef0d940b920af408db0c990c3f02ca00d600900c9e09800986076100d009de0d230b53052601b50c4a0d7d096c07b4095d08f70b7d06a80672086e010709d905e507790b2f09c80c0c05e409e605e207280ac703bb0b09079506480d4e011405360b38074509410b6200f30b89003b05ef00b30ba302ef010e08920a1a0ab8015f01d109e509e501480d280092090b0a070b3100dc024605d6069f0703010d0740081a0a4a074607c102fa08850db103e00d1506680c6d058a0ac90b8104d300d80d050a150de30594056c02a30066017e0ae00db30ac1093a03230ad70de909c7093905eb0ac20d0800d00bb104e30da101c3004b092304a00c3d0ce5067d0013068205310a6700ae0257090f0e0d07c3020e0d340bff05ba01680446039508b90d8e07970e160dd2077007040dcf0550009900fb028c00ea03230ad703b20acb0d2a087c0a65018d095c024202f4099b098a067a025c015402400d840608000b07a407480dc80c2f038a032702830a8a0a230ab40cd103340e15046407bd05ac0b2706c20d600a180c8c04610d850b3905420d8b046007df03930a290b7704320ac201d109be029805ae0587088e00da0744038502f603ce02bf0a3206650a5408e501970c720bed08830a9e005c03a60cf201f700cf068d068e084606d403bb05d904f205e2093f0794089105c40a9c019b075a090303190cf808ab09ff03a00a47037c096a0c0c0df0008002c609f4022603140bb20591078c02270c5e04af0b9e0bee04ec024302d40c30040805be0db901d80c620b140363080d03dc04ef01d00d73043e00b3029305dd084b07570d2a09c00513052e0abb0d1b084402c4054806b204340312019f0bc102e70db90c0405ec04fb023404b6084d043a047d02b3070505e6006706c5049c0075099b08d30ca40dc00d0f059006ca0c4a09b30268074102420b7602b700700ded0411029a04d900d30762072103240020026b0778004d0c830084035f0297092809d105e9045707dd03e60d0b02150af901f008a20db50a2d014a038d0dee00c905d2006307a80b27098406e202850a5b06e400530185067502e90ac001a70e0f08bd09a0093b00d10573024905d7010709de08b4054605bd04400bfa0201099b056100e203d4050b0d3e05d0082c0d670793036909e70d1d008008ed0cb0089c08a4003f0164054f0b1a031009730ade0cf70de303f404610d000981096f0ad90d4901ef05c80dea02ae08b00dc503410952059004b000aa0b4601530a5f0031013706d204f60cb10378056e00a208f0017d003f009a0d3b0a4806bd092101ea013204c60d7d09af08f90b2d0cbc0d0d0cb905c90df40255030500bc00270a5c04500d8d0a520967006f007606240aeb0d8f0b7a01620ca90c2006e8017f0317018b013f06ac00b70cb209650134069102340794037c042e00eb01e00122023f0a4e02eb020d05d30be003e80a53087707ed012706680777027e00c207d0016402720cb4061c045f08b1092e03a5045007b40b110c3c08740079002106d000070dcc043f088101a7091f04d5022e07970321087903c7036b0c9f06c30657076f07fa00cd0bf50a0c0b0603970835009e0c440001071b081705de07cf09ae062a0260027608a9
private def sp761_f11 : Nat := unpackTree pSplits10 kSplits10 0x24d0b06082f025d01c801e80142067d06f80568088d04f9069c069c01e208a10bed05bb0176064200b2041601350bcf04fc009a098501ca066100b10984049d00230c0004560686038803ce0d1500630b60085e0ba90b2203390df704550d47048c061102f802c401ac033b0d7c091406ed02fb061d0d070c3e064305250d1f0a16044d043b085f08fc0cb30ad804cf0db40b440aa504cc03f209790aa50a1909170ca801690308085502170dbb082503ff0bbe020004c7019d05160425038c0b5f038c055c0ccb06a60b0307ce08b60bd50c1f083c06360a4502a50d1800320840014a0b7609ab0add086a0008067e055306020993073707f2029b01f405ae0ba204330a4708200df001f50c6908700b760835084e08e2012303e00ac409030a640bd9088c0343035e0deb09b60190044f09580c5c0022070909e700b8016b08a105fe091a01f605da05650b910494010200480c0101f10d760b6f05ea06f101f2089702f9056f0c190a81020a077c0c500491067206d800df0a16054b08a705e204bf0de704e202a601a2077d0983073d0cef09380c2f05ba0ba8044805e3054a011103bb0c8600790df201af052800f009650b4f0ad60411054c017e06fc039f0103086b08600a2d05dc09db07550d7709180314006f042d07490aa3080d00c705d507a00ce7040502860aef088004d00a7d049b05430deb03d20d39024d041306e20b030c6600c408b007550bf7080f0138028607d605360aa300cf05b403f000f605ea03c50c4f01c8022205e704140d510d4702650c6705da01a604bd009408b501ee07e3068c06960de6053b091d043a04310b280914030d0c5e029801ae0a1705a0058109c609e305920c9005e000a709af0270074d05b002ef02fa08c90dbf025207030b83076c0784024406c00329073006c409d00d3706e2019e05bd0b5a01d203e50c0a0cdb07e6098e08ea0041015b089b0d540b580835002c065f0d79042900cc0d6202cf0da60a0108c90d6f05300be200ff02e50a10028704ac0a120bb103e40252000805a1049902a5005b0b2701b8083e0b270ce302e1028209f500af0b30018c0dc9040c0d2002000cf00aaf0b3d05a100440121029801ea06ab07cb03bd06d00bd30b7209640a0905470bec004303860c4f033d0d900dfa05240d9e0021021a0d070935051d032d0864088e0b4407b9070c07b2011302f90c5802c906f90a8f050b06a1039604bd080306e901a30cbb02b50b4e04b10ba4019d031a0737004f059100e0025f00e70684097b076c0b1207d10084057b0aa109c90d620b58081e01e4016c067f0398039603a60187027302f708e30b28096a0869034907da02910925092809bb02500d9c00910da1079d0786020203540b5608210c2b01f90776019109620de303e20ae008be0579046b029c044c0190025606cb00800c340b590c7309f505350c040746021208f909530e100a0105ac00360112045203de000207620876006e0b7507cb067106e10583066f0bca09ae046702b5024f0b340c01088b007103ea008309aa0a8f09ee01b60034023b02760d120b9803780b3c0b4c074308f20c0d02360b760bc703a907a8098d0320027d0dc4047a0ccd061906800875031f00fe0c8109790bc603350977052a051a04ed0165096b06ee04470d4e082e06f9020108f408480cbd0bff0bba033201f503ac00630c9009560db50d140de70c1b0bf40b97070600f1032c04800c9c028703b70b6d053e05e001550ba0094c05400bb108fb0b210d4b027b03c9043f07df0747095309240a83032405a80cd50a510c9102ae027c00d10d6a09f10e0b056e054b05be015b076c0522028406000e160cf604c90b2c040d01bd0b93018404dd05e30dad0cfa0174092908f107940596093701d50b57065500630c620550044e0d4905d100e700ab075e0a4402e6053302420473011208f7024a027c004809800541016003fc055906d508af0af60622078c065d013903b7060309c2032a0808055f03a703940b4e0c2704610b2b05cf08b4042f04740cae05c8073003cb00e3056703e0080207d70322005b0374090e0436042106540278052108df016b0dc708e6090c0a6309820cde07140316052809cc0d33
private def sp761_f22 : Nat := unpackTree pSplits10 kSplits10 0xd560da004730a5c04790562005409d10aa10af207f80d5c044a07530756060102f508b605b0034b04d5044404d906ce02420d050d530740069708010bb506f30dd0074f0a5f06350319069704a906130a190505092f074c0a7909960656010208d2059002210c5a0cb301550e0606a100150b7f07ef08b608ae06cb0c6600c105d70d0b05ba07c8052a02ee0a0e0a9c074e0348099706720d1c032005810b83053a04850d1e07df07ae0a05067409a704b1080600dd091b0aa3059009a707f3050401190ddd0551087e0007060e02f602b80ce502ff0099005607890ce808cf00e609b109690c6808a90067039602b40086090209b3064d0805022b03f10b9609a3082d020c04f60cac06b90ad000f5020b05ae09370c7d085b019e0a0503ee0309024b0687003108a402710107089609700647026900bc0617026e0b800ca403840b9a00a402ec0a1a0c130d6907a800f204c2075d022f051001a5087a0691043505bc0458015a00430c890140056802d6045100cb0489025809b90beb01bb0c66086f0637091508db009802fd07100060019707b1014d06a80d75094c012d023a066b01db043a027c04fc009e0a6807b20a3e0645047201b004460a5e09ef00470cf3093306560b26030a0438000802fb01e90d160b870d8e0bf5036b08e00d5606190cfd0922001a070504650bd3062f04c7051e0a9e028802fb03a505e105e804c1043706aa0d6708410c1c082c08e609b205ec0006095200e0008f071e094a0b9b0bd009e2080b04c90da5000e02a20960018005700817070208430ce2019e0c3a0a67017c08850b570cba0a4a085207700a7d0cb7093704cb031107c1028b006109de069b09b30ac909c6078c0ad0016b04970093013506e50262098907ac04c003ac084409a60ac90d3b03ce06ac0e16043305a00d3603f505a8042c0cb80812028d0b03026e032a020a038d07980afb02500a9d03a408aa014805170bcd04c204fc0c05005c028c00ec01410c8e0dab081302fc03c209cf0d3d03f007b709f104da062f035f00580122097207220db700540c290ac702cc0b9a0daf0516073d065a0c2e06ec0a8a066808c30b9005a50b5b098a02d50c500c3c0a3c021102ce0016003d00540da00b520638048d09880de402c106ce009c01be0991071b031d0015070208780add0cf00b4f0c14040308ee056e00ab05f50301019101150845089f0c4d005a08680ce3091a03cc07d60b0307f501650ced01e9009205db07940569035407c20145016005cd0a2808680cc807560c5a08f609260b4306f7051804de0dce054b0b4d0a0407e207b6038805070b080c24068f0b6200820b230d6a080a0bdb0583065704da0d6d0e0f08c3083b034400760c330759055c00cc01100bff02910d7107bd03060ac1020504e009b406170aa70e0a06d10344004e0bcf02150ad3004c0c6008720a950be70ccc037206ee004b025d02a8060d033205370864028409500bb606b40320057302a30c8b0070035000860a0c0b9f079f07a0050501e5093a026406e80a7708660a710dda0d450a7d0d9e09b6094b040000660ac808f905b4085d009a03540d700b2e01bf09410d65095b0c6904ee00fc037107e4044001f3040d00110133050001cb08d40509018c0d8009de096e0c960dfb05420a420bbe02dd018e0c13072a0b9e0a940a0b022a0d8c04580c4d04cd0cbd0362087807110975078b05c60a6d090d03db05a2083f004a08e203320abe05fc02b60479053800dc0ceb0838098009870c3604ae090f095203db05e10d15014e08fa09280324090104d20bab0217049f080507d1053a0d26064009600d5508c50a3601a10a2907df0bc607c409750ba00cf2021b0a8e03b208cc04810c830471067f08e702ab0383097401740b2304390bdd0698000c098806300cee0bb100f00b52054b0b76065d0759020f0d5f056c0c9a06540d3b07420a6a00de060009a703bf080c09fc064306000a4c0b5a06ab058b0cf30ccd060507e7081f0d7e0b7d0b720cc2015c0786062f0a3b0a4c0883029e01b20ceb074105f106b10689050503ea042200b602da065302ef0bb100e707b8071e038a091704010cfb0bf50cbb0ae9087d0252052206df02af0d79
private def sp761_f23 : Nat := unpackTree pSplits10 kSplits10 0xced07be0093055d0ac60cb90617026304df037f075a079501ae0637020b0c8305490da80413076f06430bdf0a1f09f207de05d9092e07e5012c03280bca0a6702af0cbe066900de019c04990a3b03220ce1005903f600040c2f0dbc08230d8006f0024d0b950a3c07a100120d32025706c506a102c108410cd50d3904410a8a04090987088a0905039104a30019033606d500fc0ba907b507ca054d09cb00ae0247032808c008100d1205e7058203e20c600c0607850cc209160c2806730d9b0a7e04480640043d02c307e809e9083a090a0a0309aa0d2b061d07a602b90d7b00ed00b90d540c68083e00b90260029b05d30de506a10cec09a002550abc0dda0266030f004f072c02fb01ce0d5006d90b890c1604d2029a02c702c7043c09eb072606ec016f0ade0d3706b209ab05490b58062103d50d8402c7096d03080c55062a06f8060b0870084a09f1018a0085016e0978076a00fa0027042a0dbf0aca01ad070f081801120c37037105e201640a8d084b03d40cd306fd03c903990d5d0bf40a6d0da706b204db0cb206180a2f0778089406d8029708e6047003a50aae07b70cee01110a1e0a7d0082064c08c506a60c1e0aba04ae03870cd10124093e05d6073103a90db00365074d0a6e02b2013307870910014f00150a5c077e0e0a024a02ff0192054203960d7404b90dab06730b3f043b01f60d1c04f80c9d0c4b060c0abe0c42016a06e30ba608580d4e07cd0af505d70adc0739076d0a8d0db5010004b5074a0b2606fb063f098901300d640cca0cbc070b018d0d8b021d0b39040c040e063a05b7052906df08970cd0017001310b3008360da306fa032f03090c2f0192008408e20918002703090bf50c570a7b0c980cb902d1059b0bc5044505ec096806f9014b0c7809a304630ccb0b640ace057c0b3a04cc09a40b990d5007d10cad038c008904590cf309cc0cce04440ada02ce007e0b1805c80b010ab6006d0bfe03ca086905b80e1008e30b490a3b05740bcc02b80cc80c8605ce01ed064a04f7061d0ded078a0a5808ff066e0b050a5b086c088608eb09ae017e07f0064d0dcf0763054d00a602a80baa0b810e1202b4025203280004065002d204530a86022e05540187038a043f0b9c0826053b09e500ee08820299056a09cd016708e301000a6d0e13086b062e0c1908520a2208ae090c07250a460dab08960c0d006f01520bdf04ea0df200eb07cc016909260d4d0003019d09b30b5708c00c900448025709240c9609c20a1807780a200c6f05490b5d013008a30bc40d5b02920cb30a96033202b9075b04e50c080aa302c106a206ef052204b7037009970c910844029900c506ea0b94050703ee031c0b7c0d0909fc00e706c60546035e09a90dcd0ad7012f0a53089201d70a0606c008ec0a4404510d0505e30b4e0c78076305260349019f078f0ab500950d1603a9075606f803b90282078d06c900b10de00a3a0dc00438060e0931037104760a78097e02b1027b067e082102ce06090d2c0d7206d204b20da10c550a520d8e007a015707e607b208cb0109091d0b3d05bf09d502ed0c1300470a1a07c5024d0a8500d404de07180a4803170d9f0d9b0d9a07ea0da50414038709e606e10bb901190d1008a703630b2d022b06c0017201060d230af905a10c9d0291048f0d810bae030302710d6304490aaa06dd0b9e08130c930dba0283041305ae00f802860d3b045d00260207054e0ddd0c650a0c058102e3000d06810da4080809e40c0009cf08310db10081061e097309d108a50330090004710c1e0c1a0bb101ed06430abe0b9109aa056b04e70b040d0908060a5303420227000501e800a502f90275048e039a0ad30a9c0d2f0827017509a1050f08b7000b050104330abd0aa909e101910ddf0b800c2008b7033b0da906be0d9906b704280183036503d80d1607b3064700d901d80d6c0ca407e0034508cd054800870a830cb7045a089d07b104a508df02820be6018d092106b2023101bc0d310b9b041a030c00e003a103d809ec02ee03e00037017a095a0c350375039c09fb00a903330d550bac0ab70d88047209f30c36054c08150087047d0a7707c5026807fd0de403340a3601f702eb063d06ec0e16
private def sp761_f46 : Nat := unpackTree pSplits10 kSplits10 0x64809f604c80c0c0bd905c204bc0b2c0903006f057901d20ade07870ac20bd80d9901d70d6608380b6009a60047097501c502c20b44042a08f204f501b90a6604910856091209b8048800ae010707930a8f040408cb05310c1d05f907870a980ae902950157040504a00a360b6305e4078e089107810cd106210a0c0043055007a2065908df0a9809740a03024a05eb00f904ed019e0d1b0e0a0d8b00c50257088e0403023706d907120a5c02320d6e03350168074b00e10d7001ed09990a0705e300c906c405c2012d0990082308730a36011e002d098b0246044104cf00270a87074b07370152024f01b007240d7f05620d4004bc06bf003f06b70a8d0a610ccb07bc03090d660cf508aa054e0269034d0244020b021e02bb007d071a0b2d0a8007bd0309085e082b09dc00ca073e097e0083041a00770d060bd100e1072e05ae066005690a0100290ad3066901660889041802d901c7063b0c640b9704b502be005a0b170a86033d02d006560dfa0de8076e042906940ac105c3012e0dd30dbd081402cc08f80a7a089d0b93039e086801e90de308fd0ac800b9066d0382081c03e808dc04ff07a80bc3086e0736018a0bdd04aa0aa00adb074d09df0274021707680df80118001808170d6f0799089902b405b70c560c5900ce0b80085d03b3032a0d66000f0660066300c70bc3077600160ab203b6023c02e00b4906cc09ac0afc0b37039401060cf50b290d9e035f0de90290024c0ad2077f0170071a0799079a053e071704b308eb0a0508e506820da90dc2080d0cef047401b50710076b09bf0b860e0d055f002c00ea04e203e705550689001c098600a2096e0d32013d08970a73091601e004f606db00bf06cf008409bd098101730111082009cf039007ba0a050dd30358058e0c1007f0050a0c7e0cd601a50cdc03ff01920a7c034200160437080f036d03f805b30cd70d0904a30142069c020c06fd0d5a023c0ca8032205cf0ce60093051307ba03b40d4f090e0df207ab0d1807bf0c650d4e094f026908bf02890bf109d3095b066e0c6306100a4702c6049b0cb6057b0389077c0d550dd406b20a790059096404cd0c54068801e90c150d1d0bae07b104aa0a2d021d036106f903ae0b020cfb0886006d0cc5007f040c007103710d5a054302ef058402650872097503ed01450d280db202310b200754014f00ad044b09a3056d05f504f509d600eb0109074206e20a4e070b0e12011403a50000082704c20ac7092002fa0c70066205f500cb0913022d0da30610021e0c7f02650c1c0c020d0009fd059d047b05f402680d5501d2099106b603c306c5055f013408be018a029706080a160cd607bc086107760b1d033308cf088b0d93005104a609fd0bbd0cc50a3f07f00bf2069e09ed060c02b603800b340b2d0082014309e701fb035b0a0d05df09a8087205fb05720e16094f014b0a370ac609c802da080c0b7b05ff07c30552005e0386017c0b000bdf014f0159032f0c460032057c02350b43039603fa098f0a760cc30c070a070a250c8e032b023c03840481091e0d5a057203c504e8062a0aaa03630bd009b1005f033d00c202ab04b0032505f50c03075b04e504a40b52079b0aea05630c8a0c560938031606d30819078a0ac30dad01270bff0d2c01e40c970c8504ac0be80dfd020a00330e120679023c07150b2404cf02960483099c091601af08a202940bab045f0a1201360a5203420d1808100327069f08610c8b03ef025d036b0c3d0a350471043c0c0c083b0461084905af0be00c670e0a09e70a7b018c09f0033002a7099f091a0c36056401bf062102c409e807b408a00d8907e8015d052c0276096d0c810234070f09c2041507a505da05fd047807140d7e0513095303cc0917029308c303d50d9209180df705b302040619041b0574070203dc0cb607ba0b400abf065d0ba20ac008a80188033d02d70b4202650a060cb70c38046d0a07085f064603140cc801ee004c0d430bb9015c01fe0daf08700c69071207c601e80bec060301e40c5e041809ab095502c406f904800781079b03a705a100e000c40a2a00000dc30b990ce50ab9029607f906580263017102e60cde015f05b80c36030a0b0e0594071d
private def sp761_f92 : Nat := unpackTree pSplits10 kSplits10 0x1ce063f066e0afe077803050a090d0607f00a3f0a0005920add05b003f2018105ca05640a550ce3093f0480086e01c5079907d60182094e0314014f094a00f20a8d0aab09130226007f097a0a8e0c9301700df30b1202ab04ac0bb0038405f20ab8009c02c30872019c098505f2066b02c10307065d0a610239071204ae0a5f0af906dc09b7081b0d330d5d043a069c04190db70da0017200b5065e05e006f603ed03d6014101f80da40775031401110383035a075301170a7606b20e07029605b102b40d8e010301cd07d608db09310565041e095d0d390ce80a93010e05cf0cef041e0ae10cec08a20c2a002d04920c550e0c0de50d690df104f90a500c6607990b55063a0223030f0c130ab106080cd203ce02d3037c0d5205d50d6f0cfe08b1013200d40bd900a1018a0608006904550bc302b20de5075a0d0d0ba605020b4903210bdc0de80b4c043907f10dd20c6a01370264033e081600cd0bdc05cc0a1b079e0913077209e50d2b0ac10de50a9a019e0bac0bcc081200ac07300cce0c9b0a5d07ef06ea0cd509d1076f0774075d098301a7019b0d220529045f055804240cd60966024c04ad0bb40db403fa05c400cd0897051807ff0a460a900a1605ce006405b6012b078e0cd102b3039700ce012f0599050e030207700d0c0d5305570d6e0ae20dd302a3089a04f30a230662097806e500f50b6d0680009008dd08e30a6b091a0c390c870172059e069c06140d4b0a41014f0bda05b306b30a21022e09ea0b0f0c510cc90d8708bd091d0dd3092607b603b70bcb0cfe04ac0b89080c0397010303570b5206b807d20d46041f02cd029201e203e708300993006108e8007804b802590c580307024000d801cb040a007f0deb05ac009a0c70012103d30322011a007f0c2f05c505190a98074d02da034006a002c20d7c0b8b0c4e0665087c0bf201f90536080a08150b1f04170bc706da058d095509510c8106f203e909ca0a83096b05e0051b0b3806f40b8f0379083b00c9004405b707800ca90af40b1004840b5807910c950ae7030709c90d7d081501ed0af402d303f40d350c5607f902a805110b040c180a1a062804190c5206d005260e00063c0b73035a075c0878001007520af809f00af403170cf300690924066708540b2a0abf078c086907c90a1d028307d20cc90557031a0a8709640a6900910e000db0052f098107a7079a007f00ff0c6f0b470bea015703bb038607eb0bb1052a0df2007f0af70cc90820008e05a30b2c03ae07300877041704930d2704a0054c051504e5095902e908470436011f08de0524031e0d7208b5094b0d3c0ce6080808790ba805a20923002b01480ce60785027606d805e509930867039c03e006f30c42046105b9051d09c5093d00b50c3009dc04f300970bd20d6d097104b4088608750ad101720d310dae01fb014a09b104360095055c01ee053207ef010502410bd7045a021001ed04d80555094e03020bb506400cfc074a02fe0908034b01800626088000c7054007ad0072011d0bb30b3b069b0aed001109810a0e09ba0010073a02310d4200ce0a4b0a7b0909039208c20a9c08880235012402be00330031022203b205a80c900bea0c1b0a3d0d30051b029f0b2c0a460c78056602b60cb800f50ba10dc70d7500f3036b07410a8e016a0bbc034e047b08280bf6006d0a2509ba0bee0acb003707010144098c0b9c0ca60acb0ce30621033607b40b970d7d0b900b660a100a34088e02710d35006d0a3f0b0708f40c8f06b2032a0d1302c5096809470890041b04a20295051c0b4c04710cf701e20c9b02dd09ca0cc00d7d06170993045906220cf20379054c060503f503e3041904f50b720d4c08b905a605a50ada04d10c2d0ba7036d0b7708e3034a05d607b805f702a60a7605a500b805d80aa603c7046e004503e10a690711016f06a007d203ba07ec0886045303fc097e02aa07720d350beb0afd09b00b270dab0e070d7e0c4d0503006d08aa0a3d0ad008730d0402c208e7063903860bef0624045001680d9301d20c06072b026c01af0dce00d906350c1705d30a2f07260ce80b9a03c90252021d0a16024e0cb308a60297076c0d69031f03630243085b015e0c6d0a9b02f0
private def sp761_f93 : Nat := unpackTree pSplits10 kSplits10 0xa105bd0a030c7004e60a6408fb02d6039c0b0c08f709b80326067b0b390bac04ea0b2f068b077c085d08690035012502b409e80cb408450c0608300b9004dd0a2d05e307260a79049c06a5082b0b23057b06ae093102e4068f075d0172032a07d8071a086d0577095d07ba09ba0c7505ac06a40b28016b0c1006320bbd085606f60843058c07fe038a0c09018f095b0a1b033308e80b0a094d0cf708b9086d08520333052a0ca5021200750c430b9503d70b5f0c5f038d0da502b80872052a043308bc05500bbd0c10029b0ba70787084c047209330ad0013e0425073a046607ac08480dd706ae066f0cea057b00e80ba300470654033804bc065e080a0c58052600840233072d066b027f0c6e00660a0b0d42085b02c708420d960be40d3407ab05620a750b5208bf0c3f01ad039406d104920aff0aaf0332048703a30ce4020a0a9c09ea060902c505b70750099c044c08910361071402e106b90b34031d00cd0c8d0157046e0a1f00c4063c00290baa044902c1061a090a033a035a0d5d080a095f0b3306ff0d5d014e015c0188068a015c04a70965052106c6063f0b63065c000804910d4806d9037e034703d5039104810b7e099e0b32053304d208860b3a0bc5064c059c004801cc0a4609a5069f013a06820c3903e903f503f403b307420ac40d7f0b710bfe000d008a086606b10db5049d076d01e40d56056601eb06d80d4106110297061c02990a4f05b309430663079300db005806b905b909270b930a150cf3054b081703c3034906980d1909ae007f061106e800790612024e05cc01620d2d060b081f097a0b250a12039907e300be03730658039f07d103d806fa00f00c260a9b04c201500aad06a901e10d090a6b032c016e09530a8403d50a250a6b0cce07ab0e1500d60cfc03030bce002407f1053604fe0a9a051f0138036c0692056006560bbc07070c200d5f0d540345057f08c008df00510bc20b53033108840af9003d05550109057300ad077503f9033b0de508050ab9094b0ade004d0c6e038601430b7107fd026c051405cb00910a8a046d01a2079c00580b8e064308970c0708c8016b010e073906f30cad00a30095067b043e08340d9a0755037c0b7f0205021e0e0a051a0b7a0af5024e055802cc06e60d3b069001ac0d080a7208e105570cc30a010b53047a04e7004206b908f807a20d70070300130b0d029b06ba03dd072a090b05950980020c0d550dfb0c6000ec0a3e07f305210acb01360bea03ed07fd042c0dcf00c9071a031f012e0b320d8702010a1608200b0f0d250a4e07ac0b8706bd021708520c4701be0c1d008c00ff027f033900b7080f07c808f404d50cab0528098102700ac206b70d3709220cff04380d8c06a50cc807fb0b7f04d303110a93067e05c309310005071f09e7029209fb0de205ad025300df030d09d207a10ac1065a084004dc03bb006d00f00b710d850d7504cd02260b4e0331050508be03ec02fc0cf70353014507f00db304db06c6042f0d710bed033606e60a900af108d700920d2303b8033006ee081e0d1d072a084502450add08160b02081601230ad30c7f00960dad0a420a9c0756081705360c9a0a17003f06f7043c0c8900de0d73027f0c4b01d405ef08960a02079b0b5c0a1e054e0a780389051e0a3709b70413050304ca084a07ae008c050f003005db0c6e0c6401cf05da022207c0099202110db00c3c05f40d1e070e07df0015072c01e10a56043501a2032b062a095508b004a102230a01018f0996026903740c090ad602c40bc405850c880a600c5b05ba0c7004fa0328090703db0da5095f03080834007306fe0cbc019d01760bf50d170cf4066402a2088003890b4a0df304640b3d01bd037d01d304880a8e0410088f038903a90baf0b0b09300afb0b790b050caf0af50b1b00d308dd091a0a8f08cd03b40e0909bf027a0dcc06900a1b00c200dc044b07650029043f0dbc08630a7b0ce80a8e09fb08bb0068025808a80e160195013d098d04c606d50ddb0921056a0e010702058f0d210a9e0d6f010c00270066062c08a20afe01df080b09b10245055e084a02200b89031803780ce700840ac106df01c4090f0a4c00c5062307ee07420341011d0693
private def sp761_f186 : Nat := unpackTree pSplits10 kSplits10 0x217022c025309ef06e402f70375088f00a4076c02510d6e0a8f087d0b0e039b09530ac2065f0a44082b007f084c06910d740def0a65040e09ac02850bd80ac403070dba02a30d490c410c440ad807fd0792006b08170ac00b53001f004a0bec013c0d4f0dc303f60d610799026c03d706a20b3e08180a2b0c380d5309a607a0014f0c3406550c9807ef001308070a420dd0016605cc06bc0a3e03c802a4056f00e209c50ce80dfd05150d2302580ab504a705880b170bf601170bbc00ea093f085808b608ff0a80051609c90cd002ca089d025c0bb809d00d2d002b001002000bc30ce00ca30c52070700000819057d011b02290cf20cfe08ef01e207db0a5a0d4c0063039304140aeb01bb02e603d3062601640be90d1e01eb01bd002f0df50c430dcd033c0b91040f05a00a9605ec036303880700080a0adf0d7c03d1008f021b0379095807640afc001302770ce00c0f0abc00b801760df009540e020ded02bc0a6c08e701c80a55031a0c33084b07080aac034407f90d9e03fd0bc9062509a60c230067072b04050c3b071108e30a01098e0499002902fb0d3906d506bb0d0b03510bc80dbc01520b5b08e60d9305cc0b86018908980de6067a008d06a108a204270032026403b0064c03070aef0b9402b6022503e3082405810ae4071c072908160829038700660b5b07f90a8506960d050d920da1053b096700de0951071200b901a101ea01c308ff01e80e1001da0a970aa9057502ec09fd011003410436047f00900d88028006030c740c9f0a0706920cac0dd706d107c708d50c8d061d02b9017b0ddb07f5052a01f80597005f0895033304320cb203520cf4025a00d408980c3809bb020800b70d56053f076f098d090d038c083d0c5009f000af08df057707e100340597059d09bf084607c903ab02bd077204d10452088900c7052009000c7301830a5e0c4d06b508ad017209ee0948004e0c0805fc05a109ba03a008ec0a050285052f074100ba06c406ff0bb30b27072e063b01fb027900ca0c4c0c050550034f0b190d410dd90bde0577045007cd088400920d5407b50046058f0b940a5905d9051308a70a9b087a07320b5a0da50d81099b00960b840c6d008f06020de8052e073a0b3d08b008eb07670a6b09d406a101d70b86023108cd0bc70b8a0d020c6108f903070705047f086e062d08540bcf000c0e0b095b0a1d06fb00da05980d3c07f20b63058e02cc0be805a90b8d0ce00457062e0a4907250b100493037a037b0d5e0a3e066805e80dce02a4048a09d900f20391086a00b703500837096503510381073d02990ae70200047706fc0b3f059b013e089b083f0cf300a106890051018408db0816046403e10650046d00260508031a076800d307af04a9067b0a500d310a4d0d840c800016049b0a470bfb01c8094906160adc0c4a0b2104c40484083e0a0b07a8062305c3052f0d0b09390c170a380229048f0d360da303e401150d9209a801be0b780cf1048f0bd50cad053703fe06dc099f08e3035408410637032700e60d250b8305eb0c09042906aa046102d003b701b505ee065406de07230cb603e902b104830802028c0ddb0a300db6027c029600d306fe0ab402dc0cb706810a9c0270007e01f801f200dc090d05d400ce0cc5078f0c59058f00620aca01c8081a03f00c1b0db805920a000105005400b20cf408aa039805130d010b8e083e04f008aa074e0a6f0057063901d704410d10099a003e04b409590a8e03ea0306057e0a7404640d8a04730c42064b0d160b3a00b5091d00120934054a00d80dda024908ee036c0ce20769006b09630d6005c80b6c031b0ba60c670063098b0a9006bd0b090b3c054000ac0228025c06860a2e07df08220a3006ca00ed0bbc02b6021d068d016c01bc0d2309af06c50a3f0751033b016a0d8308f80c6c091e09c70b5105e503cf093e089b06cb0ad50dbe0aa00bae0bd7097104ed045109e301170bba02c200fc02f20bca06360adf075f03d8074e0a630789082700c10ce40c9d08760dbd08a8036a0a4c047408b90506081f00180bcf022e00e20b160861003701e1045c06fe01180a480dac04880cc302660784055005150ded0a2f0cca04730441093f0bd40848
private def sp761_f187 : Nat := unpackTree pSplits10 kSplits10 0x14506bc051b0573018009ee089f0b88008c018d0de10126090607630b1f07050914069f074c045609f801930b410d890af0002f0da909e100fe096b04e60a9707b806ae0a5e014c07760ca20c1a03e80b9604da03b909f806c2071e0ae50dde0366061201cb0a740c350dec0ab8005e051805e2097a086d0d7c012e0b490d8b02990aa70c3702a60baf0028066a08dc050f07fd06b00aea06460a4c00e5004208b0040e013a0c940d7601d307430d2407aa08e80ba70a3d027206e2011806ee091e0444093d003807be0c36062c0d5702e804b209f103b7085c0689092902990683028d0d6a05e106340ce1023b05a40c7a0a350d820abe0ab80d2d0db200ee000804a0045a0531020e077807c40c21051706510b4d021c02c30ca3039d02e604bb095a0c63004d04560cd3009f041e0b33018706b405cd019302260bfd0cb70cc202e70d210c9c04bc06290a580b8b004804f0009b05510058083a0c8d03d0029e08a10617096d00940cbb06a9072b058407f6080e057402dd0b40070609bc038007870893077600f9075505ea02820ba0013309eb0def05d905330c380250059d00ed01f907aa0a0c00bb086304370973034306ee0084080b05ca08f901480750042b04430d98089a0e06010607bd075d003d02bf0a84021d00c30528007102f602e808d80a70015507260d52079200890133016f04b101910aee0408017403f609310a7a073707cc025b01760c59020c05a6076b08a20d4401470b8e02ff07bc0b7e03a30daf0da1039b012805e60dad00f40a7401b400230dec07420d9a08e702730dba05670a240437083c054800cb0d2209f3079f054d07990dba0df504d1021b0cc20733070309b90b25066805eb0c510db30671017b0310030802920b06056907a2015c025b0c9604ca04ff0d8f05430db9022503390df80caa00f10840088b087102e106eb010b0bc406280272068101ca07d60ba7093205520a9d089c050d0ddf000807da00ba0deb06e90bbe00be0d7a091801150ba106a1095d029c079d03a40b8d0d1c04fd0c8f009c00f90e0a06740cbe042408890a7501be06aa0225018b0d010d540c90053703f0020408b402ae016c08e6094c063203f803b60beb0df7075c04e70d7c072c05db0aef0db3022106ef04270d2f00f5091905b50b9903a001b509de06ce026c09f50817088c06d2062200a9018b08f80011025307b60a4e072d0b5308910d310bb6077d03500203094e0cb30919093409f409830417053806a007510c2401ba0afa08f5022607e108cb0a760cbc0d9502b3034a014a077f02e7080304110964076a046c02c502430831002e0c030999000c051206d802da05a301e605cc07140bb90350087701be0519065e06190344058a0d690418059303480b5a06900735053600ba074c0d1b03150bbd061f0620095c03ec09dd05530c92060800bb02770ac10cc50380024502da00ab0d3a006d03c6048600d108a50828062506e6004d0b9d00de05cb0a98092a0ae20c1707e80a0c0bb20cd4087007ff0bf002f00def011902280b600a7f02630d1804b30211094f0510005f054e0bb205fd024d0ae209e107430d8f04c40bf701a5030203bb075302bd0dec0e0a0aa604bb07b205ed040907ba08f60bd209f00dee0c7600ca084e04f001be08e5075a00f0077e08c20b0a0b23005300fa07a3036400120c2c0c98002e07dd0b5b02a309a007db08a403430a6d08e9087d02980c42090c0a4a00f405d50c7309a50797086c04900c1c0bc10ae705b90234091a05b20506068c03d9061c06990a2002cc09cd03450838044000e5041009ad082e0a5b098306e0062205450621023d0937076907560d5a048f002e0df6050404070e0e08e60b950536065f02a70520062509bd076601e5002d0462026204740aa001a208ba075601a308ef0694011d0bdf0c4b03690da005630d58094d02c5068401b00061066c06a1072e06100e0c0a1905de03ae0da006e005b90cbe0840050d02f302eb024e078f0769090302ab0bf1035007b00ac308f50a1b0a890cbf018107650b990c670c71082b06f2038508d10aa002a9083c017c0a9a0a7003240d55068f0cd30b0100370a1606f1070c058106e4000b0aad0b8a0982
private def sp761_f374 : Nat := unpackTree pSplits10 kSplits10 0x1b5079b009305420c7902e20310052d0768093b025e00ec0da3026807fb08f40616038e070809f904e50b95044f00d4055c01a006ba044a0120016a096000f70c4809510ab106070ccb0b1004550a300a3902f7093400c20c0e00ee08f008560cb600c409bc0c390d820c8700a4045e0d0c0489047e001209db08a6035d026c0078019901ed0c6f00810bcd04d300f809c205b808b8099c00c307be05d905d80cc1022405410bab0080091a0aa506e7087503da08e10c4f0da70b6d0676098b047506eb026a0b5e0a9808a80c0703980b230d2b0c2307f308810acf00310a940a35068b0b530a7d0671088705130b0a01730c160370089303d40d94031907df09390768039403ae07390ca5082907390bdc08a203c709dd017b09c109f60134083f0d8b0869015e0d80035900790e0e0a900c350386052002d201b401550cdf0b5301ce0c2f025504bf01840d8407340557086e016f06590c6e0ba308200c9205b4007a0878004209a907770d44049901200563099f0c080c6b0a2c00c00d2b06d2006a0829035c071e05170cda0daa0c7501210b1703d507b104cd06cb0620051902a10d6006bc0ac4004c06b70df003b90df70c480a850984085f026b0baa022008d4089a00820a3304e705f707b2038c001c0c84041902a7084a055e0bca0a36011206ca07f507580b140cc20672054e07260b2b0b6e008604ee00e806ba09aa09ce06320a1b087709e10df008a603360a4803e70ba80517008f004508ba09b60cfc0be109d40147003402000d67035900340b6102770dd107b207b702890a24008607f10b6507b10a3e05db0ae309f3031801e30d9409960d2c08cf05ca00ea004e0a3f09dd07c201d40ce10515000500a903b3032700b204d60a1c0d690a490de9065403e202230a4107f20448068b04c60738036b0119013807350dc10b510cda0aaa0bf50c9408f007d0087d0236019b0ceb03af07e9078a09180c3909c30da8084507a907ab01db0c99088a09a006f10927032402c10b1804820730071e082907aa07d001c40d870cc30a4e00d906d702d60839033f0b500774062000a309c805980bf807f907790aa4075f066b008a0bca065c038602ac04d503b70c9607de083b0bf703bd086105870dc90a3a07470a98049b0ade007d066b09000d730b6707ab0a5906a30b4d031c011100ae014b01ea0be50a9d06ce0b5401bb0d0d08ae09ff0dce045c04e304b10b4404930211034509340a2c0aa2019503cd02ce080e09c30cd50b9104c20d230abc09520a73074f010b0489059a0d9803cc09d3000607d4000d00de037c02c4031906ca0500061706e6049809f00b090300084f0d3005ae0bfa0c76077403f7068705c10d0d0314063f00b9033301cb0477000a09dc095403a903b8060d094505c1097102bf01b50bad042c045202700c60095b0533090d084f08ae075f00510d210ae1058b09f10b1b06b70ac90a84087e07f301ca0dd4035100320dec089d0a0001470af304140199028005500dcb048c06a501e8044f0386019c0be400fa01aa0a1c04e406d0057d03280d0200f909670a050de105800c5e00c207a70db70b0401b3053506b408190b7104f507b0093a033904e7038106be0d03035303d608710cc5045006740a0c02ae03950976039c010007cb092b01eb04af057508ab06890449092b05a807cc01e40db3042202c005d101fa0ab80bec0c490a76015f0bde0e07041e07d404c9071a0182045a009108a803ac0a37053f0ae903c5053a0a79033b006e054707280c4104060d8004e004ef00ff0e1008c2087607c70738027d0b9203640cb9087c07f5048e0ac103be097b003f0c0200a00d9a0596011f022609520010041502e007c00bd609f4005d016904c8057e053301a303010ad90a8d0a94004a085f0400057807f801a50bdf0c2d0c6c0dda04060037098403a8028a0a05057a084a04d000be010809960057059b0123086203b20c9603f6089a056808c10508010d048f0aab004f0d9f09eb0da4049b044401f90ad80a7a02e90903048a090903d607250b75040e0d6e0b0901c10de10b6103ce085605fe00e604a70a7508a30d3d07f003c904a10716030006d000790c040085014b082a09a1028409cb
private def sp761_f375 : Nat := unpackTree pSplits10 kSplits10 0x35906af095c06e0044e06480995027201aa0ce80813093904f003890e0d03d70ce1061e0d8f022e0cdd0875009f0b1b0b6e0b05037401820a29068205c103170dd30c9c072000f60d4201c0099809790d190d17013b060602f604c6099900e501d702020bed04670a5d0c720c110bac0d5d055b07950b9907e901290e13073d04dd0d27002c07fa07cf0b280bdb08da05bc0772010206fb086a0cea0753072803f709ef028a0af50761067a034a092b092501a50a460dea00430bb50699033c0a30012c040d018d09410d4b056907c5070c030d025a0adf037a0c8800d3062102230ca6078e090c04080d860589023f07150552088d000e0277084b08be0377032d0cc901890441090009340040001d0781074d05cf0a48065505f80104041c0d650bec0d1702bd05b8028305a205f90dc00c7504de0aa1011a05b905e80d040546016501750ac706f1030b046202740abc037f08f300480bf20372035f0d68074a08680125018e041004fd0a8503a609d006e30087021c014e073b0a5e034108f6025702cb0cb206e805a301250bfe05b20b940c810362095b06c50453078a05f9052c0d5f02da036a01b10e060b150a470cd608b00cf8054204380c030aae07490c6f039406b0020800d205770c5703b40dd301a104ca01f90193053d005708d701ea0174046d0965039b026a06dd0a6d009805c706b308d405390ade07ab00b80df40353046807ee0c4708420c420cae09cf0b98044f0054005c05770bad0b9a0b3e04ef039307980d35000b0186071f0ce50a6e0539040c02f10a6403ed0804024f0d950738014d006907040132079509a3085a0a440df705e40c24010205890a6d050e003f0c6d03e809be07b400870029052e06ce0d79075f042209f9003c00cc010e03e40cc609f60df20a000c590107097e0d020179041607e6076c01ee0bca0a3109300785071609b3004a0579066800fc05ce07ab0ace04d10550098a02af03220b8c0156008b03d603e701e503750a7d0217093400b1024706d300ca09b20cac0a5b05050bca08f605d10c2104550deb034806d106cb071506c709310bfd0195030d02030c06068100df05a60242089108cb0cba0b840bf00b4a0b2f054505f70d5b0a0a02ce01710e050d3f00c3012808e30cd607cb05a20289055c04150b8900b70ab9005904ff0aaa086e01200aec08470a3305d90a6a07480668058b048b017e0b1b04dd096704c20445084508e80c6e014207150c8e0e1407d20d9b05eb00660c2f09db071605eb07580b6a08dc0a8e058b0b2d00830a460938064307880a240a6b0a1006240792065006d003e103a0087e03af07140894058000fc0356099f0db70be605bd02cc01d80cb90bb8081f0af10c90025406e7038802c5026a06dc0db2020b091e048700b006e00055040d0c8d03fa093e086b07b1098d0ae106930a5a0b4b009c03d001b3080c094b08250ba606ca0a3a074603aa055106470bb4071a04840229024b02a101d60d5d01bf0129045401b50267009e0a680a2f0d880b080bd200930904039c000202ae061b0add05ec0ce3015a0a9501ed04ad03a709a4057e03c5097300e8096300ba0acd012809b00af804bc0d1f01c604120a85097802fc047b041d03b2087300c60b06046e09c706090b42089e0dc707a202ff0932015c0bc109c7026c069302300a0f049402dc04580da500720db4076e04590ca80de80bf504da0c820968060700890b390c56075f037908be07e804310a4909250328071b07ae0a73022402b601250013082e04a00d2106ff05e0004608930a4d090f043807560d5607990051010e05170048094a058b09900bae00bb0b1d0ad4083f036f0af5036d082009a006480c140335064a0990084d0a6905820139056508990774004407740949099709a60c33008d02240bd8011b004801f9066a0a21099b0b030cdb042903560c9305e30abb04950a430af200190cc401ab0dba0b120bc00b3b01d30e0900500ca7066f020d079a0246064109440b7302c000dd0c1603630a0b00ea0585090f051605c803a405ef092e0a9e03110085066e095a0cea06310a4a09d70d4500d608690a09025e00f60597028807de026f07eb062e00c807bb07ec0bef0757
private def sp761_f750 : Nat := unpackTree pSplits10 kSplits10 0x6db03270b2502800b0c088e0ceb08a60caa007501a501f501ee0a6c0b5604e8093b024a03f009a302a8076a08490c9d0c810c810db80a4c0ad4039104d209a2015c02d30da409670d7c01c60adc094c046b0b3100360435023e06b608a3060605d40505075b07970d5305b407b3021b0d680cf60c9606ec02ea02860b580b6b045e0a1803a508f601ae057709fb0ab50b3a0df5065a06bf0223082e04db05bd0a6f0b6f0b4000840daf0de60a9406cd088a0bb40ab4010202380a8e004d07fb01600083075f021f097f0b440c460c2308b5065b0b2c060505970c7509fa0b14021c079a05f004be02710bca02a201e708bd067b077a0d1c05aa00df06f903c404a00b7c0509098b01bb0902002201b10ba60dd9019007af0459002a0c0400bc074703e309b20337033e0568070b064c01dc08070e030958074d001c081405e80a5005090e0e03bb019d01d706c10d820dd506e80b39080809d30530012305240ba60b9407e303100c2b08b8039f015201430d49061b0cb200fc077b06f207460dbe0cdc056300f8013b0ce800e2028801a2084105bd0ba90d2f0d0e03a60dd007b5014806d70a3009ef0a6809ba08a0017d052806ea038b092a0d5500c5086509c009e30211064106dd05ba0b930b9906b2047500bf035104b10067002c053e0aeb0a010514053d0ca900c30035066503af056006dc01d906f8010303060c710aa200fc012b06dc012207f400b408380ca402ec059a03250c5b0b46085103e10c7709ca0a360d900bfb07a00971019c046208d30d99056e03e50472023a0c050357024b0ab503b0035605e20daf05db05fb0bdc08f400a704a206f1055007ba0d8201a505f2007802de0a5c0a4809330bb6033b04e70045003706080787096a01310c3601100dec041d0384007e0c7a03df054b015c00fc06e50cf806f8074804d501600aee050b039706c6049808ca01150c7e06db0832039502250c370a44022a046f077d027d0b8507d60dd6059d034202390c4e00e0087c025f02aa007d0487049f02d40db2009801030c220bf6092f0460031805e70d9b0cfa09f701ad022402570402080103f1063f08e50255082b072704b407f900ab0558047c09040bc00bfb00050dd2018506ae094b096505af0cc40aa008be088e0a5902a70d8a07b708bc0acb00b10922089b092b0b8208320875001e0b9005c20712022e0065003c07570758056f0c000c68072601990525096d0a7a0b2901ce0c550cb604e60a5a0b6608c305d70879015e061409250a7008c50c4a09d3089b005804b003590c0c08ca003a04b007cd07ae06040927040a0c3a0d250cb602d800d00b520db405a1087b05e80584092e0925062c080d034d055b0d7009af049100f806cf00b40a69050e00e005d20adb002c00fc047d0979098b039b008a01af08550b6e0db3077401080669066c056f05a60cad0d8b010508df06a40a95049103140d400937007809170d5900a803c60c070339056500e908560b45032d0c0809dd02c005ae030d005009ce0cb708d8091e08c60bbc0c0e091b05e90be20cae072207b506720d5d09f001f0074e051f0bb805fb07b50a540909061b04e5096e05d50bfe07dd0c2802b10bb00cbd03fa003506e109bb0ba809ea0263007506c70bcc0950098b025e0dc5002c0d0307f60272060a08b20b7302410c3d06ef0bd70548016c018806d0069e049d02a3092f06280180012b0222031205b00220038a04bd04c8018d017b01280c05023401140a800d5b0482002206c409f708b40b8502050bc6086f0c5d0147027b078e011b06700539068304c101c9001608200da905fa0575041d087f05310972000503ad02810db707ad043701c10b3708e104ae03fc0b2d03920bed05a101b0062b09de01e002770067042403a80a8a05b50700091604d70d78033800ac00e306d201280be3022e04680d52062c04a20c0a0c920d04003f053601e5053f0c4502110d83091c0d4a01240ba905db0a350d0802930a4f068e056b0b07000e00ba0d4b004b009500bc0a8b00a6057900d40b42031c091e04b8045e0da704c90d51089a0910014a0b6209fb069907a7010702c909930ba40c000ad602cb0dda084504140a4e0db5078f087d0be4
private def sp761_f751 : Nat := unpackTree pSplits10 kSplits10 0x92c04dd0411095806e3000b08ed096801ad07580c0c0e07020a0c0e06bd06ad086b04fd0693028109e406ae0d9e0aca02120c5e0df10a2809be05be06ba01440cf508cc091007a20aca021f01a901e7032d00d90c2c08a2057d0d9f024b06e202590a4e0a0f0cea065b00dd00300a690da10dba0a54039001050c480dfd04910490018f037c0b5f0a770cb102960ab806b0039c0623020d081f0c1707ab0210026a0c63083206b704330c8e031808db095e09a0086a076b06bb080202fb008d0afa035d014904f0047c0b650db206b0009405f406d2088e099b042600830262068008f3020f08e10e05071709f7022c000701c7032b07ff09a202ba0b35051c08920079089c06b4038f0db80a3d0558096c03870da907000566013e0899002808370b570ab70c400b380b7a0de40d0a04140a9e07b60a04072b06f607ab0d1c02b5017d038102fc064a048f0aa4064900cd0b7a00b90c0f014c0df3061401ac0e020d87075003e3079f0b5f02160dee0c93082f03e0095c0a2202580569071d04a304dc001b069d07620b0c0dd0079d03c3011206510021002d0d99072e0b4c00f30a8204cb044605fa072c0326008c0c490aee0b93040b0aae0daa0c0606630c4f0a7901bc049900850b67046e035103810c32004402ca084a072603ec052801ee0a72090f0db909ce0b7400a606e00b6e0438081908f7084907f002db0c040b38080a05ba05340bee04d609c00d3a0442054f0d44072604e702ed01d508520709002e03a80cf505c40987021c02d107d009a50044054d005a060d0a730dbe0b8e05ed055e0ac30a8d0084060702a1049c00e50689081404a806b405d3006a0a3f02ec09d7020408b7015104e20833074f0d1d013208530c720daf09420a0a0d4b0413039604f000930520068a059d00230ab50b9e04b608c303a601fe092703e20aa30cf00a79012b080703900a3001c907d60533054d09b302a0036a04300d25089c060a0a7b01530882081e08bf0d090c3e04bd0c840aae09d20aa90cf30d910a960b1b0dea09d7030204840737045502230d1007ae0d6a092102b709ed086f03720967042b0d85026809bb03bd07e308d30207052804f70af004a30ce603030e09030806270afc0dc10159082d05d2046c0ba907da039607de08a20d0b073003dd015f0c2902f10795026e0a7b000605fa01600366082906b901600065009a09f908bc05760533023a042f0d320b68003806200b8b0c3c018e0b54087a003703bf04b2085b048506fe0bca0d1800f00b8c009c017e070705f801a4032f0b230bb5001d06830455021907b1009b03e007970d050cea01e701a007f9065c0af0087808260413027e049c017d014a00a00686057905bb0a26049b0667035309ab084b055d06da04c902f802740a0d0082072f05a30b0b0d220071005f029b09a202c20482034c054c04790938076e09e70a3905180d8b08c1060e0c2d00e70242016804a502aa0a000bdb06c6097c04040dc7065308490d4f0073085803e909690570020c0c5c035406eb0a6005e9050b0840026a07df0a190a3a0a2003d0035d0076009607c200eb05610a68074207e30b4a05690a590514056d00b6062302b706980b30096d064f02360d3d02c6050606a100af0615093a0d6a046a08f606620c1700d50af601520727036e01640322029702180d260291007c08d104f2071709f801030169089c067308fe0a62010d0abe091307eb06480015062b00f6071405c502420639006d026b050d0dc408da00e602e704db02ee05f501ca02890370024d011902d80b8f022f0a6702780030080708f0039705130270035b03860c5a0d11023c0cc30bef08a7024204e20c01056205ed0ab306510b630bd70633039c0060011d0bb70d980442033708ea00b801a10011044307890bfa0a2c0347017e0e060d9904d8096001130bd40592057000fb09ce018c00fe0cb60a74036003a60db10b6007e2064309c6052d08fb0a490b160e0700a60d4d031202a40de006fe04b90d41089b06a100a4096e046408f909e300c3072e0da60a4f08380bde0da007c1009b0c010d28061c0a7d0904066901ce01b2006c0717056600ee0194089b0bf00adb025f0a0b07570860098e0173
private def sp761_Q1 : Nat := unpackTree pSplits10 kSplits10 0x72e0cf903dc080006db07a906fa057f094903c502b80b46023901650e1402220d9d049b0acf043a0b020b40024f0b5f08c807820a8603970c54083b01b700ad015800e603d801e107b801e908b0093a05b006250cdf050f0c770a5209e10aec0b68030504580bce05e0002e08130d8702a8039c0a1f05c201360c5d007f08a704090c7e02ff04c903a10dd808c508d208fc00360bad057107b005ad0c53031d01dc0254002b03e609d50bca08ef0ae002d504cf0ae30341037c050b07e70c63056304e90d1b070f06b1001906ab097509a70b200d820a170603056f0440065307b10d030bb4006b0cbf011207d5043206b801650ca5002408390620031108a504e108f509d1085b085b09c704a80c75029d06d30a780d2909ef0d970b100a3d02b90a0b054f01540a300530003109ed0baa0dd202fe046d0684002b05df000702b90d850cc60a3e0a100b8503920b410a3d059c0da70c3e0b210a5f0c75089404ed046c04fd08fd0b14015704110854061204c20aac0cdd095b0183030a0c0d0af2030004cb080002250821054b054d02c602aa03c700e604730867013f039e074202530de70006009d04240b890b0c03c90c46076304620c70045802b603d90cd10dff021708e10d5800970ad508a8088b038c0d3907fe0ae5004403cc0c6b0989030a023004ea0323079d05ab092a043b05930402034c0dd906040bc90b2a0c5501a7013b0ce804230ba00a2f0d5000b30bcc01a3085a02a50577051b053c0bb800ac00cc081b0cd8056906000d40052b0bb008cf089d04740d7507990ddb04e10b6d03460c5c052f089e002f0cf80c200350000803360ca60c760aab008700cf062e08ab01b5020e05b708e40d2901dc0a61020306860dc90822081800fc04b208ae058b04fd0be40afc00a60aba089102590316021300d20cd001ea0dce05d207570101032801270408072206fa03a400d60c6e0d3f07c303980d1007260e0a0b1d05d80ada0c7107ed04fe0a0e0382012d07a704ad05a801600302023702300723080f0b3e0d6809690a390ad803c90dfb0a6e041e0c98084e077e06b40e040d8a0dbf0cea0b0d028f02510c5e09df08b60a000c7302a40979048f05aa0d96009203dd0b2600ad01b3080602050a0806ec04dc05f00c2a05e90b1203f30d60075f01e60248047f05ec0d7b04360bb9002f062a08640bb60ce8004a09d4058d0308081402900bb80da10bd8014e068705ae05dd05d404a90c2300a80dbc0b1902ef0aa504770747018b00720515062d03a6024a0535049300ca046d08a504ed0998053d054204740dcf0453039d0b1009210dbe004208a600500586087b05aa0d990bdd0c7204660b4e040007fc0401021f093a0ba2037305cb01bf04e101d1072e0dff081e07590c9c021e0acc03c0005d01a1061a07fb04ce066408d305a9034e04e20b80042303f409ac0ca10c60023709c20da304420dfe0d6b002b03e50d050423083b01d50bfc08ed029002f50678079903da006d037e0bfd04f20cb9046204160a420dcc0741060f00e505c705e5077505a40b680a0c0ce507460b110ae80702040905b80cb8000f0d1b0227084c0295043f0b44019a09c606ee05450b870d31042e012205dd062207de0bee0c7103cc0b3a03d5028002e20144055503ae06cb042e073c02900c1308940647023604ff0a6f00bc06bd00ff094702c2047d0b44027804a304d201ed0ab2040b02bb0ac90b9b0625009a0a3d03750c390245093d050f098601ae0668039a0aef0a8707d900940b630d8b03fa0a7204c40040046908ce03300a970346031b011800e202060147098506af030108bf015f040702ec03d6070402c306cd0d47007c085b0037080b00cb0ad502710dbe0c49086d0a7200dd07c8090909f004dc074604af09cc06fe07cd0969085b0ac1043b047d08d305ea0d090b120ca0068409af068505300bd50abd05ad0cb6056e0c0803850bb1005101b4057d02f102660356043d028b03f8096a086a02a50086052e05870af80cd402480ae209140b400c7302c2040600d3018b0210064d012d010605f10a2f0bbf063100a4071a06cc09a203ee01fe01840e090c9c0b290cc30d070143
private def sp761_Q2 : Nat := unpackTree pSplits10 kSplits10 0x92c042900260d5d02e20e0b094f09600c2308b8

private theorem sp761_step_1 : kronPowLoop8 sp761_bp 3607 sp7 14 3607 KBase 1 = sp761_f1 := by rfl
private theorem sp761_step_2 : kronComp8 sp761_bp 3607 sp7 5 5 sp761_f1 sp761_f1 = sp761_f2 := by rfl
private theorem sp761_step_3 : kronPowLoop8 sp761_bp 3607 sp7 14 3607 sp761_f2 1 = sp761_f3 := by rfl
private theorem sp761_step_6 : kronComp8 sp761_bp 3607 sp7 5 5 sp761_f3 sp761_f3 = sp761_f6 := by rfl
private theorem sp761_step_7 : kronPowLoop8 sp761_bp 3607 sp7 14 3607 sp761_f6 1 = sp761_f7 := by rfl
private theorem sp761_step_4 : kronComp8 sp761_bp 3607 sp7 5 5 sp761_f2 sp761_f2 = sp761_f4 := by rfl
private theorem sp761_step_5 : kronPowLoop8 sp761_bp 3607 sp7 14 3607 sp761_f4 1 = sp761_f5 := by rfl
private theorem sp761_step_10 : kronComp8 sp761_bp 3607 sp7 5 5 sp761_f5 sp761_f5 = sp761_f10 := by rfl
private theorem sp761_step_11 : kronPowLoop8 sp761_bp 3607 sp7 14 3607 sp761_f10 1 = sp761_f11 := by rfl
private theorem sp761_step_22 : kronComp8 sp761_bp 3607 sp7 5 5 sp761_f11 sp761_f11 = sp761_f22 := by rfl
private theorem sp761_step_23 : kronPowLoop8 sp761_bp 3607 sp7 14 3607 sp761_f22 1 = sp761_f23 := by rfl
private theorem sp761_step_46 : kronComp8 sp761_bp 3607 sp7 5 5 sp761_f23 sp761_f23 = sp761_f46 := by rfl
private theorem sp761_step_92 : kronComp8 sp761_bp 3607 sp7 5 5 sp761_f46 sp761_f46 = sp761_f92 := by rfl
private theorem sp761_step_93 : kronPowLoop8 sp761_bp 3607 sp7 14 3607 sp761_f92 1 = sp761_f93 := by rfl
private theorem sp761_step_186 : kronComp8 sp761_bp 3607 sp7 5 5 sp761_f93 sp761_f93 = sp761_f186 := by rfl
private theorem sp761_step_187 : kronPowLoop8 sp761_bp 3607 sp7 14 3607 sp761_f186 1 = sp761_f187 := by rfl
private theorem sp761_step_374 : kronComp8 sp761_bp 3607 sp7 5 5 sp761_f187 sp761_f187 = sp761_f374 := by rfl
private theorem sp761_step_375 : kronPowLoop8 sp761_bp 3607 sp7 14 3607 sp761_f374 1 = sp761_f375 := by rfl
private theorem sp761_step_750 : kronComp8 sp761_bp 3607 sp7 5 5 sp761_f375 sp761_f375 = sp761_f750 := by rfl
private theorem sp761_step_751 : kronPowLoop8 sp761_bp 3607 sp7 14 3607 sp761_f750 1 = sp761_f751 := by rfl
private theorem sp761_g2_mod : modLimbs8 3607 sp7 sp761_g2 = sp761_g2 := by rfl
private theorem sp761_g2_top : sp761_g2 / fastPow KBase 2 = 1 := by rfl
private theorem sp761_o0_mod : modLimbs8 3607 sp7 sp761_o0 = sp761_o0 := by rfl
private theorem sp761_o0_top : sp761_o0 / fastPow KBase 1 = 1 := by rfl
private theorem sp761_o1_mod : modLimbs8 3607 sp7 sp761_o1 = sp761_o1 := by rfl
private theorem sp761_o1_top : sp761_o1 / fastPow KBase 7 = 1 := by rfl
private theorem sp761_o2_mod : modLimbs8 3607 sp7 sp761_o2 = sp761_o2 := by rfl
private theorem sp761_o2_top : sp761_o2 / fastPow KBase 751 = 1 := by rfl
private theorem sp761_mul_01 : modLimbs8 3607 sp7 (sp761_o0 * sp761_o1) = sp761_p01 := by rfl
private theorem sp761_mul_012 : modLimbs8 3607 sp7 (sp761_p01 * sp761_g2) = sp761_p012 := by rfl
private theorem sp761_mul_full : modLimbs8 3607 sp7 (sp761_p012 * sp761_o2) = trinomKron 761 3607 := by rfl
private theorem sp761_mul_g2o0 : modLimbs8 3607 sp7 (sp761_g2 * sp761_o0) = sp761_g2o0 := by rfl
private theorem sp761_mul_co1 : modLimbs8 3607 sp7 (sp761_g2o0 * sp761_o2) = sp761_co1 := by rfl
private theorem sp761_mul_o1_co1 : modLimbs8 3607 sp7 (sp761_o1 * sp761_co1) = trinomKron 761 3607 := by rfl
private theorem sp761_Q1_mod : modLimbs8 3607 sp7 sp761_Q1 = sp761_Q1 := by rfl
private theorem sp761_Q1_div0 : sp761_Q1 / fastPow KBase 754 = 0 := by rfl
private theorem sp761_div1 : modLimbs8 3607 sp7 (sp761_Q1 * sp761_o1 + KBase) = sp761_f7 := by rfl
private theorem sp761_Q2_mod : modLimbs8 3607 sp7 sp761_Q2 = sp761_Q2 := by rfl
private theorem sp761_Q2_div0 : sp761_Q2 / fastPow KBase 10 = 0 := by rfl
private theorem sp761_div2 : modLimbs8 3607 sp7 (sp761_Q2 * sp761_o2 + KBase) = sp761_f751 := by rfl
private theorem sp761_roots_ck : checkTrinomRootsExcept 761 3607 734 14 0 3607 = true := by rfl
private theorem sp761_g2_ne_r : (kronEvalTree 3607 kSplits10 (buildModPowChain 3607 10 734 []) sp761_g2 == 0) = false := by rfl
private theorem sp761_o1_ne_r : (kronEvalTree 3607 kSplits10 (buildModPowChain 3607 10 734 []) sp761_o1 == 0) = false := by rfl
private theorem sp761_o2_ne_r : (kronEvalTree 3607 kSplits10 (buildModPowChain 3607 10 734 []) sp761_o2 == 0) = false := by rfl

private theorem sp761_frob_valid (hell : IsPrimeNat 3607) : FrobValid 761 3607 7 sp761_f7 ∧ FrobValid 761 3607 751 sp761_f751 := by
  have hv : ValidKronParams 761 3607 7 := ⟨by decide, by decide, by decide, by decide⟩
  have hsp : IsSplitChain KBase8 7 sp7 := buildSplitPows_chain KBase8 7
  have hbp : sp761_bp = KBase ^ 761 := @fastPow_eq KBase 761 (by decide)
  have hq14 : 3607 < 2 ^ 14 := by decide
  have hkb5 : 5 ≤ 5 := by decide
  have hdeg : 761 ≤ 2 ^ (5 + 5) := by decide
  have hf1 := frobValid_base_fast hbp hv hsp hq14 sp761_step_1
  have hf2 := frobValid_comp_fast hbp hell hv hsp hkb5 hdeg hf1 hf1 sp761_step_2
  have hf3 := frobValid_pow_q_fast hbp hell hv hsp hq14 hf2 sp761_step_3
  have hf6 := frobValid_comp_fast hbp hell hv hsp hkb5 hdeg hf3 hf3 sp761_step_6
  have hf7 := frobValid_pow_q_fast hbp hell hv hsp hq14 hf6 sp761_step_7
  have hf4 := frobValid_comp_fast hbp hell hv hsp hkb5 hdeg hf2 hf2 sp761_step_4
  have hf5 := frobValid_pow_q_fast hbp hell hv hsp hq14 hf4 sp761_step_5
  have hf10 := frobValid_comp_fast hbp hell hv hsp hkb5 hdeg hf5 hf5 sp761_step_10
  have hf11 := frobValid_pow_q_fast hbp hell hv hsp hq14 hf10 sp761_step_11
  have hf22 := frobValid_comp_fast hbp hell hv hsp hkb5 hdeg hf11 hf11 sp761_step_22
  have hf23 := frobValid_pow_q_fast hbp hell hv hsp hq14 hf22 sp761_step_23
  have hf46 := frobValid_comp_fast hbp hell hv hsp hkb5 hdeg hf23 hf23 sp761_step_46
  have hf92 := frobValid_comp_fast hbp hell hv hsp hkb5 hdeg hf46 hf46 sp761_step_92
  have hf93 := frobValid_pow_q_fast hbp hell hv hsp hq14 hf92 sp761_step_93
  have hf186 := frobValid_comp_fast hbp hell hv hsp hkb5 hdeg hf93 hf93 sp761_step_186
  have hf187 := frobValid_pow_q_fast hbp hell hv hsp hq14 hf186 sp761_step_187
  have hf374 := frobValid_comp_fast hbp hell hv hsp hkb5 hdeg hf187 hf187 sp761_step_374
  have hf375 := frobValid_pow_q_fast hbp hell hv hsp hq14 hf374 sp761_step_375
  have hf750 := frobValid_comp_fast hbp hell hv hsp hkb5 hdeg hf375 hf375 sp761_step_750
  have hf751 := frobValid_pow_q_fast hbp hell hv hsp hq14 hf750 sp761_step_751
  exact ⟨hf7, hf751⟩

/-! ### Dedekind `S_857` Splitting Witness for `sp857` (`ell = 5039`, degrees `[2, 3, 13, 839]`) -/

private def sp857_bp : Nat := fastPow KBase 857
private def sp857_g2 : Nat := unpackTree pSplits10 kSplits10 0x10e84077e
private def sp857_o0 : Nat := unpackTree pSplits10 kSplits10 0x10cac083500a3
private def sp857_o1 : Nat := unpackTree pSplits10 kSplits10 0x111ef0c0f095c09c0024e039112b00ed90c320614113502e0112e
private def sp857_o2 : Nat := unpackTree pSplits10 kSplits10 0x10dee0d7e06a01314030907c00b3101560935051006150a27024100cb0df4068f117e051e05420227101e06ea03c00f3a070b03e50d5f04c4061c042a0a350a3c1131051d00c710cc1075137c00970911007e0115135d0ffd00850f79025a051c137e07850ad205b6019f0b03002711da06690dce05d2124b0efb07120344089f067101d90d060d0101e50a80024c12de0ef90f1f03d708c506cf02de0c23003709910d520c9710c40b10009c0012107b0b1900f612d40fa90815099e07a20f1a06a90b811339046f11280b680634088f014404c30b970ec90ce307530416120301740377108d0dda05d40b7a0dc50a190a2d035f057d104411f902890259085502ce12500bf30176006d1291094604da0ac407c709e2058d0fe503dd121b104911c402e6126c030308b0016208bc03d90886022608d5092f0b36128f08100822056a0cd60d21000300f6132d081707730031086209b008d30a4401d1094c06af009e011b024312ff0ee508a80fa502f7048c08270e590d6203bb016f0e5f00b910b9120a10e608151272123101eb0fce03b40ccf039809f906ff09d8012705c112d30f1b0de4052100d20888013c0a0a01cb1019105d0713073503fb09a20f78005d12b60126133410ac0f2904eb0e7d023a02c3123008730f3d04c6078e1187044102e80c5a067506e213950fe20db607e00331089d0c550647053e0b171304101106d5046a04c50dc0129d11140e9d071f0d3b0ea8130d0cb8095a0cf00a9010e00c790ef709490b6702660cc10bd204da021a016f0f2f0bb1038f059302aa0b2207b4025e12e811b705620fcc09b00cff0563044e080e00320fa3112a0a330d780c970d7602970ed903f50b7105d607391144138f0f2b03770cfb0cd30ff30e571121132e0e49070e05fe049a08800a210d540235133600920b6d063b0c990554053810320175066d0efe0c3510c203740e550622025b06270819027a046700b812610950086a12c9083308ac021011fa125a0595043f12fb0785071d08280ab008f40a6f1054045105dd03bf05560f2806a1077b0f680c1f031c03e9006e0f23028a074109f0106a0e0c0b1208d501870ac412990574103b00390696113b109c12b20a3402610d01012b04650f6105d5029b135703e7117403270ba612c60d960ebf09881320020e045a023101e0063e05980b6306a00b6110be0882112b0618012312e411c90f91100f0eb00b4f02720e9a04d00a060d720c3206b2091603680d160008033a0e1f0d8708490a5b044b13a5042204860c89043102e912b20aaf098d13a206a902a7079f0f090ce10b9b00e712d90dea032e0f8d053a095800bf0c5b092411d606dd0796110104090b94098b03850474044b10d00f0a125d073a06770a380aa406940583085d05ed0e140a4802d004ff0ec40b4007a00a8105d7035c0dce021609150dc00dd1034d124c0e45086f0103067b0ff407c20b6800d802c60b730efe0d4611b604851233133710770b750d29094e11f703a10a92097c010a078d120e0596093602e906170123038906d90649036c0e5e055f054e037e10150df909b60fd907b20e760bc40cfe02bc040a035b0bc80d260ce410b8032c0b430b3b07880ff7121e02c40fd209b6139508280a4003a3059f03e7124b0e9d1325073900bd065011f411da072f11cc0c53080c0ea309df0fcc0067019e0fa00c29117212df116d000e01f71125014b08f610ac137e0dd6057f125f04b20a9a12d00d8204e70900023c0285037313310b5d007e00c40735044803040beb07fa0e0313450cf0113b044f086009ed06a00af601970f190639077503a209a008e90b60080d02100404123d12e903ed100409f513660e430377112612d3103a0bc10b5e029f12fb097d0b2d0481046a023408310fae05d50ed30cf001740976090c074411a10ac103870f4f02e60c0f05f60d02061c0cfb09de06470ac00c25135c0e200bd512ab09df098c119609b00f3e067c010a09e00ab910650d2f0aae094b1107066c03e50aea008a0b6a132f031b114404720a27118c035306fb07c7014b11cc1329050211f7040200da09b409ae00ae02cc081505ad088f081710eb0a54044b023906c002800f461378107f002a00f212d909cd0cc10655044e04410f920851085705f012f900ea059c049304fa053d0c2601e20fd708a10e7e01c70dcd05050b200da408100dd90c110338033c131205ca0e5400f80ddf064e0f260db402890b57042112bd1265059d0f9f05430f5705fa0abd02d20d990e7409f5073f076d005808100f8a123d0abc0fd204a3008d1329039b0e470bea1162127e08110f4909bb08090f290be50703
private def sp857_p01 : Nat := unpackTree pSplits10 kSplits10 0x10aec0c24012c0c1a10c80447090506e010680ede05150ec70d6c0dd70ab70538
private def sp857_p012 : Nat := unpackTree pSplits10 kSplits10 0x105c111c005c010be0ce7099e030c11dd0c2f12a50c8210c70cc309df035c0d0105ef0a4c
private def sp857_g2o0 : Nat := unpackTree pSplits10 kSplits10 0x10781018c037f11e900d8
private def sp857_co1 : Nat := unpackTree pSplits10 kSplits10 0x101c004480a1204f80b82065c0de911200e80020d054c0b310f2f0160069a01c5031d04620d4d07ae109c0b8f12e60e9801870f6903720e3902b10ef8108900c00ee000cc0ac6046300b601970bcb084607ec09cc1277011e0584008110b0077f128804cc0881102f0a170250121300bc0b3903520a850180113c13190b63097e01d0133d10640e260500058802b9098c0e410c68055504990dad039f0a5b0c1c03ab011307820e6c08cd031c02d4084f11ce041e085f1198023e006b11a8013908b90654103112d0093711fa023e01350dee037e004110f900130a7b094902d303080c45069a02ba0f590c4f01e30724082a0edc0962031302c410af021f0fef0ee30f420eac0f3c07d50c120f5f0ba6002e0ee90af50c33120e03e50a1a0d3108ee02ff099d03ac0e2204b8007902cb04241279054405e41078079d0bcc099104ab04500f7a0bec06a006090ee403790c8a015b000a03f001f20e2900f80ec21399048b101c10f90a8a06ac12b000a2105f12a40f6f132305370c4a0e680fd609cb0fc2120711fd022b0948049d0d840c2801100e95100606d50a490c1e064906d30f5a0d8c0ce310a508990eba00da12ae02760ae90dad0e5505df109e015410ef116b05d212430402101903bf08a90a96101d12a6005b095901f20fd40f9901310ad3125705c4076a1170130805a80a610bf706120afb015a08bf0ab904ba0c7d02460b8502200e5104e301540b1c0ca60eb300900ccb08a8081c0b0700b9115e035100020a450c780d1100460168076e023007b511560c660c05037410fa094203190995115c07570c54023210ca0a9e007e0b970e3e03a70011120b0acf04fc045d0fc10cbb00bb103411f50c0713610165040f05950948060503f210a8006d12e913aa00b4096f0b1601bd104102d40c930ea309f9133a102c0e8b0c1f05000e2e101a0dde13720d68005d01ce0d7c0c8a0888087809a2081e02150abd0ca7139d0a1e06b9113e085800a50cd80a79032e0d6f033501ea13700f4e050c074f10fe0c4701e20e9a049605751341022e06110fb8075a011b0bf00483015204bf0239032f0f520cc11230018e036d11e90f6b0e5601fb07370f8e0e5607da0aaa00070448016902e6003410080a8011310577063e0ee90a7905270667138e10070fdd096907b609a810e10e1808150e7700860a9f0f4d0338113105750ac509290e1a0bca10a801c707ff0b6c12710b210325023d093906d9066f005403fe13970b660356053b07a70dee05b004fe063f1328131100fd01b109d20637055a0e800915130b00a7022f11280def0eac08150e7b129911eb12b60b2a0ea411810a1905a104d7062800da10dc008c05b61073026b132f0d3e0f1c07a412c5000e07660395084712f5033203480eb1041712a400340f740fb90e2b06fb09d700990be40d6504941158019c06060c9d0a420cb60a9b08d00c5d0f200eb20f240a37060a10eb138706cb13270fcc0f9e0dbb0def11610c8e0b32099e0f9f08c8078c0e9201920d0d13ac0de005bf0c9000fc00c10fd901a011830d66085e11bb053e04f70eb608e901280ab4023906760cb50f6c0eae0664087e0226022905dd00b401b40c490c1800c20268041408cc0c9d05ca0171048c09830c2e03a70f2c06140e2f10e703e3088a10d5009801a80038129211ad025d087e0b2a0ae008e70db0125506520bae0e62105e0a5302af04d308c010f8046b051603d805d90f2703d500ea08df00b206eb00d80de700e307dd01dc0e3d06e807cc112a111a027f098a00ac07f504bd00a9017b0c1902a600ef136106350a2c0ca604d00b920477043001ec053609720d090f660fb70bfe000a0d6b0ebb084507d60e21014b0b04084c04aa0afc0f6a0401082107e10256006f02020759003f027608ee124b06e90363072713270c3d057e11450cb70491053d039c0836030206120a430c340e6706c90f300d980e751303085b011e0253127505970a26034112ca0f4b11fa0bcc03f0094c0c8a0969079811e80f1a0b4f0d0b0a0104410c990db1017210eb06d513700728106a12e0045610ba02510d45105e084106c10eb80e1308970d2e05e1121305ef052708ae0fd6049f128a0ca40a45099b064002c90aed0ac803b4013c07e810a3042e122b0c5111d5073f0150060d0c8102d70bcc08690aea0722086502fc07920c6a068f12e5119509c6134a084b084502320a200be40d9007430f6104880a660bc005310f3809a60519093911d4045a02fc11c1134612310cce05530ec312b4073002070f30069d0a3c053e0dc30a0b0efe11bb11e50f2c11bd12010730106105f402f70b070bb303fd108f0746080510690fc61294
private def sp857_f1 : Nat := unpackTree pSplits10 kSplits10 0x10005000a000a000500010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def sp857_f2 : Nat := unpackTree pSplits10 kSplits10 0xae607d313540781014a097305e70ae40c0a063600d70c790a9e0e80091806e9125808e512420c100fd5018f0dc903690df00e90111403aa066d0184107b052900d701b0107d08a405fa0dfb0c500c440a8f06ae0d84115b05c300160dda0ee00da8027e00ee0b1a0f250c121194121b0fd40e6912c40f81133a11da0dd80fff0cf7068812c409c30caa052103c01220060d059a082e05a30d5906470124052605cf0503008e0c4e12ef0a3a0e1112650a2903f7028b0faf106206150495024408f2055f0b170cf303d80a6503741329047d02bb01900e9808d00f6108fa01e30671006c0f9d0b470175046f0c190aa7008502ab11ab129e0b6502801113128712a1008807a200de055c0e1f11de08b00f81028c0f600ec7122e01a10f5c00c8057402340bcf01f9006e07c311c003c006dc0c3212590aee0775136c061103e50fb403970b700883059313a711700d44128d064d04bd03ac0e6010a513ae02f00a2a10691065095801ed0c3a107911a8115b120c038e097f12dc06ee0c2601411116107e02f407fa0b1810bc07c8121b05ac090b07c002f104a6105d06dd0cb90b990a94022109b900540f1b07a00d200238010701e90aa81211019d05ae10a7034a08690d3612b606310ed301170c180e9c0a2b09e10b72097a08360e85127509320393083d0e3908cb0ac507a40a670c470719093600ef0e3b0fa8072f13370bd30c2400e209720820102b0bb60a6b033e0f9c1022099e0d6c04150fe611f801bd0d1610e810d00d6606fa0ede0b7e094c0624023e06e608c4018d0a1c0dfb10bb0c220d0007b105520eaa132f12ad0df70ac50360013d114e10b00bac0c010efc0a20071908850f0c1374126f0dc701da03e20d61083902c0045a0540010208891019023c03600e710d8c0a120b4c0c0f0d0d0798098201781317128b0f4a125e0dce06450021061d0f030e6906800ca310a00f3c03ca07c504930f7e0d9004d10e2811700b8610871119039a02cd11c0121907450d9a11b9078d0d8d0c3700ae0ce0126309bb0645015112c80acd01070df00a52112b0212020704870c2905d70c220fd6015b03730653006e09380bbe06b900330a340aaf08590d8b0de7106304cd03e00fdb00580c090bc61381101d003704a907f7040f0d8709300ad5092f05400e85061d02a60be7131913210e0310440d4509ab0cbc0aac01d80bb802d107a90f2806d900050a8e039b05f00c7b01d10bb108e10eba109a06850c1504620bbd105e11d0098106ea06af0cc702d0015102be06e5060613210dad108c00560c16020d0c4c09750bc50f7109830b4a0db1071d10c2058e0f24038c0a42068005af01c50e1512310aab10df09cf0ff5095c061b121d079d012501bc03f50977117f056f00f20c5112f40ad61006059b035e078b0e9f0c5f0e4700d807430d430101003c0b9008210bc013790134013c0392078901b910d10e6b02cc03a70ed6106d0bf6100c0054110f1385098a0735055501270cd00a66128a0e981168053a0765100112fa1229017c0004136c10420ccd116e0232024f00aa0d3f02fd0b780be609900ebe079a10db04890f4705e304b809db10c1078f060f0b7e0a7511d80fc502740ee8077d0e5a04f405ce11f912b8005104c70d1e00bb0f3901090d09090309c1053000260f8805cb0c84075912fe04ca08af0126110010880ec2052c09680fac0a3e07ae0fee0e260bfd02a10e7d126f01ea009e0ce9062900a30aaf0aec0d5111ee1141087009990d4e0f210b3404b105a10e1010e700df0901124405610bd0080503b20fa1107f11f212da06bb10e709f703d9069305f40ad8098c0dc60a9d05d5062b11c8041307e4086011850f8010de0f6f102c01c1060f056607a10554042a05be03de015410c70b86095607cc088f08940ab613590eb4017706110e28124402040d5d046e040a0d38020d0134013d010313720487104606b2096911f20bf90a9c049e0b1c126009d40bba04c50a420c95090b12a5022704450719091107120934045002350e9f12e003e008a10df70d1310be107f0fba01b8044f0f72125413140d4a0b811099121a0ff9074f031a080b06c310db09c206610cb008fb10c20f840e90061612300f880d350014050806a90a7905be09ca065901e60e040da60b0402fa0f8000770b6809b6007011190d6e0a34111205891220050f06230260067f0956022907750d7801f40a4c09820c7d08050c3406a7052311910b76115a11261140044d06ec0d250ad30ac80566040d00eb009600840c36053e062f036a097506940a750bd40e5e0bf1054105f9069f021610dc03040f9c07f410a310ac0a3506ae11010a3f07c307a00f9407a106080b2202d50c76095100600cce03ac01da0c42132704b605ca
private def sp857_f3 : Nat := unpackTree pSplits10 kSplits10 0x22b0d9a0e6e0f7b05e10bb608ac105f120f091e0b4b0e8407910a37127c041d017c09180771063107ed0b01107f033702810a670ab30c2603671089080e0c2c0ab50a6d00130ba80bf8091401be11de0aa6120504110e18097e014b010a081607c0078c06ed1140014200ef0aba081c0d1b0b9904c00f0f0fc3129a1001084c09640d92060002740418132912680ede000c0d9007700999060502c70a460fd70d5c08f701f20b4c107f0e8a08430f9a0d8b01ce101303e803cc065401300140116107e3045201fd02a20e5f0ba00dc711fc0a25101912b401060e440f3107e6015908b8097109ba0cc612e610b00420054e033106ca05a8046b085c11c105f01115065c09060da40bef06f001b401e0133f0763116307830e6c0d1f060b02060208073702ca07560a1302a70ca003c309ab04fe0e86084407ef0b6c120c035f103b046c09d70f9e07dc0a95011e04810e260b26060203961218081a11de062206ba0e7807280a6d059c117406f112651337120b053107cc0940117709e1061b07c6043b07b6063902a505580b5d0e27073909a1021107ef09951182063f026112bb10900c2f02f8029f0aa4036210cc115b0103094e0a0d12e61048100507ee12b407ae0940136209970aae06190a450365112504fd0d0b0a5110e204d206b30a4a0eab0fe00b0e05a80d8c0d2206dd03530a800db50fda0cd309281132034b01881057084d0d3510da023a12000ec1109d0cb2004a0bd011f404a706801074109106ce13a3096d0785135310ca0cb30f92062f015b0e79123d0dbb079206680cbb10850ab6061d0d510797125008b510df05b1093d135712e00c8006ee01ee0c0f0a9303520b2e11b110c6040d12cf0e8900060511018e0ccb0ee6078710f80a7e08f8113e044c0f45005207cd1110013711ba090b03fd0d3e048c07f0106101cf065b05ee0bb210dd04c4013111ea0bb805260650106900da10f203190c18010802340055040b0c2800810ec7074510eb0bd701130187135c125f1255003b06410ad6093c133c11690811075b0995005a070205000fd80cca0fc00855104e0283051611aa0843008b10b2036d0b400a370a34093b12570f340baf0c6e082d11470628011002cb0b22065107040269090d1294042c02dc134c115906430dbe0ad811ec0b7b002c038112fb005706c6028408b6080407060fad0e7b07320c9400320c40090011cc02eb080a0e5b0d690732009d049911ad108e07ec118901dc04410aeb12500b4d0f750dc3138306250a050def05da075601ef08a21388036510ce0c5f0cfd02bf07780afd11240f840de4046a02ed0ee303910a360544103812d305f2126d1319020906df0c0b0f6705a60831082c0cb10c180894109310f90d0500fc0ebb048c0f51054c0cdb128a06d601e909e6031a01970530020d0520047805bd0ac30eb2034b12c0124500f308830f0605780d880df40d4606060d750c600de10d0802b303c9085e0499103e10ba073103eb0325051108fb0bd8089b0654066f04b808bc06ea06ef08bc070209a70b5a00a30c63049f0e4304000128136600b408f20eb8046c12d3046405c8111307d307150b400d190eca013500ea02a708250e9d0f1c09f7049f12520d8a0a9a06810c9f0bb909d311d300eb0acc091f034f0945057b0ce10932115e10d70f960ddd0552053b09b10f76076e055607dd0f03061e0c5010dc0a94067706bf0532076510890d92012b054c0e47059812ee00a202bb0303035012ee0dcb0fd00e7b12f011d110ac069205380a0c08df003111a300e70bc60f08050101b500380cf100b702d006710f1c11b50de00ee202b80aaf11b90ddb0eca06e812070c4c098708620f830fec0d5f0fca015c13950e2d12cc01310ef8033c10b311330bef01ed114c09860a7f0c8a0cc70d25127e081a1165124304a4044a0f2b08b4114e0758050604f90fa50e8c08d90d1e0b65126d0d550d7c053e012d053b072e02de01340f820e9303c606d8106604c00ae7056511b20754026d0cf70ef611fa07690db803bf068b02dd11d408020c110d79023909200d490e7c0db4137605bd0c2d0cd40a4210f50916117e030001e80be20d0f00e1069507e7086d10f701040ef80a18060d01be0cc90a9f0ded03be09780132043707f509af0b2b119b01ff03fd0bca119103811313042207590b5813390acc09ac02860e9206e108d20a9e0854130a0c22089e023d09c5007f06cf10691301087704bc0c870e7d016f12fb0899132d085f128b013c12370b630bfa10bb0a6a00c4113d0d0a12d411f101a504c905ac10f010b2039b12ad058f01de0ead08350adb031305fc03910b3c0501031c132a06c503f408c9066d00cc0223065408940b3710fe083007fd0fbd01ba071b03b1
private def sp857_f6 : Nat := unpackTree pSplits10 kSplits10 0x61024d05750ffb06e404b4019c010d11580e0d1141002b0f9d0b820cfd075f018a12ab0e3a02c5016a09a20e960cd50ea801080d66021b061d0ec203ee00db0caa04d904cc0838065b005203b506f3006210fb114f0e5b028d03460ee30b5206e6078d0f860d45010a120f06db11f403ee0737008f09ac04d1086e0099028c0af40ccd01040f5a046e01180c0b0a4b108d074c029c046d12d400f50e1e030d0ba500aa05760a5f079b0a50027a0fe1041d0b7e09770e1906b512491036121d0d6c0ddc05d407e5132602540d3d12af01f30f1c022907f802a20237083f0fc01199093108f40d380914007c08f5097f026c04ff06270110030600060308079f075a116c119308d50b75016f119d099303f30d8d06360b60117b0b3808490e7006a9003712290367003305070e5a058711030dfe0c0812aa0dd10e1203e0090b08b00cf101c80687099d130103b7048610380be50d160b3b0db50450014f065101951188099d0ca01154125602ca0d2603340e15079e09550f9d0995033a0c4a0b6c07a7097f0124081306da03ef075f0b65061e099111330f0f02680bd207a6014b07e40a320e5c081a04f901de001d1338004a113d055100df0fa20a8401c60bc208260b150dd7050e0a5c0c370dc7091009350b060cf412bf02c607de0e9d05fd130800a013020f79104d0e130983058112360a670cbe0d2c03dd0d5e0b8c075809430a1f119211580783102c048c03ef0a3707931192043212470f1a0cdb0e560b0f07a900dd0bc70ac20d6d0d5802fa01550ba4080e076f0d7108b9105d04e20f8c0c730d3808c805d413a9106501020b880dd40279020101d701470d1301ca11ac110511550c6f09d110b006c704920d270c640d561001053c1365024404321284112105d0015f096d11f30e680d8c077502bf0c70118a0c1408e50c450a350c780e900d2200420dec121d05a511380df71397096310f5044f137110c10baa05d401180360033e055e03f808fa0c7e0d60103111ea02c80a491187009b02a70388070d078c0a7d08b1133b0ea2017d0ff908ec121401c60bdc0f0e0d2b0a8611a90d220dc903f90cac0ff300820a96064a04a50223023d047a0aaf05a7110911e4049104b0052c135002000d8110160cc3116012d21141116f0c7a0a1912d90c6f0de401cd0cb20976031b0fa7064508cc074108b301ed10ab01b002a80c0c01e00c060b32039a1189117a0f3e0deb04bc109211ea132c0f55118f12810b69039610690ca4012f0e020f9e0714040c10fb02380f79021101f2012f0b6203cc01df0d4d03b8114b0fae13261149095511ea138e018c020012e10e0305bc02d3014c02860978136011f203df0433044f0cf20b7e0937128d12a800800ebd08580e1a01ba108511f40c8c0f4910111260037308e000860388011710c7035007280748122112e20848066705da1044035a0b4c11e2087702070009036d0e1f06360ac2112005dc00500bb807ad092900071254070e0e1d08cb014011ab02400c41080e016707d30efa122b049e091105a001d5136c04140cf50d75069906de0f540acc059503310bff0b9b0ef803ea08a904e5015e1347119a11110819091d070807b002d812c1019c000402fa034f1296129c0d1c048411990ccc0225066403560dea057405190bd2067206c91373003e119600260559088809710a750167116406380c5201d7034811b407f10af700bf0f240f0707a90b880ffd12ac0a370a66022608820cd80e4c102d07ef0f01095a0dc3117e0108084f11310233040d053812cc1168043d01dc0bc202d406d403020fbd03fd125908120998120306de060f0c2d0e7c051400d40a950ccb02bc070706ed0150106a041c0d5203bd104506d10eb005fa10000f3109b707ba047e130511990a150b290bad041d0ed30a010c210771029e01800eca045a0e0c101600f404ec1161110705860b840f540a510fb2054711c60847111e067205860f000b98043401cb00ce0d38089511f1077f10ae131a11e60682069f017913090ca308ad08d50ac300091146031c0571120312d712b906d50a4306c00cfa01c3138801370ec703f205ba0c72012912951327106f0ab5079b04820d7802ca01980708037200d103f608760425046a1344095300900a4c04e3007901201078033109fc0d86055408ed0e250047034e0fdd01e30e7b0d480ca20ffe0f8700690a72130f069a12f30e790d380cd10c8803d709ba139f13520a3809ce0ab80a8403ff028109ec06d6053404120e6c0544097101de13210ca603650ad10eee120d0d72087c000f08d20bfd11800b680ae500400f26125701ce11f71391099e0d53109a0f690a490837096b11460cef06c1116307de060601ee0f3f035307e00d9c0186066408a0
private def sp857_f12 : Nat := unpackTree pSplits10 kSplits10 0x5c5005305b01366136903a803220f7207b803eb031903b4079c0eaa0c8411ac08f4047912780898037f07c506760fd00fc6077c09ce04bb07ff059d0eae04e90d8f0f54066513180a770d800a820c71061e129511300140134f07f30d79032b02c706ca122d06f8096412a408270c1401ff071e0f9006db0adb012c0f420b93096009f30f3c04ba01d90c4c12dd101d0dd4120013660bed0eff10be076a134f139d082e07bb10de0d7113460c480055082310ee0f060e480b2d06ff03c4133108930951061e0974104612e102310a290f3c0ba6102104850d110ca50f700e500088005001c00e1307220472104f09030493031b0b1a055e0382054409450e75103e108e0eb40d8e061e11550c8901d50469134707f303ca0bce11441337101b04380991060912941110099d0916037a133e1391027713a40cee10ea08300518021305970a2c077c1107024f023b0e430c8b0fe608ec0dd2046c0efc041c0c2110350f41088c0e60123400f10ad10cb40a1510d202ec02c10dbf08af0c290d34078907580856117b119b063e069e018b11dd0afc07be0b9d085101e505f802ea0a74099c0cf4083e11d10c070dd3006f100d0d8909c50c9c125508d1122e0949014105540f11004a11e60731094e0912069712ee0de8103d12870dc610f1081504840011032809a7057e02600e1d0b40100607ef00d40389119e0a2e03b20cd603380fe8125b01ee0d7d02750402134310c6018702b603680b99131013640ed60913086105e50f7d001a03f4077c10fd03bf09bd024707a60e02022f0b1c0d0b09e90f530b971303007109f30db30be405f2027e12f800400832092e03ba11ee066213870c1810b1136405b7130010490fe00250068e02ba033d0b2911f110e1048d060c0ec90d2f0b2a057f0a0510870d8b11040eb1025b11e70392049a09d6037a13880b1906f3124005850ca405c00fa4135709491273112211880b720ee403420a49017305ad04ff0e17062f0ee40b160d0b057e0729090e073100000efa09140836021b09e100ca04b60022016c05b3020a0b6000db02c709390a450b7b0e5901d003511122016008b7029b096f0c8008c90217122c0997102d13a5088a09170c1a04770d7a1150078208cb115008b011fa081503570dca029e00ff0c3810ba040012a6101610a707fd0eec10460f4e06e10eb108e70692054c077503ef02720a480ab511930c9b0a14050f0f371174005e03e9003708210d03006f0afe072e05020556027d039d0df50ae80efb0409000b0c940caf1348098f08e10f4b0457090c0f770cc31396073d072f0478103508f9091c13561026129c0ea000f10f8b02b8025e0f2309020a980dfa0d2a03f101ee11cd0d980baf13970b9711e60ee30b6c06e3130d02c106ba0d5a041208cb0475131f1173134701ee0e3d0b400ddb00650ee3055211ef125a006c029a066f066f0c6508310f2307ea0c8f10290ee4118f065c0ac600e50bfb08ba12ee0b92013d1213100b05b302e5080c0fa305c20fe90b8a03d3048f1317096c09c204ce025002fe0ae0126b10240ad90f0a0510122f01ff09770a4d00ca089601b4090813490c9a049a0ee8056002680f6a0d630fb4078108ce02631379099312f1107e08d004a1124413180246034c0c7202ec08e6019905c40cae090a0d0013360423123206f20a2d0f03038f061401640ff31088137e0e500585103812e90f7d0aa0017f0ebc0160058e0a2309d20aef0bed048806f810a712ed0c030a54062e08a004861032065c05a60a300648004500f608bb13030381078107fc017211c6100f12860a6913790b1b13651331064009810268009d07cc10cc01060b78084b114a0bc2054a107a04b0068a01710ba101590cdf12a30cda096108250e1d0f980b310c19105f03ee09c8044204f80d5a090c0f4004b2121700d61115005c0ddd0327058c0d7c0f2d0bd100500bf70ce711250c3203bd0bd90d2d0ab8119800d910570eed0d3f06d50fb0010310500980050c118904b904d00a02017d10d9033b019a10590b9d01260fb3031c05f4033203a601a6022e0bf706dd0dff04ff07bf125f01b90e43004b0ba410050883129807720568092901d70862075e0aa808fa0d7104b70a230d7e06c802900ad8006a05ba07280f86121c0a6003d1137a0c730dba06250c4c06d9064101b409cb01330b3307090eb80cfd0552018808751298011a106e0c86099b0b1d13750e2c0740057c0e4a0f9d0fb70ed40dea101a09a5063102e00af403d4075d102409e503970dd7107f0b24131a0e0f117d1015121e055b132d04e502bb091e1201087a12740170080401d4005f0d8a09e70efe0f45043f06a20deb0d4f0961017b060b0f9512f10c791039121305c2056d0d5f11210481
private def sp857_f13 : Nat := unpackTree pSplits10 kSplits10 0xd7d02b70b9010a2027811ca053e02fa0bcd05e20f951309040f03ee0df2039c091b10fc01ee08710c7602f90d370ade017900c30d7e0b200e4f119109da02ee037b0bf606df0dad06b50c8c0499020a027f039c0b850c110eca0ce30fbd041312ce0e9005020a370bac022d0cd506e4110111b30dbf0c1a0096115802220eb20896006105bd09d70ba1129304e102c5090b0c8905430c6b0efb0cd902dd0dc304ed00b50016039c0cd905dc0f6e09c105bc07f20354089307b00ebb128b081b10c41078054a0a91112b084b03bc100003f70ade090f08410e0c086907e413880817066f056811d800a9091e089603bb0f1009ed0e2510120a190a830a60079b0d1301620e930c3805a901d20571014112d106610539035d020b098805890c400556058608090e82120900cf10e9022507e00f160f3b1265031309d503520ec207c0128d0ac013371034077912f40e4f06f60c5c04b612e6135402270d2502b2024d06c812af05ac12210fb305250b0f06470005106b068707f212c002330c8f0bc800250f6a002e04980e5e082013050bfe133c04fc00d5116008f90a6f0b1001a20a550ed30ec7132c04d10e3711190fa902f410d00fa7050c0ee1138e0bac0b970f5a09e00d18018f093d0b180a7f109402e6138e12e1036b08c903d71127104c03b6003e0970039f07670bf212fc13250ed80230125d051a0a0c04be05810aa503fd06270fa206cf0a2f0ac20dbb05090ee40dfa0b4d02c503a00732127f03a301820ae704d704170224084802480ccc00ce02660cb80fbf00220fc80a070b920c9d015c003010a00f3b0df90f400de60b5313440b0c02eb0303075a043506760df0025d04f50fbc029d10a208ba0e07025e08370fc20b171080098f006f0a43028a053404bc03910240017f1081107f02bf03f60e8a12d40a9b032f038d0a7f0e010d970a79134804cf01fe03ad11a0073b0b80095c12c2131e0e8f042901ed136c0b9e065a06ae12ed0d0c0fc106ca07350b310ac205b8126a08f50f500442054a0c30046a134910ad0b2b11af11d3000a0d3a0ba603fe0329044101ad13940bcd01f51268046805b80aa4058413180ed10a970e9104870ba812d90c3d0527115c09ae03230edf0870076d08e400ec0ffa0188033812100a2c057c0d3612be096612910d5b0cf1087212e4128c0b78135011610cb812060ac9019a0e78030f02ec01ed07c90a44081b024c0bbd01fd0b870ca40eee01e602410ba309621297088d11a40e570dc40e3e022f11b408d60205015309e10ca90c1807e211ed0c920a5d0aaf019a083b03f70d6e101d11d508740a610e7b10e6108008260d65118a02a800b3043b01930a9d048a02d613130a5b11b508c50e990ea2000911c305c8049900c70f970a4a0fb00dfc13a7098411930cc605920c330e0f131f014a04df12ea07600248008c06e40e6408141383122710be08990f77088d0ce706c609e8112b02070e2d0da211b708a40dbb0343013c04390bf309f1074109e6136f13070948040a07cf0b86089200650b31097704ca04b100c9033e0d0b02ba0bf0055502c40fa0138110f50f8d074e0f820ff1015009ca01b00ddd0cd80b8f0c40069803e60d6e07870cbf1304087503f10ffc0eae0a0b07c902d30fbb10ea0b67098a014602b0061703d201fa0c6a10c611310e6703e002230cc2108b11e80dd401170a11022200f610d70c6701ef11d904490f0c1210031b03051256105510a80f370be013aa02440f06076610bf078906950f7e02d309cb0f7b09b0082d0ebb093e024d12260b9905380aba078405540cf7117c11a8138f0eb500230c0703b608500aed09df01d1063508450d690071097d0a4501d209b302330b1c123e10bc019203f505850f901182043f0dfd0fe607080d7d11ec0e780f891048010809cb0c64038c0c50082001a4012e05ff136e0f6403120f841203011a0a9302fd03000a24027304bc032a051c1014006e0f0408b1072303d208380d8209fe037302750fb70a23005e13320a8c0ddf03b111d70a840508083e00d70641096508a60e301050078c08ea0e5907eb0d8f09a413200b3300ab12b4063b0baf0a200a4b107411d30eb412c212cc0b640d19003e05820c2f0c8c0a0c0ace0c760d4e0dd5007e017e039d123f0e240c1910d80ffb0daa0e4a10c40cd5071804df0cac0fe90dee0dad072f0f4804a40ac7031d0b5006470c930db5109d04cd0c17029e0d81096a137e035909b5061001ad0e470ded12a30b7c0a9b11d903040d0b0c4f009f009201eb08a10479072d0e2c0e860eeb0f510c1e08670e1b086c01f40cd211650ce4003b048b05460e4d030803d601460298053c06130c20058000c007cd08c5048400050387128b0dc912860b3a05930c6a04e1
private def sp857_f26 : Nat := unpackTree pSplits10 kSplits10 0xf69071d099a024b03fe046a020912bb004b0f100e1a097102e40df804c911a5069e0995005e107e04a7044b02ea091512d30af107280f150604037a02d20c0009f00cf0055603f5050f04ab0fb0112c0b3a03ab0b3b12df0c9111cd0a6a048705b304b008b8078a0bd106a000320bc310010656110f09bb0f1f12c507e90edf098202e9061410f2010407bd109711210b6d08ac0d1f0d4c099706eb102b004d12b20fba01fa09f30dae0085065f07b8056c0c2b04e812d40c2512c311e6124007af0ce806b813a8018f0dea10280d120022016010fd07fc019600c9090d0561040a0f01105f0bd40521057005cb0caa0fe80f2710a103d3114d11b10e760f1807050f0805f901550a060bfc00d010110ce906180f120d6e0ec30c68024f0d8d07fa1363034d139d04c80e2200060ca40f5c0f2206f706d20f80119a0fef00e70c7c0d3102d71372013c04890097021a029a10f4069d00bf06830b4908270bc20de91368089006f60ff20ccd0dcd0f640a68134e0f0003e808a4067409ac04f1124b07be073306fd03ee044608d80c320ca00e2d10b30ef111b50108098b121100dd070d010d04cc1287092c125400ea058e08950e0f00880c2d0e9c0d67000406f802c9048004020b520d4d08ad0442024e0de608901074000a08da012a0c13096206d60f670c20058601f002d909cf0cdc00f10e401263061304310a170f150f4b00a903b00bcf076e08b305470c5a107c00f808bb0d4111870d7706f105e5099112030b9607a40113036a10e005c01129067b0c0a06560ad006fa094704030fbd00f4024c0596138c03b40c050ffc127910f002f510650d9c0cc10de30943005511e007450c57007505b00ef00b2b1306088309be134112b10ec10867137e041a0d44044b0b8d0eb40c6d101403ef02df11900e4804c211490d78016810140a1b01570706060104b00739114c018a123109bd0e3c00e20b51024509bb02c90dda06b1124104bd111d02460cf0050b0fbc104c0868117c119f096b0f7e0f0a121407b700e8119c008512f509c6132a01c1053002f5001110c10f5b01a112d5020f13310d220d5809580de1066611780bd3043c12bd00fc08c90518083e137110d512d805780c7d0eb501a802470cde0e47096a0c080b0001d705e9065908600d0e0f420b850aca01460bf5073f0384043103b3062605110bb511ed12ad005406410bf10dae0af10ebf0eaa12dc00090c8f12b70d4601ac109c134d02061033062510f0117c0d9f0b3e049c04f604420363093b085b003a0f120079045b026a05b206f003f2047311b800b8021c06630cc3042f0e8d0aeb06ba11030f03004601cf10cb00990333067c0a9800c400910b910c2301e60b071166136a10df10f801f308120c9801b602dd07f304d1119e04e80f4a104c088600be0f2105a50c9b01e30566112011ba0de4046512d204270b6a012907e105440ece011101fe0ea0002f0e8f012e0a470ed00f0c03440c770ad3097b1020082209d2055f08f60133118f04fd049f02fa0b340f47052312db0bb40aa3119c087c02d3003f0ff7088e040602aa04210d7305bb08240f0f08340436059c063510b40493102a04860d0702d303d6019510400c0312410c1f126504e80b290cee08bb0a290b0a139b026d04040b4d01c511f30c5311e20f30009605db100e02010283105a1262013408f51025082f09d00c0f028206cf139210de02f105aa02ef0182131d03fa127a0871060101ff08911335060911ff0257034006b507600c9e0a35122c043903de04d10f740fef004a05680e6c023a0578113906e101a909b503b912611342039a0bc00a360bf613980a500bdf09b413340456037b096f07770ef3032c041a0a3b02d007ed0839099d10c00ab20a5c09900055046211b80cc1108c09d40ae20f4e05d20fef0f730e2806b20afe10db0749113d0585136b06e913370b650899076800221317109f08f610e00d50012207f305c4105210e411360b5d095e10a6121c0d9300580ecc0b1e0e500e530a150c010f9f027f0dfb034e03d706e505cf0cd104ce044e0d1f0f5d0e8004e8001e1311057f04210e5613810f2610b30d570baf072a09a307e01394100e118611410e4b09a600730058095f085f0c24014312a3092f017c04e010dd0f7d008903d501401115100c014d1245069e0c6c0bc0086d04060869121b01fb07530a790e0a09cd06a405b20fb812bd09c00e82122c0d110c6712b70093051b0c32045c0744099d133303f90c20018e027d08170d1808cb03d511560e3707fb05150a5d00be118d0215103506210069019d0ec80ef50a2c05830d980900043f0e3505cc02e8102a0cc204ec01d704480d0a03d002ee108a0b0c0da30c100c40014d0bbf0d5c0140108f0e89
private def sp857_f52 : Nat := unpackTree pSplits10 kSplits10 0x4e80fbe019c024f049204060782067c061b0236074704e611eb0cab001b06050ba3065006090446011c02e3105b12670fe70c2c09b0060511c70ebc0301004407d30b6006080aa3059a13530356021001cc0bfc01850ff9022a07670097088a06760e32094108e9126d0d55019703da003013190f3f02860ba4025e007d0af701b110c408be08750e48046a12f5056a0c5110130d9b0b290c190074021a016b00a2111902360735047700a3077d0e8b0f8503f8049a0a7d101e11d700b4008403a2107207a60b3204a50ba110aa122902b40ce506f710a9016806670687065c1150122b016510fd07c107af127700d812c2015a0c31138707090d1c0130048f09e9064006ce0f3a12870c60130d0877086b07620bec0435056511b010260904103410050ad8095b137003b110da09760d8005c801a3104311760b56100d09dd0e2610cf132a01a3119a135c0ed808df0b4a0648074510a1060a10d41372109504ea03f00cee00150ca9065f0ab509eb05c811d804c6040b0c19007a06c307db0890018c0b39111100aa11ab043907df08d705d902d60c2f043600e71089111c0ae60afc09a70bd80dc203c40d2f03890da00408067b0ecc12e301df0f580e40125f0cd406e90c2609d400d5130a04810635045112f4032e0e1e0b2800c712e710030be706ec0de8006406e712da0ab30ebb006b115c07781251125a08711046112b0f8801e00bf81256136b07ce05dc100f0b570b8a02bb0cb104f60a6605f000a00f170dda00bb09630754024c0f2e11a90b3307920fa411ea060403b003820684029902de0bfa0a380aa406a308cd05c802f20f2113740e7f0dab0e1412640d850494084708c90e1c0f7808650d4f0ce01314121800fd115a0b7e0c7d0229114907600232121507740e1b077a00820144011c0cb600b407af038f0bb3047e08c2017d109a0356117602ed0be80f9907b9075f01a20c1c07cd0936052310cb0f9903f307a30e5f017b07cb126f135b07cf0247081a02470fae0335121804090c7600ec037908b00bb60ae612fd05b70b2110a20e1810970ba5009900a511c70fa60c79025c04f5111a0eb80aa90f5b0e8e05c40bc00a75037307f90b15023a04c207b403990da407890a670dbf00d40d540a4709d411f20bc210f40482135309f109390ee30d4502ad05240eaf101913330f1f0d480d17016e106708a807c80d21074b06f100ec056f0203114f007b12db084f0b2e06da01f905bd036a01e30d310b670fdd0c4e01290f110b1e10820d28067b063b0cc01355075f037a115b0ec00f3f13320cc800a104a408e8130f040206760ffa0c120024053f0713128306060563071b1043131206171201020a00c105700c7911690b88081905bd0d1d0e0a0aba06dc04ce0fd705b10fdb01ee06c2001505340e3e00e704cf121803b1062b05c60005134b106200ac07f2034f07dc063812e911ba0fe7032d0fd907e006fb0c6304ec07c3084b021a0714037e124d10bb132c011e06ad122700b20ba5088e10de0160013f0ecc025d0652090d099f11d510be122a037311e901a90e5500ef05260fd5002d09ff10e913a50639110a09dd0a46090109220a780e500f81134301a1062a121513860ddf01e910110ddf0a35121c007a127805c00e7f0f4c077a02ca0cf10475005b080211290b340cff0f490c29138d0275112f057b00540fee034107fd04f2120412320c3a015c01b70c6b0503133b0dcb10650b40030b073007f201091058055c09610cc1061b0a7d125701aa10e6096011c50169045c039b01d610ad0ab7021e0a380c7d0720034808370cc112a901e208b312a711ba06ca0bcf0d3d09810f4e1362111d05d105e4117f090010e3062307a50b5208b408830fe001f60e7b0dde0f9706fc06fc024f05300a7411b300480a60096905b40c280d1200eb0136040a07eb06e210dc015512b30d840ab307a91397106d0f3009490bcd00a5100c0e410f280bc508400dbc13610dc80a0a01310b3811920548135f068304f8032409c401dd10710023126a0e5a00a507b5042f0ac103b202780092087001160ba500d80a6706b4134806b308d805aa0d9803720be80e910a030b99023f0b5408e50b59080e0d150d69130900390cf30e2a07120889110c0a8e07840f7c07f90399020d028d00e910960a6a00c30ca906e4035103b90f9512210d6412f21011002c0374137f13540f440f6606ea0b800ca305860a120584061a04590f34133009c50b6d02b9119f087f0ee50ff7046709db11d706800c5f0af60c1c06b200390c3a135008120f7c12670c5f1251012810e00397124f0cd711e70090131f03ec006306af0f9509e006bf0be30724070b0c400dd50a5a0bd20861101903ce11a6042307a911410d4e0f4e11ee
private def sp857_f104 : Nat := unpackTree pSplits10 kSplits10 0x67310cd00210a6e062e08d2131f10080b540fba05320e14118800bf0ab00d6f00d30d591060000c01121351116607c40f990a81030610451368012a049605da0d2d0221077e0cee03e405dd057812760b7d0f9f032307ca0d1c04dd0ac90cd913a905ff00d000a50278023e0d7802dd03190934002e0f9d027010b40935022d036a01940da100c00f390c7e0a7c04f00f7c10f505490140062f03fe0e1a0a8a0eb511e601fa0cf4119e11ee11aa0e3c08a304da0b86102602bb092006080c060a9000ea0253001007f10fa0007d0fe604c10efa033a0b830f120e2b0ac1133b043c138e073011320bc306790bc5111409060a7800590bb812810a910e47137c082c0d55103804c60c0f016d02a3054609710edd06f0022f06780bbc04590f7f06fc01520d32079e0f560657080002b909fa09b110a50625016e098d00e102a70c58001907a411a4014c036b1315067e11f00256090b06900e2d0db003d00269086e0cdc0d7609a201b90ea30d9911da091e12e5071f0f7a053d11be0ae304030df1097907f803c3127f08cc0dc00f470742039f0eff1051013b0ec30bb8052d0b8911fc12f10da50b1103f307630e2a04850ea209fd08a5042602f11309118803e70eab0ba107e305030e620b0b08ad0fc500ca032e0ba4019312e40856125813690cef0ba20af40c1706e40acf075804b607b403340fbe115308ca0a45089000e40c42093810fa0ebe034102d90f6108fd0c370e750824129b00210a4013320c3a1047097701030988116711cb0e4a064b0567064a125411ce12b80f7007f90f4b12ef058e079a0942086104ce10721137036c004b03d408af01630e6f08bc02d205d2075b0dfe090f0aa00390130508340fdc10d50d9301e30d4d069902120b62048a0104084101510ecb104c08c2034f101e032908220bf811be0eb712dd090c0d7212c0097b0f4409d50ab702d10eb90da50aff0f520302123513010bd104b8018706ce07f007680cb80ece1314114d11390a3807020c0007e107b303ee128705e907e8003d0c0300ca0bcd1082075f0bf709030c9e076605c81262079404e20f59126912ce10cb06d1079e13a906d309fa0c2802a20ac6119d04500f88087811560b9e023c0105039a07c6080f068009070c400b2e0e46045a0ba3042e0d610668083611d106690cd202b00fa707b80bcd06bc01e911a309da103506d008b211a5026d01c30da1026e0460034707c500af06a0103209710f9906b30a490b4805d512f0035603d30f8f00f6041202500e15078c0d6c139d0d61012e08d401da0b07135e0e2404e4028308bb06170bff084f0e8d021506a401280da609b50c3902be0029030103790d9d12510ae20d710e4e0d1d0af70f11048a117c0bd104c50458014d12830ad001f803b9006b0b9d070e028d079b0f48124f1331125402a010c5011f043a0afa0314060d0a5811c9130603bc0ec00ec5122507fb09ec046c001810b0098b0ef90dff02d90b1713890f7c052e04b50fd0014e11d20abc1038020e04bd079000a80a1b0dad07ed039e0928074c022406cf05660ccd0d4d0ebe09a202071232045b06270af909900a9e068f13360c6707530f0d01b912a0091802f1066e0e7409850fa1026a092f0e4c0d13091109e8116503e403ce110b02fc0bda005104960db409650e57135f04ad0eb70da81254080812460f5a044a0fc61237120e0441116b09300e6806190b680869100e100d0c5e0f190cd111a20cf40cba020a09ae00b20d3f0fd708020aab052f12ce025e03140bb0001406f705a30fa40b760a6a0db012e401af045f0b710e0607d20b3c136909e510880e8b053803e1103b06d10717119b091d055d0b4a003205870ee40366128a048b0456017c05900d5a00a003830ad204ef12cc073304da0546050c107f0447131f09ab0bad0315064f049010f612330069023505f80a960e8a0c4a05f20799098a12c4104d067b007300de019901e411fe105c110205da0e8c0e2d0e6d112906721018049808a20b980fa3036a0cc409c60ce212b513730ea413a204ff124b047008880f6306d8116b0922120a03f30ebc0ddf00a30601050a0028098c0c8f0f290b12037703500f3b0f02051e05b711d308340215024b00580f100f0a0a990bb6066112ae0f0c0f94031d073b03640b250523067c0e790c931130012e12d909b004490365017b0c9106fe0e9d0bca12c210be123804c311ee099312640dc704f700160e1b0c7e04e109190e320e13095d02540ed704080cea0b0507e6118c0ffa12dd0dfe100103bd079c02f809120c4206590ded0bf7128c0bda0d9b08a10b5b1361018c09ae0bd40fe802a508cb0b9b0f430d7b07410f260ec1134f12990b941035117802d50a6001760d610c8a12a3135c12f6
private def sp857_f208 : Nat := unpackTree pSplits10 kSplits10 0x115a036407000f6b02b104a00246003c03280a8d0da0037a0cfe11570f47095f066b00bd031b12301317026a0f7908c90829025507820c6a1043007d0f180126094107a4031a0a6505fe02bd00680cd610120c7f00a6102104120e2010a60cbb073700200ff40b91066e0f9005bf03630cd711e50a980c690f2c0be40ecd12d503d806ad08c10f3e06ba05cf01620be31143019a12e4135f092a0bfb01b90f810f53059f078f080108820f74061d00770cd305fd0cfa100604270def0c4d031700bc053a0f8b0cf30c0c0a3a0f5206a300800f7b0a1902d302950cc303a802c305e303cd0f041010110a067b120d01bc03e70a9509c4019d10f60eb709fc05f004ea1248088300c60f7412f6071d0b5107e61216036d026602b80a3802e110ea06420b3111c112aa0572040205740cc51104011311d806800f950f0b0182081f0884102e07e40a1705700546133e113004dd0a12089613590ab7072f0a4200db07730b5605a00c5d071f034d0a850c6e0de00d3500b410640ff10b210eda1001024102b712210cb812e202660eb8046c05af12780ba9040b0a8d01a801810c490033017c0259056f1235031802350ee30d6009c102540e5d04d20c300fb504e60baf002f0cc00ffa0b1c088207bb0c6702b506e8039f06420b12074a0e0a019b0cb1093f047e01a003e60d8e02fa074212ae02b10ab90e3c0f06083d0f7b1245023b133a123c017c10ef0ce502bf01bf0832010402d208600e4412e9095d1023129706ed11bb039a0ce90f940d5c0ccf03c50c1d06b108cd030f0a410fef020f048f00990e8811300461108a0f7a093708640b68115409930e940a170d520dd20dc2113911530aec05fa09f704510ba201b10b83049d06dc0ae0084d09e002c701fc084f04f01194102f0612135401b6139f1079117e1022013e002f067f0bcf070f0c9c0698042d09320df006aa0d870483090702f3019e04800fe60cf600db10e207bf11520da0081603ed030311d712a209a30f8b06150a160a8e057b0f1904ed07470d580d700de910c2079106690dfe0c48036b0eb312940f3608c4121005880f3b0bab084a0672133d03fd11120b940ad202220a5b0ac60de505920b5a088701fb0fa908f0100609b908a906511241077707dc018a05ed05c209240b89005c0da801c902300869036410cc02990f94026401f607d90cef13a3063e10910e100f17101109b109e30c980abc0b770c2406420ccf03a1072d060e0afe119904d00e7c130a094401f00a3f11e203c208ac08160dd20f2710c008920561061208631090115b11071084102501910c940d980460066b047b126c07b4130d10e60795060f0f8501bc0dd20724083411e801c30450129103f004ca0b0d11c208de08c30ca200fe0f570095003c06e701a20bff12ae0e8212dd03b210e909f503d2117d000c0702036e1137030105d81282136a0dc311110e4208ef04f211d2013212d6094f10c50ae205510aec0f8f082700b30eee0a91103d11aa0b3f0d1a01d809f30b7311c707a7084e02361205116e088c03040d811138059706150793044701f8050d0c320e000ca40cf8124c0bfd00170a320a1c122c0ba30a780c630c1b0f9d0a7d107c0d0208bf0bbb09db016b12be03e30ee208a103de067311bf00be03e3018f050e0ca4103e0a750c2d0f00097f00e702a700a8097411250dec06680e710f66110605e700910d29090e0290081612ac0ae2026f0be01287136b0e5607fe13a00c770172047e11a611b7136b027b07ec013308b003aa06180fc10e9000d6033a11b20deb019d0c05040e05ce074512b503fa05d4129e00e203f303fc0e6e0d0f05a2086a0c76071e07440a0307560f180de9023a009f058301ae0e4a09190eed0b5c0f500a1a105603e4138a07830ea00e63062102860cda129507d0094712a10b281336072a0dcb112510dc0d93106d0ad10a72104801560f7b0c820be7022811c703d404af112f07840bc711950a8a08220c9600230fe4120d035b1312104e00620f2e0a63101f12d9101d0a170e7f08b812250aa704500bb30c701336074907cc077000ce0ef00141094f095704c50820094813630009085806540256112a129908f90a2d138804c40fa90f82118b111511ef0be108ba0aa412b505d305e7122a056e036a020f0afb0b1108650bf4004909650bf5052c0c9e066f0e8f0d53044908be02880199087603500b0d074810110f7d09b105b6058803ff03170be509090fea01520af10f6c0f3a09b910fd0f17026a138c13a61366059b0e870f0e111e07bc0f090ed1035f055f04f408e4047d0e3e01430c6809ad0a85113111f009460ca907d706fc03ea09bd115c03e80e71029304fe061e0aa610a10bbb0fa608c403be07da0a9b07be00900049
private def sp857_f209 : Nat := unpackTree pSplits10 kSplits10 0x29404360c3e0ef9050a08400f5a0544128906e70e0c0171066b093413ab0b3a073f0e1409f5040803b9109704fb055008a80cc00d6a10df06e1090d0e20111505080f6410e2124f133b004c0600001305830a7a0b1b0b1810d4002407450e42134f05e807fb05c703680e93055508a90f4c0df30a60029400870b550694013b0ec509dd01fb00c5013e06160ebc049105d0040e09f1116c0da709dc12e20465103c0be80bd00416028b091f031d1238122a040e0b44117a0c71106008500d180cc607d10ab30ddd0869015a0cde021713810e7809b70c64053403be048208f809180b9a11a70a32125700360bbc0a940c55051e02c40c8b080a11cd092d0cbf02d80ede072501100ff5026003530131108108d50a9312d9052910260cad0ca5046c0ec70d070cb00ef1131d055407d00dbc01710a8a065d130d138f0f950db80d7c017a0d660d3711f20a8a001512cc05b60b84111f0c810fe60d51085a08f6098e0cff0f120ccf0d9d0fa90fff03e206ed0fa6109b02500c3f0c9212780fd4010c008c07fa0b5c032d08c005580f0307e905a913890256054f136a0bff0407060e036c035602100dad04090c160848085e090507920722050f0fa609e80fcc10531217040e06c50c5f102c10f402ac10fe04350f250a18127709930e1c0b740f160793044e054f0b240295062c0afc0bfb0d01125500090ed601300a0d08100bd9086e0d6c0b2b01b008ef12240f850c9b09bd126a10ac0e130ddf0d210fba0518014707610fad0ce813220e580a0e137612ab054d090312cd0f7a02fa12720c071265012c00390b7212ee0e5800d90088029701de08ff0378013406f8031806c9125a0527011d063d1188138307aa133709020f240ce30ca712690b5d12a80ddf105e093602bd0c740685016e03f10563012404f202640f1002dc09be07bf001a0f1403f8074d11f50db6097c094c040312f5029f07c60ff8034e0f8c035b008806b60a6d000803780caf0b1403b10f530edf0391084d069906e207c4020f001b0d5911c00055036c1362120707d204e71121028f13881358094e07e0005302300c500059094a0d110e4908c81090086306600da20483106e03e2071c0d600b9f0fe50fe207331146106c12c1072710b31008000902f2136d06ca0236100f0bc20c0510d20ef109f30144072c11cb019809dd017c09b50035107b11700d0611d50d5d09bd03c301f0017210680bfb12d005640cf30f810e2702cc05dd0150070611520b05042b074112e40ce80c130f9e06cf0cb0086400480132136e0cc80d3e12e706f2063a07290fca0041132e02dc11120969041e11e30ef50bf81021053d062e04820d940401104911e00348058f01a7065a0f6610541161123207a81077014603ea03860c180ed2006306f308c40aec028310a209050783134e06ca0b0a0e8a0db90a5a111b0ee81146134f107d09a20b74044a001f0c2110410a15085909580a3105b9106b0a39139d0e9b0583086705e30ff7118d093d0d650a1d025205b20e380a080df0131604970af4007312b410aa0fc8052d02bc06000ef70d85006d10ab05af13900cfe014102cf0d06110e1351028f0add03d000df0d14099c09790c1007b908cd0d6d0c75109c13820bac0a4009020d080e990df011a005b612bd0aa8079e0bd308e1030f023507540dab11ad07f00eb9026608b70cd909100eb905660ce50e97098f0a7d1174055b09db1065119405110061047602d8009302910b8806e40414013d0b2c079501b312b50b630df9078811e3038c05ee0f6410fc10fd10480988018c029608e7062a00090f9304e60cc60e24137402ce0259092f0e080bb907b110da114c0a490818075305a80ced094a06b60483138001de05cb0ebf099d0716130f074f0ae712df04b509a301cf0e15114d029706e00c5e076301f20ab009d506de135b0f2309a811fc133201030e621019026403581348080b0db40f53116e00170f2b10b2122a0fa30ed7095b0c72075509e107ef0d6006f01211133109390c5e016703c6038f022413ae0e0e001d03140e30104f100b123d01f3065c0c0b036d0d7708430fc805ef0e810e0111910a130b180cb30761083f10f311480b520c3504a909ec03a5021c138211a70c3a10a30aae05d30857095b01a60eb00555031611d7016b1024034211620977050b12c10eb6021a0043057a06360e300c5b014e05f7126110af08250f400f8d0d090fc80e2008f3023b0e5103700b54027c03b1067103ac01110f1211fe08bb0c2400f30f3b1024080a0b4801b90f6f03b108c80398116811fd0bf403d2127b0b12105b07020f9508ac07a90ece0bd30ed80fdb05940cd002881398123f04cd065906a6033604a001ec0dc60b0102fc132006fa028a059e0d6f
private def sp857_f418 : Nat := unpackTree pSplits10 kSplits10 0x68707a603130e360d840bed0e7501520069027a0a640e1400f30d7b0e0001ad0cc70ea30a03079f12bc0227062c017f065e0a93048a0e4b1186109f125a09f6070103a911f905ce06881262051a0832118107b2099f018c03f1032d0bcd06f3052d05f705f611c6030a0612036605a90b7e0537015502d80f4e0724138c07bd007b09ae06f90f71115101830d4c054911e606b7107702cf0337080510c0052508ae0db106090532081000d2134301cd08ee0bb011190e3d008801de0212082d01a90251039f12590cd002a2119b049e062411ce0de900eb0a06010d04f70f4601c6027300d9018e065200be103b07d002bc091806c20c500229096006ad130f0ae30e660c78039a02a001e50c9f0c4b0d7d088207640a230ec40ae503440ca80ec602c807830e5511a00910016f0c7311131381115309950aff103302100b3e048f077e0418122f10090e1b0bc30a7410710ece08d70191125e0d9e025d0a490bb307fe13720f240c6803e9004b028d0ab8061312c507f30e8e0c0003ba106008e013750945019910d80daf0712072a0bfd12150747048f057e10e70dcc047e0c2e0faf0f111082117e0156015901a20511107d00bb02a106fa06c406610b50135702ff0c4a0957137109960b720fba134b05570a9c0a170bda081c03a9012601d509db089e03a90b700a5906a401270e940bd2083e129e106c0dfc11ee00720506045a0881115805890016045a0814101107650e2412ca06b4120001980ddd060403b41350094f0d28078a1148084511830df600ba01ed03da012a0c5d058211b508a710ad0c2d035e07310a8e1135021603420ab9086500bc044a063205ce08a4048d06a901c107ec03aa03300f82008409720f8d0b720eee040103e70177130c0aa00f4511191396128b023e120311990e060b7903b11091114e134c06030a5e0b7e0642093f0b8f0cec03b001090bdd05b70b0e13561035090900db0f6b0e0f0a19082a08be0422050904d211ee06390635051812ef055a0369090407d6026f0cee07c60c840db40544060c06611361087e091411f0089801da008c0a1312f7006107c5012208d50c400a59043606f20228103c0c580b390d27105209e104de064f0c970d230a16116f09a40c3b032e00280b63071c01cd0065063c07e0006412e8017e059f0bf105be0050095d01e80a1111130aa10bb10bad11020f000bee1308036211cf072909150e77046b019f0b6908090ef6002000b00bfa02e7130a064a06ed0e8b05830b800e910c2704e701bc0740013a003f072e0a80096d1220105c04b8120d03c7041e103d128603da0bbe07120a94062d07b809a5078c06390d5109de0295048706d40f1109ed0edf0035021807860b7508330dcb125d02390ead013d127710f207c903f80cf701dc00500756027c03a713341202087509bb041d0e6b0095018302bd076100570d5402c2138500c0029e097a112408e2121f04df10f50da4099802cf01c4046f0b0409cb11f9138910ef1213012101c70b8811a40435137710f90e3e0c830c760423018e038b075910970139121902ae0d1c0990096d014313410cff0a0b130e0cd40e510f320df410e4001e0e5d0041134e0d1211bb0424136209790417053611100a0c0e4d05390d500d0a066f0da90a3910040480016f110b037004ca07f4107a0aed049c0bc5080300ec05a7091b069302a805fc0ddd01f60f9f0ced134605bd0319127400b0005502230bac097401ba010b11320a1804ab1241015f06dd0da60a3a11ed1239090e03b706f00e2d0fc10de3029f0e0d0f1e13490b19073d07c10c47013907d6035206220bac102800bc00c9019706d4029b0da006e80af3121d002a075d0d13002c08d307ec0ce10b540d5706100c750e2f0bd30b6803ac10780fe3086d02150e7b12ea0dc8108305b301e80567125e106507dd0f760911038f1151056105f4029a05d20c8810f011c0130a11b1064f0c310e9901980d8011e5067a06580efd1036107d059f12ed12880cb911270a590c820ede01720c2e03c500870e8608aa06ab0cbf010f02c50e46102212bd077b074a097c12f10d6911a811f21028129a050005a70335040c078b12de0eec1225001305d1007a111311650597019c04e8027906ce099c0b620d18084d02b813590644001c01e1080d080e095a0137010c03b00d2409010d7801f40fbd0ec107ec0022045709fd1399013511330a7e0d1b058803c6044a06370ceb089c02e6115f0b34096808cb0ff610110cac085302690e63065d005401c10c7c05e70019066502130489016c035c113b0422091c03ca055d06580b4011a30ec50eed095b0fcf06be0216013909a800c91071125e0ec60b4601aa01760b0c065a0894081208370ee70363074407d20212
private def sp857_f419 : Nat := unpackTree pSplits10 kSplits10 0x126f0e3a0db1098b117909eb048f11d0072d02f308120e9105260eb60294001b11bf048b12df08a912780ee60b05040311b20f4902320200022c12760d5606501358091d03a10d12090c088608770a9108e00c00047300d80a3b02aa104a086e137b0b830bf611d60e7a099b08390344077a07a3130a04b812cc06ba0b50000a00080ab10c09013c07aa0d9113650423033a1129095b0a02091807bc06630e6d12f905e30c920a6903c507370b4902b4113f13120c1103d1079902b407470f31003f0d7f0ddd108d010b0c350ac107a101180144092503d2094a0b4f0fab0a60035204e806ae0818132904c50b4e0d7a109f0fe60274132712170d8101a80eca0f94007105b5117f0cd102b309f8019b0dbb1248082d0779054e030e032305fc09eb085f0fc6131d10580b4308c9064e0ce20a5100d706eb06fb059109ac11ec0da007a4027c09d80c410f7a12c30b2f107011a405c0036b0b5502e207df07e8051913300bfe0337051d119805a70dbc06ad0ec60e52024b0c9a023c05af121d0feb099904f7108b0871111c0a2c04f512ed001912c504110b8b116c04b70f8a05b30bbb0ae20f7e03090214086f09b1024c005b00ba081001170156134903fe033512f80c07130002d107f112bd07e7119407f80ceb01aa0421020006e1073407af01340d320bd60b0712c41119024102f40cc4117d063a0757100710cd12970136096e0a950a8002be00d10b37119d02f509d6035f003506cc05d00517120705890a7d0ed601d7045b0039060a1285133a05bc01f9027d04240540010b011b063301a202a110720c5f125612820c310d8109c0015801210b9f037511c303260da412900da00e1e0c12067606660c4e12d7035204840a7b0b200a5707e0041b12a00a6f0f1d0b4f03b90a820747091c132006e0127401750984053c057012b3037c096c04df0c76052d08f307db13110c16008f08e309701210102e09c812180fe806a4051907f6101e03e910750fd50ac9077c078c129f0526009d04f4132011b113a60e52035308050d1612a000b70d9c0c4909f711bb01b60bdd045202d705ab04e40c700907108e125210a0114c134c0c53099012f0111800eb02de0a2f11ce071e118307f011d409f609af0f8411a40cc8011204b405490d1d12150c09129c11eb0014036a125b029211740ad90992012f096e09980ccf10c4075706e307df054103430fce0bb8121403db0deb005302e209ec085803fa125910f30a7010f011ba06db0a0a05881157125401da13050aa3139f045a116f0612106200760f9810e003ab0c360d0b0ea410940efe0914112213840c160d3f093c0fbc0e8b082b02fc11f10d7c0c93125a0b3d0f8a0094051d0db01227075610c701770cb5050312a90a490dc8073c03b50504125712170f73050406c3078e12930d8e0bdc005a079210bb07be10b91281055308620f1705690b0308e8126b0bad006408060fb20796062b0b0d0c7c10d9057e040a105f11b40f000352070510a905130db21246137101810e86013603e30b110ea800dd0f8302650ed713a309d4065d0c9207550142060c0a2607df0f21082312f8059d071d094401eb09ee0d6e071d03cb0cd80d5102dc07fa0f910df013100d7f0fc7036d0c840396070e00fa11600af9099801860f78080f028b033c0b8c070d07210e5b136106030d290d860f230c9f06c5103c0fdb0bad05770a2d0d63131711db04d50aa607f30136078b06a10cab02f209bc058c0af505300d5f09080fe3001203980d0b0a1710b111b70ccf0daa0e0a10d509570aaa0914053809d0086f0fe10b9900f9082008110fc4135806930ec50c8c0bee012908f007280b87011a02ca069d0a8505cd02de10b9031a06e307c3042d0f140b660ce803d3031e0bb50f5e0eef06a0075d0da910a00de30bc3084a0d57138d0e12137b111e08c208520c0b10b801d202e7006912cf027b0d29137802d3035a13541214003706e60da009b213a507e10dff09750fd407b90595015d09ba02f500611291124a0c7810a7070405ad119c05b60abc001405030ced04ae054408b9002201ca116401ca104a0d6307060c4809490b2e0ae10f9e12920e9106bd005408590768091305f311420b5d0c9d0a5904a50c52078d0cf805d70104032b0cb90cb510ec02fe04ce0d690df300770f6d11d5135f0e2706260eeb10610277092707af027f08c811950a3d0d360a3e0b3f027308f90d89074608f007de095011f60a32056304360739120e0795022009840adc0336138906ad0556124a04ed015b0f610ad40d2609730564119b107403fe01e80d9409bb0de6003c02630e0c0f3507ec073c03b702de1305055601c409090a7e0f9911210f600485057d08d209a702ba0bfb0bfb1160062a0e5d
private def sp857_f838 : Nat := unpackTree pSplits10 kSplits10 0x12f03840d8b0b5905360bbc003c138207060bb803ac0701062800c1138c00b20779061d11cd070601620e4d12b9070c0ea40e2411dd139003140f960c9b0667029c0298072a027b09e8051f11b905160288047e063007e70bc213500f1e079b07d7074c08780c5809d304220a1206eb0188075d0520036012070482062e077e012112990d66037e05dc0ca00c2e10670cbe03cd060e0c5e046205ad0d7007bb0f050569008003b6024607d00abd03c2041d0e0c079206c004f01225101f111d0ca011c0081b09e2028d130000d60bca131601b7118a067105870a190d3a017600600bb9102113280f8d008708b807270aa20e360cc50a06074405f2038c0a3906a1096603810e8600f90a2b11b40ed90473130d113b0c9502ef11b202b8085c028b0d0b0daf0602022c0e27110a060a0eb4106c01ab0a980119017c054d0a1e0eb8133d0a54018609df077000460cae0e860b8f0fd706c10e5a1005063f03470784085c0c8b0492036409d502db071e0623042b0c38112e003304180976068401c201670166008a07cf01de01180a68122105d3057f08aa132410ed05e50c67086206220c8303f70c28100f107904830de50ee208e8039708dc04440341021405ea0662061012420f47091f014503ef10a800fd080d0e3d080a0be7109d0bca003e09db057b04f000730bbe066810be0e0606dc0d1902151321048b11f800880c7305dc0f011053018b0cc70ad301c30e9a12a40aef004d0f8a03d301110d6804bf03f90c9e0e4c038b0d00002a0e6600ee125f060f05fe11f7112912a50ec80cca05f1092e0235124101bc110e03a807e612af051812d610020f250b1007fd00420dfc0bd00f2a0ed60cae08140b810fb2020b091f0c32080d018b0e570fd4060b0b9505831011131d03ab0c070bbf11cb070c0667045803860e860ff102f60ef90270005007d511010f64035901fe0bab0057069908bd04d106f10224119611b009cc0c8c13a305330d8f01d104c31157096713840d4f05df1308020a0f21076c00de0641056c034d0bae0f5701a60be9002500ef00220f1906350a4711ea0f69093c13160aad0dec12d30ee50a0b0c3d05e71166083b0c9207810bf709ec021a03c50fbe0a5e078e0b620540054f0d8100380895121a13370dea00be11150b3e003e116b0b3812cb0d5b039009f8126910d50be20b930d3a07e90ec80b500a501120009f0c150a930e4e0f3f059a039a0fca126e01930af60efc114e0f5508e910bf07460d1c10890aea13a011bf00a20cde0a5c0dd907f30ab70e290db60faf02a60de9023f0962059a0ffe100c12a40a0c09c507ea0cf302d40d260cc40e6a0ac9080d07eb13a30d4703fb10df12c0137e11ed028f0f7e02780cd2061804d009cc0cf2070e027803b702ef11571114082d05ad041911ba0c7108540f7c07660880095d057910e503e102640a4c0f8605370f220f4206000656054f0a5b03e20d3e0ddf13130ad100470c3a10cb060010c0005e05ff0c33034b020702150e9c015113500f851356123111b113a20004041806dd07c00193075b0ce30ade10d60e8b0c4005470f67040a08b301020da6123c084c095805b203e9062d01f3132e0ac9046c07e9086111d010cc114b13a31151032c062c078509c307b310fc11e612e408460971025206550aa30a40015e09510f03075404500a5a103d074900d50cf405d600410c27094b10c003f00508023107e70242133202b005b004030daf07d705cd09ec026f05b209f20a3d12750d0209720f8e0dde014302350083002d0eb60d950ef204440533104301df06050bf90166000105fb04fc1018003701930c9901590cf4137500c5001a12de0f170aec0d610a7b012e130d03c90b210db90dc613511212054a0dc40f9102ef0a7f09211305123a003b01521024004505f70988035d02b808ea10a5119a0af7013c0dff0c79081a043f0e3102bb1189062a042b0dd6099611520502077a05f70a320e19139500e704110078016d07a3118c018302d41081027e10710f85121302460bce13570486068f03d407450cd1054e032e094f0f8e026a0bad07b813a4063c04c8121f12190f9204a000910f3607d20c9a002d0f7e10ea001704c6041810de13120d9811e40ffa11780f9b0c200b8b138f10fd09eb08c304251137111b014500d2027d09b013120aea09c80cca0ff90131085104f3013d0f480d440ff4021a017003300b6d053a0be2065b038d0a640ddf0a7d0e2406320a55105406460c470b97010f0ff00a4f0bcb06e61394100307510e1713590bea070c0b44118b02770df803450fdb105a0a890caf0e470aa90f6e0df300d011fa0c5b04b203a704de1345037c0f5510a807fe0f51077a0ea3130e0a0d0c35047610fa07af113007de
private def sp857_f839 : Nat := unpackTree pSplits10 kSplits10 0x224095f075b0b210a4e0fcb09f8059110d91292006e06da045201f412450c4d0c4a0ed20cf502bb0c85059d10450ba601e505fd0b720daa12920a7d021b0faf03850f5f08380f0610d90ded0d280ea901f402e80a3812520597065c03991002135411eb09d612a20d9603e8015f0e3f06a10415052d02a600020c49087610060c80135c12ee0175090f136a12fe091d0a7f0bf508e7129510e20bee09950aa10b44023f001a0bae062a10b111cd0a49017504340f050ab406cc085c0a840d860cce1335074700d50b0a110b099210d210e5117913ac119b0be9101f10fa05fc0eb50b0b0c7e1114004305e205fd0e5e0dd00a7307f0136200010d62104705790b2406fd0e1808880e280b710c7e002d11630ef703da01ff137504ee034205941197088c0e1c022a02f5010808f00e8708ab09100fd60600119e0bff0dc90c570fdd0850133207d211d711020c1703210012019f0d3a11c0053c027c076b028c0761002e09ac10cf0eec0f4f0deb04df0fc106b2125806ce096b1108034d09b00ea301f60f7910320fea0e20043311de0f4b03020dea0d3d0e8f099e01bb0af40fdd0f1506620cf7078c122b07af06dc139604d703bc09ca111d002a0b0503600e1b05e709101039015c009b02ac0898129f0bef0eed0ae90f1506f20b9806f010810846093a004a0fa30bc802c90e85114f07bd03f40672007107910fdd0e6a0dc40233058301ec09cb04f90d5d063900b104dd11360b32096e036d067b05910a8b00f5066b10940d4e076a11ec0dea0f2906b70fdc033401f210b3069410e20d2801e90da11099128311b70b0210a40dc5128e0d4f0d1f0831011407ec0cdb06be0bbd0534099b02fd108a08d703df009c12a90f52084a0945023113a505c5132e05040f7510ab006c0de8049d08480203128a0740000d0e1f0efb06f10fa80bc4133204c301d4009100dd0352083e109b12680ad212bb0af201df0d04066001950a4400bb038201d312160b620a070c39139912b9124107f710d5093105b000ee136011bb10c20ccb045a097e01d1046600bf0c610d7a0e7f1248076e04e50da104e201bd0a7f106109ce01ab0f41058010f10dc209c30d230f7d04bf04a70f8303d410f604950bff019e00a911be0caa0a790a8103840a1f125d0f570ba801fe11aa10dd0489022c058508d40cb60dae018a0fcc00ed0f9c116b10b6127c08b30ff9082b0e200dd3069e128a1096117110df0c8c02a7011012ee0f790354132e0a6307f406af0329114d12300a050f3f015b07dd11810061137206e204b405160e810ca5053d09c910c803ce0ce00420087a09ae0909085b029f12240a1e0bdf00300f3d084e026902cf07300ae6090b0cb20dca052b081f0979071011f3094a01aa0f4401cc08b306160db70aa20a460499034e0915027101260924017b102007e50680056f02db04970a3306fd0f760bf501440c0e0ecb03f9074d0ba2139a014d09c40e2c1284094509e408f2127e0b990d56013e0f1b06331230113a02120cc4044a12d60b080d1b06bd004710b500db068f02240f8f10f6010910b1029409440eb501f507fc053902c307d40a42071700bf0bb605980577024c0f56093405650f79030a064200540a4b087a0a4b08f00ed90edb09ba03360faf03f60adf083e0bf20950123402b107030cec06e20bb80e8f02e40bdb069e11670dde0ca5104905250493102c055b00f3072f109910370b940e6f0d6e0852029309800ff907b6015006f50dd400a205d40b471020053009a303910b3f0cff136d11b6008c02e7124a0947102a10cf0cf20ef7135200651171118d0c7e06c008a1127405a50e3c120406ca0b560b5e121404d100ce0a6f0ab6069102a41183038e09a50dcf0803098c077602d10e6d044703c00ad30fb00a2e092005ad074204730d5109dc0b7002400985035e12e60f440cde024108b80c6207bd133c01e70e430b6006ea138b032b07890c390a3402a10cc2108b0d6d0b4f0d7b06dc05ab11740bb311e60a070813004a036e122f0db00c1f09ee0b540d7e01030d8e0f5102f00ef90864086a04df0c5b027805fa0b82037405da10310cc2084a12c805550fb710030f7b05070d6b0ba10b740e03124a012e12980f5d037400d50e44133d0cc010dc002602d7029c0cde0da608e605940718076d10d5084d13240352047901730130026104e8124c0abc0a2d0e5903b20071066d050c10ca06e211c1114512ab0c9f09d40e86078910ba0e520eb4049406720254102a081b084d066209db0022006a024002db0b4e09b5119b0da707b60abb02bf07da0df01194117e1031069b114a0a4f0f010dec0b9312d10ac411530a150f5f0f9a100d0433098300c4084b04720518075b00ef0d7a0392126306e21254117a
private def sp857_Q1 : Nat := unpackTree pSplits10 kSplits10 0xd7d029a08350ef90e070f7f031a087a0d02013e012b04f00d2e0e10076c0bb1031500690f200f441183091506fb0ce50b630e450f8913a400dc10f9042502e40bb210d20353019e1107054e020f11bf02f6027a01cc0bae08340e7a033e03920cfb0520107c089505d60daf081905a4115b0a7a03180a630a7001570ca8104f0f5e0ad10167072f001e07fe04e606950ad61193019508cc0c3102fa0e8e0a70106a0dad0eaf03910352056107ed00230bf1064f0098055b006a05d406200c3c0a1806c109fe0db2123e135f0dca0325073d047503e80e510889125b03e108db0ddf0f200eef07690cfc0dbb13970b031246003512a10b900b37075d03370d7d05fa03310114012d07f80d7605fa117d09e10b3c069313ae0f4208e50d0c07cb0dd903a00c3705f50c4a0a7c0e3a102b11b9130d038509880742012b133b02540ca00ddd12bc08d409f713700ccb139607b70b4c00a9070f11410570010206a31111019403a40e3c02a4073b139105f3130c07f304440c72133f057c113b0a740a690729034403ae0c47117510890ed706350cbd065e0b890eb30d3c0c8e07c0022c036f086b0297049a0f950b76089602f6011500ef0ffc06a208730a610aba0c0c10aa05880df307cb08a411110c5e0b220d8204d30412123809ec0a110c3f0f1d058703e005de0eb110c70c0f02ca08ea0c4511d207c30a1c08f603fc0bb7096c0f44060e05a00e4d12c60206028a06330f790e000f1e109705240eb213a407c906f801dd05f50b8c08f90b250a660e5e10f2053004cb09cd0a800027012207dd0ac7132e1157119f040a110b00370a220671085f0e4b10ad0e5709b302e911f303cc04f4030d0a240bc610750cc7126e065c06c605c20ddf0f240e4d0db201a7131405ee002f08ab0cff117e08d40dc60f5009520547057a01680d4306e811120d3c100f074800af0abd11e00df601e00d0d02150dcb01a506bf035a0bc20870104c1310065c072207f4077b0f7204de0952011605b3092303b50795059b1352108a03f607a41195112f0f2e061a0a4d0b210cb603b9118f0fea07420cf804eb0cde009908f404eb03d60a9f0479136f12dd051f0c870cd8057c040b08a20512083103f50b6801d903df00b000c80bbc0bc0054a0a550ff910c60d9300200f16019f09dc11d40cfa113a0351097310c410750314006f03a111cd068402c9128106390b8b09770e3a0ee80079048b03300f1c0d57004a0a411030132a07810fa907d4018103de007c0ec8029e055a0183020408a50a0d0920078f0cd606ee05b010ec054910ac112e0cf900e800870050023e12d7070b0bcc123010a304ab00590dd001cd0d71098708d80d400d7911500362059e070101dd04560d2f0c1a05c80a7c03b70306131e1364007911600589084a055c0a7b006d10de0a32050313a4058d04a80da31359014f0ed804f508fc07420d960fee0510137312ee028708a7033e1058063b0e6607c407e910ba044900ba076c020912e00ab8060707c90da708980005059c07450f29067010ff12d809810ad012e6072403900b87072c075202c80bbc0aef138d06f41324072c09f0051b0cbc100b0d3c03bd11bb07870e100f6f031e011509c109bb0e0013100bed112e030209e7099e08f2056500980c37039c06660c890655061c0a3e0bc50e3c04ed029b0aa4007d08980aeb124106d70c01047206e2067d0a33067806ad06db063c0fd10d7602a2132712a50d030745040f0d440b800c1e0f2c09f80c2410b40c440bb7085a10df040d0e5f0b5d000f111e06db045504e909f9039f0d3f0a470b5602b9123504590f100ccf00cf129e03990b070dde04051371041d0391090a0a9804640ece0c4c0d8509870926028f0632139c0cc3132409f00cf3118211e2074c137b139f015811b908670b2b07110f4b0f3b06a503e009800d220311027f0dc00d3606a9082c119f118a06c70ba104a30ff10ce511a112ec10eb11380724058e12100d1601370eda04e2120603540e7902fc03f6050404cf047d0c38091d009a0c740f8305dc06db03cc0f650356054111dc10d003770fb102300e2e075a06b1139e107410ee013b122e071a0426091f09ab0b70001107260b2c0ed505150e6112e0022b0d2005d70fba0f590fee137b086310c1045d10e20b731271009a0baa0db001af09830d290477024c090708a807c009060b21054407131160048b02a30cf104470f5903a00b8909ea0fe60f2100830f39036900e905d60e9107ea0de9102f11180b9f0de20388016f0324082c04fd11f10dbb0d78071909cc10f40800112f02b802f80a4e119f0a690e2b10ef040603fb133001e6048c11000f700b4907c502e1
private def sp857_Q2 : Nat := unpackTree pSplits10 kSplits10 0x2240d2310150856057910c906c904a30e3e00ec10570c480f0307d8046d0c6d0fc70b13

private theorem sp857_step_1 : kronPowLoop8 sp857_bp 5039 sp7 14 5039 KBase 1 = sp857_f1 := by rfl
private theorem sp857_step_2 : kronComp8 sp857_bp 5039 sp7 5 5 sp857_f1 sp857_f1 = sp857_f2 := by rfl
private theorem sp857_step_3 : kronPowLoop8 sp857_bp 5039 sp7 14 5039 sp857_f2 1 = sp857_f3 := by rfl
private theorem sp857_step_6 : kronComp8 sp857_bp 5039 sp7 5 5 sp857_f3 sp857_f3 = sp857_f6 := by rfl
private theorem sp857_step_12 : kronComp8 sp857_bp 5039 sp7 5 5 sp857_f6 sp857_f6 = sp857_f12 := by rfl
private theorem sp857_step_13 : kronPowLoop8 sp857_bp 5039 sp7 14 5039 sp857_f12 1 = sp857_f13 := by rfl
private theorem sp857_step_26 : kronComp8 sp857_bp 5039 sp7 5 5 sp857_f13 sp857_f13 = sp857_f26 := by rfl
private theorem sp857_step_52 : kronComp8 sp857_bp 5039 sp7 5 5 sp857_f26 sp857_f26 = sp857_f52 := by rfl
private theorem sp857_step_104 : kronComp8 sp857_bp 5039 sp7 5 5 sp857_f52 sp857_f52 = sp857_f104 := by rfl
private theorem sp857_step_208 : kronComp8 sp857_bp 5039 sp7 5 5 sp857_f104 sp857_f104 = sp857_f208 := by rfl
private theorem sp857_step_209 : kronPowLoop8 sp857_bp 5039 sp7 14 5039 sp857_f208 1 = sp857_f209 := by rfl
private theorem sp857_step_418 : kronComp8 sp857_bp 5039 sp7 5 5 sp857_f209 sp857_f209 = sp857_f418 := by rfl
private theorem sp857_step_419 : kronPowLoop8 sp857_bp 5039 sp7 14 5039 sp857_f418 1 = sp857_f419 := by rfl
private theorem sp857_step_838 : kronComp8 sp857_bp 5039 sp7 5 5 sp857_f419 sp857_f419 = sp857_f838 := by rfl
private theorem sp857_step_839 : kronPowLoop8 sp857_bp 5039 sp7 14 5039 sp857_f838 1 = sp857_f839 := by rfl
private theorem sp857_g2_mod : modLimbs8 5039 sp7 sp857_g2 = sp857_g2 := by rfl
private theorem sp857_g2_top : sp857_g2 / fastPow KBase 2 = 1 := by rfl
private theorem sp857_o0_mod : modLimbs8 5039 sp7 sp857_o0 = sp857_o0 := by rfl
private theorem sp857_o0_top : sp857_o0 / fastPow KBase 3 = 1 := by rfl
private theorem sp857_o1_mod : modLimbs8 5039 sp7 sp857_o1 = sp857_o1 := by rfl
private theorem sp857_o1_top : sp857_o1 / fastPow KBase 13 = 1 := by rfl
private theorem sp857_o2_mod : modLimbs8 5039 sp7 sp857_o2 = sp857_o2 := by rfl
private theorem sp857_o2_top : sp857_o2 / fastPow KBase 839 = 1 := by rfl
private theorem sp857_mul_01 : modLimbs8 5039 sp7 (sp857_o0 * sp857_o1) = sp857_p01 := by rfl
private theorem sp857_mul_012 : modLimbs8 5039 sp7 (sp857_p01 * sp857_g2) = sp857_p012 := by rfl
private theorem sp857_mul_full : modLimbs8 5039 sp7 (sp857_p012 * sp857_o2) = trinomKron 857 5039 := by rfl
private theorem sp857_mul_g2o0 : modLimbs8 5039 sp7 (sp857_g2 * sp857_o0) = sp857_g2o0 := by rfl
private theorem sp857_mul_co1 : modLimbs8 5039 sp7 (sp857_g2o0 * sp857_o2) = sp857_co1 := by rfl
private theorem sp857_mul_o1_co1 : modLimbs8 5039 sp7 (sp857_o1 * sp857_co1) = trinomKron 857 5039 := by rfl
private theorem sp857_Q1_mod : modLimbs8 5039 sp7 sp857_Q1 = sp857_Q1 := by rfl
private theorem sp857_Q1_div0 : sp857_Q1 / fastPow KBase 844 = 0 := by rfl
private theorem sp857_div1 : modLimbs8 5039 sp7 (sp857_Q1 * sp857_o1 + KBase) = sp857_f13 := by rfl
private theorem sp857_Q2_mod : modLimbs8 5039 sp7 sp857_Q2 = sp857_Q2 := by rfl
private theorem sp857_Q2_div0 : sp857_Q2 / fastPow KBase 18 = 0 := by rfl
private theorem sp857_div2 : modLimbs8 5039 sp7 (sp857_Q2 * sp857_o2 + KBase) = sp857_f839 := by rfl
private theorem sp857_no_root : checkNoRootTrinom 857 5039 = true := by rfl

private theorem sp857_frob_valid (hell : IsPrimeNat 5039) : FrobValid 857 5039 13 sp857_f13 ∧ FrobValid 857 5039 839 sp857_f839 := by
  have hv : ValidKronParams 857 5039 7 := ⟨by decide, by decide, by decide, by decide⟩
  have hsp : IsSplitChain KBase8 7 sp7 := buildSplitPows_chain KBase8 7
  have hbp : sp857_bp = KBase ^ 857 := @fastPow_eq KBase 857 (by decide)
  have hq14 : 5039 < 2 ^ 14 := by decide
  have hkb5 : 5 ≤ 5 := by decide
  have hdeg : 857 ≤ 2 ^ (5 + 5) := by decide
  have hf1 := frobValid_base_fast hbp hv hsp hq14 sp857_step_1
  have hf2 := frobValid_comp_fast hbp hell hv hsp hkb5 hdeg hf1 hf1 sp857_step_2
  have hf3 := frobValid_pow_q_fast hbp hell hv hsp hq14 hf2 sp857_step_3
  have hf6 := frobValid_comp_fast hbp hell hv hsp hkb5 hdeg hf3 hf3 sp857_step_6
  have hf12 := frobValid_comp_fast hbp hell hv hsp hkb5 hdeg hf6 hf6 sp857_step_12
  have hf13 := frobValid_pow_q_fast hbp hell hv hsp hq14 hf12 sp857_step_13
  have hf26 := frobValid_comp_fast hbp hell hv hsp hkb5 hdeg hf13 hf13 sp857_step_26
  have hf52 := frobValid_comp_fast hbp hell hv hsp hkb5 hdeg hf26 hf26 sp857_step_52
  have hf104 := frobValid_comp_fast hbp hell hv hsp hkb5 hdeg hf52 hf52 sp857_step_104
  have hf208 := frobValid_comp_fast hbp hell hv hsp hkb5 hdeg hf104 hf104 sp857_step_208
  have hf209 := frobValid_pow_q_fast hbp hell hv hsp hq14 hf208 sp857_step_209
  have hf418 := frobValid_comp_fast hbp hell hv hsp hkb5 hdeg hf209 hf209 sp857_step_418
  have hf419 := frobValid_pow_q_fast hbp hell hv hsp hq14 hf418 sp857_step_419
  have hf838 := frobValid_comp_fast hbp hell hv hsp hkb5 hdeg hf419 hf419 sp857_step_838
  have hf839 := frobValid_pow_q_fast hbp hell hv hsp hq14 hf838 sp857_step_839
  exact ⟨hf13, hf839⟩

/-! ### Dedekind `S_1277` Splitting Witness for `sp1277` (`ell = 16057`, degrees `[2, 1, 43, 1231]`) -/

private def sp1277_bp : Nat := fastPow KBase 1277
private def sp1277_g2 : Nat := unpackTree pSplits11 kSplits11 0x11a341466
private def sp1277_o0 : Nat := unpackTree pSplits11 kSplits11 0x100da
private def sp1277_o1 : Nat := unpackTree pSplits11 kSplits11 0x127081e1b1ef6217113102684324c008332ed05eb38a81fb717443136249e34be26af2c6b22512fb700fb054d38b41b2e03f81351125e2bdd2412251318102b0a0d7531fc0f02247826f32c8a04ac09a201da3c200381
private def sp1277_o2 : Nat := unpackTree pSplits11 kSplits11 0x13b5c1674020813b0215101051b9709352e90275614370b8603b111d23ae13e1f2f1c1af22ae213080c94333f04330c2c031622bc13671f702c9b026f307015cf29562cf908bc3ac50dff26dc10c8348022300e9f260c323e141a1e8b30c11823287d254033a0005e39d1276f3098212e22ef1483009a29a7145510001a4e0966043221e72dde29213b4637cd28ff059605a0225634f63184055d2e2b107022d337fc051d1b500bf128f822b52f60268c0e6913c12618248c0df02ab2007e15a03d2522cf1c1d17d700b2123530763bd81c45294813f90af402e5103932ba110202a91de204bd3da00b32368f255e0a14358d21cb2e60239c171a1577104305290fc4073417340ff8040d0f7c0d720c8902a6045b187e29dd015b180b2fb231e0069b1e4125cd31f5013f2504185f0ce8270b0d5b161136c305d20d4815c119a3227532a3185500d62c1728da3602002e38ef0f80269621bd147f19b2240c2f6a1bb034b42e233b0e1496268a072a204126fb1ee5013229ea28a01a4c38e3392510ca310a20a42cf2050822f02e7c1ce11d70163826181d2d281c11ef2db2142d14d2294c107136e1093321750e94387810b6386311e7123e1d842f6f12893a4d1bf0192816812f35000909d304ad0126381028f81e19325833571704128106f93e2c1ca626c806d511b6311b0b002ab63d3d0b2316860bde05131a0216bc1bac31c818ee0e07033f0dd816f412242a35145538b7285a074f25b630c91d9820f211e534703e24246527563107360035c912692b5722be1383038321fd09aa1baa325e0b96315719291e810bef2a7304aa2a800df513c51ddb1c7405dc0504382c33b72f172384119d0e6535d40793202000d5305a20fd3d083aa53a4e181920f033fb37aa2ba1178b386438bc3c6922ef06070e5d064c06063d4a037428b2204a14131c78106305150661077130f139db33fd06562b7116542e5014ba3525331c30ba0c3c136a12f435c1075339531ccf1ba90e7a2bd12dc7366f0748302924f0382e35b331742d3834931e5237292e513b060fa81e66366b20920af121cd12870c1930930564378221253b3c26e42b3b08c30c86335931133942295816b137d121b00c0b276a10240d5439ad12943b9105050149384c3c6936e11a83179e12371fe90bd72e0810320a062dbb17012c7b0e1200e41c5d277918fd1a3a0054150d0c1a2d52045212301c63357026d038c914dc0e6d349313a23331232e2e6e07a41e053c543c1f3a4f054130360905257d20d90a1f2a063754341707e82a46191f0ded0bab2e9001153bef0ec22fe51ad80d6e0fd92ea52a6518a1155207e219541e3c11fd325830a8371e05442c52385c30660f0b268b37291d642b352b95094c35c420fb340a3815071b33e81bd132823c2703b435483a171f95135f089233b13a1738043b9325002d7413593b5d2d402e571a7f37ce0e9406c80271012e0af90582224e31d030c50acb0d4a017113bf353311072e2f21893e8830341c8408760861376621e105d7306b34ad0f6d134408461b9c376c344503e8308d04903b3520f00c2513c33b920cdf32dd226d3a6238f12ee321c507671ede386328192bc30cf0065919d722e1027a2d2f0bd10fd80dbf149939e4070a1360273e09923e4a217021f529543e6b07083afc3d3012d308d70b2820d2383e3cb00f3f0d93359602881ff2373d05bf12c93962192c0c333d4f349137ef144e12ba3a9b1d1f008712a20bdf2ce731281d1832033d6d219e1f0806a23e1321fd20582a7b2abf07ad2041001620131ef73ea33a4b224201320ddb1d310e4f2ddf0e191d1e2062227239ba17f5282110d425f4335e223e2b470dd42e7b315f26a7061826551b703acb1aba3cdd2e6026050d6b2c3c1336246c1a4c0be52a4f363d3a9621700555246d06f301a00f920896083a2b2823b936792ab13cce229f30260c8e3871220d1b1812261b013b061c85070802a007932fed19882bfc23c20fc427d004d919c42f680a9f1d6c2ff60ca03b98383d13f429470b500594165f0e3e02280dd22ccf2d7809f600ff1ecc203b3c213a4c2968349c061d0e660a5500660ff5201d11243ca215440ba9390a376e16bd0fb2168e33a105573335275a103b32622fb62919224b10aa150231a816fe24ab043a2a5c3d331ce638f6197a215209b60ff8268f2d0b3596362704283c35391a2cb9246c064302671fca08183b85326e01263d2716883c2b1d2a20bc19bb094d0de427c719b20dbf0a9718ab2d492f2028791b0707ed3ad23e6a1d0a275b1bd330a938763c8326011ac533800e791c8b22070a5a3a1d01ce125c2974259f1998133731741e79163719622f8b04f419b73cff14d61501199f2dac3cee393f1a4f1dd129cd32140eaf27cb3082079c242a14f4197c26e730dc336d1016110f360924fb207c152d2176293c27cb0f1c093823b709550d10337231591f4414bc0c290c710901342334e106371d8311593a400ff505333a6c39d6210c17301f613ae5075e2abf30a13b8d28422fc50f3f3c3f31b03c641c6d1b34320d07b0326c259925290c8d055c212c1f5a21ec3e590a9012be38e22dab33940d5e18f4354424df2e002824107225ae0250007b236d07b82ecd02f50b393b7d28c620bd051f32e801252faa07e13903032a2eb931dc1585349313ad19db38c20c301dca0773279f3e7603240023233e07fe31b813af2acd22d702530c8b0b762f652b4c2a3b206f0deb19e12a1909f5050a32b200e63e7538c309fd01fb145020ac226e167e2fb71b9a32d03c6a30322576047b0a16033a2aa126c934522b3113390a87345e294f13202f7d18011d3e218c08661d2f2f8c0e2010a42985384d2a4d11f71fbb3b3b1596252f0bed29ff213a15b62f970cbc35c6377b3b15398518b7149516071c4e2b392ca02fca357f0af2226031fa117127fc131814881ca90be3017138b301992d4b3e2707ca306500ff1dc91a620e0d32b905b00e9d0f761a9b05d43a8a3c4d3673366c21b1275e151d318d3cc900de2f903c7b18910c7d3a0a3676339d01761fc02287172d1904098b24db056c1e4128773cf831cc2c401ef8173c3852264f1c8f0662087b139427ee29873581282202e614bd257313ca0e491f5f294527be294129093ea60b6f199714953bfb268235bf2d0f14540ef912ca330c3c281fa30b641de53ad60ff40d12398f34572869294019da051529c22df9297d1b550e03016a2d4d393f2dcb1f27126a0c0715ca35010ece33b13d363e8811bd2eb01ec30f2317f52ec334d6087021523988072738540d5435c137b31c0d26e80f37208e2382215339ec22ac28903afe342c1f8f208e13df389d0c473a650ce9006d1e571b1e0d762387315d092711fe28a73690178c28920602304a1d5435b60b9120f315d030571b4b3341289e2a6f3cf11c5903c02929
private def sp1277_p01 : Nat := unpackTree pSplits11 kSplits11 0x127e208a3081308e12176367229de337d250905d41d991a6a259c2895270706ca3a3c09e23a2501f935941ee0148b2019213606631aed21a901b33c120f0513f6324c23a73c952e98175c053036e6188a1ff518b501b80b2e
private def sp1277_p012 : Nat := unpackTree pSplits11 kSplits11 0x1035d32d010472c71149627a20eb1102630c123b7095c018b29f93cdc3a7c28140ec6178d0bf30d502a0a2ed03dc101f5250d0d811cd53844256c04a30309318f015820e216d003be0d871e0f1caa1f7b1e1e07083c943dec2dbe3042
private def sp1277_g2o0 : Nat := unpackTree pSplits11 kSplits11 0x11b0e18eb3846
private def sp1277_co1 : Nat := unpackTree pSplits11 kSplits11 0x117b117640d3d295f029f2b0808791a121fa01460022f10733d8c2f2e326e2e9f154016fa3e4a38332a531d35042c266f100c2a8f0e10113a057901981bc1149d3ae507fe015b09730e5c09dc2c1720c2226b3a070740087e300d18851218048b119d354a1cda0dc813b614781f223dc21b0e078e19af27ee3ba428cc25ae33bf3b1d0edc25993a1a37ef23c93a1932cc1dc529bd15b7346209572e311589330c2f27021307031f9e18653c8d1d0e10600e49317b311d2b70037f3619008400cc054e28011859164018ef26ae1b6f20b4362f363821e6362809de06b40e1d139303262c382a34134411a72dc923f91683390508380ae42852167a075f26792a0837e42ef1142e3df923c8346a2a8401c1022e1c672dcb19623a143aa8238b3cb8107b323311d835f81ccd387f1f6204da00c220fa070a04f92a0b1adb17fd03630f0c14a715f02a452ed72c8e3284333e08352a2b2a900379038d0d72154438752bb11a830af12a960dcd134e36b40d1815ad20a835e02794105a25ff024824dc259a3dbc351d19b4353b3c47102309c7105517eb2ece2bf2293b310d0df50e341b2632352fb61301070b34932b0f094328c61946324c369012853d8128d6318629fa2e0e36162ef70f232d3136ae222828923b1b30cc0a671f6c0fee3a512c863ddb2c371f8621242d3a1ed03a320f8618091f4b38183d8d00f4303e386413133aab0e751de8019d03ec3a6b142e31042b4602d3040028f12567047e15950f2631c31a303de610e23b0a040c08741b2a30860e66356e308208170c6c313c32452ec23c72181d0a962ccf26171bc70a4c2e0a0a9802880ef4184a3aad3bf52b7315103e2e10d236f0271d318f123b189b30961bbf28be0a0a19a010d613701e3a3ac30cb130f037401fc72911027f35e93e651cd5252b21431afb25a025ce07a428d42fd5206f1d4e1d6a00a71c8a03973a5d21922e130c6c22ec265a3612033a2d9c2e3a20c32d150761134728a3139b2e812091010d10b13684068332c210673b10120f2b313e2c3e5d3d0a22e51a950672123c39c50b613c26399a3060066e27340b441c3230971f650c400c9237f2339c2699353d2f2913c52350078d06ed1ab2185c135220b73d902c77284f12653414115b17f93e060b650fbe0119394e387126963d97150512673e07095437a92acf39af3b6431c10dfa21e9162606ae2c33110c066c3c5d0d84170523b40a62192705bf1ee62f7c37e0045f3519174a092d2db61d483b8e075f1e1c0f1c18e916981eeb09b43a452f2734743cbd12f914a002200b7029b631d02a5d0e2e179b366922fe399420b318732e250fe3367d30bf10a813731d4a0b6b215339c224573cc82f7018e7346a13f31a8636580c041f9232193c3307a80b3d11e41f791203356630d336e228e10ffb021902383b36229834a522202fb72c2b0c6a066d02061b46333e1a2d106b35ca230921f10ed81afc26de089304741d8b3023179e38b003b83adf277a27e03176231e3db211b52b08000e0dbb29023bde1b2013c419ae30b9141a37eb3299230d0b97259127091733258a2aee0de40f5112cc3e5d192e010334510a4c2a2508641154198d207210a236e00c53376014c210f4104306ea08fb1ffe149721933d6308ac236230a601dd317615bd3801311e203c127d206502080a0b3c0b3a1f25b321b614cc371915f01eef12a0392a2f3926813e570c95274231dc1eaa3cea11051f0737f43dda237b307b297236a625662f00183331e611772d191c712bad035537ff0fdc0eab108601dd0eab3c1b3c15161325f0266037a30f6d119f343310152bc7026a21371a4f1cc80fa518371833368124e939c319912d9b1d781ca734f53b9d1eb62b3a3bec13c93e88355f317a136d28f81a80291f1c4934280c0c342f0d6e3c12382a1d5c24f7272d320c3c9c1bf428c53d7430ea2da22c9d3a1418302b8e19b107fd19c126a715732670126c1342175e01202cae2b5c1f3b3cbf17ce1bcd2cc53a012bc916e63b9a35c3127c3af12fe03394052c009b129a024802b8397e0c66190710a72cde2b22128e3291306431620bde3b3c342900d1147b025205932a59277f20042a240d67182c065d3cbe3c95058b3214203107db35150fc40082333d2f3533ef128627391b412545142e175804b10063014212f5048808e32b861e1938192f8a3c4435e031641a15306d20580e4d1b98389a35fb1c1e1f1731693795152c3dd90aa90056132335731ae105fa2651162f115e18c1323c11bb23e30d64103e20932e0237b421492705158f3a3d3bd632033772029309b4238f27901d6b12a0091f13ac336e280c0ddb1aaf0c722d99394c3411308527711a0830c02245275a0d49232e01271b0709632f9335ae1adc170f30a43e743dfc2c912cfc2f672d3c2ef6276d391c20e634d02fde1be23e9607ea03591e3f07c50c3f2e3f2d8011670cd8160a347f15cc23682b9337ce128d08f9205b0fa30d02132834ec254927852fe02a142c951dec0dd515c338363a6706e2363a212735d3028f1de619671b500e293cff0eba37302bd2360e033223e3270e076901b9055d1ae725a723543c441563342f3acc03540ef5208236221bd1052628e623c93e2d3a0411e81b600f6b011e01d71e6c3e3524d112c325522f1d134806bf3a1f094a1b34013835e91fe207b90afb02a900263e14222625ca10a83be03859389622c8132136f73aee1fb220ec2ff922e60364229b36320df302c710db308d30c513a916c6216f11282d0c2e943db13b7812283cb41d3211ba3d4901df0a47399808b01806314e1de105e71d05301d0ec8177b35121b5d143936cd10b230902657384418b21b0619680a0a0abd08ec0f8514b113713826319715da3e163c8f1d8638b528261fd607d938013a5b0e0f044f23e31bf726e312930928239a3bba379c254e2ca11b7032cc05b53c3918933b3023a1264725ee18b31d3f2890027a0f7133f21d231f3722b03e510b30095a2b2415a219e7228806a210eb1ee914db032920a52d210b6208650a44388117bc082d1ef415e21c501d9a220a120c270b1b9e343e0fc1292e16ce074238e1120a22df13b31c9837410bdc01fe0a553d012c4d3df602c23c5526ab3c6d17e909f72e5629f00c82207f23232bbc1b660fb631df0fba1cdb155a3e4610e12e853d910d701c81062d396f141a29dc23c626bf3b203bfa394934401aa90bc40c15078e098c012a271a37621bbd08903adb2ad9254a18b30b50161b1d1d288e16681e1a304b30c1385113e81a3535ba1b1c23273589247f1f9628140a703dac15b83ad434e10392036626a5309d3c7039dd3199203521b517141d141765128125490f322d470ec419ba07463cec0d2a018c348b0532354f2e0907f931b621041b0e30ad11de2dd90e670db2388e13fb29ec238d3a52140e0c3a0b4127a40dcf15e423f1
private def sp1277_f1 : Nat := unpackTree pSplits11 kSplits11 0x1000c004200dc01ef0318039c031801ef00dc0042000c00010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def sp1277_f2 : Nat := unpackTree pSplits11 kSplits11 0x112f117431ff0e8c1aa82169315a363d292604e3238008d73e2e111f25ec1691337e2f9b3b0d22a1129e2b5e2cc9202f310919991c330e8412c022d0274b1e02290c3c4420352e5d2d5301e53c761287153720682f20149f171d03a60adf24c4297e0ce31fb03ea10fe336600d8927811bdf39f227dc1cf43dc11793386d2be33d640569370736dc328a18c3279a2e7625e21fce09c208821d20398122cf11d6360913af217b161b2e381d34161f15370896019b298331071b521eca247a1b58248104da1379174f025a12eb15c10e9902a306aa1b6834e10ec201a42b85016f16ca16732c2537132b872adb12dd305128c60e392737303910a019061f71338b0e393142059c20493d913788380803a81aa518fa290521250d000de130a102f530ae3a132fc2063508a41a491138221831b61a7a2e70260f377014222e4a331c1a7418981b30318b096f1a253c253e201fe82589187803712b1d16d23b3d0bc30bf43a0e113f0fe20ead14f23a5a3e431cf01bb908fa09e608c00cc10c0e21d23327206b31f10270209c35783bc81614107e3ea23e0a39373a21233c19c4252f2e7a2c580f8e2a54392a0dd91f502f2c12fb0e0129f231b01877008f39ca2ca724fa3e662127118d3bf507291ebb2c691fbb0ea80aea2f7d2bd537e4244b0ebb21060bb110b1180b0def0636069032641b940ed12b041a4b1ba6253639ed1d6e2dab01743af41106045424222e7f2025121425050a3d156a0f4a2a3a12a221942f3320be21fb3207260204f31f5208df039738a90307183910b507ff1588184e07562bfc36ee3b7305c4391707df061a260e0135340409bf1a7a144619e2398b340a31bf2fba19d9117b1aba162306733a9921311ac91dfc0d8e3d9114a724ff17a01bac1079001837b631cd2bd908781c3c056002f935543c4e11403cea25d62b3d18cb09971d6932aa1cbf2da90c9629d032692b33289b29810d9a20f9132c0616206a311e2f590b54107d087c04cc2abf30db0f4b0dc0226409fd027536d022c50cdc23b40835122e14ab0c020365332e2c823679347536f51fdf10dd2a0d3aeb1593298329bf109e0bdc1d4d13d02e9e0da415db36190b042e47373406ef1dae1b5d02f6035824bb0cbe310432f326e31db50d8930a826341da415d0000c01440e4e20e413e2319a33dc0ac40489162221352d72282807992a6829ee0e8a315438741f64145f0a9a0b741b402a9b1950085a1f8525ef1b6d2cf6169006d0090e10fd196632851ffa0da62b3e1c643e183bf232bf3c1f307c0ca40bc52b6114dc2142210c1559127c0a651ecc1d460705226e10d91bfe33bf0224181f1d17140f36373de834181d221a313e6d262c12102d791b562dc93ce6206635b70953336a171224ba0a37055832e10c090c3907dc34e0202c15b33172099539dc07dc289636ae21422ba63b1a16952d86084505811e4807b92d6b2e9d30511d5d10251b31015f1391128d1457166127fd2c6a32a01b1137d139591c3e01233a542827230931d62b342aef3c153def33af01a71527147821c70dc6149017a622441ed921520ee13b8f012425c009c8392e0c2a392421c42fad355d0dbc3dcc28850d4536fc3cdf377a357f1ce70f652dc12ca73b6a10ee268d1ec3332500c6249c0c052dc71cb70d562cb5078f0b6114d8189015640b1539c30f491eba0698119702d4166e3a2a05a93e972051070f229007281abd387d049e30833a2f31993bfc269e2ae430c61c542d0336110f343b9a0ac20450176c1bd62ff10f7a0aa60c34070f276415062c031c6d081b30323c761df134a633243caa1f590c4b2b7001562eb5281a311c20c50a152cb23c3d1f7d398c0c541a9e0e061abf2bb9243104d11b9726c029a6076c378f0c561c5a2b89158735a42e18108f0ee909550020309c0d72339c2d352ab52ade013703d13783086b26961c7f0249063135780283334118b81c0a31dc0be526780e083d963d5e08ed34571753083612e03aee19dc11f5036904f40a502ef91a6913de31633d71172d38fa04501076049a1e6610273c3f14c12ec23d1e0a0e0034359136c6169916433b1c34a2026b35d01f432f3719e521cb2aa535af069c24c20c0f10e526e32a5f3cab2f29182d26ed1d3506ea23ee2b4033d0258a2a52202b30890786140e1b3529e201cb300005cb05b41981031c05201f110bf1099221fa2bf9279b1f45126b12152569299833e331b2282504993127145c3c3113fa1fa002de3d4313c3237d0c473bc035a32b5c0b6c177932cd38c82584167d10c6207a16d42e1d2bba38361c6735df17c524fa3eb43b1d03c016d0287f35ee274e39f51d1f38c523fe04f6094517bf3e5c0b7533f52e380ed4229121fc33c0299005b934a21018269e1bac30ba008c06f0351d27d30e8915572f1f1f6420e310552f9d0aad220a2d922f653059038133531d112b0225dc3e601b6b25b30093172b3b7119280482025838312b0614f41c6800672baf02fb241003de09e20e6f22ba14743b011dd4244911fd181a0710201a3c8e20e5340238ba2de71f73392903c40c2f36a51cfb253b2ee321030158093d21cf0a4b22b31d45244d38261cf61864245e07d0329138e00be5019614e71c91063e347c30bd2526303009953ae322f211e030a63b7311043259381b033a2ac51b11323f05502f290aaf32fa25d6238217a614c73ea418f03086163d23bb28140c1321061e8d3a030fb2074c186b172a0135355918531df8322031741f4021892f1425c32f9c09883129371707c439103d0432af04e829322eeb395a236b3bce0c17051c2b5d23a0203d117a219f33382d0b1807108929e00c45115e130b2a1800af36780cb3051b25c92311294d0f4734e0270207d429ed2bdd2fd020841aad00f82c8c289e2c5604622dee2a4016ac3c4b2e12196822ab35c703f227fe2c370cbf27640fd324c515772feb3e7204f315700cf12b9f3a24190f34981a033cc73e22395e041632b6358503250eb63d5c1bdb193b158b381d223a205624783ada2b36136223f801fa381c2df8274c34692cd419470aff1bda1281333e15db1e8814521aa7079736532e7914a2018b295f27d21a87342f06bc2a453c8131cc10d71e432f78332410ec0be122171ba500753ae02a3c1abc34450dfd2f852b4f37f312580bda16f233291fbe34c6244026413734396f0ae02802053b1c5d0bdb13863707154c135500651a2c365e333008491d880aea23052ebc3b0e107c2ec80997023e26af0c2e28851c8d314d3d3c213f17d437c1343a1cec35f8265f00d923660dd22c760f2e25fc152b15fe0f461af017fe346e04960b54076222be18bc2d9a13d519b30c790bcb3bdc3b7422e93a512bad2ebd0a86059619cf0f43314a30f6278e389002b8291d2f323a3017371cb836e838d63a4e05343ce8170f333711782d46007e2ebe17042a9212fa181c38e80a663db7399f24831afa284e2d3f01ed15582c2e0aed0dbc05ee24670cda351c34d4249f2d58317a2be70ba20f8e3e79147023e6089c15d929161d11080f349d1b200e2a20842d8a1635099b185d3509121c14b3
private def sp1277_f4 : Nat := unpackTree pSplits11 kSplits11 0x98f2c3e03091dbb376c21760a1532aa192f2f5e09120103380e0d6e30fc278d2a430c5c290b26a005081cb62d162c1516be22c3241d315e130b20270e7c03a830ad027c310c02fe278e04a433ff24c900282c302f3a2694203916470abc22041d722644112328190a6e399b19e1291d33a31db42ac1026d0e2c3e60096205741ab7164a00a924440b2c27681788359a150e3876261b1f3511da140a0aa710ce3bcf2a4b197a0d90359d3ba40c30313c00e22adf3176202b27641f1e35f21bd00be9345f178a06fc2b6b28ad0bb7016a3ddd1898107017fd296d325d247d3d933c422fab2191206d1e49038d3d433d973c0313a600d333932ce41ca61b1906bd045928210d5835951313145125650054048e278612af052724a60778227b3bfc04d23073107f181822ce3a5b04fe3b3b336003ab141714a7146615ef173c0d4a325906e228bc1025236b09de158c3925169204e833520b7d26a21a59150e086b02082fba34a1338d34863e61279721240d420f000fee1da934bc1a292d891ca707d32805172b28e912d226fe3834285a33cf392d319419000a65344f19d001c828230d270fd11d3e27d533e704f8305d14fe331632e612dd0454124c22650c99284d2377353d20a919ba01fb13f618f417dc272225f50c7732380e7908463c39179920552b373a042ebb0449222c3a3717a42d211c121d5a3caa2fd120cd379907561892247304ba28e208633047069930c9171b2b75002222b217731ec5033c07de1e160d4a10a924db286c2a833cce191316581a55338c31fb2ec338bf3e562528145133a40d0d2c5300381d5d101b3213377701a0208e16ab16ca1d910ee424d41ae511680d8b10a104302e4e3a47124e240026d618ef2f0b2b1a11523b162c55126b3d0e3b1c1d4901d016843a870bd200a6180d2dee065710c022662aea11cf05d2220f031433983c7d29a4082b11da1e4d2a5f285435a2096b1a0122d139a2162b20ed21ef0602146a23b929c42e2809d10c972a1d1fa62cf1381226f61aea0aaf2156393025d51c07328534ec0e720cfa357e130a142f208c38be2eb23c1521490fbc00f61185329435e20a53397a0b5633571a7c031b1ec02235264d2a752ca234253b4b315537292a660cd620f3101925710334375717dd127d345a07491ecc0fba176a3981079e3d311b9510050c580cc91cd3097b00f830841d813dd30ba038c3291e112b1db01e4212f411bb2b341954343f36441876262f191b383d307f399a3e97337419392b133b232bf320dc2463120f029a19e103e226900f612b183d6d22f800ca08b108be39a92c70390f328e09c72f6822d9148f3d05307e1a1a23e436b33105331e208a395811352b8e2b942db22a953b1624100238324a2c8e3d3833c92ccb1fe61dc01b5e1b2d03703a89235418e804cd07a135921d1e3b6f3a1112943d4a1c03384508081380035f04d238eb279f055031163d8237fc0a4a3c083b2013bc0baf1fe7250f282229c7221f3a9b1be42e6a13371cc726e522f217241bfc2c0a3dd2363a09431a3b16821e8f2148384b015310d128aa399e31022c33001a333a0588063a3449051d365427b526293ae1360e2c4c172c14d03932281814b0208911ba3af32c31142313ff2fe027bf23240b711eaa0a5a326c3e3d2c5625130f4f1a3019d92a481d52240832ed03053366104800ab0f8b231414ba0c5f122f12a331320236027715dd2e2f05cd2db20c83160717eb2e0815b702a30e9525e82ccd35630d3407422f2b0eb535213ce9369e00a509f613651bd7124700ba1dc314490ae3396d2e7405ed3e5201993e4a26883d020ccf123219e62fa30a26004436de282c26a039803a30072a3b632035351921df0b900e9c194912a3258325d1110f13770dd31895307431b22a4538a705df1d2c116f14e31bc61ccc04483457064e1f4812973959275a299126003e3a26d409b5136c0bd8166804a33b7f1de53a80278702873318373939272f601bed0d0b2537018327cc05700e1f2d0020c908c102e50b882c77156129a20d15102f251904f71d681e203a2a0c523d3801f20f2e09e90b5f318e03923c101cbd2b132d481d261af409663d7d343204a516152fa418ed1ba53dd12d261c062dbf0bee279a182136c402eb17721a6e0c2e02760660201a2c4c00f51e8e27cd301e081635a12e0d2f6426d31fcb1c301daa1b0a349720dd37a839ec27aa3eb71395085e04ac1e7f176904be1d0a088512593de43724041d1dfe2dc419ef2dd60a55170b3e6217e33e7227880a44061b1ead1b251529173a08563030055b1c682bcd271b1ad63a23337418f11bd11b122cc2015b379104e83d672e8028863268014d35c82476139d220d03f817cc0b4b087e065427cb06bb3006272d0ca012432f7c286833b43e552e23113c239311a01c78151f0a8936743d3f11fb335210e63bca1e7b2a9c0915037d116209bf23453c34196a314a0e691c2e35d12a153e383de7152c1e830ef2367808713de32fab1600026619f20aea37822196139017e53a09384a288c1eed23ba19672dae164013170baa1ec71718346e014a0bd323c3031f15f43b6b3230005332ec253e119c0b4f32de3bce1ca30b583c9334b307ba3e911b361d1704561d4429d2352b23703126026a2d49338f397435990b9f2e150fe025ae0c8e1da5354c1c0d1db41bfc09600f1d1d6b28ee3dc2011f0200368d071a36a22dc3102233c002e0220005b50c2e2a73029d2ac004cc08212871066c213f16f230980be8255238f0366d07b226d70f69154330f9118602b20d382726260c3c1f1f013799128219440bb60e5e1c85206b3901251509bb332011a61b5211673d0f1bc138040a1e10f400c5152a38db352d22cd2a29094d0db2111c375525b41bb025b7377f1f631a57339b31c616842bbf12f419a732c22cf5326900fb14de1bb90aff0a7d27e80eea195d29c420530c2e2f4f10a80b5a1fbf39e51e1f21c726ad2ace1dfc3ca9005e1ec335613e860e35285e2af8162e35d300cd1ca42dc624a80f902ea20076092722e208022dd436390f79301c11742e512871244d1c1d1468160c2e053a952519011017b709451e2a03f91ea017560c870bc830eb260d05a80955216732e10d2b316703201b8a1b050618024d1da72e733d84312a149d223e20300da713913846391a1fe039ff1c8313af393414361614150c3c9827c2229c2c24322d26171aab2ac71d412ad709af25ce0a1d162e37e40ee511dc0abb1e9a331c34561db8007c23de24d926be3a8422480b2d1e4630e6277f027a384438e83af322611c5f250813583a4c261c27dc350b2b3e3e002f3b30fc38ec19c122ea2ac3265021110cb2331222ce162d04f52dba05553b85093d0ddc1a29295731da16f007743ba718512cd50c320ff93d822f0637b426ef17930aad176139523999082a28a7114628621a980a4116d415953dd10b72385330c51ed839642e4c017734a02a2f220e1e2e1b9623cd1be73b9030ec242a193910d72db216472e7021a12c453bb2177023f42d7018991e7200a025550b023c6c08fa2c662fe117862fdb2e97
private def sp1277_f5 : Nat := unpackTree pSplits11 kSplits11 0x1ece042513a216402f900638110e0f4023ef348708a8090f179308131cda27012ed301c23d0a335924790de1324f13a71a120bd116a90eec2b26025e385b2b8b3e040814316909d93e7208e93da3141727be25b504d22b5b120e18bb3b783cc22bee1e6f0b8c1c44259d02b31ce62fb833d319a02e2730280211143e376e34d321aa3e8627a4330e3a8b30ab10530be33d6c28c213bf348928f30ad3190521793a1e269b247d095e011d0c2f331007dc1914207d37272554168d13312f19254c1be6376510880c6b273a125e30cf0d883a4b2d98214f0c72176e091c269e18a80f6916cd143014fc127024280148157608d51dd9145d10782b761b5609c627732ecd1e8d16bf38e0339a1ab2069721fb1f6b018709a43bd0177518853d4b17cb3ce7305b3e2929bc10c1230d32c2388e013d338a07ee39a81ddd10f923d533d020421a28214a3af53ca2164b10811d231c2914800e5011833135049d18a71f5f2b5c266b14ee1ea809db2a24268526431fd4346c37d310f0121422262f321099255926a615d9066b3a6a2fc50b8728021399209d31fc1a3702753c0302e209ae234c3cab205d372e1f100138071a2c67353508a4143422771913224e20432de5320b3d9a3c7933660e350a110f6c12ea2b761cdb1aa70b6a0c81086f2728127415370d0a11c335023e3e297e12f63e172f0f02893d1e2336139b27d807fd08dc16d0381a2ad423242975384211d033eb162a03e201ab1dc319a93965112f2ec02ce21c1f26af08bc185019c9032625a034eb17002c4206ab308729b63deb11d0112e25501f002a8906a60b8c20d7387b2712301233b13df921682668224007992d27357435dd055b1e99119c3d7a18c2320c33592ecb179327db2ff92d92334200f416d024893c391202144009a5126e139518e63139308a3af914721df3171839ce19bc0466321c38d3275c0ac92b031efa135317332fde0b340734279e159812660baa0cf5002e330019e8193c073629d20664247637412f952eb403f236e42e1000861b3c2f9037d30cdd14a408bb0f0535031f95103a05f8142b036038a2194d1def0d44074015f722240811340511c013be331c2f2d2c6017bf3d38394338c61e2f2f13296c00172f823ad53cb90d2e298133743e782b8e1c82068108f41a5503fb046205dd3acf35c337b022a61ea6327c0efc28fe11ef26e82384183c161206fc154b036a160628c53a2e27493a7d28130f2b1f7d1b3e237e16532c5d2eb80cac2d733ad20220113d3dbb30ac2893001e16582a81121c33a512ea08e60a8d21ee14f239122df8269534640fc8042e0d600b4d2e9004b723093b9a27522230182b3b9309032d563398214f0ce21440362926b729b122711f560b1024fa3b3710201e341ea835f92c652026088101e632d11b1e39ad09722922068915af029419f719ce18713701130c02571ac43741163f26712076186c04a717c939363bfe21a1293d171c056a13a73eb4140c24e93d3e0db000fe189b0c0f1e8a384b01f51112056509c13bbf3e67311639790733075838ef28da0cbf05762d97158d23c833ed1c680026129716e6389f2db8290c348528f0280a13181178062b3e1922e12eb33dee2f9029a9042602a028c70bef1f78357c29b61845118e2059371d12523c811bec30cc1c762800214213c31b0c2f211c2507b432b42d993dbb3d5a2cfc0ac6261532971d6b083a079310fa1b8932883aaa332e28a4345a0a381a35196f2899023428ab12a801a323b404a3041b2d0625371e7601020c65395f0f112b750586063203a93c8d1c370ab021640e3c2d6e356d02bf24ad1fd213b300c22e792df921d13e880f3e0866180207a932a11dd107040dfd28c5161f262c3ace310c11ce0fa5257b270c116c01f519aa0a8818783a4e33cc3a681b37006b29e03af626e3156234e10ea832be078026792ba9322f04ac12542e710fb118da3e1821cd344e014e095628201e761065219e3a78093e18da31ad2c1328ba2e33326f3b4b2f31381816162f0b1afd39f123f20d0f35d322581abb090e148d3c0823992ba0301738613c482b4b23923cfc26a4305339be17c51a00016b1cae05053c063bc01eb61aa9238b3be3334c21c6188c1f59363a26bf3a5822831f5b0ab8264b2af1230639c634fe112c2d473b2300a33c3a1557108b04f2244a1d3e1e3725f50d562a8e11e82fd1173911452bca0b7701cc067b02790ee12acb0176365022b406dd29f02e4728c13c1716c605143d752df937c00fdf2ee70b9102ab119a2cbe33b9007007f228ec334b109521013bad33651ce603bc117b39731fec280e09bc3bbb10da293321a53d0a25f4170f014538df33c127d01cce300a3dca1ff412451902144f2a652c4f134634ee2db226e41b0f247701d70c783e152e41091c2c680044202d2d65119c17fb35e826401954087f25332fc8010e0e7607dd1f7a262f0659040e1bc12cc12bec26cf2474051327d6306d1b6232d33ba60d4e21283ead0643027e328b153014e83b673e5e32a12a233db92cec034d13cd270f066002bc14c021a3226a27461f532b7a31f322e6098e10ed064f37931ff408b9316c092c2883072714a5111c29e419db12283963216036c0206037f715f42ce4088d214919923121253831d00f1c3d580c1509ca33be14d427b339aa2a9a2fd03df2061021be25af1df82ce8206a2c4b2e4912bd086a04ab267836c83b611d76083b33f9378d2de313c025d4336d321c22b83e5d013412510d303d401f031ad12d142d363c0a19b21d7306c0327b0bab29b512d2058113e511d3252d023d35b732522e6807c13695344f098610ff308819940b86047039ea00a80318304e3c0c16d30213176932eb248b1cb21eb3365f389b326f29932eeb18bd03001fda371a1a330ec114c00c80142b1ae134fa3c9203233968390e35533d423bbb2c131b6c343e192c05ac3e3f1562373f194a217a27b61d3935893acb27a7267e172305740de90c030ddb0ad536970aea340632f920150fd821130408263b1eb40e7118b92a7b05eb069d18853af91b641c80022f07e22c97289d0c91249b21ad01b912323a8f2a413ba02a9b075e03df2a1137923b900f672d4135a7188013ec0d003d5c16171c7810c218b825263eac0b63269a1e5b3ba92647394725f222270ad328811bbf075e337239ca112d3c8f33c7213d1c5e17721e440b11101020ea006703901ae030aa05ea023a165420d023103c403467210336d138320af41c891b7834f5040a1a0632041dce286e37eb17e10de90e66362422dd0a913d813bb62f4100f804d630db2e3d1af9272f2db927fa2cf12ee007f134f614dd292520db27de0ae13cb63bf20ea30665301d35201d5d3eb127c526f9253e1aac3e141215167c1ed10b1f15bf352d12862e4d308c1b9c09c63d6b31161a0412fe35be33793df42d7d17bb22b837b0283712c813963c4b33822912297c14780e953674071933513b6e14f0391e36d91dba201c192d14a93dd82d4e1c1819b626a500f5376e10650dcd0bdf2ffe1fd9160f354e38610e2a1e90072f05823472121726a436b73269
private def sp1277_f10 : Nat := unpackTree pSplits11 kSplits11 0x1a2a024320a23aeb22dc271a101a284207263b710fff18d83c1d090f1aa511e40af408a3316a1cc70bda1b700c1a166b10e007c501cb088010e624d230a530a13da70452188d1bc21f6806f522693dd10f0e17af21fb1265115b2ec40ab222ea16870179046003b51d1b0b553cea308e31a635ff270337011891085f0ed1246907c9366b09cc3b5800641f9c042f2a0d1444324f0ca9351603851c6822031dc91c062e3a0a31356813a200dc228331f22e29141127db28c80cf21b0739b931fb0e993dd336b338023dd334e52b42158e0f9f054f19a91fc60e30133224110e162da316d209cd189f2e9428a40673059f34132bac0a5b33df129301a507ba1b4b071c009c00230e6b06871e783852392308c0243701fc27ee16902f8b3a5f1c460e0012c606b4028a080a13e9271f03412a870c9830b1098c213420fe019d3bed06701589386e06af11ae1e7e2c2a350a0e1a11f22f040c660f903710102a1ba31664333711f317753b7b2bf207810cd8042d075026f2348200593024387d23932c380e4c09111e36289d191c136f0bcc1f14201033cd05ed23f429932093059227ad28a32f823d19147231d60b340aa404ad0c661921360f30ee39b02bcf2f7b310720061aef114b14cc07453a8c0b3601ee0417088e3959292b00083098140330c43de81e5a27ca15fd1d6b380622e932e62e4b376f198a2e560b9b33b3152f1b6833b50fb304991aad39e82d061b8d0ff10feb276a3d3f20ff168010301a7e2871042505683bba2ef627132fb51cde37783386181d033d1274103a1a7f364604940b331d5323e92cdd2a6a2d7b0c0b14290a3109ba3a5c3b9b0cbd30a229213246156d059b21c605d90a83084c35bb0ed816a41c610ba43e311b9d1b7d13c60f6d0d862f6a2e7d2cbb2ad907e71e402202390c048c066437f7052017b71c54350a0ea91a4124ac278415133cd738de15ab260f2ddc270a11071c893b420618270d365f344f17da096c127d07dc287e33a60afc2a5d197c1a1308b6216811a804471189321e34e2195817a80cee2f36304d23a417e83916336a278d0ef7182d35e938d609c6019c17352c86005b1ed60dae094539cd23ac0dd7268b070f2c8d17a909bf0125011e29c13082006b165624fc2cd00cd1244723730d93332626f92242105a26430ef61541118e2bf7026f0aee1b232ec938b30dc317e2142f1c91210b237d1c7a1a092d0206aa161a3b142a362f872fff3b7820fc3ead00a911d80bf61d7f10010b7c19f2194331de309c307535e02ae10a3b0eaa2ff712bb0d7523a017c23194314512b4018c208f067102f4303139fd060c2c9713ed37b61ada12dc09d5038f056113913ae9022c3b87117528370d5e15a32bf1366d2b6e1a753663271613ba29b8098709e31df3379a19110d672ee700ec128a29223cd4337536fe1a0b0f8935f5012b00800c1a226b369037ba294012530ac00bb32b3b008f329f052b008430cf29b83204124c307a1bc21afe2344347602553cdc0c51111015c619fa335923e03dcd1cb4174520dd278001d8062b1e8c26ab120f2261338b0d9b14110fdc04f421532a45218d12ae13ec2bc01914163613d2023c3b1a33ea361915cb23e631e8147e00fc10af0af8201c3e9824572601297f2ce11f201d6509f320fe26a51881000525512492096e23043c5019a612b40794377625f9097d2111371c266d36722049194837d1014c060d220003991aba2ba7328505e8311329c529dd3d4d355615f12048273013373c4e073635c22eae038e01e10cf21f42037c13ed34f209ec2b76240713a31eac11d10b5508053e5c0ab43e1924fb2e6c01cc1259180001983ba42f4908ce394534983a1512721d743b6b305237ae21ea272e195e281e1bb620d833f33bcc0210035412fe3eab25703254297503d1029b2f69394c1445036f26bf080613001f8c2762053d1cbb32a828912020084229ad1cc61b95134d039611fd28f80b6b3c0122671d8207b221ef240e261d2a2c2594052a00f5046a00c92c861eb40d7027350585282b0ece26190d7e279d396818fd3c832ff71d6b23f4161b0cee0b13037b23cb19941b4e2b48124037b2305000a214fd34cf173306f1325e1ec6219232541a311b78029201b3134332891f3b0b3103553dea09c913d7067a1e6420dc2ca92e350add26a802cf12df15c013b803c03e1616f21e4528260e402122388a04be1f4531c2013a06ce0fd714e8188c19943b3b0cf815be11ac1d7c0cc425a7205f0002395b2b1a36d30bbf37ec25c11a5b257e09c52ae73e19118b1e59242d2bb8146021d6167d397133500d17261d26743c7210493c891a4204d42b2233e904d4078131bf33f20bec08cb070e118f3bf714da31861a3a10911e7c31ca2bf83e20023302f321991a6d35b91c173bb602de1d2c0af437a0106a33d70fa1363d25d51751156b11e713b31c750b1818322f46200227790c84242939c52c33352f2d7900272b0d2ac40778119c078827e42db331f9072438d426d61f431f1b2b923d3137cf0a252c241a5b0d2632f32e0422fc2335000006490f5f33b516852db00c280bb819b8086110770c322ac60fbb283202393d5d2f4f14fb021312d10b710999211d23e31b3e2efd086b0fe4057638993ae6301b1d2e192b3db0335e12fe228915693cb30e563375189835960c75010420fa01243d7c2f903e5d17a503450f2938d435b0137a15c80c6a116d2bba203723a5371f39450bc3229a2774100636d139c0134a0b4f1ea03cf810f71ba638851a451eed156c37be29de0ec82dbb0d2d180231f72cad165931d419af29db0d82394f0ed328b210fe2133075c1c49059c1bb401280a0317db0885350e366906f6377a273306bd2a9d3e0812bf19c432940b5e1155190c0e331ed62d462c7b1f8f32310dca261401b92bf732362b58311b318b006719df112c058c08b4237422770eab17093bb6202c1d81358a266937f229773b3a09891ad4183822121bb92a6e29c2076007ef148609a931a33b8406fd12652f7c2ed23b3f0c3f20ad2a4d289b1dc93ab70608256812f71f22087e322411e5115225f11161398134570a832a3b0b8c0d5e260e08eb010825a33114011709ed27e23afe016701ff16b11112331e38a315a524df1a3215451d8a23b1246e34091420031f34e42e8033692f7e248c22ca21e71baa1e7b2069393a277021e519ac00fb03841a6f01a82f0c155324231c1c133813d62b481b2128f912a321f0119b0a643df920802aa216661dae385f25d03a4f0bff3c05054e2b1807441b1e3604066a1bbf1b632e8d0ea32690225222e02ff201ea006639832dbe2ccc396126fd2127332827c324871a5f2a8b16cc32c222a92f650fcf01d02d6319320b4f3b590d7f37a1380202321a93079917962f9913d033210a0f2bf1180e1974050e12e402970e6f0b42050e30382b8433392aa93b962b4815c135fd3a672fca097e24971c7c2bf815bc2057380118153e05306021a418be0a1a2a9a29481828149c3c2a0e7e26c719ff0781129a08e20dd230172e9829ad0e932fd1352a0b4720b815111ac21aac0ac401e7
private def sp1277_f20 : Nat := unpackTree pSplits11 kSplits11 0x1197098b09a91de71a0011c30b3f2e0b03b03935214038a2096f08b1280608f63d300f2006901ad82a62277e3e61226824e238a237620cfb081531ef09ee3a1d31bc0e871e4b182f0eec3c78058623da275d1e1c0ff1268b3dcc359110d135c80b6d366e206930a23d78157429a12682041b0af42f903aea0df308dd36453cda2175153411581ba029c106fd0eef0e613b690c19232d06540f2c386c2a100b00239004663b180a570774142f1dfd363701d70d133d4737c40ad10e2e174506452515396c012e04ae2c4f18783e6d39991b9c187139af149518e92df42bdf1e072e460d451e9a2d291fa222d5287100c9009733910054276a0202063219fe356400c610ec152d224531b91ee239bf34ef0b0e1bc32d3e35ff286d3dc13bba040f174a2ce831b31ca71bc02f7918ee0c900f5117233556148c3865146d2d8631c423fd1dec17b31b2c0f3529030dff0e78394c11f724922d8a2ea503011f8a195f34fb1b55041925f11aba2b432ba71bd72fea3bab31d225da2475328739632491378302bc345a15313e0a15c00b7c282d2ee3101e2eec2dd01ec5012135322a8f1c092ed005802db828dd2ec71bd33c4d13b63736296a2918229101740380270537a82d5619433aec165d2c612b6b032330ce133e00cf097922ee30df30561fdf273828c43d282a543b193b1f0ec8377f02703b6b17fa3c921a71296a29391afc3647189b0e89381e088f1c701f5e3d581e7d0a9b098505bf154d3b9a17f83345034c0d4601f60b911b04091532de274d2f2934881520170c0122164025a735521d7709bb37860b5c15e517d6170502b01e5038b812381d7b03e0051d34c609f335a205bd15583c341adb3ad62abb06022c4e19d63a68073f272f051c094618bd0857285e3af32475335933eb32741192292c11da29383be93e2717072b470c0d076501931d3f254a2fc005031b7034fb363e320408222238192a35aa188032521048350d350a2c68241108e52f7b022a3961324a26223214032b21201ceb26fd3e2e05b62e883d5228f23d37367031e41f642e07027213d020d3285a1d77280c2bfe39130b9a013e386421c7346631c20d5a010d17d2114a30ed30d00b46338821de183c18db016f175b3de81f0f356637e007e42bdf186538ae34f1372f181434823cb20eab0d5006ca054a39cd08bb1f8c24cf3bd43b5218612514057018141b6c2a4331df30330d27106319a20876295a3b2d02c205da251130ed2639051f019b1345361422f01af719e71d7611d73be3347e11060f1413aa202d146905b8020b2d1023b703bf1d390e0f091d3b2f2d2a016a126e085401c733151646275e28800db4151d17f62f9a2c0a13a73b023930195300fd06ff09730b3b15ae2dbc3628001b154423c5351306580f2c03ea1879394b22883de72fcc132b27662cb537060c97375708152fd903271cd829c91e9e3dc814ff0eff2f1a1d0c0e20083c3c583461348b258c3bb7360429771ddc18ee2bb819570ec73c2e3c5008dd3d3e19b405a21de4385919130d581f8e304e000709d4267b063608ca12120d1a1dd73cab09ad2398254d11a9196e19181e5039b8267718d101fc057c15e0253b12f20af70440237e27b00df121e9233622bc224f120738e3004c1b93299a071a3760185330232fac33e805a50477235824ab0039221e177327762f8d3a6b38d61a9b2d2b2014097b0c3f1766300c10cb1304082412672aad2a0b1423074a07100cc3282e05372cd8366b0866319630f20dad1d982a1b108c1efb1eb33adc3af33d6907cc08860a530a0822020d5b055c3864265c27d933b61ad6284901b02ff31f0909030da62b8b24a532ef39ee217a101e187830802b6b08303a812df1158a398112f018d72ae816d52bb82f2d0d081e5d288d0b2d36101bc904dc18663e020e9d15c429912b6120e02dc91d551acd08fb21591e9c3b2f153336791ba3221b345a2ecd134d34b913982d25092f3b7a25b53a3d093538082f28268d23d4091238d923c51a891ea73e57226f3d6a03f51de02a62215e1cf62cdb17d432b50c7f2937021313a231fa3e85019e065d398b32290ecd199408471ca22d2e3e9c224d3e86061d03c53206048609bb21d509d5380834573b6c39ea3503064d20120f00149431d60d88025d0cc90cbe01fd124d08e522df282037f2296d03872365296d2e6b27650ef933f7026b1fc0204c0ce7124333a72acf2bdd159a23fd3e67384e1b6b30282d24237923de25c70a9b150735873e68371a161628d50d77027d0e2117fa1abe048a2a93042d1ef136c61ab92ff010252c293bd60ae00f4e0566203b0be52cba0c0a0e420a2e1c7c11a3259805ab367e3aff33de1b681d043b811b4e1f4114e12b6b309918a90c562ea12acf2bf8052402a70429167f3a733e653a6f15fa0af43b6d3b1f1a76069a3554354527f12504393530ab180901d2017c11aa11930aab035e0b8734fd05cd3c7d11a51fbb2b492961217617bd017a1b4703522e6e174e3b08353f2d8e26d31af32a8d392734301590102a0586104a1edc003811850e63000e2b81363f3903162a32fb18bc25140b4921271de63db607591ccb1f3536280e31306c31a40b4d257f34af1b301bb1293a19870e2b1fca1fd22fcd0b59127006d21c9d162939f4090213422308028518a208252dd21e9c2a0a3e08171b3360249c372b350229eb023339611a6f3e421f112cb03b0a02301b80221e2614177c22a836201f2b334f187f055b260b0acc1a3e2d080243342727c524e609cc0c502dec3e193ae600ee04822fce36d508a1227b35cf344a3c4c091d398f2fcc138c0a3e2c14015739cf301a2118263511883d4a2f371fa1200822522a74038e1d1337a927d4056d1bce18b037cf21cc25fe021f275135ca1d4c36e128ef329a14030e0202a509a41d9725d910111fdb1683229b0f512b202be915c82b8c01ea1e303b6c00ab3a8b3eac2ecc128c2f823bd4373b365a3d1818fb29bd17233c9a15cd215d2cf03581146a2ab40ee2199b243e18930e2d3918397710922170137e38e323382dd52754142e0d38101434f3383109cc305722a101a80e2e170412d607e333a319cf18401644301a28973a50390c3e6c2021260e0fa4087f039d21580568201c08e1052732e111e0202d1d1f2ce30aa42712181711013c290dae09f13e212fe9267f064c03770ab70aae05d422402490140b25f70af82bd21a0116f407da26801ffc357a16c1093328c80d620cb11e8113ae0184095426c3283f351013462cdc309d0b8c2a5f346a235b1c11132a24702afc11ed07501fe725970c1d370305bc33b8392202412f1e257c0653240e39ab2f2238bb0b48030c1a3002a41a0d22c323f91c752fcc05fa334d12aa153526eb34593aa80f1f13b728b2263f1db0008a320c0c2f24220fd125d33af62d112ac12bc6261316552cdf26c82c2a00d9171513f031ff06400ad334d6215404e92e1b12cb2c9e31f73e1331a601fc0de939d2126f352607a124dd1ac721c81a971f52169d2f6b2f601c472f731ddf24e83d4519bc048f3982186905ba02393c263ab4396e322425d4
private def sp1277_f21 : Nat := unpackTree pSplits11 kSplits11 0xfef28df16df17040a16336e34f73692227a3ded33c32fee1c463605118e1f8a1144063918d014ca00540d4e175e25b20eb518681dcd383115f3260125d705f80303372d30561bfb1d6230f22f7723432f38128008d2075417bf234d180c12ce2346175c12e0217f1507372f0bbc24e6302a357e0c202d7d039f15702abf1f1337ae0a581a213abf00c323bd1362158416d103953ad9023212d118b80ff4317b2c923dc90a291df9003d054a389a1df50082286425c42da027683e362a0c35b03ad7022537ff32c125d10e5300171e7d284430e711ba308f211207120f851018085319c31b2536ef29e02aa11ff12c6d331a38611cfd0326356f3bda1cd3350c10cf38dc28352d1403e413e01a28362514a32552209a043527f7255c1f2c3d131ca403b503e23bff08a03b67138a0ad637ee0bde16ce070f14661fe3397402541a6113dc366707e803231fed0e912dc515c42dff0bb013ea2aa32d72396b0e830c6617ba104b197e020a113a2e0e24642ac310c30b6532533bc9077c3c803daa22003e5e19c6091e068e0fe126c13911371f19e512f2382c0b313c353539057d3a6a262e3df317180e7e2598161d3e3e2e7235a8152628d618072d571af50a3623b810f32f2410f31fc412d4165619c228af19c6185328cc1691030b35f01e2104db151b15ff171f0658225710a30069101c3664054910fa2ed3089d374830a3328535a32cc80a7f2ce013b318b134c010140d2617fe38ad0d400b4526302e663a7f3b0f0f2b1aea2738155623a90e4a2be9245236322c1714e205203a32316a33d238fa1f3130da2beb018219e42c23343510c93428345112ac2cff13203084100b0f6f0bad0f6d0ae40efb05242bcc3cfa00631b721e131157101f1b7425e92f8500030e891e5e16ab30e327260927269719d71ba6351913da06a7336f31a23b90244e223d25e23aea1ed5121a106e3480202d20b21dcd24a30ef73537062d382a23951dbe20d80e601197180825e21eea35083bfc1418026b3d910821316f018a28eb3b1e20ef2e7e1868078f3748374c18991ae033a91581292d1fbc160b3de90f27174d14d015a71828013c149e1e7823891fe7143b0e270d0b2a1a015837bf0f5a03381181180c01ce0e0c30ce2dc401d73ead356415bb0d420ac70d0936fd232d1bbe206f144b204a065f36e5217a3c52170f37e200c314182fab2cff30950ac720cc196405280ecb13b7227217ec2ac908a311043e0419c607d406ab280b0534282203fd0ca02b742d7123950a081bc02d7312ce245d2c1d0567114d3b7719b61d3e0e73106b2f6d16373e600bf715e2195a1e0d37eb12910b9d0ce90ffe0d47088e2fb30b8500400d212dcb31ae296321a016010bc726b830e93e6e19ba27f43d041321387a34502a14185b193014943e3e3b351f96168a2414329f1b550ce32df012cb0f3b05c529c72e0804f212b611da1328064a01ba069803e800e019f7152a389f1d950dc60ecd04ce31c00c8e0a5f0f092da120410fcf1a510b4134411037283d237419c7041d1d70035027b620752cde1f2703f3283317f614de05702cd623373681154736d20d52103f00181f193821349f140724c716331fca097c16880cee377735821016256309b0300d1f0622cd2c23310a08621112189710bf23de23b528e02f7e263d29df3521105b1f592c8908100e8e1c4d05ed00910256012c14c000821c4902c81ad80b572550316b39ca1b551f8237322dbc01d20bfd299c0aff129c1910118923b33a6421e73c221ac8316935f21f14330e315a28062f3d0ce72a9b185e17e324c70864034509f01e690483301c3b4a3ace141213b5058a30e03077205f353106a00e311e7f0d582bd433662190046619e838a505cc028132b738423815330533f70a6528003d7232cd181320e334e135db2475087625d2228138dc14cc2e8625180aea2cd90ac41d9e03fc37d8249c184738d608ca31962d9420ff023d2d9b30f932d331b71f3922f529d90b7a3de01b9238ae190f299d38e90e4214af2b2d20bd148621dc22a307f711db28493d32078209282ab22bb03627335c326925861b8a1d371474294521941bbe075b2d9d15dc0432194e16c6101115952def16e02d7920b92e8f107502ec18e816810657148a130019df1466180b104a035803a2250305ac07772368385f098c264f118d024d0fd822a50dfe3c8027790bd50b531808353f1fec393015f905b5172d33dd383501f816a019e522031f9706d51470253e12bf00e63b792f6d0c5b15ff19a5010425040b1c1940241610572c69338d27010e131cbe130307621dc71e95148c09092e022d233d92330f060f1b6830982f5300ff37bf268619a62456320e183a22e828791838299b0892344e10320034249d100f20ec26b3061c129c036a049a075e154200bc367b3be802a227a100c11a3312131471209a14af0b9a2dea36de212f008d02a5287d065a3b7a171c2926172f19fb14e217a2051e0ea018a210f41d673de721180b5628712ff12faf3a8e346b0abf1539287a219a1cb729e5189d0f37016535073df535f9289a1c4d104426f522550998022e36dd0ab923c00e43206e05b30c1a3d13115121a1033733980aa700b72f6036e82845204508a900bb061823f1172213a219613c5514c402bb0278306319eb1850311f05ba23b0328b377e29073028374d175703780d32169f2bcf18f82c1429c01b281b13331101b40fcd0c9131af2b7b226220a41dad202622d6027e01fa2ca83e3f14d30ab5048611f50fb735c705d20ddb3c52054c191e039b292e1e6c340f3527066b225b29651b3f2b2121b62f8107ee346c1f05163f327a12320c8d36e93dc809280e20261c2cb12a6720bd16d330e806320c2d19ec05720f4e1ea1369134d62f70382916c505b82a28332a3e3a37471c473667182f203a3a9b17b8239d10522a0c26400a1a22283d9d390926982fbb04ed01af264908bc330f277821f803e92869195b0a1d331800ec3634249a326b168f32d62d0228901e552a7024e00b822e70011e3e8e3c91373d0c0337a91c263b201923285e0b9216001da31dce2e33167a0cac25fc2f6c1c0334ed3acc3c480be026250b053cbe343b3dca2c011c662bdc26130e8a31381f12310620500593062914c80aaa17e828a7084b377316051b103c7e053c184017740a723d160abe0c2026f83d763cf3087302a9101a25c122223d1d2fb402520f0137db14f924b606b7383c16ca030f132f33d023803af6004813c22dc214db026235b323641ef9044628dd384624dd1d061a580ae22b612f8b106b25f01a421bf22fa92afd3bcd32ca122a24312cfe31b010e1116e27602f2500b718022b1208c73736361619252e2e208934403ace0f3834981ce40d8a00010bdf38fd31a92bbf16b405d024ec10db039837e8086909a711801efe2f11258d013908c13af0233b217d368a2cb326b40f8a16001bf910db0d141584335e1c1c241927421b841e852074227022c6333c2ba434b92d7504600b4212250e43033b1121228f216700110d0819ef0e032d2c117b061e0ff23869272a1ab63555285e
private def sp1277_f42 : Nat := unpackTree pSplits11 kSplits11 0x48200300e3a047a0ee720881b1e2dfb2d9630772e5d265d061f020e1ed40de83265281139620472249337ec2575175b0f9b2f2b0b631be824742f2d0632329800d105c4289a0a7f134118c1270c346a325439f0104623380e2d0dac378322a1298f16ad20882d5024a4058809e626c30d052a2531d41d0b0d0813a138f82bdb090121e8372d2f96034d26c22c042438258234021ea305ac16772921368f330523bf09ba0d9412d814c63d3720ee2ead25f705d702d21e0d0b1f0e03001b1b810f3511b0316f11a922a71eaa1baf281b0cf033b10f5b0e7f033c3703207432c437270f1705fe20f513b20a3302b00e2100861cb51e1e11203a931fd714a61ee10d282951349526ca1a980f8f118b18b42ac00dad1112254e0d7c1716118c3b7503643b2924331cd303151ae21b44236436e20578070a0edc2c1301641b3a3889236321c70f132d0a1d5d1724296e321131d625523bd4294b0f3418fb19b50bee258724860c2f25f531c008b2311f20d211e9013029d307912e15053f053a1445145407df1aa8114b31fc1c3300080a191579248a33800ac72b28276a1bcc2f7b1cbf14eb00c9038f01b514933a882c6b347b2f95179b1ee829de2f063bc9206615bf29ce38fa2456337d09ed2bb61d600e0504801aec33e9097e39a3012e36ad205b073a18220f141622296f15490ed70b3905dd183838b93d1016772e2900e60253233734cf319d0738314224431c9d0cc71f090319078e000220b303c20fc00f6537582a70138a1a263a05116135870b04138b2cce0d5d1c7a2b751138322816140b9d2e0f29aa3076152f1477290237c10c572b732b0120d8390f0f2c2f7b1a61276524cf1714006c01d1210a2e0c0bda3b4a1a1d2cc920c02010015600f9255e240a247635390e3934bd03130973228c37062595360b1ef31a563ad52f261b0211c0363c0fff15f823b0358b01f9162f0d18195a3b222744013f1c5f26a1179d35ff05ae0dce14771ac112eb0f421e6f3c2110e6273b17cc313b16fe2154043d09e817f7175b0dbb38a4128d1d0327f21224004829b9078b36722434250e31862f9e02b63b4336ac1e89077b03831ec4204b2bbf00bf078a033e1ed714ce129c399213731b7a079727ca1d8a01400f0a2aa432a019dc32272ed42d4400b93abb1c7309610913176f0844142f3087332d312a326a305a2ff70d32247b15b70d871ac509451bd914f11bc42eff265c37ec178012e50aad085602092fd910513a1d387b03e3099c2ad013f90e562ead365c1e9e33163927087c145b1a912b87183e2477023005042e121dc522b5087a0f0f13c529d33b781653370704123c662d1c22db317b0ab729191c4c05e614e4233114ef188717e2306026620ff0037327a001e804801041194534b42b542eb9146c22d41dde1eba24dc208329e02841162207981c0128a4022903d92c36145c035b1fa0192331fd32b200f1134d01c124e8325603a823613d9a005e3dae13d709dd352020cc16ef2c2f1328196108060804015b340b2ca421bd35e3277011ab22cb28e230452226373d0030339237f11172399712a607d718eb126b28b52bcb0bfd22900f1322b330c91bfb08813b0431db0ddc082907ca2ffc29802ab33e451d532c810cd115d5036c0b503c9e10b72f6902230bf70b4a331409e4118c256826ca384906f7308c21e9095d3cf01faf0f5c05940cd83bff261128c11d7d32130d7b010810fd16d9328e143c1651292a22d2379a14a12e3c277b3bdb2489249531d63b2a000721ff32733d8710fb28150d4908eb32a93474031f0e4f319a177134090e6d123e05f7208f34d3063e1cf31203176e177e27e31eb92e5f1ead3b40313c3b5d1f7b395e1d242e090e3d270b0a2c35a20721256023810b7a38ae35c21f293c532aed0857377d268c32b90e3d318f170f35632f1813da1dea2ebb1e63197539d125ba11fc3be510ad18bc30ac01ad31fe317a060e129f2187096931a7175e1a160ce31b9b014b01cf1d06116c2c7a2da50b10129c22f910fd2d1e3e1c0b4a274801f221b610680e58087415af16e22f4037b63ead24901ed737b00acf3c7a0c3c03ff3d0e2c7013ba1f8d07ed000d37d30bad2d8a1bd1319c1523116d05c100621154354519e514ad34ab2a660fbc311d1a763a9726be090615e536e300a2344a13c23292096a3c4e14733e7813630276397b341905a80e722bea02ce23d23136193636c0119d186c097d25d6016326383d591bdc02012d6c16b30e1f269226bf28e035f723d00d313ca924291c8a3d1d35c404062a27357b001f17be39272c9422ee33602c2114d33bba38a616f93b911e6831401f0f33df2f1a21752dc402b03bf80123007527550c9a3ac1193c36ab202021d82e1b292018ab327d22621da40e431c87193a14d333ac35b41fed09a709ed24ff150b362514b32e973c9a384032700019261303e01d741b671c0a08f418d533a61caf241e306a0e131e2d216701b113770d083b533b5b1c82079a0ea0282224713aa0353c03a01af61a9a1bb33d6e25952ef13c200d240cdc18860eaf21e033bc021d05f6203212723b9b2857167f13570f7e0de20aed232f109c2080335c3ca93c4e09640e2d1343290238f73d3e3aa318a22a0c13280d0434bf1de32c12058d323a20fe140c0713109116370b863a090c4909c435350cb13e61398f37633c5629a4084213a832290f84362915cc288032fa1b161f6e282e0e943a021aca2c8c0bc425d3088f30b411611544382231b01a973a982c213cb0312b38a1193210dc1959275c08151c1a276d24b21e2d1675317f0fed3e082f2c10173d4f16c22a7228ea1bf205670c56194612ee14b002152d31133520863e93337c1fd32995170d37cf2a420ed922c6020831200e2518ab36ce04b234dc3a3322a23ea60bf833791b620f6202af343926a6262230b03e5013d830411adc0af939c60b890c4131fd281704b52c8e33c6131b12441f2f2ef628b31acc024e3163169f0c5227dc25af1440010b17700472274b21d32ea632c7274a13d514882c9c00a02cf6335e0f35303b325815013399215c0c3717e2380214983e55195a31e02c07109223d20a6318f60e8232bc2e86322304fb1a453c6808c00f0e35c5244a0bae3c91023c182b1249268a3853251e0a021e9a2dd612341e2e137935fa097f281a03421ab71b1c1e2b2d823a2918233b5b19ba132b140a3d7f02a322e200c526d830e72bca214d24bc09353cd804e7034411bf37cb01211a0e37771a4b040e2b7817b80eb21fd810b10dc92f8139c026b1056808550631310d26fd399005bd0a8931130fde16990bd1037f2be4315e13b028ec11a43119193c2ea9275721c8032d00e6141c380e141a079d39bf0722076b207528502f4f0aba34043e2834212ae61dbb18d518361a971cbc35052fbf05c827f53a580b233d7c19b62a120637223b297e2a25103710f010d602800dd52a623c9e1452341226cb15f70dda0ffa241c3b0d0e122e030a3f333619180b5a24e31534377c2ff90d5f36ed1a84344329da04f63e6006b804b6166114ad2c85046e1c4535c70b870584
private def sp1277_f43 : Nat := unpackTree pSplits11 kSplits11 0x78a3db2362433c302c937e42f1f32c81c3b1ec2096a104115e31b4e2cc901710fe73e7e0fd417ee1c273e7602d80680063038932b1d2df80a6902dd00f3148114a402231260169a26361eb02aef100507552ad736fd2c5a3b06221a0f3619c80ea10f9a32f036b5130c00e312472ec81435320b22680bb724a41202217134231a64023035a425af20f11026055b2786069b04d9132e22101e3023460be036810ed715e823f2153f1dd83ae939143c803d9b04cf398a202020b118762ba53cf336fa228e1ad935ce14e6203b1672252415d0311f1b590e6f18c40da82c062f5b1c9719d11467375d3c091f3d2fa2057b223e01610b1b38c614b110e926c4183a11381b6a255015d81bc7374b1d8b10d8112c16561575172b2e2514bd1ba62d2c025c0177114436f116e00d983a58343a16af3b10030d3056208d10c20a2a069f37f3083a153518c005b63bfe17733357046b281d13010a260da43a3629f830db2459176500df1cab0a662596173b30880def22a6236020f20daa2cc81358276b3a69233709083809249110f02cd6164e25f128bb2a301a1817c32c7e3c6f33f622a92578166d38191417387a016631e40d1f248d313f1a9e39e827d72f2e307e164b3e891e8e16e30f240ed405dc03c600730f3d1107052927701c4512be06b412d8180817c136b1267f24f90de4093f1d6e13381f5b322213823cdd34c21b013a6f000219b806b20c791c4d096c28713b20220537c2072d29f81d621bb330891b3203f712b33db20a3d13a3119005b22f3800292cb91bd4373929dc21c516660c5f0d9f0f8037ce16850da12d0807fc1594002c08ad342312780a2e08fe2d7301cb3d951f283280139f0ebc11002f9735ec209b0d85231f075f2aed05b51dad140723f73bcc245327112457059b36973838360c1b560417155b31e52d11387a18cd2cae1f3112040c0a0fcb05d5066f2f6c0e4016aa16e12fc22d85188f19d402e70495060d016e11783a8001820f3a3b5006a00c55365e262738362aae08d302e23e3d37e414f81fcc27391e372cf10b6037e90d4c187821e234c4235424e72a1c33522b8c11f632ab1cba2a2b278317a229dc1fb22412237826e62d3c24e62e4113b31f7025bb3e1a13b835642edd31b335dc2b041ede15e920d826b42b9c3c2125f3167e3c2126bf12731a0625e1272305a835bf26b60a64215c397f0bde38df290e2cde0e9c11870d6f31802f571d8c30b30004281618bc21311f5c221111d506df2b750a0c1c291e57234d1b542bbf13322ade078527b4085706af21c3245f15f31b562e7e10f91cf70668080f1a9a0c87224c35d21b562958232d37ae186b1d0d37121c6224203e3a0334218b02ba034d23290b9c246e0f992b9a08c419a82e251f7518e22b340b91312b064d083614380a321418023601b3045410c305a82c973c28022635320a1b36bd308e0a9e34373e0b2888065612f10551227c0b4114a12ebc0e5c1a6013d330e221f536df25f82bb214080d322b142e7211f327cf336e1a89275f0d99204609eb0b3a117a0dfc0f3313b12d9736bf030f00c32b12079b1cf00f383b9802612662244e391721b50f743e9d08ab21a110613c463dd724683c1934f8237c1e2d1bae2567014a230336ae186210691c87113c011f39de07801cec056b3a4a2d1f0daf356c2d213e0c22f136f02a9638b616681f211e9727a63466216b06ca32b811f813620d651657171f20721f11128a370434180bf618c30f493ce60f3d0bff263e344419fc1787189818ba278f1ffb06bc25eb177d067a234f0db530730ef522da168b33600946055f104c342913cc32a23d1004492fe5308c20592ee02149122d223811ef35bb100438cf1b8b3388297601212342122e1caa394b0472036e049e37851e7d09f12ea808fa0ba10df32deb228d2023295f2d110b20018f2cf43e781d5d29d9319b1d6e07b62f8a0f6111310cc31c270c9e309f318b26cf36f90ce81bf0371d12521c5c0e200a021c5232b52fea00cb2188273f1ef02d4522c20b971d7811ec2ed612bd261c1163068630803b703d51076e2d530bd838551e5e1e1731e61d8d1bea2b6131e327a234200ef127f938fd1e93184f08511ad6226119b100fd12df1b3b3a142148297212bf18da31691fa206e0198536f9270205421b090c502d91260a1701166c24830064101e2142117d2b201e8139032b3319f3007d0e752bde284207560ac730c325ec13cd275133b624132f2e26500f230abe31b528e01b9f081c262c3d4405a72a132d7800ad039834c62bb53c04263f2cb81b4c22c0253f19bc14a73d00325b39491aa329411c270eee2d2604c6274239b636d23790211702a32be5270b0e561e8817b73ddf2431117438471a6c1d1502a9089d11df232317792df83c880ddf1ff90aab04641d7911f113d111c928603abb364d11fa237b0cd43bc2250d39b309de06b7061801d82c2e0bc636f505552df21a462f94067c3ea2035f3bee01d73d0114c4006b2e1e3da02026179c30d6103f00860678375913da3a3a10662f4b09ed23f72d2619140b49193129812f1a1d651c982a85178b0e791e2a160a04ac2ba8053b31b221132935360c126a11e01a9b1f421e2c19b63ea8003a1931318011ea14a33df83b7f2f9b2f2133ca1bfe002211ce3a1d14b62f5a1d563868231a2f9e08b40fe9055636e11f1137173a0f1f0c0d7937ce39233de12578087812d42a673a9c39111389201b01cf3e7b05c61c030f4c30c513b125c00de016a51103176b1f2925431c46076231633755337e0ab331301c46361726c92da039aa355222a23e3139f7116c0af73eaf14681d853a011b881927281d0e43275124f502291ab51d081705197c38a93b4b1a0c26702b0a369621b60c9f290717aa38020a821f333e3506a628702721364b0b541983134401213c4d175614a515f732ae3a64274403f52de01cfd35d41b523a9a19d7042e0b6835d72aff02f03c051ef81ff8079b3674331f254235a401e823d1269205150ae10e4b020b2f43270726a524f53b75377f2d66109c340a32731c2b2c5f03c706b21c5108c2174932770ec236ae25153a1125d4267512f4179d18481dd711b726b3163133a43311298306c83877316606ed3347198e0b3016e2046601e31c091a483658100d1c4d36b13e691a6b03aa252a1a79299634a2229700dd28f637752ad31e8e15020ed114512815220b35e219591a9e1b4a164300ab14e5281536e5332c25543c1413c614da3d370348157d17bb292d356015ee39b4207d27d43da61f8a175e07d232181e9f3e4f11f9370e26320f1b0b100e7c10da16993038133d38350461257228a224783b072cb52fee273e25c11c35228100e01acc297316ba38b208a321f7082e10681ee03d8101470e21107102f1120c28ae38b61c32393d2afb1c981445185a23610c4b3e012eae11280341269d17ab00c82cf71f3723263e9c33cd177331302497038d1d7e1450132e0fe611b13997232e04a02f670b821b4332711e933a911dde233b1f9b30ba0f990dda11cd1f551c5526e8027d21e7255119ea15a036e026ba3ab30cb4
private def sp1277_f8 : Nat := unpackTree pSplits11 kSplits11 0x22f31c4737b931541dfa060e287a1965338403c920db3b671eff024a38f00ebd228b1ad528a91fb6258a00131b5818ee30130b7909461fa92657025f2f4e20c53891136016ab129e0bb41fba227c22a505350ffd33252d4829d50914235e0b10260a312e0d4e0aa30eb51fba0cd33d7123781e8e110d1d652def19b02eb6227c3c712b9d387b128533d22da32383115f12890e6d2db43be91e831a532e3e04d3169407b13e6d1fda2178083e26c514321a3f38da08ec23981ddf0b531fb819da24062ef21a451aaa28bc34c80623171c16092817253f23a5221021f53433186b3b6d091a30ce15df197b212b08c237b50b613cf8271d058e18bd28db256b35541f2930ca3d750eeb00831fae059404b9160d009f02c627c72af72c7b235f29e428d30cb0238f35000ec11ba324da3a4d2e6617c738a936d83bb0007c0913327f0d9f376d219519003a852bd4265d37d30c2a130f03102d5511bd342930bb351b15f3286a34382ce3267b08d41dd93d501bc71f0b082333ef3c62327d007006351e211bdb37c930af0e7531aa03423ac92ab2152300d20e3507093d4d32af25e923930640329009ff309620d33da83188274912e3106806690b110c9d03882def3649014f3c06151a1d800405171c147d0d3c1d671e3a28fb3c301abf06c827a72f403b6f2db030ce3cdc3aa214de0d21010c307114d4357e27303761062c2c8c0ad31d1f24082649231f1d283c74185a26c0132b13f91267336a0ecd0db323b4313a37412441246f3b1f35cf1f8f186f0c1033840bea02ab160f25a61a1505e5323411973a790fb20da40df73227227e0f9a10d90cda017a3d4c0a603d0a12ca18b23d9c3c26221a1667122b1fd334b63255125b3aec1a5d1e343900194b240a11e519ef34263b3c279406cd040d01f0128c1b0710572474326c0024165c193c1f1623dc2bfb39921f8f18df17aa37e504fd1ad70c4334983cfd13330c1f35611ac13c4d2ac83e200f90273907f8059608691f99083132c32467198506bd354609723e9a3e112eb01d3e38ba2a281dbf23fc33f10d733241368a33ac2865215a0a951d472163162d2aeb2a013d041ca409b0344d373217e404e42a251cfe33181a3438952bae2d69251e02cd30cb07f211fe18a5100200cf305114d2322a15c832fc2c3f1e4b05e91ed517a309831001081e12ac0a250e501a6239782b681b222d2520973b560745040f3950211e08383b142d5325721ceb1e221015030b086f22233d70145537b70e6b2f9432e420e53b7a0940360733cb34ba26682e9215ac07e031a62bb124cd19ed1d250c8a0de40b6e149802002f39093a0a941fa816430d421c300f5a163c1a193c042be022ff13841f8a1afd092f3c650cab197a344e15bd2fa00d502fa2355a37910fe30e250f34281d0f0c1f811fc222a21ca228af14ff2c25008316f427cc39e221610dc80f93038522c121f132b1329d02e7299332bc254f11d32eb62742110f057b3b0f104810873a531e8c0e9e265126f319a51e0337e12a3e2256009329fa0392122a2e030a4e3212224e03502ba91c6d013a2fe10e5611173c1523431a30230b2ec42d71286b2a0427cd2ce51c8c18c90c1726ba29be0d803c1b3e6a0efe244f1f81029332c63e4823cd2bda17b81af030ff062325a40101344e217819e0139729383caa1afd38643cba2f24027632853a2b395c21092cf72f573e540ab71cc718f117df0dcc368b2c4c2b8225e3152c21cd24ae3e1e1e11098a030c17892a6e221710ad39000d5805393c810da80aed31c411f73bf036dc11442dd8100014c12da02fa51e7b22633bd032af0c3921123d5231ec36e91f483606232a2bbc113d30b307c6273812000e46265909c616e607271c033d0a2d27199538753cb431b205f4276c052e16a03dd41929322f2e490cd900942b642f660108014b16dc3a670a1a0c22096e040e3c923ab50fa80467252d1d8d28d02fa73c4d136922b9124c29071c7c34e807ce399b207834922bb4044122c73b3220df029c0f9b02060d130e2312a206a71f851fd21f6d317b31d129d525792383165235513bf82ff621950f05105c05e80ffc231628fc3604031e24c43636056a3bec291a11d91edc2d5a04623a3a141d3e172d673e670c852f5218643a250e2622f51a2d2ed8335c0fe72535269c3c941a613a3e266122390c9f0e97004f0b39310b0e653037033c2e5c307a30f03a0c1e631de9260b06bd231c17591a58156b0a333bd9253838632ae407990ddb387d08c00bbd3e4c074819e3044a251a13bb241225292f2f015f2f950bc428ea16a102a402bb165815723dc2032e12891a912c7f3cce323312c9216031823b5f1ce41e7f2e5f0f37349610940ae1101d2f9d0f8b35d324520e67014928c50eb413590c502692114522be206b22b22d31260830a21f0720a6111e2cff20ef0b1d1c4834b128af28c335aa25603542085f3dec353233cd03b33db5243909361de926eb3d1030e7278212190db7075922e9044006cc2445178135d00b3e045335df1f500e373a24115a399e264f12f4315714b3019e2c77039e36e813d823b019cd371f35d23cd80abf16f92bec06bd27163aa710c900163cc906fb24b42c8518a93b3f15553b89080834970dc836a228a222ed350e26330c270f561adf287818670090394f06702bfe36f40a9d2d812a6005e2224c1ce420313dd910eb10f92bba1d473b1a28000966380716302b5d00602d951a4320d4254528ab0a6201b738cf1109368038a030bf1eb23e9424b0140a19a40a1b0cbb241e2aa438340bb505261b631b6006e30e8c0ff92e4e2cd41018094220bb22d31073016815dd15e7271e1dc9100316e725473b100dd22f0b26861be33ac31bb01c772f05216f09cc1b8e283e34d7054b090c18a80f3825050c1e12e12dbf26a1085027fa2f2a394d27e600481f0d1d933c4500d80ea81f4d344d160e29ec17b022592f00166c1e0f0d90357d1521285207333c6504e61da50f411dbe04c80979080b2d393c88100018ac08c7060a24302b401412201129782f5910881ff3205b0d991ef01ba72ca1392436d0265a082517440e331de83d68350528991ada177e10830cf20be71b17071a0b250854384f3da32ea136072d8e332c1fdf3dfb00f30794114c13ba2f9633cf13182d28152b0fc4358b1c9e39e030231d98274c344c15b70ad51d79022528f2008313622981083c3b58152600d806751b8331181bd41a1d19770bfb1c4d3c29209b3e8f39bd0c312597146736be39c637bf0b6e20fd17e80c3405090aa82ac5004c05af1dd730b4057f18e91c84309f2eb6218809de03c912563bf715602a750b6d17a22034293a3b7b17cd030525c43c462aa22824031c2f5a2d9a148e2b153606197329811617252e1e452de403b439422a1d1b073de4021322f32d2a144f29bd2d4d002016020578183704ae28ba1f8f2ca616601b2b3a573918181f359535d9282b2f0d24bc235306a033c1373103ef12a71b3f2cd41f463b142ca1270139e11a5b199b172b344638eb31ef39e6270527641827069505960f7229a91df10b3504662c331380
private def sp1277_f9 : Nat := unpackTree pSplits11 kSplits11 0x58b2b7a2ec62550359539631aa8135739b5322d0c5432a9340a104f351f343f372539b20fdb36a71b8927cb1bd6010b247806ae17fe035707fc3138344f24713737130821a030090d4019633e0235a1031b1e6e213609f221a9342018b0032f2a4d195b15ca3567066001553bb91d203d80350b0fd41d2a3dd002b43cb40a78334112e7385e01c20d123e2e13732f51206407bc05a20a4205fb145506591da9026904910d8517d717471a1b3587096423eb1d311ed7227e2aad2a1e29860def3ac73aaa265a0bd91cf9289b38e01aef2910318a3cbe3c2a2c452455335010a32e612b4f225800ac0b1b2b281c7e02242ede06ac1f450e2c3a0d395035190bb906642df114811ba521db07fd205c213416a43cc911ad07a039611d09223b00c61171121109660ee331df38da18e004881ca409371e7e28fe0ea11ec6335e058711032f6a02601524019b1dbd109936c6086e2b1a011e0c333720189109fa123f172d00980f1f02f62870095404f903371bde23d0322722d60d192b9418e824c201152b8f0d7025132a151a10372821941bf03e7029271b7c079b082b2a9207510aa8308630c7146807c2148d1dac3d021cd43dd82cf40e992364386e0a2c1c3b18d528b9187e0a1f34de32f8021d08d227af0c7a2bb20aa72b7a363436d6349714b319a5274c3ced147821b6310320d92fed071e018c36c01c0311812405357b1f56096430ea1ee107d005e711db00dc18ed0b5d1b102e7a184735460c282f6327b73e1926813ade19990be0116b36962ab3282c1d293bbe29ee117b2e2b349108061102121d14c104800e211bf4325f289b0ed40b9f10cf05b810611f262c7f180d20b400a20e4537163864242934b310623d7030c20c9c07b3078822353a72094e00052c8c0e7a37ce1eec28041ae03bf42c232cee19350851378e0b9f10ae0e7a3158027f208800bc0f27313a0c9014a222b3226224b205451da5235005a711f122f20b5333241caa09453c0e3a2a105e0497035125572b433345085f1b85157620320fce081f025d18a8185f1ab333bb128207712a3a0ef038ac021135732d93117a1f9e350b38e617051e4f3ad728b5355b2afa28512c6f03210eca308a2c7e173e34e71ce0393a36e2104f334721a330ae1323066114ab05e610fd007e12122de7040130d13bb83d7a2fbb3dc119fe05eb125d396c0e971ea92da5288b3c1d2f5a290405f91de331eb24802b57138238dc15770dd1293d1a2a2de62b2a3a630c45333d2e292ad00c8a16ac092c07ff119706ed36b50a3630b7265f391d3640234603dd099133d3067c2674339615b30a4a334d0c063e390f492bab14621f1b3c6103a0217a0ca025340ca721bf2c3b0fd22ee9239d1f543d94094b3aa31f1f2498138d06fc3b402b20043b04970acb22b5134105af3339174b117b058e0eed0dfb133815ee3e6938fc3c7d25c113f114c3148524f7240237841ea11012193f1eb5158822581a891f7021c42d86150a0f2f31b63a661c740df21b4f088b1f3717990f6613010882368a36f62c450d79073f1c42081d32fe127f18a328bc099a17d034e93b6725e7155301af2649059c1d4d1049097502b9338c15c034881711296e1152329e248120901ae1334226dd00a0241c086217b003f82fe9144506812a1712aa1e800a851c3f14402300284b0238044c1a502a9e1e5c362f242d26d039933bc70b0603331aa702bd08452ee2374b2e2e11231f4408a7090b261133ee323201e72fc121853ad718c53dc11e5a2e8638903b6e2bcf0c3a3a2f216818ac07590a9f2e373a1d31e125fb31df306c1a3438ac38a519b501c734130d04010b03333302283a1aa9066a25a93b29014029cb35f522bb20cb13c00cdd276a29c62f0630e808300f951cb224c7221509a5020a348a122e1d1a2f7f0dae212d242b1a4b2568189d1338100527e8077c302b3a673a562b8a1509038d27eb0abc16e52dd435831d4701ac2e541e311d443dae18cb18b405a32f3604223e6705171e2f2d860c59397d110418390d73394e00350e900ce603883df73884269d02eb32542b241363014c0ec227790bbf244426900e2419fa0ce2072606af099f3e4a170809ef243415c902a036231c823e8d34c81f2f01e82ad412831f8525a505c639a4292e18dc24ad0c0815a104d8151b230d1f0317ec3ea13c280e202d79109c08d82fd305462cd821941b2d2e890db60d471e0a1d412cc031ca1ec40ef5039b3ddc3785335109922c3108cc2365330632650078347029e335500da3356a26f934fb00532b3e0e89232f355a056512cb2be32bd3069f3cbb0c8f0e0937220596088c30ad1a1a3d2e1e150263080021233ae10a5a292620120c0b248605a93ad2342511ef15b32a6a1290033c0a7d34cf2fb307083a1c292c117c28633a34222e1065273403a73c7c3cf32e0e1e8127021d1e1fe42a58086b156e07401c050b9e036835451b69297014892d4c04c404d8049810e42cd21177342d296c1d7d0db10a283be413812e283002261c07a22b3e39bd350a11321b1f029212841db12d0621a7027f1d9f30401e412c93187f3e87173036ea033115d51db205a825830765268b0b2f055d2bf10a5305890c5d001703a9118f04211fa635e02a3313711a8221b02b0922c02f3c08ad37bb3de70d8f36902cf23d5a1c43319918fc02dc0634199f13801d930ad52cb621a006730d283ac9318b3e1a246f058f1c4d2a6c09b21db71a72121005a332112a403a5723ef1e73074d31ed14dd0f1f190e13163a953604251038ec10cc2cb237f135bf10a010741cf20ed92dc609d80f1b030c387c320802be008d318e19a21a9f1476362221f01b78288b35451eba132a048d25e9113a203a05861497260b20983d4528241e3f2358089e342508543c3522653b671c8904413c0709f7191409eb164f20d528bc1c7e22ed11962a850fac12a305f3134806b1151525ba08bc379414da2383101b160611c4379413820a7303d434a92d692e222869310f0986023931f82ecb1b4a2a7426a017541db9140f0a321eb729093428062534d31cb930c51cb5143a0ce713c415e71fcd101635560f2722502a551d0a036f2aeb1f521d27152e05f00692265f221d2221316f3c5f0aed2c420b98123e0e47017a1df01fb52bf033a73e862f0519d30de106470a442224230d363d39972804303e2cd13d4221e621d325ae132f1c4525ea3af5124407da1c050fd224ea1838001f2e6437662d19390126fe199b0d261a0921ea22912d8c38f40d5709343a5206f7263e04ce0bbd164b320508263a9f3979330834bb36eb1a881c9e2eaf0941137422f21bd723d218fa2a8e027e101612b31c291eaf19e00fb93b3f103e1cdd026811223a4427903e523de12fe31d4d195e21ad18a30fbd336706bb0c30290f1ecd38751339140a21fe2cee12f923b117993434065e3a5f1255043c17651d9d0ad0251a182b2e8b109c006d003f2b2124903e7f20930e821ab61ea70f4804ac2af42f5131d429362f09237903222f9f0ba01c6a2e373a35304510fc2abf0528162b0ac4336d08420ca61b892a0b2b7e1ee1139c
private def sp1277_f18 : Nat := unpackTree pSplits11 kSplits11 0x324c075510202019332d1510116622b13c6f27f504d83bea200d1da42e6a0e5104e112bb346639210415289f19de23ae14bb3a2d2737090b34d526101812266404ac24b930c30aa2206729b036ec2c2e21233eae026537b71a1807f70a040e540bd02103292c2db022193d44057e257d3991239605f718a607741957300d38d4125c26862a35147419711d5b16481afb37c10c201dcb2948207429d838de2d99232f0d22301e090d2285339612ca0724063612e40eb6254a30f3154305ae2042146402862d8206911bfc3129085d194709ce279e26d720fe340c188e0e3e0891153e20ef13b71b5b16ea2b9f04db1fb627c30709094d2d0d2d4a293a19f002a23bab14b52a451d963a6025273eb034871e5924c402e9381316ad0fef1a5918510adc03ad2618167b19b51e44210921bd0de1119509462af21fc71975041038b70cba0ed2265b22500f293bf4268712c431b6059d33e03a4929690d0a30a61956014938e900b3301314722da705e533f50b550064106709d119602ecf1c022b901e432ae8366d0a900df7278b10d83a8e302b1cad1fd1307c2aa414bb06af09a622e104211d363bc836e426440e131edc1b11270106d33e4328cc17ec1f3424fc20090b7517bf38f9050e3b5b136517080a0e3cc824cd351309471eed29dc19731fd5064d105719c11f5f2d0c2ced09cd288f3d9033fa322937821f32310f1c4f2fed3b6e25aa193929ca233d0749292a299c27b81f4b28d90d6a2ec00197021c2aa03d3726210dbe19961d1f1be53c7c15dc0d172e9208da169f0e0018cb004311ab10d50e4f29940399171316650e0d1ef3325e0f6b12b20cc83d430cd4043926fc3b14370c36e714283a1e3da401251a27365234c91bf13cc120ed2230309e0d3419e5247f0fce2c541c7225e61db432d009c72efa38b61d4922aa35af158420d63820015711d711eb207f3e1d357816ad1a5e3a6405b0387e2c9e2a7b110401d6056810c527fd23961175287e10162b271f5726bf3d8f1744358735e2264c2f6331181d661d81388520c337de0f50237b27a331fc091111aa0a3c3e7c39bc24a5394611c90c003b9b24f72e8d16d330c131c8249c202720cf2488316c08cb1f4019f8291908df19dd15a00e4e11860850273d3d03213319dd24d51571206e2bca2c373156176f1df716aa041217830e832bc4263a13f2196b0720141b3bde1d3730d810bf1b063e46284517c83cdf17df3d8b3de6172b3d0d200a06dc3adb18ef3d8f1e7217ec247e1a6f34143e452a972d0b1400048c096a30df37bd2cab134f087e38341a7f2112190a071d18da1ff80a7b1f8610bd0f63040f16202f85315516d9372618a63cb61d39270f3c202fe93aba110a39b1380c2b89326236bd2ec31e3e38512d3f3ea7234534c2316f1000116a301c23ac01931767044629ef2b9d1b3a1a04131f0ae50a77003b2ffc08b513b731653d9e33b5053d010421860657089e388f2cab37d138a327440411297832b837823b0a167029b72868267d0e3031cb03011206090c2b6705792258330d3717134b2ad900f803f007b81225111d0df51e8b0064148b270b27e726af26c519df1f62157427b92c740d50350f19473b292d4239de08a531182acf0e2b38f61ee2304621543c7e0ac72c2e006d30d123c732f01aa83e99182a19a8319002982d0506fa0eb21d4110f03b0d045927c80b930e1214f2104d1b8732be0cd5034a3cbe1d7e103419401410237e34493bc72b2a14dc34952632110f202702361b293a2c34c8032c328f1f0402d322082e4e04b2235324d022cf3c33238629b6375f19ef38a83972393c314127a033ce00881143295811911c8927cc21ba1596326e310a1387209727392ebe23611d3a20a42d502d383e051a7309821171279d39431f091ab52c5d03e80ea20e632180024b28fb16471b3913300c9a0052015414be2c6922fd1ea20dcd3858337b3a2e1e4a24e82954279536bc01f91adc13c51f692af61cfc3844029023f50f3d1dc23e2425280af8387d1556324906c43bd310421862356f22071dfd390436390c5d07af2427322f3beb019539d01faa1e083af6050b390b2fce0d6e3cfb21a3333a2dff26181b9c0e9239bd27502942242d059c06e22068349d114d2b1c145d19301176214f2b7a10121d9a0075346f32b93ae627200abd2cc6262912b8234a1fa40de418ad27cd3828345f353021dd2b0513bd3e6f097f0c343a541ba218443aac1e5528201ee307d32a6917ab1f0f323c05e123841a39012232c9248e1c430db1329719443d711ea90aa83bd925e324972279054033282b1809643463360023272775160a37da129f3e7e002426c720820bf804f0028c3c4b227527df2aa61b512d870c4f1f4416d213b7293e308d1c19325225c7319703db291b3dd23bfa10011d0004db132108881fe63631086616c60c343e5c3c3332851be112b308fa0d391a9e20672295240c26ec22bd2b7a1fb5249413c0145c086b38390e5e0ceb2db110fc211410701d450bc3304618e7336131d729f206052b4b15d1054b3e971fa527bf36a32c972987302605fb0c463ca53228049e33b2004b10fa0f0d23bd33e43d5c16e12407344809901eaf3c870bb1305e1d282dcf18f4027638f937502878013a12bd0a7304f80feb23b10083016b2ddb0f050f190b9e398e3116178e34d02098026f06aa0d4e07ad38a710852c6b0e3131bc2b812b533e7b110e124c3d110ec41f9210c82aec37df329b07cd1a6025e415d12e8d296035e23870286c018221d20b041d1932dd2c7a2acc332835a805111f0e19da2a0a25ee28c722ea362d1c2429041cc002752d0708da186d2f0501df1f5a3dc212af0db4207b3cef295c1e0439fa2a732f1c15522274025b2085260d0f32284515932bc405ff0053005b0632387f33b615cc35710aa50609343910d30076384a0f73169e132d2e903d3539e715001f251e981ada35ad0e161cba280333c7263e05c109810a9836b621b6114b0414019428cf1edf3854392e1b961e6c15f50cd22ee33285264529cf06c8346f29011a892a56051c3d7433353a102c29224d36da0ac9370019ad363c12f0020828411f91207203cf1b8d1b022f0339eb3b310f3b3dc034bd2e98012b17bf19de24fc309f125f26713c6f2d6c38ab0c0232f111ec38190af7101f0d051622352e33c222f20cc431501f06194d2c6a1fb50d2a200e38d234fe14933ded13501fe614cd3c1d307e297622b5208930202e442df902e634ca015a0b602f7c01da1c521c0f2b663d06311e18232fd0070a0cff05af24381ad3359916543e0037b6223128f00db139860ed92b093328273111cc217b0256232a1f6c3399354f3ae71f1b1770375a015d0a81142113a020413a89263d322c27671999137931ab19591902107b04810a930f840b7109ae2a4c33da18bd3e241237121738f8105424fa2d6a0c13047d33803c4f350f1fe326cc25253ca604460477324631c307e600141da03ab7303f0247227e399b2d1d0cae3d8c3c0b042d027f1bc21a1f23cf3cfd164e04490ed01ca217233be1008b23c71d90036c2cb329d32b9b
private def sp1277_f19 : Nat := unpackTree pSplits11 kSplits11 0xede0dc83bbf350a1dd22ba813a104951a7d2b993a30193e08b1157f32651104263b035631ae0f9e02302bea2a593c0b2f0618ac01f9324a359f209a20083c3c2c2f2e683abe1b582b9e241021ec1b9f353706412d773b1c3d7a2ab712e230c2197b1c7c1956326b2a310d340f92219423a33b0a03a7364c33951c5f016c3df31f220327318601cd245b383416e43b3a0cdc00a004f8305513661b6517a7041c3c852ec91dba0b5e002c043637a811be13442c9f06ec109e28a52b2327dd349a073d2d571dc0011b1ece2cad15d40eb2317931753778108802d438ae31533d8d12010d7d02581c7b04f8333a0c4710173706333f0ffc25770fb53c9f3c3a12fa0348397f2c5f3a120e16091b360a390609c2076a09f32d6a2888332f0064184c1e6b2e5a33cc07971f7a31f7376a3d3e026f212f0ed424a33e431cff28252b8132be233a031e334600383289176d1a912c3821da3a280ed723ec0f7c2e1c18982669395a2ae819002b531d43155a04173b8d080d0cbf1c1e0fcd2311375024de206704932ea911e7296f354e00c903d31c491c6604c911f215d8076338bf3d842ede079416e4141e3a0d10b528510ffa2cb63569014324ac30ed13090465268c0aab03953c4d094e3cb417923aa20ccd0c3c2564335838733adb09ed3806212c0ca22cf91226051932fa11d32be60b0229ca20220f4d2b6112802f5522aa34e7372c2da002903cfb06eb1c240e68342e2c90257e2bec0b3e0e6e13ff141a01642fe107181494205400d9376138201bed21dd1ab027da03300b262710331416453781185819c918e83ae2035b23e0022d2ae711a61a770db32dba10f7116204352832303713db0ebd250524a404fa2f93261719fb12470720142b38ca30f0111225003c3413fa16310915056a383e31e92e1730da2b4b08c13aef10d406f515c812323a290a871b1f2729266b072f1f6228ae35a3293004cf12e23ea432d3230923c12c3b3dbb38b20e8c0f19104111e705b304d901140a1a06590918279d1e5b1b3c08643e8600da363a33ba072e053b38e23c091e1a2daf16d709363c2515751099396a31bd0139314820e92b2a3a670acf0dad1c0925ca1c921f641ffa26d722ac046c1e5104271f9f3e6614f114d6169910ed1cd019d92ebf127220ee3b482cb9105324433a9a3a37200f2d96211d2ec70c3b3bb1200c2c67110c14b82c172ca93961261b27ce3e0f3c4f147a2eb832ca35a005572c3105d20ba60cad0a1c1f55200815f90d1226f1355b0daa061226ea27c5021e19ab10a83e30164b385e3c273c7b366c1402067303da3d5a022e26d712263db2169930e41ba12b0612702d17089338282b792d8817ff3ab010ed243432a5357505a43e302cfd18eb2f0512b1325834501f8011da028e00dd3490355820b911320b34137138ca34ba123f316922f435e61336238729da188c326904a01a4d221b01e31476252a324e1c6b015b2d0e2bc214252bb838e12d082c33219412c901f60ac332cb2b3e1fd90c2a029d21f21c671d3a0b2121f236e334b93c00389223a6239804172e7d107010a7098607362e7c372d161f3a1b2f0e275933350bbb2a6535b43707363c22ae3cca160139590b1708b3016b0904295201323e092ad139b934ce153c26d40bf739fb1bf41ab13b25122f052f2b872113046a1e2d1c3d30f029621323315b17471da90e471a2f1322027823bd37f93ce619f13a9139631d2a01601ef70c6b33f500e92f2a2b981ee50b191da22fab26590d3f067d1fd404fd32453cee1ce60c2d20db23300d6c35801e3529fc15151fdb331026e5392d07f6143a27d9231214b132a8057f0fe904831716088f3b972a58151e27b71b4723f21b1330e7259a219629391b0e253e053d0ba026992c77079939b411ce02d93bc12a6802df1c83368e28871f012286032e181f3d2d2c8f2fe52e8e153f111c29da09703b932b0b302c1a6e1fed143f373b0ee7253f196c2537307d00b035730e5d0bd0347e218c021a24e70a9b301c01e80a7d2be801173c2f0e0c04dd06c816103a5d325619880eac0557053e14ac144e1d171dd6172e34b52b6e3b34088d1f0619592bfd199908f629721bd832d331a91bb92dbf1e7014a82ed608463b9b266419d705ce19c710ab32cc1cd10b580084350c11dd171e286c2fea3ddc01d52bbb245d18f5079535912fbd0d9d31be35e63bd902580f71117a1653121038cc26de184a1e803295203f179a30590c683bf4266e21991d943eb222ae3d2f20482d12282c23b001810886057c0fb418610c1b2c5f0e540a2904372cb40c9c1bc82b082b2e1b0b31513aa820fa26ea10ff186836442acf35bd2b121bb4288801b515792bd432903ddf20e5245a1b6c1c603ca0085806b611c110c7183108ce2c461ea301df292e35e52d2d137a2ecb08ee270d2082077431a3144e19f0363e139e36c038a607ea18ec2d1813ed299e0e8e2b1723cd316721df25e720c91340217a1b252e7f1f330c300de527f8233127573bb004b8242a3c0c2a531e41112a01fc2304104b29322e9723e1025e2fb90c5e310a3b0c09ec168c267c17762f011e49296d324d37173b8e31881f540aaf285a369104eb05b42e9908433c8a2e610f732d44309e07d51c0839701bf7233116e714dd2a2030bd07b23e09199b3a5f25ce272a38b23bc81e660d09090c2ab125f70dbc020e288b00a11c182ec1094124a335ea3d481fe917f20f8d25fc0e5d24c23a421b7137c61d02133213b60cfe0f4333dc36122d490f4606f827b0279222152b3924032ede25e724792e1309772f410aee095c2aa62965094635980a30127a1853280e37af256e117d1dc8336f232c3700376d2b9e13071bda2516184c21d800ec33db12ae181033bb2c9129100ed4339a2a2436ad02a3190e27f403b81c8e0b0c1b96048c056613f3312f371119c828aa382d1ffc1e22332a00d9320f1511379e3b71398a311131eb23f51e6304790aaf14ce0fb2204f32541a10338b13ae29a734ec3536060502231320217d3bfe221c258d1e5218440aae094026cb07fc18c415ef036b3de0146933d1091d22de309d2bb0052c02732ab905b5260d32253cfa2c5939af2b7f29980d690b4c259d2ffc09ce1a002b5420722f4e28d1014d032035661c9c36473259089e2b7f36a2081c07f70ef10c2b39e62ed71832193d1051293a1c050f5500623c2c3c603b872a040a9934c638cb09ea2d3a11f904940c6000dd3d4e292d36401a0724f0139e08e711a731681dc830263de1280b21ec282c0dc631710d561e01352704d22ae21a18259d046d1f913dcd00893ae33c0137a41496048b21da36ed27b1251b051030b8043f3d6827fb1b1133ee125518513011299134de21d50d24205837c729cf11c3348f339224103c0000ed1747231218813a1931d20cb4148337a43d6d31e02f1228f516d734cc1eae12b4300d002701b506e70f5036f51c06287d378c18e338f63ca614f422a20eb027b3103c091034fa2116100000682ed5013b24590de418f71f471ad52a2313a9141609fa14a33e2b1758399a3be42e842909058c20610dee0f64229b
private def sp1277_f38 : Nat := unpackTree pSplits11 kSplits11 0x3bcc32ca1ae828b902e52833150900530bbe19bb05992581265a3c7b08d737853b561afd0e290a0f260e04c909c505391d622bae0b14309737743d001ea80d4b27c4356d23e40e1b328c3b470e2c127525ad36f911f03d4816751b173ae3335037c612f3104b2de42c6931133be73d2931403c4119b402ad2b2c02be34790e80104a1bb72289040e100612d031ca285c244f34c00c4a02eb1b4c2bb43751236227261da528f738c023b93d1425522be10cd33b31248634f31a952cf9284f29c8023307ad1f48028b3aa30e590881389a186c1e6a2c0517613d8306532374163006af3cc202f8394e307b197a1d3031d608292bb1346e10153d6b2f8f1c7b209205f5353e36252beb3e571c1f115b032c32290c192d492afd0fd807d8227e3a6932bd3994102a0a75351a1a8823ca3e2a1f37128b08fa1f9d129610450c641135015d3b1e326b287a0417384112d823cb2efb04a02cb5339c0bf53aaf192d1d9e301928a61afd1ee43e343ae501863588003521cc360e2455063c2bae05dd2af30f872e63395b2f222e0c2b662b282f790a3028870784336527b9158322f414910b96255b34d324c5398b2811294d0e293c7e06e10e6b196f2aa937cf2d321ee80bdb229d143d13c537d335951b823c5626cf376b3df715a41743104715960aef3c4c34d3002c1d731fa51607167b171334932a23094f04d003271b8007853c93194c106b0b3410853b1e24321f692c2a26853cfe199a261726b31dd101c50a29106e0df304cd3a64257321983962262b29100ed61f3b04e0091d0f7428af34e73d8700ae36ce075d24c63644037334df393119212733300021ec0d68121c176f30f73975071b229f1c630747350e2a1f2efc23ed1b971c9f310d193c18c32531389802f412552b90242924f90c47053d39d03e373c52113031bb339d3bd801d1086c034f2cbc3a3b053f2fc128b719b0024d1b280ce12df5299218d106823b9025f806321ea51ca00018270b20c535231081094039121a952b1806703c49110f3def31c714e1396b3df80f73245219611be3009c0f342f6c1d8e32c4012c393622601d570a42335c20400f5938bd05181f622cb0299f3dff141724bb01a20f8f1e7f24e02d7f380d0f73274b3af600662e4a0bac222b3c2e30fd150a160d154c2bdd17bc3b1536453ac20059106901fc2d751dc23bce080232e827cc35bf260907a8062a368428d21e8f1109290713f1255436f3348b29d12183255c0f182d3b098508991afc30be26110a7902af1cfc3b6b0594195d1716087c1f7e312c1eeb2db81fb328e20ed00c3b1dca3e8d1d2708072840274c16a025c513c53d9f0fbb1087353d36b731d617ef284732463598001427af0d7f127706c5013e20070ad51d9d243e15531c16377b03ca183c0a2c041128b429b22b690e1825452bd313273e6d00a4173a0a04065c3c1c393736d0277e08f618613dcd178726df0ef525492b800fd82490133226ec1eaf38f827182c5b0dc700041fa10291331b1cc03a3e37d62085129d1f2a17c30c72076e356f2cf40ea32ce60af13e2a0968080f042a3702268f279423eb128939d901c602d3249f0f993a4930481d160cd31c9b13270bc902db1d731484203e3b5a2a63027712a3374118bd081318b30824362b336d070f1c13056510a91b5620b70a291b8c2caa2d330a962e890a390cd72d05309817502e321a472f5e198e0ccc326e2b0305ce2152100636bb315430ab298a1c620006006b1ee836fb10432ef0351d0209347a2a5334863b0601ed225e26fd14de0eaf1da43db5024c0a662ba006ac270a0afb0ba300092c3327b5048b01ec15ed1f6d002a3e10365e28992de60f29296725cb23bc1b8f0cc72b9c000d3e6d1c481ec413452d6724ec0ca220872e17161a2169393210fd389708de14c02f5915ce1c1d00872d1f28a53233293d003b3aff337e24302a4d07c90c94097f3dc0253a15431d7b0e8325e416d7342d23e0116a31e2305635421de21c3b1019395a35e91d5e18b5398c1df51ec322f30c3802e03be4347831d7308b056c1f00157f0bad358e22ef33e41b7b3eb63c6e34640db6006100402aa41a401f6a330008d3034517cc348f170516a51e940bcc08f919e931080c8b05da171d05b9074136ad0e4537a31cac07ee35e20601116638dc3489174c1abd1d811f4021442d2c1979331c09981d24154e13ed1b232c373e54361c2d8c2ec228e3233300eb344b25c20b491fe01b5d37c424892a60324d03f3112c1565216e0d8002a00ff1384a0a931d3a16b63a7d12642e7d0757181a23890a4d3eb41b161c6738d839e00535072615fd1099176c35e502092c25205e09191d941c752ac30c6a3be30f6704241d54116e3b16099e1482103427322cc610d83725052a3cad37e0063717b22884242522f92655039d06b93071202a01d730cd0b47352812000a5e33e808e030a22d1804623b7f3cee031c05b32d2b1d5d241f38ae1433196608951b8c05fc37f917f63e8809f8379c06a32f70007211e015341eef36830dbe28bc32b2325e20f507f12cd2241f09280be02a911a100cb711693a60330e239409ae2e6c377217cf3659027b29d92079305d30500d153ae117b1190f364d3c90321b10092b40308c0b730ff539ac18db38da0afa39b30c5f304b20f62bdd1f881b8033dd0b2e0b0930941e5c01560cdb2e6917911a873966281a3b8b3e5d22620d5131cb39a1233823e73528238b17af0f97069d359c10b91f7e2f6621a02e30057b0c92124f2cdb088e244c25942f04248d015e20b42e2827a42de23157270e1ba40915263e05ce26733cea09283db82138040a2f702bf700ce1037106c3b3b14f3117d05ea29611f5e20f502711eef070624ba3e523213068610df03cf306a256414ff203f31eb3dc01539255d1d252550111508583ba61128238d38bb359308891807344e2a72226229e105a2105e1f370ab024462f3b144b0289126838381c7434c61d883a0100e933170304053221ff10a505110c6a259a09a51cbf12b531da328a35dd0cb624a91d9530b122232f10065e3c5a35991c9a31cf160d0f082ed3306d2acd35e4054b32e534341f2217b12293022124bc1cf537fd384b07ec1bfe06bd047c036c36d00e0333971bd6284c2b58054e2aa6107411c508e10c890959183412fc3b36229a012b120f25f720642d0b2bbb0fc62c13030006950c2c284b0f00306d30cb368007fb20b12f902c123cbf25102eb037f536b4225f2f3e068507e1002023e32af4230a3e5a138220910fc8098f02cb098d04e318f4105c15aa0c9f32691bc91e690f1e1a8e353902991d5900153c102b1d00bf19d73606137f3e3133f402b026fc000803263d5c373823ab003317d118c11871221a09811c520b762e2f213c1a70006e343d06ef323936522afb2bda2e43026507c831f51d5d374037d8285f129f245917de09793b411beb297f0dea01192e513dca274a272e2783161a19e127d42d1e272d2e6502af3b5c206f2cbb1daf1c50136129fe2ac23dc419101c36283312200b4608461b5f0b4e283a23c409ae305d0f7c3b182a251e0a1393
private def sp1277_f76 : Nat := unpackTree pSplits11 kSplits11 0x23d62ce616dd388c122708e53495248d2fdf0a31187b230820e9188506f1056320423a871ae70d820e48177c14dc37863ea109893a29115c00d2363439ac08fd2b8c224c1c7c094b072a0b6d29f50f513c25081c337425ce13a93a6228db3c8106ab27701fa0136833683b362e03201c0515048818da34f9225218e72f762c630d42339a0d91384439f123e539093c9a2e4d194309f73abd349f254c18fb283c049a1198000a179a1da737782c1832a22c881fa42466317038a725ee1dc12d400ea70f57011f38101666215308023577278b278417603a722054242913682b1525a304431020178d014408e922fb16182ee415b51fec359b2fec23673c9327c127ca037c231605b021971cef12100dac1f882a360eed0d74263f04510dd003ff3cdd3090373503f1062114082b412d603a253c6517740a9916ff3a620dfb3dff20643cc71ac223c42a0835dc3194384f18c324bf1ae032ad11b121510bd304c11eab3a0d2ccd07750dca0d8f22261b87153b2b6b0e3d0dfd39841a2222d008eb22d118890a5625d83e84238518e82e8a30fb3428094e3b08304f3d323e8a043c06453d2035283992370838741152053630f12aed263738fe109a217416b1061a0ce10cb40dff3e4719261e0e125428dc0e940d2024490d5d0c51323917e43cd208e42735139b1a2729b719333dae223a18f30d9a0b7536860c2e1a782a1e2efb003839690627338c008e0eeb39c1290805940ff300bc1a953b4510ba0d3411a03e3a10be1c5c2e2818873c1d099423682dc917363e4f1bfe19660ca837801c731cd612f82c2101903e5c15b038ee0ae8026631b901500a771cbd31e03192171d3aa51fc21d4d3a0b343808e315531b5914a12260018214910ba02f6d1a593adc0e821c07393f0651278226d32541043728d138872c841579188639351b5717b5370403c52166198e3d7c05543856025a0149105a3a9417b913511e59338927a3303830ce1cae0b970bbd0fb8179811160eb71622270927ff3b1d0dcb2be734f20ed80af00f4f2c771d332f7f2ec5272f15fa0bca16930d772b580f2d021b137a247126b828f819f003a93a7035b43817244f2522143313aa29960b952d1739341af2120023cf07ca11ce03ee19be17ce1e132ae20e8531d62fa734963ac42b5b05f21acc008a16a922f52a241b6700a7341210c0084436c934e6377c29940fa30c252ae937cf053708e41b890f7b38fd0f533833107a043a003031da0c8e1b7909fa228e289e1fa8276b31842af5386219962016266508470a291d39062919850ce73e8825393c233ea303ed315f07b720c41a4c085320232dfa18653cff14aa37bf1b1b27490b2909533bdf17910b7c384e01c22d07321d011b32e813b00ee1280911e52fed301226c427db07a9147f254437ae0b9621271fc011bc16ff00d619ff3e200a141f5327cc3c9a0afb25aa04e838ea26ea3c812f6816243cd608380a01305423f03ac63b71062002b224cf14eb21ee390f121233a300803c1c3583255810a829b00f8d304e1c4c19320a74316400e62f172dc636a1137e36353cc91eeb008832872a99000625c2016c18e4356b0e500446212800d831af2c4b096e1fed19612c6512fb136422b1224505f53dae322437051b0c2c1c31ac2bce1e1f31a009c70a6a04de1dfe157b10f13be00e3d17e33e343acb282831b400e60487360322170adf071e10c9365428070dd7312618ac32770c6b08f422081f55146f2f4f10582b913873338227553e413c8b1b89090e33d432271b3119e919bc1c542d8b246f1f380cc838a7306713b81da51083037c2df338642aa9206e3d62397b12f831f63b011ec63d15114212ad2de1128e01fc3daf06a21f8115593d9e207b08d03e22379037270d8512f5328d265f1df300ca06ee106418e625c919f93b733b77200e37332ac20d3313701c7c2ee1132711280bf134bf2f612eae2a75001025b01df21f1d1a7208f835011ed5135505522c3a054a00a22c6c3e5825ae3c391e2530ca1b54145d06a20d3e311408462c4b2948329e1c462aa701a013ce11fb3a753d1f02c83a390404107312fc1bdf3baa0f2e209735ca2f0f0936399515b626c420c820030c532d9b3c9324cc1c59236c053c13f91a21209f1abf18f822c40af9073429c4341e348b217338bf01f820941bc733c83483212310bf235e20ab124f12ff2083325c025425632d72233622da05af380d0c2f25641afd0244102b2a09084509ba390c3b2337053621044121c21b1f114316e43a32074e2f951afb0178165f36602b4e170e14c027cb31dc0c7f28d3121c147d25e0001720841a1c393839d43aba040f06913a883afc31b401ff2a261ffb37672a5a129726a81dde1e3011623452272537da1de239b73663356814c529d52cf904193bd0399b26f030ff126e089e22f72129101a308d202d0ac20a4e2050145c0b3224cc23690162058a1de730521fe1385e0d5329fa06d72d541ffa1ed82d220c1738d42fc936ed150d3ce024a8025910502e1e08b3392a38091e713c0314c1316f0dc90c762f1328aa22592df437820928160d0cf72cbb32dd03ba102f18f1360832120ece018b0f2224be03ee2a202cae058828082af435c1036931da0ca0042c2581251b066c147c0a1b0412093b163614fc22d80ec21821232b2d7925c7099c376d0a491bc6354807c324f60d3b258317e03a0813fa026e15ba1e73300d2c883af8249a144233ed206837a21753342121e703322d5112df000e1a45229a04d301213e7f1e5c1a2e03d906af2bbf276b127a09db13143c7f399730cf11f409221ffc265511680c1919d40e2f228e30521e4d27840fba0fab247d27ad3a0618d9089625d604e32f300c3827431da91dc13c2d04d6081f2c7d032d3e851565326211de2f5225ed22241126385b12e9228f13de386c269e11a82ee80ac1091402003333305803fb380310b43b580756240716a53c3113f70a850abf129e0a86363f27c405c72c101a8b0513355b374605af220a26d526cc17580a5c1e9b33923b8618a61c903b6423662c2f2682246d38c10d8a0a8d24542a3c04c9187322743adc04ca229a06b4045136d3108f330a1afa00fb0b64179219811e012a20277930771d55374e34163a72148b323403cf3b360d752ef43ba9361d041a0ea71e381b5b111b1bf52e260abb2f9b28e61d6337ca366729870cdc1090260a288124ae2fd81e613af53e55165c0afb15eb15c432ad01233a6d22aa05f01e6b3af01bba1f280768062d160d37b70ded20eb2df730a901761b7a048e3b7c0e7938263a46120d21c0284a38e0356703e82ea72aaa011a2fd03d3910b910cd3c582beb27690aca0473165c0aff1e7f091337a223a236040231395e13a82a112ee32f0310580fd410183d633893387a2a160ce8240a11492fb12ade023e27df30f60ae80ed414121a560f1f077d155c2ca12ff3243e095d1b7b084f35e625aa164433252dc82908344719250cf028d329d4132c09e206271cff06c21da51cb5020b395f087d2ab71f0934c73c7016ba026824a3317a0a3300db07711fcf16fe34d63a711e5e1a21
private def sp1277_f152 : Nat := unpackTree pSplits11 kSplits11 0x707379e306533a81b4920fc109839ed1f0a390806733aaf025c2c940f430f6e3c903a0e0920158d043102601dc7380a144116120b8a3b8a2659034302e52e8d0565337b3bec3605273e10dd02af1c4126e612a80ec805dc3e601ebf02760e1d28792bf00dc1193a0013123a058c04ca0c1b159821cf1f5331580065173029f40ef032e53d5b013a3661124b293928b8376301712f3805a52d493e0d39b1006d02fe2a110c6b02e7290408f917731132305d0cbf2dc4010f297b14880a3b1b44137f35bd261013670e4a397b1d783dca293f3e16213b39a61593361319b61fbf0f1d3603224631d62b8e1e9f25e23e130cd20bd421ff243b16973369284d10ef37d92e9226713eb72a9a28f81e8d2e2d277f1ac238662db82b21358c02861d61078539413c531ae016073cf216771044043516373e672a6720000aad261d1937342311162c7c228900c2338f194008581746154d008a38483c2029fe1d0b0c3927812896032508110f1e1e9c1b491af409c124261d171a570c43266f381e35e234712d9e3dd3315f10632af03539088527c228983d71336c105c230634640b11383713a8027a353e1eb1316d11dd04ba039717e0161607da08f00be11144013a084e378b157f0dd13b1722fa0db40265126c1e960f9219de012e210900943a221bc2057f04f529e720d43b13136b25b81e722e6a392b175a18aa20ab1dc53dd41a77234934c03ddb158417671a0e00da13e116601df507f509042b810d4e111a10672ca71ab8287e0377327a16593d2518e300fa23d326f6340500171ae1278920fc29ba0bbe3e8c2b613601371809eb13b3211924bb31ab3df034483c28077a17311be733951c5d366332e51106282e333c25e60dd53a6f0cf5201c37ed2e9128542883091a06d3293603de39fa369a392933e524b81bd10e5b01101a5f231c18f6216b0d151013101f2ad72bd4098d05b725322b372ca23e7926ab2c4e09de066730e02fd235a6094d23df104c0aba270820bf263921e30009036b2ed92fdf38bd329f033d32b321c8205212612e690e183160015c2d003c9e02d024293c4c3aa12593134d3623084f285a096e10a5324f253900d21c10206d0ca616cf298b06f302c435391c91216319e603cd2943025420fb1fe837e610d43da7163f26703be602a13c6d22d22d77200f08310e871c2407e8079203ab3c290fb605a1398701b204d538c71f6b2bf938271195146f28bc383b1138044e1ae62dfd3b4736e93ad915693a5a1cfc19f70ce91f661dba1e5e3d330b3721fb0f6f1c661d531fce3ab90b042eb1365c2fee18f01f95163a33c005b1097028e41a7b10cc166439c434a73972174718f20f8a2f761cc809f329b501820e9f0e130541349f2eea011234d8018a29be352630a503b23a330f161cd4396200c91c8c351b2cd22bf426501a4700f80eb51df8215d1aa532d115b60936383721a204e72c8b113326ee35b63b9634690550065f33691041282e19f5264e28f603331e95292e12a5232b21902f7c2e0a18fc3c080e86232b262507c62105203f2db00ef53c393b602bdc294f305200412e83341d2143386e30e815a908de2df322d937f31a1a1d95384f172b03a33d772ad71fe12b46016d0c3934101ed11b251d9e3190008c1cbe34eb1835328136fa348d1e443c651de113920c86375f02e216671c8b3994306428dd11942dcf0e7b06d806591f9309253c982554140111c30923060a0e090f6215ee1b5c175d0f4a06ae07600c6e2d2421d702e82b5a12333eb407de19e82a19330c01de32012bf22c3924cd16c03ba10f561f5505df057527e50983356515371b05004b21ba0f15395f19eb37f325e536c73bfb28f526093475309338e32a3d16ea32111c310c0a144a3ca6364c0eb316382b2206dc10c518253af3081f01e43afa3b1c2b9a349a35c438ea07ac01920c461b0e0ae221ec0d9739e53744380d1e5d0db239f619f6328b28fd138801f333fc1ae4271610a11e3e051f1fc918ed094938fc338f0c9128680cf8397f1c79254908cf1e1109251f7d318415e419cf3c1f09ba0e1c31fe2faa36be06c7320b09c814682b4507eb296817fa3021011111bd224d161912a704e607a411ef13a730d909431c6337ca239e32513a80069b09bc177836f52bcd21e41f7e0cee3a0d348c153c228708d925fd05e331c025f2332c077f3a6a2658012722a401fd36c232f8397c207d0f022cd01463189e3eac38311cf31ef616f215b50b561e240a022fbf19bf3a2324051e6138c712a63aeb25f429e0267b1dda136c0a382691176629d90e32199d29251d591a621afa083612511b6a258a0bd30f532aca277918101f860c4038582919274e0a3e2728120f16143d2633323d2f13b0228831bb30a4336116cd3e44397c3b661c202bb21ecc0719377f186b21762a1236af021034972e381bbe30c7099e32f7278a19061725140629760bd62dde3c0c09b70487153c28e135581c3226851a66163422461f6b11f91f653ad736f406d120310cd821542ea12924279729410e8d01dc24590dbd2c2e227717de0a7d02a0333837b0202e139e25431d5d30983373276d014f2459378c1ae13ab931c834e12d10109517d20cc4284324e21c3f02c3246226e1334814511f68312c1050336e132603d32a8b010b1c9d109b2ac73548314d2b17106c124f3c6b329501ab34143c27398827d7101839281fe12f2f033f07d6146f01f133931f14164e1b1b32d00948263038960240310523973afa2c5c2aae005e2f05389110c429732a1a03cb2f37033733921320279d167d02e41fca1e77356a26862bfb1498350730f521a83a092149398a143d00e1119e076d0e7d392a0095099838430df4260b31712db21d5e06452689164737873d7211bb17000d912e5839013ba82202278901c20bda15242000248938c52f391bde3c03387420260e633da43a6e1d1e0df7233603dd286c2c6637ed3cb103b1118622a401fa1f283d482f93315505b516db20ad2d2239a4039c0bd60f2821943430067c1975347e0ce925ee204d15050ff02540336b1eab073e31a7183f0cca19ba0f05051906342ade38ea1a062fef1d76213c1c832d8f0c90041d300335491b212ee818240bca14d4002b1c603b1c25b12d3129393e8e3805219f19ae01a0367c3664063608bc37e1144e1aec0da20c54320a31623a2c0d4138cb365912a2375e02b61b2535a02fc91915058e3d830fd91cf1047a01173de3377d006b02e1047c1894307b2d3c173032f21cbf099f0ca515b739a20cf5188d0dc61e8d2f03276b2fcc20893b971c3709160da0302f025b109a1a8c09a02ae5082714f921da11db06b7002f0326092e2e7726d2297306c1157c06a037d71c9734ac18bf02731a58002938f4382d01ec2192381037dc17311dff32c33358093d38a3376c1a7425c1036125851bef12d6246a1b583d150b2e077807d538730efe2c083d95091219861cac277d008a0ad7330706d0267d25a724a9181e0d5c26ab32de39c21a0608ae143b1c0d06890e3027e91cb626861c690f4d187521d8214c01391f3a2c03337c311f34e4335a1f89
private def sp1277_f153 : Nat := unpackTree pSplits11 kSplits11 0x66b20b32acc12002b782d2b07fa15ea348208df17d024a533790d183d8139ce2287170216df2a403e2b334437b4285d393e16b624c33c942a390fea0b410af113d737b52d2722f02d420540125c24ad0fd3383d30830be614b5056f0ac7084f1b0e2d3a3b97003d0548293028082859112b1f0311ad29d90dfa25491dce1e24173e0d770f4a09b915ea15261dbc19e60a252da00521190e32cd2a033bd1224d112f2fcf0df3382f280920f91047323b10d02b4d11900d0b18c9047b181a27ae04ea2af11c0333812d0a1cce357720ff08fa2afb0ed61909347d014d18fc0b252ec20fd039f1093600f008f4364b359014f9284e04770d242f4f3afe1dfe2aed066c00a01e623db41976260526730d321c4d2a6c047a1f7d2dae398206392f2e0057165b15c22c822cac15b5143a3da90d900c671c5707282d7a357b3cf429623b17025810d5109e135415ef04a50a3b23a41a6d2f4212d9044a028939a026471aee3b520adf02ad26a133f1016c27941b0907ff0da31f1501e6063d116338390f6f20b63d71227d35271ea11d1e0a9c2bbd14c504523e0726b70b7c391a04242cb62ff931b4260a07711adf114b2e7d0bdb36e72676220c36b6384c0d4338d412fc274e073e15652bae060b09ac1729095308222aa310b810d52d7f0f3c17181dc110001be702b5046532f307eb163531fa2bf63c3f22681dae2a392b88235c1dc40f282b6f24ea35b63dbd3e6f37df0cad3e693d100f3d2eae1cf4378d3b1004c030213e681f65267d192c0481168d1eaa005523e73c5107c10b2d37242d490f9e28461184245628f03273191a0230199a0c7420910c4a117826783760162e1f0b17101c7920d513be2a92369a356135b10ac90d2926ff188a39073acd2bce1cab15af10ba0fc523eb2caf38d1126e2c1035e5054611da18ca057b302c36a12f4e362b29e325e311ff33390e69139a35bd3ad100dc3df305f308541d0a0e0305430c4914b3103b36f801c523af194e0936218220e3026c238c178d0c21246b18473a65054234432ffc3e793e9237192c4c175f3dfa2ba204f62d6515892ea50f9e1c552d8e1b58021419fe090f12a6106006771ba113ad2dfd28db041b2e652cdd20b2120411be3e983d6b318109222a3632150b2703290eb00abd026f049c3be41e02040f0c23253d21d03db81c9d3b5311063d7436be2a0f0ff4138015a0130b250b2c5b2be8052a2b90045120c407ce0f000a2339df0e7110771d2526110f63153b210a1a410e84208506f3056f08a61fe23cb52af31f602f4d228717db20073e9d0add12c83aca11ab088d320517701d6b3b862c8c037f2dd1260514052bc0006e3558263303e630d53b390ad10caa23bd2fb421091411288327a6096e0e8b38f7236d28fd0c8600560c403e6e20141a7212f300c02e10303518e812db19ce04d20132128d29400703258732dd09c2254508fc0270126037c62396107e35ad16fc2a3004da34322876327e258a0d9200262523283633f01b4a300138ee2cb71b07025909c91d6e22310d921c0c1f430f60252402e52f823c192c0f0b4d0b0b1d9a229506b01f2e3c0d27df3e4837553337385e307e385b2ad0376e20ec18b50ed821e40fef320501da294301f10207064f21f23413054722b5158a1d892567243301ed11e81b19271a09d200963bef04fe096708383c7529f2030e06a2302d0f2b3c64122d3c1a054e1fdd04413db1116e051934b225d80eb207cf32ae283e161022d23d721690268d00dd26c225db3e1124171a193a571ac125f903d21d8606c738c1040609d91c7c0a95276d1d9230b60dcd0ae6105b2bad06610ae1037a102f3d5e02a709753c6500b60d901f352d7120450b471e5a31e409cb1701301817a81bd333bb0bcf177e03593b2625d5227e151622f00bbc2e670d1a18091fde0a6508b8274211ce1d520b06101d05d01e0d3c2926550b5e36fb21cc39fb1c3f3c9f36ef028605bd22313a07029d37ca1c9b1b4b07143892000f08f732253c720c1e389806dd33d3076210e804e120b031432773073729200b0c33a31002089d1b152a1739a20bc30c6334742ab034f63a56138d285c03a0213d3a2537fc24ac305d19f61795130e379018b13b09025213cb0e0b3b1d282a12080e2d134b390f1f4c0bb91508165b1b3a09c2070b0c61185b3eb226af3a280b5109f71a6d2ed9092214a0328c267a28f21f95332236c62d541f841d1b1f1915c321fc1ea9095021a4313109912b24360d2f321463087f14c91eec123e2958143824613025061314a41a8a2dc811b81e612b302eff08ce10463642339a00be1bc03b0d1eb923f50f3c10a726b0304322252e153d700e863b3b143b10f10c811b9f0be40ff5168710321f5e0bcd3849331727132ebf1d2614f7083f261627703b4226590fcc201338630b3c37e82eb02eb51e351d3c1df01900084630d811af101109b726c723962b651807065a2f4512cf303207c033af27352df12e6f09cb3d82018404241db91edf1edb1e8e109600450a253e0125621a2e1e383be93adb013a397539e008fe335603c73af7356e3bef3a2c386a3a37337d1aa703c53d0f2e5925bf12210e48080d1c353e790fd037a11570119828223d2b0a5b078b31f53b8d22892ad720a43d23217e13d13d4301e119c50293054e33e60bb0230738932d7137e71a4720b9372d26bf3b1a3dfe15a4006127931a2e2d511a0b3a8c04413823110c06f53bb23def0ab21d8b0970114417e30f1d3b2329aa04c9031f26050f9417a73d241e31338b10eb05db35612466070322b616c537d12de3246f36683d37388b139d0af623a3256a0e1f336816de0230274e38d63a1e137013cd124633d925e41b0a38f8278925a33b5a105633c61e4a0a5c257307331ba33e4921830ec6307e0fa1178129a216b325141af221b615e11570342c085a1b1409810aa43e641fd8189e224218ca203a22222a5205241fb117111d2122c02c8f3d56154524b201750d67142a2197146707a411863396354610ad0b5b3c5e107c08a5379a186738c00e2929b7264935c8163509071e3712451cd7251532252f6c3b28185c24b52b17159b277b0a7904dc1a2734143dec14d7341820f30781090433f0385a30761da6052809e922b01c1d2f1e0bed14d421ad109a0eda0fe3044605282a2e3d561971397e2456216d23dd19062c5e3e4b119802412d740be91c38071413221c7b13c212fc256913493d3c03652ad52af63b822e23069e07f82d4511af250a20b61ad506c7180a2ee004b80a1e29f00a2d2f922ca5173c10bc39550832272415812bfe1ab4260820e53017213a3553270b2c30388f31440a6f197c06ee04990c3910161fb10ea901a021de1b352e9429621d8d18c7252a0d11280633d5393c017b1d9c28cb0d9b2e3e376c37ec3cd102f529c60e182c3406761e8a10370aac06fb27b607e42b5a3b2e2362233a0fb80eec3bba24a533f200811af310050827038f3039084c13020317353f23b9274c19471f3928c934d83c9d316526f00f151741328534ac19c03427191b19770f233a6f165e240228f30b431ed020b92534
private def sp1277_f306 : Nat := unpackTree pSplits11 kSplits11 0x6420260b1136a03d23246906ff0de0358d028d2a1c2526056306be0ffb1735246f0ad611cd17062a3305531fd20fe502d62f3f280023d710910758153c18a8089c2cde2fbe3208183a392321da1cdb0ba629650aa1170921241dd730c003160b4721463aea077711261d3439b11aa903890ad3036619dc2e3d1b3616d30e6d3b42140501c53c5c1ef20bea09ff221f298f1d7430b62b6f265201c9147c0d181f3634733ccf0e9f02e60a690cfa1d0a1a3735a703a32d1b2a95391e0e5824ae1755197c05343d630d5902182c4835fb0e82219e288a13523ba3249f3b531daa20881068378632462fbc258e085218da3c0113ee389b043e34c2135f2daa03011eec09ac1e2531bf00810de93e20197d1e8603b0059333d80f700d0a298f2df9076e2d0602c43aa8143f1419124b005b2fad103a2d503a75152807bf06a710b50e6f10d115162dc33204256e2d8e07fb046d35ff155f07bb2f3108e3323c33e5371e2a540b7625a43bc425490cfd0d251b3229a5007b278813f10e60263210493bbd02ae1dcf31251be736bf312510f335ca101030611338010d22841f35181c0b79243a1d6c15bf27911bf70a7b27aa2b221515398734cc10f02bad342424f02be30bd420a512880114334033a73287019527f22ef51b75058e04ca0e6634850d1b30202b390b8a05123bc325cf2bc1349039a8100905593813310c0e892b7c159d11d317cc01c8374927f223ad36482794341f074532df26c93bf734bb022112071b6a380b33f83d072c56268423743be9031c2f7622a81d7529d22e7c18392abd035a02700afa08520c5515b81160179c15053a2d26800de50e610cf309382841383b2538263a2b0a25ec22a70fdc3a3a101c36450ae9161a00c82f49106a0a893669067026d6324303f72d1235f33b571eea166b255e2374220235c4365406442ec129e326e4138022da37db156a37f031a814f6308037181c582e32137030b71f30351d11d82edf36c719412e1929ed29ba2c99390d35d310e632fa264b3caa0278180c20ef06732556282439231e5d12ad39600d442e8b20be0675106d1f741a8514542c7338a41d2a3dc708270d4a110e070f0e801b632de71884357635812d582af13bd40b2626141e692b9434780c4818181d143d8d1a18273e0fa73812007c03da13f0341f0a621e341d272ba936ed2e9c3a5b13b433bb0d5d1b4923a21b9705090a4f0e242791132d38e3382e36281a003a2927ac1165206b0c921b0f19d729e5006235241f971ef83a2f3360080308690ece3e18367f3a99178e33740a9c361e031033a10f64140d1c1d347a16bc271c21e704c32b4e389a0cc5166c2171022a3746172126a3334a254c1b4e08460d4c2b5004d528b21b54114a0d471271337023b7180032bf0db52bbc189933cb1a27019901022bb510d038e927cc3d0e2d5d249e259324e7108f1c2921580f9a16bf05773a643b2118c829152ba21090351a05fc188c17ae1175025717aa178b15bf24af3a0c0608197d2e182b4535343d710fc509ca0b040bbb1d5a02f12f6222db343c1eab23e728f424d735af005b0bdc126e0ef3104c0682011d288435892ad13d863c2e0f2e1e7226b02d441842378734ea3b920af719471c4913812c4029950a57274f36430e1c336a322902132e8a1cae110519a0294227ba11ba1b3333b73e6f1d13301c3e700d150c8a04d534b131dc27aa22f91b3707d31ff42736202727a224631691387d31250942256235f43c7c00cb03033c040e8031e43d7036d22f53379b3264108f2a242de31e711c7604823580013011b7119404f20e750aad0e7002c82c4b2a3a0da02084018937692be92946082e2ebd325f2549331724132fb00d7c2f791a4c0660188f11ee37a7055b2aa234522b560d68303c147320fb265b2ab011dc32322bbd2df9111e045801a50f18069919642f961ad625920852195c2c2123ff0098243502f518170ecd25742d0023fb04460c2e385f23db378a152206863e4921ac3e323a16343c379b0db12e740c9b040e10ac31c00a0912ad0237163b0b18169a3057001b165b13e11af627ba189d0c8d144c13652c5723aa04da2d7f072a3ad5088d3130281801c70c811f8820b514ac2de2022f021f087b3d8b37b202091c2921e226880cd414321af93ba404f604840d3930822b7620cd118a13ad36e832923c3322d126e4176c1ca4074e18e31b2401ff20992bd70ebb134c180d223113c8367d1a1a12ac26e40eec373426e80c7c3dd934450d473e98059c2ca6165f0cfc3ad8231e312f1fc720fa34f3326234ad081e260811f20f213697165f26df1f8a0da73c1e39df16f234f920753a56060702dc15823a30098e0e6828f61f2e307d17e80f07024c3ce322f91e460293176b3a5636831d102a23065024dc19ce2ef324b732302042000724cb3067262413602ed02469028c0f161f4b1ba0241605692abf162e0ceb28433b431d8a2e1e2443015f260c314c238c07321e9407440c461871269a12f517c90cdb09911fc53732062916aa14251375066628d036480b6c29031c7d0d700f140cf2018014c312931cba10d31928295918b11b8201f201702abb2f9a003e11930d911e9b2e4a03f536f41cdc14600acd1ab03cbd2cf108ee1f6a07c2018a2168182612d31586035236a938481427014810603a4e23210a68270332e933f831312963050334cb21950a332c6331f4204f280d2d42208a361c267a228c0a57241415012dbc367212fe0af410d9304f2bbd3d4d1c1d0212150e233b1ba83e84223c12c839ea033802010c3f0c23393f1edd256325d005c723d22e7f1665122423f435f208c32474171d05e53c0d133a260437f02a1b14fc12390e9d371f2fac16b417b829cd3dc71b74358f2a67371818be2f130bbf0f2432133dca376d1eac199400411e230d91085218751b2200f31fa020f23b7013260aa525742c71085b275b0d3708c0217d062c327a34ed2991178d13562a8c27173b4f14a90a0f0b2934a01b2b214e3a283de72119341f081a167501ff12b23b25319f05be111019c0396221fe334009391da33384202f181e191f04de09220f7d391419562a7309ec3e3504380db30bf529c70642359a0dff087322621a7e132f2e0335f41f540e2e07582e3301a31c48393f31e9026d37c63a75371836c42dc20a2821c20f76346d002f291601fe192b24b93bcb13580b483c6202072e1b0bbd219b1769043d323d0295313024eb00913731211b2cca090e258c05810a8c3a0e196b25ba098a0d3b1d1a2dc020343df722121e3c14e417cb12b6209d0ab30d88150612d4164f0ab424a536b235c10b773b38108d3e5a21d12ee6137b2701148e1f7239cd036b23e32c9b3b9f26b108e72743185726e502392a0d18dc0e7630ea23c63b80264124a4376a358f27ec181a38fe033109061edb2d9e1865008e24331fff0f9c324913d02728180a0f502bfb1b8714303bdd057d06ca394b16be22dc012128c63329048c168f2c2f001224fe2a833c200c64357f13010db90b1c1a2f071422052f61182d02d31473227910860ca71dc21407179a33f20aee34a8
private def sp1277_f307 : Nat := unpackTree pSplits11 kSplits11 0x21d2aa02c2907160a2300a2072d19e709d2014f17072b3d121936951d063d5132ad35e906831eb021b828ed2b0b090916911e96203221780439278e0cbf273b287b2a6c0807105e20d1129c1e2f120403e90cf3316f17f514e231ad0fdb1c5b1c571b6d1ae41b271197237c2fed2ed02ed4097f26380ac828f007ad283029f614d02e813c83131f32490efb178225fd353b0b88312035d83e101be022dc086b35b2374d13bc14ef3c8408f715be21d1249c2bf810db311c15ff0536363d18ea284a11f02d2201e7335606f102d902d611810dbb19461ad81ac80d6935b130a83d320ca739003b9310dd32c001eb133937872e790e8b07f330052ffa36e912be1c9503bd1e0333530db2016131470ec62e600d7b06341b0a2df3074801f5323c0ded2f49148c3c5b091b0c4633892fad17ae0b45306138a33eae3a072e5c2c160b651160058a3934154e2e90200e1e9130d32011081113863ada17bf2c081cc210e11df03b37040b32ce2dbc19d806921d8711413548117d102c0fb8163431801493149b10ca1702059628d237e81eba0dd536fa39aa18a607cc2f9f054a302511ba10580c920d381eaf343e079b0fb0160709e731e80f4e11f632d7382b356501a3021e30a412f03a0b2d272b6515f3254c162f1e593bd53e09368c297e2c1c12fd1e9519c12b4123a21045004b333919942658016e012a1a3b1c1e36da2d1e28021ac122961670258f0c701c672e8604f634e620f2102725680c6e0277294a1c47081627982e911b7c146d23c1159b03381bd92f620a77151325af148a341e35e91ec40b672e2201e8198c2483138d1d0a23a728081d54211829ca1d793ded182839fc2c0a087026f5365a06310b8d07943e2e1dca2f3e2dc20c4f01112ed3121133090f7508b000f9201516eb319538172134097f1a53306805ac04311605301b2df22faf0cfd1add151a189d2451309c3c141c8021bf37a707ea3dad15b51ad8031a15e22d58354e34671af72f6e376c2b6d170f34a837852d5e0e7407ce006e133521692bf9392211f0207c1de5210d1d88011623423755396924ae174f31cc23ce00b52f36139b3e4f1f840dff309311ab27e925c805ff2a6f02fe359914d2055d1b4b13b01b8f1f413d02187f182f1ab50fc83bd932e72e2d2117298000ea06d806bc0ab71eff2fb01b7e384028f10e772004310d3692019a2eb20b5539633dfb0726058718283ba2013332f121ed0ea13b30277613aa2ae71fea301235cf0e942f571fae31e3276033e63060063b3b5611d3261b290238ba25541bf21f8b290323bd3c3327f9079e3cfb1a1d296125311d2728d93399216c18c817aa0a4f244a2e31293d2adf27210b7621ea04c312c71ca92275056c344935fa3295310a0b9d3a0d0ca3342e272113da1d3d266a1809182f374529c33e27016302ac196820d10a81179e2fb628663bf52d76175f098a0861047721b8014c142b36ed32ca0c0627d73cc8357614f9172f01f63b313d4903e202e0065e0ba430322fc8244d11301619009b0fbd114c28c13da7204d303f3d5a20a53b800f543b0e39b11f28166c0ac30e7321d20d59255c37a800fd2e35066616ed3bef07be17ae1052258f0a4800de07c21deb19c83b24229a281931a81c0a032f1426183b37923cdb00841f48068027d828c9222406b70a433091398e3d8d2e9a212d0e8a30ec049331d30aaa3c5d343724fe0dbb09b014e72d5130b93a9c3deb1465185a0b933aa2138b06710f0b1b8d2c582a8708da3d84207a191c10851db428ef2c5701ed0165250e2c830f752c982a343b712da73ba0204605c629d8245a024a01c41ab9012c2de112fd3dfc326a3881120831582a223e5707ca1e1835210cf03816373d373f3e94099c12ee3b5d30b4195e1647084f28cb1f1b380b045f2a6b054c3949018f121d337430b02803257b200121463cfa0b122785193f3b2f185731e512f9058105502c760baa3d361e633baf3a180ef8008638bf1629147b1bd7058e35ce22e0304c2135149e337c33812074286e325f02c5217c293e326d0fa0204808fc047817f32fab27a800b024e83222050b07871e0f1aa82f560b3b214707ff17ef2fa82f81115115d5324339b430c82c8100cc01d825980a4829a11bae368005661f9033e42f310f552dc62cb00bec2d1e17a93ead201712372ddf3d2f36e910a121b02fb93ddd169f06ad15dc20250b2a227728043b8328f802403548069a1e2227a80eb230f5035618bb166523303b1237ff24d8302a1dd61afe3b15384904b01cdc21870d901a6a24a52137169638b81b2534793b111b41317522560a603b9c1314182307c806581da630a10c9a2e1f286829392824291a37e83ad30eac2ffb16072d570c013b7037ee0ab220c00c3e0e8818fb2d87150035f4090f335d25e033cf3ab92f7f305537a017fa119f275d0e20244231a01e2d01720b741fe413ef164c3a6c392e0a563e403c5a09e00e2709100e67326214653b8e04420f623289145a2d3f281a31161dcb2c39186d2fae22911d432a663ae112842cb2106426672b192ff807db32722872387c1ad31fa83ba331520258109c3e1503603a0b38083b631a3227ac0642011314721bc63556138d07c70e0e1e4f000d345c0c6f269b3c1b3cec09fe3068205f1b8b37f120a407ff11690bce30b61c8518ca33f920ae058729f23c16229b323c3c1132e92bdd04b730bf312214782c183d8928272ad11e70059f028a2df021a837b124dd16151caa2f681847052830f13083242d05fe0cae0e8b23f6094806e6173414d40fe63334315808542dcf32720c2c3e052ca525ee133116d707f825511d810540116a310c1c4528910e2332d50e760c173c3220f13b04122a1a9c1a9f04223a2818fc1e612daf138b296b08c539272ccf33c4352d2cb12bd733560f902b2a08bf1c7914ce1d30224307073e2809f13bfc24c412e916d40a832b8521972dea2b3537b41439003b1993244f23622b3225292c11249325ef091434c532923c5309cb3d860eed1e4c2cae084622bf2d360e561e933882169e22402efb1c7729a222e51332352e12ed1e15044e34002658049e337f1b1e23b2225f0e0c2f6b1bd804920a82278d243222f10c75089e04050f4d211f339a24243bd52f8517aa27ef18dd2ea43e6b314b2b991519300d1b3d029a276206952d252c7f34a6147f0b2528fb0aab222d1a462ac129610f6f369e1ade12bb33b91b97186c30171c64130c07121b6108852cfb2e4e27c40ebc316f077208471f063b5500e826622c383e68115422450d4b0cc70667399f1782204524101c7c23b13c6d32e92bf31aa2202a0d2430540e8712ff35290184384d2ab93cfa38931a032acd3b1d0586079939b30df71e3c21a20bc0271f3b571eba3dc62a28050d1c6919d71311053f07a239ba1a1e246914271bb01e6f348a066b3e582b7e23a42ef236641e361402378f3c2c24e116262dad38531dfe13f71ef90b4803be2c652c710c20314b33fd309023e531641bd11d961d120a8b046f3e381cf53aab37ce1d5a307d3c70179c0230147b0fff33b6385424e60a4f1291345808e4
private def sp1277_f614 : Nat := unpackTree pSplits11 kSplits11 0x2b4330372ec000011dea109f2da908e3039f08c91e1c170332251b021a071fec2f3812443a7712ac122000b92bcb1eca208209a53c55337c2da20f4101080a63250b1d52239f04940b100a4b26481cb70a8a0985302c0f360b511fc6048b2baa1c240ec417b807f83b0d1958286a2d0932f1296412883d5b324915e3069f22ce2be4083a271f130a255d1f4e2b9b0c7e3b7830a02ba7139e252a23e4208639e20b0711800b500000185d1c5f2291367b372126dd0818390f2e542df93b3817c913832840374d215a189c3e022ba3072c318b16ae180736e3078e267e0ea734a51e571010145d371039e202fd0abc3286142a1a1d3b2910e91f8b0de13051126d267329a827b6157c274028db216b2f8f164a0c3230d23e8e26352e5119a3222d2ea21921156331ed1ffb1c081e931bef064d23ba10c20e4e33c2121e10172584237d1e1227df007a360d2ab2301f2a2c0be314232bdd251208c504ac0af61845165b112106ee0c773b9e0709290604e00b5405502f7405a52fa524d5130d306f207a2e0704250f782e992ee414ff2b3f143810de308830b7240a00423bbd3e4d18d60ec61a85005f3bda13a10fc81d7b15cb3d223ab206f4039e1ef6348505040efb0bbe052f0d57304e043324bd3a4b33871ab004ee252d24e11cdf00df379728020ef814af386d165221972eda166c27562214205e31382009239f031b31a60e2a0344260d23a4222c14131b4113af052e17120f7d3d5e246a23a1006621482bb115211574044b311725733b171a222f0a0e5a255c0ca601d70591265b2b3a2b060d9f0d2300f5151e22492c14039c069606171ff704bc28c101b5082508cb0bb203b7350126d915542f821e0037102ec03b28204b09dc0e980e8832cd30420d541cba1d0e28af1e5f301732f514ac2df827f614c02fde1518131232220dd709c917131b6214593bc11ac704a0364b343003e50551146c1d6508fc2d3f383821913267337728e308562ac7098027c92b8209bb22ad00110cfa14d6399225a2143535490d260a873c483b47156d27922976014236491f91259f057f1e7214f82a5c3c2a2091376339d616c518d92653100015691fad1ecb1d6700203a95049b15522eec1e8b0201291c33bc02f226ea1e493ad609d40c1811fe3a4e2a2b1518222738ee3b6920ed1f1a115201bf2d39246917dc299b34a3022631dc1f64045d321b3b362e77295b21eb327103d105d53a270a582824005313b4274a2fff27ca0d1a307e29383e91225b039330da120015a12f02316820f02af337bc1093174e1b382f93154e3af737dc2c743aea04340f4a2e2220a03842158d169307be0f832ea92ca92e4e076636563d2e181a2c6401f62f71053b23f105b70c1c1a901c361c7a33ae35fe34f3077e38c910af1dab245f003b3ab420603d8137f5337823c712f92d0602241ca11d810bb1209c32c8247a33ab0e9433f50cde17420ba920df18471a141a6e38e033ef02c8371b1f723df51be92be4293634850ed310062a5533d1015037b518d236493d3d2181265f3e8716ca15eb23531a8a0add276229c0392c0a7c23be1223125d06be08e127142ad02110212e251f14b9208715e92b7c2be8227b29ba17fb3e88360a0be638d42ba502322cda375c09f610d9330b29d039a90979204a37d23c61287239981d532b3d38cb15b01f7d2190096b38482d351e7d01e20fe6244b17632fd3132d05072f1f113a37863b771f0b30e4126106cd011919c9051c2c6a3aba168e346014c122db2da3274e0ada224c00de38df28e137d73e052aa0305320043c9122b625e61ae2283016441eb62264207b15190e870b8f34b609fa16d5049e0dea1f7c2c01399402ac27ce1c182d9d24da2ff8204c2ca42e6e32761442122d2ed705711d3c1ae929563b8c241712cd311524bf1d2c292408551336134523cd2ba039082464207e384d08971bae233435143ba4067d177832103c5e32c42ff03774301701693b570d312b422566288c2b6a391b375022f5132d24ce1d9d19101a8615dd2f5f242d0e8211d9245f357020cd24f81f3a12c015b5109213d33142217e213229191e32272c12c22982169128fc097b10563dca16a414550e5b1d591a9d3e592e130b3a104027cd110c34220d8502dc2c6d1a9f057a20f422c832190abf064e1d27229d0b111e86035d33b01baf38b6110d1a5824941240317b0b2f0c4f31fe2da91e261e8a1ec4159b118305530eba225b3e950eba17071acb16a8223c03521e39231f12ac05d202b937d8122d09702744344a34031dd735b039b11dee2028271432240ac43d591e1f2f8b2e0e1b9e1070218d02791c6a2ba2349f3c8f145f00ef346c2b7630440c811355217a07cc3c1d1ac61a110bed31fd2246204616c900c309be2f501efe386837ca218117922972175f1ca62dd60e0508de35f907d00247015915e70fe82aa204fc01ad19d92ee718ba268733db18242d3d0c3910480df918a9271621e62ba23cde3e6b39822c632d100fdf3cc721fe2e4f3a4c194227df360d0e720bc936e424bf042b29061f482f6732ad3488331b1e461cad015c173e3834139c14372b5f385e2de0129732cf19f105c705b0203e1a8320a23e712dbb3938205b3cc13449107e013434d82fb12908327f0dbd1169056c33dd17392ceb061723fb3be53d3e1f94321400cd28e73533308c13c1373c13361561127a30f218fd1f6e0f7906772fde02a3319f173c20f938c83a360ca134c3122b1a2538d038c916761b04213f03ff1a2b0c242ba92c9019682ff1030039fd3aa9206235d41075393d293f0ad32a4c3907337a2ab7061613241d6606f1334829202c16338f3cf82634104b1eae3af7109b209338c61724207d3aa92eb92742236908b7263238852e562e4901490c4331cc19a6282f11a83642196818d70f4e27f222bb072e2c3222700ef21621225c3dcf13622dd830060edf049b01833d6e3043197121682c7821e420d90f2b0ad105272e9e1bc22db914951503323625873ce4176526550f3030341e8e2ca410a2389c20f02bf837df07af2cfc02320aab1f1804b31a5922a83bc63b4d35341475045036df0183225702f51e8f097d0f1d3a95307935fe36093e3702122ea4341c31260380040920972e3731eb2f2f398c33503115080a1dc0031c1a0a106131c9213314772828280208ec1de414dc0608223b1ecd1a7f0c672bdf2d2006022efe3d981e6036133d601daa102915f00a4301a10fdc32e323ea372900f1009527b61fcb1fcb38f011a30f5a1e2339a015dd308216fd1bb622742a84001e2bae01be37bc12582e422c9d369114620af51f05119c37b136e41eb3042139e400b728a83a6006a412e03bc0295931441185101012122c772d19197c2a4d24a627ad25370f90216b12e53e1f13bb2bff3b9e1a93205903730f6c2bcf2d2b266e21ce092802fe04dd0ab915272c0a265e302f0ee0269310a517e737ba03e9233a3372116c3e411f2d34e11419287f19b0114e3a500b850a9e31b31086355b10b719301152145d14f52c6522fe1593111416bf0b18022c35551fa6365214722b8414f43d32
private def sp1277_f615 : Nat := unpackTree pSplits11 kSplits11 0x981249619e21f680fcc254f1a6204490fac3d8a23750f9f11ef1717003435ec184337732b7f25af2477115039fb2d3028430879045927c700742d301b9239c426a70ba917b8324716fa347b3318292e1f222133172639ff2752273e374c24c810c3093f0abb180e066436b5039b05530ca5314c14591ff932ae09120aff059b0f2e103b3d3c09930c9d0786274c2af70cd12537248a38691d5203af02643bd70f310ec4005708a439630e8d13a32c131f932ceb1b891df9186219872ea03e70322f19160ab81e3500de1b2e14101436059d07a7305a039f01f63e7f24ed08b027c51f7c2b453d37223018960498274d1fae2f2d2bab029215562c47018f3c3f1ad125910b8a2847388328fa1c7110572a0b0c473029332a33d238a22a6625592a7b1ba10a9607bd1f1f2bc017fa2e9a1e881fa12cef230e19400c2c000822fa0fbb2d6137aa3e4305451a6c281438ab14c7202b105d1d593b673bb928f10a6903ed07f524cf17770c222b140d2d063507f50d5c3c6a2b4f03bd1f2e18370eb925ca22a418f23c54361124c92d1b37d013a72e6a11262bbd3e7a37073dd6225c264e21012c4404a22512281c2fef062d0a0f0ba53e37051b3582101629651970072520b10ce5114f1d6d11d93261335b0b1a1ee905b02893076f1171303c1da632a5114c02cb239202b8205c08d13cc416861fe1238e3a20367d20cf36a20ccc1ac909d3148101c236010c1f1cf01133242726b3213f14733aab26ec26a2247a28272974302703a406f732a32fc118a532da1b7d165d01c0105c2f8004122657175e38e922851b500034398d06bf06b416e93222358811a302222df33a6404fd04cf3aad12d2106e335d0d6322b520d13c163acd2cec3524387a3e5733a20da1020c0ca52e811e111532365a3a5737d9129826f738d40cfa0e873744232b26c23afc2b7922b411000ce010f0013316300d252e6829b60d0f085f3396004538cc30c5230e29f9068c04e71f5402063073195639a3342a2769171d031120c830a7148409073b35095e382b2c183e2f22761b7139f209261e080efc09f00d6b0863272231c8150004382b7b0162079d2aed061c087a36662c2a3c46251d208d1b1a08091485146908af30630b4a3d3b237f1ccb088318ee06961c191a852de52f4f15723a581662271b2e0809582b5333362b463d6428b601ec300a1ddd2857303121351f4a151828b908763d671b722e2f225f282224f53ded2ac10a0f3b593d611420277c0a141cf5345f00711793318e1a5417222d1a26d4256616710c772ee21146109f241e05f52eb113f903181d2b057a01a600e733d022dc00990ea9158e01d818ea30f70e550e1827340a3f0dee2fc205b3229e0f3e0f9324a8091a137c3732082f10f43b4b31cb336a167a29e80c1917bd002a0db91eaa258536b41acd22bd3d801e05395d3af529051f892c32293a039a25001c8a1205085114f932da0ee5270b268c29dc07c805d12070047a1ed83bb322ea3c20260432d5226c33320dfb28e1262506060d072b35292a0072112a393f3c8e1e832d6c396626e93729394b383a1e410e3a1971360513160da53d732c85016a0a4a27293d6a19f61aad104c05d11a161945094a17d9366e37811e401e3d1204323f02ec381c284417920e902c073a6e3d3b3cb10f771ae035fb256c2d060da7314f34321054168e2346199920e70b4a03c8167a39be343c0acc36d5374d1a3a3e0b1def2e2538441aff176407b1097a1fdd2aa10f942ffa21d90ee104372558176916781a29269a05e1352e2f811b5a012b3b902d5d31b031a210c7071e166523b13a6203a70d550fbb131f1246313e068d3d8336890a2537b72208322039c53745113d1738237c165e353616031e0808e002331cb628180a6f1fe9142a26473977300e19231f20239204ee21271d922f6133311a4037aa389112f31ec91c6d110b180c31cc1ead0de91b44336922a63a5c208338011fab02cd23b900c23dfb0d35226b0afb347e03d9196d27922af021902e35372838c22968281a321a35b200ec0ff50be310910689003e21fb0daf32c609fb262e0fa9121114163d1c1673266d3eb83dcd38233cb709b5057b36b1331219351dd63c7004aa02e4271e18d10a0a1eba20d33a5534623b4c0a2c35f604ac324722ca0a02189d34a133ff0db026ea2f0f045f035a13a5209217ef3c0e363413f708892ed939660d95256d28340661376227f328e31da305fc03a71d63192f2f5021af25733be01e973ad0035c165f23c917e63628046c04a63c5b3a391f7d089e22c923a12bde3dc5177c21d520aa3349251116b2310728a3377f12971eee1df530ac388d388c122c0f79112616982b3e31b602e20b6d37db16b407ae3c83140e0b9f0f7630d90a330f3a159306810a1812502e6403a6033219bb01443b9f298423091fa1378715cf2634001404e613750576360411b20a4f20b422571f281ae00c840cc325f00432289808e90a092a4624c8322636833e3015ba399f11b72c7f1b042a0926cd0cb70443196a166d3e3f029a2dd4220d366707b006cd296e109b239829441f40142805eb114936a80085180f0285311e205f19ee1e9b0a9115e914a100701ef333671dfa142238953d082e082a2d287415d31ad0199200d61d9237b906d93e6821ee36fc02753a862f433e270bf5010a09fa17c31e590baa38e3241807071cdc385c1374048a17700e643dc5270c221507a429df01890b6d3c561de42fa80c0439901cef19c90a391d221d45395824310bad109a3cbd015f3a2f163f0a690707086a05e00f8f36b80fc02c2d2bed0f5e108d22d5093322d52a7c25460feb3dde03ee33ef2ac12abb053511e22c35071c0b9a2aba387711940d0f2efb1866376e1c2202da233b0a45029d204c3c781de03d8e361621d523a01a8b0a0935f220a13c49120d36d235fc02331ea22f622ed63e900722266927891a8702a42c7404c1299a32423a9716f10dd7090d1921159436ce028407a023bb05be2dd91aab310a147001ae1329319629ee07543e71036702b2256d0b0110ab2d2b2fd9026a36dd0cb7270c133508691136119a0a4a29511b62313a27a51e8f29092def1419334a307732671dbb0b5114a91f5e0a2003d11a9f30703b671766038512f001bb39722c1e309711de067d2f8f0a121ca43a8527da122f2b0a0f28366b377e206303a92b0f1d582704231b360c0fd627df097830601c87346d260d08302968237c206f07480ebc1d962caa1a262e462bcc0c7e126739b924882cd4023e35b4259e320d2867075d11292364246d00991db33d5929842feb1451083638b41fcd1d222051230c00f5326e283700e0298d062a136801d517a72c7e27bb297028f20fac25d516e90e690bc6026220231f6034501153180e3988377d148026990edb3b962eb303ae04c9067604ae00c529d73c2c2d1b39e223eb04e91dba0aec3383169334421a24198924ac3b39135b0ebb12fc10eb288339c42f1704432342354135fa0e5517b71ba317e43ace0c410f3f2a1038a20b851871036f14481aaa2572206636020e7b257d11081c920e21
private def sp1277_f1230 : Nat := unpackTree pSplits11 kSplits11 0x2fa23a873bf906b8232737dd096c195e2a2605490a601d7a2ced2ca31402114c1856369f2d7605121aac32aa31053a23208420dd0ca928d51f020d290b1a3647377320f339ce1b410f82050c39aa27a40bd0352826842e162b0d12a6171609833ddd2db8265c10a03bd9098c3c8923a03adb19ce07d020b33968099337972a7f1083159e0b9709eb37d814cc2e1f173237fc2c5c35ed025814440b2b079a3a1f381a332315e135f124f3095721341c5f0f6c16b20ad62ea325d12d75006b07d03e831d1d072c0c951fc02127244d3e21047b220c3eb53e6311be062f224f2b22204c3e0b3e1817a91b0b2dac23a4325207322a45385d3e69262a2bcc3e3f3cec2c4207f22e1a225538f50482306b35702f7604d8108a2d083508149e198005df015b02432734370c3e820ca50c181581393f31d5050f2e4331231d9d38c43bd6029036691cc92fb813b80d7b35ce24220de31ec00e4904043ca51fa91e4c1b670a6322790255381c374c19ae222a15f72f0e069e167a10cb349a34783cab1bf413e50a713d88285c35ae3a0b25892537236334e92b131d76313a328b147c30c5248534b4024930e12c601d3835ec35223662188128e0212c30662d7c1f63279d2b0310dc219a1d543574228a039301b411551cd7335113a737a63c17262b079735b502641ff8263114d716ef26672c120663120033f9349b111d1bc6241028ef0fe520a526480627190e3cd51a9933a01cec37ec38b2313001c43834146611f81ff930271568110000e507b82c6031f0336114491a680e6308640e8e02571ce429480880186a11ea066a3026141e12ad207b23b8240c2ec70cf232ae1dce12c0047234361fe42e872aff1ad72f29216e293b137b188a398427a82d38150a03912a2a060310be2234357c113804151d4109802134277717fb0f9805b42cf40a261156227c3de617630a9614971359290f3055270e001234cb3a6938a6274717f712dd19e0055c388d3ba70a0807ae1cf2077629021c1b3633324a0ed71b1e184d274b1b802fd826be371c08383be325b50be413712bd6336d11741f782ded174233a7221c2b1e1e6033af29573e3b3e68073f1f3d0eb02c022fdd34ab131723f708b714e11cc62d0c007107e826f314ef2e861e7615c0232c0db811bf21bf1283157d0f94048135bf3b0524aa22db217a2cde0d62347037111f632aa2106e22cd068c05ae396324b22914186f30e407c70e7e018b186f025a0e570d0e0d83316d22f6103038c604bb15192db526d7086720e30e030eaa285517b23dce24b31e1032223bfe099e397132a416390f2d35b61eb2042a1b292c4a2d2d3d9a0a660f912b1b1fdd0f1219ba372c1308124c342815d90ca30b6732e60a0d3046366c259224e91d033e6d14721092217733cb23df33f7361d02ef3c4528dc3c4d03e4171726f80fe738671083332e1acf10e21c71155f33062583110e1a8212d724492b981f3b34ae1b1d39f2333d210b036c306a2c3c19b41b7423bf07652a4900f530b437b9308008d8262e22da380d2e5533402dd90c97117f2d8837cb11d3128a2f7f25cf1d4823aa19c7032c3c212d9f176c34c929da24602a1d0829397d180f11f8081c362604960f2f07cc2a7e05e9205c39e400232ae33380178d2237157415b22ca42039379f10b625fd26c71a3c2ab234033bcf236505a639b514c7032b3084069c0015245c23ef2838153e100815101397121d266612f30a42084c310e206038fb081d38370e572b5f22d312ff011423ef097a008021ab1584094e259b04ff14230cc60eb00c3714cf37e101ec27d00059180225dd352334a50ad82a1e3e2037a822b1290539bd31403e9d21cc1d0e31fa16b63d6f33a911703366247a28b8327003330fde0849004a06cd0b3b27eb2853251c38053b82159921a62bab2ecb0b1e07410d223ba0066b17dc2c6516071a4b02152a4d1a5d38e8178132db1c940948175f33c0153a18432725153624b3089209f81c3b13472015351319d20f9c1d5605b908f52a6f24671a6e33a634831e090ee20f761886307c17f120ef03e70306266c3c632877089725e112b627261558218802e31ba50fc620b31a101b4321f534a731a40c3828c91f4f311d1c2d1871352e38472da610be12c52e522f6b008c16b31d4625b126322a651fb22ef82bdd0979264e37f4097c1aa62e5e3014046515e0030209d312732c2d1de40fdc098803a906c71fb40c0100e60b0322e01067166219a7122c395b3ccf283f187926bd11da202a061a2e89294732cc3234327333a629e2146006071ffb2cc501fc3b0837761b2f063428453986320f39e838cd20260eca198812c530fd37cd270426be3c71103e390f2b6b16af2f932f4d26121b6f14bf27362df43658024120cb09123506242530e035763e6a1ed91297002c083e26810d6f12271aee14e8244e39892b4f28e937ff1e32037e093b0b0002f60f57391c0c24177237f72c83184e3a4725300fdf178b3c581d7a334f31dc031d38d808ad14f6220d248633cb037004ed29cf04513e1124922207221702bf1a301034315806dd39a2282a20e9291b1d7808f1325815a62a462fe826b50a081f922ba42f753347293710b20de90664372e02dc0d881c031a9238d038c331ca0a1b0a5a347b16393ad923ea1b050b5c2c14260c043a352c135d11211baf2f173aa22bf402e2312f245d156915a40aa903f82d37262b2f4e3c6f3b080cdb1c5a3bc1337a34e907e21bdc3c832cef25463dec0ded38f408eb1bbe3de4194a03b60af91c971df511e319280ea329fd3cde2d0930b400631b9617ea2f852ad21d0e23aa10423728107b364b1b1b1b7804d82672390f05f80ad4179a2a282e3e1acf3b582c663ab004791c581a8318e119ba2837341c0af61d3d2f8024dc34c9029e350f09b6069f2c7d293018f8137f1c2e30e3384521a5302d3e2300ff0da235ad157c25ac1bf30276202b1f2b16922e0502a30afd27481a633a5e3c4606bc12a4029b209e17c601531137245619a838150d4510b72d0d3af400c82c8d3047106a3e0026c20666089b3de507c812ad10b838af2b872b161d8a16bb2cb124c716eb1ce124eb10c8184c1c74263607f3062805042ecc17cd0db118953dc615ad274032870703159237762bbd2eb5361406d104b63309051427f10eae0b9611a23eb5395331c232d20f741ed80fc42bb80fec1cd715b7081b1dab0a6f06930c221a0b33aa382519dd2d640600220121dd3ad024933e43165928da0ccc16873b0c0470345131ec1292282828ff357a25df37492c4c2b221894332d36f8008736691b5e39981c6908f12ee50bcc3ca01eb811b30c5d2e1c0b73358730b31a8b3668125b3a8b20f812493e5b0cb83dcd3d3922d3355a2e601d4c325e2b19086f30e70c0a358f32060a8a3499386d1023358120e722c10c09306904e42e9c3857125d1a3a2b2e33623d3825dd2480173f02941f7d23913b6f214009cc284435ef291a2c3e280c21e220dd0a263cb40df8115d3898223c0d31353228931adf0f511353140c3da52abb3630399634963c4e02b60ccd354c350833690ec63048
private def sp1277_f1231 : Nat := unpackTree pSplits11 kSplits11 0x1e393a5930b2302c234730cb131a05b729fb1c7d1d690230264c3179073c36a403c63a35073523872f710aa316e130483d010b8d09972d08144905fe17040fc032bf2f303ca225d123cc04101eec1d060f7b2ca53b7227af358229d31ae901113e3714bf00ca1769117f0e42119235e509a6161b123b08bd375b367d209039ae013b33060aaf2726126614aa2d0324d327582ffd037210e0288c0edb22fd09f302cf30bc1f812fa522972e5114f435071ac830d5191c358f159208de303f040c1407231216352d7b3b871c7a2d1216de34e0336930e409ac1e981cf21afb340230382cbb085913fe2392150e3cfd2048295f3be40911039f12d005ec0ad5081810ec126f30d02cad1dda16ee3e6533ef3e2738851b553d060c931f7019550249189e3e551a9304b519e73d1b3de110da23200a1503bd3d5f1aae33772c880854344b36f4138e21211fb2261411f3038a0f912908072433ae144c195503d830a6374014411bec354b34d2330408bf04662ca71d8d0650232c283005ae34d716f136c8289c35ce15ff20263a1b1d01229f12a43bd728be068125f22389172c3e100fed12f9238802083e4b00742bcd355b20940c3f01d903c4042a34681ce209452d0a079f077318ff196909d02d3214a0379f35291330075f2ce338651bba11d70f891e4b2a3e0a55261c03d01bb32263143409722250090f008303f309be340b2f8c319226411012035135431cf52de40fdc2d5303a6354626873a3207191166258335af13f12ab72a052c53357828862ced00a0077e375518e522b1368c37fa3744381d03cb0b9a14df1507230c3e7e2f0319f23a822f98143e0c98070205f422682ae50cd13b4716e8297816b910431d9c2e7b02810ebb22c237782b3b0e74334f362b18e9303d07b53c5c020d1def14a40d55293900142ac91db61144089c329722ee03581f00347012852c311c0620d505ce046e14232bca1a530a2b2cad15c12dad226d282e0093129605a02c782d5d20dd07bd02ef0ffe34fd3b750cf1349f390e204e1eb2358b03500aa326e23bc32d4217df0f1f0fcc23b6307e29e31d7615ef260a030c1843216e2fb3313b039b1f160a2d16f20e4e27001d6803e81ac909fb399c26982c24366d334902d3211605d8089d382635d42da32c063313240e19951c93390f100d1c9503dd32490bac2a1d07ae2b0e0a56092d24c6139f1478133b30c0214f27ac313b23180d7529ff228d390d043d339232642d2a259338af1d87198c3b78196f17da0e3d0eeb12ba3d4f244711031433023a2956155b0ff007d22599223f09e12d3131c6359915361a4d2edb3e472c0030ce2f2707b91f5b3014035735153e983cf41e71233720a93959089613de3c9b2b413ded3e65050517b51dc91ad407c927fb129037ed1df304d53c2b1d42329e19e8111b11820a9b390f3d432a79240f007b1f0e169d015f3557127b0e1e253a13f40fb527a60bcf040800d22bfa26c22fa3274415b62cda1e920a783472343a1e4f1e37045e12cc132325852d373db81d9729f73a332233173a294e0b001b7c30a43d2618f8331e36073150211301cf1e9013e926b3256139953232014911ae217f29be08350a3c0fa70535104a0e033d372b830de4097722a83e1402bc07a30c05226527f80195022320aa018108f01daf30da2f9301672d4c02511bcc1cb32f4e1d4501a5084b2c96145907ad2da5241c35700a632fa026d02e36335c2349027a126728490c8e16a5095c051d08ce326714b20b69378b006d0e5214300f2a22f727073baf10562ef41aa5325b084415fc0002037616c236e6281620d30fb3064832cf1e50095535ff02c235122b550e8304ad093d29112bf630893dae19db096b1d41342506db3e0305f309302ce208b509942b7626a51d85236c0dc6335a06633d19376307ee3c5d35f724d21d9b2512145536b032a806b12b3d30533150180b3ac722de174e06d411c734d92294359d23f301fe31820e8634e12b6d0bc2184f3cf8081012e315a913ff17e00ca02542383921e902ff066839b22baa2d4c3b763e06104c1d9a3c572b0d213726fe305a3b0832be249c3c6712322312105b0b711bf311f0033919e92c5c11dd226218ed298a12cb262a16c33aef1ac227f706273aa436e800521c0e023c1812319b13d810e2391d2da02f523b05090e0b8309d51c1518ea0d792f5c0335110f3089312c01272bd608491a85313825ad210b27540e02033b179c073634722cf43bd3312c17572ff60bc51bbe324b27e60d4124c80e0e2646170a170013e3250634703eb10927293d0fa022e90d992c1103a60d3a042333a237851169370a36f2163a28d21b140f2001b934d60c6305073986005f26d505d03cc704f83ce0247e07b13691023a1f6225d93d0c0ee000e527971ad727ef08f024dc07703e25075119c22796075312da06022ac304772c690a95233f04111cc40c46232d2c0828d034df3e2c04a50719314c1b1b3d3a1ad02afa33780e8e1bbb0e7c159b1ce41f683196234a22700f151bbf01c437361be52b2402ef2c693de3304c33980e91097032162d7733cd232101810f210b26348405bd23fa21370d291cf00f7326c92871372c005519012b0630e200ca1dc43022089d0405264d08c12ae818ad36cb134f323c3ea724ca04230cdd2a301e7d3bc926ce3261019306ed17e91b3b0ecc25670f210ff12a820d6c0ad61a112cf11dbd2d7932ec3b833d862f802d96271a3c4402873e02062a375b03fd0f6439d801dd2ebb002b2c591b122651098e2db30ed4298e3a2236970cbe34a70a92379017b02df230d1355d26620308204c14fe2b272d8634180e37281a08d31db61eb0153c226904aa26871247057629d6347835a5171911031bb1210737bc3d673d0205240f0f1f642c3e06640be70a463079371d203e36a3294c3aba08f92a2a1b973753229f1fa817032c9e10bd16293aa70df41998314f3dd92f8c2fb633ef20f5164316f527a90cde16f936252f1c178f2d5d18b50e5b167023692f5d003a2be30ee00f801a0005f9360628e42bf80c391716066914ae00082928368a22872b572eba0cd704110b1317e6355a167600f226c62b2b00d713383800329d25ae0be4158a241105211afe1f27053f2831214b09613a933b3f166b31db3c732ce2072f2f6b0b763246390f037133933e8b183b399411df1c390fb60d1c072d192411f3316a04b402b530e219df09661fce17b01ab63d10113b12802b5602db085f10181c2817d411fe0c8b3a9514ba0d96333b2e2a216b2218147f03981266261f33f820490998344f22da293b294514ee101325952863393b30d93938116409390d97338325f1213105bd13321b2111701cf61d3f3a32041a10691927138f3627104f34c2383910f438043cf239090cd5373d0a971fa1184132d0026330cd26b80266250d11100a1a19a822fc18960a9b083c35ef37f2389717fa2a9f05f712e22e2331332a9429a7081d21c93d4908642df7142f3cff02b32a3336bf38a135bc31fa21af31fd335e1ee636800ed73a0b0136006711f92c9433b3363f2f7c34fc3d0a0a150996
private def sp1277_Q1 : Nat := unpackTree pSplits11 kSplits11 0x78a3d4b10700fac167010ae2ff7074c25fc17f73e430887105a170d3d4d3281177333c834fe0bb63d8a14ea2fb303de3717029e3b9e11b214c72fe32cdb295e08be24cf0d82325d35ab068f395909fa2c03255e39b10cb21c5c2ab9308a1cf90cff3b500a7c115618771efe2cd527013106016609bb17600ac52733248008502a6b021e0f0325dc15fe1f03045222642f8f056d33f728660501258711e924d539762c790f410e8905790de92e121e7e30623b8921ed0f9a3cfd265e04d4276b2fea117f2dc527932f701ccd22d9387d142a258328ba1663318e08ec0a312f4a1fbf0ea811f112ab372e3550283f353617961d5d27b20d020082297f39280a001692053508ae0b1c2ab438f319193b5c026904922ee8311f206632841c85284f0b6115193e143de4340018fe212907f0331415c71eca2db0000d26ba330b27e92299346302f23e9100ea3a9a25ea379d3e930bce32ae0f42398b2dd5090601bc0213342a0f18024b372d1e54169004c410fa3e6e16ed2f153a9e23c2313d1aa804011c3e27b71db02f303971233b07d322472a710277028505c2149802bb3c1908600f5b2cc33318001e11170a080b0a08ba0bd317b439702bbf1f1125f5239b30812bd31d481764219519ce0748107611961d1200b217a528820cf9028c0e2018630bf51f381c571f8a2d353e9300da314a1f2f1de00e840db802572482266f21b90cc019b1221d10a020f81db101c522d0025d30f72e1f383335ad23b52efd1c332bdf33862e253d5407330ca933da21211b7021a01344195b325e03d91eb816b718ed3d2329b11a9b05dc094527ca2c4c3682096712c732aa13f13603037803c7060e38ae34bd32e706cd24f11b673183340a15bd2b5b1ffe2fd01b610e52110526ec219c103018a61b0b121217db32c804700f872d50364d18cf2d7e2a670de8304a05fb0d752e3f2c941b1a27602e092a4b0c5839ff26d407c414090f672a6d3b2239490df9366b2b6c264d31c81365369d234c1a371c592e73275030390ecb22bc1dc41cfc30e3284133e4265701bf198b0bb700e211d1284806210cfc31d33a350d713e651d5c02ee0a9306a83b840a653863000434aa1ac61e3e245d33141fb837e230793d8d1ed8052c0ecb18e03cf41f322ab8108b1dc010231e1e2f2f3d0f0ca20a9d2a1537021f1d38dc0d0805c42cf7012232433ad10dc6318b2af2068515db2e7916301ad23e6131a3110429971b511b1e2bfe24571b7e0a5c32910a610beb170f0cca215b2a64068009c6150734e9361012ce3232318f193c0fc100ff201437e1006129e81ea8340d04002d3d1df60a0b3c762caf10b52e021fc1382b12d41c460f1a0cd620ff242b0ade340f0e980f3606c225792f252cd3121912c32c590e2b34ad0791148d0b6430862cc335b704f2125e1c1832a100d902423c681986224835df191d2c811c61395a3a5104ef17fc07161c4a0a512493144b3e1328371a14180f043e048c1cf3110625891dea3bf316df3355000b178c0e2e09fa16050f000c1211470ccd033015ab161a35a018e30ff2149c262a0baf191716eb17b51d1b3b7a162315fe399420c43b6214752f0a190b0f6c08b913c233d53c881a0f05960c4433a0063e0e412fad3907204a20f129f61212281e2ae8391931ad168f077d380b2d6b35a30079125c2ebe1dbd31c81f230cbb1ee027701aa8166030d136d03808169435623c710f7403b514162b3d291d04280bb001ba2cda05e33940241e30870b491e521e2019d32f093dab210a38a0251519130331033509021b8e339722633ead23f1054139c029961c41281e10c0349c382a01c71dc82cc5230f2e592c8b1f1f3bdf330712730115098039ec3d9407e638e43934015d340503cc02c8210133412d9c11d715ea0cdd2ad80eb630562d32367f12fe07582de22443186a29f82cfd243938bf11e9029f33272f9432452478237a2b23024c341d2d0734ab31562d1800621b53065328c83e313ae5339e0d661a9a3540264c18ca2db7272715943169229717db197c38eb1a7c17871e30275c114414632ae43e2916fb3c31318d32cf31c011ae18e4351d39e126c809b21e792d3328c223a737ef03dd0a8b02cf1fbd32cd1c3a0e0704860e7b36b02d6a0db309e52fed3a4b0ce307cc0ccc04f50fe2253b169c2e88148c21f337c136e71d2a134b03730ac02a11378610fd1c540f48155829d72af909fd1165033507973a7913e238ba34030d3b054c0e51365c27cc3a212338266111d41bad01af1b500bd72ad533a21f2406c4242f1d3620fa062c3a131b84069c33912e430e171be61aee080012f822480d633b4837612e26285132942ece142a29c106c31c6d16a6163003032f8332353a331bbb353d2a652ba812e702cc116122570cd6088309f732ce2e151675312c21452e2f1aad0f4b197c208d037b2534384b2db624611e94245c168d1322098318c90c8c2b7c07e634e902b42d79258d1b5f1b381230215d31920ed43647048a11da1bc6172c34632933237b16ce106f03d7187112a20ed522db17ad019f0af80f5c1cf504203102337c000d268f143d2ef13a9324b02a01341f38ed3d8c0e911f4f399d1b591fcc358f169b19902310089a13c22541092138a63a2f122301fa300b21d202970d8227200ffd122b31cc0cf63adc3d3e004e38660d9f26c10e0515d33a8b0f861acc1cd837bd23923d722a84034537ab37e02f9430f9393a11fc2a0c059312700da3283011e02f6a2cb6181229db0a700dcc178a38c0170c3b77167b377832bf00833077029e310c373323a1293c057f267f16600c5e28293a983a6c2e11009f21d1144729a912a62be1115f33a9248d3e9735f9157f1a9c35650a19091f288b071c33e21d6b0efb37402703303106b311b923220c400d4017d80ec9192523df29092e7d036033d92d3226e127ed169933452fed14d20b53039936bb0f103c1a0563342b01f239a53ab2172c346307dc0e7f0a7c295a276022812ef30ff90b192f9c0a0c1a053cdc39ed05fd104d0bd6351a3a7030851d57138d378b00000e281d462875049b202336d41f2a30c917fc1b30344d0c3f21173b6d1c0f093d0ec200cc112b05fc162316ea174335e60ee518a301500b2e22601c7222e3029a159d2f2a0baf2625073428cb07813ae6164c042a329f217b343a190c27f52b1417530ec805143df5374808a7012833260aec20712a47396337a3162a3db119d933af1d742b1702e42fda2b710bb13a0d071807f0301d36ad069e1490094121700b501eb5290f10eb1a5a09f2053037b939081a90001b12020e1600d90e363c891e771c0c08de37ed19031f2314813b69047d0c221f4a02101e863c513e0c2d593a263a7d2bfe22c527f416f40479348a39ce0b0e279f1dee1fcc147a2e3516e607132d4b22e8339903e603a62dbd13de3b8e3d370e3c0be42a70118c2194
private def sp1277_Q2 : Nat := unpackTree pSplits11 kSplits11 0x1e39322723e22e44009c0d5a19252d993ba6028f0ebf3b050bcd04431fc4195202191f633428328429c306e914f3397739aa13a61c6e3d5939d92eb31c6722900a2d3b9e396a0ab415d7080331e23d502219338a0f853dfd19d73a6d

private theorem sp1277_step_1 : kronPowLoop8 sp1277_bp 16057 sp8 14 16057 KBase 1 = sp1277_f1 := by rfl
private theorem sp1277_step_2 : kronComp8 sp1277_bp 16057 sp8 5 6 sp1277_f1 sp1277_f1 = sp1277_f2 := by rfl
private theorem sp1277_step_4 : kronComp8 sp1277_bp 16057 sp8 5 6 sp1277_f2 sp1277_f2 = sp1277_f4 := by rfl
private theorem sp1277_step_5 : kronPowLoop8 sp1277_bp 16057 sp8 14 16057 sp1277_f4 1 = sp1277_f5 := by rfl
private theorem sp1277_step_10 : kronComp8 sp1277_bp 16057 sp8 5 6 sp1277_f5 sp1277_f5 = sp1277_f10 := by rfl
private theorem sp1277_step_20 : kronComp8 sp1277_bp 16057 sp8 5 6 sp1277_f10 sp1277_f10 = sp1277_f20 := by rfl
private theorem sp1277_step_21 : kronPowLoop8 sp1277_bp 16057 sp8 14 16057 sp1277_f20 1 = sp1277_f21 := by rfl
private theorem sp1277_step_42 : kronComp8 sp1277_bp 16057 sp8 5 6 sp1277_f21 sp1277_f21 = sp1277_f42 := by rfl
private theorem sp1277_step_43 : kronPowLoop8 sp1277_bp 16057 sp8 14 16057 sp1277_f42 1 = sp1277_f43 := by rfl
private theorem sp1277_step_8 : kronComp8 sp1277_bp 16057 sp8 5 6 sp1277_f4 sp1277_f4 = sp1277_f8 := by rfl
private theorem sp1277_step_9 : kronPowLoop8 sp1277_bp 16057 sp8 14 16057 sp1277_f8 1 = sp1277_f9 := by rfl
private theorem sp1277_step_18 : kronComp8 sp1277_bp 16057 sp8 5 6 sp1277_f9 sp1277_f9 = sp1277_f18 := by rfl
private theorem sp1277_step_19 : kronPowLoop8 sp1277_bp 16057 sp8 14 16057 sp1277_f18 1 = sp1277_f19 := by rfl
private theorem sp1277_step_38 : kronComp8 sp1277_bp 16057 sp8 5 6 sp1277_f19 sp1277_f19 = sp1277_f38 := by rfl
private theorem sp1277_step_76 : kronComp8 sp1277_bp 16057 sp8 5 6 sp1277_f38 sp1277_f38 = sp1277_f76 := by rfl
private theorem sp1277_step_152 : kronComp8 sp1277_bp 16057 sp8 5 6 sp1277_f76 sp1277_f76 = sp1277_f152 := by rfl
private theorem sp1277_step_153 : kronPowLoop8 sp1277_bp 16057 sp8 14 16057 sp1277_f152 1 = sp1277_f153 := by rfl
private theorem sp1277_step_306 : kronComp8 sp1277_bp 16057 sp8 5 6 sp1277_f153 sp1277_f153 = sp1277_f306 := by rfl
private theorem sp1277_step_307 : kronPowLoop8 sp1277_bp 16057 sp8 14 16057 sp1277_f306 1 = sp1277_f307 := by rfl
private theorem sp1277_step_614 : kronComp8 sp1277_bp 16057 sp8 5 6 sp1277_f307 sp1277_f307 = sp1277_f614 := by rfl
private theorem sp1277_step_615 : kronPowLoop8 sp1277_bp 16057 sp8 14 16057 sp1277_f614 1 = sp1277_f615 := by rfl
private theorem sp1277_step_1230 : kronComp8 sp1277_bp 16057 sp8 5 6 sp1277_f615 sp1277_f615 = sp1277_f1230 := by rfl
private theorem sp1277_step_1231 : kronPowLoop8 sp1277_bp 16057 sp8 14 16057 sp1277_f1230 1 = sp1277_f1231 := by rfl
private theorem sp1277_g2_mod : modLimbs8 16057 sp8 sp1277_g2 = sp1277_g2 := by rfl
private theorem sp1277_g2_top : sp1277_g2 / fastPow KBase 2 = 1 := by rfl
private theorem sp1277_o0_mod : modLimbs8 16057 sp8 sp1277_o0 = sp1277_o0 := by rfl
private theorem sp1277_o0_top : sp1277_o0 / fastPow KBase 1 = 1 := by rfl
private theorem sp1277_o1_mod : modLimbs8 16057 sp8 sp1277_o1 = sp1277_o1 := by rfl
private theorem sp1277_o1_top : sp1277_o1 / fastPow KBase 43 = 1 := by rfl
private theorem sp1277_o2_mod : modLimbs8 16057 sp8 sp1277_o2 = sp1277_o2 := by rfl
private theorem sp1277_o2_top : sp1277_o2 / fastPow KBase 1231 = 1 := by rfl
private theorem sp1277_mul_01 : modLimbs8 16057 sp8 (sp1277_o0 * sp1277_o1) = sp1277_p01 := by rfl
private theorem sp1277_mul_012 : modLimbs8 16057 sp8 (sp1277_p01 * sp1277_g2) = sp1277_p012 := by rfl
private theorem sp1277_mul_full : modLimbs8 16057 sp8 (sp1277_p012 * sp1277_o2) = trinomKron 1277 16057 := by rfl
private theorem sp1277_mul_g2o0 : modLimbs8 16057 sp8 (sp1277_g2 * sp1277_o0) = sp1277_g2o0 := by rfl
private theorem sp1277_mul_co1 : modLimbs8 16057 sp8 (sp1277_g2o0 * sp1277_o2) = sp1277_co1 := by rfl
private theorem sp1277_mul_o1_co1 : modLimbs8 16057 sp8 (sp1277_o1 * sp1277_co1) = trinomKron 1277 16057 := by rfl
private theorem sp1277_Q1_mod : modLimbs8 16057 sp8 sp1277_Q1 = sp1277_Q1 := by rfl
private theorem sp1277_Q1_div0 : sp1277_Q1 / fastPow KBase 1234 = 0 := by rfl
private theorem sp1277_div1 : modLimbs8 16057 sp8 (sp1277_Q1 * sp1277_o1 + KBase) = sp1277_f43 := by rfl
private theorem sp1277_Q2_mod : modLimbs8 16057 sp8 sp1277_Q2 = sp1277_Q2 := by rfl
private theorem sp1277_Q2_div0 : sp1277_Q2 / fastPow KBase 46 = 0 := by rfl
private theorem sp1277_div2 : modLimbs8 16057 sp8 (sp1277_Q2 * sp1277_o2 + KBase) = sp1277_f1231 := by rfl
private theorem sp1277_roots_ck1 : checkTrinomRootsExcept 1277 16057 15839 14 0 8028 = true := by rfl
private theorem sp1277_roots_ck2 : checkTrinomRootsExcept 1277 16057 15839 14 8028 8029 = true := by rfl
private theorem sp1277_g2_ne_r : (kronEvalTree 16057 kSplits11 (buildModPowChain 16057 11 15839 []) sp1277_g2 == 0) = false := by rfl
private theorem sp1277_o1_ne_r : (kronEvalTree 16057 kSplits11 (buildModPowChain 16057 11 15839 []) sp1277_o1 == 0) = false := by rfl
private theorem sp1277_o2_ne_r : (kronEvalTree 16057 kSplits11 (buildModPowChain 16057 11 15839 []) sp1277_o2 == 0) = false := by rfl

private theorem sp1277_frob_valid (hell : IsPrimeNat 16057) : FrobValid 1277 16057 43 sp1277_f43 ∧ FrobValid 1277 16057 1231 sp1277_f1231 := by
  have hv : ValidKronParams 1277 16057 8 := ⟨by decide, by decide, by decide, by decide⟩
  have hsp : IsSplitChain KBase8 8 sp8 := buildSplitPows_chain KBase8 8
  have hbp : sp1277_bp = KBase ^ 1277 := @fastPow_eq KBase 1277 (by decide)
  have hq14 : 16057 < 2 ^ 14 := by decide
  have hkb5 : 5 ≤ 5 := by decide
  have hdeg : 1277 ≤ 2 ^ (5 + 6) := by decide
  have hf1 := frobValid_base_fast hbp hv hsp hq14 sp1277_step_1
  have hf2 := frobValid_comp_fast hbp hell hv hsp hkb5 hdeg hf1 hf1 sp1277_step_2
  have hf4 := frobValid_comp_fast hbp hell hv hsp hkb5 hdeg hf2 hf2 sp1277_step_4
  have hf5 := frobValid_pow_q_fast hbp hell hv hsp hq14 hf4 sp1277_step_5
  have hf10 := frobValid_comp_fast hbp hell hv hsp hkb5 hdeg hf5 hf5 sp1277_step_10
  have hf20 := frobValid_comp_fast hbp hell hv hsp hkb5 hdeg hf10 hf10 sp1277_step_20
  have hf21 := frobValid_pow_q_fast hbp hell hv hsp hq14 hf20 sp1277_step_21
  have hf42 := frobValid_comp_fast hbp hell hv hsp hkb5 hdeg hf21 hf21 sp1277_step_42
  have hf43 := frobValid_pow_q_fast hbp hell hv hsp hq14 hf42 sp1277_step_43
  have hf8 := frobValid_comp_fast hbp hell hv hsp hkb5 hdeg hf4 hf4 sp1277_step_8
  have hf9 := frobValid_pow_q_fast hbp hell hv hsp hq14 hf8 sp1277_step_9
  have hf18 := frobValid_comp_fast hbp hell hv hsp hkb5 hdeg hf9 hf9 sp1277_step_18
  have hf19 := frobValid_pow_q_fast hbp hell hv hsp hq14 hf18 sp1277_step_19
  have hf38 := frobValid_comp_fast hbp hell hv hsp hkb5 hdeg hf19 hf19 sp1277_step_38
  have hf76 := frobValid_comp_fast hbp hell hv hsp hkb5 hdeg hf38 hf38 sp1277_step_76
  have hf152 := frobValid_comp_fast hbp hell hv hsp hkb5 hdeg hf76 hf76 sp1277_step_152
  have hf153 := frobValid_pow_q_fast hbp hell hv hsp hq14 hf152 sp1277_step_153
  have hf306 := frobValid_comp_fast hbp hell hv hsp hkb5 hdeg hf153 hf153 sp1277_step_306
  have hf307 := frobValid_pow_q_fast hbp hell hv hsp hq14 hf306 sp1277_step_307
  have hf614 := frobValid_comp_fast hbp hell hv hsp hkb5 hdeg hf307 hf307 sp1277_step_614
  have hf615 := frobValid_pow_q_fast hbp hell hv hsp hq14 hf614 sp1277_step_615
  have hf1230 := frobValid_comp_fast hbp hell hv hsp hkb5 hdeg hf615 hf615 sp1277_step_1230
  have hf1231 := frobValid_pow_q_fast hbp hell hv hsp hq14 hf1230 sp1277_step_1231
  exact ⟨hf43, hf1231⟩


/-! ### End-to-End NIST `S_p` Galois Rigidity Theorems -/

/-- **NIST DEDEKIND `S_p` CERTIFICATE 1 — `sntrup653` (`t^653 - t - 1`, `q = 4621`, `ℓ = 2543`):**
    Formally certifies `DedekindOddSplitCertificate` for monic degree-`653` `t^653 - t - 1`:
    - Prime degree `p = 653`, irreducible mod NIST `q = 4621` (and monic-irreducible over `ℤ[t]`).
    - Square-free factorization mod `ℓ = 2543` into four pairwise-distinct irreducibles of degrees
      `[2, 1, 3, 647]` (`∀ P irred, ¬ P² ∣ F mod 2543`), plus `S_653` subgroup closure.
    - By classical Dedekind's theorem and Galois theory (cited externally, not formalized in Lean),
      this implies `Gal(t^653 - t - 1 / ℚ) = S_653`, trivial `Aut(ℚ[t]/(F)/ℚ)`, and zero proper
      intermediate subfields. -/
theorem sntrup653_Sp_galois_certified :
    ∃ g2 o0 o1 o2 : PolyMod,
      DedekindOddSplitCertificate 653 (monicZPoly (ntruPrimeVecZ 653 (by decide))) 4621 2543 g2 [o0, o1, o2] ∧
      pmDeg o0 = 1 ∧ pmDeg o1 = 3 ∧ pmDeg o2 = 647 := by
  have hp : IsPrimeNat 653 := isPrimeNat_of_tree_check (bound := 26) (by decide) (by decide) (by decide) (by rfl)
  have hq : IsPrimeNat 4621 := isPrimeNat_of_tree_check (bound := 68) (by decide) (by decide) (by decide) (by rfl)
  have hell : IsPrimeNat 2543 := isPrimeNat_of_tree_check (bound := 51) (by decide) (by decide) (by decide) (by rfl)
  have h647 : IsPrimeNat 647 := isPrimeNat_of_tree_check (bound := 26) (by decide) (by decide) (by decide) (by rfl)
  have hsp7 : IsSplitChain KBase8 7 sp7 := buildSplitPows_chain KBase8 7
  have hks10 : IsSplitChain KBase 10 kSplits10 := buildSplitPows_chain KBase 10
  have ⟨hg2_bd, hg2_mon, hg2_deg⟩ := kron_monic_deg_of_div_one (by decide) (by decide) (by decide) (by decide) hsp7 sp653_g2_mod sp653_g2_top
  have ⟨ho0_bd, ho0_mon, ho0_deg⟩ := kron_monic_deg_of_div_one (by decide) (by decide) (by decide) (by decide) hsp7 sp653_o0_mod sp653_o0_top
  have ⟨ho1_bd, ho1_mon, ho1_deg⟩ := kron_monic_deg_of_div_one (by decide) (by decide) (by decide) (by decide) hsp7 sp653_o1_mod sp653_o1_top
  have ⟨ho2_bd, ho2_mon, ho2_deg⟩ := kron_monic_deg_of_div_one (by decide) (by decide) (by decide) (by decide) hsp7 sp653_o2_mod sp653_o2_top
  have ⟨hp01_bd, hp01_pm⟩ := kronMulPlain_sound (by decide) (by decide) hsp7 ho0_bd ho1_bd (by decide) (by decide) sp653_mul_01
  have ⟨hp012_bd, hp012_pm⟩ := kronMulPlain_sound (by decide) (by decide) hsp7 hp01_bd hg2_bd (by decide) (by decide) sp653_mul_012
  have ⟨_, hfull_pm⟩ := kronMulPlain_sound (by decide) (by decide) hsp7 hp012_bd ho2_bd (by decide) (by decide) sp653_mul_full
  have ⟨htk_lt, htk_pm⟩ := kronToPM_trinomKron (p := 653) (ell := 2543) (by decide) (by decide) (by decide) (by decide)
  rw [kronToPM_enlarge (by decide) htk_lt, htk_pm, hp012_pm, hp01_pm] at hfull_pm
  have hprod : pmMul 2543 (pmMul 2543 (pmMul 2543 (kronToPM 2543 2 sp653_o0) (kronToPM 2543 4 sp653_o1)) (kronToPM 2543 3 sp653_g2)) (kronToPM 2543 648 sp653_o2) = trinomPM 653 2543 := hfull_pm.symm
  have hother : ∀ a, a < 2543 → a ≠ 2194 → pmEvalNat 2543 (trinomPM 653 2543) a ≠ 0 := fun a ha hne =>
    checkTrinomRootsExcept_sound (by decide) (by decide) sp653_roots_ck a (Nat.zero_le a) ha hne
  have hg2_dvd : pmDvd 2543 (kronToPM 2543 3 sp653_g2) (trinomPM 653 2543) := by
    refine pmDvd_of_mul_eq (by decide) hg2_mon (by rw [hg2_deg]; decide) (B := pmMul 2543 (pmMul 2543 (kronToPM 2543 2 sp653_o0) (kronToPM 2543 4 sp653_o1)) (kronToPM 2543 648 sp653_o2)) ?_
    rw [← hprod, pmMul_comm 2543 (pmMul 2543 (kronToPM 2543 2 sp653_o0) (kronToPM 2543 4 sp653_o1)) (kronToPM 2543 3 sp653_g2), pmMul_assoc 2543 (kronToPM 2543 3 sp653_g2)]
  have ho1_dvd : pmDvd 2543 (kronToPM 2543 4 sp653_o1) (trinomPM 653 2543) := by
    refine pmDvd_of_mul_eq (by decide) ho1_mon (by rw [ho1_deg]; decide) (B := pmMul 2543 (kronToPM 2543 2 sp653_o0) (pmMul 2543 (kronToPM 2543 3 sp653_g2) (kronToPM 2543 648 sp653_o2))) ?_
    rw [← hprod, pmMul_comm 2543 (kronToPM 2543 2 sp653_o0) (kronToPM 2543 4 sp653_o1), pmMul_assoc, pmMul_assoc]
  have ho2_dvd : pmDvd 2543 (kronToPM 2543 648 sp653_o2) (trinomPM 653 2543) :=
    pmDvd_of_mul_eq (by decide) ho2_mon (by rw [ho2_deg]; decide) (by rw [pmMul_comm]; exact hprod)
  have hg2_nr : ∀ a, a < 2543 → pmEvalNat 2543 (kronToPM 2543 3 sp653_g2) a ≠ 0 :=
    no_root_of_dvd_except (by decide) hg2_mon (by rw [hg2_deg]; decide) hg2_dvd hother
      (kronEvalTree_ne_zero (by decide) hks10 (by decide) hg2_bd.1 sp653_g2_ne_r)
  have ho1_nr : ∀ a, a < 2543 → pmEvalNat 2543 (kronToPM 2543 4 sp653_o1) a ≠ 0 :=
    no_root_of_dvd_except (by decide) ho1_mon (by rw [ho1_deg]; decide) ho1_dvd hother
      (kronEvalTree_ne_zero (by decide) hks10 (by decide) ho1_bd.1 sp653_o1_ne_r)
  have ho2_ne_r := kronEvalTree_ne_zero (by decide) hks10 (by decide) ho2_bd.1 sp653_o2_ne_r
  have ho2_nr : ∀ a, a < 2543 → pmEvalNat 2543 (kronToPM 2543 648 sp653_o2) a ≠ 0 :=
    no_root_of_dvd_except (by decide) ho2_mon (by rw [ho2_deg]; decide) ho2_dvd hother ho2_ne_r
  have hf647 := sp653_frob_valid hell
  have hQ2_bd := kron_bounded_of_div_zero (by decide) (by decide) (by decide) (by decide) hsp7 sp653_Q2_mod sp653_Q2_div0
  have hdiv2 := kronAddKBase_mul_sound (by decide) (by decide) hsp7 hQ2_bd ho2_bd (by decide) (by decide) (by decide) (by decide) hf647.1.1 sp653_div2
  have hg2_irred : fpIsIrred 2543 (kronToPM 2543 3 sp653_g2) := fpIsIrred_deg2_of_no_root hell hg2_mon hg2_deg hg2_nr
  have ho0_irred : fpIsIrred 2543 (kronToPM 2543 2 sp653_o0) := fpIsIrred_deg1 hell ho0_mon ho0_deg
  have ho1_irred : fpIsIrred 2543 (kronToPM 2543 4 sp653_o1) := fpIsIrred_deg3_of_no_root hell ho1_mon ho1_deg ho1_nr
  have ho2_irred : fpIsIrred 2543 (kronToPM 2543 648 sp653_o2) :=
    fpIsIrred_factor_of_trinom_frob (by decide) hell h647 ho2_mon ho2_deg ho2_dvd ho2_nr hf647 hdiv2
  refine ⟨kronToPM 2543 3 sp653_g2, kronToPM 2543 2 sp653_o0, kronToPM 2543 4 sp653_o1, kronToPM 2543 648 sp653_o2, ?_, ho0_deg, ho1_deg, ho2_deg⟩
  exact build_four_factor_dedekind_cert hp (by decide) hq hell sntrup653_irred_certified.1 hprod
    hg2_irred hg2_deg ho0_irred (by rw [ho0_deg]) ho1_irred (by rw [ho1_deg]) ho2_irred (by rw [ho2_deg])
    (by rw [ho0_deg, ho1_deg, ho2_deg])
    (by rw [hg2_deg, ho0_deg]; decide) (by rw [hg2_deg, ho1_deg]; decide) (by rw [hg2_deg, ho2_deg]; decide)
    (by rw [ho0_deg, ho1_deg]; decide) (by rw [ho0_deg, ho2_deg]; decide) (by rw [ho1_deg, ho2_deg]; decide)

/-- **NIST DEDEKIND `S_p` CERTIFICATE 2 — `sntrup761` (`t^761 - t - 1`, `q = 4591`, `ℓ = 3607`, OpenSSH 9.0–9.9 Default):**
    Formally certifies `DedekindOddSplitCertificate` for monic degree-`761` `t^761 - t - 1`:
    - Prime degree `p = 761`, irreducible mod NIST `q = 4591` (and monic-irreducible over `ℤ[t]`).
    - Square-free factorization mod `ℓ = 3607` into four pairwise-distinct irreducibles of degrees
      `[2, 1, 7, 751]` (`∀ P irred, ¬ P² ∣ F mod 3607`), plus `S_761` subgroup closure.
    - By classical Dedekind's theorem and Galois theory (cited externally), this implies
      `Gal(t^761 - t - 1 / ℚ) = S_761`. -/
theorem sntrup761_Sp_galois_certified :
    ∃ g2 o0 o1 o2 : PolyMod,
      DedekindOddSplitCertificate 761 (monicZPoly (ntruPrimeVecZ 761 (by decide))) 4591 3607 g2 [o0, o1, o2] ∧
      pmDeg o0 = 1 ∧ pmDeg o1 = 7 ∧ pmDeg o2 = 751 := by
  have hp : IsPrimeNat 761 := isPrimeNat_of_tree_check (bound := 28) (by decide) (by decide) (by decide) (by rfl)
  have hq : IsPrimeNat 4591 := isPrimeNat_of_tree_check (bound := 68) (by decide) (by decide) (by decide) (by rfl)
  have hell : IsPrimeNat 3607 := isPrimeNat_of_tree_check (bound := 61) (by decide) (by decide) (by decide) (by rfl)
  have h7 : IsPrimeNat 7 := isPrimeNat_of_check (p := 7) (bound := 3) (by decide)
  have h751 : IsPrimeNat 751 := isPrimeNat_of_tree_check (bound := 28) (by decide) (by decide) (by decide) (by rfl)
  have hsp7 : IsSplitChain KBase8 7 sp7 := buildSplitPows_chain KBase8 7
  have hks10 : IsSplitChain KBase 10 kSplits10 := buildSplitPows_chain KBase 10
  have ⟨hg2_bd, hg2_mon, hg2_deg⟩ := kron_monic_deg_of_div_one (by decide) (by decide) (by decide) (by decide) hsp7 sp761_g2_mod sp761_g2_top
  have ⟨ho0_bd, ho0_mon, ho0_deg⟩ := kron_monic_deg_of_div_one (by decide) (by decide) (by decide) (by decide) hsp7 sp761_o0_mod sp761_o0_top
  have ⟨ho1_bd, ho1_mon, ho1_deg⟩ := kron_monic_deg_of_div_one (by decide) (by decide) (by decide) (by decide) hsp7 sp761_o1_mod sp761_o1_top
  have ⟨ho2_bd, ho2_mon, ho2_deg⟩ := kron_monic_deg_of_div_one (by decide) (by decide) (by decide) (by decide) hsp7 sp761_o2_mod sp761_o2_top
  have ⟨hp01_bd, hp01_pm⟩ := kronMulPlain_sound (by decide) (by decide) hsp7 ho0_bd ho1_bd (by decide) (by decide) sp761_mul_01
  have ⟨hp012_bd, hp012_pm⟩ := kronMulPlain_sound (by decide) (by decide) hsp7 hp01_bd hg2_bd (by decide) (by decide) sp761_mul_012
  have ⟨_, hfull_pm⟩ := kronMulPlain_sound (by decide) (by decide) hsp7 hp012_bd ho2_bd (by decide) (by decide) sp761_mul_full
  have ⟨htk_lt, htk_pm⟩ := kronToPM_trinomKron (p := 761) (ell := 3607) (by decide) (by decide) (by decide) (by decide)
  rw [kronToPM_enlarge (by decide) htk_lt, htk_pm, hp012_pm, hp01_pm] at hfull_pm
  have hprod : pmMul 3607 (pmMul 3607 (pmMul 3607 (kronToPM 3607 2 sp761_o0) (kronToPM 3607 8 sp761_o1)) (kronToPM 3607 3 sp761_g2)) (kronToPM 3607 752 sp761_o2) = trinomPM 761 3607 := hfull_pm.symm
  have hother : ∀ a, a < 3607 → a ≠ 734 → pmEvalNat 3607 (trinomPM 761 3607) a ≠ 0 := fun a ha hne =>
    checkTrinomRootsExcept_sound (by decide) (by decide) sp761_roots_ck a (Nat.zero_le a) ha hne
  have hg2_dvd : pmDvd 3607 (kronToPM 3607 3 sp761_g2) (trinomPM 761 3607) := by
    refine pmDvd_of_mul_eq (by decide) hg2_mon (by rw [hg2_deg]; decide) (B := pmMul 3607 (pmMul 3607 (kronToPM 3607 2 sp761_o0) (kronToPM 3607 8 sp761_o1)) (kronToPM 3607 752 sp761_o2)) ?_
    rw [← hprod, pmMul_comm 3607 (pmMul 3607 (kronToPM 3607 2 sp761_o0) (kronToPM 3607 8 sp761_o1)) (kronToPM 3607 3 sp761_g2), pmMul_assoc 3607 (kronToPM 3607 3 sp761_g2)]
  have ho1_dvd : pmDvd 3607 (kronToPM 3607 8 sp761_o1) (trinomPM 761 3607) := by
    refine pmDvd_of_mul_eq (by decide) ho1_mon (by rw [ho1_deg]; decide) (B := pmMul 3607 (kronToPM 3607 2 sp761_o0) (pmMul 3607 (kronToPM 3607 3 sp761_g2) (kronToPM 3607 752 sp761_o2))) ?_
    rw [← hprod, pmMul_comm 3607 (kronToPM 3607 2 sp761_o0) (kronToPM 3607 8 sp761_o1), pmMul_assoc, pmMul_assoc]
  have ho2_dvd : pmDvd 3607 (kronToPM 3607 752 sp761_o2) (trinomPM 761 3607) :=
    pmDvd_of_mul_eq (by decide) ho2_mon (by rw [ho2_deg]; decide) (by rw [pmMul_comm]; exact hprod)
  have hg2_nr : ∀ a, a < 3607 → pmEvalNat 3607 (kronToPM 3607 3 sp761_g2) a ≠ 0 :=
    no_root_of_dvd_except (by decide) hg2_mon (by rw [hg2_deg]; decide) hg2_dvd hother
      (kronEvalTree_ne_zero (by decide) hks10 (by decide) hg2_bd.1 sp761_g2_ne_r)
  have ho1_nr : ∀ a, a < 3607 → pmEvalNat 3607 (kronToPM 3607 8 sp761_o1) a ≠ 0 :=
    no_root_of_dvd_except (by decide) ho1_mon (by rw [ho1_deg]; decide) ho1_dvd hother
      (kronEvalTree_ne_zero (by decide) hks10 (by decide) ho1_bd.1 sp761_o1_ne_r)
  have ho2_ne_r := kronEvalTree_ne_zero (by decide) hks10 (by decide) ho2_bd.1 sp761_o2_ne_r
  have ho2_nr : ∀ a, a < 3607 → pmEvalNat 3607 (kronToPM 3607 752 sp761_o2) a ≠ 0 :=
    no_root_of_dvd_except (by decide) ho2_mon (by rw [ho2_deg]; decide) ho2_dvd hother ho2_ne_r
  have ⟨hf7, hf751⟩ := sp761_frob_valid hell
  have hQ1_bd := kron_bounded_of_div_zero (by decide) (by decide) (by decide) (by decide) hsp7 sp761_Q1_mod sp761_Q1_div0
  have hQ2_bd := kron_bounded_of_div_zero (by decide) (by decide) (by decide) (by decide) hsp7 sp761_Q2_mod sp761_Q2_div0
  have hdiv1 := kronAddKBase_mul_sound (by decide) (by decide) hsp7 hQ1_bd ho1_bd (by decide) (by decide) (by decide) (by decide) hf7.1.1 sp761_div1
  have hdiv2 := kronAddKBase_mul_sound (by decide) (by decide) hsp7 hQ2_bd ho2_bd (by decide) (by decide) (by decide) (by decide) hf751.1.1 sp761_div2
  have hg2_irred : fpIsIrred 3607 (kronToPM 3607 3 sp761_g2) := fpIsIrred_deg2_of_no_root hell hg2_mon hg2_deg hg2_nr
  have ho0_irred : fpIsIrred 3607 (kronToPM 3607 2 sp761_o0) := fpIsIrred_deg1 hell ho0_mon ho0_deg
  have ho1_irred : fpIsIrred 3607 (kronToPM 3607 8 sp761_o1) :=
    fpIsIrred_factor_of_trinom_frob (by decide) hell h7 ho1_mon ho1_deg ho1_dvd ho1_nr hf7 hdiv1
  have ho2_irred : fpIsIrred 3607 (kronToPM 3607 752 sp761_o2) :=
    fpIsIrred_factor_of_trinom_frob (by decide) hell h751 ho2_mon ho2_deg ho2_dvd ho2_nr hf751 hdiv2
  refine ⟨kronToPM 3607 3 sp761_g2, kronToPM 3607 2 sp761_o0, kronToPM 3607 8 sp761_o1, kronToPM 3607 752 sp761_o2, ?_, ho0_deg, ho1_deg, ho2_deg⟩
  exact build_four_factor_dedekind_cert hp (by decide) hq hell sntrup761_irred_certified.1 hprod
    hg2_irred hg2_deg ho0_irred (by rw [ho0_deg]) ho1_irred (by rw [ho1_deg]) ho2_irred (by rw [ho2_deg])
    (by rw [ho0_deg, ho1_deg, ho2_deg])
    (by rw [hg2_deg, ho0_deg]; decide) (by rw [hg2_deg, ho1_deg]; decide) (by rw [hg2_deg, ho2_deg]; decide)
    (by rw [ho0_deg, ho1_deg]; decide) (by rw [ho0_deg, ho2_deg]; decide) (by rw [ho1_deg, ho2_deg]; decide)

/-- **NIST DEDEKIND `S_p` CERTIFICATE 3 — `sntrup857` (`t^857 - t - 1`, `q = 5167`, `ℓ = 5039`):**
    Formally certifies `DedekindOddSplitCertificate` for monic degree-`857` `t^857 - t - 1`:
    - Prime degree `p = 857`, irreducible mod NIST `q = 5167` (and monic-irreducible over `ℤ[t]`).
    - Square-free factorization mod `ℓ = 5039` into four pairwise-distinct irreducibles of degrees
      `[2, 3, 13, 839]` (zero linear roots in `𝔽_5039`, `∀ P irred, ¬ P² ∣ F mod 5039`), plus
      `S_857` subgroup closure.
    - By classical Dedekind's theorem and Galois theory (cited externally), this implies
      `Gal(t^857 - t - 1 / ℚ) = S_857`. -/
theorem sntrup857_Sp_galois_certified :
    ∃ g2 o0 o1 o2 : PolyMod,
      DedekindOddSplitCertificate 857 (monicZPoly (ntruPrimeVecZ 857 (by decide))) 5167 5039 g2 [o0, o1, o2] ∧
      pmDeg o0 = 3 ∧ pmDeg o1 = 13 ∧ pmDeg o2 = 839 := by
  have hp : IsPrimeNat 857 := isPrimeNat_of_tree_check (bound := 30) (by decide) (by decide) (by decide) (by rfl)
  have hq : IsPrimeNat 5167 := isPrimeNat_of_tree_check (bound := 72) (by decide) (by decide) (by decide) (by rfl)
  have hell : IsPrimeNat 5039 := isPrimeNat_of_tree_check (bound := 71) (by decide) (by decide) (by decide) (by rfl)
  have h13 : IsPrimeNat 13 := isPrimeNat_of_check (p := 13) (bound := 4) (by decide)
  have h839 : IsPrimeNat 839 := isPrimeNat_of_tree_check (bound := 29) (by decide) (by decide) (by decide) (by rfl)
  have hsp7 : IsSplitChain KBase8 7 sp7 := buildSplitPows_chain KBase8 7
  have ⟨hg2_bd, hg2_mon, hg2_deg⟩ := kron_monic_deg_of_div_one (by decide) (by decide) (by decide) (by decide) hsp7 sp857_g2_mod sp857_g2_top
  have ⟨ho0_bd, ho0_mon, ho0_deg⟩ := kron_monic_deg_of_div_one (by decide) (by decide) (by decide) (by decide) hsp7 sp857_o0_mod sp857_o0_top
  have ⟨ho1_bd, ho1_mon, ho1_deg⟩ := kron_monic_deg_of_div_one (by decide) (by decide) (by decide) (by decide) hsp7 sp857_o1_mod sp857_o1_top
  have ⟨ho2_bd, ho2_mon, ho2_deg⟩ := kron_monic_deg_of_div_one (by decide) (by decide) (by decide) (by decide) hsp7 sp857_o2_mod sp857_o2_top
  have ⟨hp01_bd, hp01_pm⟩ := kronMulPlain_sound (by decide) (by decide) hsp7 ho0_bd ho1_bd (by decide) (by decide) sp857_mul_01
  have ⟨hp012_bd, hp012_pm⟩ := kronMulPlain_sound (by decide) (by decide) hsp7 hp01_bd hg2_bd (by decide) (by decide) sp857_mul_012
  have ⟨_, hfull_pm⟩ := kronMulPlain_sound (by decide) (by decide) hsp7 hp012_bd ho2_bd (by decide) (by decide) sp857_mul_full
  have ⟨htk_lt, htk_pm⟩ := kronToPM_trinomKron (p := 857) (ell := 5039) (by decide) (by decide) (by decide) (by decide)
  rw [kronToPM_enlarge (by decide) htk_lt, htk_pm, hp012_pm, hp01_pm] at hfull_pm
  have hprod : pmMul 5039 (pmMul 5039 (pmMul 5039 (kronToPM 5039 4 sp857_o0) (kronToPM 5039 14 sp857_o1)) (kronToPM 5039 3 sp857_g2)) (kronToPM 5039 840 sp857_o2) = trinomPM 857 5039 := hfull_pm.symm
  have hall_nr : ∀ a, a < 5039 → pmEvalNat 5039 (trinomPM 857 5039) a ≠ 0 :=
    checkNoRootTrinom_sound (by decide) (by decide) sp857_no_root
  have hg2_dvd : pmDvd 5039 (kronToPM 5039 3 sp857_g2) (trinomPM 857 5039) := by
    refine pmDvd_of_mul_eq (by decide) hg2_mon (by rw [hg2_deg]; decide) (B := pmMul 5039 (pmMul 5039 (kronToPM 5039 4 sp857_o0) (kronToPM 5039 14 sp857_o1)) (kronToPM 5039 840 sp857_o2)) ?_
    rw [← hprod, pmMul_comm 5039 (pmMul 5039 (kronToPM 5039 4 sp857_o0) (kronToPM 5039 14 sp857_o1)) (kronToPM 5039 3 sp857_g2), pmMul_assoc 5039 (kronToPM 5039 3 sp857_g2)]
  have ho0_dvd : pmDvd 5039 (kronToPM 5039 4 sp857_o0) (trinomPM 857 5039) := by
    refine pmDvd_of_mul_eq (by decide) ho0_mon (by rw [ho0_deg]; decide) (B := pmMul 5039 (kronToPM 5039 14 sp857_o1) (pmMul 5039 (kronToPM 5039 3 sp857_g2) (kronToPM 5039 840 sp857_o2))) ?_
    rw [← hprod, pmMul_assoc, pmMul_assoc]
  have ho1_dvd : pmDvd 5039 (kronToPM 5039 14 sp857_o1) (trinomPM 857 5039) := by
    refine pmDvd_of_mul_eq (by decide) ho1_mon (by rw [ho1_deg]; decide) (B := pmMul 5039 (kronToPM 5039 4 sp857_o0) (pmMul 5039 (kronToPM 5039 3 sp857_g2) (kronToPM 5039 840 sp857_o2))) ?_
    rw [← hprod, pmMul_comm 5039 (kronToPM 5039 4 sp857_o0) (kronToPM 5039 14 sp857_o1), pmMul_assoc, pmMul_assoc]
  have ho2_dvd : pmDvd 5039 (kronToPM 5039 840 sp857_o2) (trinomPM 857 5039) :=
    pmDvd_of_mul_eq (by decide) ho2_mon (by rw [ho2_deg]; decide) (by rw [pmMul_comm]; exact hprod)
  have hg2_nr := no_root_of_dvd_all (by decide) hg2_mon (by rw [hg2_deg]; decide) hg2_dvd hall_nr
  have ho0_nr := no_root_of_dvd_all (by decide) ho0_mon (by rw [ho0_deg]; decide) ho0_dvd hall_nr
  have ho1_nr := no_root_of_dvd_all (by decide) ho1_mon (by rw [ho1_deg]; decide) ho1_dvd hall_nr
  have ho2_nr := no_root_of_dvd_all (by decide) ho2_mon (by rw [ho2_deg]; decide) ho2_dvd hall_nr
  have ⟨hf13, hf839⟩ := sp857_frob_valid hell
  have hQ1_bd := kron_bounded_of_div_zero (by decide) (by decide) (by decide) (by decide) hsp7 sp857_Q1_mod sp857_Q1_div0
  have hQ2_bd := kron_bounded_of_div_zero (by decide) (by decide) (by decide) (by decide) hsp7 sp857_Q2_mod sp857_Q2_div0
  have hdiv1 := kronAddKBase_mul_sound (by decide) (by decide) hsp7 hQ1_bd ho1_bd (by decide) (by decide) (by decide) (by decide) hf13.1.1 sp857_div1
  have hdiv2 := kronAddKBase_mul_sound (by decide) (by decide) hsp7 hQ2_bd ho2_bd (by decide) (by decide) (by decide) (by decide) hf839.1.1 sp857_div2
  have hg2_irred : fpIsIrred 5039 (kronToPM 5039 3 sp857_g2) := fpIsIrred_deg2_of_no_root hell hg2_mon hg2_deg hg2_nr
  have ho0_irred : fpIsIrred 5039 (kronToPM 5039 4 sp857_o0) := fpIsIrred_deg3_of_no_root hell ho0_mon ho0_deg ho0_nr
  have ho1_irred : fpIsIrred 5039 (kronToPM 5039 14 sp857_o1) :=
    fpIsIrred_factor_of_trinom_frob (by decide) hell h13 ho1_mon ho1_deg ho1_dvd ho1_nr hf13 hdiv1
  have ho2_irred : fpIsIrred 5039 (kronToPM 5039 840 sp857_o2) :=
    fpIsIrred_factor_of_trinom_frob (by decide) hell h839 ho2_mon ho2_deg ho2_dvd ho2_nr hf839 hdiv2
  refine ⟨kronToPM 5039 3 sp857_g2, kronToPM 5039 4 sp857_o0, kronToPM 5039 14 sp857_o1, kronToPM 5039 840 sp857_o2, ?_, ho0_deg, ho1_deg, ho2_deg⟩
  exact build_four_factor_dedekind_cert hp (by decide) hq hell sntrup857_irred_certified.1 hprod
    hg2_irred hg2_deg ho0_irred (by rw [ho0_deg]) ho1_irred (by rw [ho1_deg]) ho2_irred (by rw [ho2_deg])
    (by rw [ho0_deg, ho1_deg, ho2_deg])
    (by rw [hg2_deg, ho0_deg]; decide) (by rw [hg2_deg, ho1_deg]; decide) (by rw [hg2_deg, ho2_deg]; decide)
    (by rw [ho0_deg, ho1_deg]; decide) (by rw [ho0_deg, ho2_deg]; decide) (by rw [ho1_deg, ho2_deg]; decide)

/-- **NIST DEDEKIND `S_p` CERTIFICATE 4 — `sntrup1277` (`t^1277 - t - 1`, `q = 7879`, `ℓ = 16057`, NIST Cat-5):**
    Formally certifies `DedekindOddSplitCertificate` for monic degree-`1277` `t^1277 - t - 1`:
    - Prime degree `p = 1277`, irreducible mod NIST `q = 7879` (and monic-irreducible over `ℤ[t]`).
    - Square-free factorization mod `ℓ = 16057` into four pairwise-distinct irreducibles of degrees
      `[2, 1, 43, 1231]` (`∀ P irred, ¬ P² ∣ F mod 16057`), plus `S_1277` subgroup closure.
    - By classical Dedekind's theorem and Galois theory (cited externally), this implies
      `Gal(t^1277 - t - 1 / ℚ) = S_1277`. -/
theorem sntrup1277_Sp_galois_certified :
    ∃ g2 o0 o1 o2 : PolyMod,
      DedekindOddSplitCertificate 1277 (monicZPoly (ntruPrimeVecZ 1277 (by decide))) 7879 16057 g2 [o0, o1, o2] ∧
      pmDeg o0 = 1 ∧ pmDeg o1 = 43 ∧ pmDeg o2 = 1231 := by
  have hp : IsPrimeNat 1277 := isPrimeNat_of_tree_check (bound := 36) (by decide) (by decide) (by decide) (by rfl)
  have hq : IsPrimeNat 7879 := isPrimeNat_of_tree_check (bound := 89) (by decide) (by decide) (by decide) (by rfl)
  have hell : IsPrimeNat 16057 := isPrimeNat_of_tree_check (bound := 127) (by decide) (by decide) (by decide) (by rfl)
  have h43 : IsPrimeNat 43 := isPrimeNat_of_check (p := 43) (bound := 7) (by decide)
  have h1231 : IsPrimeNat 1231 := isPrimeNat_of_tree_check (bound := 36) (by decide) (by decide) (by decide) (by rfl)
  have hsp8 : IsSplitChain KBase8 8 sp8 := buildSplitPows_chain KBase8 8
  have hks11 : IsSplitChain KBase 11 kSplits11 := buildSplitPows_chain KBase 11
  have ⟨hg2_bd, hg2_mon, hg2_deg⟩ := kron_monic_deg_of_div_one (by decide) (by decide) (by decide) (by decide) hsp8 sp1277_g2_mod sp1277_g2_top
  have ⟨ho0_bd, ho0_mon, ho0_deg⟩ := kron_monic_deg_of_div_one (by decide) (by decide) (by decide) (by decide) hsp8 sp1277_o0_mod sp1277_o0_top
  have ⟨ho1_bd, ho1_mon, ho1_deg⟩ := kron_monic_deg_of_div_one (by decide) (by decide) (by decide) (by decide) hsp8 sp1277_o1_mod sp1277_o1_top
  have ⟨ho2_bd, ho2_mon, ho2_deg⟩ := kron_monic_deg_of_div_one (by decide) (by decide) (by decide) (by decide) hsp8 sp1277_o2_mod sp1277_o2_top
  have ⟨hp01_bd, hp01_pm⟩ := kronMulPlain_sound (by decide) (by decide) hsp8 ho0_bd ho1_bd (by decide) (by decide) sp1277_mul_01
  have ⟨hp012_bd, hp012_pm⟩ := kronMulPlain_sound (by decide) (by decide) hsp8 hp01_bd hg2_bd (by decide) (by decide) sp1277_mul_012
  have ⟨_, hfull_pm⟩ := kronMulPlain_sound (by decide) (by decide) hsp8 hp012_bd ho2_bd (by decide) (by decide) sp1277_mul_full
  have ⟨htk_lt, htk_pm⟩ := kronToPM_trinomKron (p := 1277) (ell := 16057) (by decide) (by decide) (by decide) (by decide)
  rw [kronToPM_enlarge (by decide) htk_lt, htk_pm, hp012_pm, hp01_pm] at hfull_pm
  have hprod : pmMul 16057 (pmMul 16057 (pmMul 16057 (kronToPM 16057 2 sp1277_o0) (kronToPM 16057 44 sp1277_o1)) (kronToPM 16057 3 sp1277_g2)) (kronToPM 16057 1232 sp1277_o2) = trinomPM 1277 16057 := hfull_pm.symm
  have hother : ∀ a, a < 16057 → a ≠ 15839 → pmEvalNat 16057 (trinomPM 1277 16057) a ≠ 0 := fun a ha hne => by
    cases Nat.lt_or_ge a 8028 with
    | inl hlt => exact checkTrinomRootsExcept_sound (by decide) (by decide) sp1277_roots_ck1 a (Nat.zero_le a) hlt hne
    | inr hge => exact checkTrinomRootsExcept_sound (by decide) (by decide) sp1277_roots_ck2 a hge ha hne
  have hg2_dvd : pmDvd 16057 (kronToPM 16057 3 sp1277_g2) (trinomPM 1277 16057) := by
    refine pmDvd_of_mul_eq (by decide) hg2_mon (by rw [hg2_deg]; decide) (B := pmMul 16057 (pmMul 16057 (kronToPM 16057 2 sp1277_o0) (kronToPM 16057 44 sp1277_o1)) (kronToPM 16057 1232 sp1277_o2)) ?_
    rw [← hprod, pmMul_comm 16057 (pmMul 16057 (kronToPM 16057 2 sp1277_o0) (kronToPM 16057 44 sp1277_o1)) (kronToPM 16057 3 sp1277_g2), pmMul_assoc 16057 (kronToPM 16057 3 sp1277_g2)]
  have ho1_dvd : pmDvd 16057 (kronToPM 16057 44 sp1277_o1) (trinomPM 1277 16057) := by
    refine pmDvd_of_mul_eq (by decide) ho1_mon (by rw [ho1_deg]; decide) (B := pmMul 16057 (kronToPM 16057 2 sp1277_o0) (pmMul 16057 (kronToPM 16057 3 sp1277_g2) (kronToPM 16057 1232 sp1277_o2))) ?_
    rw [← hprod, pmMul_comm 16057 (kronToPM 16057 2 sp1277_o0) (kronToPM 16057 44 sp1277_o1), pmMul_assoc, pmMul_assoc]
  have ho2_dvd : pmDvd 16057 (kronToPM 16057 1232 sp1277_o2) (trinomPM 1277 16057) :=
    pmDvd_of_mul_eq (by decide) ho2_mon (by rw [ho2_deg]; decide) (by rw [pmMul_comm]; exact hprod)
  have hg2_nr : ∀ a, a < 16057 → pmEvalNat 16057 (kronToPM 16057 3 sp1277_g2) a ≠ 0 :=
    no_root_of_dvd_except (by decide) hg2_mon (by rw [hg2_deg]; decide) hg2_dvd hother
      (kronEvalTree_ne_zero (by decide) hks11 (by decide) hg2_bd.1 sp1277_g2_ne_r)
  have ho1_nr : ∀ a, a < 16057 → pmEvalNat 16057 (kronToPM 16057 44 sp1277_o1) a ≠ 0 :=
    no_root_of_dvd_except (by decide) ho1_mon (by rw [ho1_deg]; decide) ho1_dvd hother
      (kronEvalTree_ne_zero (by decide) hks11 (by decide) ho1_bd.1 sp1277_o1_ne_r)
  have ho2_ne_r := kronEvalTree_ne_zero (by decide) hks11 (by decide) ho2_bd.1 sp1277_o2_ne_r
  have ho2_nr : ∀ a, a < 16057 → pmEvalNat 16057 (kronToPM 16057 1232 sp1277_o2) a ≠ 0 :=
    no_root_of_dvd_except (by decide) ho2_mon (by rw [ho2_deg]; decide) ho2_dvd hother ho2_ne_r
  have ⟨hf43, hf1231⟩ := sp1277_frob_valid hell
  have hQ1_bd := kron_bounded_of_div_zero (by decide) (by decide) (by decide) (by decide) hsp8 sp1277_Q1_mod sp1277_Q1_div0
  have hQ2_bd := kron_bounded_of_div_zero (by decide) (by decide) (by decide) (by decide) hsp8 sp1277_Q2_mod sp1277_Q2_div0
  have hdiv1 := kronAddKBase_mul_sound (by decide) (by decide) hsp8 hQ1_bd ho1_bd (by decide) (by decide) (by decide) (by decide) hf43.1.1 sp1277_div1
  have hdiv2 := kronAddKBase_mul_sound (by decide) (by decide) hsp8 hQ2_bd ho2_bd (by decide) (by decide) (by decide) (by decide) hf1231.1.1 sp1277_div2
  have hg2_irred : fpIsIrred 16057 (kronToPM 16057 3 sp1277_g2) := fpIsIrred_deg2_of_no_root hell hg2_mon hg2_deg hg2_nr
  have ho0_irred : fpIsIrred 16057 (kronToPM 16057 2 sp1277_o0) := fpIsIrred_deg1 hell ho0_mon ho0_deg
  have ho1_irred : fpIsIrred 16057 (kronToPM 16057 44 sp1277_o1) :=
    fpIsIrred_factor_of_trinom_frob (by decide) hell h43 ho1_mon ho1_deg ho1_dvd ho1_nr hf43 hdiv1
  have ho2_irred : fpIsIrred 16057 (kronToPM 16057 1232 sp1277_o2) :=
    fpIsIrred_factor_of_trinom_frob (by decide) hell h1231 ho2_mon ho2_deg ho2_dvd ho2_nr hf1231 hdiv2
  refine ⟨kronToPM 16057 3 sp1277_g2, kronToPM 16057 2 sp1277_o0, kronToPM 16057 44 sp1277_o1, kronToPM 16057 1232 sp1277_o2, ?_, ho0_deg, ho1_deg, ho2_deg⟩
  exact build_four_factor_dedekind_cert hp (by decide) hq hell sntrup1277_irred_certified.1 hprod
    hg2_irred hg2_deg ho0_irred (by rw [ho0_deg]) ho1_irred (by rw [ho1_deg]) ho2_irred (by rw [ho2_deg])
    (by rw [ho0_deg, ho1_deg, ho2_deg])
    (by rw [hg2_deg, ho0_deg]; decide) (by rw [hg2_deg, ho1_deg]; decide) (by rw [hg2_deg, ho2_deg]; decide)
    (by rw [ho0_deg, ho1_deg]; decide) (by rw [ho0_deg, ho2_deg]; decide) (by rw [ho1_deg, ho2_deg]; decide)

/-- **UNIFIED DEDEKIND `S_p` CERTIFICATE — FOUR NIST ROUND 3 STREAMLINED NTRU PRIME RINGS
    (`sntrup653`, `sntrup761`, `sntrup857`, `sntrup1277`; `sntrup953` and `sntrup1013` excluded):**
    Simultaneously certifies `DedekindOddSplitCertificate` (monic degree-`p` integer trinomial,
    irreducibility mod `q`, square-free prime-tail factorization mod `ℓ`, and `S_p` subgroup
    closure) for all four covered rings. By classical Dedekind's theorem and Galois theory
    (cited externally, not formalized in Lean), this implies `Gal(t^p - t - 1 / ℚ) = S_p`,
    non-Abelian Galois group, trivial field automorphisms, and zero proper intermediate subfields. -/
theorem nist_sntrup_all_four_Sp_galois_certified :
    (∃ g2 o0 o1 o2 : PolyMod,
      DedekindOddSplitCertificate 653 (monicZPoly (ntruPrimeVecZ 653 (by decide))) 4621 2543 g2 [o0, o1, o2] ∧
      pmDeg o0 = 1 ∧ pmDeg o1 = 3 ∧ pmDeg o2 = 647) ∧
    (∃ g2 o0 o1 o2 : PolyMod,
      DedekindOddSplitCertificate 761 (monicZPoly (ntruPrimeVecZ 761 (by decide))) 4591 3607 g2 [o0, o1, o2] ∧
      pmDeg o0 = 1 ∧ pmDeg o1 = 7 ∧ pmDeg o2 = 751) ∧
    (∃ g2 o0 o1 o2 : PolyMod,
      DedekindOddSplitCertificate 857 (monicZPoly (ntruPrimeVecZ 857 (by decide))) 5167 5039 g2 [o0, o1, o2] ∧
      pmDeg o0 = 3 ∧ pmDeg o1 = 13 ∧ pmDeg o2 = 839) ∧
    (∃ g2 o0 o1 o2 : PolyMod,
      DedekindOddSplitCertificate 1277 (monicZPoly (ntruPrimeVecZ 1277 (by decide))) 7879 16057 g2 [o0, o1, o2] ∧
      pmDeg o0 = 1 ∧ pmDeg o1 = 43 ∧ pmDeg o2 = 1231) :=
  ⟨sntrup653_Sp_galois_certified, sntrup761_Sp_galois_certified,
   sntrup857_Sp_galois_certified, sntrup1277_Sp_galois_certified⟩

/-! ============================================================================
## AXIOM AUDIT — ALL PUBLIC THEOREMS (STRICTLY `[propext]`-ONLY!)
============================================================================ -/

/-- info: 'NistSpGaloisRigidity.perm_two_odd_cycles_yields_transposition' depends on axioms: [propext] -/
#guard_msgs in #print axioms perm_two_odd_cycles_yields_transposition

/-- info: 'NistSpGaloisRigidity.perm_pcycle_and_two_odd_cycles_generate_Sp' depends on axioms: [propext] -/
#guard_msgs in #print axioms perm_pcycle_and_two_odd_cycles_generate_Sp

/-- info: 'NistSpGaloisRigidity.fp_irred_dvd_mul' depends on axioms: [propext] -/
#guard_msgs in #print axioms fp_irred_dvd_mul

/-- info: 'NistSpGaloisRigidity.fp_irred_eq_of_dvd' depends on axioms: [propext] -/
#guard_msgs in #print axioms fp_irred_eq_of_dvd

/-- info: 'NistSpGaloisRigidity.coprime_of_distinct_irred' depends on axioms: [propext] -/
#guard_msgs in #print axioms coprime_of_distinct_irred

/-- info: 'NistSpGaloisRigidity.square_free_of_distinct_irred_prod' depends on axioms: [propext] -/
#guard_msgs in #print axioms square_free_of_distinct_irred_prod

/-- info: 'NistSpGaloisRigidity.fpIsIrred_deg1' depends on axioms: [propext] -/
#guard_msgs in #print axioms fpIsIrred_deg1

/-- info: 'NistSpGaloisRigidity.fpIsIrred_deg2_of_no_root' depends on axioms: [propext] -/
#guard_msgs in #print axioms fpIsIrred_deg2_of_no_root

/-- info: 'NistSpGaloisRigidity.fpIsIrred_deg3_of_no_root' depends on axioms: [propext] -/
#guard_msgs in #print axioms fpIsIrred_deg3_of_no_root

/-- info: 'NistSpGaloisRigidity.fpIsIrred_factor_of_trinom_frob' depends on axioms: [propext] -/
#guard_msgs in #print axioms fpIsIrred_factor_of_trinom_frob

/-- info: 'NistSpGaloisRigidity.sntrup653_Sp_galois_certified' depends on axioms: [propext] -/
#guard_msgs in #print axioms sntrup653_Sp_galois_certified

/-- info: 'NistSpGaloisRigidity.sntrup761_Sp_galois_certified' depends on axioms: [propext] -/
#guard_msgs in #print axioms sntrup761_Sp_galois_certified

/-- info: 'NistSpGaloisRigidity.sntrup857_Sp_galois_certified' depends on axioms: [propext] -/
#guard_msgs in #print axioms sntrup857_Sp_galois_certified

/-- info: 'NistSpGaloisRigidity.sntrup1277_Sp_galois_certified' depends on axioms: [propext] -/
#guard_msgs in #print axioms sntrup1277_Sp_galois_certified

/-- info: 'NistSpGaloisRigidity.nist_sntrup_all_four_Sp_galois_certified' depends on axioms: [propext] -/
#guard_msgs in #print axioms nist_sntrup_all_four_Sp_galois_certified

end NistSpGaloisRigidity

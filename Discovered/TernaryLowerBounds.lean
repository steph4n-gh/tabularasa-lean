import Discovered.TernaryAustin

/-!
# TabulaRasa v3 — Kernel-Checked Ternary Lower-Bound & Classification Certificates

100% standalone, **zero-Mathlib, zero-`sorry`, zero-`native_decide`** Lean 4 kernel
certificates backing our ternary single-axiom optimality table and complete 2-op ternary
classification. Universal `∀` semantic bridge theorems (linking these finite `rfl` tables,
tree-orbit enumerations, and RGF normalizations directly to universally quantified `Prop`
statements, plus `SQS(10)` universal $\le 3$-var Heap impossibility and 3-op Non-Abelian
Heap impossibility across all variable counts) are proved in `Discovered.TernarySemanticBounds`.

1. **Universal Analytical Impossibility of $\le 3$-Op Majority Absorption Single Axioms (`majority_le3op_impossible_all_vars`):**
   Quantifies universally over ALL `lhs : TerExpr` with `1 ≤ lhs.opCount ≤ 3` and ALL `r : Nat`
   (**unbounded number of variables!**). Proves every $\le 3$-op Majority-valid absorption
   equation `lhs = var r` holds in at least one of `{tProj0, tProj1, tProj2, tAntiMaj2}` on `Fin 2`.

2. **Universal Two-Sided Compound-Equation Obstruction (`two_sided_app_app_impossible_idempotent`):**
   Proves `tConst0` on `Fin 2` satisfies EVERY `.app = .app` equation (at any operator count
   and any variable count), while violating `t 1 1 1 = 1` (ruling out Mal'cev, Pixley,
   Minority, Majority, Abelian Heaps, and Non-Abelian Heaps) and having `0 ≠ 1` (ruling out
   singleton collapse / Austin laws).

3. **Witness-Pool Well-Formedness & Variety Refutation (`all_witness_pools_well_formed`, `all_witness_pools_refute_varieties`):**
   Kernel-checks exact table length (`n^3`) and carrier bounds (`< n`) for all 11 witness pools
   (including `twoOpFin2Pool`), and verifies every witness table refutes its target variety.

4. **Exact (3-Op, $\le 3$-Var) & (4-Op, $\le 3$-Var) Orbit Certificates (`exact_3op_3var_*`, `exact_4op_3var_majority_impossible`):**
   Uses quotient-free normal-form algebras (`tMalNF`, `tPixNF`, `tMinNF`, `tMajNF`) plus minimal
   kernel-checked `Fin 2` / `Fin 3` / `Fin 4` witness pools across all 7 $\mathbb{Z}_2$-tree-orbits
   (= all 12 rooted 3-op trees), all 3 $S_3$-orbits (= all 12 trees), and all 11 $S_3$-orbits
   (= all 55 rooted 4-op trees). Bridged to universal `∀` theorems in `TernarySemanticBounds`.

5. **Complete 2-Op Ternary Absorption Partition (`exact_2op_all_203_partition`):**
   Partitions ALL 203 restricted-growth tuples of `t a b (t c d e) = r` (covering all 117
   $S_3$-classes of 2-op absorption equations across all variable counts $\le 6$): 133 have
   verified `Fin 2` models, 52 collapse via fresh RHS (`fresh_rhs_collapse`), 16 collapse
   unconditionally (`collapse_2op_C0, C1, C2, C4..C9` and `(0 1)` swaps), and the remaining 2
   are the `(0 1)`-mirror representatives of the unique 2-op Austin law `t x y (t x z x) = z`.

Every public theorem in this file is enforced at compile time via `#guard_msgs in #print axioms`
(zero axioms on all computational certificates, `tConst0`, witness checks, normal-form algebras,
and collapse proofs; core `[propext]` only on `majority_le3op_impossible_all_vars` — zero
`Classical.choice`, zero `Quot.sound`, zero `sorry`, zero `native_decide`).
-/

namespace TabulaRasa.Discovered.TernaryLowerBounds

open TabulaRasa.Discovered.TernaryAustin (TerExpr flip2)

/-! ### Axiom-Free Helpers & Quotient-Free Normal-Form Algebras -/

def IsMalcev {α : Type} (t : α → α → α → α) : Prop :=
  (∀ x y : α, t x y y = x) ∧ (∀ x y : α, t x x y = y)

def IsPixley {α : Type} (t : α → α → α → α) : Prop :=
  IsMalcev t ∧ (∀ x y : α, t x y x = x)

def IsMinority {α : Type} (t : α → α → α → α) : Prop :=
  IsMalcev t ∧ (∀ x y : α, t x y x = y)

def IsMajority {α : Type} (t : α → α → α → α) : Prop :=
  (∀ x y : α, t x x y = x) ∧ (∀ x y : α, t x y x = x) ∧ (∀ x y : α, t y x x = x)

def IsHeap {α : Type} (t : α → α → α → α) : Prop :=
  IsMalcev t ∧ (∀ a b c d e : α, t (t a b c) d e = t a b (t c d e))

def IsAbelianHeap {α : Type} (t : α → α → α → α) : Prop :=
  IsHeap t ∧ (∀ a b c : α, t a b c = t c b a)

/-- Constant-zero ternary operation on `Fin 2`, ruling out all two-sided `.app = .app` laws
    for every idempotent variety and for singleton-collapse / Austin laws (zero axioms). -/
def tConst0 (_ _ _ : Fin 2) : Fin 2 := ⟨0, Nat.zero_lt_succ 1⟩

theorem two_sided_app_app_impossible_idempotent (a1 b1 c1 a2 b2 c2 : TerExpr) :
    (∀ env : Nat → Fin 2,
      (TerExpr.app a1 b1 c1).eval tConst0 env = (TerExpr.app a2 b2 c2).eval tConst0 env) ∧
    (tConst0 ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 0)⟩
             ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 0)⟩
             ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 0)⟩ ≠
             ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 0)⟩) ∧
    ((⟨0, Nat.zero_lt_succ 1⟩ : Fin 2) ≠ ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 0)⟩) :=
  ⟨fun _ => rfl,
   fun h => Nat.noConfusion (congrArg Fin.val h),
   fun h => Nat.noConfusion (congrArg Fin.val h)⟩

def natBeq : Nat → Nat → Bool
  | 0, 0 => true
  | 0, _ + 1 => false
  | _ + 1, 0 => false
  | m + 1, n + 1 => natBeq m n

theorem natBeq_refl (n : Nat) : natBeq n n = true := by
  induction n with
  | zero => rfl
  | succ k ih => exact ih

theorem eq_of_natBeq {m n : Nat} (h : natBeq m n = true) : m = n := by
  induction m generalizing n with
  | zero => cases n with | zero => rfl | succ _ => cases h
  | succ k ih => cases n with | zero => cases h | succ j => exact congrArg Nat.succ (ih h)

def terBeq : TerExpr → TerExpr → Bool
  | .var i, .var j => natBeq i j
  | .var _, .app _ _ _ => false
  | .app _ _ _, .var _ => false
  | .app a1 b1 c1, .app a2 b2 c2 => terBeq a1 a2 && terBeq b1 b2 && terBeq c1 c2

theorem terBeq_refl (e : TerExpr) : terBeq e e = true := by
  induction e with
  | var i => exact natBeq_refl i
  | app a b c iha ihb ihc =>
    change (terBeq a a && terBeq b b && terBeq c c) = true
    rw [iha, ihb, ihc]; rfl

theorem eq_of_terBeq {e1 e2 : TerExpr} (h : terBeq e1 e2 = true) : e1 = e2 := by
  induction e1 generalizing e2 with
  | var i =>
    cases e2 with
    | var j => exact congrArg TerExpr.var (eq_of_natBeq h)
    | app _ _ _ => cases h
  | app a1 b1 c1 iha ihb ihc =>
    cases e2 with
    | var _ => cases h
    | app a2 b2 c2 =>
      change (terBeq a1 a2 && terBeq b1 b2 && terBeq c1 c2) = true at h
      cases h1 : terBeq a1 a2
      · rw [h1] at h; cases h
      · cases h2 : terBeq b1 b2
        · rw [h1, h2] at h; cases h
        · cases h3 : terBeq c1 c2
          · rw [h1, h2, h3] at h; cases h
          · rw [iha h1, ihb h2, ihc h3]

/-- Quotient-free normal-form Mal'cev algebra on `TerExpr` (zero axioms!). -/
def tMalNF (a b c : TerExpr) : TerExpr :=
  match terBeq a b with
  | true  => c
  | false => match terBeq b c with
    | true  => a
    | false => .app a b c

theorem tMalNF_isMalcev : IsMalcev tMalNF := by
  constructor
  · intro x y; unfold tMalNF
    cases h : terBeq x y
    · change (match terBeq y y with | true => x | false => .app x y y) = x
      rw [terBeq_refl y]
    · exact (eq_of_terBeq h).symm
  · intro x y; unfold tMalNF
    rw [terBeq_refl x]

/-- Quotient-free normal-form Pixley algebra on `TerExpr` (zero axioms!). -/
def tPixNF (a b c : TerExpr) : TerExpr :=
  match terBeq a b with
  | true  => c
  | false => match terBeq b c with
    | true  => a
    | false => match terBeq a c with
      | true  => a
      | false => .app a b c

theorem tPixNF_isPixley : IsPixley tPixNF := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro x y; unfold tPixNF
    cases h : terBeq x y
    · change (match terBeq y y with | true => x | false => _) = x
      rw [terBeq_refl y]
    · exact (eq_of_terBeq h).symm
  · intro x y; unfold tPixNF; rw [terBeq_refl x]
  · intro x y; unfold tPixNF
    cases h1 : terBeq x y
    · cases h2 : terBeq y x
      · change (match terBeq x x with | true => x | false => _) = x
        rw [terBeq_refl x]
      · rfl
    · rfl

/-- Quotient-free normal-form Minority algebra on `TerExpr` (zero axioms!). -/
def tMinNF (a b c : TerExpr) : TerExpr :=
  match terBeq a b with
  | true  => c
  | false => match terBeq b c with
    | true  => a
    | false => match terBeq a c with
      | true  => b
      | false => .app a b c

theorem tMinNF_isMinority : IsMinority tMinNF := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro x y; unfold tMinNF
    cases h : terBeq x y
    · change (match terBeq y y with | true => x | false => _) = x
      rw [terBeq_refl y]
    · exact (eq_of_terBeq h).symm
  · intro x y; unfold tMinNF; rw [terBeq_refl x]
  · intro x y; unfold tMinNF
    cases h1 : terBeq x y
    · cases h2 : terBeq y x
      · change (match terBeq x x with | true => y | false => _) = y
        rw [terBeq_refl x]
      · exact (eq_of_terBeq h2).symm
    · exact eq_of_terBeq h1

/-- Quotient-free normal-form Majority algebra on `TerExpr` (zero axioms!). -/
def tMajNF (a b c : TerExpr) : TerExpr :=
  match terBeq a b with
  | true  => a
  | false => match terBeq a c with
    | true  => a
    | false => match terBeq b c with
      | true  => b
      | false => .app a b c

theorem tMajNF_isMajority : IsMajority tMajNF := by
  refine ⟨?_, ?_, ?_⟩
  · intro x y; unfold tMajNF; rw [terBeq_refl x]
  · intro x y; unfold tMajNF
    cases h : terBeq x y
    · change (match terBeq x x with | true => x | false => _) = x
      rw [terBeq_refl x]
    · rfl
  · intro x y; unfold tMajNF
    cases h1 : terBeq y x
    · change (match terBeq x x with | true => x | false => _) = x
      rw [terBeq_refl x]
    · exact eq_of_terBeq h1

/-! ### 1. Universal Analytical Proof: NO ≤ 3-Op Majority Single Axiom Exists (ANY # of Variables!) -/

def tProj0 (a _ _ : Fin 2) : Fin 2 := a
def tProj1 (_ b _ : Fin 2) : Fin 2 := b
def tProj2 (_ _ c : Fin 2) : Fin 2 := c

def tAntiMaj2 (a b c : Fin 2) : Fin 2 :=
  match natBeq a.val b.val with
  | true => flip2 a true
  | false => match natBeq a.val c.val with
    | true => flip2 a true
    | false => flip2 b true

def terLeft : TerExpr → Nat
  | .var i => i
  | .app a _ _ => terLeft a

def terMid : TerExpr → Nat
  | .var i => i
  | .app _ b _ => terMid b

def terRight : TerExpr → Nat
  | .var i => i
  | .app _ _ c => terRight c

private theorem eval_proj0 (e : TerExpr) (env : Nat → Fin 2) :
    e.eval tProj0 env = env (terLeft e) := by
  induction e with | var _ => rfl | app a _ _ iha _ _ => exact iha

private theorem eval_proj1 (e : TerExpr) (env : Nat → Fin 2) :
    e.eval tProj1 env = env (terMid e) := by
  induction e with | var _ => rfl | app _ b _ _ ihb _ => exact ihb

private theorem eval_proj2 (e : TerExpr) (env : Nat → Fin 2) :
    e.eval tProj2 env = env (terRight e) := by
  induction e with | var _ => rfl | app _ _ c _ _ ihc => exact ihc

private theorem tProj0_not_maj : ¬ IsMajority tProj0 := fun ⟨_, _, h3⟩ =>
  absurd (h3 ⟨0, by decide⟩ ⟨1, by decide⟩) (by decide)

private theorem tProj1_not_maj : ¬ IsMajority tProj1 := fun ⟨_, h2, _⟩ =>
  absurd (h2 ⟨0, by decide⟩ ⟨1, by decide⟩) (by decide)

private theorem tProj2_not_maj : ¬ IsMajority tProj2 := fun ⟨h1, _, _⟩ =>
  absurd (h1 ⟨0, by decide⟩ ⟨1, by decide⟩) (by decide)

private theorem tAntiMaj2_not_maj : ¬ IsMajority tAntiMaj2 := fun ⟨h1, _, _⟩ =>
  absurd (h1 ⟨0, by decide⟩ ⟨0, by decide⟩) (by decide)

private theorem tMajNF_eq_var {a b c : TerExpr} {r : Nat}
    (h : tMajNF a b c = .var r) :
    (a = .var r ∧ b = .var r) ∨ (a = .var r ∧ c = .var r) ∨ (b = .var r ∧ c = .var r) := by
  unfold tMajNF at h
  cases h1 : terBeq a b
  · rw [h1] at h
    cases h2 : terBeq a c
    · rw [h2] at h
      cases h3 : terBeq b c
      · rw [h3] at h; cases h
      · rw [h3] at h; exact Or.inr (Or.inr ⟨h, (eq_of_terBeq h3).symm.trans h⟩)
    · rw [h2] at h; exact Or.inr (Or.inl ⟨h, (eq_of_terBeq h2).symm.trans h⟩)
  · rw [h1] at h; exact Or.inl ⟨h, (eq_of_terBeq h1).symm.trans h⟩

private theorem tAntiMaj2_pair1 (x y : Fin 2) : tAntiMaj2 x x y = flip2 x true := by revert x y; decide
private theorem tAntiMaj2_pair2 (x y : Fin 2) : tAntiMaj2 x y x = flip2 x true := by revert x y; decide
private theorem tAntiMaj2_pair3 (x y : Fin 2) : tAntiMaj2 y x x = flip2 x true := by revert x y; decide
private theorem flip2_twice (x : Fin 2) : flip2 (flip2 x true) true = x := by revert x; decide

private theorem nat_add_eq_zero_left {m n : Nat} (h : m + n = 0) : m = 0 := by
  cases n with | zero => exact h | succ _ => cases h
private theorem nat_add_eq_zero_right {m n : Nat} (h : m + n = 0) : n = 0 := by
  cases n with | zero => rfl | succ _ => cases h

private theorem op1_antimaj {u : TerExpr} {r : Nat}
    (hop : u.opCount = 1) (hnf : u.eval tMajNF TerExpr.var = .var r) :
    ∀ env : Nat → Fin 2, u.eval tAntiMaj2 env = flip2 (env r) true := by
  cases u with
  | var _ => cases hop
  | app a b c =>
    have hsum : a.opCount + b.opCount + c.opCount = 0 := Nat.succ.inj hop
    have hc0 : c.opCount = 0 := nat_add_eq_zero_right hsum
    have hab0 : a.opCount + b.opCount = 0 := nat_add_eq_zero_left hsum
    have ha0 : a.opCount = 0 := nat_add_eq_zero_left hab0
    have hb0 : b.opCount = 0 := nat_add_eq_zero_right hab0
    cases a with
    | app _ _ _ => cases ha0
    | var ia =>
      cases b with
      | app _ _ _ => cases hb0
      | var ib =>
        cases c with
        | app _ _ _ => cases hc0
        | var ic =>
          intro env
          rcases tMajNF_eq_var hnf with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
          · cases h1; cases h2; exact tAntiMaj2_pair1 (env r) (env ic)
          · cases h1; cases h2; exact tAntiMaj2_pair2 (env r) (env ib)
          · cases h1; cases h2; exact tAntiMaj2_pair3 (env r) (env ia)

private theorem op_ge1_of_nf_var_ne {u : TerExpr} {r : Nat}
    (hne : u.eval tMajNF TerExpr.var = .var r → u = .var r → False)
    (hnf : u.eval tMajNF TerExpr.var = .var r) : 1 ≤ u.opCount := by
  cases u with
  | var i => exact absurd hnf (hne hnf)
  | app a b c => exact Nat.succ_le_succ (Nat.zero_le _)

private theorem eq1_of_pair_sum_le2 {x y : Nat} (hx : 1 ≤ x) (hy : 1 ≤ y) (hxy : x + y ≤ 2) :
    x = 1 ∧ y = 1 := by
  have hx1 : x ≤ 1 := Nat.le_of_add_le_add_right (Nat.le_trans (Nat.add_le_add_left hy x) hxy)
  have hy1 : y ≤ 1 := Nat.le_of_add_le_add_left (Nat.le_trans (Nat.add_le_add_right hx y) hxy)
  exact ⟨Nat.le_antisymm hx1 hx, Nat.le_antisymm hy1 hy⟩

/-- **Universal Analytical Impossibility Theorem (Unbounded Variables!):**
    NO 1-op, 2-op, or 3-op ternary single axiom `lhs = var r` (over ANY number of variables!)
    can axiomatize Majority algebras: every such Majority-valid identity holds in at least one
    of the 4 non-Majority `Fin 2` algebras `{tProj0, tProj1, tProj2, tAntiMaj2}`. -/
theorem majority_le3op_impossible_all_vars (lhs : TerExpr) (r : Nat)
    (hlo : 1 ≤ lhs.opCount) (hhi : lhs.opCount ≤ 3)
    (hvalid : ∀ (α : Type) (t : α → α → α → α),
      IsMajority t → ∀ env : Nat → α, lhs.eval t env = env r) :
    ∃ (t : Fin 2 → Fin 2 → Fin 2 → Fin 2),
      (∀ env : Nat → Fin 2, lhs.eval t env = env r) ∧ ¬ IsMajority t := by
  cases hp0 : natBeq (terLeft lhs) r with
  | true =>
    exact ⟨tProj0, fun env => (eval_proj0 lhs env).trans (congrArg env (eq_of_natBeq hp0)), tProj0_not_maj⟩
  | false =>
  cases hp1 : natBeq (terMid lhs) r with
  | true =>
    exact ⟨tProj1, fun env => (eval_proj1 lhs env).trans (congrArg env (eq_of_natBeq hp1)), tProj1_not_maj⟩
  | false =>
  cases hp2 : natBeq (terRight lhs) r with
  | true =>
    exact ⟨tProj2, fun env => (eval_proj2 lhs env).trans (congrArg env (eq_of_natBeq hp2)), tProj2_not_maj⟩
  | false =>
  cases lhs with
  | var _ => cases hlo
  | app a b c =>
    have hsum : a.opCount + b.opCount + c.opCount ≤ 2 := Nat.le_of_succ_le_succ hhi
    have hnf : tMajNF (a.eval tMajNF TerExpr.var) (b.eval tMajNF TerExpr.var) (c.eval tMajNF TerExpr.var) = .var r :=
      hvalid TerExpr tMajNF tMajNF_isMajority TerExpr.var
    have hneA : a.eval tMajNF TerExpr.var = .var r → a = .var r → False := fun _ ha => by
      subst ha; change natBeq r r = false at hp0; rw [natBeq_refl r] at hp0; cases hp0
    have hneB : b.eval tMajNF TerExpr.var = .var r → b = .var r → False := fun _ hb => by
      subst hb; change natBeq r r = false at hp1; rw [natBeq_refl r] at hp1; cases hp1
    have hneC : c.eval tMajNF TerExpr.var = .var r → c = .var r → False := fun _ hc => by
      subst hc; change natBeq r r = false at hp2; rw [natBeq_refl r] at hp2; cases hp2
    refine ⟨tAntiMaj2, fun env => ?_, tAntiMaj2_not_maj⟩
    rcases tMajNF_eq_var hnf with ⟨hA, hB⟩ | ⟨hA, hC⟩ | ⟨hB, hC⟩
    · have ha1 := op_ge1_of_nf_var_ne hneA hA
      have hb1 := op_ge1_of_nf_var_ne hneB hB
      have ⟨haEq, hbEq⟩ := eq1_of_pair_sum_le2 ha1 hb1 (Nat.le_trans (Nat.le_add_right _ _) hsum)
      change tAntiMaj2 (a.eval tAntiMaj2 env) (b.eval tAntiMaj2 env) (c.eval tAntiMaj2 env) = env r
      rw [op1_antimaj haEq hA env, op1_antimaj hbEq hB env, tAntiMaj2_pair1, flip2_twice]
    · have ha1 := op_ge1_of_nf_var_ne hneA hA
      have hc1 := op_ge1_of_nf_var_ne hneC hC
      have hac2 : a.opCount + c.opCount ≤ 2 :=
        Nat.le_trans (Nat.add_le_add_right (Nat.le_add_right a.opCount b.opCount) c.opCount) hsum
      have ⟨haEq, hcEq⟩ := eq1_of_pair_sum_le2 ha1 hc1 hac2
      change tAntiMaj2 (a.eval tAntiMaj2 env) (b.eval tAntiMaj2 env) (c.eval tAntiMaj2 env) = env r
      rw [op1_antimaj haEq hA env, op1_antimaj hcEq hC env, tAntiMaj2_pair2, flip2_twice]
    · have hb1 := op_ge1_of_nf_var_ne hneB hB
      have hc1 := op_ge1_of_nf_var_ne hneC hC
      have hbc2 : b.opCount + c.opCount ≤ 2 :=
        Nat.le_trans (Nat.add_le_add_right (Nat.le_add_left b.opCount a.opCount) c.opCount) hsum
      have ⟨hbEq, hcEq⟩ := eq1_of_pair_sum_le2 hb1 hc1 hbc2
      change tAntiMaj2 (a.eval tAntiMaj2 env) (b.eval tAntiMaj2 env) (c.eval tAntiMaj2 env) = env r
      rw [op1_antimaj hbEq hB env, op1_antimaj hcEq hC env, tAntiMaj2_pair3, flip2_twice]

/-! ### 2. Pure Axiom-Free Finite Table Evaluators & Minimal Witness Pools -/

def nthNat : List Nat → Nat → Nat
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: xs, k + 1 => nthNat xs k

def evalNat3 (op : Nat → Nat → Nat → Nat) (x0 x1 x2 : Nat) : TerExpr → Nat
  | .var 0 => x0
  | .var 1 => x1
  | .var _ => x2
  | .app a b c => op (evalNat3 op x0 x1 x2 a) (evalNat3 op x0 x1 x2 b) (evalNat3 op x0 x1 x2 c)

def boolOpNat (tbl : List Nat) (a b c : Nat) : Nat :=
  nthNat tbl (4 * a + 2 * b + c)

def tblOp3Nat (tbl : List Nat) (a b c : Nat) : Nat :=
  nthNat tbl (9 * a + 3 * b + c)

def tblOp4Nat (tbl : List Nat) (a b c : Nat) : Nat :=
  nthNat tbl (16 * a + 4 * b + c)

def listRevAux {α : Type} : List α → List α → List α
  | [], acc => acc
  | x :: xs, acc => listRevAux xs (x :: acc)

def listRev {α : Type} (xs : List α) : List α := listRevAux xs []

def listLen {α : Type} : List α → Nat
  | [] => 0
  | _ :: xs => listLen xs + 1

def listAll {α : Type} (p : α → Bool) : List α → Bool
  | [] => true
  | x :: xs => p x && listAll p xs

def listAny {α : Type} (p : α → Bool) : List α → Bool
  | [] => false
  | x :: xs => p x || listAny p xs

def all2 (f : Nat → Bool) : Bool := f 0 && f 1
def all3 (f : Nat → Bool) : Bool := f 0 && f 1 && f 2
def all4 (f : Nat → Bool) : Bool := f 0 && f 1 && f 2 && f 3

def satBool3 (code : List Nat) (lhs : TerExpr) (r : Nat) : Bool :=
  all2 fun x0 => all2 fun x1 => all2 fun x2 =>
    let rv := match r with | 0 => x0 | 1 => x1 | _ => x2
    natBeq (evalNat3 (boolOpNat code) x0 x1 x2 lhs) rv

def satTbl3 (tbl : List Nat) (lhs : TerExpr) (r : Nat) : Bool :=
  all3 fun x0 => all3 fun x1 => all3 fun x2 =>
    let rv := match r with | 0 => x0 | 1 => x1 | _ => x2
    natBeq (evalNat3 (tblOp3Nat tbl) x0 x1 x2 lhs) rv

def satTbl4 (tbl : List Nat) (lhs : TerExpr) (r : Nat) : Bool :=
  all4 fun x0 => all4 fun x1 => all4 fun x2 =>
    let rv := match r with | 0 => x0 | 1 => x1 | _ => x2
    natBeq (evalNat3 (tblOp4Nat tbl) x0 x1 x2 lhs) rv

def evalNat6 (code : List Nat) (x0 x1 x2 x3 x4 x5 : Nat) : TerExpr → Nat
  | .var 0 => x0 | .var 1 => x1 | .var 2 => x2 | .var 3 => x3 | .var 4 => x4 | .var _ => x5
  | .app a b c => boolOpNat code (evalNat6 code x0 x1 x2 x3 x4 x5 a)
      (evalNat6 code x0 x1 x2 x3 x4 x5 b) (evalNat6 code x0 x1 x2 x3 x4 x5 c)

def satBoolVAux (code : List Nat) (lhs : TerExpr) (r : Nat) : Nat → List Nat → Bool
  | 0, env =>
    let s := nthNat (listRev env)
    natBeq (evalNat6 code (s 0) (s 1) (s 2) (s 3) (s 4) (s 5) lhs) (s r)
  | k + 1, env =>
    satBoolVAux code lhs r k (0 :: env) && satBoolVAux code lhs r k (1 :: env)

def satBoolV (nv : Nat) (code : List Nat) (lhs : TerExpr) (r : Nat) : Bool :=
  satBoolVAux code lhs r nv []

def natLt : Nat → Nat → Bool
  | 0, 0 => false
  | _ + 1, 0 => false
  | 0, _ + 1 => true
  | m + 1, n + 1 => natLt m n

def validTable (n len : Nat) (tbl : List Nat) : Bool :=
  natBeq (listLen tbl) len && listAll (fun v => natLt v n) tbl

def listMax : List Nat → Nat
  | [] => 0
  | x :: xs =>
    let m := listMax xs
    match natLt x m with | true => m | false => x

def malFin2Pool : List (List Nat) := [
  [0, 0, 0, 0, 1, 1, 1, 1],
  [0, 1, 0, 1, 0, 1, 0, 1],
  [0, 1, 0, 1, 1, 0, 1, 0],
  [0, 0, 1, 1, 1, 1, 0, 0],
  [0, 1, 1, 0, 0, 1, 1, 0],
  [1, 1, 0, 0, 1, 1, 0, 0]
]
def pixFin2Pool : List (List Nat) := [
  [0, 0, 0, 0, 1, 1, 1, 1],
  [0, 1, 0, 1, 0, 1, 0, 1],
  [0, 1, 0, 0, 1, 0, 0, 1],
  [1, 0, 1, 1, 0, 0, 1, 0],
  [0, 1, 0, 1, 1, 0, 1, 0],
  [1, 1, 0, 0, 1, 1, 0, 0]
]
def minFin2Pool : List (List Nat) := [
  [0, 0, 1, 0, 1, 0, 1, 1],
  [0, 1, 1, 1, 0, 0, 0, 1],
  [0, 1, 0, 0, 1, 1, 0, 1],
  [0, 0, 0, 0, 1, 1, 1, 1],
  [0, 1, 0, 1, 1, 0, 1, 0],
  [0, 0, 1, 1, 0, 0, 1, 1],
  [0, 0, 1, 1, 1, 1, 0, 0],
  [1, 0, 1, 1, 0, 0, 1, 0]
]
def majFin2Pool : List (List Nat) := [
  [1, 1, 1, 0, 1, 0, 0, 0],
  [0, 0, 1, 1, 1, 1, 0, 0],
  [1, 0, 0, 1, 0, 1, 1, 0],
  [0, 1, 1, 0, 0, 1, 1, 0]
]
def twoOpFin2Pool : List (List Nat) := [
  [0, 0, 0, 0, 1, 1, 1, 1],
  [0, 0, 1, 1, 0, 0, 1, 1],
  [1, 0, 1, 0, 1, 0, 1, 0],
  [1, 0, 0, 1, 0, 1, 1, 0],
  [0, 1, 0, 1, 1, 0, 1, 0],
  [0, 1, 1, 0, 0, 1, 1, 0]
]

def malFin3Pool : List (List Nat) := [
  [2, 0, 1, 0, 2, 0, 0, 0, 2, 0, 0, 0, 2, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 2, 0, 1],
  [2, 0, 1, 1, 1, 0, 0, 1, 1, 0, 0, 2, 2, 0, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 2, 0, 1],
  [2, 0, 1, 1, 2, 0, 0, 1, 2, 0, 0, 2, 2, 0, 1, 0, 2, 0, 1, 0, 0, 0, 1, 0, 2, 0, 1],
  [2, 0, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0, 1, 1, 0, 0, 1, 0, 1, 0, 0, 0, 2, 0, 1],
  [2, 0, 0, 1, 2, 0, 0, 0, 2, 0, 0, 0, 1, 0, 0, 1, 2, 0, 1, 2, 0, 0, 1, 0, 1, 0, 1],
  [2, 0, 1, 1, 2, 0, 0, 0, 2, 0, 0, 0, 2, 0, 1, 1, 2, 0, 1, 2, 0, 0, 1, 0, 2, 0, 1]
]
def malFin4Pool : List (List Nat) := [
  [0, 2, 1, 3, 1, 3, 0, 0, 2, 0, 3, 3, 3, 3, 2, 0, 2, 3, 0, 1, 3, 1, 2, 0, 3, 2, 1, 2, 1, 2, 0, 2, 1, 3, 0, 2, 1, 2, 1, 3, 3, 1, 2, 0, 2, 2, 1, 1, 3, 2, 1, 0, 0, 0, 3, 2, 1, 3, 0, 2, 0, 2, 1, 3],
  [0, 2, 1, 3, 1, 3, 1, 0, 2, 3, 3, 1, 3, 1, 2, 0, 2, 3, 3, 2, 3, 1, 2, 0, 0, 2, 1, 3, 3, 2, 2, 2, 1, 0, 0, 1, 0, 2, 1, 3, 3, 1, 2, 0, 2, 0, 1, 1, 3, 1, 2, 0, 0, 0, 3, 2, 3, 2, 0, 2, 0, 2, 1, 3]
]
def pixFin3Pool : List (List Nat) := [
  [2, 0, 1, 2, 0, 2, 2, 1, 1, 2, 1, 2, 0, 1, 2, 0, 1, 0, 0, 2, 0, 2, 2, 0, 1, 2, 0],
  [1, 2, 0, 1, 1, 1, 1, 1, 1, 0, 0, 0, 2, 0, 1, 2, 0, 0, 1, 1, 0, 0, 0, 0, 2, 0, 1],
  [0, 2, 1, 2, 0, 1, 1, 1, 0, 2, 0, 2, 1, 2, 0, 1, 0, 2, 1, 1, 0, 2, 1, 0, 2, 0, 1],
  [1, 2, 0, 1, 2, 0, 1, 2, 0, 0, 1, 2, 0, 1, 2, 0, 1, 2, 2, 0, 1, 2, 0, 1, 2, 0, 1],
  [2, 0, 1, 1, 1, 0, 1, 1, 1, 2, 0, 2, 2, 0, 1, 2, 0, 0, 1, 0, 0, 0, 0, 0, 2, 0, 1],
  [1, 2, 0, 2, 0, 1, 0, 1, 2, 2, 0, 1, 0, 1, 2, 1, 2, 0, 0, 1, 2, 1, 2, 0, 2, 0, 1],
  [2, 0, 1, 1, 1, 1, 1, 1, 1, 0, 2, 2, 2, 0, 1, 1, 0, 0, 0, 0, 1, 0, 1, 0, 2, 0, 1],
  [2, 0, 1, 2, 2, 0, 2, 0, 2, 0, 0, 0, 2, 0, 1, 0, 0, 0, 1, 0, 1, 0, 1, 1, 2, 0, 1],
  [2, 2, 0, 2, 0, 2, 2, 0, 1, 0, 1, 2, 0, 1, 2, 1, 1, 2, 1, 2, 0, 2, 2, 0, 1, 0, 0]
]
def minFin3Pool : List (List Nat) := [
  [0, 2, 1, 2, 0, 0, 1, 0, 0, 1, 2, 0, 2, 1, 0, 0, 0, 1, 2, 0, 1, 0, 2, 0, 1, 0, 2],
  [0, 2, 1, 1, 2, 0, 2, 0, 1, 2, 0, 0, 2, 1, 0, 0, 2, 0, 1, 0, 0, 0, 0, 1, 1, 0, 2],
  [2, 0, 1, 2, 0, 1, 2, 0, 1, 0, 1, 2, 0, 1, 2, 0, 1, 2, 1, 2, 0, 1, 2, 0, 1, 2, 0],
  [2, 0, 1, 0, 1, 2, 1, 2, 0, 2, 0, 1, 0, 1, 2, 1, 2, 0, 2, 0, 1, 0, 1, 2, 1, 2, 0],
  [0, 1, 2, 2, 2, 0, 1, 0, 1, 2, 2, 0, 0, 1, 2, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 1, 2]
]
def minFin4Pool : List (List Nat) := [
  [0, 1, 3, 2, 1, 0, 0, 3, 3, 1, 1, 0, 2, 2, 0, 1, 1, 0, 0, 3, 0, 1, 3, 2, 3, 3, 0, 1, 3, 2, 1, 0, 3, 2, 1, 3, 2, 3, 0, 1, 1, 0, 2, 3, 3, 3, 3, 2, 2, 3, 3, 1, 3, 2, 0, 0, 1, 2, 3, 2, 1, 0, 2, 3],
  [0, 1, 3, 2, 1, 0, 2, 3, 3, 0, 1, 3, 2, 3, 3, 1, 1, 0, 2, 3, 0, 1, 3, 2, 0, 3, 0, 0, 3, 2, 1, 0, 3, 3, 1, 1, 1, 3, 0, 2, 1, 0, 2, 3, 0, 1, 3, 2, 2, 3, 3, 1, 2, 2, 3, 0, 0, 1, 3, 2, 1, 0, 2, 3],
  [0, 1, 3, 2, 1, 0, 0, 3, 3, 2, 1, 3, 2, 3, 3, 1, 1, 0, 0, 3, 0, 1, 3, 2, 2, 3, 0, 1, 3, 2, 0, 0, 3, 1, 1, 0, 3, 3, 0, 1, 1, 0, 2, 3, 1, 2, 3, 2, 2, 2, 0, 1, 3, 2, 1, 0, 3, 3, 3, 2, 1, 0, 2, 3]
]
def majFin3Pool : List (List Nat) := [
  [0, 0, 1, 0, 1, 2, 1, 0, 2, 0, 2, 1, 0, 1, 2, 1, 0, 2, 0, 2, 1, 0, 1, 2, 1, 2, 2],
  [2, 2, 1, 1, 0, 2, 2, 1, 0, 1, 2, 1, 1, 0, 2, 2, 1, 0, 2, 2, 1, 1, 0, 2, 2, 1, 0],
  [1, 2, 0, 0, 1, 2, 2, 0, 1, 1, 2, 0, 0, 1, 2, 2, 0, 1, 1, 2, 0, 0, 1, 2, 2, 0, 1],
  [1, 0, 1, 2, 0, 2, 0, 0, 0, 1, 0, 1, 2, 0, 0, 0, 0, 0, 1, 0, 1, 2, 0, 1, 0, 0, 1]
]

/-- Kernel proof (`rfl`, zero axioms) that every table in every witness pool (including
    `twoOpFin2Pool`) has exact length `n^3` and every entry strictly `< n`. -/
theorem all_witness_pools_well_formed :
    ((listAll (validTable 2 8) malFin2Pool) &&
     (listAll (validTable 2 8) pixFin2Pool) &&
     (listAll (validTable 2 8) minFin2Pool) &&
     (listAll (validTable 2 8) majFin2Pool) &&
     (listAll (validTable 2 8) twoOpFin2Pool) &&
     (listAll (validTable 3 27) malFin3Pool) &&
     (listAll (validTable 3 27) pixFin3Pool) &&
     (listAll (validTable 3 27) minFin3Pool) &&
     (listAll (validTable 3 27) majFin3Pool) &&
     (listAll (validTable 4 64) malFin4Pool) &&
     (listAll (validTable 4 64) minFin4Pool)) = true :=
  rfl


/-! ### Kernel Verification (`rfl`, ZERO Axioms!) That Every Witness Table Refutes Its Target Variety -/

def failsMalcevN (dom : List Nat) (op : Nat → Nat → Nat → Nat) : Bool :=
  listAny (fun x => listAny (fun y => !(natBeq (op x y y) x) || !(natBeq (op x x y) y)) dom) dom

def failsPixleyN (dom : List Nat) (op : Nat → Nat → Nat → Nat) : Bool :=
  failsMalcevN dom op || listAny (fun x => listAny (fun y => !(natBeq (op x y x) x)) dom) dom

def failsMinorityN (dom : List Nat) (op : Nat → Nat → Nat → Nat) : Bool :=
  failsMalcevN dom op || listAny (fun x => listAny (fun y => !(natBeq (op x y x) y)) dom) dom

def failsMajorityN (dom : List Nat) (op : Nat → Nat → Nat → Nat) : Bool :=
  listAny (fun x => listAny (fun y =>
    !(natBeq (op x x y) x) || !(natBeq (op x y x) x) || !(natBeq (op y x x) x)) dom) dom

theorem all_witness_pools_refute_varieties :
    ((listAll (fun c => failsMalcevN [0, 1] (boolOpNat c)) malFin2Pool) &&
     (listAll (fun m => failsMalcevN [0, 1, 2] (tblOp3Nat m)) malFin3Pool) &&
     (listAll (fun m => failsMalcevN [0, 1, 2, 3] (tblOp4Nat m)) malFin4Pool) &&
     (listAll (fun c => failsPixleyN [0, 1] (boolOpNat c)) pixFin2Pool) &&
     (listAll (fun m => failsPixleyN [0, 1, 2] (tblOp3Nat m)) pixFin3Pool) &&
     (listAll (fun c => failsMinorityN [0, 1] (boolOpNat c)) minFin2Pool) &&
     (listAll (fun m => failsMinorityN [0, 1, 2] (tblOp3Nat m)) minFin3Pool) &&
     (listAll (fun m => failsMinorityN [0, 1, 2, 3] (tblOp4Nat m)) minFin4Pool) &&
     (listAll (fun c => failsMajorityN [0, 1] (boolOpNat c)) majFin2Pool) &&
     (listAll (fun m => failsMajorityN [0, 1, 2] (tblOp3Nat m)) majFin3Pool)) = true :=
  rfl

/-! ### 3. Exhaustive 3-Op (≤ 3-Var) Certification Across ALL 12 Rooted Ternary Trees -/

/-- Depth-8 structural recursion over all 1,094 restricted-growth 8-tuples in `{0, 1, 2}`
    (max recursion depth = 8, zero heap list allocation). -/
def allRgf3Aux (f : List Nat → Bool) (maxNext : Nat) : Nat → List Nat → Bool
  | 0, acc => f (listRev acc)
  | n + 1, acc =>
    match maxNext with
    | 0 => allRgf3Aux f 1 n (0 :: acc)
    | 1 => allRgf3Aux f 1 n (0 :: acc) && allRgf3Aux f 2 n (1 :: acc)
    | _ => allRgf3Aux f 2 n (0 :: acc) && allRgf3Aux f 2 n (1 :: acc) && allRgf3Aux f 2 n (2 :: acc)

def countRgf3Aux (maxNext : Nat) : Nat → Nat
  | 0 => 1
  | n + 1 =>
    match maxNext with
    | 0 => countRgf3Aux 1 n
    | 1 => countRgf3Aux 1 n + countRgf3Aux 2 n
    | _ => countRgf3Aux 2 n + countRgf3Aux 2 n + countRgf3Aux 2 n

def buildTree3Z2 (orb : Nat) (s : Nat → Nat) : TerExpr :=
  match orb with

  | 0 => .app (.var (s 0)) (.var (s 1)) (.app (.var (s 2)) (.var (s 3)) (.app (.var (s 4)) (.var (s 5)) (.var (s 6))))
  | 1 => .app (.var (s 0)) (.var (s 1)) (.app (.var (s 2)) (.app (.var (s 3)) (.var (s 4)) (.var (s 5))) (.var (s 6)))
  | 2 => .app (.var (s 0)) (.var (s 1)) (.app (.app (.var (s 2)) (.var (s 3)) (.var (s 4))) (.var (s 5)) (.var (s 6)))
  | 3 => .app (.var (s 0)) (.app (.var (s 1)) (.var (s 2)) (.var (s 3))) (.app (.var (s 4)) (.var (s 5)) (.var (s 6)))
  | 4 => .app (.var (s 0)) (.app (.var (s 1)) (.var (s 2)) (.app (.var (s 3)) (.var (s 4)) (.var (s 5)))) (.var (s 6))
  | 5 => .app (.var (s 0)) (.app (.var (s 1)) (.app (.var (s 2)) (.var (s 3)) (.var (s 4))) (.var (s 5))) (.var (s 6))
  | 6 => .app (.app (.var (s 0)) (.var (s 1)) (.var (s 2))) (.var (s 3)) (.app (.var (s 4)) (.var (s 5)) (.var (s 6)))
  | _ => .var 0

def buildTree3S3 (orb : Nat) (s : Nat → Nat) : TerExpr :=
  match orb with
  | 0 => .app (.var (s 0)) (.var (s 1)) (.app (.var (s 2)) (.var (s 3)) (.app (.var (s 4)) (.var (s 5)) (.var (s 6))))
  | 1 => .app (.var (s 0)) (.var (s 1)) (.app (.var (s 2)) (.app (.var (s 3)) (.var (s 4)) (.var (s 5))) (.var (s 6)))
  | 2 => .app (.var (s 0)) (.app (.var (s 1)) (.var (s 2)) (.var (s 3))) (.app (.var (s 4)) (.var (s 5)) (.var (s 6)))
  | _ => .var 0

def buildTree4S3 (orb v0 v1 v2 v3 v4 v5 v6 v7 v8 : Nat) : TerExpr :=
  match orb with
  | 0 => .app (.var v0) (.var v1) (.app (.var v2) (.var v3) (.app (.var v4) (.var v5) (.app (.var v6) (.var v7) (.var v8))))
  | 1 => .app (.var v0) (.var v1) (.app (.var v2) (.var v3) (.app (.var v4) (.app (.var v5) (.var v6) (.var v7)) (.var v8)))
  | 2 => .app (.var v0) (.var v1) (.app (.var v2) (.app (.var v3) (.var v4) (.var v5)) (.app (.var v6) (.var v7) (.var v8)))
  | 3 => .app (.var v0) (.var v1) (.app (.var v2) (.app (.var v3) (.var v4) (.app (.var v5) (.var v6) (.var v7))) (.var v8))
  | 4 => .app (.var v0) (.var v1) (.app (.var v2) (.app (.var v3) (.app (.var v4) (.var v5) (.var v6)) (.var v7)) (.var v8))
  | 5 => .app (.var v0) (.var v1) (.app (.var v2) (.app (.app (.var v3) (.var v4) (.var v5)) (.var v6) (.var v7)) (.var v8))
  | 6 => .app (.var v0) (.var v1) (.app (.app (.var v2) (.var v3) (.var v4)) (.app (.var v5) (.var v6) (.var v7)) (.var v8))
  | 7 => .app (.var v0) (.app (.var v1) (.var v2) (.var v3)) (.app (.var v4) (.var v5) (.app (.var v6) (.var v7) (.var v8)))
  | 8 => .app (.var v0) (.app (.var v1) (.var v2) (.var v3)) (.app (.var v4) (.app (.var v5) (.var v6) (.var v7)) (.var v8))
  | 9 => .app (.var v0) (.app (.var v1) (.var v2) (.var v3)) (.app (.app (.var v4) (.var v5) (.var v6)) (.var v7) (.var v8))
  | 10 => .app (.app (.var v0) (.var v1) (.var v2)) (.app (.var v3) (.var v4) (.var v5)) (.app (.var v6) (.var v7) (.var v8))
  | _ => .var 0

def isOneOfThreeMalcev (lhs : TerExpr) (r : Nat) : Bool :=
  (terBeq lhs (.app (.var 0) (.app (.var 0) (.var 0) (.var 0)) (.app (.var 1) (.var 2) (.var 2))) && natBeq r 1) ||
  (terBeq lhs (.app (.var 0) (.var 0) (.app (.var 1) (.app (.var 2) (.var 2) (.var 2)) (.var 2))) && natBeq r 1) ||
  (terBeq lhs (.app (.var 0) (.var 0) (.app (.var 1) (.app (.var 1) (.var 1) (.var 2)) (.var 2))) && natBeq r 1)

def checkMalcevOrbit (orb : Nat) : Bool :=
  allRgf3Aux (fun seq =>
    let s := nthNat seq
    let lhs := buildTree3Z2 orb s
    let r := s 7
    !(terBeq (lhs.eval tMalNF TerExpr.var) (.var r)) ||
    isOneOfThreeMalcev lhs r ||
    listAny (fun c => satBool3 c lhs r) malFin2Pool ||
    listAny (fun m => satTbl3 m lhs r) malFin3Pool ||
    listAny (fun m => satTbl4 m lhs r) malFin4Pool) 0 8 []

def checkPixleyOrbit (orb : Nat) : Bool :=
  allRgf3Aux (fun seq =>
    let s := nthNat seq
    let lhs := buildTree3Z2 orb s
    let r := s 7
    !(terBeq (lhs.eval tPixNF TerExpr.var) (.var r)) ||
    listAny (fun c => satBool3 c lhs r) pixFin2Pool ||
    listAny (fun m => satTbl3 m lhs r) pixFin3Pool) 0 8 []

def checkMinorityOrbit (orb : Nat) : Bool :=
  allRgf3Aux (fun seq =>
    let s := nthNat seq
    let lhs := buildTree3S3 orb s
    let r := s 7
    !(terBeq (lhs.eval tMinNF TerExpr.var) (.var r)) ||
    listAny (fun c => satBool3 c lhs r) minFin2Pool ||
    listAny (fun m => satTbl3 m lhs r) minFin3Pool ||
    listAny (fun m => satTbl4 m lhs r) minFin4Pool) 0 8 []

/-- Exact count: 1,094 restricted-growth 8-tuples over `{0, 1, 2}` (`rfl`, zero axioms). -/
theorem rgf3Count_eq_1094 : countRgf3Aux 0 8 = 1094 := rfl

/-- Exhaustive kernel-checked classification of ALL (3-op, ≤3-var) Mal'cev candidates across all
    7 Z₂-orbits (= all 12 trees, 7 × 1,094 = 7,658 canonical equations): every law other than
    `{M1, M2, M3}` is refuted by `tMalNF` or by an explicit finite non-Mal'cev witness table. -/
private theorem exact_3op_3var_mal_orb0 : checkMalcevOrbit 0 = true := rfl
private theorem exact_3op_3var_mal_orb1 : checkMalcevOrbit 1 = true := rfl
private theorem exact_3op_3var_mal_orb2 : checkMalcevOrbit 2 = true := rfl
private theorem exact_3op_3var_mal_orb3 : checkMalcevOrbit 3 = true := rfl
private theorem exact_3op_3var_mal_orb4 : checkMalcevOrbit 4 = true := rfl
private theorem exact_3op_3var_mal_orb5 : checkMalcevOrbit 5 = true := rfl
private theorem exact_3op_3var_mal_orb6 : checkMalcevOrbit 6 = true := rfl

theorem exact_3op_3var_malcev_complete :
    checkMalcevOrbit 0 = true ∧ checkMalcevOrbit 1 = true ∧ checkMalcevOrbit 2 = true ∧
    checkMalcevOrbit 3 = true ∧ checkMalcevOrbit 4 = true ∧ checkMalcevOrbit 5 = true ∧
    checkMalcevOrbit 6 = true :=
  ⟨exact_3op_3var_mal_orb0, exact_3op_3var_mal_orb1, exact_3op_3var_mal_orb2,
   exact_3op_3var_mal_orb3, exact_3op_3var_mal_orb4, exact_3op_3var_mal_orb5,
   exact_3op_3var_mal_orb6⟩

private theorem exact_3op_3var_pix_orb0 : checkPixleyOrbit 0 = true := rfl
private theorem exact_3op_3var_pix_orb1 : checkPixleyOrbit 1 = true := rfl
private theorem exact_3op_3var_pix_orb2 : checkPixleyOrbit 2 = true := rfl
private theorem exact_3op_3var_pix_orb3 : checkPixleyOrbit 3 = true := rfl
private theorem exact_3op_3var_pix_orb4 : checkPixleyOrbit 4 = true := rfl
private theorem exact_3op_3var_pix_orb5 : checkPixleyOrbit 5 = true := rfl
private theorem exact_3op_3var_pix_orb6 : checkPixleyOrbit 6 = true := rfl

/-- Exhaustive kernel-checked impossibility of ANY (3-op, ≤3-var) Pixley single axiom across all
    7 Z₂-orbits (= all 12 trees). -/
theorem exact_3op_3var_pixley_impossible :
    checkPixleyOrbit 0 = true ∧ checkPixleyOrbit 1 = true ∧ checkPixleyOrbit 2 = true ∧
    checkPixleyOrbit 3 = true ∧ checkPixleyOrbit 4 = true ∧ checkPixleyOrbit 5 = true ∧
    checkPixleyOrbit 6 = true :=
  ⟨exact_3op_3var_pix_orb0, exact_3op_3var_pix_orb1, exact_3op_3var_pix_orb2,
   exact_3op_3var_pix_orb3, exact_3op_3var_pix_orb4, exact_3op_3var_pix_orb5,
   exact_3op_3var_pix_orb6⟩

private theorem exact_3op_3var_min_orb0 : checkMinorityOrbit 0 = true := rfl
private theorem exact_3op_3var_min_orb1 : checkMinorityOrbit 1 = true := rfl
private theorem exact_3op_3var_min_orb2 : checkMinorityOrbit 2 = true := rfl

/-- Exhaustive kernel-checked impossibility of ANY (3-op, ≤3-var) Minority single axiom across all
    3 S₃-orbits (= all 12 trees). -/
theorem exact_3op_3var_minority_impossible :
    checkMinorityOrbit 0 = true ∧ checkMinorityOrbit 1 = true ∧ checkMinorityOrbit 2 = true :=
  ⟨exact_3op_3var_min_orb0, exact_3op_3var_min_orb1, exact_3op_3var_min_orb2⟩

/-! ### 4. Exhaustive (4-Op, ≤ 3-Var) Majority Impossibility Across ALL 55 Rooted Trees (11 S₃-Orbits) -/

def majMidIdx : Nat → Nat
  | 0 => 1
  | 1 => 1
  | 2 => 1
  | 3 => 1
  | 4 => 1
  | 5 => 1
  | 6 => 1
  | 7 => 2
  | 8 => 2
  | 9 => 2
  | 10 => 4
  | _ => 0

/-- Kernel proof that `terLeft = 0`, `terMid = majMidIdx orb`, and `terRight = 8` for all 11 4-op S₃-orbits. -/
theorem maj4_leaf_indices_sound :
    (listAll (fun orb =>
      let e := buildTree4S3 orb 0 1 2 3 4 5 6 7 8
      natBeq (terLeft e) 0 && natBeq (terMid e) (majMidIdx orb) && natBeq (terRight e) 8) [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]) = true :=
  rfl

def checkMaj4Leaf (orb v0 v1 v2 v3 v4 v5 v6 v7 v8 : Nat) : Bool :=
  let lhs := buildTree4S3 orb v0 v1 v2 v3 v4 v5 v6 v7 v8
  !(terBeq (lhs.eval tMajNF TerExpr.var) (.var 0)) ||
  listAny (fun c => satBool3 c lhs 0) majFin2Pool ||
  listAny (fun m => satTbl3 m lhs 0) majFin3Pool

/-- Exhaustively checks all non-projection 3-variable leaf assignments for 4-op S₃-orbit `orb`:
    `v0 = 1` (WLOG since `v0 = 0` holds in `tProj0` and `1 ↔ 2` swaps `v0 = 2` to `1`),
    `v_{midIdx} ∈ {1, 2}` (since `0` holds in `tProj1`), `v8 ∈ {1, 2}` (since `0` holds in `tProj2`),
    and all remaining 6 leaves range over `{0, 1, 2}` (`2,916` checks/orbit, `32,076` non-projection
    cases covering all `108,262` symmetry-broken assignments across all 55 rooted 4-op trees). -/
def checkMaj4Orbit (orb : Nat) : Bool :=
  let m := majMidIdx orb
  let vals (idx : Nat) : List Nat := match natBeq idx m with | true => [1, 2] | false => [0, 1, 2]
  listAll (fun v1 =>
  listAll (fun v2 =>
  listAll (fun v3 =>
  listAll (fun v4 =>
  listAll (fun v5 =>
  listAll (fun v6 =>
  listAll (fun v7 =>
  listAll (fun v8 =>
    checkMaj4Leaf orb 1 v1 v2 v3 v4 v5 v6 v7 v8) [1, 2]) (vals 7)) (vals 6)) (vals 5)) (vals 4)) (vals 3)) (vals 2)) (vals 1)

private theorem exact_4op_3var_maj_orb00 : checkMaj4Orbit 0 = true := rfl
private theorem exact_4op_3var_maj_orb01 : checkMaj4Orbit 1 = true := rfl
private theorem exact_4op_3var_maj_orb02 : checkMaj4Orbit 2 = true := rfl
private theorem exact_4op_3var_maj_orb03 : checkMaj4Orbit 3 = true := rfl
private theorem exact_4op_3var_maj_orb04 : checkMaj4Orbit 4 = true := rfl
private theorem exact_4op_3var_maj_orb05 : checkMaj4Orbit 5 = true := rfl
private theorem exact_4op_3var_maj_orb06 : checkMaj4Orbit 6 = true := rfl
private theorem exact_4op_3var_maj_orb07 : checkMaj4Orbit 7 = true := rfl
private theorem exact_4op_3var_maj_orb08 : checkMaj4Orbit 8 = true := rfl
private theorem exact_4op_3var_maj_orb09 : checkMaj4Orbit 9 = true := rfl
private theorem exact_4op_3var_maj_orb10 : checkMaj4Orbit 10 = true := rfl

/-- Exhaustive kernel-checked impossibility of ANY (4-op, ≤3-var) Majority single axiom across
    ALL 11 S₃-orbits (= all 55 rooted 4-op ternary trees). Combined with
    `majority_le3op_impossible_all_vars` and `majority_4op_4var_iff`, this establishes
    `(4 ops, 4 vars)` as lexicographically optimal for Majority algebras (minimum operators
    across all variable counts, and minimum variables at 4 ops). -/
theorem exact_4op_3var_majority_impossible :
    checkMaj4Orbit 0 = true ∧ checkMaj4Orbit 1 = true ∧ checkMaj4Orbit 2 = true ∧
    checkMaj4Orbit 3 = true ∧ checkMaj4Orbit 4 = true ∧ checkMaj4Orbit 5 = true ∧
    checkMaj4Orbit 6 = true ∧ checkMaj4Orbit 7 = true ∧ checkMaj4Orbit 8 = true ∧
    checkMaj4Orbit 9 = true ∧ checkMaj4Orbit 10 = true :=
  ⟨exact_4op_3var_maj_orb00, exact_4op_3var_maj_orb01, exact_4op_3var_maj_orb02,
   exact_4op_3var_maj_orb03, exact_4op_3var_maj_orb04, exact_4op_3var_maj_orb05,
   exact_4op_3var_maj_orb06, exact_4op_3var_maj_orb07, exact_4op_3var_maj_orb08,
   exact_4op_3var_maj_orb09, exact_4op_3var_maj_orb10⟩

/-! ### 5. Complete 2-Op Ternary Classification Across ALL Variable Counts (All 203 RGF Tuples!) -/

def listNatBeq : List Nat → List Nat → Bool
  | [], [] => true
  | [], _ :: _ => false
  | _ :: _, [] => false
  | x :: xs, y :: ys => natBeq x y && listNatBeq xs ys

def nonFresh2OpCollapses : List (List Nat) := [
  [0, 0, 0, 1, 2, 1], [0, 0, 1, 0, 2, 1], [0, 0, 1, 1, 2, 1],
  [0, 0, 1, 2, 3, 1], [0, 0, 1, 2, 3, 2], [0, 1, 0, 2, 3, 2],
  [0, 1, 1, 2, 3, 2], [0, 1, 2, 0, 3, 2], [0, 1, 2, 1, 3, 2],
  [0, 1, 2, 2, 3, 2], [0, 1, 2, 3, 0, 3], [0, 1, 2, 3, 1, 2],
  [0, 1, 2, 3, 2, 3], [0, 1, 2, 3, 3, 2], [0, 1, 2, 3, 4, 2],
  [0, 1, 2, 3, 4, 3]
]

/-- Explicit zero-axiom singleton-collapse proofs for all 9 canonical non-fresh 2-op collapse classes
    (the remaining 7 of the 16 are exact `(0 1)` argument swaps of these 9). -/
theorem collapse_2op_C0 {α : Type} (t : α → α → α → α)
    (ax : ∀ x y z : α, t x x (t x y z) = y) : ∀ a b : α, a = b := fun a b => by
  have h3 : ∀ c : α, t a a c = a := fun c => by
    have hc := ax a c a
    calc t a a c = t a a (t a a (t a c a)) := congrArg (t a a) hc.symm
      _ = a := ax a a (t a c a)
  calc a = t a a (t a b a) := (h3 (t a b a)).symm
    _ = b := ax a b a

theorem collapse_2op_C1 {α : Type} (t : α → α → α → α)
    (ax : ∀ x y z : α, t x x (t y y z) = y) : ∀ a b : α, a = b := fun a b => by
  have h : ∀ u : α, t b b b = u := fun u => by
    have h1 := ax b u (t b b a)
    have h2 := ax u b a
    rw [h2] at h1; exact h1
  exact (h a).symm.trans (h b)

theorem collapse_2op_C2 {α : Type} (t : α → α → α → α)
    (ax : ∀ x y z w : α, t x x (t y z w) = y) : ∀ a b : α, a = b :=
  collapse_2op_C1 t (fun x y z => ax x y y z)

theorem collapse_2op_C4 {α : Type} (t : α → α → α → α)
    (ax : ∀ x y z w : α, t x y (t x z w) = z) : ∀ a b : α, a = b := fun a b => by
  have h3 : ∀ c : α, t a a c = a := fun c => by
    have hc := ax a a c a
    calc t a a c = t a a (t a a (t a c a)) := congrArg (t a a) hc.symm
      _ = a := ax a a a (t a c a)
  calc a = t a a (t a b a) := (h3 (t a b a)).symm
    _ = b := ax a a b a

theorem collapse_2op_C5 {α : Type} (t : α → α → α → α)
    (ax : ∀ x y z w : α, t x y (t y z w) = z) : ∀ a b : α, a = b :=
  collapse_2op_C0 t (fun x y z => ax x x y z)

theorem collapse_2op_C6 {α : Type} (t : α → α → α → α)
    (ax : ∀ x y z w : α, t x y (t z z w) = z) : ∀ a b : α, a = b :=
  collapse_2op_C1 t (fun x y z => ax x x y z)

theorem collapse_2op_C7 {α : Type} (t : α → α → α → α)
    (ax : ∀ x y z w : α, t x y (t z w x) = w) : ∀ a b : α, a = b := fun a b => by
  have h3 : ∀ u v : α, t u v v = v := fun u v => by
    have h1 : t v v (t v u v) = u := ax v v v u
    have h2 : t (t v u v) v u = v := by
      have hx := ax (t v u v) v v v
      rw [h1] at hx; exact hx
    have hx := ax u v (t v u v) v
    rw [h2] at hx; exact hx
  have hmid : t a b a = a := by
    have hx := ax a b a a
    rw [h3 a a] at hx; exact hx
  calc a = t a a a := (h3 a a).symm
    _ = t a a (t a b a) := congrArg (t a a) hmid.symm
    _ = b := ax a a a b

theorem collapse_2op_C8 {α : Type} (t : α → α → α → α)
    (ax : ∀ x y z w : α, t x y (t z w z) = w) : ∀ a b : α, a = b := fun a b => by
  let k := t a b a
  have hk : ∀ x y : α, t x y k = b := fun x y => ax x y a b
  have hab : t a a b = a := by
    have h1 := ax a a k a
    rw [hk k a] at h1; exact h1
  have hak : t a a k = a := by
    have h1 := ax a a (t a k a) a
    have hk2 : ∀ x y : α, t x y (t a k a) = k := fun x y => ax x y a k
    rw [hk2 (t a k a) a] at h1
    exact h1
  exact hak.symm.trans (hk a a)

theorem collapse_2op_C9 {α : Type} (t : α → α → α → α)
    (ax : ∀ x y z w u : α, t x y (t z w u) = z) : ∀ a b : α, a = b :=
  collapse_2op_C2 t (fun x y z w => ax x x y z w)

def terHasVar (v : Nat) : TerExpr → Bool
  | .var i => natBeq i v
  | .app a b c => terHasVar v a || terHasVar v b || terHasVar v c

private theorem eval_eq_of_not_hasVar {α : Type} (t : α → α → α → α)
    (e : TerExpr) (r : Nat) (h : terHasVar r e = false)
    (env1 env2 : Nat → α) (heq : ∀ i, i ≠ r → env1 i = env2 i) :
    e.eval t env1 = e.eval t env2 := by
  induction e with
  | var i =>
    have hne : i ≠ r := fun he => by
      subst he
      change natBeq i i = false at h
      rw [natBeq_refl i] at h; cases h
    exact heq i hne
  | app a b c iha ihb ihc =>
    change (terHasVar r a || terHasVar r b || terHasVar r c) = false at h
    cases ha : terHasVar r a
    · cases hb : terHasVar r b
      · cases hc : terHasVar r c
        · exact by
            change t (a.eval t env1) (b.eval t env1) (c.eval t env1) =
                   t (a.eval t env2) (b.eval t env2) (c.eval t env2)
            rw [iha ha, ihb hb, ihc hc]
        · rw [ha, hb, hc] at h; cases h
      · rw [ha, hb] at h; cases h
    · rw [ha] at h; cases h

/-- Universal fresh-RHS singleton collapse (zero axioms!). -/
theorem fresh_rhs_collapse {α : Type} (t : α → α → α → α) (lhs : TerExpr) (r : Nat)
    (hfresh : terHasVar r lhs = false)
    (ax : ∀ env : Nat → α, lhs.eval t env = env r) : ∀ a b : α, a = b := fun a b => by
  let env1 : Nat → α := fun _ => a
  let env2 : Nat → α := fun i => match natBeq i r with | true => b | false => a
  have h1 : lhs.eval t env1 = a := ax env1
  have h2 : lhs.eval t env2 = b := by
    have ha := ax env2
    change lhs.eval t env2 = (match natBeq r r with | true => b | false => a) at ha
    rw [natBeq_refl r] at ha
    exact ha
  have hsame : lhs.eval t env1 = lhs.eval t env2 :=
    eval_eq_of_not_hasVar t lhs r hfresh env1 env2 (fun i hi => by
      change a = (match natBeq i r with | true => b | false => a)
      cases hq : natBeq i r
      · rfl
      · exact absurd (eq_of_natBeq hq) hi)
  exact h1.symm.trans (hsame.trans h2)

/-- Depth-6 structural recursion over all 203 restricted-growth 6-tuples in `{0..5}` (zero `maxRecDepth`, zero axioms). -/
def allRgf6Aux (f : List Nat → Bool) (maxNext : Nat) : Nat → List Nat → Bool
  | 0, acc => f (listRev acc)
  | n + 1, acc =>
    match maxNext with
    | 0 => allRgf6Aux f 1 n (0 :: acc)
    | 1 => allRgf6Aux f 1 n (0 :: acc) && allRgf6Aux f 2 n (1 :: acc)
    | 2 => allRgf6Aux f 2 n (0 :: acc) && allRgf6Aux f 2 n (1 :: acc) && allRgf6Aux f 3 n (2 :: acc)
    | 3 => allRgf6Aux f 3 n (0 :: acc) && allRgf6Aux f 3 n (1 :: acc) && allRgf6Aux f 3 n (2 :: acc) && allRgf6Aux f 4 n (3 :: acc)
    | 4 => allRgf6Aux f 4 n (0 :: acc) && allRgf6Aux f 4 n (1 :: acc) && allRgf6Aux f 4 n (2 :: acc) && allRgf6Aux f 4 n (3 :: acc) && allRgf6Aux f 5 n (4 :: acc)
    | _ => allRgf6Aux f 5 n (0 :: acc) && allRgf6Aux f 5 n (1 :: acc) && allRgf6Aux f 5 n (2 :: acc) && allRgf6Aux f 5 n (3 :: acc) && allRgf6Aux f 5 n (4 :: acc) && allRgf6Aux f 5 n (5 :: acc)

def countRgf6Aux (maxNext : Nat) : Nat → Nat
  | 0 => 1
  | n + 1 =>
    match maxNext with
    | 0 => countRgf6Aux 1 n
    | 1 => countRgf6Aux 1 n + countRgf6Aux 2 n
    | 2 => countRgf6Aux 2 n + countRgf6Aux 2 n + countRgf6Aux 3 n
    | 3 => countRgf6Aux 3 n + countRgf6Aux 3 n + countRgf6Aux 3 n + countRgf6Aux 4 n
    | 4 => countRgf6Aux 4 n + countRgf6Aux 4 n + countRgf6Aux 4 n + countRgf6Aux 4 n + countRgf6Aux 5 n
    | _ => countRgf6Aux 5 n + countRgf6Aux 5 n + countRgf6Aux 5 n + countRgf6Aux 5 n + countRgf6Aux 5 n + countRgf6Aux 5 n

/-- Complete kernel-checked partition (`rfl`) of ALL 203 2-op ternary RGF tuples
    (covering ALL variable counts up to 6, hence ALL 117 $S_3$-classes of 2-op ternary laws):
    every tuple is either (1) satisfied by one of 6 `Fin 2` models (133 tuples), (2) fresh-RHS
    collapsing (52 tuples), (3) one of the 16 proven non-fresh collapse patterns, OR (4) one of
    the 2 exact `(0 1)`-mirror representatives of the UNIQUE 2-op Austin law `t x y (t x z x) = z`. -/
theorem exact_2op_all_203_partition :
    countRgf6Aux 0 6 = 203 ∧
    allRgf6Aux (fun seq =>
      let s := nthNat seq
      let lhs : TerExpr := .app (.var (s 0)) (.var (s 1)) (.app (.var (s 2)) (.var (s 3)) (.var (s 4)))
      let r := s 5
      !(terHasVar r lhs) ||
      listAny (fun p => listNatBeq p seq) nonFresh2OpCollapses ||
      listNatBeq seq [0, 1, 0, 2, 0, 2] || listNatBeq seq [0, 1, 2, 1, 1, 2] ||
      listAny (fun c => satBoolV (listMax seq + 1) c lhs r) twoOpFin2Pool) 0 6 [] = true :=
  ⟨rfl, rfl⟩

/-! ### Compile-Time Zero-Axiom Verification (`#guard_msgs in #print axioms`, 100% Public Coverage) -/

/-- info: 'TabulaRasa.Discovered.TernaryLowerBounds.two_sided_app_app_impossible_idempotent' does not depend on any axioms -/
#guard_msgs in #print axioms two_sided_app_app_impossible_idempotent
/-- info: 'TabulaRasa.Discovered.TernaryLowerBounds.natBeq_refl' does not depend on any axioms -/
#guard_msgs in #print axioms natBeq_refl
/-- info: 'TabulaRasa.Discovered.TernaryLowerBounds.eq_of_natBeq' does not depend on any axioms -/
#guard_msgs in #print axioms eq_of_natBeq
/-- info: 'TabulaRasa.Discovered.TernaryLowerBounds.terBeq_refl' does not depend on any axioms -/
#guard_msgs in #print axioms terBeq_refl
/-- info: 'TabulaRasa.Discovered.TernaryLowerBounds.eq_of_terBeq' does not depend on any axioms -/
#guard_msgs in #print axioms eq_of_terBeq
/-- info: 'TabulaRasa.Discovered.TernaryLowerBounds.tMalNF_isMalcev' does not depend on any axioms -/
#guard_msgs in #print axioms tMalNF_isMalcev
/-- info: 'TabulaRasa.Discovered.TernaryLowerBounds.tPixNF_isPixley' does not depend on any axioms -/
#guard_msgs in #print axioms tPixNF_isPixley
/-- info: 'TabulaRasa.Discovered.TernaryLowerBounds.tMinNF_isMinority' does not depend on any axioms -/
#guard_msgs in #print axioms tMinNF_isMinority
/-- info: 'TabulaRasa.Discovered.TernaryLowerBounds.tMajNF_isMajority' does not depend on any axioms -/
#guard_msgs in #print axioms tMajNF_isMajority
/-- info: 'TabulaRasa.Discovered.TernaryLowerBounds.majority_le3op_impossible_all_vars' depends on axioms: [propext] -/
#guard_msgs in #print axioms majority_le3op_impossible_all_vars
/-- info: 'TabulaRasa.Discovered.TernaryLowerBounds.all_witness_pools_well_formed' does not depend on any axioms -/
#guard_msgs in #print axioms all_witness_pools_well_formed
/-- info: 'TabulaRasa.Discovered.TernaryLowerBounds.all_witness_pools_refute_varieties' does not depend on any axioms -/
#guard_msgs in #print axioms all_witness_pools_refute_varieties
/-- info: 'TabulaRasa.Discovered.TernaryLowerBounds.rgf3Count_eq_1094' does not depend on any axioms -/
#guard_msgs in #print axioms rgf3Count_eq_1094
/-- info: 'TabulaRasa.Discovered.TernaryLowerBounds.exact_3op_3var_malcev_complete' does not depend on any axioms -/
#guard_msgs in #print axioms exact_3op_3var_malcev_complete
/-- info: 'TabulaRasa.Discovered.TernaryLowerBounds.exact_3op_3var_pixley_impossible' does not depend on any axioms -/
#guard_msgs in #print axioms exact_3op_3var_pixley_impossible
/-- info: 'TabulaRasa.Discovered.TernaryLowerBounds.exact_3op_3var_minority_impossible' does not depend on any axioms -/
#guard_msgs in #print axioms exact_3op_3var_minority_impossible
/-- info: 'TabulaRasa.Discovered.TernaryLowerBounds.maj4_leaf_indices_sound' does not depend on any axioms -/
#guard_msgs in #print axioms maj4_leaf_indices_sound
/-- info: 'TabulaRasa.Discovered.TernaryLowerBounds.exact_4op_3var_majority_impossible' does not depend on any axioms -/
#guard_msgs in #print axioms exact_4op_3var_majority_impossible
/-- info: 'TabulaRasa.Discovered.TernaryLowerBounds.collapse_2op_C0' does not depend on any axioms -/
#guard_msgs in #print axioms collapse_2op_C0
/-- info: 'TabulaRasa.Discovered.TernaryLowerBounds.collapse_2op_C1' does not depend on any axioms -/
#guard_msgs in #print axioms collapse_2op_C1
/-- info: 'TabulaRasa.Discovered.TernaryLowerBounds.collapse_2op_C2' does not depend on any axioms -/
#guard_msgs in #print axioms collapse_2op_C2
/-- info: 'TabulaRasa.Discovered.TernaryLowerBounds.collapse_2op_C4' does not depend on any axioms -/
#guard_msgs in #print axioms collapse_2op_C4
/-- info: 'TabulaRasa.Discovered.TernaryLowerBounds.collapse_2op_C5' does not depend on any axioms -/
#guard_msgs in #print axioms collapse_2op_C5
/-- info: 'TabulaRasa.Discovered.TernaryLowerBounds.collapse_2op_C6' does not depend on any axioms -/
#guard_msgs in #print axioms collapse_2op_C6
/-- info: 'TabulaRasa.Discovered.TernaryLowerBounds.collapse_2op_C7' does not depend on any axioms -/
#guard_msgs in #print axioms collapse_2op_C7
/-- info: 'TabulaRasa.Discovered.TernaryLowerBounds.collapse_2op_C8' does not depend on any axioms -/
#guard_msgs in #print axioms collapse_2op_C8
/-- info: 'TabulaRasa.Discovered.TernaryLowerBounds.collapse_2op_C9' does not depend on any axioms -/
#guard_msgs in #print axioms collapse_2op_C9
/-- info: 'TabulaRasa.Discovered.TernaryLowerBounds.fresh_rhs_collapse' does not depend on any axioms -/
#guard_msgs in #print axioms fresh_rhs_collapse
/-- info: 'TabulaRasa.Discovered.TernaryLowerBounds.exact_2op_all_203_partition' does not depend on any axioms -/
#guard_msgs in #print axioms exact_2op_all_203_partition

end TabulaRasa.Discovered.TernaryLowerBounds

import Discovered.TernaryLowerBounds

/-!
# TabulaRasa v3 — Universal (`∀`) Semantic Lower-Bound & Classification Theorems

100% standalone, **zero-Mathlib, zero-`sorry`, zero-`native_decide`** Lean 4 proofs bridging
every computational lower-bound certificate in `Discovered.TernaryLowerBounds` to true
universally quantified mathematical (`∀`) theorems, PLUS two new universal impossibility
theorems closing every remaining gap in our Ternary Single-Axiom Optimality Table:

1. **Universal $\le 3$-Variable Heap Impossibility at ANY Operator Count (`heap_le3var_impossible_all_ops` & `heap_le3vars_impossible_all_ops`):**
   Formalizes the 10-point Steiner Quadruple System `SQS(10)` (30 quadruples on `Fin 10`,
   covering all 120 triples). Every 3 points generate a 4-point Boolean Abelian Heap
   (`Fin 4, x ⊕ y ⊕ z`), so `SQS(10)` satisfies EVERY $\le 3$-variable identity (at ANY
   operator count, absorption `L = x` OR two-sided `L = R`) valid in all Abelian Heaps
   (hence also all Non-Abelian Heaps), yet fails global para-associativity at `(0, 1, 0, 2, 3)`
   (`6 ≠ 8`). Combined with `even_op_parity_obstruction` and `abelian_heap_3op_4var_1255_iff`,
   this proves `(3 ops, 4 vars)` is **truly globally optimal** for Abelian Heaps over ALL
   operator counts AND ALL variable counts!

2. **100% Lean-Kernel-Certified 3-Op Non-Abelian Heap Impossibility Across ALL Variable Counts (`heap_3op_impossible_all_vars`):**
   Proves universally over ALL `lhs : TerExpr` with `lhs.opCount = 3` and ALL `r : Nat`
   (**unbounded variable count!**):
   - Step 1 (`heap_op_var_ceiling`): Over `(Int, fun a b c => a - b + c)`, every `k`-op
     absorption identity `lhs = .var r` has all variables inside `r :: negVars lhs` of length
     `≤ k + 1` (`≤ 4` variables for `k = 3`).
   - Step 2: Across all 7 $\mathbb{Z}_2$-tree-orbits (= all 12 rooted 3-op trees) × all 2,795
     4-var RGFs, every law surviving `tIntHeap` and 6 evaluations on `tS3Heap` (`S₃` on `Fin 6`)
     is refuted by one of 6 `Fin 2` or 4 `Fin 3` verified non-Heap witness tables.

3. **Universal (`∀`) Semantic Bridges for ALL Lower-Bound Classifications:**
   - `malcev_3op_le3vars_complete_sem`: ∀ 3-op `lhs`, `r` using ≤ 3 distinct vars, every
     Mal'cev-valid law is either Z₂/alpha-equivalent to `{M1, M2, M3}` or admits a finite
     non-Mal'cev countermodel `(Fin n, t)`.
   - `pixley_3op_le3vars_impossible_sem`: ∀ 3-op `lhs`, `r` using ≤ 3 distinct vars, every
     Pixley-valid law admits a finite non-Pixley countermodel.
   - `minority_3op_le3vars_impossible_sem`: ∀ 3-op `lhs`, `r` using ≤ 3 distinct vars, every
     Minority-valid law admits a finite non-Minority countermodel.
   - `majority_4op_le3vars_impossible_sem`: ∀ 4-op `lhs`, `r` using ≤ 3 distinct vars (across
     ALL 55 rooted 4-op trees), every Majority-valid law admits a finite non-Majority countermodel.
   - `two_op_all_austin_unique_sem`: ∀ 2-op `lhs`, `r` (UNBOUNDED variable count!), every 2-op
     absorption law either admits a `Fin 2` model, forces unconditional singleton collapse
     (`fresh_rhs_collapse` or `collapse_2op_C0..C9`), or is S₃/alpha-equivalent to the UNIQUE
     2-op Austin law `t x y (t x z x) = z`.

Every public theorem in this file is checked at compile time via `#guard_msgs in #print axioms`
(zero `Classical.choice`, zero `Quot.sound`, zero `sorry`, zero `native_decide`).
-/

namespace TabulaRasa.Discovered.TernarySemanticBounds

open TabulaRasa.Discovered.TernaryAustin (TerExpr)
open TabulaRasa.Discovered.TernaryLowerBounds

/-! ### Part 1: Zero-Axiom List, Renaming, Symmetry & Table-Soundness Infrastructure -/

inductive InList {α : Type} : α → List α → Prop where
  | head (x : α) (xs : List α) : InList x (x :: xs)
  | tail {x y : α} {xs : List α} : InList x xs → InList x (y :: xs)

private theorem listAll_sound {α : Type} {p : α → Bool} {xs : List α}
    (h : listAll p xs = true) : ∀ x, InList x xs → p x = true := by
  induction xs with
  | nil => intro x hx; cases hx
  | cons y ys ih =>
    intro x hx
    change (p y && listAll p ys) = true at h
    cases hy : p y
    · rw [hy] at h; cases h
    · rw [hy] at h
      cases hx with
      | head => exact hy
      | tail htl => exact ih h x htl

private theorem listAny_sound {α : Type} {p : α → Bool} {xs : List α}
    (h : listAny p xs = true) : ∃ x, InList x xs ∧ p x = true := by
  induction xs with
  | nil => cases h
  | cons y ys ih =>
    change (p y || listAny p ys) = true at h
    cases hy : p y
    · rw [hy] at h
      obtain ⟨x, hx, hpx⟩ := ih h
      exact ⟨x, InList.tail hx, hpx⟩
    · exact ⟨y, InList.head y ys, hy⟩

private theorem natLt_zero_false {n : Nat} (h : natLt n 0 = true) : False := by
  cases n <;> cases h

private theorem splitBoolAnd {a b : Bool} (h : (a && b) = true) : a = true ∧ b = true := by
  cases a <;> cases b <;> first | exact ⟨rfl, rfl⟩ | cases h

private theorem splitBoolOr {a b : Bool} (h : (a || b) = true) : a = true ∨ b = true := by
  cases a
  · exact Or.inr h
  · exact Or.inl rfl

private theorem lt_of_natLt {m n : Nat} (h : natLt m n = true) : m < n := by
  induction m generalizing n with
  | zero =>
    cases n with
    | zero => cases h
    | succ k => exact Nat.zero_lt_succ k
  | succ k ih =>
    cases n with
    | zero => cases h
    | succ j => exact Nat.succ_lt_succ (ih h)

private theorem natLt_of_lt {m n : Nat} (h : m < n) : natLt m n = true := by
  induction m generalizing n with
  | zero =>
    cases n with
    | zero => cases h
    | succ _ => rfl
  | succ k ih =>
    cases n with
    | zero => cases h
    | succ j => exact ih (Nat.lt_of_succ_lt_succ h)

private theorem nthNat_lt_of_all_lt {n : Nat} {tbl : List Nat}
    (hall : listAll (fun v => natLt v n) tbl = true) (hpos : 0 < n) (i : Nat) :
    nthNat tbl i < n := by
  induction tbl generalizing i with
  | nil => exact hpos
  | cons x xs ih =>
    change (natLt x n && listAll (fun v => natLt v n) xs) = true at hall
    cases hx : natLt x n
    · rw [hx] at hall; cases hall
    · rw [hx] at hall
      cases i with
      | zero => exact lt_of_natLt hx
      | succ k => exact ih hall k

private theorem all_lt_of_validTable {n len : Nat} {tbl : List Nat}
    (hv : validTable n len tbl = true) : listAll (fun v => natLt v n) tbl = true := by
  unfold validTable at hv
  cases h1 : natBeq (listLen tbl) len
  · rw [h1] at hv; cases hv
  · rw [h1] at hv; exact hv

def finOp2 (tbl : List Nat) (hv : validTable 2 8 tbl = true) (a b c : Fin 2) : Fin 2 :=
  ⟨boolOpNat tbl a.val b.val c.val,
   nthNat_lt_of_all_lt (all_lt_of_validTable hv) (Nat.zero_lt_succ 1) _⟩

def finOp3 (tbl : List Nat) (hv : validTable 3 27 tbl = true) (a b c : Fin 3) : Fin 3 :=
  ⟨tblOp3Nat tbl a.val b.val c.val,
   nthNat_lt_of_all_lt (all_lt_of_validTable hv) (Nat.zero_lt_succ 2) _⟩

def finOp4 (tbl : List Nat) (hv : validTable 4 64 tbl = true) (a b c : Fin 4) : Fin 4 :=
  ⟨tblOp4Nat tbl a.val b.val c.val,
   nthNat_lt_of_all_lt (all_lt_of_validTable hv) (Nat.zero_lt_succ 3) _⟩

def terVarsBelow (k : Nat) : TerExpr → Bool
  | .var i     => natLt i k
  | .app a b c => terVarsBelow k a && terVarsBelow k b && terVarsBelow k c

def terRename (f : Nat → Nat) : TerExpr → TerExpr
  | .var i     => .var (f i)
  | .app a b c => .app (terRename f a) (terRename f b) (terRename f c)

theorem eval_terRename {α : Type} (t : α → α → α → α) (f : Nat → Nat) (env : Nat → α) (e : TerExpr) :
    (terRename f e).eval t env = e.eval t (fun i => env (f i)) := by
  induction e with
  | var _ => rfl
  | app a b c iha ihb ihc =>
    change t ((terRename f a).eval t env) ((terRename f b).eval t env) ((terRename f c).eval t env) =
           t (a.eval t (fun i => env (f i))) (b.eval t (fun i => env (f i))) (c.eval t (fun i => env (f i)))
    rw [iha, ihb, ihc]

def terVarsInList (vs : List Nat) : TerExpr → Bool
  | .var i     => listAny (natBeq i) vs
  | .app a b c => terVarsInList vs a && terVarsInList vs b && terVarsInList vs c

private theorem eval_eq_on_vars {α : Type} (t : α → α → α → α) (vs : List Nat)
    (env1 env2 : Nat → α) (heq : ∀ v, InList v vs → env1 v = env2 v)
    (e : TerExpr) (hin : terVarsInList vs e = true) :
    e.eval t env1 = e.eval t env2 := by
  induction e with
  | var i =>
    obtain ⟨v, hv, hbv⟩ := listAny_sound hin
    have hieq : i = v := eq_of_natBeq hbv
    rw [hieq]; exact heq v hv
  | app a b c iha ihb ihc =>
    change (terVarsInList vs a && terVarsInList vs b && terVarsInList vs c) = true at hin
    cases ha : terVarsInList vs a
    · rw [ha] at hin; cases hin
    · cases hb : terVarsInList vs b
      · rw [ha, hb] at hin; cases hin
      · rw [ha, hb] at hin
        change t (a.eval t env1) (b.eval t env1) (c.eval t env1) =
               t (a.eval t env2) (b.eval t env2) (c.eval t env2)
        rw [iha ha, ihb hb, ihc hin]

/-- Predicate asserting that `lhs` and `r` collectively mention at most `k` distinct variables
    (using arbitrary `Nat` variable indices — not restricted to `0 .. k - 1`). -/
def UsesAtMostVars (k : Nat) (lhs : TerExpr) (r : Nat) : Prop :=
  ∃ vs : List Nat, listLen vs ≤ k ∧ terVarsInList vs lhs = true ∧ listAny (natBeq r) vs = true

/-- Predicate asserting that `lhs` and `rhs` collectively mention at most `k` distinct variables. -/
def PairUsesAtMostVars (k : Nat) (lhs rhs : TerExpr) : Prop :=
  ∃ vs : List Nat, listLen vs ≤ k ∧ terVarsInList vs lhs = true ∧ terVarsInList vs rhs = true

/-! ### Part 2: $\mathbb{Z}_2$ Reversal and $S_3$ Argument-Permutation Symmetries -/

def terRev : TerExpr → TerExpr
  | .var i     => .var i
  | .app a b c => .app (terRev c) (terRev b) (terRev a)

def revOp {α : Type} (t : α → α → α → α) (a b c : α) : α := t c b a

theorem eval_terRev {α : Type} (t : α → α → α → α) (env : Nat → α) (e : TerExpr) :
    (terRev e).eval t env = e.eval (revOp t) env := by
  induction e with
  | var _ => rfl
  | app a b c iha ihb ihc =>
    change t ((terRev c).eval t env) ((terRev b).eval t env) ((terRev a).eval t env) =
           t (c.eval (revOp t) env) (b.eval (revOp t) env) (a.eval (revOp t) env)
    rw [iha, ihb, ihc]

private theorem isMalcev_rev {α : Type} {t : α → α → α → α} (h : IsMalcev t) : IsMalcev (revOp t) :=
  ⟨fun x y => h.2 y x, fun x y => h.1 y x⟩

private theorem isPixley_rev {α : Type} {t : α → α → α → α} (h : IsPixley t) : IsPixley (revOp t) :=
  ⟨isMalcev_rev h.1, fun x y => h.2 x y⟩

private theorem isHeap_rev {α : Type} {t : α → α → α → α} (h : IsHeap t) : IsHeap (revOp t) :=
  ⟨isMalcev_rev h.1, fun a b c d e => (h.2 e d c b a).symm⟩

private theorem terRev_invol (e : TerExpr) : terRev (terRev e) = e := by
  induction e with
  | var _ => rfl
  | app a b c iha ihb ihc =>
    change TerExpr.app (terRev (terRev a)) (terRev (terRev b)) (terRev (terRev c)) = .app a b c
    rw [iha, ihb, ihc]

private theorem terVarsInList_rev (vs : List Nat) (e : TerExpr) :
    terVarsInList vs (terRev e) = terVarsInList vs e := by
  induction e with
  | var _ => rfl
  | app a b c iha ihb ihc =>
    change (terVarsInList vs (terRev c) && terVarsInList vs (terRev b) && terVarsInList vs (terRev a)) =
           (terVarsInList vs a && terVarsInList vs b && terVarsInList vs c)
    rw [iha, ihb, ihc]
    cases terVarsInList vs a <;> cases terVarsInList vs b <;> cases terVarsInList vs c <;> rfl

inductive S3Perm where
  | p012 | p021 | p102 | p120 | p201 | p210

def applyS3Op {α : Type} (p : S3Perm) (t : α → α → α → α) (a b c : α) : α :=
  match p with
  | .p012 => t a b c
  | .p021 => t a c b
  | .p102 => t b a c
  | .p120 => t b c a
  | .p201 => t c a b
  | .p210 => t c b a

def terPerm (p : S3Perm) : TerExpr → TerExpr
  | .var i => .var i
  | .app a b c =>
    match p with
    | .p012 => .app (terPerm p a) (terPerm p b) (terPerm p c)
    | .p021 => .app (terPerm p a) (terPerm p c) (terPerm p b)
    | .p102 => .app (terPerm p b) (terPerm p a) (terPerm p c)
    | .p120 => .app (terPerm p b) (terPerm p c) (terPerm p a)
    | .p201 => .app (terPerm p c) (terPerm p a) (terPerm p b)
    | .p210 => .app (terPerm p c) (terPerm p b) (terPerm p a)

def s3Inv : S3Perm → S3Perm
  | .p012 => .p012
  | .p021 => .p021
  | .p102 => .p102
  | .p120 => .p201
  | .p201 => .p120
  | .p210 => .p210

def s3Comp (q p : S3Perm) : S3Perm :=
  match q, p with
  | .p012, x => x
  | x, .p012 => x
  | .p021, .p021 => .p012 | .p021, .p102 => .p120 | .p021, .p120 => .p102 | .p021, .p201 => .p210 | .p021, .p210 => .p201
  | .p102, .p021 => .p201 | .p102, .p102 => .p012 | .p102, .p120 => .p210 | .p102, .p201 => .p021 | .p102, .p210 => .p120
  | .p120, .p021 => .p210 | .p120, .p102 => .p021 | .p120, .p120 => .p201 | .p120, .p201 => .p012 | .p120, .p210 => .p102
  | .p201, .p021 => .p102 | .p201, .p102 => .p210 | .p201, .p120 => .p012 | .p201, .p201 => .p120 | .p201, .p210 => .p021
  | .p210, .p021 => .p120 | .p210, .p102 => .p201 | .p210, .p120 => .p021 | .p210, .p201 => .p102 | .p210, .p210 => .p012

theorem eval_terPerm {α : Type} (p : S3Perm) (t : α → α → α → α) (env : Nat → α) (e : TerExpr) :
    (terPerm p e).eval t env = e.eval (applyS3Op p t) env := by
  induction e with
  | var _ => rfl
  | app a b c iha ihb ihc =>
    cases p <;> (
      change t _ _ _ = t _ _ _
      rw [iha, ihb, ihc])

private theorem terPerm_comp (q p : S3Perm) (e : TerExpr) :
    terPerm q (terPerm p e) = terPerm (s3Comp q p) e := by
  induction e with
  | var _ => rfl
  | app a b c iha ihb ihc =>
    cases q <;> cases p <;> simp only [terPerm, s3Comp] at * <;> rw [iha, ihb, ihc]

private theorem applyS3Op_inv {α : Type} (p : S3Perm) (t : α → α → α → α) (a b c : α) :
    applyS3Op p (applyS3Op (s3Inv p) t) a b c = t a b c := by
  cases p <;> rfl

private theorem isMinority_perm {α : Type} (p : S3Perm) {t : α → α → α → α} (h : IsMinority t) :
    IsMinority (applyS3Op p t) := by
  rcases h with ⟨⟨hL, hR⟩, hM⟩
  cases p with
  | p012 => exact ⟨⟨hL, hR⟩, hM⟩
  | p021 => exact ⟨⟨hL, hM⟩, hR⟩
  | p102 => exact ⟨⟨fun x y => hM y x, hR⟩, fun x y => hL y x⟩
  | p120 => exact ⟨⟨fun x y => hR y x, hM⟩, fun x y => hL y x⟩
  | p201 => exact ⟨⟨fun x y => hM y x, fun x y => hL y x⟩, hR⟩
  | p210 => exact ⟨⟨fun x y => hR y x, fun x y => hL y x⟩, hM⟩

private theorem isMajority_perm {α : Type} (p : S3Perm) {t : α → α → α → α} (h : IsMajority t) :
    IsMajority (applyS3Op p t) := by
  rcases h with ⟨h1, h2, h3⟩
  cases p with
  | p012 => exact ⟨h1, h2, h3⟩
  | p021 => exact ⟨h2, h1, h3⟩
  | p102 => exact ⟨h1, h3, h2⟩
  | p120 => exact ⟨h2, h3, h1⟩
  | p201 => exact ⟨h3, h1, h2⟩
  | p210 => exact ⟨h3, h2, h1⟩

private theorem terVarsInList_perm (p : S3Perm) (vs : List Nat) (e : TerExpr) :
    terVarsInList vs (terPerm p e) = terVarsInList vs e := by
  induction e with
  | var _ => rfl
  | app a b c iha ihb ihc =>
    cases p <;> (
      simp only [terPerm, terVarsInList]
      rw [iha, ihb, ihc]
      try (cases terVarsInList vs a <;> cases terVarsInList vs b <;> cases terVarsInList vs c <;> rfl))

private theorem terPerm_rename (p : S3Perm) (f : Nat → Nat) (e : TerExpr) :
    terPerm p (terRename f e) = terRename f (terPerm p e) := by
  induction e with
  | var _ => rfl
  | app a b c iha ihb ihc =>
    cases p <;> simp only [terPerm, terRename] <;> rw [iha, ihb, ihc]

/-! ### Part 3: Zero-Axiom `SQS(10)` — Universal ≤ 3-Var Heap Impossibility (ANY Op Count!) -/

private def xor4Val : Nat → Nat → Nat
  | 0, b => b
  | 1, 0 => 1 | 1, 1 => 0 | 1, 2 => 3 | 1, _ => 2
  | 2, 0 => 2 | 2, 1 => 3 | 2, 2 => 0 | 2, _ => 1
  | _, 0 => 3 | _, 1 => 2 | _, 2 => 1 | _, _ => 0

def tXor4 (x y z : Fin 4) : Fin 4 :=
  ⟨xor4Val (xor4Val x.val y.val) z.val, by
    revert x y z; decide⟩

theorem tXor4_isAbelianHeap : IsAbelianHeap tXor4 := by
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩ <;> decide

private def sqs10Blocks : List (Nat × Nat × Nat × Nat) := [
  (0, 1, 2, 9), (0, 1, 3, 4), (0, 1, 5, 8), (0, 1, 6, 7), (0, 2, 3, 5),
  (0, 2, 4, 7), (0, 2, 6, 8), (0, 3, 6, 9), (0, 3, 7, 8), (0, 4, 5, 6),
  (0, 4, 8, 9), (0, 5, 7, 9), (1, 2, 3, 6), (1, 2, 4, 5), (1, 2, 7, 8),
  (1, 3, 5, 7), (1, 3, 8, 9), (1, 4, 6, 8), (1, 4, 7, 9), (1, 5, 6, 9),
  (2, 3, 4, 8), (2, 3, 7, 9), (2, 4, 6, 9), (2, 5, 6, 7), (2, 5, 8, 9),
  (3, 4, 5, 9), (3, 4, 6, 7), (3, 5, 6, 8), (4, 5, 7, 8), (6, 7, 8, 9)
]

private def nthBlkAux : List (Nat × Nat × Nat × Nat) → Nat → (Nat × Nat × Nat × Nat)
  | [], _ => (0, 1, 2, 9)
  | b :: _, 0 => b
  | _ :: bs, k + 1 => nthBlkAux bs k

private def nthBlk (idx : Fin 30) : Nat × Nat × Nat × Nat :=
  nthBlkAux sqs10Blocks idx.val

private def inBlk (p : Nat × Nat × Nat × Nat) (x : Nat) : Bool :=
  natBeq x p.1 || natBeq x p.2.1 || natBeq x p.2.2.1 || natBeq x p.2.2.2

private def findBlkIdxAux : List (Nat × Nat × Nat × Nat) → Nat → Nat → Nat → Nat → Nat
  | [], _, _, _, _ => 0
  | p :: ps, a, b, c, idx =>
    match inBlk p a && inBlk p b && inBlk p c with
    | true  => idx
    | false => findBlkIdxAux ps a b c (idx + 1)

private def findBlkIdxNat (a b c : Nat) : Nat :=
  findBlkIdxAux sqs10Blocks a b c 0

private theorem findBlkIdxNat_lt (a b c : Fin 10) : findBlkIdxNat a.val b.val c.val < 30 := by
  revert a b c; decide

private def findBlkIdx (a b c : Fin 10) : Fin 30 :=
  ⟨findBlkIdxNat a.val b.val c.val, findBlkIdxNat_lt a b c⟩

private def fourthInBlk (p : Nat × Nat × Nat × Nat) (a b c : Nat) : Nat :=
  let ne3 (v : Nat) : Bool := !(natBeq v a) && !(natBeq v b) && !(natBeq v c)
  match ne3 p.1 with
  | true  => p.1
  | false => match ne3 p.2.1 with
    | true  => p.2.1
    | false => match ne3 p.2.2.1 with
      | true  => p.2.2.1
      | false => p.2.2.2

private def sqs10Nat (x y z : Nat) : Nat :=
  match natBeq x y with
  | true  => z
  | false => match natBeq x z with
    | true  => y
    | false => match natBeq y z with
      | true  => x
      | false => fourthInBlk (nthBlkAux sqs10Blocks (findBlkIdxNat x y z)) x y z

private theorem sqs10Nat_lt (x y z : Fin 10) : sqs10Nat x.val y.val z.val < 10 := by
  revert x y z; decide

/-- The 10-point Steiner Quadruple System `SQS(10)` minority operation on `Fin 10`. -/
def tSQS10 (x y z : Fin 10) : Fin 10 :=
  ⟨sqs10Nat x.val y.val z.val, sqs10Nat_lt x y z⟩

private def blkEmbed (p : Nat × Nat × Nat × Nat) (u : Fin 4) : Nat :=
  match u.val with
  | 0 => p.1
  | 1 => p.2.1
  | 2 => p.2.2.1
  | _ => p.2.2.2

private def blkPreimg (p : Nat × Nat × Nat × Nat) (x : Nat) : Fin 4 :=
  match natBeq x p.1 with
  | true  => ⟨0, Nat.zero_lt_succ 3⟩
  | false => match natBeq x p.2.1 with
    | true  => ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 2)⟩
    | false => match natBeq x p.2.2.1 with
      | true  => ⟨2, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 1))⟩
      | false => ⟨3, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 0)))⟩

private theorem sqs10_findBlk_covers (a b c : Fin 10) :
    let p := nthBlk (findBlkIdx a b c)
    blkEmbed p (blkPreimg p a.val) = a.val ∧
    blkEmbed p (blkPreimg p b.val) = b.val ∧
    blkEmbed p (blkPreimg p c.val) = c.val := by
  revert a b c; decide

private theorem sqs10_blk_hom (idx : Fin 30) (u v w : Fin 4) :
    let p := nthBlk idx
    sqs10Nat (blkEmbed p u) (blkEmbed p v) (blkEmbed p w) = blkEmbed p (tXor4 u v w) := by
  revert idx u v w; decide

theorem sqs10_not_heap : ¬ IsHeap tSQS10 := fun ⟨_, hPA⟩ => by
  have h := hPA ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨2, by decide⟩ ⟨3, by decide⟩
  exact absurd h (by decide)

private theorem eval_tSQS10_hom (idx : Fin 30) (env : Nat → Fin 10) (env4 : Nat → Fin 4)
    (e : TerExpr) (hvar : terVarsBelow 3 e = true)
    (h0 : blkEmbed (nthBlk idx) (env4 0) = (env 0).val)
    (h1 : blkEmbed (nthBlk idx) (env4 1) = (env 1).val)
    (h2 : blkEmbed (nthBlk idx) (env4 2) = (env 2).val) :
    (e.eval tSQS10 env).val = blkEmbed (nthBlk idx) (e.eval tXor4 env4) := by
  induction e with
  | var i =>
    cases i with
    | zero => exact h0.symm
    | succ i1 =>
      cases i1 with
      | zero => exact h1.symm
      | succ i2 =>
        cases i2 with
        | zero => exact h2.symm
        | succ _ => exact False.elim (natLt_zero_false hvar)
  | app a b c iha ihb ihc =>
    change (terVarsBelow 3 a && terVarsBelow 3 b && terVarsBelow 3 c) = true at hvar
    cases ha : terVarsBelow 3 a
    · rw [ha] at hvar; cases hvar
    · cases hb : terVarsBelow 3 b
      · rw [ha, hb] at hvar; cases hvar
      · rw [ha, hb] at hvar
        change sqs10Nat (a.eval tSQS10 env).val (b.eval tSQS10 env).val (c.eval tSQS10 env).val =
               blkEmbed (nthBlk idx) (tXor4 (a.eval tXor4 env4) (b.eval tXor4 env4) (c.eval tXor4 env4))
        rw [iha ha, ihb hb, ihc hvar]
        exact sqs10_blk_hom idx _ _ _

/-- **Universal ≤ 3-Variable Heap Impossibility (ANY Operator Count, Absorption OR Two-Sided!):**
    NO ternary identity `lhs = rhs` using variables in `{0, 1, 2}` (at ANY operator count!)
    can axiomatize Abelian Heaps or Non-Abelian Heaps: every such identity valid in all Abelian
    Heaps holds identically in `SQS(10)` (`Fin 10`), while `SQS(10)` fails para-associativity. -/
theorem heap_le3var_impossible_all_ops (lhs rhs : TerExpr)
    (hL : terVarsBelow 3 lhs = true) (hR : terVarsBelow 3 rhs = true)
    (hvalid : ∀ (α : Type) (t : α → α → α → α), IsAbelianHeap t →
      ∀ env : Nat → α, lhs.eval t env = rhs.eval t env) :
    (∀ env : Nat → Fin 10, lhs.eval tSQS10 env = rhs.eval tSQS10 env) ∧ ¬ IsHeap tSQS10 := by
  refine ⟨fun env => ?_, sqs10_not_heap⟩
  let idx := findBlkIdx (env 0) (env 1) (env 2)
  let p := nthBlk idx
  let env4 : Nat → Fin 4 := fun i => blkPreimg p (env i).val
  have ⟨h0, h1, h2⟩ := sqs10_findBlk_covers (env 0) (env 1) (env 2)
  have hEq4 : lhs.eval tXor4 env4 = rhs.eval tXor4 env4 := hvalid (Fin 4) tXor4 tXor4_isAbelianHeap env4
  apply Fin.ext
  rw [eval_tSQS10_hom idx env env4 lhs hL h0 h1 h2,
      eval_tSQS10_hom idx env env4 rhs hR h0 h1 h2, hEq4]

/-! ### Part 4: Zero-Axiom RGF Completeness & Lifting Engine -/

private def findIdxAux (v : Nat) : List Nat → Nat → Option Nat
  | [], _ => none
  | y :: ys, idx => match natBeq y v with | true => some idx | false => findIdxAux v ys (idx + 1)

private theorem findIdxAux_nil (v idx : Nat) : findIdxAux v [] idx = none := rfl

private theorem findIdxAux_cons (v y : Nat) (ys : List Nat) (idx : Nat) :
    findIdxAux v (y :: ys) idx = match natBeq y v with | true => some idx | false => findIdxAux v ys (idx + 1) := rfl

private def listSnoc {α : Type} : List α → α → List α
  | [], x => [x]
  | y :: ys, x => y :: listSnoc ys x

private theorem listLen_snoc {α : Type} (xs : List α) (x : α) :
    listLen (listSnoc xs x) = listLen xs + 1 := by
  induction xs with
  | nil => rfl
  | cons _ ys ih => exact congrArg Nat.succ ih

private theorem nthNat_snoc_lt (xs : List Nat) (x k : Nat) (hk : k < listLen xs) :
    nthNat (listSnoc xs x) k = nthNat xs k := by
  induction xs generalizing k with
  | nil => cases hk
  | cons y ys ih =>
    cases k with
    | zero => rfl
    | succ j => exact ih j (Nat.lt_of_succ_lt_succ hk)

private theorem nthNat_snoc_end (xs : List Nat) (x : Nat) :
    nthNat (listSnoc xs x) (listLen xs) = x := by
  induction xs with
  | nil => rfl
  | cons _ ys ih => exact ih

private theorem findIdxAux_sound {v : Nat} {xs : List Nat} {base idx : Nat}
    (h : findIdxAux v xs base = some idx) :
    base ≤ idx ∧ idx < base + listLen xs ∧ nthNat xs (idx - base) = v := by
  induction xs generalizing base with
  | nil => cases h
  | cons y ys ih =>
    rw [findIdxAux_cons] at h
    cases hy : natBeq y v
    · rw [hy] at h
      obtain ⟨hge, hlt, hval⟩ := ih h
      have hge0 : base ≤ idx := Nat.le_trans (Nat.le_succ base) hge
      have hlt0 : idx < base + (listLen ys + 1) := by
        rw [Nat.add_assoc, Nat.add_comm 1 (listLen ys)] at hlt
        exact hlt
      have hsub : idx - base = (idx - (base + 1)) + 1 := by
        have hpos : 0 < idx - base := Nat.sub_pos_of_lt hge
        have heq : (idx - (base + 1)) + 1 = idx - base := by
          rw [Nat.sub_add_eq, Nat.sub_add_cancel hpos]
        exact heq.symm
      rw [hsub]
      exact ⟨hge0, hlt0, hval⟩
    · rw [hy] at h
      cases h
      refine ⟨Nat.le_refl idx, ?_, ?_⟩
      · exact Nat.lt_add_of_pos_right (Nat.zero_lt_succ (listLen ys))
      · rw [Nat.sub_self]; exact eq_of_natBeq hy

private theorem findIdxAux_snoc_some {v w : Nat} {xs : List Nat} {base idx : Nat}
    (h : findIdxAux v xs base = some idx) : findIdxAux v (listSnoc xs w) base = some idx := by
  induction xs generalizing base with
  | nil => cases h
  | cons y ys ih =>
    rw [findIdxAux_cons] at h
    change findIdxAux v (y :: listSnoc ys w) base = some idx
    rw [findIdxAux_cons]
    cases hy : natBeq y v
    · rw [hy] at h; exact ih h
    · rw [hy] at h; exact h

private theorem findIdxAux_snoc_self {v : Nat} {xs : List Nat} {base : Nat}
    (h : findIdxAux v xs base = none) : findIdxAux v (listSnoc xs v) base = some (base + listLen xs) := by
  induction xs generalizing base with
  | nil =>
    change findIdxAux v [v] base = some (base + 0)
    rw [findIdxAux_cons, natBeq_refl v]
    rfl
  | cons y ys ih =>
    rw [findIdxAux_cons] at h
    cases hy : natBeq y v
    · rw [hy] at h
      change findIdxAux v (y :: listSnoc ys v) base = some (base + (listLen ys + 1))
      rw [findIdxAux_cons, hy]; dsimp only
      have r := ih h
      rw [r]
      congr 1
      change base + 1 + listLen ys = base + (listLen ys + 1)
      rw [Nat.add_assoc, Nat.add_comm 1 (listLen ys)]
    · rw [hy] at h; cases h

private def rgfEncodeCore : List Nat → List Nat → List Nat × List Nat
  | [], seen => ([], seen)
  | x :: xs, seen =>
    match findIdxAux x seen 0 with
    | some idx =>
      let r := rgfEncodeCore xs seen
      (idx :: r.1, r.2)
    | none =>
      let r := rgfEncodeCore xs (listSnoc seen x)
      (listLen seen :: r.1, r.2)

private def rgfEncodeAux (seen xs : List Nat) : List Nat × List Nat :=
  rgfEncodeCore xs seen

private theorem rgfEncodeAux_cons (seen : List Nat) (x : Nat) (xs : List Nat) :
    rgfEncodeAux seen (x :: xs) =
    match findIdxAux x seen 0 with
    | some idx => let r := rgfEncodeAux seen xs; (idx :: r.1, r.2)
    | none     => let r := rgfEncodeAux (listSnoc seen x) xs; (listLen seen :: r.1, r.2) := rfl

private def rgfLookup (seen : List Nat) (v : Nat) : Nat :=
  match findIdxAux v seen 0 with
  | some idx => idx
  | none => 0

private def nextMax (maxNext x : Nat) : Nat :=
  match natBeq x maxNext with
  | true  => maxNext + 1
  | false => maxNext

private def isRgfBound (K maxNext : Nat) : List Nat → Bool
  | [] => true
  | x :: xs =>
    natLt x K && (natLt x maxNext || natBeq x maxNext) &&
    isRgfBound K (nextMax maxNext x) xs

private theorem rgfEncodeAux_find_mono (seen xs : List Nat) {v idx : Nat}
    (h : findIdxAux v seen 0 = some idx) :
    findIdxAux v (rgfEncodeAux seen xs).2 0 = some idx := by
  induction xs generalizing seen with
  | nil => exact h
  | cons x rest ih =>
    rw [rgfEncodeAux_cons]
    cases hx : findIdxAux x seen 0
    · exact ih (listSnoc seen x) (findIdxAux_snoc_some h)
    · exact ih seen h

private theorem rgfEncodeAux_len_mono (seen xs : List Nat) :
    listLen seen ≤ listLen (rgfEncodeAux seen xs).2 := by
  induction xs generalizing seen with
  | nil => exact Nat.le_refl _
  | cons x rest ih =>
    rw [rgfEncodeAux_cons]
    cases findIdxAux x seen 0
    · have hstep : listLen seen ≤ listLen (listSnoc seen x) := by rw [listLen_snoc]; exact Nat.le_succ _
      exact Nat.le_trans hstep (ih _)
    · exact ih seen

private theorem rgfEncodeAux_find_in (seen xs : List Nat) (v : Nat) (hv : InList v xs) :
    ∃ idx, findIdxAux v (rgfEncodeAux seen xs).2 0 = some idx := by
  induction xs generalizing seen with
  | nil => cases hv
  | cons x rest ih =>
    rw [rgfEncodeAux_cons]
    cases hx : findIdxAux x seen 0 with
    | none =>
      cases hv with
      | head =>
        have hs := findIdxAux_snoc_self hx; rw [Nat.zero_add] at hs
        exact ⟨listLen seen, rgfEncodeAux_find_mono (listSnoc seen v) rest hs⟩
      | tail htl => exact ih (listSnoc seen x) htl
    | some idx =>
      cases hv with
      | head => exact ⟨idx, rgfEncodeAux_find_mono seen rest hx⟩
      | tail htl => exact ih seen htl

private theorem rgfEncodeAux_seq_eq_map (seen xs : List Nat) :
    (rgfEncodeAux seen xs).1 = xs.map (rgfLookup (rgfEncodeAux seen xs).2) := by
  induction xs generalizing seen with
  | nil => rfl
  | cons x rest ih =>
    rw [rgfEncodeAux_cons]
    cases hx : findIdxAux x seen 0 with
    | none =>
      have hs := findIdxAux_snoc_self hx; rw [Nat.zero_add] at hs
      have hself : findIdxAux x (rgfEncodeAux (listSnoc seen x) rest).2 0 = some (listLen seen) :=
        rgfEncodeAux_find_mono (listSnoc seen x) rest hs
      change listLen seen :: (rgfEncodeAux (listSnoc seen x) rest).1 =
             rgfLookup (rgfEncodeAux (listSnoc seen x) rest).2 x :: rest.map _
      rw [← ih (listSnoc seen x)]
      unfold rgfLookup
      rw [hself]
    | some idx =>
      have hself : findIdxAux x (rgfEncodeAux seen rest).2 0 = some idx :=
        rgfEncodeAux_find_mono seen rest hx
      change idx :: (rgfEncodeAux seen rest).1 =
             rgfLookup (rgfEncodeAux seen rest).2 x :: rest.map _
      rw [← ih seen]
      unfold rgfLookup
      rw [hself]

private theorem rgfEncodeAux_isRgf (K : Nat) (seen xs : List Nat)
    (hle : listLen (rgfEncodeAux seen xs).2 ≤ K) :
    isRgfBound K (listLen seen) (rgfEncodeAux seen xs).1 = true := by
  induction xs generalizing seen with
  | nil => rfl
  | cons x rest ih =>
    rw [rgfEncodeAux_cons] at hle ⊢
    cases hx : findIdxAux x seen 0 with
    | none =>
      rw [hx] at hle; dsimp only at hle
      have hlt : listLen seen < K := by
        have hm := rgfEncodeAux_len_mono (listSnoc seen x) rest
        rw [listLen_snoc] at hm
        exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_trans hm hle)
      change (natLt (listLen seen) K &&
              (natLt (listLen seen) (listLen seen) || natBeq (listLen seen) (listLen seen)) &&
              isRgfBound K (nextMax (listLen seen) (listLen seen)) (rgfEncodeAux (listSnoc seen x) rest).1) = true
      rw [natLt_of_lt hlt, natBeq_refl (listLen seen)]
      have hnm : nextMax (listLen seen) (listLen seen) = listLen (listSnoc seen x) := by
        unfold nextMax; rw [natBeq_refl (listLen seen), listLen_snoc]
      rw [hnm]
      have hrec := ih (listSnoc seen x) hle
      cases natLt (listLen seen) (listLen seen) <;> exact hrec
    | some idx =>
      rw [hx] at hle; dsimp only at hle
      obtain ⟨_, hidxLt, _⟩ := findIdxAux_sound hx
      rw [Nat.zero_add] at hidxLt
      have hltK : idx < K := Nat.lt_of_lt_of_le hidxLt (Nat.le_trans (rgfEncodeAux_len_mono seen rest) hle)
      have hne : natBeq idx (listLen seen) = false := by
        cases hq : natBeq idx (listLen seen)
        · rfl
        · exact absurd (eq_of_natBeq hq) (Nat.ne_of_lt hidxLt)
      change (natLt idx K && (natLt idx (listLen seen) || natBeq idx (listLen seen)) &&
              isRgfBound K (nextMax (listLen seen) idx) (rgfEncodeAux seen rest).1) = true
      rw [natLt_of_lt hltK, natLt_of_lt hidxLt]
      have hnm : nextMax (listLen seen) idx = listLen seen := by
        unfold nextMax; rw [hne]
      rw [hnm]
      exact ih seen hle

private def listEraseOne (v : Nat) : List Nat → List Nat
  | [] => []
  | x :: xs => match natBeq x v with | true => xs | false => x :: listEraseOne v xs

private theorem listLen_eraseOne_of_in (v : Nat) (xs : List Nat) (h : listAny (natBeq v) xs = true) :
    listLen (listEraseOne v xs) + 1 = listLen xs := by
  induction xs with
  | nil => cases h
  | cons y ys ih =>
    change (natBeq v y || listAny (natBeq v) ys) = true at h
    unfold listEraseOne
    have hsym : natBeq y v = natBeq v y := by
      cases h1 : natBeq y v
      · cases h2 : natBeq v y
        · rfl
        · rw [eq_of_natBeq h2, natBeq_refl] at h1; cases h1
      · rw [eq_of_natBeq h1, natBeq_refl]
    rw [hsym]
    cases hv : natBeq v y
    · rw [hv] at h; exact congrArg Nat.succ (ih h)
    · rfl

private theorem listAny_eraseOne {w v : Nat} {xs : List Nat}
    (h : listAny (natBeq w) xs = true) (hne : natBeq v w = false) :
    listAny (natBeq w) (listEraseOne v xs) = true := by
  induction xs with
  | nil => cases h
  | cons y ys ih =>
    change (natBeq w y || listAny (natBeq w) ys) = true at h
    unfold listEraseOne
    cases hyv : natBeq y v
    · change (natBeq w y || listAny (natBeq w) (listEraseOne v ys)) = true
      cases hwy : natBeq w y
      · rw [hwy] at h; exact ih h
      · rfl
    · cases hwy : natBeq w y
      · rw [hwy] at h; exact h
      · have heq : v = w := (eq_of_natBeq hyv).symm.trans (eq_of_natBeq hwy).symm
        rw [heq, natBeq_refl] at hne; cases hne

private theorem not_in_seen_of_findNone {x : Nat} {seen : List Nat} {base : Nat}
    (h : findIdxAux x seen base = none) : listAny (natBeq x) seen = false := by
  induction seen generalizing base with
  | nil => rfl
  | cons y ys ih =>
    rw [findIdxAux_cons] at h
    cases hy : natBeq y x
    · rw [hy] at h
      have hxy : natBeq x y = false := by
        cases hq : natBeq x y
        · rfl
        · rw [eq_of_natBeq hq, natBeq_refl] at hy; cases hy
      change (natBeq x y || listAny (natBeq x) ys) = false
      rw [hxy]; exact ih h
    · rw [hy] at h; cases h

private theorem rgfEncodeAux_len_le_cover (seen xs rem : List Nat)
    (hdisj : ∀ w, InList w xs → listAny (natBeq w) seen = false → listAny (natBeq w) rem = true) :
    listLen (rgfEncodeAux seen xs).2 ≤ listLen seen + listLen rem := by
  induction xs generalizing seen rem with
  | nil => exact Nat.le_add_right _ _
  | cons x rest ih =>
    rw [rgfEncodeAux_cons]
    cases hx : findIdxAux x seen 0 with
    | some _ =>
      exact ih seen rem (fun w hw => hdisj w (InList.tail hw))
    | none =>
      have hxNotSeen := not_in_seen_of_findNone hx
      have hxInRem := hdisj x (InList.head x rest) hxNotSeen
      let rem' := listEraseOne x rem
      have hlenRem : listLen rem' + 1 = listLen rem := listLen_eraseOne_of_in x rem hxInRem
      have hrec := ih (listSnoc seen x) rem' (fun w hw hwNot => by
        have hwNotOld : listAny (natBeq w) seen = false := by
          cases hq : listAny (natBeq w) seen
          · rfl
          · exfalso
            obtain ⟨y, hy, hwy⟩ := listAny_sound hq
            have : listAny (natBeq w) (listSnoc seen x) = true := by
              clear ih hdisj hx hxNotSeen hxInRem hlenRem hwNot hq
              induction seen with
              | nil => cases hy
              | cons z zs ihs =>
                change (natBeq w z || listAny (natBeq w) (listSnoc zs x)) = true
                cases hy with
                | head => rw [hwy]; rfl
                | tail htl => rw [ihs htl]; cases natBeq w z <;> rfl
            rw [this] at hwNot; cases hwNot
        have hwx : natBeq x w = false := by
          cases hq : natBeq x w
          · rfl
          · exfalso
            have heq : x = w := eq_of_natBeq hq
            subst heq
            have : listAny (natBeq x) (listSnoc seen x) = true := by
              clear ih hdisj hx hxNotSeen hxInRem hlenRem hwNot hwNotOld hq
              induction seen with
              | nil => change (natBeq x x || false) = true; rw [natBeq_refl x]; rfl
              | cons z zs ihs => change (natBeq x z || listAny (natBeq x) (listSnoc zs x)) = true; rw [ihs]; cases natBeq x z <;> rfl
            rw [this] at hwNot; cases hwNot
        exact listAny_eraseOne (hdisj w (InList.tail hw) hwNotOld) hwx)
      rw [listLen_snoc] at hrec
      have hsum : listLen seen + 1 + listLen rem' = listLen seen + listLen rem := by
        rw [Nat.add_assoc, Nat.add_comm 1 (listLen rem'), hlenRem]
      rw [hsum] at hrec
      exact hrec

private theorem listRevAux_eq {α : Type} (xs acc : List α) :
    listRevAux xs acc = listRev xs ++ acc := by
  induction xs generalizing acc with
  | nil => rfl
  | cons x rest ih =>
    change listRevAux rest (x :: acc) = listRevAux rest [x] ++ acc
    rw [ih (x :: acc), ih [x], List.append_assoc]
    rfl

private theorem listRev_cons {α : Type} (x : α) (acc : List α) :
    listRev (x :: acc) = listRev acc ++ [x] := by
  change listRevAux acc [x] = listRev acc ++ [x]
  exact listRevAux_eq acc [x]

private theorem natLt_of_le_pred {x K m : Nat} (hx : natLt x K = true) (hm : K ≤ m + 1) :
    (natLt x m || natBeq x m) = true := by
  have hlt : x < K := lt_of_natLt hx
  have hle : x ≤ m := Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hlt hm)
  cases Nat.lt_or_eq_of_le hle with
  | inl h => rw [natLt_of_lt h]; rfl
  | inr h => subst h; rw [natBeq_refl x]; cases natLt x x <;> rfl

private theorem isRgfBound_of_ge (K : Nat) :
    ∀ (xs : List Nat) (m1 m2 : Nat), K ≤ m2 + 1 →
      isRgfBound K m1 xs = true → isRgfBound K m2 xs = true := by
  intro xs
  induction xs with
  | nil => intro _ _ _ _; rfl
  | cons y ys ih =>
    intro m1 m2 hm h
    change (natLt y K && (natLt y m1 || natBeq y m1) && isRgfBound K (nextMax m1 y) ys) = true at h
    have hy : natLt y K = true := by
      cases hq : natLt y K
      · rw [hq] at h; cases h
      · rfl
    have htail : isRgfBound K (nextMax m1 y) ys = true := by
      rw [hy] at h
      cases hq : (natLt y m1 || natBeq y m1)
      · rw [hq] at h; cases h
      · rw [hq] at h; exact h
    change (natLt y K && (natLt y m2 || natBeq y m2) && isRgfBound K (nextMax m2 y) ys) = true
    rw [hy, natLt_of_le_pred hy hm]
    have hm' : K ≤ nextMax m2 y + 1 := by
      unfold nextMax; cases natBeq y m2
      · exact hm
      · exact Nat.le_trans hm (Nat.le_succ _)
    exact ih (nextMax m1 y) (nextMax m2 y) hm' htail

private theorem allRgf3Aux_succ (f : List Nat → Bool) (maxNext k : Nat) (acc : List Nat) :
    allRgf3Aux f maxNext (k + 1) acc =
    match maxNext with
    | 0 => allRgf3Aux f 1 k (0 :: acc)
    | 1 => allRgf3Aux f 1 k (0 :: acc) && allRgf3Aux f 2 k (1 :: acc)
    | _ => allRgf3Aux f 2 k (0 :: acc) && allRgf3Aux f 2 k (1 :: acc) && allRgf3Aux f 2 k (2 :: acc) := rfl

private theorem allRgf3Aux_complete {f : List Nat → Bool} {maxNext n : Nat} {acc : List Nat}
    (h : allRgf3Aux f maxNext n acc = true) :
    ∀ suf : List Nat, listLen suf = n → isRgfBound 3 maxNext suf = true →
      f (listRev acc ++ suf) = true := by
  induction n generalizing maxNext acc with
  | zero =>
    intro suf hlen _
    cases suf with
    | nil => rw [List.append_nil]; exact h
    | cons _ _ => cases hlen
  | succ k ih =>
    intro suf hlen hrgf
    cases suf with
    | nil => cases hlen
    | cons x rest =>
      have hk : listLen rest = k := Nat.succ.inj hlen
      change (natLt x 3 && (natLt x maxNext || natBeq x maxNext) &&
              isRgfBound 3 (nextMax maxNext x) rest) = true at hrgf
      have h1 : natLt x 3 = true := by cases hq : natLt x 3 <;> (try rw [hq] at hrgf; cases hrgf) <;> rfl
      have h2 : (natLt x maxNext || natBeq x maxNext) = true := by
        rw [h1] at hrgf; cases hq : (natLt x maxNext || natBeq x maxNext) <;> (try rw [hq] at hrgf; cases hrgf) <;> rfl
      have h3 : isRgfBound 3 (nextMax maxNext x) rest = true := by rw [h1, h2] at hrgf; exact hrgf
      have happ : listRev acc ++ x :: rest = listRev (x :: acc) ++ rest := by
        rw [listRev_cons, List.append_assoc]; rfl
      rw [happ]
      rw [allRgf3Aux_succ] at h
      cases maxNext with
      | zero =>
        cases x with
        | zero => exact ih h rest hk h3
        | succ _ => cases h2
      | succ m1 =>
        cases m1 with
        | zero =>
          cases hA : allRgf3Aux f 1 k (0 :: acc)
          · rw [hA] at h; cases h
          · rw [hA] at h
            cases x with
            | zero => exact ih hA rest hk h3
            | succ x1 => cases x1 with | zero => exact ih h rest hk h3 | succ _ => cases h2
        | succ _ =>
          cases hA : allRgf3Aux f 2 k (0 :: acc)
          · rw [hA] at h; cases h
          · cases hB : allRgf3Aux f 2 k (1 :: acc)
            · rw [hA, hB] at h; cases h
            · rw [hA, hB] at h
              have h3' : isRgfBound 3 2 rest = true := isRgfBound_of_ge 3 rest _ 2 (Nat.le_refl 3) h3
              cases x with
              | zero => exact ih hA rest hk h3'
              | succ x1 =>
                cases x1 with
                | zero => exact ih hB rest hk h3'
                | succ x2 =>
                  cases x2 with
                  | zero => exact ih h rest hk h3'
                  | succ _ => exact False.elim (natLt_zero_false h1)

def allRgf4Aux (f : List Nat → Bool) (maxNext : Nat) : Nat → List Nat → Bool
  | 0, acc => f (listRev acc)
  | n + 1, acc =>
    match maxNext with
    | 0 => allRgf4Aux f 1 n (0 :: acc)
    | 1 => allRgf4Aux f 1 n (0 :: acc) && allRgf4Aux f 2 n (1 :: acc)
    | 2 => allRgf4Aux f 2 n (0 :: acc) && allRgf4Aux f 2 n (1 :: acc) && allRgf4Aux f 3 n (2 :: acc)
    | _ => allRgf4Aux f 3 n (0 :: acc) && allRgf4Aux f 3 n (1 :: acc) && allRgf4Aux f 3 n (2 :: acc) && allRgf4Aux f 3 n (3 :: acc)

def countRgf4Aux (maxNext : Nat) : Nat → Nat
  | 0 => 1
  | n + 1 =>
    match maxNext with
    | 0 => countRgf4Aux 1 n
    | 1 => countRgf4Aux 1 n + countRgf4Aux 2 n
    | 2 => countRgf4Aux 2 n + countRgf4Aux 2 n + countRgf4Aux 3 n
    | _ => countRgf4Aux 3 n + countRgf4Aux 3 n + countRgf4Aux 3 n + countRgf4Aux 3 n

theorem rgf4Count_eq_2795 : countRgf4Aux 0 8 = 2795 := rfl

private theorem allRgf4Aux_succ (f : List Nat → Bool) (maxNext k : Nat) (acc : List Nat) :
    allRgf4Aux f maxNext (k + 1) acc =
    match maxNext with
    | 0 => allRgf4Aux f 1 k (0 :: acc)
    | 1 => allRgf4Aux f 1 k (0 :: acc) && allRgf4Aux f 2 k (1 :: acc)
    | 2 => allRgf4Aux f 2 k (0 :: acc) && allRgf4Aux f 2 k (1 :: acc) && allRgf4Aux f 3 k (2 :: acc)
    | _ => allRgf4Aux f 3 k (0 :: acc) && allRgf4Aux f 3 k (1 :: acc) && allRgf4Aux f 3 k (2 :: acc) && allRgf4Aux f 3 k (3 :: acc) := rfl

private theorem allRgf4Aux_complete {f : List Nat → Bool} {maxNext n : Nat} {acc : List Nat}
    (h : allRgf4Aux f maxNext n acc = true) :
    ∀ suf : List Nat, listLen suf = n → isRgfBound 4 maxNext suf = true →
      f (listRev acc ++ suf) = true := by
  induction n generalizing maxNext acc with
  | zero =>
    intro suf hlen _
    cases suf with | nil => rw [List.append_nil]; exact h | cons _ _ => cases hlen
  | succ k ih =>
    intro suf hlen hrgf
    cases suf with
    | nil => cases hlen
    | cons x rest =>
      have hk : listLen rest = k := Nat.succ.inj hlen
      change (natLt x 4 && (natLt x maxNext || natBeq x maxNext) &&
              isRgfBound 4 (nextMax maxNext x) rest) = true at hrgf
      have h1 : natLt x 4 = true := by cases hq : natLt x 4 <;> (try rw [hq] at hrgf; cases hrgf) <;> rfl
      have h2 : (natLt x maxNext || natBeq x maxNext) = true := by
        rw [h1] at hrgf; cases hq : (natLt x maxNext || natBeq x maxNext) <;> (try rw [hq] at hrgf; cases hrgf) <;> rfl
      have h3 : isRgfBound 4 (nextMax maxNext x) rest = true := by rw [h1, h2] at hrgf; exact hrgf
      have happ : listRev acc ++ x :: rest = listRev (x :: acc) ++ rest := by
        rw [listRev_cons, List.append_assoc]; rfl
      rw [happ]
      rw [allRgf4Aux_succ] at h
      cases maxNext with
      | zero => cases x with | zero => exact ih h rest hk h3 | succ _ => cases h2
      | succ m1 =>
        cases m1 with
        | zero =>
          cases hA : allRgf4Aux f 1 k (0 :: acc)
          · rw [hA] at h; cases h
          · rw [hA] at h
            cases x with | zero => exact ih hA rest hk h3 | succ x1 => cases x1 with | zero => exact ih h rest hk h3 | succ _ => cases h2
        | succ m2 =>
          cases m2 with
          | zero =>
            cases hA : allRgf4Aux f 2 k (0 :: acc)
            · rw [hA] at h; cases h
            · cases hB : allRgf4Aux f 2 k (1 :: acc)
              · rw [hA, hB] at h; cases h
              · rw [hA, hB] at h
                cases x with
                | zero => exact ih hA rest hk h3
                | succ x1 => cases x1 with | zero => exact ih hB rest hk h3 | succ x2 => cases x2 with | zero => exact ih h rest hk h3 | succ _ => cases h2
          | succ _ =>
            cases hA : allRgf4Aux f 3 k (0 :: acc)
            · rw [hA] at h; cases h
            · cases hB : allRgf4Aux f 3 k (1 :: acc)
              · rw [hA, hB] at h; cases h
              · cases hC : allRgf4Aux f 3 k (2 :: acc)
                · rw [hA, hB, hC] at h; cases h
                · rw [hA, hB, hC] at h
                  have h3' : isRgfBound 4 3 rest = true := isRgfBound_of_ge 4 rest _ 3 (Nat.le_refl 4) h3
                  cases x with
                  | zero => exact ih hA rest hk h3'
                  | succ x1 => cases x1 with | zero => exact ih hB rest hk h3' | succ x2 => cases x2 with | zero => exact ih hC rest hk h3' | succ x3 => cases x3 with | zero => exact ih h rest hk h3' | succ _ => exact False.elim (natLt_zero_false h1)

private theorem allRgf6Aux_succ (f : List Nat → Bool) (maxNext k : Nat) (acc : List Nat) :
    allRgf6Aux f maxNext (k + 1) acc =
    match maxNext with
    | 0 => allRgf6Aux f 1 k (0 :: acc)
    | 1 => allRgf6Aux f 1 k (0 :: acc) && allRgf6Aux f 2 k (1 :: acc)
    | 2 => allRgf6Aux f 2 k (0 :: acc) && allRgf6Aux f 2 k (1 :: acc) && allRgf6Aux f 3 k (2 :: acc)
    | 3 => allRgf6Aux f 3 k (0 :: acc) && allRgf6Aux f 3 k (1 :: acc) && allRgf6Aux f 3 k (2 :: acc) && allRgf6Aux f 4 k (3 :: acc)
    | 4 => allRgf6Aux f 4 k (0 :: acc) && allRgf6Aux f 4 k (1 :: acc) && allRgf6Aux f 4 k (2 :: acc) && allRgf6Aux f 4 k (3 :: acc) && allRgf6Aux f 5 k (4 :: acc)
    | _ => allRgf6Aux f 5 k (0 :: acc) && allRgf6Aux f 5 k (1 :: acc) && allRgf6Aux f 5 k (2 :: acc) && allRgf6Aux f 5 k (3 :: acc) && allRgf6Aux f 5 k (4 :: acc) && allRgf6Aux f 5 k (5 :: acc) := rfl

private theorem allRgf6Aux_complete {f : List Nat → Bool} {maxNext n : Nat} {acc : List Nat}
    (h : allRgf6Aux f maxNext n acc = true) :
    ∀ suf : List Nat, listLen suf = n → isRgfBound 6 maxNext suf = true →
      f (listRev acc ++ suf) = true := by
  induction n generalizing maxNext acc with
  | zero =>
    intro suf hlen _
    cases suf with | nil => rw [List.append_nil]; exact h | cons _ _ => cases hlen
  | succ k ih =>
    intro suf hlen hrgf
    cases suf with
    | nil => cases hlen
    | cons x rest =>
      have hk : listLen rest = k := Nat.succ.inj hlen
      change (natLt x 6 && (natLt x maxNext || natBeq x maxNext) &&
              isRgfBound 6 (nextMax maxNext x) rest) = true at hrgf
      have h1 : natLt x 6 = true := by cases hq : natLt x 6 <;> (try rw [hq] at hrgf; cases hrgf) <;> rfl
      have h2 : (natLt x maxNext || natBeq x maxNext) = true := by
        rw [h1] at hrgf; cases hq : (natLt x maxNext || natBeq x maxNext) <;> (try rw [hq] at hrgf; cases hrgf) <;> rfl
      have h3 : isRgfBound 6 (nextMax maxNext x) rest = true := by rw [h1, h2] at hrgf; exact hrgf
      have happ : listRev acc ++ x :: rest = listRev (x :: acc) ++ rest := by
        rw [listRev_cons, List.append_assoc]; rfl
      rw [happ]
      rw [allRgf6Aux_succ] at h
      cases maxNext with
      | zero => cases x with | zero => exact ih h rest hk h3 | succ _ => cases h2
      | succ m1 =>
        cases m1 with
        | zero =>
          cases h0 : allRgf6Aux f 1 k (0 :: acc) <;> (try rw [h0] at h; cases h)
          rw [h0] at h
          cases x with | zero => exact ih h0 rest hk h3 | succ x1 => cases x1 with | zero => exact ih h rest hk h3 | succ _ => cases h2
        | succ m2 =>
          cases m2 with
          | zero =>
            cases h0 : allRgf6Aux f 2 k (0 :: acc) <;> (try rw [h0] at h; cases h)
            cases h1' : allRgf6Aux f 2 k (1 :: acc) <;> (try rw [h0, h1'] at h; cases h)
            rw [h0, h1'] at h
            cases x with | zero => exact ih h0 rest hk h3 | succ x1 => cases x1 with | zero => exact ih h1' rest hk h3 | succ x2 => cases x2 with | zero => exact ih h rest hk h3 | succ _ => cases h2
          | succ m3 =>
            cases m3 with
            | zero =>
              cases h0 : allRgf6Aux f 3 k (0 :: acc) <;> (try rw [h0] at h; cases h)
              cases h1' : allRgf6Aux f 3 k (1 :: acc) <;> (try rw [h0, h1'] at h; cases h)
              cases h2' : allRgf6Aux f 3 k (2 :: acc) <;> (try rw [h0, h1', h2'] at h; cases h)
              rw [h0, h1', h2'] at h
              cases x with
              | zero => exact ih h0 rest hk h3
              | succ x1 => cases x1 with | zero => exact ih h1' rest hk h3 | succ x2 => cases x2 with | zero => exact ih h2' rest hk h3 | succ x3 => cases x3 with | zero => exact ih h rest hk h3 | succ _ => cases h2
            | succ m4 =>
              cases m4 with
              | zero =>
                cases h0 : allRgf6Aux f 4 k (0 :: acc) <;> (try rw [h0] at h; cases h)
                cases h1' : allRgf6Aux f 4 k (1 :: acc) <;> (try rw [h0, h1'] at h; cases h)
                cases h2' : allRgf6Aux f 4 k (2 :: acc) <;> (try rw [h0, h1', h2'] at h; cases h)
                cases h3' : allRgf6Aux f 4 k (3 :: acc) <;> (try rw [h0, h1', h2', h3'] at h; cases h)
                rw [h0, h1', h2', h3'] at h
                cases x with
                | zero => exact ih h0 rest hk h3
                | succ x1 => cases x1 with | zero => exact ih h1' rest hk h3 | succ x2 => cases x2 with | zero => exact ih h2' rest hk h3 | succ x3 => cases x3 with | zero => exact ih h3' rest hk h3 | succ x4 => cases x4 with | zero => exact ih h rest hk h3 | succ _ => cases h2
              | succ _ =>
                cases h0 : allRgf6Aux f 5 k (0 :: acc) <;> (try rw [h0] at h; cases h)
                cases h1' : allRgf6Aux f 5 k (1 :: acc) <;> (try rw [h0, h1'] at h; cases h)
                cases h2' : allRgf6Aux f 5 k (2 :: acc) <;> (try rw [h0, h1', h2'] at h; cases h)
                cases h3' : allRgf6Aux f 5 k (3 :: acc) <;> (try rw [h0, h1', h2', h3'] at h; cases h)
                cases h4' : allRgf6Aux f 5 k (4 :: acc) <;> (try rw [h0, h1', h2', h3', h4'] at h; cases h)
                rw [h0, h1', h2', h3', h4'] at h
                have ht : isRgfBound 6 5 rest = true := isRgfBound_of_ge 6 rest _ 5 (Nat.le_refl 6) h3
                cases x with
                | zero => exact ih h0 rest hk ht
                | succ x1 => cases x1 with | zero => exact ih h1' rest hk ht | succ x2 => cases x2 with | zero => exact ih h2' rest hk ht | succ x3 => cases x3 with | zero => exact ih h3' rest hk ht | succ x4 => cases x4 with | zero => exact ih h4' rest hk ht | succ x5 => cases x5 with | zero => exact ih h rest hk ht | succ _ => exact False.elim (natLt_zero_false h1)

/-! ### Part 5: Finite-Table Evaluation & Variety-Failure Soundness Bridges -/

private theorem eval_finOp2_val (tbl : List Nat) (hv : validTable 2 8 tbl = true)
    (env : Nat → Fin 2) (e : TerExpr) (hb : terVarsBelow 3 e = true) :
    (e.eval (finOp2 tbl hv) env).val = evalNat3 (boolOpNat tbl) (env 0).val (env 1).val (env 2).val e := by
  induction e with
  | var i =>
    cases i with | zero => rfl | succ i1 => cases i1 with | zero => rfl | succ i2 => cases i2 with | zero => rfl | succ _ => exact False.elim (natLt_zero_false hb)
  | app a b c iha ihb ihc =>
    change (terVarsBelow 3 a && terVarsBelow 3 b && terVarsBelow 3 c) = true at hb
    have h12 := splitBoolAnd hb; have h1 := splitBoolAnd h12.1
    change boolOpNat tbl (a.eval (finOp2 tbl hv) env).val (b.eval (finOp2 tbl hv) env).val (c.eval (finOp2 tbl hv) env).val = _
    rw [iha h1.1, ihb h1.2, ihc h12.2]; rfl

private theorem eval_finOp3_val (tbl : List Nat) (hv : validTable 3 27 tbl = true)
    (env : Nat → Fin 3) (e : TerExpr) (hb : terVarsBelow 3 e = true) :
    (e.eval (finOp3 tbl hv) env).val = evalNat3 (tblOp3Nat tbl) (env 0).val (env 1).val (env 2).val e := by
  induction e with
  | var i =>
    cases i with | zero => rfl | succ i1 => cases i1 with | zero => rfl | succ i2 => cases i2 with | zero => rfl | succ _ => exact False.elim (natLt_zero_false hb)
  | app a b c iha ihb ihc =>
    change (terVarsBelow 3 a && terVarsBelow 3 b && terVarsBelow 3 c) = true at hb
    have h12 := splitBoolAnd hb; have h1 := splitBoolAnd h12.1
    change tblOp3Nat tbl (a.eval (finOp3 tbl hv) env).val (b.eval (finOp3 tbl hv) env).val (c.eval (finOp3 tbl hv) env).val = _
    rw [iha h1.1, ihb h1.2, ihc h12.2]; rfl

private theorem eval_finOp4_val (tbl : List Nat) (hv : validTable 4 64 tbl = true)
    (env : Nat → Fin 4) (e : TerExpr) (hb : terVarsBelow 3 e = true) :
    (e.eval (finOp4 tbl hv) env).val = evalNat3 (tblOp4Nat tbl) (env 0).val (env 1).val (env 2).val e := by
  induction e with
  | var i =>
    cases i with | zero => rfl | succ i1 => cases i1 with | zero => rfl | succ i2 => cases i2 with | zero => rfl | succ _ => exact False.elim (natLt_zero_false hb)
  | app a b c iha ihb ihc =>
    change (terVarsBelow 3 a && terVarsBelow 3 b && terVarsBelow 3 c) = true at hb
    have h12 := splitBoolAnd hb; have h1 := splitBoolAnd h12.1
    change tblOp4Nat tbl (a.eval (finOp4 tbl hv) env).val (b.eval (finOp4 tbl hv) env).val (c.eval (finOp4 tbl hv) env).val = _
    rw [iha h1.1, ihb h1.2, ihc h12.2]; rfl

private theorem all2_sound {f : Nat → Bool} (h : all2 f = true) (x : Fin 2) : f x.val = true := by
  unfold all2 at h
  cases h0 : f 0 <;> (try rw [h0] at h; cases h)
  rw [h0] at h
  cases x with
  | mk v hv =>
    cases v with
    | zero => exact h0
    | succ v1 => cases v1 with | zero => exact h | succ v2 => exact False.elim (Nat.not_lt_zero v2 (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hv)))

private theorem all3_sound {f : Nat → Bool} (h : all3 f = true) (x : Fin 3) : f x.val = true := by
  unfold all3 at h
  cases h0 : f 0 <;> (try rw [h0] at h; cases h)
  cases h1 : f 1 <;> (try rw [h0, h1] at h; cases h)
  rw [h0, h1] at h
  cases x with
  | mk v hv =>
    cases v with
    | zero => exact h0
    | succ v1 => cases v1 with | zero => exact h1 | succ v2 => cases v2 with | zero => exact h | succ v3 => exact False.elim (Nat.not_lt_zero v3 (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hv))))

private theorem all4_sound {f : Nat → Bool} (h : all4 f = true) (x : Fin 4) : f x.val = true := by
  unfold all4 at h
  cases h0 : f 0 <;> (try rw [h0] at h; cases h)
  cases h1 : f 1 <;> (try rw [h0, h1] at h; cases h)
  cases h2 : f 2 <;> (try rw [h0, h1, h2] at h; cases h)
  rw [h0, h1, h2] at h
  cases x with
  | mk v hv =>
    cases v with
    | zero => exact h0
    | succ v1 => cases v1 with | zero => exact h1 | succ v2 => cases v2 with | zero => exact h2 | succ v3 => cases v3 with | zero => exact h | succ v4 => exact False.elim (Nat.not_lt_zero v4 (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hv)))))

private theorem satBool3_sound (tbl : List Nat) (hv : validTable 2 8 tbl = true)
    (lhs : TerExpr) (r : Nat) (hL : terVarsBelow 3 lhs = true) (hR : natLt r 3 = true)
    (hsat : satBool3 tbl lhs r = true) :
    ∀ env : Nat → Fin 2, lhs.eval (finOp2 tbl hv) env = env r := by
  intro env
  have h1 := all2_sound (all2_sound (all2_sound hsat (env 0)) (env 1)) (env 2)
  apply Fin.ext
  rw [eval_finOp2_val tbl hv env lhs hL]
  have heq := eq_of_natBeq h1
  cases r with
  | zero => exact heq
  | succ r1 => cases r1 with | zero => exact heq | succ r2 => cases r2 with | zero => exact heq | succ _ => exact False.elim (natLt_zero_false hR)

private theorem satTbl3_sound (tbl : List Nat) (hv : validTable 3 27 tbl = true)
    (lhs : TerExpr) (r : Nat) (hL : terVarsBelow 3 lhs = true) (hR : natLt r 3 = true)
    (hsat : satTbl3 tbl lhs r = true) :
    ∀ env : Nat → Fin 3, lhs.eval (finOp3 tbl hv) env = env r := by
  intro env
  have h1 := all3_sound (all3_sound (all3_sound hsat (env 0)) (env 1)) (env 2)
  apply Fin.ext
  rw [eval_finOp3_val tbl hv env lhs hL]
  have heq := eq_of_natBeq h1
  cases r with
  | zero => exact heq
  | succ r1 => cases r1 with | zero => exact heq | succ r2 => cases r2 with | zero => exact heq | succ _ => exact False.elim (natLt_zero_false hR)

private theorem satTbl4_sound (tbl : List Nat) (hv : validTable 4 64 tbl = true)
    (lhs : TerExpr) (r : Nat) (hL : terVarsBelow 3 lhs = true) (hR : natLt r 3 = true)
    (hsat : satTbl4 tbl lhs r = true) :
    ∀ env : Nat → Fin 4, lhs.eval (finOp4 tbl hv) env = env r := by
  intro env
  have h1 := all4_sound (all4_sound (all4_sound hsat (env 0)) (env 1)) (env 2)
  apply Fin.ext
  rw [eval_finOp4_val tbl hv env lhs hL]
  have heq := eq_of_natBeq h1
  cases r with
  | zero => exact heq
  | succ r1 => cases r1 with | zero => exact heq | succ r2 => cases r2 with | zero => exact heq | succ _ => exact False.elim (natLt_zero_false hR)

private theorem inDom_lt {n : Nat} : ∀ (dom : List Nat) (x : Nat),
    listAll (fun v => natLt v n) dom = true → InList x dom → x < n :=
  fun _ _ hall hx => lt_of_natLt (listAll_sound hall _ hx)

private theorem failsMalcev_fin {n : Nat} (dom : List Nat) (hdom : listAll (fun v => natLt v n) dom = true)
    (op : Nat → Nat → Nat → Nat) (t : Fin n → Fin n → Fin n → Fin n)
    (hagree : ∀ a b c : Fin n, (t a b c).val = op a.val b.val c.val)
    (hf : failsMalcevN dom op = true) : ¬ IsMalcev t := by
  intro ⟨hL, hR⟩
  obtain ⟨x, hx, h1⟩ := listAny_sound hf
  obtain ⟨y, hy, h2⟩ := listAny_sound h1
  let fx : Fin n := ⟨x, inDom_lt dom x hdom hx⟩
  let fy : Fin n := ⟨y, inDom_lt dom y hdom hy⟩
  have he1 : op x y y = x := (hagree fx fy fy).symm.trans (congrArg Fin.val (hL fx fy))
  have he2 : op x x y = y := (hagree fx fx fy).symm.trans (congrArg Fin.val (hR fx fy))
  rw [he1, he2, natBeq_refl x, natBeq_refl y] at h2
  cases h2

private theorem failsPixley_fin {n : Nat} (dom : List Nat) (hdom : listAll (fun v => natLt v n) dom = true)
    (op : Nat → Nat → Nat → Nat) (t : Fin n → Fin n → Fin n → Fin n)
    (hagree : ∀ a b c : Fin n, (t a b c).val = op a.val b.val c.val)
    (hf : failsPixleyN dom op = true) : ¬ IsPixley t := by
  intro ⟨hM, hP⟩
  unfold failsPixleyN at hf
  cases hm : failsMalcevN dom op
  · rw [hm] at hf
    obtain ⟨x, hx, h1⟩ := listAny_sound hf
    obtain ⟨y, hy, h2⟩ := listAny_sound h1
    let fx : Fin n := ⟨x, inDom_lt dom x hdom hx⟩
    let fy : Fin n := ⟨y, inDom_lt dom y hdom hy⟩
    have he : op x y x = x := (hagree fx fy fx).symm.trans (congrArg Fin.val (hP fx fy))
    rw [he, natBeq_refl x] at h2; cases h2
  · exact failsMalcev_fin dom hdom op t hagree hm hM

private theorem failsMinority_fin {n : Nat} (dom : List Nat) (hdom : listAll (fun v => natLt v n) dom = true)
    (op : Nat → Nat → Nat → Nat) (t : Fin n → Fin n → Fin n → Fin n)
    (hagree : ∀ a b c : Fin n, (t a b c).val = op a.val b.val c.val)
    (hf : failsMinorityN dom op = true) : ¬ IsMinority t := by
  intro ⟨hM, hMin⟩
  unfold failsMinorityN at hf
  cases hm : failsMalcevN dom op
  · rw [hm] at hf
    obtain ⟨x, hx, h1⟩ := listAny_sound hf
    obtain ⟨y, hy, h2⟩ := listAny_sound h1
    let fx : Fin n := ⟨x, inDom_lt dom x hdom hx⟩
    let fy : Fin n := ⟨y, inDom_lt dom y hdom hy⟩
    have he : op x y x = y := (hagree fx fy fx).symm.trans (congrArg Fin.val (hMin fx fy))
    rw [he, natBeq_refl y] at h2; cases h2
  · exact failsMalcev_fin dom hdom op t hagree hm hM

private theorem failsMajority_fin {n : Nat} (dom : List Nat) (hdom : listAll (fun v => natLt v n) dom = true)
    (op : Nat → Nat → Nat → Nat) (t : Fin n → Fin n → Fin n → Fin n)
    (hagree : ∀ a b c : Fin n, (t a b c).val = op a.val b.val c.val)
    (hf : failsMajorityN dom op = true) : ¬ IsMajority t := by
  intro ⟨h1, h2, h3⟩
  obtain ⟨x, hx, ha⟩ := listAny_sound hf
  obtain ⟨y, hy, hb⟩ := listAny_sound ha
  let fx : Fin n := ⟨x, inDom_lt dom x hdom hx⟩
  let fy : Fin n := ⟨y, inDom_lt dom y hdom hy⟩
  have e1 : op x x y = x := (hagree fx fx fy).symm.trans (congrArg Fin.val (h1 fx fy))
  have e2 : op x y x = x := (hagree fx fy fx).symm.trans (congrArg Fin.val (h2 fx fy))
  have e3 : op y x x = x := (hagree fy fx fx).symm.trans (congrArg Fin.val (h3 fx fy))
  rw [e1, e2, e3, natBeq_refl x] at hb; cases hb

/-! ### Part 6: Tree-Orbit Completeness (ALL 3 2-Op, 12 3-Op, and 55 4-Op Trees!) -/

def leafList : TerExpr → List Nat
  | .var i     => [i]
  | .app a b c => leafList a ++ leafList b ++ leafList c

private theorem opCount_zero_var {e : TerExpr} (h : e.opCount = 0) : ∃ i, e = .var i := by
  cases e with | var i => exact ⟨i, rfl⟩ | app _ _ _ => cases h

private theorem opCount_one_shape {e : TerExpr} (h : e.opCount = 1) :
    ∃ a b c, e = .app (.var a) (.var b) (.var c) := by
  cases e with
  | var _ => cases h
  | app a b c =>
    have hs : a.opCount + b.opCount + c.opCount = 0 := Nat.succ.inj h
    have hc : c.opCount = 0 := by cases c with | var _ => rfl | app _ _ _ => cases hs
    have hab : a.opCount + b.opCount = 0 := by rw [hc, Nat.add_zero] at hs; exact hs
    have hb : b.opCount = 0 := by cases b with | var _ => rfl | app _ _ _ => cases hab
    have ha : a.opCount = 0 := by rw [hb, Nat.add_zero] at hab; exact hab
    obtain ⟨ia, rfl⟩ := opCount_zero_var ha
    obtain ⟨ib, rfl⟩ := opCount_zero_var hb
    obtain ⟨ic, rfl⟩ := opCount_zero_var hc
    exact ⟨ia, ib, ic, rfl⟩

private theorem opCount_terPerm (p : S3Perm) (e : TerExpr) : (terPerm p e).opCount = e.opCount := by
  induction e with
  | var _ => rfl
  | app a b c iha ihb ihc =>
    cases p with
    | p012 => change (terPerm .p012 a).opCount + (terPerm .p012 b).opCount + (terPerm .p012 c).opCount + 1 = _; rw [iha, ihb, ihc]; rfl
    | p021 => change (terPerm .p021 a).opCount + (terPerm .p021 c).opCount + (terPerm .p021 b).opCount + 1 = _; rw [iha, ihb, ihc]; congr 1; rw [Nat.add_assoc, Nat.add_comm c.opCount b.opCount, ← Nat.add_assoc]
    | p102 => change (terPerm .p102 b).opCount + (terPerm .p102 a).opCount + (terPerm .p102 c).opCount + 1 = _; rw [iha, ihb, ihc]; congr 1; rw [Nat.add_comm b.opCount a.opCount]
    | p120 => change (terPerm .p120 b).opCount + (terPerm .p120 c).opCount + (terPerm .p120 a).opCount + 1 = _; rw [iha, ihb, ihc]; congr 1; rw [Nat.add_comm (b.opCount + c.opCount) a.opCount, ← Nat.add_assoc]
    | p201 => change (terPerm .p201 c).opCount + (terPerm .p201 a).opCount + (terPerm .p201 b).opCount + 1 = _; rw [iha, ihb, ihc]; congr 1; rw [Nat.add_assoc, Nat.add_comm c.opCount (a.opCount + b.opCount)]
    | p210 => change (terPerm .p210 c).opCount + (terPerm .p210 b).opCount + (terPerm .p210 a).opCount + 1 = _; rw [iha, ihb, ihc]; congr 1; rw [Nat.add_comm c.opCount b.opCount, Nat.add_assoc, Nat.add_comm c.opCount a.opCount, ← Nat.add_assoc, Nat.add_comm b.opCount a.opCount]

/-- Every 2-op ternary term maps under some $S_3$ permutation to `.app (.var _) (.var _) (.app (.var _) (.var _) (.var _))`. -/
theorem tree2_orbit_S3 (e : TerExpr) (h : e.opCount = 2) :
    ∃ (p : S3Perm) (v0 v1 v2 v3 v4 : Nat),
      terPerm p e = .app (.var v0) (.var v1) (.app (.var v2) (.var v3) (.var v4)) := by
  cases e with
  | var _ => cases h
  | app a b c =>
    have hs : a.opCount + b.opCount + c.opCount = 1 := Nat.succ.inj h
    cases hc : c.opCount with
    | succ c1 =>
      have hab : a.opCount + b.opCount + c1 = 0 := by rw [hc] at hs; exact Nat.succ.inj hs
      have hc1 : c1 = 0 := by cases c1 with | zero => rfl | succ _ => cases hab
      subst hc1; rw [Nat.add_zero] at hab
      have hb : b.opCount = 0 := by cases b with | var _ => rfl | app _ _ _ => cases hab
      have ha : a.opCount = 0 := by rw [hb, Nat.add_zero] at hab; exact hab
      obtain ⟨ia, rfl⟩ := opCount_zero_var ha
      obtain ⟨ib, rfl⟩ := opCount_zero_var hb
      obtain ⟨c0, c1, c2, rfl⟩ := opCount_one_shape hc
      exact ⟨.p012, ia, ib, c0, c1, c2, rfl⟩
    | zero =>
      rw [hc, Nat.add_zero] at hs
      obtain ⟨ic, rfl⟩ := opCount_zero_var hc
      cases hb : b.opCount with
      | succ b1 =>
        have hab : a.opCount + b1 = 0 := by rw [hb] at hs; exact Nat.succ.inj hs
        have hb1 : b1 = 0 := by cases b1 with | zero => rfl | succ _ => cases hab
        subst hb1
        have ha : a.opCount = 0 := by rw [Nat.add_zero] at hab; exact hab
        obtain ⟨ia, rfl⟩ := opCount_zero_var ha
        obtain ⟨b0, b1, b2, rfl⟩ := opCount_one_shape hb
        exact ⟨.p021, ia, ic, b0, b2, b1, rfl⟩
      | zero =>
        rw [hb, Nat.add_zero] at hs
        obtain ⟨ib, rfl⟩ := opCount_zero_var hb
        obtain ⟨a0, a1, a2, rfl⟩ := opCount_one_shape hs
        exact ⟨.p210, ic, ib, a2, a1, a0, rfl⟩

/-- Every 2-op tree has 3 exact shapes (for 3-op decomposition). -/
private theorem opCount_two_shapes (e : TerExpr) (h : e.opCount = 2) :
    (∃ v0 v1 v2 v3 v4, e = .app (.var v0) (.var v1) (.app (.var v2) (.var v3) (.var v4))) ∨
    (∃ v0 v1 v2 v3 v4, e = .app (.var v0) (.app (.var v1) (.var v2) (.var v3)) (.var v4)) ∨
    (∃ v0 v1 v2 v3 v4, e = .app (.app (.var v0) (.var v1) (.var v2)) (.var v3) (.var v4)) := by
  cases e with
  | var _ => cases h
  | app a b c =>
    have hs : a.opCount + b.opCount + c.opCount = 1 := Nat.succ.inj h
    cases hc : c.opCount with
    | succ c1 =>
      have hab : a.opCount + b.opCount + c1 = 0 := by rw [hc] at hs; exact Nat.succ.inj hs
      have hc1 : c1 = 0 := by cases c1 with | zero => rfl | succ _ => cases hab
      subst hc1; rw [Nat.add_zero] at hab
      have hb : b.opCount = 0 := by cases b with | var _ => rfl | app _ _ _ => cases hab
      have ha : a.opCount = 0 := by rw [hb, Nat.add_zero] at hab; exact hab
      obtain ⟨ia, rfl⟩ := opCount_zero_var ha; obtain ⟨ib, rfl⟩ := opCount_zero_var hb
      obtain ⟨x0, x1, x2, rfl⟩ := opCount_one_shape hc
      exact Or.inl ⟨ia, ib, x0, x1, x2, rfl⟩
    | zero =>
      rw [hc, Nat.add_zero] at hs; obtain ⟨ic, rfl⟩ := opCount_zero_var hc
      cases hb : b.opCount with
      | succ b1 =>
        have hab : a.opCount + b1 = 0 := by rw [hb] at hs; exact Nat.succ.inj hs
        have hb1 : b1 = 0 := by cases b1 with | zero => rfl | succ _ => cases hab
        subst hb1; rw [Nat.add_zero] at hab
        obtain ⟨ia, rfl⟩ := opCount_zero_var hab; obtain ⟨x0, x1, x2, rfl⟩ := opCount_one_shape hb
        exact Or.inr (Or.inl ⟨ia, x0, x1, x2, ic, rfl⟩)
      | zero =>
        rw [hb, Nat.add_zero] at hs; obtain ⟨ib, rfl⟩ := opCount_zero_var hb
        obtain ⟨x0, x1, x2, rfl⟩ := opCount_one_shape hs
        exact Or.inr (Or.inr ⟨x0, x1, x2, ib, ic, rfl⟩)

/-- Every 3-op ternary term belongs to one of the 7 $\mathbb{Z}_2 = \{\mathrm{id}, (0\,2)\}$ tree orbits
    (`buildTree3Z2 0..6`), covering ALL 12 rooted 3-op ternary trees. -/
theorem tree3_orbit_Z2 (e : TerExpr) (h : e.opCount = 3) :
    ∃ (orb : Nat) (rev : Bool) (seq : List Nat),
      orb < 7 ∧ listLen seq = 7 ∧
      (if rev then terRev e else e) = buildTree3Z2 orb (nthNat seq) ∧
      leafList (if rev then terRev e else e) = seq := by
  cases e with
  | var _ => cases h
  | app a b c =>
    have hs : a.opCount + b.opCount + c.opCount = 2 := Nat.succ.inj h
    cases hc : c.opCount with
    | zero =>
      rw [hc, Nat.add_zero] at hs; obtain ⟨ic, rfl⟩ := opCount_zero_var hc
      cases hb : b.opCount with
      | zero =>
        rw [hb, Nat.add_zero] at hs; obtain ⟨ib, rfl⟩ := opCount_zero_var hb
        rcases opCount_two_shapes a hs with ⟨v0, v1, v2, v3, v4, rfl⟩ | ⟨v0, v1, v2, v3, v4, rfl⟩ | ⟨v0, v1, v2, v3, v4, rfl⟩
        · exact ⟨2, true, [ic, ib, v4, v3, v2, v1, v0], by decide, rfl, rfl, rfl⟩
        · exact ⟨1, true, [ic, ib, v4, v3, v2, v1, v0], by decide, rfl, rfl, rfl⟩
        · exact ⟨0, true, [ic, ib, v4, v3, v2, v1, v0], by decide, rfl, rfl, rfl⟩
      | succ b1 =>
        cases b1 with
        | zero =>
          have ha : a.opCount = 1 := by rw [hb] at hs; exact Nat.succ.inj hs
          obtain ⟨a0, a1, a2, rfl⟩ := opCount_one_shape ha
          obtain ⟨b0, b1', b2, rfl⟩ := opCount_one_shape hb
          exact ⟨3, true, [ic, b2, b1', b0, a2, a1, a0], by decide, rfl, rfl, rfl⟩
        | succ b2 =>
          have hab : a.opCount + b2 = 0 := by rw [hb] at hs; exact Nat.succ.inj (Nat.succ.inj hs)
          have hb2 : b2 = 0 := by cases b2 with | zero => rfl | succ _ => cases hab
          subst hb2; rw [Nat.add_zero] at hab
          obtain ⟨ia, rfl⟩ := opCount_zero_var hab
          rcases opCount_two_shapes b hb with ⟨v0, v1, v2, v3, v4, rfl⟩ | ⟨v0, v1, v2, v3, v4, rfl⟩ | ⟨v0, v1, v2, v3, v4, rfl⟩
          · exact ⟨4, false, [ia, v0, v1, v2, v3, v4, ic], by decide, rfl, rfl, rfl⟩
          · exact ⟨5, false, [ia, v0, v1, v2, v3, v4, ic], by decide, rfl, rfl, rfl⟩
          · exact ⟨4, true, [ic, v4, v3, v2, v1, v0, ia], by decide, rfl, rfl, rfl⟩
    | succ c1 =>
      cases c1 with
      | zero =>
        have hab : a.opCount + b.opCount = 1 := by rw [hc] at hs; exact Nat.succ.inj hs
        obtain ⟨c0, c1', c2, rfl⟩ := opCount_one_shape hc
        cases hb : b.opCount with
        | zero =>
          rw [hb, Nat.add_zero] at hab
          obtain ⟨ib, rfl⟩ := opCount_zero_var hb
          obtain ⟨a0, a1, a2, rfl⟩ := opCount_one_shape hab
          exact ⟨6, false, [a0, a1, a2, ib, c0, c1', c2], by decide, rfl, rfl, rfl⟩
        | succ b1 =>
          have hab1 : a.opCount + b1 = 0 := by rw [hb] at hab; exact Nat.succ.inj hab
          have hb1 : b1 = 0 := by cases b1 with | zero => rfl | succ _ => cases hab1
          subst hb1; rw [Nat.add_zero] at hab1
          obtain ⟨ia, rfl⟩ := opCount_zero_var hab1
          obtain ⟨b0, b1', b2, rfl⟩ := opCount_one_shape hb
          exact ⟨3, false, [ia, b0, b1', b2, c0, c1', c2], by decide, rfl, rfl, rfl⟩
      | succ c2 =>
        have hab : a.opCount + b.opCount + c2 = 0 := by rw [hc] at hs; exact Nat.succ.inj (Nat.succ.inj hs)
        have hc2 : c2 = 0 := by cases c2 with | zero => rfl | succ _ => cases hab
        subst hc2; rw [Nat.add_zero] at hab
        have hb : b.opCount = 0 := by cases b with | var _ => rfl | app _ _ _ => cases hab
        have ha : a.opCount = 0 := by rw [hb, Nat.add_zero] at hab; exact hab
        obtain ⟨ia, rfl⟩ := opCount_zero_var ha; obtain ⟨ib, rfl⟩ := opCount_zero_var hb
        rcases opCount_two_shapes c hc with ⟨v0, v1, v2, v3, v4, rfl⟩ | ⟨v0, v1, v2, v3, v4, rfl⟩ | ⟨v0, v1, v2, v3, v4, rfl⟩
        · exact ⟨0, false, [ia, ib, v0, v1, v2, v3, v4], by decide, rfl, rfl, rfl⟩
        · exact ⟨1, false, [ia, ib, v0, v1, v2, v3, v4], by decide, rfl, rfl, rfl⟩
        · exact ⟨2, false, [ia, ib, v0, v1, v2, v3, v4], by decide, rfl, rfl, rfl⟩

private theorem terRev_eq_terPerm_p210 (e : TerExpr) : terRev e = terPerm .p210 e := by
  induction e with
  | var _ => rfl
  | app a b c iha ihb ihc =>
    change TerExpr.app (terRev c) (terRev b) (terRev a) = .app (terPerm .p210 c) (terPerm .p210 b) (terPerm .p210 a)
    rw [iha, ihb, ihc]

/-- Every 3-op ternary term belongs to one of the 3 $S_3$ tree orbits (`buildTree3S3 0..2`),
    covering ALL 12 rooted 3-op ternary trees. -/
theorem tree3_orbit_S3 (e : TerExpr) (h : e.opCount = 3) :
    ∃ (orb : Nat) (p : S3Perm) (seq : List Nat),
      orb < 3 ∧ listLen seq = 7 ∧
      terPerm p e = buildTree3S3 orb (nthNat seq) ∧
      leafList (terPerm p e) = seq := by
  obtain ⟨zOrb, rev, zSeq, hzLt, _, hzEq, _⟩ := tree3_orbit_Z2 e h
  have lift (q : S3Perm) (orb : Nat) (hOrb : orb < 3) (seq : List Nat) (hLen : listLen seq = 7)
      (hEq : terPerm q (buildTree3Z2 zOrb (nthNat zSeq)) = buildTree3S3 orb (nthNat seq))
      (hLeaf : leafList (terPerm q (buildTree3Z2 zOrb (nthNat zSeq))) = seq) :
      ∃ (o : Nat) (p : S3Perm) (s : List Nat), o < 3 ∧ listLen s = 7 ∧
        terPerm p e = buildTree3S3 o (nthNat s) ∧ leafList (terPerm p e) = s := by
    cases rev with
    | false =>
      change e = buildTree3Z2 zOrb (nthNat zSeq) at hzEq
      rw [← hzEq] at hEq hLeaf
      exact ⟨orb, q, seq, hOrb, hLen, hEq, hLeaf⟩
    | true =>
      change terRev e = buildTree3Z2 zOrb (nthNat zSeq) at hzEq
      rw [terRev_eq_terPerm_p210] at hzEq
      rw [← hzEq, terPerm_comp] at hEq hLeaf
      exact ⟨orb, s3Comp q .p210, seq, hOrb, hLen, hEq, hLeaf⟩
  let s := nthNat zSeq
  cases zOrb with
  | zero => exact lift .p012 0 (by decide) [s 0, s 1, s 2, s 3, s 4, s 5, s 6] rfl rfl rfl
  | succ o1 => cases o1 with
    | zero => exact lift .p012 1 (by decide) [s 0, s 1, s 2, s 3, s 4, s 5, s 6] rfl rfl rfl
    | succ o2 => cases o2 with
      | zero => exact lift .p102 1 (by decide) [s 1, s 0, s 5, s 3, s 2, s 4, s 6] rfl rfl rfl
      | succ o3 => cases o3 with
        | zero => exact lift .p012 2 (by decide) [s 0, s 1, s 2, s 3, s 4, s 5, s 6] rfl rfl rfl
        | succ o4 => cases o4 with
          | zero => exact lift .p021 1 (by decide) [s 0, s 6, s 1, s 3, s 5, s 4, s 2] rfl rfl rfl
          | succ o5 => cases o5 with
            | zero => exact lift .p021 0 (by decide) [s 0, s 6, s 1, s 5, s 2, s 4, s 3] rfl rfl rfl
            | succ o6 => cases o6 with
              | zero => exact lift .p102 2 (by decide) [s 3, s 1, s 0, s 2, s 5, s 4, s 6] rfl rfl rfl
              | succ _ => exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hzLt))))))))

private theorem tree4_sorted_orbit (a b c : TerExpr)
    (hsum : a.opCount + b.opCount + c.opCount = 3)
    (hab : a.opCount ≤ b.opCount) (hbc : b.opCount ≤ c.opCount) :
    ∃ (orb : Nat) (p : S3Perm) (v0 v1 v2 v3 v4 v5 v6 v7 v8 : Nat),
      orb < 11 ∧
      terPerm p (.app a b c) = buildTree4S3 orb v0 v1 v2 v3 v4 v5 v6 v7 v8 := by
  cases ha : a.opCount with
  | zero =>
    obtain ⟨ia, rfl⟩ := opCount_zero_var ha
    rw [ha, Nat.zero_add] at hsum
    cases hb : b.opCount with
    | zero =>
      obtain ⟨ib, rfl⟩ := opCount_zero_var hb
      rw [hb, Nat.zero_add] at hsum
      -- `(0, 0, 3)`: use `tree3_orbit_Z2` on `c`! Wait: `p012` vs `p102` (both fix `(0,0,3)`!)
      cases c with
      | var _ => cases hsum
      | app c0 c1 c2 =>
        have hcs : c0.opCount + c1.opCount + c2.opCount = 2 := Nat.succ.inj hsum
        cases hc2 : c2.opCount with
        | succ k2 =>
          cases k2 with
          | zero =>
            obtain ⟨x0, x1, x2, rfl⟩ := opCount_one_shape hc2
            have hc01 : c0.opCount + c1.opCount = 1 := by rw [hc2] at hcs; exact Nat.succ.inj hcs
            cases hc1 : c1.opCount with
            | zero =>
              rw [hc1, Nat.add_zero] at hc01
              obtain ⟨ic1, rfl⟩ := opCount_zero_var hc1
              obtain ⟨y0, y1, y2, rfl⟩ := opCount_one_shape hc01
              exact ⟨2, .p102, ib, ia, ic1, y1, y0, y2, x1, x0, x2, by decide, rfl⟩
            | succ k1 =>
              have hc0k : c0.opCount + k1 = 0 := by rw [hc1] at hc01; exact Nat.succ.inj hc01
              have hk1 : k1 = 0 := by cases k1 with | zero => rfl | succ _ => cases hc0k
              subst hk1; rw [Nat.add_zero] at hc0k
              obtain ⟨ic0, rfl⟩ := opCount_zero_var hc0k
              obtain ⟨y0, y1, y2, rfl⟩ := opCount_one_shape hc1
              exact ⟨2, .p012, ia, ib, ic0, y0, y1, y2, x0, x1, x2, by decide, rfl⟩
          | succ k2' =>
            have hc01 : c0.opCount + c1.opCount + k2' = 0 := by rw [hc2] at hcs; exact Nat.succ.inj (Nat.succ.inj hcs)
            have hk2' : k2' = 0 := by cases k2' with | zero => rfl | succ _ => cases hc01
            subst hk2'; rw [Nat.add_zero] at hc01
            have hc1 : c1.opCount = 0 := by cases c1 with | var _ => rfl | app _ _ _ => cases hc01
            have hc0 : c0.opCount = 0 := by rw [hc1, Nat.add_zero] at hc01; exact hc01
            obtain ⟨ic0, rfl⟩ := opCount_zero_var hc0; obtain ⟨ic1, rfl⟩ := opCount_zero_var hc1
            rcases opCount_two_shapes c2 hc2 with ⟨v0, v1, v2, v3, v4, rfl⟩ | ⟨v0, v1, v2, v3, v4, rfl⟩ | ⟨v0, v1, v2, v3, v4, rfl⟩
            · exact ⟨0, .p012, ia, ib, ic0, ic1, v0, v1, v2, v3, v4, by decide, rfl⟩
            · exact ⟨1, .p012, ia, ib, ic0, ic1, v0, v1, v2, v3, v4, by decide, rfl⟩
            · exact ⟨1, .p102, ib, ia, ic1, ic0, v3, v1, v0, v2, v4, by decide, rfl⟩
        | zero =>
          rw [hc2, Nat.add_zero] at hcs; obtain ⟨ic2, rfl⟩ := opCount_zero_var hc2
          cases hc1 : c1.opCount with
          | zero =>
            rw [hc1, Nat.add_zero] at hcs; obtain ⟨ic1, rfl⟩ := opCount_zero_var hc1
            rcases opCount_two_shapes c0 hcs with ⟨v0, v1, v2, v3, v4, rfl⟩ | ⟨v0, v1, v2, v3, v4, rfl⟩ | ⟨v0, v1, v2, v3, v4, rfl⟩
            · exact ⟨3, .p102, ib, ia, ic1, v1, v0, v3, v2, v4, ic2, by decide, rfl⟩
            · exact ⟨5, .p102, ib, ia, ic1, v2, v1, v3, v0, v4, ic2, by decide, rfl⟩
            · exact ⟨4, .p102, ib, ia, ic1, v3, v1, v0, v2, v4, ic2, by decide, rfl⟩
          | succ k1 =>
            cases k1 with
            | zero =>
              have hc0 : c0.opCount = 1 := by rw [hc1] at hcs; exact Nat.succ.inj hcs
              obtain ⟨x0, x1, x2, rfl⟩ := opCount_one_shape hc0
              obtain ⟨y0, y1, y2, rfl⟩ := opCount_one_shape hc1
              exact ⟨6, .p012, ia, ib, x0, x1, x2, y0, y1, y2, ic2, by decide, rfl⟩
            | succ k1' =>
              have hc0k : c0.opCount + k1' = 0 := by rw [hc1] at hcs; exact Nat.succ.inj (Nat.succ.inj hcs)
              have hk1' : k1' = 0 := by cases k1' with | zero => rfl | succ _ => cases hc0k
              subst hk1'; rw [Nat.add_zero] at hc0k
              obtain ⟨ic0, rfl⟩ := opCount_zero_var hc0k
              rcases opCount_two_shapes c1 hc1 with ⟨v0, v1, v2, v3, v4, rfl⟩ | ⟨v0, v1, v2, v3, v4, rfl⟩ | ⟨v0, v1, v2, v3, v4, rfl⟩
              · exact ⟨3, .p012, ia, ib, ic0, v0, v1, v2, v3, v4, ic2, by decide, rfl⟩
              · exact ⟨4, .p012, ia, ib, ic0, v0, v1, v2, v3, v4, ic2, by decide, rfl⟩
              · exact ⟨5, .p012, ia, ib, ic0, v0, v1, v2, v3, v4, ic2, by decide, rfl⟩
    | succ b1 =>
      cases b1 with
      | zero =>
        have hc : c.opCount = 2 := by
          rw [hb, Nat.add_comm 1 c.opCount] at hsum; exact Nat.succ.inj hsum
        obtain ⟨x0, x1, x2, rfl⟩ := opCount_one_shape hb
        rcases opCount_two_shapes c hc with ⟨v0, v1, v2, v3, v4, rfl⟩ | ⟨v0, v1, v2, v3, v4, rfl⟩ | ⟨v0, v1, v2, v3, v4, rfl⟩
        · exact ⟨7, .p012, ia, x0, x1, x2, v0, v1, v2, v3, v4, by decide, rfl⟩
        · exact ⟨8, .p012, ia, x0, x1, x2, v0, v1, v2, v3, v4, by decide, rfl⟩
        · exact ⟨9, .p012, ia, x0, x1, x2, v0, v1, v2, v3, v4, by decide, rfl⟩
      | succ b2 =>
        -- `b.opCount ≥ 2`, so `c.opCount ≥ 2`, impossible since `b + c = 3`
        rw [hb] at hbc hsum
        have h4 : 4 ≤ (b2 + 2) + c.opCount := Nat.add_le_add (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le _))) (Nat.le_trans (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le _))) hbc)
        rw [hsum] at h4; exact False.elim (Nat.not_lt_zero 0 (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ h4))))
  | succ a1 =>
    cases a1 with
    | zero =>
      rw [ha] at hab hsum
      have hb1 : 1 ≤ b.opCount := hab
      have hc1 : 1 ≤ c.opCount := Nat.le_trans hb1 hbc
      have hbc2 : b.opCount + c.opCount = 2 := by
        rw [Nat.add_comm 1 b.opCount, Nat.add_assoc, Nat.add_comm 1 c.opCount, ← Nat.add_assoc] at hsum
        exact Nat.succ.inj hsum
      have hbEq : b.opCount = 1 := by
        have hle : b.opCount ≤ 1 := Nat.le_of_add_le_add_right (Nat.le_trans (Nat.add_le_add_left hc1 b.opCount) (Nat.le_of_eq hbc2))
        exact Nat.le_antisymm hle hb1
      have hcEq : c.opCount = 1 := by
        rw [hbEq, Nat.add_comm 1 c.opCount] at hbc2; exact Nat.succ.inj hbc2
      obtain ⟨x0, x1, x2, rfl⟩ := opCount_one_shape ha
      obtain ⟨y0, y1, y2, rfl⟩ := opCount_one_shape hbEq
      obtain ⟨z0, z1, z2, rfl⟩ := opCount_one_shape hcEq
      exact ⟨10, .p012, x0, x1, x2, y0, y1, y2, z0, z1, z2, by decide, rfl⟩
    | succ a2 =>
      rw [ha] at hab hsum
      have h6 : 6 ≤ a2 + 2 + b.opCount + c.opCount := by
        have hb2 : 2 ≤ b.opCount := Nat.le_trans (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le _))) hab
        have hc2 : 2 ≤ c.opCount := Nat.le_trans hb2 hbc
        exact Nat.add_le_add (Nat.add_le_add (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le _))) hb2) hc2
      rw [hsum] at h6; exact False.elim (Nat.not_lt_zero 2 (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ h6))))

/-- Every 4-op ternary term belongs to one of the 11 $S_3$ tree orbits (`buildTree4S3 0..10`),
    covering ALL 55 rooted 4-op ternary trees. -/
theorem tree4_orbit_S3 (e : TerExpr) (h : e.opCount = 4) :
    ∃ (orb : Nat) (p : S3Perm) (v0 v1 v2 v3 v4 v5 v6 v7 v8 : Nat),
      orb < 11 ∧ terPerm p e = buildTree4S3 orb v0 v1 v2 v3 v4 v5 v6 v7 v8 := by
  cases e with
  | var _ => cases h
  | app a b c =>
    have hs : a.opCount + b.opCount + c.opCount = 3 := Nat.succ.inj h
    -- Pick sorting permutation `p0` so `(terPerm p0 (.app a b c))` has sorted child opCounts!
    let ka := a.opCount; let kb := b.opCount; let kc := c.opCount
    have finish (p0 : S3Perm) (a' b' c' : TerExpr)
        (hp0 : terPerm p0 (.app a b c) = .app a' b' c')
        (hsum' : a'.opCount + b'.opCount + c'.opCount = 3)
        (h1 : a'.opCount ≤ b'.opCount) (h2 : b'.opCount ≤ c'.opCount) :
        ∃ (orb : Nat) (p : S3Perm) (v0 v1 v2 v3 v4 v5 v6 v7 v8 : Nat),
          orb < 11 ∧ terPerm p (.app a b c) = buildTree4S3 orb v0 v1 v2 v3 v4 v5 v6 v7 v8 := by
      obtain ⟨orb, p1, v0, v1, v2, v3, v4, v5, v6, v7, v8, hlt, heq⟩ :=
        tree4_sorted_orbit a' b' c' hsum' h1 h2
      rw [← hp0, terPerm_comp] at heq
      exact ⟨orb, s3Comp p1 p0, v0, v1, v2, v3, v4, v5, v6, v7, v8, hlt, heq⟩
    cases Nat.le_total ka kb with
    | inl hab =>
      cases Nat.le_total kb kc with
      | inl hbc =>
        exact finish .p012 (terPerm .p012 a) (terPerm .p012 b) (terPerm .p012 c) rfl
          (by rw [opCount_terPerm, opCount_terPerm, opCount_terPerm]; exact hs)
          (by rw [opCount_terPerm, opCount_terPerm]; exact hab)
          (by rw [opCount_terPerm, opCount_terPerm]; exact hbc)
      | inr hcb =>
        cases Nat.le_total ka kc with
        | inl hac =>
          exact finish .p021 (terPerm .p021 a) (terPerm .p021 c) (terPerm .p021 b) rfl
            (by rw [opCount_terPerm, opCount_terPerm, opCount_terPerm, Nat.add_assoc, Nat.add_comm kc kb, ← Nat.add_assoc]; exact hs)
            (by rw [opCount_terPerm, opCount_terPerm]; exact hac)
            (by rw [opCount_terPerm, opCount_terPerm]; exact hcb)
        | inr hca =>
          exact finish .p201 (terPerm .p201 c) (terPerm .p201 a) (terPerm .p201 b) rfl
            (by rw [opCount_terPerm, opCount_terPerm, opCount_terPerm, Nat.add_assoc, Nat.add_comm kc (ka + kb)]; exact hs)
            (by rw [opCount_terPerm, opCount_terPerm]; exact hca)
            (by rw [opCount_terPerm, opCount_terPerm]; exact hab)
    | inr hba =>
      cases Nat.le_total ka kc with
      | inl hac =>
        exact finish .p102 (terPerm .p102 b) (terPerm .p102 a) (terPerm .p102 c) rfl
          (by rw [opCount_terPerm, opCount_terPerm, opCount_terPerm, Nat.add_comm kb ka]; exact hs)
          (by rw [opCount_terPerm, opCount_terPerm]; exact hba)
          (by rw [opCount_terPerm, opCount_terPerm]; exact hac)
      | inr hca =>
        cases Nat.le_total kb kc with
        | inl hbc =>
          exact finish .p120 (terPerm .p120 b) (terPerm .p120 c) (terPerm .p120 a) rfl
            (by rw [opCount_terPerm, opCount_terPerm, opCount_terPerm, Nat.add_comm (kb + kc) ka, ← Nat.add_assoc]; exact hs)
            (by rw [opCount_terPerm, opCount_terPerm]; exact hbc)
            (by rw [opCount_terPerm, opCount_terPerm]; exact hca)
        | inr hcb =>
          exact finish .p210 (terPerm .p210 c) (terPerm .p210 b) (terPerm .p210 a) rfl
            (by rw [opCount_terPerm, opCount_terPerm, opCount_terPerm, Nat.add_comm kc kb, Nat.add_assoc, Nat.add_comm kc ka, ← Nat.add_assoc, Nat.add_comm kb ka]; exact hs)
            (by rw [opCount_terPerm, opCount_terPerm]; exact hcb)
            (by rw [opCount_terPerm, opCount_terPerm]; exact hba)

/-! ### Part 7: 100% Lean-Kernel-Certified 3-Op Non-Abelian Heap Impossibility (ALL Variables!) -/

def tIntHeap (a b c : Int) : Int := a - b + c

theorem tIntHeap_isHeap : IsHeap tIntHeap := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro x y; unfold tIntHeap; exact Int.sub_add_cancel x y
  · intro x y; unfold tIntHeap; rw [Int.sub_self, Int.zero_add]
  · intro a b c d e; unfold tIntHeap
    rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.add_assoc (a + -b) c (-d), Int.add_assoc (a + -b) (c + -d) e]

def negVars (pos : Bool) : TerExpr → List Nat
  | .var i     => match pos with | true => [] | false => [i]
  | .app a b c => negVars pos a ++ negVars (!pos) b ++ negVars pos c

private theorem listLen_append {α : Type} (xs ys : List α) :
    listLen (xs ++ ys) = listLen xs + listLen ys := by
  induction xs with
  | nil => exact (Nat.zero_add _).symm
  | cons _ rest ih =>
    change listLen (rest ++ ys) + 1 = (listLen rest + 1) + listLen ys
    rw [ih, Nat.add_assoc (listLen rest) 1 (listLen ys), Nat.add_comm 1 (listLen ys), ← Nat.add_assoc]

private theorem negVars_len (e : TerExpr) :
    listLen (negVars true e) = e.opCount ∧ listLen (negVars false e) = e.opCount + 1 := by
  induction e with
  | var _ => exact ⟨rfl, rfl⟩
  | app a b c iha ihb ihc =>
    constructor
    · change listLen (negVars true a ++ negVars false b ++ negVars true c) = a.opCount + b.opCount + c.opCount + 1
      rw [listLen_append, listLen_append, iha.1, ihb.2, ihc.1]
      rw [← Nat.add_assoc a.opCount b.opCount 1, Nat.add_assoc (a.opCount + b.opCount) 1 c.opCount, Nat.add_comm 1 c.opCount, ← Nat.add_assoc]
    · change listLen (negVars false a ++ negVars true b ++ negVars false c) = a.opCount + b.opCount + c.opCount + 1 + 1
      rw [listLen_append, listLen_append, iha.2, ihb.1, ihc.2]
      rw [Nat.add_assoc a.opCount 1 b.opCount, Nat.add_comm 1 b.opCount, ← Nat.add_assoc a.opCount b.opCount 1]
      rw [Nat.add_assoc (a.opCount + b.opCount) 1 (c.opCount + 1), Nat.add_comm 1 (c.opCount + 1), ← Nat.add_assoc, ← Nat.add_assoc]

private theorem listAny_append {p : Nat → Bool} {xs ys : List Nat} :
    listAny p (xs ++ ys) = (listAny p xs || listAny p ys) := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    change (p x || listAny p (rest ++ ys)) = ((p x || listAny p rest) || listAny p ys)
    rw [ih]; cases p x <;> cases listAny p rest <;> cases listAny p ys <;> rfl

private theorem int_ofNat_add (m n : Nat) : Int.ofNat (m + n) = Int.ofNat m + Int.ofNat n := rfl

private def countSign (v : Nat) (pos : Bool) : TerExpr → Nat × Nat
  | .var i =>
    match natBeq i v with
    | false => (0, 0)
    | true  => match pos with | true => (1, 0) | false => (0, 1)
  | .app a b c =>
    let ra := countSign v pos a
    let rb := countSign v (!pos) b
    let rc := countSign v pos c
    (ra.1 + rb.1 + rc.1, ra.2 + rb.2 + rc.2)

private theorem countSign_eval (v : Nat) :
    ∀ (e : TerExpr),
      let env : Nat → Int := fun i => match natBeq i v with | true => 1 | false => 0
      (e.eval tIntHeap env + Int.ofNat (countSign v true e).2 = Int.ofNat (countSign v true e).1) ∧
      (-(e.eval tIntHeap env) + Int.ofNat (countSign v false e).2 = Int.ofNat (countSign v false e).1) := by
  intro e
  induction e with
  | var i =>
    change ((match natBeq i v with | true => (1 : Int) | false => 0) +
            Int.ofNat (match natBeq i v with | false => (0, 0) | true => (1, 0)).2 =
            Int.ofNat (match natBeq i v with | false => (0, 0) | true => (1, 0)).1) ∧
           (-((match natBeq i v with | true => (1 : Int) | false => 0)) +
            Int.ofNat (match natBeq i v with | false => (0, 0) | true => (0, 1)).2 =
            Int.ofNat (match natBeq i v with | false => (0, 0) | true => (0, 1)).1)
    cases natBeq i v <;> exact ⟨rfl, rfl⟩
  | app a b c iha ihb ihc =>
    have combine (x y z : Int) (px nx py ny pz nz : Nat)
        (hx : x + Int.ofNat nx = Int.ofNat px)
        (hy : y + Int.ofNat ny = Int.ofNat py)
        (hz : z + Int.ofNat nz = Int.ofNat pz) :
        (x + y + z) + Int.ofNat (nx + ny + nz) = Int.ofNat (px + py + pz) := by
      rw [int_ofNat_add, int_ofNat_add, int_ofNat_add, int_ofNat_add]
      rw [← hx, ← hy, ← hz]
      rw [Int.add_assoc (x + y) z _, ← Int.add_assoc z (Int.ofNat nx + Int.ofNat ny) (Int.ofNat nz)]
      rw [Int.add_comm z (Int.ofNat nx + Int.ofNat ny), Int.add_assoc (Int.ofNat nx + Int.ofNat ny) z (Int.ofNat nz)]
      rw [← Int.add_assoc (x + y) (Int.ofNat nx + Int.ofNat ny) (z + Int.ofNat nz)]
      congr 1
      rw [Int.add_assoc x y _, ← Int.add_assoc y (Int.ofNat nx) (Int.ofNat ny)]
      rw [Int.add_comm y (Int.ofNat nx), Int.add_assoc (Int.ofNat nx) y (Int.ofNat ny)]
      rw [← Int.add_assoc x (Int.ofNat nx) (y + Int.ofNat ny)]
    constructor
    · let env : Nat → Int := fun i => match natBeq i v with | true => 1 | false => 0
      change (a.eval tIntHeap env - b.eval tIntHeap env + c.eval tIntHeap env) +
             Int.ofNat ((countSign v true a).2 + (countSign v false b).2 + (countSign v true c).2) =
             Int.ofNat ((countSign v true a).1 + (countSign v false b).1 + (countSign v true c).1)
      rw [Int.sub_eq_add_neg]
      exact combine _ _ _ _ _ _ _ _ _ iha.1 ihb.2 ihc.1
    · let env : Nat → Int := fun i => match natBeq i v with | true => 1 | false => 0
      change -(a.eval tIntHeap env - b.eval tIntHeap env + c.eval tIntHeap env) +
             Int.ofNat ((countSign v false a).2 + (countSign v true b).2 + (countSign v false c).2) =
             Int.ofNat ((countSign v false a).1 + (countSign v true b).1 + (countSign v false c).1)
      have hneg : -(a.eval tIntHeap env - b.eval tIntHeap env + c.eval tIntHeap env) =
                  -(a.eval tIntHeap env) + b.eval tIntHeap env + -(c.eval tIntHeap env) := by
        rw [Int.sub_eq_add_neg, Int.neg_add, Int.neg_add, Int.neg_neg]
      rw [hneg]
      exact combine _ _ _ _ _ _ _ _ _ iha.2 ihb.1 ihc.2

private theorem countSign_neg_zero (v : Nat) (e : TerExpr) (pos : Bool)
    (hno : listAny (natBeq v) (negVars pos e) = false) :
    (countSign v pos e).2 = 0 := by
  induction e generalizing pos with
  | var i =>
    cases pos with
    | true =>
      change (match natBeq i v with | false => (0, 0) | true => (1, 0)).2 = 0
      cases natBeq i v <;> rfl
    | false =>
      change (natBeq v i || false) = false at hno
      have hni : natBeq i v = false := by
        cases hq : natBeq i v
        · rfl
        · rw [eq_of_natBeq hq, natBeq_refl v] at hno; cases hno
      change (match natBeq i v with | false => (0, 0) | true => (0, 1)).2 = 0
      rw [hni]
  | app a b c iha ihb ihc =>
    change listAny (natBeq v) (negVars pos a ++ negVars (!pos) b ++ negVars pos c) = false at hno
    rw [listAny_append, listAny_append] at hno
    cases ha : listAny (natBeq v) (negVars pos a) <;> (try rw [ha] at hno; cases hno)
    cases hb : listAny (natBeq v) (negVars (!pos) b) <;> (try rw [ha, hb] at hno; cases hno)
    rw [ha, hb] at hno
    change (countSign v pos a).2 + (countSign v (!pos) b).2 + (countSign v pos c).2 = 0
    rw [iha pos ha, ihb (!pos) hb, ihc pos hno]

private theorem countSign_pos_of_hasVar (v : Nat) (e : TerExpr) (pos : Bool)
    (hhas : terHasVar v e = true) :
    0 < (countSign v pos e).1 + (countSign v pos e).2 := by
  induction e generalizing pos with
  | var i =>
    change natBeq i v = true at hhas
    cases pos with
    | true =>
      change 0 < (match natBeq i v with | false => (0, 0) | true => (1, 0)).1 +
                 (match natBeq i v with | false => (0, 0) | true => (1, 0)).2
      rw [hhas]; exact Nat.zero_lt_succ 0
    | false =>
      change 0 < (match natBeq i v with | false => (0, 0) | true => (0, 1)).1 +
                 (match natBeq i v with | false => (0, 0) | true => (0, 1)).2
      rw [hhas]; exact Nat.zero_lt_succ 0
  | app a b c iha ihb ihc =>
    change (terHasVar v a || terHasVar v b || terHasVar v c) = true at hhas
    change 0 < ((countSign v pos a).1 + (countSign v (!pos) b).1 + (countSign v pos c).1) +
               ((countSign v pos a).2 + (countSign v (!pos) b).2 + (countSign v pos c).2)
    have rearr (a1 b1 c1 a2 b2 c2 : Nat) :
        (a1 + b1 + c1) + (a2 + b2 + c2) = (a1 + a2) + (b1 + b2) + (c1 + c2) := by
      rw [Nat.add_assoc (a1 + b1) c1, ← Nat.add_assoc c1 (a2 + b2) c2, Nat.add_comm c1 (a2 + b2)]
      rw [Nat.add_assoc (a2 + b2) c1 c2, ← Nat.add_assoc (a1 + b1) (a2 + b2) (c1 + c2)]
      congr 1
      rw [Nat.add_assoc a1 b1, ← Nat.add_assoc b1 a2 b2, Nat.add_comm b1 a2]
      rw [Nat.add_assoc a2 b1 b2, ← Nat.add_assoc a1 a2 (b1 + b2)]
    rw [rearr]
    cases ha : terHasVar v a
    · cases hb : terHasVar v b
      · rw [ha, hb] at hhas
        exact Nat.lt_of_lt_of_le (ihc pos hhas) (Nat.le_add_left _ _)
      · have h1 := ihb (!pos) hb
        exact Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le h1 (Nat.le_add_left _ _)) (Nat.le_add_right _ _)
    · have h1 := iha pos ha
      exact Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le h1 (Nat.le_add_right _ _)) (Nat.le_add_right _ _)

/-- **Universal Variable-Count Ceiling for Heaps (ANY Operator Count `k`!):**
    Every `k`-op absorption identity `lhs = .var r` valid in `(Int, fun a b c => a - b + c)`
    (hence every `k`-op single axiom for Abelian or Non-Abelian Heaps) uses at most `k + 1`
    distinct variables (all occurring in `r :: negVars true lhs`). -/
theorem heap_op_var_ceiling (lhs : TerExpr) (r : Nat)
    (hvalid : ∀ env : Nat → Int, lhs.eval tIntHeap env = env r) :
    UsesAtMostVars (lhs.opCount + 1) lhs r := by
  refine ⟨r :: negVars true lhs, ?_, ?_, ?_⟩
  · change listLen (negVars true lhs) + 1 ≤ lhs.opCount + 1
    rw [(negVars_len lhs).1]; exact Nat.le_refl _
  · have hAll : ∀ e : TerExpr, (∀ v, terHasVar v e = true → terHasVar v lhs = true) →
        terVarsInList (r :: negVars true lhs) e = true := by
      intro e
      induction e with
      | var v =>
        intro hv
        have hhas : terHasVar v lhs = true := hv v (natBeq_refl v)
        change (natBeq v r || listAny (natBeq v) (negVars true lhs)) = true
        cases hvr : natBeq v r
        · cases hneg : listAny (natBeq v) (negVars true lhs)
          · exfalso
            let env : Nat → Int := fun i => match natBeq i v with | true => 1 | false => 0
            have hn0 : (countSign v true lhs).2 = 0 := countSign_neg_zero v lhs true hneg
            have hpPos : 0 < (countSign v true lhs).1 := by
              have h := countSign_pos_of_hasVar v lhs true hhas
              rw [hn0, Nat.add_zero] at h; exact h
            have hEv := (countSign_eval v lhs).1
            have hEq : lhs.eval tIntHeap env = env r := hvalid env
            have hrv : natBeq r v = false := by
              cases hq : natBeq r v
              · rfl
              · rw [eq_of_natBeq hq, natBeq_refl] at hvr; cases hvr
            have h0 : env r = 0 := by change (match natBeq r v with | true => (1 : Int) | false => 0) = 0; rw [hrv]
            rw [hEq, h0, hn0] at hEv
            have hp0 : 0 = (countSign v true lhs).1 := Int.ofNat.inj hEv
            rw [← hp0] at hpPos
            exact Nat.lt_irrefl 0 hpPos
          · rfl
        · rfl
      | app a b c iha ihb ihc =>
        intro hsub
        change (terVarsInList _ a && terVarsInList _ b && terVarsInList _ c) = true
        rw [iha (fun v hv => hsub v (by change (terHasVar v a || terHasVar v b || terHasVar v c) = true; rw [hv]; rfl)),
            ihb (fun v hv => hsub v (by change (terHasVar v a || terHasVar v b || terHasVar v c) = true; rw [hv]; cases terHasVar v a <;> rfl)),
            ihc (fun v hv => hsub v (by change (terHasVar v a || terHasVar v b || terHasVar v c) = true; rw [hv]; cases terHasVar v a <;> cases terHasVar v b <;> rfl))]
        rfl
    exact hAll lhs (fun _ h => h)
  · change (natBeq r r || listAny (natBeq r) (negVars true lhs)) = true
    rw [natBeq_refl r]; rfl

private def s3MulTbl : List Nat := [
  0,1,2,3,4,5, 1,0,5,4,3,2, 2,4,0,5,1,3,
  3,5,4,0,2,1, 4,2,3,1,5,0, 5,3,1,2,0,4
]

private def s3InvTbl : List Nat := [0, 1, 2, 3, 5, 4]

private def s3MulNat (a b : Nat) : Nat := nthNat s3MulTbl (a * 6 + b)
private def s3InvNat (a : Nat) : Nat := nthNat s3InvTbl a

private theorem s3MulNat_lt (a b : Fin 6) : s3MulNat a.val b.val < 6 := by revert a b; decide
private theorem s3InvNat_lt (a : Fin 6) : s3InvNat a.val < 6 := by revert a; decide

private def s3Mul (a b : Fin 6) : Fin 6 := ⟨s3MulNat a.val b.val, s3MulNat_lt a b⟩
private def s3InvF (a : Fin 6) : Fin 6 := ⟨s3InvNat a.val, s3InvNat_lt a⟩

private theorem s3Mul_assoc (a b c : Fin 6) : s3Mul (s3Mul a b) c = s3Mul a (s3Mul b c) := by
  revert a b c; decide
private theorem s3Mul_inv_left (a : Fin 6) : s3Mul (s3InvF a) a = ⟨0, by decide⟩ := by
  revert a; decide
private theorem s3Mul_inv_right (a : Fin 6) : s3Mul a (s3InvF a) = ⟨0, by decide⟩ := by
  revert a; decide
private theorem s3Mul_zero_left (a : Fin 6) : s3Mul ⟨0, by decide⟩ a = a := by
  revert a; decide
private theorem s3Mul_zero_right (a : Fin 6) : s3Mul a ⟨0, by decide⟩ = a := by
  revert a; decide

private def s3HeapNat (a b c : Nat) : Nat :=
  s3MulNat (s3MulNat a (s3InvNat b)) c

/-- Non-abelian `S₃` heap `x * y⁻¹ * z` on `Fin 6` (zero axioms). -/
def tS3Heap (a b c : Fin 6) : Fin 6 :=
  s3Mul (s3Mul a (s3InvF b)) c

theorem tS3Heap_isHeap : IsHeap tS3Heap := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro x y; unfold tS3Heap
    rw [s3Mul_assoc, s3Mul_inv_left, s3Mul_zero_right]
  · intro x y; unfold tS3Heap
    rw [s3Mul_inv_right, s3Mul_zero_left]
  · intro a b c d e; unfold tS3Heap
    rw [s3Mul_assoc (s3Mul a (s3InvF b)) c (s3InvF d), s3Mul_assoc (s3Mul a (s3InvF b)) (s3Mul c (s3InvF d)) e]

def heap3Fin2Pool : List (List Nat) := [
  [0, 1, 0, 0, 1, 1, 0, 1],
  [0, 1, 0, 1, 0, 1, 0, 1],
  [0, 0, 1, 1, 0, 0, 1, 1],
  [0, 0, 0, 0, 1, 1, 1, 1],
  [0, 1, 1, 0, 0, 0, 0, 1],
  [0, 0, 1, 0, 1, 0, 0, 1]
]

def heap3Fin3Pool : List (List Nat) := [
  [1, 2, 0, 0, 1, 2, 2, 0, 1, 2, 0, 1, 1, 2, 0, 0, 1, 2, 0, 1, 2, 2, 0, 1, 1, 2, 0],
  [0, 1, 2, 2, 2, 0, 1, 0, 1, 2, 0, 1, 0, 1, 2, 1, 2, 0, 1, 2, 1, 2, 0, 0, 0, 1, 2],
  [2, 0, 1, 0, 1, 2, 1, 2, 0, 1, 2, 0, 2, 0, 1, 0, 1, 2, 0, 1, 2, 1, 2, 0, 2, 0, 1],
  [1, 0, 2, 2, 1, 0, 0, 2, 1, 2, 1, 0, 0, 2, 1, 1, 0, 2, 0, 2, 1, 1, 0, 2, 2, 1, 0]
]

def failsHeapN (dom : List Nat) (op : Nat → Nat → Nat → Nat) : Bool :=
  failsMalcevN dom op ||
  listAny (fun a => listAny (fun b => listAny (fun c => listAny (fun d => listAny (fun e =>
    !(natBeq (op (op a b c) d e) (op a b (op c d e)))) dom) dom) dom) dom) dom

theorem heap3_pools_well_formed_and_refute :
    (listAll (validTable 2 8) heap3Fin2Pool &&
     listAll (validTable 3 27) heap3Fin3Pool &&
     listAll (fun c => failsHeapN [0, 1] (boolOpNat c)) heap3Fin2Pool &&
     listAll (fun m => failsHeapN [0, 1, 2] (tblOp3Nat m)) heap3Fin3Pool) = true :=
  rfl

private def evalNat4 (op : Nat → Nat → Nat → Nat) (x0 x1 x2 x3 : Nat) : TerExpr → Nat
  | .var 0 => x0 | .var 1 => x1 | .var 2 => x2 | .var _ => x3
  | .app a b c => op (evalNat4 op x0 x1 x2 x3 a) (evalNat4 op x0 x1 x2 x3 b) (evalNat4 op x0 x1 x2 x3 c)

private def satBool4 (code : List Nat) (lhs : TerExpr) (r : Nat) : Bool :=
  all2 fun x0 => all2 fun x1 => all2 fun x2 => all2 fun x3 =>
    let rv := match r with | 0 => x0 | 1 => x1 | 2 => x2 | _ => x3
    natBeq (evalNat4 (boolOpNat code) x0 x1 x2 x3 lhs) rv

private def satTbl3_4 (tbl : List Nat) (lhs : TerExpr) (r : Nat) : Bool :=
  all3 fun x0 => all3 fun x1 => all3 fun x2 => all3 fun x3 =>
    let rv := match r with | 0 => x0 | 1 => x1 | 2 => x2 | _ => x3
    natBeq (evalNat4 (tblOp3Nat tbl) x0 x1 x2 x3 lhs) rv

private def satSign4 (lhs : TerExpr) (r : Nat) : Bool :=
  let chk (v : Nat) : Bool :=
    let c := countSign v true lhs
    match natBeq r v with
    | true  => natBeq c.1 (c.2 + 1)
    | false => natBeq c.1 c.2
  chk 0 && chk 1 && chk 2 && chk 3

private def pick4 (r x0 x1 x2 x3 : Nat) : Nat :=
  match r with | 0 => x0 | 1 => x1 | 2 => x2 | _ => x3

private def satS3Sample (lhs : TerExpr) (r : Nat) : Bool :=
  let chk (x0 x1 x2 x3 : Nat) : Bool :=
    natBeq (evalNat4 s3HeapNat x0 x1 x2 x3 lhs) (pick4 r x0 x1 x2 x3)
  chk 0 1 2 4 && chk 1 2 4 3 && chk 2 4 1 5 && chk 4 1 3 2 && chk 1 0 2 3 && chk 2 1 0 4

def checkHeap3Orbit (orb : Nat) : Bool :=
  allRgf4Aux (fun seq =>
    let s := nthNat seq
    let lhs := buildTree3Z2 orb s
    let r := s 7
    !(satSign4 lhs r) ||
    !(satS3Sample lhs r) ||
    listAny (fun c => satBool4 c lhs r) heap3Fin2Pool ||
    listAny (fun m => satTbl3_4 m lhs r) heap3Fin3Pool) 0 8 []

private theorem exact_3op_4var_heap_orb0 : checkHeap3Orbit 0 = true := rfl
private theorem exact_3op_4var_heap_orb1 : checkHeap3Orbit 1 = true := rfl
private theorem exact_3op_4var_heap_orb2 : checkHeap3Orbit 2 = true := rfl
private theorem exact_3op_4var_heap_orb3 : checkHeap3Orbit 3 = true := rfl
private theorem exact_3op_4var_heap_orb4 : checkHeap3Orbit 4 = true := rfl
set_option maxHeartbeats 800000 in
private theorem exact_3op_4var_heap_orb5 : checkHeap3Orbit 5 = true := rfl
private theorem exact_3op_4var_heap_orb6 : checkHeap3Orbit 6 = true := rfl

theorem exact_3op_allvars_nonabelian_heap_impossible :
    checkHeap3Orbit 0 = true ∧ checkHeap3Orbit 1 = true ∧ checkHeap3Orbit 2 = true ∧
    checkHeap3Orbit 3 = true ∧ checkHeap3Orbit 4 = true ∧ checkHeap3Orbit 5 = true ∧
    checkHeap3Orbit 6 = true :=
  ⟨exact_3op_4var_heap_orb0, exact_3op_4var_heap_orb1, exact_3op_4var_heap_orb2,
   exact_3op_4var_heap_orb3, exact_3op_4var_heap_orb4, exact_3op_4var_heap_orb5,
   exact_3op_4var_heap_orb6⟩

/-! ### Part 8: Universal (`∀`) Semantic Classification & Impossibility Theorems -/

private theorem terVarsInList_leaf_mem (vs : List Nat) (e : TerExpr)
    (h : terVarsInList vs e = true) : ∀ w, InList w (leafList e) → listAny (natBeq w) vs = true := by
  induction e with
  | var i =>
    intro w hw; cases hw with | head => exact h | tail ht => cases ht
  | app a b c iha ihb ihc =>
    change (terVarsInList vs a && terVarsInList vs b && terVarsInList vs c) = true at h
    cases ha : terVarsInList vs a <;> (try rw [ha] at h; cases h)
    cases hb : terVarsInList vs b <;> (try rw [ha, hb] at h; cases h)
    rw [ha, hb] at h
    intro w hw
    have inApp : ∀ {xs ys : List Nat}, InList w (xs ++ ys) → InList w xs ∨ InList w ys := by
      intro xs ys hxy
      induction xs with
      | nil => exact Or.inr hxy
      | cons _ zs ih => cases hxy with | head => exact Or.inl (InList.head w zs) | tail ht => cases ih ht with | inl l => exact Or.inl (InList.tail l) | inr r => exact Or.inr r
    cases inApp hw with
    | inl hab => cases inApp hab with | inl ha' => exact iha ha w ha' | inr hb' => exact ihb hb w hb'
    | inr hc' => exact ihc h w hc'

private theorem inList_append_left {α : Type} {x : α} {xs ys : List α} (h : InList x xs) :
    InList x (xs ++ ys) := by
  induction h with
  | head => exact InList.head _ (_ ++ ys)
  | tail _ ih => exact InList.tail ih

private theorem inList_append_right {α : Type} {x : α} (xs : List α) {ys : List α} (h : InList x ys) :
    InList x (xs ++ ys) := by
  induction xs with
  | nil => exact h
  | cons _ _ ih => exact InList.tail ih

private theorem terVarsInList_of_leafList (xs : List Nat) (e : TerExpr)
    (h : ∀ w, InList w (leafList e) → InList w xs) :
    ∀ env1 env2 : Nat → α, (∀ w, InList w xs → env1 w = env2 w) →
      ∀ (t : α → α → α → α), e.eval t env1 = e.eval t env2 := by
  induction e with
  | var i =>
    intro env1 env2 heq _
    exact heq i (h i (InList.head i []))
  | app a b c iha ihb ihc =>
    intro env1 env2 heq t
    change t (a.eval t env1) (b.eval t env1) (c.eval t env1) =
           t (a.eval t env2) (b.eval t env2) (c.eval t env2)
    rw [iha (fun w hw => h w (inList_append_left (inList_append_left hw))) env1 env2 heq t,
        ihb (fun w hw => h w (inList_append_left (inList_append_right _ hw))) env1 env2 heq t,
        ihc (fun w hw => h w (inList_append_right _ hw)) env1 env2 heq t]

/-- Generic zero-axiom RGF canonicalization lemma: given `lhs` and `r` whose variables lie in
    some list of length `≤ K`, constructs `(seen, ρ)` such that `seq := (leafList lhs ++ [r]).map ρ`
    satisfies `isRgfBound K 0 seq = true`, `terVarsBelow K (terRename ρ lhs) = true`,
    `natLt (ρ r) K = true`, and any algebra satisfying `(terRename ρ lhs, ρ r)` also satisfies
    `(lhs, r)`. -/
private theorem rgf_reduce_pair (K : Nat) (lhs : TerExpr) (r : Nat) (huse : UsesAtMostVars K lhs r) :
    ∃ (seen : List Nat) (ρ : Nat → Nat),
      let raw := leafList lhs ++ [r]
      let seq := raw.map ρ
      listLen seen ≤ K ∧
      isRgfBound K 0 seq = true ∧
      terVarsBelow K (terRename ρ lhs) = true ∧
      natLt (ρ r) K = true ∧
      (∀ (α : Type) (t : α → α → α → α),
        (∀ env : Nat → α, (terRename ρ lhs).eval t env = env (ρ r)) →
        (∀ env : Nat → α, lhs.eval t env = env r)) ∧
      (∀ u v : Nat, InList u raw → InList v raw → ρ u = ρ v → u = v) := by
  obtain ⟨vs, hvsLen, hvsL, hvsR⟩ := huse
  let raw := leafList lhs ++ [r]
  let enc := rgfEncodeAux [] raw
  let seen := enc.2
  let ρ := rgfLookup seen
  have hseenLen : listLen seen ≤ K := by
    have hcov := rgfEncodeAux_len_le_cover [] raw vs (fun w hw _ => by
      have inApp : ∀ {xs ys : List Nat}, InList w (xs ++ ys) → InList w xs ∨ InList w ys := by
        intro xs ys hxy
        induction xs with
        | nil => exact Or.inr hxy
        | cons _ zs ih => cases hxy with | head => exact Or.inl (InList.head w zs) | tail ht => cases ih ht with | inl l => exact Or.inl (InList.tail l) | inr r => exact Or.inr r
      cases inApp hw with
      | inl hwl => exact terVarsInList_leaf_mem vs lhs hvsL w hwl
      | inr hwr => cases hwr with | head => exact hvsR | tail ht => cases ht)
    dsimp only [listLen] at hcov; rw [Nat.zero_add] at hcov
    exact Nat.le_trans hcov hvsLen
  have hseqEq : enc.1 = raw.map ρ := rgfEncodeAux_seq_eq_map [] raw
  have hrgf : isRgfBound K 0 (raw.map ρ) = true := by
    rw [← hseqEq]; exact rgfEncodeAux_isRgf K [] raw hseenLen
  have hvarLt : ∀ w, InList w raw → natLt (ρ w) K = true := by
    intro w hw
    obtain ⟨idx, hidx⟩ := rgfEncodeAux_find_in [] raw w hw
    obtain ⟨_, hlt, _⟩ := findIdxAux_sound hidx
    rw [Nat.zero_add] at hlt
    have hρ : ρ w = idx := by unfold ρ rgfLookup; rw [hidx]
    rw [hρ]; exact natLt_of_lt (Nat.lt_of_lt_of_le hlt hseenLen)
  have hbelowL : ∀ e : TerExpr, (∀ w, InList w (leafList e) → InList w raw) →
      terVarsBelow K (terRename ρ e) = true := by
    intro e
    induction e with
    | var i => intro hi; exact hvarLt i (hi i (InList.head i []))
    | app a b c iha ihb ihc =>
      intro hsub
      change (terVarsBelow K (terRename ρ a) && terVarsBelow K (terRename ρ b) && terVarsBelow K (terRename ρ c)) = true
      rw [iha (fun w hw => hsub w (inList_append_left (inList_append_left hw))),
          ihb (fun w hw => hsub w (inList_append_left (inList_append_right _ hw))),
          ihc (fun w hw => hsub w (inList_append_right _ hw))]
      rfl
  refine ⟨seen, ρ, hseenLen, hrgf, hbelowL lhs (fun _ h => inList_append_left h),
          hvarLt r (inList_append_right _ (InList.head r [])), ?_, ?_⟩
  · intro α t hsat env
    let env' : Nat → α := fun k => env (nthNat seen k)
    have hback : ∀ w, InList w raw → env' (ρ w) = env w := by
      intro w hw
      obtain ⟨idx, hidx⟩ := rgfEncodeAux_find_in [] raw w hw
      obtain ⟨_, _, hnth⟩ := findIdxAux_sound hidx
      rw [Nat.sub_zero] at hnth
      have hρ : ρ w = idx := by unfold ρ rgfLookup; rw [hidx]
      change env (nthNat seen (ρ w)) = env w
      rw [hρ, hnth]
    have h1 := hsat env'
    rw [eval_terRename] at h1
    have h2 := terVarsInList_of_leafList raw lhs (fun _ h => inList_append_left h) env (fun i => env' (ρ i))
      (fun w hw => (hback w hw).symm) t
    exact h2.trans (h1.trans (hback r (inList_append_right _ (InList.head r []))))
  · intro u v hu hv heq
    obtain ⟨iu, hiu⟩ := rgfEncodeAux_find_in [] raw u hu
    obtain ⟨iv, hiv⟩ := rgfEncodeAux_find_in [] raw v hv
    obtain ⟨_, _, hnu⟩ := findIdxAux_sound hiu; rw [Nat.sub_zero] at hnu
    obtain ⟨_, _, hnv⟩ := findIdxAux_sound hiv; rw [Nat.sub_zero] at hnv
    have hρu : ρ u = iu := by unfold ρ rgfLookup; rw [hiu]
    have hρv : ρ v = iv := by unfold ρ rgfLookup; rw [hiv]
    have hi : iu = iv := hρu.symm.trans (heq.trans hρv)
    rw [← hnu, hi, hnv]

/-- Universal generalization of `heap_le3var_impossible_all_ops` to arbitrary `Nat` variable
    indices (`PairUsesAtMostVars 3 lhs rhs`). -/
theorem heap_le3vars_impossible_all_ops (lhs rhs : TerExpr)
    (huse : PairUsesAtMostVars 3 lhs rhs)
    (hvalid : ∀ (α : Type) (t : α → α → α → α), IsAbelianHeap t →
      ∀ env : Nat → α, lhs.eval t env = rhs.eval t env) :
    (∀ env : Nat → Fin 10, lhs.eval tSQS10 env = rhs.eval tSQS10 env) ∧ ¬ IsHeap tSQS10 := by
  obtain ⟨vs, hvsLen, hvsL, hvsR⟩ := huse
  let raw := leafList lhs ++ leafList rhs
  let enc := rgfEncodeAux [] raw
  let seen := enc.2
  let ρ := rgfLookup seen
  have hseenLen : listLen seen ≤ 3 := by
    have hcov := rgfEncodeAux_len_le_cover [] raw vs (fun w hw _ => by
      have inApp : ∀ {xs ys : List Nat}, InList w (xs ++ ys) → InList w xs ∨ InList w ys := by
        intro xs ys hxy
        induction xs with
        | nil => exact Or.inr hxy
        | cons _ zs ih => cases hxy with | head => exact Or.inl (InList.head w zs) | tail ht => cases ih ht with | inl l => exact Or.inl (InList.tail l) | inr r => exact Or.inr r
      cases inApp hw with
      | inl hwl => exact terVarsInList_leaf_mem vs lhs hvsL w hwl
      | inr hwr => exact terVarsInList_leaf_mem vs rhs hvsR w hwr)
    dsimp only [listLen] at hcov; rw [Nat.zero_add] at hcov; exact Nat.le_trans hcov hvsLen
  have hvarLt : ∀ w, InList w raw → natLt (ρ w) 3 = true := by
    intro w hw
    obtain ⟨idx, hidx⟩ := rgfEncodeAux_find_in [] raw w hw
    obtain ⟨_, hlt, _⟩ := findIdxAux_sound hidx; rw [Nat.zero_add] at hlt
    have hρ : ρ w = idx := by unfold ρ rgfLookup; rw [hidx]
    rw [hρ]; exact natLt_of_lt (Nat.lt_of_lt_of_le hlt hseenLen)
  have hbelow : ∀ e : TerExpr, (∀ w, InList w (leafList e) → InList w raw) →
      terVarsBelow 3 (terRename ρ e) = true := by
    intro e
    induction e with
    | var i => intro hi; exact hvarLt i (hi i (InList.head i []))
    | app a b c iha ihb ihc =>
      intro hsub
      change (terVarsBelow 3 (terRename ρ a) && terVarsBelow 3 (terRename ρ b) && terVarsBelow 3 (terRename ρ c)) = true
      rw [iha (fun w hw => hsub w (inList_append_left (inList_append_left hw))),
          ihb (fun w hw => hsub w (inList_append_left (inList_append_right _ hw))),
          ihc (fun w hw => hsub w (inList_append_right _ hw))]
      rfl
  have ⟨hsat', hnot⟩ := heap_le3var_impossible_all_ops (terRename ρ lhs) (terRename ρ rhs)
    (hbelow lhs (fun _ h => inList_append_left h))
    (hbelow rhs (fun _ h => inList_append_right _ h))
    (fun α t ht env => by rw [eval_terRename, eval_terRename]; exact hvalid α t ht _)
  refine ⟨fun env => ?_, hnot⟩
  let env' : Nat → Fin 10 := fun k => env (nthNat seen k)
  have hback : ∀ w, InList w raw → env' (ρ w) = env w := by
    intro w hw
    obtain ⟨idx, hidx⟩ := rgfEncodeAux_find_in [] raw w hw
    obtain ⟨_, _, hnth⟩ := findIdxAux_sound hidx; rw [Nat.sub_zero] at hnth
    have hρ : ρ w = idx := by unfold ρ rgfLookup; rw [hidx]
    change env (nthNat seen (ρ w)) = env w; rw [hρ, hnth]
  have h1 := hsat' env'; rw [eval_terRename, eval_terRename] at h1
  have hL := terVarsInList_of_leafList raw lhs (fun _ h => inList_append_left h) env (fun i => env' (ρ i))
    (fun w hw => (hback w hw).symm) tSQS10
  have hR := terVarsInList_of_leafList raw rhs (fun _ h => inList_append_right _ h) env (fun i => env' (ρ i))
    (fun w hw => (hback w hw).symm) tSQS10
  exact hL.trans (h1.trans hR.symm)

private theorem buildTree3Z2_rename (orb : Nat) (h : orb < 7) (s : Nat → Nat) (f : Nat → Nat) :
    terRename f (buildTree3Z2 orb s) = buildTree3Z2 orb (fun i => f (s i)) := by
  cases orb with
  | zero => rfl
  | succ o1 => cases o1 with
    | zero => rfl
    | succ o2 => cases o2 with
      | zero => rfl
      | succ o3 => cases o3 with
        | zero => rfl
        | succ o4 => cases o4 with
          | zero => rfl
          | succ o5 => cases o5 with
            | zero => rfl
            | succ o6 => cases o6 with
              | zero => rfl
              | succ _ => exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ h))))))))

private theorem buildTree3S3_rename (orb : Nat) (h : orb < 3) (s : Nat → Nat) (f : Nat → Nat) :
    terRename f (buildTree3S3 orb s) = buildTree3S3 orb (fun i => f (s i)) := by
  cases orb with
  | zero => rfl
  | succ o1 => cases o1 with
    | zero => rfl
    | succ o2 => cases o2 with
      | zero => rfl
      | succ _ => exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ h))))

private theorem buildTree4S3_rename (orb : Nat) (h : orb < 11) (v0 v1 v2 v3 v4 v5 v6 v7 v8 : Nat) (f : Nat → Nat) :
    terRename f (buildTree4S3 orb v0 v1 v2 v3 v4 v5 v6 v7 v8) =
    buildTree4S3 orb (f v0) (f v1) (f v2) (f v3) (f v4) (f v5) (f v6) (f v7) (f v8) := by
  cases orb with
  | zero => rfl
  | succ o1 => cases o1 with | zero => rfl | succ o2 => cases o2 with | zero => rfl | succ o3 => cases o3 with | zero => rfl | succ o4 => cases o4 with | zero => rfl | succ o5 => cases o5 with | zero => rfl | succ o6 => cases o6 with | zero => rfl | succ o7 => cases o7 with | zero => rfl | succ o8 => cases o8 with | zero => rfl | succ o9 => cases o9 with | zero => rfl | succ o10 => cases o10 with | zero => rfl | succ _ =>
    exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ h))))))))))))

private theorem nthNat_map (f : Nat → Nat) (xs : List Nat) (i : Nat) (hi : i < listLen xs) :
    nthNat (xs.map f) i = f (nthNat xs i) := by
  induction xs generalizing i with
  | nil => cases hi
  | cons x rest ih =>
    cases i with
    | zero => rfl
    | succ k => exact ih k (Nat.lt_of_succ_lt_succ hi)

private theorem buildTree3Z2_congr (orb : Nat) (h : orb < 7) (s1 s2 : Nat → Nat)
    (heq : ∀ i, i < 7 → s1 i = s2 i) :
    buildTree3Z2 orb s1 = buildTree3Z2 orb s2 := by
  have e0 := heq 0 (by decide); have e1 := heq 1 (by decide); have e2 := heq 2 (by decide)
  have e3 := heq 3 (by decide); have e4 := heq 4 (by decide); have e5 := heq 5 (by decide); have e6 := heq 6 (by decide)
  cases orb with
  | zero => unfold buildTree3Z2; rw [e0, e1, e2, e3, e4, e5, e6]
  | succ o1 => cases o1 with
    | zero => unfold buildTree3Z2; rw [e0, e1, e2, e3, e4, e5, e6]
    | succ o2 => cases o2 with
      | zero => unfold buildTree3Z2; rw [e0, e1, e2, e3, e4, e5, e6]
      | succ o3 => cases o3 with
        | zero => unfold buildTree3Z2; rw [e0, e1, e2, e3, e4, e5, e6]
        | succ o4 => cases o4 with
          | zero => unfold buildTree3Z2; rw [e0, e1, e2, e3, e4, e5, e6]
          | succ o5 => cases o5 with
            | zero => unfold buildTree3Z2; rw [e0, e1, e2, e3, e4, e5, e6]
            | succ o6 => cases o6 with
              | zero => unfold buildTree3Z2; rw [e0, e1, e2, e3, e4, e5, e6]
              | succ _ => exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ h))))))))

private theorem buildTree3S3_congr (orb : Nat) (h : orb < 3) (s1 s2 : Nat → Nat)
    (heq : ∀ i, i < 7 → s1 i = s2 i) :
    buildTree3S3 orb s1 = buildTree3S3 orb s2 := by
  have e0 := heq 0 (by decide); have e1 := heq 1 (by decide); have e2 := heq 2 (by decide)
  have e3 := heq 3 (by decide); have e4 := heq 4 (by decide); have e5 := heq 5 (by decide); have e6 := heq 6 (by decide)
  cases orb with
  | zero => unfold buildTree3S3; rw [e0, e1, e2, e3, e4, e5, e6]
  | succ o1 => cases o1 with
    | zero => unfold buildTree3S3; rw [e0, e1, e2, e3, e4, e5, e6]
    | succ o2 => cases o2 with
      | zero => unfold buildTree3S3; rw [e0, e1, e2, e3, e4, e5, e6]
      | succ _ => exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ h))))

private theorem nthNat_append_left (xs ys : List Nat) (i : Nat) (hi : i < listLen xs) :
    nthNat (xs ++ ys) i = nthNat xs i := by
  induction xs generalizing i with
  | nil => cases hi
  | cons _ rest ih => cases i with | zero => rfl | succ k => exact ih k (Nat.lt_of_succ_lt_succ hi)

private theorem nthNat_append_end (xs : List Nat) (r : Nat) :
    nthNat (xs ++ [r]) (listLen xs) = r := by
  induction xs with | nil => rfl | cons _ rest ih => exact ih

private theorem eval_finOp2_4_val (tbl : List Nat) (hv : validTable 2 8 tbl = true)
    (env : Nat → Fin 2) (e : TerExpr) (hb : terVarsBelow 4 e = true) :
    (e.eval (finOp2 tbl hv) env).val = evalNat4 (boolOpNat tbl) (env 0).val (env 1).val (env 2).val (env 3).val e := by
  induction e with
  | var i =>
    cases i with | zero => rfl | succ i1 => cases i1 with | zero => rfl | succ i2 => cases i2 with | zero => rfl | succ i3 => cases i3 with | zero => rfl | succ _ => exact False.elim (natLt_zero_false hb)
  | app a b c iha ihb ihc =>
    change (terVarsBelow 4 a && terVarsBelow 4 b && terVarsBelow 4 c) = true at hb
    have h12 := splitBoolAnd hb; have h1 := splitBoolAnd h12.1
    change boolOpNat tbl (a.eval (finOp2 tbl hv) env).val (b.eval (finOp2 tbl hv) env).val (c.eval (finOp2 tbl hv) env).val = _
    rw [iha h1.1, ihb h1.2, ihc h12.2]; rfl

private theorem eval_finOp3_4_val (tbl : List Nat) (hv : validTable 3 27 tbl = true)
    (env : Nat → Fin 3) (e : TerExpr) (hb : terVarsBelow 4 e = true) :
    (e.eval (finOp3 tbl hv) env).val = evalNat4 (tblOp3Nat tbl) (env 0).val (env 1).val (env 2).val (env 3).val e := by
  induction e with
  | var i =>
    cases i with | zero => rfl | succ i1 => cases i1 with | zero => rfl | succ i2 => cases i2 with | zero => rfl | succ i3 => cases i3 with | zero => rfl | succ _ => exact False.elim (natLt_zero_false hb)
  | app a b c iha ihb ihc =>
    change (terVarsBelow 4 a && terVarsBelow 4 b && terVarsBelow 4 c) = true at hb
    have h12 := splitBoolAnd hb; have h1 := splitBoolAnd h12.1
    change tblOp3Nat tbl (a.eval (finOp3 tbl hv) env).val (b.eval (finOp3 tbl hv) env).val (c.eval (finOp3 tbl hv) env).val = _
    rw [iha h1.1, ihb h1.2, ihc h12.2]; rfl

private theorem satBool4_sound (tbl : List Nat) (hv : validTable 2 8 tbl = true)
    (lhs : TerExpr) (r : Nat) (hL : terVarsBelow 4 lhs = true) (hR : natLt r 4 = true)
    (hsat : satBool4 tbl lhs r = true) :
    ∀ env : Nat → Fin 2, lhs.eval (finOp2 tbl hv) env = env r := by
  intro env
  have h1 := all2_sound (all2_sound (all2_sound (all2_sound hsat (env 0)) (env 1)) (env 2)) (env 3)
  apply Fin.ext; rw [eval_finOp2_4_val tbl hv env lhs hL]
  have heq := eq_of_natBeq h1
  cases r with | zero => exact heq | succ r1 => cases r1 with | zero => exact heq | succ r2 => cases r2 with | zero => exact heq | succ r3 => cases r3 with | zero => exact heq | succ _ => exact False.elim (natLt_zero_false hR)

private theorem satTbl3_4_sound (tbl : List Nat) (hv : validTable 3 27 tbl = true)
    (lhs : TerExpr) (r : Nat) (hL : terVarsBelow 4 lhs = true) (hR : natLt r 4 = true)
    (hsat : satTbl3_4 tbl lhs r = true) :
    ∀ env : Nat → Fin 3, lhs.eval (finOp3 tbl hv) env = env r := by
  intro env
  have h1 := all3_sound (all3_sound (all3_sound (all3_sound hsat (env 0)) (env 1)) (env 2)) (env 3)
  apply Fin.ext; rw [eval_finOp3_4_val tbl hv env lhs hL]
  have heq := eq_of_natBeq h1
  cases r with | zero => exact heq | succ r1 => cases r1 with | zero => exact heq | succ r2 => cases r2 with | zero => exact heq | succ r3 => cases r3 with | zero => exact heq | succ _ => exact False.elim (natLt_zero_false hR)

private theorem failsHeap_fin {n : Nat} (dom : List Nat) (hdom : listAll (fun v => natLt v n) dom = true)
    (op : Nat → Nat → Nat → Nat) (t : Fin n → Fin n → Fin n → Fin n)
    (hagree : ∀ a b c : Fin n, (t a b c).val = op a.val b.val c.val)
    (hf : failsHeapN dom op = true) : ¬ IsHeap t := by
  intro ⟨hM, hPA⟩
  unfold failsHeapN at hf
  cases hm : failsMalcevN dom op
  · rw [hm] at hf
    obtain ⟨a, ha, h1⟩ := listAny_sound hf
    obtain ⟨b, hb, h2⟩ := listAny_sound h1
    obtain ⟨c, hc, h3⟩ := listAny_sound h2
    obtain ⟨d, hd, h4⟩ := listAny_sound h3
    obtain ⟨e, he, h5⟩ := listAny_sound h4
    let fa : Fin n := ⟨a, inDom_lt dom a hdom ha⟩
    let fb : Fin n := ⟨b, inDom_lt dom b hdom hb⟩
    let fc : Fin n := ⟨c, inDom_lt dom c hdom hc⟩
    let fd : Fin n := ⟨d, inDom_lt dom d hdom hd⟩
    let fe : Fin n := ⟨e, inDom_lt dom e hdom he⟩
    have hEq := congrArg Fin.val (hPA fa fb fc fd fe)
    rw [hagree, hagree, hagree, hagree] at hEq
    rw [hEq, natBeq_refl] at h5; cases h5
  · exact failsMalcev_fin dom hdom op t hagree hm hM

private theorem evalS3_4_eq (x0 x1 x2 x3 : Fin 6) (e : TerExpr) (hb : terVarsBelow 4 e = true) :
    (e.eval tS3Heap (fun i => match i with | 0 => x0 | 1 => x1 | 2 => x2 | _ => x3)).val =
    evalNat4 s3HeapNat x0.val x1.val x2.val x3.val e := by
  induction e with
  | var i => cases i with | zero => rfl | succ i1 => cases i1 with | zero => rfl | succ i2 => cases i2 with | zero => rfl | succ i3 => cases i3 with | zero => rfl | succ _ => exact False.elim (natLt_zero_false hb)
  | app a b c iha ihb ihc =>
    change (terVarsBelow 4 a && terVarsBelow 4 b && terVarsBelow 4 c) = true at hb
    have h12 := splitBoolAnd hb; have h1 := splitBoolAnd h12.1
    change s3HeapNat (a.eval tS3Heap _).val (b.eval tS3Heap _).val (c.eval tS3Heap _).val = _
    rw [iha h1.1, ihb h1.2, ihc h12.2]; rfl

private theorem satSign4_of_valid (lhs : TerExpr) (r : Nat)
    (hv : ∀ env : Nat → Int, lhs.eval tIntHeap env = env r) : satSign4 lhs r = true := by
  have mk (v : Nat) :
      (match natBeq r v with
       | true  => natBeq (countSign v true lhs).1 ((countSign v true lhs).2 + 1)
       | false => natBeq (countSign v true lhs).1 (countSign v true lhs).2) = true := by
    let env : Nat → Int := fun i => match natBeq i v with | true => 1 | false => 0
    have hEv := (countSign_eval v lhs).1
    have hEq : lhs.eval tIntHeap env = env r := hv env
    rw [hEq] at hEv
    change (match natBeq r v with | true => (1 : Int) | false => 0) + Int.ofNat (countSign v true lhs).2 =
           Int.ofNat (countSign v true lhs).1 at hEv
    cases hrv : natBeq r v
    · rw [hrv] at hEv
      have h0 : Int.ofNat (countSign v true lhs).2 = Int.ofNat (countSign v true lhs).1 := by
        rw [Int.zero_add] at hEv; exact hEv
      rw [← Int.ofNat.inj h0]; exact natBeq_refl _
    · rw [hrv] at hEv
      have h1 : Int.ofNat ((countSign v true lhs).2 + 1) = Int.ofNat (countSign v true lhs).1 := by
        rw [int_ofNat_add, Int.add_comm]; exact hEv
      rw [← Int.ofNat.inj h1]; exact natBeq_refl _
  unfold satSign4; dsimp only
  rw [mk 0, mk 1, mk 2, mk 3]; rfl

private theorem satS3Sample_of_valid (lhs : TerExpr) (r : Nat) (hL : terVarsBelow 4 lhs = true)
    (hv : ∀ env : Nat → Fin 6, lhs.eval tS3Heap env = env r) : satS3Sample lhs r = true := by
  have mk (x0 x1 x2 x3 : Fin 6) :
      natBeq (evalNat4 s3HeapNat x0.val x1.val x2.val x3.val lhs)
        (pick4 r x0.val x1.val x2.val x3.val) = true := by
    let env : Nat → Fin 6 := fun i => match i with | 0 => x0 | 1 => x1 | 2 => x2 | _ => x3
    have h1 := congrArg Fin.val (hv env)
    rw [evalS3_4_eq x0 x1 x2 x3 lhs hL] at h1
    have hrv : (env r).val = pick4 r x0.val x1.val x2.val x3.val := by
      dsimp only [env, pick4]
      cases r with | zero => rfl | succ r1 => cases r1 with | zero => rfl | succ r2 => cases r2 with | zero => rfl | succ _ => rfl
    rw [hrv] at h1; rw [h1]; exact natBeq_refl _
  unfold satS3Sample; dsimp only
  rw [mk ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩ ⟨4, by decide⟩,
      mk ⟨1, by decide⟩ ⟨2, by decide⟩ ⟨4, by decide⟩ ⟨3, by decide⟩,
      mk ⟨2, by decide⟩ ⟨4, by decide⟩ ⟨1, by decide⟩ ⟨5, by decide⟩,
      mk ⟨4, by decide⟩ ⟨1, by decide⟩ ⟨3, by decide⟩ ⟨2, by decide⟩,
      mk ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨2, by decide⟩ ⟨3, by decide⟩,
      mk ⟨2, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨4, by decide⟩]
  rfl

/-- **Universal 100% Lean-Kernel-Certified 3-Op Non-Abelian Heap Impossibility (UNBOUNDED Variables!):**
    NO 3-op ternary absorption identity `lhs = .var r` (over ANY number of variables!) can
    axiomatize Non-Abelian Heaps: every such Heap-valid identity admits a finite non-Heap
    countermodel of order 2 or 3. -/
theorem heap_3op_impossible_all_vars (lhs : TerExpr) (r : Nat)
    (hop : lhs.opCount = 3)
    (hvalid : ∀ (α : Type) (t : α → α → α → α), IsHeap t →
      ∀ env : Nat → α, lhs.eval t env = env r) :
    ∃ (n : Nat) (t : Fin n → Fin n → Fin n → Fin n),
      (∀ env : Nat → Fin n, lhs.eval t env = env r) ∧ ¬ IsHeap t := by
  have hceil : UsesAtMostVars 4 lhs r := by
    have := heap_op_var_ceiling lhs r (hvalid Int tIntHeap tIntHeap_isHeap)
    rw [hop] at this; exact this
  obtain ⟨orb, rev, seq0, horbLt, hseq0Len, hTreeEq, hLeafEq⟩ := tree3_orbit_Z2 lhs hop
  let lhs0 := if rev then terRev lhs else lhs
  have hvalid0 : ∀ (α : Type) (t : α → α → α → α), IsHeap t → ∀ env : Nat → α, lhs0.eval t env = env r := by
    intro α t ht env
    cases rev with
    | false => exact hvalid α t ht env
    | true => change (terRev lhs).eval t env = env r; rw [eval_terRev]; exact hvalid α (revOp t) (isHeap_rev ht) env
  have huse0 : UsesAtMostVars 4 lhs0 r := by
    obtain ⟨vs, hvsL, hvsIn, hvsR⟩ := hceil
    refine ⟨vs, hvsL, ?_, hvsR⟩
    cases rev with
    | false => exact hvsIn
    | true => change terVarsInList vs (terRev lhs) = true; rw [terVarsInList_rev]; exact hvsIn
  obtain ⟨_, ρ, _, hrgf, hbelowL, hbelowR, hLift, _⟩ := rgf_reduce_pair 4 lhs0 r huse0
  let raw := leafList lhs0 ++ [r]
  let seq := raw.map ρ
  have hlenSeq : listLen seq = 8 := by
    have hmapLen : ∀ (f : Nat → Nat) (xs : List Nat), listLen (xs.map f) = listLen xs := by
      intro f xs; induction xs with | nil => rfl | cons _ _ ih => exact congrArg Nat.succ ih
    rw [hmapLen, listLen_append, hLeafEq, hseq0Len]; rfl
  have hCheck : checkHeap3Orbit orb = true := by
    have ⟨c0, c1, c2, c3, c4, c5, c6⟩ := exact_3op_allvars_nonabelian_heap_impossible
    cases orb with
    | zero => exact c0 | succ o1 => cases o1 with | zero => exact c1 | succ o2 => cases o2 with | zero => exact c2 | succ o3 => cases o3 with | zero => exact c3 | succ o4 => cases o4 with | zero => exact c4 | succ o5 => cases o5 with | zero => exact c5 | succ o6 => cases o6 with | zero => exact c6 | succ _ =>
      exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ horbLt))))))))
  have hRes := allRgf4Aux_complete hCheck seq hlenSeq hrgf
  dsimp only [listRev, listRevAux, List.nil_append] at hRes
  have hLhsEq : terRename ρ lhs0 = buildTree3Z2 orb (nthNat seq) := by
    dsimp only [lhs0, seq]
    rw [hTreeEq, buildTree3Z2_rename orb horbLt]
    apply buildTree3Z2_congr orb horbLt
    intro i hi
    have hiRaw : i < listLen raw := by rw [listLen_append, hLeafEq, hseq0Len]; exact Nat.lt_succ_of_lt hi
    rw [nthNat_map ρ raw i hiRaw, nthNat_append_left _ _ i (by rw [hLeafEq, hseq0Len]; exact hi), hLeafEq]
  have hREq : ρ r = nthNat seq 7 := by
    dsimp only [seq]
    have h7 : 7 < listLen raw := by rw [listLen_append, hLeafEq, hseq0Len]; dsimp only [listLen]; decide
    rw [nthNat_map ρ raw 7 h7]
    have hlen7 : listLen (leafList lhs0) = 7 := by rw [hLeafEq, hseq0Len]
    rw [← hlen7, nthNat_append_end]
  rw [← hLhsEq, ← hREq] at hRes
  have hIntOk : satSign4 (terRename ρ lhs0) (ρ r) = true :=
    satSign4_of_valid _ _ (fun env => by rw [eval_terRename]; exact hvalid0 Int tIntHeap tIntHeap_isHeap _)
  have hS3Ok : satS3Sample (terRename ρ lhs0) (ρ r) = true :=
    satS3Sample_of_valid _ _ hbelowL (fun env => by rw [eval_terRename]; exact hvalid0 (Fin 6) tS3Heap tS3Heap_isHeap _)
  rw [hIntOk, hS3Ok] at hRes
  have hP0 := splitBoolAnd heap3_pools_well_formed_and_refute
  have hP1 := splitBoolAnd hP0.1
  have hP2 := splitBoolAnd hP1.1
  have hWF2 := hP2.1
  have hWF3 := hP2.2
  have hF2 := hP1.2
  have hF3 := hP0.2
  have liftRev (n : Nat) (t : Fin n → Fin n → Fin n → Fin n)
      (hsat0 : ∀ env : Nat → Fin n, lhs0.eval t env = env r) (hnot : ¬ IsHeap t) :
      ∃ (m : Nat) (t' : Fin m → Fin m → Fin m → Fin m),
        (∀ env : Nat → Fin m, lhs.eval t' env = env r) ∧ ¬ IsHeap t' := by
    cases rev with
    | false => exact ⟨n, t, hsat0, hnot⟩
    | true =>
      refine ⟨n, revOp t, fun env => ?_, fun hr => hnot (isHeap_rev hr)⟩
      rw [← eval_terRev]; exact hsat0 env
  cases splitBoolOr hRes with
  | inl h2 =>
    obtain ⟨tbl, hmem, hsat⟩ := listAny_sound h2
    have hwf := listAll_sound hWF2 tbl hmem
    have hfail := listAll_sound hF2 tbl hmem
    exact liftRev 2 (finOp2 tbl hwf)
      (hLift (Fin 2) (finOp2 tbl hwf) (satBool4_sound tbl hwf _ _ hbelowL hbelowR hsat))
      (failsHeap_fin [0, 1] (by decide) (boolOpNat tbl) (finOp2 tbl hwf) (fun _ _ _ => rfl) hfail)
  | inr h3 =>
    obtain ⟨tbl, hmem, hsat⟩ := listAny_sound h3
    have hwf := listAll_sound hWF3 tbl hmem
    have hfail := listAll_sound hF3 tbl hmem
    exact liftRev 3 (finOp3 tbl hwf)
      (hLift (Fin 3) (finOp3 tbl hwf) (satTbl3_4_sound tbl hwf _ _ hbelowL hbelowR hsat))
      (failsHeap_fin [0, 1, 2] (by decide) (tblOp3Nat tbl) (finOp3 tbl hwf) (fun _ _ _ => rfl) hfail)

/-- **Universal Semantic Theorem — Complete Classification of ALL (3-Op, ≤ 3-Var) Mal'cev Laws:**
    Every 3-op Mal'cev-valid absorption identity using at most 3 distinct variables (arbitrary
    variable indices, all 12 rooted trees) is EITHER $\mathbb{Z}_2$/alpha-equivalent to one of
    `{M1, M2, M3}` OR admits a finite non-Mal'cev countermodel `(Fin n, t)` (`n ∈ {2, 3, 4}`). -/
theorem malcev_3op_le3vars_complete_sem (lhs : TerExpr) (r : Nat)
    (hop : lhs.opCount = 3) (huse : UsesAtMostVars 3 lhs r)
    (hvalid : ∀ (α : Type) (t : α → α → α → α), IsMalcev t →
      ∀ env : Nat → α, lhs.eval t env = env r) :
    (∃ (rev : Bool) (ρ : Nat → Nat),
      isOneOfThreeMalcev (terRename ρ (if rev then terRev lhs else lhs)) (ρ r) = true) ∨
    (∃ (n : Nat) (t : Fin n → Fin n → Fin n → Fin n),
      (∀ env : Nat → Fin n, lhs.eval t env = env r) ∧ ¬ IsMalcev t) := by
  obtain ⟨orb, rev, seq0, horbLt, hseq0Len, hTreeEq, hLeafEq⟩ := tree3_orbit_Z2 lhs hop
  let lhs0 := if rev then terRev lhs else lhs
  have hvalid0 : ∀ (α : Type) (t : α → α → α → α), IsMalcev t → ∀ env : Nat → α, lhs0.eval t env = env r := by
    intro α t ht env
    cases rev with
    | false => exact hvalid α t ht env
    | true => change (terRev lhs).eval t env = env r; rw [eval_terRev]; exact hvalid α (revOp t) (isMalcev_rev ht) env
  have huse0 : UsesAtMostVars 3 lhs0 r := by
    obtain ⟨vs, hvsL, hvsIn, hvsR⟩ := huse
    refine ⟨vs, hvsL, ?_, hvsR⟩
    cases rev with | false => exact hvsIn | true => change terVarsInList vs (terRev lhs) = true; rw [terVarsInList_rev]; exact hvsIn
  obtain ⟨_, ρ, _, hrgf, hbelowL, hbelowR, hLift, _⟩ := rgf_reduce_pair 3 lhs0 r huse0
  let raw := leafList lhs0 ++ [r]
  let seq := raw.map ρ
  have hlenSeq : listLen seq = 8 := by
    have hm : ∀ (f : Nat → Nat) (xs : List Nat), listLen (xs.map f) = listLen xs := by
      intro f xs; induction xs with | nil => rfl | cons _ _ ih => exact congrArg Nat.succ ih
    rw [hm, listLen_append, hLeafEq, hseq0Len]; rfl
  have hCheck : checkMalcevOrbit orb = true := by
    have ⟨c0, c1, c2, c3, c4, c5, c6⟩ := exact_3op_3var_malcev_complete
    cases orb with
    | zero => exact c0 | succ o1 => cases o1 with | zero => exact c1 | succ o2 => cases o2 with | zero => exact c2 | succ o3 => cases o3 with | zero => exact c3 | succ o4 => cases o4 with | zero => exact c4 | succ o5 => cases o5 with | zero => exact c5 | succ o6 => cases o6 with | zero => exact c6 | succ _ =>
      exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ horbLt))))))))
  have hRes := allRgf3Aux_complete hCheck seq hlenSeq hrgf
  dsimp only [listRev, listRevAux, List.nil_append] at hRes
  have hLhsEq : terRename ρ lhs0 = buildTree3Z2 orb (nthNat seq) := by
    dsimp only [lhs0]
    rw [hTreeEq, buildTree3Z2_rename orb horbLt]
    apply buildTree3Z2_congr orb horbLt
    intro i hi
    have hiRaw : i < listLen raw := by rw [listLen_append, hLeafEq, hseq0Len]; exact Nat.lt_succ_of_lt hi
    rw [nthNat_map ρ raw i hiRaw, nthNat_append_left _ _ i (by rw [hLeafEq, hseq0Len]; exact hi), hLeafEq]
  have hREq : ρ r = nthNat seq 7 := by
    have h7 : 7 < listLen raw := by rw [listLen_append, hLeafEq, hseq0Len]; dsimp only [listLen]; decide
    rw [nthNat_map ρ raw 7 h7]
    have hlen7 : listLen (leafList lhs0) = 7 := by rw [hLeafEq, hseq0Len]
    rw [← hlen7, nthNat_append_end]
  rw [← hLhsEq, ← hREq] at hRes
  have hNF : terBeq ((terRename ρ lhs0).eval tMalNF TerExpr.var) (.var (ρ r)) = true := by
    have he := hvalid0 TerExpr tMalNF tMalNF_isMalcev (fun i => TerExpr.var (ρ i))
    rw [← eval_terRename] at he; rw [he]; exact terBeq_refl _
  rw [hNF] at hRes
  have hWF := all_witness_pools_well_formed
  have hF := all_witness_pools_refute_varieties
  have hWF_m2 : listAll (validTable 2 8) malFin2Pool = true :=
    (splitBoolAnd (splitBoolAnd (splitBoolAnd (splitBoolAnd (splitBoolAnd (splitBoolAnd (splitBoolAnd (splitBoolAnd (splitBoolAnd (splitBoolAnd hWF).1).1).1).1).1).1).1).1).1).1
  have hWF_m3 : listAll (validTable 3 27) malFin3Pool = true :=
    (splitBoolAnd (splitBoolAnd (splitBoolAnd (splitBoolAnd (splitBoolAnd (splitBoolAnd hWF).1).1).1).1).1).2
  have hWF_m4 : listAll (validTable 4 64) malFin4Pool = true :=
    (splitBoolAnd (splitBoolAnd hWF).1).2
  have hF_m2 : listAll (fun c => failsMalcevN [0, 1] (boolOpNat c)) malFin2Pool = true :=
    (splitBoolAnd (splitBoolAnd (splitBoolAnd (splitBoolAnd (splitBoolAnd (splitBoolAnd (splitBoolAnd (splitBoolAnd (splitBoolAnd hF).1).1).1).1).1).1).1).1).1
  have hF_m3 : listAll (fun m => failsMalcevN [0, 1, 2] (tblOp3Nat m)) malFin3Pool = true :=
    (splitBoolAnd (splitBoolAnd (splitBoolAnd (splitBoolAnd (splitBoolAnd (splitBoolAnd (splitBoolAnd (splitBoolAnd (splitBoolAnd hF).1).1).1).1).1).1).1).1).2
  have hF_m4 : listAll (fun m => failsMalcevN [0, 1, 2, 3] (tblOp4Nat m)) malFin4Pool = true :=
    (splitBoolAnd (splitBoolAnd (splitBoolAnd (splitBoolAnd (splitBoolAnd (splitBoolAnd (splitBoolAnd (splitBoolAnd hF).1).1).1).1).1).1).1).2
  have liftRev (n : Nat) (t : Fin n → Fin n → Fin n → Fin n)
      (hsat0 : ∀ env : Nat → Fin n, lhs0.eval t env = env r) (hnot : ¬ IsMalcev t) :
      ∃ (m : Nat) (t' : Fin m → Fin m → Fin m → Fin m),
        (∀ env : Nat → Fin m, lhs.eval t' env = env r) ∧ ¬ IsMalcev t' := by
    cases rev with
    | false => exact ⟨n, t, hsat0, hnot⟩
    | true =>
      refine ⟨n, revOp t, fun env => ?_, fun hm => hnot (isMalcev_rev hm)⟩
      rw [← eval_terRev]; exact hsat0 env
  cases splitBoolOr hRes with
  | inl h123 =>
    cases splitBoolOr h123 with
    | inl h12 =>
      cases splitBoolOr h12 with
      | inl hm => exact Or.inl ⟨rev, ρ, hm⟩
      | inr h2 =>
        obtain ⟨tbl, hmem, hsat⟩ := listAny_sound h2
        have hwf := listAll_sound hWF_m2 tbl hmem
        have hfail := listAll_sound hF_m2 tbl hmem
        exact Or.inr (liftRev 2 (finOp2 tbl hwf)
          (hLift (Fin 2) (finOp2 tbl hwf) (satBool3_sound tbl hwf _ _ hbelowL hbelowR hsat))
          (failsMalcev_fin [0, 1] (by decide) (boolOpNat tbl) (finOp2 tbl hwf) (fun _ _ _ => rfl) hfail))
    | inr h3 =>
      obtain ⟨tbl, hmem, hsat⟩ := listAny_sound h3
      have hwf := listAll_sound hWF_m3 tbl hmem
      have hfail := listAll_sound hF_m3 tbl hmem
      exact Or.inr (liftRev 3 (finOp3 tbl hwf)
        (hLift (Fin 3) (finOp3 tbl hwf) (satTbl3_sound tbl hwf _ _ hbelowL hbelowR hsat))
        (failsMalcev_fin [0, 1, 2] (by decide) (tblOp3Nat tbl) (finOp3 tbl hwf) (fun _ _ _ => rfl) hfail))
  | inr h4 =>
    obtain ⟨tbl, hmem, hsat⟩ := listAny_sound h4
    have hwf := listAll_sound hWF_m4 tbl hmem
    have hfail := listAll_sound hF_m4 tbl hmem
    exact Or.inr (liftRev 4 (finOp4 tbl hwf)
      (hLift (Fin 4) (finOp4 tbl hwf) (satTbl4_sound tbl hwf _ _ hbelowL hbelowR hsat))
      (failsMalcev_fin [0, 1, 2, 3] (by decide) (tblOp4Nat tbl) (finOp4 tbl hwf) (fun _ _ _ => rfl) hfail))

/-- **Universal Semantic Theorem — Impossibility of ALL (3-Op, ≤ 3-Var) Pixley Single Axioms:**
    Across ALL 12 rooted 3-op trees and ANY ≤ 3 distinct variable indices, every Pixley-valid
    absorption law admits a finite non-Pixley countermodel `(Fin n, t)` (`n ∈ {2, 3}`). -/
theorem pixley_3op_le3vars_impossible_sem (lhs : TerExpr) (r : Nat)
    (hop : lhs.opCount = 3) (huse : UsesAtMostVars 3 lhs r)
    (hvalid : ∀ (α : Type) (t : α → α → α → α), IsPixley t →
      ∀ env : Nat → α, lhs.eval t env = env r) :
    ∃ (n : Nat) (t : Fin n → Fin n → Fin n → Fin n),
      (∀ env : Nat → Fin n, lhs.eval t env = env r) ∧ ¬ IsPixley t := by
  obtain ⟨orb, rev, seq0, horbLt, hseq0Len, hTreeEq, hLeafEq⟩ := tree3_orbit_Z2 lhs hop
  let lhs0 := if rev then terRev lhs else lhs
  have hvalid0 : ∀ (α : Type) (t : α → α → α → α), IsPixley t → ∀ env : Nat → α, lhs0.eval t env = env r := by
    intro α t ht env
    cases rev with
    | false => exact hvalid α t ht env
    | true => change (terRev lhs).eval t env = env r; rw [eval_terRev]; exact hvalid α (revOp t) (isPixley_rev ht) env
  have huse0 : UsesAtMostVars 3 lhs0 r := by
    obtain ⟨vs, hvsL, hvsIn, hvsR⟩ := huse
    refine ⟨vs, hvsL, ?_, hvsR⟩
    cases rev with | false => exact hvsIn | true => change terVarsInList vs (terRev lhs) = true; rw [terVarsInList_rev]; exact hvsIn
  obtain ⟨_, ρ, _, hrgf, hbelowL, hbelowR, hLift, _⟩ := rgf_reduce_pair 3 lhs0 r huse0
  let raw := leafList lhs0 ++ [r]
  let seq := raw.map ρ
  have hlenSeq : listLen seq = 8 := by
    have hm : ∀ (f : Nat → Nat) (xs : List Nat), listLen (xs.map f) = listLen xs := by
      intro f xs; induction xs with | nil => rfl | cons _ _ ih => exact congrArg Nat.succ ih
    rw [hm, listLen_append, hLeafEq, hseq0Len]; rfl
  have hCheck : checkPixleyOrbit orb = true := by
    have ⟨c0, c1, c2, c3, c4, c5, c6⟩ := exact_3op_3var_pixley_impossible
    cases orb with
    | zero => exact c0 | succ o1 => cases o1 with | zero => exact c1 | succ o2 => cases o2 with | zero => exact c2 | succ o3 => cases o3 with | zero => exact c3 | succ o4 => cases o4 with | zero => exact c4 | succ o5 => cases o5 with | zero => exact c5 | succ o6 => cases o6 with | zero => exact c6 | succ _ =>
      exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ horbLt))))))))
  have hRes := allRgf3Aux_complete hCheck seq hlenSeq hrgf
  dsimp only [listRev, listRevAux, List.nil_append] at hRes
  have hLhsEq : terRename ρ lhs0 = buildTree3Z2 orb (nthNat seq) := by
    dsimp only [lhs0]
    rw [hTreeEq, buildTree3Z2_rename orb horbLt]
    apply buildTree3Z2_congr orb horbLt
    intro i hi
    have hiRaw : i < listLen raw := by rw [listLen_append, hLeafEq, hseq0Len]; exact Nat.lt_succ_of_lt hi
    rw [nthNat_map ρ raw i hiRaw, nthNat_append_left _ _ i (by rw [hLeafEq, hseq0Len]; exact hi), hLeafEq]
  have hREq : ρ r = nthNat seq 7 := by
    have h7 : 7 < listLen raw := by rw [listLen_append, hLeafEq, hseq0Len]; dsimp only [listLen]; decide
    rw [nthNat_map ρ raw 7 h7]
    have hlen7 : listLen (leafList lhs0) = 7 := by rw [hLeafEq, hseq0Len]
    rw [← hlen7, nthNat_append_end]
  rw [← hLhsEq, ← hREq] at hRes
  have hNF : terBeq ((terRename ρ lhs0).eval tPixNF TerExpr.var) (.var (ρ r)) = true := by
    have he := hvalid0 TerExpr tPixNF tPixNF_isPixley (fun i => TerExpr.var (ρ i))
    rw [← eval_terRename] at he; rw [he]; exact terBeq_refl _
  rw [hNF] at hRes
  have hWF := all_witness_pools_well_formed
  have hF := all_witness_pools_refute_varieties
  have hWF_p2 : listAll (validTable 2 8) pixFin2Pool = true :=
    (splitBoolAnd (splitBoolAnd (splitBoolAnd (splitBoolAnd (splitBoolAnd (splitBoolAnd (splitBoolAnd (splitBoolAnd (splitBoolAnd (splitBoolAnd hWF).1).1).1).1).1).1).1).1).1).2
  have hWF_p3 : listAll (validTable 3 27) pixFin3Pool = true :=
    (splitBoolAnd (splitBoolAnd (splitBoolAnd (splitBoolAnd (splitBoolAnd hWF).1).1).1).1).2
  have hF_p2 : listAll (fun c => failsPixleyN [0, 1] (boolOpNat c)) pixFin2Pool = true :=
    (splitBoolAnd (splitBoolAnd (splitBoolAnd (splitBoolAnd (splitBoolAnd (splitBoolAnd (splitBoolAnd hF).1).1).1).1).1).1).2
  have hF_p3 : listAll (fun m => failsPixleyN [0, 1, 2] (tblOp3Nat m)) pixFin3Pool = true :=
    (splitBoolAnd (splitBoolAnd (splitBoolAnd (splitBoolAnd (splitBoolAnd (splitBoolAnd hF).1).1).1).1).1).2
  have liftRev (n : Nat) (t : Fin n → Fin n → Fin n → Fin n)
      (hsat0 : ∀ env : Nat → Fin n, lhs0.eval t env = env r) (hnot : ¬ IsPixley t) :
      ∃ (m : Nat) (t' : Fin m → Fin m → Fin m → Fin m),
        (∀ env : Nat → Fin m, lhs.eval t' env = env r) ∧ ¬ IsPixley t' := by
    cases rev with
    | false => exact ⟨n, t, hsat0, hnot⟩
    | true =>
      refine ⟨n, revOp t, fun env => ?_, fun hp => hnot (isPixley_rev hp)⟩
      rw [← eval_terRev]; exact hsat0 env
  cases splitBoolOr hRes with
  | inl h2 =>
    obtain ⟨tbl, hmem, hsat⟩ := listAny_sound h2
    have hwf := listAll_sound hWF_p2 tbl hmem
    have hfail := listAll_sound hF_p2 tbl hmem
    exact liftRev 2 (finOp2 tbl hwf)
      (hLift (Fin 2) (finOp2 tbl hwf) (satBool3_sound tbl hwf _ _ hbelowL hbelowR hsat))
      (failsPixley_fin [0, 1] (by decide) (boolOpNat tbl) (finOp2 tbl hwf) (fun _ _ _ => rfl) hfail)
  | inr h3 =>
    obtain ⟨tbl, hmem, hsat⟩ := listAny_sound h3
    have hwf := listAll_sound hWF_p3 tbl hmem
    have hfail := listAll_sound hF_p3 tbl hmem
    exact liftRev 3 (finOp3 tbl hwf)
      (hLift (Fin 3) (finOp3 tbl hwf) (satTbl3_sound tbl hwf _ _ hbelowL hbelowR hsat))
      (failsPixley_fin [0, 1, 2] (by decide) (tblOp3Nat tbl) (finOp3 tbl hwf) (fun _ _ _ => rfl) hfail)

/-- **Universal Semantic Theorem — Impossibility of ALL (3-Op, ≤ 3-Var) Minority Single Axioms:**
    Across ALL 12 rooted 3-op trees and ANY ≤ 3 distinct variable indices, every Minority-valid
    absorption law admits a finite non-Minority countermodel `(Fin n, t)` (`n ∈ {2, 3, 4}`). -/
theorem minority_3op_le3vars_impossible_sem (lhs : TerExpr) (r : Nat)
    (hop : lhs.opCount = 3) (huse : UsesAtMostVars 3 lhs r)
    (hvalid : ∀ (α : Type) (t : α → α → α → α), IsMinority t →
      ∀ env : Nat → α, lhs.eval t env = env r) :
    ∃ (n : Nat) (t : Fin n → Fin n → Fin n → Fin n),
      (∀ env : Nat → Fin n, lhs.eval t env = env r) ∧ ¬ IsMinority t := by
  obtain ⟨orb, p, seq0, horbLt, hseq0Len, hTreeEq, hLeafEq⟩ := tree3_orbit_S3 lhs hop
  let lhs0 := terPerm p lhs
  have hvalid0 : ∀ (α : Type) (t : α → α → α → α), IsMinority t → ∀ env : Nat → α, lhs0.eval t env = env r := by
    intro α t ht env
    change (terPerm p lhs).eval t env = env r; rw [eval_terPerm]
    exact hvalid α (applyS3Op p t) (isMinority_perm p ht) env
  have huse0 : UsesAtMostVars 3 lhs0 r := by
    obtain ⟨vs, hvsL, hvsIn, hvsR⟩ := huse
    exact ⟨vs, hvsL, (terVarsInList_perm p vs lhs).trans hvsIn, hvsR⟩
  obtain ⟨_, ρ, _, hrgf, hbelowL, hbelowR, hLift, _⟩ := rgf_reduce_pair 3 lhs0 r huse0
  let raw := leafList lhs0 ++ [r]
  let seq := raw.map ρ
  have hlenSeq : listLen seq = 8 := by
    have hm : ∀ (f : Nat → Nat) (xs : List Nat), listLen (xs.map f) = listLen xs := by
      intro f xs; induction xs with | nil => rfl | cons _ _ ih => exact congrArg Nat.succ ih
    rw [hm, listLen_append, hLeafEq, hseq0Len]; rfl
  have hCheck : checkMinorityOrbit orb = true := by
    have ⟨c0, c1, c2⟩ := exact_3op_3var_minority_impossible
    cases orb with
    | zero => exact c0 | succ o1 => cases o1 with | zero => exact c1 | succ o2 => cases o2 with | zero => exact c2 | succ _ =>
      exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ horbLt))))
  have hRes := allRgf3Aux_complete hCheck seq hlenSeq hrgf
  dsimp only [listRev, listRevAux, List.nil_append] at hRes
  have hLhsEq : terRename ρ lhs0 = buildTree3S3 orb (nthNat seq) := by
    dsimp only [lhs0]
    rw [hTreeEq, buildTree3S3_rename orb horbLt]
    apply buildTree3S3_congr orb horbLt
    intro i hi
    have hiRaw : i < listLen raw := by rw [listLen_append, hLeafEq, hseq0Len]; exact Nat.lt_succ_of_lt hi
    rw [nthNat_map ρ raw i hiRaw, nthNat_append_left _ _ i (by rw [hLeafEq, hseq0Len]; exact hi), hLeafEq]
  have hREq : ρ r = nthNat seq 7 := by
    have h7 : 7 < listLen raw := by rw [listLen_append, hLeafEq, hseq0Len]; dsimp only [listLen]; decide
    rw [nthNat_map ρ raw 7 h7]
    have hlen7 : listLen (leafList lhs0) = 7 := by rw [hLeafEq, hseq0Len]
    rw [← hlen7, nthNat_append_end]
  rw [← hLhsEq, ← hREq] at hRes
  have hNF : terBeq ((terRename ρ lhs0).eval tMinNF TerExpr.var) (.var (ρ r)) = true := by
    have he := hvalid0 TerExpr tMinNF tMinNF_isMinority (fun i => TerExpr.var (ρ i))
    rw [← eval_terRename] at he; rw [he]; exact terBeq_refl _
  rw [hNF] at hRes
  have hWF := all_witness_pools_well_formed
  have hF := all_witness_pools_refute_varieties
  have hWF_n2 : listAll (validTable 2 8) minFin2Pool = true :=
    (splitBoolAnd (splitBoolAnd (splitBoolAnd (splitBoolAnd (splitBoolAnd (splitBoolAnd (splitBoolAnd (splitBoolAnd (splitBoolAnd hWF).1).1).1).1).1).1).1).1).2
  have hWF_n3 : listAll (validTable 3 27) minFin3Pool = true :=
    (splitBoolAnd (splitBoolAnd (splitBoolAnd (splitBoolAnd hWF).1).1).1).2
  have hWF_n4 : listAll (validTable 4 64) minFin4Pool = true := (splitBoolAnd hWF).2
  have hF_n2 : listAll (fun c => failsMinorityN [0, 1] (boolOpNat c)) minFin2Pool = true :=
    (splitBoolAnd (splitBoolAnd (splitBoolAnd (splitBoolAnd (splitBoolAnd hF).1).1).1).1).2
  have hF_n3 : listAll (fun m => failsMinorityN [0, 1, 2] (tblOp3Nat m)) minFin3Pool = true :=
    (splitBoolAnd (splitBoolAnd (splitBoolAnd (splitBoolAnd hF).1).1).1).2
  have hF_n4 : listAll (fun m => failsMinorityN [0, 1, 2, 3] (tblOp4Nat m)) minFin4Pool = true :=
    (splitBoolAnd (splitBoolAnd (splitBoolAnd hF).1).1).2
  have liftPerm (n : Nat) (t : Fin n → Fin n → Fin n → Fin n)
      (hsat0 : ∀ env : Nat → Fin n, lhs0.eval t env = env r) (hnot : ¬ IsMinority t) :
      ∃ (m : Nat) (t' : Fin m → Fin m → Fin m → Fin m),
        (∀ env : Nat → Fin m, lhs.eval t' env = env r) ∧ ¬ IsMinority t' := by
    refine ⟨n, applyS3Op p t, fun env => ?_, fun hm => hnot ?_⟩
    · rw [← eval_terPerm]; exact hsat0 env
    · have hm' := isMinority_perm (s3Inv p) hm
      have hsame : ∀ a b c : Fin n, applyS3Op (s3Inv p) (applyS3Op p t) a b c = t a b c := by
        intro a b c; cases p <;> rfl
      refine ⟨⟨fun x y => (hsame x y y).symm.trans (hm'.1.1 x y),
               fun x y => (hsame x x y).symm.trans (hm'.1.2 x y)⟩,
               fun x y => (hsame x y x).symm.trans (hm'.2 x y)⟩
  cases splitBoolOr hRes with
  | inl h23 =>
    cases splitBoolOr h23 with
    | inl h2 =>
      obtain ⟨tbl, hmem, hsat⟩ := listAny_sound h2
      have hwf := listAll_sound hWF_n2 tbl hmem
      have hfail := listAll_sound hF_n2 tbl hmem
      exact liftPerm 2 (finOp2 tbl hwf)
        (hLift (Fin 2) (finOp2 tbl hwf) (satBool3_sound tbl hwf _ _ hbelowL hbelowR hsat))
        (failsMinority_fin [0, 1] (by decide) (boolOpNat tbl) (finOp2 tbl hwf) (fun _ _ _ => rfl) hfail)
    | inr h3 =>
      obtain ⟨tbl, hmem, hsat⟩ := listAny_sound h3
      have hwf := listAll_sound hWF_n3 tbl hmem
      have hfail := listAll_sound hF_n3 tbl hmem
      exact liftPerm 3 (finOp3 tbl hwf)
        (hLift (Fin 3) (finOp3 tbl hwf) (satTbl3_sound tbl hwf _ _ hbelowL hbelowR hsat))
        (failsMinority_fin [0, 1, 2] (by decide) (tblOp3Nat tbl) (finOp3 tbl hwf) (fun _ _ _ => rfl) hfail)
  | inr h4 =>
    obtain ⟨tbl, hmem, hsat⟩ := listAny_sound h4
    have hwf := listAll_sound hWF_n4 tbl hmem
    have hfail := listAll_sound hF_n4 tbl hmem
    exact liftPerm 4 (finOp4 tbl hwf)
      (hLift (Fin 4) (finOp4 tbl hwf) (satTbl4_sound tbl hwf _ _ hbelowL hbelowR hsat))
      (failsMinority_fin [0, 1, 2, 3] (by decide) (tblOp4Nat tbl) (finOp4 tbl hwf) (fun _ _ _ => rfl) hfail)

private theorem buildTree4S3_proj (orb : Nat) (horb : orb < 11) (v0 v1 v2 v3 v4 v5 v6 v7 v8 : Nat) :
    let e := buildTree4S3 orb v0 v1 v2 v3 v4 v5 v6 v7 v8
    terLeft e = v0 ∧
    terMid e = nthNat [v0, v1, v2, v3, v4, v5, v6, v7, v8] (majMidIdx orb) ∧
    terRight e = v8 := by
  cases orb with
  | zero => exact ⟨rfl, rfl, rfl⟩
  | succ o1 => cases o1 with | zero => exact ⟨rfl, rfl, rfl⟩ | succ o2 => cases o2 with | zero => exact ⟨rfl, rfl, rfl⟩ | succ o3 => cases o3 with | zero => exact ⟨rfl, rfl, rfl⟩ | succ o4 => cases o4 with | zero => exact ⟨rfl, rfl, rfl⟩ | succ o5 => cases o5 with | zero => exact ⟨rfl, rfl, rfl⟩ | succ o6 => cases o6 with | zero => exact ⟨rfl, rfl, rfl⟩ | succ o7 => cases o7 with | zero => exact ⟨rfl, rfl, rfl⟩ | succ o8 => cases o8 with | zero => exact ⟨rfl, rfl, rfl⟩ | succ o9 => cases o9 with | zero => exact ⟨rfl, rfl, rfl⟩ | succ o10 => cases o10 with | zero => exact ⟨rfl, rfl, rfl⟩ | succ _ =>
    exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ horb))))))))))))

private theorem buildTree4S3_varsBelow3 (orb : Nat) (horb : orb < 11) (v0 v1 v2 v3 v4 v5 v6 v7 v8 : Nat)
    (h0 : natLt v0 3 = true) (h1 : natLt v1 3 = true) (h2 : natLt v2 3 = true)
    (h3 : natLt v3 3 = true) (h4 : natLt v4 3 = true) (h5 : natLt v5 3 = true)
    (h6 : natLt v6 3 = true) (h7 : natLt v7 3 = true) (h8 : natLt v8 3 = true) :
    terVarsBelow 3 (buildTree4S3 orb v0 v1 v2 v3 v4 v5 v6 v7 v8) = true := by
  cases orb with
  | zero => simp only [buildTree4S3, terVarsBelow, h0, h1, h2, h3, h4, h5, h6, h7, h8]; rfl
  | succ o1 => cases o1 with | zero => simp only [buildTree4S3, terVarsBelow, h0, h1, h2, h3, h4, h5, h6, h7, h8]; rfl | succ o2 => cases o2 with | zero => simp only [buildTree4S3, terVarsBelow, h0, h1, h2, h3, h4, h5, h6, h7, h8]; rfl | succ o3 => cases o3 with | zero => simp only [buildTree4S3, terVarsBelow, h0, h1, h2, h3, h4, h5, h6, h7, h8]; rfl | succ o4 => cases o4 with | zero => simp only [buildTree4S3, terVarsBelow, h0, h1, h2, h3, h4, h5, h6, h7, h8]; rfl | succ o5 => cases o5 with | zero => simp only [buildTree4S3, terVarsBelow, h0, h1, h2, h3, h4, h5, h6, h7, h8]; rfl | succ o6 => cases o6 with | zero => simp only [buildTree4S3, terVarsBelow, h0, h1, h2, h3, h4, h5, h6, h7, h8]; rfl | succ o7 => cases o7 with | zero => simp only [buildTree4S3, terVarsBelow, h0, h1, h2, h3, h4, h5, h6, h7, h8]; rfl | succ o8 => cases o8 with | zero => simp only [buildTree4S3, terVarsBelow, h0, h1, h2, h3, h4, h5, h6, h7, h8]; rfl | succ o9 => cases o9 with | zero => simp only [buildTree4S3, terVarsBelow, h0, h1, h2, h3, h4, h5, h6, h7, h8]; rfl | succ o10 => cases o10 with | zero => simp only [buildTree4S3, terVarsBelow, h0, h1, h2, h3, h4, h5, h6, h7, h8]; rfl | succ _ =>
    exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ horb))))))))))))

private theorem in_012 {x : Nat} (h : natLt x 3 = true) : InList x [0, 1, 2] := by
  cases x with
  | zero => exact InList.head 0 [1, 2]
  | succ x1 => cases x1 with | zero => exact InList.tail (InList.head 1 [2]) | succ x2 => cases x2 with | zero => exact InList.tail (InList.tail (InList.head 2 [])) | succ _ => exact False.elim (natLt_zero_false h)

private theorem in_12 {x : Nat} (h : natLt x 3 = true) (hne : x ≠ 0) : InList x [1, 2] := by
  cases x with
  | zero => exact absurd rfl hne
  | succ x1 => cases x1 with | zero => exact InList.head 1 [2] | succ x2 => cases x2 with | zero => exact InList.tail (InList.head 2 []) | succ _ => exact False.elim (natLt_zero_false h)

private theorem eval_proj0_gen (e : TerExpr) (env : Nat → Fin 2) :
    e.eval tProj0 env = env (terLeft e) := by
  induction e with | var _ => rfl | app a _ _ iha _ _ => exact iha
private theorem eval_proj1_gen (e : TerExpr) (env : Nat → Fin 2) :
    e.eval tProj1 env = env (terMid e) := by
  induction e with | var _ => rfl | app _ b _ _ ihb _ => exact ihb
private theorem eval_proj2_gen (e : TerExpr) (env : Nat → Fin 2) :
    e.eval tProj2 env = env (terRight e) := by
  induction e with | var _ => rfl | app _ _ c _ _ ihc => exact ihc

private theorem tProj0_not_maj' : ¬ IsMajority tProj0 := fun ⟨_, _, h3⟩ =>
  absurd (h3 ⟨0, by decide⟩ ⟨1, by decide⟩) (by decide)
private theorem tProj1_not_maj' : ¬ IsMajority tProj1 := fun ⟨_, h2, _⟩ =>
  absurd (h2 ⟨0, by decide⟩ ⟨1, by decide⟩) (by decide)
private theorem tProj2_not_maj' : ¬ IsMajority tProj2 := fun ⟨h1, _, _⟩ =>
  absurd (h1 ⟨0, by decide⟩ ⟨1, by decide⟩) (by decide)

private theorem rgfEncodeAux_cons_nil (r : Nat) (xs : List Nat) :
    (rgfEncodeAux [] (r :: xs)).2 = (rgfEncodeAux [r] xs).2 := rfl

private theorem rgfEncodeAux_cons_cons_ne (r u : Nat) (xs : List Nat) (hne : natBeq r u = false) :
    (rgfEncodeAux [] (r :: u :: xs)).2 = (rgfEncodeAux [r, u] xs).2 := by
  change (rgfEncodeAux [r] (u :: xs)).2 = _
  rw [rgfEncodeAux_cons, findIdxAux_cons, hne]; dsimp only
  rw [findIdxAux_nil]; rfl

/-- **Universal Semantic Theorem — Impossibility of ALL (4-Op, ≤ 3-Var) Majority Single Axioms:**
    Across ALL 55 rooted 4-op ternary trees and ANY ≤ 3 distinct variable indices, every
    Majority-valid absorption law admits a finite non-Majority countermodel `(Fin n, t)` (`n ∈ {2, 3}`). -/
theorem majority_4op_le3vars_impossible_sem (lhs : TerExpr) (r : Nat)
    (hop : lhs.opCount = 4) (huse : UsesAtMostVars 3 lhs r)
    (hvalid : ∀ (α : Type) (t : α → α → α → α), IsMajority t →
      ∀ env : Nat → α, lhs.eval t env = env r) :
    ∃ (n : Nat) (t : Fin n → Fin n → Fin n → Fin n),
      (∀ env : Nat → Fin n, lhs.eval t env = env r) ∧ ¬ IsMajority t := by
  obtain ⟨orb, p, u0, u1, u2, u3, u4, u5, u6, u7, u8, horbLt, hTreeEq⟩ := tree4_orbit_S3 lhs hop
  let lhs0 := terPerm p lhs
  have liftPerm (n : Nat) (t : Fin n → Fin n → Fin n → Fin n)
      (hsat0 : ∀ env : Nat → Fin n, lhs0.eval t env = env r) (hnot : ¬ IsMajority t) :
      ∃ (m : Nat) (t' : Fin m → Fin m → Fin m → Fin m),
        (∀ env : Nat → Fin m, lhs.eval t' env = env r) ∧ ¬ IsMajority t' := by
    refine ⟨n, applyS3Op p t, fun env => ?_, fun hm => hnot ?_⟩
    · rw [← eval_terPerm]; exact hsat0 env
    · have hm' := isMajority_perm (s3Inv p) hm
      have hsame : ∀ a b c : Fin n, applyS3Op (s3Inv p) (applyS3Op p t) a b c = t a b c := by
        intro a b c; cases p <;> rfl
      refine ⟨fun x y => (hsame x x y).symm.trans (hm'.1 x y),
              fun x y => (hsame x y x).symm.trans (hm'.2.1 x y),
              fun x y => (hsame y x x).symm.trans (hm'.2.2 x y)⟩
  -- Check projections first!
  cases hp0 : natBeq (terLeft lhs0) r with
  | true =>
    exact liftPerm 2 tProj0 (fun env => (eval_proj0_gen lhs0 env).trans (congrArg env (eq_of_natBeq hp0))) tProj0_not_maj'
  | false =>
  cases hp1 : natBeq (terMid lhs0) r with
  | true =>
    exact liftPerm 2 tProj1 (fun env => (eval_proj1_gen lhs0 env).trans (congrArg env (eq_of_natBeq hp1))) tProj1_not_maj'
  | false =>
  cases hp2 : natBeq (terRight lhs0) r with
  | true =>
    exact liftPerm 2 tProj2 (fun env => (eval_proj2_gen lhs0 env).trans (congrArg env (eq_of_natBeq hp2))) tProj2_not_maj'
  | false =>
  -- Now `terLeft lhs0 ≠ r`, `terMid lhs0 ≠ r`, `terRight lhs0 ≠ r`!
  -- Normalize the ≤ 3 distinct variables with `r ↦ 0`, `u0 (= terLeft lhs0) ↦ 1`, remaining ↦ 2!
  have huse0 : UsesAtMostVars 3 lhs0 r := by
    obtain ⟨vs, hvsL, hvsIn, hvsR⟩ := huse
    exact ⟨vs, hvsL, (terVarsInList_perm p vs lhs).trans hvsIn, hvsR⟩
  obtain ⟨vs, hvsLen, hvsIn, hvsR⟩ := huse0
  have hprojs := buildTree4S3_proj orb horbLt u0 u1 u2 u3 u4 u5 u6 u7 u8
  have hu0NeR : natBeq u0 r = false := by rw [← hTreeEq] at hprojs; rw [← hprojs.1]; exact hp0
  have hMidNeR : natBeq (nthNat [u0, u1, u2, u3, u4, u5, u6, u7, u8] (majMidIdx orb)) r = false := by
    rw [← hTreeEq] at hprojs; rw [← hprojs.2.1]; exact hp1
  have hu8NeR : natBeq u8 r = false := by rw [← hTreeEq] at hprojs; rw [← hprojs.2.2]; exact hp2
  -- Build explicit 3-slot RGF with `[r, u0]` seeded first!
  let raw := [r, u0, u1, u2, u3, u4, u5, u6, u7, u8]
  let enc := rgfEncodeAux [] raw
  let seen := enc.2
  let ρ := rgfLookup seen
  have hleavesEq : leafList lhs0 = [u0, u1, u2, u3, u4, u5, u6, u7, u8] := by
    dsimp only [lhs0]
    rw [hTreeEq]
    cases orb with
    | zero => rfl
    | succ o1 => cases o1 with | zero => rfl | succ o2 => cases o2 with | zero => rfl | succ o3 => cases o3 with | zero => rfl | succ o4 => cases o4 with | zero => rfl | succ o5 => cases o5 with | zero => rfl | succ o6 => cases o6 with | zero => rfl | succ o7 => cases o7 with | zero => rfl | succ o8 => cases o8 with | zero => rfl | succ o9 => cases o9 with | zero => rfl | succ o10 => cases o10 with | zero => rfl | succ _ =>
      exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ horbLt))))))))))))
  have hseenLen : listLen seen ≤ 3 := by
    have hcov := rgfEncodeAux_len_le_cover [] raw vs (fun w hw _ => by
      dsimp only [raw] at hw
      cases hw with
      | head => exact hvsR
      | tail ht =>
        have : InList w (leafList lhs0) := by rw [hleavesEq]; exact ht
        exact terVarsInList_leaf_mem vs lhs0 hvsIn w this)
    dsimp only [listLen] at hcov; rw [Nat.zero_add] at hcov; exact Nat.le_trans hcov hvsLen
  have h0r : findIdxAux r seen 0 = some 0 := by
    change findIdxAux r (rgfEncodeAux [] (r :: [u0, u1, u2, u3, u4, u5, u6, u7, u8])).2 0 = some 0
    rw [rgfEncodeAux_cons_nil]
    exact rgfEncodeAux_find_mono [r] [u0, u1, u2, u3, u4, u5, u6, u7, u8] (by rw [findIdxAux_cons, natBeq_refl r])
  have hρr : ρ r = 0 := by unfold ρ rgfLookup; rw [h0r]
  have hρu0 : ρ u0 = 1 := by
    have hnr : natBeq r u0 = false := by
      cases hq : natBeq r u0
      · rfl
      · rw [eq_of_natBeq hq, natBeq_refl] at hu0NeR; cases hu0NeR
    have h1 : findIdxAux u0 seen 0 = some 1 := by
      change findIdxAux u0 (rgfEncodeAux [] (r :: u0 :: [u1, u2, u3, u4, u5, u6, u7, u8])).2 0 = some 1
      rw [rgfEncodeAux_cons_cons_ne r u0 _ hnr]
      exact rgfEncodeAux_find_mono [r, u0] _ (by rw [findIdxAux_cons, hnr]; dsimp only; rw [findIdxAux_cons, natBeq_refl u0])
    unfold ρ rgfLookup; rw [h1]
  have hρLt : ∀ w, InList w raw → natLt (ρ w) 3 = true := by
    intro w hw
    obtain ⟨idx, hidx⟩ := rgfEncodeAux_find_in [] raw w hw
    obtain ⟨_, hlt, _⟩ := findIdxAux_sound hidx; rw [Nat.zero_add] at hlt
    have hρ : ρ w = idx := by unfold ρ rgfLookup; rw [hidx]
    rw [hρ]; exact natLt_of_lt (Nat.lt_of_lt_of_le hlt hseenLen)
  have hρNe0 : ∀ w, InList w raw → natBeq w r = false → ρ w ≠ 0 := by
    intro w hw hne h0
    obtain ⟨idx, hidx⟩ := rgfEncodeAux_find_in [] raw w hw
    obtain ⟨_, _, hnth⟩ := findIdxAux_sound hidx; rw [Nat.sub_zero] at hnth
    have hρ : ρ w = idx := by unfold ρ rgfLookup; rw [hidx]
    have hidx0 : idx = 0 := hρ.symm.trans h0
    rw [hidx0] at hnth
    obtain ⟨_, _, hnthR⟩ := findIdxAux_sound h0r; rw [Nat.sub_zero] at hnthR
    have hwr : w = r := hnth.symm.trans hnthR
    rw [hwr, natBeq_refl] at hne; cases hne
  have hm1 : InList u1 raw := InList.tail (InList.tail (InList.head _ _))
  have hm2 : InList u2 raw := InList.tail (InList.tail (InList.tail (InList.head _ _)))
  have hm3 : InList u3 raw := InList.tail (InList.tail (InList.tail (InList.tail (InList.head _ _))))
  have hm4 : InList u4 raw := InList.tail (InList.tail (InList.tail (InList.tail (InList.tail (InList.head _ _)))))
  have hm5 : InList u5 raw := InList.tail (InList.tail (InList.tail (InList.tail (InList.tail (InList.tail (InList.head _ _))))))
  have hm6 : InList u6 raw := InList.tail (InList.tail (InList.tail (InList.tail (InList.tail (InList.tail (InList.tail (InList.head _ _)))))))
  have hm7 : InList u7 raw := InList.tail (InList.tail (InList.tail (InList.tail (InList.tail (InList.tail (InList.tail (InList.tail (InList.head _ _))))))))
  have hm8 : InList u8 raw := InList.tail (InList.tail (InList.tail (InList.tail (InList.tail (InList.tail (InList.tail (InList.tail (InList.tail (InList.head _ _)))))))))
  have hCheck : checkMaj4Orbit orb = true := by
    have ⟨c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10⟩ := exact_4op_3var_majority_impossible
    cases orb with
    | zero => exact c0 | succ o1 => cases o1 with | zero => exact c1 | succ o2 => cases o2 with | zero => exact c2 | succ o3 => cases o3 with | zero => exact c3 | succ o4 => cases o4 with | zero => exact c4 | succ o5 => cases o5 with | zero => exact c5 | succ o6 => cases o6 with | zero => exact c6 | succ o7 => cases o7 with | zero => exact c7 | succ o8 => cases o8 with | zero => exact c8 | succ o9 => cases o9 with | zero => exact c9 | succ o10 => cases o10 with | zero => exact c10 | succ _ =>
      exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ horbLt))))))))))))
  have inVal (idx u : Nat) (hu : InList u raw)
      (hmid : natBeq idx (majMidIdx orb) = true → u = nthNat [u0, u1, u2, u3, u4, u5, u6, u7, u8] (majMidIdx orb)) :
      InList (ρ u) (match natBeq idx (majMidIdx orb) with | true => [1, 2] | false => [0, 1, 2]) := by
    cases hq : natBeq idx (majMidIdx orb)
    · exact in_012 (hρLt u hu)
    · have huEq := hmid hq; rw [← huEq] at hMidNeR
      exact in_12 (hρLt u hu) (hρNe0 u hu hMidNeR)
  have hLeafCheck : checkMaj4Leaf orb 1 (ρ u1) (ρ u2) (ρ u3) (ρ u4) (ρ u5) (ρ u6) (ρ u7) (ρ u8) = true := by
    unfold checkMaj4Orbit at hCheck
    have h1 := listAll_sound hCheck (ρ u1) (inVal 1 u1 hm1 (fun hq => by rw [← eq_of_natBeq hq]; rfl))
    have h2 := listAll_sound h1 (ρ u2) (inVal 2 u2 hm2 (fun hq => by rw [← eq_of_natBeq hq]; rfl))
    have h3 := listAll_sound h2 (ρ u3) (inVal 3 u3 hm3 (fun hq => by rw [← eq_of_natBeq hq]; rfl))
    have h4 := listAll_sound h3 (ρ u4) (inVal 4 u4 hm4 (fun hq => by rw [← eq_of_natBeq hq]; rfl))
    have h5 := listAll_sound h4 (ρ u5) (inVal 5 u5 hm5 (fun hq => by rw [← eq_of_natBeq hq]; rfl))
    have h6 := listAll_sound h5 (ρ u6) (inVal 6 u6 hm6 (fun hq => by rw [← eq_of_natBeq hq]; rfl))
    have h7 := listAll_sound h6 (ρ u7) (inVal 7 u7 hm7 (fun hq => by rw [← eq_of_natBeq hq]; rfl))
    exact listAll_sound h7 (ρ u8) (in_12 (hρLt u8 hm8) (hρNe0 u8 hm8 hu8NeR))
  let lhs' := buildTree4S3 orb 1 (ρ u1) (ρ u2) (ρ u3) (ρ u4) (ρ u5) (ρ u6) (ρ u7) (ρ u8)
  have hLhs'Eq : terRename ρ lhs0 = lhs' := by
    dsimp only [lhs0, lhs']
    rw [hTreeEq, buildTree4S3_rename orb horbLt, hρu0]
  have hbelow' : terVarsBelow 3 lhs' = true :=
    buildTree4S3_varsBelow3 orb horbLt 1 (ρ u1) (ρ u2) (ρ u3) (ρ u4) (ρ u5) (ρ u6) (ρ u7) (ρ u8)
      rfl (hρLt u1 hm1) (hρLt u2 hm2) (hρLt u3 hm3) (hρLt u4 hm4) (hρLt u5 hm5) (hρLt u6 hm6) (hρLt u7 hm7) (hρLt u8 hm8)
  have hNF : terBeq (lhs'.eval tMajNF TerExpr.var) (.var 0) = true := by
    have hval0 : ∀ env : Nat → TerExpr, lhs0.eval tMajNF env = env r := fun env => by
      change (terPerm p lhs).eval tMajNF env = env r; rw [eval_terPerm]
      exact hvalid TerExpr (applyS3Op p tMajNF) (isMajority_perm p tMajNF_isMajority) env
    have he := hval0 (fun i => TerExpr.var (ρ i))
    rw [← eval_terRename, hLhs'Eq, hρr] at he
    rw [he]; exact terBeq_refl _
  unfold checkMaj4Leaf at hLeafCheck
  change (!(terBeq (lhs'.eval tMajNF TerExpr.var) (.var 0)) ||
          listAny (fun c => satBool3 c lhs' 0) majFin2Pool ||
          listAny (fun m => satTbl3 m lhs' 0) majFin3Pool) = true at hLeafCheck
  rw [hNF] at hLeafCheck
  have liftBack (n : Nat) (t : Fin n → Fin n → Fin n → Fin n)
      (hsat' : ∀ env : Nat → Fin n, lhs'.eval t env = env 0) :
      ∀ env : Nat → Fin n, lhs0.eval t env = env r := by
    intro env
    let env' : Nat → Fin n := fun k => env (nthNat seen k)
    have hback : ∀ w, InList w raw → env' (ρ w) = env w := by
      intro w hw
      obtain ⟨idx, hidx⟩ := rgfEncodeAux_find_in [] raw w hw
      obtain ⟨_, _, hnth⟩ := findIdxAux_sound hidx; rw [Nat.sub_zero] at hnth
      have hρ : ρ w = idx := by unfold ρ rgfLookup; rw [hidx]
      change env (nthNat seen (ρ w)) = env w; rw [hρ, hnth]
    have h1 := hsat' env'
    rw [← hLhs'Eq, eval_terRename] at h1
    have h2 := terVarsInList_of_leafList raw lhs0 (fun w hw => by rw [hleavesEq] at hw; exact InList.tail hw)
      env (fun i => env' (ρ i)) (fun w hw => (hback w hw).symm) t
    have h0r : env' 0 = env r := by rw [← hρr]; exact hback r (InList.head r _)
    exact h2.trans (h1.trans h0r)
  have hWF := all_witness_pools_well_formed
  have hF := all_witness_pools_refute_varieties
  have hWF_j2 : listAll (validTable 2 8) majFin2Pool = true :=
    (splitBoolAnd (splitBoolAnd (splitBoolAnd (splitBoolAnd (splitBoolAnd (splitBoolAnd (splitBoolAnd (splitBoolAnd hWF).1).1).1).1).1).1).1).2
  have hWF_j3 : listAll (validTable 3 27) majFin3Pool = true :=
    (splitBoolAnd (splitBoolAnd (splitBoolAnd hWF).1).1).2
  have hF_j2 : listAll (fun c => failsMajorityN [0, 1] (boolOpNat c)) majFin2Pool = true :=
    (splitBoolAnd (splitBoolAnd hF).1).2
  have hF_j3 : listAll (fun m => failsMajorityN [0, 1, 2] (tblOp3Nat m)) majFin3Pool = true :=
    (splitBoolAnd hF).2
  cases splitBoolOr hLeafCheck with
  | inl h2 =>
    obtain ⟨tbl, hmem, hsat⟩ := listAny_sound h2
    have hwf := listAll_sound hWF_j2 tbl hmem
    have hfail := listAll_sound hF_j2 tbl hmem
    exact liftPerm 2 (finOp2 tbl hwf)
      (liftBack 2 (finOp2 tbl hwf) (satBool3_sound tbl hwf lhs' 0 hbelow' rfl hsat))
      (failsMajority_fin [0, 1] (by decide) (boolOpNat tbl) (finOp2 tbl hwf) (fun _ _ _ => rfl) hfail)
  | inr h3 =>
    obtain ⟨tbl, hmem, hsat⟩ := listAny_sound h3
    have hwf := listAll_sound hWF_j3 tbl hmem
    have hfail := listAll_sound hF_j3 tbl hmem
    exact liftPerm 3 (finOp3 tbl hwf)
      (liftBack 3 (finOp3 tbl hwf) (satTbl3_sound tbl hwf lhs' 0 hbelow' rfl hsat))
      (failsMajority_fin [0, 1, 2] (by decide) (tblOp3Nat tbl) (finOp3 tbl hwf) (fun _ _ _ => rfl) hfail)

/-! ### Part 9: Universal (`∀`) Semantic 2-Op Classification & Uniqueness of 2-Op Austin Law -/

private theorem eval_finOp2_6_val (tbl : List Nat) (hv : validTable 2 8 tbl = true)
    (env : Nat → Fin 2) (e : TerExpr) (hb : terVarsBelow 6 e = true) :
    (e.eval (finOp2 tbl hv) env).val =
    evalNat6 tbl (env 0).val (env 1).val (env 2).val (env 3).val (env 4).val (env 5).val e := by
  induction e with
  | var i =>
    cases i with | zero => rfl | succ i1 => cases i1 with | zero => rfl | succ i2 => cases i2 with | zero => rfl | succ i3 => cases i3 with | zero => rfl | succ i4 => cases i4 with | zero => rfl | succ i5 => cases i5 with | zero => rfl | succ _ => exact False.elim (natLt_zero_false hb)
  | app a b c iha ihb ihc =>
    change (terVarsBelow 6 a && terVarsBelow 6 b && terVarsBelow 6 c) = true at hb
    have h12 := splitBoolAnd hb; have h1 := splitBoolAnd h12.1
    change boolOpNat tbl (a.eval (finOp2 tbl hv) env).val (b.eval (finOp2 tbl hv) env).val (c.eval (finOp2 tbl hv) env).val = _
    rw [iha h1.1, ihb h1.2, ihc h12.2]; rfl

private theorem satBoolVAux_sound (tbl : List Nat) (lhs : TerExpr) (r : Nat) :
    ∀ (k : Nat) (acc : List Nat), satBoolVAux tbl lhs r k acc = true →
      ∀ (ext : List Nat), listLen ext = k → listAll (fun v => natLt v 2) ext = true →
        let s := nthNat (listRev acc ++ ext)
        natBeq (evalNat6 tbl (s 0) (s 1) (s 2) (s 3) (s 4) (s 5) lhs) (s r) = true := by
  intro k
  induction k with
  | zero =>
    intro acc h ext hlen _
    cases ext with | nil => rw [List.append_nil]; exact h | cons _ _ => cases hlen
  | succ k' ih =>
    intro acc h ext hlen hall
    cases ext with
    | nil => cases hlen
    | cons x rest =>
      have hk' : listLen rest = k' := Nat.succ.inj hlen
      have ⟨hx, hrest⟩ := splitBoolAnd hall
      have ⟨h0, h1⟩ := splitBoolAnd h
      have happ : listRev acc ++ x :: rest = listRev (x :: acc) ++ rest := by
        rw [listRev_cons, List.append_assoc]; rfl
      rw [happ]
      cases x with
      | zero => exact ih (0 :: acc) h0 rest hk' hrest
      | succ x1 => cases x1 with | zero => exact ih (1 :: acc) h1 rest hk' hrest | succ _ => exact False.elim (natLt_zero_false hx)

private def mkExt (env : Nat → Fin 2) : Nat → Nat → List Nat
  | 0, _ => []
  | k + 1, off => (env off).val :: mkExt env k (off + 1)

private theorem satBoolV_sound (tbl : List Nat) (hv : validTable 2 8 tbl = true)
    (lhs : TerExpr) (r nv : Nat) (hL : terVarsBelow nv lhs = true) (hR : natLt r nv = true)
    (hL6 : terVarsBelow 6 lhs = true)
    (hsat : satBoolV nv tbl lhs r = true) :
    ∀ env : Nat → Fin 2, lhs.eval (finOp2 tbl hv) env = env r := by
  intro env
  have hExtLen : ∀ k off, listLen (mkExt env k off) = k := by
    intro k; induction k with | zero => intro _; rfl | succ k' ih => intro off; exact congrArg Nat.succ (ih (off + 1))
  have hExtLt : ∀ k off, listAll (fun v => natLt v 2) (mkExt env k off) = true := by
    intro k; induction k with
    | zero => intro _; rfl
    | succ k' ih =>
      intro off
      change (natLt (env off).val 2 && listAll (fun v => natLt v 2) (mkExt env k' (off + 1))) = true
      rw [natLt_of_lt (env off).isLt, ih (off + 1)]; rfl
  have hExtNth : ∀ k off i, i < k → nthNat (mkExt env k off) i = (env (off + i)).val := by
    intro k; induction k with
    | zero => intro _ _ hi; cases hi
    | succ k' ih =>
      intro off i hi
      cases i with
      | zero => rw [Nat.add_zero]; rfl
      | succ j =>
        have r := ih (off + 1) j (Nat.lt_of_succ_lt_succ hi)
        rw [Nat.add_assoc, Nat.add_comm 1 j, ← Nat.add_assoc] at r; exact r
  have hRes := satBoolVAux_sound tbl lhs r nv [] hsat (mkExt env nv 0) (hExtLen nv 0) (hExtLt nv 0)
  change natBeq (evalNat6 tbl (nthNat (mkExt env nv 0) 0) (nthNat (mkExt env nv 0) 1) (nthNat (mkExt env nv 0) 2)
        (nthNat (mkExt env nv 0) 3) (nthNat (mkExt env nv 0) 4) (nthNat (mkExt env nv 0) 5) lhs)
        (nthNat (mkExt env nv 0) r) = true at hRes
  have hEq : evalNat6 tbl (nthNat (mkExt env nv 0) 0) (nthNat (mkExt env nv 0) 1) (nthNat (mkExt env nv 0) 2)
      (nthNat (mkExt env nv 0) 3) (nthNat (mkExt env nv 0) 4) (nthNat (mkExt env nv 0) 5) lhs =
      evalNat6 tbl (env 0).val (env 1).val (env 2).val (env 3).val (env 4).val (env 5).val lhs := by
    have hgen : ∀ e : TerExpr, terVarsBelow nv e = true → terVarsBelow 6 e = true →
        evalNat6 tbl (nthNat (mkExt env nv 0) 0) (nthNat (mkExt env nv 0) 1) (nthNat (mkExt env nv 0) 2)
          (nthNat (mkExt env nv 0) 3) (nthNat (mkExt env nv 0) 4) (nthNat (mkExt env nv 0) 5) e =
        evalNat6 tbl (env 0).val (env 1).val (env 2).val (env 3).val (env 4).val (env 5).val e := by
      intro e
      induction e with
      | var i =>
        intro hi hi6
        have hlt : i < nv := lt_of_natLt hi
        have hget := hExtNth nv 0 i hlt; rw [Nat.zero_add] at hget
        cases i with | zero => exact hget | succ i1 => cases i1 with | zero => exact hget | succ i2 => cases i2 with | zero => exact hget | succ i3 => cases i3 with | zero => exact hget | succ i4 => cases i4 with | zero => exact hget | succ i5 => cases i5 with | zero => exact hget | succ _ => exact False.elim (natLt_zero_false hi6)
      | app a b c iha ihb ihc =>
        intro hnv h6
        have hnv12 := splitBoolAnd hnv; have hnv1 := splitBoolAnd hnv12.1
        have h612 := splitBoolAnd h6; have h61 := splitBoolAnd h612.1
        change boolOpNat tbl _ _ _ = boolOpNat tbl _ _ _
        rw [iha hnv1.1 h61.1, ihb hnv1.2 h61.2, ihc hnv12.2 h612.2]
    exact hgen lhs hL hL6
  have hrGet : nthNat (mkExt env nv 0) r = (env r).val := by
    have := hExtNth nv 0 r (lt_of_natLt hR); rw [Nat.zero_add] at this; exact this
  apply Fin.ext
  rw [eval_finOp2_6_val tbl hv env lhs hL6, ← hEq, ← hrGet]
  exact eq_of_natBeq hRes

private theorem eq_of_listNatBeq {xs ys : List Nat} (h : listNatBeq xs ys = true) : xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys with | nil => rfl | cons _ _ => cases h
  | cons x xr ih =>
    cases ys with
    | nil => cases h
    | cons y yr =>
      have ⟨hxy, hrr⟩ := splitBoolAnd h
      rw [eq_of_natBeq hxy, ih hrr]

/-- Semantic bridge linking EVERY one of the 16 tuples in `nonFresh2OpCollapses` directly to
    the explicit zero-axiom collapse proofs `collapse_2op_C0, C1, C2, C4..C9` (and `(0 1)` swaps). -/
theorem nonFresh2OpCollapses_sound {seq : List Nat} (hmem : InList seq nonFresh2OpCollapses) :
    ∀ (α : Type) (t : α → α → α → α),
      (∀ env : Nat → α,
        (.app (.var (nthNat seq 0)) (.var (nthNat seq 1))
          (.app (.var (nthNat seq 2)) (.var (nthNat seq 3)) (.var (nthNat seq 4))) : TerExpr).eval t env =
        env (nthNat seq 5)) →
      ∀ a b : α, a = b := by
  let swap01 {α : Type} (t : α → α → α → α) : α → α → α → α := fun a b c => t b a c
  rcases hmem with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | hnil
  · -- [0, 0, 0, 1, 2, 1]: t x x (t x y z) = y -> C0
    intro α t hax
    exact collapse_2op_C0 t (fun x y z => hax (fun | 0 => x | 1 => y | _ => z))
  · -- [0, 0, 1, 0, 2, 1]: t x x (t y x z) = y -> C0 on swap01 t
    intro α t hax
    exact collapse_2op_C0 (swap01 t) (fun x y z => hax (fun | 0 => x | 1 => y | _ => z))
  · -- [0, 0, 1, 1, 2, 1]: t x x (t y y z) = y -> C1
    intro α t hax
    exact collapse_2op_C1 t (fun x y z => hax (fun | 0 => x | 1 => y | _ => z))
  · -- [0, 0, 1, 2, 3, 1]: t x x (t y z w) = y -> C2
    intro α t hax
    exact collapse_2op_C2 t (fun x y z w => hax (fun | 0 => x | 1 => y | 2 => z | _ => w))
  · -- [0, 0, 1, 2, 3, 2]: t x x (t y z w) = z -> C2 on swap01 t
    intro α t hax
    exact collapse_2op_C2 (swap01 t) (fun x y z w => hax (fun | 0 => x | 1 => z | 2 => y | _ => w))
  · -- [0, 1, 0, 2, 3, 2]: t x y (t x z w) = z -> C4
    intro α t hax
    exact collapse_2op_C4 t (fun x y z w => hax (fun | 0 => x | 1 => y | 2 => z | _ => w))
  · -- [0, 1, 1, 2, 3, 2]: t x y (t y z w) = z -> C5
    intro α t hax
    exact collapse_2op_C5 t (fun x y z w => hax (fun | 0 => x | 1 => y | 2 => z | _ => w))
  · -- [0, 1, 2, 0, 3, 2]: t x y (t z x w) = z -> C5 on swap01 t
    intro α t hax
    exact collapse_2op_C5 (swap01 t) (fun x y z w => hax (fun | 0 => y | 1 => x | 2 => z | _ => w))
  · -- [0, 1, 2, 1, 3, 2]: t x y (t z y w) = z -> C4 on swap01 t
    intro α t hax
    exact collapse_2op_C4 (swap01 t) (fun x y z w => hax (fun | 0 => y | 1 => x | 2 => z | _ => w))
  · -- [0, 1, 2, 2, 3, 2]: t x y (t z z w) = z -> C6
    intro α t hax
    exact collapse_2op_C6 t (fun x y z w => hax (fun | 0 => x | 1 => y | 2 => z | _ => w))
  · -- [0, 1, 2, 3, 0, 3]: t x y (t z w x) = w -> C7
    intro α t hax
    exact collapse_2op_C7 t (fun x y z w => hax (fun | 0 => x | 1 => y | 2 => z | _ => w))
  · -- [0, 1, 2, 3, 1, 2]: t x y (t z w y) = z -> C7 on swap01 t
    intro α t hax
    exact collapse_2op_C7 (swap01 t) (fun x y z w => hax (fun | 0 => y | 1 => x | 2 => w | _ => z))
  · -- [0, 1, 2, 3, 2, 3]: t x y (t z w z) = w -> C8
    intro α t hax
    exact collapse_2op_C8 t (fun x y z w => hax (fun | 0 => x | 1 => y | 2 => z | _ => w))
  · -- [0, 1, 2, 3, 3, 2]: t x y (t z w w) = z -> C8 on swap01 t
    intro α t hax
    exact collapse_2op_C8 (swap01 t) (fun x y z w => hax (fun | 0 => y | 1 => x | 2 => w | _ => z))
  · -- [0, 1, 2, 3, 4, 2]: t x y (t z w u) = z -> C9
    intro α t hax
    exact collapse_2op_C9 t (fun x y z w u => hax (fun | 0 => x | 1 => y | 2 => z | 3 => w | _ => u))
  · -- [0, 1, 2, 3, 4, 3]: t x y (t z w u) = w -> C9 on swap01 t
    intro α t hax
    exact collapse_2op_C9 (swap01 t) (fun x y z w u => hax (fun | 0 => y | 1 => x | 2 => w | 3 => z | _ => u))
  · cases hnil

private theorem listMax_ge (xs : List Nat) : ∀ x, InList x xs → natLt x (listMax xs + 1) = true := by
  induction xs with
  | nil => intro _ hx; cases hx
  | cons y ys ih =>
    intro x hx
    unfold listMax
    have hle : ∀ a b, a ≤ match natLt a b with | true => b | false => a := by
      intro a b; cases hq : natLt a b
      · exact Nat.le_refl a
      · exact Nat.le_of_lt (lt_of_natLt hq)
    have hle2 : ∀ a b, b ≤ match natLt a b with | true => b | false => a := by
      intro a b; cases hq : natLt a b
      · cases Nat.le_total b a with
        | inl h => exact h
        | inr h =>
          cases Nat.lt_or_eq_of_le h with
          | inl hlt => rw [natLt_of_lt hlt] at hq; cases hq
          | inr heq => exact Nat.le_of_eq heq.symm
      · exact Nat.le_refl b
    cases hx with
    | head => exact natLt_of_lt (Nat.lt_succ_of_le (hle y (listMax ys)))
    | tail ht =>
      have := lt_of_natLt (ih x ht)
      exact natLt_of_lt (Nat.lt_succ_of_le (Nat.le_trans (Nat.le_of_lt_succ this) (hle2 y (listMax ys))))

private theorem eval_applyS3Op_inv {α : Type} (p : S3Perm) (t : α → α → α → α) (env : Nat → α) (e : TerExpr) :
    e.eval (applyS3Op p (applyS3Op (s3Inv p) t)) env = e.eval t env := by
  induction e with
  | var _ => rfl
  | app a b c iha ihb ihc =>
    change applyS3Op p (applyS3Op (s3Inv p) t) _ _ _ = t _ _ _
    rw [applyS3Op_inv, iha, ihb, ihc]

private theorem inList_append_split {α : Type} {w : α} {xs ys : List α} (h : InList w (xs ++ ys)) :
    InList w xs ∨ InList w ys := by
  induction xs with
  | nil => exact Or.inr h
  | cons _ zs ih =>
    cases h with
    | head => exact Or.inl (InList.head w zs)
    | tail ht => cases ih ht with | inl l => exact Or.inl (InList.tail l) | inr r => exact Or.inr r

private theorem inList_leafList_terPerm (p : S3Perm) (e : TerExpr) (w : Nat) :
    InList w (leafList e) → InList w (leafList (terPerm p e)) := by
  induction e with
  | var _ => intro h; exact h
  | app a b c iha ihb ihc =>
    intro h
    cases inList_append_split h with
    | inl hab =>
      cases inList_append_split hab with
      | inl ha =>
        have ha' := iha ha
        cases p with
        | p012 => exact inList_append_left (inList_append_left ha')
        | p021 => exact inList_append_left (inList_append_left ha')
        | p102 => exact inList_append_left (inList_append_right _ ha')
        | p120 => exact inList_append_right _ ha'
        | p201 => exact inList_append_left (inList_append_right _ ha')
        | p210 => exact inList_append_right _ ha'
      | inr hb =>
        have hb' := ihb hb
        cases p with
        | p012 => exact inList_append_left (inList_append_right _ hb')
        | p021 => exact inList_append_right _ hb'
        | p102 => exact inList_append_left (inList_append_left hb')
        | p120 => exact inList_append_left (inList_append_left hb')
        | p201 => exact inList_append_right _ hb'
        | p210 => exact inList_append_left (inList_append_right _ hb')
    | inr hc =>
      have hc' := ihc hc
      cases p with
      | p012 => exact inList_append_right _ hc'
      | p021 => exact inList_append_left (inList_append_right _ hc')
      | p102 => exact inList_append_right _ hc'
      | p120 => exact inList_append_left (inList_append_right _ hc')
      | p201 => exact inList_append_left (inList_append_left hc')
      | p210 => exact inList_append_left (inList_append_left hc')

/-- **Universal Semantic Theorem — Complete Classification of ALL 2-Op Ternary Absorption Laws (UNBOUNDED Variables!):**
    For EVERY 2-op ternary term `lhs` (`lhs.opCount = 2`) and EVERY RHS variable `r : Nat`
    (any variable count!), EITHER:
    1. `(lhs, r)` admits a non-trivial 2-element finite model `t : Fin 2 → Fin 2 → Fin 2 → Fin 2`; OR
    2. `(lhs, r)` forces unconditional singleton collapse (`∀ a b : α, a = b`) in every algebra; OR
    3. Modulo $S_3$ argument permutation and an **injective variable renaming** on `vars(lhs) ∪ {r}`
       (true alpha-equivalence!), `(lhs, r)` is the UNIQUE 2-op Austin law `t x y (t x z x) = z`. -/
theorem two_op_all_austin_unique_sem (lhs : TerExpr) (r : Nat) (hop : lhs.opCount = 2) :
    (∃ t : Fin 2 → Fin 2 → Fin 2 → Fin 2, ∀ env : Nat → Fin 2, lhs.eval t env = env r) ∨
    (∀ (α : Type) (t : α → α → α → α), (∀ env : Nat → α, lhs.eval t env = env r) → ∀ a b : α, a = b) ∨
    (∃ (p : S3Perm) (ρ : Nat → Nat),
      (∀ u v : Nat, InList u (leafList lhs ++ [r]) → InList v (leafList lhs ++ [r]) → ρ u = ρ v → u = v) ∧
      terRename ρ (terPerm p lhs) = .app (.var 0) (.var 1) (.app (.var 0) (.var 2) (.var 0)) ∧ ρ r = 2) := by
  obtain ⟨p, v0, v1, v2, v3, v4, hTree⟩ := tree2_orbit_S3 lhs hop
  let lhs0 := terPerm p lhs
  have huse0 : UsesAtMostVars 6 lhs0 r := by
    refine ⟨[v0, v1, v2, v3, v4, r], Nat.le_refl 6, ?_, ?_⟩
    · dsimp only [lhs0]; rw [hTree]
      change (terVarsInList _ (.var v0) && terVarsInList _ (.var v1) &&
              (terVarsInList _ (.var v2) && terVarsInList _ (.var v3) && terVarsInList _ (.var v4))) = true
      simp only [terVarsInList, listAny, natBeq_refl, Bool.true_or, Bool.or_true, Bool.and_self]
    · change (natBeq r v0 || (natBeq r v1 || (natBeq r v2 || (natBeq r v3 || (natBeq r v4 || (natBeq r r || false)))))) = true
      rw [natBeq_refl r]; simp only [Bool.true_or, Bool.or_true]
  obtain ⟨_, ρ, _, hrgf, hbelowL, _, hLift, hInj⟩ := rgf_reduce_pair 6 lhs0 r huse0
  let raw := leafList lhs0 ++ [r]
  have toRaw : ∀ w, InList w (leafList lhs ++ [r]) → InList w raw := fun w hw =>
    match inList_append_split hw with
    | Or.inl hl => inList_append_left (inList_leafList_terPerm p lhs w hl)
    | Or.inr hr => inList_append_right _ hr
  let seq := raw.map ρ
  have hrawEq : raw = [v0, v1, v2, v3, v4, r] := by dsimp only [raw, lhs0]; rw [hTree]; rfl
  have hseqEq : seq = [ρ v0, ρ v1, ρ v2, ρ v3, ρ v4, ρ r] := by dsimp only [seq]; rw [hrawEq]; rfl
  have hlenSeq : listLen seq = 6 := by rw [hseqEq]; rfl
  have hPart := allRgf6Aux_complete exact_2op_all_203_partition.2 seq hlenSeq hrgf
  dsimp only [listRev, listRevAux, List.nil_append] at hPart
  let lhs' : TerExpr := .app (.var (ρ v0)) (.var (ρ v1)) (.app (.var (ρ v2)) (.var (ρ v3)) (.var (ρ v4)))
  have hLhs'Eq : terRename ρ lhs0 = lhs' := by dsimp only [lhs0, lhs']; rw [hTree]; rfl
  have hPart' :
      (!(terHasVar (ρ r) lhs') ||
       listAny (fun pat => listNatBeq pat seq) nonFresh2OpCollapses ||
       listNatBeq seq [0, 1, 0, 2, 0, 2] || listNatBeq seq [0, 1, 2, 1, 1, 2] ||
       listAny (fun c => satBoolV (listMax seq + 1) c lhs' (ρ r)) twoOpFin2Pool) = true := by
    have hs0 : nthNat seq 0 = ρ v0 := by rw [hseqEq]; rfl
    have hs1 : nthNat seq 1 = ρ v1 := by rw [hseqEq]; rfl
    have hs2 : nthNat seq 2 = ρ v2 := by rw [hseqEq]; rfl
    have hs3 : nthNat seq 3 = ρ v3 := by rw [hseqEq]; rfl
    have hs4 : nthNat seq 4 = ρ v4 := by rw [hseqEq]; rfl
    have hs5 : nthNat seq 5 = ρ r  := by rw [hseqEq]; rfl
    change _ = true at hPart
    rw [hs0, hs1, hs2, hs3, hs4, hs5] at hPart
    exact hPart
  cases splitBoolOr hPart' with
  | inl hNotFin =>
    cases splitBoolOr hNotFin with
    | inl hNotA2 =>
      cases splitBoolOr hNotA2 with
      | inl hColl =>
        cases splitBoolOr hColl with
        | inl hFresh =>
          have hfr : terHasVar (ρ r) lhs' = false := by cases hq : terHasVar (ρ r) lhs' <;> first | rfl | (rw [hq] at hFresh; cases hFresh)
          refine Or.inr (Or.inl fun α t hax => ?_)
          exact fresh_rhs_collapse (applyS3Op (s3Inv p) t) lhs' (ρ r) hfr (fun env => by
            rw [← hLhs'Eq, eval_terRename, eval_terPerm, eval_applyS3Op_inv]
            exact hax _)
        | inr hNonFresh =>
          obtain ⟨pat, hpatIn, hpatEq⟩ := listAny_sound hNonFresh
          have hseqPat : seq = pat := (eq_of_listNatBeq hpatEq).symm
          refine Or.inr (Or.inl fun α t hax => ?_)
          exact nonFresh2OpCollapses_sound hpatIn α (applyS3Op (s3Inv p) t) (fun env => by
            have hs0 : nthNat pat 0 = ρ v0 := by rw [← hseqPat, hseqEq]; rfl
            have hs1 : nthNat pat 1 = ρ v1 := by rw [← hseqPat, hseqEq]; rfl
            have hs2 : nthNat pat 2 = ρ v2 := by rw [← hseqPat, hseqEq]; rfl
            have hs3 : nthNat pat 3 = ρ v3 := by rw [← hseqPat, hseqEq]; rfl
            have hs4 : nthNat pat 4 = ρ v4 := by rw [← hseqPat, hseqEq]; rfl
            have hs5 : nthNat pat 5 = ρ r  := by rw [← hseqPat, hseqEq]; rfl
            rw [hs0, hs1, hs2, hs3, hs4, hs5]
            change lhs'.eval (applyS3Op (s3Inv p) t) env = env (ρ r)
            rw [← hLhs'Eq, eval_terRename, eval_terPerm, eval_applyS3Op_inv]
            exact hax _)
      | inr hAust1 =>
        have hEq := eq_of_listNatBeq hAust1
        rw [hseqEq] at hEq
        injection hEq with e0 t1; injection t1 with e1 t2; injection t2 with e2 t3
        injection t3 with e3 t4; injection t4 with e4 t5; injection t5 with er _
        refine Or.inr (Or.inr ⟨p, ρ, fun u v hu hv heq => hInj u v (toRaw u hu) (toRaw v hv) heq, ?_, er⟩)
        rw [hTree]; change TerExpr.app (.var (ρ v0)) (.var (ρ v1)) (.app (.var (ρ v2)) (.var (ρ v3)) (.var (ρ v4))) = _
        rw [e0, e1, e2, e3, e4]
    | inr hAust2 =>
      -- `[0, 1, 2, 1, 1, 2]` = `t 0 1 (t 2 1 1) = 2` maps under `p102` + swap `(0 ↔ 1)` to `[0, 1, 0, 2, 0, 2]`!
      have hEq := eq_of_listNatBeq hAust2
      rw [hseqEq] at hEq
      injection hEq with e0 t1; injection t1 with e1 t2; injection t2 with e2 t3
      injection t3 with e3 t4; injection t4 with e4 t5; injection t5 with er _
      let sw01 : Nat → Nat := fun | 0 => 1 | 1 => 0 | k => k
      have sw01_invol : ∀ k, sw01 (sw01 k) = k := fun k => by
        cases k with | zero => rfl | succ k1 => cases k1 with | zero => rfl | succ _ => rfl
      refine Or.inr (Or.inr ⟨s3Comp .p102 p, fun i => sw01 (ρ i),
        fun u v hu hv heq => hInj u v (toRaw u hu) (toRaw v hv) ((sw01_invol (ρ u)).symm.trans ((congrArg sw01 heq).trans (sw01_invol (ρ v)))),
        ?_, by dsimp only; rw [er]; rfl⟩)
      rw [← terPerm_comp, hTree]
      change TerExpr.app (.var (sw01 (ρ v1))) (.var (sw01 (ρ v0)))
        (.app (.var (sw01 (ρ v3))) (.var (sw01 (ρ v2))) (.var (sw01 (ρ v4)))) = _
      rw [e0, e1, e2, e3, e4]; rfl
  | inr hFin2 =>
    obtain ⟨tbl, hmem, hsat⟩ := listAny_sound hFin2
    have hWF := all_witness_pools_well_formed
    have hWF_2 : listAll (validTable 2 8) twoOpFin2Pool = true :=
      (splitBoolAnd (splitBoolAnd (splitBoolAnd (splitBoolAnd (splitBoolAnd (splitBoolAnd (splitBoolAnd hWF).1).1).1).1).1).1).2
    have hwf := listAll_sound hWF_2 tbl hmem
    have hnvL : terVarsBelow (listMax seq + 1) lhs' = true := by
      have m0 := listMax_ge seq (ρ v0) (by rw [hseqEq]; exact InList.head _ _)
      have m1 := listMax_ge seq (ρ v1) (by rw [hseqEq]; exact InList.tail (InList.head _ _))
      have m2 := listMax_ge seq (ρ v2) (by rw [hseqEq]; exact InList.tail (InList.tail (InList.head _ _)))
      have m3 := listMax_ge seq (ρ v3) (by rw [hseqEq]; exact InList.tail (InList.tail (InList.tail (InList.head _ _))))
      have m4 := listMax_ge seq (ρ v4) (by rw [hseqEq]; exact InList.tail (InList.tail (InList.tail (InList.tail (InList.head _ _)))))
      change (natLt (ρ v0) _ && natLt (ρ v1) _ && (natLt (ρ v2) _ && natLt (ρ v3) _ && natLt (ρ v4) _)) = true
      rw [m0, m1, m2, m3, m4]; rfl
    have hnvR : natLt (ρ r) (listMax seq + 1) = true :=
      listMax_ge seq (ρ r) (by rw [hseqEq]; exact InList.tail (InList.tail (InList.tail (InList.tail (InList.tail (InList.head _ _))))))
    have hsat' := satBoolV_sound tbl hwf lhs' (ρ r) (listMax seq + 1) hnvL hnvR (by rw [← hLhs'Eq]; exact hbelowL) hsat
    have hsat0 := hLift (Fin 2) (finOp2 tbl hwf) (by rw [hLhs'Eq]; exact hsat')
    refine Or.inl ⟨applyS3Op p (finOp2 tbl hwf), fun env => ?_⟩
    rw [← eval_terPerm]; exact hsat0 env

/-! ### Part 10: Master Assembly Theorems for Global Heap Operator & Variable Lower Bounds -/

private theorem tMin2_isAbelianHeap : IsAbelianHeap TernaryAustin.tMin2 := by
  have ⟨h1, h2, _, h4, h5⟩ := TernaryAustin.even_op_parity_obstruction.1
  exact ⟨⟨⟨h1, h2⟩, h4⟩, h5⟩

private theorem tParity2_not_heap : ¬ IsHeap TernaryAustin.tParity2 := fun ⟨⟨hL, _⟩, _⟩ =>
  TernaryAustin.even_op_parity_obstruction.2.2 (hL ⟨0, by decide⟩ ⟨0, by decide⟩)

private theorem tConst0_not_heap : ¬ IsHeap tConst0 := fun ⟨⟨hL, _⟩, _⟩ =>
  absurd (hL ⟨1, by decide⟩ ⟨0, by decide⟩) (by decide)

private theorem tIntHeap_isAbelianHeap : IsAbelianHeap tIntHeap := by
  refine ⟨tIntHeap_isHeap, fun a b c => ?_⟩
  unfold tIntHeap
  rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.add_assoc, Int.add_comm (-b) c, ← Int.add_assoc, Int.add_comm a c, Int.add_assoc, Int.add_comm a (-b), ← Int.add_assoc]

/-- **Master Global Operator Lower Bound for Abelian Heaps (ALL Equations `lhs = rhs`, ALL Variable Counts!):**
    NO ternary equation `lhs = rhs` (absorption OR two-sided!) with total operator count
    `lhs.opCount + rhs.opCount ≤ 2` can axiomatize Abelian Heaps: every Abelian-Heap-valid
    such equation admits a finite non-Abelian-Heap countermodel `(Fin n, t)`.
    Combined with `heap_le3vars_impossible_all_ops` (`SQS(10)`) and `abelian_heap_3op_4var_1255_iff`,
    this certifies `(3 ops, 4 vars)` as **globally optimal** for Abelian Heaps. -/
theorem abelian_heap_le2op_impossible_all_vars (lhs rhs : TerExpr)
    (hop : lhs.opCount + rhs.opCount ≤ 2)
    (hvalid : ∀ (α : Type) (t : α → α → α → α), IsAbelianHeap t →
      ∀ env : Nat → α, lhs.eval t env = rhs.eval t env) :
    ∃ (n : Nat) (t : Fin n → Fin n → Fin n → Fin n),
      (∀ env : Nat → Fin n, lhs.eval t env = rhs.eval t env) ∧ ¬ IsAbelianHeap t := by
  have handleOneSide (e : TerExpr) (r : Nat) (he : e.opCount ≤ 2)
      (hv : ∀ (α : Type) (t : α → α → α → α), IsAbelianHeap t → ∀ env : Nat → α, e.eval t env = env r) :
      ∃ (n : Nat) (t : Fin n → Fin n → Fin n → Fin n),
        (∀ env : Nat → Fin n, e.eval t env = env r) ∧ ¬ IsAbelianHeap t := by
    cases h0 : e.opCount with
    | zero =>
      obtain ⟨i, rfl⟩ := opCount_zero_var h0
      cases hir : natBeq i r with
      | true =>
        have hieq := eq_of_natBeq hir; subst hieq
        exact ⟨2, tConst0, fun _ => rfl, fun h => tConst0_not_heap h.1⟩
      | false =>
        exfalso
        let env : Nat → Fin 2 := fun k => match natBeq k i with | true => ⟨0, by decide⟩ | false => ⟨1, by decide⟩
        have hEq := hv (Fin 2) TernaryAustin.tMin2 tMin2_isAbelianHeap env
        have hri : natBeq r i = false := by
          cases hq : natBeq r i
          · rfl
          · rw [eq_of_natBeq hq, natBeq_refl] at hir; cases hir
        change (match natBeq i i with | true => (⟨0, _⟩ : Fin 2) | false => ⟨1, _⟩) =
               (match natBeq r i with | true => (⟨0, _⟩ : Fin 2) | false => ⟨1, _⟩) at hEq
        rw [natBeq_refl i, hri] at hEq
        exact absurd hEq (by decide)
    | succ k1 =>
      cases k1 with
      | zero =>
        obtain ⟨vs, hvsLen, hvsL, hvsR⟩ := heap_op_var_ceiling e r (hv Int tIntHeap tIntHeap_isAbelianHeap)
        rw [h0] at hvsLen
        have hpair : PairUsesAtMostVars 3 e (.var r) :=
          ⟨vs, Nat.le_trans hvsLen (Nat.le_succ 2), hvsL, hvsR⟩
        have ⟨hsat, hnot⟩ := heap_le3vars_impossible_all_ops e (.var r) hpair hv
        exact ⟨10, tSQS10, hsat, fun h => hnot h.1⟩
      | succ k2 =>
        cases k2 with
        | zero =>
          have hpar : TernaryAustin.natIsOdd e.opCount = TernaryAustin.natIsOdd (TerExpr.var r).opCount := by
            rw [h0]; rfl
          have hsat := TernaryAustin.even_op_parity_obstruction.2.1 e (.var r) hpar
            (hv (Fin 2) TernaryAustin.tMin2 tMin2_isAbelianHeap)
          exact ⟨2, TernaryAustin.tParity2, hsat, fun h => tParity2_not_heap h.1⟩
        | succ _ =>
          rw [h0] at he
          exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ he)))
  cases lhs with
  | var i =>
    cases rhs with
    | var j =>
      exact handleOneSide (.var i) j (Nat.zero_le 2) hvalid
    | app a b c =>
      have hsym : ∀ (α : Type) (t : α → α → α → α), IsAbelianHeap t → ∀ env : Nat → α,
          (TerExpr.app a b c).eval t env = env i := fun α t ht env => (hvalid α t ht env).symm
      rw [show (TerExpr.var i).opCount = 0 from rfl, Nat.zero_add] at hop
      obtain ⟨n, t, hsat, hnot⟩ := handleOneSide (.app a b c) i hop hsym
      exact ⟨n, t, fun env => (hsat env).symm, hnot⟩
  | app a b c =>
    cases rhs with
    | var j =>
      rw [show (TerExpr.var j).opCount = 0 from rfl, Nat.add_zero] at hop
      exact handleOneSide (.app a b c) j hop hvalid
    | app d e f =>
      exact ⟨2, tConst0, two_sided_app_app_impossible_idempotent a b c d e f |>.1,
             fun h => tConst0_not_heap h.1⟩

/-- **Master Global Operator Lower Bound for Non-Abelian Heaps (ALL Absorption Laws `lhs = .var r`, ALL Variable Counts!):**
    NO ternary absorption identity `lhs = .var r` with `lhs.opCount ≤ 4` (over ANY number of
    variables!) can axiomatize Non-Abelian Heaps: every Heap-valid such law admits a finite
    non-Heap countermodel `(Fin n, t)` (`n ∈ {2, 3, 10}`). Combined with
    `two_sided_app_app_impossible_idempotent`, `heap_le3vars_impossible_all_ops` (`SQS(10)`), and
    `nonabelian_heap_5op_iff`, this gives a 100% Lean-kernel-certified proof that **5 ops** is
    the exact minimum operator count for Non-Abelian Heaps. -/
theorem nonabelian_heap_le4op_impossible_all_vars (lhs : TerExpr) (r : Nat)
    (hop : lhs.opCount ≤ 4)
    (hvalid : ∀ (α : Type) (t : α → α → α → α), IsHeap t →
      ∀ env : Nat → α, lhs.eval t env = env r) :
    ∃ (n : Nat) (t : Fin n → Fin n → Fin n → Fin n),
      (∀ env : Nat → Fin n, lhs.eval t env = env r) ∧ ¬ IsHeap t := by
  cases h0 : lhs.opCount with
  | zero =>
    obtain ⟨i, rfl⟩ := opCount_zero_var h0
    cases hir : natBeq i r with
    | true =>
      have hieq := eq_of_natBeq hir; subst hieq
      exact ⟨2, tConst0, fun _ => rfl, tConst0_not_heap⟩
    | false =>
      exfalso
      let env : Nat → Fin 2 := fun k => match natBeq k i with | true => ⟨0, by decide⟩ | false => ⟨1, by decide⟩
      have hEq := hvalid (Fin 2) TernaryAustin.tMin2 tMin2_isAbelianHeap.1 env
      have hri : natBeq r i = false := by
        cases hq : natBeq r i
        · rfl
        · rw [eq_of_natBeq hq, natBeq_refl] at hir; cases hir
      change (match natBeq i i with | true => (⟨0, _⟩ : Fin 2) | false => ⟨1, _⟩) =
             (match natBeq r i with | true => (⟨0, _⟩ : Fin 2) | false => ⟨1, _⟩) at hEq
      rw [natBeq_refl i, hri] at hEq
      exact absurd hEq (by decide)
  | succ k1 =>
    cases k1 with
    | zero =>
      obtain ⟨vs, hvsLen, hvsL, hvsR⟩ := heap_op_var_ceiling lhs r (hvalid Int tIntHeap tIntHeap_isHeap)
      rw [h0] at hvsLen
      have hpair : PairUsesAtMostVars 3 lhs (.var r) :=
        ⟨vs, Nat.le_trans hvsLen (Nat.le_succ 2), hvsL, hvsR⟩
      have ⟨hsat, hnot⟩ := heap_le3vars_impossible_all_ops lhs (.var r) hpair
        (fun α t ht env => hvalid α t ht.1 env)
      exact ⟨10, tSQS10, hsat, hnot⟩
    | succ k2 =>
      cases k2 with
      | zero =>
        have hpar : TernaryAustin.natIsOdd lhs.opCount = TernaryAustin.natIsOdd (TerExpr.var r).opCount := by
          rw [h0]; rfl
        have hsat := TernaryAustin.even_op_parity_obstruction.2.1 lhs (.var r) hpar
          (hvalid (Fin 2) TernaryAustin.tMin2 tMin2_isAbelianHeap.1)
        exact ⟨2, TernaryAustin.tParity2, hsat, tParity2_not_heap⟩
      | succ k3 =>
        cases k3 with
        | zero =>
          exact heap_3op_impossible_all_vars lhs r h0 hvalid
        | succ k4 =>
          cases k4 with
          | zero =>
            have hpar : TernaryAustin.natIsOdd lhs.opCount = TernaryAustin.natIsOdd (TerExpr.var r).opCount := by
              rw [h0]; rfl
            have hsat := TernaryAustin.even_op_parity_obstruction.2.1 lhs (.var r) hpar
              (hvalid (Fin 2) TernaryAustin.tMin2 tMin2_isAbelianHeap.1)
            exact ⟨2, TernaryAustin.tParity2, hsat, tParity2_not_heap⟩
          | succ _ =>
            rw [h0] at hop
            exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hop)))))

/-! ### Compile-Time Axiom Hygiene Verification (`#guard_msgs in #print axioms`, 100% Public Coverage) -/

/-- info: 'TabulaRasa.Discovered.TernarySemanticBounds.eval_terRename' does not depend on any axioms -/
#guard_msgs in #print axioms eval_terRename
/-- info: 'TabulaRasa.Discovered.TernarySemanticBounds.eval_terRev' does not depend on any axioms -/
#guard_msgs in #print axioms eval_terRev
/-- info: 'TabulaRasa.Discovered.TernarySemanticBounds.eval_terPerm' does not depend on any axioms -/
#guard_msgs in #print axioms eval_terPerm
/-- info: 'TabulaRasa.Discovered.TernarySemanticBounds.tXor4_isAbelianHeap' does not depend on any axioms -/
#guard_msgs in #print axioms tXor4_isAbelianHeap
/-- info: 'TabulaRasa.Discovered.TernarySemanticBounds.sqs10_not_heap' does not depend on any axioms -/
#guard_msgs in #print axioms sqs10_not_heap
/-- info: 'TabulaRasa.Discovered.TernarySemanticBounds.heap_le3var_impossible_all_ops' does not depend on any axioms -/
#guard_msgs in #print axioms heap_le3var_impossible_all_ops
/-- info: 'TabulaRasa.Discovered.TernarySemanticBounds.heap_le3vars_impossible_all_ops' depends on axioms: [propext] -/
#guard_msgs in #print axioms heap_le3vars_impossible_all_ops
/-- info: 'TabulaRasa.Discovered.TernarySemanticBounds.rgf4Count_eq_2795' does not depend on any axioms -/
#guard_msgs in #print axioms rgf4Count_eq_2795
/-- info: 'TabulaRasa.Discovered.TernarySemanticBounds.tree2_orbit_S3' does not depend on any axioms -/
#guard_msgs in #print axioms tree2_orbit_S3
/-- info: 'TabulaRasa.Discovered.TernarySemanticBounds.tree3_orbit_Z2' does not depend on any axioms -/
#guard_msgs in #print axioms tree3_orbit_Z2
/-- info: 'TabulaRasa.Discovered.TernarySemanticBounds.tree3_orbit_S3' does not depend on any axioms -/
#guard_msgs in #print axioms tree3_orbit_S3
/-- info: 'TabulaRasa.Discovered.TernarySemanticBounds.tree4_orbit_S3' depends on axioms: [propext] -/
#guard_msgs in #print axioms tree4_orbit_S3
/-- info: 'TabulaRasa.Discovered.TernarySemanticBounds.tIntHeap_isHeap' depends on axioms: [propext] -/
#guard_msgs in #print axioms tIntHeap_isHeap
/-- info: 'TabulaRasa.Discovered.TernarySemanticBounds.heap_op_var_ceiling' depends on axioms: [propext] -/
#guard_msgs in #print axioms heap_op_var_ceiling
/-- info: 'TabulaRasa.Discovered.TernarySemanticBounds.tS3Heap_isHeap' does not depend on any axioms -/
#guard_msgs in #print axioms tS3Heap_isHeap
/-- info: 'TabulaRasa.Discovered.TernarySemanticBounds.heap3_pools_well_formed_and_refute' does not depend on any axioms -/
#guard_msgs in #print axioms heap3_pools_well_formed_and_refute
/-- info: 'TabulaRasa.Discovered.TernarySemanticBounds.exact_3op_allvars_nonabelian_heap_impossible' does not depend on any axioms -/
#guard_msgs in #print axioms exact_3op_allvars_nonabelian_heap_impossible
/-- info: 'TabulaRasa.Discovered.TernarySemanticBounds.heap_3op_impossible_all_vars' depends on axioms: [propext] -/
#guard_msgs in #print axioms heap_3op_impossible_all_vars
/-- info: 'TabulaRasa.Discovered.TernarySemanticBounds.malcev_3op_le3vars_complete_sem' depends on axioms: [propext] -/
#guard_msgs in #print axioms malcev_3op_le3vars_complete_sem
/-- info: 'TabulaRasa.Discovered.TernarySemanticBounds.pixley_3op_le3vars_impossible_sem' depends on axioms: [propext] -/
#guard_msgs in #print axioms pixley_3op_le3vars_impossible_sem
/-- info: 'TabulaRasa.Discovered.TernarySemanticBounds.minority_3op_le3vars_impossible_sem' depends on axioms: [propext] -/
#guard_msgs in #print axioms minority_3op_le3vars_impossible_sem
/-- info: 'TabulaRasa.Discovered.TernarySemanticBounds.majority_4op_le3vars_impossible_sem' depends on axioms: [propext] -/
#guard_msgs in #print axioms majority_4op_le3vars_impossible_sem
/-- info: 'TabulaRasa.Discovered.TernarySemanticBounds.nonFresh2OpCollapses_sound' does not depend on any axioms -/
#guard_msgs in #print axioms nonFresh2OpCollapses_sound
/-- info: 'TabulaRasa.Discovered.TernarySemanticBounds.two_op_all_austin_unique_sem' depends on axioms: [propext] -/
#guard_msgs in #print axioms two_op_all_austin_unique_sem
/-- info: 'TabulaRasa.Discovered.TernarySemanticBounds.abelian_heap_le2op_impossible_all_vars' depends on axioms: [propext] -/
#guard_msgs in #print axioms abelian_heap_le2op_impossible_all_vars
/-- info: 'TabulaRasa.Discovered.TernarySemanticBounds.nonabelian_heap_le4op_impossible_all_vars' depends on axioms: [propext] -/
#guard_msgs in #print axioms nonabelian_heap_le4op_impossible_all_vars

end TabulaRasa.Discovered.TernarySemanticBounds



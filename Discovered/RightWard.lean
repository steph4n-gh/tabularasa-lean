import TabulaRasa.RightWard

open TabulaRasa.RightWard

/-!
# TabulaRasa — Discovered Equational Theorems (`TabulaRasa.RightWard`)

Auto-synthesized via KBO unfailing completion + two-tier incremental filter.
- Completion status               : bounded
- Completion steps                : 32
- Superposition attempts          : 429
- Canonical theorems pooled       : 21
- Shortest-proof overwrites       : 2
- Active inter-reduced rules      : 7
- Rewrite-tier lemmas             : 9
- Rejected (subsumed / congr)     : 0
- Rejected (≤2-step / NF)         : 14
- Rejected (KBO simp)             : 0
- Independent novel theorems      : 6
- Emitted top theorems            : 6
-/

namespace TabulaRasa.Discovered.RightWard

/-- Rank #1 | score = 1.429 (utility = 83, proof_steps = 5, ast_size = 10, axioms = [op, right_ward, α]) -/
theorem discovered_01 : ∀ x y z : α, op x (op y (op z z)) = op x y :=
  fun x y z =>
    let h := Eq.symm (right_ward x (op x z) (op y (op z z)))
    let h := h.trans (congrFun (congrArg op (Eq.symm (right_ward x (op z z) (op x z)))) (op (op y (op z z)) (op x z)))
    let h := h.trans (congrFun (congrArg op (congrArg (op (op x (op z z))) (right_ward x z z))) (op (op y (op z z)) (op x z)))
    let h := h.trans (right_ward (op x (op z z)) (op x z) (op y (op z z)))
    let h := h.trans (right_ward x (op z z) y)
    h

/-- Rank #2 | score = 1.056 (utility = 98, proof_steps = 7, ast_size = 14, axioms = [op, right_ward, α]) -/
theorem discovered_02 : ∀ x y z w : α, op (op x (op y z)) w = op x (op w (op z y)) :=
  fun x y z w =>
    let h := Eq.symm (right_ward (op x (op y z)) (op z y) w)
    let h := h.trans (congrFun (congrArg op (congrArg (op (op x (op y z))) (Eq.symm (right_ward z z y)))) (op w (op z y)))
    let h := h.trans (congrFun (congrArg op (right_ward x (op y z) (op z z))) (op w (op z y)))
    let h := h.trans (Eq.symm (right_ward (op x (op z z)) (op x z) (op w (op z y))))
    let h := h.trans (congrFun (congrArg op (congrArg (op (op x (op z z))) (Eq.symm (right_ward x z z)))) (op (op w (op z y)) (op x z)))
    let h := h.trans (congrFun (congrArg op (right_ward x (op z z) (op x z))) (op (op w (op z y)) (op x z)))
    let h := h.trans (right_ward x (op x z) (op w (op z y)))
    h

/-- Rank #3 | score = 0.896 (utility = 46, proof_steps = 2, ast_size = 14, axioms = [op, right_ward, α]) -/
theorem discovered_03 : ∀ x y z w : α, op (op x y) (op z (op y w)) = op (op x w) z :=
  fun x y z w =>
    let h := congrFun (congrArg op (Eq.symm (right_ward x w y))) (op z (op y w))
    let h := h.trans (right_ward (op x w) (op y w) z)
    h

/-- Rank #4 | score = 0.851 (utility = 37, proof_steps = 6, ast_size = 14, axioms = [op, right_ward, α]) -/
theorem discovered_04 : ∀ x y z w : α, op x (op y (op (op z z) w)) = op (op x w) y :=
  fun x y z w =>
    let h := Eq.symm (right_ward x (op x z) (op y (op (op z z) w)))
    let h := h.trans (congrFun (congrArg op (Eq.symm (right_ward x (op z z) (op x z)))) (op (op y (op (op z z) w)) (op x z)))
    let h := h.trans (congrFun (congrArg op (congrArg (op (op x (op z z))) (right_ward x z z))) (op (op y (op (op z z) w)) (op x z)))
    let h := h.trans (right_ward (op x (op z z)) (op x z) (op y (op (op z z) w)))
    let h := h.trans (congrFun (congrArg op (Eq.symm (right_ward x w (op z z)))) (op y (op (op z z) w)))
    let h := h.trans (right_ward (op x w) (op (op z z) w) y)
    h

/-- Rank #5 | score = 0.220 (utility = 1, proof_steps = 2, ast_size = 14, axioms = [op, right_ward, α]) -/
theorem discovered_05 : ∀ x y z w : α, op (op x (op y z)) (op w y) = op x (op w z) :=
  fun x y z w =>
    let h := congrArg (op (op x (op y z))) (Eq.symm (right_ward w z y))
    let h := h.trans (right_ward x (op y z) (op w z))
    h

/-- Rank #6 | score = 0.100 (utility = 0, proof_steps = 4, ast_size = 10, axioms = [op, right_ward, α]) -/
theorem discovered_06 : ∀ x y z : α, op (op x (op y y)) z = op x z :=
  fun x y z =>
    let h := Eq.symm (right_ward (op x (op y y)) (op x y) z)
    let h := h.trans (congrFun (congrArg op (congrArg (op (op x (op y y))) (Eq.symm (right_ward x y y)))) (op z (op x y)))
    let h := h.trans (congrFun (congrArg op (right_ward x (op y y) (op x y))) (op z (op x y)))
    let h := h.trans (right_ward x (op x y) z)
    h

/-! ### Compile-Time Axiom Hygiene Verification (`#guard_msgs in #print axioms`) -/

/-- info: 'TabulaRasa.Discovered.RightWard.discovered_01' depends on axioms: [op, right_ward, α] -/
#guard_msgs in
#print axioms discovered_01

/-- info: 'TabulaRasa.Discovered.RightWard.discovered_02' depends on axioms: [op, right_ward, α] -/
#guard_msgs in
#print axioms discovered_02

/-- info: 'TabulaRasa.Discovered.RightWard.discovered_03' depends on axioms: [op, right_ward, α] -/
#guard_msgs in
#print axioms discovered_03

/-- info: 'TabulaRasa.Discovered.RightWard.discovered_04' depends on axioms: [op, right_ward, α] -/
#guard_msgs in
#print axioms discovered_04

/-- info: 'TabulaRasa.Discovered.RightWard.discovered_05' depends on axioms: [op, right_ward, α] -/
#guard_msgs in
#print axioms discovered_05

/-- info: 'TabulaRasa.Discovered.RightWard.discovered_06' depends on axioms: [op, right_ward, α] -/
#guard_msgs in
#print axioms discovered_06

end TabulaRasa.Discovered.RightWard

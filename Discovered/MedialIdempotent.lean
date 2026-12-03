import TabulaRasa.MedialIdempotent

open TabulaRasa.MedialIdempotent

/-!
# TabulaRasa — Discovered Equational Theorems (`TabulaRasa.MedialIdempotent`)

Auto-synthesized via KBO unfailing completion + two-tier incremental filter.
- Completion status               : bounded
- Completion steps                : 500
- Superposition attempts          : 40656
- Canonical theorems pooled       : 255
- Shortest-proof overwrites       : 41
- Active inter-reduced rules      : 58
- Rewrite-tier lemmas             : 73
- Rejected (subsumed / congr)     : 145
- Rejected (≤2-step / NF)         : 101
- Rejected (KBO simp)             : 0
- Independent novel theorems      : 7
- Emitted top theorems            : 7
-/

namespace TabulaRasa.Discovered.MedialIdempotent

/-- Rank #1 | score = 2.179 (utility = 1020, proof_steps = 3, ast_size = 10, axioms = [idem, medial, op, α]) -/
theorem discovered_01 : ∀ x y : α, op (op x y) x = op x (op y x) :=
  fun x y =>
    let h := congrArg (op (op x y)) (Eq.symm (idem x))
    let h := h.trans (Eq.symm (medial x x y x))
    let h := h.trans (congrFun (congrArg op (idem x)) (op y x))
    h

/-- Rank #2 | score = 0.957 (utility = 423, proof_steps = 6, ast_size = 20, axioms = [idem, medial, op, α]) -/
theorem discovered_02 : ∀ x y z w u : α, op (op x (op y z)) (op (op z w) u) = op (op x z) (op (op y w) u) :=
  fun x y z w u =>
    let h := congrFun (congrArg op (congrFun (congrArg op (Eq.symm (idem x))) (op y z))) (op (op z w) u)
    let h := h.trans (congrFun (congrArg op (medial x x y z)) (op (op z w) u))
    let h := h.trans (medial (op x y) (op x z) (op z w) u)
    let h := h.trans (congrFun (congrArg op (Eq.symm (medial x z y w))) (op (op x z) u))
    let h := h.trans (Eq.symm (medial (op x z) (op x z) (op y w) u))
    let h := h.trans (congrFun (congrArg op (idem (op x z))) (op (op y w) u))
    h

/-- Rank #3 | score = 0.234 (utility = 3, proof_steps = 14, ast_size = 22, axioms = [idem, medial, op, α]) -/
theorem discovered_03 : ∀ x y z w u : α, op (op x (op y z)) (op w (op u w)) = op (op x (op y u)) (op w (op z w)) :=
  fun x y z w u =>
    let h := congrArg (op (op x (op y z))) (congrFun (congrArg op (Eq.symm (idem w))) (op u w))
    let h := h.trans (congrArg (op (op x (op y z))) (medial w w u w))
    let h := h.trans (congrArg (op (op x (op y z))) (congrArg (op (op w u)) (idem w)))
    let h := h.trans (medial x (op y z) (op w u) w)
    let h := h.trans (congrFun (congrArg op (congrFun (congrArg op (Eq.symm (idem x))) (op w u))) (op (op y z) w))
    let h := h.trans (congrFun (congrArg op (medial x x w u)) (op (op y z) w))
    let h := h.trans (congrArg (op (op (op x w) (op x u))) (congrArg (op (op y z)) (Eq.symm (idem w))))
    let h := h.trans (congrArg (op (op (op x w) (op x u))) (medial y z w w))
    let h := h.trans (medial (op x w) (op x u) (op y w) (op z w))
    let h := h.trans (congrFun (congrArg op (Eq.symm (medial x y w w))) (op (op x u) (op z w)))
    let h := h.trans (congrFun (congrArg op (congrArg (op (op x y)) (idem w))) (op (op x u) (op z w)))
    let h := h.trans (Eq.symm (medial (op x y) (op x u) w (op z w)))
    let h := h.trans (congrFun (congrArg op (Eq.symm (medial x x y u))) (op w (op z w)))
    let h := h.trans (congrFun (congrArg op (congrFun (congrArg op (idem x)) (op y u))) (op w (op z w)))
    h

/-- Rank #4 | score = 0.140 (utility = 1, proof_steps = 10, ast_size = 22, axioms = [idem, medial, op, α]) -/
theorem discovered_04 : ∀ x y z w u : α, op (op x (op y z)) (op (op w x) u) = op (op x (op y x)) (op (op w z) u) :=
  fun x y z w u =>
    let h := Eq.symm (medial x (op w x) (op y z) u)
    let h := h.trans (congrFun (congrArg op (congrFun (congrArg op (Eq.symm (idem x))) (op w x))) (op (op y z) u))
    let h := h.trans (congrFun (congrArg op (medial x x w x)) (op (op y z) u))
    let h := h.trans (congrFun (congrArg op (congrArg (op (op x w)) (idem x))) (op (op y z) u))
    let h := h.trans (medial (op x w) x (op y z) u)
    let h := h.trans (congrFun (congrArg op (Eq.symm (medial x y w z))) (op x u))
    let h := h.trans (Eq.symm (medial (op x y) x (op w z) u))
    let h := h.trans (congrFun (congrArg op (congrArg (op (op x y)) (Eq.symm (idem x)))) (op (op w z) u))
    let h := h.trans (congrFun (congrArg op (Eq.symm (medial x x y x))) (op (op w z) u))
    let h := h.trans (congrFun (congrArg op (congrFun (congrArg op (idem x)) (op y x))) (op (op w z) u))
    h

/-- Rank #5 | score = 0.140 (utility = 1, proof_steps = 11, ast_size = 22, axioms = [idem, medial, op, α]) -/
theorem discovered_05 : ∀ x y z w u : α, op (op (op x y) z) (op (op w u) u) = op (op (op x w) z) (op (op y u) u) :=
  fun x y z w u =>
    let h := congrFun (congrArg op (congrArg (op (op x y)) (Eq.symm (idem z)))) (op (op w u) u)
    let h := h.trans (congrFun (congrArg op (medial x y z z)) (op (op w u) u))
    let h := h.trans (medial (op x z) (op y z) (op w u) u)
    let h := h.trans (congrArg (op (op (op x z) (op w u))) (congrArg (op (op y z)) (Eq.symm (idem u))))
    let h := h.trans (congrArg (op (op (op x z) (op w u))) (medial y z u u))
    let h := h.trans (medial (op x z) (op w u) (op y u) (op z u))
    let h := h.trans (congrArg (op (op (op x z) (op y u))) (Eq.symm (medial w z u u)))
    let h := h.trans (congrArg (op (op (op x z) (op y u))) (congrArg (op (op w z)) (idem u)))
    let h := h.trans (Eq.symm (medial (op x z) (op w z) (op y u) u))
    let h := h.trans (congrFun (congrArg op (Eq.symm (medial x w z z))) (op (op y u) u))
    let h := h.trans (congrFun (congrArg op (congrArg (op (op x w)) (idem z))) (op (op y u) u))
    h

/-- Rank #6 | score = 0.063 (utility = 0, proof_steps = 7, ast_size = 16, axioms = [idem, medial, op, α]) -/
theorem discovered_06 : ∀ x y z : α, op (op x (op y x)) (op (op x y) z) = op x (op y z) :=
  fun x y z =>
    let h := congrFun (congrArg op (congrFun (congrArg op (Eq.symm (idem x))) (op y x))) (op (op x y) z)
    let h := h.trans (congrFun (congrArg op (medial x x y x)) (op (op x y) z))
    let h := h.trans (congrFun (congrArg op (congrArg (op (op x y)) (idem x))) (op (op x y) z))
    let h := h.trans (Eq.symm (medial (op x y) (op x y) x z))
    let h := h.trans (congrFun (congrArg op (idem (op x y))) (op x z))
    let h := h.trans (Eq.symm (medial x x y z))
    let h := h.trans (congrFun (congrArg op (idem x)) (op y z))
    h

/-- Rank #7 | score = 0.045 (utility = 0, proof_steps = 15, ast_size = 22, axioms = [idem, medial, op, α]) -/
theorem discovered_07 : ∀ x y z w u : α, op (op x (op y z)) (op (op w u) x) = op (op x (op w z)) (op (op y u) x) :=
  fun x y z w u =>
    let h := congrArg (op (op x (op y z))) (congrArg (op (op w u)) (Eq.symm (idem x)))
    let h := h.trans (congrArg (op (op x (op y z))) (medial w u x x))
    let h := h.trans (medial x (op y z) (op w x) (op u x))
    let h := h.trans (congrFun (congrArg op (congrFun (congrArg op (Eq.symm (idem x))) (op w x))) (op (op y z) (op u x)))
    let h := h.trans (congrFun (congrArg op (medial x x w x)) (op (op y z) (op u x)))
    let h := h.trans (congrFun (congrArg op (congrArg (op (op x w)) (idem x))) (op (op y z) (op u x)))
    let h := h.trans (medial (op x w) x (op y z) (op u x))
    let h := h.trans (congrFun (congrArg op (medial x w y z)) (op x (op u x)))
    let h := h.trans (Eq.symm (medial (op x y) x (op w z) (op u x)))
    let h := h.trans (congrFun (congrArg op (congrArg (op (op x y)) (Eq.symm (idem x)))) (op (op w z) (op u x)))
    let h := h.trans (congrFun (congrArg op (Eq.symm (medial x x y x))) (op (op w z) (op u x)))
    let h := h.trans (congrFun (congrArg op (congrFun (congrArg op (idem x)) (op y x))) (op (op w z) (op u x)))
    let h := h.trans (medial x (op y x) (op w z) (op u x))
    let h := h.trans (congrArg (op (op x (op w z))) (Eq.symm (medial y u x x)))
    let h := h.trans (congrArg (op (op x (op w z))) (congrArg (op (op y u)) (idem x)))
    h

/-! ### Compile-Time Axiom Hygiene Verification (`#guard_msgs in #print axioms`) -/

/-- info: 'TabulaRasa.Discovered.MedialIdempotent.discovered_01' depends on axioms: [idem, medial, op, α] -/
#guard_msgs in
#print axioms discovered_01

/-- info: 'TabulaRasa.Discovered.MedialIdempotent.discovered_02' depends on axioms: [idem, medial, op, α] -/
#guard_msgs in
#print axioms discovered_02

/-- info: 'TabulaRasa.Discovered.MedialIdempotent.discovered_03' depends on axioms: [idem, medial, op, α] -/
#guard_msgs in
#print axioms discovered_03

/-- info: 'TabulaRasa.Discovered.MedialIdempotent.discovered_04' depends on axioms: [idem, medial, op, α] -/
#guard_msgs in
#print axioms discovered_04

/-- info: 'TabulaRasa.Discovered.MedialIdempotent.discovered_05' depends on axioms: [idem, medial, op, α] -/
#guard_msgs in
#print axioms discovered_05

/-- info: 'TabulaRasa.Discovered.MedialIdempotent.discovered_06' depends on axioms: [idem, medial, op, α] -/
#guard_msgs in
#print axioms discovered_06

/-- info: 'TabulaRasa.Discovered.MedialIdempotent.discovered_07' depends on axioms: [idem, medial, op, α] -/
#guard_msgs in
#print axioms discovered_07

end TabulaRasa.Discovered.MedialIdempotent

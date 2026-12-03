import TabulaRasa.Axioms

open TabulaRasa.Sandbox

/-!
# TabulaRasa — Discovered Equational Theorems (`TabulaRasa.Sandbox`)

Auto-synthesized via KBO unfailing completion + two-tier incremental filter.
- Completion status               : bounded
- Completion steps                : 484
- Superposition attempts          : 49702
- Canonical theorems pooled       : 163
- Shortest-proof overwrites       : 59
- Active inter-reduced rules      : 71
- Rewrite-tier lemmas             : 83
- Rejected (subsumed / congr)     : 46
- Rejected (≤2-step / NF)         : 111
- Rejected (KBO simp)             : 0
- Independent novel theorems      : 4
- Emitted top theorems            : 4
-/

namespace TabulaRasa.Discovered.Sandbox

/-- Rank #1 | score = 2.831 (utility = 1360, proof_steps = 3, ast_size = 8, axioms = [left_distrib, left_invol, op, α]) -/
theorem discovered_01 : ∀ x y : α, op (op x x) y = op x y :=
  fun x y =>
    let h := congrArg (op (op x x)) (Eq.symm (left_invol x y))
    let h := h.trans (Eq.symm (left_distrib x x (op x y)))
    let h := h.trans (left_invol x (op x y))
    h

/-- Rank #2 | score = 1.027 (utility = 338, proof_steps = 6, ast_size = 18, axioms = [left_distrib, left_invol, op, α]) -/
theorem discovered_02 : ∀ x y z : α, op (op x y) (op (op y x) z) = op y (op (op (op y x) x) z) :=
  fun x y z =>
    let h := congrArg (op (op x y)) (Eq.symm (left_invol x (op (op y x) z)))
    let h := h.trans (Eq.symm (left_distrib x y (op x (op (op y x) z))))
    let h := h.trans (congrFun (congrArg op (Eq.symm (left_invol y x))) (op y (op x (op (op y x) z))))
    let h := h.trans (Eq.symm (left_distrib y (op y x) (op x (op (op y x) z))))
    let h := h.trans (congrArg (op y) (left_distrib (op y x) x (op (op y x) z)))
    let h := h.trans (congrArg (op y) (congrArg (op (op (op y x) x)) (left_invol (op y x) z)))
    h

/-- Rank #3 | score = 0.171 (utility = 1, proof_steps = 9, ast_size = 18, axioms = [left_distrib, left_invol, op, α]) -/
theorem discovered_03 : ∀ x y z : α, op x (op y (op (op x (op y x)) z)) = op (op (op x y) y) z :=
  fun x y z =>
    let h := left_distrib x y (op (op x (op y x)) z)
    let h := h.trans (congrArg (op (op x y)) (left_distrib x (op x (op y x)) z))
    let h := h.trans (congrArg (op (op x y)) (congrFun (congrArg op (left_invol x (op y x))) (op x z)))
    let h := h.trans (congrArg (op (op x y)) (congrArg (op (op y x)) (Eq.symm (left_invol y (op x z)))))
    let h := h.trans (congrArg (op (op x y)) (Eq.symm (left_distrib y x (op y (op x z)))))
    let h := h.trans (congrArg (op (op x y)) (congrArg (op y) (left_distrib x y (op x z))))
    let h := h.trans (congrArg (op (op x y)) (congrArg (op y) (congrArg (op (op x y)) (left_invol x z))))
    let h := h.trans (left_distrib (op x y) y (op (op x y) z))
    let h := h.trans (congrArg (op (op (op x y) y)) (left_invol (op x y) z))
    h

/-- Rank #4 | score = 0.140 (utility = 1, proof_steps = 38, ast_size = 22, axioms = [left_distrib, left_invol, op, α]) -/
theorem discovered_04 : ∀ x y z : α, op x (op y (op (op (op (op x y) y) x) z)) = op (op (op (op x y) y) y) z :=
  fun x y z =>
    let h := left_distrib x y (op (op (op (op x y) y) x) z)
    let h := h.trans (congrArg (op (op x y)) (congrArg (op x) (congrFun (congrArg op (congrArg (op (op (op x y) y)) (Eq.symm (left_invol (op x y) x)))) z)))
    let h := h.trans (congrArg (op (op x y)) (congrArg (op x) (congrFun (congrArg op (Eq.symm (left_distrib (op x y) y (op (op x y) x)))) z)))
    let h := h.trans (congrArg (op (op x y)) (congrArg (op x) (congrFun (congrArg op (congrArg (op (op x y)) (Eq.symm (left_invol x (op y (op (op x y) x)))))) z)))
    let h := h.trans (congrArg (op (op x y)) (congrArg (op x) (congrFun (congrArg op (Eq.symm (left_distrib x y (op x (op y (op (op x y) x)))))) z)))
    let h := h.trans (congrArg (op (op x y)) (congrArg (op x) (congrFun (congrArg op (congrArg (op x) (left_distrib y x (op y (op (op x y) x))))) z)))
    let h := h.trans (congrArg (op (op x y)) (congrArg (op x) (congrFun (congrArg op (congrArg (op x) (congrArg (op (op y x)) (left_invol y (op (op x y) x))))) z)))
    let h := h.trans (congrArg (op (op x y)) (congrArg (op x) (congrFun (congrArg op (left_distrib x (op y x) (op (op x y) x))) z)))
    let h := h.trans (congrArg (op (op x y)) (congrArg (op x) (congrFun (congrArg op (congrArg (op (op x (op y x))) (left_distrib x (op x y) x))) z)))
    let h := h.trans (congrArg (op (op x y)) (congrArg (op x) (congrFun (congrArg op (congrArg (op (op x (op y x))) (congrFun (congrArg op (left_invol x y)) (op x x)))) z)))
    let h := h.trans (congrArg (op (op x y)) (congrArg (op x) (congrFun (congrArg op (congrArg (op (op x (op y x))) (left_distrib y x x))) z)))
    let h := h.trans (congrArg (op (op x y)) (congrArg (op x) (congrFun (congrArg op (left_distrib (op x (op y x)) (op y x) (op y x))) z)))
    let h := h.trans (congrArg (op (op x y)) (congrArg (op x) (congrArg (op (op (op (op x (op y x)) (op y x)) (op (op x (op y x)) (op y x)))) (Eq.symm (left_invol (op (op x (op y x)) (op y x)) z)))))
    let h := h.trans (congrArg (op (op x y)) (congrArg (op x) (Eq.symm (left_distrib (op (op x (op y x)) (op y x)) (op (op x (op y x)) (op y x)) (op (op (op x (op y x)) (op y x)) z)))))
    let h := h.trans (congrArg (op (op x y)) (congrArg (op x) (left_invol (op (op x (op y x)) (op y x)) (op (op (op x (op y x)) (op y x)) z))))
    let h := h.trans (congrArg (op (op x y)) (congrArg (op x) (congrArg (op (op (op x (op y x)) (op y x))) (Eq.symm (left_invol (op x (op y x)) z)))))
    let h := h.trans (congrArg (op (op x y)) (congrArg (op x) (Eq.symm (left_distrib (op x (op y x)) (op y x) (op (op x (op y x)) z)))))
    let h := h.trans (congrArg (op (op x y)) (left_distrib x (op x (op y x)) (op (op y x) (op (op x (op y x)) z))))
    let h := h.trans (congrArg (op (op x y)) (congrFun (congrArg op (left_invol x (op y x))) (op x (op (op y x) (op (op x (op y x)) z)))))
    let h := h.trans (congrArg (op (op x y)) (congrArg (op (op y x)) (Eq.symm (left_invol y (op x (op (op y x) (op (op x (op y x)) z)))))))
    let h := h.trans (congrArg (op (op x y)) (Eq.symm (left_distrib y x (op y (op x (op (op y x) (op (op x (op y x)) z)))))))
    let h := h.trans (congrArg (op (op x y)) (congrArg (op y) (left_distrib x y (op x (op (op y x) (op (op x (op y x)) z))))))
    let h := h.trans (congrArg (op (op x y)) (congrArg (op y) (congrArg (op (op x y)) (left_invol x (op (op y x) (op (op x (op y x)) z))))))
    let h := h.trans (left_distrib (op x y) y (op (op x y) (op (op y x) (op (op x (op y x)) z))))
    let h := h.trans (congrArg (op (op (op x y) y)) (left_invol (op x y) (op (op y x) (op (op x (op y x)) z))))
    let h := h.trans (congrArg (op (op (op x y) y)) (congrArg (op (op y x)) (Eq.symm (left_invol y (op (op x (op y x)) z)))))
    let h := h.trans (congrArg (op (op (op x y) y)) (Eq.symm (left_distrib y x (op y (op (op x (op y x)) z)))))
    let h := h.trans (congrArg (op (op (op x y) y)) (congrArg (op y) (left_distrib x y (op (op x (op y x)) z))))
    let h := h.trans (congrArg (op (op (op x y) y)) (congrArg (op y) (congrArg (op (op x y)) (left_distrib x (op x (op y x)) z))))
    let h := h.trans (congrArg (op (op (op x y) y)) (congrArg (op y) (congrArg (op (op x y)) (congrFun (congrArg op (left_invol x (op y x))) (op x z)))))
    let h := h.trans (congrArg (op (op (op x y) y)) (congrArg (op y) (congrArg (op (op x y)) (congrArg (op (op y x)) (Eq.symm (left_invol y (op x z)))))))
    let h := h.trans (congrArg (op (op (op x y) y)) (congrArg (op y) (congrArg (op (op x y)) (Eq.symm (left_distrib y x (op y (op x z)))))))
    let h := h.trans (congrArg (op (op (op x y) y)) (congrArg (op y) (congrArg (op (op x y)) (congrArg (op y) (left_distrib x y (op x z))))))
    let h := h.trans (congrArg (op (op (op x y) y)) (congrArg (op y) (congrArg (op (op x y)) (congrArg (op y) (congrArg (op (op x y)) (left_invol x z))))))
    let h := h.trans (congrArg (op (op (op x y) y)) (congrArg (op y) (left_distrib (op x y) y (op (op x y) z))))
    let h := h.trans (congrArg (op (op (op x y) y)) (congrArg (op y) (congrArg (op (op (op x y) y)) (left_invol (op x y) z))))
    let h := h.trans (left_distrib (op (op x y) y) y (op (op (op x y) y) z))
    let h := h.trans (congrArg (op (op (op (op x y) y) y)) (left_invol (op (op x y) y) z))
    h

/-! ### Compile-Time Axiom Hygiene Verification (`#guard_msgs in #print axioms`) -/

/-- info: 'TabulaRasa.Discovered.Sandbox.discovered_01' depends on axioms: [left_distrib, left_invol, op, α] -/
#guard_msgs in
#print axioms discovered_01

/-- info: 'TabulaRasa.Discovered.Sandbox.discovered_02' depends on axioms: [left_distrib, left_invol, op, α] -/
#guard_msgs in
#print axioms discovered_02

/-- info: 'TabulaRasa.Discovered.Sandbox.discovered_03' depends on axioms: [left_distrib, left_invol, op, α] -/
#guard_msgs in
#print axioms discovered_03

/-- info: 'TabulaRasa.Discovered.Sandbox.discovered_04' depends on axioms: [left_distrib, left_invol, op, α] -/
#guard_msgs in
#print axioms discovered_04

end TabulaRasa.Discovered.Sandbox

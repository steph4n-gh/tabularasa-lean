import TabulaRasa.CentralGroupoid

open TabulaRasa.CentralGroupoid

/-!
# TabulaRasa — Discovered Equational Theorems (`TabulaRasa.CentralGroupoid`)

Auto-synthesized via KBO unfailing completion + two-tier incremental filter.
- Completion status               : certified confluent
- Completion steps                : 3
- Superposition attempts          : 36
- Canonical theorems pooled       : 3
- Shortest-proof overwrites       : 0
- Active inter-reduced rules      : 3
- Rewrite-tier lemmas             : 3
- Rejected (subsumed / congr)     : 0
- Rejected (≤2-step / NF)         : 0
- Rejected (KBO simp)             : 0
- Independent novel theorems      : 2
- Emitted top theorems            : 2
-/

namespace TabulaRasa.Discovered.CentralGroupoid

/-- Rank #1 | score = 0.684 (utility = 6, proof_steps = 2, ast_size = 10, axioms = [central, op, α]) -/
theorem discovered_01 : ∀ x y z : α, op x (op (op x y) z) = op x y :=
  fun x y z =>
    let h := congrFun (congrArg op (Eq.symm (central x x y))) (op (op x y) z)
    let h := h.trans (central (op x x) (op x y) z)
    h

/-- Rank #2 | score = 0.684 (utility = 6, proof_steps = 2, ast_size = 10, axioms = [central, op, α]) -/
theorem discovered_02 : ∀ x y z : α, op (op x (op y z)) z = op y z :=
  fun x y z =>
    let h := congrArg (op (op x (op y z))) (Eq.symm (central y z x))
    let h := h.trans (central x (op y z) (op z x))
    h

/-! ### Compile-Time Axiom Hygiene Verification (`#guard_msgs in #print axioms`) -/

/-- info: 'TabulaRasa.Discovered.CentralGroupoid.discovered_01' depends on axioms: [central, op, α] -/
#guard_msgs in
#print axioms discovered_01

/-- info: 'TabulaRasa.Discovered.CentralGroupoid.discovered_02' depends on axioms: [central, op, α] -/
#guard_msgs in
#print axioms discovered_02

end TabulaRasa.Discovered.CentralGroupoid

import TabulaRasa.GaussianSpiral

open TabulaRasa.GaussianSpiral

/-!
# TabulaRasa — Discovered Equational Theorems (`TabulaRasa.GaussianSpiral`)

Auto-synthesized via KBO unfailing completion + two-tier incremental filter.
- Completion status               : certified confluent
- Completion steps                : 2
- Superposition attempts          : 21
- Canonical theorems pooled       : 2
- Shortest-proof overwrites       : 0
- Active inter-reduced rules      : 2
- Rewrite-tier lemmas             : 2
- Rejected (subsumed / congr)     : 0
- Rejected (≤2-step / NF)         : 0
- Rejected (KBO simp)             : 0
- Independent novel theorems      : 1
- Emitted top theorems            : 1
-/

namespace TabulaRasa.Discovered.GaussianSpiral

/-- Rank #1 | score = 0.583 (utility = 4, proof_steps = 2, ast_size = 10, axioms = [op, spiral, α]) -/
theorem discovered_01 : ∀ x y : α, op (op (op x y) x) (op x y) = y :=
  fun x y =>
    let h := congrArg (op (op (op x y) x)) (congrFun (congrArg op (Eq.symm (spiral y x))) y)
    let h := h.trans (spiral (op (op x y) x) y)
    h

/-! ### Compile-Time Axiom Hygiene Verification (`#guard_msgs in #print axioms`) -/

/-- info: 'TabulaRasa.Discovered.GaussianSpiral.discovered_01' depends on axioms: [op, spiral, α] -/
#guard_msgs in
#print axioms discovered_01

end TabulaRasa.Discovered.GaussianSpiral

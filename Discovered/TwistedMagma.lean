import TabulaRasa.TwistedMagma

open TabulaRasa.TwistedMagma

/-!
# TabulaRasa — Discovered Equational Theorems (`TabulaRasa.TwistedMagma`)

Auto-synthesized via KBO unfailing completion + two-tier incremental filter.
- Completion status               : bounded
- Completion steps                : 16
- Superposition attempts          : 1184
- Canonical theorems pooled       : 15
- Shortest-proof overwrites       : 0
- Active inter-reduced rules      : 15
- Rewrite-tier lemmas             : 15
- Rejected (subsumed / congr)     : 0
- Rejected (≤2-step / NF)         : 7
- Rejected (KBO simp)             : 0
- Independent novel theorems      : 7
- Emitted top theorems            : 7
-/

namespace TabulaRasa.Discovered.TwistedMagma

/-- Rank #1 | score = 0.806 (utility = 17, proof_steps = 20, ast_size = 12, axioms = [op, twisted, α]) -/
theorem discovered_01 : ∀ x : α, op x (op x (op x x)) = op x (op x x) :=
  fun x =>
    let h := Eq.symm (twisted (op x x) x x)
    let h := h.trans (Eq.symm (twisted x (op x x) (op x (op x x))))
    let h := h.trans (Eq.symm (twisted (op x (op x x)) x (op (op x x) x)))
    let h := h.trans (congrArg (op (op x (op x x))) (Eq.symm (twisted x (op x (op x (op x x))) (op x x))))
    let h := h.trans (congrArg (op (op x (op x x))) (Eq.symm (twisted (op x x) x (op (op x (op x (op x x))) x))))
    let h := h.trans (congrArg (op (op x (op x x))) (congrArg (op (op x x)) (twisted (op x (op x x)) x x)))
    let h := h.trans (congrArg (op (op x (op x x))) (congrArg (op (op x x)) (congrArg (op x) (Eq.symm (twisted (op x x) x x)))))
    let h := h.trans (congrArg (op (op x (op x x))) (congrArg (op (op x x)) (twisted x x (op (op x (op x x)) x))))
    let h := h.trans (congrArg (op (op x (op x x))) (congrArg (op (op x x)) (twisted x (op x (op x x)) x)))
    let h := h.trans (congrArg (op (op x (op x x))) (twisted (op x x) x (op x x)))
    let h := h.trans (congrArg (op (op x (op x x))) (twisted x x (op x x)))
    let h := h.trans (congrArg (op (op x (op x x))) (twisted x x x))
    let h := h.trans (congrFun (congrArg op (Eq.symm (twisted x x x))) (op x (op x x)))
    let h := h.trans (Eq.symm (twisted (op x x) (op x (op (op x x) x)) x))
    let h := h.trans (Eq.symm (twisted x (op x x) (op (op x (op (op x x) x)) (op x x))))
    let h := h.trans (congrArg (op x) (twisted (op (op x x) x) x (op x x)))
    let h := h.trans (congrArg (op x) (twisted x x (op (op x x) x)))
    let h := h.trans (congrArg (op x) (twisted x (op x x) x))
    let h := h.trans (twisted x x (op x x))
    let h := h.trans (twisted x x x)
    h

/-- Rank #2 | score = 0.359 (utility = 9, proof_steps = 5, ast_size = 22, axioms = [op, twisted, α]) -/
theorem discovered_02 : ∀ x y z : α, op (op x (op y z)) (op y (op x z)) = op y (op x (op (op (op x z) y) z)) :=
  fun x y z =>
    let h := congrFun (congrArg op (Eq.symm (twisted z x y))) (op y (op x z))
    let h := h.trans (Eq.symm (twisted (op x z) (op z (op (op x z) y)) y))
    let h := h.trans (Eq.symm (twisted y (op x z) (op (op z (op (op x z) y)) (op x z))))
    let h := h.trans (congrArg (op y) (twisted (op (op x z) y) z (op x z)))
    let h := h.trans (congrArg (op y) (twisted z x (op (op x z) y)))
    h

/-- Rank #3 | score = 0.324 (utility = 4, proof_steps = 3, ast_size = 18, axioms = [op, twisted, α]) -/
theorem discovered_03 : ∀ x y z : α, op (op x (op y z)) (op z y) = op z (op x (op y (op y z))) :=
  fun x y z =>
    let h := Eq.symm (twisted y (op x (op y z)) z)
    let h := h.trans (Eq.symm (twisted z y (op (op x (op y z)) y)))
    let h := h.trans (congrArg (op z) (twisted (op y z) x y))
    h

/-- Rank #4 | score = 0.234 (utility = 3, proof_steps = 32, ast_size = 22, axioms = [op, twisted, α]) -/
theorem discovered_04 : ∀ x : α, op (op (op x x) x) (op x (op x x)) = op (op x x) (op (op (op x x) x) x) :=
  fun x =>
    let h := congrArg (op (op (op x x) x)) (Eq.symm (twisted x x x))
    let h := h.trans (congrArg (op (op (op x x) x)) (Eq.symm (twisted x x (op x x))))
    let h := h.trans (congrArg (op (op (op x x) x)) (Eq.symm (twisted (op x x) x (op x x))))
    let h := h.trans (congrArg (op (op (op x x) x)) (congrArg (op (op x x)) (Eq.symm (twisted x (op x (op x x)) x))))
    let h := h.trans (congrArg (op (op (op x x) x)) (congrArg (op (op x x)) (Eq.symm (twisted x x (op (op x (op x x)) x)))))
    let h := h.trans (congrArg (op (op (op x x) x)) (congrArg (op (op x x)) (congrArg (op x) (twisted (op x x) x x))))
    let h := h.trans (congrArg (op (op (op x x) x)) (congrArg (op (op x x)) (Eq.symm (twisted (op x (op x x)) x x))))
    let h := h.trans (congrArg (op (op (op x x) x)) (twisted (op x x) x (op (op x (op x (op x x))) x)))
    let h := h.trans (congrArg (op (op (op x x) x)) (congrArg (op x) (congrFun (congrArg op (congrFun (congrArg op (Eq.symm (twisted (op x x) x x))) x)) (op x x))))
    let h := h.trans (congrArg (op (op (op x x) x)) (congrArg (op x) (congrFun (congrArg op (congrFun (congrArg op (Eq.symm (twisted x (op x x) (op x (op x x))))) x)) (op x x))))
    let h := h.trans (congrArg (op (op (op x x) x)) (congrArg (op x) (congrFun (congrArg op (congrFun (congrArg op (Eq.symm (twisted (op x (op x x)) x (op (op x x) x)))) x)) (op x x))))
    let h := h.trans (congrArg (op (op (op x x) x)) (congrArg (op x) (congrFun (congrArg op (congrFun (congrArg op (congrArg (op (op x (op x x))) (Eq.symm (twisted x (op x (op x (op x x))) (op x x))))) x)) (op x x))))
    let h := h.trans (congrArg (op (op (op x x) x)) (congrArg (op x) (congrFun (congrArg op (congrFun (congrArg op (congrArg (op (op x (op x x))) (Eq.symm (twisted (op x x) x (op (op x (op x (op x x))) x))))) x)) (op x x))))
    let h := h.trans (congrArg (op (op (op x x) x)) (congrArg (op x) (congrFun (congrArg op (congrFun (congrArg op (congrArg (op (op x (op x x))) (congrArg (op (op x x)) (twisted (op x (op x x)) x x)))) x)) (op x x))))
    let h := h.trans (congrArg (op (op (op x x) x)) (congrArg (op x) (congrFun (congrArg op (congrFun (congrArg op (congrArg (op (op x (op x x))) (congrArg (op (op x x)) (congrArg (op x) (Eq.symm (twisted (op x x) x x)))))) x)) (op x x))))
    let h := h.trans (congrArg (op (op (op x x) x)) (congrArg (op x) (congrFun (congrArg op (congrFun (congrArg op (congrArg (op (op x (op x x))) (congrArg (op (op x x)) (twisted x x (op (op x (op x x)) x))))) x)) (op x x))))
    let h := h.trans (congrArg (op (op (op x x) x)) (congrArg (op x) (congrFun (congrArg op (congrFun (congrArg op (congrArg (op (op x (op x x))) (congrArg (op (op x x)) (twisted x (op x (op x x)) x)))) x)) (op x x))))
    let h := h.trans (congrArg (op (op (op x x) x)) (congrArg (op x) (congrFun (congrArg op (congrFun (congrArg op (congrArg (op (op x (op x x))) (twisted (op x x) x (op x x)))) x)) (op x x))))
    let h := h.trans (congrArg (op (op (op x x) x)) (congrArg (op x) (congrFun (congrArg op (congrFun (congrArg op (congrArg (op (op x (op x x))) (twisted x x (op x x)))) x)) (op x x))))
    let h := h.trans (congrArg (op (op (op x x) x)) (congrArg (op x) (congrFun (congrArg op (congrFun (congrArg op (congrArg (op (op x (op x x))) (twisted x x x))) x)) (op x x))))
    let h := h.trans (congrArg (op (op (op x x) x)) (congrArg (op x) (congrFun (congrArg op (congrFun (congrArg op (congrFun (congrArg op (Eq.symm (twisted x x x))) (op x (op x x)))) x)) (op x x))))
    let h := h.trans (congrArg (op (op (op x x) x)) (congrArg (op x) (congrFun (congrArg op (congrFun (congrArg op (Eq.symm (twisted (op x x) (op x (op (op x x) x)) x))) x)) (op x x))))
    let h := h.trans (congrArg (op (op (op x x) x)) (congrArg (op x) (congrFun (congrArg op (congrFun (congrArg op (Eq.symm (twisted x (op x x) (op (op x (op (op x x) x)) (op x x))))) x)) (op x x))))
    let h := h.trans (congrArg (op (op (op x x) x)) (congrArg (op x) (congrFun (congrArg op (congrFun (congrArg op (congrArg (op x) (twisted (op (op x x) x) x (op x x)))) x)) (op x x))))
    let h := h.trans (congrArg (op (op (op x x) x)) (congrArg (op x) (congrFun (congrArg op (congrFun (congrArg op (congrArg (op x) (twisted x x (op (op x x) x)))) x)) (op x x))))
    let h := h.trans (congrArg (op (op (op x x) x)) (congrArg (op x) (congrFun (congrArg op (congrFun (congrArg op (congrArg (op x) (twisted x (op x x) x))) x)) (op x x))))
    let h := h.trans (congrArg (op (op (op x x) x)) (congrArg (op x) (congrFun (congrArg op (congrFun (congrArg op (twisted x x (op x x))) x)) (op x x))))
    let h := h.trans (congrArg (op (op (op x x) x)) (congrArg (op x) (congrFun (congrArg op (congrFun (congrArg op (twisted x x x)) x)) (op x x))))
    let h := h.trans (congrArg (op (op (op x x) x)) (twisted x (op x (op x x)) (op x x)))
    let h := h.trans (congrArg (op (op (op x x) x)) (congrFun (congrArg op (Eq.symm (twisted x x x))) (op (op x x) x)))
    let h := h.trans (twisted (op (op x x) x) x (op (op x x) x))
    let h := h.trans (twisted x (op x x) (op (op x x) x))
    h

/-- Rank #5 | score = 0.192 (utility = 1, proof_steps = 34, ast_size = 16, axioms = [op, twisted, α]) -/
theorem discovered_05 : ∀ x : α, op x (op (op x (op x x)) x) = op (op x x) (op x x) :=
  fun x =>
    let h := congrArg (op x) (congrFun (congrArg op (Eq.symm (twisted x x x))) x)
    let h := h.trans (congrArg (op x) (congrFun (congrArg op (Eq.symm (twisted x x (op x x)))) x))
    let h := h.trans (congrArg (op x) (congrFun (congrArg op (Eq.symm (twisted (op x x) x (op x x)))) x))
    let h := h.trans (congrArg (op x) (congrFun (congrArg op (congrArg (op (op x x)) (Eq.symm (twisted x (op x (op x x)) x)))) x))
    let h := h.trans (congrArg (op x) (congrFun (congrArg op (congrArg (op (op x x)) (Eq.symm (twisted x x (op (op x (op x x)) x))))) x))
    let h := h.trans (congrArg (op x) (congrFun (congrArg op (congrArg (op (op x x)) (congrArg (op x) (twisted (op x x) x x)))) x))
    let h := h.trans (congrArg (op x) (congrFun (congrArg op (congrArg (op (op x x)) (Eq.symm (twisted (op x (op x x)) x x)))) x))
    let h := h.trans (congrArg (op x) (congrFun (congrArg op (twisted (op x x) x (op (op x (op x (op x x))) x))) x))
    let h := h.trans (congrArg (op x) (congrFun (congrArg op (congrArg (op x) (congrFun (congrArg op (congrFun (congrArg op (Eq.symm (twisted (op x x) x x))) x)) (op x x)))) x))
    let h := h.trans (congrArg (op x) (congrFun (congrArg op (congrArg (op x) (congrFun (congrArg op (congrFun (congrArg op (Eq.symm (twisted x (op x x) (op x (op x x))))) x)) (op x x)))) x))
    let h := h.trans (congrArg (op x) (congrFun (congrArg op (congrArg (op x) (congrFun (congrArg op (congrFun (congrArg op (Eq.symm (twisted (op x (op x x)) x (op (op x x) x)))) x)) (op x x)))) x))
    let h := h.trans (congrArg (op x) (congrFun (congrArg op (congrArg (op x) (congrFun (congrArg op (congrFun (congrArg op (congrArg (op (op x (op x x))) (Eq.symm (twisted x (op x (op x (op x x))) (op x x))))) x)) (op x x)))) x))
    let h := h.trans (congrArg (op x) (congrFun (congrArg op (congrArg (op x) (congrFun (congrArg op (congrFun (congrArg op (congrArg (op (op x (op x x))) (Eq.symm (twisted (op x x) x (op (op x (op x (op x x))) x))))) x)) (op x x)))) x))
    let h := h.trans (congrArg (op x) (congrFun (congrArg op (congrArg (op x) (congrFun (congrArg op (congrFun (congrArg op (congrArg (op (op x (op x x))) (congrArg (op (op x x)) (twisted (op x (op x x)) x x)))) x)) (op x x)))) x))
    let h := h.trans (congrArg (op x) (congrFun (congrArg op (congrArg (op x) (congrFun (congrArg op (congrFun (congrArg op (congrArg (op (op x (op x x))) (congrArg (op (op x x)) (congrArg (op x) (Eq.symm (twisted (op x x) x x)))))) x)) (op x x)))) x))
    let h := h.trans (congrArg (op x) (congrFun (congrArg op (congrArg (op x) (congrFun (congrArg op (congrFun (congrArg op (congrArg (op (op x (op x x))) (congrArg (op (op x x)) (twisted x x (op (op x (op x x)) x))))) x)) (op x x)))) x))
    let h := h.trans (congrArg (op x) (congrFun (congrArg op (congrArg (op x) (congrFun (congrArg op (congrFun (congrArg op (congrArg (op (op x (op x x))) (congrArg (op (op x x)) (twisted x (op x (op x x)) x)))) x)) (op x x)))) x))
    let h := h.trans (congrArg (op x) (congrFun (congrArg op (congrArg (op x) (congrFun (congrArg op (congrFun (congrArg op (congrArg (op (op x (op x x))) (twisted (op x x) x (op x x)))) x)) (op x x)))) x))
    let h := h.trans (congrArg (op x) (congrFun (congrArg op (congrArg (op x) (congrFun (congrArg op (congrFun (congrArg op (congrArg (op (op x (op x x))) (twisted x x (op x x)))) x)) (op x x)))) x))
    let h := h.trans (congrArg (op x) (congrFun (congrArg op (congrArg (op x) (congrFun (congrArg op (congrFun (congrArg op (congrArg (op (op x (op x x))) (twisted x x x))) x)) (op x x)))) x))
    let h := h.trans (congrArg (op x) (congrFun (congrArg op (congrArg (op x) (congrFun (congrArg op (congrFun (congrArg op (congrFun (congrArg op (Eq.symm (twisted x x x))) (op x (op x x)))) x)) (op x x)))) x))
    let h := h.trans (congrArg (op x) (congrFun (congrArg op (congrArg (op x) (congrFun (congrArg op (congrFun (congrArg op (Eq.symm (twisted (op x x) (op x (op (op x x) x)) x))) x)) (op x x)))) x))
    let h := h.trans (congrArg (op x) (congrFun (congrArg op (congrArg (op x) (congrFun (congrArg op (congrFun (congrArg op (Eq.symm (twisted x (op x x) (op (op x (op (op x x) x)) (op x x))))) x)) (op x x)))) x))
    let h := h.trans (congrArg (op x) (congrFun (congrArg op (congrArg (op x) (congrFun (congrArg op (congrFun (congrArg op (congrArg (op x) (twisted (op (op x x) x) x (op x x)))) x)) (op x x)))) x))
    let h := h.trans (congrArg (op x) (congrFun (congrArg op (congrArg (op x) (congrFun (congrArg op (congrFun (congrArg op (congrArg (op x) (twisted x x (op (op x x) x)))) x)) (op x x)))) x))
    let h := h.trans (congrArg (op x) (congrFun (congrArg op (congrArg (op x) (congrFun (congrArg op (congrFun (congrArg op (congrArg (op x) (twisted x (op x x) x))) x)) (op x x)))) x))
    let h := h.trans (congrArg (op x) (congrFun (congrArg op (congrArg (op x) (congrFun (congrArg op (congrFun (congrArg op (twisted x x (op x x))) x)) (op x x)))) x))
    let h := h.trans (congrArg (op x) (congrFun (congrArg op (congrArg (op x) (congrFun (congrArg op (congrFun (congrArg op (twisted x x x)) x)) (op x x)))) x))
    let h := h.trans (congrArg (op x) (congrFun (congrArg op (twisted x (op x (op x x)) (op x x))) x))
    let h := h.trans (Eq.symm (twisted x x (op (op x (op x x)) (op (op x x) x))))
    let h := h.trans (congrArg (op x) (twisted (op x x) x (op (op x x) x)))
    let h := h.trans (congrArg (op x) (twisted x (op x x) (op x x)))
    let h := h.trans (twisted x x (op (op x x) x))
    let h := h.trans (twisted x (op x x) x)
    h

/-- Rank #6 | score = 0.171 (utility = 1, proof_steps = 31, ast_size = 18, axioms = [op, twisted, α]) -/
theorem discovered_06 : ∀ x : α, op (op x x) (op (op x x) x) = op (op x x) (op x (op x x)) :=
  fun x =>
    let h := Eq.symm (twisted x (op x x) (op x x))
    let h := h.trans (Eq.symm (twisted (op x x) x (op (op x x) x)))
    let h := h.trans (congrArg (op (op x x)) (Eq.symm (twisted x (op x (op x x)) (op x x))))
    let h := h.trans (congrArg (op (op x x)) (congrArg (op x) (congrFun (congrArg op (congrFun (congrArg op (Eq.symm (twisted x x x))) x)) (op x x))))
    let h := h.trans (congrArg (op (op x x)) (congrArg (op x) (congrFun (congrArg op (congrFun (congrArg op (Eq.symm (twisted x x (op x x)))) x)) (op x x))))
    let h := h.trans (congrArg (op (op x x)) (congrArg (op x) (congrFun (congrArg op (congrFun (congrArg op (congrArg (op x) (Eq.symm (twisted x (op x x) x)))) x)) (op x x))))
    let h := h.trans (congrArg (op (op x x)) (congrArg (op x) (congrFun (congrArg op (congrFun (congrArg op (congrArg (op x) (Eq.symm (twisted x x (op (op x x) x))))) x)) (op x x))))
    let h := h.trans (congrArg (op (op x x)) (congrArg (op x) (congrFun (congrArg op (congrFun (congrArg op (congrArg (op x) (Eq.symm (twisted (op (op x x) x) x (op x x))))) x)) (op x x))))
    let h := h.trans (congrArg (op (op x x)) (congrArg (op x) (congrFun (congrArg op (congrFun (congrArg op (twisted x (op x x) (op (op x (op (op x x) x)) (op x x)))) x)) (op x x))))
    let h := h.trans (congrArg (op (op x x)) (congrArg (op x) (congrFun (congrArg op (congrFun (congrArg op (twisted (op x x) (op x (op (op x x) x)) x)) x)) (op x x))))
    let h := h.trans (congrArg (op (op x x)) (congrArg (op x) (congrFun (congrArg op (congrFun (congrArg op (congrFun (congrArg op (twisted x x x)) (op x (op x x)))) x)) (op x x))))
    let h := h.trans (congrArg (op (op x x)) (congrArg (op x) (congrFun (congrArg op (congrFun (congrArg op (congrArg (op (op x (op x x))) (Eq.symm (twisted x x x)))) x)) (op x x))))
    let h := h.trans (congrArg (op (op x x)) (congrArg (op x) (congrFun (congrArg op (congrFun (congrArg op (congrArg (op (op x (op x x))) (Eq.symm (twisted x x (op x x))))) x)) (op x x))))
    let h := h.trans (congrArg (op (op x x)) (congrArg (op x) (congrFun (congrArg op (congrFun (congrArg op (congrArg (op (op x (op x x))) (Eq.symm (twisted (op x x) x (op x x))))) x)) (op x x))))
    let h := h.trans (congrArg (op (op x x)) (congrArg (op x) (congrFun (congrArg op (congrFun (congrArg op (congrArg (op (op x (op x x))) (congrArg (op (op x x)) (Eq.symm (twisted x (op x (op x x)) x))))) x)) (op x x))))
    let h := h.trans (congrArg (op (op x x)) (congrArg (op x) (congrFun (congrArg op (congrFun (congrArg op (congrArg (op (op x (op x x))) (congrArg (op (op x x)) (Eq.symm (twisted x x (op (op x (op x x)) x)))))) x)) (op x x))))
    let h := h.trans (congrArg (op (op x x)) (congrArg (op x) (congrFun (congrArg op (congrFun (congrArg op (congrArg (op (op x (op x x))) (congrArg (op (op x x)) (congrArg (op x) (twisted (op x x) x x))))) x)) (op x x))))
    let h := h.trans (congrArg (op (op x x)) (congrArg (op x) (congrFun (congrArg op (congrFun (congrArg op (congrArg (op (op x (op x x))) (congrArg (op (op x x)) (Eq.symm (twisted (op x (op x x)) x x))))) x)) (op x x))))
    let h := h.trans (congrArg (op (op x x)) (congrArg (op x) (congrFun (congrArg op (congrFun (congrArg op (congrArg (op (op x (op x x))) (twisted (op x x) x (op (op x (op x (op x x))) x)))) x)) (op x x))))
    let h := h.trans (congrArg (op (op x x)) (congrArg (op x) (congrFun (congrArg op (congrFun (congrArg op (congrArg (op (op x (op x x))) (twisted x (op x (op x (op x x))) (op x x)))) x)) (op x x))))
    let h := h.trans (congrArg (op (op x x)) (congrArg (op x) (congrFun (congrArg op (congrFun (congrArg op (twisted (op x (op x x)) x (op (op x x) x))) x)) (op x x))))
    let h := h.trans (congrArg (op (op x x)) (congrArg (op x) (congrFun (congrArg op (congrFun (congrArg op (twisted x (op x x) (op x (op x x)))) x)) (op x x))))
    let h := h.trans (congrArg (op (op x x)) (congrArg (op x) (congrFun (congrArg op (congrFun (congrArg op (twisted (op x x) x x)) x)) (op x x))))
    let h := h.trans (congrArg (op (op x x)) (Eq.symm (twisted (op x x) x (op (op x (op x (op x x))) x))))
    let h := h.trans (congrArg (op (op x x)) (congrArg (op (op x x)) (twisted (op x (op x x)) x x)))
    let h := h.trans (congrArg (op (op x x)) (congrArg (op (op x x)) (congrArg (op x) (Eq.symm (twisted (op x x) x x)))))
    let h := h.trans (congrArg (op (op x x)) (congrArg (op (op x x)) (twisted x x (op (op x (op x x)) x))))
    let h := h.trans (congrArg (op (op x x)) (congrArg (op (op x x)) (twisted x (op x (op x x)) x)))
    let h := h.trans (congrArg (op (op x x)) (twisted (op x x) x (op x x)))
    let h := h.trans (congrArg (op (op x x)) (twisted x x (op x x)))
    let h := h.trans (congrArg (op (op x x)) (twisted x x x))
    h

/-- Rank #7 | score = 0.063 (utility = 0, proof_steps = 29, ast_size = 16, axioms = [op, twisted, α]) -/
theorem discovered_07 : ∀ x : α, op (op x (op x x)) (op (op x x) x) = op x (op x x) :=
  fun x =>
    let h := Eq.symm (twisted x (op x (op x x)) (op x x))
    let h := h.trans (congrArg (op x) (congrFun (congrArg op (congrFun (congrArg op (Eq.symm (twisted x x x))) x)) (op x x)))
    let h := h.trans (congrArg (op x) (congrFun (congrArg op (congrFun (congrArg op (Eq.symm (twisted x x (op x x)))) x)) (op x x)))
    let h := h.trans (congrArg (op x) (congrFun (congrArg op (congrFun (congrArg op (congrArg (op x) (Eq.symm (twisted x (op x x) x)))) x)) (op x x)))
    let h := h.trans (congrArg (op x) (congrFun (congrArg op (congrFun (congrArg op (congrArg (op x) (Eq.symm (twisted x x (op (op x x) x))))) x)) (op x x)))
    let h := h.trans (congrArg (op x) (congrFun (congrArg op (congrFun (congrArg op (congrArg (op x) (Eq.symm (twisted (op (op x x) x) x (op x x))))) x)) (op x x)))
    let h := h.trans (congrArg (op x) (congrFun (congrArg op (congrFun (congrArg op (twisted x (op x x) (op (op x (op (op x x) x)) (op x x)))) x)) (op x x)))
    let h := h.trans (congrArg (op x) (congrFun (congrArg op (congrFun (congrArg op (twisted (op x x) (op x (op (op x x) x)) x)) x)) (op x x)))
    let h := h.trans (congrArg (op x) (congrFun (congrArg op (congrFun (congrArg op (congrFun (congrArg op (twisted x x x)) (op x (op x x)))) x)) (op x x)))
    let h := h.trans (congrArg (op x) (congrFun (congrArg op (congrFun (congrArg op (congrArg (op (op x (op x x))) (Eq.symm (twisted x x x)))) x)) (op x x)))
    let h := h.trans (congrArg (op x) (congrFun (congrArg op (congrFun (congrArg op (congrArg (op (op x (op x x))) (Eq.symm (twisted x x (op x x))))) x)) (op x x)))
    let h := h.trans (congrArg (op x) (congrFun (congrArg op (congrFun (congrArg op (congrArg (op (op x (op x x))) (Eq.symm (twisted (op x x) x (op x x))))) x)) (op x x)))
    let h := h.trans (congrArg (op x) (congrFun (congrArg op (congrFun (congrArg op (congrArg (op (op x (op x x))) (congrArg (op (op x x)) (Eq.symm (twisted x (op x (op x x)) x))))) x)) (op x x)))
    let h := h.trans (congrArg (op x) (congrFun (congrArg op (congrFun (congrArg op (congrArg (op (op x (op x x))) (congrArg (op (op x x)) (Eq.symm (twisted x x (op (op x (op x x)) x)))))) x)) (op x x)))
    let h := h.trans (congrArg (op x) (congrFun (congrArg op (congrFun (congrArg op (congrArg (op (op x (op x x))) (congrArg (op (op x x)) (congrArg (op x) (twisted (op x x) x x))))) x)) (op x x)))
    let h := h.trans (congrArg (op x) (congrFun (congrArg op (congrFun (congrArg op (congrArg (op (op x (op x x))) (congrArg (op (op x x)) (Eq.symm (twisted (op x (op x x)) x x))))) x)) (op x x)))
    let h := h.trans (congrArg (op x) (congrFun (congrArg op (congrFun (congrArg op (congrArg (op (op x (op x x))) (twisted (op x x) x (op (op x (op x (op x x))) x)))) x)) (op x x)))
    let h := h.trans (congrArg (op x) (congrFun (congrArg op (congrFun (congrArg op (congrArg (op (op x (op x x))) (twisted x (op x (op x (op x x))) (op x x)))) x)) (op x x)))
    let h := h.trans (congrArg (op x) (congrFun (congrArg op (congrFun (congrArg op (twisted (op x (op x x)) x (op (op x x) x))) x)) (op x x)))
    let h := h.trans (congrArg (op x) (congrFun (congrArg op (congrFun (congrArg op (twisted x (op x x) (op x (op x x)))) x)) (op x x)))
    let h := h.trans (congrArg (op x) (congrFun (congrArg op (congrFun (congrArg op (twisted (op x x) x x)) x)) (op x x)))
    let h := h.trans (Eq.symm (twisted (op x x) x (op (op x (op x (op x x))) x)))
    let h := h.trans (congrArg (op (op x x)) (twisted (op x (op x x)) x x))
    let h := h.trans (congrArg (op (op x x)) (congrArg (op x) (Eq.symm (twisted (op x x) x x))))
    let h := h.trans (congrArg (op (op x x)) (twisted x x (op (op x (op x x)) x)))
    let h := h.trans (congrArg (op (op x x)) (twisted x (op x (op x x)) x))
    let h := h.trans (twisted (op x x) x (op x x))
    let h := h.trans (twisted x x (op x x))
    let h := h.trans (twisted x x x)
    h

/-! ### Compile-Time Axiom Hygiene Verification (`#guard_msgs in #print axioms`) -/

/-- info: 'TabulaRasa.Discovered.TwistedMagma.discovered_01' depends on axioms: [op, twisted, α] -/
#guard_msgs in
#print axioms discovered_01

/-- info: 'TabulaRasa.Discovered.TwistedMagma.discovered_02' depends on axioms: [op, twisted, α] -/
#guard_msgs in
#print axioms discovered_02

/-- info: 'TabulaRasa.Discovered.TwistedMagma.discovered_03' depends on axioms: [op, twisted, α] -/
#guard_msgs in
#print axioms discovered_03

/-- info: 'TabulaRasa.Discovered.TwistedMagma.discovered_04' depends on axioms: [op, twisted, α] -/
#guard_msgs in
#print axioms discovered_04

/-- info: 'TabulaRasa.Discovered.TwistedMagma.discovered_05' depends on axioms: [op, twisted, α] -/
#guard_msgs in
#print axioms discovered_05

/-- info: 'TabulaRasa.Discovered.TwistedMagma.discovered_06' depends on axioms: [op, twisted, α] -/
#guard_msgs in
#print axioms discovered_06

/-- info: 'TabulaRasa.Discovered.TwistedMagma.discovered_07' depends on axioms: [op, twisted, α] -/
#guard_msgs in
#print axioms discovered_07

end TabulaRasa.Discovered.TwistedMagma

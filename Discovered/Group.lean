import TabulaRasa.Group

open TabulaRasa.Group

/-!
# TabulaRasa — Discovered Equational Theorems (`TabulaRasa.Group`)

Auto-synthesized via KBO unfailing completion + two-tier incremental filter.
- Completion status               : bounded
- Completion steps                : 40
- Superposition attempts          : 576
- Canonical theorems pooled       : 34
- Shortest-proof overwrites       : 0
- Active inter-reduced rules      : 12
- Rewrite-tier lemmas             : 12
- Rejected (subsumed / congr)     : 0
- Rejected (≤2-step / NF)         : 25
- Rejected (KBO simp)             : 0
- Independent novel theorems      : 6
- Emitted top theorems            : 6
-/

namespace TabulaRasa.Discovered.Group

/-- Rank #1 | score = 3.424 (utility = 21, proof_steps = 8, ast_size = 3, axioms = [e, inv, left_id, left_inv, mul, mul_assoc, α]) -/
theorem discovered_01 : inv e = e :=
  let h := Eq.symm (left_id (inv e))
  let h := h.trans (congrFun (congrArg mul (Eq.symm (left_inv (inv e)))) (inv e))
  let h := h.trans (mul_assoc (inv (inv e)) (inv e) (inv e))
  let h := h.trans (congrArg (mul (inv (inv e))) (congrArg (mul (inv e)) (Eq.symm (left_id (inv e)))))
  let h := h.trans (congrArg (mul (inv (inv e))) (Eq.symm (mul_assoc (inv e) e (inv e))))
  let h := h.trans (congrArg (mul (inv (inv e))) (congrFun (congrArg mul (left_inv e)) (inv e)))
  let h := h.trans (congrArg (mul (inv (inv e))) (left_id (inv e)))
  let h := h.trans (left_inv (inv e))
  h

/-- Rank #2 | score = 2.775 (utility = 28, proof_steps = 14, ast_size = 4, axioms = [e, inv, left_id, left_inv, mul, mul_assoc, α]) -/
theorem discovered_02 : ∀ x : α, inv (inv x) = x :=
  fun x =>
    let h := Eq.symm (left_id (inv (inv x)))
    let h := h.trans (congrFun (congrArg mul (Eq.symm (left_inv (inv (inv (inv x)))))) (inv (inv x)))
    let h := h.trans (mul_assoc (inv (inv (inv (inv x)))) (inv (inv (inv x))) (inv (inv x)))
    let h := h.trans (congrArg (mul (inv (inv (inv (inv x))))) (left_inv (inv (inv x))))
    let h := h.trans (congrArg (mul (inv (inv (inv (inv x))))) (Eq.symm (left_id e)))
    let h := h.trans (congrArg (mul (inv (inv (inv (inv x))))) (congrFun (congrArg mul (Eq.symm (left_inv (inv (inv x))))) e))
    let h := h.trans (congrArg (mul (inv (inv (inv (inv x))))) (mul_assoc (inv (inv (inv x))) (inv (inv x)) e))
    let h := h.trans (congrArg (mul (inv (inv (inv (inv x))))) (congrArg (mul (inv (inv (inv x)))) (congrArg (mul (inv (inv x))) (Eq.symm (left_inv x)))))
    let h := h.trans (congrArg (mul (inv (inv (inv (inv x))))) (congrArg (mul (inv (inv (inv x)))) (Eq.symm (mul_assoc (inv (inv x)) (inv x) x))))
    let h := h.trans (congrArg (mul (inv (inv (inv (inv x))))) (congrArg (mul (inv (inv (inv x)))) (congrFun (congrArg mul (left_inv (inv x))) x)))
    let h := h.trans (congrArg (mul (inv (inv (inv (inv x))))) (congrArg (mul (inv (inv (inv x)))) (left_id x)))
    let h := h.trans (Eq.symm (mul_assoc (inv (inv (inv (inv x)))) (inv (inv (inv x))) x))
    let h := h.trans (congrFun (congrArg mul (left_inv (inv (inv (inv x))))) x)
    let h := h.trans (left_id x)
    h

/-- Rank #3 | score = 2.568 (utility = 21, proof_steps = 18, ast_size = 4, axioms = [e, inv, left_id, left_inv, mul, mul_assoc, α]) -/
theorem discovered_03 : ∀ x : α, mul x e = x :=
  fun x =>
    let h := congrFun (congrArg mul (Eq.symm (left_id x))) e
    let h := h.trans (congrFun (congrArg mul (congrFun (congrArg mul (Eq.symm (left_inv (inv (inv (inv x)))))) x)) e)
    let h := h.trans (congrFun (congrArg mul (mul_assoc (inv (inv (inv (inv x)))) (inv (inv (inv x))) x)) e)
    let h := h.trans (congrFun (congrArg mul (congrArg (mul (inv (inv (inv (inv x))))) (congrArg (mul (inv (inv (inv x)))) (Eq.symm (left_id x))))) e)
    let h := h.trans (congrFun (congrArg mul (congrArg (mul (inv (inv (inv (inv x))))) (congrArg (mul (inv (inv (inv x)))) (congrFun (congrArg mul (Eq.symm (left_inv (inv x)))) x)))) e)
    let h := h.trans (congrFun (congrArg mul (congrArg (mul (inv (inv (inv (inv x))))) (congrArg (mul (inv (inv (inv x)))) (mul_assoc (inv (inv x)) (inv x) x)))) e)
    let h := h.trans (congrFun (congrArg mul (congrArg (mul (inv (inv (inv (inv x))))) (congrArg (mul (inv (inv (inv x)))) (congrArg (mul (inv (inv x))) (left_inv x))))) e)
    let h := h.trans (congrFun (congrArg mul (congrArg (mul (inv (inv (inv (inv x))))) (Eq.symm (mul_assoc (inv (inv (inv x))) (inv (inv x)) e)))) e)
    let h := h.trans (congrFun (congrArg mul (congrArg (mul (inv (inv (inv (inv x))))) (congrFun (congrArg mul (left_inv (inv (inv x)))) e))) e)
    let h := h.trans (congrFun (congrArg mul (congrArg (mul (inv (inv (inv (inv x))))) (left_id e))) e)
    let h := h.trans (congrFun (congrArg mul (congrArg (mul (inv (inv (inv (inv x))))) (Eq.symm (left_inv (inv (inv x)))))) e)
    let h := h.trans (congrFun (congrArg mul (Eq.symm (mul_assoc (inv (inv (inv (inv x)))) (inv (inv (inv x))) (inv (inv x))))) e)
    let h := h.trans (congrFun (congrArg mul (congrFun (congrArg mul (left_inv (inv (inv (inv x))))) (inv (inv x)))) e)
    let h := h.trans (congrFun (congrArg mul (left_id (inv (inv x)))) e)
    let h := h.trans (congrArg (mul (inv (inv x))) (Eq.symm (left_inv x)))
    let h := h.trans (Eq.symm (mul_assoc (inv (inv x)) (inv x) x))
    let h := h.trans (congrFun (congrArg mul (left_inv (inv x))) x)
    let h := h.trans (left_id x)
    h

/-- Rank #4 | score = 1.256 (utility = 30, proof_steps = 40, ast_size = 9, axioms = [e, inv, left_id, left_inv, mul, mul_assoc, α]) -/
theorem discovered_04 : ∀ x y : α, mul (inv x) (inv y) = inv (mul y x) :=
  fun x y =>
    let h := congrFun (congrArg mul (congrArg inv (Eq.symm (left_id x)))) (inv y)
    let h := h.trans (congrFun (congrArg mul (congrArg inv (congrFun (congrArg mul (Eq.symm (left_inv y))) x))) (inv y))
    let h := h.trans (congrFun (congrArg mul (congrArg inv (mul_assoc (inv y) y x))) (inv y))
    let h := h.trans (congrArg (mul (inv (mul (inv y) (mul y x)))) (Eq.symm (left_id (inv y))))
    let h := h.trans (congrArg (mul (inv (mul (inv y) (mul y x)))) (congrFun (congrArg mul (Eq.symm (left_inv (inv (inv y))))) (inv y)))
    let h := h.trans (congrArg (mul (inv (mul (inv y) (mul y x)))) (mul_assoc (inv (inv (inv y))) (inv (inv y)) (inv y)))
    let h := h.trans (congrArg (mul (inv (mul (inv y) (mul y x)))) (congrArg (mul (inv (inv (inv y)))) (left_inv (inv y))))
    let h := h.trans (congrArg (mul (inv (mul (inv y) (mul y x)))) (congrFun (congrArg mul (Eq.symm (left_id (inv (inv (inv y)))))) e))
    let h := h.trans (congrArg (mul (inv (mul (inv y) (mul y x)))) (congrFun (congrArg mul (congrFun (congrArg mul (Eq.symm (left_inv (inv (inv (inv (inv y))))))) (inv (inv (inv y))))) e))
    let h := h.trans (congrArg (mul (inv (mul (inv y) (mul y x)))) (congrFun (congrArg mul (mul_assoc (inv (inv (inv (inv (inv y))))) (inv (inv (inv (inv y)))) (inv (inv (inv y))))) e))
    let h := h.trans (congrArg (mul (inv (mul (inv y) (mul y x)))) (congrFun (congrArg mul (congrArg (mul (inv (inv (inv (inv (inv y)))))) (left_inv (inv (inv (inv y)))))) e))
    let h := h.trans (congrArg (mul (inv (mul (inv y) (mul y x)))) (congrFun (congrArg mul (congrArg (mul (inv (inv (inv (inv (inv y)))))) (Eq.symm (left_id e)))) e))
    let h := h.trans (congrArg (mul (inv (mul (inv y) (mul y x)))) (congrFun (congrArg mul (congrArg (mul (inv (inv (inv (inv (inv y)))))) (congrFun (congrArg mul (Eq.symm (left_inv (inv (inv (inv y)))))) e))) e))
    let h := h.trans (congrArg (mul (inv (mul (inv y) (mul y x)))) (congrFun (congrArg mul (congrArg (mul (inv (inv (inv (inv (inv y)))))) (mul_assoc (inv (inv (inv (inv y)))) (inv (inv (inv y))) e))) e))
    let h := h.trans (congrArg (mul (inv (mul (inv y) (mul y x)))) (congrFun (congrArg mul (congrArg (mul (inv (inv (inv (inv (inv y)))))) (congrArg (mul (inv (inv (inv (inv y))))) (congrArg (mul (inv (inv (inv y)))) (Eq.symm (left_inv (inv y))))))) e))
    let h := h.trans (congrArg (mul (inv (mul (inv y) (mul y x)))) (congrFun (congrArg mul (congrArg (mul (inv (inv (inv (inv (inv y)))))) (congrArg (mul (inv (inv (inv (inv y))))) (Eq.symm (mul_assoc (inv (inv (inv y))) (inv (inv y)) (inv y)))))) e))
    let h := h.trans (congrArg (mul (inv (mul (inv y) (mul y x)))) (congrFun (congrArg mul (congrArg (mul (inv (inv (inv (inv (inv y)))))) (congrArg (mul (inv (inv (inv (inv y))))) (congrFun (congrArg mul (left_inv (inv (inv y)))) (inv y))))) e))
    let h := h.trans (congrArg (mul (inv (mul (inv y) (mul y x)))) (congrFun (congrArg mul (congrArg (mul (inv (inv (inv (inv (inv y)))))) (congrArg (mul (inv (inv (inv (inv y))))) (left_id (inv y))))) e))
    let h := h.trans (congrArg (mul (inv (mul (inv y) (mul y x)))) (congrFun (congrArg mul (Eq.symm (mul_assoc (inv (inv (inv (inv (inv y))))) (inv (inv (inv (inv y)))) (inv y)))) e))
    let h := h.trans (congrArg (mul (inv (mul (inv y) (mul y x)))) (congrFun (congrArg mul (congrFun (congrArg mul (left_inv (inv (inv (inv (inv y)))))) (inv y))) e))
    let h := h.trans (congrArg (mul (inv (mul (inv y) (mul y x)))) (congrFun (congrArg mul (left_id (inv y))) e))
    let h := h.trans (congrArg (mul (inv (mul (inv y) (mul y x)))) (congrArg (mul (inv y)) (Eq.symm (left_inv (inv (mul y x))))))
    let h := h.trans (congrArg (mul (inv (mul (inv y) (mul y x)))) (congrArg (mul (inv y)) (congrFun (congrArg mul (Eq.symm (left_id (inv (inv (mul y x)))))) (inv (mul y x)))))
    let h := h.trans (congrArg (mul (inv (mul (inv y) (mul y x)))) (congrArg (mul (inv y)) (congrFun (congrArg mul (congrFun (congrArg mul (Eq.symm (left_inv (inv (inv (inv (mul y x))))))) (inv (inv (mul y x))))) (inv (mul y x)))))
    let h := h.trans (congrArg (mul (inv (mul (inv y) (mul y x)))) (congrArg (mul (inv y)) (congrFun (congrArg mul (mul_assoc (inv (inv (inv (inv (mul y x))))) (inv (inv (inv (mul y x)))) (inv (inv (mul y x))))) (inv (mul y x)))))
    let h := h.trans (congrArg (mul (inv (mul (inv y) (mul y x)))) (congrArg (mul (inv y)) (congrFun (congrArg mul (congrArg (mul (inv (inv (inv (inv (mul y x)))))) (left_inv (inv (inv (mul y x)))))) (inv (mul y x)))))
    let h := h.trans (congrArg (mul (inv (mul (inv y) (mul y x)))) (congrArg (mul (inv y)) (congrFun (congrArg mul (congrArg (mul (inv (inv (inv (inv (mul y x)))))) (Eq.symm (left_id e)))) (inv (mul y x)))))
    let h := h.trans (congrArg (mul (inv (mul (inv y) (mul y x)))) (congrArg (mul (inv y)) (congrFun (congrArg mul (congrArg (mul (inv (inv (inv (inv (mul y x)))))) (congrFun (congrArg mul (Eq.symm (left_inv (inv (inv (mul y x)))))) e))) (inv (mul y x)))))
    let h := h.trans (congrArg (mul (inv (mul (inv y) (mul y x)))) (congrArg (mul (inv y)) (congrFun (congrArg mul (congrArg (mul (inv (inv (inv (inv (mul y x)))))) (mul_assoc (inv (inv (inv (mul y x)))) (inv (inv (mul y x))) e))) (inv (mul y x)))))
    let h := h.trans (congrArg (mul (inv (mul (inv y) (mul y x)))) (congrArg (mul (inv y)) (congrFun (congrArg mul (congrArg (mul (inv (inv (inv (inv (mul y x)))))) (congrArg (mul (inv (inv (inv (mul y x))))) (congrArg (mul (inv (inv (mul y x)))) (Eq.symm (left_inv (mul y x))))))) (inv (mul y x)))))
    let h := h.trans (congrArg (mul (inv (mul (inv y) (mul y x)))) (congrArg (mul (inv y)) (congrFun (congrArg mul (congrArg (mul (inv (inv (inv (inv (mul y x)))))) (congrArg (mul (inv (inv (inv (mul y x))))) (Eq.symm (mul_assoc (inv (inv (mul y x))) (inv (mul y x)) (mul y x)))))) (inv (mul y x)))))
    let h := h.trans (congrArg (mul (inv (mul (inv y) (mul y x)))) (congrArg (mul (inv y)) (congrFun (congrArg mul (congrArg (mul (inv (inv (inv (inv (mul y x)))))) (congrArg (mul (inv (inv (inv (mul y x))))) (congrFun (congrArg mul (left_inv (inv (mul y x)))) (mul y x))))) (inv (mul y x)))))
    let h := h.trans (congrArg (mul (inv (mul (inv y) (mul y x)))) (congrArg (mul (inv y)) (congrFun (congrArg mul (congrArg (mul (inv (inv (inv (inv (mul y x)))))) (congrArg (mul (inv (inv (inv (mul y x))))) (left_id (mul y x))))) (inv (mul y x)))))
    let h := h.trans (congrArg (mul (inv (mul (inv y) (mul y x)))) (congrArg (mul (inv y)) (congrFun (congrArg mul (Eq.symm (mul_assoc (inv (inv (inv (inv (mul y x))))) (inv (inv (inv (mul y x)))) (mul y x)))) (inv (mul y x)))))
    let h := h.trans (congrArg (mul (inv (mul (inv y) (mul y x)))) (congrArg (mul (inv y)) (congrFun (congrArg mul (congrFun (congrArg mul (left_inv (inv (inv (inv (mul y x)))))) (mul y x))) (inv (mul y x)))))
    let h := h.trans (congrArg (mul (inv (mul (inv y) (mul y x)))) (congrArg (mul (inv y)) (congrFun (congrArg mul (left_id (mul y x))) (inv (mul y x)))))
    let h := h.trans (congrArg (mul (inv (mul (inv y) (mul y x)))) (Eq.symm (mul_assoc (inv y) (mul y x) (inv (mul y x)))))
    let h := h.trans (Eq.symm (mul_assoc (inv (mul (inv y) (mul y x))) (mul (inv y) (mul y x)) (inv (mul y x))))
    let h := h.trans (congrFun (congrArg mul (left_inv (mul (inv y) (mul y x)))) (inv (mul y x)))
    let h := h.trans (left_id (inv (mul y x)))
    h

/-- Rank #5 | score = 1.166 (utility = 4, proof_steps = 15, ast_size = 5, axioms = [e, inv, left_id, left_inv, mul, mul_assoc, α]) -/
theorem discovered_05 : ∀ x : α, mul x (inv x) = e :=
  fun x =>
    let h := congrFun (congrArg mul (Eq.symm (left_id x))) (inv x)
    let h := h.trans (congrFun (congrArg mul (congrFun (congrArg mul (Eq.symm (left_inv (inv (inv (inv x)))))) x)) (inv x))
    let h := h.trans (congrFun (congrArg mul (mul_assoc (inv (inv (inv (inv x)))) (inv (inv (inv x))) x)) (inv x))
    let h := h.trans (congrFun (congrArg mul (congrArg (mul (inv (inv (inv (inv x))))) (congrArg (mul (inv (inv (inv x)))) (Eq.symm (left_id x))))) (inv x))
    let h := h.trans (congrFun (congrArg mul (congrArg (mul (inv (inv (inv (inv x))))) (congrArg (mul (inv (inv (inv x)))) (congrFun (congrArg mul (Eq.symm (left_inv (inv x)))) x)))) (inv x))
    let h := h.trans (congrFun (congrArg mul (congrArg (mul (inv (inv (inv (inv x))))) (congrArg (mul (inv (inv (inv x)))) (mul_assoc (inv (inv x)) (inv x) x)))) (inv x))
    let h := h.trans (congrFun (congrArg mul (congrArg (mul (inv (inv (inv (inv x))))) (congrArg (mul (inv (inv (inv x)))) (congrArg (mul (inv (inv x))) (left_inv x))))) (inv x))
    let h := h.trans (congrFun (congrArg mul (congrArg (mul (inv (inv (inv (inv x))))) (Eq.symm (mul_assoc (inv (inv (inv x))) (inv (inv x)) e)))) (inv x))
    let h := h.trans (congrFun (congrArg mul (congrArg (mul (inv (inv (inv (inv x))))) (congrFun (congrArg mul (left_inv (inv (inv x)))) e))) (inv x))
    let h := h.trans (congrFun (congrArg mul (congrArg (mul (inv (inv (inv (inv x))))) (left_id e))) (inv x))
    let h := h.trans (congrFun (congrArg mul (congrArg (mul (inv (inv (inv (inv x))))) (Eq.symm (left_inv (inv (inv x)))))) (inv x))
    let h := h.trans (congrFun (congrArg mul (Eq.symm (mul_assoc (inv (inv (inv (inv x)))) (inv (inv (inv x))) (inv (inv x))))) (inv x))
    let h := h.trans (congrFun (congrArg mul (congrFun (congrArg mul (left_inv (inv (inv (inv x))))) (inv (inv x)))) (inv x))
    let h := h.trans (congrFun (congrArg mul (left_id (inv (inv x)))) (inv x))
    let h := h.trans (left_inv (inv x))
    h

/-- Rank #6 | score = 0.537 (utility = 2, proof_steps = 37, ast_size = 8, axioms = [e, inv, left_id, left_inv, mul, mul_assoc, α]) -/
theorem discovered_06 : ∀ x y : α, mul (inv (mul x y)) x = inv y :=
  fun x y =>
    let h := congrArg (mul (inv (mul x y))) (Eq.symm (left_id x))
    let h := h.trans (congrArg (mul (inv (mul x y))) (congrFun (congrArg mul (Eq.symm (left_inv (inv x)))) x))
    let h := h.trans (congrArg (mul (inv (mul x y))) (mul_assoc (inv (inv x)) (inv x) x))
    let h := h.trans (congrArg (mul (inv (mul x y))) (congrArg (mul (inv (inv x))) (left_inv x)))
    let h := h.trans (congrArg (mul (inv (mul x y))) (congrFun (congrArg mul (Eq.symm (left_id (inv (inv x))))) e))
    let h := h.trans (congrArg (mul (inv (mul x y))) (congrFun (congrArg mul (congrFun (congrArg mul (Eq.symm (left_inv (inv (inv (inv x)))))) (inv (inv x)))) e))
    let h := h.trans (congrArg (mul (inv (mul x y))) (congrFun (congrArg mul (mul_assoc (inv (inv (inv (inv x)))) (inv (inv (inv x))) (inv (inv x)))) e))
    let h := h.trans (congrArg (mul (inv (mul x y))) (congrFun (congrArg mul (congrArg (mul (inv (inv (inv (inv x))))) (left_inv (inv (inv x))))) e))
    let h := h.trans (congrArg (mul (inv (mul x y))) (congrFun (congrArg mul (congrArg (mul (inv (inv (inv (inv x))))) (Eq.symm (left_id e)))) e))
    let h := h.trans (congrArg (mul (inv (mul x y))) (congrFun (congrArg mul (congrArg (mul (inv (inv (inv (inv x))))) (congrFun (congrArg mul (Eq.symm (left_inv (inv (inv x))))) e))) e))
    let h := h.trans (congrArg (mul (inv (mul x y))) (congrFun (congrArg mul (congrArg (mul (inv (inv (inv (inv x))))) (mul_assoc (inv (inv (inv x))) (inv (inv x)) e))) e))
    let h := h.trans (congrArg (mul (inv (mul x y))) (congrFun (congrArg mul (congrArg (mul (inv (inv (inv (inv x))))) (congrArg (mul (inv (inv (inv x)))) (congrArg (mul (inv (inv x))) (Eq.symm (left_inv x)))))) e))
    let h := h.trans (congrArg (mul (inv (mul x y))) (congrFun (congrArg mul (congrArg (mul (inv (inv (inv (inv x))))) (congrArg (mul (inv (inv (inv x)))) (Eq.symm (mul_assoc (inv (inv x)) (inv x) x))))) e))
    let h := h.trans (congrArg (mul (inv (mul x y))) (congrFun (congrArg mul (congrArg (mul (inv (inv (inv (inv x))))) (congrArg (mul (inv (inv (inv x)))) (congrFun (congrArg mul (left_inv (inv x))) x)))) e))
    let h := h.trans (congrArg (mul (inv (mul x y))) (congrFun (congrArg mul (congrArg (mul (inv (inv (inv (inv x))))) (congrArg (mul (inv (inv (inv x)))) (left_id x)))) e))
    let h := h.trans (congrArg (mul (inv (mul x y))) (congrFun (congrArg mul (Eq.symm (mul_assoc (inv (inv (inv (inv x)))) (inv (inv (inv x))) x))) e))
    let h := h.trans (congrArg (mul (inv (mul x y))) (congrFun (congrArg mul (congrFun (congrArg mul (left_inv (inv (inv (inv x))))) x)) e))
    let h := h.trans (congrArg (mul (inv (mul x y))) (congrFun (congrArg mul (left_id x)) e))
    let h := h.trans (congrArg (mul (inv (mul x y))) (congrArg (mul x) (Eq.symm (left_inv (inv y)))))
    let h := h.trans (congrArg (mul (inv (mul x y))) (congrArg (mul x) (congrFun (congrArg mul (Eq.symm (left_id (inv (inv y))))) (inv y))))
    let h := h.trans (congrArg (mul (inv (mul x y))) (congrArg (mul x) (congrFun (congrArg mul (congrFun (congrArg mul (Eq.symm (left_inv (inv (inv (inv y)))))) (inv (inv y)))) (inv y))))
    let h := h.trans (congrArg (mul (inv (mul x y))) (congrArg (mul x) (congrFun (congrArg mul (mul_assoc (inv (inv (inv (inv y)))) (inv (inv (inv y))) (inv (inv y)))) (inv y))))
    let h := h.trans (congrArg (mul (inv (mul x y))) (congrArg (mul x) (congrFun (congrArg mul (congrArg (mul (inv (inv (inv (inv y))))) (left_inv (inv (inv y))))) (inv y))))
    let h := h.trans (congrArg (mul (inv (mul x y))) (congrArg (mul x) (congrFun (congrArg mul (congrArg (mul (inv (inv (inv (inv y))))) (Eq.symm (left_id e)))) (inv y))))
    let h := h.trans (congrArg (mul (inv (mul x y))) (congrArg (mul x) (congrFun (congrArg mul (congrArg (mul (inv (inv (inv (inv y))))) (congrFun (congrArg mul (Eq.symm (left_inv (inv (inv y))))) e))) (inv y))))
    let h := h.trans (congrArg (mul (inv (mul x y))) (congrArg (mul x) (congrFun (congrArg mul (congrArg (mul (inv (inv (inv (inv y))))) (mul_assoc (inv (inv (inv y))) (inv (inv y)) e))) (inv y))))
    let h := h.trans (congrArg (mul (inv (mul x y))) (congrArg (mul x) (congrFun (congrArg mul (congrArg (mul (inv (inv (inv (inv y))))) (congrArg (mul (inv (inv (inv y)))) (congrArg (mul (inv (inv y))) (Eq.symm (left_inv y)))))) (inv y))))
    let h := h.trans (congrArg (mul (inv (mul x y))) (congrArg (mul x) (congrFun (congrArg mul (congrArg (mul (inv (inv (inv (inv y))))) (congrArg (mul (inv (inv (inv y)))) (Eq.symm (mul_assoc (inv (inv y)) (inv y) y))))) (inv y))))
    let h := h.trans (congrArg (mul (inv (mul x y))) (congrArg (mul x) (congrFun (congrArg mul (congrArg (mul (inv (inv (inv (inv y))))) (congrArg (mul (inv (inv (inv y)))) (congrFun (congrArg mul (left_inv (inv y))) y)))) (inv y))))
    let h := h.trans (congrArg (mul (inv (mul x y))) (congrArg (mul x) (congrFun (congrArg mul (congrArg (mul (inv (inv (inv (inv y))))) (congrArg (mul (inv (inv (inv y)))) (left_id y)))) (inv y))))
    let h := h.trans (congrArg (mul (inv (mul x y))) (congrArg (mul x) (congrFun (congrArg mul (Eq.symm (mul_assoc (inv (inv (inv (inv y)))) (inv (inv (inv y))) y))) (inv y))))
    let h := h.trans (congrArg (mul (inv (mul x y))) (congrArg (mul x) (congrFun (congrArg mul (congrFun (congrArg mul (left_inv (inv (inv (inv y))))) y)) (inv y))))
    let h := h.trans (congrArg (mul (inv (mul x y))) (congrArg (mul x) (congrFun (congrArg mul (left_id y)) (inv y))))
    let h := h.trans (congrArg (mul (inv (mul x y))) (Eq.symm (mul_assoc x y (inv y))))
    let h := h.trans (Eq.symm (mul_assoc (inv (mul x y)) (mul x y) (inv y)))
    let h := h.trans (congrFun (congrArg mul (left_inv (mul x y))) (inv y))
    let h := h.trans (left_id (inv y))
    h

/-! ### Compile-Time Axiom Hygiene Verification (`#guard_msgs in #print axioms`) -/

/-- info: 'TabulaRasa.Discovered.Group.discovered_01' depends on axioms: [e, inv, left_id, left_inv, mul, mul_assoc, α] -/
#guard_msgs in
#print axioms discovered_01

/-- info: 'TabulaRasa.Discovered.Group.discovered_02' depends on axioms: [e, inv, left_id, left_inv, mul, mul_assoc, α] -/
#guard_msgs in
#print axioms discovered_02

/-- info: 'TabulaRasa.Discovered.Group.discovered_03' depends on axioms: [e, inv, left_id, left_inv, mul, mul_assoc, α] -/
#guard_msgs in
#print axioms discovered_03

/-- info: 'TabulaRasa.Discovered.Group.discovered_04' depends on axioms: [e, inv, left_id, left_inv, mul, mul_assoc, α] -/
#guard_msgs in
#print axioms discovered_04

/-- info: 'TabulaRasa.Discovered.Group.discovered_05' depends on axioms: [e, inv, left_id, left_inv, mul, mul_assoc, α] -/
#guard_msgs in
#print axioms discovered_05

/-- info: 'TabulaRasa.Discovered.Group.discovered_06' depends on axioms: [e, inv, left_id, left_inv, mul, mul_assoc, α] -/
#guard_msgs in
#print axioms discovered_06

end TabulaRasa.Discovered.Group

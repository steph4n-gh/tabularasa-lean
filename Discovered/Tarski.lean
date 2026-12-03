import TabulaRasa.Tarski

open TabulaRasa.Tarski

/-!
# TabulaRasa — Discovered Equational Theorems (`TabulaRasa.Tarski`)

Auto-synthesized via KBO unfailing completion + two-tier incremental filter.
- Completion status               : bounded
- Completion steps                : 600
- Superposition attempts          : 10141
- Canonical theorems pooled       : 551
- Shortest-proof overwrites       : 90
- Active inter-reduced rules      : 26
- Rewrite-tier lemmas             : 178
- Rejected (subsumed / congr)     : 149
- Rejected (≤2-step / NF)         : 385
- Rejected (KBO simp)             : 0
- Independent novel theorems      : 16
- Emitted top theorems            : 15
-/

namespace TabulaRasa.Discovered.Tarski

/-- Rank #1 | score = 4.090 (utility = 2558, proof_steps = 5, ast_size = 6, axioms = [op, tarski, α]) -/
theorem discovered_01 : ∀ x y : α, op x (op x y) = y :=
  fun x y =>
    let h := congrArg (op x) (Eq.symm (tarski x y (op x y)))
    let h := h.trans (congrArg (op x) (congrArg (op x) (congrArg (op y) (Eq.symm (tarski x y (op (op x y) (op x y)))))))
    let h := h.trans (congrArg (op x) (congrArg (op x) (congrArg (op y) (congrArg (op x) (congrArg (op y) (congrArg (op (op (op x y) (op x y))) (Eq.symm (tarski x y (op x y)))))))))
    let h := h.trans (congrArg (op x) (congrArg (op x) (congrArg (op y) (congrArg (op x) (tarski y (op (op x y) (op x y)) x)))))
    let h := h.trans (tarski x x y)
    h

/-- Rank #2 | score = 3.577 (utility = 915, proof_steps = 7, ast_size = 6, axioms = [op, tarski, α]) -/
theorem discovered_02 : ∀ x y : α, op x x = op y y :=
  fun x y =>
    let h := Eq.symm (tarski y x (op x x))
    let h := h.trans (congrArg (op y) (congrArg (op x) (congrFun (congrArg op (Eq.symm (tarski x x (op x x)))) (op y x))))
    let h := h.trans (congrArg (op y) (congrArg (op x) (congrFun (congrArg op (congrArg (op x) (congrArg (op x) (Eq.symm (tarski x x (op (op x x) (op x x))))))) (op y x))))
    let h := h.trans (congrArg (op y) (congrArg (op x) (congrFun (congrArg op (congrArg (op x) (congrArg (op x) (congrArg (op x) (congrArg (op x) (congrArg (op (op (op x x) (op x x))) (Eq.symm (tarski x x (op x x))))))))) (op y x))))
    let h := h.trans (congrArg (op y) (congrArg (op x) (congrFun (congrArg op (congrArg (op x) (congrArg (op x) (congrArg (op x) (tarski x (op (op x x) (op x x)) x))))) (op y x))))
    let h := h.trans (congrArg (op y) (congrArg (op x) (congrArg (op (op x (op x (op x x)))) (congrArg (op y) (Eq.symm (tarski x x x))))))
    let h := h.trans (congrArg (op y) (tarski x (op x (op x (op x x))) y))
    h

/-- Rank #3 | score = 3.491 (utility = 771, proof_steps = 17, ast_size = 6, axioms = [op, tarski, α]) -/
theorem discovered_03 : ∀ x y : α, op x (op y y) = x :=
  fun x y =>
    let h := congrArg (op x) (congrArg (op y) (Eq.symm (tarski x (op x (op x (op x x))) y)))
    let h := h.trans (congrArg (op x) (congrArg (op y) (congrArg (op x) (congrArg (op (op x (op x (op x x)))) (congrArg (op y) (tarski x x x))))))
    let h := h.trans (congrArg (op x) (congrArg (op y) (congrArg (op x) (congrFun (congrArg op (congrArg (op x) (congrArg (op x) (congrArg (op x) (Eq.symm (tarski x (op (op x x) (op x x)) x)))))) (op y x)))))
    let h := h.trans (congrArg (op x) (congrArg (op y) (congrArg (op x) (congrFun (congrArg op (congrArg (op x) (congrArg (op x) (congrArg (op x) (congrArg (op x) (congrArg (op (op (op x x) (op x x))) (tarski x x (op x x)))))))) (op y x)))))
    let h := h.trans (congrArg (op x) (congrArg (op y) (congrArg (op x) (congrFun (congrArg op (congrArg (op x) (congrArg (op x) (tarski x x (op (op x x) (op x x)))))) (op y x)))))
    let h := h.trans (congrArg (op x) (congrArg (op y) (congrArg (op x) (congrFun (congrArg op (tarski x x (op x x))) (op y x)))))
    let h := h.trans (congrArg (op x) (tarski y x (op x x)))
    let h := h.trans (Eq.symm (tarski x (op x (op x (op x x))) (op x (op x x))))
    let h := h.trans (congrArg (op x) (congrArg (op (op x (op x (op x x)))) (congrArg (op (op x (op x x))) (tarski x x x))))
    let h := h.trans (congrArg (op x) (congrFun (congrArg op (congrArg (op x) (congrArg (op x) (congrArg (op x) (Eq.symm (tarski x (op (op x x) (op x x)) x)))))) (op (op x (op x x)) x)))
    let h := h.trans (congrArg (op x) (congrFun (congrArg op (congrArg (op x) (congrArg (op x) (congrArg (op x) (congrArg (op x) (congrArg (op (op (op x x) (op x x))) (tarski x x (op x x)))))))) (op (op x (op x x)) x)))
    let h := h.trans (congrArg (op x) (congrFun (congrArg op (congrArg (op x) (congrArg (op x) (tarski x x (op (op x x) (op x x)))))) (op (op x (op x x)) x)))
    let h := h.trans (congrArg (op x) (congrFun (congrArg op (tarski x x (op x x))) (op (op x (op x x)) x)))
    let h := h.trans (congrArg (op x) (Eq.symm (tarski x x (op (op x x) (op (op x (op x x)) x)))))
    let h := h.trans (congrArg (op x) (congrArg (op x) (congrArg (op x) (congrArg (op (op (op x x) (op (op x (op x x)) x))) (Eq.symm (tarski (op x (op x x)) x (op x x)))))))
    let h := h.trans (congrArg (op x) (congrArg (op x) (tarski x (op (op x x) (op (op x (op x x)) x)) (op x (op x x)))))
    let h := h.trans (tarski x x x)
    h

/-- Rank #4 | score = 2.234 (utility = 1226, proof_steps = 4, ast_size = 10, axioms = [op, tarski, α]) -/
theorem discovered_04 : ∀ x y z : α, op x (op y (op z x)) = op z y :=
  fun x y z =>
    let h := congrArg (op x) (congrArg (op y) (congrArg (op z) (Eq.symm (tarski y (op (op z y) (op x y)) x))))
    let h := h.trans (congrArg (op x) (congrArg (op y) (congrArg (op z) (congrArg (op y) (congrArg (op (op (op z y) (op x y))) (tarski x y (op z y)))))))
    let h := h.trans (congrArg (op x) (congrArg (op y) (tarski z y (op (op z y) (op x y)))))
    let h := h.trans (tarski x y (op z y))
    h

/-- Rank #5 | score = 1.804 (utility = 3249, proof_steps = 6, ast_size = 14, axioms = [op, tarski, α]) -/
theorem discovered_05 : ∀ x y z w : α, op (op x y) (op z w) = op x (op y (op w z)) :=
  fun x y z w =>
    let h := Eq.symm (tarski x y (op (op x y) (op z w)))
    let h := h.trans (congrArg (op x) (congrArg (op y) (congrArg (op (op (op x y) (op z w))) (Eq.symm (tarski z w (op x y))))))
    let h := h.trans (congrArg (op x) (congrArg (op y) (congrArg (op (op (op x y) (op z w))) (congrArg (op z) (congrArg (op w) (Eq.symm (tarski z (op (op w z) (op (op (op x y) (op z w)) z)) (op (op x y) (op z w)))))))))
    let h := h.trans (congrArg (op x) (congrArg (op y) (congrArg (op (op (op x y) (op z w))) (congrArg (op z) (congrArg (op w) (congrArg (op z) (congrArg (op (op (op w z) (op (op (op x y) (op z w)) z))) (tarski (op (op x y) (op z w)) z (op w z)))))))))
    let h := h.trans (congrArg (op x) (congrArg (op y) (congrArg (op (op (op x y) (op z w))) (congrArg (op z) (tarski w z (op (op w z) (op (op (op x y) (op z w)) z)))))))
    let h := h.trans (congrArg (op x) (congrArg (op y) (tarski (op (op x y) (op z w)) z (op w z))))
    h

/-- Rank #6 | score = 0.999 (utility = 19, proof_steps = 5, ast_size = 10, axioms = [op, tarski, α]) -/
theorem discovered_06 : ∀ x y z : α, op (op x (op y z)) x = op z y :=
  fun x y z =>
    let h := congrArg (op (op x (op y z))) (Eq.symm (tarski y z x))
    let h := h.trans (congrArg (op (op x (op y z))) (congrArg (op y) (congrArg (op z) (Eq.symm (tarski y (op (op z y) (op (op x (op y z)) y)) (op x (op y z)))))))
    let h := h.trans (congrArg (op (op x (op y z))) (congrArg (op y) (congrArg (op z) (congrArg (op y) (congrArg (op (op (op z y) (op (op x (op y z)) y))) (tarski (op x (op y z)) y (op z y)))))))
    let h := h.trans (congrArg (op (op x (op y z))) (congrArg (op y) (tarski z y (op (op z y) (op (op x (op y z)) y)))))
    let h := h.trans (tarski (op x (op y z)) y (op z y))
    h

/-- Rank #7 | score = 0.679 (utility = 16, proof_steps = 15, ast_size = 14, axioms = [op, tarski, α]) -/
theorem discovered_07 : ∀ x y z w : α, op (op x y) (op (op z w) z) = op x (op y w) :=
  fun x y z w =>
    let h := congrArg (op (op x y)) (congrFun (congrArg op (congrArg (op z) (Eq.symm (tarski x x w)))) z)
    let h := h.trans (congrArg (op (op x y)) (congrArg (op (op z (op x (op x (op w (op x x)))))) (Eq.symm (tarski x (op x (op w (op x x))) z))))
    let h := h.trans (congrArg (op (op x y)) (congrArg (op (op z (op x (op x (op w (op x x)))))) (congrArg (op x) (congrArg (op (op x (op w (op x x)))) (Eq.symm (tarski x (op (op (op x (op w (op x x))) x) (op (op z (op x (op x (op w (op x x))))) x)) (op z (op x (op x (op w (op x x)))))))))))
    let h := h.trans (congrArg (op (op x y)) (congrArg (op (op z (op x (op x (op w (op x x)))))) (congrArg (op x) (congrArg (op (op x (op w (op x x)))) (congrArg (op x) (congrArg (op (op (op (op x (op w (op x x))) x) (op (op z (op x (op x (op w (op x x))))) x))) (tarski (op z (op x (op x (op w (op x x))))) x (op (op x (op w (op x x))) x))))))))
    let h := h.trans (congrArg (op (op x y)) (congrArg (op (op z (op x (op x (op w (op x x)))))) (congrArg (op x) (tarski (op x (op w (op x x))) x (op (op (op x (op w (op x x))) x) (op (op z (op x (op x (op w (op x x))))) x))))))
    let h := h.trans (congrArg (op (op x y)) (tarski (op z (op x (op x (op w (op x x))))) x (op (op x (op w (op x x))) x)))
    let h := h.trans (congrArg (op (op x y)) (congrFun (congrArg op (congrArg (op x) (congrArg (op w) (congrArg (op x) (Eq.symm (tarski w (op (op x w) (op x w)) x)))))) x))
    let h := h.trans (congrArg (op (op x y)) (congrFun (congrArg op (congrArg (op x) (congrArg (op w) (congrArg (op x) (congrArg (op w) (congrArg (op (op (op x w) (op x w))) (tarski x w (op x w)))))))) x))
    let h := h.trans (congrArg (op (op x y)) (congrFun (congrArg op (congrArg (op x) (congrArg (op w) (tarski x w (op (op x w) (op x w)))))) x))
    let h := h.trans (congrArg (op (op x y)) (congrFun (congrArg op (tarski x w (op x w))) x))
    let h := h.trans (congrArg (op (op x y)) (congrFun (congrArg op (congrArg (op x) (Eq.symm (tarski (op x (op y w)) x w)))) x))
    let h := h.trans (congrArg (op (op x y)) (congrFun (congrArg op (congrArg (op x) (congrArg (op (op x (op y w))) (congrArg (op x) (congrArg (op w) (congrArg (op (op x (op y w))) (Eq.symm (tarski y w x)))))))) x))
    let h := h.trans (congrArg (op (op x y)) (congrFun (congrArg op (congrArg (op x) (congrArg (op (op x (op y w))) (congrArg (op x) (tarski w (op x (op y w)) y))))) x))
    let h := h.trans (congrArg (op (op x y)) (congrArg (op (op x (op (op x (op y w)) (op x y)))) (Eq.symm (tarski (op x (op y w)) (op x y) x))))
    let h := h.trans (tarski (op x y) (op x (op (op x (op y w)) (op x y))) (op x (op y w)))
    h

/-- Rank #8 | score = 0.638 (utility = 5, proof_steps = 7, ast_size = 10, axioms = [op, tarski, α]) -/
theorem discovered_08 : ∀ x y z : α, op x (op y z) = op z (op y x) :=
  fun x y z =>
    let h := Eq.symm (tarski z (op y z) (op x (op y z)))
    let h := h.trans (congrArg (op z) (congrArg (op (op y z)) (Eq.symm (tarski x (op y z) (op (op x (op y z)) (op z (op y z)))))))
    let h := h.trans (congrArg (op z) (congrArg (op (op y z)) (congrArg (op x) (congrArg (op (op y z)) (congrArg (op (op (op x (op y z)) (op z (op y z)))) (Eq.symm (tarski z (op y z) (op x (op y z)))))))))
    let h := h.trans (congrArg (op z) (congrArg (op (op y z)) (congrArg (op x) (tarski (op y z) (op (op x (op y z)) (op z (op y z))) z))))
    let h := h.trans (congrArg (op z) (Eq.symm (tarski y z (op (op y z) (op x z)))))
    let h := h.trans (congrArg (op z) (congrArg (op y) (congrArg (op z) (congrArg (op (op (op y z) (op x z))) (Eq.symm (tarski x z (op y z)))))))
    let h := h.trans (congrArg (op z) (congrArg (op y) (tarski z (op (op y z) (op x z)) x)))
    h

/-- Rank #9 | score = 0.638 (utility = 5, proof_steps = 9, ast_size = 10, axioms = [op, tarski, α]) -/
theorem discovered_09 : ∀ x y z : α, op (op x y) z = op (op x z) y :=
  fun x y z =>
    let h := Eq.symm (tarski (op y (op z (op x y))) z (op (op x y) z))
    let h := h.trans (congrArg (op (op y (op z (op x y)))) (congrArg (op z) (Eq.symm (tarski (op x y) z (op (op (op x y) z) (op (op y (op z (op x y))) z))))))
    let h := h.trans (congrArg (op (op y (op z (op x y)))) (congrArg (op z) (congrArg (op (op x y)) (congrArg (op z) (congrArg (op (op (op (op x y) z) (op (op y (op z (op x y))) z))) (Eq.symm (tarski (op y (op z (op x y))) z (op (op x y) z))))))))
    let h := h.trans (congrArg (op (op y (op z (op x y)))) (congrArg (op z) (congrArg (op (op x y)) (tarski z (op (op (op x y) z) (op (op y (op z (op x y))) z)) (op y (op z (op x y)))))))
    let h := h.trans (congrArg (op (op y (op z (op x y)))) (tarski z (op x y) y))
    let h := h.trans (congrFun (congrArg op (congrArg (op y) (congrArg (op z) (congrArg (op x) (Eq.symm (tarski z (op (op x z) (op y z)) y)))))) y)
    let h := h.trans (congrFun (congrArg op (congrArg (op y) (congrArg (op z) (congrArg (op x) (congrArg (op z) (congrArg (op (op (op x z) (op y z))) (tarski y z (op x z)))))))) y)
    let h := h.trans (congrFun (congrArg op (congrArg (op y) (congrArg (op z) (tarski x z (op (op x z) (op y z)))))) y)
    let h := h.trans (congrFun (congrArg op (tarski y z (op x z))) y)
    h

/-- Rank #10 | score = 0.516 (utility = 3, proof_steps = 6, ast_size = 10, axioms = [op, tarski, α]) -/
theorem discovered_10 : ∀ x y z : α, op (op x (op y z)) z = op x y :=
  fun x y z =>
    let h := Eq.symm (tarski x z (op (op x (op y z)) z))
    let h := h.trans (congrArg (op x) (congrArg (op z) (Eq.symm (tarski (op x (op y z)) z (op (op (op x (op y z)) z) (op x z))))))
    let h := h.trans (congrArg (op x) (congrArg (op z) (congrArg (op (op x (op y z))) (congrArg (op z) (congrArg (op (op (op (op x (op y z)) z) (op x z))) (Eq.symm (tarski x z (op (op x (op y z)) z))))))))
    let h := h.trans (congrArg (op x) (congrArg (op z) (congrArg (op (op x (op y z))) (tarski z (op (op (op x (op y z)) z) (op x z)) x))))
    let h := h.trans (congrArg (op x) (congrArg (op z) (congrArg (op (op x (op y z))) (Eq.symm (tarski y z x)))))
    let h := h.trans (congrArg (op x) (tarski z (op x (op y z)) y))
    h

/-- Rank #11 | score = 0.220 (utility = 1, proof_steps = 16, ast_size = 14, axioms = [op, tarski, α]) -/
theorem discovered_11 : ∀ x y z w : α, op x (op (op y z) y) = op w (op (op w x) z) :=
  fun x y z w =>
    let h := congrArg (op x) (congrFun (congrArg op (congrArg (op y) (Eq.symm (tarski x x z)))) y)
    let h := h.trans (congrArg (op x) (congrArg (op (op y (op x (op x (op z (op x x)))))) (Eq.symm (tarski x (op x (op z (op x x))) y))))
    let h := h.trans (congrArg (op x) (congrArg (op (op y (op x (op x (op z (op x x)))))) (congrArg (op x) (congrArg (op (op x (op z (op x x)))) (Eq.symm (tarski x (op (op (op x (op z (op x x))) x) (op (op y (op x (op x (op z (op x x))))) x)) (op y (op x (op x (op z (op x x)))))))))))
    let h := h.trans (congrArg (op x) (congrArg (op (op y (op x (op x (op z (op x x)))))) (congrArg (op x) (congrArg (op (op x (op z (op x x)))) (congrArg (op x) (congrArg (op (op (op (op x (op z (op x x))) x) (op (op y (op x (op x (op z (op x x))))) x))) (tarski (op y (op x (op x (op z (op x x))))) x (op (op x (op z (op x x))) x))))))))
    let h := h.trans (congrArg (op x) (congrArg (op (op y (op x (op x (op z (op x x)))))) (congrArg (op x) (tarski (op x (op z (op x x))) x (op (op (op x (op z (op x x))) x) (op (op y (op x (op x (op z (op x x))))) x))))))
    let h := h.trans (congrArg (op x) (tarski (op y (op x (op x (op z (op x x))))) x (op (op x (op z (op x x))) x)))
    let h := h.trans (congrArg (op x) (Eq.symm (tarski (op (op w x) (op x (op x (op z (op x x))))) x (op (op x (op z (op x x))) x))))
    let h := h.trans (congrArg (op x) (congrArg (op (op (op w x) (op x (op x (op z (op x x)))))) (congrArg (op x) (Eq.symm (tarski (op x (op z (op x x))) x (op (op (op x (op z (op x x))) x) (op (op (op w x) (op x (op x (op z (op x x))))) x)))))))
    let h := h.trans (congrArg (op x) (congrArg (op (op (op w x) (op x (op x (op z (op x x)))))) (congrArg (op x) (congrArg (op (op x (op z (op x x)))) (congrArg (op x) (congrArg (op (op (op (op x (op z (op x x))) x) (op (op (op w x) (op x (op x (op z (op x x))))) x))) (Eq.symm (tarski (op (op w x) (op x (op x (op z (op x x))))) x (op (op x (op z (op x x))) x)))))))))
    let h := h.trans (congrArg (op x) (congrArg (op (op (op w x) (op x (op x (op z (op x x)))))) (congrArg (op x) (congrArg (op (op x (op z (op x x)))) (tarski x (op (op (op x (op z (op x x))) x) (op (op (op w x) (op x (op x (op z (op x x))))) x)) (op (op w x) (op x (op x (op z (op x x))))))))))
    let h := h.trans (congrArg (op x) (congrArg (op (op (op w x) (op x (op x (op z (op x x)))))) (tarski x (op x (op z (op x x))) (op w x))))
    let h := h.trans (congrArg (op x) (congrFun (congrArg op (congrArg (op (op w x)) (tarski x x z))) (op w x)))
    let h := h.trans (congrArg (op x) (congrArg (op (op (op w x) z)) (congrArg (op w) (Eq.symm (tarski (op (op w x) z) (op (op w (op (op w x) z)) (op x (op (op w x) z))) x)))))
    let h := h.trans (congrArg (op x) (congrArg (op (op (op w x) z)) (congrArg (op w) (congrArg (op (op (op w x) z)) (congrArg (op (op (op w (op (op w x) z)) (op x (op (op w x) z)))) (tarski x (op (op w x) z) (op w (op (op w x) z))))))))
    let h := h.trans (congrArg (op x) (congrArg (op (op (op w x) z)) (tarski w (op (op w x) z) (op (op w (op (op w x) z)) (op x (op (op w x) z))))))
    let h := h.trans (tarski x (op (op w x) z) (op w (op (op w x) z)))
    h

/-- Rank #12 | score = 0.100 (utility = 0, proof_steps = 2, ast_size = 10, axioms = [op, tarski, α]) -/
theorem discovered_12 : ∀ x y z : α, op x (op (op y (op z x)) y) = z :=
  fun x y z =>
    let h := congrArg (op x) (congrArg (op (op y (op z x))) (Eq.symm (tarski z x y)))
    let h := h.trans (tarski x (op y (op z x)) z)
    h

/-- Rank #13 | score = 0.100 (utility = 0, proof_steps = 3, ast_size = 10, axioms = [op, tarski, α]) -/
theorem discovered_13 : ∀ x y z : α, op (op x y) (op z y) = op x z :=
  fun x y z =>
    let h := Eq.symm (tarski x y (op (op x y) (op z y)))
    let h := h.trans (congrArg (op x) (congrArg (op y) (congrArg (op (op (op x y) (op z y))) (Eq.symm (tarski z y (op x y))))))
    let h := h.trans (congrArg (op x) (tarski y (op (op x y) (op z y)) z))
    h

/-- Rank #14 | score = 0.100 (utility = 0, proof_steps = 3, ast_size = 10, axioms = [op, tarski, α]) -/
theorem discovered_14 : ∀ x y z : α, op (op x (op y z)) (op x y) = z :=
  fun x y z =>
    let h := congrArg (op (op x (op y z))) (congrArg (op x) (Eq.symm (tarski z (op x (op y z)) y)))
    let h := h.trans (congrArg (op (op x (op y z))) (congrArg (op x) (congrArg (op z) (congrArg (op (op x (op y z))) (tarski y z x)))))
    let h := h.trans (tarski (op x (op y z)) x z)
    h

/-- Rank #15 | score = 0.100 (utility = 0, proof_steps = 8, ast_size = 10, axioms = [op, tarski, α]) -/
theorem discovered_15 : ∀ x y z : α, op (op x (op (op x y) z)) y = z :=
  fun x y z =>
    let h := congrFun (congrArg op (congrArg (op x) (congrFun (congrArg op (Eq.symm (tarski x y (op x y)))) z))) y
    let h := h.trans (congrFun (congrArg op (congrArg (op x) (congrFun (congrArg op (congrArg (op x) (congrArg (op y) (Eq.symm (tarski x y (op (op x y) (op x y))))))) z))) y)
    let h := h.trans (congrFun (congrArg op (congrArg (op x) (congrFun (congrArg op (congrArg (op x) (congrArg (op y) (congrArg (op x) (congrArg (op y) (congrArg (op (op (op x y) (op x y))) (Eq.symm (tarski x y (op x y))))))))) z))) y)
    let h := h.trans (congrFun (congrArg op (congrArg (op x) (congrFun (congrArg op (congrArg (op x) (congrArg (op y) (congrArg (op x) (tarski y (op (op x y) (op x y)) x))))) z))) y)
    let h := h.trans (congrArg (op (op x (op (op x (op y (op x x))) z))) (Eq.symm (tarski x x y)))
    let h := h.trans (congrArg (op (op x (op (op x (op y (op x x))) z))) (congrArg (op x) (Eq.symm (tarski z (op x (op (op x (op y (op x x))) z)) (op x (op y (op x x)))))))
    let h := h.trans (congrArg (op (op x (op (op x (op y (op x x))) z))) (congrArg (op x) (congrArg (op z) (congrArg (op (op x (op (op x (op y (op x x))) z))) (tarski (op x (op y (op x x))) z x)))))
    let h := h.trans (tarski (op x (op (op x (op y (op x x))) z)) x z)
    h

/-! ### Compile-Time Axiom Hygiene Verification (`#guard_msgs in #print axioms`) -/

/-- info: 'TabulaRasa.Discovered.Tarski.discovered_01' depends on axioms: [op, tarski, α] -/
#guard_msgs in
#print axioms discovered_01

/-- info: 'TabulaRasa.Discovered.Tarski.discovered_02' depends on axioms: [op, tarski, α] -/
#guard_msgs in
#print axioms discovered_02

/-- info: 'TabulaRasa.Discovered.Tarski.discovered_03' depends on axioms: [op, tarski, α] -/
#guard_msgs in
#print axioms discovered_03

/-- info: 'TabulaRasa.Discovered.Tarski.discovered_04' depends on axioms: [op, tarski, α] -/
#guard_msgs in
#print axioms discovered_04

/-- info: 'TabulaRasa.Discovered.Tarski.discovered_05' depends on axioms: [op, tarski, α] -/
#guard_msgs in
#print axioms discovered_05

/-- info: 'TabulaRasa.Discovered.Tarski.discovered_06' depends on axioms: [op, tarski, α] -/
#guard_msgs in
#print axioms discovered_06

/-- info: 'TabulaRasa.Discovered.Tarski.discovered_07' depends on axioms: [op, tarski, α] -/
#guard_msgs in
#print axioms discovered_07

/-- info: 'TabulaRasa.Discovered.Tarski.discovered_08' depends on axioms: [op, tarski, α] -/
#guard_msgs in
#print axioms discovered_08

/-- info: 'TabulaRasa.Discovered.Tarski.discovered_09' depends on axioms: [op, tarski, α] -/
#guard_msgs in
#print axioms discovered_09

/-- info: 'TabulaRasa.Discovered.Tarski.discovered_10' depends on axioms: [op, tarski, α] -/
#guard_msgs in
#print axioms discovered_10

/-- info: 'TabulaRasa.Discovered.Tarski.discovered_11' depends on axioms: [op, tarski, α] -/
#guard_msgs in
#print axioms discovered_11

/-- info: 'TabulaRasa.Discovered.Tarski.discovered_12' depends on axioms: [op, tarski, α] -/
#guard_msgs in
#print axioms discovered_12

/-- info: 'TabulaRasa.Discovered.Tarski.discovered_13' depends on axioms: [op, tarski, α] -/
#guard_msgs in
#print axioms discovered_13

/-- info: 'TabulaRasa.Discovered.Tarski.discovered_14' depends on axioms: [op, tarski, α] -/
#guard_msgs in
#print axioms discovered_14

/-- info: 'TabulaRasa.Discovered.Tarski.discovered_15' depends on axioms: [op, tarski, α] -/
#guard_msgs in
#print axioms discovered_15

end TabulaRasa.Discovered.Tarski

/-!
# TabulaRasa v3 — Order-5 Mirror-Quotiented Magma Atlas (≤3 vars)

Every theorem below is a 100% standalone, **zero-axiom** parametric Lean 4 theorem
(zero Mathlib, zero `sorry`, zero `native_decide`, zero sandbox axioms), verified
against its independently constructed expected type with `Elab.async := false` and
enforced at compile time via `#guard_msgs in #print axioms`.

- Symmetry-quotiented laws scanned   : 2000
- Essential finite-model algebras    : 982
- Certified confluent theories       : 114
- Proven singleton collapses         : 407
- Zero-small-model candidates        : 196
- Certified confluent separations    : 2
- Emitted verified discoveries       : 15
-/

namespace TabulaRasa.Discovered.Atlas

/-- Discovery #1 [SINGLETON_COLLAPSE] | proof_steps = 4, ast = 2 | bounded (2 rules) | essential models (0): none in catalog -/
theorem atlas_01 (α : Type) (op : α → α → α)
    (ax : ∀ x y z : α, op x (op x (op y (op x (op x z)))) = y) :
    ∀ x y : α, x = y :=
  fun x y =>
    let h := Eq.symm (ax y x x)
    let h := h.trans (congrArg (op y) (Eq.symm (ax y (op y (op x (op y (op y x)))) y)))
    let h := h.trans (congrArg (op y) (congrArg (op y) (congrArg (op y) (Eq.symm (ax y (op (op y (op x (op y (op y x)))) (op y (op y y))) y)))))
    let h := h.trans (ax y y (op (op (op y (op x (op y (op y x)))) (op y (op y y))) (op y (op y y))))
    h

/-- Discovery #2 [SINGLETON_COLLAPSE] | proof_steps = 4, ast = 2 | bounded (2 rules) | essential models (0): none in catalog -/
theorem atlas_02 (α : Type) (op : α → α → α)
    (ax : ∀ x y z : α, op x (op x (op y (op x (op y z)))) = y) :
    ∀ x y : α, x = y :=
  fun x y =>
    let h := Eq.symm (ax y x x)
    let h := h.trans (congrArg (op y) (Eq.symm (ax y (op y (op x (op y (op x x)))) y)))
    let h := h.trans (congrArg (op y) (congrArg (op y) (congrArg (op y) (Eq.symm (ax y (op (op y (op x (op y (op x x)))) (op y (op (op y (op x (op y (op x x)))) y))) y)))))
    let h := h.trans (ax y y (op (op (op y (op x (op y (op x x)))) (op y (op (op y (op x (op y (op x x)))) y))) (op y (op (op (op y (op x (op y (op x x)))) (op y (op (op y (op x (op y (op x x)))) y))) y))))
    h

/-- Discovery #3 [SINGLETON_COLLAPSE] | proof_steps = 4, ast = 2 | bounded (2 rules) | essential models (0): none in catalog -/
theorem atlas_03 (α : Type) (op : α → α → α)
    (ax : ∀ x y z : α, op x (op x (op y (op z (op z z)))) = y) :
    ∀ x y : α, x = y :=
  fun x y =>
    let h := Eq.symm (ax y x x)
    let h := h.trans (congrArg (op y) (Eq.symm (ax y (op y (op x (op x (op x x)))) (op (op (op y (op x (op x (op x x)))) (op y (op x (op x (op x x))))) (op y (op y y))))))
    let h := h.trans (congrArg (op y) (congrArg (op y) (congrArg (op y) (congrArg (op (op y (op x (op x (op x x))))) (ax (op (op (op y (op x (op x (op x x)))) (op y (op x (op x (op x x))))) (op y (op y y))) (op (op y (op x (op x (op x x)))) (op y (op x (op x (op x x))))) y)))))
    let h := h.trans (ax y y (op y (op x (op x (op x x)))))
    h

/-- Discovery #4 [SINGLETON_COLLAPSE] | proof_steps = 4, ast = 2 | bounded (2 rules) | essential models (0): none in catalog -/
theorem atlas_04 (α : Type) (op : α → α → α)
    (ax : ∀ x y z : α, op x (op x (op y (op (op x y) z))) = y) :
    ∀ x y : α, x = y :=
  fun x y =>
    let h := Eq.symm (ax y x x)
    let h := h.trans (congrArg (op y) (Eq.symm (ax y (op y (op x (op (op y x) x))) y)))
    let h := h.trans (congrArg (op y) (congrArg (op y) (congrArg (op y) (Eq.symm (ax (op y y) (op (op y (op x (op (op y x) x))) (op (op y (op y (op x (op (op y x) x)))) y)) y)))))
    let h := h.trans (ax y y (op (op y y) (op (op (op y (op x (op (op y x) x))) (op (op y (op y (op x (op (op y x) x)))) y)) (op (op (op y y) (op (op y (op x (op (op y x) x))) (op (op y (op y (op x (op (op y x) x)))) y))) y))))
    h

/-- Discovery #5 [HIDDEN_COMMUTATIVE] | proof_steps = 8, ast = 6 | bounded (33 rules) | essential models (1): Aff(5:3x+3y+0) -/
theorem atlas_05 (α : Type) (op : α → α → α)
    (ax : ∀ x y z : α, op x (op y (op x (op z (op y y)))) = z) :
    ∀ x y : α, op x y = op y x :=
  fun x y =>
    let h := congrArg (op x) (Eq.symm (ax y y y))
    let h := h.trans (congrArg (op x) (congrArg (op y) (congrArg (op y) (congrArg (op y) (congrArg (op y) (Eq.symm (ax y (op y y) (op y y))))))))
    let h := h.trans (congrArg (op x) (congrArg (op y) (congrArg (op y) (congrArg (op y) (congrArg (op y) (congrArg (op y) (ax (op y y) y (op y y))))))))
    let h := h.trans (congrArg (op x) (congrArg (op y) (ax y y y)))
    let h := h.trans (Eq.symm (ax y (op x (op y y)) (op x (op y y))))
    let h := h.trans (congrArg (op y) (congrArg (op (op x (op y y))) (congrArg (op y) (congrArg (op (op x (op y y))) (Eq.symm (ax (op (op x (op y y)) (op x (op y y))) (op x (op y y)) (op (op x (op y y)) (op x (op y y)))))))))
    let h := h.trans (congrArg (op y) (congrArg (op (op x (op y y))) (congrArg (op y) (ax (op x (op y y)) (op (op x (op y y)) (op x (op y y))) (op (op x (op y y)) (op x (op y y)))))))
    let h := h.trans (congrArg (op y) (ax (op x (op y y)) y x))
    h

/-- Discovery #6 [HIDDEN_COMMUTATIVE] | proof_steps = 8, ast = 6 | bounded (36 rules) | essential models (1): Aff(5:3x+3y+0) -/
theorem atlas_06 (α : Type) (op : α → α → α)
    (ax : ∀ x y z : α, op x (op y (op x (op (op z z) y))) = z) :
    ∀ x y : α, op x y = op y x :=
  fun x y =>
    let h := congrFun (congrArg op (Eq.symm (ax x (op x x) x))) y
    let h := h.trans (congrFun (congrArg op (congrArg (op x) (congrArg (op (op x x)) (congrArg (op x) (Eq.symm (ax (op (op x x) (op x x)) (op (op (op x x) (op x x)) (op (op x x) (op x x))) (op (op x x) (op x x)))))))) y)
    let h := h.trans (congrFun (congrArg op (congrArg (op x) (congrArg (op (op x x)) (congrArg (op x) (congrArg (op (op (op x x) (op x x))) (ax (op (op (op x x) (op x x)) (op (op x x) (op x x))) (op (op x x) (op x x)) (op x x))))))) y)
    let h := h.trans (congrFun (congrArg op (ax x (op x x) (op x x))) y)
    let h := h.trans (Eq.symm (ax y (op (op x x) y) (op (op x x) y)))
    let h := h.trans (congrArg (op y) (congrArg (op (op (op x x) y)) (congrArg (op y) (congrArg (op (op (op (op x x) y) (op (op x x) y))) (Eq.symm (ax (op (op (op (op x x) y) (op (op x x) y)) (op (op (op x x) y) (op (op x x) y))) (op (op (op x x) y) (op (op x x) y)) (op (op x x) y)))))))
    let h := h.trans (congrArg (op y) (congrArg (op (op (op x x) y)) (congrArg (op y) (ax (op (op (op x x) y) (op (op x x) y)) (op (op (op (op x x) y) (op (op x x) y)) (op (op (op x x) y) (op (op x x) y))) (op (op (op x x) y) (op (op x x) y))))))
    let h := h.trans (congrArg (op y) (ax (op (op x x) y) y x))
    h

/-- Discovery #7 [HIDDEN_COMMUTATIVE] | proof_steps = 10, ast = 6 | bounded (17 rules) | essential models (1): Aff(3:2x+2y+0) -/
theorem atlas_07 (α : Type) (op : α → α → α)
    (ax : ∀ x y z : α, op x (op y (op (op x z) (op z z))) = y) :
    ∀ x y : α, op x y = op y x :=
  fun x y =>
    let h := Eq.symm (ax y (op x y) y)
    let h := h.trans (congrArg (op y) (congrArg (op (op x y)) (Eq.symm (ax (op y y) (op (op y y) (op y y)) (op (op (op y y) (op y y)) (op (op y y) (op y y)))))))
    let h := h.trans (congrArg (op y) (congrArg (op (op x y)) (congrArg (op (op y y)) (ax (op (op y y) (op y y)) (op (op y y) (op (op (op y y) (op y y)) (op (op y y) (op y y)))) (op (op y y) (op y y))))))
    let h := h.trans (congrArg (op y) (congrArg (op (op x y)) (ax (op y y) (op y y) (op y y))))
    let h := h.trans (congrArg (op y) (Eq.symm (ax x (op (op x y) (op y y)) (op (op (op x y) (op y y)) (op (op x y) (op y y))))))
    let h := h.trans (congrArg (op y) (congrArg (op x) (ax (op (op x y) (op y y)) (op x (op (op (op x y) (op y y)) (op (op x y) (op y y)))) (op (op x y) (op y y)))))
    let h := h.trans (congrArg (op y) (congrArg (op x) (congrArg (op x) (Eq.symm (ax (op (op x y) (op y y)) (op (op (op x y) (op y y)) (op (op x y) (op y y))) (op (op (op (op x y) (op y y)) (op (op x y) (op y y))) (op (op (op x y) (op y y)) (op (op x y) (op y y)))))))))
    let h := h.trans (congrArg (op y) (congrArg (op x) (congrArg (op x) (congrArg (op (op (op x y) (op y y))) (ax (op (op (op x y) (op y y)) (op (op x y) (op y y))) (op (op (op x y) (op y y)) (op (op (op (op x y) (op y y)) (op (op x y) (op y y))) (op (op (op x y) (op y y)) (op (op x y) (op y y))))) (op (op (op x y) (op y y)) (op (op x y) (op y y))))))))
    let h := h.trans (congrArg (op y) (congrArg (op x) (congrArg (op x) (ax (op (op x y) (op y y)) (op (op x y) (op y y)) (op (op x y) (op y y))))))
    let h := h.trans (congrArg (op y) (ax x x y))
    h

/-- Discovery #8 [HIDDEN_COMMUTATIVE] | proof_steps = 14, ast = 6 | bounded (19 rules) | essential models (1): Aff(3:2x+2y+0) -/
theorem atlas_08 (α : Type) (op : α → α → α)
    (ax : ∀ x y z : α, op x (op y (op x (op z (op x y)))) = z) :
    ∀ x y : α, op x y = op y x :=
  fun x y =>
    let h := Eq.symm (ax y (op y (op y (op x y))) (op x y))
    let h := h.trans (congrArg (op y) (congrArg (op (op y (op y (op x y)))) (ax y (op x y) y)))
    let h := h.trans (congrArg (op y) (Eq.symm (ax (op (op (op y (op y (op x y))) y) (op y (op y (op y (op x y))))) (op y (op (op (op (op y (op y (op x y))) y) (op y (op y (op y (op x y))))) (op (op y (op y (op x y))) y))) (op (op y (op y (op x y))) y))))
    let h := h.trans (congrArg (op y) (congrArg (op (op (op (op y (op y (op x y))) y) (op y (op y (op y (op x y)))))) (congrArg (op (op y (op (op (op (op y (op y (op x y))) y) (op y (op y (op y (op x y))))) (op (op y (op y (op x y))) y)))) (ax (op (op (op y (op y (op x y))) y) (op y (op y (op y (op x y))))) (op (op y (op y (op x y))) y) y))))
    let h := h.trans (congrArg (op y) (congrArg (op (op (op (op y (op y (op x y))) y) (op y (op y (op y (op x y)))))) (congrFun (congrArg op (congrArg (op y) (congrArg (op (op (op (op y (op y (op x y))) y) (op y (op y (op y (op x y)))))) (Eq.symm (ax y (op y (op y (op x y))) (op (op y (op y (op x y))) y)))))) y)))
    let h := h.trans (congrArg (op y) (congrArg (op (op (op (op y (op y (op x y))) y) (op y (op y (op y (op x y)))))) (congrFun (congrArg op (ax y (op (op (op y (op y (op x y))) y) (op y (op y (op y (op x y))))) (op y (op y (op x y))))) y)))
    let h := h.trans (congrArg (op y) (congrArg (op (op (op (op y (op y (op x y))) y) (op y (op y (op y (op x y)))))) (Eq.symm (ax y (op y (op y (op x y))) (op (op y (op y (op x y))) y)))))
    let h := h.trans (ax y (op (op (op y (op y (op x y))) y) (op y (op y (op y (op x y))))) (op y (op y (op x y))))
    let h := h.trans (congrArg (op y) (congrArg (op y) (Eq.symm (ax (op (op x y) (op y x)) (op y (op (op (op x y) (op y x)) (op x y))) (op x y)))))
    let h := h.trans (congrArg (op y) (congrArg (op y) (congrArg (op (op (op x y) (op y x))) (congrArg (op (op y (op (op (op x y) (op y x)) (op x y)))) (ax (op (op x y) (op y x)) (op x y) y)))))
    let h := h.trans (congrArg (op y) (congrArg (op y) (congrArg (op (op (op x y) (op y x))) (congrFun (congrArg op (congrArg (op y) (congrArg (op (op (op x y) (op y x))) (Eq.symm (ax y x (op x y)))))) y))))
    let h := h.trans (congrArg (op y) (congrArg (op y) (congrArg (op (op (op x y) (op y x))) (congrFun (congrArg op (ax y (op (op x y) (op y x)) x)) y))))
    let h := h.trans (congrArg (op y) (congrArg (op y) (congrArg (op (op (op x y) (op y x))) (Eq.symm (ax y x (op x y))))))
    let h := h.trans (congrArg (op y) (ax y (op (op x y) (op y x)) x))
    h

/-- Discovery #9 [HIDDEN_CONSTANT] | proof_steps = 29, ast = 6 | bounded (3 rules) | essential models (2): Aff(3:2x+1y+0), Aff(3:2x+1y+1) -/
theorem atlas_09 (α : Type) (op : α → α → α)
    (ax : ∀ x y z : α, op x (op y (op y (op (op z z) x))) = y) :
    ∀ x y : α, op x x = op y y :=
  fun x y =>
    let h := Eq.symm (ax (op y y) (op x x) (op y y))
    let h := h.trans (congrArg (op (op y y)) (congrArg (op (op x x)) (congrArg (op (op x x)) (congrArg (op (op (op y y) (op y y))) (Eq.symm (ax (op y y) (op y y) y))))))
    let h := h.trans (congrArg (op (op y y)) (congrArg (op (op x x)) (congrArg (op (op x x)) (ax (op (op y y) (op y y)) (op y y) y))))
    let h := h.trans (congrArg (op (op y y)) (congrArg (op (op x x)) (Eq.symm (ax (op y y) (op (op x x) (op y y)) (op y y)))))
    let h := h.trans (congrArg (op (op y y)) (congrArg (op (op x x)) (congrArg (op (op y y)) (congrArg (op (op (op x x) (op y y))) (congrArg (op (op (op x x) (op y y))) (congrArg (op (op (op y y) (op y y))) (Eq.symm (ax (op y y) (op y y) y))))))))
    let h := h.trans (congrArg (op (op y y)) (congrArg (op (op x x)) (congrArg (op (op y y)) (congrArg (op (op (op x x) (op y y))) (congrArg (op (op (op x x) (op y y))) (ax (op (op y y) (op y y)) (op y y) y))))))
    let h := h.trans (congrArg (op (op y y)) (congrArg (op (op x x)) (congrArg (op (op y y)) (congrArg (op (op (op x x) (op y y))) (congrArg (op (op (op x x) (op y y))) (Eq.symm (ax (op y y) (op y y) x)))))))
    let h := h.trans (congrArg (op (op y y)) (congrArg (op (op x x)) (congrArg (op (op y y)) (congrArg (op (op (op x x) (op y y))) (ax (op (op x x) (op y y)) (op y y) y)))))
    let h := h.trans (congrArg (op (op y y)) (congrArg (op (op x x)) (congrArg (op (op y y)) (congrArg (op (op (op x x) (op y y))) (Eq.symm (ax (op y y) (op y y) x))))))
    let h := h.trans (congrArg (op (op y y)) (congrArg (op (op x x)) (congrArg (op (op y y)) (ax (op (op x x) (op y y)) (op y y) y))))
    let h := h.trans (congrArg (op (op y y)) (congrArg (op (op x x)) (congrFun (congrArg op (Eq.symm (ax (op (op y y) (op y y)) (op y y) y))) (op y y))))
    let h := h.trans (congrArg (op (op y y)) (congrArg (op (op x x)) (congrFun (congrArg op (congrArg (op (op (op y y) (op y y))) (ax (op y y) (op y y) y))) (op y y))))
    let h := h.trans (congrArg (op (op y y)) (congrArg (op (op x x)) (congrArg (op (op (op (op y y) (op y y)) (op y y))) (Eq.symm (ax (op y y) (op y y) (op y y))))))
    let h := h.trans (congrArg (op (op y y)) (congrArg (op (op x x)) (ax (op (op (op y y) (op y y)) (op y y)) (op y y) y)))
    let h := h.trans (congrArg (op (op y y)) (Eq.symm (ax (op y y) (op (op x x) (op y y)) (op y y))))
    let h := h.trans (congrArg (op (op y y)) (congrArg (op (op y y)) (congrArg (op (op (op x x) (op y y))) (congrArg (op (op (op x x) (op y y))) (congrArg (op (op (op y y) (op y y))) (Eq.symm (ax (op y y) (op y y) y)))))))
    let h := h.trans (congrArg (op (op y y)) (congrArg (op (op y y)) (congrArg (op (op (op x x) (op y y))) (congrArg (op (op (op x x) (op y y))) (ax (op (op y y) (op y y)) (op y y) y)))))
    let h := h.trans (congrArg (op (op y y)) (congrArg (op (op y y)) (congrArg (op (op (op x x) (op y y))) (congrArg (op (op (op x x) (op y y))) (Eq.symm (ax (op y y) (op y y) x))))))
    let h := h.trans (congrArg (op (op y y)) (congrArg (op (op y y)) (congrArg (op (op (op x x) (op y y))) (ax (op (op x x) (op y y)) (op y y) y))))
    let h := h.trans (congrArg (op (op y y)) (congrArg (op (op y y)) (congrArg (op (op (op x x) (op y y))) (Eq.symm (ax (op y y) (op y y) x)))))
    let h := h.trans (congrArg (op (op y y)) (congrArg (op (op y y)) (ax (op (op x x) (op y y)) (op y y) y)))
    let h := h.trans (congrArg (op (op y y)) (congrFun (congrArg op (Eq.symm (ax (op (op y y) (op y y)) (op y y) y))) (op y y)))
    let h := h.trans (congrArg (op (op y y)) (congrFun (congrArg op (congrArg (op (op (op y y) (op y y))) (ax (op y y) (op y y) y))) (op y y)))
    let h := h.trans (congrArg (op (op y y)) (congrArg (op (op (op (op y y) (op y y)) (op y y))) (Eq.symm (ax (op y y) (op y y) (op y y)))))
    let h := h.trans (congrArg (op (op y y)) (ax (op (op (op y y) (op y y)) (op y y)) (op y y) y))
    let h := h.trans (congrFun (congrArg op (Eq.symm (ax (op (op y y) (op y y)) (op y y) y))) (op y y))
    let h := h.trans (congrFun (congrArg op (congrArg (op (op (op y y) (op y y))) (ax (op y y) (op y y) y))) (op y y))
    let h := h.trans (congrArg (op (op (op (op y y) (op y y)) (op y y))) (Eq.symm (ax (op y y) (op y y) (op y y))))
    let h := h.trans (ax (op (op (op y y) (op y y)) (op y y)) (op y y) y)
    h

/-- Discovery #10 [IDEMPOTENT_SQUARE] | proof_steps = 2, ast = 10 | certified confluent (2 rules) | essential models (10): Aff(5:4x+1y+0), Aff(5:4x+1y+1), Aff(11:2x+9y+0), Aff(11:2x+9y+1) -/
theorem atlas_10 (α : Type) (op : α → α → α)
    (ax : ∀ x y : α, op x (op x (op x (op x (op y y)))) = x) :
    ∀ x : α, op (op x x) (op x x) = op x x :=
  fun x =>
    let h := congrArg (op (op x x)) (Eq.symm (ax (op x x) x))
    let h := h.trans (ax (op x x) (op x x))
    h

/-- Discovery #11 [IDEMPOTENT_SQUARE] | proof_steps = 2, ast = 10 | bounded (4 rules) | essential models (2): M2_4, M2_13 -/
theorem atlas_11 (α : Type) (op : α → α → α)
    (ax : ∀ x y z : α, op x (op x (op x (op (op y y) z))) = x) :
    ∀ x : α, op (op x x) (op x x) = op x x :=
  fun x =>
    let h := congrArg (op (op x x)) (Eq.symm (ax (op x x) x x))
    let h := h.trans (ax (op x x) x (op (op x x) x))
    h

/-- Discovery #12 [IDEMPOTENT_SQUARE] | proof_steps = 2, ast = 10 | bounded (3 rules) | essential models (6): Aff(3:2x+1y+0), Aff(3:2x+1y+1), Aff(7:3x+4y+0), Aff(7:3x+4y+1) -/
theorem atlas_12 (α : Type) (op : α → α → α)
    (ax : ∀ x y z : α, op x (op x (op (op y y) (op z z))) = x) :
    ∀ x : α, op (op x x) (op x x) = op x x :=
  fun x =>
    let h := congrArg (op (op x x)) (Eq.symm (ax (op x x) x x))
    let h := h.trans (ax (op x x) x (op x x))
    h

/-- Discovery #13 [IDEMPOTENT_SQUARE] | proof_steps = 2, ast = 10 | bounded (4 rules) | essential models (2): M2_4, M2_13 -/
theorem atlas_13 (α : Type) (op : α → α → α)
    (ax : ∀ x y z : α, op x (op y (op y (op (op x x) z))) = x) :
    ∀ x : α, op (op x x) (op x x) = op x x :=
  fun x =>
    let h := congrArg (op (op x x)) (congrArg (op x) (Eq.symm (ax x (op (op x x) (op x x)) (op x x))))
    let h := h.trans (ax (op x x) x (op (op (op x x) (op x x)) (op (op x x) (op x x))))
    h

/-- Discovery #14 [HIDDEN_RIGHT_INVOL] | proof_steps = 6, ast = 6 | bounded (11 rules) | essential models (1): Aff(5:4x+2y+0) -/
theorem atlas_14 (α : Type) (op : α → α → α)
    (ax : ∀ x y z : α, op x (op x (op y (op (op x z) z))) = y) :
    ∀ x y : α, op (op x y) y = x :=
  fun x y =>
    let h := Eq.symm (ax x (op (op x y) y) y)
    let h := h.trans (congrArg (op x) (congrArg (op x) (congrArg (op (op (op x y) y)) (Eq.symm (ax (op (op x y) y) (op (op x y) y) (op (op (op (op x y) y) (op (op x y) y)) (op (op x y) y)))))))
    let h := h.trans (congrArg (op x) (congrArg (op x) (congrArg (op (op (op x y) y)) (congrArg (op (op (op x y) y)) (ax (op (op x y) y) (op (op (op x y) y) (op (op (op (op x y) y) (op (op x y) y)) (op (op x y) y))) (op (op x y) y))))))
    let h := h.trans (congrArg (op x) (congrArg (op x) (ax (op (op x y) y) (op (op x y) y) (op (op x y) y))))
    let h := h.trans (congrArg (op x) (Eq.symm (ax x (op x (op (op x y) y)) y)))
    let h := h.trans (ax x x (op (op x y) y))
    h

/-- Discovery #15 [HIDDEN_RIGHT_INVOL] | proof_steps = 11, ast = 6 | bounded (10 rules) | essential models (6): Aff(3:2x+1y+0), Aff(3:2x+1y+1), Aff(7:6x+2y+0), Aff(7:6x+2y+1) -/
theorem atlas_15 (α : Type) (op : α → α → α)
    (ax : ∀ x y z : α, op x (op x (op x (op (op y z) z))) = y) :
    ∀ x y : α, op (op x y) y = x :=
  fun x y =>
    let h := Eq.symm (ax (op x (op (op x y) y)) (op (op x y) y) x)
    let h := h.trans (congrArg (op (op x (op (op x y) y))) (congrArg (op (op x (op (op x y) y))) (congrFun (congrArg op (congrFun (congrArg op (Eq.symm (ax (op x (op (op (op (op (op (op x y) y) x) x) x) x)) x (op (op (op (op (op (op x y) y) x) x) x) x)))) (op (op x y) y))) (op (op (op (op x y) y) x) x))))
    let h := h.trans (congrArg (op (op x (op (op x y) y))) (congrArg (op (op x (op (op x y) y))) (congrFun (congrArg op (congrFun (congrArg op (congrArg (op (op x (op (op (op (op (op (op x y) y) x) x) x) x))) (ax (op x (op (op (op (op (op (op x y) y) x) x) x) x)) (op (op (op (op x y) y) x) x) x))) (op (op x y) y))) (op (op (op (op x y) y) x) x))))
    let h := h.trans (congrArg (op (op x (op (op x y) y))) (congrArg (op (op x (op (op x y) y))) (congrFun (congrArg op (congrArg (op (op (op x (op (op (op (op (op (op x y) y) x) x) x) x)) (op (op (op (op x y) y) x) x))) (Eq.symm (ax (op (op x (op (op (op (op (op (op x y) y) x) x) x) x)) (op (op (op (op x y) y) x) x)) (op (op x y) y) x)))) (op (op (op (op x y) y) x) x))))
    let h := h.trans (congrArg (op (op x (op (op x y) y))) (congrArg (op (op x (op (op x y) y))) (congrFun (congrArg op (ax (op (op x (op (op (op (op (op (op x y) y) x) x) x) x)) (op (op (op (op x y) y) x) x)) (op x (op (op (op (op (op (op x y) y) x) x) x) x)) (op (op (op (op x y) y) x) x))) (op (op (op (op x y) y) x) x))))
    let h := h.trans (congrArg (op (op x (op (op x y) y))) (congrArg (op (op x (op (op x y) y))) (congrArg (op (op x (op (op (op (op (op (op x y) y) x) x) x) x))) (Eq.symm (ax (op x (op (op (op (op (op (op x y) y) x) x) x) x)) (op (op (op (op x y) y) x) x) x)))))
    let h := h.trans (congrArg (op (op x (op (op x y) y))) (congrArg (op (op x (op (op x y) y))) (ax (op x (op (op (op (op (op (op x y) y) x) x) x) x)) x (op (op (op (op (op (op x y) y) x) x) x) x))))
    let h := h.trans (congrArg (op (op x (op (op x y) y))) (congrArg (op (op x (op (op x y) y))) (Eq.symm (ax (op x (op (op x y) y)) x y))))
    let h := h.trans (congrArg (op (op x (op (op x y) y))) (ax (op x (op (op x y) y)) x (op (op x y) y)))
    let h := h.trans (congrArg (op (op x (op (op x y) y))) (Eq.symm (ax (op x (op (op x y) y)) x y)))
    let h := h.trans (ax (op x (op (op x y) y)) x (op (op x y) y))
    h

/-! ### Compile-Time Zero-Axiom Verification (`#guard_msgs in #print axioms`) -/

/-- info: 'TabulaRasa.Discovered.Atlas.atlas_01' does not depend on any axioms -/
#guard_msgs in
#print axioms atlas_01

/-- info: 'TabulaRasa.Discovered.Atlas.atlas_02' does not depend on any axioms -/
#guard_msgs in
#print axioms atlas_02

/-- info: 'TabulaRasa.Discovered.Atlas.atlas_03' does not depend on any axioms -/
#guard_msgs in
#print axioms atlas_03

/-- info: 'TabulaRasa.Discovered.Atlas.atlas_04' does not depend on any axioms -/
#guard_msgs in
#print axioms atlas_04

/-- info: 'TabulaRasa.Discovered.Atlas.atlas_05' does not depend on any axioms -/
#guard_msgs in
#print axioms atlas_05

/-- info: 'TabulaRasa.Discovered.Atlas.atlas_06' does not depend on any axioms -/
#guard_msgs in
#print axioms atlas_06

/-- info: 'TabulaRasa.Discovered.Atlas.atlas_07' does not depend on any axioms -/
#guard_msgs in
#print axioms atlas_07

/-- info: 'TabulaRasa.Discovered.Atlas.atlas_08' does not depend on any axioms -/
#guard_msgs in
#print axioms atlas_08

/-- info: 'TabulaRasa.Discovered.Atlas.atlas_09' does not depend on any axioms -/
#guard_msgs in
#print axioms atlas_09

/-- info: 'TabulaRasa.Discovered.Atlas.atlas_10' does not depend on any axioms -/
#guard_msgs in
#print axioms atlas_10

/-- info: 'TabulaRasa.Discovered.Atlas.atlas_11' does not depend on any axioms -/
#guard_msgs in
#print axioms atlas_11

/-- info: 'TabulaRasa.Discovered.Atlas.atlas_12' does not depend on any axioms -/
#guard_msgs in
#print axioms atlas_12

/-- info: 'TabulaRasa.Discovered.Atlas.atlas_13' does not depend on any axioms -/
#guard_msgs in
#print axioms atlas_13

/-- info: 'TabulaRasa.Discovered.Atlas.atlas_14' does not depend on any axioms -/
#guard_msgs in
#print axioms atlas_14

/-- info: 'TabulaRasa.Discovered.Atlas.atlas_15' does not depend on any axioms -/
#guard_msgs in
#print axioms atlas_15

end TabulaRasa.Discovered.Atlas

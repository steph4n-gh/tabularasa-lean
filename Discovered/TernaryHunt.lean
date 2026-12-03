/-!
# TabulaRasa v3 — 3-Op Ternary Single-Axiom Hunt (≤4 vars, mod S₃)

Every theorem below is a 100% standalone, **zero-axiom** parametric Lean 4 theorem
(zero Mathlib, zero `sorry`, zero `native_decide`, zero sandbox axioms), verified
against its independently constructed expected type with `Elab.async := false` and
enforced at compile time via `#guard_msgs in #print axioms`.
Each declaration below certifies the displayed representative consequence from the sweep;
full bidirectional (`↔`) package characterizations for these varieties are proved in
`Discovered/TernarySingleAxioms.lean`.

- Symmetry-quotiented laws scanned   : 5000
- Essential finite-model algebras    : 2508
- Certified confluent theories       : 1009
- Proven singleton collapses         : 1222
- Zero-small-model candidates        : 194
- Certified confluent separations    : 0
- Emitted verified discoveries       : 15
-/

namespace TabulaRasa.Discovered.TernaryHunt

/-- Discovery #1 [FULL_ABELIAN_HEAP] | proof_steps = 3, ast = 5 | bounded (12 rules) | essential models (4): Min2(x+y+z), TerAff(3:1x+2y+1z+0), TerAff(5:1x+4y+1z+0), TerAff(7:1x+6y+1z+0) | sweep proved FULL_ABELIAN_HEAP_PACKAGE (MalcevL+MalcevR+ParaAssoc+SymmOut); theorem certifies MalcevL -/
theorem ternary_01 (α : Type) (t : α → α → α → α)
    (ax : ∀ x y z w : α, t x y (t z (t x y w) w) = z) :
    ∀ x y : α, t x y y = x :=
  fun x y =>
    let h := congrArg (t x y) (Eq.symm (ax x y y x))
    let h := h.trans (congrArg (t x y) (congrFun (congrArg (t x) (Eq.symm (ax x y y x))) (t y (t x y x) x)))
    let h := h.trans (ax x y x (t y (t x y x) x))
    h

/-- Discovery #2 [FULL_ABELIAN_HEAP] | proof_steps = 3, ast = 5 | bounded (14 rules) | essential models (4): Min2(x+y+z), TerAff(3:1x+2y+1z+0), TerAff(5:1x+4y+1z+0), TerAff(7:1x+6y+1z+0) | sweep proved FULL_ABELIAN_HEAP_PACKAGE (MalcevL+MalcevR+ParaAssoc+SymmOut); theorem certifies MalcevL (full ↔ in `TernarySingleAxioms.abelian_heap_3op_4var_1255_iff`) -/
theorem ternary_02 (α : Type) (t : α → α → α → α)
    (ax : ∀ x y z w : α, t x (t x y z) (t w y z) = w) :
    ∀ x y : α, t x y y = x :=
  fun x y =>
    let h := congrArg (t x y) (Eq.symm (ax x x x y))
    let h := h.trans (congrFun (congrArg (t x) (Eq.symm (ax x x x y))) (t x (t x x x) (t y x x)))
    let h := h.trans (ax x (t x x x) (t y x x) x)
    h

/-- Discovery #3 [FULL_ABELIAN_HEAP] | proof_steps = 7, ast = 5 | bounded (14 rules) | essential models (4): Min2(x+y+z), TerAff(3:1x+2y+1z+0), TerAff(5:1x+4y+1z+0), TerAff(7:1x+6y+1z+0) | sweep proved FULL_ABELIAN_HEAP_PACKAGE (MalcevL+MalcevR+ParaAssoc+SymmOut); theorem certifies MalcevL -/
theorem ternary_03 (α : Type) (t : α → α → α → α)
    (ax : ∀ x y z w : α, t x y (t y (t x z w) w) = z) :
    ∀ x y : α, t x y y = x :=
  fun x y =>
    let h := congrFun (congrArg (t x) (Eq.symm (ax x x y (t y (t x y x) x)))) y
    let h := h.trans (congrFun (congrArg (t x) (congrArg (t x x) (congrFun (congrArg (t x) (ax x y y x)) (t y (t x y x) x)))) y)
    let h := h.trans (congrFun (congrArg (t x) (congrArg (t x x) (ax x y y x))) y)
    let h := h.trans (Eq.symm (ax x x (t x (t x x y) y) (t (t x (t x x y) y) (t x (t x (t x x y) y) x) x)))
    let h := h.trans (congrArg (t x x) (congrFun (congrArg (t x) (ax x (t x (t x x y) y) (t x (t x x y) y) x)) (t (t x (t x x y) y) (t x (t x (t x x y) y) x) x)))
    let h := h.trans (congrArg (t x x) (ax x (t x (t x x y) y) (t x (t x x y) y) x))
    let h := h.trans (ax x x x y)
    h

/-- Discovery #4 [FULL_ABELIAN_HEAP] | proof_steps = 21, ast = 5 | bounded (17 rules) | essential models (4): Min2(x+y+z), TerAff(3:1x+2y+1z+0), TerAff(5:1x+4y+1z+0), TerAff(7:1x+6y+1z+0) | sweep proved FULL_ABELIAN_HEAP_PACKAGE (MalcevL+MalcevR+ParaAssoc+SymmOut); theorem certifies MalcevL (full ↔ in `TernarySingleAxioms.abelian_heap_3op_4var_1279_iff`) -/
theorem ternary_04 (α : Type) (t : α → α → α → α)
    (ax : ∀ x y z w : α, t x (t y z x) (t w z y) = w) :
    ∀ x y : α, t x y y = x :=
  fun x y =>
    let h := congrFun (congrArg (t x) (Eq.symm (ax (t y x y) x (t y x x) y))) y
    let h := h.trans (congrFun (congrArg (t x) (congrFun (congrArg (t (t y x y)) (ax x y x y)) (t y (t y x x) x))) y)
    let h := h.trans (congrFun (congrArg (t x) (congrArg (t (t y x y) y) (Eq.symm (ax (t (t y (t y x x) x) x y) y x (t y (t y x x) x))))) y)
    let h := h.trans (congrFun (congrArg (t x) (congrFun (congrArg (t (t y x y)) (Eq.symm (ax (t (t y (t y x x) x) x y) y x y))) (t (t (t y (t y x x) x) x y) (t y x (t (t y (t y x x) x) x y)) (t (t y (t y x x) x) x y)))) y)
    let h := h.trans (congrFun (congrArg (t x) (ax (t y x y) (t (t y (t y x x) x) x y) (t y x (t (t y (t y x x) x) x y)) (t (t y (t y x x) x) x y))) y)
    let h := h.trans (congrFun (congrArg (t x) (congrFun (congrFun (congrArg t (Eq.symm (ax (t x (t y x x) x) (t y (t y x x) x) (t x (t y x x) (t y (t y x x) x)) (t y (t y x x) x)))) x) y)) y)
    let h := h.trans (congrFun (congrArg (t x) (congrFun (congrFun (congrArg t (congrFun (congrArg (t (t x (t y x x) x)) (ax (t y (t y x x) x) x (t y x x) x)) (t (t y (t y x x) x) (t x (t y x x) (t y (t y x x) x)) (t y (t y x x) x)))) x) y)) y)
    let h := h.trans (congrFun (congrArg (t x) (congrFun (congrFun (congrArg t (congrArg (t (t x (t y x x) x) x) (ax (t y (t y x x) x) x (t y x x) y))) x) y)) y)
    let h := h.trans (congrFun (congrArg (t x) (congrFun (congrFun (congrArg t (Eq.symm (ax (t x x y) (t (t x (t y x x) x) x y) (t y x (t (t x (t y x x) x) x y)) (t (t x (t y x x) x) x y)))) x) y)) y)
    let h := h.trans (congrFun (congrArg (t x) (congrFun (congrFun (congrArg t (congrFun (congrArg (t (t x x y)) (ax (t (t x (t y x x) x) x y) y x x)) (t (t (t x (t y x x) x) x y) (t y x (t (t x (t y x x) x) x y)) (t (t x (t y x x) x) x y)))) x) y)) y)
    let h := h.trans (congrFun (congrArg (t x) (congrFun (congrFun (congrArg t (congrArg (t (t x x y) x) (ax (t (t x (t y x x) x) x y) y x (t x (t y x x) x)))) x) y)) y)
    let h := h.trans (congrFun (congrArg (t x) (congrFun (congrFun (congrArg t (congrFun (congrArg (t (t x x y)) (Eq.symm (ax x y x x))) (t x (t y x x) x))) x) y)) y)
    let h := h.trans (congrFun (congrArg (t x) (congrFun (congrFun (congrArg t (ax (t x x y) x (t y x x) x)) x) y)) y)
    let h := h.trans (Eq.symm (ax (t x (t x x y) y) (t x (t x x y) y) (t y (t x x y) (t x (t x x y) y)) (t x (t x x y) y)))
    let h := h.trans (congrFun (congrArg (t (t x (t x x y) y)) (ax (t x (t x x y) y) y (t x x y) x)) (t (t x (t x x y) y) (t y (t x x y) (t x (t x x y) y)) (t x (t x x y) y)))
    let h := h.trans (congrArg (t (t x (t x x y) y) x) (ax (t x (t x x y) y) y (t x x y) x))
    let h := h.trans (Eq.symm (ax (t x x x) (t (t x (t x x y) y) x x) (t x x (t (t x (t x x y) y) x x)) (t (t x (t x x y) y) x x)))
    let h := h.trans (congrFun (congrArg (t (t x x x)) (ax (t (t x (t x x y) y) x x) x x x)) (t (t (t x (t x x y) y) x x) (t x x (t (t x (t x x y) y) x x)) (t (t x (t x x y) y) x x)))
    let h := h.trans (congrArg (t (t x x x) x) (ax (t (t x (t x x y) y) x x) x x (t x (t x x y) y)))
    let h := h.trans (congrFun (congrArg (t (t x x x)) (Eq.symm (ax y x x x))) (t x (t x x y) y))
    let h := h.trans (ax (t x x x) y (t x x y) x)
    h

/-- Discovery #5 [FULL_MINORITY] | proof_steps = 5, ast = 5 | bounded (6 rules) | essential models (1): Min2(x+y+z) | FULL_MINORITY_PACKAGE (MalcevL+MalcevR+MinorityMid) -/
theorem ternary_05 (α : Type) (t : α → α → α → α)
    (ax : ∀ x y z w : α, t x x (t y z (t y w z)) = w) :
    ∀ x y : α, t x y x = y :=
  fun x y =>
    let h := Eq.symm (ax x x x (t x y x))
    let h := h.trans (congrArg (t x x) (Eq.symm (ax x (t x y x) (t x y x) (t x x (t x (t x y x) x)))))
    let h := h.trans (congrArg (t x x) (congrArg (t x x) (congrArg (t (t x y x) (t x y x)) (congrArg (t (t x y x) (t x x (t x (t x y x) x))) (Eq.symm (ax (t x y x) x x (t x y x)))))))
    let h := h.trans (congrArg (t x x) (congrArg (t x x) (ax (t x y x) (t x y x) (t x x (t x (t x y x) x)) (t x y x))))
    let h := h.trans (ax x x x y)
    h

/-- Discovery #6 [FULL_PIXLEY] | proof_steps = 5, ast = 5 | certified confluent (4 rules) | essential models (2): B3_178, Pixley3(disc) | FULL_PIXLEY_PACKAGE (MalcevL+MalcevR+PixleyMid) -/
theorem ternary_06 (α : Type) (t : α → α → α → α)
    (ax : ∀ x y z w : α, t x x (t y z (t y w w)) = y) :
    ∀ x y : α, t x y x = x :=
  fun x y =>
    let h := Eq.symm (ax x (t x y x) (t x y x) (t (t x y x) x x))
    let h := h.trans (congrArg (t x x) (ax (t x y x) (t x y x) (t (t x y x) x x) x))
    let h := h.trans (congrArg (t x x) (congrArg (t x y) (Eq.symm (ax x x x (t x x x)))))
    let h := h.trans (congrArg (t x x) (congrArg (t x y) (congrArg (t x x) (ax x x (t x x x) x))))
    let h := h.trans (ax x x y x)
    h

/-- Discovery #7 [FULL_PIXLEY] | proof_steps = 5, ast = 5 | bounded (4 rules) | essential models (2): B3_178, Pixley3(disc) | FULL_PIXLEY_PACKAGE (MalcevL+MalcevR+PixleyMid) -/
theorem ternary_07 (α : Type) (t : α → α → α → α)
    (ax : ∀ x y z w : α, t x x (t y z (t z w z)) = y) :
    ∀ x y : α, t x y x = x :=
  fun x y =>
    let h := Eq.symm (ax x (t x y x) (t x y x) x)
    let h := h.trans (congrArg (t x x) (ax (t x y x) (t x y x) x y))
    let h := h.trans (congrArg (t x x) (Eq.symm (ax x (t x y x) (t x y x) x)))
    let h := h.trans (congrArg (t x x) (congrArg (t x x) (ax (t x y x) (t x y x) x y)))
    let h := h.trans (ax x x x y)
    h

/-- Discovery #8 [FULL_MINORITY] | proof_steps = 5, ast = 5 | bounded (24 rules) | essential models (1): Min2(x+y+z) | FULL_MINORITY_PACKAGE (MalcevL+MalcevR+MinorityMid) -/
theorem ternary_08 (α : Type) (t : α → α → α → α)
    (ax : ∀ x y z w : α, t x y (t x z (t y w z)) = w) :
    ∀ x y : α, t x y x = y :=
  fun x y =>
    let h := congrArg (t x y) (Eq.symm (ax x x x x))
    let h := h.trans (congrArg (t x y) (congrFun (congrArg (t x) (Eq.symm (ax y x (t x x (t x x x)) x))) (t x x (t x x x))))
    let h := h.trans (congrArg (t x y) (congrFun (congrArg (t x) (congrArg (t y x) (congrArg (t y (t x x (t x x x))) (ax x x x x)))) (t x x (t x x x))))
    let h := h.trans (congrArg (t x y) (congrArg (t x (t y x (t y (t x x (t x x x)) x))) (Eq.symm (ax y y x (t x x (t x x x))))))
    let h := h.trans (ax x y (t y x (t y (t x x (t x x x)) x)) y)
    h

/-- Discovery #9 [FULL_MINORITY] | proof_steps = 5, ast = 5 | bounded (22 rules) | essential models (1): Min2(x+y+z) | FULL_MINORITY_PACKAGE (MalcevL+MalcevR+MinorityMid) -/
theorem ternary_09 (α : Type) (t : α → α → α → α)
    (ax : ∀ x y z w : α, t x y (t x z (t w y z)) = w) :
    ∀ x y : α, t x y x = y :=
  fun x y =>
    let h := congrArg (t x y) (Eq.symm (ax x (t y x (t y y x)) y x))
    let h := h.trans (congrArg (t x y) (congrArg (t x (t y x (t y y x))) (congrArg (t x y) (congrArg (t x (t y x (t y y x))) (Eq.symm (ax y y x y))))))
    let h := h.trans (congrArg (t x y) (congrArg (t x (t y x (t y y x))) (ax x y (t y x (t y y x)) y)))
    let h := h.trans (congrArg (t x y) (congrArg (t x (t y x (t y y x))) (Eq.symm (ax y y x y))))
    let h := h.trans (ax x y (t y x (t y y x)) y)
    h

/-- Discovery #10 [FULL_PIXLEY] | proof_steps = 5, ast = 5 | certified confluent (4 rules) | essential models (2): B3_178, Pixley3(disc) | FULL_PIXLEY_PACKAGE (MalcevL+MalcevR+PixleyMid) -/
theorem ternary_10 (α : Type) (t : α → α → α → α)
    (ax : ∀ x y z w : α, t x (t x y x) (t z w w) = z) :
    ∀ x y : α, t x y x = x :=
  fun x y =>
    let h := Eq.symm (ax x y (t x y x) (t (t x y x) (t x y x) (t x y x)))
    let h := h.trans (congrArg (t x (t x y x)) (ax (t x y x) (t x y x) (t x y x) (t x y x)))
    let h := h.trans (Eq.symm (ax x x (t x (t x y x) (t x y x)) (t (t x (t x y x) (t x y x)) (t x (t x y x) (t x y x)) (t x (t x y x) (t x y x)))))
    let h := h.trans (congrArg (t x (t x x x)) (ax (t x (t x y x) (t x y x)) (t x (t x y x) (t x y x)) (t x (t x y x) (t x y x)) (t x (t x y x) (t x y x))))
    let h := h.trans (ax x x x (t x y x))
    h

/-- Discovery #11 [FULL_MINORITY] | proof_steps = 5, ast = 5 | certified confluent (4 rules) | essential models (2): Min2(x+y+z), Minority3_disc | FULL_MINORITY_PACKAGE (MalcevL+MalcevR+MinorityMid) -/
theorem ternary_11 (α : Type) (t : α → α → α → α)
    (ax : ∀ x y z w : α, t x (t y x y) (t z w w) = z) :
    ∀ x y : α, t x y x = y :=
  fun x y =>
    let h := Eq.symm (ax x x (t x y x) (t (t x y x) (t x y x) (t x y x)))
    let h := h.trans (congrArg (t x (t x x x)) (ax (t x y x) (t x y x) (t x y x) (t x y x)))
    let h := h.trans (congrArg (t x (t x x x)) (Eq.symm (ax y x (t x y x) (t (t x y x) (t x y x) (t x y x)))))
    let h := h.trans (congrArg (t x (t x x x)) (congrArg (t y (t x y x)) (ax (t x y x) (t x y x) (t x y x) (t x y x))))
    let h := h.trans (ax x x y (t x y x))
    h

/-- Discovery #12 [FULL_PIXLEY] | proof_steps = 7, ast = 5 | bounded (5 rules) | essential models (2): B3_178, Pixley3(disc) | FULL_PIXLEY_PACKAGE (MalcevL+MalcevR+PixleyMid) -/
theorem ternary_12 (α : Type) (t : α → α → α → α)
    (ax : ∀ x y z w : α, t x x (t y z (t y w z)) = y) :
    ∀ x y : α, t x y x = x :=
  fun x y =>
    let h := Eq.symm (ax x (t x y x) (t x y x) (t (t x y x) x (t (t x y x) x x)))
    let h := h.trans (congrArg (t x x) (congrArg (t (t x y x) (t x y x)) (congrArg (t (t x y x) (t (t x y x) x (t (t x y x) x x))) (Eq.symm (ax (t x y x) (t x y x) x x)))))
    let h := h.trans (congrArg (t x x) (ax (t x y x) (t x y x) (t (t x y x) x (t (t x y x) x x)) (t x y x)))
    let h := h.trans (congrArg (t x x) (Eq.symm (ax x (t x y x) (t x y x) (t (t x y x) x (t (t x y x) x x)))))
    let h := h.trans (congrArg (t x x) (congrArg (t x x) (congrArg (t (t x y x) (t x y x)) (congrArg (t (t x y x) (t (t x y x) x (t (t x y x) x x))) (Eq.symm (ax (t x y x) (t x y x) x x))))))
    let h := h.trans (congrArg (t x x) (congrArg (t x x) (ax (t x y x) (t x y x) (t (t x y x) x (t (t x y x) x x)) (t x y x))))
    let h := h.trans (ax x x x y)
    h

/-- Discovery #13 [FULL_MALCEV] | proof_steps = 3, ast = 5 | bounded (3 rules) | essential models (10): Min2(x+y+z), B3_146, B3_178, B3_182 | FULL_MALCEV_PACKAGE (MalcevL+MalcevR) -/
theorem ternary_13 (α : Type) (t : α → α → α → α)
    (ax : ∀ x y z : α, t x x (t y (t y y z) z) = y) :
    ∀ x y : α, t x x y = y :=
  fun x y =>
    let h := congrArg (t x x) (Eq.symm (ax y y x))
    let h := h.trans (congrArg (t x x) (congrFun (congrArg (t y) (Eq.symm (ax y y x))) (t y (t y y x) x)))
    let h := h.trans (ax x y (t y (t y y x) x))
    h

/-- Discovery #14 [FULL_MALCEV] | proof_steps = 3, ast = 5 | bounded (4 rules) | essential models (5): Min2(x+y+z), Minority3_disc, TerAff(3:1x+2y+1z+0), TerAff(5:1x+4y+1z+0) | FULL_MALCEV_PACKAGE (MalcevL+MalcevR) -/
theorem ternary_14 (α : Type) (t : α → α → α → α)
    (ax : ∀ x y z w : α, t x x (t y (t y z w) w) = z) :
    ∀ x y : α, t x x y = y :=
  fun x y =>
    let h := congrArg (t x x) (Eq.symm (ax y x y x))
    let h := h.trans (congrArg (t x x) (congrFun (congrArg (t y) (Eq.symm (ax y x y x))) (t x (t x y x) x)))
    let h := h.trans (ax x y y (t x (t x y x) x))
    h

/-- Discovery #15 [FULL_MALCEV] | proof_steps = 3, ast = 5 | bounded (3 rules) | essential models (10): Min2(x+y+z), B3_146, B3_178, B3_182 | FULL_MALCEV_PACKAGE (MalcevL+MalcevR) -/
theorem ternary_15 (α : Type) (t : α → α → α → α)
    (ax : ∀ x y z : α, t x x (t y (t z z z) z) = y) :
    ∀ x y : α, t x x y = y :=
  fun x y =>
    let h := congrArg (t x x) (Eq.symm (ax y y x))
    let h := h.trans (congrArg (t x x) (congrFun (congrArg (t y) (Eq.symm (ax (t y (t x x x) x) y x))) (t y (t x x x) x)))
    let h := h.trans (ax x y (t y (t x x x) x))
    h

/-! ### Compile-Time Zero-Axiom Verification (`#guard_msgs in #print axioms`) -/

/-- info: 'TabulaRasa.Discovered.TernaryHunt.ternary_01' does not depend on any axioms -/
#guard_msgs in
#print axioms ternary_01

/-- info: 'TabulaRasa.Discovered.TernaryHunt.ternary_02' does not depend on any axioms -/
#guard_msgs in
#print axioms ternary_02

/-- info: 'TabulaRasa.Discovered.TernaryHunt.ternary_03' does not depend on any axioms -/
#guard_msgs in
#print axioms ternary_03

/-- info: 'TabulaRasa.Discovered.TernaryHunt.ternary_04' does not depend on any axioms -/
#guard_msgs in
#print axioms ternary_04

/-- info: 'TabulaRasa.Discovered.TernaryHunt.ternary_05' does not depend on any axioms -/
#guard_msgs in
#print axioms ternary_05

/-- info: 'TabulaRasa.Discovered.TernaryHunt.ternary_06' does not depend on any axioms -/
#guard_msgs in
#print axioms ternary_06

/-- info: 'TabulaRasa.Discovered.TernaryHunt.ternary_07' does not depend on any axioms -/
#guard_msgs in
#print axioms ternary_07

/-- info: 'TabulaRasa.Discovered.TernaryHunt.ternary_08' does not depend on any axioms -/
#guard_msgs in
#print axioms ternary_08

/-- info: 'TabulaRasa.Discovered.TernaryHunt.ternary_09' does not depend on any axioms -/
#guard_msgs in
#print axioms ternary_09

/-- info: 'TabulaRasa.Discovered.TernaryHunt.ternary_10' does not depend on any axioms -/
#guard_msgs in
#print axioms ternary_10

/-- info: 'TabulaRasa.Discovered.TernaryHunt.ternary_11' does not depend on any axioms -/
#guard_msgs in
#print axioms ternary_11

/-- info: 'TabulaRasa.Discovered.TernaryHunt.ternary_12' does not depend on any axioms -/
#guard_msgs in
#print axioms ternary_12

/-- info: 'TabulaRasa.Discovered.TernaryHunt.ternary_13' does not depend on any axioms -/
#guard_msgs in
#print axioms ternary_13

/-- info: 'TabulaRasa.Discovered.TernaryHunt.ternary_14' does not depend on any axioms -/
#guard_msgs in
#print axioms ternary_14

/-- info: 'TabulaRasa.Discovered.TernaryHunt.ternary_15' does not depend on any axioms -/
#guard_msgs in
#print axioms ternary_15

end TabulaRasa.Discovered.TernaryHunt

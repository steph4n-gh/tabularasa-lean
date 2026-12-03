/-!
# TabulaRasa v3 — Optimal Ternary Single-Axiom Characterizations (`↔`)

100% standalone, **zero-Mathlib, zero-`sorry`, zero-`native_decide`, zero-axiom**
Lean 4 bidirectional (`↔`) single-axiom characterizations of classical universal-algebra
varieties, paired with kernel-certified operator and variable optimality bounds in
`Discovered.TernaryLowerBounds`.

*Literature context:* Existence of single axioms for congruence-permutable, arithmetical,
and congruence-distributive varieties is classical (Prüfer 1924, Baer 1929, Certaine 1943,
Pixley 1963, McKenzie 1970, Padmanabhan & Quackenbush 1973), and automated discovery of short
equational bases builds on the Otter/Prover9/Mace4 tradition (McCune, Padmanabhan, Veroff,
Kunen). The contribution here is a self-contained, zero-axiom Lean 4 formalization of all 9
`↔` equivalences together with complete, machine-checked optimality bounds.

1. **Complete Classification of ALL (3-Op, $\le 3$-Var) Mal'cev Single Axioms:**
   Lexicographically optimal (minimum operators across ALL variable counts = 3 ops; minimum
   variables at 3 ops = 3 vars). Exhaustive Lean-kernel-checked audit
   (`Discovered.TernaryLowerBounds`) across all 2-op laws (all variable counts) and all
   7 $\mathbb{Z}_2$-tree-orbits (= all 12 rooted 3-op trees $\times$ 1,094 restricted-growth
   assignments = 7,658 canonical equations) proves **0** exist at $\le 2$ ops and **exactly 3**
   exist at (3 ops, $\le 3$ vars) modulo outer-argument reversal `(0 ↔ 2)` (6 alpha-canonical
   equations) — all three proved `↔` below:
   - `malcev_3op_3var_M1_iff`: `t x (t x x x) (t y z z) = y`
   - `malcev_3op_3var_M2_iff`: `t x x (t y (t z z z) z) = y`
   - `malcev_3op_3var_M3_iff`: `t x x (t y (t y y z) z) = y`

2. **Lexicographically Optimal (3-Op, 4-Var) Single Axiom for Pixley (Arithmetical) Algebras:**
   - `pixley_3op_4var_iff`: `t x (t x y x) (t z w w) = z`
   - Minimum operators across ALL variable counts (3 ops; 2 ops ruled out in
     `TernaryLowerBounds`), and minimum variables at 3 ops (4 vars; 0 exist at
     (3 ops, $\le 3$ vars) across all 12 rooted trees by `exact_3op_3var_pixley_impossible`).

3. **Lexicographically Optimal (3-Op, 4-Var) Single Axiom for Minority Algebras:**
   - `minority_3op_4var_iff`: `t x (t y x y) (t z w w) = z`
   - Minimum operators across ALL variable counts (3 ops; even ops ruled out by
     `even_op_parity_obstruction`), and minimum variables at 3 ops (4 vars; 0 exist at
     (3 ops, $\le 3$ vars) across all 12 rooted trees by `exact_3op_3var_minority_impossible`).

4. **Lexicographically Optimal (4-Op, 4-Var) Single Axiom for Majority Algebras:**
   - `majority_4op_4var_iff`: `t (t (t x y y) z y) (t y z y) w = y`
   - Minimum operators across ALL variable counts (4 ops; $\le 3$ ops universally impossible
     for ANY variable count by `majority_le3op_impossible_all_vars`), and minimum variables
     at 4 ops (4 vars; 0 exist at (4 ops, $\le 3$ vars) across all 55 rooted trees by
     `exact_4op_3var_majority_impossible`; longer $\ge 5$-op, $\le 3$-var axioms remain open).

5. **Globally Optimal (3-Op, 4-Var) Single Axioms for Abelian Heaps:**
   - `abelian_heap_3op_4var_1255_iff`: `t x (t x y z) (t w y z) = w`
   - `abelian_heap_3op_4var_1279_iff`: `t x (t y z x) (t w z y) = w`
   - **Truly globally optimal over ALL operator counts AND ALL variable counts:**
     (a) no $\le 2$-op single axiom exists for ANY variable count (`even_op_parity_obstruction`
         + `two_sided_app_app_impossible_idempotent`);
     (b) no $\le 3$-variable single axiom exists at **ANY operator count** (proved in Lean via
         the 10-point Steiner Quadruple System `SQS(10)` in `heap_le3var_impossible_all_ops`,
         where every 3 points generate a 4-point Boolean Abelian Heap yet global
         para-associativity fails).

6. **Operator-Minimal 5-Op Single Axiom for Non-Abelian Heaps (`nonabelian_heap_5op_iff`):**
   - `t (t (t y z u) (t (t v x y) z u) v) w w = x` (5 ops, 6 vars)
   - Proved `↔` with `{MalL, MalR, ParaAssoc}` with **ZERO axioms** (covering all heaps,
     including Abelian ones).
   - Matches the 100% Lean-kernel-certified global operator lower bound (**$\ge 5$ ops**:
     `nonabelian_heap_le4op_impossible_all_vars` in `TernarySemanticBounds`, assembling
     `even_op_parity_obstruction` for 2 and 4 ops, `SQS(10)` for 1 op, and
     `heap_3op_impossible_all_vars` / `exact_3op_allvars_nonabelian_heap_impossible` for
     ALL 3-op equations across ALL variable counts) and the `SQS(10)` variable lower bound
     (**$\ge 4$ vars** at any operator count; whether a 4- or 5-variable single axiom exists
     at 5 ops remains open).

Forward proofs for Mal'cev, Pixley, Minority, Majority, and Abelian Heaps were auto-synthesized
by TabulaRasa's KBO unfailing completion engine; `nonabelian_heap_5op_iff` combines a short
equational reduction with TabulaRasa-synthesized core lemmas (`w11_lem_a`, `w11_lem_b`).
Every public theorem in this file passes compile-time `#guard_msgs in #print axioms` with
**ZERO axioms** (`does not depend on any axioms`).
-/

namespace TabulaRasa.Discovered.TernarySingleAxioms

/-! ### Auto-Synthesized Forward Proofs (TabulaRasa v3 KBO Unfailing Completion) -/

theorem m1_malL (α : Type) (t : α → α → α → α)
    (ax : ∀ x y z : α, t x (t x x x) (t y z z) = y) :
    ∀ x y : α, t x y y = x :=
  fun x y =>
    let h := Eq.symm (ax x (t x y y) (t (t x y y) (t x y y) (t x y y)))
    let h := h.trans (congrArg (t x (t x x x)) (ax (t x y y) (t x y y) (t x y y)))
    let h := h.trans (ax x x y)
    h

theorem m1_malR (α : Type) (t : α → α → α → α)
    (ax : ∀ x y z : α, t x (t x x x) (t y z z) = y) :
    ∀ x y : α, t x x y = y :=
  fun x y =>
    let h := congrFun (congrArg (t x) (Eq.symm (ax x x x))) y
    let h := h.trans (congrFun (congrArg (t x) (congrArg (t x (t x x x)) (Eq.symm (ax (t x x x) (t x x x) (t x x x))))) y)
    let h := h.trans (congrFun (congrArg (t x) (ax x (t x x x) (t (t x x x) (t x x x) (t x x x)))) y)
    let h := h.trans (congrArg (t x (t x x x)) (Eq.symm (ax y y y)))
    let h := h.trans (ax x y (t y y y))
    h

theorem m2_malL (α : Type) (t : α → α → α → α)
    (ax : ∀ x y z : α, t x x (t y (t z z z) z) = y) :
    ∀ x y : α, t x y y = x :=
  fun x y =>
    let h := congrFun (congrArg (t x) (Eq.symm (ax y y (t y (t y y y) y)))) y
    let h := h.trans (congrFun (congrArg (t x) (congrArg (t y y) (congrFun (congrArg (t y) (ax (t y (t y y y) y) y y)) (t y (t y y y) y)))) y)
    let h := h.trans (congrFun (congrArg (t x) (congrArg (t y y) (ax y y y))) y)
    let h := h.trans (Eq.symm (ax x (t x (t y y y) y) (t (t x (t y y y) y) (t x x x) x)))
    let h := h.trans (congrArg (t x x) (congrFun (congrArg (t (t x (t y y y) y)) (ax (t (t x (t y y y) y) (t x x x) x) (t x (t y y y) y) x)) (t (t x (t y y y) y) (t x x x) x)))
    let h := h.trans (congrArg (t x x) (ax (t x (t y y y) y) (t x (t y y y) y) x))
    let h := h.trans (ax x x y)
    h

theorem m2_malR (α : Type) (t : α → α → α → α)
    (ax : ∀ x y z : α, t x x (t y (t z z z) z) = y) :
    ∀ x y : α, t x x y = y :=
  fun x y =>
    let h := congrArg (t x x) (Eq.symm (ax y y x))
    let h := h.trans (congrArg (t x x) (congrFun (congrArg (t y) (Eq.symm (ax (t y (t x x x) x) y x))) (t y (t x x x) x)))
    let h := h.trans (ax x y (t y (t x x x) x))
    h

theorem m3_malL (α : Type) (t : α → α → α → α)
    (ax : ∀ x y z : α, t x x (t y (t y y z) z) = y) :
    ∀ x y : α, t x y y = x :=
  fun x y =>
    let h := congrFun (congrArg (t x) (Eq.symm (ax x y (t y (t y y x) x)))) y
    let h := h.trans (congrFun (congrArg (t x) (congrArg (t x x) (congrFun (congrArg (t y) (ax y y x)) (t y (t y y x) x)))) y)
    let h := h.trans (congrFun (congrArg (t x) (congrArg (t x x) (ax y y x))) y)
    let h := h.trans (Eq.symm (ax x (t x (t x x y) y) (t (t x (t x x y) y) (t (t x (t x x y) y) (t x (t x x y) y) x) x)))
    let h := h.trans (congrArg (t x x) (congrFun (congrArg (t (t x (t x x y) y)) (ax (t x (t x x y) y) (t x (t x x y) y) x)) (t (t x (t x x y) y) (t (t x (t x x y) y) (t x (t x x y) y) x) x)))
    let h := h.trans (congrArg (t x x) (ax (t x (t x x y) y) (t x (t x x y) y) x))
    let h := h.trans (ax x x y)
    h

theorem m3_malR (α : Type) (t : α → α → α → α)
    (ax : ∀ x y z : α, t x x (t y (t y y z) z) = y) :
    ∀ x y : α, t x x y = y :=
  fun x y =>
    let h := congrArg (t x x) (Eq.symm (ax y y x))
    let h := h.trans (congrArg (t x x) (congrFun (congrArg (t y) (Eq.symm (ax y y x))) (t y (t y y x) x)))
    let h := h.trans (ax x y (t y (t y y x) x))
    h

theorem pix_malL (α : Type) (t : α → α → α → α)
    (ax : ∀ x y z w : α, t x (t x y x) (t z w w) = z) :
    ∀ x y : α, t x y y = x :=
  fun x y =>
    let h := Eq.symm (ax x x (t x y y) (t (t x y y) (t x y y) (t x y y)))
    let h := h.trans (congrArg (t x (t x x x)) (ax (t x y y) (t x y y) (t x y y) (t x y y)))
    let h := h.trans (ax x x x y)
    h

theorem pix_malR (α : Type) (t : α → α → α → α)
    (ax : ∀ x y z w : α, t x (t x y x) (t z w w) = z) :
    ∀ x y : α, t x x y = y :=
  fun x y =>
    let h := congrFun (congrArg (t x) (Eq.symm (ax x x x (t x x x)))) y
    let h := h.trans (congrFun (congrArg (t x) (congrArg (t x (t x x x)) (ax x x x x))) y)
    let h := h.trans (congrArg (t x (t x (t x x x) x)) (Eq.symm (ax y y y y)))
    let h := h.trans (ax x (t x x x) y (t y y y))
    h

theorem pix_mid (α : Type) (t : α → α → α → α)
    (ax : ∀ x y z w : α, t x (t x y x) (t z w w) = z) :
    ∀ x y : α, t x y x = x :=
  fun x y =>
    let h := Eq.symm (ax x y (t x y x) (t (t x y x) (t x y x) (t x y x)))
    let h := h.trans (congrArg (t x (t x y x)) (ax (t x y x) (t x y x) (t x y x) (t x y x)))
    let h := h.trans (Eq.symm (ax x x (t x (t x y x) (t x y x)) (t (t x (t x y x) (t x y x)) (t x (t x y x) (t x y x)) (t x (t x y x) (t x y x)))))
    let h := h.trans (congrArg (t x (t x x x)) (ax (t x (t x y x) (t x y x)) (t x (t x y x) (t x y x)) (t x (t x y x) (t x y x)) (t x (t x y x) (t x y x))))
    let h := h.trans (ax x x x (t x y x))
    h

theorem min_malL (α : Type) (t : α → α → α → α)
    (ax : ∀ x y z w : α, t x (t y x y) (t z w w) = z) :
    ∀ x y : α, t x y y = x :=
  fun x y =>
    let h := Eq.symm (ax x x (t x y y) (t (t x y y) (t x y y) (t x y y)))
    let h := h.trans (congrArg (t x (t x x x)) (ax (t x y y) (t x y y) (t x y y) (t x y y)))
    let h := h.trans (ax x x x y)
    h

theorem min_malR (α : Type) (t : α → α → α → α)
    (ax : ∀ x y z w : α, t x (t y x y) (t z w w) = z) :
    ∀ x y : α, t x x y = y :=
  fun x y =>
    let h := congrFun (congrArg (t x) (Eq.symm (ax x x x x))) y
    let h := h.trans (congrFun (congrArg (t x) (congrArg (t x (t x x x)) (Eq.symm (ax (t x x x) (t x x x) (t x x x) (t x x x))))) y)
    let h := h.trans (congrFun (congrArg (t x) (ax x x (t x x x) (t (t x x x) (t x x x) (t x x x)))) y)
    let h := h.trans (congrArg (t x (t x x x)) (Eq.symm (ax y y y y)))
    let h := h.trans (ax x x y (t y y y))
    h

theorem min_mid (α : Type) (t : α → α → α → α)
    (ax : ∀ x y z w : α, t x (t y x y) (t z w w) = z) :
    ∀ x y : α, t x y x = y :=
  fun x y =>
    let h := Eq.symm (ax x x (t x y x) (t (t x y x) (t x y x) (t x y x)))
    let h := h.trans (congrArg (t x (t x x x)) (ax (t x y x) (t x y x) (t x y x) (t x y x)))
    let h := h.trans (congrArg (t x (t x x x)) (Eq.symm (ax y x (t x y x) (t (t x y x) (t x y x) (t x y x)))))
    let h := h.trans (congrArg (t x (t x x x)) (congrArg (t y (t x y x)) (ax (t x y x) (t x y x) (t x y x) (t x y x))))
    let h := h.trans (ax x x y (t x y x))
    h

theorem abheap1_malL (α : Type) (t : α → α → α → α)
    (ax : ∀ x y z w : α, t x (t x y z) (t w y z) = w) :
    ∀ x y : α, t x y y = x :=
  fun x y =>
    let h := congrArg (t x y) (Eq.symm (ax x x x y))
    let h := h.trans (congrFun (congrArg (t x) (Eq.symm (ax x x x y))) (t x (t x x x) (t y x x)))
    let h := h.trans (ax x (t x x x) (t y x x) x)
    h

theorem abheap1_malR (α : Type) (t : α → α → α → α)
    (ax : ∀ x y z w : α, t x (t x y z) (t w y z) = w) :
    ∀ x y : α, t x x y = y :=
  fun x y =>
    let h := congrArg (t x x) (Eq.symm (ax y (t y y y) (t (t x x x) y y) y))
    let h := h.trans (congrArg (t x x) (congrFun (congrArg (t y) (ax y y y (t x x x))) (t y (t y y y) (t (t x x x) y y))))
    let h := h.trans (congrArg (t x x) (congrArg (t y (t x x x)) (ax y y y (t x x x))))
    let h := h.trans (congrFun (congrArg (t x) (Eq.symm (ax x x x x))) (t y (t x x x) (t x x x)))
    let h := h.trans (ax x (t x x x) (t x x x) y)
    h

theorem abheap1_paraA (α : Type) (t : α → α → α → α)
    (ax : ∀ x y z w : α, t x (t x y z) (t w y z) = w) :
    ∀ x y z w u : α, t (t x y z) w u = t x y (t z w u) :=
  fun x y z w u =>
    let h := Eq.symm (ax x (t x y z) (t y y z) (t (t x y z) w u))
    let h := h.trans (congrFun (congrArg (t x) (ax x y z y)) (t (t (t x y z) w u) (t x y z) (t y y z)))
    let h := h.trans (congrArg (t x y) (congrArg (t (t (t x y z) w u) (t x y z)) (congrArg (t y y) (Eq.symm (ax z (t z z z) (t (t y y y) z z) z)))))
    let h := h.trans (congrArg (t x y) (congrArg (t (t (t x y z) w u) (t x y z)) (congrArg (t y y) (congrFun (congrArg (t z) (ax z z z (t y y y))) (t z (t z z z) (t (t y y y) z z))))))
    let h := h.trans (congrArg (t x y) (congrArg (t (t (t x y z) w u) (t x y z)) (congrArg (t y y) (congrArg (t z (t y y y)) (ax z z z (t y y y))))))
    let h := h.trans (congrArg (t x y) (congrArg (t (t (t x y z) w u) (t x y z)) (congrFun (congrArg (t y) (Eq.symm (ax y y y y))) (t z (t y y y) (t y y y)))))
    let h := h.trans (congrArg (t x y) (congrArg (t (t (t x y z) w u) (t x y z)) (ax y (t y y y) (t y y y) z)))
    let h := h.trans (congrArg (t x y) (congrArg (t (t (t x y z) w u) (t x y z)) (Eq.symm (ax (t z w u) (t z w u) (t (t (t x y z) w u) w u) z))))
    let h := h.trans (congrArg (t x y) (congrArg (t (t (t x y z) w u) (t x y z)) (congrArg (t (t z w u) (t (t z w u) (t z w u) (t (t (t x y z) w u) w u))) (ax z w u (t (t x y z) w u)))))
    let h := h.trans (congrArg (t x y) (congrArg (t (t (t x y z) w u) (t x y z)) (congrFun (congrArg (t (t z w u)) (congrArg (t (t z w u) (t z w u)) (Eq.symm (ax (t (t (t x y z) w u) w u) (t (t (t (t x y z) w u) w u) (t (t (t x y z) w u) w u) (t (t (t x y z) w u) w u)) (t (t (t z w u) (t z w u) (t z w u)) (t (t (t x y z) w u) w u) (t (t (t x y z) w u) w u)) (t (t (t x y z) w u) w u))))) (t (t x y z) w u))))
    let h := h.trans (congrArg (t x y) (congrArg (t (t (t x y z) w u) (t x y z)) (congrFun (congrArg (t (t z w u)) (congrArg (t (t z w u) (t z w u)) (congrFun (congrArg (t (t (t (t x y z) w u) w u)) (ax (t (t (t x y z) w u) w u) (t (t (t x y z) w u) w u) (t (t (t x y z) w u) w u) (t (t z w u) (t z w u) (t z w u)))) (t (t (t (t x y z) w u) w u) (t (t (t (t x y z) w u) w u) (t (t (t x y z) w u) w u) (t (t (t x y z) w u) w u)) (t (t (t z w u) (t z w u) (t z w u)) (t (t (t x y z) w u) w u) (t (t (t x y z) w u) w u)))))) (t (t x y z) w u))))
    let h := h.trans (congrArg (t x y) (congrArg (t (t (t x y z) w u) (t x y z)) (congrFun (congrArg (t (t z w u)) (congrArg (t (t z w u) (t z w u)) (congrArg (t (t (t (t x y z) w u) w u) (t (t z w u) (t z w u) (t z w u))) (ax (t (t (t x y z) w u) w u) (t (t (t x y z) w u) w u) (t (t (t x y z) w u) w u) (t (t z w u) (t z w u) (t z w u)))))) (t (t x y z) w u))))
    let h := h.trans (congrArg (t x y) (congrArg (t (t (t x y z) w u) (t x y z)) (congrFun (congrArg (t (t z w u)) (congrFun (congrArg (t (t z w u)) (Eq.symm (ax (t z w u) (t z w u) (t z w u) (t z w u)))) (t (t (t (t x y z) w u) w u) (t (t z w u) (t z w u) (t z w u)) (t (t z w u) (t z w u) (t z w u))))) (t (t x y z) w u))))
    let h := h.trans (congrArg (t x y) (congrArg (t (t (t x y z) w u) (t x y z)) (congrFun (congrArg (t (t z w u)) (ax (t z w u) (t (t z w u) (t z w u) (t z w u)) (t (t z w u) (t z w u) (t z w u)) (t (t (t x y z) w u) w u))) (t (t x y z) w u))))
    let h := h.trans (congrArg (t x y) (congrFun (congrArg (t (t (t x y z) w u)) (Eq.symm (ax (t (t x y z) w u) w u (t x y z)))) (t (t z w u) (t (t (t x y z) w u) w u) (t (t x y z) w u))))
    let h := h.trans (congrArg (t x y) (ax (t (t x y z) w u) (t (t (t x y z) w u) w u) (t (t x y z) w u) (t z w u)))
    h

theorem abheap1_symO (α : Type) (t : α → α → α → α)
    (ax : ∀ x y z w : α, t x (t x y z) (t w y z) = w) :
    ∀ x y z : α, t x y z = t z y x :=
  fun x y z =>
    let h := Eq.symm (ax z (t (t x y z) y z) (t x y z) (t x y z))
    let h := h.trans (congrArg (t z (t z (t (t x y z) y z) (t x y z))) (ax (t x y z) y z x))
    let h := h.trans (congrFun (congrArg (t z) (congrArg (t z (t (t x y z) y z)) (Eq.symm (ax y y z (t x y z))))) x)
    let h := h.trans (congrFun (congrArg (t z) (congrArg (t z (t (t x y z) y z)) (congrFun (congrArg (t y) (congrArg (t y y) (Eq.symm (ax z (t z z z) (t (t y y y) z z) z)))) (t (t x y z) y z)))) x)
    let h := h.trans (congrFun (congrArg (t z) (congrArg (t z (t (t x y z) y z)) (congrFun (congrArg (t y) (congrArg (t y y) (congrFun (congrArg (t z) (ax z z z (t y y y))) (t z (t z z z) (t (t y y y) z z))))) (t (t x y z) y z)))) x)
    let h := h.trans (congrFun (congrArg (t z) (congrArg (t z (t (t x y z) y z)) (congrFun (congrArg (t y) (congrArg (t y y) (congrArg (t z (t y y y)) (ax z z z (t y y y))))) (t (t x y z) y z)))) x)
    let h := h.trans (congrFun (congrArg (t z) (congrArg (t z (t (t x y z) y z)) (congrFun (congrArg (t y) (congrFun (congrArg (t y) (Eq.symm (ax y y y y))) (t z (t y y y) (t y y y)))) (t (t x y z) y z)))) x)
    let h := h.trans (congrFun (congrArg (t z) (congrArg (t z (t (t x y z) y z)) (congrFun (congrArg (t y) (ax y (t y y y) (t y y y) z)) (t (t x y z) y z)))) x)
    let h := h.trans (congrFun (congrArg (t z) (congrFun (congrArg (t z) (Eq.symm (ax z (t z z z) (t z z z) (t (t x y z) y z)))) (t y z (t (t x y z) y z)))) x)
    let h := h.trans (congrFun (congrArg (t z) (congrFun (congrArg (t z) (congrFun (congrArg (t z) (ax z z z z)) (t (t (t x y z) y z) (t z z z) (t z z z)))) (t y z (t (t x y z) y z)))) x)
    let h := h.trans (congrFun (congrArg (t z) (congrFun (congrArg (t z) (congrArg (t z z) (congrArg (t (t (t x y z) y z) (t z z z)) (Eq.symm (ax (t (t x y z) y z) (t (t x y z) y z) (t (t x y z) y z) (t z z z)))))) (t y z (t (t x y z) y z)))) x)
    let h := h.trans (congrFun (congrArg (t z) (congrFun (congrArg (t z) (congrArg (t z z) (congrFun (congrArg (t (t (t x y z) y z)) (Eq.symm (ax (t (t x y z) y z) (t (t x y z) y z) (t (t x y z) y z) (t z z z)))) (t (t (t x y z) y z) (t (t (t x y z) y z) (t (t x y z) y z) (t (t x y z) y z)) (t (t z z z) (t (t x y z) y z) (t (t x y z) y z)))))) (t y z (t (t x y z) y z)))) x)
    let h := h.trans (congrFun (congrArg (t z) (congrFun (congrArg (t z) (congrArg (t z z) (ax (t (t x y z) y z) (t (t (t x y z) y z) (t (t x y z) y z) (t (t x y z) y z)) (t (t z z z) (t (t x y z) y z) (t (t x y z) y z)) (t (t x y z) y z)))) (t y z (t (t x y z) y z)))) x)
    let h := h.trans (congrFun (congrArg (t z) (ax z z (t (t x y z) y z) y)) x)
    h

theorem abheap2_malL (α : Type) (t : α → α → α → α)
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

theorem abheap2_malR (α : Type) (t : α → α → α → α)
    (ax : ∀ x y z w : α, t x (t y z x) (t w z y) = w) :
    ∀ x y : α, t x x y = y :=
  fun x y =>
    let h := congrFun (congrFun (congrArg t (Eq.symm (ax (t x x y) x (t y x x) x))) x) y
    let h := h.trans (congrFun (congrFun (congrArg t (congrFun (congrArg (t (t x x y)) (ax x y x x)) (t x (t y x x) x))) x) y)
    let h := h.trans (congrFun (congrFun (congrArg t (congrArg (t (t x x y) x) (Eq.symm (ax (t (t x (t y x x) x) x y) y x (t x (t y x x) x))))) x) y)
    let h := h.trans (congrFun (congrFun (congrArg t (congrFun (congrArg (t (t x x y)) (Eq.symm (ax (t (t x (t y x x) x) x y) y x x))) (t (t (t x (t y x x) x) x y) (t y x (t (t x (t y x x) x) x y)) (t (t x (t y x x) x) x y)))) x) y)
    let h := h.trans (congrFun (congrFun (congrArg t (ax (t x x y) (t (t x (t y x x) x) x y) (t y x (t (t x (t y x x) x) x y)) (t (t x (t y x x) x) x y))) x) y)
    let h := h.trans (congrFun (congrFun (congrArg t (congrArg (t (t x (t y x x) x) x) (Eq.symm (ax (t y (t y x x) x) x (t y x x) y)))) x) y)
    let h := h.trans (congrFun (congrFun (congrArg t (congrFun (congrArg (t (t x (t y x x) x)) (Eq.symm (ax (t y (t y x x) x) x (t y x x) x))) (t (t y (t y x x) x) (t x (t y x x) (t y (t y x x) x)) (t y (t y x x) x)))) x) y)
    let h := h.trans (congrFun (congrFun (congrArg t (ax (t x (t y x x) x) (t y (t y x x) x) (t x (t y x x) (t y (t y x x) x)) (t y (t y x x) x))) x) y)
    let h := h.trans (Eq.symm (ax (t y x y) (t (t y (t y x x) x) x y) (t y x (t (t y (t y x x) x) x y)) (t (t y (t y x x) x) x y)))
    let h := h.trans (congrFun (congrArg (t (t y x y)) (ax (t (t y (t y x x) x) x y) y x y)) (t (t (t y (t y x x) x) x y) (t y x (t (t y (t y x x) x) x y)) (t (t y (t y x x) x) x y)))
    let h := h.trans (congrArg (t (t y x y) y) (ax (t (t y (t y x x) x) x y) y x (t y (t y x x) x)))
    let h := h.trans (congrFun (congrArg (t (t y x y)) (Eq.symm (ax x y x y))) (t y (t y x x) x))
    let h := h.trans (ax (t y x y) x (t y x x) y)
    h

theorem abheap2_paraA (α : Type) (t : α → α → α → α)
    (ax : ∀ x y z w : α, t x (t y z x) (t w z y) = w) :
    ∀ x y z w u : α, t (t x y z) w u = t x y (t z w u) :=
  fun x y z w u =>
    let h := Eq.symm (ax x z (t x y z) (t (t x y z) w u))
    let h := h.trans (congrArg (t x (t z (t x y z) x)) (congrArg (t (t (t x y z) w u) (t x y z)) (Eq.symm (ax (t z w u) u w z))))
    let h := h.trans (congrArg (t x (t z (t x y z) x)) (congrFun (congrArg (t (t (t x y z) w u)) (Eq.symm (ax (t z w u) u w (t x y z)))) (t (t z w u) (t u w (t z w u)) (t z w u))))
    let h := h.trans (congrArg (t x (t z (t x y z) x)) (ax (t (t x y z) w u) (t z w u) (t u w (t z w u)) (t z w u)))
    let h := h.trans (congrFun (congrArg (t x) (congrArg (t z (t x y z)) (Eq.symm (ax (t x y x) y (t x y y) x)))) (t z w u))
    let h := h.trans (congrFun (congrArg (t x) (congrArg (t z (t x y z)) (congrFun (congrArg (t (t x y x)) (ax y x y x)) (t x (t x y y) y)))) (t z w u))
    let h := h.trans (congrFun (congrArg (t x) (congrArg (t z (t x y z)) (congrArg (t (t x y x) x) (Eq.symm (ax (t (t x (t x y y) y) y x) x y (t x (t x y y) y)))))) (t z w u))
    let h := h.trans (congrFun (congrArg (t x) (congrArg (t z (t x y z)) (congrFun (congrArg (t (t x y x)) (Eq.symm (ax (t (t x (t x y y) y) y x) x y x))) (t (t (t x (t x y y) y) y x) (t x y (t (t x (t x y y) y) y x)) (t (t x (t x y y) y) y x))))) (t z w u))
    let h := h.trans (congrFun (congrArg (t x) (congrArg (t z (t x y z)) (ax (t x y x) (t (t x (t x y y) y) y x) (t x y (t (t x (t x y y) y) y x)) (t (t x (t x y y) y) y x)))) (t z w u))
    let h := h.trans (congrFun (congrArg (t x) (congrArg (t z (t x y z)) (congrFun (congrFun (congrArg t (Eq.symm (ax (t y (t x y y) y) (t x (t x y y) y) (t y (t x y y) (t x (t x y y) y)) (t x (t x y y) y)))) y) x))) (t z w u))
    let h := h.trans (congrFun (congrArg (t x) (congrArg (t z (t x y z)) (congrFun (congrFun (congrArg t (congrFun (congrArg (t (t y (t x y y) y)) (ax (t x (t x y y) y) y (t x y y) y)) (t (t x (t x y y) y) (t y (t x y y) (t x (t x y y) y)) (t x (t x y y) y)))) y) x))) (t z w u))
    let h := h.trans (congrFun (congrArg (t x) (congrArg (t z (t x y z)) (congrFun (congrFun (congrArg t (congrArg (t (t y (t x y y) y) y) (ax (t x (t x y y) y) y (t x y y) x))) y) x))) (t z w u))
    let h := h.trans (congrFun (congrArg (t x) (congrArg (t z (t x y z)) (congrFun (congrFun (congrArg t (Eq.symm (ax (t y y x) (t (t y (t x y y) y) y x) (t x y (t (t y (t x y y) y) y x)) (t (t y (t x y y) y) y x)))) y) x))) (t z w u))
    let h := h.trans (congrFun (congrArg (t x) (congrArg (t z (t x y z)) (congrFun (congrFun (congrArg t (congrFun (congrArg (t (t y y x)) (ax (t (t y (t x y y) y) y x) x y y)) (t (t (t y (t x y y) y) y x) (t x y (t (t y (t x y y) y) y x)) (t (t y (t x y y) y) y x)))) y) x))) (t z w u))
    let h := h.trans (congrFun (congrArg (t x) (congrArg (t z (t x y z)) (congrFun (congrFun (congrArg t (congrArg (t (t y y x) y) (ax (t (t y (t x y y) y) y x) x y (t y (t x y y) y)))) y) x))) (t z w u))
    let h := h.trans (congrFun (congrArg (t x) (congrArg (t z (t x y z)) (congrFun (congrFun (congrArg t (congrFun (congrArg (t (t y y x)) (Eq.symm (ax y x y y))) (t y (t x y y) y))) y) x))) (t z w u))
    let h := h.trans (congrFun (congrArg (t x) (congrArg (t z (t x y z)) (congrFun (congrFun (congrArg t (ax (t y y x) y (t x y y) y)) y) x))) (t z w u))
    let h := h.trans (congrFun (congrArg (t x) (ax z x y y)) (t z w u))
    h

theorem abheap2_symO (α : Type) (t : α → α → α → α)
    (ax : ∀ x y z w : α, t x (t y z x) (t w z y) = w) :
    ∀ x y z : α, t x y z = t z y x :=
  fun x y z =>
    let h := Eq.symm (ax x x z (t x y z))
    let h := h.trans (congrArg (t x (t x z x)) (congrArg (t (t x y z) z) (Eq.symm (ax z x y x))))
    let h := h.trans (congrArg (t x (t x z x)) (Eq.symm (ax (t x y x) (t x y x) (t x y z) (t (t x y z) z (t z (t x y z) (t x y x))))))
    let h := h.trans (congrArg (t x (t x z x)) (congrArg (t (t x y x) (t (t x y x) (t x y z) (t x y x))) (congrArg (t (t (t x y z) z (t z (t x y z) (t x y x))) (t x y z)) (Eq.symm (ax (t (t x y x) z (t z (t x y z) (t x y x))) (t z (t x y z) (t x y x)) z (t x y x))))))
    let h := h.trans (congrArg (t x (t x z x)) (congrArg (t (t x y x) (t (t x y x) (t x y z) (t x y x))) (congrFun (congrArg (t (t (t x y z) z (t z (t x y z) (t x y x)))) (Eq.symm (ax (t (t x y x) z (t z (t x y z) (t x y x))) (t z (t x y z) (t x y x)) z (t x y z)))) (t (t (t x y x) z (t z (t x y z) (t x y x))) (t (t z (t x y z) (t x y x)) z (t (t x y x) z (t z (t x y z) (t x y x)))) (t (t x y x) z (t z (t x y z) (t x y x)))))))
    let h := h.trans (congrArg (t x (t x z x)) (congrArg (t (t x y x) (t (t x y x) (t x y z) (t x y x))) (ax (t (t x y z) z (t z (t x y z) (t x y x))) (t (t x y x) z (t z (t x y z) (t x y x))) (t (t z (t x y z) (t x y x)) z (t (t x y x) z (t z (t x y z) (t x y x)))) (t (t x y x) z (t z (t x y z) (t x y x))))))
    let h := h.trans (congrArg (t x (t x z x)) (congrFun (congrArg (t (t x y x)) (Eq.symm (ax (t z (t x y z) (t x y x)) (t (t x y x) (t x y z) (t x y x)) (t (t x y x) (t x y z) (t (t x y x) (t x y z) (t x y x))) (t (t x y x) (t x y z) (t x y x))))) (t (t x y x) z (t z (t x y z) (t x y x)))))
    let h := h.trans (congrArg (t x (t x z x)) (congrFun (congrArg (t (t x y x)) (congrFun (congrArg (t (t z (t x y z) (t x y x))) (ax (t (t x y x) (t x y z) (t x y x)) (t x y x) (t x y z) z)) (t (t (t x y x) (t x y z) (t x y x)) (t (t x y x) (t x y z) (t (t x y x) (t x y z) (t x y x))) (t (t x y x) (t x y z) (t x y x))))) (t (t x y x) z (t z (t x y z) (t x y x)))))
    let h := h.trans (congrArg (t x (t x z x)) (congrFun (congrArg (t (t x y x)) (congrArg (t (t z (t x y z) (t x y x)) z) (ax (t (t x y x) (t x y z) (t x y x)) (t x y x) (t x y z) (t x y x)))) (t (t x y x) z (t z (t x y z) (t x y x)))))
    let h := h.trans (congrArg (t x (t x z x)) (ax (t x y x) (t z (t x y z) (t x y x)) z (t x y x)))
    let h := h.trans (congrArg (t x (t x z x)) (Eq.symm (ax (t z y x) (t x y x) (t x y (t x y x)) (t x y x))))
    let h := h.trans (congrArg (t x (t x z x)) (congrFun (congrArg (t (t z y x)) (ax (t x y x) x y z)) (t (t x y x) (t x y (t x y x)) (t x y x))))
    let h := h.trans (congrArg (t x (t x z x)) (congrArg (t (t z y x) z) (ax (t x y x) x y x)))
    let h := h.trans (ax x x z (t z y x))
    h


/-! ### TabulaRasa-Discovered 4-Step Backward Proofs for Abelian Heaps (Zero Axioms) -/

private theorem abelian_heap_backward_1255 (α : Type) (t : α → α → α → α)
    (hL : ∀ x y : α, t x y y = x)
    (hPA : ∀ x y z w u : α, t (t x y z) w u = t x y (t z w u))
    (hS : ∀ x y z : α, t x y z = t z y x) :
    ∀ x y z w : α, t x (t x y z) (t w y z) = w := fun x y z w =>
  calc t x (t x y z) (t w y z)
      = t (t x (t x y z) w) y z := (hPA x (t x y z) w y z).symm
    _ = t (t w (t x y z) x) y z := congrFun (congrFun (congrArg t (hS x (t x y z) w)) y) z
    _ = t w (t x y z) (t x y z) := hPA w (t x y z) x y z
    _ = w                       := hL w (t x y z)

private theorem abelian_heap_backward_1279 (α : Type) (t : α → α → α → α)
    (hR : ∀ x y : α, t x x y = y)
    (hPA : ∀ x y z w u : α, t (t x y z) w u = t x y (t z w u))
    (hS : ∀ x y z : α, t x y z = t z y x) :
    ∀ x y z w : α, t x (t y z x) (t w z y) = w := fun x y z w =>
  calc t x (t y z x) (t w z y)
      = t (t x (t y z x) w) z y := (hPA x (t y z x) w z y).symm
    _ = t y z (t x (t y z x) w) := hS (t x (t y z x) w) z y
    _ = t (t y z x) (t y z x) w := (hPA y z x (t y z x) w).symm
    _ = w                       := hR (t y z x) w

/-! ### Complete Zero-Axiom Bidirectional (`↔`) Single-Axiom Theorems -/

/-- Mal'cev M1 (3 ops, 3 vars — branched): exact `↔` characterization of Mal'cev algebras. -/
theorem malcev_3op_3var_M1_iff (α : Type) (t : α → α → α → α) :
    (∀ x y z : α, t x (t x x x) (t y z z) = y) ↔
    ((∀ x y : α, t x y y = x) ∧ (∀ x y : α, t x x y = y)) := by
  constructor
  · intro ax
    exact ⟨m1_malL α t ax, m1_malR α t ax⟩
  · rintro ⟨hL, hR⟩ x y z
    rw [hL x x, hL y z, hR x y]

/-- Mal'cev M2 (3 ops, 3 vars — nested): exact `↔` characterization of Mal'cev algebras. -/
theorem malcev_3op_3var_M2_iff (α : Type) (t : α → α → α → α) :
    (∀ x y z : α, t x x (t y (t z z z) z) = y) ↔
    ((∀ x y : α, t x y y = x) ∧ (∀ x y : α, t x x y = y)) := by
  constructor
  · intro ax
    exact ⟨m2_malL α t ax, m2_malR α t ax⟩
  · rintro ⟨hL, hR⟩ x y z
    rw [hL z z, hL y z, hR x y]

/-- Mal'cev M3 (3 ops, 3 vars — nested): exact `↔` characterization of Mal'cev algebras. -/
theorem malcev_3op_3var_M3_iff (α : Type) (t : α → α → α → α) :
    (∀ x y z : α, t x x (t y (t y y z) z) = y) ↔
    ((∀ x y : α, t x y y = x) ∧ (∀ x y : α, t x x y = y)) := by
  constructor
  · intro ax
    exact ⟨m3_malL α t ax, m3_malR α t ax⟩
  · rintro ⟨hL, hR⟩ x y z
    rw [hR y z, hL y z, hR x y]

/-- Pixley / Arithmetical (optimal 3 ops, 4 vars): exact `↔` characterization of Pixley algebras. -/
theorem pixley_3op_4var_iff (α : Type) (t : α → α → α → α) :
    (∀ x y z w : α, t x (t x y x) (t z w w) = z) ↔
    ((∀ x y : α, t x y y = x) ∧ (∀ x y : α, t x x y = y) ∧ (∀ x y : α, t x y x = x)) := by
  constructor
  · intro ax
    exact ⟨pix_malL α t ax, pix_malR α t ax, pix_mid α t ax⟩
  · rintro ⟨hL, hR, hP⟩ x y z w
    rw [hP x y, hL z w, hR x z]

theorem maj4_maj1 (α : Type) (t : α → α → α → α)
    (ax : ∀ x y z w : α, t (t (t x y y) z y) (t y z y) w = y) :
    ∀ x y : α, t x x y = x :=
  fun x y =>
    let h := congrFun (congrFun (congrArg t (Eq.symm (ax (t x x x) x (t x x x) x))) x) y
    let h := h.trans (congrFun (congrFun (congrArg t (congrFun (congrFun (congrArg t (ax x x x x)) (t x (t x x x) x)) x)) x) y)
    let h := h.trans (congrFun (congrFun (congrArg t (congrFun (congrFun (congrArg t (Eq.symm (ax x x (t x (t x x x) x) x))) (t x (t x x x) x)) x)) x) y)
    let h := h.trans (congrFun (congrFun (congrArg t (congrFun (congrFun (congrArg t (congrFun (congrArg (t (t (t x x x) (t x (t x x x) x) x)) (congrFun (congrFun (congrArg t (Eq.symm (ax x x x x))) (t x (t x x x) x)) x)) x)) (t x (t x x x) x)) x)) x) y)
    let h := h.trans (congrFun (congrFun (congrArg t (congrFun (congrFun (congrArg t (congrFun (congrArg (t (t (t x x x) (t x (t x x x) x) x)) (ax (t x x x) x (t x x x) x)) x)) (t x (t x x x) x)) x)) x) y)
    let h := h.trans (congrFun (congrArg (t (t (t (t (t x x x) (t x (t x x x) x) x) x x) (t x (t x x x) x) x)) (Eq.symm (ax (t x x x) x (t x x x) x))) y)
    let h := h.trans (congrFun (congrArg (t (t (t (t (t x x x) (t x (t x x x) x) x) x x) (t x (t x x x) x) x)) (congrFun (congrFun (congrArg t (ax x x x x)) (t x (t x x x) x)) x)) y)
    let h := h.trans (ax (t (t x x x) (t x (t x x x) x) x) x (t x (t x x x) x) y)
    h

/-- Majority (optimal 4 ops, 4 vars): exact `↔` characterization of Majority algebras. -/
theorem majority_4op_4var_iff (α : Type) (t : α → α → α → α) :
    (∀ x y z w : α, t (t (t x y y) z y) (t y z y) w = y) ↔
    ((∀ x y : α, t x x y = x) ∧ (∀ x y : α, t x y x = x) ∧ (∀ x y : α, t x y y = y)) := by
  constructor
  · intro ax
    have h1 : ∀ x y : α, t x x y = x := maj4_maj1 α t ax
    have h2 : ∀ x y : α, t x y x = x := fun x y =>
      calc t x y x
          = t (t x y x) (t x y x) x       := (h1 (t x y x) x).symm
        _ = t (t (t x x x) y x) (t x y x) x := by rw [h1 x x]
        _ = x                             := ax x x y x
    have h3 : ∀ x y : α, t x y y = y := fun x y =>
      let u := t x y y
      calc u
          = t u y u                       := (h2 u y).symm
        _ = t (t u u y) (t y u y) u       := by rw [h1 u y, h2 y u]
        _ = y                             := ax x y u u
    exact ⟨h1, h2, h3⟩
  · rintro ⟨h1, h2, h3⟩ x y z w
    rw [h3 x y, h2 y z, h1 y w]

/-- Minority (optimal 3 ops, 4 vars): exact `↔` characterization of Minority algebras. -/
theorem minority_3op_4var_iff (α : Type) (t : α → α → α → α) :
    (∀ x y z w : α, t x (t y x y) (t z w w) = z) ↔
    ((∀ x y : α, t x y y = x) ∧ (∀ x y : α, t x x y = y) ∧ (∀ x y : α, t x y x = y)) := by
  constructor
  · intro ax
    exact ⟨min_malL α t ax, min_malR α t ax, min_mid α t ax⟩
  · rintro ⟨hL, hR, hM⟩ x y z w
    rw [hM y x, hL z w, hR x z]

/-- Abelian Heap #1 (optimal 3 ops, 4 vars): exact `↔` characterization of Abelian Heaps. -/
theorem abelian_heap_3op_4var_1255_iff (α : Type) (t : α → α → α → α) :
    (∀ x y z w : α, t x (t x y z) (t w y z) = w) ↔
    ((∀ x y : α, t x y y = x) ∧
     (∀ x y : α, t x x y = y) ∧
     (∀ x y z w u : α, t (t x y z) w u = t x y (t z w u)) ∧
     (∀ x y z : α, t x y z = t z y x)) := by
  constructor
  · intro ax
    exact ⟨abheap1_malL α t ax, abheap1_malR α t ax, abheap1_paraA α t ax, abheap1_symO α t ax⟩
  · rintro ⟨hL, _, hPA, hS⟩
    exact abelian_heap_backward_1255 α t hL hPA hS

/-- Abelian Heap #2 (optimal 3 ops, 4 vars): exact `↔` characterization of Abelian Heaps. -/
theorem abelian_heap_3op_4var_1279_iff (α : Type) (t : α → α → α → α) :
    (∀ x y z w : α, t x (t y z x) (t w z y) = w) ↔
    ((∀ x y : α, t x y y = x) ∧
     (∀ x y : α, t x x y = y) ∧
     (∀ x y z w u : α, t (t x y z) w u = t x y (t z w u)) ∧
     (∀ x y z : α, t x y z = t z y x)) := by
  constructor
  · intro ax
    exact ⟨abheap2_malL α t ax, abheap2_malR α t ax, abheap2_paraA α t ax, abheap2_symO α t ax⟩
  · rintro ⟨_, hR, hPA, hS⟩
    exact abelian_heap_backward_1279 α t hR hPA hS

private theorem w11_lem_a {α : Type} (t : α → α → α → α) (f P : α → α)
    (h1 : ∀ a b : α, t a b b = f a)
    (hP : ∀ a : α, f (P a) = a)
    (hU : ∀ x y v : α, f (t (f y) (f (t v x y)) v) = x)
    (hE4 : ∀ x y z u : α, t x z u = f (t x y (t y z u))) :
    ∀ x y : α, t x (f y) y = x :=
fun x y =>
  Eq.trans
    (Eq.trans
      (Eq.trans
        (Eq.trans
          (Eq.trans
            (Eq.trans
              (Eq.trans
                (Eq.trans
                  (Eq.trans
                    (Eq.trans
                      (Eq.trans
                        (Eq.trans
                          (Eq.trans
                            (Eq.trans
                              (Eq.trans
                                (Eq.trans
                                  (Eq.trans
                                    (Eq.trans
                                      (Eq.trans
                                        (Eq.trans
                                          (Eq.trans
                                            (Eq.trans
                                              (Eq.trans
                                                (Eq.trans
                                                  (Eq.trans
                                                    (Eq.trans
                                                      (Eq.trans
                                                        (Eq.trans
                                                          (Eq.trans
                                                            (Eq.trans
                                                              (Eq.trans
                                                                (Eq.trans
                                                                  (Eq.trans
                                                                    (Eq.trans
                                                                      (Eq.trans
                                                                        (Eq.trans
                                                                          (Eq.trans
                                                                            (Eq.trans
                                                                              (Eq.trans
                                                                                (Eq.trans
                                                                                  (Eq.trans
                                                                                    (Eq.trans
                                                                                      (Eq.trans
                                                                                        (Eq.trans
                                                                                          (Eq.trans
                                                                                            (Eq.trans
                                                                                              (congrArg
                                                                                                (t x
                                                                                                  (f y))
                                                                                                (Eq.symm
                                                                                                  (hP y)))
                                                                                              (congrArg
                                                                                                (t x
                                                                                                  (f y))
                                                                                                (congrArg f
                                                                                                  (Eq.symm
                                                                                                    (hU
                                                                                                      (P y) y
                                                                                                      y)))))
                                                                                            (congrArg
                                                                                              (t x
                                                                                                (f y))
                                                                                              (congrArg f
                                                                                                (congrArg f
                                                                                                  (congrFun
                                                                                                    (congrArg
                                                                                                      (t
                                                                                                        (f y))
                                                                                                      (congrArg
                                                                                                        f
                                                                                                        (congrArg
                                                                                                          (t y
                                                                                                            (P
                                                                                                              y))
                                                                                                          (Eq.symm
                                                                                                            (hP
                                                                                                              y)))))
                                                                                                    y)))))
                                                                                          (congrArg
                                                                                            (t x (f y))
                                                                                            (congrArg f
                                                                                              (congrArg f
                                                                                                (congrFun
                                                                                                  (congrArg
                                                                                                    (t
                                                                                                      (f y))
                                                                                                    (congrArg f
                                                                                                      (congrArg
                                                                                                        (t y
                                                                                                          (P y))
                                                                                                        (Eq.symm
                                                                                                          (h1
                                                                                                            (P
                                                                                                              y)
                                                                                                            y)))))
                                                                                                  y)))))
                                                                                        (congrArg
                                                                                          (t x (f y))
                                                                                          (congrArg f
                                                                                            (congrArg f
                                                                                              (congrFun
                                                                                                (congrArg
                                                                                                  (t
                                                                                                    (f y))
                                                                                                  (Eq.symm
                                                                                                    (hE4 y
                                                                                                      (P y) y
                                                                                                      y)))
                                                                                                y)))))
                                                                                      (congrArg
                                                                                        (t x (f y))
                                                                                        (congrArg f
                                                                                          (congrArg f
                                                                                            (congrFun
                                                                                              (congrArg
                                                                                                (t
                                                                                                  (f y))
                                                                                                (h1 y y))
                                                                                              y)))))
                                                                                    (congrArg
                                                                                      (t x (f y))
                                                                                      (congrArg f
                                                                                        (congrArg f
                                                                                          (congrFun
                                                                                            (congrFun
                                                                                              (congrArg t
                                                                                                (Eq.symm
                                                                                                  (h1 y y)))
                                                                                              (f y))
                                                                                            y)))))
                                                                                  (congrArg (t x (f y))
                                                                                    (congrArg f
                                                                                      (congrArg f
                                                                                        (congrFun
                                                                                          (congrFun
                                                                                            (congrArg t
                                                                                              (hE4 y y y y))
                                                                                            (f y))
                                                                                          y)))))
                                                                                (congrArg (t x (f y))
                                                                                  (congrArg f
                                                                                    (congrArg f
                                                                                      (congrFun
                                                                                        (congrFun
                                                                                          (congrArg t
                                                                                            (congrArg f
                                                                                              (congrArg (t y y)
                                                                                                (h1 y y))))
                                                                                          (f y))
                                                                                        y)))))
                                                                              (congrArg (t x (f y))
                                                                                (congrArg f
                                                                                  (congrArg f
                                                                                    (congrFun
                                                                                      (congrArg
                                                                                        (t
                                                                                          (f
                                                                                            (t y y
                                                                                              (f y))))
                                                                                        (Eq.symm (h1 y y)))
                                                                                      y)))))
                                                                            (congrArg (t x (f y))
                                                                              (congrArg f
                                                                                (congrArg f
                                                                                  (congrFun
                                                                                    (congrArg
                                                                                      (t
                                                                                        (f
                                                                                          (t y y
                                                                                            (f y))))
                                                                                      (hE4 y
                                                                                        (P
                                                                                          (t y y (f y)))
                                                                                        y y))
                                                                                    y)))))
                                                                          (congrArg (t x (f y))
                                                                            (congrArg f
                                                                              (congrArg f
                                                                                (congrFun
                                                                                  (congrArg
                                                                                    (t
                                                                                      (f
                                                                                        (t y y (f y))))
                                                                                    (congrArg f
                                                                                      (congrArg
                                                                                        (t y
                                                                                          (P
                                                                                            (t y y
                                                                                              (f y))))
                                                                                        (h1
                                                                                          (P
                                                                                            (t y y
                                                                                              (f y)))
                                                                                          y))))
                                                                                  y)))))
                                                                        (congrArg (t x (f y))
                                                                          (congrArg f
                                                                            (congrArg f
                                                                              (congrFun
                                                                                (congrArg
                                                                                  (t
                                                                                    (f
                                                                                      (t y y (f y))))
                                                                                  (congrArg f
                                                                                    (congrArg
                                                                                      (t y
                                                                                        (P
                                                                                          (t y y
                                                                                            (f y))))
                                                                                      (hP
                                                                                        (t y y
                                                                                          (f y))))))
                                                                                y)))))
                                                                      (congrArg (t x (f y))
                                                                        (congrArg f
                                                                          (hU
                                                                            (P (t y y (f y)))
                                                                            (t y y (f y)) y))))
                                                                    (congrArg (t x (f y))
                                                                      (hP (t y y (f y)))))
                                                                  (congrArg (t x (f y))
                                                                    (hE4 y y y (f y))))
                                                                (congrArg (t x (f y))
                                                                  (congrArg f
                                                                    (congrArg (t y y)
                                                                      (Eq.symm
                                                                        (hP (t y y (f y))))))))
                                                              (congrArg (t x (f y))
                                                                (congrArg f
                                                                  (congrArg (t y y)
                                                                    (congrArg f
                                                                      (Eq.symm
                                                                        (hU
                                                                          (P (t y y (f y)))
                                                                          (t y y (f y)) y)))))))
                                                            (congrArg (t x (f y))
                                                              (congrArg f
                                                                (congrArg (t y y)
                                                                  (congrArg f
                                                                    (congrArg f
                                                                      (congrFun
                                                                        (congrArg
                                                                          (t
                                                                            (f (t y y (f y))))
                                                                          (congrArg f
                                                                            (congrArg
                                                                              (t y
                                                                                (P
                                                                                  (t y y (f y))))
                                                                              (Eq.symm
                                                                                (hP
                                                                                  (t y y (f y)))))))
                                                                        y)))))))
                                                          (congrArg (t x (f y))
                                                            (congrArg f
                                                              (congrArg (t y y)
                                                                (congrArg f
                                                                  (congrArg f
                                                                    (congrFun
                                                                      (congrArg
                                                                        (t
                                                                          (f (t y y (f y))))
                                                                        (congrArg f
                                                                          (congrArg
                                                                            (t y
                                                                              (P (t y y (f y))))
                                                                            (Eq.symm
                                                                              (h1
                                                                                (P
                                                                                  (t y y (f y)))
                                                                                y)))))
                                                                      y)))))))
                                                        (congrArg (t x (f y))
                                                          (congrArg f
                                                            (congrArg (t y y)
                                                              (congrArg f
                                                                (congrArg f
                                                                  (congrFun
                                                                    (congrArg
                                                                      (t
                                                                        (f (t y y (f y))))
                                                                      (Eq.symm
                                                                        (hE4 y
                                                                          (P (t y y (f y))) y
                                                                          y)))
                                                                    y)))))))
                                                      (congrArg (t x (f y))
                                                        (congrArg f
                                                          (congrArg (t y y)
                                                            (congrArg f
                                                              (congrArg f
                                                                (congrFun
                                                                  (congrArg
                                                                    (t
                                                                      (f (t y y (f y))))
                                                                    (h1 y y))
                                                                  y)))))))
                                                    (congrArg (t x (f y))
                                                      (congrArg f
                                                        (congrArg (t y y)
                                                          (congrArg f
                                                            (congrArg f
                                                              (congrFun
                                                                (congrFun
                                                                  (congrArg t
                                                                    (congrArg f
                                                                      (congrArg (t y y)
                                                                        (Eq.symm (h1 y y)))))
                                                                  (f y))
                                                                y)))))))
                                                  (congrArg (t x (f y))
                                                    (congrArg f
                                                      (congrArg (t y y)
                                                        (congrArg f
                                                          (congrArg f
                                                            (congrFun
                                                              (congrFun
                                                                (congrArg t (Eq.symm (hE4 y y y y)))
                                                                (f y))
                                                              y)))))))
                                                (congrArg (t x (f y))
                                                  (congrArg f
                                                    (congrArg (t y y)
                                                      (congrArg f
                                                        (congrArg f
                                                          (congrFun
                                                            (congrFun (congrArg t (h1 y y))
                                                              (f y))
                                                            y)))))))
                                              (congrArg (t x (f y))
                                                (congrArg f
                                                  (congrArg (t y y)
                                                    (congrArg f
                                                      (congrArg f
                                                        (congrFun
                                                          (congrArg (t (f y))
                                                            (Eq.symm (h1 y y)))
                                                          y)))))))
                                            (congrArg (t x (f y))
                                              (congrArg f
                                                (congrArg (t y y)
                                                  (congrArg f
                                                    (congrArg f
                                                      (congrFun
                                                        (congrArg (t (f y))
                                                          (hE4 y (P y) y y))
                                                        y)))))))
                                          (congrArg (t x (f y))
                                            (congrArg f
                                              (congrArg (t y y)
                                                (congrArg f
                                                  (congrArg f
                                                    (congrFun
                                                      (congrArg (t (f y))
                                                        (congrArg f
                                                          (congrArg (t y (P y))
                                                            (h1 (P y) y))))
                                                      y)))))))
                                        (congrArg (t x (f y))
                                          (congrArg f
                                            (congrArg (t y y)
                                              (congrArg f
                                                (congrArg f
                                                  (congrFun
                                                    (congrArg (t (f y))
                                                      (congrArg f
                                                        (congrArg (t y (P y)) (hP y))))
                                                    y)))))))
                                      (congrArg (t x (f y))
                                        (congrArg f
                                          (congrArg (t y y)
                                            (congrArg f (hU (P y) y y))))))
                                    (congrArg (t x (f y))
                                      (congrArg f (congrArg (t y y) (hP y)))))
                                  (congrArg (t x (f y)) (congrArg f (h1 y y))))
                                (Eq.symm (hP (t x (f y) (f (f y))))))
                              (congrArg f
                                (Eq.symm
                                  (hU (P (t x (f y) (f (f y))))
                                    (t x (f y) (f (f y))) x))))
                            (congrArg f
                              (congrArg f
                                (congrFun
                                  (congrArg
                                    (t (f (t x (f y) (f (f y)))))
                                    (congrArg f
                                      (congrArg
                                        (t x (P (t x (f y) (f (f y)))))
                                        (Eq.symm (hP (t x (f y) (f (f y))))))))
                                  x))))
                          (congrArg f
                            (congrArg f
                              (congrFun
                                (congrArg (t (f (t x (f y) (f (f y)))))
                                  (congrArg f
                                    (congrArg
                                      (t x (P (t x (f y) (f (f y)))))
                                      (Eq.symm
                                        (h1 (P (t x (f y) (f (f y))))
                                          x)))))
                                x))))
                        (congrArg f
                          (congrArg f
                            (congrFun
                              (congrArg (t (f (t x (f y) (f (f y)))))
                                (Eq.symm
                                  (hE4 x (P (t x (f y) (f (f y)))) x
                                    x)))
                              x))))
                      (congrArg f
                        (congrArg f
                          (congrFun
                            (congrArg (t (f (t x (f y) (f (f y)))))
                              (h1 x x))
                            x))))
                    (congrArg f
                      (congrArg f
                        (congrFun
                          (congrFun
                            (congrArg t
                              (congrArg f
                                (congrArg (t x (f y)) (Eq.symm (h1 (f y) x)))))
                            (f x))
                          x))))
                  (congrArg f
                    (congrArg f
                      (congrFun
                        (congrFun (congrArg t (Eq.symm (hE4 x (f y) x x))) (f x)) x))))
                (congrArg f
                  (congrArg f (congrFun (congrFun (congrArg t (h1 x x)) (f x)) x))))
              (congrArg f
                (congrArg f (congrFun (congrArg (t (f x)) (Eq.symm (h1 x x))) x))))
            (congrArg f
              (congrArg f (congrFun (congrArg (t (f x)) (hE4 x (P x) x x)) x))))
          (congrArg f
            (congrArg f
              (congrFun
                (congrArg (t (f x))
                  (congrArg f (congrArg (t x (P x)) (h1 (P x) x))))
                x))))
        (congrArg f
          (congrArg f
            (congrFun
              (congrArg (t (f x))
                (congrArg f (congrArg (t x (P x)) (hP x))))
              x))))
      (congrArg f (hU (P x) x x)))
    (hP x)

private theorem w11_lem_b {α : Type} (t : α → α → α → α) (f P : α → α)
    (h1 : ∀ a b : α, t a b b = f a)
    (hP : ∀ a : α, f (P a) = a)
    (hU : ∀ x y v : α, f (t (f y) (f (t v x y)) v) = x)
    (hE4 : ∀ x y z u : α, t x z u = f (t x y (t y z u))) :
    ∀ x y : α, t (f x) (f y) y = x :=
fun x y =>
  Eq.trans
    (Eq.trans
      (Eq.trans
        (Eq.trans
          (Eq.trans
            (Eq.trans
              (Eq.trans
                (Eq.trans
                  (Eq.trans
                    (Eq.trans
                      (Eq.trans
                        (Eq.trans
                          (Eq.trans
                            (Eq.trans
                              (Eq.trans
                                (Eq.trans
                                  (Eq.trans
                                    (Eq.trans
                                      (Eq.trans
                                        (Eq.trans
                                          (Eq.trans
                                            (Eq.trans
                                              (Eq.trans
                                                (Eq.trans
                                                  (Eq.trans
                                                    (Eq.trans
                                                      (Eq.trans
                                                        (Eq.trans
                                                          (Eq.trans
                                                            (Eq.trans
                                                              (Eq.trans
                                                                (Eq.trans
                                                                  (Eq.trans
                                                                    (Eq.trans
                                                                      (Eq.trans
                                                                        (Eq.trans
                                                                          (Eq.trans
                                                                            (Eq.symm
                                                                              (hP
                                                                                (t (f x) (f y)
                                                                                  y)))
                                                                            (congrArg f
                                                                              (Eq.symm
                                                                                (hU
                                                                                  (P
                                                                                    (t (f x)
                                                                                      (f y) y))
                                                                                  (t (f x) (f y)
                                                                                    y)
                                                                                  (t (f x) (f y)
                                                                                    y)))))
                                                                          (congrArg f
                                                                            (congrArg f
                                                                              (congrFun
                                                                                (congrArg
                                                                                  (t
                                                                                    (f
                                                                                      (t (f x)
                                                                                        (f y) y)))
                                                                                  (congrArg f
                                                                                    (congrArg
                                                                                      (t
                                                                                        (t (f x)
                                                                                          (f y) y)
                                                                                        (P
                                                                                          (t (f x)
                                                                                            (f y) y)))
                                                                                      (Eq.symm
                                                                                        (hP
                                                                                          (t (f x)
                                                                                            (f y) y))))))
                                                                                (t (f x) (f y)
                                                                                  y)))))
                                                                        (congrArg f
                                                                          (congrArg f
                                                                            (congrFun
                                                                              (congrArg
                                                                                (t
                                                                                  (f
                                                                                    (t (f x)
                                                                                      (f y) y)))
                                                                                (congrArg f
                                                                                  (congrArg
                                                                                    (t
                                                                                      (t (f x)
                                                                                        (f y) y)
                                                                                      (P
                                                                                        (t (f x)
                                                                                          (f y) y)))
                                                                                    (Eq.symm
                                                                                      (h1
                                                                                        (P
                                                                                          (t (f x)
                                                                                            (f y) y))
                                                                                        (t (f x)
                                                                                          (f y) y))))))
                                                                              (t (f x) (f y)
                                                                                y)))))
                                                                      (congrArg f
                                                                        (congrArg f
                                                                          (congrFun
                                                                            (congrArg
                                                                              (t
                                                                                (f
                                                                                  (t (f x) (f y)
                                                                                    y)))
                                                                              (Eq.symm
                                                                                (hE4
                                                                                  (t (f x) (f y)
                                                                                    y)
                                                                                  (P
                                                                                    (t (f x)
                                                                                      (f y) y))
                                                                                  (t (f x) (f y)
                                                                                    y)
                                                                                  (t (f x) (f y)
                                                                                    y))))
                                                                            (t (f x) (f y)
                                                                              y)))))
                                                                    (congrArg f
                                                                      (congrArg f
                                                                        (congrFun
                                                                          (congrArg
                                                                            (t
                                                                              (f
                                                                                (t (f x) (f y)
                                                                                  y)))
                                                                            (h1
                                                                              (t (f x) (f y) y)
                                                                              (t (f x) (f y)
                                                                                y)))
                                                                          (t (f x) (f y) y)))))
                                                                  (congrArg f
                                                                    (congrArg f
                                                                      (congrFun
                                                                        (congrFun
                                                                          (congrArg t
                                                                            (Eq.symm
                                                                              (h1
                                                                                (t (f x) (f y)
                                                                                  y)
                                                                                (t (f x) (f y)
                                                                                  y))))
                                                                          (f
                                                                            (t (f x) (f y) y)))
                                                                        (t (f x) (f y) y)))))
                                                                (congrArg f
                                                                  (congrArg f
                                                                    (congrFun
                                                                      (congrFun
                                                                        (congrArg t
                                                                          (hE4
                                                                            (t (f x) (f y) y)
                                                                            (t (f x) (f y) y)
                                                                            (t (f x) (f y) y)
                                                                            (t (f x) (f y) y)))
                                                                        (f
                                                                          (t (f x) (f y) y)))
                                                                      (t (f x) (f y) y)))))
                                                              (congrArg f
                                                                (congrArg f
                                                                  (congrFun
                                                                    (congrFun
                                                                      (congrArg t
                                                                        (congrArg f
                                                                          (congrArg
                                                                            (t
                                                                              (t (f x) (f y) y)
                                                                              (t (f x) (f y) y))
                                                                            (h1
                                                                              (t (f x) (f y) y)
                                                                              (t (f x) (f y)
                                                                                y)))))
                                                                      (f
                                                                        (t (f x) (f y) y)))
                                                                    (t (f x) (f y) y)))))
                                                            (congrArg f
                                                              (congrArg f
                                                                (congrFun
                                                                  (congrArg
                                                                    (t
                                                                      (f
                                                                        (t
                                                                          (t (f x) (f y) y)
                                                                          (t (f x) (f y) y)
                                                                          (f
                                                                            (t (f x) (f y)
                                                                              y)))))
                                                                    (Eq.symm
                                                                      (h1
                                                                        (t (f x) (f y) y)
                                                                        (t (f x) (f y) y))))
                                                                  (t (f x) (f y) y)))))
                                                          (congrArg f
                                                            (congrArg f
                                                              (congrFun
                                                                (congrArg
                                                                  (t
                                                                    (f
                                                                      (t
                                                                        (t (f x) (f y) y)
                                                                        (t (f x) (f y) y)
                                                                        (f
                                                                          (t (f x) (f y) y)))))
                                                                  (hE4 (t (f x) (f y) y)
                                                                    (P
                                                                      (t
                                                                        (t (f x) (f y) y)
                                                                        (t (f x) (f y) y)
                                                                        (f
                                                                          (t (f x) (f y) y))))
                                                                    (t (f x) (f y) y)
                                                                    (t (f x) (f y) y)))
                                                                (t (f x) (f y) y)))))
                                                        (congrArg f
                                                          (congrArg f
                                                            (congrFun
                                                              (congrArg
                                                                (t
                                                                  (f
                                                                    (t (t (f x) (f y) y)
                                                                      (t (f x) (f y) y)
                                                                      (f
                                                                        (t (f x) (f y) y)))))
                                                                (congrArg f
                                                                  (congrArg
                                                                    (t (t (f x) (f y) y)
                                                                      (P
                                                                        (t
                                                                          (t (f x) (f y) y)
                                                                          (t (f x) (f y) y)
                                                                          (f
                                                                            (t (f x) (f y)
                                                                              y)))))
                                                                    (h1
                                                                      (P
                                                                        (t
                                                                          (t (f x) (f y) y)
                                                                          (t (f x) (f y) y)
                                                                          (f
                                                                            (t (f x) (f y) y))))
                                                                      (t (f x) (f y) y)))))
                                                              (t (f x) (f y) y)))))
                                                      (congrArg f
                                                        (congrArg f
                                                          (congrFun
                                                            (congrArg
                                                              (t
                                                                (f
                                                                  (t (t (f x) (f y) y)
                                                                    (t (f x) (f y) y)
                                                                    (f
                                                                      (t (f x) (f y) y)))))
                                                              (congrArg f
                                                                (congrArg
                                                                  (t (t (f x) (f y) y)
                                                                    (P
                                                                      (t
                                                                        (t (f x) (f y) y)
                                                                        (t (f x) (f y) y)
                                                                        (f
                                                                          (t (f x) (f y) y)))))
                                                                  (hP
                                                                    (t (t (f x) (f y) y)
                                                                      (t (f x) (f y) y)
                                                                      (f
                                                                        (t (f x) (f y) y)))))))
                                                            (t (f x) (f y) y)))))
                                                    (congrArg f
                                                      (hU
                                                        (P
                                                          (t (t (f x) (f y) y)
                                                            (t (f x) (f y) y)
                                                            (f (t (f x) (f y) y))))
                                                        (t (t (f x) (f y) y)
                                                          (t (f x) (f y) y)
                                                          (f (t (f x) (f y) y)))
                                                        (t (f x) (f y) y))))
                                                  (hP
                                                    (t (t (f x) (f y) y)
                                                      (t (f x) (f y) y)
                                                      (f (t (f x) (f y) y)))))
                                                (hE4 (t (f x) (f y) y)
                                                  (t (f x) (f y) y)
                                                  (t (f x) (f y) y)
                                                  (f (t (f x) (f y) y))))
                                              (congrArg f
                                                (congrArg
                                                  (t (t (f x) (f y) y)
                                                    (t (f x) (f y) y))
                                                  (Eq.symm
                                                    (hP
                                                      (t (t (f x) (f y) y)
                                                        (t (f x) (f y) y)
                                                        (f (t (f x) (f y) y))))))))
                                            (congrArg f
                                              (congrArg
                                                (t (t (f x) (f y) y)
                                                  (t (f x) (f y) y))
                                                (congrArg f
                                                  (Eq.symm
                                                    (hU
                                                      (P
                                                        (t (t (f x) (f y) y)
                                                          (t (f x) (f y) y)
                                                          (f (t (f x) (f y) y))))
                                                      (t (t (f x) (f y) y)
                                                        (t (f x) (f y) y)
                                                        (f (t (f x) (f y) y)))
                                                      (t (f x) (f y) y)))))))
                                          (congrArg f
                                            (congrArg
                                              (t (t (f x) (f y) y)
                                                (t (f x) (f y) y))
                                              (congrArg f
                                                (congrArg f
                                                  (congrFun
                                                    (congrArg
                                                      (t
                                                        (f
                                                          (t (t (f x) (f y) y)
                                                            (t (f x) (f y) y)
                                                            (f (t (f x) (f y) y)))))
                                                      (congrArg f
                                                        (congrArg
                                                          (t (t (f x) (f y) y)
                                                            (P
                                                              (t (t (f x) (f y) y)
                                                                (t (f x) (f y) y)
                                                                (f (t (f x) (f y) y)))))
                                                          (Eq.symm
                                                            (hP
                                                              (t (t (f x) (f y) y)
                                                                (t (f x) (f y) y)
                                                                (f
                                                                  (t (f x) (f y) y))))))))
                                                    (t (f x) (f y) y)))))))
                                        (congrArg f
                                          (congrArg
                                            (t (t (f x) (f y) y)
                                              (t (f x) (f y) y))
                                            (congrArg f
                                              (congrArg f
                                                (congrFun
                                                  (congrArg
                                                    (t
                                                      (f
                                                        (t (t (f x) (f y) y)
                                                          (t (f x) (f y) y)
                                                          (f (t (f x) (f y) y)))))
                                                    (congrArg f
                                                      (congrArg
                                                        (t (t (f x) (f y) y)
                                                          (P
                                                            (t (t (f x) (f y) y)
                                                              (t (f x) (f y) y)
                                                              (f (t (f x) (f y) y)))))
                                                        (Eq.symm
                                                          (h1
                                                            (P
                                                              (t (t (f x) (f y) y)
                                                                (t (f x) (f y) y)
                                                                (f (t (f x) (f y) y))))
                                                            (t (f x) (f y) y))))))
                                                  (t (f x) (f y) y)))))))
                                      (congrArg f
                                        (congrArg
                                          (t (t (f x) (f y) y)
                                            (t (f x) (f y) y))
                                          (congrArg f
                                            (congrArg f
                                              (congrFun
                                                (congrArg
                                                  (t
                                                    (f
                                                      (t (t (f x) (f y) y)
                                                        (t (f x) (f y) y)
                                                        (f (t (f x) (f y) y)))))
                                                  (Eq.symm
                                                    (hE4 (t (f x) (f y) y)
                                                      (P
                                                        (t (t (f x) (f y) y)
                                                          (t (f x) (f y) y)
                                                          (f (t (f x) (f y) y))))
                                                      (t (f x) (f y) y)
                                                      (t (f x) (f y) y))))
                                                (t (f x) (f y) y)))))))
                                    (congrArg f

                                      (congrArg
                                        (t (t (f x) (f y) y)
                                          (t (f x) (f y) y))
                                        (congrArg f
                                          (congrArg f
                                            (congrFun
                                              (congrArg
                                                (t
                                                  (f
                                                    (t (t (f x) (f y) y)
                                                      (t (f x) (f y) y)
                                                      (f (t (f x) (f y) y)))))
                                                (h1 (t (f x) (f y) y)
                                                  (t (f x) (f y) y)))
                                              (t (f x) (f y) y)))))))
                                  (congrArg f
                                    (congrArg
                                      (t (t (f x) (f y) y)
                                        (t (f x) (f y) y))
                                      (congrArg f
                                        (congrArg f
                                          (congrFun
                                            (congrFun
                                              (congrArg t
                                                (congrArg f
                                                  (congrArg
                                                    (t (t (f x) (f y) y)
                                                      (t (f x) (f y) y))
                                                    (Eq.symm
                                                      (h1 (t (f x) (f y) y)
                                                        (t (f x) (f y) y))))))
                                              (f (t (f x) (f y) y)))
                                            (t (f x) (f y) y)))))))
                                (congrArg f
                                  (congrArg
                                    (t (t (f x) (f y) y)
                                      (t (f x) (f y) y))
                                    (congrArg f
                                      (congrArg f
                                        (congrFun
                                          (congrFun
                                            (congrArg t
                                              (Eq.symm
                                                (hE4 (t (f x) (f y) y)
                                                  (t (f x) (f y) y)
                                                  (t (f x) (f y) y)
                                                  (t (f x) (f y) y))))
                                            (f (t (f x) (f y) y)))
                                          (t (f x) (f y) y)))))))
                              (congrArg f
                                (congrArg
                                  (t (t (f x) (f y) y)
                                    (t (f x) (f y) y))
                                  (congrArg f
                                    (congrArg f
                                      (congrFun
                                        (congrFun
                                          (congrArg t
                                            (h1 (t (f x) (f y) y)
                                              (t (f x) (f y) y)))
                                          (f (t (f x) (f y) y)))
                                        (t (f x) (f y) y)))))))
                            (congrArg f
                              (congrArg
                                (t (t (f x) (f y) y)
                                  (t (f x) (f y) y))
                                (congrArg f
                                  (congrArg f
                                    (congrFun
                                      (congrArg (t (f (t (f x) (f y) y)))
                                        (Eq.symm
                                          (h1 (t (f x) (f y) y)
                                            (t (f x) (f y) y))))
                                      (t (f x) (f y) y)))))))
                          (congrArg f
                            (congrArg
                              (t (t (f x) (f y) y)
                                (t (f x) (f y) y))
                              (congrArg f
                                (congrArg f
                                  (congrFun
                                    (congrArg (t (f (t (f x) (f y) y)))
                                      (hE4 (t (f x) (f y) y)
                                        (P (t (f x) (f y) y))
                                        (t (f x) (f y) y)
                                        (t (f x) (f y) y)))
                                    (t (f x) (f y) y)))))))
                        (congrArg f
                          (congrArg
                            (t (t (f x) (f y) y)
                              (t (f x) (f y) y))
                            (congrArg f
                              (congrArg f
                                (congrFun
                                  (congrArg (t (f (t (f x) (f y) y)))
                                    (congrArg f
                                      (congrArg
                                        (t (t (f x) (f y) y)
                                          (P (t (f x) (f y) y)))
                                        (h1 (P (t (f x) (f y) y))
                                          (t (f x) (f y) y)))))
                                  (t (f x) (f y) y)))))))
                      (congrArg f
                        (congrArg
                          (t (t (f x) (f y) y)
                            (t (f x) (f y) y))
                          (congrArg f
                            (congrArg f
                              (congrFun
                                (congrArg (t (f (t (f x) (f y) y)))
                                  (congrArg f
                                    (congrArg
                                      (t (t (f x) (f y) y)
                                        (P (t (f x) (f y) y)))
                                      (hP (t (f x) (f y) y)))))
                                (t (f x) (f y) y)))))))
                    (congrArg f
                      (congrArg
                        (t (t (f x) (f y) y) (t (f x) (f y) y))
                        (congrArg f
                          (hU (P (t (f x) (f y) y))
                            (t (f x) (f y) y) (t (f x) (f y) y))))))
                  (congrArg f
                    (congrArg
                      (t (t (f x) (f y) y) (t (f x) (f y) y))
                      (hP (t (f x) (f y) y)))))
                (congrArg f
                  (h1 (t (f x) (f y) y) (t (f x) (f y) y))))
              (congrArg f
                (congrArg f (congrFun (congrArg (t (f x)) (Eq.symm (h1 y y))) y))))
            (congrArg f
              (congrArg f (congrFun (congrArg (t (f x)) (hE4 y (P x) y y)) y))))
          (congrArg f
            (congrArg f
              (congrFun
                (congrArg (t (f x))
                  (congrArg f (congrArg (t y (P x)) (h1 (P x) y))))
                y))))
        (congrArg f
          (congrArg f
            (congrFun
              (congrArg (t (f x))
                (congrArg f (congrArg (t y (P x)) (hP x))))
              y))))
      (congrArg f (hU (P x) x y)))
    (hP x)

/-- **Optimal 5-Operator Single Axiom for Non-Abelian Heaps (`W11_6v`):**
    `t (t (t y z u) (t (t v x y) z u) v) w w = x`
    Exact bidirectional (`↔`) characterization of Non-Abelian Heaps with ZERO axioms! -/
theorem nonabelian_heap_5op_iff (α : Type) (t : α → α → α → α) :
    (∀ x y z u v w : α, t (t (t y z u) (t (t v x y) z u) v) w w = x) ↔
    ((∀ x y : α, t x y y = x) ∧
     (∀ x y : α, t x x y = y) ∧
     (∀ a b c d e : α, t (t a b c) d e = t a b (t c d e))) := by
  constructor
  · intro ax
    let H : α → α → α → α → α → α := fun x y z u v => t (t y z u) (t (t v x y) z u) v
    let P : α → α := fun x => H x x x x x
    have hP0 : ∀ x w : α, t (P x) w w = x := fun x w => ax x x x x x w
    let f : α → α := fun a => t a a a
    have h1 : ∀ a b : α, t a b b = f a := by
      intro a b
      -- First derive E1 before f:
      have hE1_raw : ∀ v1 x1 y1 z1 u1 z w : α,
          t (t (t v1 z z) x1 (t y1 z1 u1)) w w = t (t v1 x1 y1) z1 u1 := by
        intro v1 x1 y1 z1 u1 z w
        have hsub := ax (t (t v1 x1 y1) z1 u1) v1 z z (t y1 z1 u1) w
        have hmid : t (t (t y1 z1 u1) (t (t v1 x1 y1) z1 u1) v1) z z = x1 :=
          ax x1 y1 z1 u1 v1 z
        rw [hmid] at hsub
        exact hsub
      -- Express arbitrary `k` as `t (P k) k k` via `hE1_raw` to prove `t k w w` is independent of `w`.
      have hindep : ∀ k w1 w2 : α, t k w1 w1 = t k w2 w2 := by
        intro k w1 w2
        have hL1 := hE1_raw (P (P k)) k (P k) k k k w1
        have hL2 := hE1_raw (P (P k)) k (P k) k k k w2
        rw [hP0 (P k) k, hP0 k k, hP0 k k] at hL1 hL2
        exact hL1.trans hL2.symm
      exact hindep a b a
    have hP : ∀ a : α, f (P a) = a := fun a => (h1 (P a) a).symm.trans (hP0 a a)
    have hU : ∀ x y v : α, f (t (f y) (f (t v x y)) v) = x := fun x y v => by
      have h := ax x y y y v y
      rw [h1 y y, h1 (t v x y) y, h1 _ y] at h
      exact h
    have hE1 : ∀ v1 x1 y1 z1 u1 : α, f (t (f v1) x1 (t y1 z1 u1)) = t (t v1 x1 y1) z1 u1 := fun v1 x1 y1 z1 u1 => by
      have hsub := ax (t (t v1 x1 y1) z1 u1) v1 v1 v1 (t y1 z1 u1) v1
      have hmid : t (t (t y1 z1 u1) (t (t v1 x1 y1) z1 u1) v1) v1 v1 = x1 :=
        ax x1 y1 z1 u1 v1 v1
      rw [hmid, h1 v1 v1, h1 _ v1] at hsub
      exact hsub
    have hE4 : ∀ x y z u : α, t x z u = f (t x y (t y z u)) := fun x y z u => by
      have h := hE1 (P x) y y z u
      rw [hP x, h1 (P x) y, hP x] at h
      exact h.symm
    have hLemA : ∀ x y : α, t x (f y) y = x := w11_lem_a t f P h1 hP hU hE4
    have hLemB : ∀ x y : α, t (f x) (f y) y = x := w11_lem_b t f P h1 hP hU hE4
    have hfx : ∀ x : α, f x = x := fun x => (hLemA (f x) x).symm.trans (hLemB x x)
    have hMalL : ∀ x y : α, t x y y = x := fun x y => (h1 x y).trans (hfx x)
    have hPA : ∀ a b c d e : α, t (t a b c) d e = t a b (t c d e) := fun a b c d e => by
      have h := hE1 a b c d e
      rw [hfx a, hfx _] at h
      exact h.symm
    have hInv : ∀ a b : α, t a (t a b a) a = b := fun a b => by
      have h := ax b a a a a a
      rw [hMalL a a, hMalL (t a b a) a, hMalL _ a] at h
      exact h
    have hMalR : ∀ a b : α, t a a b = b := fun a b =>
      calc t a a b
          = t a a (t a (t a b a) a) := congrArg (t a a) (hInv a b).symm
        _ = t (t a a a) (t a b a) a := (hPA a a a (t a b a) a).symm
        _ = t a (t a b a) a         := by rw [hMalL a a]
        _ = b                       := hInv a b
    exact ⟨hMalL, hMalR, hPA⟩
  · rintro ⟨hL, hR, hPA⟩ x y z u v w
    have hCancel : ∀ a b c : α, t (t a b c) c b = a := fun a b c =>
      calc t (t a b c) c b
          = t a b (t c c b) := hPA a b c c b
        _ = t a b b         := by rw [hR c b]
        _ = a               := hL a b
    have hMid : ∀ a b c d e : α, t (t a b c) d e = t a (t d c b) e := fun a b c d e =>
      let Y := t d c b
      calc t (t a b c) d e
          = t (t (t a Y Y) b c) d e := by rw [hL a Y]
        _ = t (t a Y (t Y b c)) d e := by rw [hPA a Y Y b c]
        _ = t (t a Y d) d e         := by rw [hCancel d c b]
        _ = t a Y (t d d e)         := hPA a Y d d e
        _ = t a Y e                 := by rw [hR d e]
    calc t (t (t y z u) (t (t v x y) z u) v) w w
        = t (t y z u) (t (t v x y) z u) v       := hL _ w
      _ = t (t (t y z u) u z) (t v x y) v       := (hMid (t y z u) u z (t v x y) v).symm
      _ = t y (t v x y) v                       := by rw [hCancel y z u]
      _ = t (t y y x) v v                       := (hMid y y x v v).symm
      _ = t y y x                               := hL (t y y x) v
      _ = x                                     := hR y x

/-! ### Compile-Time Zero-Axiom Verification (`#guard_msgs in #print axioms`) -/

/-- info: 'TabulaRasa.Discovered.TernarySingleAxioms.malcev_3op_3var_M1_iff' does not depend on any axioms -/
#guard_msgs in
#print axioms malcev_3op_3var_M1_iff

/-- info: 'TabulaRasa.Discovered.TernarySingleAxioms.malcev_3op_3var_M2_iff' does not depend on any axioms -/
#guard_msgs in
#print axioms malcev_3op_3var_M2_iff

/-- info: 'TabulaRasa.Discovered.TernarySingleAxioms.malcev_3op_3var_M3_iff' does not depend on any axioms -/
#guard_msgs in
#print axioms malcev_3op_3var_M3_iff

/-- info: 'TabulaRasa.Discovered.TernarySingleAxioms.pixley_3op_4var_iff' does not depend on any axioms -/
#guard_msgs in
#print axioms pixley_3op_4var_iff

/-- info: 'TabulaRasa.Discovered.TernarySingleAxioms.minority_3op_4var_iff' does not depend on any axioms -/
#guard_msgs in
#print axioms minority_3op_4var_iff

/-- info: 'TabulaRasa.Discovered.TernarySingleAxioms.majority_4op_4var_iff' does not depend on any axioms -/
#guard_msgs in
#print axioms majority_4op_4var_iff

/-- info: 'TabulaRasa.Discovered.TernarySingleAxioms.abelian_heap_3op_4var_1255_iff' does not depend on any axioms -/
#guard_msgs in
#print axioms abelian_heap_3op_4var_1255_iff

/-- info: 'TabulaRasa.Discovered.TernarySingleAxioms.abelian_heap_3op_4var_1279_iff' does not depend on any axioms -/
#guard_msgs in
#print axioms abelian_heap_3op_4var_1279_iff

/-- info: 'TabulaRasa.Discovered.TernarySingleAxioms.nonabelian_heap_5op_iff' does not depend on any axioms -/
#guard_msgs in
#print axioms nonabelian_heap_5op_iff

/-- info: 'TabulaRasa.Discovered.TernarySingleAxioms.m1_malL' does not depend on any axioms -/
#guard_msgs in #print axioms m1_malL
/-- info: 'TabulaRasa.Discovered.TernarySingleAxioms.m1_malR' does not depend on any axioms -/
#guard_msgs in #print axioms m1_malR
/-- info: 'TabulaRasa.Discovered.TernarySingleAxioms.m2_malL' does not depend on any axioms -/
#guard_msgs in #print axioms m2_malL
/-- info: 'TabulaRasa.Discovered.TernarySingleAxioms.m2_malR' does not depend on any axioms -/
#guard_msgs in #print axioms m2_malR
/-- info: 'TabulaRasa.Discovered.TernarySingleAxioms.m3_malL' does not depend on any axioms -/
#guard_msgs in #print axioms m3_malL
/-- info: 'TabulaRasa.Discovered.TernarySingleAxioms.m3_malR' does not depend on any axioms -/
#guard_msgs in #print axioms m3_malR
/-- info: 'TabulaRasa.Discovered.TernarySingleAxioms.pix_malL' does not depend on any axioms -/
#guard_msgs in #print axioms pix_malL
/-- info: 'TabulaRasa.Discovered.TernarySingleAxioms.pix_malR' does not depend on any axioms -/
#guard_msgs in #print axioms pix_malR
/-- info: 'TabulaRasa.Discovered.TernarySingleAxioms.pix_mid' does not depend on any axioms -/
#guard_msgs in #print axioms pix_mid
/-- info: 'TabulaRasa.Discovered.TernarySingleAxioms.min_malL' does not depend on any axioms -/
#guard_msgs in #print axioms min_malL
/-- info: 'TabulaRasa.Discovered.TernarySingleAxioms.min_malR' does not depend on any axioms -/
#guard_msgs in #print axioms min_malR
/-- info: 'TabulaRasa.Discovered.TernarySingleAxioms.min_mid' does not depend on any axioms -/
#guard_msgs in #print axioms min_mid
/-- info: 'TabulaRasa.Discovered.TernarySingleAxioms.maj4_maj1' does not depend on any axioms -/
#guard_msgs in #print axioms maj4_maj1
/-- info: 'TabulaRasa.Discovered.TernarySingleAxioms.abheap1_malL' does not depend on any axioms -/
#guard_msgs in #print axioms abheap1_malL
/-- info: 'TabulaRasa.Discovered.TernarySingleAxioms.abheap1_malR' does not depend on any axioms -/
#guard_msgs in #print axioms abheap1_malR
/-- info: 'TabulaRasa.Discovered.TernarySingleAxioms.abheap1_paraA' does not depend on any axioms -/
#guard_msgs in #print axioms abheap1_paraA
/-- info: 'TabulaRasa.Discovered.TernarySingleAxioms.abheap1_symO' does not depend on any axioms -/
#guard_msgs in #print axioms abheap1_symO
/-- info: 'TabulaRasa.Discovered.TernarySingleAxioms.abheap2_malL' does not depend on any axioms -/
#guard_msgs in #print axioms abheap2_malL
/-- info: 'TabulaRasa.Discovered.TernarySingleAxioms.abheap2_malR' does not depend on any axioms -/
#guard_msgs in #print axioms abheap2_malR
/-- info: 'TabulaRasa.Discovered.TernarySingleAxioms.abheap2_paraA' does not depend on any axioms -/
#guard_msgs in #print axioms abheap2_paraA
/-- info: 'TabulaRasa.Discovered.TernarySingleAxioms.abheap2_symO' does not depend on any axioms -/
#guard_msgs in #print axioms abheap2_symO

end TabulaRasa.Discovered.TernarySingleAxioms

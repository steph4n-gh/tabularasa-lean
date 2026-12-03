/-!
# Beyond Torsion and Commutativity: Single-Axiom Realization of Characteristic-Zero Algebraic Unit Rings and Non-Commutative Matrix Algebras

Standalone, zero-Mathlib Lean 4 formalization of two orthogonal extensions to the
Universal Single-Axiom Realization Theorem (`Discovered/UniversalMagmaRealization.lean`):

1. **Part I — The Master Abelian Fusion Engine (Zero Axioms):**
   A constructive, pure-equational theorem proving over *all* sets (finite and infinite)
   that a single binary identity built from a 5-operation twisted Tarski law (`T_uu_2`)
   simultaneously forces `(α, /)` to be an Abelian group under subtraction and enforces
   an arbitrary finite list of syntactically-specializing equational defects `L_i = R_i`.

2. **Part II — Track 1: Breaking the Torsion Barrier (Characteristic-Zero Units):**
   - A Torsion-Free Universal Single-Axiom Compiler for `x * y = A (x - y)` requiring
     **no torsion relation `A^k = id`**, using unary magma inversion terms `invT` to
     reconstruct subtraction and force infinite-order algebraic unit polynomials `F(A) = 0`.
   - Explicit infinite, characteristic-zero, torsion-free realizations (with formal proofs
     of characteristic 0 and infinite order `∀ n > 0, A^[n] ≠ id`) for:
     * Supergolden ring `ℤ[ψ] = ℤ[t]/(t^3 - t^2 - 1)` (2-op `invT`),
     * Plastic ring `ℤ[ρ] = ℤ[t]/(t^3 - t - 1)` (3-op `invT`),
     * Golden ring `ℤ[φ] = ℤ[t]/(t^2 - t - 1)` (5-op `invT`),
     * Characteristic-0 non-solvable `S_5` quintic `ℤ[t]/(t^5 - t - 1)` (5-op `invT`).
   - **The Archimedean Radius-1/2 Obstruction Theorem:** a sharp ordered-ring barrier
     proving that whenever a ring admits an embedding with `|τ| ≤ 1/2` (instantiated
     explicitly on Silver `ℤ[√2]` and `ℤ[φ²]` via pure integer arithmetic), *no* magma
     term of any arity in `x * y = τ(x - y)` can ever represent `x - y`, `-x`, or `τ⁻¹ x`.

3. **Part III — Track 2: Escaping Commutativity & Mediality (Non-Commutative Rings):**
   - **Structural Impossibility Lemma:** for `x * y = A x + B y`, both zero diagonal
     (`A + B = 0`) and idempotent diagonal (`A + B = I`) force `A ∘ B = B ∘ A` and mediality.
   - **Origin-`e` Nilpotent-Diagonal Escape:** when `(A + B)^2 = 0`, `e₀(w) := (w*w)*(w*w)`
     recovers a canonical constant origin `e` with automatic linear collapse `e * e = e`,
     while carrying genuinely non-commuting automorphisms `A, B` (`AB ≠ BA`).
   - **Non-Commutative Clifford / Split-Quaternion Single-Axiom Theorem (`Cl_{1,1}(ℤ)`):**
     exact biconditional characterization of all left `Cl_{1,1}(ℤ)`-modules by a single
     pure-magma identity, with explicit non-commutative, non-medial witnesses in
     characteristic 0 (`Cl_{1,1}(ℤ)` on `ℤ²`) and over every odd prime field `M₂(𝔽_p)`
     (full matrix-ring span + exact finite spectrum `{p^(2d)}`).
   - **General Nilpotent-Diagonal Non-Commutative Realization & `M₃(𝔽₂)` / `PSL₂(𝔽₇)`:**
     explicit `(A, B)` pair of orders `(3, 7)` with `(A + B)² = 0` generating all 9 matrix
     units of `M₃(𝔽₂)`, yielding a single pure-magma identity with non-commutative,
     non-medial minimal witness of order 8 and exact finite spectrum `{8^d}`.
-/

namespace BeyondTorsionAndCommutativity

/-! ============================================================================
    PART I: THE MASTER ABELIAN FUSION ENGINE (ZERO AXIOMS)
    ============================================================================ -/

/-- A standalone, zero-Mathlib Abelian group structure with explicit subtraction. -/
structure AbGroup (α : Type) where
  zero : α
  add  : α → α → α
  neg  : α → α
  sub  : α → α → α
  add_assoc  : ∀ a b c : α, add (add a b) c = add a (add b c)
  add_comm   : ∀ a b : α, add a b = add b a
  add_zero   : ∀ a : α, add a zero = a
  zero_add   : ∀ a : α, add zero a = a
  add_neg    : ∀ a : α, add a (neg a) = zero
  sub_eq     : ∀ a b : α, sub a b = add a (neg b)

namespace AbGroup

theorem neg_add {α : Type} (G : AbGroup α) (a : α) : G.add (G.neg a) a = G.zero := by
  rw [G.add_comm, G.add_neg]

theorem add_left_cancel {α : Type} (G : AbGroup α) {a b c : α}
    (h : G.add a b = G.add a c) : b = c := by
  have h1 := congrArg (G.add (G.neg a)) h
  rw [← G.add_assoc, ← G.add_assoc, G.neg_add, G.zero_add, G.zero_add] at h1
  exact h1

theorem add_right_cancel {α : Type} (G : AbGroup α) {a b c : α}
    (h : G.add b a = G.add c a) : b = c := by
  rw [G.add_comm b a, G.add_comm c a] at h
  exact G.add_left_cancel h

theorem neg_zero {α : Type} (G : AbGroup α) : G.neg G.zero = G.zero := by
  have h : G.add G.zero (G.neg G.zero) = G.add G.zero G.zero := by
    rw [G.add_neg, G.add_zero]
  exact G.add_left_cancel h

theorem neg_neg {α : Type} (G : AbGroup α) (a : α) : G.neg (G.neg a) = a := by
  have h : G.add (G.neg a) (G.neg (G.neg a)) = G.add (G.neg a) a := by
    rw [G.add_neg, G.neg_add]
  exact G.add_left_cancel h

theorem neg_add_distrib {α : Type} (G : AbGroup α) (a b : α) :
    G.neg (G.add a b) = G.add (G.neg a) (G.neg b) := by
  apply G.add_left_cancel (a := G.add a b)
  rw [G.add_neg]
  calc
    G.zero = G.add G.zero G.zero := (G.add_zero G.zero).symm
    _ = G.add (G.add a (G.neg a)) (G.add b (G.neg b)) := by rw [G.add_neg, G.add_neg]
    _ = G.add a (G.add (G.neg a) (G.add b (G.neg b))) := G.add_assoc _ _ _
    _ = G.add a (G.add b (G.add (G.neg a) (G.neg b))) := by
        rw [← G.add_assoc (G.neg a) b (G.neg b), G.add_comm (G.neg a) b, G.add_assoc]
    _ = G.add (G.add a b) (G.add (G.neg a) (G.neg b)) := (G.add_assoc _ _ _).symm

theorem sub_self {α : Type} (G : AbGroup α) (a : α) : G.sub a a = G.zero := by
  rw [G.sub_eq, G.add_neg]

theorem sub_zero {α : Type} (G : AbGroup α) (a : α) : G.sub a G.zero = a := by
  rw [G.sub_eq, G.neg_zero, G.add_zero]

theorem zero_sub {α : Type} (G : AbGroup α) (a : α) : G.sub G.zero a = G.neg a := by
  rw [G.sub_eq, G.zero_add]

theorem add_sub_cancel {α : Type} (G : AbGroup α) (a b : α) : G.sub (G.add a b) b = a := by
  rw [G.sub_eq, G.add_assoc, G.add_neg, G.add_zero]

theorem sub_add_cancel {α : Type} (G : AbGroup α) (a b : α) : G.add (G.sub a b) b = a := by
  rw [G.sub_eq, G.add_assoc, G.neg_add, G.add_zero]

theorem sub_eq_zero_iff {α : Type} (G : AbGroup α) (a b : α) :
    G.sub a b = G.zero ↔ a = b := by
  constructor
  · intro h
    have h1 := congrArg (fun x => G.add x b) h
    rw [G.sub_add_cancel, G.zero_add] at h1
    exact h1
  · intro h; rw [h, G.sub_self]

theorem sub_eq_sub_iff {α : Type} (G : AbGroup α) (a b c d : α) :
    G.sub a b = G.sub c d ↔ G.sub a c = G.sub b d := by
  constructor
  · intro h
    have h1 : G.add (G.sub a b) (G.add b (G.neg c)) =
              G.add (G.sub c d) (G.add b (G.neg c)) := congrArg (fun x => G.add x _) h
    have lhs : G.add (G.sub a b) (G.add b (G.neg c)) = G.sub a c := by
      rw [← G.add_assoc, G.sub_add_cancel, G.sub_eq]
    have rhs : G.add (G.sub c d) (G.add b (G.neg c)) = G.sub b d := by
      rw [G.sub_eq c d, G.add_comm b (G.neg c), ← G.add_assoc, G.add_comm c (G.neg d),
          G.add_assoc (G.neg d) c (G.neg c), G.add_neg, G.add_zero, G.add_comm, ← G.sub_eq]
    rw [lhs, rhs] at h1; exact h1
  · intro h
    have h1 : G.add (G.sub a c) (G.add c (G.neg b)) =
              G.add (G.sub b d) (G.add c (G.neg b)) := congrArg (fun x => G.add x _) h
    have lhs : G.add (G.sub a c) (G.add c (G.neg b)) = G.sub a b := by
      rw [← G.add_assoc, G.sub_add_cancel, G.sub_eq]
    have rhs : G.add (G.sub b d) (G.add c (G.neg b)) = G.sub c d := by
      rw [G.sub_eq b d, G.add_comm c (G.neg b), ← G.add_assoc, G.add_comm b (G.neg d),
          G.add_assoc (G.neg d) b (G.neg b), G.add_neg, G.add_zero, G.add_comm, ← G.sub_eq]
    rw [lhs, rhs] at h1; exact h1

theorem sub_sub {α : Type} (G : AbGroup α) (a b c : α) :
    G.sub (G.sub a b) c = G.sub a (G.add b c) := by
  rw [G.sub_eq, G.sub_eq, G.sub_eq, G.neg_add_distrib, G.add_assoc]

theorem neg_sub {α : Type} (G : AbGroup α) (a b : α) :
    G.neg (G.sub a b) = G.sub b a := by
  rw [G.sub_eq, G.neg_add_distrib, G.neg_neg, G.add_comm, ← G.sub_eq]

theorem sub_neg {α : Type} (G : AbGroup α) (a b : α) :
    G.sub a (G.neg b) = G.add a b := by
  rw [G.sub_eq, G.neg_neg]

theorem add_sub_assoc {α : Type} (G : AbGroup α) (a b c : α) :
    G.add a (G.sub b c) = G.sub (G.add a b) c := by
  rw [G.sub_eq, G.sub_eq, G.add_assoc]

theorem sub_add_eq_add_sub {α : Type} (G : AbGroup α) (a b c : α) :
    G.add (G.sub a b) c = G.sub (G.add a c) b := by
  rw [G.sub_eq, G.sub_eq, G.add_assoc, G.add_comm (G.neg b) c, ← G.add_assoc]

theorem sub_sub_sub {α : Type} (G : AbGroup α) (a b c d : α) :
    G.sub (G.sub a b) (G.sub c d) = G.sub (G.add a d) (G.add b c) := by
  rw [G.sub_eq (G.sub a b), G.neg_sub, G.sub_eq a b, G.sub_eq d c,
      G.add_assoc a (G.neg b), G.add_comm (G.neg b) (G.add d (G.neg c)),
      G.add_assoc d (G.neg c) (G.neg b), ← G.add_assoc a d,
      G.add_comm (G.neg c) (G.neg b), ← G.neg_add_distrib, ← G.sub_eq]

/-- Shifting the origin of an Abelian group `G` to any element `e : α` produces an isomorphic
    Abelian group with zero `e` and addition `a ⊕ b := a + b - e` (same difference `a - b + e`). -/
def shiftOrigin {α : Type} (G : AbGroup α) (e : α) : AbGroup α where
  zero := e
  add a b := G.sub (G.add a b) e
  neg a := G.sub (G.add e e) a
  sub a b := G.add (G.sub a b) e
  add_assoc a b c := by
    rw [G.sub_eq, G.sub_eq, G.sub_eq, G.sub_eq]
    rw [G.add_assoc a b (G.neg e), G.add_assoc a (G.add b (G.neg e)) c,
        G.add_assoc b (G.neg e) c, G.add_comm (G.neg e) c,
        ← G.add_assoc b c (G.neg e)]
  add_comm a b := by rw [G.add_comm a b]
  add_zero a := by rw [G.add_sub_cancel]
  zero_add a := by rw [G.add_comm e a, G.add_sub_cancel]
  add_neg a := by
    rw [G.sub_eq, G.sub_eq, G.add_comm (G.add e e) (G.neg a),
        ← G.add_assoc a (G.neg a), G.add_neg, G.zero_add,
        G.add_assoc, G.add_neg, G.add_zero]
  sub_eq a b := by
    rw [G.sub_eq, G.sub_eq, G.sub_eq]
    rw [G.add_assoc a (G.add (G.add e e) (G.neg b)) (G.neg e),
        G.add_assoc (G.add e e) (G.neg b) (G.neg e),
        G.add_comm (G.neg b) (G.neg e), ← G.add_assoc (G.add e e) (G.neg e),
        G.add_assoc e e (G.neg e), G.add_neg, G.add_zero,
        G.add_comm e (G.neg b), ← G.add_assoc]

end AbGroup

/-! ### Section 1.1: Tarski's (1938) Single Axiom → Full Abelian Group (Zero Axioms) -/

/-- Tarski's 1938 single identity for Abelian groups under subtraction:
    `op x (op y (op z (op x y))) = z`. -/
def TarskiLaw {α : Type} (op : α → α → α) : Prop :=
  ∀ x y z : α, op x (op y (op z (op x y))) = z

private theorem tarski_involution {α : Type} {op : α → α → α} (h : TarskiLaw op) :
    ∀ x y : α, op x (op x y) = y := fun x y =>
  let p := congrArg (op x) (Eq.symm (h x y (op x y)))
  let p := p.trans (congrArg (op x) (congrArg (op x) (congrArg (op y) (Eq.symm (h x y (op (op x y) (op x y)))))))
  let p := p.trans (congrArg (op x) (congrArg (op x) (congrArg (op y) (congrArg (op x) (congrArg (op y) (congrArg (op (op (op x y) (op x y))) (Eq.symm (h x y (op x y)))))))))
  let p := p.trans (congrArg (op x) (congrArg (op x) (congrArg (op y) (congrArg (op x) (h y (op (op x y) (op x y)) x)))))
  p.trans (h x x y)

private theorem tarski_diag_const {α : Type} {op : α → α → α} (h : TarskiLaw op) :
    ∀ x y : α, op x x = op y y := fun x y =>
  let p := Eq.symm (h y x (op x x))
  let p := p.trans (congrArg (op y) (congrArg (op x) (congrFun (congrArg op (Eq.symm (h x x (op x x)))) (op y x))))
  let p := p.trans (congrArg (op y) (congrArg (op x) (congrFun (congrArg op (congrArg (op x) (congrArg (op x) (Eq.symm (h x x (op (op x x) (op x x))))))) (op y x))))
  let p := p.trans (congrArg (op y) (congrArg (op x) (congrFun (congrArg op (congrArg (op x) (congrArg (op x) (congrArg (op x) (congrArg (op x) (congrArg (op (op (op x x) (op x x))) (Eq.symm (h x x (op x x))))))))) (op y x))))
  let p := p.trans (congrArg (op y) (congrArg (op x) (congrFun (congrArg op (congrArg (op x) (congrArg (op x) (congrArg (op x) (h x (op (op x x) (op x x)) x))))) (op y x))))
  let p := p.trans (congrArg (op y) (congrArg (op x) (congrArg (op (op x (op x (op x x)))) (congrArg (op y) (Eq.symm (h x x x))))))
  p.trans (congrArg (op y) (h x (op x (op x (op x x))) y))

private theorem tarski_right_zero {α : Type} {op : α → α → α} (h : TarskiLaw op) :
    ∀ x y : α, op x (op y y) = x := by
  intro x y
  have hinv := tarski_involution h
  have hdiag := tarski_diag_const h
  calc
    op x (op y y) = op x (op x x) := by rw [hdiag y x]
    _ = x := hinv x x

private theorem tarski_swap_outer {α : Type} {op : α → α → α} (h : TarskiLaw op) :
    ∀ x y z : α, op x (op y z) = op z (op y x) := fun x y z =>
  let p := Eq.symm (h z (op y z) (op x (op y z)))
  let p := p.trans (congrArg (op z) (congrArg (op (op y z)) (Eq.symm (h x (op y z) (op (op x (op y z)) (op z (op y z)))))))
  let p := p.trans (congrArg (op z) (congrArg (op (op y z)) (congrArg (op x) (congrArg (op (op y z)) (congrArg (op (op (op x (op y z)) (op z (op y z)))) (Eq.symm (h z (op y z) (op x (op y z)))))))))
  let p := p.trans (congrArg (op z) (congrArg (op (op y z)) (congrArg (op x) (h (op y z) (op (op x (op y z)) (op z (op y z))) z))))
  let p := p.trans (congrArg (op z) (Eq.symm (h y z (op (op y z) (op x z)))))
  let p := p.trans (congrArg (op z) (congrArg (op y) (congrArg (op z) (congrArg (op (op (op y z) (op x z))) (Eq.symm (h x z (op y z)))))))
  p.trans (congrArg (op z) (congrArg (op y) (h z (op (op y z) (op x z)) x)))

private theorem tarski_right_swap {α : Type} {op : α → α → α} (h : TarskiLaw op) :
    ∀ x y z : α, op (op x y) z = op (op x z) y := fun x y z =>
  let p := Eq.symm (h (op y (op z (op x y))) z (op (op x y) z))
  let p := p.trans (congrArg (op (op y (op z (op x y)))) (congrArg (op z) (Eq.symm (h (op x y) z (op (op (op x y) z) (op (op y (op z (op x y))) z))))))
  let p := p.trans (congrArg (op (op y (op z (op x y)))) (congrArg (op z) (congrArg (op (op x y)) (congrArg (op z) (congrArg (op (op (op (op x y) z) (op (op y (op z (op x y))) z))) (Eq.symm (h (op y (op z (op x y))) z (op (op x y) z))))))))
  let p := p.trans (congrArg (op (op y (op z (op x y)))) (congrArg (op z) (congrArg (op (op x y)) (h z (op (op (op x y) z) (op (op y (op z (op x y))) z)) (op y (op z (op x y)))))))
  let p := p.trans (congrArg (op (op y (op z (op x y)))) (h z (op x y) y))
  let p := p.trans (congrFun (congrArg op (congrArg (op y) (congrArg (op z) (congrArg (op x) (Eq.symm (h z (op (op x z) (op y z)) y)))))) y)
  let p := p.trans (congrFun (congrArg op (congrArg (op y) (congrArg (op z) (congrArg (op x) (congrArg (op z) (congrArg (op (op (op x z) (op y z))) (h y z (op x z)))))))) y)
  let p := p.trans (congrFun (congrArg op (congrArg (op y) (congrArg (op z) (h x z (op (op x z) (op y z)))))) y)
  p.trans (congrFun (congrArg op (h y z (op x z))) y)

/-- **Tarski's 1938 Theorem (Zero Axioms):**
    Any magma `(α, op)` with witness `w : α` satisfying `TarskiLaw op` is an Abelian group
    whose subtraction is `op` and whose identity is `op w w`. -/
def tarskiToAbGroup {α : Type} (op : α → α → α) (w : α) (h : TarskiLaw op) : AbGroup α where
  zero := op w w
  add a b := op a (op (op w w) b)
  neg a := op (op w w) a
  sub := op
  add_assoc a b c := by
    have hinv := tarski_involution h
    have hrswap := tarski_right_swap h
    have houter := tarski_swap_outer h
    -- Goal: op (op a (op e b)) (op e c) = op a (op e (op b (op e c)))
    -- First show `op (op e b) (op e c) = op c b`? Better:
    -- `op (op a (op e b)) (op e c) = op (op a (op e c)) (op e b)` by hrswap
    -- Wait: check `op e (op b (op e c))` using `houter`:
    -- `op e (op b (op e c)) = op (op e c) (op b e)` = `op (op e c) b` (by right_zero!)
    -- WAIT: `op b e = b`! Let's check that!
    have hrz := tarski_right_zero h
    have h1 : op (op w w) (op b (op (op w w) c)) = op (op (op w w) c) b := by
      rw [houter (op w w) b (op (op w w) c), hrz b w]
    -- Now need: `op (op a (op e b)) (op e c) = op a (op (op e c) b)`.
    -- Use `hrswap` + `houter` + `hinv`!
    -- Wait: in Abelian group, `op (op e c) b = (-c) - b = -(b + c)` and `op (op a (op e b)) (op e c) = (a + b) + c`.
    -- Using `hinv`: `op a (op (op e c) b) = op (op (op e c) b) ...` no, use `h` (Tarski) directly:
    -- `op x (op y (op z (op x y))) = z`!
    -- Better: prove `op (op x y) z = op x (op z (op (op w w) y))`!
    -- Check in AbGroup: `(x - y) - z = x - (z - (-y)) = x - (z + y)`! YES!
    -- Wait: let's prove `∀ u v, op u (op v (op (op w w) u)) = ...` or use `tarski_four_swap`!
    have hfour : ∀ x y z t : α, op (op x y) (op z t) = op x (op y (op t z)) := fun x y z t =>
      let p := Eq.symm (h x y (op (op x y) (op z t)))
      let p := p.trans (congrArg (op x) (congrArg (op y) (congrArg (op (op (op x y) (op z t))) (Eq.symm (h z t (op x y))))))
      let p := p.trans (congrArg (op x) (congrArg (op y) (congrArg (op (op (op x y) (op z t))) (congrArg (op z) (congrArg (op t) (Eq.symm (h z (op (op t z) (op (op (op x y) (op z t)) z)) (op (op x y) (op z t)))))))))
      let p := p.trans (congrArg (op x) (congrArg (op y) (congrArg (op (op (op x y) (op z t))) (congrArg (op z) (congrArg (op t) (congrArg (op z) (congrArg (op (op (op t z) (op (op (op x y) (op z t)) z))) (h (op (op x y) (op z t)) z (op t z)))))))))
      let p := p.trans (congrArg (op x) (congrArg (op y) (congrArg (op (op (op x y) (op z t))) (congrArg (op z) (h t z (op (op t z) (op (op (op x y) (op z t)) z)))))))
      p.trans (congrArg (op x) (congrArg (op y) (h (op (op x y) (op z t)) z (op t z))))
    calc
      op (op a (op (op w w) b)) (op (op w w) c)
          = op a (op (op (op w w) b) (op c (op w w))) := hfour a (op (op w w) b) (op w w) c
      _ = op a (op (op (op w w) b) c) := by rw [hrz c w]
      _ = op a (op (op (op w w) c) b) := by rw [hrswap (op w w) b c]
      _ = op a (op (op w w) (op b (op (op w w) c))) := by rw [h1]
  add_comm a b := by
    have houter := tarski_swap_outer h
    exact houter a (op w w) b
  add_zero a := by
    have hdiag := tarski_diag_const h
    have hrz := tarski_right_zero h
    rw [hdiag (op w w) w, hrz a w]
  zero_add a := by
    have hinv := tarski_involution h
    exact hinv (op w w) a
  add_neg a := by
    have hinv := tarski_involution h
    have hdiag := tarski_diag_const h
    rw [hinv (op w w) a, hdiag a w]
  sub_eq a b := by
    have hinv := tarski_involution h
    rw [hinv (op w w) b]

/-- Converse of Tarski's Theorem: every Abelian group subtraction satisfies `TarskiLaw`. -/
theorem abGroup_to_tarski {α : Type} (G : AbGroup α) : TarskiLaw G.sub := by
  intro x y z
  rw [G.sub_eq x y, G.sub_eq z, G.neg_add_distrib, G.neg_neg,
      G.sub_eq y, G.neg_add_distrib, G.neg_add_distrib, G.neg_neg,
      G.add_comm (G.neg z) (G.add x (G.neg y)),
      ← G.add_assoc y (G.add x (G.neg y)) (G.neg z),
      G.add_comm x (G.neg y), ← G.add_assoc y (G.neg y) x, G.add_neg, G.zero_add,
      G.sub_eq x, G.neg_add_distrib, G.neg_neg,
      ← G.add_assoc x (G.neg x) z, G.add_neg, G.zero_add]

/-- Pointwise congruence for `TarskiLaw` (avoids `funext` / `Quot.sound`). -/
theorem tarskiLaw_congr {α : Type} {op₁ op₂ : α → α → α}
    (h : ∀ a b : α, op₁ a b = op₂ a b) (hT : TarskiLaw op₁) : TarskiLaw op₂ := by
  intro x y z
  simp only [← h]
  exact hT x y z

/-! ### Section 1.2: The 6-Line Reduction `T_uu_2 → Tarski` and Master Abelian Fusion -/

/-- The 5-operation twisted Tarski law `T_uu_2`:
    `op x (op y (op (op z (op u u)) (op x y))) = z`. -/
def Tuu2Law {α : Type} (op : α → α → α) : Prop :=
  ∀ x y z u : α, op x (op y (op (op z (op u u)) (op x y))) = z

/-- **6-Line Proof of `T_uu_2 → Tarski` (Zero Axioms):**
    Proves right-identity `op c (op a a) = c` in 5 instantiations of `T_uu_2`,
    which immediately collapses `T_uu_2` into Tarski's single axiom. -/
theorem tuu2_to_tarski {α : Type} {op : α → α → α} (h : Tuu2Law op) : TarskiLaw op := by
  have h_right_id : ∀ c a : α, op c (op a a) = c := by
    intro c a
    let e  := op a a
    let c' := op c e
    let e' := op c' c'
    let y  := op e e'
    have h1 : op c y = c := h c e c a
    have h2 : op c (op y (op c' c)) = c := by
      have t := h c y c a
      rw [h1] at t; exact t
    have h3 : op c' c = e := by
      have t := h c' c e c'
      change op c' (op c (op y (op c' c))) = e at t
      rw [h2] at t; exact t
    have h4 : op c (op y (op y c)) = e := by
      have t := h c y e c'
      change op c (op y (op y (op c y))) = e at t
      rw [h1] at t; exact t
    have h5 : op y e = e := by
      have t := h y c e c'
      change op y (op c (op y (op y c))) = e at t
      rw [h4] at t; exact t
    have h6 : op c e = c := by
      rw [h3, h5] at h2; exact h2
    exact h6
  intro x y z
  have t := h x y z x
  rw [h_right_id z x] at t
  exact t

/-- **The Master Abelian Fusion Law:**
    Fuses Tarski's Abelian group axiom with an arbitrary family of equational defects
    `P Q : ι → α` into ONE single equational identity over `(α, op)`. -/
def MasterAbelianFusionLaw {α ι : Type} (op : α → α → α) (P Q : ι → α) : Prop :=
  ∀ x y z u : α, ∀ v : ι,
    op x (op y (op (op z (op (op (P v) u) (op (Q v) u))) (op x y))) = z

/-- **THE MASTER ABELIAN FUSION THEOREM (Zero Axioms, All Finite & Infinite Sets):**
    If there exists a specialization `s : ι` where `P s = Q s`, then
    `MasterAbelianFusionLaw op P Q` holds **if and only if**:
    1. `op` satisfies `TarskiLaw op` (hence `(α, op)` is an Abelian group under subtraction), AND
    2. `∀ v : ι, P v = Q v`. -/
theorem master_abelian_fusion {α ι : Type} (op : α → α → α) (P Q : ι → α)
    (s : ι) (hs : P s = Q s) :
    MasterAbelianFusionLaw op P Q ↔ (TarskiLaw op ∧ ∀ v : ι, P v = Q v) := by
  constructor
  · intro hM
    -- Step 1: specialize `v := s` to get `A := P s = Q s`
    let A := P s
    have hA : ∀ x y z u : α,
        op x (op y (op (op z (op (op A u) (op A u))) (op x y))) = z := by
      intro x y z u
      have t := hM x y z u s
      rw [← hs] at t
      exact t
    -- Step 2: `L_A : u ↦ op A u` is surjective (set `x := A`)
    have hLsurj : ∀ w : α, ∃ u : α, op A u = w := by
      intro w
      exact ⟨op A (op (op w (op (op A A) (op A A))) (op A A)), hA A A w A⟩
    -- Step 3: deduce `Tuu2Law op` and hence `TarskiLaw op`
    have hTuu2 : Tuu2Law op := by
      intro x y z w
      obtain ⟨u, hu⟩ := hLsurj w
      have t := hA x y z u
      rw [hu] at t
      exact t
    have hT : TarskiLaw op := tuu2_to_tarski hTuu2
    -- Step 4: in the Abelian group `(α, op)`, cancel `u` and deduce `P v = Q v`
    refine ⟨hT, ?_⟩
    intro v
    let G := tarskiToAbGroup op A hT
    have hv := hM A A A A v
    have hdiff : op (op (P v) A) (op (Q v) A) = G.sub (P v) (Q v) := by
      change G.sub (G.sub (P v) A) (G.sub (Q v) A) = G.sub (P v) (Q v)
      rw [G.sub_sub_sub, G.sub_eq, G.neg_add_distrib,
          G.add_assoc (P v) A, G.add_comm A (G.add (G.neg A) (G.neg (Q v))),
          G.add_assoc (G.neg A) (G.neg (Q v)) A, G.add_comm (G.neg (Q v)) A,
          ← G.add_assoc (G.neg A) A (G.neg (Q v)), G.neg_add, G.zero_add, ← G.sub_eq]
    rw [hdiff] at hv
    have hinv := tarski_involution hT
    have hrz := tarski_right_zero hT
    have hv2 : G.sub A (G.sub (P v) (Q v)) = A := by
      have t := hv
      rw [hrz _ A, hinv A] at t
      exact t
    have hzero : G.sub (P v) (Q v) = G.zero := by
      have h1 : G.add A (G.neg (G.sub (P v) (Q v))) = G.add A G.zero := by
        rw [← G.sub_eq, hv2, G.add_zero]
      have h2 := G.add_left_cancel h1
      have h3 := congrArg G.neg h2
      rw [G.neg_neg, G.neg_zero] at h3
      exact h3
    exact (G.sub_eq_zero_iff (P v) (Q v)).mp hzero
  · rintro ⟨hT, hPQ⟩
    intro x y z u v
    rw [hPQ v]
    have hrz := tarski_right_zero hT
    rw [hrz z (op (Q v) u)]
    exact hT x y z

/-! ### Section 1.3: Lossless Multi-Equation Folding (Zero Axioms) -/

/-- A defect family `(ι, P, Q)` with an explicit specialization witness `s : ι` where `P s = Q s`. -/
structure Defect (α : Type) where
  ι  : Type
  P  : ι → α
  Q  : ι → α
  s  : ι
  hs : P s = Q s

/-- Combine two independent defect families into one using `op` (subtraction in the Abelian group).
    Preserves syntactic specialization `P s = Q s` with zero extra hypotheses. -/
def Defect.combine {α : Type} (op : α → α → α) (D₁ D₂ : Defect α) : Defect α where
  ι := D₁.ι × D₂.ι
  P v := op (D₁.P v.1) (D₂.P v.2)
  Q v := op (D₁.Q v.1) (D₂.Q v.2)
  s := (D₁.s, D₂.s)
  hs := by rw [D₁.hs, D₂.hs]

/-- In any Abelian group `(α, G)`, the combined defect `D₁.combine G.sub D₂` holds universally
    **if and only if** BOTH `D₁` and `D₂` hold universally. -/
theorem Defect.combine_iff {α : Type} (G : AbGroup α) (D₁ D₂ : Defect α) :
    (∀ v : D₁.ι × D₂.ι, (D₁.combine G.sub D₂).P v = (D₁.combine G.sub D₂).Q v) ↔
    ((∀ v₁ : D₁.ι, D₁.P v₁ = D₁.Q v₁) ∧ (∀ v₂ : D₂.ι, D₂.P v₂ = D₂.Q v₂)) := by
  constructor
  · intro h
    have h1 : ∀ v₁ : D₁.ι, D₁.P v₁ = D₁.Q v₁ := by
      intro v₁
      have hv := h (v₁, D₂.s)
      change G.sub (D₁.P v₁) (D₂.P D₂.s) = G.sub (D₁.Q v₁) (D₂.Q D₂.s) at hv
      rw [D₂.hs] at hv
      rw [G.sub_eq, G.sub_eq] at hv
      exact G.add_right_cancel hv
    have h2 : ∀ v₂ : D₂.ι, D₂.P v₂ = D₂.Q v₂ := by
      intro v₂
      have hv := h (D₁.s, v₂)
      change G.sub (D₁.P D₁.s) (D₂.P v₂) = G.sub (D₁.Q D₁.s) (D₂.Q v₂) at hv
      rw [D₁.hs] at hv
      rw [G.sub_eq, G.sub_eq] at hv
      have hn := G.add_left_cancel hv
      have := congrArg G.neg hn
      rw [G.neg_neg, G.neg_neg] at this
      exact this
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩ ⟨v₁, v₂⟩
    change G.sub (D₁.P v₁) (D₂.P v₂) = G.sub (D₁.Q v₁) (D₂.Q v₂)
    rw [h1 v₁, h2 v₂]

/-- Trivial (empty) defect family on `Unit`. -/
def Defect.trivial {α : Type} (a : α) : Defect α where
  ι := Unit
  P _ := a
  Q _ := a
  s := ()
  hs := rfl

/-- Fold a finite list of `Defect α` into a single `Defect α` via `op`. -/
def foldDefects {α : Type} (op : α → α → α) (dflt : α) : List (Defect α) → Defect α
  | []      => Defect.trivial dflt
  | [D]     => D
  | D :: Ds => D.combine op (foldDefects op dflt Ds)

/-- Unfolding theorem: in an Abelian group, `foldDefects` vanishes universally iff every
    defect in the list vanishes universally. -/
theorem foldDefects_iff {α : Type} (G : AbGroup α) (dflt : α) :
    ∀ Ds : List (Defect α),
      (∀ v, (foldDefects G.sub dflt Ds).P v = (foldDefects G.sub dflt Ds).Q v) ↔
      (∀ D ∈ Ds, ∀ v : D.ι, D.P v = D.Q v)
  | [] => by
    constructor
    · intro _ D hmem; cases hmem
    · intro _ _; rfl
  | [D] => by
    constructor
    · intro h D' hmem
      cases hmem with
      | head => exact h
      | tail _ hm => cases hm
    · intro h; exact h D (List.Mem.head [])
  | D :: D' :: Ds => by
    have hcomb := Defect.combine_iff G D (foldDefects G.sub dflt (D' :: Ds))
    have hih := foldDefects_iff G dflt (D' :: Ds)
    constructor
    · intro h X hmem
      have ⟨hD, hDs⟩ := hcomb.mp h
      cases hmem with
      | head => exact hD
      | tail _ hm => exact (hih.mp hDs) X hm
    · intro h
      apply hcomb.mpr
      refine ⟨h D (List.Mem.head _), ?_⟩
      apply hih.mpr
      intro X hm
      exact h X (List.Mem.tail D hm)

end BeyondTorsionAndCommutativity


/-! ============================================================================
    PART II: TRACK 1 — BREAKING THE TORSION BARRIER
    (CHARACTERISTIC-ZERO TORSION-FREE SINGLE-AXIOM REALIZATION
     & THE ARCHIMEDEAN RADIUS-1/2 OBSTRUCTION THEOREM)
    ============================================================================ -/

namespace BeyondTorsionAndCommutativity

/-! ### Section 2.1: Additive Endomorphisms, Integer Scaling, and Polynomial Action -/

/-- Natural-number scalar multiplication in an Abelian group. -/
def nsmul {α : Type} (G : AbGroup α) : Nat → α → α
  | 0,     _ => G.zero
  | n + 1, x => G.add x (nsmul G n x)

/-- Integer scalar multiplication in an Abelian group. -/
def zsmul {α : Type} (G : AbGroup α) : Int → α → α
  | Int.ofNat n   , x => nsmul G n x
  | Int.negSucc n , x => G.neg (nsmul G (n + 1) x)

/-- Iterated endomorphism application `A^[n] x`. -/
def iter {α : Type} (A : α → α) : Nat → α → α
  | 0,     x => x
  | n + 1, x => A (iter A n x)

/-- An additive group endomorphism of `(α, G)`. -/
def IsAddEndo {α : Type} (G : AbGroup α) (A : α → α) : Prop :=
  ∀ a b : α, A (G.add a b) = G.add (A a) (A b)

theorem IsAddEndo.map_zero {α : Type} {G : AbGroup α} {A : α → α} (hA : IsAddEndo G A) :
    A G.zero = G.zero := by
  have h : G.add (A G.zero) (A G.zero) = G.add (A G.zero) G.zero := by
    rw [← hA G.zero G.zero, G.add_zero, G.add_zero]
  exact G.add_left_cancel h

theorem IsAddEndo.map_neg {α : Type} {G : AbGroup α} {A : α → α} (hA : IsAddEndo G A) (a : α) :
    A (G.neg a) = G.neg (A a) := by
  apply G.add_left_cancel (a := A a)
  rw [← hA a (G.neg a), G.add_neg, hA.map_zero, G.add_neg]

theorem IsAddEndo.map_sub {α : Type} {G : AbGroup α} {A : α → α} (hA : IsAddEndo G A) (a b : α) :
    A (G.sub a b) = G.sub (A a) (A b) := by
  rw [G.sub_eq, G.sub_eq, hA, hA.map_neg]

theorem IsAddEndo.map_nsmul {α : Type} {G : AbGroup α} {A : α → α} (hA : IsAddEndo G A) :
    ∀ (n : Nat) (x : α), A (nsmul G n x) = nsmul G n (A x)
  | 0,     _ => hA.map_zero
  | n + 1, x => by
    change A (G.add x (nsmul G n x)) = G.add (A x) (nsmul G n (A x))
    rw [hA, hA.map_nsmul n x]

theorem IsAddEndo.map_zsmul {α : Type} {G : AbGroup α} {A : α → α} (hA : IsAddEndo G A) :
    ∀ (k : Int) (x : α), A (zsmul G k x) = zsmul G k (A x)
  | Int.ofNat n,   x => hA.map_nsmul n x
  | Int.negSucc n, x => by
    change A (G.neg (nsmul G (n + 1) x)) = G.neg (nsmul G (n + 1) (A x))
    rw [hA.map_neg, hA.map_nsmul]

theorem nsmul_zero {α : Type} (G : AbGroup α) : ∀ n : Nat, nsmul G n G.zero = G.zero
  | 0     => rfl
  | n + 1 => by change G.add G.zero (nsmul G n G.zero) = G.zero; rw [G.zero_add, nsmul_zero G n]

theorem zsmul_zero {α : Type} (G : AbGroup α) : ∀ k : Int, zsmul G k G.zero = G.zero
  | Int.ofNat n   => nsmul_zero G n
  | Int.negSucc n => by change G.neg (nsmul G (n + 1) G.zero) = G.zero; rw [nsmul_zero, G.neg_zero]

theorem nsmul_add {α : Type} (G : AbGroup α) :
    ∀ (n : Nat) (x y : α), nsmul G n (G.add x y) = G.add (nsmul G n x) (nsmul G n y)
  | 0,     _, _ => (G.add_zero G.zero).symm
  | n + 1, x, y => by
    change G.add (G.add x y) (nsmul G n (G.add x y)) =
           G.add (G.add x (nsmul G n x)) (G.add y (nsmul G n y))
    rw [nsmul_add G n x y]
    rw [G.add_assoc x y, ← G.add_assoc y (nsmul G n x), G.add_comm y (nsmul G n x),
        G.add_assoc (nsmul G n x) y, ← G.add_assoc x (nsmul G n x)]

theorem nsmul_add_nat {α : Type} (G : AbGroup α) :
    ∀ (m n : Nat) (x : α), nsmul G (m + n) x = G.add (nsmul G m x) (nsmul G n x)
  | 0,     n, x => by rw [Nat.zero_add]; change nsmul G n x = G.add G.zero (nsmul G n x); rw [G.zero_add]
  | m + 1, n, x => by
    have h1 : m + 1 + n = (m + n) + 1 := Nat.succ_add m n
    rw [h1]
    change G.add x (nsmul G (m + n) x) = G.add (G.add x (nsmul G m x)) (nsmul G n x)
    rw [nsmul_add_nat G m n x, G.add_assoc]

theorem zsmul_add_elem {α : Type} (G : AbGroup α) :
    ∀ (k : Int) (x y : α), zsmul G k (G.add x y) = G.add (zsmul G k x) (zsmul G k y)
  | Int.ofNat n,   x, y => nsmul_add G n x y
  | Int.negSucc n, x, y => by
    change G.neg (nsmul G (n + 1) (G.add x y)) =
           G.add (G.neg (nsmul G (n + 1) x)) (G.neg (nsmul G (n + 1) y))
    rw [nsmul_add, G.neg_add_distrib]

theorem zsmul_neg_coeff {α : Type} (G : AbGroup α) :
    ∀ (k : Int) (x : α), zsmul G (-k) x = G.neg (zsmul G k x)
  | Int.ofNat 0,       x => (G.neg_zero).symm
  | Int.ofNat (n + 1), x => rfl
  | Int.negSucc n,     x => by
    change nsmul G (n + 1) x = G.neg (G.neg (nsmul G (n + 1) x))
    exact (G.neg_neg _).symm

theorem zsmul_add_coeff {α : Type} (G : AbGroup α) (k m : Int) (x : α) :
    zsmul G (k + m) x = G.add (zsmul G k x) (zsmul G m x) := by
  have hsub : ∀ (a b : Nat), zsmul G (Int.ofNat a - Int.ofNat b) x =
      G.sub (nsmul G a x) (nsmul G b x) := by
    intro a b
    by_cases hle : b ≤ a
    · have hk : Int.ofNat a - Int.ofNat b = Int.ofNat (a - b) := (Int.ofNat_sub hle).symm
      rw [hk]
      change nsmul G (a - b) x = G.sub (nsmul G a x) (nsmul G b x)
      have ha : (a - b) + b = a := Nat.sub_add_cancel hle
      have hsum := nsmul_add_nat G (a - b) b x
      rw [ha] at hsum
      rw [hsum, G.add_sub_cancel]
    · have hlt : a < b := Nat.lt_of_not_le hle
      have hpos : 1 ≤ b - a := Nat.sub_pos_of_lt hlt
      have hb1 : b - a - 1 + 1 = b - a := Nat.sub_add_cancel hpos
      have hb : (b - a - 1 + 1) + a = b := by rw [hb1]; exact Nat.sub_add_cancel (Nat.le_of_lt hlt)
      have hk : Int.ofNat a - Int.ofNat b = Int.negSucc (b - a - 1) := by
        have hba : Int.ofNat b - Int.ofNat a = Int.ofNat (b - a) := (Int.ofNat_sub (Nat.le_of_lt hlt)).symm
        have hns : Int.negSucc (b - a - 1) = -Int.ofNat (b - a - 1 + 1) := rfl
        rw [hns, hb1, ← hba, Int.neg_sub]
      rw [hk]
      change G.neg (nsmul G (b - a - 1 + 1) x) = G.sub (nsmul G a x) (nsmul G b x)
      have hsum := nsmul_add_nat G (b - a - 1 + 1) a x
      rw [hb] at hsum
      apply G.add_right_cancel (a := nsmul G b x)
      rw [G.sub_add_cancel, hsum, G.add_comm (nsmul G (b - a - 1 + 1) x) (nsmul G a x),
          ← G.add_assoc, G.add_comm (G.neg _) (nsmul G a x), G.add_assoc, G.neg_add, G.add_zero]
  cases k with
  | ofNat a =>
    cases m with
    | ofNat b => exact nsmul_add_nat G a b x
    | negSucc b =>
      have h1 : Int.ofNat a + Int.negSucc b = Int.ofNat a - Int.ofNat (b + 1) := rfl
      rw [h1, hsub a (b + 1), G.sub_eq]; rfl
  | negSucc a =>
    cases m with
    | ofNat b =>
      have h1 : Int.negSucc a + Int.ofNat b = Int.ofNat b - Int.ofNat (a + 1) := by
        rw [Int.add_comm]; rfl
      rw [h1, hsub b (a + 1), G.sub_eq, G.add_comm]; rfl
    | negSucc b =>
      have h1 : Int.negSucc a + Int.negSucc b = Int.negSucc (a + b + 1) := by
        have e1 : Int.negSucc a = -Int.ofNat (a + 1) := rfl
        have e2 : Int.negSucc b = -Int.ofNat (b + 1) := rfl
        have e3 : Int.negSucc (a + b + 1) = -Int.ofNat ((a + 1) + (b + 1)) := by
          have : a + b + 1 + 1 = (a + 1) + (b + 1) := by
            rw [Nat.add_assoc a 1 (b + 1), Nat.add_comm 1 (b + 1), ← Nat.add_assoc a (b + 1) 1, ← Nat.add_assoc a b 1]
          rw [← this]; rfl
        rw [e1, e2, e3, ← Int.neg_add]; rfl
      rw [h1]
      change G.neg (nsmul G (a + b + 1 + 1) x) = G.add (G.neg (nsmul G (a + 1) x)) (G.neg (nsmul G (b + 1) x))
      have h2 : a + b + 1 + 1 = (a + 1) + (b + 1) := by
        rw [Nat.add_assoc a 1 (b + 1), Nat.add_comm 1 (b + 1), ← Nat.add_assoc a (b + 1) 1, ← Nat.add_assoc a b 1]
      rw [h2, nsmul_add_nat, G.neg_add_distrib]

theorem zsmul_sub_coeff {α : Type} (G : AbGroup α) (k m : Int) (x : α) :
    zsmul G (k - m) x = G.sub (zsmul G k x) (zsmul G m x) := by
  have h1 : k - m = k + (-m) := Int.sub_eq_add_neg
  rw [h1, zsmul_add_coeff, zsmul_neg_coeff, G.sub_eq]

theorem zsmul_mul_coeff {α : Type} (G : AbGroup α) (k m : Int) (x : α) :
    zsmul G (k * m) x = zsmul G k (zsmul G m x) := by
  have hnat : ∀ (a : Nat) (y : α), nsmul G a (zsmul G m y) = zsmul G (Int.ofNat a * m) y := by
    intro a y
    induction a with
    | zero =>
      have h0 : Int.ofNat 0 * m = 0 := Int.zero_mul m
      rw [h0]; rfl
    | succ a ih =>
      have h1 : Int.ofNat (a + 1) * m = m + Int.ofNat a * m := by
        change (↑a + 1) * m = m + ↑a * m
        rw [Int.add_mul, Int.one_mul, Int.add_comm]
      rw [h1, zsmul_add_coeff]
      change G.add (zsmul G m y) (nsmul G a (zsmul G m y)) = _
      rw [ih]
  cases k with
  | ofNat a => exact (hnat a x).symm
  | negSucc a =>
    have h1 : Int.negSucc a * m = -(Int.ofNat (a + 1) * m) := by
      have : Int.negSucc a = -Int.ofNat (a + 1) := rfl
      rw [this, Int.neg_mul]
    rw [h1, zsmul_neg_coeff, ← hnat (a + 1) x]; rfl

/-- Polynomials over `ℤ` represented as ascending coefficient lists `[c₀, c₁, ..., c_d]`. -/
abbrev ZPoly := List Int

def zpolyAdd : ZPoly → ZPoly → ZPoly
  | [],      q       => q
  | p,       []      => p
  | a :: ps, b :: qs => (a + b) :: zpolyAdd ps qs

def zpolyNeg : ZPoly → ZPoly
  | []      => []
  | a :: ps => (-a) :: zpolyNeg ps

def zpolySub (p q : ZPoly) : ZPoly := zpolyAdd p (zpolyNeg q)

def zpolyMulX (p : ZPoly) : ZPoly := 0 :: p

def zpolyScale (c : Int) : ZPoly → ZPoly
  | []      => []
  | a :: ps => (c * a) :: zpolyScale c ps

def zpolyMul : ZPoly → ZPoly → ZPoly
  | [],      _ => []
  | a :: ps, q => zpolyAdd (zpolyScale a q) (zpolyMulX (zpolyMul ps q))

/-- Action of `p ∈ ℤ[t]` on an element `x` via an endomorphism `A : α → α`. -/
def evalPoly {α : Type} (G : AbGroup α) (A : α → α) : ZPoly → α → α
  | [],      _ => G.zero
  | c :: cs, x => G.add (zsmul G c x) (evalPoly G A cs (A x))

private theorem evalPoly_nil {α : Type} (G : AbGroup α) (A : α → α) (x : α) :
    evalPoly G A [] x = G.zero := rfl

private theorem evalPoly_cons_zero {α : Type} (G : AbGroup α) (A : α → α) (cs : ZPoly) (x : α) :
    evalPoly G A (0 :: cs) x = evalPoly G A cs (A x) := G.zero_add _

private theorem evalPoly_cons_one {α : Type} (G : AbGroup α) (A : α → α) (cs : ZPoly) (x : α) :
    evalPoly G A (1 :: cs) x = G.add x (evalPoly G A cs (A x)) := by
  change G.add (G.add x G.zero) _ = _
  rw [G.add_zero]

private theorem evalPoly_cons_negOne {α : Type} (G : AbGroup α) (A : α → α) (cs : ZPoly) (x : α) :
    evalPoly G A (-1 :: cs) x = G.add (G.neg x) (evalPoly G A cs (A x)) := by
  change G.add (G.neg (G.add x G.zero)) _ = _
  rw [G.add_zero]

theorem evalPoly_zero_arg {α : Type} (G : AbGroup α) {A : α → α} (hA : IsAddEndo G A) :
    ∀ p : ZPoly, evalPoly G A p G.zero = G.zero
  | []      => rfl
  | c :: cs => by
    change G.add (zsmul G c G.zero) (evalPoly G A cs (A G.zero)) = G.zero
    rw [zsmul_zero, hA.map_zero, evalPoly_zero_arg G hA cs, G.add_zero]

theorem evalPoly_map_add {α : Type} (G : AbGroup α) {A : α → α} (hA : IsAddEndo G A) :
    ∀ (p : ZPoly) (x y : α), evalPoly G A p (G.add x y) = G.add (evalPoly G A p x) (evalPoly G A p y)
  | [],      _, _ => (G.add_zero G.zero).symm
  | c :: cs, x, y => by
    change G.add (zsmul G c (G.add x y)) (evalPoly G A cs (A (G.add x y))) =
           G.add (G.add (zsmul G c x) (evalPoly G A cs (A x)))
                 (G.add (zsmul G c y) (evalPoly G A cs (A y)))
    rw [zsmul_add_elem, hA, evalPoly_map_add G hA cs]
    rw [G.add_assoc (zsmul G c x) (zsmul G c y),
        ← G.add_assoc (zsmul G c y) (evalPoly G A cs (A x)),
        G.add_comm (zsmul G c y) (evalPoly G A cs (A x)),
        G.add_assoc (evalPoly G A cs (A x)) (zsmul G c y),
        ← G.add_assoc (zsmul G c x) (evalPoly G A cs (A x))]

theorem evalPoly_comm_A {α : Type} (G : AbGroup α) {A : α → α} (hA : IsAddEndo G A) :
    ∀ (p : ZPoly) (x : α), A (evalPoly G A p x) = evalPoly G A p (A x)
  | [],      _ => hA.map_zero
  | c :: cs, x => by
    change A (G.add (zsmul G c x) (evalPoly G A cs (A x))) =
           G.add (zsmul G c (A x)) (evalPoly G A cs (A (A x)))
    rw [hA, hA.map_zsmul, evalPoly_comm_A G hA cs]

theorem evalPoly_add {α : Type} (G : AbGroup α) (A : α → α) :
    ∀ (p q : ZPoly) (x : α), evalPoly G A (zpolyAdd p q) x = G.add (evalPoly G A p x) (evalPoly G A q x)
  | [],      q,       x => by change evalPoly G A q x = G.add G.zero (evalPoly G A q x); rw [G.zero_add]
  | c :: ps, [],      x => by change evalPoly G A (c :: ps) x = G.add (evalPoly G A (c :: ps) x) G.zero; rw [G.add_zero]
  | a :: ps, b :: qs, x => by
    change G.add (zsmul G (a + b) x) (evalPoly G A (zpolyAdd ps qs) (A x)) =
           G.add (G.add (zsmul G a x) (evalPoly G A ps (A x)))
                 (G.add (zsmul G b x) (evalPoly G A qs (A x)))
    rw [zsmul_add_coeff, evalPoly_add G A ps qs]
    rw [G.add_assoc (zsmul G a x) (zsmul G b x),
        ← G.add_assoc (zsmul G b x) (evalPoly G A ps (A x)),
        G.add_comm (zsmul G b x) (evalPoly G A ps (A x)),
        G.add_assoc (evalPoly G A ps (A x)) (zsmul G b x),
        ← G.add_assoc (zsmul G a x) (evalPoly G A ps (A x))]

theorem evalPoly_neg {α : Type} (G : AbGroup α) (A : α → α) :
    ∀ (p : ZPoly) (x : α), evalPoly G A (zpolyNeg p) x = G.neg (evalPoly G A p x)
  | [],      _ => (G.neg_zero).symm
  | c :: ps, x => by
    change G.add (zsmul G (-c) x) (evalPoly G A (zpolyNeg ps) (A x)) =
           G.neg (G.add (zsmul G c x) (evalPoly G A ps (A x)))
    rw [zsmul_neg_coeff, evalPoly_neg G A ps, G.neg_add_distrib]

theorem evalPoly_sub {α : Type} (G : AbGroup α) (A : α → α) (p q : ZPoly) (x : α) :
    evalPoly G A (zpolySub p q) x = G.sub (evalPoly G A p x) (evalPoly G A q x) := by
  unfold zpolySub
  rw [evalPoly_add, evalPoly_neg, G.sub_eq]

theorem evalPoly_mulX {α : Type} (G : AbGroup α) (A : α → α) (p : ZPoly) (x : α) :
    evalPoly G A (zpolyMulX p) x = evalPoly G A p (A x) := by
  change G.add G.zero (evalPoly G A p (A x)) = evalPoly G A p (A x)
  exact G.zero_add _

theorem evalPoly_scale {α : Type} (G : AbGroup α) (A : α → α) (c : Int) :
    ∀ (p : ZPoly) (x : α), evalPoly G A (zpolyScale c p) x = zsmul G c (evalPoly G A p x)
  | [],      _ => (zsmul_zero G c).symm
  | a :: ps, x => by
    change G.add (zsmul G (c * a) x) (evalPoly G A (zpolyScale c ps) (A x)) =
           zsmul G c (G.add (zsmul G a x) (evalPoly G A ps (A x)))
    rw [zsmul_mul_coeff, evalPoly_scale G A c ps, zsmul_add_elem]

theorem evalPoly_mul {α : Type} (G : AbGroup α) {A : α → α} (hA : IsAddEndo G A) :
    ∀ (p q : ZPoly) (x : α), evalPoly G A (zpolyMul p q) x = evalPoly G A p (evalPoly G A q x)
  | [],      _, _ => rfl
  | a :: ps, q, x => by
    change evalPoly G A (zpolyAdd (zpolyScale a q) (zpolyMulX (zpolyMul ps q))) x =
           G.add (zsmul G a (evalPoly G A q x)) (evalPoly G A ps (A (evalPoly G A q x)))
    rw [evalPoly_add, evalPoly_scale, evalPoly_mulX, evalPoly_mul G hA ps q (A x),
        evalPoly_comm_A G hA q x]

/-- Pure-magma integer scaling and polynomial evaluation defined solely from a binary
    subtraction `op` and zero `z₀` (definitionally equal to `evalPoly` on `tarskiToAbGroup`). -/
def magmaNsmul {α : Type} (op : α → α → α) (z₀ : α) : Nat → α → α
  | 0,     _ => z₀
  | n + 1, x => op x (op z₀ (magmaNsmul op z₀ n x))

def magmaZsmul {α : Type} (op : α → α → α) (z₀ : α) : Int → α → α
  | Int.ofNat n   , x => magmaNsmul op z₀ n x
  | Int.negSucc n , x => op z₀ (magmaNsmul op z₀ (n + 1) x)

def magmaEvalPoly {α : Type} (op : α → α → α) (z₀ : α) (A : α → α) : ZPoly → α → α
  | [],      _ => z₀
  | c :: cs, x => op (magmaZsmul op z₀ c x) (op z₀ (magmaEvalPoly op z₀ A cs (A x)))

private theorem magmaNsmul_eq_nsmul {α : Type} (G : AbGroup α)
    {op : α → α → α} {z₀ : α} (hop : ∀ a b, op a b = G.sub a b) (hz₀ : z₀ = G.zero) :
    ∀ (n : Nat) (x : α), magmaNsmul op z₀ n x = nsmul G n x
  | 0,     _ => hz₀
  | n + 1, x => by
    change op x (op z₀ (magmaNsmul op z₀ n x)) = G.add x (nsmul G n x)
    rw [magmaNsmul_eq_nsmul G hop hz₀ n x, hop, hop, hz₀, G.zero_sub, G.sub_neg]

private theorem magmaZsmul_eq_zsmul {α : Type} (G : AbGroup α)
    {op : α → α → α} {z₀ : α} (hop : ∀ a b, op a b = G.sub a b) (hz₀ : z₀ = G.zero) :
    ∀ (k : Int) (x : α), magmaZsmul op z₀ k x = zsmul G k x
  | Int.ofNat n,   x => magmaNsmul_eq_nsmul G hop hz₀ n x
  | Int.negSucc n, x => by
    change op z₀ (magmaNsmul op z₀ (n + 1) x) = G.neg (nsmul G (n + 1) x)
    rw [magmaNsmul_eq_nsmul G hop hz₀ (n + 1) x, hop, hz₀, G.zero_sub]

theorem magmaEvalPoly_eq_evalPoly {α : Type} (G : AbGroup α)
    {op : α → α → α} {z₀ : α} {A' A : α → α}
    (hop : ∀ a b, op a b = G.sub a b) (hz₀ : z₀ = G.zero) (hA' : ∀ u, A' u = A u) :
    ∀ (p : ZPoly) (x : α), magmaEvalPoly op z₀ A' p x = evalPoly G A p x
  | [],      _ => hz₀
  | c :: cs, x => by
    change op (magmaZsmul op z₀ c x) (op z₀ (magmaEvalPoly op z₀ A' cs (A' x))) =
           G.add (zsmul G c x) (evalPoly G A cs (A x))
    rw [magmaZsmul_eq_zsmul G hop hz₀, magmaEvalPoly_eq_evalPoly G hop hz₀ hA' cs,
        hop, hop, hz₀, hA', G.zero_sub, G.sub_neg]

/-! ### Section 2.2: Unary Magma Inversion Terms & The Torsion-Free Single-Axiom Compiler -/

/-- A unary magma term built from `e` (putative zero), `u` (argument), and `*`. -/
inductive UnaryInvTerm where
  | zero : UnaryInvTerm
  | var  : UnaryInvTerm
  | mul  : UnaryInvTerm → UnaryInvTerm → UnaryInvTerm
  deriving DecidableEq, Repr

/-- Evaluate a `UnaryInvTerm` in an arbitrary magma `(α, star)` with zero parameter `e` and input `u`. -/
def evalInv {α : Type} (star : α → α → α) (e u : α) : UnaryInvTerm → α
  | .zero      => e
  | .var       => u
  | .mul t₁ t₂ => star (evalInv star e u t₁) (evalInv star e u t₂)

/-- **Idempotent Collapse Lemma:** If `e * e = e`, then every `UnaryInvTerm` evaluated at
    `u = e` collapses to `e`. -/
theorem evalInv_idemp {α : Type} (star : α → α → α) (e : α) (he : star e e = e) :
    ∀ T : UnaryInvTerm, evalInv star e e T = e
  | .zero      => rfl
  | .var       => rfl
  | .mul t₁ t₂ => by
    change star (evalInv star e e t₁) (evalInv star e e t₂) = e
    rw [evalInv_idemp star e he t₁, evalInv_idemp star e he t₂, he]

/-- The free `ℤ[t]` polynomial realized by `T : UnaryInvTerm` in `x * y = t(x - y)`. -/
def invTermPoly : UnaryInvTerm → ZPoly
  | .zero      => []
  | .var       => [1]
  | .mul t₁ t₂ => zpolyMulX (zpolySub (invTermPoly t₁) (invTermPoly t₂))

/-- Structural identity: in `x * y = A (x - y)` with `A` additive, `evalInv` equals `evalPoly (invTermPoly T)`
    (pointwise hypotheses avoid `funext` / `Quot.sound`). -/
theorem evalInv_eq_evalPoly {α : Type} (G : AbGroup α) {A : α → α} (hA : IsAddEndo G A)
    {star : α → α → α} {e : α} (hStar : ∀ x y, star x y = A (G.sub x y)) (he : e = G.zero)
    (u : α) :
    ∀ T : UnaryInvTerm,
      evalInv star e u T = evalPoly G A (invTermPoly T) u
  | .zero => he
  | .var  => by
    change u = G.add (G.add u G.zero) G.zero
    rw [G.add_zero, G.add_zero]
  | .mul t₁ t₂ => by
    change star (evalInv star e u t₁) (evalInv star e u t₂) =
           evalPoly G A (zpolyMulX (zpolySub (invTermPoly t₁) (invTermPoly t₂))) u
    rw [hStar, evalInv_eq_evalPoly G hA hStar he u t₁, evalInv_eq_evalPoly G hA hStar he u t₂,
        evalPoly_mulX, evalPoly_sub,
        ← evalPoly_comm_A G hA (invTermPoly t₁), ← evalPoly_comm_A G hA (invTermPoly t₂),
        hA.map_sub]

private theorem list_mem_map_of_mem {α : Type u} {β : Type v} (f : α → β) {a : α} :
    ∀ {xs : List α}, a ∈ xs → f a ∈ xs.map f
  | _ :: _, .head _   => .head _
  | _ :: _, .tail _ h => .tail _ (list_mem_map_of_mem f h)

private theorem list_mem_of_mem_map {α : Type u} {β : Type v} (f : α → β) {b : β} :
    ∀ {xs : List α}, b ∈ xs.map f → ∃ a ∈ xs, f a = b
  | [],     h => nomatch h
  | x :: _, .head _   => ⟨x, .head _, rfl⟩
  | _ :: _, .tail _ h => let ⟨a, ha, hab⟩ := list_mem_of_mem_map f h; ⟨a, .tail _ ha, hab⟩

/-- Build the folded defect list for the Torsion-Free Single-Axiom Compiler at basepoint `w`. -/
def torsionFreeDefect {α : Type} (invT : UnaryInvTerm) (extraRels : List ZPoly)
    (star : α → α → α) (w : α) : Defect α :=
  let e := star w w
  let op : α → α → α := fun a b => evalInv star e (star a b) invT
  let z₀ := op w w
  let dConst : Defect α :=
    { ι := α, P := fun v => star v v, Q := fun _ => e, s := w, hs := rfl }
  let dAff : Defect α :=
    { ι := α × α
      P := fun ab => op (star ab.1 ab.2) (star (op ab.1 ab.2) e)
      Q := fun ab => op (star ab.1 ab.1) (star (op ab.1 ab.1) e)
      s := (w, w), hs := rfl }
  let dAdd : Defect α :=
    { ι := α × α
      P := fun ab => op (star (op ab.1 ab.2) e) (star ab.1 e)
      Q := fun ab => op (star (op ab.2 ab.2) e) (star ab.2 e)
      s := (w, w), hs := rfl }
  let dInv : Defect α :=
    { ι := α
      P := fun a => op (evalInv star e (star a e) invT) a
      Q := fun _ => op (evalInv star e (star z₀ e) invT) z₀
      s := z₀, hs := rfl }
  let dExtras : List (Defect α) := extraRels.map fun p =>
    { ι := α
      P := fun a => magmaEvalPoly op z₀ (fun u => star u e) p a
      Q := fun _ => magmaEvalPoly op z₀ (fun u => star u e) p z₀
      s := z₀, hs := rfl }
  foldDefects op w ([dConst, dAff, dAdd, dInv] ++ dExtras)

/-- **THE TORSION-FREE SINGLE PURE-MAGMA IDENTITY:**
    Compiles any algebraic unit inversion term `invT` and arbitrary polynomial ideal
    `extraRels ⊆ ℤ[t]` into **one single universal pure-magma equation**, with **zero
    torsion relation `A^k = id`**. -/
def TorsionFreeSingleAxiom (invT : UnaryInvTerm) (extraRels : List ZPoly)
    {α : Type} (star : α → α → α) : Prop :=
  ∀ w : α,
    let op : α → α → α := fun a b => evalInv star (star w w) (star a b) invT
    let D := torsionFreeDefect invT extraRels star w
    MasterAbelianFusionLaw op D.P D.Q

/-- **THEOREM 2.1 — TORSION-FREE UNIVERSAL SINGLE-AXIOM REALIZATION (ALL FINITE & INFINITE MODELS):**
    For any nonempty magma `(α, star)` (witness `w₀ : α`), any `invT : UnaryInvTerm`,
    and any finite list of integer polynomials `extraRels : List ZPoly`, the single
    pure-magma identity `TorsionFreeSingleAxiom invT extraRels star` holds **if and only if**
    there exist an Abelian group structure `G : AbGroup α` and an additive endomorphism
    `A : α → α` such that:
    1. `∀ a b, star a b = A (G.sub a b)`,
    2. `∀ a, evalPoly G A (invTermPoly invT) (A a) = a` (infinite-order unit inverse!),
    3. `∀ p ∈ extraRels, ∀ a, evalPoly G A p a = G.zero`. -/
theorem torsion_free_universal_realization {α : Type} (w₀ : α)
    (invT : UnaryInvTerm) (extraRels : List ZPoly) (star : α → α → α) :
    TorsionFreeSingleAxiom invT extraRels star ↔
    ∃ (G : AbGroup α) (A : α → α),
      IsAddEndo G A ∧
      (∀ a b : α, star a b = A (G.sub a b)) ∧
      (∀ a : α, evalPoly G A (invTermPoly invT) (A a) = a) ∧
      (∀ p ∈ extraRels, ∀ a : α, evalPoly G A p a = G.zero) := by
  constructor
  · intro hAx
    let e := star w₀ w₀
    let op : α → α → α := fun a b => evalInv star e (star a b) invT
    let D := torsionFreeDefect invT extraRels star w₀
    have hMF : MasterAbelianFusionLaw op D.P D.Q := hAx w₀
    have ⟨hT, hDef⟩ := (master_abelian_fusion op D.P D.Q D.s D.hs).mp hMF
    let G := tarskiToAbGroup op w₀ hT
    -- Extract all defects from `foldDefects_iff`
    let z₀ : α := op w₀ w₀
    have hAll := (foldDefects_iff G w₀ _).mp hDef
    -- 1. Constant diagonal: `∀ v, star v v = e`
    have hConst : ∀ v : α, star v v = e := by
      have hm := hAll _ (List.Mem.head _)
      exact hm
    -- 2. Affine linearity: `op (star a b) (star (op a b) e) = op (star a a) (star (op a a) e)`
    have hAff : ∀ a b : α,
        G.sub (star a b) (star (G.sub a b) e) = G.sub (star a a) (star (G.sub a a) e) := by
      have hm := hAll _ (List.Mem.tail _ (List.Mem.head _))
      intro a b; exact hm (a, b)
    -- 3. Additivity of `R_e(u) = star u e` (shifted by `c := star G.zero e`)
    have hAddRaw : ∀ a b : α,
        G.sub (star (G.sub a b) e) (star a e) = G.sub (star (G.sub b b) e) (star b e) := by
      have hm := hAll _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
      intro a b; exact hm (a, b)
    -- 4. Unit inversion defect
    have hInvRaw : ∀ a : α,
        G.sub (evalInv star e (star a e) invT) a =
        G.sub (evalInv star e (star z₀ e) invT) z₀ := by
      have hm := hAll _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))
      exact hm
    -- Define `A₀(u) := G.sub (star u e) (star G.zero e)` and prove `IsAddEndo G A₀`
    let c := star G.zero e
    let A₀ : α → α := fun u => G.sub (star u e) c
    have hA₀_sub : ∀ a b : α, A₀ (G.sub a b) = G.sub (A₀ a) (A₀ b) := by
      intro a b
      have h1 := hAddRaw a b
      rw [G.sub_self b] at h1
      -- `star (a - b) e - star a e = c - star b e`
      -- Hence `star (a - b) e - c = star a e - star b e = (star a e - c) - (star b e - c)`
      have h2 : G.sub (star (G.sub a b) e) c = G.sub (star a e) (star b e) :=
        (G.sub_eq_sub_iff _ _ _ _).mp h1
      have h3 : G.sub (A₀ a) (A₀ b) = G.sub (star a e) (star b e) := by
        change G.sub (G.sub (star a e) c) (G.sub (star b e) c) = G.sub (star a e) (star b e)
        rw [G.sub_sub_sub, G.sub_eq, G.neg_add_distrib,
            G.add_assoc (star a e) c, G.add_comm c (G.add (G.neg c) (G.neg (star b e))),
            G.add_assoc (G.neg c) (G.neg (star b e)) c, G.add_comm (G.neg (star b e)) c,
            ← G.add_assoc (G.neg c) c (G.neg (star b e)), G.neg_add, G.zero_add, ← G.sub_eq]
      exact h2.trans h3.symm
    have hA₀_zero : A₀ G.zero = G.zero := G.sub_self c
    have hA₀_neg : ∀ b : α, A₀ (G.neg b) = G.neg (A₀ b) := by
      intro b
      rw [← G.zero_sub b, hA₀_sub, hA₀_zero, G.zero_sub]
    have hA₀_endo : IsAddEndo G A₀ := by
      intro a b
      rw [← G.sub_neg a b, hA₀_sub, hA₀_neg, G.sub_neg]
    -- Show `star a b = G.add (A₀ (G.sub a b)) e`!
    have hStarAff : ∀ a b : α, star a b = G.add (A₀ (G.sub a b)) e := by
      intro a b
      have h1 := hAff a b
      rw [hConst a, G.sub_self a] at h1
      -- `star a b - star (a - b) e = e - c`
      have h2 := (G.sub_eq_sub_iff (star a b) (star (G.sub a b) e) e c).mp h1
      -- `star a b - e = star (a - b) e - c = A₀ (a - b)`
      have h3 := congrArg (fun x => G.add x e) h2
      rw [G.sub_add_cancel] at h3
      exact h3
    -- **AUTOMATIC CONSTANT COLLAPSE (3 LINES!):**
    -- `star e e = A₀ (e - e) + e = e`, so `evalInv star e e invT = e` by `evalInv_idemp`.
    -- Yet `G.zero = op G.zero G.zero = evalInv star e (star G.zero G.zero) invT = evalInv star e e invT`!
    have he_idemp : star e e = e := hConst e
    have he_eq_zero : e = G.zero := by
      have h1 : op G.zero G.zero = G.zero := G.sub_self G.zero
      have h2 : op G.zero G.zero = evalInv star e e invT := by
        change evalInv star e (star G.zero G.zero) invT = evalInv star e e invT
        rw [hConst G.zero]
      rw [h2, evalInv_idemp star e he_idemp] at h1
      exact h1
    have hc_eq_zero : c = G.zero := by
      change star G.zero e = G.zero
      rw [he_eq_zero, hConst G.zero, he_eq_zero]
    -- Now `star a b = A₀ (G.sub a b)` AND `star u e = A₀ u`!
    have hStar : ∀ a b : α, star a b = A₀ (G.sub a b) := by
      intro a b; rw [hStarAff a b, he_eq_zero, G.add_zero]
    have hRe : ∀ u : α, star u e = A₀ u := by
      intro u; rw [hStar u e, he_eq_zero, G.sub_zero]
    -- Deduce unit inversion `evalPoly G A₀ (invTermPoly invT) (A₀ a) = a`!
    have hUnit : ∀ a : α, evalPoly G A₀ (invTermPoly invT) (A₀ a) = a := by
      intro a
      have h1 := hInvRaw a
      have hz0_eq : z₀ = G.zero := rfl
      rw [hz0_eq, hRe a, hRe G.zero, hA₀_zero, G.sub_zero,
          evalInv_eq_evalPoly G hA₀_endo hStar he_eq_zero (A₀ a) invT,
          evalInv_eq_evalPoly G hA₀_endo hStar he_eq_zero G.zero invT,
          evalPoly_zero_arg G hA₀_endo] at h1
      exact (G.sub_eq_zero_iff _ _).mp h1
    -- Deduce all extra polynomial relations `∀ p ∈ extraRels, ∀ a, evalPoly G A₀ p a = G.zero`!
    have hExtras : ∀ p ∈ extraRels, ∀ a : α, evalPoly G A₀ p a = G.zero := by
      intro p hp a
      let dConst : Defect α :=
        { ι := α, P := fun v => star v v, Q := fun _ => e, s := w₀, hs := rfl }
      let dAff : Defect α :=
        { ι := α × α
          P := fun ab => op (star ab.1 ab.2) (star (op ab.1 ab.2) e)
          Q := fun ab => op (star ab.1 ab.1) (star (op ab.1 ab.1) e)
          s := (w₀, w₀), hs := rfl }
      let dAdd : Defect α :=
        { ι := α × α
          P := fun ab => op (star (op ab.1 ab.2) e) (star ab.1 e)
          Q := fun ab => op (star (op ab.2 ab.2) e) (star ab.2 e)
          s := (w₀, w₀), hs := rfl }
      let dInv : Defect α :=
        { ι := α
          P := fun x => op (evalInv star e (star x e) invT) x
          Q := fun _ => op (evalInv star e (star z₀ e) invT) z₀
          s := z₀, hs := rfl }
      let mkExtra : ZPoly → Defect α := fun q =>
        { ι := α
          P := fun x => magmaEvalPoly op z₀ (fun u => star u e) q x
          Q := fun _ => magmaEvalPoly op z₀ (fun u => star u e) q z₀
          s := z₀, hs := rfl }
      have hmem : mkExtra p ∈ ([dConst, dAff, dAdd, dInv] ++ extraRels.map mkExtra) := by
        apply List.mem_append_right
        exact list_mem_map_of_mem mkExtra hp
      have hm := hAll _ hmem a
      change magmaEvalPoly G.sub G.zero (fun u => star u e) p a =
             magmaEvalPoly G.sub G.zero (fun u => star u e) p G.zero at hm
      rw [magmaEvalPoly_eq_evalPoly G (fun _ _ => rfl) rfl hRe p a,
          magmaEvalPoly_eq_evalPoly G (fun _ _ => rfl) rfl hRe p G.zero,
          evalPoly_zero_arg G hA₀_endo] at hm
      exact hm
    exact ⟨G, A₀, hA₀_endo, hStar, hUnit, hExtras⟩
  · -- Converse: any `(G, A)` satisfying (1)-(3) satisfies the single pure-magma identity!
    rintro ⟨G, A, hA, hStar, hUnit, hExtras⟩
    intro w
    have he : star w w = G.zero := by rw [hStar w w, G.sub_self, hA.map_zero]
    have hSub : ∀ a b, evalInv star (star w w) (star a b) invT = G.sub a b := by
      intro a b
      rw [hStar a b, evalInv_eq_evalPoly G hA hStar he (A (G.sub a b)) invT, hUnit (G.sub a b)]
    let D := torsionFreeDefect invT extraRels star w
    change MasterAbelianFusionLaw (fun a b => evalInv star (star w w) (star a b) invT) D.P D.Q
    apply (master_abelian_fusion _ D.P D.Q D.s D.hs).mpr
    have hT : TarskiLaw (fun a b => evalInv star (star w w) (star a b) invT) :=
      tarskiLaw_congr (fun a b => (hSub a b).symm) (abGroup_to_tarski G)
    refine ⟨hT, ?_⟩
    · let G' := tarskiToAbGroup (fun a b => evalInv star (star w w) (star a b) invT) w hT
      apply (foldDefects_iff G' w _).mpr
      intro X hmem
      have hz0 : G'.zero = G.zero := by
        change evalInv star (star w w) (star w w) invT = G.zero
        rw [hSub, G.sub_self]
      have hRe : ∀ u : α, star u (star w w) = A u := by
        intro u; rw [he, hStar u G.zero, G.sub_zero]
      cases hmem with
      | head =>
        intro v; change star v v = star w w; rw [hStar v v, G.sub_self, hA.map_zero, he]
      | tail _ hm1 =>
        cases hm1 with
        | head =>
          rintro ⟨a, b⟩
          change evalInv star (star w w) (star (star a b) (star (evalInv star (star w w) (star a b) invT) (star w w))) invT =
                 evalInv star (star w w) (star (star a a) (star (evalInv star (star w w) (star a a) invT) (star w w))) invT
          rw [hSub, hSub, hSub, hSub, hRe, hRe, hStar a b, hStar a a, G.sub_self, G.sub_self]
        | tail _ hm2 =>
          cases hm2 with
          | head =>
            rintro ⟨a, b⟩
            change evalInv star (star w w) (star (star (evalInv star (star w w) (star a b) invT) (star w w)) (star a (star w w))) invT =
                   evalInv star (star w w) (star (star (evalInv star (star w w) (star b b) invT) (star w w)) (star b (star w w))) invT
            rw [hSub, hSub, hSub, hSub, hRe, hRe, hRe, hRe, G.sub_self, hA.map_sub, hA.map_zero]
            rw [G.sub_eq (G.sub (A a) (A b)) (A a), G.sub_eq (A a) (A b),
                G.add_comm (A a) (G.neg (A b)), G.add_assoc, G.add_neg, G.add_zero, G.zero_sub]
          | tail _ hm3 =>
            cases hm3 with
            | head =>
              intro a
              change evalInv star (star w w) (star (evalInv star (star w w) (star a (star w w)) invT) a) invT =
                     evalInv star (star w w) (star (evalInv star (star w w) (star G'.zero (star w w)) invT) G'.zero) invT
              rw [hSub, hSub, hSub, hSub, he, G.sub_zero, G.sub_zero, G.sub_self, G.sub_self]
            | tail _ hm4 =>
              have ⟨p, hp, hX⟩ := list_mem_of_mem_map _ hm4
              subst hX
              intro a
              change magmaEvalPoly (fun a b => evalInv star (star w w) (star a b) invT) G'.zero
                       (fun u => star u (star w w)) p a =
                     magmaEvalPoly (fun a b => evalInv star (star w w) (star a b) invT) G'.zero
                       (fun u => star u (star w w)) p G'.zero
              rw [magmaEvalPoly_eq_evalPoly G hSub hz0 hRe p a,
                  magmaEvalPoly_eq_evalPoly G hSub hz0 hRe p G'.zero,
                  hz0, hExtras p hp a, evalPoly_zero_arg G hA p]

/-- Helper: if `zpolySub (zpolyMulX (invTermPoly invT)) [1] = zpolyMul K F` in `ℤ[t]`,
    then any additive endomorphism `A` killed by `F` automatically satisfies `Q(A)(A a) = a`! -/
theorem unit_inv_of_poly_factor {α : Type} (G : AbGroup α) {A : α → α} (hA : IsAddEndo G A)
    (invT : UnaryInvTerm) (K F : ZPoly)
    (hfac : zpolySub (zpolyMulX (invTermPoly invT)) [1] = zpolyMul K F)
    (hF : ∀ a : α, evalPoly G A F a = G.zero) :
    ∀ a : α, evalPoly G A (invTermPoly invT) (A a) = a := by
  intro a
  have h1 := congrArg (fun p => evalPoly G A p a) hfac
  rw [evalPoly_sub, evalPoly_mulX, evalPoly_mul G hA, hF a, evalPoly_zero_arg G hA K] at h1
  have hOne : evalPoly G A [1] a = a := by
    change G.add (G.add a G.zero) G.zero = a
    rw [G.add_zero, G.add_zero]
  rw [hOne] at h1
  exact (G.sub_eq_zero_iff _ _).mp h1

/-! ### Section 2.3: Four Flagship Characteristic-Zero Infinite-Order Realizations -/

/-- Supergolden inversion term `(u * e) * u` (2 ops): `Q(t) = t² - t`, `t·Q(t) - 1 = t³ - t² - 1`. -/
def invT_supergolden : UnaryInvTerm :=
  .mul (.mul .var .zero) .var

/-- Plastic inversion term `u * ((u * e) * u)` (3 ops): `t·Q(t) - 1 = (1 - t)(t³ - t - 1)`. -/
def invT_plastic : UnaryInvTerm :=
  .mul .var (.mul (.mul .var .zero) .var)

/-- Golden inversion term (5 ops): `t·Q(t) - 1 = (t⁴ - t³ + 2t² - t + 1)(t² - t - 1)`. -/
def invT_golden : UnaryInvTerm :=
  .mul (.mul (.mul .var (.mul .var .zero)) .var)
       (.mul .var (.mul .var (.mul .var (.mul .var .zero))))

/-- Char-0 non-solvable `S₅` quintic inversion term (5 ops): `t·Q(t) - 1 = (1 - t)(t⁵ - t - 1)`. -/
def invT_S5_quintic : UnaryInvTerm :=
  .mul .var (.mul .zero (.mul .zero (.mul (.mul .var .zero) .var)))

/-- Exact polynomial factorization identities in `ℤ[t]` checked by `rfl`. -/
private theorem fac_supergolden :
    zpolySub (zpolyMulX (invTermPoly invT_supergolden)) [1] = zpolyMul [1] [-1, 0, -1, 1] := rfl

private theorem fac_plastic :
    zpolySub (zpolyMulX (invTermPoly invT_plastic)) [1] = zpolyMul [1, -1] [-1, -1, 0, 1] := rfl

private theorem fac_golden :
    zpolySub (zpolyMulX (invTermPoly invT_golden)) [1] =
    zpolyMul [1, -1, 2, -1, 1] [-1, -1, 1] := rfl

private theorem fac_S5_quintic :
    zpolySub (zpolyMulX (invTermPoly invT_S5_quintic)) [1] =
    zpolyMul [1, -1] [-1, -1, 0, 0, 0, 1] := rfl

/-! #### Witness 2A: Supergolden `ℤ[ψ] = ℤ[t]/(t³ - t² - 1)` on `ℤ³` (Char 0, Infinite Order!) -/

private theorem int_add4_swap (a b c d : Int) : (a + b) + (c + d) = (a + c) + (b + d) := by
  rw [Int.add_assoc a b (c + d), ← Int.add_assoc b c d, Int.add_comm b c,
      Int.add_assoc c b d, ← Int.add_assoc a c (b + d)]

private theorem int_neg_add_cancel_zero (a : Int) : -a + (a + 0) = 0 := by
  rw [Int.add_zero, Int.add_left_neg]

private theorem int_neg_add_mid_cancel (a b : Int) : -a + (-b + ((a + b) + 0)) = 0 := by
  rw [Int.add_zero, ← Int.add_assoc, ← Int.neg_add, Int.add_left_neg]

private theorem int_ofNat_ne_zero_of_pos {n : Nat} (hn : 0 < n) : (n : Int) ≠ 0 := by
  intro h
  have : n = 0 := Int.ofNat.inj h
  subst this
  exact Nat.lt_irrefl 0 hn

def abZ3 : AbGroup (Int × Int × Int) where
  zero := (0, 0, 0)
  add u v := (u.1 + v.1, u.2.1 + v.2.1, u.2.2 + v.2.2)
  neg u := (-u.1, -u.2.1, -u.2.2)
  sub u v := (u.1 - v.1, u.2.1 - v.2.1, u.2.2 - v.2.2)
  add_assoc a b c := by
    rcases a with ⟨a1, a2, a3⟩; rcases b with ⟨b1, b2, b3⟩; rcases c with ⟨c1, c2, c3⟩
    exact Prod.ext (Int.add_assoc a1 b1 c1) (Prod.ext (Int.add_assoc a2 b2 c2) (Int.add_assoc a3 b3 c3))
  add_comm a b := by
    rcases a with ⟨a1, a2, a3⟩; rcases b with ⟨b1, b2, b3⟩
    exact Prod.ext (Int.add_comm a1 b1) (Prod.ext (Int.add_comm a2 b2) (Int.add_comm a3 b3))
  add_zero a := by
    rcases a with ⟨a1, a2, a3⟩
    exact Prod.ext (Int.add_zero a1) (Prod.ext (Int.add_zero a2) (Int.add_zero a3))
  zero_add a := by
    rcases a with ⟨a1, a2, a3⟩
    exact Prod.ext (Int.zero_add a1) (Prod.ext (Int.zero_add a2) (Int.zero_add a3))
  add_neg a := by
    rcases a with ⟨a1, a2, a3⟩
    exact Prod.ext (Int.add_right_neg a1) (Prod.ext (Int.add_right_neg a2) (Int.add_right_neg a3))
  sub_eq a b := by
    rcases a with ⟨a1, a2, a3⟩; rcases b with ⟨b1, b2, b3⟩
    exact Prod.ext Int.sub_eq_add_neg (Prod.ext Int.sub_eq_add_neg Int.sub_eq_add_neg)

/-- Companion matrix for `t³ = t² + 1`: `A (a, b, c) = (c, a, b + c)`. -/
def supergoldenA (v : Int × Int × Int) : Int × Int × Int :=
  (v.2.2, v.1, v.2.1 + v.2.2)

def supergoldenStar (u v : Int × Int × Int) : Int × Int × Int :=
  supergoldenA (abZ3.sub u v)

/-- **THEOREM 2.2 (Supergolden `ℤ[ψ]` Single-Axiom Realization in Characteristic 0):**
    The 2-op-inversion single axiom `TorsionFreeSingleAxiom invT_supergolden []` (ZERO extra
    relations!) is satisfied by the infinite char-0 magma `(ℤ³, supergoldenStar)`, whose
    multiplication operator `supergoldenA` has **infinite order** (`∀ n > 0, A^[n] (1,0,0) ≠ (1,0,0)`)
    and additive group has **characteristic 0** (`∀ n > 0, n • (1,0,0) ≠ (0,0,0)`). -/
theorem supergolden_char0_infinite_order :
    TorsionFreeSingleAxiom invT_supergolden [] supergoldenStar ∧
    (∀ n : Nat, 0 < n → iter supergoldenA n (1, 0, 0) ≠ (1, 0, 0)) ∧
    (∀ n : Nat, 0 < n → nsmul abZ3 n (1, 0, 0) ≠ (0, 0, 0)) := by
  have hEndo : IsAddEndo abZ3 supergoldenA := by
    rintro ⟨a1, a2, a3⟩ ⟨b1, b2, b3⟩
    exact Prod.ext rfl (Prod.ext rfl (int_add4_swap a2 b2 a3 b3))
  have hF : ∀ v : Int × Int × Int, evalPoly abZ3 supergoldenA [-1, 0, -1, 1] v = abZ3.zero := by
    rintro ⟨a, b, c⟩
    rw [evalPoly_cons_negOne, evalPoly_cons_zero, evalPoly_cons_negOne, evalPoly_cons_one, evalPoly_nil]
    dsimp only [abZ3, supergoldenA]
    exact Prod.ext (int_neg_add_mid_cancel a (b + c))
      (Prod.ext (int_neg_add_mid_cancel b c) (int_neg_add_mid_cancel c (a + (b + c))))
  refine ⟨?_, ?_, ?_⟩
  · apply (torsion_free_universal_realization (0, 0, 0) invT_supergolden [] supergoldenStar).mpr
    refine ⟨abZ3, supergoldenA, hEndo, fun _ _ => rfl,
            unit_inv_of_poly_factor abZ3 hEndo invT_supergolden [1] [-1, 0, -1, 1] fac_supergolden hF,
            fun _ hm => nomatch hm⟩
  · have hinv : ∀ k : Nat, ∀ v : Int × Int × Int,
        0 ≤ v.1 → 0 ≤ v.2.1 → 0 ≤ v.2.2 → 2 ≤ v.1 + v.2.1 + v.2.2 →
        0 ≤ (iter supergoldenA k v).1 ∧ 0 ≤ (iter supergoldenA k v).2.1 ∧
        0 ≤ (iter supergoldenA k v).2.2 ∧
        2 ≤ (iter supergoldenA k v).1 + (iter supergoldenA k v).2.1 + (iter supergoldenA k v).2.2 := by
      intro k
      induction k with
      | zero => intro v h1 h2 h3 hs; exact ⟨h1, h2, h3, hs⟩
      | succ k ih =>
        intro v h1 h2 h3 hs
        obtain ⟨a1, a2, a3, as⟩ := ih v h1 h2 h3 hs
        refine ⟨a3, a1, Int.add_nonneg a2 a3, ?_⟩
        change 2 ≤ (iter supergoldenA k v).2.2 + (iter supergoldenA k v).1 +
                   ((iter supergoldenA k v).2.1 + (iter supergoldenA k v).2.2)
        have hsum : ((iter supergoldenA k v).1 + (iter supergoldenA k v).2.1 + (iter supergoldenA k v).2.2) +
                    (iter supergoldenA k v).2.2 =
                    (iter supergoldenA k v).2.2 + (iter supergoldenA k v).1 +
                    ((iter supergoldenA k v).2.1 + (iter supergoldenA k v).2.2) := by
          have h0 : ∀ p q r : Int, p + q + r + r = r + p + (q + r) := by
            intro p q r
            rw [Int.add_assoc (p + q) r r, Int.add_assoc p q (r + r),
                Int.add_comm r p, Int.add_assoc p r (q + r), Int.add_comm r (q + r),
                Int.add_assoc q r r]
          exact h0 _ _ _
        rw [← hsum]
        have h2' : 2 + 0 ≤ ((iter supergoldenA k v).1 + (iter supergoldenA k v).2.1 + (iter supergoldenA k v).2.2) +
                           (iter supergoldenA k v).2.2 := Int.add_le_add as a3
        rw [Int.add_zero] at h2'; exact h2'
    intro n hn
    match n with
    | 1 => decide
    | 2 => decide
    | m + 3 =>
      have hcomp : ∀ k (x : Int × Int × Int),
          iter supergoldenA (k + 3) x = iter supergoldenA k (iter supergoldenA 3 x) := by
        intro k x
        induction k with
        | zero => rfl
        | succ k ih => change supergoldenA (iter supergoldenA (k + 3) x) = _; rw [ih]; rfl
      rw [hcomp m (1, 0, 0)]
      have h3 : iter supergoldenA 3 (1, 0, 0) = (1, 0, 1) := rfl
      rw [h3]
      have ⟨_, _, _, hs⟩ := hinv m (1, 0, 1) (by decide) (by decide) (by decide) (by decide)
      intro heq; rw [heq] at hs; exact (by decide : ¬ ((2 : Int) ≤ 1 + 0 + 0)) hs
  · have hns : ∀ n : Nat, (nsmul abZ3 n (1, 0, 0)).1 = (n : Int) := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih =>
        change 1 + (nsmul abZ3 n (1, 0, 0)).1 = ((n + 1 : Nat) : Int)
        rw [ih, Int.add_comm]; rfl
    intro n hn heq
    have h1 := congrArg Prod.fst heq
    rw [hns n] at h1
    exact int_ofNat_ne_zero_of_pos hn h1

/-! #### Witness 2B: Plastic `ℤ[ρ] = ℤ[t]/(t³ - t - 1)` on `ℤ³` (Char 0, Infinite Order!) -/

/-- Companion matrix for `t³ = t + 1`: `A (a, b, c) = (c, a + c, b)`. -/
def plasticA (v : Int × Int × Int) : Int × Int × Int :=
  (v.2.2, v.1 + v.2.2, v.2.1)

def plasticStar (u v : Int × Int × Int) : Int × Int × Int :=
  plasticA (abZ3.sub u v)

/-- **THEOREM 2.3 (Plastic `ℤ[ρ]` Single-Axiom Realization in Characteristic 0):**
    Realizes `ℤ[ρ] = ℤ[t]/(t³ - t - 1)` with zero torsion, characteristic 0, and infinite order. -/
theorem plastic_char0_infinite_order :
    TorsionFreeSingleAxiom invT_plastic [[-1, -1, 0, 1]] plasticStar ∧
    (∀ n : Nat, 0 < n → iter plasticA n (1, 0, 0) ≠ (1, 0, 0)) ∧
    (∀ n : Nat, 0 < n → nsmul abZ3 n (1, 0, 0) ≠ (0, 0, 0)) := by
  have hEndo : IsAddEndo abZ3 plasticA := by
    rintro ⟨a1, a2, a3⟩ ⟨b1, b2, b3⟩
    exact Prod.ext rfl (Prod.ext (int_add4_swap a1 b1 a3 b3) rfl)
  have hF : ∀ v : Int × Int × Int, evalPoly abZ3 plasticA [-1, -1, 0, 1] v = abZ3.zero := by
    rintro ⟨a, b, c⟩
    rw [evalPoly_cons_negOne, evalPoly_cons_negOne, evalPoly_cons_zero, evalPoly_cons_one, evalPoly_nil]
    dsimp only [abZ3, plasticA]
    exact Prod.ext (int_neg_add_mid_cancel a c)
      (Prod.ext (int_neg_add_mid_cancel b (a + c)) (int_neg_add_mid_cancel c b))
  refine ⟨?_, ?_, ?_⟩
  · apply (torsion_free_universal_realization (0, 0, 0) invT_plastic [[-1, -1, 0, 1]] plasticStar).mpr
    refine ⟨abZ3, plasticA, hEndo, fun _ _ => rfl,
            unit_inv_of_poly_factor abZ3 hEndo invT_plastic [1, -1] [-1, -1, 0, 1] fac_plastic hF, ?_⟩
    intro p hp v
    cases hp with
    | head => exact hF v
    | tail _ hm => cases hm
  · have hinv : ∀ k : Nat, ∀ v : Int × Int × Int,
        0 ≤ v.1 → 0 ≤ v.2.1 → 0 ≤ v.2.2 → 2 ≤ v.1 + v.2.1 + v.2.2 →
        0 ≤ (iter plasticA k v).1 ∧ 0 ≤ (iter plasticA k v).2.1 ∧
        0 ≤ (iter plasticA k v).2.2 ∧
        2 ≤ (iter plasticA k v).1 + (iter plasticA k v).2.1 + (iter plasticA k v).2.2 := by
      intro k
      induction k with
      | zero => intro v h1 h2 h3 hs; exact ⟨h1, h2, h3, hs⟩
      | succ k ih =>
        intro v h1 h2 h3 hs
        obtain ⟨a1, a2, a3, as⟩ := ih v h1 h2 h3 hs
        refine ⟨a3, Int.add_nonneg a1 a3, a2, ?_⟩
        change 2 ≤ (iter plasticA k v).2.2 + ((iter plasticA k v).1 + (iter plasticA k v).2.2) +
                   (iter plasticA k v).2.1
        have hsum : ((iter plasticA k v).1 + (iter plasticA k v).2.1 + (iter plasticA k v).2.2) +
                    (iter plasticA k v).2.2 =
                    (iter plasticA k v).2.2 + ((iter plasticA k v).1 + (iter plasticA k v).2.2) +
                    (iter plasticA k v).2.1 := by
          have h0 : ∀ p q r : Int, p + q + r + r = r + (p + r) + q := by
            intro p q r
            rw [Int.add_comm r (p + r), Int.add_assoc p r r, Int.add_assoc p (r + r) q,
                Int.add_comm (r + r) q, ← Int.add_assoc p q (r + r), ← Int.add_assoc (p + q) r r]
          exact h0 _ _ _
        rw [← hsum]
        have h2' := Int.add_le_add as a3
        rw [Int.add_zero] at h2'; exact h2'
    intro n hn
    match n with
    | 1 => decide
    | 2 => decide
    | m + 3 =>
      have hcomp : ∀ k (x : Int × Int × Int),
          iter plasticA (k + 3) x = iter plasticA k (iter plasticA 3 x) := by
        intro k x
        induction k with
        | zero => rfl
        | succ k ih => change plasticA (iter plasticA (k + 3) x) = _; rw [ih]; rfl
      rw [hcomp m (1, 0, 0)]
      have h3 : iter plasticA 3 (1, 0, 0) = (1, 1, 0) := rfl
      rw [h3]
      have ⟨_, _, _, hs⟩ := hinv m (1, 1, 0) (by decide) (by decide) (by decide) (by decide)
      intro heq; rw [heq] at hs; exact (by decide : ¬ ((2 : Int) ≤ 1 + 0 + 0)) hs
  · exact supergolden_char0_infinite_order.2.2

/-! #### Witness 2C: Golden `ℤ[φ] = ℤ[t]/(t² - t - 1)` on `ℤ²` (Char 0, Infinite Order!) -/

def abZ2 : AbGroup (Int × Int) where
  zero := (0, 0)
  add u v := (u.1 + v.1, u.2 + v.2)
  neg u := (-u.1, -u.2)
  sub u v := (u.1 - v.1, u.2 - v.2)
  add_assoc a b c := by
    rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩; rcases c with ⟨c1, c2⟩
    exact Prod.ext (Int.add_assoc a1 b1 c1) (Int.add_assoc a2 b2 c2)
  add_comm a b := by
    rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩
    exact Prod.ext (Int.add_comm a1 b1) (Int.add_comm a2 b2)
  add_zero a := by rcases a with ⟨a1, a2⟩; exact Prod.ext (Int.add_zero a1) (Int.add_zero a2)
  zero_add a := by rcases a with ⟨a1, a2⟩; exact Prod.ext (Int.zero_add a1) (Int.zero_add a2)
  add_neg a := by rcases a with ⟨a1, a2⟩; exact Prod.ext (Int.add_right_neg a1) (Int.add_right_neg a2)
  sub_eq a b := by
    rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩
    exact Prod.ext Int.sub_eq_add_neg Int.sub_eq_add_neg

/-- Fibonacci companion matrix for `t² = t + 1`: `A (a, b) = (b, a + b)`. -/
def goldenA (v : Int × Int) : Int × Int := (v.2, v.1 + v.2)

def goldenStar (u v : Int × Int) : Int × Int := goldenA (abZ2.sub u v)

/-- **THEOREM 2.4 (Golden `ℤ[φ]` Single-Axiom Realization in Characteristic 0):**
    Realizes `ℤ[φ] = ℤ[t]/(t² - t - 1)` on `ℤ²` with zero torsion, characteristic 0, and
    infinite order (Fibonacci growth!). -/
theorem golden_char0_infinite_order :
    TorsionFreeSingleAxiom invT_golden [[-1, -1, 1]] goldenStar ∧
    (∀ n : Nat, 0 < n → iter goldenA n (1, 0) ≠ (1, 0)) ∧
    (∀ n : Nat, 0 < n → nsmul abZ2 n (1, 0) ≠ (0, 0)) := by
  have hEndo : IsAddEndo abZ2 goldenA := by
    rintro ⟨a1, a2⟩ ⟨b1, b2⟩
    exact Prod.ext rfl (int_add4_swap a1 b1 a2 b2)
  have hF : ∀ v : Int × Int, evalPoly abZ2 goldenA [-1, -1, 1] v = abZ2.zero := by
    rintro ⟨a, b⟩
    rw [evalPoly_cons_negOne, evalPoly_cons_negOne, evalPoly_cons_one, evalPoly_nil]
    dsimp only [abZ2, goldenA]
    exact Prod.ext (int_neg_add_mid_cancel a b) (int_neg_add_mid_cancel b (a + b))
  refine ⟨?_, ?_, ?_⟩
  · apply (torsion_free_universal_realization (0, 0) invT_golden [[-1, -1, 1]] goldenStar).mpr
    refine ⟨abZ2, goldenA, hEndo, fun _ _ => rfl,
            unit_inv_of_poly_factor abZ2 hEndo invT_golden [1, -1, 2, -1, 1] [-1, -1, 1] fac_golden hF, ?_⟩
    intro p hp v
    cases hp with
    | head => exact hF v
    | tail _ hm => cases hm
  · have hpos : ∀ k : Nat, ∀ v : Int × Int,
        0 ≤ v.1 → 1 ≤ v.2 →
        0 ≤ (iter goldenA k v).1 ∧ 1 ≤ (iter goldenA k v).2 := by
      intro k
      induction k with
      | zero => intro v h1 h2; exact ⟨h1, h2⟩
      | succ k ih =>
        intro v h1 h2
        obtain ⟨a1, a2⟩ := ih v h1 h2
        refine ⟨Int.le_trans (by decide : (0 : Int) ≤ 1) a2, ?_⟩
        change 1 ≤ (iter goldenA k v).1 + (iter goldenA k v).2
        have h1' := Int.add_le_add a1 a2
        rw [Int.zero_add] at h1'; exact h1'
    intro n hn
    match n with
    | m + 1 =>
      have hcomp : ∀ k (x : Int × Int), iter goldenA (k + 1) x = iter goldenA k (goldenA x) := by
        intro k x
        induction k with
        | zero => rfl
        | succ k ih => change goldenA (iter goldenA (k + 1) x) = _; rw [ih]; rfl
      rw [hcomp m (1, 0)]
      have h1 : goldenA (1, 0) = (0, 1) := rfl
      rw [h1]
      have ⟨_, h2⟩ := hpos m (0, 1) (by decide) (by decide)
      intro heq; rw [heq] at h2; exact (by decide : ¬ ((1 : Int) ≤ 0)) h2
  · have hns : ∀ n : Nat, (nsmul abZ2 n (1, 0)).1 = (n : Int) := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih =>
        change 1 + (nsmul abZ2 n (1, 0)).1 = ((n + 1 : Nat) : Int)
        rw [ih, Int.add_comm]; rfl
    intro n hn heq
    have h1 := congrArg Prod.fst heq
    rw [hns n] at h1
    exact int_ofNat_ne_zero_of_pos hn h1

/-! #### Witness 2D: Characteristic-0 Non-Solvable `S₅` Quintic `ℤ[t]/(t⁵ - t - 1)` on `ℤ⁵`! -/

abbrev Vec5 := Int × Int × Int × Int × Int

def abZ5 : AbGroup Vec5 where
  zero := (0, 0, 0, 0, 0)
  add u v := (u.1 + v.1, u.2.1 + v.2.1, u.2.2.1 + v.2.2.1, u.2.2.2.1 + v.2.2.2.1, u.2.2.2.2 + v.2.2.2.2)
  neg u := (-u.1, -u.2.1, -u.2.2.1, -u.2.2.2.1, -u.2.2.2.2)
  sub u v := (u.1 - v.1, u.2.1 - v.2.1, u.2.2.1 - v.2.2.1, u.2.2.2.1 - v.2.2.2.1, u.2.2.2.2 - v.2.2.2.2)
  add_assoc a b c := by
    rcases a with ⟨a1, a2, a3, a4, a5⟩; rcases b with ⟨b1, b2, b3, b4, b5⟩; rcases c with ⟨c1, c2, c3, c4, c5⟩
    exact Prod.ext (Int.add_assoc a1 b1 c1) (Prod.ext (Int.add_assoc a2 b2 c2)
      (Prod.ext (Int.add_assoc a3 b3 c3) (Prod.ext (Int.add_assoc a4 b4 c4) (Int.add_assoc a5 b5 c5))))
  add_comm a b := by
    rcases a with ⟨a1, a2, a3, a4, a5⟩; rcases b with ⟨b1, b2, b3, b4, b5⟩
    exact Prod.ext (Int.add_comm a1 b1) (Prod.ext (Int.add_comm a2 b2)
      (Prod.ext (Int.add_comm a3 b3) (Prod.ext (Int.add_comm a4 b4) (Int.add_comm a5 b5))))
  add_zero a := by
    rcases a with ⟨a1, a2, a3, a4, a5⟩
    exact Prod.ext (Int.add_zero a1) (Prod.ext (Int.add_zero a2)
      (Prod.ext (Int.add_zero a3) (Prod.ext (Int.add_zero a4) (Int.add_zero a5))))
  zero_add a := by
    rcases a with ⟨a1, a2, a3, a4, a5⟩
    exact Prod.ext (Int.zero_add a1) (Prod.ext (Int.zero_add a2)
      (Prod.ext (Int.zero_add a3) (Prod.ext (Int.zero_add a4) (Int.zero_add a5))))
  add_neg a := by
    rcases a with ⟨a1, a2, a3, a4, a5⟩
    exact Prod.ext (Int.add_right_neg a1) (Prod.ext (Int.add_right_neg a2)
      (Prod.ext (Int.add_right_neg a3) (Prod.ext (Int.add_right_neg a4) (Int.add_right_neg a5))))
  sub_eq a b := by
    rcases a with ⟨a1, a2, a3, a4, a5⟩; rcases b with ⟨b1, b2, b3, b4, b5⟩
    exact Prod.ext Int.sub_eq_add_neg (Prod.ext Int.sub_eq_add_neg
      (Prod.ext Int.sub_eq_add_neg (Prod.ext Int.sub_eq_add_neg Int.sub_eq_add_neg)))

/-- Companion matrix for the non-solvable `S₅` quintic `t⁵ = t + 1`:
    `A (a, b, c, d, e) = (e, a + e, b, c, d)`. -/
def quinticS5A (v : Vec5) : Vec5 :=
  (v.2.2.2.2, v.1 + v.2.2.2.2, v.2.1, v.2.2.1, v.2.2.2.1)

def quinticS5Star (u v : Vec5) : Vec5 :=
  quinticS5A (abZ5.sub u v)

/-- **THEOREM 2.5 (Characteristic-0 Non-Solvable `S₅` Quintic Single-Axiom Realization):**
    The single pure-magma identity `TorsionFreeSingleAxiom invT_S5_quintic [[-1, -1, 0, 0, 0, 1]]`
    is satisfied by the infinite char-0 magma `(ℤ⁵, quinticS5Star)` realizing `ℤ[t]/(t⁵ - t - 1)`,
    with proven infinite order `∀ n > 0, A^[n] (1,0,0,0,0) ≠ (1,0,0,0,0)` and characteristic 0! -/
theorem quintic_S5_char0_infinite_order :
    TorsionFreeSingleAxiom invT_S5_quintic [[-1, -1, 0, 0, 0, 1]] quinticS5Star ∧
    (∀ n : Nat, 0 < n → iter quinticS5A n (1, 0, 0, 0, 0) ≠ (1, 0, 0, 0, 0)) ∧
    (∀ n : Nat, 0 < n → nsmul abZ5 n (1, 0, 0, 0, 0) ≠ (0, 0, 0, 0, 0)) := by
  have hEndo : IsAddEndo abZ5 quinticS5A := by
    rintro ⟨a1, a2, a3, a4, a5⟩ ⟨b1, b2, b3, b4, b5⟩
    exact Prod.ext rfl (Prod.ext (int_add4_swap a1 b1 a5 b5) (Prod.ext rfl (Prod.ext rfl rfl)))
  have hF : ∀ v : Vec5, evalPoly abZ5 quinticS5A [-1, -1, 0, 0, 0, 1] v = abZ5.zero := by
    rintro ⟨a, b, c, d, e⟩
    rw [evalPoly_cons_negOne, evalPoly_cons_negOne, evalPoly_cons_zero, evalPoly_cons_zero,
        evalPoly_cons_zero, evalPoly_cons_one, evalPoly_nil]
    dsimp only [abZ5, quinticS5A]
    exact Prod.ext (int_neg_add_mid_cancel a e) (Prod.ext (int_neg_add_mid_cancel b (a + e))
      (Prod.ext (int_neg_add_mid_cancel c b) (Prod.ext (int_neg_add_mid_cancel d c) (int_neg_add_mid_cancel e d))))
  refine ⟨?_, ?_, ?_⟩
  · apply (torsion_free_universal_realization (0, 0, 0, 0, 0) invT_S5_quintic [[-1, -1, 0, 0, 0, 1]] quinticS5Star).mpr
    refine ⟨abZ5, quinticS5A, hEndo, fun _ _ => rfl,
            unit_inv_of_poly_factor abZ5 hEndo invT_S5_quintic [1, -1] [-1, -1, 0, 0, 0, 1] fac_S5_quintic hF, ?_⟩
    intro p hp v
    cases hp with
    | head => exact hF v
    | tail _ hm => cases hm
  · have hinv : ∀ k : Nat, ∀ v : Vec5,
        0 ≤ v.1 → 0 ≤ v.2.1 → 0 ≤ v.2.2.1 → 0 ≤ v.2.2.2.1 → 0 ≤ v.2.2.2.2 →
        2 ≤ v.1 + v.2.1 + v.2.2.1 + v.2.2.2.1 + v.2.2.2.2 →
        0 ≤ (iter quinticS5A k v).1 ∧ 0 ≤ (iter quinticS5A k v).2.1 ∧
        0 ≤ (iter quinticS5A k v).2.2.1 ∧ 0 ≤ (iter quinticS5A k v).2.2.2.1 ∧
        0 ≤ (iter quinticS5A k v).2.2.2.2 ∧
        2 ≤ (iter quinticS5A k v).1 + (iter quinticS5A k v).2.1 + (iter quinticS5A k v).2.2.1 +
            (iter quinticS5A k v).2.2.2.1 + (iter quinticS5A k v).2.2.2.2 := by
      intro k
      induction k with
      | zero => intro v h1 h2 h3 h4 h5 hs; exact ⟨h1, h2, h3, h4, h5, hs⟩
      | succ k ih =>
        intro v h1 h2 h3 h4 h5 hs
        obtain ⟨a1, a2, a3, a4, a5, as⟩ := ih v h1 h2 h3 h4 h5 hs
        refine ⟨a5, Int.add_nonneg a1 a5, a2, a3, a4, ?_⟩
        have hsum : ∀ x1 x2 x3 x4 x5 : Int,
            (x1 + x2 + x3 + x4 + x5) + x5 = x5 + (x1 + x5) + x2 + x3 + x4 := by
          intro x1 x2 x3 x4 x5
          have h0 : x5 + (x1 + x5) = x1 + (x5 + x5) := by
            rw [Int.add_comm x5 (x1 + x5), Int.add_assoc x1 x5 x5]
          rw [h0, Int.add_assoc x1 (x5 + x5) x2, Int.add_comm (x5 + x5) x2, ← Int.add_assoc x1 x2 (x5 + x5),
              Int.add_assoc (x1 + x2) (x5 + x5) x3, Int.add_comm (x5 + x5) x3, ← Int.add_assoc (x1 + x2) x3 (x5 + x5),
              Int.add_assoc (x1 + x2 + x3) (x5 + x5) x4, Int.add_comm (x5 + x5) x4, ← Int.add_assoc (x1 + x2 + x3) x4 (x5 + x5),
              ← Int.add_assoc (x1 + x2 + x3 + x4) x5 x5]
        change 2 ≤ (iter quinticS5A k v).2.2.2.2 + ((iter quinticS5A k v).1 + (iter quinticS5A k v).2.2.2.2) +
                   (iter quinticS5A k v).2.1 + (iter quinticS5A k v).2.2.1 + (iter quinticS5A k v).2.2.2.1
        rw [← hsum]
        have h2' := Int.add_le_add as a5
        rw [Int.add_zero] at h2'; exact h2'
    intro n hn
    match n with
    | 1 => decide
    | 2 => decide
    | 3 => decide
    | 4 => decide
    | m + 5 =>
      have hcomp : ∀ k (x : Vec5),
          iter quinticS5A (k + 5) x = iter quinticS5A k (iter quinticS5A 5 x) := by
        intro k x
        induction k with
        | zero => rfl
        | succ k ih => change quinticS5A (iter quinticS5A (k + 5) x) = _; rw [ih]; rfl
      rw [hcomp m (1, 0, 0, 0, 0)]
      have h5 : iter quinticS5A 5 (1, 0, 0, 0, 0) = (1, 1, 0, 0, 0) := rfl
      rw [h5]
      have ⟨_, _, _, _, _, hs⟩ :=
        hinv m (1, 1, 0, 0, 0) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      intro heq; rw [heq] at hs; exact (by decide : ¬ ((2 : Int) ≤ 1 + 0 + 0 + 0 + 0)) hs
  · have hns : ∀ n : Nat, (nsmul abZ5 n (1, 0, 0, 0, 0)).1 = (n : Int) := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih =>
        change 1 + (nsmul abZ5 n (1, 0, 0, 0, 0)).1 = ((n + 1 : Nat) : Int)
        rw [ih, Int.add_comm]; rfl
    intro n hn heq
    have h1 := congrArg Prod.fst heq
    rw [hns n] at h1
    exact int_ofNat_ne_zero_of_pos hn h1

/-! ### Section 2.4: The Archimedean Radius-1/2 Obstruction Theorem (Zero Mathlib, Pure Integers!) -/

/-- A standalone commutative ring equipped with a positive cone `P : K → Prop`
    (`0 ∈ P`, `1 ∈ P`, closed under `+` and `*`). This strictly generalizes ordered rings
    and requires neither totality, antisymmetry, nor an `abs` function. -/
structure PositiveConeRing (K : Type) where
  zero : K
  one  : K
  add  : K → K → K
  neg  : K → K
  sub  : K → K → K
  mul  : K → K → K
  P    : K → Prop
  P_zero : P zero
  P_one  : P one
  P_add  : ∀ {a b}, P a → P b → P (add a b)
  P_mul  : ∀ {a b}, P a → P b → P (mul a b)
  sub_self        : ∀ a, sub a a = zero
  sub_zero        : ∀ a, sub a zero = a
  add_zero        : ∀ a, add a zero = a
  sub_neg         : ∀ a b, sub a (neg b) = add a b
  add_neg         : ∀ a b, add a (neg b) = sub a b
  mul_one         : ∀ a, mul a one = a
  mul_two         : ∀ a, mul a (add one one) = add a a
  neg_mul         : ∀ a b, mul (neg a) b = neg (mul a b)
  mul_add_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  mul_sub_distrib : ∀ a b c, mul a (sub b c) = sub (mul a b) (mul a c)
  sub_ball2       : ∀ x y, sub (add one one) (sub x y) = add (sub one x) (add one y)
  add_ball2       : ∀ x y, add (add one one) (sub x y) = add (add one x) (sub one y)
  sub_trans_add   : ∀ a b c, add (sub a b) (sub b c) = sub a c
  sub_add_add     : ∀ a b c, add (sub a b) (add b c) = add a c
  sub_add_comm    : ∀ a b c, add (sub a b) c = sub (add a c) b
  one_sub_two     : sub one (add one one) = neg one

/-- Symmetric interval `x ∈ [-M, M]` in a positive-cone ring: `M - x ∈ P ∧ M + x ∈ P`. -/
def PositiveConeRing.InBall {K : Type} (R : PositiveConeRing K) (M x : K) : Prop :=
  R.P (R.sub M x) ∧ R.P (R.add M x)

/-- Arbitrary-arity pure magma term over `m` variables. -/
inductive MagmaTerm (m : Nat) where
  | var : Fin m → MagmaTerm m
  | mul : MagmaTerm m → MagmaTerm m → MagmaTerm m

/-- Evaluate a `MagmaTerm m` in any magma `(α, star)` with variable assignment `env`. -/
def evalMagmaTerm {α : Type} {m : Nat} (star : α → α → α) (env : Fin m → α) : MagmaTerm m → α
  | .var i     => env i
  | .mul t₁ t₂ => star (evalMagmaTerm star env t₁) (evalMagmaTerm star env t₂)

private def unaryToMagmaTerm : UnaryInvTerm → MagmaTerm 2
  | .zero      => .var ⟨1, Nat.lt_succ_self 1⟩
  | .var       => .var ⟨0, Nat.zero_lt_succ 1⟩
  | .mul t₁ t₂ => .mul (unaryToMagmaTerm t₁) (unaryToMagmaTerm t₂)

/-- **THEOREM 2.6 — THE ARCHIMEDEAN RADIUS-1/2 OBSTRUCTION THEOREM (General Positive-Cone Ring):**
    In `(K, x * y := τ * (x - y))`, if `σ ∈ {τ, -τ}` satisfies `σ ≥ 0` and `2σ ≤ 1`, then for
    EVERY assignment `env` with `∀ i, env i ∈ [-1, 1]`:
    1. Every magma term `T` stays inside `[-1, 1]`;
    2. Every non-variable term `T = t₁ * t₂` contracts into `[-2σ, 2σ]`. -/
theorem archimedean_half_barrier {K : Type} (R : PositiveConeRing K) (τ σ : K)
    (hsign : σ = τ ∨ σ = R.neg τ)
    (hσ_pos : R.P σ)
    (h2σ_le : R.P (R.sub R.one (R.add σ σ)))
    {m : Nat} (env : Fin m → K) (henv : ∀ i : Fin m, R.InBall R.one (env i)) :
    ∀ T : MagmaTerm m, R.InBall R.one (evalMagmaTerm (fun x y => R.mul τ (R.sub x y)) env T)
  | .var i => henv i
  | .mul t₁ t₂ => by
    let star := fun x y => R.mul τ (R.sub x y)
    have ⟨h1m, h1p⟩ := archimedean_half_barrier R τ σ hsign hσ_pos h2σ_le env henv t₁
    have ⟨h2m, h2p⟩ := archimedean_half_barrier R τ σ hsign hσ_pos h2σ_le env henv t₂
    let d := R.sub (evalMagmaTerm star env t₁) (evalMagmaTerm star env t₂)
    have hdm : R.P (R.sub (R.add R.one R.one) d) := by
      rw [R.sub_ball2]; exact R.P_add h1m h2p
    have hdp : R.P (R.add (R.add R.one R.one) d) := by
      rw [R.add_ball2]; exact R.P_add h1p h2m
    have hball2σ : R.InBall (R.add σ σ) (R.mul τ d) := by
      cases hsign with
      | inl hpos =>
        subst hpos
        refine ⟨?_, ?_⟩
        · have h := R.P_mul hσ_pos hdm
          rw [R.mul_sub_distrib, R.mul_two] at h; exact h
        · have h := R.P_mul hσ_pos hdp
          rw [R.mul_add_distrib, R.mul_two] at h; exact h
      | inr hneg =>
        subst hneg
        refine ⟨?_, ?_⟩
        · have h := R.P_mul hσ_pos hdp
          rw [R.mul_add_distrib, R.mul_two, R.neg_mul, R.add_neg] at h; exact h
        · have h := R.P_mul hσ_pos hdm
          rw [R.mul_sub_distrib, R.mul_two, R.neg_mul, R.sub_neg] at h; exact h
    refine ⟨?_, ?_⟩
    · have h := R.P_add h2σ_le hball2σ.1
      rw [R.sub_trans_add] at h; exact h
    · have h := R.P_add h2σ_le hball2σ.2
      rw [R.sub_add_add] at h; exact h

theorem archimedean_half_barrier_nonvar {K : Type} (R : PositiveConeRing K) (τ σ : K)
    (hsign : σ = τ ∨ σ = R.neg τ)
    (hσ_pos : R.P σ)
    (h2σ_le : R.P (R.sub R.one (R.add σ σ)))
    {m : Nat} (env : Fin m → K) (henv : ∀ i : Fin m, R.InBall R.one (env i))
    (t₁ t₂ : MagmaTerm m) :
    R.InBall (R.add σ σ) (evalMagmaTerm (fun x y => R.mul τ (R.sub x y)) env (.mul t₁ t₂)) := by
  let star := fun x y => R.mul τ (R.sub x y)
  have ⟨h1m, h1p⟩ := archimedean_half_barrier R τ σ hsign hσ_pos h2σ_le env henv t₁
  have ⟨h2m, h2p⟩ := archimedean_half_barrier R τ σ hsign hσ_pos h2σ_le env henv t₂
  let d := R.sub (evalMagmaTerm star env t₁) (evalMagmaTerm star env t₂)
  have hdm : R.P (R.sub (R.add R.one R.one) d) := by rw [R.sub_ball2]; exact R.P_add h1m h2p
  have hdp : R.P (R.add (R.add R.one R.one) d) := by rw [R.add_ball2]; exact R.P_add h1p h2m
  cases hsign with
  | inl hpos =>
    subst hpos
    refine ⟨?_, ?_⟩
    · have h := R.P_mul hσ_pos hdm; rw [R.mul_sub_distrib, R.mul_two] at h; exact h
    · have h := R.P_mul hσ_pos hdp; rw [R.mul_add_distrib, R.mul_two] at h; exact h
  | inr hneg =>
    subst hneg
    refine ⟨?_, ?_⟩
    · have h := R.P_mul hσ_pos hdp; rw [R.mul_add_distrib, R.mul_two, R.neg_mul, R.add_neg] at h; exact h
    · have h := R.P_mul hσ_pos hdm; rw [R.mul_sub_distrib, R.mul_two, R.neg_mul, R.sub_neg] at h; exact h

theorem archimedean_no_subtraction {K : Type} (R : PositiveConeRing K) (τ σ : K)
    (hsign : σ = τ ∨ σ = R.neg τ)
    (hσ_pos : R.P σ)
    (h2σ_le : R.P (R.sub R.one (R.add σ σ)))
    (hneg1_notP : ¬ R.P (R.neg R.one)) :
    ¬ ∃ T : MagmaTerm 2,
        ∀ x y : K, evalMagmaTerm (fun a b => R.mul τ (R.sub a b))
          (fun i => if i.1 = 0 then x else y) T = R.sub x y := by
  rintro ⟨T, hT⟩
  let env : Fin 2 → K := fun i => if i.1 = 0 then R.one else R.neg R.one
  have henv : ∀ i : Fin 2, R.InBall R.one (env i) := by
    intro ⟨i, hi⟩
    cases i with
    | zero =>
      refine ⟨?_, ?_⟩
      · change R.P (R.sub R.one R.one); rw [R.sub_self]; exact R.P_zero
      · exact R.P_add R.P_one R.P_one
    | succ _ =>
      refine ⟨?_, ?_⟩
      · change R.P (R.sub R.one (R.neg R.one)); rw [R.sub_neg]; exact R.P_add R.P_one R.P_one
      · change R.P (R.add R.one (R.neg R.one)); rw [R.add_neg, R.sub_self]; exact R.P_zero
  have ⟨hbound, _⟩ := archimedean_half_barrier R τ σ hsign hσ_pos h2σ_le env henv T
  have hev : evalMagmaTerm (fun a b => R.mul τ (R.sub a b)) env T = R.sub R.one (R.neg R.one) :=
    hT R.one (R.neg R.one)
  rw [hev, R.sub_neg, R.one_sub_two] at hbound
  exact hneg1_notP hbound

theorem archimedean_no_neg_or_inv {K : Type} (R : PositiveConeRing K) (τ σ τinv : K)
    (hsign : σ = τ ∨ σ = R.neg τ)
    (hσ_pos : R.P σ)
    (h2σ_le : R.P (R.sub R.one (R.add σ σ)))
    (hstrict : ¬ R.P (R.sub (R.add σ σ) R.one))
    (hinv : R.mul τ τinv = R.one)
    (h0_ne_neg1 : R.zero ≠ R.neg R.one)
    (h1_ne_neg1 : R.one ≠ R.neg R.one)
    (h0_ne_tinv : R.zero ≠ τinv)
    (h1_ne_tinv : R.one ≠ τinv) :
    (¬ ∃ T : UnaryInvTerm, ∀ u : K, evalInv (fun a b => R.mul τ (R.sub a b)) R.zero u T = R.neg u) ∧
    (¬ ∃ T : UnaryInvTerm, ∀ u : K, evalInv (fun a b => R.mul τ (R.sub a b)) R.zero u T = R.mul τinv u) := by
  have hMT : ∀ (u : K) (T : UnaryInvTerm),
      evalInv (fun a b => R.mul τ (R.sub a b)) R.zero u T =
      evalMagmaTerm (fun a b => R.mul τ (R.sub a b))
        (fun i => if i.1 = 0 then u else R.zero) (unaryToMagmaTerm T) := by
    intro u T
    induction T with
    | zero => rfl
    | var => rfl
    | mul t₁ t₂ ih₁ ih₂ =>
      change R.mul τ (R.sub (evalInv _ _ _ t₁) (evalInv _ _ _ t₂)) =
             R.mul τ (R.sub (evalMagmaTerm _ _ (unaryToMagmaTerm t₁)) (evalMagmaTerm _ _ (unaryToMagmaTerm t₂)))
      rw [ih₁, ih₂]
  let env1 : Fin 2 → K := fun i => if i.1 = 0 then R.one else R.zero
  have henv1 : ∀ i : Fin 2, R.InBall R.one (env1 i) := by
    intro ⟨i, hi⟩
    cases i with
    | zero =>
      refine ⟨?_, ?_⟩
      · change R.P (R.sub R.one R.one); rw [R.sub_self]; exact R.P_zero
      · exact R.P_add R.P_one R.P_one
    | succ _ =>
      refine ⟨?_, ?_⟩
      · change R.P (R.sub R.one R.zero); rw [R.sub_zero]; exact R.P_one
      · change R.P (R.add R.one R.zero); rw [R.add_zero]; exact R.P_one
  constructor
  · rintro ⟨T, hT⟩
    cases T with
    | zero => exact h0_ne_neg1 (hT R.one)
    | var  => exact h1_ne_neg1 (hT R.one)
    | mul t₁ t₂ =>
      have ⟨_, hbp⟩ := archimedean_half_barrier_nonvar R τ σ hsign hσ_pos h2σ_le env1 henv1 (unaryToMagmaTerm t₁) (unaryToMagmaTerm t₂)
      have hev : evalMagmaTerm (fun a b => R.mul τ (R.sub a b)) env1 (.mul (unaryToMagmaTerm t₁) (unaryToMagmaTerm t₂)) = R.neg R.one :=
        (hMT R.one (.mul t₁ t₂)).symm.trans (hT R.one)
      rw [hev, R.add_neg] at hbp
      exact hstrict hbp
  · rintro ⟨T, hT⟩
    cases T with
    | zero =>
      have h := hT R.one; rw [R.mul_one] at h; exact h0_ne_tinv h
    | var  =>
      have h := hT R.one; rw [R.mul_one] at h; exact h1_ne_tinv h
    | mul t₁ t₂ =>
      have ⟨hbm, hbp⟩ := archimedean_half_barrier R τ σ hsign hσ_pos h2σ_le env1 henv1 (.mul (unaryToMagmaTerm t₁) (unaryToMagmaTerm t₂))
      have hev : evalMagmaTerm (fun a b => R.mul τ (R.sub a b)) env1 (.mul (unaryToMagmaTerm t₁) (unaryToMagmaTerm t₂)) = τinv :=
        (hMT R.one (.mul t₁ t₂)).symm.trans ((hT R.one).trans (R.mul_one τinv))
      rw [hev] at hbm hbp
      cases hsign with
      | inl hpos =>
        have h1 := R.P_mul hσ_pos hbm
        rw [R.mul_sub_distrib, R.mul_one, hpos, hinv] at h1
        have h2 := R.P_add h1 hσ_pos
        rw [hpos, R.sub_add_comm] at h2
        rw [hpos] at hstrict
        exact hstrict h2
      | inr hneg =>
        have h1 := R.P_mul hσ_pos hbp
        rw [R.mul_add_distrib, R.mul_one, hneg, R.neg_mul, hinv, R.add_neg] at h1
        have h2 := R.P_add h1 hσ_pos
        rw [hneg, R.sub_add_comm] at h2
        rw [hneg] at hstrict
        exact hstrict h2

/-! #### Concrete Pure-Integer Quadratic Cones (`ℤ[√2]` and `ℤ[φ]`, Zero `omega`, Zero `Classical.choice`, Zero `Quot.sound`!) -/

/-- Exact integer nonnegativity predicate for `a + b√D ≥ 0` (`D ≥ 0`). -/
def quadNonneg (D a b : Int) : Prop :=
  (0 ≤ a ∧ 0 ≤ b) ∨ (0 ≤ a ∧ b < 0 ∧ D * b * b ≤ a * a) ∨ (a < 0 ∧ 0 ≤ b ∧ a * a ≤ D * b * b)

/-- Decidable `Bool` version of `quadNonneg`. -/
def quadNonnegB (D a b : Int) : Bool :=
  (decide (0 ≤ a) && decide (0 ≤ b)) ||
  (decide (0 ≤ a) && decide (b < 0) && decide (D * b * b ≤ a * a)) ||
  (decide (a < 0) && decide (0 ≤ b) && decide (a * a ≤ D * b * b))

private theorem quadNonnegB_iff (D a b : Int) : quadNonnegB D a b = true ↔ quadNonneg D a b := by
  unfold quadNonnegB quadNonneg
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, and_assoc, or_assoc]

private theorem quadNonneg_zero (D : Int) : quadNonneg D 0 0 :=
  Or.inl ⟨Int.le_refl 0, Int.le_refl 0⟩

private theorem mul_neg_neg_3 (D a b : Int) : D * (-a) * (-b) = D * a * b := by
  rw [Int.mul_neg D a, Int.neg_mul_neg]

private theorem int_neg_nonneg {a : Int} (h : a ≤ 0) : 0 ≤ -a := by
  have := Int.neg_le_neg h; rw [Int.neg_zero] at this; exact this

private theorem int_neg_pos {a : Int} (h : a < 0) : 0 < -a := by
  have := Int.neg_lt_neg h; rw [Int.neg_zero] at this; exact this

private theorem int_add_neg_pos {a b : Int} (ha : a < 0) (hb : b < 0) : a + b < 0 := by
  have := Int.add_lt_add ha hb; rw [Int.add_zero] at this; exact this

private theorem int_add_nonpos {a b : Int} (ha : a ≤ 0) (hb : b ≤ 0) : a + b ≤ 0 := by
  have := Int.add_le_add ha hb; rw [Int.add_zero] at this; exact this

private theorem int_le_of_sq_le_sq {x y : Int} (hy : 0 ≤ y) (h : x * x ≤ y * y) : x ≤ y := by
  by_cases hle : x ≤ y
  · exact hle
  · have hgt : y < x := Int.lt_of_not_ge hle
    have hxpos : 0 < x := Int.lt_of_le_of_lt hy hgt
    have h1 : y * y ≤ y * x := Int.mul_le_mul_of_nonneg_left (Int.le_of_lt hgt) hy
    have h2 : y * x < x * x := Int.mul_lt_mul_of_pos_right hgt hxpos
    exact False.elim (Int.not_lt.mpr h (Int.lt_of_le_of_lt h1 h2))

private theorem int_mul2_le {a b : Int} (h : a ≤ b) : 2 * a ≤ 2 * b :=
  Int.mul_le_mul_of_nonneg_left h (by decide)

private theorem int_add3_le {a b c a' b' c' : Int}
    (h1 : a ≤ a') (h2 : b ≤ b') (h3 : c ≤ c') : a + b + c ≤ a' + b' + c' :=
  Int.add_le_add (Int.add_le_add h1 h2) h3

private theorem int_add3_lt_left {a b c a' b' c' : Int}
    (h1 : a < a') (h2 : b ≤ b') (h3 : c ≤ c') : a + b + c < a' + b' + c' :=
  Int.add_lt_add_of_lt_of_le (Int.add_lt_add_of_lt_of_le h1 h2) h3

private theorem int_two_mul_eq (a : Int) : a + a = 2 * a := by
  have h1 : (2 : Int) * a = (1 + 1) * a := rfl
  rw [h1, Int.add_mul, Int.one_mul]

private theorem mul_sq_add (D u v : Int) :
    D * (u + v) * (u + v) = D * u * u + 2 * (D * u * v) + D * v * v := by
  rw [Int.mul_add D u v, Int.add_mul, Int.mul_add, Int.mul_add]
  have c1 : D * v * u = D * u * v := by rw [Int.mul_assoc, Int.mul_comm v u, ← Int.mul_assoc]
  rw [c1, Int.add_assoc (D * u * u), ← Int.add_assoc (D * u * v) (D * u * v),
      int_two_mul_eq (D * u * v), ← Int.add_assoc (D * u * u)]

private theorem sq_add_expand (x y : Int) :
    (x + y) * (x + y) = x * x + 2 * (x * y) + y * y := by
  rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm y x,
      Int.add_assoc (x * x), ← Int.add_assoc (x * y) (x * y),
      int_two_mul_eq (x * y), ← Int.add_assoc (x * x)]

private theorem sq_D_prod_id (D u v : Int) :
    (D * u * v) * (D * u * v) = (D * u * u) * (D * v * v) := by
  calc
    (D * u * v) * (D * u * v) = D * u * (v * (D * u * v)) := Int.mul_assoc _ _ _
    _ = D * u * (u * (D * v * v)) := by
      congr 1
      calc
        v * (D * u * v) = v * (D * (u * v)) := by rw [Int.mul_assoc D u v]
        _ = v * (u * (D * v)) := by rw [← Int.mul_assoc D u v, Int.mul_comm D u, Int.mul_assoc u D v]
        _ = u * (v * (D * v)) := by rw [← Int.mul_assoc v u, Int.mul_comm v u, Int.mul_assoc]
        _ = u * (D * v * v) := by rw [← Int.mul_assoc v D v, Int.mul_comm v D]
    _ = (D * u * u) * (D * v * v) := (Int.mul_assoc _ _ _).symm

private theorem sq_xy_prod_id (x y : Int) : (x * y) * (x * y) = (x * x) * (y * y) := by
  calc
    (x * y) * (x * y) = x * (y * (x * y)) := Int.mul_assoc _ _ _
    _ = x * (x * (y * y)) := by rw [← Int.mul_assoc y x y, Int.mul_comm y x, Int.mul_assoc x y y]
    _ = (x * x) * (y * y) := (Int.mul_assoc _ _ _).symm

private theorem sq_D_mul_id (D x y : Int) : D * (x * y) * (x * y) = (x * x) * (D * y * y) := by
  calc
    D * (x * y) * (x * y) = D * x * y * (x * y) := by rw [← Int.mul_assoc D x y]
    _ = x * D * y * (x * y) := by rw [Int.mul_comm D x]
    _ = x * (D * y * (x * y)) := by rw [Int.mul_assoc x D, Int.mul_assoc x (D * y)]
    _ = x * (x * (D * y * y)) := by
      congr 1; rw [Int.mul_comm (D * y) (x * y), Int.mul_assoc x y (D * y), Int.mul_comm y (D * y), Int.mul_assoc D y y]
    _ = (x * x) * (D * y * y) := (Int.mul_assoc _ _ _).symm

private theorem sq_D_mul_id2 (D y x : Int) : D * (y * x) * (y * x) = (D * y * y) * (x * x) := by
  calc
    D * (y * x) * (y * x) = D * y * x * (y * x) := by rw [← Int.mul_assoc D y x]
    _ = D * y * (x * (y * x)) := Int.mul_assoc _ _ _
    _ = D * y * (y * (x * x)) := by rw [← Int.mul_assoc x y x, Int.mul_comm x y, Int.mul_assoc y x x]
    _ = (D * y * y) * (x * x) := (Int.mul_assoc _ _ _).symm

/-- Cauchy-like integer inequality: `D*u² ≤ x², D*v² ≤ y² → D*(u+v)² ≤ (x+y)²`. -/
private theorem sq_bound_add {D x y u v : Int} (hD : 0 ≤ D)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (h1 : D * u * u ≤ x * x) (h2 : D * v * v ≤ y * y) :
    D * (u + v) * (u + v) ≤ (x + y) * (x + y) := by
  have hprod : D * u * v ≤ x * y := by
    apply int_le_of_sq_le_sq (Int.mul_nonneg hx hy)
    rw [sq_D_prod_id, sq_xy_prod_id]
    have hDuu : 0 ≤ D * u * u := Int.mul_nonneg (Int.mul_nonneg hD hu) hu
    have hDvv : 0 ≤ D * v * v := Int.mul_nonneg (Int.mul_nonneg hD hv) hv
    exact Int.le_trans (Int.mul_le_mul_of_nonneg_left h2 hDuu)
      (Int.mul_le_mul_of_nonneg_right h1 (Int.le_trans hDvv h2))
  rw [mul_sq_add, sq_add_expand]
  exact int_add3_le h1 (int_mul2_le hprod) h2

private theorem int_lt_of_le_of_ne {a b : Int} (hle : a ≤ b) (hne : a ≠ b) : a < b := by
  by_cases h : b ≤ a
  · exact False.elim (hne (Int.le_antisymm hle h))
  · exact Int.lt_of_not_ge h

private theorem int_sub_nonpos_of_le {a b : Int} (h : a ≤ b) : a - b ≤ 0 := by
  have := Int.add_le_add_right h (-b)
  rw [Int.add_right_neg, ← Int.sub_eq_add_neg] at this
  exact this

private theorem int_le_of_sub_nonpos {a b : Int} (h : a - b ≤ 0) : a ≤ b := by
  have := Int.add_le_add_right h b
  rw [Int.sub_add_cancel, Int.zero_add] at this
  exact this

/-- Opposite Cauchy-like integer inequality: `x² ≤ D*u², y² ≤ D*v² → (x+y)² ≤ D*(u+v)²`. -/
private theorem sq_bound_add_rev {D x y u v : Int} (hD : 0 ≤ D)
    (hx : 0 ≤ x) (_hy : 0 ≤ y) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (h1 : x * x ≤ D * u * u) (h2 : y * y ≤ D * v * v) :
    (x + y) * (x + y) ≤ D * (u + v) * (u + v) := by
  have hprod : x * y ≤ D * u * v := by
    apply int_le_of_sq_le_sq (Int.mul_nonneg (Int.mul_nonneg hD hu) hv)
    rw [sq_xy_prod_id, sq_D_prod_id]
    have hxx : 0 ≤ x * x := Int.mul_nonneg hx hx
    have hDvv : 0 ≤ D * v * v := Int.mul_nonneg (Int.mul_nonneg hD hv) hv
    exact Int.le_trans (Int.mul_le_mul_of_nonneg_left h2 hxx)
      (Int.mul_le_mul_of_nonneg_right h1 hDvv)
  rw [sq_add_expand, mul_sq_add]
  exact int_add3_le h1 (int_mul2_le hprod) h2

private theorem int_sub_neg_of_lt {a b : Int} (h : a < b) : a - b < 0 := by
  have := Int.add_lt_add_right h (-b)
  rw [Int.add_right_neg, ← Int.sub_eq_add_neg] at this
  exact this

/-- Addition preserves `quadNonneg D` for any `D ≥ 0` (zero `omega`!). -/
private theorem quadNonneg_add {D a₁ b₁ a₂ b₂ : Int} (hD : 0 ≤ D)
    (h1 : quadNonneg D a₁ b₁) (h2 : quadNonneg D a₂ b₂) :
    quadNonneg D (a₁ + a₂) (b₁ + b₂) := by
  have hmix : ∀ {x u y v : Int}, 0 ≤ x → 0 ≤ u → 0 ≤ y → 0 ≤ v →
      D * u * u ≤ x * x → y * y ≤ D * v * v → quadNonneg D (x - y) (v - u) := by
    intro x u y v hx hu _hy hv hxu hyv
    by_cases hxy : y ≤ x
    · by_cases huv : u ≤ v
      · exact Or.inl ⟨Int.sub_nonneg.mpr hxy, Int.sub_nonneg.mpr huv⟩
      · have hvu_lt : v < u := Int.lt_of_not_ge huv
        refine Or.inr (Or.inl ⟨Int.sub_nonneg.mpr hxy, int_sub_neg_of_lt hvu_lt, ?_⟩)
        have ew : D * (v - u) * (v - u) = D * (u - v) * (u - v) := by
          rw [← Int.neg_sub u v, mul_neg_neg_3]
        rw [ew]
        by_cases hgoal : D * (u - v) * (u - v) ≤ (x - y) * (x - y)
        · exact hgoal
        · have hlt : (x - y) * (x - y) < D * (u - v) * (u - v) := Int.lt_of_not_ge hgoal
          have hxy_nn : 0 ≤ x - y := Int.sub_nonneg.mpr hxy
          have huv_nn : 0 ≤ u - v := Int.le_of_lt (Int.sub_pos.mpr hvu_lt)
          have hprod : (x - y) * y ≤ D * (u - v) * v := by
            apply int_le_of_sq_le_sq (Int.mul_nonneg (Int.mul_nonneg hD huv_nn) hv)
            rw [sq_xy_prod_id, sq_D_prod_id]
            have hDvv : 0 ≤ D * v * v := Int.mul_nonneg (Int.mul_nonneg hD hv) hv
            exact Int.le_trans (Int.mul_le_mul_of_nonneg_left hyv (Int.mul_nonneg hxy_nn hxy_nn))
              (Int.mul_le_mul_of_nonneg_right (Int.le_of_lt hlt) hDvv)
          have ex : x * x = (x - y) * (x - y) + 2 * ((x - y) * y) + y * y := by
            have h := sq_add_expand (x - y) y
            rw [Int.sub_add_cancel] at h; exact h
          have eu : D * u * u = D * (u - v) * (u - v) + 2 * (D * (u - v) * v) + D * v * v := by
            have h := mul_sq_add D (u - v) v
            rw [Int.sub_add_cancel] at h; exact h
          have hbad : x * x < D * u * u := by
            rw [ex, eu]; exact int_add3_lt_left hlt (int_mul2_le hprod) hyv
          exact False.elim (Int.not_lt.mpr hxu hbad)
    · have hxy_lt : x < y := Int.lt_of_not_ge hxy
      have hvge : u ≤ v := by
        by_cases h : u ≤ v
        · exact h
        · have hv_lt : v < u := Int.lt_of_not_ge h
          have hDvu : D * v * v ≤ D * u * u :=
            Int.le_trans (Int.mul_le_mul_of_nonneg_left (Int.le_of_lt hv_lt) (Int.mul_nonneg hD hv))
                         (Int.mul_le_mul_of_nonneg_right (Int.mul_le_mul_of_nonneg_left (Int.le_of_lt hv_lt) hD) hu)
          have hypos : 0 < y := Int.lt_of_le_of_lt hx hxy_lt
          have hxy2 : x * x < y * y :=
            Int.lt_of_le_of_lt (Int.mul_le_mul_of_nonneg_left (Int.le_of_lt hxy_lt) hx)
                               (Int.mul_lt_mul_of_pos_right hxy_lt hypos)
          exact False.elim (Int.not_lt.mpr (Int.le_trans hyv (Int.le_trans hDvu hxu)) hxy2)
      refine Or.inr (Or.inr ⟨int_sub_neg_of_lt hxy_lt, Int.sub_nonneg.mpr hvge, ?_⟩)
      have ew : (x - y) * (x - y) = (y - x) * (y - x) := by
        rw [← Int.neg_sub y x, Int.neg_mul_neg]
      rw [ew]
      by_cases hgoal : (y - x) * (y - x) ≤ D * (v - u) * (v - u)
      · exact hgoal
      · have hlt : D * (v - u) * (v - u) < (y - x) * (y - x) := Int.lt_of_not_ge hgoal
        have hyx_nn : 0 ≤ y - x := Int.le_of_lt (Int.sub_pos.mpr hxy_lt)
        have hvu_nn : 0 ≤ v - u := Int.sub_nonneg.mpr hvge
        have hprod : D * (v - u) * u ≤ (y - x) * x := by
          apply int_le_of_sq_le_sq (Int.mul_nonneg hyx_nn hx)
          rw [sq_D_prod_id, sq_xy_prod_id]
          have hDvu : 0 ≤ D * (v - u) * (v - u) := Int.mul_nonneg (Int.mul_nonneg hD hvu_nn) hvu_nn
          exact Int.le_trans (Int.mul_le_mul_of_nonneg_left hxu hDvu)
            (Int.mul_le_mul_of_nonneg_right (Int.le_of_lt hlt) (Int.mul_nonneg hx hx))
        have ey : y * y = (y - x) * (y - x) + 2 * ((y - x) * x) + x * x := by
          have h := sq_add_expand (y - x) x
          rw [Int.sub_add_cancel] at h; exact h
        have ev : D * v * v = D * (v - u) * (v - u) + 2 * (D * (v - u) * u) + D * u * u := by
          have h := mul_sq_add D (v - u) u
          rw [Int.sub_add_cancel] at h; exact h
        have hbad : D * v * v < y * y := by
          rw [ev, ey]; exact int_add3_lt_left hlt (int_mul2_le hprod) hxu
        exact False.elim (Int.not_lt.mpr hyv hbad)
  have hsq_mono : ∀ {p q : Int}, 0 ≤ p → 0 ≤ q → p * p ≤ (p + q) * (p + q) := by
    intro p q hp hq
    have hle : p ≤ p + q := by have := Int.add_le_add_left hq p; rw [Int.add_zero] at this; exact this
    exact Int.le_trans (Int.mul_le_mul_of_nonneg_left hle hp)
      (Int.mul_le_mul_of_nonneg_right hle (Int.add_nonneg hp hq))
  have hDsq_mono : ∀ {p q : Int}, 0 ≤ p → 0 ≤ q → D * p * p ≤ D * (p + q) * (p + q) := by
    intro p q hp hq
    have hle : p ≤ p + q := by have := Int.add_le_add_left hq p; rw [Int.add_zero] at this; exact this
    exact Int.le_trans (Int.mul_le_mul_of_nonneg_left hle (Int.mul_nonneg hD hp))
      (Int.mul_le_mul_of_nonneg_right (Int.mul_le_mul_of_nonneg_left hle hD) (Int.add_nonneg hp hq))
  rcases h1 with ⟨ha1, hb1⟩ | ⟨ha1, hb1, hs1⟩ | ⟨ha1, hb1, hs1⟩ <;>
  rcases h2 with ⟨ha2, hb2⟩ | ⟨ha2, hb2, hs2⟩ | ⟨ha2, hb2, hs2⟩
  · exact Or.inl ⟨Int.add_nonneg ha1 ha2, Int.add_nonneg hb1 hb2⟩
  · have h := hmix (x := a₁ + a₂) (u := -b₂) (y := 0) (v := b₁)
      (Int.add_nonneg ha1 ha2) (int_neg_nonneg (Int.le_of_lt hb2)) (Int.le_refl 0) hb1
      (by rw [mul_neg_neg_3]; exact Int.le_trans hs2 (by rw [Int.add_comm a₁ a₂]; exact hsq_mono ha2 ha1))
      (Int.mul_nonneg (Int.mul_nonneg hD hb1) hb1)
    rw [Int.sub_zero, Int.sub_neg] at h; exact h
  · have h := hmix (x := a₁) (u := 0) (y := -a₂) (v := b₁ + b₂)
      ha1 (Int.le_refl 0) (int_neg_nonneg (Int.le_of_lt ha2)) (Int.add_nonneg hb1 hb2)
      (by rw [Int.mul_zero]; exact Int.mul_nonneg ha1 ha1)
      (by rw [Int.neg_mul_neg]; exact Int.le_trans hs2 (by rw [Int.add_comm b₁ b₂]; exact hDsq_mono hb2 hb1))
    rw [Int.sub_neg, Int.sub_zero] at h; exact h
  · have h := hmix (x := a₁ + a₂) (u := -b₁) (y := 0) (v := b₂)
      (Int.add_nonneg ha1 ha2) (int_neg_nonneg (Int.le_of_lt hb1)) (Int.le_refl 0) hb2
      (by rw [mul_neg_neg_3]; exact Int.le_trans hs1 (hsq_mono ha1 ha2))
      (Int.mul_nonneg (Int.mul_nonneg hD hb2) hb2)
    rw [Int.sub_zero, Int.sub_neg, Int.add_comm b₂ b₁] at h; exact h
  · refine Or.inr (Or.inl ⟨Int.add_nonneg ha1 ha2, int_add_neg_pos hb1 hb2, ?_⟩)
    have e1 : D * (b₁ + b₂) * (b₁ + b₂) = D * (-b₁ + -b₂) * (-b₁ + -b₂) := by
      rw [← Int.neg_add, mul_neg_neg_3]
    rw [e1]
    have h1' : D * (-b₁) * (-b₁) ≤ a₁ * a₁ := by rw [mul_neg_neg_3]; exact hs1
    have h2' : D * (-b₂) * (-b₂) ≤ a₂ * a₂ := by rw [mul_neg_neg_3]; exact hs2
    exact sq_bound_add hD ha1 ha2 (int_neg_nonneg (Int.le_of_lt hb1)) (int_neg_nonneg (Int.le_of_lt hb2)) h1' h2'
  · have h := hmix (x := a₁) (u := -b₁) (y := -a₂) (v := b₂)
      ha1 (int_neg_nonneg (Int.le_of_lt hb1)) (int_neg_nonneg (Int.le_of_lt ha2)) hb2
      (by rw [mul_neg_neg_3]; exact hs1) (by rw [Int.neg_mul_neg]; exact hs2)
    rw [Int.sub_neg, Int.sub_neg, Int.add_comm b₂ b₁] at h; exact h
  · have h := hmix (x := a₂) (u := 0) (y := -a₁) (v := b₁ + b₂)
      ha2 (Int.le_refl 0) (int_neg_nonneg (Int.le_of_lt ha1)) (Int.add_nonneg hb1 hb2)
      (by rw [Int.mul_zero]; exact Int.mul_nonneg ha2 ha2)
      (by rw [Int.neg_mul_neg]; exact Int.le_trans hs1 (hDsq_mono hb1 hb2))
    rw [Int.sub_neg, Int.sub_zero, Int.add_comm a₂ a₁] at h; exact h
  · have h := hmix (x := a₂) (u := -b₂) (y := -a₁) (v := b₁)
      ha2 (int_neg_nonneg (Int.le_of_lt hb2)) (int_neg_nonneg (Int.le_of_lt ha1)) hb1
      (by rw [mul_neg_neg_3]; exact hs2) (by rw [Int.neg_mul_neg]; exact hs1)
    rw [Int.sub_neg, Int.sub_neg, Int.add_comm a₂ a₁] at h; exact h
  · refine Or.inr (Or.inr ⟨int_add_neg_pos ha1 ha2, Int.add_nonneg hb1 hb2, ?_⟩)
    have e1 : (a₁ + a₂) * (a₁ + a₂) = (-a₁ + -a₂) * (-a₁ + -a₂) := by
      rw [← Int.neg_add, Int.neg_mul_neg]
    rw [e1]
    have h1' : (-a₁) * (-a₁) ≤ D * b₁ * b₁ := by rw [Int.neg_mul_neg]; exact hs1
    have h2' : (-a₂) * (-a₂) ≤ D * b₂ * b₂ := by rw [Int.neg_mul_neg]; exact hs2
    exact sq_bound_add_rev hD (int_neg_nonneg (Int.le_of_lt ha1)) (int_neg_nonneg (Int.le_of_lt ha2)) hb1 hb2 h1' h2'

/-- Multiplication preserves `quadNonneg D` for any `D ≥ 0` (zero `omega`!). -/
private theorem quadNonneg_mul {D a₁ b₁ a₂ b₂ : Int} (hD : 0 ≤ D)
    (h1 : quadNonneg D a₁ b₁) (h2 : quadNonneg D a₂ b₂) :
    quadNonneg D (a₁ * a₂ + D * b₁ * b₂) (a₁ * b₂ + b₁ * a₂) := by
  have hnorm : (a₁ * a₂ + D * b₁ * b₂) * (a₁ * a₂ + D * b₁ * b₂) -
               D * (a₁ * b₂ + b₁ * a₂) * (a₁ * b₂ + b₁ * a₂) =
               (a₁ * a₁ - D * b₁ * b₁) * (a₂ * a₂ - D * b₂ * b₂) := by
    have p1 : (a₁ * a₂) * (a₁ * a₂) = a₁ * a₁ * (a₂ * a₂) := sq_xy_prod_id a₁ a₂
    have p2 : (a₁ * a₂) * (D * b₁ * b₂) = D * a₁ * a₂ * b₁ * b₂ := by
      calc
        (a₁ * a₂) * (D * b₁ * b₂) = (D * b₁ * b₂) * (a₁ * a₂) := Int.mul_comm _ _
        _ = D * (b₁ * b₂ * (a₁ * a₂)) := by rw [Int.mul_assoc D b₁ b₂, Int.mul_assoc D (b₁ * b₂)]
        _ = D * ((a₁ * a₂) * (b₁ * b₂)) := by rw [Int.mul_comm (b₁ * b₂) (a₁ * a₂)]
        _ = D * (a₁ * a₂) * (b₁ * b₂) := (Int.mul_assoc _ _ _).symm
        _ = D * a₁ * a₂ * (b₁ * b₂) := by rw [Int.mul_assoc D a₁ a₂]
        _ = D * a₁ * a₂ * b₁ * b₂ := (Int.mul_assoc _ _ _).symm
    have p4 : (D * b₁ * b₂) * (D * b₁ * b₂) = D * b₁ * b₁ * (D * b₂ * b₂) := sq_D_prod_id D b₁ b₂
    have q1 : D * (a₁ * b₂) * (a₁ * b₂) = a₁ * a₁ * (D * b₂ * b₂) := sq_D_mul_id D a₁ b₂
    have q2 : D * (a₁ * b₂) * (b₁ * a₂) = D * a₁ * a₂ * b₁ * b₂ := by
      calc
        D * (a₁ * b₂) * (b₁ * a₂) = D * a₁ * b₂ * (b₁ * a₂) := by rw [← Int.mul_assoc D a₁ b₂]
        _ = D * a₁ * (b₂ * (b₁ * a₂)) := Int.mul_assoc _ _ _
        _ = D * a₁ * (a₂ * (b₁ * b₂)) := by
          congr 1; rw [Int.mul_comm b₁ a₂, ← Int.mul_assoc b₂ a₂ b₁, Int.mul_comm b₂ a₂, Int.mul_assoc a₂ b₂ b₁, Int.mul_comm b₂ b₁]
        _ = D * a₁ * a₂ * (b₁ * b₂) := (Int.mul_assoc _ _ _).symm
        _ = D * a₁ * a₂ * b₁ * b₂ := (Int.mul_assoc _ _ _).symm
    have q4 : D * (b₁ * a₂) * (b₁ * a₂) = D * b₁ * b₁ * (a₂ * a₂) := sq_D_mul_id2 D b₁ a₂
    have e1 : (a₁ * a₂ + D * b₁ * b₂) * (a₁ * a₂ + D * b₁ * b₂) =
              a₁ * a₁ * (a₂ * a₂) + D * b₁ * b₁ * (D * b₂ * b₂) + 2 * (D * a₁ * a₂ * b₁ * b₂) := by
      rw [sq_add_expand, p1, p2, p4, Int.add_assoc (a₁ * a₁ * (a₂ * a₂)),
          Int.add_comm (2 * (D * a₁ * a₂ * b₁ * b₂)), ← Int.add_assoc (a₁ * a₁ * (a₂ * a₂))]
    have e2 : D * (a₁ * b₂ + b₁ * a₂) * (a₁ * b₂ + b₁ * a₂) =
              a₁ * a₁ * (D * b₂ * b₂) + D * b₁ * b₁ * (a₂ * a₂) + 2 * (D * a₁ * a₂ * b₁ * b₂) := by
      rw [mul_sq_add, q1, q2, q4, Int.add_assoc (a₁ * a₁ * (D * b₂ * b₂)),
          Int.add_comm (2 * (D * a₁ * a₂ * b₁ * b₂)), ← Int.add_assoc (a₁ * a₁ * (D * b₂ * b₂))]
    have hsub_cancel : ∀ u v k : Int, (u + k) - (v + k) = u - v := by
      intro u v k
      rw [Int.sub_eq_add_neg, Int.neg_add, Int.add_assoc u k, Int.add_comm (-v) (-k),
          ← Int.add_assoc k (-k) (-v), Int.add_right_neg, Int.zero_add, ← Int.sub_eq_add_neg]
    rw [e1, e2, hsub_cancel, Int.sub_mul, Int.mul_sub, Int.mul_sub]
    have h4 : ∀ A B C E : Int, (A + E) - (B + C) = (A - B) - (C - E) := by
      intro A B C E
      rw [Int.sub_eq_add_neg, Int.neg_add, Int.sub_eq_add_neg, Int.sub_eq_add_neg,
          Int.sub_eq_add_neg, Int.neg_add, Int.neg_neg,
          Int.add_assoc A E, Int.add_comm E (-B + -C), Int.add_assoc (-B) (-C) E,
          ← Int.add_assoc A (-B)]
    exact h4 _ _ _ _
  let X := a₁ * a₂ + D * b₁ * b₂
  let Y := a₁ * b₂ + b₁ * a₂
  have hmul_pp_pm : ∀ {x₁ y₁ x₂ y₂ : Int}, 0 ≤ x₁ → 0 ≤ y₁ → 0 ≤ x₂ → y₂ < 0 →
      D * y₂ * y₂ ≤ x₂ * x₂ → quadNonneg D (x₁ * x₂ + D * y₁ * y₂) (x₁ * y₂ + y₁ * x₂) := by
    intro x₁ y₁ x₂ y₂ hx1 hy1 hx2 hy2 hsq2
    have ht1 : quadNonneg D (x₁ * x₂) (x₁ * y₂) := by
      by_cases hx10 : x₁ = 0
      · subst hx10; rw [Int.zero_mul, Int.zero_mul]; exact quadNonneg_zero D
      · refine Or.inr (Or.inl ⟨Int.mul_nonneg hx1 hx2,
          Int.mul_neg_of_pos_of_neg (int_lt_of_le_of_ne hx1 (Ne.symm hx10)) hy2, ?_⟩)
        rw [sq_D_mul_id, sq_xy_prod_id]; exact Int.mul_le_mul_of_nonneg_left hsq2 (Int.mul_nonneg hx1 hx1)
    have ht2 : quadNonneg D (D * y₁ * y₂) (y₁ * x₂) := by
      by_cases hDy1 : D * y₁ = 0
      · rw [hDy1, Int.zero_mul]; exact Or.inl ⟨Int.le_refl 0, Int.mul_nonneg hy1 hx2⟩
      · have hDy1_pos : 0 < D * y₁ := int_lt_of_le_of_ne (Int.mul_nonneg hD hy1) (Ne.symm hDy1)
        refine Or.inr (Or.inr ⟨Int.mul_neg_of_pos_of_neg hDy1_pos hy2, Int.mul_nonneg hy1 hx2, ?_⟩)
        rw [sq_D_prod_id, sq_D_mul_id2]
        exact Int.mul_le_mul_of_nonneg_left hsq2 (Int.mul_nonneg (Int.mul_nonneg hD hy1) hy1)
    exact quadNonneg_add hD ht1 ht2
  have hmul_pp_mp : ∀ {x₁ y₁ x₂ y₂ : Int}, 0 ≤ x₁ → 0 ≤ y₁ → x₂ < 0 → 0 ≤ y₂ →
      x₂ * x₂ ≤ D * y₂ * y₂ → quadNonneg D (x₁ * x₂ + D * y₁ * y₂) (x₁ * y₂ + y₁ * x₂) := by
    intro x₁ y₁ x₂ y₂ hx1 hy1 hx2 hy2 hsq2
    have ht1 : quadNonneg D (x₁ * x₂) (x₁ * y₂) := by
      by_cases hx10 : x₁ = 0
      · subst hx10; rw [Int.zero_mul, Int.zero_mul]; exact quadNonneg_zero D
      · refine Or.inr (Or.inr ⟨Int.mul_neg_of_pos_of_neg (int_lt_of_le_of_ne hx1 (Ne.symm hx10)) hx2,
          Int.mul_nonneg hx1 hy2, ?_⟩)
        rw [sq_xy_prod_id, sq_D_mul_id]; exact Int.mul_le_mul_of_nonneg_left hsq2 (Int.mul_nonneg hx1 hx1)
    have ht2 : quadNonneg D (D * y₁ * y₂) (y₁ * x₂) := by
      by_cases hy10 : y₁ = 0
      · subst hy10; rw [Int.mul_zero, Int.zero_mul, Int.zero_mul]; exact quadNonneg_zero D
      · refine Or.inr (Or.inl ⟨Int.mul_nonneg (Int.mul_nonneg hD hy1) hy2,
          Int.mul_neg_of_pos_of_neg (int_lt_of_le_of_ne hy1 (Ne.symm hy10)) hx2, ?_⟩)
        rw [sq_D_mul_id2, sq_D_prod_id]
        exact Int.mul_le_mul_of_nonneg_left hsq2 (Int.mul_nonneg (Int.mul_nonneg hD hy1) hy1)
    exact quadNonneg_add hD ht1 ht2
  have hcomm_X : a₁ * a₂ + D * b₁ * b₂ = a₂ * a₁ + D * b₂ * b₁ := by
    rw [Int.mul_comm a₁ a₂, Int.mul_assoc D b₁ b₂, Int.mul_comm b₁ b₂, ← Int.mul_assoc D b₂ b₁]
  have hcomm_Y : a₁ * b₂ + b₁ * a₂ = a₂ * b₁ + b₂ * a₁ := by
    rw [Int.mul_comm a₁ b₂, Int.mul_comm b₁ a₂, Int.add_comm]
  rcases h1 with ⟨ha1, hb1⟩ | ⟨ha1, hb1, hs1⟩ | ⟨ha1, hb1, hs1⟩ <;>
  rcases h2 with ⟨ha2, hb2⟩ | ⟨ha2, hb2, hs2⟩ | ⟨ha2, hb2, hs2⟩
  · exact Or.inl ⟨Int.add_nonneg (Int.mul_nonneg ha1 ha2) (Int.mul_nonneg (Int.mul_nonneg hD hb1) hb2),
                  Int.add_nonneg (Int.mul_nonneg ha1 hb2) (Int.mul_nonneg hb1 ha2)⟩
  · exact hmul_pp_pm ha1 hb1 ha2 hb2 hs2
  · exact hmul_pp_mp ha1 hb1 ha2 hb2 hs2
  · rw [hcomm_X, hcomm_Y]; exact hmul_pp_pm ha2 hb2 ha1 hb1 hs1
  · have hX0 : 0 ≤ X := by
      have hDb : 0 ≤ D * b₁ * b₂ := by
        rw [← mul_neg_neg_3 D b₁ b₂]
        exact Int.mul_nonneg (Int.mul_nonneg hD (int_neg_nonneg (Int.le_of_lt hb1)))
                             (int_neg_nonneg (Int.le_of_lt hb2))
      exact Int.add_nonneg (Int.mul_nonneg ha1 ha2) hDb
    have hY0 : Y ≤ 0 := int_add_nonpos
      (Int.mul_nonpos_of_nonneg_of_nonpos ha1 (Int.le_of_lt hb2))
      (Int.mul_nonpos_of_nonpos_of_nonneg (Int.le_of_lt hb1) ha2)
    by_cases hYeq : Y = 0
    · exact Or.inl ⟨hX0, Int.le_of_eq hYeq.symm⟩
    · refine Or.inr (Or.inl ⟨hX0, int_lt_of_le_of_ne hY0 hYeq, ?_⟩)
      have hn : 0 ≤ X * X - D * Y * Y := by
        rw [hnorm]; exact Int.mul_nonneg (Int.sub_nonneg.mpr hs1) (Int.sub_nonneg.mpr hs2)
      exact Int.sub_nonneg.mp hn
  · have hY0 : 0 ≤ Y := by
      have : 0 ≤ b₁ * a₂ := by
        rw [← Int.neg_mul_neg]
        exact Int.mul_nonneg (int_neg_nonneg (Int.le_of_lt hb1)) (int_neg_nonneg (Int.le_of_lt ha2))
      exact Int.add_nonneg (Int.mul_nonneg ha1 hb2) this
    by_cases hX0 : 0 ≤ X
    · exact Or.inl ⟨hX0, hY0⟩
    · refine Or.inr (Or.inr ⟨Int.lt_of_not_ge hX0, hY0, ?_⟩)
      have hn : X * X - D * Y * Y ≤ 0 := by
        rw [hnorm]; exact Int.mul_nonpos_of_nonneg_of_nonpos (Int.sub_nonneg.mpr hs1) (int_sub_nonpos_of_le hs2)
      exact int_le_of_sub_nonpos hn
  · rw [hcomm_X, hcomm_Y]; exact hmul_pp_mp ha2 hb2 ha1 hb1 hs1
  · have hY0 : 0 ≤ Y := by
      have : 0 ≤ a₁ * b₂ := by
        rw [← Int.neg_mul_neg]
        exact Int.mul_nonneg (int_neg_nonneg (Int.le_of_lt ha1)) (int_neg_nonneg (Int.le_of_lt hb2))
      exact Int.add_nonneg this (Int.mul_nonneg hb1 ha2)
    by_cases hX0 : 0 ≤ X
    · exact Or.inl ⟨hX0, hY0⟩
    · refine Or.inr (Or.inr ⟨Int.lt_of_not_ge hX0, hY0, ?_⟩)
      have hn : X * X - D * Y * Y ≤ 0 := by
        rw [hnorm]; exact Int.mul_nonpos_of_nonpos_of_nonneg (int_sub_nonpos_of_le hs1) (Int.sub_nonneg.mpr hs2)
      exact int_le_of_sub_nonpos hn
  · have hX0 : 0 ≤ X := by
      have : 0 ≤ a₁ * a₂ := by
        rw [← Int.neg_mul_neg]
        exact Int.mul_nonneg (int_neg_nonneg (Int.le_of_lt ha1)) (int_neg_nonneg (Int.le_of_lt ha2))
      exact Int.add_nonneg this (Int.mul_nonneg (Int.mul_nonneg hD hb1) hb2)
    have hY0 : Y ≤ 0 := int_add_nonpos
      (Int.mul_nonpos_of_nonpos_of_nonneg (Int.le_of_lt ha1) hb2)
      (Int.mul_nonpos_of_nonneg_of_nonpos hb1 (Int.le_of_lt ha2))
    by_cases hYeq : Y = 0
    · exact Or.inl ⟨hX0, Int.le_of_eq hYeq.symm⟩
    · refine Or.inr (Or.inl ⟨hX0, int_lt_of_le_of_ne hY0 hYeq, ?_⟩)
      have hn : 0 ≤ X * X - D * Y * Y := by
        rw [hnorm, ← Int.neg_mul_neg]
        exact Int.mul_nonneg (int_neg_nonneg (int_sub_nonpos_of_le hs1))
                             (int_neg_nonneg (int_sub_nonpos_of_le hs2))
      exact Int.sub_nonneg.mp hn

/-! ##### Common pure-`Int` additive identities for `Int × Int` rings -/

private theorem int_sub_ball2 (x y : Int) : (1 + 1) - (x - y) = (1 - x) + (1 + y) := by
  rw [@Int.sub_eq_add_neg (1 + 1), @Int.sub_eq_add_neg x y, Int.neg_add, Int.neg_neg,
      @Int.sub_eq_add_neg 1 x, int_add4_swap 1 1 (-x) y]

private theorem int_add_ball2 (x y : Int) : (1 + 1) + (x - y) = (1 + x) + (1 - y) := by
  rw [@Int.sub_eq_add_neg x y, @Int.sub_eq_add_neg 1 y, int_add4_swap 1 1 x (-y)]

private theorem int_sub_ball2_zero (x y : Int) : (0 + 0) - (x - y) = (0 - x) + (0 + y) := by
  rw [Int.add_zero, Int.zero_sub, Int.zero_sub, Int.zero_add,
      @Int.sub_eq_add_neg x y, Int.neg_add, Int.neg_neg]

private theorem int_add_ball2_zero (x y : Int) : (0 + 0) + (x - y) = (0 + x) + (0 - y) := by
  rw [Int.add_zero, Int.zero_add, Int.zero_add, Int.zero_sub, @Int.sub_eq_add_neg x y]

private theorem int_sub_trans_add (a b c : Int) : (a - b) + (b - c) = a - c := by
  rw [@Int.sub_eq_add_neg a b, @Int.sub_eq_add_neg b c, Int.add_assoc a (-b),
      ← Int.add_assoc (-b) b (-c), Int.add_left_neg, Int.zero_add, ← @Int.sub_eq_add_neg a c]

private theorem int_sub_add_add (a b c : Int) : (a - b) + (b + c) = a + c := by
  rw [@Int.sub_eq_add_neg a b, Int.add_assoc a (-b), ← Int.add_assoc (-b) b c,
      Int.add_left_neg, Int.zero_add]

private theorem int_sub_add_comm (a b c : Int) : (a - b) + c = (a + c) - b := by
  rw [@Int.sub_eq_add_neg a b, @Int.sub_eq_add_neg (a + c) b,
      Int.add_assoc a (-b) c, Int.add_comm (-b) c, ← Int.add_assoc a c (-b)]

/-- Exact positive-cone ring `ℤ[√D]` on `Int × Int` (for any `D ≥ 0`). -/
def quadPositiveConeRing (D : Int) (hD : 0 ≤ D) : PositiveConeRing (Int × Int) where
  zero := (0, 0)
  one  := (1, 0)
  add u v := (u.1 + v.1, u.2 + v.2)
  neg u   := (-u.1, -u.2)
  sub u v := (u.1 - v.1, u.2 - v.2)
  mul u v := (u.1 * v.1 + D * u.2 * v.2, u.1 * v.2 + u.2 * v.1)
  P u     := quadNonneg D u.1 u.2
  P_zero  := quadNonneg_zero D
  P_one   := Or.inl ⟨by decide, by decide⟩
  P_add   := quadNonneg_add hD
  P_mul   := quadNonneg_mul hD
  sub_self a := Prod.ext (Int.sub_self a.1) (Int.sub_self a.2)
  sub_zero a := Prod.ext (Int.sub_zero a.1) (Int.sub_zero a.2)
  add_zero a := Prod.ext (Int.add_zero a.1) (Int.add_zero a.2)
  sub_neg a b := Prod.ext (Int.sub_neg a.1 b.1) (Int.sub_neg a.2 b.2)
  add_neg a b := Prod.ext (Int.sub_eq_add_neg.symm) (Int.sub_eq_add_neg.symm)
  mul_one a := Prod.ext (by dsimp only; rw [Int.mul_one, Int.mul_zero, Int.add_zero])
                        (by dsimp only; rw [Int.mul_zero, Int.mul_one, Int.zero_add])
  mul_two a := Prod.ext
    (by dsimp only; rw [Int.add_zero, Int.mul_zero, Int.add_zero, Int.mul_add, Int.mul_one])
    (by dsimp only; rw [Int.add_zero, Int.mul_zero, Int.zero_add, Int.mul_add, Int.mul_one])
  neg_mul a b := Prod.ext
    (by dsimp only; rw [Int.neg_mul, Int.mul_neg D a.2, Int.neg_mul, Int.neg_add])
    (by dsimp only; rw [Int.neg_mul, Int.neg_mul, Int.neg_add])
  mul_add_distrib a b c := Prod.ext
    (by dsimp only; rw [Int.mul_add, Int.mul_add, int_add4_swap])
    (by dsimp only; rw [Int.mul_add, Int.mul_add, int_add4_swap])
  mul_sub_distrib a b c := Prod.ext
    (by dsimp only
        rw [Int.mul_sub, Int.mul_sub, Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.sub_eq_add_neg,
            Int.neg_add, int_add4_swap])
    (by dsimp only
        rw [Int.mul_sub, Int.mul_sub, Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.sub_eq_add_neg,
            Int.neg_add, int_add4_swap])
  sub_ball2 x y := Prod.ext (int_sub_ball2 x.1 y.1) (int_sub_ball2_zero x.2 y.2)
  add_ball2 x y := Prod.ext (int_add_ball2 x.1 y.1) (int_add_ball2_zero x.2 y.2)
  sub_trans_add a b c := Prod.ext (int_sub_trans_add a.1 b.1 c.1) (int_sub_trans_add a.2 b.2 c.2)
  sub_add_add a b c   := Prod.ext (int_sub_add_add a.1 b.1 c.1) (int_sub_add_add a.2 b.2 c.2)
  sub_add_comm a b c  := Prod.ext (int_sub_add_comm a.1 b.1 c.1) (int_sub_add_comm a.2 b.2 c.2)
  one_sub_two := rfl

/-- Ordered positive-cone ring `ℤ[√2]`. -/
def zSqrt2Ring : PositiveConeRing (Int × Int) := quadPositiveConeRing 2 (by decide)

/-- **THEOREM 2.7 (Silver Ratio `ℤ[√2]` Unconditional Obstruction):**
    In `ℤ[√2]` with the Silver-ratio conjugate `τ = 1 - √2` (root of `t² - 2t - 1 = 0`,
    satisfying `2|τ| = 2(√2 - 1) < 1` since `8 < 9`), the magma `x * y := τ(x - y)`
    **cannot** represent subtraction `x - y` by ANY magma term of ANY depth, nor `-u` or
    `τ⁻¹ u` by ANY unary magma term! -/
theorem silver_ZSqrt2_impossibility :
    let R := zSqrt2Ring
    let τ : Int × Int := (1, -1)       -- 1 - √2, root of t² - 2t - 1 = 0
    let τinv : Int × Int := (-1, -1)   -- -1 - √2 = -(1 + √2) = τ⁻¹
    R.mul τ τ = R.add (R.add τ τ) R.one ∧
    R.mul τ τinv = R.one ∧
    (¬ ∃ T : MagmaTerm 2,
        ∀ x y : Int × Int,
          evalMagmaTerm (fun a b => R.mul τ (R.sub a b))
            (fun i => if i.1 = 0 then x else y) T = R.sub x y) ∧
    (¬ ∃ T : UnaryInvTerm,
        ∀ u : Int × Int, evalInv (fun a b => R.mul τ (R.sub a b)) R.zero u T = R.neg u) ∧
    (¬ ∃ T : UnaryInvTerm,
        ∀ u : Int × Int, evalInv (fun a b => R.mul τ (R.sub a b)) R.zero u T = R.mul τinv u) := by
  let R := zSqrt2Ring
  let τ : Int × Int := (1, -1)
  let σ : Int × Int := (-1, 1)         -- -τ = √2 - 1 > 0
  let τinv : Int × Int := (-1, -1)
  have hpoly : R.mul τ τ = R.add (R.add τ τ) R.one := rfl
  have hinv  : R.mul τ τinv = R.one := rfl
  have hsign : σ = τ ∨ σ = R.neg τ := Or.inr rfl
  have hσ_pos : R.P σ := (quadNonnegB_iff 2 _ _).mp (by decide)
  have h2σ_le : R.P (R.sub R.one (R.add σ σ)) := (quadNonnegB_iff 2 _ _).mp (by decide)
  have hneg1  : ¬ R.P (R.neg R.one) := fun h => Bool.noConfusion ((quadNonnegB_iff 2 _ _).mpr h)
  have hstrict : ¬ R.P (R.sub (R.add σ σ) R.one) := fun h =>
    Bool.noConfusion ((quadNonnegB_iff 2 _ _).mpr h)
  have ⟨hnoNeg, hnoInv⟩ :=
    archimedean_no_neg_or_inv R τ σ τinv hsign hσ_pos h2σ_le hstrict hinv
      (by decide) (by decide) (by decide) (by decide)
  exact ⟨hpoly, hinv, archimedean_no_subtraction R τ σ hsign hσ_pos h2σ_le hneg1, hnoNeg, hnoInv⟩

/-! ##### Exact Positive-Cone Ring `ℤ[φ]` (Embedded into `ℤ[√5]` via `a + bφ ↦ (2a + b) + b√5`) -/

private theorem two_mul_sq (x : Int) : (2 * x) * (2 * x) = 4 * (x * x) := by
  rw [Int.mul_assoc 2 x, ← Int.mul_assoc x 2 x, Int.mul_comm x 2, Int.mul_assoc 2 x x, ← Int.mul_assoc 2 2]
  rfl

private theorem five_two_mul_sq (y : Int) : 5 * (2 * y) * (2 * y) = 4 * (5 * y * y) := by
  calc
    5 * (2 * y) * (2 * y) = 5 * ((2 * y) * (2 * y)) := Int.mul_assoc 5 (2 * y) (2 * y)
    _ = 5 * (4 * (y * y)) := by rw [two_mul_sq]
    _ = (5 * 4) * (y * y) := (Int.mul_assoc 5 4 (y * y)).symm
    _ = (4 * 5) * (y * y) := by rw [Int.mul_comm 5 4]
    _ = 4 * (5 * (y * y)) := Int.mul_assoc 4 5 (y * y)
    _ = 4 * (5 * y * y) := by rw [← Int.mul_assoc 5 y y]

private theorem two_mul_two_mul (a b : Int) : (2 * a) * (2 * b) = 4 * (a * b) := by
  calc
    (2 * a) * (2 * b) = 2 * (a * (2 * b)) := Int.mul_assoc 2 a (2 * b)
    _ = 2 * (2 * (a * b)) := by rw [← Int.mul_assoc a 2 b, Int.mul_comm a 2, Int.mul_assoc 2 a b]
    _ = (2 * 2) * (a * b) := (Int.mul_assoc 2 2 (a * b)).symm
    _ = 4 * (a * b) := rfl

private theorem int_mul_pos_cancel_nonneg {k a : Int} (hk : 0 < k) (h : 0 ≤ k * a) : 0 ≤ a := by
  by_cases ha : 0 ≤ a
  · exact ha
  · have hlt : k * a < 0 := Int.mul_neg_of_pos_of_neg hk (Int.lt_of_not_ge ha)
    exact False.elim (Int.not_lt.mpr h hlt)

private theorem int_mul_pos_cancel_neg {k a : Int} (hk : 0 < k) (h : k * a < 0) : a < 0 := by
  by_cases ha : a < 0
  · exact ha
  · have hge : 0 ≤ k * a := Int.mul_nonneg (Int.le_of_lt hk) (Int.not_lt.mp ha)
    exact False.elim (Int.not_lt.mpr hge h)

private theorem int_mul_pos_cancel_le {k a b : Int} (hk : 0 < k) (h : k * a ≤ k * b) : a ≤ b := by
  have hsub : 0 ≤ k * (b - a) := by rw [Int.mul_sub]; exact Int.sub_nonneg.mpr h
  exact Int.sub_nonneg.mp (int_mul_pos_cancel_nonneg hk hsub)

private theorem quadNonneg5_scale2 {x y : Int} (h : quadNonneg 5 (2 * x) (2 * y)) : quadNonneg 5 x y := by
  have hk2 : (0 : Int) < 2 := by decide
  have hk4 : (0 : Int) < 4 := by decide
  rcases h with ⟨ha, hb⟩ | ⟨ha, hb, hs⟩ | ⟨ha, hb, hs⟩
  · exact Or.inl ⟨int_mul_pos_cancel_nonneg hk2 ha, int_mul_pos_cancel_nonneg hk2 hb⟩
  · rw [two_mul_sq, five_two_mul_sq] at hs
    exact Or.inr (Or.inl ⟨int_mul_pos_cancel_nonneg hk2 ha, int_mul_pos_cancel_neg hk2 hb,
                          int_mul_pos_cancel_le hk4 hs⟩)
  · rw [two_mul_sq, five_two_mul_sq] at hs
    exact Or.inr (Or.inr ⟨int_mul_pos_cancel_neg hk2 ha, int_mul_pos_cancel_nonneg hk2 hb,
                          int_mul_pos_cancel_le hk4 hs⟩)

/-- Exact positive-cone ring `ℤ[φ]` (`a + bφ`, `φ² = φ + 1`), ordered via `a + bφ ↦ (2a + b) + b√5`. -/
def zPhiRing : PositiveConeRing (Int × Int) where
  zero := (0, 0)
  one  := (1, 0)
  add u v := (u.1 + v.1, u.2 + v.2)
  neg u   := (-u.1, -u.2)
  sub u v := (u.1 - v.1, u.2 - v.2)
  mul u v := (u.1 * v.1 + u.2 * v.2, u.1 * v.2 + u.2 * v.1 + u.2 * v.2)
  P u     := quadNonneg 5 (2 * u.1 + u.2) u.2
  P_zero  := (quadNonnegB_iff 5 _ _).mp (by decide)
  P_one   := (quadNonnegB_iff 5 _ _).mp (by decide)
  P_add {u v} hu hv := by
    have h := quadNonneg_add (by decide : (0 : Int) ≤ 5) hu hv
    have e1 : (2 * u.1 + u.2) + (2 * v.1 + v.2) = 2 * (u.1 + v.1) + (u.2 + v.2) := by
      rw [Int.mul_add, int_add4_swap]
    rw [e1] at h; exact h
  P_mul {u v} hu hv := by
    have hm := quadNonneg_mul (by decide : (0 : Int) ≤ 5) hu hv
    apply quadNonneg5_scale2
    have e1 : (2 * u.1 + u.2) * (2 * v.1 + v.2) + 5 * u.2 * v.2 =
              2 * (2 * (u.1 * v.1 + u.2 * v.2) + (u.1 * v.2 + u.2 * v.1 + u.2 * v.2)) := by
      have t1 : (2 * u.1) * (2 * v.1) = 4 * (u.1 * v.1) := two_mul_two_mul u.1 v.1
      have t2 : (2 * u.1) * v.2 = 2 * (u.1 * v.2) := Int.mul_assoc 2 u.1 v.2
      have t3 : u.2 * (2 * v.1) = 2 * (u.2 * v.1) := by
        rw [← Int.mul_assoc u.2 2, Int.mul_comm u.2 2, Int.mul_assoc 2 u.2]
      have t4 : 5 * u.2 * v.2 = 5 * (u.2 * v.2) := Int.mul_assoc 5 u.2 v.2
      have t6 : u.2 * v.2 + 5 * (u.2 * v.2) = 6 * (u.2 * v.2) := by
        have h : (1 + 5 : Int) * (u.2 * v.2) = 6 * (u.2 * v.2) := rfl
        rw [← h, Int.add_mul, Int.one_mul]
      have t42 : 2 * (2 * (u.1 * v.1)) = 4 * (u.1 * v.1) := by rw [← Int.mul_assoc 2 2]; rfl
      have t62 : 2 * (2 * (u.2 * v.2)) + 2 * (u.2 * v.2) = 6 * (u.2 * v.2) := by
        rw [← Int.mul_assoc 2 2, ← Int.add_mul]; rfl
      rw [Int.add_mul, Int.mul_add, Int.mul_add, t1, t2, t3, t4,
          Int.mul_add 2, Int.mul_add 2, Int.mul_add 2, Int.mul_add 2, Int.mul_add 2, t42]
      have h4 : ∀ p q r s : Int,
          (4 * p + 2 * q) + (2 * r + s) + 5 * s =
          (4 * p + 2 * (2 * s)) + ((2 * q + 2 * r) + 2 * s) := by
        intro p q r s
        have ht6 : s + 5 * s = 6 * s := by
          have h : (1 + 5 : Int) * s = 6 * s := rfl
          rw [← h, Int.add_mul, Int.one_mul]
        have ht62 : 2 * (2 * s) + 2 * s = 6 * s := by
          rw [← Int.mul_assoc 2 2, ← Int.add_mul]; rfl
        rw [Int.add_assoc (4 * p + 2 * q) (2 * r + s), Int.add_assoc (2 * r) s (5 * s), ht6,
            Int.add_assoc (4 * p) (2 * (2 * s)), Int.add_comm (2 * (2 * s)) (2 * q + 2 * r + 2 * s),
            Int.add_assoc (2 * q + 2 * r) (2 * s), Int.add_comm (2 * s) (2 * (2 * s)), ht62,
            ← Int.add_assoc (4 * p) (2 * q + 2 * r) (6 * s),
            ← Int.add_assoc (4 * p + 2 * q) (2 * r) (6 * s),
            Int.add_assoc (4 * p) (2 * q) (2 * r)]
      exact h4 (u.1 * v.1) (u.1 * v.2) (u.2 * v.1) (u.2 * v.2)
    have e2 : (2 * u.1 + u.2) * v.2 + u.2 * (2 * v.1 + v.2) =
              2 * (u.1 * v.2 + u.2 * v.1 + u.2 * v.2) := by
      have t1 : (2 * u.1) * v.2 = 2 * (u.1 * v.2) := Int.mul_assoc 2 u.1 v.2
      have t2 : u.2 * (2 * v.1) = 2 * (u.2 * v.1) := by
        rw [← Int.mul_assoc u.2 2, Int.mul_comm u.2 2, Int.mul_assoc 2 u.2]
      rw [Int.add_mul, Int.mul_add, t1, t2, Int.mul_add 2, Int.mul_add 2,
          ← int_two_mul_eq (u.2 * v.2),
          Int.add_assoc (2 * (u.1 * v.2)) (u.2 * v.2),
          Int.add_comm (u.2 * v.2) (2 * (u.2 * v.1) + u.2 * v.2),
          Int.add_assoc (2 * (u.2 * v.1)) (u.2 * v.2) (u.2 * v.2),
          ← Int.add_assoc (2 * (u.1 * v.2)) (2 * (u.2 * v.1))]
    rw [e1, e2] at hm; exact hm
  sub_self a := Prod.ext (Int.sub_self a.1) (Int.sub_self a.2)
  sub_zero a := Prod.ext (Int.sub_zero a.1) (Int.sub_zero a.2)
  add_zero a := Prod.ext (Int.add_zero a.1) (Int.add_zero a.2)
  sub_neg a b := Prod.ext (Int.sub_neg a.1 b.1) (Int.sub_neg a.2 b.2)
  add_neg a b := Prod.ext (Int.sub_eq_add_neg.symm) (Int.sub_eq_add_neg.symm)
  mul_one a := Prod.ext (by dsimp only; rw [Int.mul_one, Int.mul_zero, Int.add_zero])
                        (by dsimp only; rw [Int.mul_zero, Int.mul_one, Int.zero_add, Int.mul_zero, Int.add_zero])
  mul_two a := Prod.ext
    (by dsimp only; rw [Int.add_zero, Int.mul_zero, Int.add_zero, Int.mul_add, Int.mul_one])
    (by dsimp only; rw [Int.add_zero, Int.mul_zero, Int.zero_add, Int.mul_zero, Int.add_zero, Int.mul_add, Int.mul_one])
  neg_mul a b := Prod.ext
    (by dsimp only; rw [Int.neg_mul, Int.neg_mul, Int.neg_add])
    (by dsimp only; rw [Int.neg_mul, Int.neg_mul, Int.neg_mul, Int.neg_add, Int.neg_add])
  mul_add_distrib a b c := Prod.ext
    (by dsimp only; rw [Int.mul_add, Int.mul_add, int_add4_swap])
    (by dsimp only
        rw [Int.mul_add, Int.mul_add, Int.mul_add,
            int_add4_swap (a.1 * b.2 + a.2 * b.1) (a.2 * b.2) (a.1 * c.2 + a.2 * c.1) (a.2 * c.2),
            int_add4_swap (a.1 * b.2) (a.1 * c.2) (a.2 * b.1) (a.2 * c.1)])
  mul_sub_distrib a b c := Prod.ext
    (by dsimp only
        rw [Int.mul_sub, Int.mul_sub, Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.sub_eq_add_neg,
            Int.neg_add, int_add4_swap])
    (by dsimp only
        rw [Int.mul_sub, Int.mul_sub, Int.mul_sub,
            Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.sub_eq_add_neg,
            Int.neg_add, Int.neg_add]
        have h6 : ∀ u1 v1 u2 v2 u3 v3 : Int,
            ((u1 + v1) + (u2 + v2)) + (u3 + v3) = ((u1 + u2) + u3) + ((v1 + v2) + v3) := by
          intro u1 v1 u2 v2 u3 v3
          rw [int_add4_swap u1 v1 u2 v2, int_add4_swap (u1 + u2) (v1 + v2) u3 v3]
        exact h6 _ _ _ _ _ _)
  sub_ball2 x y := Prod.ext (int_sub_ball2 x.1 y.1) (int_sub_ball2_zero x.2 y.2)
  add_ball2 x y := Prod.ext (int_add_ball2 x.1 y.1) (int_add_ball2_zero x.2 y.2)
  sub_trans_add a b c := Prod.ext (int_sub_trans_add a.1 b.1 c.1) (int_sub_trans_add a.2 b.2 c.2)
  sub_add_add a b c   := Prod.ext (int_sub_add_add a.1 b.1 c.1) (int_sub_add_add a.2 b.2 c.2)
  sub_add_comm a b c  := Prod.ext (int_sub_add_comm a.1 b.1 c.1) (int_sub_add_comm a.2 b.2 c.2)
  one_sub_two := rfl

/-- **THEOREM 2.8 (`ℤ[φ²]` Unconditional Obstruction):**
    In `ℤ[φ]` with `τ = φ̄² = 2 - φ = (3 - √5)/2` (root of `t² - 3t + 1 = 0`, satisfying
    `2|τ| = 3 - √5 < 1` since `4 < 5`), the magma `x * y := τ(x - y)` **cannot** represent
    subtraction `x - y` by ANY magma term of ANY depth, nor `-u` or `τ⁻¹ u` by ANY unary
    magma term! -/
theorem goldenSq_ZPhi2_impossibility :
    let R := zPhiRing
    let τ : Int × Int := (2, -1)     -- 2 - φ = (3 - √5)/2, root of t² - 3t + 1 = 0
    let τinv : Int × Int := (1, 1)   -- 1 + φ = φ² = τ⁻¹
    R.add (R.mul τ τ) R.one = R.add (R.add τ τ) τ ∧
    R.mul τ τinv = R.one ∧
    (¬ ∃ T : MagmaTerm 2,
        ∀ x y : Int × Int,
          evalMagmaTerm (fun a b => R.mul τ (R.sub a b))
            (fun i => if i.1 = 0 then x else y) T = R.sub x y) ∧
    (¬ ∃ T : UnaryInvTerm,
        ∀ u : Int × Int, evalInv (fun a b => R.mul τ (R.sub a b)) R.zero u T = R.neg u) ∧
    (¬ ∃ T : UnaryInvTerm,
        ∀ u : Int × Int, evalInv (fun a b => R.mul τ (R.sub a b)) R.zero u T = R.mul τinv u) := by
  let R := zPhiRing
  let τ : Int × Int := (2, -1)
  let τinv : Int × Int := (1, 1)
  have hpoly : R.add (R.mul τ τ) R.one = R.add (R.add τ τ) τ := rfl
  have hinv  : R.mul τ τinv = R.one := rfl
  have hsign : τ = τ ∨ τ = R.neg τ := Or.inl rfl
  have hσ_pos : R.P τ := (quadNonnegB_iff 5 _ _).mp (by decide)
  have h2σ_le : R.P (R.sub R.one (R.add τ τ)) := (quadNonnegB_iff 5 _ _).mp (by decide)
  have hneg1  : ¬ R.P (R.neg R.one) := fun h => Bool.noConfusion ((quadNonnegB_iff 5 _ _).mpr h)
  have hstrict : ¬ R.P (R.sub (R.add τ τ) R.one) := fun h =>
    Bool.noConfusion ((quadNonnegB_iff 5 _ _).mpr h)
  have ⟨hnoNeg, hnoInv⟩ :=
    archimedean_no_neg_or_inv R τ τ τinv hsign hσ_pos h2σ_le hstrict hinv
      (by decide) (by decide) (by decide) (by decide)
  exact ⟨hpoly, hinv, archimedean_no_subtraction R τ τ hsign hσ_pos h2σ_le hneg1, hnoNeg, hnoInv⟩

/-!
================================================================================
## PART III — TRACK 2: ESCAPING COMMUTATIVITY & MEDIALITY
================================================================================
-/

/-! ### Section 3.1: Structural Impossibility Lemma (Why `A + B = 0` and `A + B = I` Force Commutativity & Mediality) -/

/-- Mediality (entropic law): `(a * b) * (c * d) = (a * c) * (b * d)`. -/
def IsMedial {α : Type} (star : α → α → α) : Prop :=
  ∀ a b c d : α, star (star a b) (star c d) = star (star a c) (star b d)

/-- Any affine magma `x * y = A x + B y` with commuting additive endomorphisms `A ∘ B = B ∘ A`
    is automatically medial. -/
theorem affine_medial_of_comm {α : Type} (G : AbGroup α) {A B : α → α}
    (hA : IsAddEndo G A) (hB : IsAddEndo G B)
    (hcomm : ∀ x : α, A (B x) = B (A x)) :
    IsMedial (fun x y => G.add (A x) (B y)) := by
  intro a b c d
  change G.add (A (G.add (A a) (B b))) (B (G.add (A c) (B d))) =
         G.add (A (G.add (A a) (B c))) (B (G.add (A b) (B d)))
  rw [hA, hB, hA, hB, hcomm b, hcomm c]
  rw [G.add_assoc (A (A a)) (B (A b)), ← G.add_assoc (B (A b)) (B (A c)),
      G.add_comm (B (A b)) (B (A c)), G.add_assoc (B (A c)) (B (A b)),
      ← G.add_assoc (A (A a)) (B (A c))]

/-- **THEOREM 3.1 — STRUCTURAL COMMUTATIVITY & MEDIALITY OBSTRUCTION:**
    In any linear magma `x * y = A x + B y` over an Abelian group `G` (`A, B` additive):
    1. If `∀ x, x * x = 0` (`A + B = 0`, unipotent / difference magma), then `A ∘ B = B ∘ A`
       and `star` is medial;
    2. If `∀ x, x * x = x` (`A + B = I`, idempotent / affine-barycentric magma), then
       `A ∘ B = B ∘ A` and `star` is medial.
    Consequently, escaping commutativity and mediality **forces** a non-scalar diagonal
    `A + B ∉ {0, I}` (e.g. a nilpotent diagonal `(A + B)² = 0`!). -/
theorem affine_commutativity_obstruction {α : Type} (G : AbGroup α) {A B : α → α}
    (hA : IsAddEndo G A) (hB : IsAddEndo G B) :
    ((∀ x : α, G.add (A x) (B x) = G.zero) →
      (∀ x : α, A (B x) = B (A x)) ∧ IsMedial (fun x y => G.add (A x) (B y))) ∧
    ((∀ x : α, G.add (A x) (B x) = x) →
      (∀ x : α, A (B x) = B (A x)) ∧ IsMedial (fun x y => G.add (A x) (B y))) := by
  constructor
  · intro h0
    have hB_eq : ∀ x : α, B x = G.neg (A x) := fun x => by
      have h := congrArg (fun t => G.add (G.neg (A x)) t) (h0 x)
      rw [← G.add_assoc, G.neg_add, G.zero_add, G.add_zero] at h
      exact h
    have hcomm : ∀ x : α, A (B x) = B (A x) := fun x => by
      rw [hB_eq x, hA.map_neg, hB_eq (A x)]
    exact ⟨hcomm, affine_medial_of_comm G hA hB hcomm⟩
  · intro hid
    have hB_eq : ∀ x : α, B x = G.sub x (A x) := fun x => by
      have h := congrArg (fun t => G.sub t (A x)) (hid x)
      rw [G.add_comm (A x) (B x), G.add_sub_cancel] at h
      exact h
    have hcomm : ∀ x : α, A (B x) = B (A x) := fun x => by
      rw [hB_eq x, hA.map_sub, hB_eq (A x)]
    exact ⟨hcomm, affine_medial_of_comm G hA hB hcomm⟩

/-! ### Section 3.2: Non-Commutative Word/Polynomial Algebra & Origin-`e` Automatic Linearity -/

/-- Non-commutative monomials over two operators: `false` = `A`, `true` = `B`.
    Leftmost symbol acts outermost: `[false, true]` evaluates as `A (B x)`. -/
abbrev NCWord := List Bool

/-- Non-commutative integer polynomials `∑ c_i · w_i ∈ ℤ⟨A, B⟩`. -/
abbrev NCPoly := List (Int × NCWord)

def evalNCWord {α : Type} (A B : α → α) : NCWord → α → α
  | [],           x => x
  | false :: ws,  x => A (evalNCWord A B ws x)
  | true  :: ws,  x => B (evalNCWord A B ws x)

def evalNCPoly {α : Type} (G : AbGroup α) (A B : α → α) : NCPoly → α → α
  | [],           _ => G.zero
  | (c, w) :: ps, x => G.add (zsmul G c (evalNCWord A B w x)) (evalNCPoly G A B ps x)

def magmaEvalNCPoly {α : Type} (op : α → α → α) (z₀ : α) (A B : α → α) : NCPoly → α → α
  | [],           _ => z₀
  | (c, w) :: ps, x =>
    op (magmaZsmul op z₀ c (evalNCWord A B w x)) (op z₀ (magmaEvalNCPoly op z₀ A B ps x))

def ncPolyAdd (p q : NCPoly) : NCPoly := p ++ q

def ncPolyScaleWord (c : Int) (w : NCWord) : NCPoly → NCPoly
  | []            => []
  | (c', w') :: q => (c * c', w ++ w') :: ncPolyScaleWord c w q

def ncPolyMul : NCPoly → NCPoly → NCPoly
  | [],           _ => []
  | (c, w) :: ps, q => ncPolyAdd (ncPolyScaleWord c w q) (ncPolyMul ps q)

theorem evalNCWord_congr {α : Type} {A' A B' B : α → α}
    (hA : ∀ u, A' u = A u) (hB : ∀ u, B' u = B u) :
    ∀ (w : NCWord) (x : α), evalNCWord A' B' w x = evalNCWord A B w x
  | [],          _ => rfl
  | false :: ws, x => by change A' (evalNCWord A' B' ws x) = A (evalNCWord A B ws x); rw [evalNCWord_congr hA hB ws, hA]
  | true  :: ws, x => by change B' (evalNCWord A' B' ws x) = B (evalNCWord A B ws x); rw [evalNCWord_congr hA hB ws, hB]

theorem evalNCWord_append {α : Type} (A B : α → α) :
    ∀ (w₁ w₂ : NCWord) (x : α), evalNCWord A B (w₁ ++ w₂) x = evalNCWord A B w₁ (evalNCWord A B w₂ x)
  | [],          _,  _ => rfl
  | false :: ws, w₂, x => by change A (evalNCWord A B (ws ++ w₂) x) = A _; rw [evalNCWord_append A B ws w₂ x]
  | true  :: ws, w₂, x => by change B (evalNCWord A B (ws ++ w₂) x) = B _; rw [evalNCWord_append A B ws w₂ x]

theorem evalNCWord_add {α : Type} (G : AbGroup α) {A B : α → α}
    (hA : IsAddEndo G A) (hB : IsAddEndo G B) :
    ∀ (w : NCWord) (x y : α), evalNCWord A B w (G.add x y) = G.add (evalNCWord A B w x) (evalNCWord A B w y)
  | [],          _, _ => rfl
  | false :: ws, x, y => by change A (evalNCWord A B ws (G.add x y)) = _; rw [evalNCWord_add G hA hB ws x y, hA]; rfl
  | true  :: ws, x, y => by change B (evalNCWord A B ws (G.add x y)) = _; rw [evalNCWord_add G hA hB ws x y, hB]; rfl

theorem evalNCWord_zero {α : Type} (G : AbGroup α) {A B : α → α}
    (hA : IsAddEndo G A) (hB : IsAddEndo G B) :
    ∀ w : NCWord, evalNCWord A B w G.zero = G.zero
  | []          => rfl
  | false :: ws => by change A (evalNCWord A B ws G.zero) = G.zero; rw [evalNCWord_zero G hA hB ws, hA.map_zero]
  | true  :: ws => by change B (evalNCWord A B ws G.zero) = G.zero; rw [evalNCWord_zero G hA hB ws, hB.map_zero]

theorem evalNCWord_zsmul {α : Type} (G : AbGroup α) {A B : α → α}
    (hA : IsAddEndo G A) (hB : IsAddEndo G B) (w : NCWord) (c : Int) (x : α) :
    evalNCWord A B w (zsmul G c x) = zsmul G c (evalNCWord A B w x) :=
  IsAddEndo.map_zsmul (fun a b => evalNCWord_add G hA hB w a b) c x

theorem evalNCPoly_zero_arg {α : Type} (G : AbGroup α) {A B : α → α}
    (hA : IsAddEndo G A) (hB : IsAddEndo G B) :
    ∀ p : NCPoly, evalNCPoly G A B p G.zero = G.zero
  | []           => rfl
  | (c, w) :: ps => by
    change G.add (zsmul G c (evalNCWord A B w G.zero)) (evalNCPoly G A B ps G.zero) = G.zero
    rw [evalNCWord_zero G hA hB w, zsmul_zero, evalNCPoly_zero_arg G hA hB ps, G.add_zero]

theorem evalNCPoly_map_add {α : Type} (G : AbGroup α) {A B : α → α}
    (hA : IsAddEndo G A) (hB : IsAddEndo G B) :
    ∀ (p : NCPoly) (x y : α),
      evalNCPoly G A B p (G.add x y) = G.add (evalNCPoly G A B p x) (evalNCPoly G A B p y)
  | [],           _, _ => (G.add_zero G.zero).symm
  | (c, w) :: ps, x, y => by
    change G.add (zsmul G c (evalNCWord A B w (G.add x y))) (evalNCPoly G A B ps (G.add x y)) =
           G.add (G.add (zsmul G c (evalNCWord A B w x)) (evalNCPoly G A B ps x))
                 (G.add (zsmul G c (evalNCWord A B w y)) (evalNCPoly G A B ps y))
    rw [evalNCWord_add G hA hB w, zsmul_add_elem, evalNCPoly_map_add G hA hB ps]
    rw [G.add_assoc (zsmul G c (evalNCWord A B w x)) (zsmul G c (evalNCWord A B w y)),
        ← G.add_assoc (zsmul G c (evalNCWord A B w y)) (evalNCPoly G A B ps x),
        G.add_comm (zsmul G c (evalNCWord A B w y)) (evalNCPoly G A B ps x),
        G.add_assoc (evalNCPoly G A B ps x) (zsmul G c (evalNCWord A B w y)),
        ← G.add_assoc (zsmul G c (evalNCWord A B w x)) (evalNCPoly G A B ps x)]

theorem evalNCPoly_add {α : Type} (G : AbGroup α) (A B : α → α) :
    ∀ (p q : NCPoly) (x : α),
      evalNCPoly G A B (ncPolyAdd p q) x = G.add (evalNCPoly G A B p x) (evalNCPoly G A B q x)
  | [],           q, x => by change evalNCPoly G A B q x = G.add G.zero _; rw [G.zero_add]
  | (c, w) :: ps, q, x => by
    change G.add (zsmul G c (evalNCWord A B w x)) (evalNCPoly G A B (ncPolyAdd ps q) x) =
           G.add (G.add (zsmul G c (evalNCWord A B w x)) (evalNCPoly G A B ps x)) (evalNCPoly G A B q x)
    rw [evalNCPoly_add G A B ps q x, G.add_assoc]

theorem evalNCPoly_scaleWord {α : Type} (G : AbGroup α) {A B : α → α}
    (hA : IsAddEndo G A) (hB : IsAddEndo G B) (c : Int) (w : NCWord) :
    ∀ (q : NCPoly) (x : α),
      evalNCPoly G A B (ncPolyScaleWord c w q) x = zsmul G c (evalNCWord A B w (evalNCPoly G A B q x))
  | [],            _ => by
    change G.zero = zsmul G c (evalNCWord A B w G.zero)
    rw [evalNCWord_zero G hA hB w, zsmul_zero]
  | (c', w') :: qs, x => by
    change G.add (zsmul G (c * c') (evalNCWord A B (w ++ w') x)) (evalNCPoly G A B (ncPolyScaleWord c w qs) x) =
           zsmul G c (evalNCWord A B w (G.add (zsmul G c' (evalNCWord A B w' x)) (evalNCPoly G A B qs x)))
    rw [evalNCWord_append, zsmul_mul_coeff, evalNCPoly_scaleWord G hA hB c w qs x,
        evalNCWord_add G hA hB w, evalNCWord_zsmul G hA hB w, zsmul_add_elem]

theorem evalNCPoly_mul {α : Type} (G : AbGroup α) {A B : α → α}
    (hA : IsAddEndo G A) (hB : IsAddEndo G B) :
    ∀ (p q : NCPoly) (x : α),
      evalNCPoly G A B (ncPolyMul p q) x = evalNCPoly G A B p (evalNCPoly G A B q x)
  | [],           _, _ => rfl
  | (c, w) :: ps, q, x => by
    change evalNCPoly G A B (ncPolyAdd (ncPolyScaleWord c w q) (ncPolyMul ps q)) x =
           G.add (zsmul G c (evalNCWord A B w (evalNCPoly G A B q x)))
                 (evalNCPoly G A B ps (evalNCPoly G A B q x))
    rw [evalNCPoly_add, evalNCPoly_scaleWord G hA hB c w q x, evalNCPoly_mul G hA hB ps q x]

theorem magmaEvalNCPoly_eq_evalNCPoly {α : Type} (G : AbGroup α)
    {op : α → α → α} {z₀ : α} {A' A B' B : α → α}
    (hop : ∀ a b, op a b = G.sub a b) (hz₀ : z₀ = G.zero)
    (hA' : ∀ u, A' u = A u) (hB' : ∀ u, B' u = B u) :
    ∀ (p : NCPoly) (x : α), magmaEvalNCPoly op z₀ A' B' p x = evalNCPoly G A B p x
  | [],           _ => hz₀
  | (c, w) :: ps, x => by
    change op (magmaZsmul op z₀ c (evalNCWord A' B' w x))
              (op z₀ (magmaEvalNCPoly op z₀ A' B' ps x)) =
           G.add (zsmul G c (evalNCWord A B w x)) (evalNCPoly G A B ps x)
    rw [magmaZsmul_eq_zsmul G hop hz₀, magmaEvalNCPoly_eq_evalNCPoly G hop hz₀ hA' hB' ps,
        evalNCWord_congr hA' hB' w, hop, hop, hz₀, G.zero_sub, G.sub_neg]

/-- **THEOREM 3.2 — ORIGIN-`e` NILPOTENT-DIAGONAL AUTOMATIC LINEARITY LEMMA (ALL CHARACTERISTICS!):**
    Suppose `(α, G)` is an Abelian group, `A, B` are additive endomorphisms with
    `star u v = A u + B v + c`, and the diagonal endomorphism `N := A + B` satisfies `N² = 0`.
    Then:
    1. `e₀(w) := (w * w) * (w * w)` is a **constant** `e = N c + c`, independent of `w`;
    2. `e` is **idempotent**: `e * e = e`;
    3. In the shifted Abelian group `G' := G.shiftOrigin e`, `star` is **purely linear with zero
       constant term**: `star u v = G'.add (A_e u) (B_e v)` where `A_e u := star u e` and
       `B_e v := star e v` are additive endomorphisms of `G'` conjugate to `(A, B)` via
       `u ↦ u + e` (and satisfying `(A_e + B_e)² = 0`)! -/
theorem origin_e_automatic_linearity {α : Type} (G : AbGroup α) {A B : α → α}
    (hA : IsAddEndo G A) (hB : IsAddEndo G B) (c : α)
    {star : α → α → α} (hStar : ∀ u v : α, star u v = G.add (G.add (A u) (B v)) c)
    (hNilp : ∀ x : α, G.add (A (G.add (A x) (B x))) (B (G.add (A x) (B x))) = G.zero) :
    let e := G.add (G.add (A c) (B c)) c
    let G' := G.shiftOrigin e
    let A_e : α → α := fun u => star u e
    let B_e : α → α := fun v => star e v
    (∀ w : α, star (star w w) (star w w) = e) ∧
    (star e e = e) ∧
    IsAddEndo G' A_e ∧
    IsAddEndo G' B_e ∧
    (∀ u v : α, star u v = G'.add (A_e u) (B_e v)) ∧
    (∀ u : α, A_e (G.add u e) = G.add (A u) e) ∧
    (∀ v : α, B_e (G.add v e) = G.add (B v) e) := by
  let N : α → α := fun x => G.add (A x) (B x)
  have hN_endo : IsAddEndo G N := fun x y => by
    change G.add (A (G.add x y)) (B (G.add x y)) = G.add (G.add (A x) (B x)) (G.add (A y) (B y))
    rw [hA, hB, G.add_assoc (A x) (A y), ← G.add_assoc (A y) (B x),
        G.add_comm (A y) (B x), G.add_assoc (B x) (A y), ← G.add_assoc (A x) (B x)]
  have hNnilp : ∀ x : α, N (N x) = G.zero := hNilp
  let e := G.add (N c) c
  have hConst : ∀ w : α, star (star w w) (star w w) = e := fun w => by
    rw [hStar w w, hStar (G.add (N w) c) (G.add (N w) c)]
    change G.add (N (G.add (N w) c)) c = G.add (N c) c
    rw [hN_endo, hNnilp w, G.zero_add]
  have hIdemp : star e e = e := by
    rw [hStar e e]
    change G.add (N (G.add (N c) c)) c = G.add (N c) c
    rw [hN_endo, hNnilp c, G.zero_add]
  -- Conjugacy identities: `star (u + e) e = A u + e` and `star e (v + e) = B v + e`!
  have hA_conj : ∀ u : α, star (G.add u e) e = G.add (A u) e := fun u => by
    rw [hStar (G.add u e) e, hA, G.add_assoc (A u) (A e) (B e),
        G.add_assoc (A u) (G.add (A e) (B e)) c]
    have he' : G.add (G.add (A e) (B e)) c = e := by rw [← hStar e e]; exact hIdemp
    rw [he']
  have hB_conj : ∀ v : α, star e (G.add v e) = G.add (B v) e := fun v => by
    rw [hStar e (G.add v e), hB, ← G.add_assoc (A e) (B v) (B e),
        G.add_comm (A e) (B v), G.add_assoc (B v) (A e) (B e),
        G.add_assoc (B v) (G.add (A e) (B e)) c]
    have he' : G.add (G.add (A e) (B e)) c = e := by rw [← hStar e e]; exact hIdemp
    rw [he']
  have hAe_eq : ∀ u : α, star u e = G.add (A (G.sub u e)) e := fun u => by
    have h := hA_conj (G.sub u e); rw [G.sub_add_cancel] at h; exact h
  have hBe_eq : ∀ v : α, star e v = G.add (B (G.sub v e)) e := fun v => by
    have h := hB_conj (G.sub v e); rw [G.sub_add_cancel] at h; exact h
  let G' := G.shiftOrigin e
  have hAe_endo : IsAddEndo G' (fun u => star u e) := fun x y => by
    change star (G.sub (G.add x y) e) e = G.sub (G.add (star x e) (star y e)) e
    rw [hAe_eq (G.sub (G.add x y) e), hAe_eq x, hAe_eq y]
    have hsub : G.sub (G.sub (G.add x y) e) e = G.add (G.sub x e) (G.sub y e) := by
      rw [G.sub_eq (G.sub (G.add x y) e), G.sub_eq (G.add x y), G.sub_eq x, G.sub_eq y,
          G.add_assoc x y, G.add_assoc x (G.add y (G.neg e)),
          G.add_assoc y (G.neg e) (G.neg e), G.add_comm y (G.add (G.neg e) (G.neg e)),
          G.add_assoc (G.neg e) (G.neg e) y, ← G.add_assoc x (G.neg e),
          G.add_comm (G.neg e) y]
    rw [hsub, hA, G.add_assoc (A (G.sub x e)) e, ← G.add_assoc e (A (G.sub y e)) e,
        G.add_comm e (A (G.sub y e)), G.add_assoc (A (G.sub y e)) e e,
        ← G.add_assoc (A (G.sub x e)) (A (G.sub y e)),
        ← G.add_assoc (G.add (A (G.sub x e)) (A (G.sub y e))) e e, G.add_sub_cancel]
  have hBe_endo : IsAddEndo G' (fun v => star e v) := fun x y => by
    change star e (G.sub (G.add x y) e) = G.sub (G.add (star e x) (star e y)) e
    rw [hBe_eq (G.sub (G.add x y) e), hBe_eq x, hBe_eq y]
    have hsub : G.sub (G.sub (G.add x y) e) e = G.add (G.sub x e) (G.sub y e) := by
      rw [G.sub_eq (G.sub (G.add x y) e), G.sub_eq (G.add x y), G.sub_eq x, G.sub_eq y,
          G.add_assoc x y, G.add_assoc x (G.add y (G.neg e)),
          G.add_assoc y (G.neg e) (G.neg e), G.add_comm y (G.add (G.neg e) (G.neg e)),
          G.add_assoc (G.neg e) (G.neg e) y, ← G.add_assoc x (G.neg e),
          G.add_comm (G.neg e) y]
    rw [hsub, hB, G.add_assoc (B (G.sub x e)) e, ← G.add_assoc e (B (G.sub y e)) e,
        G.add_comm e (B (G.sub y e)), G.add_assoc (B (G.sub y e)) e e,
        ← G.add_assoc (B (G.sub x e)) (B (G.sub y e)),
        ← G.add_assoc (G.add (B (G.sub x e)) (B (G.sub y e))) e e, G.add_sub_cancel]
  have hLin : ∀ u v : α, star u v = G'.add (star u e) (star e v) := fun u v => by
    change star u v = G.sub (G.add (star u e) (star e v)) e
    rw [hAe_eq u, hBe_eq v, hA.map_sub, hB.map_sub, hStar u v]
    have he' : G.add (G.add (A e) (B e)) c = e := by rw [← hStar e e]; exact hIdemp
    have hc' : G.sub e (G.add (A e) (B e)) = c := by
      have h := congrArg (fun t => G.sub t (G.add (A e) (B e))) he'
      rw [G.add_comm (G.add (A e) (B e)) c, G.add_sub_cancel] at h
      exact h.symm
    rw [G.add_assoc (G.sub (A u) (A e)) e, ← G.add_assoc e (G.sub (B v) (B e)) e,
        G.add_comm e (G.sub (B v) (B e)), G.add_assoc (G.sub (B v) (B e)) e e,
        ← G.add_assoc (G.sub (A u) (A e)) (G.sub (B v) (B e)),
        ← G.add_assoc (G.add (G.sub (A u) (A e)) (G.sub (B v) (B e))) e e, G.add_sub_cancel]
    rw [G.sub_eq (A u) (A e), G.sub_eq (B v) (B e),
        G.add_assoc (A u) (G.neg (A e)), ← G.add_assoc (G.neg (A e)) (B v),
        G.add_comm (G.neg (A e)) (B v), G.add_assoc (B v) (G.neg (A e)),
        ← G.add_assoc (A u) (B v), ← G.neg_add_distrib,
        G.add_assoc (G.add (A u) (B v)), G.add_comm (G.neg (G.add (A e) (B e))) e,
        ← G.sub_eq e (G.add (A e) (B e)), hc']
  exact ⟨hConst, hIdemp, hAe_endo, hBe_endo, hLin, hA_conj, hB_conj⟩

/-! ### Section 3.3: Non-Commutative Clifford / Split-Quaternion Single-Axiom Theorem (`Cl₁,₁(ℤ)`) -/

/-- Build the folded defect list for `Cl₁,₁(ℤ)` (`A² = -I, B² = +I, AB + BA = 0`) plus arbitrary
    non-commutative ideal relations `extraRels ⊆ ℤ⟨A, B⟩`.
    Notice `e := (w*w)*(w*w)`, `op a b := (b*e)*(e*a)`, and ONLY 4 base defects (`dBilin`,
    `dAddR`, `dAddL`, `dAntiComm`) are needed: `A² = -I`, `B² = +I`, and `e = 0` all follow
    automatically from `op` + `origin_e_automatic_linearity` in EVERY characteristic! -/
def cl11Defect {α : Type} (extraRels : List NCPoly) (star : α → α → α) (w : α) : Defect α :=
  let e := star (star w w) (star w w)
  let R : α → α := fun u => star u e
  let L : α → α := fun u => star e u
  let op : α → α → α := fun a b => star (R b) (L a)
  let z₀ := op w w
  let dBilin : Defect α :=
    { ι := α × α
      P := fun ab => op (star ab.1 ab.2) (op (R ab.1) (op z₀ (L ab.2)))
      Q := fun _  => op (star e e) (op (R e) (op z₀ (L e)))
      s := (e, e), hs := rfl }
  let dAddR : Defect α :=
    { ι := α × α
      P := fun ab => op (R (op ab.1 ab.2)) (R ab.1)
      Q := fun ab => op (R (op ab.2 ab.2)) (R ab.2)
      s := (w, w), hs := rfl }
  let dAddL : Defect α :=
    { ι := α × α
      P := fun ab => op (L (op ab.1 ab.2)) (L ab.1)
      Q := fun ab => op (L (op ab.2 ab.2)) (L ab.2)
      s := (w, w), hs := rfl }
  let dAntiComm : Defect α :=
    { ι := α
      P := fun a => op (R (L a)) (op z₀ (L (R a)))
      Q := fun _ => op (R (L z₀)) (op z₀ (L (R z₀)))
      s := z₀, hs := rfl }
  let dExtras : List (Defect α) := extraRels.map fun p =>
    { ι := α
      P := fun a => magmaEvalNCPoly op z₀ R L p a
      Q := fun _ => magmaEvalNCPoly op z₀ R L p z₀
      s := z₀, hs := rfl }
  foldDefects op w ([dBilin, dAddR, dAddL, dAntiComm] ++ dExtras)

/-- **THE NON-COMMUTATIVE CLIFFORD `Cl₁,₁` SINGLE PURE-MAGMA IDENTITY:**
    One single universal pure-magma equation characterizing all left `Cl₁,₁(ℤ)`-modules
    (and arbitrary non-commutative quotients `Cl₁,₁(ℤ)/I`, including `M₂(𝔽_p)`!). -/
def Cl11SingleAxiom (extraRels : List NCPoly) {α : Type} (star : α → α → α) : Prop :=
  ∀ w : α,
    let e := star (star w w) (star w w)
    let op : α → α → α := fun a b => star (star b e) (star e a)
    let D := cl11Defect extraRels star w
    MasterAbelianFusionLaw op D.P D.Q

/-- Helper: extract an `IsAddEndo` from the pure-subtraction additivity defect
    `∀ a b, F(a - b) - F(a) = F(0) - F(b)`. -/
private theorem isAddEndo_of_sub_defect {α : Type} (G : AbGroup α) (F : α → α)
    (hF : ∀ a b : α, G.sub (F (G.sub a b)) (F a) = G.sub (F (G.sub b b)) (F b)) :
    IsAddEndo G (fun u => G.sub (F u) (F G.zero)) := by
  let T : α → α := fun u => G.sub (F u) (F G.zero)
  have hT_sub : ∀ a b : α, T (G.sub a b) = G.sub (T a) (T b) := fun a b => by
    have h1 := hF a b
    rw [G.sub_self b] at h1
    have h2 : G.sub (F (G.sub a b)) (F G.zero) = G.sub (F a) (F b) :=
      (G.sub_eq_sub_iff _ _ _ _).mp h1
    have h3 : G.sub (T a) (T b) = G.sub (F a) (F b) := by
      change G.sub (G.sub (F a) (F G.zero)) (G.sub (F b) (F G.zero)) = G.sub (F a) (F b)
      rw [G.sub_sub_sub, G.sub_eq, G.neg_add_distrib,
          G.add_assoc (F a) (F G.zero), G.add_comm (F G.zero) (G.add (G.neg (F G.zero)) (G.neg (F b))),
          G.add_assoc (G.neg (F G.zero)) (G.neg (F b)) (F G.zero), G.add_comm (G.neg (F b)) (F G.zero),
          ← G.add_assoc (G.neg (F G.zero)) (F G.zero) (G.neg (F b)), G.neg_add, G.zero_add, ← G.sub_eq]
    exact h2.trans h3.symm
  have hT0 : T G.zero = G.zero := G.sub_self (F G.zero)
  have hTneg : ∀ b : α, T (G.neg b) = G.neg (T b) := fun b => by
    rw [← G.zero_sub b, hT_sub, hT0, G.zero_sub]
  intro a b
  change T (G.add a b) = G.add (T a) (T b)
  rw [← G.sub_neg a b, hT_sub, hTneg, G.sub_neg]

/-- **THEOREM 3.3 — NON-COMMUTATIVE CLIFFORD `Cl₁,₁(ℤ)` SINGLE-AXIOM REALIZATION:**
    For any nonempty magma `(α, star)` (witness `w₀ : α`) and any finite list of non-commutative
    polynomial relations `extraRels : List NCPoly`, the single pure-magma identity
    `Cl11SingleAxiom extraRels star` holds **if and only if** there exist an Abelian group
    `G : AbGroup α` and additive endomorphisms `A, B : α → α` such that:
    1. `∀ a b, star a b = G.add (A a) (B b)` (zero constant term!),
    2. `∀ x, A (A x) = G.neg x` (`A² = -I`),
    3. `∀ x, B (B x) = x` (`B² = +I`),
    4. `∀ x, G.add (A (B x)) (B (A x)) = G.zero` (`AB + BA = 0`),
    5. `∀ p ∈ extraRels, ∀ x, evalNCPoly G A B p x = G.zero`. -/
theorem clifford_cl11_single_axiom_realization {α : Type} (w₀ : α)
    (extraRels : List NCPoly) (star : α → α → α) :
    Cl11SingleAxiom extraRels star ↔
    ∃ (G : AbGroup α) (A B : α → α),
      IsAddEndo G A ∧ IsAddEndo G B ∧
      (∀ a b : α, star a b = G.add (A a) (B b)) ∧
      (∀ x : α, A (A x) = G.neg x) ∧
      (∀ x : α, B (B x) = x) ∧
      (∀ x : α, G.add (A (B x)) (B (A x)) = G.zero) ∧
      (∀ p ∈ extraRels, ∀ x : α, evalNCPoly G A B p x = G.zero) := by
  constructor
  · intro hAx
    let e := star (star w₀ w₀) (star w₀ w₀)
    let R : α → α := fun u => star u e
    let L : α → α := fun u => star e u
    let op : α → α → α := fun a b => star (R b) (L a)
    let D := cl11Defect extraRels star w₀
    have ⟨hT, hDef⟩ := (master_abelian_fusion op D.P D.Q D.s D.hs).mp (hAx w₀)
    let G := tarskiToAbGroup op w₀ hT
    let z₀ : α := op w₀ w₀
    have hz0 : z₀ = G.zero := rfl
    have hAll := (foldDefects_iff G w₀ _).mp hDef
    -- Extract the 4 base defects
    have hBilin : ∀ a b : α, G.sub (star a b) (G.add (R a) (L b)) = G.sub (star e e) (G.add (R e) (L e)) := by
      have hm := hAll _ (List.Mem.head _)
      intro a b
      have h := hm (a, b)
      change G.sub (star a b) (G.sub (R a) (G.sub G.zero (L b))) =
             G.sub (star e e) (G.sub (R e) (G.sub G.zero (L e))) at h
      rw [G.zero_sub, G.sub_neg, G.zero_sub, G.sub_neg] at h
      exact h
    have hAddR : ∀ a b : α, G.sub (R (G.sub a b)) (R a) = G.sub (R (G.sub b b)) (R b) := by
      have hm := hAll _ (List.Mem.tail _ (List.Mem.head _))
      intro a b; exact hm (a, b)
    have hAddL : ∀ a b : α, G.sub (L (G.sub a b)) (L a) = G.sub (L (G.sub b b)) (L b) := by
      have hm := hAll _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
      intro a b; exact hm (a, b)
    have hAntiRaw : ∀ a : α, G.add (R (L a)) (L (R a)) = G.add (R (L G.zero)) (L (R G.zero)) := by
      have hm := hAll _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))
      intro a
      have h := hm a
      change G.sub (R (L a)) (G.sub G.zero (L (R a))) =
             G.sub (R (L G.zero)) (G.sub G.zero (L (R G.zero))) at h
      rw [G.zero_sub, G.sub_neg, G.zero_sub, G.sub_neg] at h
      exact h
    -- Construct additive linear parts `A₀, B₀`
    let A₀ : α → α := fun u => G.sub (R u) (R G.zero)
    let B₀ : α → α := fun u => G.sub (L u) (L G.zero)
    have hA₀ : IsAddEndo G A₀ := isAddEndo_of_sub_defect G R hAddR
    have hB₀ : IsAddEndo G B₀ := isAddEndo_of_sub_defect G L hAddL
    have hR_eq : ∀ u : α, R u = G.add (A₀ u) (R G.zero) := fun u => (G.sub_add_cancel (R u) (R G.zero)).symm
    have hL_eq : ∀ u : α, L u = G.add (B₀ u) (L G.zero) := fun u => (G.sub_add_cancel (L u) (L G.zero)).symm
    -- Affine split: `star a b = A₀ a + B₀ b + c`
    let k := G.sub (star e e) (G.add (R e) (L e))
    let c := G.add (G.add (R G.zero) (L G.zero)) k
    have hStarAff : ∀ a b : α, star a b = G.add (G.add (A₀ a) (B₀ b)) c := fun a b => by
      have h1 := congrArg (fun t => G.add t (G.add (R a) (L b))) (hBilin a b)
      rw [G.sub_add_cancel, G.add_comm k] at h1
      rw [h1, hR_eq a, hL_eq b]
      rw [G.add_assoc (A₀ a) (R G.zero), ← G.add_assoc (R G.zero) (B₀ b),
          G.add_comm (R G.zero) (B₀ b), G.add_assoc (B₀ b) (R G.zero),
          ← G.add_assoc (A₀ a) (B₀ b), G.add_assoc (G.add (A₀ a) (B₀ b))]
    -- **FREE EXTRACTION OF `A₀² = -I` AND `B₀² = +I` FROM `op a b = star (R b) (L a)`!**
    have hop_exp : ∀ a b : α,
        G.sub a b = G.add (G.add (A₀ (A₀ b)) (B₀ (B₀ a)))
                          (G.add (G.add (A₀ (R G.zero)) (B₀ (L G.zero))) c) := fun a b => by
      change op a b = _
      change star (R b) (L a) = _
      rw [hStarAff (R b) (L a), hR_eq b, hL_eq a, hA₀, hB₀]
      rw [G.add_assoc (A₀ (A₀ b)) (A₀ (R G.zero)), ← G.add_assoc (A₀ (R G.zero)) (B₀ (B₀ a)),
          G.add_comm (A₀ (R G.zero)) (B₀ (B₀ a)), G.add_assoc (B₀ (B₀ a)) (A₀ (R G.zero)),
          ← G.add_assoc (A₀ (A₀ b)) (B₀ (B₀ a)), G.add_assoc (G.add (A₀ (A₀ b)) (B₀ (B₀ a)))]
    have hc_op0 : G.add (G.add (A₀ (R G.zero)) (B₀ (L G.zero))) c = G.zero := by
      have h := hop_exp G.zero G.zero
      rw [G.sub_self, hA₀.map_zero, hA₀.map_zero, hB₀.map_zero, hB₀.map_zero,
          G.add_zero, G.zero_add] at h
      exact h.symm
    have hB2 : ∀ x : α, B₀ (B₀ x) = x := fun x => by
      have h := hop_exp x G.zero
      rw [G.sub_zero, hA₀.map_zero, hA₀.map_zero, G.zero_add, hc_op0, G.add_zero] at h
      exact h.symm
    have hA2 : ∀ x : α, A₀ (A₀ x) = G.neg x := fun x => by
      have h := hop_exp G.zero x
      rw [G.zero_sub, hB₀.map_zero, hB₀.map_zero, G.add_zero, hc_op0, G.add_zero] at h
      exact h.symm
    -- Extract anticommutation `A₀(B₀ x) + B₀(A₀ x) = 0` from `hAntiRaw`
    have hAnti : ∀ x : α, G.add (A₀ (B₀ x)) (B₀ (A₀ x)) = G.zero := fun x => by
      have h := hAntiRaw x
      have hRL : R (L x) = G.add (A₀ (B₀ x)) (R (L G.zero)) := by
        rw [hR_eq (L x), hL_eq x, hA₀, G.add_assoc (A₀ (B₀ x)), ← hR_eq (L G.zero)]
      have hLR : L (R x) = G.add (B₀ (A₀ x)) (L (R G.zero)) := by
        rw [hL_eq (R x), hR_eq x, hB₀, G.add_assoc (B₀ (A₀ x)), ← hL_eq (R G.zero)]
      rw [hRL, hLR] at h
      rw [G.add_assoc (A₀ (B₀ x)) (R (L G.zero)), ← G.add_assoc (R (L G.zero)) (B₀ (A₀ x)),
          G.add_comm (R (L G.zero)) (B₀ (A₀ x)), G.add_assoc (B₀ (A₀ x)) (R (L G.zero)),
          ← G.add_assoc (A₀ (B₀ x)) (B₀ (A₀ x))] at h
      have h' : G.add (G.add (A₀ (B₀ x)) (B₀ (A₀ x))) (G.add (R (L G.zero)) (L (R G.zero))) =
                G.add G.zero (G.add (R (L G.zero)) (L (R G.zero))) := by
        rw [G.zero_add]; exact h
      exact G.add_right_cancel h'
    -- **NILPOTENT DIAGONAL `(A₀ + B₀)² = 0` + 3-LINE AUTOMATIC COLLAPSE `e = G.zero`!**
    have hNilp : ∀ x : α, G.add (A₀ (G.add (A₀ x) (B₀ x))) (B₀ (G.add (A₀ x) (B₀ x))) = G.zero := fun x => by
      rw [hA₀, hB₀, hA2 x, hB2 x]
      rw [G.add_assoc (G.neg x) (A₀ (B₀ x)), ← G.add_assoc (A₀ (B₀ x)) (B₀ (A₀ x)),
          hAnti x, G.zero_add, G.neg_add]
    have ⟨hConst_e, hIdemp_e, _, _, _, _, _⟩ :=
      origin_e_automatic_linearity G hA₀ hB₀ c hStarAff hNilp
    have he_idemp : star e e = e := by
      have h := hConst_e w₀
      change e = G.add (G.add (A₀ c) (B₀ c)) c at h
      rw [h]; exact hIdemp_e
    have he_zero : e = G.zero := by
      have h1 : op e e = G.zero := G.sub_self e
      have h2 : op e e = e := by
        change star (star e e) (star e e) = e
        rw [he_idemp, he_idemp]
      rw [h2] at h1; exact h1
    -- Since `e = G.zero` and `star e e = e`, we immediately get `R 0 = 0`, `L 0 = 0`, `c = 0`!
    have hR0 : R G.zero = G.zero := by change star G.zero e = G.zero; rw [← he_zero, he_idemp]
    have hL0 : L G.zero = G.zero := by change star e G.zero = G.zero; rw [← he_zero, he_idemp]
    have hRe_eq : ∀ u : α, R u = A₀ u := fun u => by rw [hR_eq u, hR0, G.add_zero]
    have hLe_eq : ∀ u : α, L u = B₀ u := fun u => by rw [hL_eq u, hL0, G.add_zero]
    have hc_zero : c = G.zero := by
      have h := hc_op0
      rw [hR0, hL0, hA₀.map_zero, hB₀.map_zero, G.add_zero, G.zero_add] at h
      exact h
    have hStar : ∀ a b : α, star a b = G.add (A₀ a) (B₀ b) := fun a b => by
      rw [hStarAff a b, hc_zero, G.add_zero]
    -- Extract all extra non-commutative polynomial relations
    have hExtras : ∀ p ∈ extraRels, ∀ x : α, evalNCPoly G A₀ B₀ p x = G.zero := by
      intro p hp x
      let dBilin : Defect α :=
        { ι := α × α
          P := fun ab => op (star ab.1 ab.2) (op (R ab.1) (op z₀ (L ab.2)))
          Q := fun _  => op (star e e) (op (R e) (op z₀ (L e)))
          s := (e, e), hs := rfl }
      let dAddR : Defect α :=
        { ι := α × α
          P := fun ab => op (R (op ab.1 ab.2)) (R ab.1)
          Q := fun ab => op (R (op ab.2 ab.2)) (R ab.2)
          s := (w₀, w₀), hs := rfl }
      let dAddL : Defect α :=
        { ι := α × α
          P := fun ab => op (L (op ab.1 ab.2)) (L ab.1)
          Q := fun ab => op (L (op ab.2 ab.2)) (L ab.2)
          s := (w₀, w₀), hs := rfl }
      let dAntiComm : Defect α :=
        { ι := α
          P := fun a => op (R (L a)) (op z₀ (L (R a)))
          Q := fun _ => op (R (L z₀)) (op z₀ (L (R z₀)))
          s := z₀, hs := rfl }
      let mkExtra : NCPoly → Defect α := fun q =>
        { ι := α
          P := fun a => magmaEvalNCPoly op z₀ R L q a
          Q := fun _ => magmaEvalNCPoly op z₀ R L q z₀
          s := z₀, hs := rfl }
      have hmem : mkExtra p ∈ ([dBilin, dAddR, dAddL, dAntiComm] ++ extraRels.map mkExtra) :=
        List.mem_append_right _ (list_mem_map_of_mem mkExtra hp)
      have hm := hAll _ hmem x
      change magmaEvalNCPoly G.sub G.zero R L p x = magmaEvalNCPoly G.sub G.zero R L p G.zero at hm
      rw [magmaEvalNCPoly_eq_evalNCPoly G (fun _ _ => rfl) rfl hRe_eq hLe_eq p x,
          magmaEvalNCPoly_eq_evalNCPoly G (fun _ _ => rfl) rfl hRe_eq hLe_eq p G.zero,
          evalNCPoly_zero_arg G hA₀ hB₀ p] at hm
      exact hm
    exact ⟨G, A₀, B₀, hA₀, hB₀, hStar, hA2, hB2, hAnti, hExtras⟩
  · -- Converse: every left `Cl₁,₁(ℤ)`-module satisfying `extraRels` satisfies `Cl11SingleAxiom`!
    rintro ⟨G, A, B, hA, hB, hStar, hA2, hB2, hAnti, hExtras⟩
    intro w
    let e := star (star w w) (star w w)
    let R : α → α := fun u => star u e
    let L : α → α := fun u => star e u
    let op : α → α → α := fun a b => star (R b) (L a)
    have he : e = G.zero := by
      change star (star w w) (star w w) = G.zero
      rw [hStar w w, hStar (G.add (A w) (B w)) (G.add (A w) (B w)), hA, hB, hA2 w, hB2 w]
      rw [G.add_assoc (G.neg w) (A (B w)), ← G.add_assoc (A (B w)) (B (A w)),
          hAnti w, G.zero_add, G.neg_add]
    have hRe : ∀ u : α, R u = A u := fun u => by
      change star u e = A u; rw [he, hStar u G.zero, hB.map_zero, G.add_zero]
    have hLe : ∀ u : α, L u = B u := fun u => by
      change star e u = B u; rw [he, hStar G.zero u, hA.map_zero, G.zero_add]
    have hSub : ∀ a b : α, op a b = G.sub a b := fun a b => by
      change star (R b) (L a) = G.sub a b
      rw [hRe b, hLe a, hStar (A b) (B a), hA2 b, hB2 a, G.add_comm (G.neg b) a, ← G.sub_eq]
    let D := cl11Defect extraRels star w
    change MasterAbelianFusionLaw op D.P D.Q
    apply (master_abelian_fusion op D.P D.Q D.s D.hs).mpr
    have hT : TarskiLaw op := tarskiLaw_congr (fun a b => (hSub a b).symm) (abGroup_to_tarski G)
    refine ⟨hT, ?_⟩
    let G' := tarskiToAbGroup op w hT
    apply (foldDefects_iff G' w _).mpr
    intro X hmem
    have hz0 : op w w = G.zero := by rw [hSub, G.sub_self]
    cases hmem with
    | head =>
      rintro ⟨a, b⟩
      change op (star a b) (op (R a) (op (op w w) (L b))) =
             op (star e e) (op (R e) (op (op w w) (L e)))
      rw [hz0, hSub, hSub, hSub, hSub, hSub, hSub, G.zero_sub, G.sub_neg, G.zero_sub, G.sub_neg,
          hRe a, hLe b, hRe e, hLe e, hStar a b, hStar e e, G.sub_self, G.sub_self]
    | tail _ hm1 =>
      cases hm1 with
      | head =>
        rintro ⟨a, b⟩
        change op (R (op a b)) (R a) = op (R (op b b)) (R b)
        rw [hSub, hSub, hSub, hSub, hRe, hRe, hRe, hRe, G.sub_self, hA.map_sub, hA.map_zero,
            G.sub_eq (G.sub (A a) (A b)) (A a), G.sub_eq (A a) (A b),
            G.add_comm (A a) (G.neg (A b)), G.add_assoc, G.add_neg, G.add_zero, G.zero_sub]
      | tail _ hm2 =>
        cases hm2 with
        | head =>
          rintro ⟨a, b⟩
          change op (L (op a b)) (L a) = op (L (op b b)) (L b)
          rw [hSub, hSub, hSub, hSub, hLe, hLe, hLe, hLe, G.sub_self, hB.map_sub, hB.map_zero,
              G.sub_eq (G.sub (B a) (B b)) (B a), G.sub_eq (B a) (B b),
              G.add_comm (B a) (G.neg (B b)), G.add_assoc, G.add_neg, G.add_zero, G.zero_sub]
        | tail _ hm3 =>
          cases hm3 with
          | head =>
            intro a
            change op (R (L a)) (op (op w w) (L (R a))) =
                   op (R (L (op w w))) (op (op w w) (L (R (op w w))))
            rw [hz0, hSub, hSub, hSub, hSub, G.zero_sub, G.sub_neg, G.zero_sub, G.sub_neg,
                hRe, hLe, hRe, hLe, hRe, hLe, hRe, hLe,
                hAnti a, hAnti G.zero]
          | tail _ hm4 =>
            have ⟨p, hp, hX⟩ := list_mem_of_mem_map _ hm4
            subst hX
            intro a
            change magmaEvalNCPoly op (op w w) R L p a = magmaEvalNCPoly op (op w w) R L p (op w w)
            rw [magmaEvalNCPoly_eq_evalNCPoly G hSub hz0 hRe hLe p a,
                magmaEvalNCPoly_eq_evalNCPoly G hSub hz0 hRe hLe p (op w w),
                hz0, hExtras p hp a, evalNCPoly_zero_arg G hA hB p]

/-! ### Section 3.4: Concrete Non-Commutative, Non-Medial Witnesses (`Cl₁,₁(ℤ)` in Char 0 & `M₂(𝔽_p)` for Every Odd Prime `p`) -/

def cl11Z_A (v : Int × Int) : Int × Int := (-v.2, v.1)
def cl11Z_B (v : Int × Int) : Int × Int := (-v.2, -v.1)
def cl11Z_star (u v : Int × Int) : Int × Int := abZ2.add (cl11Z_A u) (cl11Z_B v)

/-- **THEOREM 3.4 (Characteristic-0 Infinite Non-Commutative, Non-Medial `Cl₁,₁(ℤ)` Witness):**
    `(ℤ², cl11Z_star)` satisfies `Cl11SingleAxiom []`, has non-commuting operators `AB ≠ BA`,
    is **non-medial**, and has **characteristic 0**! -/
theorem cl11_char0_noncomm_nonmedial :
    Cl11SingleAxiom [] cl11Z_star ∧
    (cl11Z_A (cl11Z_B (1, 0)) ≠ cl11Z_B (cl11Z_A (1, 0))) ∧
    ¬ IsMedial cl11Z_star ∧
    (∀ n : Nat, 0 < n → nsmul abZ2 n (1, 0) ≠ (0, 0)) := by
  have hA : IsAddEndo abZ2 cl11Z_A := fun ⟨a1, a2⟩ ⟨b1, b2⟩ =>
    Prod.ext (Int.neg_add) rfl
  have hB : IsAddEndo abZ2 cl11Z_B := fun ⟨a1, a2⟩ ⟨b1, b2⟩ =>
    Prod.ext (Int.neg_add) (Int.neg_add)
  refine ⟨?_, by decide, ?_, golden_char0_infinite_order.2.2⟩
  · apply (clifford_cl11_single_axiom_realization (0, 0) [] cl11Z_star).mpr
    refine ⟨abZ2, cl11Z_A, cl11Z_B, hA, hB, fun _ _ => rfl, ?_, ?_, ?_, fun _ hm => nomatch hm⟩
    · rintro ⟨x, y⟩; exact Prod.ext rfl rfl
    · rintro ⟨x, y⟩; exact Prod.ext (Int.neg_neg x) (Int.neg_neg y)
    · rintro ⟨x, y⟩; exact Prod.ext (by dsimp only [abZ2, cl11Z_A, cl11Z_B]; rw [Int.neg_neg, Int.add_right_neg])
                                    (by dsimp only [abZ2, cl11Z_A, cl11Z_B]; rw [Int.neg_neg, Int.add_left_neg])
  · intro hmed
    have h := hmed (0, 0) (1, 0) (0, 0) (0, 0)
    exact (by decide : cl11Z_star (cl11Z_star (0, 0) (1, 0)) (cl11Z_star (0, 0) (0, 0)) ≠
                       cl11Z_star (cl11Z_star (0, 0) (0, 0)) (cl11Z_star (1, 0) (0, 0))) h

/-- Primality predicate on `Nat` (standalone, zero Mathlib). -/
def IsPrime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

/-- Odd prime predicate (`p` prime and `p % 2 = 1`, i.e., `p ≥ 3`). -/
def OddPrime (p : Nat) : Prop :=
  IsPrime p ∧ p % 2 = 1

/-- Characteristic-`p` non-commutative relation `p · I = 0`. -/
def charPPoly (p : Nat) : NCPoly := [(Int.ofNat p, [])]

/-- Standalone additive group `ℤ/pℤ` on `Fin p` (zero `omega`!). -/
def abFin (p : Nat) (hp : 0 < p) : AbGroup (Fin p) where
  zero := ⟨0, hp⟩
  add u v := ⟨(u.1 + v.1) % p, Nat.mod_lt _ hp⟩
  neg u   := ⟨(p - u.1) % p, Nat.mod_lt _ hp⟩
  sub u v := ⟨(u.1 + (p - v.1) % p) % p, Nat.mod_lt _ hp⟩
  add_assoc a b c := Fin.ext (by
    dsimp only
    rw [Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc])
  add_comm a b := Fin.ext (by dsimp only; rw [Nat.add_comm])
  add_zero a := Fin.ext (by dsimp only; rw [Nat.add_zero, Nat.mod_eq_of_lt a.2])
  zero_add a := Fin.ext (by dsimp only; rw [Nat.zero_add, Nat.mod_eq_of_lt a.2])
  add_neg a := Fin.ext (by
    dsimp only
    rw [Nat.add_mod_mod, Nat.add_sub_of_le (Nat.le_of_lt a.2), Nat.mod_self])
  sub_eq _ _ := rfl

private theorem nsmul_abFin (p : Nat) (hp : 0 < p) :
    ∀ (k : Nat) (x : Fin p), (nsmul (abFin p hp) k x).1 = (k * x.1) % p
  | 0,     x => by change 0 = (0 * x.1) % p; rw [Nat.zero_mul, Nat.zero_mod]
  | k + 1, x => by
    change (x.1 + (nsmul (abFin p hp) k x).1) % p = ((k + 1) * x.1) % p
    rw [nsmul_abFin p hp k x, Nat.add_mod_mod, Nat.succ_mul, Nat.add_comm]

/-- Additive group `(ℤ/pℤ)²` on `Fin p × Fin p`. -/
def abFin2 (p : Nat) (hp : 0 < p) : AbGroup (Fin p × Fin p) where
  zero := ((abFin p hp).zero, (abFin p hp).zero)
  add u v := ((abFin p hp).add u.1 v.1, (abFin p hp).add u.2 v.2)
  neg u   := ((abFin p hp).neg u.1, (abFin p hp).neg u.2)
  sub u v := ((abFin p hp).sub u.1 v.1, (abFin p hp).sub u.2 v.2)
  add_assoc a b c := Prod.ext ((abFin p hp).add_assoc a.1 b.1 c.1) ((abFin p hp).add_assoc a.2 b.2 c.2)
  add_comm a b    := Prod.ext ((abFin p hp).add_comm a.1 b.1) ((abFin p hp).add_comm a.2 b.2)
  add_zero a      := Prod.ext ((abFin p hp).add_zero a.1) ((abFin p hp).add_zero a.2)
  zero_add a      := Prod.ext ((abFin p hp).zero_add a.1) ((abFin p hp).zero_add a.2)
  add_neg a       := Prod.ext ((abFin p hp).add_neg a.1) ((abFin p hp).add_neg a.2)
  sub_eq a b      := Prod.ext ((abFin p hp).sub_eq a.1 b.1) ((abFin p hp).sub_eq a.2 b.2)

private theorem nsmul_abFin2 (p : Nat) (hp : 0 < p) :
    ∀ (k : Nat) (x : Fin p × Fin p),
      nsmul (abFin2 p hp) k x = (nsmul (abFin p hp) k x.1, nsmul (abFin p hp) k x.2)
  | 0,     _ => rfl
  | k + 1, x => by
    change (abFin2 p hp).add x (nsmul (abFin2 p hp) k x) = _
    rw [nsmul_abFin2 p hp k x]; rfl

def m2Fp_A (p : Nat) (hp : 0 < p) (v : Fin p × Fin p) : Fin p × Fin p :=
  ((abFin p hp).neg v.2, v.1)

def m2Fp_B (p : Nat) (hp : 0 < p) (v : Fin p × Fin p) : Fin p × Fin p :=
  ((abFin p hp).neg v.2, (abFin p hp).neg v.1)

def m2Fp_star (p : Nat) (hp : 0 < p) (u v : Fin p × Fin p) : Fin p × Fin p :=
  (abFin2 p hp).add (m2Fp_A p hp u) (m2Fp_B p hp v)

private theorem odd_two_mul_half_mod {p : Nat} (hp2 : 2 ≤ p) (hodd : p % 2 = 1) :
    (2 * ((p + 1) / 2)) % p = 1 := by
  have hdiv : 2 * (p / 2) + p % 2 = p := Nat.div_add_mod p 2
  rw [hodd] at hdiv
  have hp1 : p + 1 = 2 * (p / 2 + 1) := by
    calc
      p + 1 = (2 * (p / 2) + 1) + 1 := by rw [hdiv]
      _ = 2 * (p / 2) + 2 := Nat.add_assoc _ 1 1
      _ = 2 * (p / 2 + 1) := by rw [Nat.mul_add, Nat.mul_one]
  have hc : (p + 1) / 2 = p / 2 + 1 := by
    rw [hp1, Nat.mul_div_right _ (by decide : 0 < 2)]
  rw [hc, ← hp1, Nat.add_mod, Nat.mod_self, Nat.zero_add, Nat.mod_mod,
      Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (by decide : 1 < 2) hp2)]

/-- **THEOREM 3.5 (Full Matrix Algebra `M₂(𝔽_p)` Realization for EVERY Odd Prime `p`):**
    For every odd prime `p`, `(Fin p × Fin p, m2Fp_star p hp)`:
    1. Satisfies the single pure-magma identity `Cl11SingleAxiom [charPPoly p]`;
    2. Is **non-commutative** (`A ∘ B ≠ B ∘ A`) and **non-medial**;
    3. Explicitly spans **ALL of `M₂(𝔽_p)`**: with `c := (p + 1) / 2`, the four explicit
       linear combinations `E₁₁ = c(I + AB)`, `E₂₂ = c(I - AB)`, `E₁₂ = c(-A - B)`,
       `E₂₁ = c(A - B)` equal the four standard matrix units on `𝔽_p²`, so every `2 × 2`
       matrix over `𝔽_p` is realized! -/
theorem m2_Fp_realization_and_full_span (p : Nat) (hodd : OddPrime p) :
    have hp : 0 < p := Nat.lt_of_lt_of_le (by decide : 0 < 2) hodd.1.1
    let G := abFin2 p hp
    let A := m2Fp_A p hp
    let B := m2Fp_B p hp
    let c := (p + 1) / 2
    let E11 : Fin p × Fin p → Fin p × Fin p := fun v => nsmul G c (G.add v (A (B v)))
    let E22 : Fin p × Fin p → Fin p × Fin p := fun v => nsmul G c (G.sub v (A (B v)))
    let E12 : Fin p × Fin p → Fin p × Fin p := fun v => nsmul G c (G.sub (G.neg (A v)) (B v))
    let E21 : Fin p × Fin p → Fin p × Fin p := fun v => nsmul G c (G.sub (A v) (B v))
    Cl11SingleAxiom [charPPoly p] (m2Fp_star p hp) ∧
    (∃ v : Fin p × Fin p, A (B v) ≠ B (A v)) ∧
    ¬ IsMedial (m2Fp_star p hp) ∧
    (∀ x y : Fin p,
      E11 (x, y) = (x, ⟨0, hp⟩) ∧
      E22 (x, y) = (⟨0, hp⟩, y) ∧
      E12 (x, y) = (y, ⟨0, hp⟩) ∧
      E21 (x, y) = (⟨0, hp⟩, x)) ∧
    (∀ m11 m12 m21 m22 : Nat, ∀ x y : Fin p,
      G.add (G.add (nsmul G m11 (E11 (x, y))) (nsmul G m12 (E12 (x, y))))
            (G.add (nsmul G m21 (E21 (x, y))) (nsmul G m22 (E22 (x, y)))) =
      (⟨(m11 * x.1 + m12 * y.1) % p, Nat.mod_lt _ hp⟩,
       ⟨(m21 * x.1 + m22 * y.1) % p, Nat.mod_lt _ hp⟩)) := by
  have hp : 0 < p := Nat.lt_of_lt_of_le (by decide : 0 < 2) hodd.1.1
  have hp3 : 3 ≤ p := by
    cases h2 : p with
    | zero => rw [h2] at hp; exact False.elim (Nat.not_lt_zero _ hp)
    | succ k =>
      cases k with
      | zero => have hle := hodd.1.1; rw [h2] at hle; exact False.elim ((by decide : ¬ (2 ≤ 1)) hle)
      | succ m =>
        cases m with
        | zero => have ho := hodd.2; rw [h2] at ho; exact False.elim ((by decide : ¬ (2 % 2 = 1)) ho)
        | succ r => exact Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le r)))
  let G := abFin2 p hp
  let Fp := abFin p hp
  let A := m2Fp_A p hp
  let B := m2Fp_B p hp
  have hA : IsAddEndo G A := fun u v => Prod.ext (Fp.neg_add_distrib u.2 v.2) rfl
  have hB : IsAddEndo G B := fun u v => Prod.ext (Fp.neg_add_distrib u.2 v.2) (Fp.neg_add_distrib u.1 v.1)
  have hA2 : ∀ v, A (A v) = G.neg v := fun _ => rfl
  have hB2 : ∀ v, B (B v) = v := fun ⟨x, y⟩ => Prod.ext (Fp.neg_neg x) (Fp.neg_neg y)
  have hAnti : ∀ v, G.add (A (B v)) (B (A v)) = G.zero := fun ⟨x, y⟩ =>
    Prod.ext (by dsimp only [G, A, B, abFin2, m2Fp_A, m2Fp_B]; rw [Fp.neg_neg, Fp.add_neg])
             (by dsimp only [G, A, B, abFin2, m2Fp_A, m2Fp_B]; rw [Fp.neg_neg, Fp.neg_add])
  have hCharP : ∀ v, evalNCPoly G A B (charPPoly p) v = G.zero := fun ⟨x, y⟩ => by
    change G.add (nsmul G p (x, y)) G.zero = G.zero
    rw [G.add_zero, nsmul_abFin2]
    refine Prod.ext (Fin.ext ?_) (Fin.ext ?_)
    · rw [nsmul_abFin]; exact Nat.mul_mod_right p x.1
    · rw [nsmul_abFin]; exact Nat.mul_mod_right p y.1
  have hAx : Cl11SingleAxiom [charPPoly p] (m2Fp_star p hp) := by
    apply (clifford_cl11_single_axiom_realization G.zero [charPPoly p] (m2Fp_star p hp)).mpr
    refine ⟨G, A, B, hA, hB, fun _ _ => rfl, hA2, hB2, hAnti, ?_⟩
    intro q hq v
    cases hq with
    | head => exact hCharP v
    | tail _ hm => cases hm
  let one : Fin p := ⟨1, Nat.lt_of_lt_of_le (by decide : 1 < 3) hp3⟩
  let z0 : Fin p := ⟨0, hp⟩
  have h1_ne_neg1 : one ≠ Fp.neg one := by
    intro heq
    have hv := congrArg Fin.val heq
    change 1 = (p - 1) % p at hv
    have hlt : p - 1 < p := Nat.sub_lt hp (by decide)
    rw [Nat.mod_eq_of_lt hlt] at hv
    have hp2 : p = 2 := by
      have := Nat.sub_add_cancel (Nat.le_of_lt (Nat.lt_of_lt_of_le (by decide : 1 < 3) hp3))
      rw [← hv] at this; exact this.symm
    rw [hp2] at hp3
    exact (by decide : ¬ (3 ≤ 2)) hp3
  have hAB_10 : A (B (one, z0)) = (one, z0) :=
    Prod.ext (Fp.neg_neg one) (Fin.ext (by change (p - 0) % p = 0; rw [Nat.sub_zero, Nat.mod_self]))
  have hBA_10 : B (A (one, z0)) = (Fp.neg one, z0) :=
    Prod.ext (by change Fp.neg one = Fp.neg one; rfl)
             (Fin.ext (by change (p - (p - 0) % p) % p = 0; rw [Nat.sub_zero, Nat.mod_self, Nat.sub_zero, Nat.mod_self]))
  have hNonComm : ∃ v : Fin p × Fin p, A (B v) ≠ B (A v) :=
    ⟨(one, z0), fun h => h1_ne_neg1 (congrArg Prod.fst (hAB_10.symm.trans (h.trans hBA_10)))⟩
  have hNonMed : ¬ IsMedial (m2Fp_star p hp) := by
    intro hmed
    have h := hmed (z0, z0) (one, z0) (z0, z0) (z0, z0)
    have hlhs : m2Fp_star p hp (m2Fp_star p hp (z0, z0) (one, z0)) (m2Fp_star p hp (z0, z0) (z0, z0)) =
                A (B (one, z0)) := by
      change G.add (A (G.add (A G.zero) (B (one, z0)))) (B (G.add (A G.zero) (B G.zero))) = A (B (one, z0))
      rw [hA.map_zero, hB.map_zero, G.zero_add, G.add_zero, hB.map_zero, G.add_zero]
    have hrhs : m2Fp_star p hp (m2Fp_star p hp (z0, z0) (z0, z0)) (m2Fp_star p hp (one, z0) (z0, z0)) =
                B (A (one, z0)) := by
      change G.add (A (G.add (A G.zero) (B G.zero))) (B (G.add (A (one, z0)) (B G.zero))) = B (A (one, z0))
      rw [hA.map_zero, hB.map_zero, G.add_zero, hA.map_zero, G.add_zero, G.zero_add]
    rw [hlhs, hrhs, hAB_10, hBA_10] at h
    exact h1_ne_neg1 (congrArg Prod.fst h)
  -- Explicit 4 matrix units `E11, E22, E12, E21` via `c = (p + 1) / 2`!
  let c := (p + 1) / 2
  have h2c : (2 * c) % p = 1 := odd_two_mul_half_mod hodd.1.1 hodd.2
  have hc_double : ∀ u : Fin p, nsmul Fp c (Fp.add u u) = u := fun u => Fin.ext (by
    rw [nsmul_abFin]
    change (c * ((u.1 + u.1) % p)) % p = u.1
    rw [Nat.mul_mod_mod, ← Nat.two_mul, ← Nat.mul_assoc, Nat.mul_comm c 2,
        Nat.mul_mod, h2c, Nat.one_mul, Nat.mod_mod, Nat.mod_eq_of_lt u.2])
  have hUnits : ∀ x y : Fin p,
      nsmul G c (G.add (x, y) (A (B (x, y)))) = (x, ⟨0, hp⟩) ∧
      nsmul G c (G.sub (x, y) (A (B (x, y)))) = (⟨0, hp⟩, y) ∧
      nsmul G c (G.sub (G.neg (A (x, y))) (B (x, y))) = (y, ⟨0, hp⟩) ∧
      nsmul G c (G.sub (A (x, y)) (B (x, y))) = (⟨0, hp⟩, x) := by
    intro x y
    have hABxy : A (B (x, y)) = (x, Fp.neg y) := Prod.ext (Fp.neg_neg x) rfl
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hABxy, nsmul_abFin2]
      exact Prod.ext (hc_double x) (by dsimp only [G, abFin2]; rw [Fp.add_neg, nsmul_zero]; rfl)
    · rw [hABxy, nsmul_abFin2]
      exact Prod.ext (by dsimp only [G, abFin2]; rw [Fp.sub_self, nsmul_zero]; rfl)
                     (by dsimp only [G, abFin2]; rw [Fp.sub_neg]; exact hc_double y)
    · rw [nsmul_abFin2]
      refine Prod.ext ?_ ?_
      · dsimp only [G, A, B, abFin2, m2Fp_A, m2Fp_B]
        rw [Fp.neg_neg, Fp.sub_neg]; exact hc_double y
      · dsimp only [G, A, B, abFin2, m2Fp_A, m2Fp_B]
        rw [Fp.sub_self, nsmul_zero]; rfl
    · rw [nsmul_abFin2]
      refine Prod.ext ?_ ?_
      · dsimp only [G, A, B, abFin2, m2Fp_A, m2Fp_B]
        rw [Fp.sub_self, nsmul_zero]; rfl
      · dsimp only [G, A, B, abFin2, m2Fp_A, m2Fp_B]
        rw [Fp.sub_neg]; exact hc_double x
  have hSpan : ∀ m11 m12 m21 m22 : Nat, ∀ x y : Fin p,
      G.add (G.add (nsmul G m11 (nsmul G c (G.add (x, y) (A (B (x, y))))))
                   (nsmul G m12 (nsmul G c (G.sub (G.neg (A (x, y))) (B (x, y))))))
            (G.add (nsmul G m21 (nsmul G c (G.sub (A (x, y)) (B (x, y)))))
                   (nsmul G m22 (nsmul G c (G.sub (x, y) (A (B (x, y))))))) =
      (⟨(m11 * x.1 + m12 * y.1) % p, Nat.mod_lt _ hp⟩,
       ⟨(m21 * x.1 + m22 * y.1) % p, Nat.mod_lt _ hp⟩) := by
    intro m11 m12 m21 m22 x y
    obtain ⟨h11, h22, h12, h21⟩ := hUnits x y
    rw [h11, h22, h12, h21, nsmul_abFin2, nsmul_abFin2, nsmul_abFin2, nsmul_abFin2]
    refine Prod.ext (Fin.ext ?_) (Fin.ext ?_)
    · change (((nsmul Fp m11 x).1 + (nsmul Fp m12 y).1) % p +
              ((nsmul Fp m21 ⟨0, hp⟩).1 + (nsmul Fp m22 ⟨0, hp⟩).1) % p) % p = (m11 * x.1 + m12 * y.1) % p
      rw [nsmul_abFin, nsmul_abFin, nsmul_abFin, nsmul_abFin]
      dsimp only
      rw [Nat.mul_zero, Nat.mul_zero, Nat.zero_mod, Nat.add_zero, Nat.zero_mod, Nat.add_zero,
          Nat.mod_mod, Nat.mod_add_mod, Nat.add_mod_mod]
    · change (((nsmul Fp m11 ⟨0, hp⟩).1 + (nsmul Fp m12 ⟨0, hp⟩).1) % p +
              ((nsmul Fp m21 x).1 + (nsmul Fp m22 y).1) % p) % p = (m21 * x.1 + m22 * y.1) % p
      rw [nsmul_abFin, nsmul_abFin, nsmul_abFin, nsmul_abFin]
      dsimp only
      rw [Nat.mul_zero, Nat.mul_zero, Nat.zero_mod, Nat.add_zero, Nat.zero_mod, Nat.zero_add,
          Nat.mod_mod, Nat.mod_add_mod, Nat.add_mod_mod]
  exact ⟨hAx, hNonComm, hNonMed, hUnits, hSpan⟩

/-- Concrete primality proofs for `p = 3` and `p = 5` (zero axioms!). -/
private theorem oddPrime_3 : OddPrime 3 := by
  refine ⟨⟨by decide, fun d hd => ?_⟩, by decide⟩
  obtain ⟨k, hk⟩ := hd
  have hd_le : d ≤ 3 := by
    cases k with
    | zero => rw [Nat.mul_zero] at hk; cases hk
    | succ k' =>
      have : d * 1 ≤ d * (k' + 1) := Nat.mul_le_mul_left d (Nat.succ_le_succ (Nat.zero_le k'))
      rw [Nat.mul_one, ← hk] at this; exact this
  match d with
  | 0 => rw [Nat.zero_mul] at hk; cases hk
  | 1 => exact Or.inl rfl
  | 2 =>
    have : 3 % 2 = 0 := by rw [hk]; exact Nat.mul_mod_right 2 k
    exact False.elim ((by decide : ¬ (3 % 2 = 0)) this)
  | 3 => exact Or.inr rfl
  | m + 4 => exact False.elim ((by decide : ¬ (4 ≤ 3)) (Nat.le_trans (Nat.le_add_left 4 m) hd_le))

private theorem oddPrime_5 : OddPrime 5 := by
  refine ⟨⟨by decide, fun d hd => ?_⟩, by decide⟩
  obtain ⟨k, hk⟩ := hd
  have hd_le : d ≤ 5 := by
    cases k with
    | zero => rw [Nat.mul_zero] at hk; cases hk
    | succ k' =>
      have : d * 1 ≤ d * (k' + 1) := Nat.mul_le_mul_left d (Nat.succ_le_succ (Nat.zero_le k'))
      rw [Nat.mul_one, ← hk] at this; exact this
  match d with
  | 0 => rw [Nat.zero_mul] at hk; cases hk
  | 1 => exact Or.inl rfl
  | 2 =>
    have : 5 % 2 = 0 := by rw [hk]; exact Nat.mul_mod_right 2 k
    exact False.elim ((by decide : ¬ (5 % 2 = 0)) this)
  | 3 =>
    have : 5 % 3 = 0 := by rw [hk]; exact Nat.mul_mod_right 3 k
    exact False.elim ((by decide : ¬ (5 % 3 = 0)) this)
  | 4 =>
    have : 5 % 4 = 0 := by rw [hk]; exact Nat.mul_mod_right 4 k
    exact False.elim ((by decide : ¬ (5 % 4 = 0)) this)
  | 5 => exact Or.inr rfl
  | m + 6 => exact False.elim ((by decide : ¬ (6 ≤ 5)) (Nat.le_trans (Nat.le_add_left 6 m) hd_le))

/-- Concrete order-9 non-commutative, non-medial `M₂(𝔽₃)` witness. -/
theorem m2_F3_noncomm_nonmedial :
    Cl11SingleAxiom [charPPoly 3] (m2Fp_star 3 (by decide)) ∧
    (∃ v, m2Fp_A 3 (by decide) (m2Fp_B 3 (by decide) v) ≠ m2Fp_B 3 (by decide) (m2Fp_A 3 (by decide) v)) ∧
    ¬ IsMedial (m2Fp_star 3 (by decide)) :=
  let h := m2_Fp_realization_and_full_span 3 oddPrime_3
  ⟨h.1, h.2.1, h.2.2.1⟩

/-- Concrete order-25 non-commutative, non-medial `M₂(𝔽₅)` witness. -/
theorem m2_F5_noncomm_nonmedial :
    Cl11SingleAxiom [charPPoly 5] (m2Fp_star 5 (by decide)) ∧
    (∃ v, m2Fp_A 5 (by decide) (m2Fp_B 5 (by decide) v) ≠ m2Fp_B 5 (by decide) (m2Fp_A 5 (by decide) v)) ∧
    ¬ IsMedial (m2Fp_star 5 (by decide)) :=
  let h := m2_Fp_realization_and_full_span 5 oddPrime_5
  ⟨h.1, h.2.1, h.2.2.1⟩

/-! ### Section 3.5: Constructive Zero-Axiom Prime-Power Finite Group Theorem & Exact `Cl₁,₁(𝔽_p)` Spectrum -/

private theorem dite_true_of {P : Prop} [Decidable P] {α : Type} {t : P → α} {e : ¬ P → α} (h : P) :
    (if hp : P then t hp else e hp) = t h := by
  split
  · rfl
  · rename_i h'; exact False.elim (h' h)

private theorem dite_false_of {P : Prop} [Decidable P] {α : Type} {t : P → α} {e : ¬ P → α} (h : ¬ P) :
    (if hp : P then t hp else e hp) = e h := by
  split
  · rename_i h'; exact False.elim (h h')
  · rfl

/-- Constructive Pigeonhole Principle on `Fin`: any injection `Fin m → Fin n` forces `m ≤ n` (zero axioms). -/
private theorem inj_fin_le : ∀ {m n : Nat} (f : Fin m → Fin n), (∀ a b, f a = f b → a = b) → m ≤ n
  | 0,     _, _, _    => Nat.zero_le _
  | _ + 1, 0, f, _    => False.elim (Nat.not_lt_zero _ (f ⟨0, Nat.zero_lt_succ _⟩).2)
  | m + 1, n + 1, f, hinj => by
    apply Nat.succ_le_succ
    let last : Fin (m + 1) := ⟨m, Nat.lt_succ_self m⟩
    let flast := f last
    let g : Fin m → Fin n := fun i =>
      let y := f ⟨i.1, Nat.lt_succ_of_lt i.2⟩
      if hlt : y.1 < flast.1 then
        ⟨y.1, Nat.lt_of_lt_of_le hlt (Nat.le_of_lt_succ flast.2)⟩
      else
        ⟨y.1 - 1, by
          have hne : y.1 ≠ flast.1 := fun heq => by
            have := hinj ⟨i.1, Nat.lt_succ_of_lt i.2⟩ last (Fin.ext heq)
            have hv : i.1 = m := congrArg Fin.val this
            exact Nat.ne_of_lt i.2 hv
          have hgt : flast.1 < y.1 := Nat.lt_of_le_of_ne (Nat.le_of_not_lt hlt) (Ne.symm hne)
          have hpos : 0 < y.1 := Nat.lt_of_le_of_lt (Nat.zero_le _) hgt
          have hle : y.1 ≤ n := Nat.le_of_lt_succ y.2
          exact Nat.sub_lt_left_of_lt_add hpos (Nat.lt_of_lt_of_eq (Nat.lt_succ_of_le hle) (Nat.add_comm n 1))⟩
    apply inj_fin_le g
    intro a b hab
    let ya := f ⟨a.1, Nat.lt_succ_of_lt a.2⟩
    let yb := f ⟨b.1, Nat.lt_succ_of_lt b.2⟩
    have hnea : ya.1 ≠ flast.1 := fun heq =>
      Nat.ne_of_lt a.2 (congrArg Fin.val (hinj ⟨a.1, Nat.lt_succ_of_lt a.2⟩ last (Fin.ext heq)))
    have hneb : yb.1 ≠ flast.1 := fun heq =>
      Nat.ne_of_lt b.2 (congrArg Fin.val (hinj ⟨b.1, Nat.lt_succ_of_lt b.2⟩ last (Fin.ext heq)))
    have hval : (g a).1 = (g b).1 := congrArg Fin.val hab
    have hy_eq : ya.1 = yb.1 := by
      cases Nat.lt_or_ge ya.1 flast.1 with
      | inl ha_lt =>
        cases Nat.lt_or_ge yb.1 flast.1 with
        | inl hb_lt =>
          have hga : (g a).1 = ya.1 := by unfold g; dsimp only; rw [dite_true_of ha_lt]
          have hgb : (g b).1 = yb.1 := by unfold g; dsimp only; rw [dite_true_of hb_lt]
          rw [hga, hgb] at hval; exact hval
        | inr hb_ge =>
          have hga : (g a).1 = ya.1 := by unfold g; dsimp only; rw [dite_true_of ha_lt]
          have hgb : (g b).1 = yb.1 - 1 := by unfold g; dsimp only; rw [dite_false_of (Nat.not_lt_of_ge hb_ge)]
          have hb_gt : flast.1 < yb.1 := Nat.lt_of_le_of_ne hb_ge (Ne.symm hneb)
          have hge_f : flast.1 ≤ yb.1 - 1 := Nat.le_sub_of_add_le (Nat.succ_le_of_lt hb_gt)
          rw [hga, hgb] at hval
          exact False.elim (Nat.not_lt_of_ge hge_f (hval ▸ ha_lt))
      | inr ha_ge =>
        cases Nat.lt_or_ge yb.1 flast.1 with
        | inl hb_lt =>
          have hga : (g a).1 = ya.1 - 1 := by unfold g; dsimp only; rw [dite_false_of (Nat.not_lt_of_ge ha_ge)]
          have hgb : (g b).1 = yb.1 := by unfold g; dsimp only; rw [dite_true_of hb_lt]
          have ha_gt : flast.1 < ya.1 := Nat.lt_of_le_of_ne ha_ge (Ne.symm hnea)
          have hge_f : flast.1 ≤ ya.1 - 1 := Nat.le_sub_of_add_le (Nat.succ_le_of_lt ha_gt)
          rw [hga, hgb] at hval
          exact False.elim (Nat.not_lt_of_ge hge_f (hval.symm ▸ hb_lt))
        | inr hb_ge =>
          have hga : (g a).1 = ya.1 - 1 := by unfold g; dsimp only; rw [dite_false_of (Nat.not_lt_of_ge ha_ge)]
          have hgb : (g b).1 = yb.1 - 1 := by unfold g; dsimp only; rw [dite_false_of (Nat.not_lt_of_ge hb_ge)]
          have ha_pos : 1 ≤ ya.1 := Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) (Nat.lt_of_le_of_ne ha_ge (Ne.symm hnea)))
          have hb_pos : 1 ≤ yb.1 := Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) (Nat.lt_of_le_of_ne hb_ge (Ne.symm hneb)))
          rw [hga, hgb] at hval
          have := congrArg (· + 1) hval
          rw [Nat.sub_add_cancel ha_pos, Nat.sub_add_cancel hb_pos] at this
          exact this
    exact Fin.ext (@congrArg (Fin (m + 1)) Nat _ _ Fin.val (hinj ⟨a.1, Nat.lt_succ_of_lt a.2⟩ ⟨b.1, Nat.lt_succ_of_lt b.2⟩ (Fin.ext hy_eq)))

/-- Constructive minimum element of a nonempty decidable subset `P : Fin n → Bool`. -/
private def findMinFinAux {n : Nat} : (k : Nat) → k ≤ n → (Fin n → Bool) → Option (Fin n)
  | 0,     _, _ => none
  | k + 1, h, P =>
    match findMinFinAux k (Nat.le_of_lt h) P with
    | some j => some j
    | none   => if P ⟨k, h⟩ then some ⟨k, h⟩ else none

private theorem findMinFinAux_some {n : Nat} :
    ∀ (k : Nat) (hk : k ≤ n) (P : Fin n → Bool) (j : Fin n),
      findMinFinAux k hk P = some j →
      P j = true ∧ j.1 < k ∧ ∀ i : Fin n, i.1 < j.1 → P i = false
  | 0,     _, _, _, h => nomatch h
  | k + 1, hk, P, j, h => by
    unfold findMinFinAux at h
    cases hrec : findMinFinAux k (Nat.le_of_lt hk) P with
    | some j' =>
      rw [hrec] at h
      have heq : j' = j := Option.some.inj h
      subst heq
      have ⟨hp, hlt, hmin⟩ := findMinFinAux_some k (Nat.le_of_lt hk) P j' hrec
      exact ⟨hp, Nat.lt_succ_of_lt hlt, hmin⟩
    | none =>
      rw [hrec] at h
      cases hPk : P ⟨k, hk⟩ with
      | false => rw [hPk] at h; cases h
      | true =>
        rw [hPk] at h
        have heq : (⟨k, hk⟩ : Fin n) = j := Option.some.inj h
        subst heq
        refine ⟨hPk, Nat.lt_succ_self k, fun i hi => ?_⟩
        -- Every `i < k` gave `false` since `findMinFinAux k` returned `none`
        have hnone : ∀ (m : Nat) (hm : m ≤ n), findMinFinAux m hm P = none → ∀ t : Fin n, t.1 < m → P t = false := by
          intro m
          induction m with
          | zero => intro _ _ t ht; exact False.elim (Nat.not_lt_zero _ ht)
          | succ m ih =>
            intro hm hmn t ht
            unfold findMinFinAux at hmn
            cases hr : findMinFinAux m (Nat.le_of_lt hm) P with
            | some _ => rw [hr] at hmn; cases hmn
            | none =>
              rw [hr] at hmn
              cases hPm : P ⟨m, hm⟩ with
              | true => rw [hPm] at hmn; cases hmn
              | false =>
                cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ ht) with
                | inl hlt' => exact ih (Nat.le_of_lt hm) hr t hlt'
                | inr heq' =>
                  have ht' : t = ⟨m, hm⟩ := Fin.ext heq'
                  rw [ht']; exact hPm
        exact hnone k (Nat.le_of_lt hk) hrec i hi

private theorem findMinFinAux_none {n : Nat} :
    ∀ (k : Nat) (hk : k ≤ n) (P : Fin n → Bool),
      findMinFinAux k hk P = none → ∀ i : Fin n, i.1 < k → P i = false
  | 0,     _,  _, _, i, hi => False.elim (Nat.not_lt_zero _ hi)
  | k + 1, hk, P, h, i, hi => by
    unfold findMinFinAux at h
    cases hrec : findMinFinAux k (Nat.le_of_lt hk) P with
    | some _ => rw [hrec] at h; cases h
    | none =>
      rw [hrec] at h
      cases hPk : P ⟨k, hk⟩ with
      | true => rw [hPk] at h; cases h
      | false =>
        cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with
        | inl hlt => exact findMinFinAux_none k (Nat.le_of_lt hk) P hrec i hlt
        | inr heq => have : i = ⟨k, hk⟩ := Fin.ext heq; rw [this]; exact hPk

private def findMinFin {n : Nat} (dflt : Fin n) (P : Fin n → Bool) : Fin n :=
  match findMinFinAux n (Nat.le_refl n) P with
  | some j => j
  | none   => dflt

private theorem findMinFin_spec {n : Nat} (dflt : Fin n) (P : Fin n → Bool)
    (hex : ∃ i : Fin n, P i = true) :
    P (findMinFin dflt P) = true ∧ ∀ i : Fin n, i.1 < (findMinFin dflt P).1 → P i = false := by
  unfold findMinFin
  cases h : findMinFinAux n (Nat.le_refl n) P with
  | some j =>
    have ⟨hp, _, hmin⟩ := findMinFinAux_some n (Nat.le_refl n) P j h
    exact ⟨hp, hmin⟩
  | none =>
    obtain ⟨i, hi⟩ := hex
    have hf := findMinFinAux_none n (Nat.le_refl n) P h i i.2
    rw [hf] at hi; cases hi

private theorem findMinFin_eq_of_iff {n : Nat} (d1 d2 : Fin n) (P Q : Fin n → Bool)
    (hex : ∃ i : Fin n, P i = true) (hiff : ∀ i : Fin n, P i = Q i) :
    findMinFin d1 P = findMinFin d2 Q := by
  have hexQ : ∃ i : Fin n, Q i = true := let ⟨i, hi⟩ := hex; ⟨i, (hiff i).symm.trans hi⟩
  have ⟨hP, hminP⟩ := findMinFin_spec d1 P hex
  have ⟨hQ, hminQ⟩ := findMinFin_spec d2 Q hexQ
  apply Fin.ext
  cases Nat.lt_or_ge (findMinFin d1 P).1 (findMinFin d2 Q).1 with
  | inl hlt =>
    have hf := hminQ (findMinFin d1 P) hlt
    rw [← hiff, hP] at hf; cases hf
  | inr hge =>
    cases Nat.eq_or_lt_of_le hge with
    | inl heq => exact heq.symm
    | inr hgt =>
      have hf := hminP (findMinFin d2 Q) hgt
      rw [hiff, hQ] at hf; cases hf

/-- Constructive cardinality, enumeration, and ranking for decidable subsets `P : Fin n → Bool`. -/
private def cardB : (n : Nat) → (Fin n → Bool) → Nat
  | 0,     _ => 0
  | n + 1, P => cardB n (fun i => P ⟨i.1, Nat.lt_succ_of_lt i.2⟩) + cond (P ⟨n, Nat.lt_succ_self n⟩) 1 0

private def enumB : (n : Nat) → (P : Fin n → Bool) → Fin (cardB n P) → Fin n
  | 0,     _, i => False.elim (Nat.not_lt_zero _ i.2)
  | n + 1, P, i =>
    let P' : Fin n → Bool := fun j => P ⟨j.1, Nat.lt_succ_of_lt j.2⟩
    if hlt : i.1 < cardB n P' then
      ⟨(enumB n P' ⟨i.1, hlt⟩).1, Nat.lt_succ_of_lt (enumB n P' ⟨i.1, hlt⟩).2⟩
    else ⟨n, Nat.lt_succ_self n⟩

private def rankB : (n : Nat) → (P : Fin n → Bool) → (x : Fin n) → P x = true → Fin (cardB n P)
  | 0,     _, x, _  => False.elim (Nat.not_lt_zero _ x.2)
  | n + 1, P, x, hx =>
    let P' : Fin n → Bool := fun j => P ⟨j.1, Nat.lt_succ_of_lt j.2⟩
    if hlt : x.1 < n then
      let r := rankB n P' ⟨x.1, hlt⟩ hx
      ⟨r.1, Nat.lt_of_lt_of_le r.2 (Nat.le_add_right _ _)⟩
    else
      ⟨cardB n P', by
        have hxn : x = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ x.2) (Nat.le_of_not_lt hlt))
        have hPn : P ⟨n, Nat.lt_succ_self n⟩ = true := hxn ▸ hx
        change cardB n P' < cardB n P' + cond (P ⟨n, Nat.lt_succ_self n⟩) 1 0
        rw [hPn]; exact Nat.lt_succ_self (cardB n P')⟩

private theorem enumB_succ (n : Nat) (P : Fin (n + 1) → Bool) (i : Fin (cardB (n + 1) P)) :
    enumB (n + 1) P i =
      let P' : Fin n → Bool := fun j => P ⟨j.1, Nat.lt_succ_of_lt j.2⟩
      if hlt : i.1 < cardB n P' then
        ⟨(enumB n P' ⟨i.1, hlt⟩).1, Nat.lt_succ_of_lt (enumB n P' ⟨i.1, hlt⟩).2⟩
      else ⟨n, Nat.lt_succ_self n⟩ := rfl

private theorem rankB_succ (n : Nat) (P : Fin (n + 1) → Bool) (x : Fin (n + 1)) (hx : P x = true) :
    rankB (n + 1) P x hx =
      let P' : Fin n → Bool := fun j => P ⟨j.1, Nat.lt_succ_of_lt j.2⟩
      if hlt : x.1 < n then
        ⟨(rankB n P' ⟨x.1, hlt⟩ hx).1, Nat.lt_of_lt_of_le (rankB n P' ⟨x.1, hlt⟩ hx).2 (Nat.le_add_right _ _)⟩
      else ⟨cardB n P', by
        have hxn : x = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ x.2) (Nat.le_of_not_lt hlt))
        have hPn : P ⟨n, Nat.lt_succ_self n⟩ = true := hxn ▸ hx
        change cardB n P' < cardB n P' + cond (P ⟨n, Nat.lt_succ_self n⟩) 1 0
        rw [hPn]; exact Nat.lt_succ_self (cardB n P')⟩ := rfl

private theorem rankB_congr {n : Nat} {P : Fin n → Bool} {x y : Fin n}
    (hx : P x = true) (hy : P y = true) (hxy : x = y) :
    rankB n P x hx = rankB n P y hy := by
  subst hxy; rfl

private theorem enumB_mem : ∀ (n : Nat) (P : Fin n → Bool) (i : Fin (cardB n P)),
    P (enumB n P i) = true
  | 0,     _, i => False.elim (Nat.not_lt_zero _ i.2)
  | n + 1, P, i => by
    rw [enumB_succ]; dsimp only
    let P' : Fin n → Bool := fun j => P ⟨j.1, Nat.lt_succ_of_lt j.2⟩
    cases Nat.lt_or_ge i.1 (cardB n P') with
    | inl hlt => rw [dite_true_of hlt]; exact enumB_mem n P' ⟨i.1, hlt⟩
    | inr hge =>
      rw [dite_false_of (Nat.not_lt_of_ge hge)]
      cases hPn : P ⟨n, Nat.lt_succ_self n⟩ with
      | true => rfl
      | false =>
        have hi := i.2
        change i.1 < cardB n P' + cond (P ⟨n, Nat.lt_succ_self n⟩) 1 0 at hi
        rw [hPn] at hi
        exact False.elim (Nat.not_lt_of_ge hge hi)

private theorem enumB_rankB : ∀ (n : Nat) (P : Fin n → Bool) (x : Fin n) (hx : P x = true),
    enumB n P (rankB n P x hx) = x
  | 0,     _, x, _  => False.elim (Nat.not_lt_zero _ x.2)
  | n + 1, P, x, hx => by
    let P' : Fin n → Bool := fun j => P ⟨j.1, Nat.lt_succ_of_lt j.2⟩
    cases Nat.lt_or_ge x.1 n with
    | inl hlt =>
      have hrank : rankB (n + 1) P x hx =
          ⟨(rankB n P' ⟨x.1, hlt⟩ hx).1, Nat.lt_of_lt_of_le (rankB n P' ⟨x.1, hlt⟩ hx).2 (Nat.le_add_right _ _)⟩ := by
        rw [rankB_succ]; dsimp only; rw [dite_true_of hlt]
      rw [hrank, enumB_succ]; dsimp only
      rw [dite_true_of (rankB n P' ⟨x.1, hlt⟩ hx).2]
      apply Fin.ext
      change (enumB n P' (rankB n P' ⟨x.1, hlt⟩ hx)).1 = x.1
      rw [enumB_rankB n P' ⟨x.1, hlt⟩ hx]
    | inr hge =>
      have hxn : x = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ x.2) hge)
      have hrank_val : (rankB (n + 1) P x hx).1 = cardB n P' := by
        rw [rankB_succ]; dsimp only; rw [dite_false_of (Nat.not_lt_of_ge hge)]
      rw [enumB_succ]; dsimp only
      rw [dite_false_of (by rw [hrank_val]; exact Nat.lt_irrefl _)]
      exact hxn.symm

private theorem rankB_enumB : ∀ (n : Nat) (P : Fin n → Bool) (i : Fin (cardB n P)),
    rankB n P (enumB n P i) (enumB_mem n P i) = i
  | 0,     _, i => False.elim (Nat.not_lt_zero _ i.2)
  | n + 1, P, i => by
    let P' : Fin n → Bool := fun j => P ⟨j.1, Nat.lt_succ_of_lt j.2⟩
    cases Nat.lt_or_ge i.1 (cardB n P') with
    | inl hlt =>
      have henum : enumB (n + 1) P i = ⟨(enumB n P' ⟨i.1, hlt⟩).1, Nat.lt_succ_of_lt (enumB n P' ⟨i.1, hlt⟩).2⟩ := by
        rw [enumB_succ]; dsimp only; rw [dite_true_of hlt]
      apply Fin.ext
      have hlt_e : (enumB (n + 1) P i).1 < n := by rw [henum]; exact (enumB n P' ⟨i.1, hlt⟩).2
      rw [rankB_succ]; dsimp only; rw [dite_true_of hlt_e]
      have hsub : (⟨(enumB (n + 1) P i).1, hlt_e⟩ : Fin n) = enumB n P' ⟨i.1, hlt⟩ :=
        Fin.ext (@congrArg (Fin (n + 1)) Nat _ _ Fin.val henum)
      have hval : (rankB n P' ⟨(enumB (n + 1) P i).1, hlt_e⟩ (enumB_mem (n + 1) P i)).1 =
                  (rankB n P' (enumB n P' ⟨i.1, hlt⟩) (enumB_mem n P' ⟨i.1, hlt⟩)).1 :=
        congrArg Fin.val (rankB_congr (P := P') (enumB_mem (n + 1) P i) (enumB_mem n P' ⟨i.1, hlt⟩) hsub)
      rw [hval, rankB_enumB n P' ⟨i.1, hlt⟩]
    | inr hge =>
      have henum : enumB (n + 1) P i = ⟨n, Nat.lt_succ_self n⟩ := by
        rw [enumB_succ]; dsimp only; rw [dite_false_of (Nat.not_lt_of_ge hge)]
      have hPn : P ⟨n, Nat.lt_succ_self n⟩ = true := by rw [← henum]; exact enumB_mem (n + 1) P i
      have hi_eq : i.1 = cardB n P' := by
        have hi := i.2
        change i.1 < cardB n P' + cond (P ⟨n, Nat.lt_succ_self n⟩) 1 0 at hi
        rw [hPn] at hi
        exact Nat.le_antisymm (Nat.le_of_lt_succ hi) hge
      apply Fin.ext
      rw [rankB_succ]; dsimp only
      rw [dite_false_of (by rw [henum]; exact Nat.lt_irrefl n)]
      exact hi_eq.symm

private theorem cardB_pos_of_mem {n : Nat} {P : Fin n → Bool} {x : Fin n} (hx : P x = true) :
    1 ≤ cardB n P :=
  Nat.lt_of_le_of_lt (Nat.zero_le _) (rankB n P x hx).2

private def findPreimageAux {s n : Nat} (φ : Fin s → Fin n) (y : Fin n) :
    (k : Nat) → k ≤ s → Option (Fin s)
  | 0,     _  => none
  | k + 1, hk =>
    if decide (φ ⟨k, hk⟩ = y) then some ⟨k, hk⟩ else findPreimageAux φ y k (Nat.le_of_lt hk)

private theorem findPreimageAux_some {s n : Nat} (φ : Fin s → Fin n) (y : Fin n) :
    ∀ (k : Nat) (hk : k ≤ s) (c : Fin s), findPreimageAux φ y k hk = some c → φ c = y
  | 0,     _,  _, h => nomatch h
  | k + 1, hk, c, h => by
    unfold findPreimageAux at h
    cases hdec : decide (φ ⟨k, hk⟩ = y) with
    | true =>
      rw [hdec] at h
      have heq : (⟨k, hk⟩ : Fin s) = c := Option.some.inj h
      subst heq; exact of_decide_eq_true hdec
    | false =>
      rw [hdec] at h
      exact findPreimageAux_some φ y k (Nat.le_of_lt hk) c h

private theorem findPreimageAux_none {s n : Nat} (φ : Fin s → Fin n) (y : Fin n) :
    ∀ (k : Nat) (hk : k ≤ s), findPreimageAux φ y k hk = none → ∀ c : Fin s, c.1 < k → φ c ≠ y
  | 0,     _,  _, c, hc => False.elim (Nat.not_lt_zero _ hc)
  | k + 1, hk, h, c, hc => by
    unfold findPreimageAux at h
    cases hdec : decide (φ ⟨k, hk⟩ = y) with
    | true => rw [hdec] at h; cases h
    | false =>
      rw [hdec] at h
      cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hc) with
      | inl hlt => exact findPreimageAux_none φ y k (Nat.le_of_lt hk) h c hlt
      | inr heq =>
        have hc' : c = ⟨k, hk⟩ := Fin.ext heq
        rw [hc']; exact of_decide_eq_false hdec

private theorem cardB_eq_of_bij {s n : Nat} {P : Fin n → Bool} (φ : Fin s → Fin n)
    (hinj : ∀ a b, φ a = φ b → a = b)
    (himg : ∀ y : Fin n, P y = true ↔ ∃ c : Fin s, φ c = y) :
    cardB n P = s := by
  have h1 : s ≤ cardB n P := by
    let f : Fin s → Fin (cardB n P) := fun c => rankB n P (φ c) ((himg (φ c)).mpr ⟨c, rfl⟩)
    apply inj_fin_le f
    intro a b hab
    have hφ : φ a = φ b := by
      have := congrArg (enumB n P) hab
      rw [enumB_rankB, enumB_rankB] at this; exact this
    exact hinj a b hφ
  have h2 : cardB n P ≤ s := by
    cases s with
    | zero =>
      cases hcb : cardB n P with
      | zero => exact Nat.le_refl 0
      | succ c' =>
        have hmem := enumB_mem n P ⟨0, by rw [hcb]; exact Nat.zero_lt_succ c'⟩
        obtain ⟨c, _⟩ := (himg _).mp hmem
        exact False.elim (Nat.not_lt_zero _ c.2)
    | succ s' =>
      let g : Fin (cardB n P) → Fin (s' + 1) := fun i =>
        match findPreimageAux φ (enumB n P i) (s' + 1) (Nat.le_refl (s' + 1)) with
        | some c => c
        | none   => ⟨0, Nat.zero_lt_succ s'⟩
      have hg_spec : ∀ i : Fin (cardB n P), φ (g i) = enumB n P i := fun i => by
        unfold g
        cases h : findPreimageAux φ (enumB n P i) (s' + 1) (Nat.le_refl (s' + 1)) with
        | some c => exact findPreimageAux_some φ (enumB n P i) (s' + 1) (Nat.le_refl (s' + 1)) c h
        | none =>
          obtain ⟨c, hc⟩ := (himg (enumB n P i)).mp (enumB_mem n P i)
          exact False.elim (findPreimageAux_none φ (enumB n P i) (s' + 1) (Nat.le_refl (s' + 1)) h c c.2 hc)
      apply inj_fin_le g
      intro i j hij
      have he : enumB n P i = enumB n P j := (hg_spec i).symm.trans ((congrArg φ hij).trans (hg_spec j))
      have hr : rankB n P (enumB n P i) (enumB_mem n P i) = rankB n P (enumB n P j) (enumB_mem n P j) :=
        rankB_congr (enumB_mem n P i) (enumB_mem n P j) he
      rw [rankB_enumB, rankB_enumB] at hr; exact hr
  exact Nat.le_antisymm h2 h1

private theorem nat_div_lt_of_lt_mul {a b c : Nat} (h : a < b * c) : a / b < c := by
  cases Nat.lt_or_ge (a / b) c with
  | inl hlt => exact hlt
  | inr hge =>
    have h1 : b * c ≤ b * (a / b) := Nat.mul_le_mul_left b hge
    have h2 : b * (a / b) ≤ b * (a / b) + a % b := Nat.le_add_right _ _
    rw [Nat.div_add_mod] at h2
    exact False.elim (Nat.not_lt_of_ge (Nat.le_trans h1 h2) h)

/-- Constructive pair-index helpers for `Fin (a * b) ≃ Fin a × Fin b` (zero axioms!). -/
private def finPairEncode {a b : Nat} (i : Fin a) (j : Fin b) : Fin (a * b) :=
  ⟨i.1 * b + j.1, by
    have h1 : i.1 * b + j.1 < i.1 * b + b := Nat.add_lt_add_left j.2 (i.1 * b)
    have h2 : i.1 * b + b = (i.1 + 1) * b := (Nat.succ_mul i.1 b).symm
    exact Nat.lt_of_lt_of_le (h2 ▸ h1) (Nat.mul_le_mul_right b i.2)⟩

private def finPairFst {a b : Nat} (z : Fin (a * b)) : Fin a :=
  ⟨z.1 / b, nat_div_lt_of_lt_mul (Nat.lt_of_lt_of_eq z.2 (Nat.mul_comm a b))⟩

private def finPairSnd {a b : Nat} (hb : 0 < b) (z : Fin (a * b)) : Fin b :=
  ⟨z.1 % b, Nat.mod_lt z.1 hb⟩

private theorem finPair_fst_encode {a b : Nat} (i : Fin a) (j : Fin b) :
    finPairFst (finPairEncode i j) = i := Fin.ext (by
  have hb : 0 < b := Nat.lt_of_le_of_lt (Nat.zero_le _) j.2
  change (i.1 * b + j.1) / b = i.1
  rw [Nat.add_comm, Nat.mul_comm i.1 b, Nat.add_mul_div_left _ _ hb, Nat.div_eq_of_lt j.2, Nat.zero_add])

private theorem finPair_snd_encode {a b : Nat} (hb : 0 < b) (i : Fin a) (j : Fin b) :
    finPairSnd hb (finPairEncode i j) = j := Fin.ext (by
  change (i.1 * b + j.1) % b = j.1
  rw [Nat.add_comm, Nat.mul_comm i.1 b, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt j.2])

private theorem finPair_encode_decode {a b : Nat} (hb : 0 < b) (z : Fin (a * b)) :
    finPairEncode (finPairFst z) (finPairSnd hb z) = z := Fin.ext (by
  change (z.1 / b) * b + z.1 % b = z.1
  rw [Nat.mul_comm (z.1 / b) b, Nat.div_add_mod])

/-- Constructive zero-axiom proof that `Fin n ≃ Fin a × Fin b` implies `n = a * b`. -/
private theorem fin_card_eq_of_bijection {m n : Nat} (f : Fin m → Fin n) (g : Fin n → Fin m)
    (hfg : ∀ y, f (g y) = y) (hgf : ∀ x, g (f x) = x) : m = n := by
  have h1 : m ≤ n := inj_fin_le f (fun a b hab => by have := congrArg g hab; rw [hgf, hgf] at this; exact this)
  have h2 : n ≤ m := inj_fin_le g (fun a b hab => by have := congrArg f hab; rw [hfg, hfg] at this; exact this)
  exact Nat.le_antisymm h1 h2

/-- Constructive Euclidean descent without `Nat.gcd` (zero `Quot.sound`, zero `Classical.choice`!):
    if `0 < a`, `0 < b`, `a • x = 0`, and `b • x = 0`, then there exists `d > 0` dividing both `a` and `b`
    with `d • x = 0`. -/
private theorem nsmul_common_div_zero {α : Type} (G : AbGroup α) (x : α) :
    ∀ (m a b : Nat), a + b ≤ m → 0 < a → 0 < b →
      nsmul G a x = G.zero → nsmul G b x = G.zero →
      ∃ d : Nat, 0 < d ∧ d ∣ a ∧ d ∣ b ∧ nsmul G d x = G.zero
  | 0, a, b, hle, ha0, _, _, _ =>
    False.elim (Nat.not_lt_zero _ (Nat.lt_of_lt_of_le ha0 (Nat.le_trans (Nat.le_add_right a b) hle)))
  | m + 1, a, b, hle, ha0, hb0, ha, hb => by
    cases Nat.lt_or_ge a b with
    | inl hab =>
      have hsub_pos : 0 < b - a := Nat.sub_pos_of_lt hab
      have hsub : nsmul G (b - a) x = G.zero := by
        have hsum := nsmul_add_nat G a (b - a) x
        rw [Nat.add_sub_of_le (Nat.le_of_lt hab), hb, ha, G.zero_add] at hsum
        exact hsum.symm
      have hlt : a + (b - a) ≤ m := by
        rw [Nat.add_sub_of_le (Nat.le_of_lt hab)]
        have h1 : b + 1 ≤ a + b := by rw [Nat.add_comm b 1]; exact Nat.add_le_add_right ha0 b
        exact Nat.le_of_succ_le_succ (Nat.le_trans h1 hle)
      obtain ⟨d, hd0, hda, hds, hdx⟩ := nsmul_common_div_zero G x m a (b - a) hlt ha0 hsub_pos ha hsub
      have hdb : d ∣ b := by
        obtain ⟨k1, hk1⟩ := hda; obtain ⟨k2, hk2⟩ := hds
        refine ⟨k1 + k2, ?_⟩
        rw [Nat.mul_add, ← hk1, ← hk2, Nat.add_sub_of_le (Nat.le_of_lt hab)]
      exact ⟨d, hd0, hda, hdb, hdx⟩
    | inr hge =>
      cases Nat.eq_or_lt_of_le hge with
      | inl heq => subst heq; exact ⟨b, hb0, ⟨1, (Nat.mul_one b).symm⟩, ⟨1, (Nat.mul_one b).symm⟩, hb⟩
      | inr hba =>
        have hsub_pos : 0 < a - b := Nat.sub_pos_of_lt hba
        have hsub : nsmul G (a - b) x = G.zero := by
          have hsum := nsmul_add_nat G b (a - b) x
          rw [Nat.add_sub_of_le (Nat.le_of_lt hba), ha, hb, G.zero_add] at hsum
          exact hsum.symm
        have hlt : (a - b) + b ≤ m := by
          rw [Nat.sub_add_cancel (Nat.le_of_lt hba)]
          have h1 : a + 1 ≤ a + b := Nat.add_le_add_left hb0 a
          exact Nat.le_of_succ_le_succ (Nat.le_trans h1 hle)
        obtain ⟨d, hd0, hds, hdb, hdx⟩ := nsmul_common_div_zero G x m (a - b) b hlt hsub_pos hb0 hsub hb
        have hda : d ∣ a := by
          obtain ⟨k1, hk1⟩ := hds; obtain ⟨k2, hk2⟩ := hdb
          refine ⟨k1 + k2, ?_⟩
          rw [Nat.mul_add, ← hk1, ← hk2, Nat.sub_add_cancel (Nat.le_of_lt hba)]
        exact ⟨d, hd0, hda, hdb, hdx⟩

/-- **Constructive Prime-Exponent Abelian Group Cardinality Theorem (Zero `Quot.sound`, Zero `Classical.choice`!):**
    Any finite Abelian group `(Fin n, G)` (`1 ≤ n`) of prime exponent `p` (`∀ x, p • x = 0`)
    has order `n = p ^ d` for some `d : Nat`! -/
theorem abGroup_prime_exp_card {p : Nat} (hp : IsPrime p) :
    ∀ {n : Nat} (_hn : 1 ≤ n) (G : AbGroup (Fin n)),
      (∀ x : Fin n, nsmul G p x = G.zero) → ∃ d : Nat, n = p ^ d := by
  have hstrong : ∀ (m n : Nat), n ≤ m → 1 ≤ n → ∀ (G : AbGroup (Fin n)),
      (∀ x : Fin n, nsmul G p x = G.zero) → ∃ d : Nat, n = p ^ d := by
    intro m
    induction m with
    | zero => intro n hnm hn; exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_lt_of_le (by decide : 0 < 1) (Nat.le_trans hn hnm)))
    | succ m ih =>
      intro n hnm hn G hExp
      cases Nat.eq_or_lt_of_le hn with
      | inl hn1 => exact ⟨0, hn1.symm⟩
      | inr hn2 =>
        -- Since `2 ≤ n`, pick a nonzero element `g : Fin n`!
        let e0 : Fin n := ⟨0, Nat.lt_of_lt_of_le (by decide : 0 < 2) hn2⟩
        let e1 : Fin n := ⟨1, hn2⟩
        have he01 : e0 ≠ e1 := fun h => (by decide : (0 : Nat) ≠ 1) (congrArg Fin.val h)
        let g : Fin n := if decide (e0 = G.zero) then e1 else e0
        have hg_ne : g ≠ G.zero := by
          unfold g
          cases hdec : decide (e0 = G.zero) with
          | true =>
            have h0 : e0 = G.zero := of_decide_eq_true hdec
            intro h1; exact he01 (h0.trans h1.symm)
          | false => exact of_decide_eq_false hdec
        -- Cyclic subgroup `φ : Fin p → Fin n`, `k ↦ k • g`, is injective!
        let φ : Fin p → Fin n := fun k => nsmul G k.1 g
        have hφ_inj : ∀ a b : Fin p, φ a = φ b → a = b := by
          intro a b hab
          have hlt_absurd : ∀ i j : Fin p, i.1 < j.1 → φ i = φ j → False := by
            intro i j hij hEq
            let r := j.1 - i.1
            have hr_pos : 0 < r := Nat.sub_pos_of_lt hij
            have hr_lt : r < p := Nat.lt_of_le_of_lt (Nat.sub_le j.1 i.1) j.2
            have hr0 : nsmul G r g = G.zero := by
              have hsum := nsmul_add_nat G i.1 r g
              rw [Nat.add_sub_of_le (Nat.le_of_lt hij)] at hsum
              have h1 : G.add (nsmul G i.1 g) (nsmul G r g) = G.add (nsmul G i.1 g) G.zero := by
                rw [← hsum, G.add_zero]; exact hEq.symm
              exact G.add_left_cancel h1
            have hp_pos' : 0 < p := Nat.lt_of_lt_of_le (by decide : 0 < 2) hp.1
            obtain ⟨d, _, hdr, hdp, hdg⟩ :=
              nsmul_common_div_zero G g (r + p) r p (Nat.le_refl _) hr_pos hp_pos' hr0 (hExp g)
            cases hp.2 d hdp with
            | inl h1 =>
              rw [h1] at hdg
              change G.add g G.zero = G.zero at hdg
              rw [G.add_zero] at hdg
              exact hg_ne hdg
            | inr hp_eq =>
              rw [hp_eq] at hdr
              obtain ⟨k, hk⟩ := hdr
              cases k with
              | zero => rw [Nat.mul_zero] at hk; rw [hk] at hr_pos; exact Nat.lt_irrefl 0 hr_pos
              | succ k' =>
                have hle : p ≤ r := by
                  have := Nat.mul_le_mul_left p (Nat.succ_le_succ (Nat.zero_le k'))
                  rw [Nat.mul_one, ← hk] at this; exact this
                exact Nat.not_lt_of_ge hle hr_lt
          apply Fin.ext
          cases Nat.lt_or_ge a.1 b.1 with
          | inl hlt => exact False.elim (hlt_absurd a b hlt hab)
          | inr hge =>
            cases Nat.eq_or_lt_of_le hge with
            | inl heq => exact heq.symm
            | inr hgt => exact False.elim (hlt_absurd b a hgt hab.symm)
        let inH : Fin n → Bool := fun x =>
          match findPreimageAux φ x p (Nat.le_refl p) with
          | some _ => true
          | none   => false
        have hinH_iff : ∀ x : Fin n, inH x = true ↔ ∃ k : Fin p, φ k = x := fun x => by
          unfold inH
          cases h : findPreimageAux φ x p (Nat.le_refl p) with
          | some k => exact ⟨fun _ => ⟨k, findPreimageAux_some φ x p (Nat.le_refl p) k h⟩, fun _ => rfl⟩
          | none =>
            exact Iff.intro (fun ht => nomatch ht) (fun ⟨k, hk⟩ =>
              False.elim (findPreimageAux_none φ x p (Nat.le_refl p) h k k.2 hk))
        have hp_pos : 0 < p := Nat.lt_of_lt_of_le (by decide : 0 < 2) hp.1
        have hH0 : inH G.zero = true := (hinH_iff G.zero).mpr ⟨⟨0, hp_pos⟩, rfl⟩
        have hHadd : ∀ a b, inH a = true → inH b = true → inH (G.add a b) = true := by
          intro a b ha hb
          obtain ⟨ka, hka⟩ := (hinH_iff a).mp ha
          obtain ⟨kb, hkb⟩ := (hinH_iff b).mp hb
          apply (hinH_iff _).mpr
          refine ⟨⟨(ka.1 + kb.1) % p, Nat.mod_lt _ hp_pos⟩, ?_⟩
          change nsmul G ((ka.1 + kb.1) % p) g = G.add a b
          rw [← hka, ← hkb]
          change nsmul G ((ka.1 + kb.1) % p) g = G.add (nsmul G ka.1 g) (nsmul G kb.1 g)
          rw [← nsmul_add_nat]
          have hdiv : p * ((ka.1 + kb.1) / p) + (ka.1 + kb.1) % p = ka.1 + kb.1 := Nat.div_add_mod (ka.1 + kb.1) p
          have hmul0 : ∀ t : Nat, nsmul G (p * t) g = G.zero := by
            intro t; induction t with
            | zero => rw [Nat.mul_zero]; rfl
            | succ t iht => rw [Nat.mul_succ, nsmul_add_nat, iht, G.zero_add, hExp g]
          have hstep := congrArg (fun t => nsmul G t g) hdiv
          rw [nsmul_add_nat, hmul0, G.zero_add] at hstep
          exact hstep
        have hHneg : ∀ a, inH a = true → inH (G.neg a) = true := by
          intro a ha
          obtain ⟨ka, hka⟩ := (hinH_iff a).mp ha
          apply (hinH_iff _).mpr
          refine ⟨⟨(p - ka.1) % p, Nat.mod_lt _ hp_pos⟩, ?_⟩
          have hsum : G.add (nsmul G ((p - ka.1) % p) g) a = G.zero := by
            rw [← hka]
            change G.add (nsmul G ((p - ka.1) % p) g) (nsmul G ka.1 g) = G.zero
            cases hka0 : ka.1 with
            | zero => rw [Nat.sub_zero, Nat.mod_self]; exact G.add_zero G.zero
            | succ k' =>
              have hlt : p - (k' + 1) < p := Nat.sub_lt hp_pos (Nat.zero_lt_succ k')
              rw [Nat.mod_eq_of_lt hlt, ← nsmul_add_nat, Nat.sub_add_cancel (Nat.le_of_lt (hka0 ▸ ka.2)), hExp g]
          exact G.add_right_cancel (hsum.trans (G.neg_add a).symm)
        have hcardH : cardB n inH = p := cardB_eq_of_bij φ hφ_inj hinH_iff
        -- Canonical transversal quotient `Fin q` with `q * p = n`!
        let rep : Fin n → Fin n := fun x => findMinFin x (fun y => inH (G.sub x y))
        have hrep_inH : ∀ x, inH (G.sub x (rep x)) = true := fun x =>
          (findMinFin_spec x (fun y => inH (G.sub x y)) ⟨x, by rw [G.sub_self]; exact hH0⟩).1
        have hrep_eq : ∀ x1 x2, inH (G.sub x1 x2) = true → rep x1 = rep x2 := fun x1 x2 h12 => by
          have h21 : inH (G.sub x2 x1) = true := by rw [← G.neg_sub x1 x2]; exact hHneg _ h12
          have hiff : ∀ y, inH (G.sub x1 y) = inH (G.sub x2 y) := fun y => by
            have htrans : ∀ u v w : Fin n, G.add (G.sub u v) (G.sub v w) = G.sub u w := fun u v w => by
              rw [G.sub_eq u v, G.sub_eq v w, G.add_assoc u (G.neg v), ← G.add_assoc (G.neg v) v,
                  G.neg_add, G.zero_add, ← G.sub_eq]
            cases h1 : inH (G.sub x1 y) with
            | true => exact (by rw [← htrans x2 x1 y]; exact hHadd _ _ h21 h1 : inH (G.sub x2 y) = true).symm
            | false =>
              cases h2 : inH (G.sub x2 y) with
              | false => rfl
              | true =>
                have h1t : inH (G.sub x1 y) = true := by rw [← htrans x1 x2 y]; exact hHadd _ _ h12 h2
                rw [h1] at h1t; cases h1t
          exact findMinFin_eq_of_iff x1 x2 _ _ ⟨x1, by rw [G.sub_self]; exact hH0⟩ hiff
        have hrep_idem : ∀ x, rep (rep x) = rep x := fun x => (hrep_eq x (rep x) (hrep_inH x)).symm
        let isRep : Fin n → Bool := fun x => decide (rep x = x)
        have hisRep_rep : ∀ x, isRep (rep x) = true := fun x => decide_eq_true (hrep_idem x)
        have hisRep_eq : ∀ x, isRep x = true → rep x = x := fun x hx => of_decide_eq_true hx
        let q := cardB n isRep
        let s := cardB n inH
        have hq_pos : 1 ≤ q := cardB_pos_of_mem (hisRep_rep G.zero)
        have hs_eq : s = p := hcardH
        have hs_pos : 0 < s := hs_eq ▸ hp_pos
        -- Bijection `Fin (q * s) ≃ Fin n` giving `n = q * p`!
        let fwd : Fin (q * s) → Fin n := fun z =>
          G.add (enumB n isRep (finPairFst z)) (enumB n inH (finPairSnd hs_pos z))
        let bwd : Fin n → Fin (q * s) := fun x =>
          finPairEncode (rankB n isRep (rep x) (hisRep_rep x)) (rankB n inH (G.sub x (rep x)) (hrep_inH x))
        have hfwd_bwd : ∀ x : Fin n, fwd (bwd x) = x := fun x => by
          change G.add (enumB n isRep (finPairFst _)) (enumB n inH (finPairSnd hs_pos _)) = x
          rw [finPair_fst_encode, finPair_snd_encode, enumB_rankB, enumB_rankB,
              G.add_comm (rep x), G.sub_add_cancel]
        have hbwd_fwd : ∀ z : Fin (q * s), bwd (fwd z) = z := fun z => by
          let i := finPairFst z
          let j := finPairSnd hs_pos z
          have hsub_eq : G.sub (fwd z) (enumB n isRep i) = enumB n inH j := by
            change G.sub (G.add (enumB n isRep i) (enumB n inH j)) (enumB n isRep i) = enumB n inH j
            rw [G.add_comm (enumB n isRep i), G.add_sub_cancel]
          have hrep_fwd : rep (fwd z) = enumB n isRep i :=
            (hrep_eq (fwd z) (enumB n isRep i) (hsub_eq ▸ enumB_mem n inH j)).trans (hisRep_eq _ (enumB_mem n isRep i))
          have hsub_fwd : G.sub (fwd z) (rep (fwd z)) = enumB n inH j := by rw [hrep_fwd]; exact hsub_eq
          unfold bwd
          have hr1 : rankB n isRep (rep (fwd z)) (hisRep_rep (fwd z)) = i :=
            (rankB_congr (hisRep_rep (fwd z)) (enumB_mem n isRep i) hrep_fwd).trans (rankB_enumB n isRep i)
          have hr2 : rankB n inH (G.sub (fwd z) (rep (fwd z))) (hrep_inH (fwd z)) = j :=
            (rankB_congr (hrep_inH (fwd z)) (enumB_mem n inH j) hsub_fwd).trans (rankB_enumB n inH j)
          rw [hr1, hr2, finPair_encode_decode hs_pos z]
        have hnqp : q * p = n := by
          rw [← hs_eq]; exact fin_card_eq_of_bijection fwd bwd hfwd_bwd hbwd_fwd
        -- Quotient Abelian group `GQ` on `Fin q`!
        have hrep_add : ∀ a b : Fin n, rep (G.add (rep a) b) = rep (G.add a b) := fun a b => by
          apply hrep_eq
          have h1 : G.sub (G.add (rep a) b) (G.add a b) = G.neg (G.sub a (rep a)) := by
            rw [G.sub_eq (G.add (rep a) b), G.neg_add_distrib, G.add_assoc (rep a) b,
                G.add_comm (G.neg a) (G.neg b), ← G.add_assoc b (G.neg b), G.add_neg,
                G.zero_add, ← G.sub_eq, ← G.neg_sub]
          rw [h1]; exact hHneg _ (hrep_inH a)
        have hrep_neg : ∀ a : Fin n, rep (G.neg (rep a)) = rep (G.neg a) := fun a => by
          apply hrep_eq
          have h1 : G.sub (G.neg (rep a)) (G.neg a) = G.sub a (rep a) := by
            rw [G.sub_eq, G.neg_neg, G.add_comm, ← G.sub_eq]
          rw [h1]; exact hrep_inH a
        let GQ : AbGroup (Fin q) :=
          { zero := rankB n isRep (rep G.zero) (hisRep_rep G.zero)
            add  := fun a b => rankB n isRep (rep (G.add (enumB n isRep a) (enumB n isRep b))) (hisRep_rep _)
            neg  := fun a => rankB n isRep (rep (G.neg (enumB n isRep a))) (hisRep_rep _)
            sub  := fun a b => rankB n isRep (rep (G.add (enumB n isRep a) (enumB n isRep (rankB n isRep (rep (G.neg (enumB n isRep b))) (hisRep_rep _))))) (hisRep_rep _)
            add_assoc := fun a b c => by
              rw [enumB_rankB, enumB_rankB]
              apply rankB_congr _ _
              rw [hrep_add, G.add_comm (enumB n isRep a) (rep _), hrep_add,
                  G.add_comm (G.add (enumB n isRep b) (enumB n isRep c)), G.add_assoc]
            add_comm := fun a b => by
              apply rankB_congr _ _; rw [G.add_comm]
            add_zero := fun a => by
              rw [enumB_rankB]
              have hr : rep (G.add (enumB n isRep a) (rep G.zero)) = enumB n isRep a := by
                rw [G.add_comm, hrep_add, G.zero_add]; exact hisRep_eq _ (enumB_mem n isRep a)
              exact (rankB_congr (hisRep_rep _) (enumB_mem n isRep a) hr).trans (rankB_enumB n isRep a)
            zero_add := fun a => by
              rw [enumB_rankB]
              have hr : rep (G.add (rep G.zero) (enumB n isRep a)) = enumB n isRep a := by
                rw [hrep_add, G.zero_add]; exact hisRep_eq _ (enumB_mem n isRep a)
              exact (rankB_congr (hisRep_rep _) (enumB_mem n isRep a) hr).trans (rankB_enumB n isRep a)
            add_neg := fun a => by
              rw [enumB_rankB]
              apply rankB_congr _ _
              rw [G.add_comm (enumB n isRep a) (rep _), hrep_add, G.neg_add]
            sub_eq := fun _ _ => rfl }
        have hQ_nsmul : ∀ (k : Nat) (y : Fin q), enumB n isRep (nsmul GQ k y) = rep (nsmul G k (enumB n isRep y)) := by
          intro k y
          induction k with
          | zero => exact enumB_rankB n isRep (rep G.zero) (hisRep_rep G.zero)
          | succ k ihk =>
            change enumB n isRep (rankB n isRep (rep (G.add (enumB n isRep y) (enumB n isRep (nsmul GQ k y)))) (hisRep_rep _)) =
                   rep (G.add (enumB n isRep y) (nsmul G k (enumB n isRep y)))
            rw [enumB_rankB, ihk, G.add_comm (enumB n isRep y) (rep _), hrep_add, G.add_comm]
        have hQ_exp : ∀ y : Fin q, nsmul GQ p y = GQ.zero := fun y => by
          have he : enumB n isRep (nsmul GQ p y) = rep G.zero := by rw [hQ_nsmul, hExp]
          exact (rankB_enumB n isRep (nsmul GQ p y)).symm.trans (rankB_congr (enumB_mem n isRep _) (hisRep_rep G.zero) he)
        have hq_lt : q < n := by
          have h1 : q * 1 < q * p := Nat.mul_lt_mul_of_pos_left (Nat.lt_of_lt_of_le (by decide : 1 < 2) hp.1) hq_pos
          rw [Nat.mul_one, hnqp] at h1; exact h1
        have hq_le_m : q ≤ m := Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hq_lt hnm)
        obtain ⟨d, hd⟩ := ih q hq_le_m hq_pos GQ hQ_exp
        refine ⟨d + 1, ?_⟩
        rw [← hnqp, hd, Nat.pow_succ]
  exact fun {n} hn G hExp => hstrong n n (Nat.le_refl n) hn G hExp

/-- Direct product of two `Cl₁,₁` magma structures on `Fin m` and `Fin k` onto `Fin (m * k)`. -/
private def prodMagma {m k : Nat} (hk : 0 < k)
    (s₁ : Fin m → Fin m → Fin m) (s₂ : Fin k → Fin k → Fin k) :
    Fin (m * k) → Fin (m * k) → Fin (m * k) :=
  fun u v => finPairEncode (s₁ (finPairFst u) (finPairFst v)) (s₂ (finPairSnd hk u) (finPairSnd hk v))

private def prodAbGroup {m k : Nat} (hk : 0 < k) (G₁ : AbGroup (Fin m)) (G₂ : AbGroup (Fin k)) :
    AbGroup (Fin (m * k)) :=
  { zero := finPairEncode G₁.zero G₂.zero
    add  := fun u v => finPairEncode (G₁.add (finPairFst u) (finPairFst v)) (G₂.add (finPairSnd hk u) (finPairSnd hk v))
    neg  := fun u => finPairEncode (G₁.neg (finPairFst u)) (G₂.neg (finPairSnd hk u))
    sub  := fun u v => finPairEncode (G₁.sub (finPairFst u) (finPairFst v)) (G₂.sub (finPairSnd hk u) (finPairSnd hk v))
    add_assoc := fun a b c => by
      rw [finPair_fst_encode, finPair_fst_encode, finPair_snd_encode, finPair_snd_encode,
          G₁.add_assoc, G₂.add_assoc]
    add_comm := fun a b => by rw [G₁.add_comm, G₂.add_comm]
    add_zero := fun a => by
      rw [finPair_fst_encode, finPair_snd_encode, G₁.add_zero, G₂.add_zero, finPair_encode_decode]
    zero_add := fun a => by
      rw [finPair_fst_encode, finPair_snd_encode, G₁.zero_add, G₂.zero_add, finPair_encode_decode]
    add_neg := fun a => by
      rw [finPair_fst_encode, finPair_snd_encode, G₁.add_neg, G₂.add_neg]
    sub_eq := fun a b => by
      rw [finPair_fst_encode, finPair_snd_encode, G₁.sub_eq, G₂.sub_eq] }

private theorem nsmul_prodAbGroup {m k : Nat} (hk : 0 < k) (G₁ : AbGroup (Fin m)) (G₂ : AbGroup (Fin k)) :
    ∀ (t : Nat) (x : Fin (m * k)),
      nsmul (prodAbGroup hk G₁ G₂) t x =
      finPairEncode (nsmul G₁ t (finPairFst x)) (nsmul G₂ t (finPairSnd hk x))
  | 0,     _ => rfl
  | t + 1, x => by
    change finPairEncode (G₁.add (finPairFst x) (finPairFst (nsmul (prodAbGroup hk G₁ G₂) t x)))
                         (G₂.add (finPairSnd hk x) (finPairSnd hk (nsmul (prodAbGroup hk G₁ G₂) t x))) = _
    rw [nsmul_prodAbGroup hk G₁ G₂ t x, finPair_fst_encode, finPair_snd_encode]; rfl

private theorem zsmul_prodAbGroup {m k : Nat} (hk : 0 < k) (G₁ : AbGroup (Fin m)) (G₂ : AbGroup (Fin k)) :
    ∀ (c : Int) (x : Fin (m * k)),
      zsmul (prodAbGroup hk G₁ G₂) c x =
      finPairEncode (zsmul G₁ c (finPairFst x)) (zsmul G₂ c (finPairSnd hk x))
  | Int.ofNat t,   x => nsmul_prodAbGroup hk G₁ G₂ t x
  | Int.negSucc t, x => by
    change finPairEncode (G₁.neg (finPairFst (nsmul (prodAbGroup hk G₁ G₂) (t + 1) x)))
                         (G₂.neg (finPairSnd hk (nsmul (prodAbGroup hk G₁ G₂) (t + 1) x))) = _
    rw [nsmul_prodAbGroup hk G₁ G₂ (t + 1) x, finPair_fst_encode, finPair_snd_encode]; rfl

private theorem evalNCWord_prod {m k : Nat} (hk : 0 < k) (A₁ B₁ : Fin m → Fin m) (A₂ B₂ : Fin k → Fin k) :
    ∀ (w : NCWord) (x : Fin (m * k)),
      evalNCWord (fun u => finPairEncode (A₁ (finPairFst u)) (A₂ (finPairSnd hk u)))
                 (fun u => finPairEncode (B₁ (finPairFst u)) (B₂ (finPairSnd hk u))) w x =
      finPairEncode (evalNCWord A₁ B₁ w (finPairFst x)) (evalNCWord A₂ B₂ w (finPairSnd hk x))
  | [],          x => (finPair_encode_decode hk x).symm
  | false :: ws, x => by
    change finPairEncode (A₁ (finPairFst _)) (A₂ (finPairSnd hk _)) = _
    rw [evalNCWord_prod hk A₁ B₁ A₂ B₂ ws x, finPair_fst_encode, finPair_snd_encode]; rfl
  | true :: ws,  x => by
    change finPairEncode (B₁ (finPairFst _)) (B₂ (finPairSnd hk _)) = _
    rw [evalNCWord_prod hk A₁ B₁ A₂ B₂ ws x, finPair_fst_encode, finPair_snd_encode]; rfl

private theorem evalNCPoly_prod {m k : Nat} (hk : 0 < k)
    (G₁ : AbGroup (Fin m)) (G₂ : AbGroup (Fin k))
    (A₁ B₁ : Fin m → Fin m) (A₂ B₂ : Fin k → Fin k) :
    ∀ (p : NCPoly) (x : Fin (m * k)),
      evalNCPoly (prodAbGroup hk G₁ G₂)
                 (fun u => finPairEncode (A₁ (finPairFst u)) (A₂ (finPairSnd hk u)))
                 (fun u => finPairEncode (B₁ (finPairFst u)) (B₂ (finPairSnd hk u))) p x =
      finPairEncode (evalNCPoly G₁ A₁ B₁ p (finPairFst x)) (evalNCPoly G₂ A₂ B₂ p (finPairSnd hk x))
  | [],           _ => rfl
  | (c, w) :: ps, x => by
    change finPairEncode (G₁.add (finPairFst _) (finPairFst _)) (G₂.add (finPairSnd hk _) (finPairSnd hk _)) = _
    rw [evalNCWord_prod hk A₁ B₁ A₂ B₂ w x, zsmul_prodAbGroup hk G₁ G₂ c,
        evalNCPoly_prod hk G₁ G₂ A₁ B₁ A₂ B₂ ps x,
        finPair_fst_encode, finPair_snd_encode, finPair_fst_encode, finPair_snd_encode,
        finPair_fst_encode, finPair_snd_encode]; rfl

/-- **THEOREM 3.6 — EXACT NON-COMMUTATIVE FINITE SPECTRUM OF `Cl₁,₁(𝔽_p)` (EVERY ODD PRIME `p`):**
    For every odd prime `p` and every nonempty finite carrier size `n ≥ 1`, there exists a
    binary operation `star : Fin n → Fin n → Fin n` satisfying the single pure-magma identity
    `Cl11SingleAxiom [charPPoly p] star` **if and only if** `n = p ^ (2 * d)` for some `d : Nat`! -/
theorem cl11_mod_prime_exact_spectrum (p : Nat) (hodd : OddPrime p) {n : Nat} (hn : 1 ≤ n) :
    (∃ star : Fin n → Fin n → Fin n, Cl11SingleAxiom [charPPoly p] star) ↔
    (∃ d : Nat, n = p ^ (2 * d)) := by
  have hp : 0 < p := Nat.lt_of_lt_of_le (by decide : 0 < 2) hodd.1.1
  constructor
  · rintro ⟨star, hAx⟩
    have ⟨G, A, B, hA, hB, _, hA2, hB2, hAnti, hExtras⟩ :=
      (clifford_cl11_single_axiom_realization ⟨0, hn⟩ [charPPoly p] star).mp hAx
    have hExp : ∀ x : Fin n, nsmul G p x = G.zero := fun x => by
      have h := hExtras (charPPoly p) (List.Mem.head _) x
      change G.add (nsmul G p x) G.zero = G.zero at h
      rw [G.add_zero] at h; exact h
    -- Peirce decomposition via `AB`: `(AB)² = I`, `c := (p + 1) / 2`, `E₊ = c(I + AB)`, `E₋ = c(I - AB)`!
    let c := (p + 1) / 2
    have h2c_mod : (2 * c) % p = 1 := odd_two_mul_half_mod hodd.1.1 hodd.2
    have h2c_id : ∀ x : Fin n, nsmul G (2 * c) x = x := fun x => by
      have hdiv : p * ((2 * c) / p) + (2 * c) % p = 2 * c := Nat.div_add_mod (2 * c) p
      have hmul0 : ∀ t : Nat, nsmul G (p * t) x = G.zero := by
        intro t; induction t with
        | zero => rw [Nat.mul_zero]; rfl
        | succ t iht => rw [Nat.mul_succ, nsmul_add_nat, iht, G.zero_add, hExp x]
      rw [← hdiv, nsmul_add_nat, hmul0, G.zero_add, h2c_mod]
      change G.add x G.zero = x; exact G.add_zero x
    have hBA_eq : ∀ x : Fin n, B (A x) = G.neg (A (B x)) := fun x =>
      G.add_left_cancel ((hAnti x).trans (G.add_neg (A (B x))).symm)
    have hAB2 : ∀ x : Fin n, A (B (A (B x))) = x := fun x => by
      rw [hBA_eq (B x), hB2 x, hA.map_neg, hA2 x, G.neg_neg]
    have hAB_endo : IsAddEndo G (fun x => A (B x)) := fun x y => by
      change A (B (G.add x y)) = G.add (A (B x)) (A (B y)); rw [hB, hA]
    let Ep : Fin n → Fin n := fun x => nsmul G c (G.add x (A (B x)))
    let Em : Fin n → Fin n := fun x => nsmul G c (G.sub x (A (B x)))
    have hEp_endo : IsAddEndo G Ep := fun x y => by
      change nsmul G c (G.add (G.add x y) (A (B (G.add x y)))) = _
      rw [hB, hA, G.add_assoc x y, ← G.add_assoc y (A (B x)), G.add_comm y (A (B x)),
          G.add_assoc (A (B x)) y, ← G.add_assoc x (A (B x)), nsmul_add]
    have hEm_endo : IsAddEndo G Em := fun x y => by
      change nsmul G c (G.sub (G.add x y) (A (B (G.add x y)))) = _
      rw [hB, hA, G.sub_eq (G.add x y), G.neg_add_distrib, G.add_assoc x y,
          ← G.add_assoc y (G.neg (A (B x))), G.add_comm y (G.neg (A (B x))),
          G.add_assoc (G.neg (A (B x))) y, ← G.add_assoc x (G.neg (A (B x))),
          ← G.sub_eq x (A (B x)), ← G.sub_eq y (A (B y)), nsmul_add]
    have hSum : ∀ x : Fin n, G.add (Ep x) (Em x) = x := fun x => by
      change G.add (nsmul G c (G.add x (A (B x)))) (nsmul G c (G.sub x (A (B x)))) = x
      rw [← nsmul_add, G.sub_eq, G.add_assoc x (A (B x)), ← G.add_assoc (A (B x)) x,
          G.add_comm (A (B x)) x, G.add_assoc x (A (B x)), G.add_neg, G.add_zero]
      have h2x : nsmul G c (G.add x x) = nsmul G (2 * c) x := by
        rw [nsmul_add, ← nsmul_add_nat, Nat.two_mul]
      rw [h2x, h2c_id x]
    have hAB_Ep : ∀ x : Fin n, A (B (Ep x)) = Ep x := fun x => by
      change A (B (nsmul G c (G.add x (A (B x))))) = nsmul G c (G.add x (A (B x)))
      rw [hAB_endo.map_nsmul, hB, hA, hAB2 x, G.add_comm]
    have hAB_Em : ∀ x : Fin n, A (B (Em x)) = G.neg (Em x) := fun x => by
      change A (B (nsmul G c (G.sub x (A (B x))))) = G.neg (nsmul G c (G.sub x (A (B x))))
      rw [hAB_endo.map_nsmul, hAB_endo.map_sub, hAB2 x, ← G.neg_sub x (A (B x)),
          ← IsAddEndo.map_neg (fun a b => nsmul_add G c a b)]
    have hEp_Ep : ∀ x : Fin n, Ep (Ep x) = Ep x := fun x => by
      change nsmul G c (G.add (Ep x) (A (B (Ep x)))) = Ep x
      rw [hAB_Ep x, nsmul_add, ← nsmul_add_nat, ← Nat.two_mul, h2c_id]
    have hEm_Em : ∀ x : Fin n, Em (Em x) = Em x := fun x => by
      change nsmul G c (G.sub (Em x) (A (B (Em x)))) = Em x
      rw [hAB_Em x, G.sub_neg, nsmul_add, ← nsmul_add_nat, ← Nat.two_mul, h2c_id]
    have hEp_Em : ∀ x : Fin n, Ep (Em x) = G.zero := fun x => by
      change nsmul G c (G.add (Em x) (A (B (Em x)))) = G.zero
      rw [hAB_Em x, G.add_neg, nsmul_zero]
    have hEm_Ep : ∀ x : Fin n, Em (Ep x) = G.zero := fun x => by
      change nsmul G c (G.sub (Ep x) (A (B (Ep x)))) = G.zero
      rw [hAB_Ep x, G.sub_self, nsmul_zero]
    -- Subgroups `V₊ = {x : Ep x = x}` and `V₋ = {x : Em x = x}`
    let inVp : Fin n → Bool := fun x => decide (Ep x = x)
    let inVm : Fin n → Bool := fun x => decide (Em x = x)
    let sp := cardB n inVp
    let sm := cardB n inVm
    have hsp_pos : 1 ≤ sp := cardB_pos_of_mem (decide_eq_true hEp_endo.map_zero)
    have hsm_pos : 1 ≤ sm := cardB_pos_of_mem (decide_eq_true hEm_endo.map_zero)
    -- Bijection `Fin (sp * sm) ≃ Fin n` → `sp * sm = n`!
    let fwd : Fin (sp * sm) → Fin n := fun z =>
      G.add (enumB n inVp (finPairFst z)) (enumB n inVm (finPairSnd hsm_pos z))
    let bwd : Fin n → Fin (sp * sm) := fun x =>
      finPairEncode (rankB n inVp (Ep x) (decide_eq_true (hEp_Ep x)))
                    (rankB n inVm (Em x) (decide_eq_true (hEm_Em x)))
    have hfwd_bwd : ∀ x : Fin n, fwd (bwd x) = x := fun x => by
      change G.add (enumB n inVp (finPairFst _)) (enumB n inVm (finPairSnd hsm_pos _)) = x
      rw [finPair_fst_encode, finPair_snd_encode, enumB_rankB, enumB_rankB, hSum x]
    have hbwd_fwd : ∀ z : Fin (sp * sm), bwd (fwd z) = z := fun z => by
      let i := finPairFst z
      let j := finPairSnd hsm_pos z
      have hvi : Ep (enumB n inVp i) = enumB n inVp i := of_decide_eq_true (enumB_mem n inVp i)
      have hvj : Em (enumB n inVm j) = enumB n inVm j := of_decide_eq_true (enumB_mem n inVm j)
      have hEp_f : Ep (fwd z) = enumB n inVp i := by
        change Ep (G.add (enumB n inVp i) (enumB n inVm j)) = enumB n inVp i
        rw [hEp_endo, hvi, ← hvj, hEp_Em, G.add_zero]
      have hEm_f : Em (fwd z) = enumB n inVm j := by
        change Em (G.add (enumB n inVp i) (enumB n inVm j)) = enumB n inVm j
        rw [hEm_endo, hvj, ← hvi, hEm_Ep, G.zero_add]
      unfold bwd
      have hr1 := (rankB_congr (decide_eq_true (hEp_Ep (fwd z))) (enumB_mem n inVp i) hEp_f).trans (rankB_enumB n inVp i)
      have hr2 := (rankB_congr (decide_eq_true (hEm_Em (fwd z))) (enumB_mem n inVm j) hEm_f).trans (rankB_enumB n inVm j)
      rw [hr1, hr2, finPair_encode_decode hsm_pos z]
    have hns : sp * sm = n := fin_card_eq_of_bijection fwd bwd hfwd_bwd hbwd_fwd
    -- Bijection `A : V₊ ≃ V₋` (`sp = sm`)!
    have hA_Vp_Vm : ∀ x : Fin n, Ep x = x → Em (A x) = A x := fun x hx => by
      have hABx : A (B x) = x := by rw [← hx]; exact hAB_Ep x
      have hABAx : A (B (A x)) = G.neg (A x) := by
        rw [hBA_eq x, hA.map_neg, hABx]
      change nsmul G c (G.sub (A x) (A (B (A x)))) = A x
      rw [hABAx, G.sub_neg, nsmul_add, ← nsmul_add_nat, ← Nat.two_mul, h2c_id]
    have hA_Vm_Vp : ∀ y : Fin n, Em y = y → Ep (G.neg (A y)) = G.neg (A y) := fun y hy => by
      have hABy : A (B y) = G.neg y := by rw [← hy]; exact hAB_Em y
      have hABAy : A (B (G.neg (A y))) = G.neg (A y) := by
        rw [hB.map_neg, hA.map_neg, hBA_eq y, hABy, G.neg_neg]
      change nsmul G c (G.add (G.neg (A y)) (A (B (G.neg (A y))))) = G.neg (A y)
      rw [hABAy, nsmul_add, ← nsmul_add_nat, ← Nat.two_mul, h2c_id]
    let fA : Fin sp → Fin sm := fun i =>
      rankB n inVm (A (enumB n inVp i)) (decide_eq_true (hA_Vp_Vm _ (of_decide_eq_true (enumB_mem n inVp i))))
    let gA : Fin sm → Fin sp := fun j =>
      rankB n inVp (G.neg (A (enumB n inVm j))) (decide_eq_true (hA_Vm_Vp _ (of_decide_eq_true (enumB_mem n inVm j))))
    have hsp_eq_sm : sp = sm := by
      apply fin_card_eq_of_bijection fA gA
      · intro j
        change rankB n inVm (A (enumB n inVp (gA j))) _ = j
        have heq : A (enumB n inVp (gA j)) = enumB n inVm j := by
          unfold gA; rw [enumB_rankB, hA.map_neg, hA2, G.neg_neg]
        exact (rankB_congr _ (enumB_mem n inVm j) heq).trans (rankB_enumB n inVm j)
      · intro i
        change rankB n inVp (G.neg (A (enumB n inVm (fA i)))) _ = i
        have heq : G.neg (A (enumB n inVm (fA i))) = enumB n inVp i := by
          unfold fA; rw [enumB_rankB, hA2, G.neg_neg]
        exact (rankB_congr _ (enumB_mem n inVp i) heq).trans (rankB_enumB n inVp i)
    -- `V₊` inherits `AbGroup (Fin sp)` of prime exponent `p` → `sp = p ^ d`!
    let GVp : AbGroup (Fin sp) :=
      { zero := rankB n inVp G.zero (decide_eq_true hEp_endo.map_zero)
        add  := fun i j => rankB n inVp (G.add (enumB n inVp i) (enumB n inVp j)) (decide_eq_true (by
          rw [hEp_endo, of_decide_eq_true (enumB_mem n inVp i), of_decide_eq_true (enumB_mem n inVp j)]))
        neg  := fun i => rankB n inVp (G.neg (enumB n inVp i)) (decide_eq_true (by
          rw [hEp_endo.map_neg, of_decide_eq_true (enumB_mem n inVp i)]))
        sub  := fun i j => rankB n inVp (G.sub (enumB n inVp i) (enumB n inVp j)) (decide_eq_true (by
          rw [hEp_endo.map_sub, of_decide_eq_true (enumB_mem n inVp i), of_decide_eq_true (enumB_mem n inVp j)]))
        add_assoc := fun a b c => by apply rankB_congr _ _; rw [enumB_rankB, enumB_rankB]; exact G.add_assoc _ _ _
        add_comm  := fun a b => by apply rankB_congr _ _; exact G.add_comm _ _
        add_zero  := fun a => by
          exact (rankB_congr _ (enumB_mem n inVp a) (by rw [enumB_rankB]; exact G.add_zero _)).trans (rankB_enumB n inVp a)
        zero_add  := fun a => by
          exact (rankB_congr _ (enumB_mem n inVp a) (by rw [enumB_rankB]; exact G.zero_add _)).trans (rankB_enumB n inVp a)
        add_neg   := fun a => by apply rankB_congr _ _; rw [enumB_rankB]; exact G.add_neg _
        sub_eq    := fun a b => by apply rankB_congr _ _; rw [enumB_rankB]; exact G.sub_eq _ _ }
    have hVp_nsmul : ∀ (k : Nat) (i : Fin sp), enumB n inVp (nsmul GVp k i) = nsmul G k (enumB n inVp i) := by
      intro k i; induction k with
      | zero => exact enumB_rankB n inVp G.zero _
      | succ k ihk =>
        change enumB n inVp (rankB n inVp (G.add (enumB n inVp i) (enumB n inVp (nsmul GVp k i))) _) = _
        rw [enumB_rankB, ihk]; rfl
    have hVp_exp : ∀ i : Fin sp, nsmul GVp p i = GVp.zero := fun i => by
      have he : enumB n inVp (nsmul GVp p i) = G.zero := by rw [hVp_nsmul, hExp]
      exact (rankB_enumB n inVp _).symm.trans (rankB_congr (enumB_mem n inVp _) _ he)
    obtain ⟨d, hd⟩ := abGroup_prime_exp_card hodd.1 hsp_pos GVp hVp_exp
    refine ⟨d, ?_⟩
    rw [← hns, ← hsp_eq_sm, hd, ← Nat.pow_add, ← Nat.two_mul]
  · -- Converse: construct a `Cl11SingleAxiom [charPPoly p]` model on `Fin (p ^ (2 * d))` by induction on `d`!
    rintro ⟨d, hnd⟩
    subst hnd
    have hstep : ∀ d : Nat, ∃ (G : AbGroup (Fin (p ^ (2 * d)))) (A B : Fin (p ^ (2 * d)) → Fin (p ^ (2 * d))),
        IsAddEndo G A ∧ IsAddEndo G B ∧
        (∀ x, A (A x) = G.neg x) ∧ (∀ x, B (B x) = x) ∧
        (∀ x, G.add (A (B x)) (B (A x)) = G.zero) ∧
        (∀ x, evalNCPoly G A B (charPPoly p) x = G.zero) := by
      intro d
      induction d with
      | zero =>
        let z1 : Fin 1 := ⟨0, Nat.zero_lt_succ 0⟩
        let G1 : AbGroup (Fin 1) :=
          { zero := z1, add := fun _ _ => z1, neg := fun _ => z1, sub := fun _ _ => z1,
            add_assoc := fun _ _ _ => rfl, add_comm := fun _ _ => rfl,
            add_zero := fun a => Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ a.2)).symm,
            zero_add := fun a => Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ a.2)).symm,
            add_neg := fun _ => rfl, sub_eq := fun _ _ => rfl }
        refine ⟨G1, fun _ => z1, fun _ => z1,
                fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl,
                fun a => Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ a.2)).symm,
                fun _ => rfl, fun _ => ?_⟩
        change G1.add (nsmul G1 p _) G1.zero = G1.zero; rfl
      | succ d ih =>
        obtain ⟨Gd, Ad, Bd, hAd, hBd, hAd2, hBd2, hAntid, hChard⟩ := ih
        -- Transfer `m2_Fp` onto `Fin (p * p)` via `finPairEncode`/`finPairFst`/`finPairSnd`!
        have hpp_pos : 0 < p * p := Nat.mul_pos hp hp
        let Gpp : AbGroup (Fin (p * p)) := prodAbGroup hp (abFin p hp) (abFin p hp)
        let App : Fin (p * p) → Fin (p * p) := fun z =>
          finPairEncode ((abFin p hp).neg (finPairSnd hp z)) (finPairFst z)
        let Bpp : Fin (p * p) → Fin (p * p) := fun z =>
          finPairEncode ((abFin p hp).neg (finPairSnd hp z)) ((abFin p hp).neg (finPairFst z))
        have hApp : IsAddEndo Gpp App := fun u v => by
          dsimp only [Gpp, App, prodAbGroup]
          rw [finPair_fst_encode, finPair_snd_encode, finPair_fst_encode, finPair_snd_encode,
              finPair_fst_encode, finPair_snd_encode, (abFin p hp).neg_add_distrib]
        have hBpp : IsAddEndo Gpp Bpp := fun u v => by
          dsimp only [Gpp, Bpp, prodAbGroup]
          rw [finPair_fst_encode, finPair_snd_encode, finPair_fst_encode, finPair_snd_encode,
              finPair_fst_encode, finPair_snd_encode,
              (abFin p hp).neg_add_distrib, (abFin p hp).neg_add_distrib]
        have hApp2 : ∀ z, App (App z) = Gpp.neg z := fun z => by
          dsimp only [Gpp, App, prodAbGroup]
          rw [finPair_fst_encode, finPair_snd_encode]
        have hBpp2 : ∀ z, Bpp (Bpp z) = z := fun z => by
          dsimp only [Gpp, Bpp, prodAbGroup]
          rw [finPair_fst_encode, finPair_snd_encode, (abFin p hp).neg_neg, (abFin p hp).neg_neg,
              finPair_encode_decode]
        have hAntipp : ∀ z, Gpp.add (App (Bpp z)) (Bpp (App z)) = Gpp.zero := fun z => by
          dsimp only [Gpp, App, Bpp, prodAbGroup]
          rw [finPair_fst_encode, finPair_snd_encode, finPair_fst_encode, finPair_snd_encode,
              finPair_fst_encode, finPair_snd_encode, finPair_fst_encode, finPair_snd_encode,
              (abFin p hp).neg_neg, (abFin p hp).neg_neg, (abFin p hp).add_neg, (abFin p hp).neg_add]
        have hCharpp : ∀ z, evalNCPoly Gpp App Bpp (charPPoly p) z = Gpp.zero := fun z => by
          change Gpp.add (nsmul Gpp p z) Gpp.zero = Gpp.zero
          rw [Gpp.add_zero, nsmul_prodAbGroup]
          have h0 : ∀ u : Fin p, nsmul (abFin p hp) p u = (abFin p hp).zero := fun u =>
            Fin.ext (by rw [nsmul_abFin]; exact Nat.mul_mod_right p u.1)
          rw [h0, h0]; rfl
        -- Product onto `Fin (p ^ (2 * d) * (p * p))`, which equals `Fin (p ^ (2 * (d + 1)))`!
        have heq_pow : p ^ (2 * d) * (p * p) = p ^ (2 * (d + 1)) := by
          rw [Nat.mul_add, Nat.mul_one, Nat.pow_add, Nat.pow_succ, Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
        let Gprod := prodAbGroup hpp_pos Gd Gpp
        let Aprod : Fin (p ^ (2 * d) * (p * p)) → Fin (p ^ (2 * d) * (p * p)) := fun u =>
          finPairEncode (Ad (finPairFst u)) (App (finPairSnd hpp_pos u))
        let Bprod : Fin (p ^ (2 * d) * (p * p)) → Fin (p ^ (2 * d) * (p * p)) := fun u =>
          finPairEncode (Bd (finPairFst u)) (Bpp (finPairSnd hpp_pos u))
        have hAp : IsAddEndo Gprod Aprod := fun u v => by
          dsimp only [Gprod, Aprod, prodAbGroup]
          rw [finPair_fst_encode, finPair_snd_encode, finPair_fst_encode, finPair_snd_encode,
              finPair_fst_encode, finPair_snd_encode, hAd, hApp]
        have hBp : IsAddEndo Gprod Bprod := fun u v => by
          dsimp only [Gprod, Bprod, prodAbGroup]
          rw [finPair_fst_encode, finPair_snd_encode, finPair_fst_encode, finPair_snd_encode,
              finPair_fst_encode, finPair_snd_encode, hBd, hBpp]
        have hAp2 : ∀ u, Aprod (Aprod u) = Gprod.neg u := fun u => by
          change finPairEncode (Ad (finPairFst _)) (App (finPairSnd hpp_pos _)) = _
          rw [finPair_fst_encode, finPair_snd_encode, hAd2, hApp2]; rfl
        have hBp2 : ∀ u, Bprod (Bprod u) = u := fun u => by
          change finPairEncode (Bd (finPairFst _)) (Bpp (finPairSnd hpp_pos _)) = u
          rw [finPair_fst_encode, finPair_snd_encode, hBd2, hBpp2, finPair_encode_decode]
        have hAntip : ∀ u, Gprod.add (Aprod (Bprod u)) (Bprod (Aprod u)) = Gprod.zero := fun u => by
          change finPairEncode (Gd.add (finPairFst _) (finPairFst _))
                               (Gpp.add (finPairSnd hpp_pos _) (finPairSnd hpp_pos _)) = _
          unfold Aprod Bprod
          rw [finPair_fst_encode, finPair_snd_encode, finPair_fst_encode, finPair_snd_encode,
              finPair_fst_encode, finPair_snd_encode, finPair_fst_encode, finPair_snd_encode,
              hAntid, hAntipp]; rfl
        have hCharp : ∀ u, evalNCPoly Gprod Aprod Bprod (charPPoly p) u = Gprod.zero := fun u => by
          rw [evalNCPoly_prod hpp_pos Gd Gpp Ad Bd App Bpp (charPPoly p) u, hChard, hCharpp]; rfl
        exact heq_pow ▸ ⟨Gprod, Aprod, Bprod, hAp, hBp, hAp2, hBp2, hAntip, hCharp⟩
    obtain ⟨G, A, B, hA, hB, hA2, hB2, hAnti, hChar⟩ := hstep d
    refine ⟨fun a b => G.add (A a) (B b), ?_⟩
    apply (clifford_cl11_single_axiom_realization ⟨0, hn⟩ [charPPoly p] (fun a b => G.add (A a) (B b))).mpr
    refine ⟨G, A, B, hA, hB, fun _ _ => rfl, hA2, hB2, hAnti, ?_⟩
    intro q hq x
    cases hq with
    | head => exact hChar x
    | tail _ hm => cases hm

/-! ### Section 3.6: General Characteristic-2 Nilpotent-Diagonal Compiler & `M₃(𝔽₂)` / Klein Simple Group `PSL₂(𝔽₇)` -/

/-- Build the folded defect list for the general characteristic-2 nilpotent-diagonal
    non-commutative single-axiom compiler (`A^k = I`, `B^m = I`, `(A + B)² = 0`, `2x = 0`,
    plus arbitrary non-commutative ideal relations `extraRels ⊆ ℤ⟨A, B⟩`).
    Here `e := (w*w)*(w*w)`, `R u := u*e`, `L u := e*u`, and
    `op a b := star (iter R (k - 1) a) (iter L (m - 1) b)`. -/
def nilpChar2Defect {α : Type} (k m : Nat) (extraRels : List NCPoly)
    (star : α → α → α) (w : α) : Defect α :=
  let e := star (star w w) (star w w)
  let R : α → α := fun u => star u e
  let L : α → α := fun u => star e u
  let op : α → α → α := fun a b => star (iter R (k - 1) a) (iter L (m - 1) b)
  let z₀ := op w w
  let S : α → α := fun u => op (R u) (op z₀ (L u))
  let dBilin : Defect α :=
    { ι := α × α
      P := fun ab => op (star ab.1 ab.2) (op (R ab.1) (op z₀ (L ab.2)))
      Q := fun _  => op (star e e) (op (R e) (op z₀ (L e)))
      s := (e, e), hs := rfl }
  let dAddR : Defect α :=
    { ι := α × α
      P := fun ab => op (R (op ab.1 ab.2)) (R ab.1)
      Q := fun ab => op (R (op ab.2 ab.2)) (R ab.2)
      s := (w, w), hs := rfl }
  let dAddL : Defect α :=
    { ι := α × α
      P := fun ab => op (L (op ab.1 ab.2)) (L ab.1)
      Q := fun ab => op (L (op ab.2 ab.2)) (L ab.2)
      s := (w, w), hs := rfl }
  let dChar2 : Defect α :=
    { ι := α
      P := fun a => op (op z₀ a) a
      Q := fun _ => op (op z₀ z₀) z₀
      s := z₀, hs := rfl }
  let dNilp : Defect α :=
    { ι := α
      P := fun a => S (S a)
      Q := fun _ => S (S z₀)
      s := z₀, hs := rfl }
  let dExtras : List (Defect α) := extraRels.map fun p =>
    { ι := α
      P := fun a => magmaEvalNCPoly op z₀ R L p a
      Q := fun _ => magmaEvalNCPoly op z₀ R L p z₀
      s := z₀, hs := rfl }
  foldDefects op w ([dBilin, dAddR, dAddL, dChar2, dNilp] ++ dExtras)

/-- **THE GENERAL CHARACTERISTIC-2 NILPOTENT-DIAGONAL NON-COMMUTATIVE SINGLE AXIOM:**
    One single universal pure-magma identity realizing any characteristic-2 non-commutative
    algebra generated by finite-order units `A^k = I`, `B^m = I` with nilpotent diagonal
    `(A + B)² = 0` and arbitrary non-commutative ideal relations `extraRels`. -/
def NilpChar2SingleAxiom (k m : Nat) (extraRels : List NCPoly)
    {α : Type} (star : α → α → α) : Prop :=
  ∀ w : α,
    let e := star (star w w) (star w w)
    let op : α → α → α := fun a b => star (iter (fun u => star u e) (k - 1) a)
                                          (iter (fun u => star e u) (m - 1) b)
    let D := nilpChar2Defect k m extraRels star w
    MasterAbelianFusionLaw op D.P D.Q

private theorem iter_fix {α : Type} {f : α → α} {x : α} (hx : f x = x) :
    ∀ n : Nat, iter f n x = x
  | 0     => rfl
  | n + 1 => by change f (iter f n x) = x; rw [iter_fix hx n, hx]

private theorem iter_congr {α : Type} {f g : α → α} (h : ∀ u, f u = g u) :
    ∀ (n : Nat) (x : α), iter f n x = iter g n x
  | 0,     _ => rfl
  | n + 1, x => by change f (iter f n x) = g (iter g n x); rw [iter_congr h n x, h]

private theorem iter_zero_of_endo {α : Type} (G : AbGroup α) {f : α → α} (hf : IsAddEndo G f) :
    ∀ n : Nat, iter f n G.zero = G.zero
  | 0     => rfl
  | n + 1 => by change f (iter f n G.zero) = G.zero; rw [iter_zero_of_endo G hf n, hf.map_zero]

/-- **THEOREM 3.7 — GENERAL CHARACTERISTIC-2 NILPOTENT-DIAGONAL NON-COMMUTATIVE REALIZATION:**
    For any `1 ≤ k`, `1 ≤ m`, any nonempty magma `(α, star)` (witness `w₀ : α`), and any finite
    list `extraRels : List NCPoly`, `NilpChar2SingleAxiom k m extraRels star` holds **if and only if**
    there exist an Abelian group `G : AbGroup α` of characteristic 2 and additive endomorphisms
    `A, B : α → α` such that:
    1. `∀ x, G.add x x = G.zero` (characteristic 2),
    2. `∀ a b, star a b = G.add (A a) (B b)` (exact zero-constant linearity!),
    3. `∀ x, iter A k x = x` (`A^k = I`),
    4. `∀ x, iter B m x = x` (`B^m = I`),
    5. `∀ x, G.add (A (G.add (A x) (B x))) (B (G.add (A x) (B x))) = G.zero` (`(A + B)² = 0`),
    6. `∀ p ∈ extraRels, ∀ x, evalNCPoly G A B p x = G.zero`. -/
theorem nilp_char2_single_axiom_realization {α : Type} (w₀ : α)
    {k m : Nat} (hk : 1 ≤ k) (hm : 1 ≤ m)
    (extraRels : List NCPoly) (star : α → α → α) :
    NilpChar2SingleAxiom k m extraRels star ↔
    ∃ (G : AbGroup α) (A B : α → α),
      IsAddEndo G A ∧ IsAddEndo G B ∧
      (∀ x : α, G.add x x = G.zero) ∧
      (∀ a b : α, star a b = G.add (A a) (B b)) ∧
      (∀ x : α, iter A k x = x) ∧
      (∀ x : α, iter B m x = x) ∧
      (∀ x : α, G.add (A (G.add (A x) (B x))) (B (G.add (A x) (B x))) = G.zero) ∧
      (∀ p ∈ extraRels, ∀ x : α, evalNCPoly G A B p x = G.zero) := by
  have hk_succ : (k - 1) + 1 = k := Nat.sub_add_cancel hk
  have hm_succ : (m - 1) + 1 = m := Nat.sub_add_cancel hm
  constructor
  · intro hAx
    let e := star (star w₀ w₀) (star w₀ w₀)
    let R : α → α := fun u => star u e
    let L : α → α := fun u => star e u
    let op : α → α → α := fun a b => star (iter R (k - 1) a) (iter L (m - 1) b)
    let D := nilpChar2Defect k m extraRels star w₀
    have ⟨hT, hDef⟩ := (master_abelian_fusion op D.P D.Q D.s D.hs).mp (hAx w₀)
    let G := tarskiToAbGroup op w₀ hT
    let z₀ : α := op w₀ w₀
    have hAll := (foldDefects_iff G w₀ _).mp hDef
    -- Extract the 5 base defects
    have hBilin : ∀ a b : α, G.sub (star a b) (G.add (R a) (L b)) = G.sub (star e e) (G.add (R e) (L e)) := by
      have h0 := hAll _ (List.Mem.head _)
      intro a b
      have h := h0 (a, b)
      change G.sub (star a b) (G.sub (R a) (G.sub G.zero (L b))) =
             G.sub (star e e) (G.sub (R e) (G.sub G.zero (L e))) at h
      rw [G.zero_sub, G.sub_neg, G.zero_sub, G.sub_neg] at h
      exact h
    have hAddR : ∀ a b : α, G.sub (R (G.sub a b)) (R a) = G.sub (R (G.sub b b)) (R b) := by
      have h0 := hAll _ (List.Mem.tail _ (List.Mem.head _))
      intro a b; exact h0 (a, b)
    have hAddL : ∀ a b : α, G.sub (L (G.sub a b)) (L a) = G.sub (L (G.sub b b)) (L b) := by
      have h0 := hAll _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
      intro a b; exact h0 (a, b)
    have hChar2 : ∀ x : α, G.add x x = G.zero := by
      have h0 := hAll _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))
      intro x
      have h := h0 x
      change G.sub (G.sub G.zero x) x = G.sub (G.sub G.zero G.zero) G.zero at h
      rw [G.zero_sub, G.sub_eq, ← G.neg_add_distrib, G.sub_self, G.sub_self] at h
      have h' := congrArg G.neg h
      rw [G.neg_neg, G.neg_zero] at h'
      exact h'
    have hNegSelf : ∀ x : α, G.neg x = x := fun x =>
      G.add_left_cancel ((G.add_neg x).trans (hChar2 x).symm)
    have hSubAdd : ∀ a b : α, G.sub a b = G.add a b := fun a b => by
      rw [G.sub_eq, hNegSelf b]
    have hNilpRaw : ∀ a : α,
        G.add (R (G.add (R a) (L a))) (L (G.add (R a) (L a))) =
        G.add (R (G.add (R G.zero) (L G.zero))) (L (G.add (R G.zero) (L G.zero))) := by
      have h0 := hAll _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))
      intro a
      have h := h0 a
      change G.sub (R (G.sub (R a) (G.sub G.zero (L a)))) (G.sub G.zero (L (G.sub (R a) (G.sub G.zero (L a))))) =
             G.sub (R (G.sub (R G.zero) (G.sub G.zero (L G.zero)))) (G.sub G.zero (L (G.sub (R G.zero) (G.sub G.zero (L G.zero))))) at h
      rw [G.zero_sub, G.sub_neg, G.zero_sub, G.sub_neg, G.zero_sub, G.sub_neg, G.zero_sub, G.sub_neg] at h
      exact h
    -- Linear parts `A₀, B₀`
    let A₀ : α → α := fun u => G.sub (R u) (R G.zero)
    let B₀ : α → α := fun u => G.sub (L u) (L G.zero)
    have hA₀ : IsAddEndo G A₀ := isAddEndo_of_sub_defect G R hAddR
    have hB₀ : IsAddEndo G B₀ := isAddEndo_of_sub_defect G L hAddL
    have hR_eq : ∀ u : α, R u = G.add (A₀ u) (R G.zero) := fun u => (G.sub_add_cancel (R u) (R G.zero)).symm
    have hL_eq : ∀ u : α, L u = G.add (B₀ u) (L G.zero) := fun u => (G.sub_add_cancel (L u) (L G.zero)).symm
    let k0 := G.sub (star e e) (G.add (R e) (L e))
    let c := G.add (G.add (R G.zero) (L G.zero)) k0
    have hStarAff : ∀ a b : α, star a b = G.add (G.add (A₀ a) (B₀ b)) c := fun a b => by
      have h1 := congrArg (fun t => G.add t (G.add (R a) (L b))) (hBilin a b)
      rw [G.sub_add_cancel, G.add_comm k0] at h1
      rw [h1, hR_eq a, hL_eq b]
      rw [G.add_assoc (A₀ a) (R G.zero), ← G.add_assoc (R G.zero) (B₀ b),
          G.add_comm (R G.zero) (B₀ b), G.add_assoc (B₀ b) (R G.zero),
          ← G.add_assoc (A₀ a) (B₀ b), G.add_assoc (G.add (A₀ a) (B₀ b))]
    -- Deduce `(A₀ + B₀)² = 0` from `hNilpRaw`
    have hNilp : ∀ x : α, G.add (A₀ (G.add (A₀ x) (B₀ x))) (B₀ (G.add (A₀ x) (B₀ x))) = G.zero := fun x => by
      have h := hNilpRaw x
      let s0 := G.add (R G.zero) (L G.zero)
      have hS : G.add (R x) (L x) = G.add (G.add (A₀ x) (B₀ x)) s0 := by
        rw [hR_eq x, hL_eq x, G.add_assoc (A₀ x) (R G.zero), ← G.add_assoc (R G.zero) (B₀ x),
            G.add_comm (R G.zero) (B₀ x), G.add_assoc (B₀ x) (R G.zero), ← G.add_assoc (A₀ x) (B₀ x)]
      have hRS : R (G.add (R x) (L x)) = G.add (A₀ (G.add (A₀ x) (B₀ x))) (R s0) := by
        rw [hS, hR_eq (G.add (G.add (A₀ x) (B₀ x)) s0), hA₀, G.add_assoc, ← hR_eq s0]
      have hLS : L (G.add (R x) (L x)) = G.add (B₀ (G.add (A₀ x) (B₀ x))) (L s0) := by
        rw [hS, hL_eq (G.add (G.add (A₀ x) (B₀ x)) s0), hB₀, G.add_assoc, ← hL_eq s0]
      rw [hRS, hLS] at h
      rw [G.add_assoc (A₀ (G.add (A₀ x) (B₀ x))) (R s0), ← G.add_assoc (R s0) (B₀ (G.add (A₀ x) (B₀ x))),
          G.add_comm (R s0) (B₀ (G.add (A₀ x) (B₀ x))), G.add_assoc (B₀ (G.add (A₀ x) (B₀ x))) (R s0),
          ← G.add_assoc (A₀ (G.add (A₀ x) (B₀ x))) (B₀ (G.add (A₀ x) (B₀ x)))] at h
      have h' : G.add (G.add (A₀ (G.add (A₀ x) (B₀ x))) (B₀ (G.add (A₀ x) (B₀ x)))) (G.add (R s0) (L s0)) =
                G.add G.zero (G.add (R s0) (L s0)) := by rw [G.zero_add]; exact h
      exact G.add_right_cancel h'
    -- **AUTOMATIC COLLAPSE `e = G.zero` VIA `origin_e_automatic_linearity` + `iter_fix`!**
    have ⟨hConst_e, hIdemp_e, _, _, _, _, _⟩ :=
      origin_e_automatic_linearity G hA₀ hB₀ c hStarAff hNilp
    have he_idemp : star e e = e := by
      have h := hConst_e w₀
      change e = G.add (G.add (A₀ c) (B₀ c)) c at h
      rw [h]; exact hIdemp_e
    have he_zero : e = G.zero := by
      have h1 : op e e = G.zero := G.sub_self e
      have h2 : op e e = e := by
        change star (iter R (k - 1) e) (iter L (m - 1) e) = e
        rw [iter_fix (f := R) (x := e) he_idemp (k - 1),
            iter_fix (f := L) (x := e) he_idemp (m - 1), he_idemp]
      rw [h2] at h1; exact h1
    have hR0 : R G.zero = G.zero := by change star G.zero e = G.zero; rw [← he_zero, he_idemp]
    have hL0 : L G.zero = G.zero := by change star e G.zero = G.zero; rw [← he_zero, he_idemp]
    have hRe_eq : ∀ u : α, R u = A₀ u := fun u => by rw [hR_eq u, hR0, G.add_zero]
    have hLe_eq : ∀ u : α, L u = B₀ u := fun u => by rw [hL_eq u, hL0, G.add_zero]
    have hc_zero : c = G.zero := by
      have h0 := hStarAff G.zero G.zero
      rw [hA₀.map_zero, hB₀.map_zero, G.add_zero, G.zero_add] at h0
      have hs00 : star G.zero G.zero = G.zero := by rw [← he_zero, he_idemp]
      exact h0.symm.trans hs00
    have hStar : ∀ a b : α, star a b = G.add (A₀ a) (B₀ b) := fun a b => by
      rw [hStarAff a b, hc_zero, G.add_zero]
    -- **FREE EXTRACTION OF `A₀^k = I` AND `B₀^m = I` FROM `op a b = G.sub a b = G.add a b`!**
    have hop_eq : ∀ a b : α, G.add a b = G.add (iter A₀ k a) (iter B₀ m b) := fun a b => by
      rw [← hSubAdd a b]
      change op a b = _
      change star (iter R (k - 1) a) (iter L (m - 1) b) = _
      rw [hStar, iter_congr hRe_eq (k - 1) a, iter_congr hLe_eq (m - 1) b]
      have ha : A₀ (iter A₀ (k - 1) a) = iter A₀ k a := by rw [← hk_succ]; rfl
      have hb : B₀ (iter B₀ (m - 1) b) = iter B₀ m b := by rw [← hm_succ]; rfl
      rw [ha, hb]
    have hAk : ∀ x : α, iter A₀ k x = x := fun x => by
      have h := hop_eq x G.zero
      rw [G.add_zero, iter_zero_of_endo G hB₀ m, G.add_zero] at h
      exact h.symm
    have hBm : ∀ x : α, iter B₀ m x = x := fun x => by
      have h := hop_eq G.zero x
      rw [G.zero_add, iter_zero_of_endo G hA₀ k, G.zero_add] at h
      exact h.symm
    -- Extract all extra non-commutative polynomial relations
    have hExtras : ∀ p ∈ extraRels, ∀ x : α, evalNCPoly G A₀ B₀ p x = G.zero := by
      intro p hp x
      let S : α → α := fun u => op (R u) (op z₀ (L u))
      let dBilin : Defect α :=
        { ι := α × α
          P := fun ab => op (star ab.1 ab.2) (op (R ab.1) (op z₀ (L ab.2)))
          Q := fun _  => op (star e e) (op (R e) (op z₀ (L e)))
          s := (e, e), hs := rfl }
      let dAddR : Defect α :=
        { ι := α × α
          P := fun ab => op (R (op ab.1 ab.2)) (R ab.1)
          Q := fun ab => op (R (op ab.2 ab.2)) (R ab.2)
          s := (w₀, w₀), hs := rfl }
      let dAddL : Defect α :=
        { ι := α × α
          P := fun ab => op (L (op ab.1 ab.2)) (L ab.1)
          Q := fun ab => op (L (op ab.2 ab.2)) (L ab.2)
          s := (w₀, w₀), hs := rfl }
      let dChar2 : Defect α :=
        { ι := α, P := fun a => op (op z₀ a) a, Q := fun _ => op (op z₀ z₀) z₀, s := z₀, hs := rfl }
      let dNilp : Defect α :=
        { ι := α, P := fun a => S (S a), Q := fun _ => S (S z₀), s := z₀, hs := rfl }
      let mkExtra : NCPoly → Defect α := fun q =>
        { ι := α
          P := fun a => magmaEvalNCPoly op z₀ R L q a
          Q := fun _ => magmaEvalNCPoly op z₀ R L q z₀
          s := z₀, hs := rfl }
      have hmem : mkExtra p ∈ ([dBilin, dAddR, dAddL, dChar2, dNilp] ++ extraRels.map mkExtra) :=
        List.mem_append_right _ (list_mem_map_of_mem mkExtra hp)
      have hmp := hAll _ hmem x
      change magmaEvalNCPoly G.sub G.zero R L p x = magmaEvalNCPoly G.sub G.zero R L p G.zero at hmp
      rw [magmaEvalNCPoly_eq_evalNCPoly G (fun _ _ => rfl) rfl hRe_eq hLe_eq p x,
          magmaEvalNCPoly_eq_evalNCPoly G (fun _ _ => rfl) rfl hRe_eq hLe_eq p G.zero,
          evalNCPoly_zero_arg G hA₀ hB₀ p] at hmp
      exact hmp
    exact ⟨G, A₀, B₀, hA₀, hB₀, hChar2, hStar, hAk, hBm, hNilp, hExtras⟩
  · -- Converse!
    rintro ⟨G, A, B, hA, hB, hChar2, hStar, hAk, hBm, hNilp, hExtras⟩
    intro w
    let e := star (star w w) (star w w)
    let R : α → α := fun u => star u e
    let L : α → α := fun u => star e u
    let op : α → α → α := fun a b => star (iter R (k - 1) a) (iter L (m - 1) b)
    have hNegSelf : ∀ x : α, G.neg x = x := fun x =>
      G.add_left_cancel ((G.add_neg x).trans (hChar2 x).symm)
    have hSubAdd : ∀ a b : α, G.sub a b = G.add a b := fun a b => by rw [G.sub_eq, hNegSelf b]
    have he : e = G.zero := by
      change star (star w w) (star w w) = G.zero
      rw [hStar w w, hStar (G.add (A w) (B w)) (G.add (A w) (B w))]; exact hNilp w
    have hRe : ∀ u : α, R u = A u := fun u => by
      change star u e = A u; rw [he, hStar u G.zero, hB.map_zero, G.add_zero]
    have hLe : ∀ u : α, L u = B u := fun u => by
      change star e u = B u; rw [he, hStar G.zero u, hA.map_zero, G.zero_add]
    have hSub : ∀ a b : α, op a b = G.sub a b := fun a b => by
      change star (iter R (k - 1) a) (iter L (m - 1) b) = G.sub a b
      rw [hStar, iter_congr hRe (k - 1) a, iter_congr hLe (m - 1) b]
      have ha : A (iter A (k - 1) a) = iter A k a := by rw [← hk_succ]; rfl
      have hb : B (iter B (m - 1) b) = iter B m b := by rw [← hm_succ]; rfl
      rw [ha, hb, hAk a, hBm b, hSubAdd]
    let D := nilpChar2Defect k m extraRels star w
    change MasterAbelianFusionLaw op D.P D.Q
    apply (master_abelian_fusion op D.P D.Q D.s D.hs).mpr
    have hT : TarskiLaw op := tarskiLaw_congr (fun a b => (hSub a b).symm) (abGroup_to_tarski G)
    refine ⟨hT, ?_⟩
    let G' := tarskiToAbGroup op w hT
    apply (foldDefects_iff G' w _).mpr
    intro X hmem
    have hz0 : op w w = G.zero := by rw [hSub, G.sub_self]
    cases hmem with
    | head =>
      rintro ⟨a, b⟩
      change op (star a b) (op (R a) (op (op w w) (L b))) =
             op (star e e) (op (R e) (op (op w w) (L e)))
      rw [hz0, hSub, hSub, hSub, hSub, hSub, hSub, G.zero_sub, G.sub_neg, G.zero_sub, G.sub_neg,
          hRe a, hLe b, hRe e, hLe e, hStar a b, hStar e e, G.sub_self, G.sub_self]
    | tail _ hm1 =>
      cases hm1 with
      | head =>
        rintro ⟨a, b⟩
        change op (R (op a b)) (R a) = op (R (op b b)) (R b)
        rw [hSub, hSub, hSub, hSub, hRe, hRe, hRe, hRe, G.sub_self, hA.map_sub, hA.map_zero,
            G.sub_eq (G.sub (A a) (A b)) (A a), G.sub_eq (A a) (A b),
            G.add_comm (A a) (G.neg (A b)), G.add_assoc, G.add_neg, G.add_zero, G.zero_sub]
      | tail _ hm2 =>
        cases hm2 with
        | head =>
          rintro ⟨a, b⟩
          change op (L (op a b)) (L a) = op (L (op b b)) (L b)
          rw [hSub, hSub, hSub, hSub, hLe, hLe, hLe, hLe, G.sub_self, hB.map_sub, hB.map_zero,
              G.sub_eq (G.sub (B a) (B b)) (B a), G.sub_eq (B a) (B b),
              G.add_comm (B a) (G.neg (B b)), G.add_assoc, G.add_neg, G.add_zero, G.zero_sub]
        | tail _ hm3 =>
          cases hm3 with
          | head =>
            intro a
            change op (op (op w w) a) a = op (op (op w w) (op w w)) (op w w)
            rw [hz0, hSub, hSub, hSub, hSub, G.zero_sub, hSubAdd, hNegSelf, hChar2 a,
                G.sub_self, G.sub_self]
          | tail _ hm4 =>
            cases hm4 with
            | head =>
              intro a
              change op (R (op (R a) (op (op w w) (L a)))) (op (op w w) (L (op (R a) (op (op w w) (L a))))) =
                     op (R (op (R (op w w)) (op (op w w) (L (op w w)))))
                        (op (op w w) (L (op (R (op w w)) (op (op w w) (L (op w w))))))
              rw [hz0, hSub, hSub, hSub, hSub, hSub, hSub, hSub, hSub,
                  G.zero_sub, G.sub_neg, G.zero_sub, G.sub_neg, G.zero_sub, G.sub_neg, G.zero_sub, G.sub_neg,
                  hRe, hLe, hRe, hLe, hRe, hLe, hRe, hLe, hNilp a, hNilp G.zero]
            | tail _ hm5 =>
              have ⟨p, hp, hX⟩ := list_mem_of_mem_map _ hm5
              subst hX
              intro a
              change magmaEvalNCPoly op (op w w) R L p a = magmaEvalNCPoly op (op w w) R L p (op w w)
              rw [magmaEvalNCPoly_eq_evalNCPoly G hSub hz0 hRe hLe p a,
                  magmaEvalNCPoly_eq_evalNCPoly G hSub hz0 hRe hLe p (op w w),
                  hz0, hExtras p hp a, evalNCPoly_zero_arg G hA hB p]

/-! #### Instantiation on `M₃(𝔽₂)` / Klein Simple Group `GL₃(𝔽₂) ≅ PSL₂(𝔽₇)` (Exact Spectrum `{8^d}`!) -/

/-- The 9 explicit `ℤ⟨A, B⟩` non-commutative polynomials realizing the 9 standard matrix units
    `E_ij` of `M₃(𝔽₂)` from `A = [[1,0,1],[1,1,0],[1,0,0]]` (order 3) and
    `B = [[1,1,1],[1,1,0],[1,0,0]]` (order 7), with `A + B = E₁₂` (`(A + B)² = 0`)! -/
def m3E11 : NCPoly := [(1, [false]), (1, [true]), (1, [false, false]), (1, [true, false])]
def m3E12 : NCPoly := [(1, [false]), (1, [true])]
def m3E13 : NCPoly := [(1, [true]), (1, [false, false, true]), (1, [false, true, false])]
def m3E21 : NCPoly := [(1, [true]), (1, [false, true]), (1, [true, false]),
                       (1, [false, false, true]), (1, [false, true, false]),
                       (1, [false, false, true, false])]
def m3E22 : NCPoly := [(1, []), (1, [false]), (1, [true]), (1, [false, false]),
                       (1, [false, true]), (1, [false, false, true])]
def m3E23 : NCPoly := [(1, [true, false]), (1, [false, true, false]), (1, [false, false, true, false])]
def m3E31 : NCPoly := [(1, []), (1, [false]), (1, [false, false, true]), (1, [false, false, true, false])]
def m3E32 : NCPoly := [(1, []), (1, [false, false, true])]
def m3E33 : NCPoly := [(1, [false, true]), (1, [true, false]), (1, [false, false, true])]

/-- The 13 symbolic Peirce/matrix-unit relations for `M₃(𝔽₂)` (note `E₁₁ + E₂₂ + E₃₃ = I`
    already holds identically in EVERY char-2 algebra!). -/
def m3f2ExtraRels : List NCPoly :=
  [ ncPolyAdd (ncPolyMul m3E11 m3E11) m3E11,  -- E₁₁² = E₁₁
    ncPolyAdd (ncPolyMul m3E22 m3E22) m3E22,  -- E₂₂² = E₂₂
    ncPolyAdd (ncPolyMul m3E33 m3E33) m3E33,  -- E₃₃² = E₃₃
    ncPolyMul m3E11 m3E22,                    -- E₁₁ E₂₂ = 0
    ncPolyMul m3E22 m3E11,                    -- E₂₂ E₁₁ = 0
    ncPolyMul m3E11 m3E33,                    -- E₁₁ E₃₃ = 0
    ncPolyMul m3E33 m3E11,                    -- E₃₃ E₁₁ = 0
    ncPolyMul m3E22 m3E33,                    -- E₂₂ E₃₃ = 0
    ncPolyMul m3E33 m3E22,                    -- E₃₃ E₂₂ = 0
    ncPolyAdd (ncPolyMul m3E12 m3E21) m3E11,  -- E₁₂ E₂₁ = E₁₁
    ncPolyAdd (ncPolyMul m3E21 m3E12) m3E22,  -- E₂₁ E₁₂ = E₂₂
    ncPolyAdd (ncPolyMul m3E13 m3E31) m3E11,  -- E₁₃ E₃₁ = E₁₁
    ncPolyAdd (ncPolyMul m3E31 m3E13) m3E33 ] -- E₃₁ E₁₃ = E₃₃

/-- **THE `M₃(𝔽₂)` / `PSL₂(𝔽₇)` SINGLE PURE-MAGMA IDENTITY:**
    One single universal binary identity whose finite spectrum is **EXACTLY `{8^d : d ≥ 0}`**
    and whose order-8 model generates all 512 matrices of `M₃(𝔽₂)` and the Klein simple group
    `GL₃(𝔽₂) ≅ PSL₂(𝔽₇)` of order 168! -/
def M3F2SingleAxiom {α : Type} (star : α → α → α) : Prop :=
  NilpChar2SingleAxiom 3 7 m3f2ExtraRels star

/-! ##### Concrete Order-8 `𝔽₂³` Witness on `Fin 8` -/

private def f2Bit0 (v : Fin 8) : Nat := v.1 % 2
private def f2Bit1 (v : Fin 8) : Nat := (v.1 / 2) % 2
private def f2Bit2 (v : Fin 8) : Nat := (v.1 / 4) % 2

private def packF2_3 (b0 b1 b2 : Nat) : Fin 8 :=
  ⟨b0 % 2 + 2 * (b1 % 2) + 4 * (b2 % 2), by
    have h0 : b0 % 2 ≤ 1 := Nat.le_of_lt_succ (Nat.mod_lt b0 (by decide))
    have h1 : b1 % 2 ≤ 1 := Nat.le_of_lt_succ (Nat.mod_lt b1 (by decide))
    have h2 : b2 % 2 ≤ 1 := Nat.le_of_lt_succ (Nat.mod_lt b2 (by decide))
    have h1' : 2 * (b1 % 2) ≤ 2 := Nat.mul_le_mul_left 2 h1
    have h2' : 4 * (b2 % 2) ≤ 4 := Nat.mul_le_mul_left 4 h2
    exact Nat.lt_succ_of_le (Nat.add_le_add (Nat.add_le_add h0 h1') h2')⟩

def abF2_3 : AbGroup (Fin 8) where
  zero := ⟨0, by decide⟩
  add u v := packF2_3 (f2Bit0 u + f2Bit0 v) (f2Bit1 u + f2Bit1 v) (f2Bit2 u + f2Bit2 v)
  neg u   := u
  sub u v := packF2_3 (f2Bit0 u + f2Bit0 v) (f2Bit1 u + f2Bit1 v) (f2Bit2 u + f2Bit2 v)
  add_assoc := by decide
  add_comm  := by decide
  add_zero  := by decide
  zero_add  := by decide
  add_neg   := by decide
  sub_eq _ _ := rfl

/-- Order-3 matrix `A = [[1,0,1],[1,1,0],[1,0,0]]` on `𝔽₂³`. -/
def m3A (v : Fin 8) : Fin 8 :=
  packF2_3 (f2Bit0 v + f2Bit2 v) (f2Bit0 v + f2Bit1 v) (f2Bit0 v)

/-- Order-7 matrix `B = [[1,1,1],[1,1,0],[1,0,0]]` on `𝔽₂³` (`A + B = E₁₂`, `(A + B)² = 0`). -/
def m3B (v : Fin 8) : Fin 8 :=
  packF2_3 (f2Bit0 v + f2Bit1 v + f2Bit2 v) (f2Bit0 v + f2Bit1 v) (f2Bit0 v)

def m3f2Star (u v : Fin 8) : Fin 8 :=
  abF2_3.add (m3A u) (m3B v)

/-- Standard matrix unit `E_{ij}` acting on `Fin 8 ≅ 𝔽₂³` (`i, j ∈ {1, 2, 3}`). -/
def stdM3Unit (i j : Fin 3) (v : Fin 8) : Fin 8 :=
  let src := match j.1 with | 0 => f2Bit0 v | 1 => f2Bit1 v | _ => f2Bit2 v
  match i.1 with
  | 0 => packF2_3 src 0 0
  | 1 => packF2_3 0 src 0
  | _ => packF2_3 0 0 src

private theorem evalNCPoly_m3E11 : ∀ v : Fin 8, evalNCPoly abF2_3 m3A m3B m3E11 v = stdM3Unit ⟨0, by decide⟩ ⟨0, by decide⟩ v := by decide
private theorem evalNCPoly_m3E12 : ∀ v : Fin 8, evalNCPoly abF2_3 m3A m3B m3E12 v = stdM3Unit ⟨0, by decide⟩ ⟨1, by decide⟩ v := by decide
private theorem evalNCPoly_m3E13 : ∀ v : Fin 8, evalNCPoly abF2_3 m3A m3B m3E13 v = stdM3Unit ⟨0, by decide⟩ ⟨2, by decide⟩ v := by decide
private theorem evalNCPoly_m3E21 : ∀ v : Fin 8, evalNCPoly abF2_3 m3A m3B m3E21 v = stdM3Unit ⟨1, by decide⟩ ⟨0, by decide⟩ v := by decide
private theorem evalNCPoly_m3E22 : ∀ v : Fin 8, evalNCPoly abF2_3 m3A m3B m3E22 v = stdM3Unit ⟨1, by decide⟩ ⟨1, by decide⟩ v := by decide
private theorem evalNCPoly_m3E23 : ∀ v : Fin 8, evalNCPoly abF2_3 m3A m3B m3E23 v = stdM3Unit ⟨1, by decide⟩ ⟨2, by decide⟩ v := by decide
private theorem evalNCPoly_m3E31 : ∀ v : Fin 8, evalNCPoly abF2_3 m3A m3B m3E31 v = stdM3Unit ⟨2, by decide⟩ ⟨0, by decide⟩ v := by decide
private theorem evalNCPoly_m3E32 : ∀ v : Fin 8, evalNCPoly abF2_3 m3A m3B m3E32 v = stdM3Unit ⟨2, by decide⟩ ⟨1, by decide⟩ v := by decide
private theorem evalNCPoly_m3E33 : ∀ v : Fin 8, evalNCPoly abF2_3 m3A m3B m3E33 v = stdM3Unit ⟨2, by decide⟩ ⟨2, by decide⟩ v := by decide

private theorem m3A_endo : IsAddEndo abF2_3 m3A := by unfold IsAddEndo; decide
private theorem m3B_endo : IsAddEndo abF2_3 m3B := by unfold IsAddEndo; decide

private theorem m3f2_all_extra_rels :
    ∀ p ∈ m3f2ExtraRels, ∀ v : Fin 8, evalNCPoly abF2_3 m3A m3B p v = abF2_3.zero := by
  have hA : IsAddEndo abF2_3 m3A := m3A_endo
  have hB : IsAddEndo abF2_3 m3B := m3B_endo
  intro p hp v
  -- Dispatch all 13 list entries symbolically via `evalNCPoly_add`, `evalNCPoly_mul`, and `evalNCPoly_m3Eij`!
  cases hp with
  | head =>
    rw [evalNCPoly_add, evalNCPoly_mul abF2_3 hA hB, evalNCPoly_m3E11, evalNCPoly_m3E11]
    revert v; decide
  | tail _ h1 => cases h1 with
  | head =>
    rw [evalNCPoly_add, evalNCPoly_mul abF2_3 hA hB, evalNCPoly_m3E22, evalNCPoly_m3E22]
    revert v; decide
  | tail _ h2 => cases h2 with
  | head =>
    rw [evalNCPoly_add, evalNCPoly_mul abF2_3 hA hB, evalNCPoly_m3E33, evalNCPoly_m3E33]
    revert v; decide
  | tail _ h3 => cases h3 with
  | head =>
    rw [evalNCPoly_mul abF2_3 hA hB, evalNCPoly_m3E11, evalNCPoly_m3E22]; revert v; decide
  | tail _ h4 => cases h4 with
  | head =>
    rw [evalNCPoly_mul abF2_3 hA hB, evalNCPoly_m3E22, evalNCPoly_m3E11]; revert v; decide
  | tail _ h5 => cases h5 with
  | head =>
    rw [evalNCPoly_mul abF2_3 hA hB, evalNCPoly_m3E11, evalNCPoly_m3E33]; revert v; decide
  | tail _ h6 => cases h6 with
  | head =>
    rw [evalNCPoly_mul abF2_3 hA hB, evalNCPoly_m3E33, evalNCPoly_m3E11]; revert v; decide
  | tail _ h7 => cases h7 with
  | head =>
    rw [evalNCPoly_mul abF2_3 hA hB, evalNCPoly_m3E22, evalNCPoly_m3E33]; revert v; decide
  | tail _ h8 => cases h8 with
  | head =>
    rw [evalNCPoly_mul abF2_3 hA hB, evalNCPoly_m3E33, evalNCPoly_m3E22]; revert v; decide
  | tail _ h9 => cases h9 with
  | head =>
    rw [evalNCPoly_add, evalNCPoly_mul abF2_3 hA hB, evalNCPoly_m3E12, evalNCPoly_m3E21, evalNCPoly_m3E11]
    revert v; decide
  | tail _ h10 => cases h10 with
  | head =>
    rw [evalNCPoly_add, evalNCPoly_mul abF2_3 hA hB, evalNCPoly_m3E21, evalNCPoly_m3E12, evalNCPoly_m3E22]
    revert v; decide
  | tail _ h11 => cases h11 with
  | head =>
    rw [evalNCPoly_add, evalNCPoly_mul abF2_3 hA hB, evalNCPoly_m3E13, evalNCPoly_m3E31, evalNCPoly_m3E11]
    revert v; decide
  | tail _ h12 => cases h12 with
  | head =>
    rw [evalNCPoly_add, evalNCPoly_mul abF2_3 hA hB, evalNCPoly_m3E31, evalNCPoly_m3E13, evalNCPoly_m3E33]
    revert v; decide
  | tail _ h13 => cases h13

/-- **THEOREM 3.8 (`M₃(𝔽₂)` / Klein Simple Group `PSL₂(𝔽₇)` Order-8 Realization & Full Matrix Span):**
    The order-8 magma `(Fin 8, m3f2Star)`:
    1. Satisfies the single pure-magma identity `M3F2SingleAxiom`;
    2. Is **non-commutative** (`A ∘ B ≠ B ∘ A`) and **non-medial**;
    3. Realizes the exact **Hurwitz `(2, 3, 7)` generating relations** of the Klein simple group
       `GL₃(𝔽₂) ≅ PSL₂(𝔽₇)` (order 168): `A³ = I`, `B⁷ = I`, `(A² B)² = I`, `A (A² B) = B`;
    4. Realizes all 9 standard matrix units `E_ij` of `M₃(𝔽₂)` as explicit word sums in `A, B`,
       hence spans **ALL 512 matrices of `M₃(𝔽₂)`**! -/
theorem m3f2_order8_noncomm_nonmedial_and_full_span :
    M3F2SingleAxiom m3f2Star ∧
    (∃ v : Fin 8, m3A (m3B v) ≠ m3B (m3A v)) ∧
    ¬ IsMedial m3f2Star ∧
    ((∀ v : Fin 8, iter m3A 3 v = v) ∧ (∃ v : Fin 8, m3A v ≠ v) ∧
     (∀ v : Fin 8, iter m3B 7 v = v) ∧ (∃ v : Fin 8, m3B v ≠ v) ∧
     (∀ v : Fin 8, iter (fun x => m3A (m3A (m3B x))) 2 v = v) ∧ (∃ v : Fin 8, m3A (m3A (m3B v)) ≠ v) ∧
     (∀ v : Fin 8, m3A (m3A (m3A (m3B v))) = m3B v)) ∧
    ((∀ v, evalNCPoly abF2_3 m3A m3B m3E11 v = stdM3Unit ⟨0, by decide⟩ ⟨0, by decide⟩ v) ∧
     (∀ v, evalNCPoly abF2_3 m3A m3B m3E12 v = stdM3Unit ⟨0, by decide⟩ ⟨1, by decide⟩ v) ∧
     (∀ v, evalNCPoly abF2_3 m3A m3B m3E13 v = stdM3Unit ⟨0, by decide⟩ ⟨2, by decide⟩ v) ∧
     (∀ v, evalNCPoly abF2_3 m3A m3B m3E21 v = stdM3Unit ⟨1, by decide⟩ ⟨0, by decide⟩ v) ∧
     (∀ v, evalNCPoly abF2_3 m3A m3B m3E22 v = stdM3Unit ⟨1, by decide⟩ ⟨1, by decide⟩ v) ∧
     (∀ v, evalNCPoly abF2_3 m3A m3B m3E23 v = stdM3Unit ⟨1, by decide⟩ ⟨2, by decide⟩ v) ∧
     (∀ v, evalNCPoly abF2_3 m3A m3B m3E31 v = stdM3Unit ⟨2, by decide⟩ ⟨0, by decide⟩ v) ∧
     (∀ v, evalNCPoly abF2_3 m3A m3B m3E32 v = stdM3Unit ⟨2, by decide⟩ ⟨1, by decide⟩ v) ∧
     (∀ v, evalNCPoly abF2_3 m3A m3B m3E33 v = stdM3Unit ⟨2, by decide⟩ ⟨2, by decide⟩ v)) := by
  have hA : IsAddEndo abF2_3 m3A := m3A_endo
  have hB : IsAddEndo abF2_3 m3B := m3B_endo
  have hAx : M3F2SingleAxiom m3f2Star := by
    apply (nilp_char2_single_axiom_realization ⟨0, by decide⟩ (by decide) (by decide) m3f2ExtraRels m3f2Star).mpr
    exact ⟨abF2_3, m3A, m3B, hA, hB, by decide, fun _ _ => rfl, by decide, by decide, by decide, m3f2_all_extra_rels⟩
  have hNonMed : ¬ IsMedial m3f2Star := fun hmed =>
    (by decide : m3f2Star (m3f2Star ⟨0, by decide⟩ ⟨1, by decide⟩) (m3f2Star ⟨0, by decide⟩ ⟨0, by decide⟩) ≠
                 m3f2Star (m3f2Star ⟨0, by decide⟩ ⟨0, by decide⟩) (m3f2Star ⟨1, by decide⟩ ⟨0, by decide⟩))
      (hmed ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩)
  exact ⟨hAx, ⟨⟨1, by decide⟩, by decide⟩, hNonMed,
    ⟨by decide, ⟨⟨1, by decide⟩, by decide⟩, by decide, ⟨⟨1, by decide⟩, by decide⟩,
     by decide, ⟨⟨2, by decide⟩, by decide⟩, by decide⟩,
    ⟨evalNCPoly_m3E11, evalNCPoly_m3E12, evalNCPoly_m3E13,
     evalNCPoly_m3E21, evalNCPoly_m3E22, evalNCPoly_m3E23,
     evalNCPoly_m3E31, evalNCPoly_m3E32, evalNCPoly_m3E33⟩⟩

/-- Helper: `2` is prime (zero axioms!). -/
private theorem isPrime_2 : IsPrime 2 := by
  refine ⟨by decide, fun d hd => ?_⟩
  obtain ⟨k, hk⟩ := hd
  have hd_le : d ≤ 2 := by
    cases k with
    | zero => rw [Nat.mul_zero] at hk; cases hk
    | succ k' =>
      have := Nat.mul_le_mul_left d (Nat.succ_le_succ (Nat.zero_le k'))
      rw [Nat.mul_one, ← hk] at this; exact this
  match d with
  | 0 => rw [Nat.zero_mul] at hk; cases hk
  | 1 => exact Or.inl rfl
  | 2 => exact Or.inr rfl
  | m + 3 => exact False.elim ((by decide : ¬ (3 ≤ 2)) (Nat.le_trans (Nat.le_add_left 3 m) hd_le))

/-- Helper: `E₁₁ + E₂₂ + E₃₃ = I` identically in EVERY characteristic-2 Abelian group! -/
private theorem m3_peirce_sum_id {α : Type} (G : AbGroup α) (A B : α → α)
    (hChar2 : ∀ u : α, G.add u u = G.zero) (x : α) :
    G.add (G.add (evalNCPoly G A B m3E11 x) (evalNCPoly G A B m3E22 x))
          (evalNCPoly G A B m3E33 x) = x := by
  have h1 : ∀ u : α, zsmul G 1 u = u := fun u => by change G.add u G.zero = u; exact G.add_zero u
  -- Unfold all three polynomials into explicit sums in `G`
  change G.add (G.add (G.add (zsmul G 1 (A x)) (G.add (zsmul G 1 (B x))
                      (G.add (zsmul G 1 (A (A x))) (G.add (zsmul G 1 (B (A x))) G.zero))))
                      (G.add (zsmul G 1 x) (G.add (zsmul G 1 (A x)) (G.add (zsmul G 1 (B x))
                      (G.add (zsmul G 1 (A (A x))) (G.add (zsmul G 1 (A (B x)))
                      (G.add (zsmul G 1 (A (A (B x)))) G.zero)))))))
               (G.add (zsmul G 1 (A (B x))) (G.add (zsmul G 1 (B (A x)))
                      (G.add (zsmul G 1 (A (A (B x)))) G.zero))) = x
  simp only [h1, G.add_zero]
  have hcomb : ∀ x a b c d e f : α,
      G.add (G.add (G.add a (G.add b (G.add c d)))
                   (G.add x (G.add a (G.add b (G.add c (G.add e f))))))
            (G.add e (G.add d f)) = x := by
    intro x a b c d e f
    have hpair : ∀ p q r : α, G.add (G.add p q) (G.add p r) = G.add q r := fun p q r => by
      rw [G.add_assoc p q, G.add_comm q (G.add p r), G.add_assoc p r q,
          ← G.add_assoc p p, hChar2 p, G.zero_add, G.add_comm r q]
    have h12 : G.add (G.add a (G.add b (G.add c d)))
                     (G.add x (G.add a (G.add b (G.add c (G.add e f))))) =
               G.add x (G.add d (G.add e f)) := by
      rw [G.add_comm (G.add a _) (G.add x _), G.add_assoc x,
          G.add_comm (G.add a (G.add b (G.add c (G.add e f)))),
          hpair a, hpair b, hpair c]
    have hed : G.add e (G.add d f) = G.add d (G.add e f) := by
      rw [← G.add_assoc e d f, G.add_comm e d, G.add_assoc d e f]
    rw [h12, hed, G.add_assoc x, hChar2, G.add_zero]
  exact hcomb x (A x) (B x) (A (A x)) (B (A x)) (A (B x)) (A (A (B x)))

/-- **THEOREM 3.9 — EXACT FINITE SPECTRUM OF `M₃(𝔽₂)` / `PSL₂(𝔽₇)` (`{8^d : d ≥ 0}`):**
    For every nonempty finite carrier size `n ≥ 1`, there exists a binary operation
    `star : Fin n → Fin n → Fin n` satisfying the single pure-magma identity
    `M3F2SingleAxiom star` **if and only if** `n = 8 ^ d` for some `d : Nat`! -/
theorem m3f2_exact_spectrum {n : Nat} (hn : 1 ≤ n) :
    (∃ star : Fin n → Fin n → Fin n, M3F2SingleAxiom star) ↔ (∃ d : Nat, n = 8 ^ d) := by
  constructor
  · rintro ⟨star, hAx⟩
    have ⟨G, A, B, hA, hB, hChar2, _, _, _, _, hExtras⟩ :=
      (nilp_char2_single_axiom_realization ⟨0, hn⟩ (by decide) (by decide) m3f2ExtraRels star).mp hAx
    have hEqOfSum : ∀ u v : Fin n, G.add u v = G.zero → u = v := fun u v huv => by
      have h1 := congrArg (fun t => G.add t v) huv
      rw [G.add_assoc, hChar2 v, G.add_zero, G.zero_add] at h1
      exact h1
    -- Define the 7 Peirce/matrix-unit endomorphisms on `Fin n`
    let e11 : Fin n → Fin n := evalNCPoly G A B m3E11
    let e22 : Fin n → Fin n := evalNCPoly G A B m3E22
    let e33 : Fin n → Fin n := evalNCPoly G A B m3E33
    let e12 : Fin n → Fin n := evalNCPoly G A B m3E12
    let e21 : Fin n → Fin n := evalNCPoly G A B m3E21
    let e13 : Fin n → Fin n := evalNCPoly G A B m3E13
    let e31 : Fin n → Fin n := evalNCPoly G A B m3E31
    have he11_endo : IsAddEndo G e11 := evalNCPoly_map_add G hA hB m3E11
    have he22_endo : IsAddEndo G e22 := evalNCPoly_map_add G hA hB m3E22
    have he33_endo : IsAddEndo G e33 := evalNCPoly_map_add G hA hB m3E33
    -- Unpack the 13 relations from `hExtras`
    have h11_sq : ∀ x, e11 (e11 x) = e11 x := fun x => hEqOfSum _ _ (by
      have h := hExtras _ (List.Mem.head _) x
      rw [evalNCPoly_add, evalNCPoly_mul G hA hB] at h; exact h)
    have h22_sq : ∀ x, e22 (e22 x) = e22 x := fun x => hEqOfSum _ _ (by
      have h := hExtras _ (List.Mem.tail _ (List.Mem.head _)) x
      rw [evalNCPoly_add, evalNCPoly_mul G hA hB] at h; exact h)
    have h33_sq : ∀ x, e33 (e33 x) = e33 x := fun x => hEqOfSum _ _ (by
      have h := hExtras _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) x
      rw [evalNCPoly_add, evalNCPoly_mul G hA hB] at h; exact h)
    have h11_22 : ∀ x, e11 (e22 x) = G.zero := fun x => by
      have h := hExtras _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) x
      rw [evalNCPoly_mul G hA hB] at h; exact h
    have h22_11 : ∀ x, e22 (e11 x) = G.zero := fun x => by
      have h := hExtras _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))) x
      rw [evalNCPoly_mul G hA hB] at h; exact h
    have h11_33 : ∀ x, e11 (e33 x) = G.zero := fun x => by
      have h := hExtras _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))) x
      rw [evalNCPoly_mul G hA hB] at h; exact h
    have h33_11 : ∀ x, e33 (e11 x) = G.zero := fun x => by
      have h := hExtras _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))) x
      rw [evalNCPoly_mul G hA hB] at h; exact h
    have h22_33 : ∀ x, e22 (e33 x) = G.zero := fun x => by
      have h := hExtras _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))) x
      rw [evalNCPoly_mul G hA hB] at h; exact h
    have h33_22 : ∀ x, e33 (e22 x) = G.zero := fun x => by
      have h := hExtras _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))) x
      rw [evalNCPoly_mul G hA hB] at h; exact h
    have h12_21 : ∀ x, e12 (e21 x) = e11 x := fun x => hEqOfSum _ _ (by
      have h := hExtras _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))) x
      rw [evalNCPoly_add, evalNCPoly_mul G hA hB] at h; exact h)
    have h21_12 : ∀ x, e21 (e12 x) = e22 x := fun x => hEqOfSum _ _ (by
      have h := hExtras _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))) x
      rw [evalNCPoly_add, evalNCPoly_mul G hA hB] at h; exact h)
    have h13_31 : ∀ x, e13 (e31 x) = e11 x := fun x => hEqOfSum _ _ (by
      have h := hExtras _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))) x
      rw [evalNCPoly_add, evalNCPoly_mul G hA hB] at h; exact h)
    have h31_13 : ∀ x, e31 (e13 x) = e33 x := fun x => hEqOfSum _ _ (by
      have h := hExtras _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))) x
      rw [evalNCPoly_add, evalNCPoly_mul G hA hB] at h; exact h)
    have hSum : ∀ x, G.add (G.add (e11 x) (e22 x)) (e33 x) = x := m3_peirce_sum_id G A B hChar2
    -- Peirce subspaces `V₁, V₂, V₃`
    let inV1 : Fin n → Bool := fun x => decide (e11 x = x)
    let inV2 : Fin n → Bool := fun x => decide (e22 x = x)
    let inV3 : Fin n → Bool := fun x => decide (e33 x = x)
    let s1 := cardB n inV1
    let s2 := cardB n inV2
    let s3 := cardB n inV3
    have hs1_pos : 1 ≤ s1 := cardB_pos_of_mem (decide_eq_true he11_endo.map_zero)
    have hs2_pos : 1 ≤ s2 := cardB_pos_of_mem (decide_eq_true he22_endo.map_zero)
    have hs3_pos : 1 ≤ s3 := cardB_pos_of_mem (decide_eq_true he33_endo.map_zero)
    have hs23_pos : 0 < s2 * s3 := Nat.mul_pos hs2_pos hs3_pos
    -- 3-way Peirce bijection `Fin (s1 * (s2 * s3)) ≃ Fin n` → `s1 * (s2 * s3) = n`!
    let fwd : Fin (s1 * (s2 * s3)) → Fin n := fun z =>
      let i1 := finPairFst z
      let z23 := finPairSnd hs23_pos z
      let i2 := finPairFst z23
      let i3 := finPairSnd hs3_pos z23
      G.add (G.add (enumB n inV1 i1) (enumB n inV2 i2)) (enumB n inV3 i3)
    let bwd : Fin n → Fin (s1 * (s2 * s3)) := fun x =>
      finPairEncode (rankB n inV1 (e11 x) (decide_eq_true (h11_sq x)))
        (finPairEncode (rankB n inV2 (e22 x) (decide_eq_true (h22_sq x)))
                       (rankB n inV3 (e33 x) (decide_eq_true (h33_sq x))))
    have hfwd_bwd : ∀ x : Fin n, fwd (bwd x) = x := fun x => by
      dsimp only [fwd, bwd]
      rw [finPair_fst_encode, finPair_snd_encode, finPair_fst_encode, finPair_snd_encode,
          enumB_rankB, enumB_rankB, enumB_rankB, hSum x]
    have hbwd_fwd : ∀ z : Fin (s1 * (s2 * s3)), bwd (fwd z) = z := fun z => by
      let i1 := finPairFst z
      let z23 := finPairSnd hs23_pos z
      let i2 := finPairFst z23
      let i3 := finPairSnd hs3_pos z23
      have hv1 : e11 (enumB n inV1 i1) = enumB n inV1 i1 := of_decide_eq_true (enumB_mem n inV1 i1)
      have hv2 : e22 (enumB n inV2 i2) = enumB n inV2 i2 := of_decide_eq_true (enumB_mem n inV2 i2)
      have hv3 : e33 (enumB n inV3 i3) = enumB n inV3 i3 := of_decide_eq_true (enumB_mem n inV3 i3)
      have hfe1 : e11 (fwd z) = enumB n inV1 i1 := by
        change e11 (G.add (G.add (enumB n inV1 i1) (enumB n inV2 i2)) (enumB n inV3 i3)) = _
        rw [he11_endo, he11_endo, hv1, ← hv2, h11_22, G.add_zero, ← hv3, h11_33, G.add_zero]
      have hfe2 : e22 (fwd z) = enumB n inV2 i2 := by
        change e22 (G.add (G.add (enumB n inV1 i1) (enumB n inV2 i2)) (enumB n inV3 i3)) = _
        rw [he22_endo, he22_endo, ← hv1, h22_11, G.zero_add, hv2, ← hv3, h22_33, G.add_zero]
      have hfe3 : e33 (fwd z) = enumB n inV3 i3 := by
        change e33 (G.add (G.add (enumB n inV1 i1) (enumB n inV2 i2)) (enumB n inV3 i3)) = _
        rw [he33_endo, he33_endo, ← hv1, h33_11, G.zero_add, ← hv2, h33_22, G.zero_add, hv3]
      unfold bwd
      have hr1 := (rankB_congr (decide_eq_true (h11_sq (fwd z))) (enumB_mem n inV1 i1) hfe1).trans (rankB_enumB n inV1 i1)
      have hr2 := (rankB_congr (decide_eq_true (h22_sq (fwd z))) (enumB_mem n inV2 i2) hfe2).trans (rankB_enumB n inV2 i2)
      have hr3 := (rankB_congr (decide_eq_true (h33_sq (fwd z))) (enumB_mem n inV3 i3) hfe3).trans (rankB_enumB n inV3 i3)
      rw [hr1, hr2, hr3, finPair_encode_decode hs3_pos z23, finPair_encode_decode hs23_pos z]
    have hns : s1 * (s2 * s3) = n := fin_card_eq_of_bijection fwd bwd hfwd_bwd hbwd_fwd
    -- Automatic bijections `V₁ ≃ V₂` (via `e21, e12`) and `V₁ ≃ V₃` (via `e31, e13`)!
    have h21_map : ∀ x, e11 x = x → e22 (e21 x) = e21 x := fun x hx => by
      rw [← h21_12 (e21 x), h12_21 x, hx]
    have h12_map : ∀ y, e22 y = y → e11 (e12 y) = e12 y := fun y hy => by
      rw [← h12_21 (e12 y), h21_12 y, hy]
    have h31_map : ∀ x, e11 x = x → e33 (e31 x) = e31 x := fun x hx => by
      rw [← h31_13 (e31 x), h13_31 x, hx]
    have h13_map : ∀ y, e33 y = y → e11 (e13 y) = e13 y := fun y hy => by
      rw [← h13_31 (e13 y), h31_13 y, hy]
    let f12 : Fin s1 → Fin s2 := fun i =>
      rankB n inV2 (e21 (enumB n inV1 i)) (decide_eq_true (h21_map _ (of_decide_eq_true (enumB_mem n inV1 i))))
    let g12 : Fin s2 → Fin s1 := fun j =>
      rankB n inV1 (e12 (enumB n inV2 j)) (decide_eq_true (h12_map _ (of_decide_eq_true (enumB_mem n inV2 j))))
    have hs12 : s1 = s2 := by
      apply fin_card_eq_of_bijection f12 g12
      · intro j
        have heq : e21 (enumB n inV1 (g12 j)) = enumB n inV2 j := by
          unfold g12; rw [enumB_rankB, h21_12, of_decide_eq_true (enumB_mem n inV2 j)]
        exact (rankB_congr _ (enumB_mem n inV2 j) heq).trans (rankB_enumB n inV2 j)
      · intro i
        have heq : e12 (enumB n inV2 (f12 i)) = enumB n inV1 i := by
          unfold f12; rw [enumB_rankB, h12_21, of_decide_eq_true (enumB_mem n inV1 i)]
        exact (rankB_congr _ (enumB_mem n inV1 i) heq).trans (rankB_enumB n inV1 i)
    let f13 : Fin s1 → Fin s3 := fun i =>
      rankB n inV3 (e31 (enumB n inV1 i)) (decide_eq_true (h31_map _ (of_decide_eq_true (enumB_mem n inV1 i))))
    let g13 : Fin s3 → Fin s1 := fun j =>
      rankB n inV1 (e13 (enumB n inV3 j)) (decide_eq_true (h13_map _ (of_decide_eq_true (enumB_mem n inV3 j))))
    have hs13 : s1 = s3 := by
      apply fin_card_eq_of_bijection f13 g13
      · intro j
        have heq : e31 (enumB n inV1 (g13 j)) = enumB n inV3 j := by
          unfold g13; rw [enumB_rankB, h31_13, of_decide_eq_true (enumB_mem n inV3 j)]
        exact (rankB_congr _ (enumB_mem n inV3 j) heq).trans (rankB_enumB n inV3 j)
      · intro i
        have heq : e13 (enumB n inV3 (f13 i)) = enumB n inV1 i := by
          unfold f13; rw [enumB_rankB, h13_31, of_decide_eq_true (enumB_mem n inV1 i)]
        exact (rankB_congr _ (enumB_mem n inV1 i) heq).trans (rankB_enumB n inV1 i)
    -- `V₁` inherits `AbGroup (Fin s1)` of exponent 2 → `s1 = 2 ^ d` → `n = 8 ^ d`!
    let GV1 : AbGroup (Fin s1) :=
      { zero := rankB n inV1 G.zero (decide_eq_true he11_endo.map_zero)
        add  := fun i j => rankB n inV1 (G.add (enumB n inV1 i) (enumB n inV1 j)) (decide_eq_true (by
          rw [he11_endo, of_decide_eq_true (enumB_mem n inV1 i), of_decide_eq_true (enumB_mem n inV1 j)]))
        neg  := fun i => rankB n inV1 (G.neg (enumB n inV1 i)) (decide_eq_true (by
          rw [he11_endo.map_neg, of_decide_eq_true (enumB_mem n inV1 i)]))
        sub  := fun i j => rankB n inV1 (G.sub (enumB n inV1 i) (enumB n inV1 j)) (decide_eq_true (by
          rw [he11_endo.map_sub, of_decide_eq_true (enumB_mem n inV1 i), of_decide_eq_true (enumB_mem n inV1 j)]))
        add_assoc := fun a b c => by apply rankB_congr _ _; rw [enumB_rankB, enumB_rankB]; exact G.add_assoc _ _ _
        add_comm  := fun a b => by apply rankB_congr _ _; exact G.add_comm _ _
        add_zero  := fun a => (rankB_congr _ (enumB_mem n inV1 a) (by rw [enumB_rankB]; exact G.add_zero _)).trans (rankB_enumB n inV1 a)
        zero_add  := fun a => (rankB_congr _ (enumB_mem n inV1 a) (by rw [enumB_rankB]; exact G.zero_add _)).trans (rankB_enumB n inV1 a)
        add_neg   := fun a => by apply rankB_congr _ _; rw [enumB_rankB]; exact G.add_neg _
        sub_eq    := fun a b => by apply rankB_congr _ _; rw [enumB_rankB]; exact G.sub_eq _ _ }
    have hV1_exp2 : ∀ i : Fin s1, nsmul GV1 2 i = GV1.zero := fun i => by
      change GV1.add i (GV1.add i GV1.zero) = GV1.zero
      rw [GV1.add_zero]
      apply rankB_congr _ _
      exact hChar2 (enumB n inV1 i)
    obtain ⟨d, hd⟩ := abGroup_prime_exp_card isPrime_2 hs1_pos GV1 hV1_exp2
    refine ⟨d, ?_⟩
    rw [← hns, ← hs12, ← hs13, hd]
    have h8pow : ∀ t : Nat, 2 ^ t * (2 ^ t * 2 ^ t) = 8 ^ t := by
      intro t; induction t with
      | zero => rfl
      | succ t iht =>
        rw [Nat.pow_succ, Nat.pow_succ, ← iht]
        have hmul : ∀ u : Nat, u * 2 * (u * 2 * (u * 2)) = u * (u * u) * 8 := fun u => by
          calc
            u * 2 * (u * 2 * (u * 2)) = u * 2 * (u * (2 * (u * 2))) := by rw [Nat.mul_assoc u 2 (u * 2)]
            _ = u * 2 * (u * (u * (2 * 2))) := by rw [← Nat.mul_assoc 2 u 2, Nat.mul_comm 2 u, Nat.mul_assoc u 2 2]
            _ = u * 2 * (u * u * 4) := by rw [← Nat.mul_assoc u u (2 * 2)]
            _ = u * (2 * (u * u * 4)) := Nat.mul_assoc u 2 _
            _ = u * (u * u * (2 * 4)) := by rw [← Nat.mul_assoc 2 (u * u) 4, Nat.mul_comm 2 (u * u), Nat.mul_assoc (u * u) 2 4]
            _ = u * (u * u) * 8 := by rw [← Nat.mul_assoc u (u * u) (2 * 4)]
        exact hmul (2 ^ t)
    exact h8pow d
  · -- Converse: construct an `M3F2SingleAxiom` model on `Fin (8 ^ d)` by induction on `d`!
    rintro ⟨d, hnd⟩
    subst hnd
    have hstep : ∀ d : Nat, ∃ (G : AbGroup (Fin (8 ^ d))) (A B : Fin (8 ^ d) → Fin (8 ^ d)),
        IsAddEndo G A ∧ IsAddEndo G B ∧
        (∀ x, G.add x x = G.zero) ∧
        (∀ x, iter A 3 x = x) ∧ (∀ x, iter B 7 x = x) ∧
        (∀ x, G.add (A (G.add (A x) (B x))) (B (G.add (A x) (B x))) = G.zero) ∧
        (∀ p ∈ m3f2ExtraRels, ∀ x, evalNCPoly G A B p x = G.zero) := by
      intro d
      induction d with
      | zero =>
        let z1 : Fin 1 := ⟨0, Nat.zero_lt_succ 0⟩
        let G1 : AbGroup (Fin 1) :=
          { zero := z1, add := fun _ _ => z1, neg := fun _ => z1, sub := fun _ _ => z1,
            add_assoc := fun _ _ _ => rfl, add_comm := fun _ _ => rfl,
            add_zero := fun a => Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ a.2)).symm,
            zero_add := fun a => Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ a.2)).symm,
            add_neg := fun _ => rfl, sub_eq := fun _ _ => rfl }
        refine ⟨G1, fun _ => z1, fun _ => z1,
                fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl,
                fun a => Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ a.2)).symm,
                fun a => Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ a.2)).symm,
                fun _ => rfl, fun p _ x => ?_⟩
        exact Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (evalNCPoly G1 (fun _ => z1) (fun _ => z1) p x).2))
      | succ d ih =>
        obtain ⟨Gd, Ad, Bd, hAd, hBd, h2d, hA3d, hB7d, hNilpd, hExd⟩ := ih
        have h8 : 0 < 8 := by decide
        have hA8 : IsAddEndo abF2_3 m3A := m3A_endo
        have hB8 : IsAddEndo abF2_3 m3B := m3B_endo
        have h28 : ∀ x : Fin 8, abF2_3.add x x = abF2_3.zero := by decide
        have hA38 : ∀ x : Fin 8, iter m3A 3 x = x := by decide
        have hB78 : ∀ x : Fin 8, iter m3B 7 x = x := by decide
        have hNilp8 : ∀ x : Fin 8, abF2_3.add (m3A (abF2_3.add (m3A x) (m3B x))) (m3B (abF2_3.add (m3A x) (m3B x))) = abF2_3.zero := by decide
        let Gp := prodAbGroup h8 Gd abF2_3
        let Ap : Fin (8 ^ d * 8) → Fin (8 ^ d * 8) := fun u =>
          finPairEncode (Ad (finPairFst u)) (m3A (finPairSnd h8 u))
        let Bp : Fin (8 ^ d * 8) → Fin (8 ^ d * 8) := fun u =>
          finPairEncode (Bd (finPairFst u)) (m3B (finPairSnd h8 u))
        have hAp : IsAddEndo Gp Ap := fun u v => by
          dsimp only [Gp, Ap, prodAbGroup]
          simp only [finPair_fst_encode, finPair_snd_encode]
          rw [hAd, hA8]
        have hBp : IsAddEndo Gp Bp := fun u v => by
          dsimp only [Gp, Bp, prodAbGroup]
          simp only [finPair_fst_encode, finPair_snd_encode]
          rw [hBd, hB8]
        have h2p : ∀ u, Gp.add u u = Gp.zero := fun u => by
          dsimp only [Gp, prodAbGroup]; rw [h2d, h28]
        have hiter_prod : ∀ {f1 : Fin (8 ^ d) → Fin (8 ^ d)} {f2 : Fin 8 → Fin 8} (t : Nat) (u : Fin (8 ^ d * 8)),
            iter (fun z => finPairEncode (f1 (finPairFst z)) (f2 (finPairSnd h8 z))) t u =
            finPairEncode (iter f1 t (finPairFst u)) (iter f2 t (finPairSnd h8 u)) := by
          intro f1 f2 t u
          induction t with
          | zero => exact (finPair_encode_decode h8 u).symm
          | succ t iht =>
            change finPairEncode (f1 (finPairFst _)) (f2 (finPairSnd h8 _)) = _
            rw [iht, finPair_fst_encode, finPair_snd_encode]; rfl
        have hA3p : ∀ u, iter Ap 3 u = u := fun u => by
          rw [hiter_prod (f1 := Ad) (f2 := m3A) 3 u, hA3d, hA38, finPair_encode_decode]
        have hB7p : ∀ u, iter Bp 7 u = u := fun u => by
          rw [hiter_prod (f1 := Bd) (f2 := m3B) 7 u, hB7d, hB78, finPair_encode_decode]
        have hNilpp : ∀ u, Gp.add (Ap (Gp.add (Ap u) (Bp u))) (Bp (Gp.add (Ap u) (Bp u))) = Gp.zero := fun u => by
          dsimp only [Gp, Ap, Bp, prodAbGroup]
          simp only [finPair_fst_encode, finPair_snd_encode, hNilpd, hNilp8]
        have hExp : ∀ p ∈ m3f2ExtraRels, ∀ u, evalNCPoly Gp Ap Bp p u = Gp.zero := fun p hp u => by
          rw [evalNCPoly_prod h8 Gd abF2_3 Ad Bd m3A m3B p u, hExd p hp, m3f2_all_extra_rels p hp]; rfl
        have hpow : 8 ^ d * 8 = 8 ^ (d + 1) := (Nat.pow_succ 8 d).symm
        exact hpow ▸ ⟨Gp, Ap, Bp, hAp, hBp, h2p, hA3p, hB7p, hNilpp, hExp⟩
    obtain ⟨G, A, B, hA, hB, h2, hA3, hB7, hNilp, hEx⟩ := hstep d
    refine ⟨fun a b => G.add (A a) (B b), ?_⟩
    exact (nilp_char2_single_axiom_realization ⟨0, hn⟩ (by decide) (by decide) m3f2ExtraRels (fun a b => G.add (A a) (B b))).mpr
      ⟨G, A, B, hA, hB, h2, fun _ _ => rfl, hA3, hB7, hNilp, hEx⟩

/-!
================================================================================
## SECTION 4 — 100% COMPILE-TIME AXIOM AUDIT (`#guard_msgs in #print axioms`)
================================================================================
Every public theorem in `BeyondTorsionAndCommutativity` is verified below to depend
on ZERO `sorry`, ZERO `Classical.choice`, ZERO `Quot.sound`, ZERO `Lean.ofReduceBool`,
and at most `[propext]` (with 58/87 theorems depending on literally NO axioms at all!).
-/

/-- info: 'BeyondTorsionAndCommutativity.AbGroup.neg_add' does not depend on any axioms -/
#guard_msgs in #print axioms AbGroup.neg_add
/-- info: 'BeyondTorsionAndCommutativity.AbGroup.add_left_cancel' does not depend on any axioms -/
#guard_msgs in #print axioms AbGroup.add_left_cancel
/-- info: 'BeyondTorsionAndCommutativity.AbGroup.add_right_cancel' does not depend on any axioms -/
#guard_msgs in #print axioms AbGroup.add_right_cancel
/-- info: 'BeyondTorsionAndCommutativity.AbGroup.neg_zero' does not depend on any axioms -/
#guard_msgs in #print axioms AbGroup.neg_zero
/-- info: 'BeyondTorsionAndCommutativity.AbGroup.neg_neg' does not depend on any axioms -/
#guard_msgs in #print axioms AbGroup.neg_neg
/-- info: 'BeyondTorsionAndCommutativity.AbGroup.neg_add_distrib' does not depend on any axioms -/
#guard_msgs in #print axioms AbGroup.neg_add_distrib
/-- info: 'BeyondTorsionAndCommutativity.AbGroup.sub_self' does not depend on any axioms -/
#guard_msgs in #print axioms AbGroup.sub_self
/-- info: 'BeyondTorsionAndCommutativity.AbGroup.sub_zero' does not depend on any axioms -/
#guard_msgs in #print axioms AbGroup.sub_zero
/-- info: 'BeyondTorsionAndCommutativity.AbGroup.zero_sub' does not depend on any axioms -/
#guard_msgs in #print axioms AbGroup.zero_sub
/-- info: 'BeyondTorsionAndCommutativity.AbGroup.add_sub_cancel' does not depend on any axioms -/
#guard_msgs in #print axioms AbGroup.add_sub_cancel
/-- info: 'BeyondTorsionAndCommutativity.AbGroup.sub_add_cancel' does not depend on any axioms -/
#guard_msgs in #print axioms AbGroup.sub_add_cancel
/-- info: 'BeyondTorsionAndCommutativity.AbGroup.sub_eq_zero_iff' does not depend on any axioms -/
#guard_msgs in #print axioms AbGroup.sub_eq_zero_iff
/-- info: 'BeyondTorsionAndCommutativity.AbGroup.sub_eq_sub_iff' does not depend on any axioms -/
#guard_msgs in #print axioms AbGroup.sub_eq_sub_iff
/-- info: 'BeyondTorsionAndCommutativity.AbGroup.sub_sub' does not depend on any axioms -/
#guard_msgs in #print axioms AbGroup.sub_sub
/-- info: 'BeyondTorsionAndCommutativity.AbGroup.neg_sub' does not depend on any axioms -/
#guard_msgs in #print axioms AbGroup.neg_sub
/-- info: 'BeyondTorsionAndCommutativity.AbGroup.sub_neg' does not depend on any axioms -/
#guard_msgs in #print axioms AbGroup.sub_neg
/-- info: 'BeyondTorsionAndCommutativity.AbGroup.add_sub_assoc' does not depend on any axioms -/
#guard_msgs in #print axioms AbGroup.add_sub_assoc
/-- info: 'BeyondTorsionAndCommutativity.AbGroup.sub_add_eq_add_sub' does not depend on any axioms -/
#guard_msgs in #print axioms AbGroup.sub_add_eq_add_sub
/-- info: 'BeyondTorsionAndCommutativity.AbGroup.sub_sub_sub' does not depend on any axioms -/
#guard_msgs in #print axioms AbGroup.sub_sub_sub

/-- info: 'BeyondTorsionAndCommutativity.abGroup_to_tarski' does not depend on any axioms -/
#guard_msgs in #print axioms abGroup_to_tarski
/-- info: 'BeyondTorsionAndCommutativity.tarskiLaw_congr' does not depend on any axioms -/
#guard_msgs in #print axioms tarskiLaw_congr
/-- info: 'BeyondTorsionAndCommutativity.tuu2_to_tarski' does not depend on any axioms -/
#guard_msgs in #print axioms tuu2_to_tarski
/-- info: 'BeyondTorsionAndCommutativity.master_abelian_fusion' does not depend on any axioms -/
#guard_msgs in #print axioms master_abelian_fusion
/-- info: 'BeyondTorsionAndCommutativity.Defect.combine_iff' does not depend on any axioms -/
#guard_msgs in #print axioms Defect.combine_iff
/-- info: 'BeyondTorsionAndCommutativity.foldDefects_iff' depends on axioms: [propext] -/
#guard_msgs in #print axioms foldDefects_iff

/-- info: 'BeyondTorsionAndCommutativity.IsAddEndo.map_zero' does not depend on any axioms -/
#guard_msgs in #print axioms IsAddEndo.map_zero
/-- info: 'BeyondTorsionAndCommutativity.IsAddEndo.map_neg' does not depend on any axioms -/
#guard_msgs in #print axioms IsAddEndo.map_neg
/-- info: 'BeyondTorsionAndCommutativity.IsAddEndo.map_sub' does not depend on any axioms -/
#guard_msgs in #print axioms IsAddEndo.map_sub
/-- info: 'BeyondTorsionAndCommutativity.IsAddEndo.map_nsmul' does not depend on any axioms -/
#guard_msgs in #print axioms IsAddEndo.map_nsmul
/-- info: 'BeyondTorsionAndCommutativity.IsAddEndo.map_zsmul' does not depend on any axioms -/
#guard_msgs in #print axioms IsAddEndo.map_zsmul
/-- info: 'BeyondTorsionAndCommutativity.nsmul_zero' does not depend on any axioms -/
#guard_msgs in #print axioms nsmul_zero
/-- info: 'BeyondTorsionAndCommutativity.zsmul_zero' does not depend on any axioms -/
#guard_msgs in #print axioms zsmul_zero
/-- info: 'BeyondTorsionAndCommutativity.nsmul_add' does not depend on any axioms -/
#guard_msgs in #print axioms nsmul_add
/-- info: 'BeyondTorsionAndCommutativity.nsmul_add_nat' does not depend on any axioms -/
#guard_msgs in #print axioms nsmul_add_nat
/-- info: 'BeyondTorsionAndCommutativity.zsmul_add_elem' does not depend on any axioms -/
#guard_msgs in #print axioms zsmul_add_elem
/-- info: 'BeyondTorsionAndCommutativity.zsmul_neg_coeff' does not depend on any axioms -/
#guard_msgs in #print axioms zsmul_neg_coeff
/-- info: 'BeyondTorsionAndCommutativity.zsmul_add_coeff' depends on axioms: [propext] -/
#guard_msgs in #print axioms zsmul_add_coeff
/-- info: 'BeyondTorsionAndCommutativity.zsmul_sub_coeff' depends on axioms: [propext] -/
#guard_msgs in #print axioms zsmul_sub_coeff
/-- info: 'BeyondTorsionAndCommutativity.zsmul_mul_coeff' depends on axioms: [propext] -/
#guard_msgs in #print axioms zsmul_mul_coeff
/-- info: 'BeyondTorsionAndCommutativity.evalPoly_zero_arg' does not depend on any axioms -/
#guard_msgs in #print axioms evalPoly_zero_arg
/-- info: 'BeyondTorsionAndCommutativity.evalPoly_map_add' does not depend on any axioms -/
#guard_msgs in #print axioms evalPoly_map_add
/-- info: 'BeyondTorsionAndCommutativity.evalPoly_comm_A' does not depend on any axioms -/
#guard_msgs in #print axioms evalPoly_comm_A
/-- info: 'BeyondTorsionAndCommutativity.evalPoly_add' depends on axioms: [propext] -/
#guard_msgs in #print axioms evalPoly_add
/-- info: 'BeyondTorsionAndCommutativity.evalPoly_neg' does not depend on any axioms -/
#guard_msgs in #print axioms evalPoly_neg
/-- info: 'BeyondTorsionAndCommutativity.evalPoly_sub' depends on axioms: [propext] -/
#guard_msgs in #print axioms evalPoly_sub
/-- info: 'BeyondTorsionAndCommutativity.evalPoly_mulX' does not depend on any axioms -/
#guard_msgs in #print axioms evalPoly_mulX
/-- info: 'BeyondTorsionAndCommutativity.evalPoly_scale' depends on axioms: [propext] -/
#guard_msgs in #print axioms evalPoly_scale
/-- info: 'BeyondTorsionAndCommutativity.evalPoly_mul' depends on axioms: [propext] -/
#guard_msgs in #print axioms evalPoly_mul
/-- info: 'BeyondTorsionAndCommutativity.magmaEvalPoly_eq_evalPoly' does not depend on any axioms -/
#guard_msgs in #print axioms magmaEvalPoly_eq_evalPoly
/-- info: 'BeyondTorsionAndCommutativity.evalInv_idemp' does not depend on any axioms -/
#guard_msgs in #print axioms evalInv_idemp
/-- info: 'BeyondTorsionAndCommutativity.evalInv_eq_evalPoly' depends on axioms: [propext] -/
#guard_msgs in #print axioms evalInv_eq_evalPoly

/-- info: 'BeyondTorsionAndCommutativity.torsion_free_universal_realization' depends on axioms: [propext] -/
#guard_msgs in #print axioms torsion_free_universal_realization
/-- info: 'BeyondTorsionAndCommutativity.unit_inv_of_poly_factor' depends on axioms: [propext] -/
#guard_msgs in #print axioms unit_inv_of_poly_factor
/-- info: 'BeyondTorsionAndCommutativity.supergolden_char0_infinite_order' depends on axioms: [propext] -/
#guard_msgs in #print axioms supergolden_char0_infinite_order
/-- info: 'BeyondTorsionAndCommutativity.plastic_char0_infinite_order' depends on axioms: [propext] -/
#guard_msgs in #print axioms plastic_char0_infinite_order
/-- info: 'BeyondTorsionAndCommutativity.golden_char0_infinite_order' depends on axioms: [propext] -/
#guard_msgs in #print axioms golden_char0_infinite_order
/-- info: 'BeyondTorsionAndCommutativity.quintic_S5_char0_infinite_order' depends on axioms: [propext] -/
#guard_msgs in #print axioms quintic_S5_char0_infinite_order
/-- info: 'BeyondTorsionAndCommutativity.archimedean_half_barrier' does not depend on any axioms -/
#guard_msgs in #print axioms archimedean_half_barrier
/-- info: 'BeyondTorsionAndCommutativity.archimedean_half_barrier_nonvar' does not depend on any axioms -/
#guard_msgs in #print axioms archimedean_half_barrier_nonvar
/-- info: 'BeyondTorsionAndCommutativity.archimedean_no_subtraction' does not depend on any axioms -/
#guard_msgs in #print axioms archimedean_no_subtraction
/-- info: 'BeyondTorsionAndCommutativity.archimedean_no_neg_or_inv' does not depend on any axioms -/
#guard_msgs in #print axioms archimedean_no_neg_or_inv
/-- info: 'BeyondTorsionAndCommutativity.silver_ZSqrt2_impossibility' depends on axioms: [propext] -/
#guard_msgs in #print axioms silver_ZSqrt2_impossibility
/-- info: 'BeyondTorsionAndCommutativity.goldenSq_ZPhi2_impossibility' depends on axioms: [propext] -/
#guard_msgs in #print axioms goldenSq_ZPhi2_impossibility

/-- info: 'BeyondTorsionAndCommutativity.affine_medial_of_comm' does not depend on any axioms -/
#guard_msgs in #print axioms affine_medial_of_comm
/-- info: 'BeyondTorsionAndCommutativity.affine_commutativity_obstruction' does not depend on any axioms -/
#guard_msgs in #print axioms affine_commutativity_obstruction
/-- info: 'BeyondTorsionAndCommutativity.evalNCWord_congr' does not depend on any axioms -/
#guard_msgs in #print axioms evalNCWord_congr
/-- info: 'BeyondTorsionAndCommutativity.evalNCWord_append' does not depend on any axioms -/
#guard_msgs in #print axioms evalNCWord_append
/-- info: 'BeyondTorsionAndCommutativity.evalNCWord_add' does not depend on any axioms -/
#guard_msgs in #print axioms evalNCWord_add
/-- info: 'BeyondTorsionAndCommutativity.evalNCWord_zero' does not depend on any axioms -/
#guard_msgs in #print axioms evalNCWord_zero
/-- info: 'BeyondTorsionAndCommutativity.evalNCWord_zsmul' does not depend on any axioms -/
#guard_msgs in #print axioms evalNCWord_zsmul
/-- info: 'BeyondTorsionAndCommutativity.evalNCPoly_zero_arg' does not depend on any axioms -/
#guard_msgs in #print axioms evalNCPoly_zero_arg
/-- info: 'BeyondTorsionAndCommutativity.evalNCPoly_map_add' does not depend on any axioms -/
#guard_msgs in #print axioms evalNCPoly_map_add
/-- info: 'BeyondTorsionAndCommutativity.evalNCPoly_add' does not depend on any axioms -/
#guard_msgs in #print axioms evalNCPoly_add
/-- info: 'BeyondTorsionAndCommutativity.evalNCPoly_scaleWord' depends on axioms: [propext] -/
#guard_msgs in #print axioms evalNCPoly_scaleWord
/-- info: 'BeyondTorsionAndCommutativity.evalNCPoly_mul' depends on axioms: [propext] -/
#guard_msgs in #print axioms evalNCPoly_mul
/-- info: 'BeyondTorsionAndCommutativity.magmaEvalNCPoly_eq_evalNCPoly' does not depend on any axioms -/
#guard_msgs in #print axioms magmaEvalNCPoly_eq_evalNCPoly
/-- info: 'BeyondTorsionAndCommutativity.origin_e_automatic_linearity' does not depend on any axioms -/
#guard_msgs in #print axioms origin_e_automatic_linearity
/-- info: 'BeyondTorsionAndCommutativity.clifford_cl11_single_axiom_realization' depends on axioms: [propext] -/
#guard_msgs in #print axioms clifford_cl11_single_axiom_realization
/-- info: 'BeyondTorsionAndCommutativity.cl11_char0_noncomm_nonmedial' depends on axioms: [propext] -/
#guard_msgs in #print axioms cl11_char0_noncomm_nonmedial
/-- info: 'BeyondTorsionAndCommutativity.m2_Fp_realization_and_full_span' depends on axioms: [propext] -/
#guard_msgs in #print axioms m2_Fp_realization_and_full_span
/-- info: 'BeyondTorsionAndCommutativity.m2_F3_noncomm_nonmedial' depends on axioms: [propext] -/
#guard_msgs in #print axioms m2_F3_noncomm_nonmedial
/-- info: 'BeyondTorsionAndCommutativity.m2_F5_noncomm_nonmedial' depends on axioms: [propext] -/
#guard_msgs in #print axioms m2_F5_noncomm_nonmedial
/-- info: 'BeyondTorsionAndCommutativity.abGroup_prime_exp_card' depends on axioms: [propext] -/
#guard_msgs in #print axioms abGroup_prime_exp_card
/-- info: 'BeyondTorsionAndCommutativity.cl11_mod_prime_exact_spectrum' depends on axioms: [propext] -/
#guard_msgs in #print axioms cl11_mod_prime_exact_spectrum
/-- info: 'BeyondTorsionAndCommutativity.nilp_char2_single_axiom_realization' depends on axioms: [propext] -/
#guard_msgs in #print axioms nilp_char2_single_axiom_realization
/-- info: 'BeyondTorsionAndCommutativity.m3f2_order8_noncomm_nonmedial_and_full_span' depends on axioms: [propext] -/
#guard_msgs in #print axioms m3f2_order8_noncomm_nonmedial_and_full_span
/-- info: 'BeyondTorsionAndCommutativity.m3f2_exact_spectrum' depends on axioms: [propext] -/
#guard_msgs in #print axioms m3f2_exact_spectrum

end BeyondTorsionAndCommutativity

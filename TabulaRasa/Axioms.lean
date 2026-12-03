/-!
# TabulaRasa Blank-Slate Sandbox (`Axioms.lean`)

An isolated, zero-dependency algebraic sandbox.
Swap out the axioms below for any custom 1-to-3 equational axiom system over a
carrier type `α` and operation(s) — `Explorer.lean` automatically discovers all
carrier, operation, and equational axiom declarations in `TabulaRasa.Sandbox`.

Default system: **Left-Involutive Shelf** (a non-associative, non-commutative,
non-idempotent quandle-like structure with just 2 axioms):
1. Left self-distributivity: `op x (op y z) = op (op x y) (op x z)`
2. Left involutivity:        `op x (op x y) = y`
-/

namespace TabulaRasa.Sandbox

/-- Carrier type of the blank-slate algebraic structure. -/
axiom α : Type

/-- Single binary operation on the carrier. -/
axiom op : α → α → α

/-- Axiom 1: Left self-distributivity (quandle / shelf law). -/
axiom left_distrib : ∀ x y z : α, op x (op y z) = op (op x y) (op x z)

/-- Axiom 2: Left involutivity. -/
axiom left_invol : ∀ x y : α, op x (op x y) = y

end TabulaRasa.Sandbox

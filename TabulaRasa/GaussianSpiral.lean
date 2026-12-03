/-!
# Gaussian-Spiral 2-Variable Magma Sandbox (`GaussianSpiral.lean`)

Zero-import, 1-axiom, 2-variable non-associative, non-commutative, non-idempotent
magma sandbox:
  `op x (op (op y x) y) = y`

Non-trivial models include `op x y = x + 2y (mod 5)` over `ℤ/5ℤ` and
`op x y = (1 - i)x + iy` over `ℤ[i]`.
-/

namespace TabulaRasa.GaussianSpiral

axiom α : Type
axiom op : α → α → α

axiom spiral : ∀ x y : α, op x (op (op y x) y) = y

end TabulaRasa.GaussianSpiral

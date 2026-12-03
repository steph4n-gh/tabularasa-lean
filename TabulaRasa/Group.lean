/-!
# Group Theory Regression Benchmark Sandbox (`Group.lean`)

Zero-import, 3-axiom group sandbox with a 0-ary constant (`e`), 1-ary unary
operation (`inv`), and 2-ary binary operation (`mul`).

Classic Knuth-Bendix completion benchmark: from ONLY left identity, left
inverse, and associativity, TabulaRasa should automatically discover:
- `mul x e = x`
- `mul x (inv x) = e`
- `inv e = e`
- `inv (inv x) = x`
- `inv (mul x y) = mul (inv y) (inv x)`
-/

namespace TabulaRasa.Group

axiom α : Type
axiom e : α
axiom inv : α → α
axiom mul : α → α → α

axiom mul_assoc : ∀ x y z : α, mul (mul x y) z = mul x (mul y z)
axiom left_id   : ∀ x : α, mul e x = x
axiom left_inv  : ∀ x : α, mul (inv x) x = e

end TabulaRasa.Group

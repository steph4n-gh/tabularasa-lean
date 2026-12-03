/-!
# Idempotent Medial (Barycentric / Affine) Magma Sandbox (`MedialIdempotent.lean`)

Zero-import, 2-axiom non-associative, non-commutative algebraic sandbox:
1. Idempotence: `op x x = x`
2. Mediality (entropic law): `op (op x y) (op z w) = op (op x z) (op y w)`

Models include affine combinations `op x y = (1 - λ)x + λy` over any field.
-/

namespace TabulaRasa.MedialIdempotent

axiom α : Type
axiom op : α → α → α

axiom idem   : ∀ x : α, op x x = x
axiom medial : ∀ x y z w : α, op (op x y) (op z w) = op (op x z) (op y w)

end TabulaRasa.MedialIdempotent

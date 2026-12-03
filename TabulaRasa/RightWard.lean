/-!
# Right-Ward / Transitive Subtraction Magma Sandbox (`RightWard.lean`)

Zero-import, 1-axiom non-associative magma sandbox:
  `op (op x y) (op z y) = op x z`

Holds in every (even non-abelian) group under `op x y = x * y⁻¹`, as well as
non-group models such as left projection `op x y = x`.
-/

namespace TabulaRasa.RightWard

axiom α : Type
axiom op : α → α → α

axiom right_ward : ∀ x y z : α, op (op x y) (op z y) = op x z

end TabulaRasa.RightWard

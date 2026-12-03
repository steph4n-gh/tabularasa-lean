/-!
# Central Groupoid Sandbox (`CentralGroupoid.lean`)

Zero-import, 1-axiom non-associative magma sandbox (Evans 1967 / Knuth 1970):
  `op (op x y) (op y z) = y`

Models correspond to digraphs with a unique directed path of length 2 between
every pair of vertices (finite models have order n²: 1, 4, 9, 16, ...).
-/

namespace TabulaRasa.CentralGroupoid

axiom α : Type
axiom op : α → α → α

axiom central : ∀ x y z : α, op (op x y) (op y z) = y

end TabulaRasa.CentralGroupoid

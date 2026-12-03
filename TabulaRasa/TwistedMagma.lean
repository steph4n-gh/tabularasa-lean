/-!
# Twisted Non-Associative Magma Sandbox (`TwistedMagma.lean`)

Zero-import, 1-axiom non-associative magma sandbox:
  `op x (op (op y x) z) = op y (op z x)`
-/

namespace TabulaRasa.TwistedMagma

axiom α : Type
axiom op : α → α → α

axiom twisted : ∀ x y z : α, op x (op (op y x) z) = op y (op z x)

end TabulaRasa.TwistedMagma

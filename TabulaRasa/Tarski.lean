/-!
# Tarski's Single-Axiom Abelian Group Sandbox (`Tarski.lean`)

Zero-import, 1-axiom magma sandbox for Tarski's (1938) single identity
characterizing Abelian groups under subtraction (`op x y = x - y`):
  `op x (op y (op z (op x y))) = z`
-/

namespace TabulaRasa.Tarski

axiom α : Type
axiom op : α → α → α

axiom tarski : ∀ x y z : α, op x (op y (op z (op x y))) = z

end TabulaRasa.Tarski

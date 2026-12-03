import Discovered.TernaryAustin

/-!
# TabulaRasa v3 — Discovery Campaign Frontier Theorems

100% standalone, **zero-Mathlib, zero-`sorry`, zero-`native_decide`, zero-`Classical.choice`,
zero-`Quot.sound`, zero-`Lean.ofReduceBool`** Lean 4 formalization of the headline discoveries
from the TabulaRasa v3 multi-track equational discovery campaign:

1. **Lexicographically Optimal `(5 ops, 5 vars)` Single Axiom for Non-Abelian Heaps (`H5b`):**
   - `nonabelian_heap_5op_5var_iff`:
     `t (t (t y z u) (t (t v x y) z u) v) z z = x` ↔ `{MalL, MalR, ParaAssoc}`
   - Strictly improves our prior `(5 ops, 6 vars)` axiom `W11_6v` (`TernarySingleAxioms.lean`)
     from 6 variables down to **5 variables**, with a 29-step TabulaRasa-synthesized core lemma
     (`h5b_g_id`) and **ZERO axioms**.
   - Together with the kernel-certified global operator lower bound ($\ge 5$ ops,
     `nonabelian_heap_le4op_impossible_all_vars`) and our exhaustive 10-thread zero-randomness
     C audit of all 1,201,200 $\mathbb{Z}_2$-canonical (2,342,340 rooted) `(5 ops, 4 vars)`
     free-group-valid equations across all 273 rooted 5-op trees (0 survivors against
     `Fin 2`, `Fin 3`, `Fin 5`, `M_16`, Chein `M_12`, and Octonion `Q_16`), this pins the
     lexicographically minimal Non-Abelian Heap single axiom to `(5 ops, 5 vars)`.

2. **The 16-Element Determinant-Cocycle Obstruction (`M_16 = F_2^3 ×_det F_2`):**
   - `tDet16 : Fin 16 → Fin 16 → Fin 16 → Fin 16`, defined by
     `t((x, r), (y, s), (z, u)) = (x ⊕ y ⊕ z, r ⊕ s ⊕ u ⊕ det_{F_2}(x, y, z))`.
   - Proved in Lean (`[propext]` only) to be a Minority algebra (`MalL`, `MalR`, `MinMid`)
     that satisfies BOTH 4-variable near-associative laws `hNearR`
     (`t (t a b c) d b = t a b (t c d b)`) and `hNearL` (`t (t a b c) a d = t a b (t c a d)`),
     plus `hFlip` (`t y (t u x y) u = x`), yet violates full 5-variable `ParaAssoc` at
     `(0, 1, 0, 2, 4)`.
   - Directly refutes in the Lean kernel (`tDet16_refutes_H5a_H5e_H4b`, `[propext]` only)
     the subtle 5-op near-associative candidates `H5a`, `H5e`, and `H4b` — all of which
     pass every order $\le 5$ finite model, `SQS(10)`, Chein `M_12`, Octonion `Q_16`,
     and every group extension on `S_3`, `D_4`, `Q_8`, `A_4`, `Z_2^3`, `Z_3^2`, and `Z_4 × Z_2`.

3. **Two Brand-New Right-Nested Globally Optimal `(3 ops, 4 vars)` Abelian Heap Single Axioms:**
   - `abelian_heap_3op_4var_4553_iff`: `t x y (t z (t x y w) w) = z` ↔ Abelian Heap
   - `abelian_heap_3op_4var_4613_iff`: `t x y (t y (t x z w) w) = z` ↔ Abelian Heap
   - Discovered by TabulaRasa's exhaustive 7,144-law 3-op 4-var sweep (`hunt-ternary --ops 3 --max-vars 4`),
     having right-nested tree shape distinct from the balanced pair `[1255]`/`[1279]`,
     and matching both global lower bounds ($\ge 3$ ops, $\ge 4$ vars).

4. **Independent 4-Variable Non-Overlapping 1-Rule Ternary Austin Law (`[3247]`):**
   - `t x y (t z (t x w x) z) = w`
   - Proved to have only trivial ($\le 1$-element) finite models
     (`ternary_3op_4var_3247_austin_finite_trivial`, **ZERO axioms**), an unconditional infinite
     free-term normal-form model `t3247NF` on `TerNF` (`ternary_3op_4var_3247_austin_infinite_model`,
     `[propext]` only), and full semantic independence from ALL 6 $S_3$-slot permutations of the
     2-op Austin law, `[589]`, and `T796` (`ternary_3op_4var_3247_independent_all_S3`, `[propext]` only).

5. **Cyclotomic & Quadratic-Reciprocity Ternary Spectrum-Gap Laws (`[5082]`, `[2578]`, `[1257]`):**
   - `[5082]` `t x y (t z (t y x z) y) = z`: governed by $2b^2 + b + 1 = 0$ ($\Delta = -7$,
     $\mathbb{Q}(\sqrt{-7})$ quadratic-reciprocity spectrum; external Z3 `QF_UFBV` finds no models
     of orders 2–5); verified models on `Fin 7` (`3x + 5y + z mod 7`) and $\mathbb{F}_9$.
   - `[2578]` `t x y (t z z (t y x x)) = z`: governed by $c^4 + c^2 + 1 = 0$ ($\Phi_3 \cdot \Phi_6$
     spectrum; external Z3 `QF_UFBV` finds no models of orders 2, 3, 5, 6); verified models on
     $\mathbb{F}_4$ and `Fin 7` (`x + 3y + 2z mod 7`).
   - `[1257]` `t x (t y x z) (t z x y) = z`: external Z3 finds no models of orders 2–4; verified
     exact minimum-order model on `Fin 5` (`x + y + 3z mod 5`).

6. **Order-5 Binary Magma Atlas Campaign Highlights (`[2819]` & `[2203]`):**
   - `[2819]` `op x (op (op x (op y x)) (op y z)) = z`: universally forces left-distributivity
     (`bin5_2819_left_distrib`, 9 steps, **ZERO axioms**).
   - `[2203]` `op x (op (op x y) (op (op x z) x)) = x`: certified-confluent 4-rule KBO system
     forcing `op x (op x (op x x)) = x` (`bin5_2203_cube_idem`, 3 steps, **ZERO axioms**),
     paired with an essential, non-commutative, non-associative, non-idempotent 4-element model
     (`bin5_2203_essential_model_fin4`, **ZERO axioms**).

Every public theorem in this file passes compile-time `#guard_msgs in #print axioms` with
zero `sorryAx`, zero `Classical.choice`, zero `Quot.sound`, and zero `Lean.ofReduceBool`
(20 of 26 public theorems depend on **ZERO axioms**; the 6 `tDet16`/`t3247NF` theorems depend
only on `[propext]`).
-/

namespace TabulaRasa.Discovered.CampaignFrontier

open TabulaRasa.Discovered.TernaryAustin

/-! ### 1. Lexicographically Optimal `(5 ops, 5 vars)` Non-Abelian Heap Single Axiom (`H5b`) -/

private theorem h5b_g_id {α : Type} (t : α → α → α → α) (g P : α → α → α)
    (h1 : ∀ a z : α, t a z z = g z a)
    (hP : ∀ z a : α, g z (P z a) = a)
    (hA : ∀ x y z v : α, g z (t (g z y) (g z (t v x y)) v) = x)
    (hBdiag : ∀ v x y z : α, g z (t (g z v) x (g z y)) = g z (t v x y))
    (hE4z : ∀ a z u : α, g z (t a z (t z z u)) = t a z u)
    (hB : ∀ v x y z u : α, g z (t (g z v) x (t y z u)) = t (t v x y) z u) :
    ∀ x0 x1 : α, g x0 x1 = x1 :=
  fun x0 x1 =>
    let h := Eq.symm (h1 x1 x0)
    let h := h.trans (Eq.symm (hE4z x1 x0 x0))
    let h := h.trans (congrArg (g x0) (congrArg (t x1 x0) (h1 x0 x0)))
    let h := h.trans (congrArg (g x0) (congrArg (t x1 x0) (congrArg (g x0) (Eq.symm (hA x0 (g x0 x0) x0 (t x0 x0 (g x0 (g x0 x0))))))))
    let h := h.trans (congrArg (g x0) (congrArg (t x1 x0) (congrArg (g x0) (congrArg (g x0) (congrFun (congrArg (t (g x0 (g x0 x0))) (congrArg (g x0) (congrArg (t (t x0 x0 (g x0 (g x0 x0))) x0) (Eq.symm (h1 x0 x0))))) (t x0 x0 (g x0 (g x0 x0))))))))
    let h := h.trans (congrArg (g x0) (congrArg (t x1 x0) (congrArg (g x0) (congrArg (g x0) (congrFun (congrArg (t (g x0 (g x0 x0))) (hE4z (t x0 x0 (g x0 (g x0 x0))) x0 x0)) (t x0 x0 (g x0 (g x0 x0))))))))
    let h := h.trans (congrArg (g x0) (congrArg (t x1 x0) (congrArg (g x0) (congrArg (g x0) (congrFun (congrArg (t (g x0 (g x0 x0))) (h1 (t x0 x0 (g x0 (g x0 x0))) x0)) (t x0 x0 (g x0 (g x0 x0))))))))
    let h := h.trans (congrArg (g x0) (congrArg (t x1 x0) (congrArg (g x0) (congrArg (g x0) (congrFun (congrArg (t (g x0 (g x0 x0))) (congrArg (g x0) (congrFun (congrArg (t x0) (Eq.symm (hA x0 (g x0 x0) x0 (P x0 x0)))) (g x0 (g x0 x0))))) (t x0 x0 (g x0 (g x0 x0))))))))
    let h := h.trans (congrArg (g x0) (congrArg (t x1 x0) (congrArg (g x0) (congrArg (g x0) (congrFun (congrArg (t (g x0 (g x0 x0))) (congrArg (g x0) (congrFun (congrArg (t x0) (congrArg (g x0) (congrFun (congrArg (t (g x0 (g x0 x0))) (congrArg (g x0) (congrArg (t (P x0 x0) x0) (Eq.symm (h1 x0 x0))))) (P x0 x0)))) (g x0 (g x0 x0))))) (t x0 x0 (g x0 (g x0 x0))))))))
    let h := h.trans (congrArg (g x0) (congrArg (t x1 x0) (congrArg (g x0) (congrArg (g x0) (congrFun (congrArg (t (g x0 (g x0 x0))) (congrArg (g x0) (congrFun (congrArg (t x0) (congrArg (g x0) (congrFun (congrArg (t (g x0 (g x0 x0))) (hE4z (P x0 x0) x0 x0)) (P x0 x0)))) (g x0 (g x0 x0))))) (t x0 x0 (g x0 (g x0 x0))))))))
    let h := h.trans (congrArg (g x0) (congrArg (t x1 x0) (congrArg (g x0) (congrArg (g x0) (congrFun (congrArg (t (g x0 (g x0 x0))) (congrArg (g x0) (congrFun (congrArg (t x0) (congrArg (g x0) (congrFun (congrArg (t (g x0 (g x0 x0))) (h1 (P x0 x0) x0)) (P x0 x0)))) (g x0 (g x0 x0))))) (t x0 x0 (g x0 (g x0 x0))))))))
    let h := h.trans (congrArg (g x0) (congrArg (t x1 x0) (congrArg (g x0) (congrArg (g x0) (congrFun (congrArg (t (g x0 (g x0 x0))) (congrArg (g x0) (congrFun (congrFun (congrArg t (Eq.symm (hP x0 x0))) (g x0 (t (g x0 (g x0 x0)) (g x0 (P x0 x0)) (P x0 x0)))) (g x0 (g x0 x0))))) (t x0 x0 (g x0 (g x0 x0))))))))
    let h := h.trans (congrArg (g x0) (congrArg (t x1 x0) (congrArg (g x0) (congrArg (g x0) (congrFun (congrArg (t (g x0 (g x0 x0))) (hA (g x0 (P x0 x0)) (P x0 x0) x0 (g x0 (g x0 x0)))) (t x0 x0 (g x0 (g x0 x0))))))))
    let h := h.trans (congrArg (g x0) (congrArg (t x1 x0) (congrArg (g x0) (congrArg (g x0) (congrFun (congrArg (t (g x0 (g x0 x0))) (hP x0 x0)) (t x0 x0 (g x0 (g x0 x0))))))))
    let h := h.trans (congrArg (g x0) (congrArg (t x1 x0) (congrArg (g x0) (hB (g x0 x0) x0 x0 x0 (g x0 (g x0 x0))))))
    let h := h.trans (congrArg (g x0) (congrArg (t x1 x0) (congrArg (g x0) (congrFun (congrFun (congrArg t (h1 (g x0 x0) x0)) x0) (g x0 (g x0 x0))))))
    let h := h.trans (congrArg (g x0) (congrArg (t x1 x0) (congrArg (g x0) (congrFun (congrArg (t (g x0 (g x0 x0))) (Eq.symm (hA x0 (g x0 x0) x0 (P x0 (g x0 (g x0 x0)))))) (g x0 (g x0 x0))))))
    let h := h.trans (congrArg (g x0) (congrArg (t x1 x0) (congrArg (g x0) (congrFun (congrArg (t (g x0 (g x0 x0))) (congrArg (g x0) (congrFun (congrArg (t (g x0 (g x0 x0))) (congrArg (g x0) (congrArg (t (P x0 (g x0 (g x0 x0))) x0) (Eq.symm (h1 x0 x0))))) (P x0 (g x0 (g x0 x0)))))) (g x0 (g x0 x0))))))
    let h := h.trans (congrArg (g x0) (congrArg (t x1 x0) (congrArg (g x0) (congrFun (congrArg (t (g x0 (g x0 x0))) (congrArg (g x0) (congrFun (congrArg (t (g x0 (g x0 x0))) (hE4z (P x0 (g x0 (g x0 x0))) x0 x0)) (P x0 (g x0 (g x0 x0)))))) (g x0 (g x0 x0))))))
    let h := h.trans (congrArg (g x0) (congrArg (t x1 x0) (congrArg (g x0) (congrFun (congrArg (t (g x0 (g x0 x0))) (congrArg (g x0) (congrFun (congrArg (t (g x0 (g x0 x0))) (h1 (P x0 (g x0 (g x0 x0))) x0)) (P x0 (g x0 (g x0 x0)))))) (g x0 (g x0 x0))))))
    let h := h.trans (congrArg (g x0) (congrArg (t x1 x0) (congrArg (g x0) (congrFun (congrFun (congrArg t (Eq.symm (hP x0 (g x0 (g x0 x0))))) (g x0 (t (g x0 (g x0 x0)) (g x0 (P x0 (g x0 (g x0 x0)))) (P x0 (g x0 (g x0 x0)))))) (g x0 (g x0 x0))))))
    let h := h.trans (congrArg (g x0) (congrArg (t x1 x0) (hA (g x0 (P x0 (g x0 (g x0 x0)))) (P x0 (g x0 (g x0 x0))) x0 (g x0 (g x0 x0)))))
    let h := h.trans (congrArg (g x0) (congrArg (t x1 x0) (hP x0 (g x0 (g x0 x0)))))
    let h := h.trans (congrArg (g x0) (congrFun (congrFun (congrArg t (Eq.symm (hP x0 x1))) x0) (g x0 (g x0 x0))))
    let h := h.trans (hBdiag (P x0 x1) x0 (g x0 x0) x0)
    let h := h.trans (congrArg (g x0) (congrArg (t (P x0 x1) x0) (Eq.symm (h1 x0 x0))))
    let h := h.trans (hE4z (P x0 x1) x0 x0)
    let h := h.trans (h1 (P x0 x1) x0)
    let h := h.trans (hP x0 x1)
    h

/-- **Lexicographically Optimal `(5 ops, 5 vars)` Single Axiom for Non-Abelian Heaps (`H5b`):**
    `t (t (t y z u) (t (t v x y) z u) v) z z = x`
    Exact bidirectional (`↔`) characterization of Non-Abelian Heaps with **ZERO axioms**,
    strictly improving our prior `(5 ops, 6 vars)` axiom `W11_6v`. -/
theorem nonabelian_heap_5op_5var_iff (α : Type) (t : α → α → α → α) :
    (∀ x y z u v : α, t (t (t y z u) (t (t v x y) z u) v) z z = x) ↔
    ((∀ x y : α, t x y y = x) ∧
     (∀ x y : α, t x x y = y) ∧
     (∀ a b c d e : α, t (t a b c) d e = t a b (t c d e))) := by
  constructor
  · intro ax
    let g : α → α → α := fun z a => t a z z
    let P : α → α → α := fun z a => t (t z z z) (t (t z a z) z z) z
    have h1 : ∀ a z : α, t a z z = g z a := fun _ _ => rfl
    have hP : ∀ z a : α, g z (P z a) = a := fun z a => ax a z z z z
    have hA : ∀ x y z v : α, g z (t (g z y) (g z (t v x y)) v) = x := fun x y z v => ax x y z z v
    have hB : ∀ v x y z u : α, g z (t (g z v) x (t y z u)) = t (t v x y) z u := fun v x y z u => by
      have hsub := ax (t (t v x y) z u) v z z (t y z u)
      have hmid : t (t (t y z u) (t (t v x y) z u) v) z z = x := ax x y z u v
      rw [hmid] at hsub
      exact hsub
    have hBdiag : ∀ v x y z : α, g z (t (g z v) x (g z y)) = g z (t v x y) := fun v x y z => hB v x y z z
    have hE4z : ∀ a z u : α, g z (t a z (t z z u)) = t a z u := fun a z u => by
      have h := hB (P z a) z z z u
      rw [hP z a, h1 (P z a) z, hP z a] at h
      exact h
    have hgid : ∀ z a : α, g z a = a := h5b_g_id t g P h1 hP hA hBdiag hE4z hB
    have hMalL : ∀ x y : α, t x y y = x := fun x y => hgid y x
    have hPA : ∀ a b c d e : α, t (t a b c) d e = t a b (t c d e) := fun a b c d e => by
      have h := hB a b c d e
      rw [hgid d a, hgid d _] at h
      exact h.symm
    have hInv : ∀ a b : α, t a (t a b a) a = b := fun a b => by
      have h := hA b a a a
      rw [hgid a a, hgid a (t a b a), hgid a _] at h
      exact h
    have hMalR : ∀ a b : α, t a a b = b := fun a b =>
      calc t a a b
          = t a a (t a (t a b a) a) := congrArg (t a a) (hInv a b).symm
        _ = t (t a a a) (t a b a) a := (hPA a a a (t a b a) a).symm
        _ = t a (t a b a) a         := by rw [hMalL a a]
        _ = b                       := hInv a b
    exact ⟨hMalL, hMalR, hPA⟩
  · rintro ⟨hL, hR, hPA⟩ x y z u v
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
    calc t (t (t y z u) (t (t v x y) z u) v) z z
        = t (t y z u) (t (t v x y) z u) v       := hL _ z
      _ = t (t (t y z u) u z) (t v x y) v       := (hMid (t y z u) u z (t v x y) v).symm
      _ = t y (t v x y) v                       := by rw [hCancel y z u]
      _ = t (t y y x) v v                       := (hMid y y x v v).symm
      _ = t y y x                               := hL (t y y x) v
      _ = x                                     := hR y x

/-! ### 2. The 16-Element Determinant-Cocycle Obstruction (`M_16 = F_2^3 ×_det F_2`) -/

private def natEqBool : Nat → Nat → Bool
  | 0, 0         => true
  | m + 1, n + 1 => natEqBool m n
  | _, _         => false

private def xor8Val (a b : Nat) : Nat :=
  let a0 := a % 2; let a1 := (a / 2) % 2; let a2 := (a / 4) % 2
  let b0 := b % 2; let b1 := (b / 2) % 2; let b2 := (b / 4) % 2
  ((a0 + b0) % 2) + 2 * ((a1 + b1) % 2) + 4 * ((a2 + b2) % 2)

private def xor8 (a b : Fin 8) : Fin 8 :=
  ⟨xor8Val a.val b.val % 8, Nat.mod_lt _ (by decide)⟩

private def detF2 (x y z : Fin 8) : Bool :=
  let x0 := x.val % 2; let x1 := (x.val / 2) % 2; let x2 := x.val / 4
  let y0 := y.val % 2; let y1 := (y.val / 2) % 2; let y2 := y.val / 4
  let z0 := z.val % 2; let z1 := (z.val / 2) % 2; let z2 := z.val / 4
  let d := (x0 * (y1 * z2 + y2 * z1) + x1 * (y0 * z2 + y2 * z0) + x2 * (y0 * z1 + y1 * z0)) % 2
  natEqBool d 1

private def detVec (a : Fin 16) : Fin 8 :=
  ⟨a.val % 8, Nat.mod_lt a.val (by decide)⟩

private def detBit (a : Fin 16) : Bool :=
  natEqBool (a.val / 8) 1

private def boolToEight : Bool → Nat
  | true  => 8
  | false => 0

private def mkDet16 (v : Fin 8) (r : Bool) : Fin 16 :=
  ⟨(v.val + boolToEight r) % 16, Nat.mod_lt _ (by decide)⟩

/-- The 16-element determinant-cocycle Minority algebra `M_16 = F_2^3 ×_det F_2`:
    `t((x, r), (y, s), (z, u)) = (x ⊕ y ⊕ z, r ⊕ s ⊕ u ⊕ det_{F_2}(x, y, z))`. -/
def tDet16 (a b c : Fin 16) : Fin 16 :=
  mkDet16 (xor8 (xor8 (detVec a) (detVec b)) (detVec c))
    (xor (xor (detBit a) (detBit b)) (xor (detBit c) (detF2 (detVec a) (detVec b) (detVec c))))

private theorem detVec_mkDet16 (v : Fin 8) (r : Bool) : detVec (mkDet16 v r) = v := by
  revert v r; decide

private theorem detBit_mkDet16 (v : Fin 8) (r : Bool) : detBit (mkDet16 v r) = r := by
  revert v r; decide

private theorem mkDet16_eta (a : Fin 16) : mkDet16 (detVec a) (detBit a) = a := by
  revert a; decide

private theorem xor_bool_assoc (a b c : Bool) : xor (xor a b) c = xor a (xor b c) := by
  cases a <;> cases b <;> cases c <;> rfl

private theorem xor_bool_comm (a b : Bool) : xor a b = xor b a := by
  cases a <;> cases b <;> rfl

private theorem xor_bool_self (a : Bool) : xor a a = false := by
  cases a <;> rfl

private theorem xor_bool_false (a : Bool) : xor a false = a := by
  cases a <;> rfl

private theorem xor8_assoc (a b c : Fin 8) : xor8 (xor8 a b) c = xor8 a (xor8 b c) := by
  revert a b c; decide

private theorem xor8_comm (a b : Fin 8) : xor8 a b = xor8 b a := by
  revert a b; decide

private theorem xor8_self (a : Fin 8) : xor8 a a = ⟨0, by decide⟩ := by
  revert a; decide

private theorem xor8_zero (a : Fin 8) : xor8 a ⟨0, by decide⟩ = a := by
  revert a; decide

private theorem detF2_nearR (a b c d : Fin 8) :
    xor (detF2 (xor8 (xor8 a b) c) d b) (detF2 a b c) =
    xor (detF2 a b (xor8 (xor8 c d) b)) (detF2 c d b) := by
  revert a b c d; decide

private theorem detF2_nearL (a b c d : Fin 8) :
    xor (detF2 (xor8 (xor8 a b) c) a d) (detF2 a b c) =
    xor (detF2 a b (xor8 (xor8 c a) d)) (detF2 c a d) := by
  revert a b c d; decide

private theorem detF2_flip (x y u : Fin 8) :
    xor (detF2 y (xor8 (xor8 u x) y) u) (detF2 u x y) = false := by
  revert x y u; decide

private theorem bool_xor_eq_5 (ba bb bc bd d1 d2 d3 d4 : Bool)
    (hd : xor d1 d2 = xor d3 d4) :
    xor (xor (xor (xor ba bb) (xor bc d2)) bd) (xor bb d1) =
    xor (xor ba bb) (xor (xor (xor bc bd) (xor bb d4)) d3) := by
  cases ba <;> cases bb <;> cases bc <;> cases bd <;>
    cases d1 <;> cases d2 <;> cases d3 <;> cases d4 <;>
    first | rfl | exact absurd hd (by decide)

private theorem bool_xor_eq_5L (ba bb bc bd d1 d2 d3 d4 : Bool)
    (hd : xor d1 d2 = xor d3 d4) :
    xor (xor (xor (xor ba bb) (xor bc d2)) ba) (xor bd d1) =
    xor (xor ba bb) (xor (xor (xor bc ba) (xor bd d4)) d3) := by
  cases ba <;> cases bb <;> cases bc <;> cases bd <;>
    cases d1 <;> cases d2 <;> cases d3 <;> cases d4 <;>
    first | rfl | exact absurd hd (by decide)

private theorem bool_xor_flip (bx by_ bu d1 d2 : Bool)
    (hd : xor d1 d2 = false) :
    xor (xor by_ (xor (xor bu bx) (xor by_ d2))) (xor bu d1) = bx := by
  cases bx <;> cases by_ <;> cases bu <;> cases d1 <;> cases d2 <;>
    first | rfl | exact absurd hd (by decide)

private theorem xor8_pa_vec (a b c d e : Fin 8) :
    xor8 (xor8 (xor8 (xor8 a b) c) d) e = xor8 (xor8 a b) (xor8 (xor8 c d) e) := by
  rw [xor8_assoc (xor8 a b) c d, xor8_assoc (xor8 a b) (xor8 c d) e]

private theorem xor8_flip_vec (x y u : Fin 8) :
    xor8 (xor8 y (xor8 (xor8 u x) y)) u = x := by
  revert x y u; decide

/-- `tDet16` is a Minority algebra (satisfies `MalL`, `MalR`, and `MinMid`, `[propext]` only). -/
theorem tDet16_isMinority :
    (∀ x y : Fin 16, tDet16 x y y = x) ∧
    (∀ x y : Fin 16, tDet16 x x y = y) ∧
    (∀ x y : Fin 16, tDet16 x y x = y) := by
  decide

/-- `tDet16` satisfies `hFlip`, `hNearR`, and `hNearL` on all of `Fin 16` (`[propext]` only). -/
theorem tDet16_satisfies_hFlip_and_nearPA :
    (∀ x y u : Fin 16, tDet16 y (tDet16 u x y) u = x) ∧
    (∀ a b c d : Fin 16, tDet16 (tDet16 a b c) d b = tDet16 a b (tDet16 c d b)) ∧
    (∀ a b c d : Fin 16, tDet16 (tDet16 a b c) a d = tDet16 a b (tDet16 c a d)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x y u
    unfold tDet16
    rw [detVec_mkDet16, detBit_mkDet16, xor8_flip_vec,
        bool_xor_flip (detBit x) (detBit y) (detBit u) _ _ (detF2_flip (detVec x) (detVec y) (detVec u))]
    exact mkDet16_eta x
  · intro a b c d
    unfold tDet16
    rw [detVec_mkDet16, detBit_mkDet16, detVec_mkDet16, detBit_mkDet16, xor8_pa_vec]
    exact congrArg (mkDet16 _)
      (bool_xor_eq_5 (detBit a) (detBit b) (detBit c) (detBit d) _ _ _ _
        (detF2_nearR (detVec a) (detVec b) (detVec c) (detVec d)))
  · intro a b c d
    unfold tDet16
    rw [detVec_mkDet16, detBit_mkDet16, detVec_mkDet16, detBit_mkDet16, xor8_pa_vec]
    exact congrArg (mkDet16 _)
      (bool_xor_eq_5L (detBit a) (detBit b) (detBit c) (detBit d) _ _ _ _
        (detF2_nearL (detVec a) (detVec b) (detVec c) (detVec d)))

/-- `tDet16` is NOT a Heap: `ParaAssoc` fails at `(0, 1, 0, 2, 4)` (`15 ≠ 7`, `[propext]` only). -/
theorem tDet16_not_heap :
    tDet16 (tDet16 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩) ⟨2, by decide⟩ ⟨4, by decide⟩ ≠
    tDet16 ⟨0, by decide⟩ ⟨1, by decide⟩ (tDet16 ⟨0, by decide⟩ ⟨2, by decide⟩ ⟨4, by decide⟩) := by
  decide

/-- **Kernel Refutation of Near-Associative 5-Op Candidates (`H5a`, `H5e`, `H4b`) via `tDet16`:**
    Even though `H5a`, `H5e`, and `H4b` pass every finite check of order $\le 5$, `SQS(10)`,
    Chein `M_12`, Octonion `Q_16`, and all group extensions on `S_3`, `D_4`, `Q_8`, `A_4`, `Z_2^3`,
    and `Z_3^2`, all three hold identically in the non-Heap `tDet16` (`[propext]` only). -/
theorem tDet16_refutes_H5a_H5e_H4b :
    (∀ x y z u v : Fin 16, tDet16 (tDet16 (tDet16 y z x) (tDet16 (tDet16 u x y) z x) u) v v = x) ∧
    (∀ x y z u v : Fin 16, tDet16 (tDet16 (tDet16 y z u) (tDet16 (tDet16 z x y) z u) z) v v = x) ∧
    (∀ x y z u : Fin 16,   tDet16 (tDet16 (tDet16 y z x) (tDet16 (tDet16 u x y) z x) u) z z = x) ∧
    (tDet16 (tDet16 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩) ⟨2, by decide⟩ ⟨4, by decide⟩ ≠
     tDet16 ⟨0, by decide⟩ ⟨1, by decide⟩ (tDet16 ⟨0, by decide⟩ ⟨2, by decide⟩ ⟨4, by decide⟩)) := by
  have hMalL := tDet16_isMinority.1
  have ⟨hFlip, hNearR, hNearL⟩ := tDet16_satisfies_hFlip_and_nearPA
  have hH5a : ∀ x y z u v : Fin 16,
      tDet16 (tDet16 (tDet16 y z x) (tDet16 (tDet16 u x y) z x) u) v v = x := by
    intro x y z u v
    rw [hMalL, hNearR u x y z, hFlip x (tDet16 y z x) u]
  have hH5e : ∀ x y z u v : Fin 16,
      tDet16 (tDet16 (tDet16 y z u) (tDet16 (tDet16 z x y) z u) z) v v = x := by
    intro x y z u v
    rw [hMalL, hNearL z x y u, hFlip x (tDet16 y z u) z]
  exact ⟨hH5a, hH5e, fun x y z u => hH5a x y z u z, tDet16_not_heap⟩

/-! ### 3. Two Brand-New Right-Nested Globally Optimal `(3 ops, 4 vars)` Abelian Heap Single Axioms -/

theorem abheap4553_malL (α : Type) (t : α → α → α → α)
    (ax : ∀ x y z w : α, t x y (t z (t x y w) w) = z) :
    ∀ x y : α, t x y y = x :=
  fun x y =>
    let h := congrArg (t x y) (Eq.symm (ax x y y x))
    let h := h.trans (congrArg (t x y) (congrFun (congrArg (t x) (Eq.symm (ax x y y x))) (t y (t x y x) x)))
    let h := h.trans (ax x y x (t y (t x y x) x))
    h

theorem abheap4553_malR (α : Type) (t : α → α → α → α)
    (ax : ∀ x y z w : α, t x y (t z (t x y w) w) = z) :
    ∀ x y : α, t x x y = y :=
  fun x y =>
    let h := congrArg (t x x) (Eq.symm (ax y x y (t x (t y x y) y)))
    let h := h.trans (congrArg (t x x) (congrArg (t y x) (congrFun (congrArg (t y) (ax y x x y)) (t x (t y x y) y))))
    let h := h.trans (congrArg (t x x) (congrArg (t y x) (ax y x x y)))
    let h := h.trans (congrArg (t x x) (congrFun (congrArg (t y) (Eq.symm (ax x x x (t x (t x x x) x)))) x))
    let h := h.trans (congrArg (t x x) (congrFun (congrArg (t y) (congrArg (t x x) (congrFun (congrArg (t x) (ax x x x x)) (t x (t x x x) x)))) x))
    let h := h.trans (congrArg (t x x) (congrFun (congrArg (t y) (congrArg (t x x) (ax x x x x))) x))
    let h := h.trans (ax x x y x)
    h

theorem abheap4553_paraA (α : Type) (t : α → α → α → α)
    (ax : ∀ x y z w : α, t x y (t z (t x y w) w) = z) :
    ∀ x y z w u : α, t (t x y z) w u = t x y (t z w u) :=
  fun x y z w u =>
    let h := Eq.symm (ax x y (t (t x y z) w u) z)
    let h := h.trans (congrArg (t x y) (congrArg (t (t (t x y z) w u) (t x y z)) (Eq.symm (ax (t z w (t (t (t x y z) w u) (t x y z) w)) (t (t (t x y z) w u) (t x y z) w) z (t w (t (t z w (t (t (t x y z) w u) (t x y z) w)) (t (t (t x y z) w u) (t x y z) w) (t (t (t x y z) w u) (t x y z) w)) (t (t (t x y z) w u) (t x y z) w))))))
    let h := h.trans (congrArg (t x y) (congrArg (t (t (t x y z) w u) (t x y z)) (congrArg (t (t z w (t (t (t x y z) w u) (t x y z) w)) (t (t (t x y z) w u) (t x y z) w)) (congrFun (congrArg (t z) (ax (t z w (t (t (t x y z) w u) (t x y z) w)) (t (t (t x y z) w u) (t x y z) w) w (t (t (t x y z) w u) (t x y z) w))) (t w (t (t z w (t (t (t x y z) w u) (t x y z) w)) (t (t (t x y z) w u) (t x y z) w) (t (t (t x y z) w u) (t x y z) w)) (t (t (t x y z) w u) (t x y z) w))))))
    let h := h.trans (congrArg (t x y) (congrArg (t (t (t x y z) w u) (t x y z)) (congrArg (t (t z w (t (t (t x y z) w u) (t x y z) w)) (t (t (t x y z) w u) (t x y z) w)) (congrArg (t z w) (congrFun (congrArg (t w) (congrArg (t (t z w (t (t (t x y z) w u) (t x y z) w)) (t (t (t x y z) w u) (t x y z) w)) (Eq.symm (ax (t z w (t (t (t x y z) w u) (t x y z) w)) (t (t (t x y z) w u) (t x y z) w) (t (t (t x y z) w u) (t x y z) w) (t z w (t (t (t x y z) w u) (t x y z) w)))))) (t (t (t x y z) w u) (t x y z) w))))))
    let h := h.trans (congrArg (t x y) (congrArg (t (t (t x y z) w u) (t x y z)) (congrArg (t (t z w (t (t (t x y z) w u) (t x y z) w)) (t (t (t x y z) w u) (t x y z) w)) (congrArg (t z w) (congrFun (congrArg (t w) (congrArg (t (t z w (t (t (t x y z) w u) (t x y z) w)) (t (t (t x y z) w u) (t x y z) w)) (congrFun (congrArg (t (t z w (t (t (t x y z) w u) (t x y z) w))) (Eq.symm (ax (t z w (t (t (t x y z) w u) (t x y z) w)) (t (t (t x y z) w u) (t x y z) w) (t (t (t x y z) w u) (t x y z) w) (t z w (t (t (t x y z) w u) (t x y z) w))))) (t (t (t (t x y z) w u) (t x y z) w) (t (t z w (t (t (t x y z) w u) (t x y z) w)) (t (t (t x y z) w u) (t x y z) w) (t z w (t (t (t x y z) w u) (t x y z) w))) (t z w (t (t (t x y z) w u) (t x y z) w)))))) (t (t (t x y z) w u) (t x y z) w))))))
    let h := h.trans (congrArg (t x y) (congrArg (t (t (t x y z) w u) (t x y z)) (congrArg (t (t z w (t (t (t x y z) w u) (t x y z) w)) (t (t (t x y z) w u) (t x y z) w)) (congrArg (t z w) (congrFun (congrArg (t w) (ax (t z w (t (t (t x y z) w u) (t x y z) w)) (t (t (t x y z) w u) (t x y z) w) (t z w (t (t (t x y z) w u) (t x y z) w)) (t (t (t (t x y z) w u) (t x y z) w) (t (t z w (t (t (t x y z) w u) (t x y z) w)) (t (t (t x y z) w u) (t x y z) w) (t z w (t (t (t x y z) w u) (t x y z) w))) (t z w (t (t (t x y z) w u) (t x y z) w))))) (t (t (t x y z) w u) (t x y z) w))))))
    let h := h.trans (congrArg (t x y) (congrArg (t (t (t x y z) w u) (t x y z)) (congrArg (t (t z w (t (t (t x y z) w u) (t x y z) w)) (t (t (t x y z) w u) (t x y z) w)) (ax z w w (t (t (t x y z) w u) (t x y z) w)))))
    let h := h.trans (congrArg (t x y) (ax (t (t x y z) w u) (t x y z) (t z w (t (t (t x y z) w u) (t x y z) w)) w))
    let h := h.trans (congrArg (t x y) (congrArg (t z w) (congrFun (congrArg (t (t (t x y z) w u)) (Eq.symm (ax w (t u (t (t x y z) w u) u) (t x y z) (t u (t (t x y z) w u) u)))) w)))
    let h := h.trans (congrArg (t x y) (congrArg (t z w) (congrFun (congrArg (t (t (t x y z) w u)) (congrArg (t w (t u (t (t x y z) w u) u)) (congrFun (congrArg (t (t x y z)) (congrArg (t w (t u (t (t x y z) w u) u)) (Eq.symm (ax w (t u (t (t x y z) w u) u) (t u (t (t x y z) w u) u) w)))) (t u (t (t x y z) w u) u)))) w)))
    let h := h.trans (congrArg (t x y) (congrArg (t z w) (congrFun (congrArg (t (t (t x y z) w u)) (congrArg (t w (t u (t (t x y z) w u) u)) (congrFun (congrArg (t (t x y z)) (congrArg (t w (t u (t (t x y z) w u) u)) (congrFun (congrArg (t w) (Eq.symm (ax w (t u (t (t x y z) w u) u) (t u (t (t x y z) w u) u) w))) (t (t u (t (t x y z) w u) u) (t w (t u (t (t x y z) w u) u) w) w)))) (t u (t (t x y z) w u) u)))) w)))
    let h := h.trans (congrArg (t x y) (congrArg (t z w) (congrFun (congrArg (t (t (t x y z) w u)) (congrArg (t w (t u (t (t x y z) w u) u)) (congrFun (congrArg (t (t x y z)) (ax w (t u (t (t x y z) w u) u) w (t (t u (t (t x y z) w u) u) (t w (t u (t (t x y z) w u) u) w) w))) (t u (t (t x y z) w u) u)))) w)))
    let h := h.trans (congrArg (t x y) (congrArg (t z w) (congrFun (congrArg (t (t (t x y z) w u)) (congrArg (t w (t u (t (t x y z) w u) u)) (ax (t x y z) w u u))) w)))
    let h := h.trans (congrArg (t x y) (congrArg (t z w) (congrArg (t (t (t x y z) w u) (t w (t u (t (t x y z) w u) u) u)) (Eq.symm (ax u (t (t x y z) w u) w u)))))
    let h := h.trans (congrArg (t x y) (congrArg (t z w) (congrArg (t (t (t x y z) w u) (t w (t u (t (t x y z) w u) u) u)) (congrFun (congrArg (t u) (Eq.symm (ax (t (t x y z) w u) (t w (t u (t (t x y z) w u) u) u) (t (t x y z) w u) (t (t w (t u (t (t x y z) w u) u) u) (t (t (t x y z) w u) (t w (t u (t (t x y z) w u) u) u) (t (t x y z) w u)) (t (t x y z) w u))))) (t w (t u (t (t x y z) w u) u) u)))))
    let h := h.trans (congrArg (t x y) (congrArg (t z w) (congrArg (t (t (t x y z) w u) (t w (t u (t (t x y z) w u) u) u)) (congrFun (congrArg (t u) (congrArg (t (t (t x y z) w u) (t w (t u (t (t x y z) w u) u) u)) (congrFun (congrArg (t (t (t x y z) w u)) (ax (t (t x y z) w u) (t w (t u (t (t x y z) w u) u) u) (t w (t u (t (t x y z) w u) u) u) (t (t x y z) w u))) (t (t w (t u (t (t x y z) w u) u) u) (t (t (t x y z) w u) (t w (t u (t (t x y z) w u) u) u) (t (t x y z) w u)) (t (t x y z) w u))))) (t w (t u (t (t x y z) w u) u) u)))))
    let h := h.trans (congrArg (t x y) (congrArg (t z w) (congrArg (t (t (t x y z) w u) (t w (t u (t (t x y z) w u) u) u)) (congrFun (congrArg (t u) (congrArg (t (t (t x y z) w u) (t w (t u (t (t x y z) w u) u) u)) (ax (t (t x y z) w u) (t w (t u (t (t x y z) w u) u) u) (t w (t u (t (t x y z) w u) u) u) (t (t x y z) w u)))) (t w (t u (t (t x y z) w u) u) u)))))
    let h := h.trans (congrArg (t x y) (congrArg (t z w) (ax (t (t x y z) w u) (t w (t u (t (t x y z) w u) u) u) u (t w (t u (t (t x y z) w u) u) u))))
    h

theorem abheap4553_symO (α : Type) (t : α → α → α → α)
    (ax : ∀ x y z w : α, t x y (t z (t x y w) w) = z) :
    ∀ x y z : α, t x y z = t z y x :=
  fun x y z =>
    let h := Eq.symm (ax z y (t x y z) y)
    let h := h.trans (congrArg (t z y) (congrFun (congrArg (t (t x y z)) (congrArg (t z y) (Eq.symm (ax z y y z)))) y))
    let h := h.trans (congrArg (t z y) (congrFun (congrArg (t (t x y z)) (congrArg (t z y) (congrFun (congrArg (t z) (Eq.symm (ax z y y z))) (t y (t z y z) z)))) y))
    let h := h.trans (congrArg (t z y) (congrFun (congrArg (t (t x y z)) (ax z y z (t y (t z y z) z))) y))
    let h := h.trans (congrArg (t z y) (congrArg (t (t x y z) z) (Eq.symm (ax x y y z))))
    let h := h.trans (congrArg (t z y) (congrArg (t (t x y z) z) (congrArg (t x y) (congrFun (congrArg (t y) (Eq.symm (ax (t x y z) z (t x y z) (t z (t (t x y z) z (t x y z)) (t x y z))))) z))))
    let h := h.trans (congrArg (t z y) (congrArg (t (t x y z) z) (congrArg (t x y) (congrFun (congrArg (t y) (congrArg (t (t x y z) z) (congrFun (congrArg (t (t x y z)) (ax (t x y z) z z (t x y z))) (t z (t (t x y z) z (t x y z)) (t x y z))))) z))))
    let h := h.trans (congrArg (t z y) (congrArg (t (t x y z) z) (congrArg (t x y) (congrFun (congrArg (t y) (congrArg (t (t x y z) z) (ax (t x y z) z z (t x y z)))) z))))
    let h := h.trans (congrArg (t z y) (congrArg (t (t x y z) z) (congrFun (congrArg (t x) (Eq.symm (ax (t x y z) z y z))) (t y (t (t x y z) z z) z))))
    let h := h.trans (congrArg (t z y) (ax (t x y z) z x (t y (t (t x y z) z z) z)))
    h

/-- **Right-Nested Globally Optimal `(3 ops, 4 vars)` Abelian Heap Single Axiom (`[4553]`):**
    `t x y (t z (t x y w) w) = z` ↔ Abelian Heap (**ZERO axioms**). -/
theorem abelian_heap_3op_4var_4553_iff (α : Type) (t : α → α → α → α) :
    (∀ x y z w : α, t x y (t z (t x y w) w) = z) ↔
    ((∀ x y : α, t x y y = x) ∧
     (∀ x y : α, t x x y = y) ∧
     (∀ x y z w u : α, t (t x y z) w u = t x y (t z w u)) ∧
     (∀ x y z : α, t x y z = t z y x)) := by
  refine ⟨fun ax => ⟨abheap4553_malL α t ax, abheap4553_malR α t ax,
                      abheap4553_paraA α t ax, abheap4553_symO α t ax⟩, ?_⟩
  rintro ⟨hL, hR, hPA, hS⟩ x y z w
  calc t x y (t z (t x y w) w)
      = t x y (t w (t x y w) z) := congrArg (t x y) (hS z (t x y w) w)
    _ = t (t x y w) (t x y w) z := (hPA x y w (t x y w) z).symm
    _ = z                       := hR (t x y w) z

theorem abheap4613_malL (α : Type) (t : α → α → α → α)
    (ax : ∀ x y z w : α, t x y (t y (t x z w) w) = z) :
    ∀ x y : α, t x y y = x :=
  fun x y =>
    let h := congrFun (congrArg (t x) (Eq.symm (ax x x y (t y (t x y x) x)))) y
    let h := h.trans (congrFun (congrArg (t x) (congrArg (t x x) (congrFun (congrArg (t x) (ax x y y x)) (t y (t x y x) x)))) y)
    let h := h.trans (congrFun (congrArg (t x) (congrArg (t x x) (ax x y y x))) y)
    let h := h.trans (Eq.symm (ax x x (t x (t x x y) y) (t (t x (t x x y) y) (t x (t x (t x x y) y) x) x)))
    let h := h.trans (congrArg (t x x) (congrFun (congrArg (t x) (ax x (t x (t x x y) y) (t x (t x x y) y) x)) (t (t x (t x x y) y) (t x (t x (t x x y) y) x) x)))
    let h := h.trans (congrArg (t x x) (ax x (t x (t x x y) y) (t x (t x x y) y) x))
    let h := h.trans (ax x x x y)
    h

theorem abheap4613_malR (α : Type) (t : α → α → α → α)
    (ax : ∀ x y z w : α, t x y (t y (t x z w) w) = z) :
    ∀ x y : α, t x x y = y :=
  fun x y =>
    let h := congrArg (t x x) (Eq.symm (ax x y y x))
    let h := h.trans (congrArg (t x x) (congrFun (congrArg (t x) (Eq.symm (ax x y y x))) (t y (t x y x) x)))
    let h := h.trans (ax x x y (t y (t x y x) x))
    h

theorem abheap4613_paraA (α : Type) (t : α → α → α → α)
    (ax : ∀ x y z w : α, t x y (t y (t x z w) w) = z) :
    ∀ x y z w u : α, t (t x y z) w u = t x y (t z w u) :=
  fun x y z w u =>
    let h := Eq.symm (ax (t x y z) z (t (t x y z) w u) (t (t (t x y z) w u) (t (t x y z) w u) u))
    let h := h.trans (congrArg (t (t x y z) z) (congrFun (congrArg (t z) (ax (t x y z) (t (t x y z) w u) w u)) (t (t (t x y z) w u) (t (t x y z) w u) u)))
    let h := h.trans (congrArg (t (t x y z) z) (congrArg (t z w) (congrArg (t (t (t x y z) w u) (t (t x y z) w u)) (Eq.symm (ax (t (t x y z) w u) u u (t (t x y z) w u))))))
    let h := h.trans (congrArg (t (t x y z) z) (congrArg (t z w) (congrArg (t (t (t x y z) w u) (t (t x y z) w u)) (congrFun (congrArg (t (t (t x y z) w u)) (Eq.symm (ax (t (t x y z) w u) u u (t (t x y z) w u)))) (t u (t (t (t x y z) w u) u (t (t x y z) w u)) (t (t x y z) w u))))))
    let h := h.trans (congrArg (t (t x y z) z) (congrArg (t z w) (ax (t (t x y z) w u) (t (t x y z) w u) u (t u (t (t (t x y z) w u) u (t (t x y z) w u)) (t (t x y z) w u)))))
    let h := h.trans (Eq.symm (ax x x (t (t x y z) z (t z w u)) (t (t (t x y z) z (t z w u)) (t x y z) z)))
    let h := h.trans (congrArg (t x x) (congrFun (congrArg (t x) (ax x (t (t x y z) z (t z w u)) y z)) (t (t (t x y z) z (t z w u)) (t x y z) z)))
    let h := h.trans (congrArg (t x x) (Eq.symm (ax x (t x y (t (t (t x y z) z (t z w u)) (t x y z) z)) (t x y (t (t (t x y z) z (t z w u)) (t x y z) z)) x)))
    let h := h.trans (congrArg (t x x) (congrFun (congrArg (t x) (Eq.symm (ax x (t x y (t (t (t x y z) z (t z w u)) (t x y z) z)) (t x y (t (t (t x y z) z (t z w u)) (t x y z) z)) x))) (t (t x y (t (t (t x y z) z (t z w u)) (t x y z) z)) (t x (t x y (t (t (t x y z) z (t z w u)) (t x y z) z)) x) x)))
    let h := h.trans (ax x x (t x y (t (t (t x y z) z (t z w u)) (t x y z) z)) (t (t x y (t (t (t x y z) z (t z w u)) (t x y z) z)) (t x (t x y (t (t (t x y z) z (t z w u)) (t x y z) z)) x) x))
    let h := h.trans (congrArg (t x y) (congrArg (t (t (t x y z) z (t z w u)) (t x y z)) (Eq.symm (ax (t x y z) (t x y z) z (t z w u)))))
    let h := h.trans (congrArg (t x y) (congrArg (t (t (t x y z) z (t z w u)) (t x y z)) (congrArg (t (t x y z) (t x y z)) (Eq.symm (ax (t x y z) (t (t x y z) (t (t x y z) z (t z w u)) (t z w u)) (t (t x y z) (t (t x y z) z (t z w u)) (t z w u)) (t x y z))))))
    let h := h.trans (congrArg (t x y) (congrArg (t (t (t x y z) z (t z w u)) (t x y z)) (congrArg (t (t x y z) (t x y z)) (congrFun (congrArg (t (t x y z)) (Eq.symm (ax (t x y z) (t (t x y z) (t (t x y z) z (t z w u)) (t z w u)) (t (t x y z) (t (t x y z) z (t z w u)) (t z w u)) (t x y z)))) (t (t (t x y z) (t (t x y z) z (t z w u)) (t z w u)) (t (t x y z) (t (t x y z) (t (t x y z) z (t z w u)) (t z w u)) (t x y z)) (t x y z))))))
    let h := h.trans (congrArg (t x y) (congrArg (t (t (t x y z) z (t z w u)) (t x y z)) (ax (t x y z) (t x y z) (t (t x y z) (t (t x y z) z (t z w u)) (t z w u)) (t (t (t x y z) (t (t x y z) z (t z w u)) (t z w u)) (t (t x y z) (t (t x y z) (t (t x y z) z (t z w u)) (t z w u)) (t x y z)) (t x y z)))))
    let h := h.trans (congrArg (t x y) (congrArg (t (t (t x y z) z (t z w u)) (t x y z)) (congrFun (congrArg (t (t x y z)) (Eq.symm (ax (t (t x y z) z (t z w u)) (t (t x y z) z (t z w u)) (t (t x y z) z (t z w u)) (t z w u)))) (t z w u))))
    let h := h.trans (congrArg (t x y) (congrArg (t (t (t x y z) z (t z w u)) (t x y z)) (congrFun (congrArg (t (t x y z)) (congrArg (t (t (t x y z) z (t z w u)) (t (t x y z) z (t z w u))) (Eq.symm (ax (t (t x y z) z (t z w u)) (t (t (t x y z) z (t z w u)) (t (t (t x y z) z (t z w u)) (t (t x y z) z (t z w u)) (t z w u)) (t z w u)) (t (t (t x y z) z (t z w u)) (t (t (t x y z) z (t z w u)) (t (t x y z) z (t z w u)) (t z w u)) (t z w u)) (t (t x y z) z (t z w u)))))) (t z w u))))
    let h := h.trans (congrArg (t x y) (congrArg (t (t (t x y z) z (t z w u)) (t x y z)) (congrFun (congrArg (t (t x y z)) (congrArg (t (t (t x y z) z (t z w u)) (t (t x y z) z (t z w u))) (congrFun (congrArg (t (t (t x y z) z (t z w u))) (Eq.symm (ax (t (t x y z) z (t z w u)) (t (t (t x y z) z (t z w u)) (t (t (t x y z) z (t z w u)) (t (t x y z) z (t z w u)) (t z w u)) (t z w u)) (t (t (t x y z) z (t z w u)) (t (t (t x y z) z (t z w u)) (t (t x y z) z (t z w u)) (t z w u)) (t z w u)) (t (t x y z) z (t z w u))))) (t (t (t (t x y z) z (t z w u)) (t (t (t x y z) z (t z w u)) (t (t x y z) z (t z w u)) (t z w u)) (t z w u)) (t (t (t x y z) z (t z w u)) (t (t (t x y z) z (t z w u)) (t (t (t x y z) z (t z w u)) (t (t x y z) z (t z w u)) (t z w u)) (t z w u)) (t (t x y z) z (t z w u))) (t (t x y z) z (t z w u)))))) (t z w u))))
    let h := h.trans (congrArg (t x y) (congrArg (t (t (t x y z) z (t z w u)) (t x y z)) (congrFun (congrArg (t (t x y z)) (ax (t (t x y z) z (t z w u)) (t (t x y z) z (t z w u)) (t (t (t x y z) z (t z w u)) (t (t (t x y z) z (t z w u)) (t (t x y z) z (t z w u)) (t z w u)) (t z w u)) (t (t (t (t x y z) z (t z w u)) (t (t (t x y z) z (t z w u)) (t (t x y z) z (t z w u)) (t z w u)) (t z w u)) (t (t (t x y z) z (t z w u)) (t (t (t x y z) z (t z w u)) (t (t (t x y z) z (t z w u)) (t (t x y z) z (t z w u)) (t z w u)) (t z w u)) (t (t x y z) z (t z w u))) (t (t x y z) z (t z w u))))) (t z w u))))
    let h := h.trans (congrArg (t x y) (congrArg (t (t (t x y z) z (t z w u)) (t x y z)) (congrFun (congrArg (t (t x y z)) (congrFun (congrArg (t (t (t x y z) z (t z w u))) (congrArg (t (t (t x y z) z (t z w u)) (t (t x y z) z (t z w u))) (Eq.symm (ax (t (t x y z) z (t z w u)) (t z w u) (t z w u) (t (t x y z) z (t z w u)))))) (t z w u))) (t z w u))))
    let h := h.trans (congrArg (t x y) (congrArg (t (t (t x y z) z (t z w u)) (t x y z)) (congrFun (congrArg (t (t x y z)) (congrFun (congrArg (t (t (t x y z) z (t z w u))) (congrArg (t (t (t x y z) z (t z w u)) (t (t x y z) z (t z w u))) (congrFun (congrArg (t (t (t x y z) z (t z w u))) (Eq.symm (ax (t (t x y z) z (t z w u)) (t z w u) (t z w u) (t (t x y z) z (t z w u))))) (t (t z w u) (t (t (t x y z) z (t z w u)) (t z w u) (t (t x y z) z (t z w u))) (t (t x y z) z (t z w u)))))) (t z w u))) (t z w u))))
    let h := h.trans (congrArg (t x y) (congrArg (t (t (t x y z) z (t z w u)) (t x y z)) (congrFun (congrArg (t (t x y z)) (congrFun (congrArg (t (t (t x y z) z (t z w u))) (ax (t (t x y z) z (t z w u)) (t (t x y z) z (t z w u)) (t z w u) (t (t z w u) (t (t (t x y z) z (t z w u)) (t z w u) (t (t x y z) z (t z w u))) (t (t x y z) z (t z w u))))) (t z w u))) (t z w u))))
    let h := h.trans (congrArg (t x y) (ax (t (t x y z) z (t z w u)) (t x y z) (t z w u) (t z w u)))
    h

theorem abheap4613_symO (α : Type) (t : α → α → α → α)
    (ax : ∀ x y z w : α, t x y (t y (t x z w) w) = z) :
    ∀ x y z : α, t x y z = t z y x :=
  fun x y z =>
    let h := Eq.symm (ax (t y x (t x y z)) y (t x y z) (t x y z))
    let h := h.trans (congrArg (t (t y x (t x y z)) y) (congrFun (congrArg (t y) (congrFun (congrArg (t (t y x (t x y z))) (Eq.symm (ax (t y x (t x y z)) (t y x (t x y z)) (t x y z) (t (t x y z) (t (t y x (t x y z)) (t x y z) (t y x (t x y z))) (t y x (t x y z)))))) (t x y z))) (t x y z)))
    let h := h.trans (congrArg (t (t y x (t x y z)) y) (congrFun (congrArg (t y) (congrFun (congrArg (t (t y x (t x y z))) (congrArg (t (t y x (t x y z)) (t y x (t x y z))) (congrFun (congrArg (t (t y x (t x y z))) (ax (t y x (t x y z)) (t x y z) (t x y z) (t y x (t x y z)))) (t (t x y z) (t (t y x (t x y z)) (t x y z) (t y x (t x y z))) (t y x (t x y z)))))) (t x y z))) (t x y z)))
    let h := h.trans (congrArg (t (t y x (t x y z)) y) (congrFun (congrArg (t y) (congrFun (congrArg (t (t y x (t x y z))) (congrArg (t (t y x (t x y z)) (t y x (t x y z))) (ax (t y x (t x y z)) (t x y z) (t x y z) (t y x (t x y z))))) (t x y z))) (t x y z)))
    let h := h.trans (congrArg (t (t y x (t x y z)) y) (congrFun (congrArg (t y) (Eq.symm (ax (t y x (t x y z)) (t y x (t x y z)) (t (t y x (t x y z)) (t (t y x (t x y z)) (t y x (t x y z)) (t x y z)) (t x y z)) (t (t (t y x (t x y z)) (t (t y x (t x y z)) (t y x (t x y z)) (t x y z)) (t x y z)) (t (t y x (t x y z)) (t (t y x (t x y z)) (t (t y x (t x y z)) (t y x (t x y z)) (t x y z)) (t x y z)) (t y x (t x y z))) (t y x (t x y z)))))) (t x y z)))
    let h := h.trans (congrArg (t (t y x (t x y z)) y) (congrFun (congrArg (t y) (congrArg (t (t y x (t x y z)) (t y x (t x y z))) (congrFun (congrArg (t (t y x (t x y z))) (ax (t y x (t x y z)) (t (t y x (t x y z)) (t (t y x (t x y z)) (t y x (t x y z)) (t x y z)) (t x y z)) (t (t y x (t x y z)) (t (t y x (t x y z)) (t y x (t x y z)) (t x y z)) (t x y z)) (t y x (t x y z)))) (t (t (t y x (t x y z)) (t (t y x (t x y z)) (t y x (t x y z)) (t x y z)) (t x y z)) (t (t y x (t x y z)) (t (t y x (t x y z)) (t (t y x (t x y z)) (t y x (t x y z)) (t x y z)) (t x y z)) (t y x (t x y z))) (t y x (t x y z)))))) (t x y z)))
    let h := h.trans (congrArg (t (t y x (t x y z)) y) (congrFun (congrArg (t y) (congrArg (t (t y x (t x y z)) (t y x (t x y z))) (ax (t y x (t x y z)) (t (t y x (t x y z)) (t (t y x (t x y z)) (t y x (t x y z)) (t x y z)) (t x y z)) (t (t y x (t x y z)) (t (t y x (t x y z)) (t y x (t x y z)) (t x y z)) (t x y z)) (t y x (t x y z))))) (t x y z)))
    let h := h.trans (congrArg (t (t y x (t x y z)) y) (congrFun (congrArg (t y) (ax (t y x (t x y z)) (t y x (t x y z)) (t y x (t x y z)) (t x y z))) (t x y z)))
    let h := h.trans (congrArg (t (t y x (t x y z)) y) (Eq.symm (ax y y (t y (t y x (t x y z)) (t x y z)) (t (t y (t y x (t x y z)) (t x y z)) (t y (t y (t y x (t x y z)) (t x y z)) y) y))))
    let h := h.trans (congrArg (t (t y x (t x y z)) y) (congrArg (t y y) (congrFun (congrArg (t y) (ax y (t y (t y x (t x y z)) (t x y z)) (t y (t y x (t x y z)) (t x y z)) y)) (t (t y (t y x (t x y z)) (t x y z)) (t y (t y (t y x (t x y z)) (t x y z)) y) y))))
    let h := h.trans (congrArg (t (t y x (t x y z)) y) (congrArg (t y y) (ax y (t y (t y x (t x y z)) (t x y z)) (t y (t y x (t x y z)) (t x y z)) y)))
    let h := h.trans (congrArg (t (t y x (t x y z)) y) (ax y y x (t x y z)))
    let h := h.trans (congrFun (congrFun (congrArg t (congrArg (t y x) (congrFun (congrArg (t x) (Eq.symm (ax y y y z))) z))) y) x)
    let h := h.trans (congrFun (congrFun (congrArg t (congrArg (t y x) (congrFun (congrArg (t x) (congrArg (t y y) (Eq.symm (ax y (t y (t y y z) z) (t y (t y y z) z) y)))) z))) y) x)
    let h := h.trans (congrFun (congrFun (congrArg t (congrArg (t y x) (congrFun (congrArg (t x) (congrArg (t y y) (congrFun (congrArg (t y) (Eq.symm (ax y (t y (t y y z) z) (t y (t y y z) z) y))) (t (t y (t y y z) z) (t y (t y (t y y z) z) y) y)))) z))) y) x)
    let h := h.trans (congrFun (congrFun (congrArg t (congrArg (t y x) (congrFun (congrArg (t x) (ax y y (t y (t y y z) z) (t (t y (t y y z) z) (t y (t y (t y y z) z) y) y))) z))) y) x)
    let h := h.trans (congrFun (congrFun (congrArg t (congrArg (t y x) (congrFun (congrArg (t x) (congrFun (congrArg (t y) (congrArg (t y y) (Eq.symm (ax y z z y)))) z)) z))) y) x)
    let h := h.trans (congrFun (congrFun (congrArg t (congrArg (t y x) (congrFun (congrArg (t x) (congrFun (congrArg (t y) (congrArg (t y y) (congrFun (congrArg (t y) (Eq.symm (ax y z z y))) (t z (t y z y) y)))) z)) z))) y) x)
    let h := h.trans (congrFun (congrFun (congrArg t (congrArg (t y x) (congrFun (congrArg (t x) (congrFun (congrArg (t y) (ax y y z (t z (t y z y) y))) z)) z))) y) x)
    let h := h.trans (congrFun (congrFun (congrArg t (ax y x z z)) y) x)
    h

/-- **Right-Nested Globally Optimal `(3 ops, 4 vars)` Abelian Heap Single Axiom (`[4613]`):**
    `t x y (t y (t x z w) w) = z` ↔ Abelian Heap (**ZERO axioms**). -/
theorem abelian_heap_3op_4var_4613_iff (α : Type) (t : α → α → α → α) :
    (∀ x y z w : α, t x y (t y (t x z w) w) = z) ↔
    ((∀ x y : α, t x y y = x) ∧
     (∀ x y : α, t x x y = y) ∧
     (∀ x y z w u : α, t (t x y z) w u = t x y (t z w u)) ∧
     (∀ x y z : α, t x y z = t z y x)) := by
  refine ⟨fun ax => ⟨abheap4613_malL α t ax, abheap4613_malR α t ax,
                      abheap4613_paraA α t ax, abheap4613_symO α t ax⟩, ?_⟩
  rintro ⟨hL, hR, hPA, hS⟩ x y z w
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
  calc t x y (t y (t x z w) w)
      = t (t x y y) (t x z w) w := (hPA x y y (t x z w) w).symm
    _ = t x (t x z w) w         := by rw [hL x y]
    _ = t (t x w z) x w         := (hMid x w z x w).symm
    _ = t (t z w x) x w         := congrFun (congrFun (congrArg t (hS x w z)) x) w
    _ = z                       := hCancel z w x

/-! ### 4. Brand-New Independent 4-Variable 1-Rule Ternary Austin Law (`[3247]`) -/

/-- Every finite model of `[3247]`: `t x y (t z (t x w x) z) = w` has at most one element (ZERO axioms). -/
theorem ternary_3op_4var_3247_austin_finite_trivial {n : Nat}
    (t : Fin n → Fin n → Fin n → Fin n)
    (ax : ∀ x y z w : Fin n, t x y (t z (t x w x) z) = w) :
    ∀ a b : Fin n, a = b := by
  intro a b
  let g : Fin n → Fin n := fun w => t a (t a w a) a
  have hg_inj : ∀ w₁ w₂ : Fin n, g w₁ = g w₂ → w₁ = w₂ := by
    intro w₁ w₂ h
    calc w₁ = t a a (g w₁) := (ax a a a w₁).symm
         _  = t a a (g w₂) := congrArg (t a a) h
         _  = w₂           := ax a a a w₂
  have hg_surj := fin_injective_surjective hg_inj
  -- Outer `t a y u` is independent of `y` for all `u` because `g` is surjective:
  have hy_indep : ∀ y₁ y₂ u : Fin n, t a y₁ u = t a y₂ u := by
    intro y₁ y₂ u
    obtain ⟨w, hw⟩ := hg_surj u
    have hw' : t a (t a w a) a = u := hw
    calc t a y₁ u = t a y₁ (t a (t a w a) a) := congrArg (t a y₁) hw'.symm
         _        = w                        := ax a y₁ a w
         _        = t a y₂ (t a (t a w a) a) := (ax a y₂ a w).symm
         _        = t a y₂ u                 := congrArg (t a y₂) hw'
  -- In particular `t a (t a a a) a = t a (t a b a) a`, i.e., `g a = g b`:
  have hgab : g a = g b := hy_indep (t a a a) (t a b a) a
  exact hg_inj a b hgab

private def terNFBeq : TerNF → TerNF → Bool
  | .atom a, .atom b => a == b
  | .node a1 b1 c1, .node a2 b2 c2 => terNFBeq a1 a2 && terNFBeq b1 b2 && terNFBeq c1 c2
  | _, _ => false

private theorem terNFBeq_refl (x : TerNF) : terNFBeq x x = true := by
  induction x with
  | atom b => cases b <;> rfl
  | node a b c iha ihb ihc =>
    change terNFBeq a a && terNFBeq b b && terNFBeq c c = true
    rw [iha, ihb, ihc]; rfl

private theorem terNFBeq_eq {x y : TerNF} : terNFBeq x y = true → x = y := by
  induction x generalizing y with
  | atom a =>
    cases y with
    | atom b =>
      change (a == b) = true → TerNF.atom a = TerNF.atom b
      cases a <;> cases b <;> intro h <;> first | rfl | exact absurd h (by decide)
    | node _ _ _ => intro h; cases h
  | node a1 b1 c1 iha ihb ihc =>
    cases y with
    | atom _ => intro h; cases h
    | node a2 b2 c2 =>
      change (terNFBeq a1 a2 && terNFBeq b1 b2 && terNFBeq c1 c2) = true →
             TerNF.node a1 b1 c1 = TerNF.node a2 b2 c2
      intro h
      cases ha : terNFBeq a1 a2 with
      | false => rw [ha] at h; cases h
      | true =>
        cases hb : terNFBeq b1 b2 with
        | false => rw [ha, hb] at h; cases h
        | true =>
          cases hc : terNFBeq c1 c2 with
          | false => rw [ha, hb, hc] at h; cases h
          | true => rw [iha ha, ihb hb, ihc hc]

private def terNFSize : TerNF → Nat
  | .atom _     => 1
  | .node a b c => terNFSize a + terNFSize b + terNFSize c + 1

private theorem terNFSize_lt_left (a b c : TerNF) : terNFSize a < terNFSize (.node a b c) := by
  change terNFSize a < terNFSize a + terNFSize b + terNFSize c + 1
  exact Nat.lt_succ_of_le (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))

private theorem terNFSize_lt_mid (a b c : TerNF) : terNFSize b < terNFSize (.node a b c) := by
  change terNFSize b < terNFSize a + terNFSize b + terNFSize c + 1
  exact Nat.lt_succ_of_le (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _))

private theorem terNFSize_lt_right (a b c : TerNF) : terNFSize c < terNFSize (.node a b c) := by
  change terNFSize c < terNFSize a + terNFSize b + terNFSize c + 1
  exact Nat.lt_succ_of_le (Nat.le_add_left _ _)

private theorem terNFBeq_false_of_ne {x y : TerNF} (hne : x ≠ y) : terNFBeq x y = false := by
  cases h : terNFBeq x y with
  | false => rfl
  | true  => exact absurd (terNFBeq_eq h) hne

/-- Unconditional free-term normal-form operation on `TerNF` for the non-overlapping
    1-rule 4-variable Ternary Austin law `[3247]`: `t x y (t z (t x w x) z) = w`
    (pure `Bool` structural match, zero subtypes, zero quotients). -/
def t3247NF : TerNF → TerNF → TerNF → TerNF
  | x, y, .node z (.node x' w x'') z' =>
    match terNFBeq z z' && terNFBeq x x' && terNFBeq x x'' with
    | true  => w
    | false => .node x y (.node z (.node x' w x'') z')
  | x, y, u => .node x y u

private theorem t3247NF_step1 (x w : TerNF) : t3247NF x w x = .node x w x := by
  cases x with
  | atom _ => rfl
  | node z m z' =>
    cases m with
    | atom _ => rfl
    | node x' w' x'' =>
      change (match terNFBeq z z' && terNFBeq (.node z (.node x' w' x'') z') x' &&
                    terNFBeq (.node z (.node x' w' x'') z') x'' with
              | true  => w'
              | false => TerNF.node (.node z (.node x' w' x'') z') w (.node z (.node x' w' x'') z')) =
             TerNF.node (.node z (.node x' w' x'') z') w (.node z (.node x' w' x'') z')
      have hne : TerNF.node z (.node x' w' x'') z' ≠ x' := by
        intro heq
        have hlt := Nat.lt_trans (terNFSize_lt_left x' w' x'') (terNFSize_lt_mid z (.node x' w' x'') z')
        exact Nat.ne_of_lt hlt (congrArg terNFSize heq.symm)
      rw [terNFBeq_false_of_ne hne]
      cases terNFBeq z z' <;> rfl

private theorem t3247NF_step2 (z x w : TerNF) :
    t3247NF z (.node x w x) z = .node z (.node x w x) z := by
  cases z with
  | atom _ => rfl
  | node u m u' =>
    cases m with
    | atom _ => rfl
    | node z' w' z'' =>
      change (match terNFBeq u u' && terNFBeq (.node u (.node z' w' z'') u') z' &&
                    terNFBeq (.node u (.node z' w' z'') u') z'' with
              | true  => w'
              | false => TerNF.node (.node u (.node z' w' z'') u') (.node x w x) (.node u (.node z' w' z'') u')) =
             TerNF.node (.node u (.node z' w' z'') u') (.node x w x) (.node u (.node z' w' z'') u')
      have hne : TerNF.node u (.node z' w' z'') u' ≠ z' := by
        intro heq
        have hlt := Nat.lt_trans (terNFSize_lt_left z' w' z'') (terNFSize_lt_mid u (.node z' w' z'') u')
        exact Nat.ne_of_lt hlt (congrArg terNFSize heq.symm)
      rw [terNFBeq_false_of_ne hne]
      cases terNFBeq u u' <;> rfl

/-- Unconditional infinite model of the 4-variable Ternary Austin law `[3247]` (`[propext]` only). -/
theorem ternary_3op_4var_3247_austin_infinite_model :
    (∀ x y z w : TerNF, t3247NF x y (t3247NF z (t3247NF x w x) z) = w) ∧
    TerNF.atom true ≠ TerNF.atom false := by
  refine ⟨fun x y z w => ?_, fun h => by cases h⟩
  rw [t3247NF_step1 x w, t3247NF_step2 z x w]
  change (match terNFBeq z z && terNFBeq x x && terNFBeq x x with
          | true => w
          | false => TerNF.node x y (.node z (.node x w x) z)) = w
  rw [terNFBeq_refl z, terNFBeq_refl x]
  rfl

private def permOp3 (p : Nat) (t : TerNF → TerNF → TerNF → TerNF) (a b c : TerNF) : TerNF :=
  match p with
  | 0 => t a b c
  | 1 => t a c b
  | 2 => t b a c
  | 3 => t b c a
  | 4 => t c a b
  | _ => t c b a

/-- **Full $S_3$-Modulus Semantic Independence of `[3247]` (`[propext]` only):**
    The infinite free-term model `t3247NF` simultaneously falsifies ALL 6 $S_3$-slot permutations
    of (a) the 2-op Austin law `t x y (t x z x) = z`, (b) the 3-op 3-var Austin law `[589]`
    `t x y (t x z (t x x x)) = z`, and (c) the 3-op 3-var cyclic Austin law `T796`
    `t x y (t y z (t z x x)) = z`. -/
theorem ternary_3op_4var_3247_independent_all_S3 :
    let a := TerNF.atom true
    let b := TerNF.atom false
    ∀ p : Fin 6,
      let tp := permOp3 p.val t3247NF
      tp a a (tp a b a) ≠ b ∧
      tp a a (tp a b (tp a a a)) ≠ b ∧
      tp a a (tp a b (tp b a a)) ≠ b := by
  decide

/-! ### 5. Brand-New Cyclotomic & Quadratic-Reciprocity Ternary Spectrum-Gap Laws -/

/-- Order-7 affine model `3x + 5y + z (mod 7)` for `[5082]`: `t x y (t z (t y x z) y) = z`. -/
def t5082Fin7 (x y z : Fin 7) : Fin 7 :=
  ⟨(3 * x.val + 5 * y.val + z.val) % 7, Nat.mod_lt _ (by decide)⟩

/-- Law `[5082]`: `t x y (t z (t y x z) y) = z` ($\mathbb{Q}(\sqrt{-7})$ quadratic-reciprocity
    spectrum, external Z3 `QF_UFBV` finds no models of orders 2–5) admits a verified order-7
    prime model `3x + 5y + z (mod 7)` (ZERO axioms). -/
theorem ternary_3op_5082_order7_model :
    (∀ x y z : Fin 7, t5082Fin7 x y (t5082Fin7 z (t5082Fin7 y x z) y) = z) ∧
    (⟨0, by decide⟩ : Fin 7) ≠ ⟨1, by decide⟩ := by
  decide

private def plusF9 (x y : Fin 9) : Fin 9 :=
  ⟨((x.val % 3 + y.val % 3) % 3 + 3 * ((x.val / 3 + y.val / 3) % 3)) % 9,
    Nat.mod_lt _ (by decide)⟩

private def timesF9 (x y : Fin 9) : Fin 9 :=
  ⟨(((x.val % 3) * (y.val % 3) + 2 * (x.val / 3) * (y.val / 3)) % 3 +
    3 * (((x.val % 3) * (y.val / 3) + (x.val / 3) * (y.val % 3)) % 3)) % 9,
    Nat.mod_lt _ (by decide)⟩

/-- Order-9 model `x + (2 + i)y + iz` over $\mathbb{F}_9 = \mathbb{F}_3[i]$ for `[5082]`. -/
def t5082Fin9 (x y z : Fin 9) : Fin 9 :=
  plusF9 (plusF9 x (timesF9 ⟨5, by decide⟩ y)) (timesF9 ⟨3, by decide⟩ z)

/-- Law `[5082]` also admits a verified order-9 linear model over $\mathbb{F}_9$ (ZERO axioms). -/
theorem ternary_3op_5082_order9_model :
    (∀ x y z : Fin 9, t5082Fin9 x y (t5082Fin9 z (t5082Fin9 y x z) y) = z) ∧
    (⟨0, by decide⟩ : Fin 9) ≠ ⟨1, by decide⟩ := by
  decide

private def plusF4 (x y : Fin 4) : Fin 4 :=
  ⟨((x.val % 2 + y.val % 2) % 2) + 2 * ((x.val / 2 + y.val / 2) % 2), by
    revert x y; decide⟩

private def mulOmegaF4 (x : Fin 4) : Fin 4 :=
  match x.val with
  | 0 => ⟨0, by decide⟩
  | 1 => ⟨2, by decide⟩
  | 2 => ⟨3, by decide⟩
  | _ => ⟨1, by decide⟩

/-- Order-4 model `ωx + y + ωz` over $\mathbb{F}_4 = \mathbb{F}_2[\omega]$ for `[2578]`. -/
def t2578Fin4 (x y z : Fin 4) : Fin 4 :=
  plusF4 (plusF4 (mulOmegaF4 x) y) (mulOmegaF4 z)

/-- Law `[2578]`: `t x y (t z z (t y x x)) = z` ($\Phi_3 \cdot \Phi_6$ spectrum; external Z3
    `QF_UFBV` confirms no models of orders 2, 3, 5, 6) admits a verified order-4 model over
    $\mathbb{F}_4$ (ZERO axioms). -/
theorem ternary_3op_2578_order4_model :
    (∀ x y z : Fin 4, t2578Fin4 x y (t2578Fin4 z z (t2578Fin4 y x x)) = z) ∧
    (⟨0, by decide⟩ : Fin 4) ≠ ⟨1, by decide⟩ := by
  decide

/-- Order-7 affine model `x + 3y + 2z (mod 7)` for `[2578]`. -/
def t2578Fin7 (x y z : Fin 7) : Fin 7 :=
  ⟨(x.val + 3 * y.val + 2 * z.val) % 7, Nat.mod_lt _ (by decide)⟩

/-- Law `[2578]` also admits a verified smallest prime cyclic model on `Fin 7` (ZERO axioms). -/
theorem ternary_3op_2578_order7_model :
    (∀ x y z : Fin 7, t2578Fin7 x y (t2578Fin7 z z (t2578Fin7 y x x)) = z) ∧
    (⟨0, by decide⟩ : Fin 7) ≠ ⟨1, by decide⟩ := by
  decide

/-- Order-5 affine model `x + y + 3z (mod 5)` for `[1257]`: `t x (t y x z) (t z x y) = z`. -/
def t1257Fin5 (x y z : Fin 5) : Fin 5 :=
  ⟨(x.val + y.val + 3 * z.val) % 5, Nat.mod_lt _ (by decide)⟩

/-- Law `[1257]`: `t x (t y x z) (t z x y) = z` (external Z3 finds no models of orders 2–4)
    admits a verified order-5 model `x + y + 3z (mod 5)` (ZERO axioms). -/
theorem ternary_3op_1257_order5_model :
    (∀ x y z : Fin 5, t1257Fin5 x (t1257Fin5 y x z) (t1257Fin5 z x y) = z) ∧
    (⟨0, by decide⟩ : Fin 5) ≠ ⟨1, by decide⟩ := by
  decide

/-! ### 6. Order-5 Binary Magma Atlas Campaign Highlights (`[2819]` & `[2203]`) -/

/-- Order-5 magma law `[2819]` (`op x (op (op x (op y x)) (op y z)) = z`) universally
    forces left-distributivity `op (op x y) (op x z) = op x (op y z)` (9 steps, ZERO axioms). -/
theorem bin5_2819_left_distrib (α : Type) (op : α → α → α)
    (ax : ∀ x y z : α, op x (op (op x (op y x)) (op y z)) = z) :
    ∀ x y z : α, op (op x y) (op x z) = op x (op y z) :=
  fun x y z =>
    let h := congrFun (congrArg op (Eq.symm (ax x y (op x y)))) (op x z)
    let h := h.trans (congrFun (congrArg op (congrArg (op x) (congrArg (op (op x (op y x))) (Eq.symm (ax y x (op y (op x y))))))) (op x z))
    let h := h.trans (congrFun (congrArg op (ax x y (op (op y (op x y)) (op x (op y (op x y)))))) (op x z))
    let h := h.trans (Eq.symm (ax x (op y (op x y)) (op (op (op y (op x y)) (op x (op y (op x y)))) (op x z))))
    let h := h.trans (congrArg (op x) (congrArg (op (op x (op (op y (op x y)) x))) (ax (op y (op x y)) x z)))
    let h := h.trans (congrArg (op x) (Eq.symm (ax y x (op (op x (op (op y (op x y)) x)) z))))
    let h := h.trans (congrArg (op x) (congrArg (op y) (congrArg (op (op y (op x y))) (congrArg (op x) (congrArg (op (op x (op (op y (op x y)) x))) (Eq.symm (ax (op y (op x y)) (op y (op x y)) z)))))))
    let h := h.trans (congrArg (op x) (congrArg (op y) (congrArg (op (op y (op x y))) (ax x (op y (op x y)) (op (op (op y (op x y)) (op (op y (op x y)) (op y (op x y)))) (op (op y (op x y)) z))))))
    let h := h.trans (congrArg (op x) (congrArg (op y) (ax (op y (op x y)) (op y (op x y)) z)))
    h

/-- Certified-confluent order-5 magma law `[2203]` (`op x (op (op x y) (op (op x z) x)) = x`,
    complete 4-rule KBO system) universally forces `op x (op x (op x x)) = x` (3 steps, ZERO axioms). -/
theorem bin5_2203_cube_idem (α : Type) (op : α → α → α)
    (ax : ∀ x y z : α, op x (op (op x y) (op (op x z) x)) = x) :
    ∀ x : α, op x (op x (op x x)) = x :=
  fun x =>
    let h := congrArg (op x) (congrArg (op x) (congrFun (congrArg op (Eq.symm (ax x x x))) x))
    let h := h.trans (congrArg (op x) (congrFun (congrArg op (Eq.symm (ax x x x))) (op (op x (op (op x x) (op (op x x) x))) x)))
    let h := h.trans (ax x (op (op x x) (op (op x x) x)) (op (op x x) (op (op x x) x)))
    h

/-- Essential, non-commutative, non-associative, non-idempotent 4-element model of `[2203]`. -/
def op2203Fin4 (x y : Fin 4) : Fin 4 :=
  match x.val, y.val with
  | 3, 0 => ⟨0, by decide⟩
  | 3, 1 => ⟨2, by decide⟩
  | 3, 2 => ⟨3, by decide⟩
  | 3, _ => ⟨1, by decide⟩
  | _, 0 => ⟨1, by decide⟩
  | _, 1 => ⟨2, by decide⟩
  | _, 2 => ⟨0, by decide⟩
  | _, _ => ⟨1, by decide⟩

/-- Order-5 magma law `[2203]` admits a verified essential, non-commutative, non-associative,
    non-idempotent model on `Fin 4` (ZERO axioms). -/
theorem bin5_2203_essential_model_fin4 :
    (∀ x y z : Fin 4, op2203Fin4 x (op2203Fin4 (op2203Fin4 x y) (op2203Fin4 (op2203Fin4 x z) x)) = x) ∧
    (op2203Fin4 ⟨0, by decide⟩ ⟨0, by decide⟩ ≠ op2203Fin4 ⟨3, by decide⟩ ⟨0, by decide⟩) ∧
    (op2203Fin4 ⟨0, by decide⟩ ⟨0, by decide⟩ ≠ op2203Fin4 ⟨0, by decide⟩ ⟨1, by decide⟩) ∧
    (op2203Fin4 ⟨0, by decide⟩ ⟨1, by decide⟩ ≠ op2203Fin4 ⟨1, by decide⟩ ⟨0, by decide⟩) ∧
    (op2203Fin4 ⟨0, by decide⟩ ⟨0, by decide⟩ ≠ ⟨0, by decide⟩) ∧
    (op2203Fin4 (op2203Fin4 ⟨0, by decide⟩ ⟨1, by decide⟩) ⟨2, by decide⟩ ≠
     op2203Fin4 ⟨0, by decide⟩ (op2203Fin4 ⟨1, by decide⟩ ⟨2, by decide⟩)) := by
  decide

/-! ### Compile-Time Axiom-Hygiene Verification (`#guard_msgs in #print axioms`) -/

/-- info: 'TabulaRasa.Discovered.CampaignFrontier.bin5_2819_left_distrib' does not depend on any axioms -/
#guard_msgs in #print axioms bin5_2819_left_distrib

/-- info: 'TabulaRasa.Discovered.CampaignFrontier.bin5_2203_cube_idem' does not depend on any axioms -/
#guard_msgs in #print axioms bin5_2203_cube_idem

/-- info: 'TabulaRasa.Discovered.CampaignFrontier.bin5_2203_essential_model_fin4' does not depend on any axioms -/
#guard_msgs in #print axioms bin5_2203_essential_model_fin4

/-- info: 'TabulaRasa.Discovered.CampaignFrontier.nonabelian_heap_5op_5var_iff' does not depend on any axioms -/
#guard_msgs in #print axioms nonabelian_heap_5op_5var_iff

/-- info: 'TabulaRasa.Discovered.CampaignFrontier.tDet16_isMinority' depends on axioms: [propext] -/
#guard_msgs in #print axioms tDet16_isMinority

/-- info: 'TabulaRasa.Discovered.CampaignFrontier.tDet16_satisfies_hFlip_and_nearPA' depends on axioms: [propext] -/
#guard_msgs in #print axioms tDet16_satisfies_hFlip_and_nearPA

/-- info: 'TabulaRasa.Discovered.CampaignFrontier.tDet16_not_heap' depends on axioms: [propext] -/
#guard_msgs in #print axioms tDet16_not_heap

/-- info: 'TabulaRasa.Discovered.CampaignFrontier.tDet16_refutes_H5a_H5e_H4b' depends on axioms: [propext] -/
#guard_msgs in #print axioms tDet16_refutes_H5a_H5e_H4b

/-- info: 'TabulaRasa.Discovered.CampaignFrontier.abheap4553_malL' does not depend on any axioms -/
#guard_msgs in #print axioms abheap4553_malL
/-- info: 'TabulaRasa.Discovered.CampaignFrontier.abheap4553_malR' does not depend on any axioms -/
#guard_msgs in #print axioms abheap4553_malR
/-- info: 'TabulaRasa.Discovered.CampaignFrontier.abheap4553_paraA' does not depend on any axioms -/
#guard_msgs in #print axioms abheap4553_paraA
/-- info: 'TabulaRasa.Discovered.CampaignFrontier.abheap4553_symO' does not depend on any axioms -/
#guard_msgs in #print axioms abheap4553_symO
/-- info: 'TabulaRasa.Discovered.CampaignFrontier.abelian_heap_3op_4var_4553_iff' does not depend on any axioms -/
#guard_msgs in #print axioms abelian_heap_3op_4var_4553_iff

/-- info: 'TabulaRasa.Discovered.CampaignFrontier.abheap4613_malL' does not depend on any axioms -/
#guard_msgs in #print axioms abheap4613_malL
/-- info: 'TabulaRasa.Discovered.CampaignFrontier.abheap4613_malR' does not depend on any axioms -/
#guard_msgs in #print axioms abheap4613_malR
/-- info: 'TabulaRasa.Discovered.CampaignFrontier.abheap4613_paraA' does not depend on any axioms -/
#guard_msgs in #print axioms abheap4613_paraA
/-- info: 'TabulaRasa.Discovered.CampaignFrontier.abheap4613_symO' does not depend on any axioms -/
#guard_msgs in #print axioms abheap4613_symO
/-- info: 'TabulaRasa.Discovered.CampaignFrontier.abelian_heap_3op_4var_4613_iff' does not depend on any axioms -/
#guard_msgs in #print axioms abelian_heap_3op_4var_4613_iff

/-- info: 'TabulaRasa.Discovered.CampaignFrontier.ternary_3op_4var_3247_austin_finite_trivial' does not depend on any axioms -/
#guard_msgs in #print axioms ternary_3op_4var_3247_austin_finite_trivial

/-- info: 'TabulaRasa.Discovered.CampaignFrontier.ternary_3op_4var_3247_austin_infinite_model' depends on axioms: [propext] -/
#guard_msgs in #print axioms ternary_3op_4var_3247_austin_infinite_model

/-- info: 'TabulaRasa.Discovered.CampaignFrontier.ternary_3op_4var_3247_independent_all_S3' depends on axioms: [propext] -/
#guard_msgs in #print axioms ternary_3op_4var_3247_independent_all_S3

/-- info: 'TabulaRasa.Discovered.CampaignFrontier.ternary_3op_5082_order7_model' does not depend on any axioms -/
#guard_msgs in #print axioms ternary_3op_5082_order7_model

/-- info: 'TabulaRasa.Discovered.CampaignFrontier.ternary_3op_5082_order9_model' does not depend on any axioms -/
#guard_msgs in #print axioms ternary_3op_5082_order9_model

/-- info: 'TabulaRasa.Discovered.CampaignFrontier.ternary_3op_2578_order4_model' does not depend on any axioms -/
#guard_msgs in #print axioms ternary_3op_2578_order4_model

/-- info: 'TabulaRasa.Discovered.CampaignFrontier.ternary_3op_2578_order7_model' does not depend on any axioms -/
#guard_msgs in #print axioms ternary_3op_2578_order7_model

/-- info: 'TabulaRasa.Discovered.CampaignFrontier.ternary_3op_1257_order5_model' does not depend on any axioms -/
#guard_msgs in #print axioms ternary_3op_1257_order5_model

end TabulaRasa.Discovered.CampaignFrontier

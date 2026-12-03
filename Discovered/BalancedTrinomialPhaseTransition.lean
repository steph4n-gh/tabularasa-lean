import Discovered.NonCyclotomicRingCertifier
import Discovered.PrimeDegreeIrreducibility
import Discovered.SntrupCorrectness
import Discovered.NistSpGaloisRigidity

/-!
# Chiral: Balanced `S_p`-Rigid Trinomials & Zero-Failure Post-Cyclotomic Module-LWE

A zero-Mathlib, minimal-axiom (`[propext]`-only / zero-axiom) Lean 4 formalization
(building on the local zero-Mathlib modules `NonCyclotomicRingCertifier`,
`PrimeDegreeIrreducibility`, `SntrupCorrectness`, and `NistSpGaloisRigidity`)
certifying the balanced trinomial codifferent bounds, ring arithmetic, deterministic
zero-failure PKE correctness, and number-theoretic properties of `F_{251, 96}(t) = t²⁵¹ - t⁹⁶ - 1`:

1. **Part I — Universal Pure-Algebra Codifferent, Annulus & Inverse-Vandermonde Laws:**
   - Exact ring-theoretic codifferent norm identity `N(λ · F'_{p,a}(λ)) = p·a + p(p - a)·N(λ)^p - a(p - a)·N(λ)^a`
     over every `OrderedSqRing K`, every `a ≤ p`, and every root `λ ∈ R[i]` of `λ^p = λ^a + 1`.
   - Unconditional global lower bound `a² ≤ N(λ · F'_{p,a}(λ))`, bounding `p / min |λ · F'_{p,a}(λ)| ≤ p / a`.
   - Exact zero-square-root annulus polynomial law `(N(λ)^p - N(λ)^a - 1)² ≤ 4 N(λ)^a`,
     zero-loss rational root-annulus certifiers for general `t^p - t^a - 1`, and the concrete
     annulus `995/1000 < |λ| < 1004/1000` + codifferent floor `|λ · F'_{251,96}(λ)| ≥ 96` for `t²⁵¹ - t⁹⁶ - 1`.
   - Exact closed-form piecewise-monomial Lagrange factorization
     `(t - λ) · Q_{p,a,λ}(t) = λ^a · (t^p - t^a - 1)` and evaluation `Q_{p,a,λ}(λ) = λ^{a-1} · (λ F'_{p,a}(λ))`.
2. **Part II — Universal Balanced-Trinomial Ring Arithmetic & Exact `E₁ = C_{1,∞} = 3` Expansion:**
   - Full commutative ring laws for `ℤ[t]/(t^p - t^a - 1)` (`balMul`), sharp universal norm
     expansion `‖balMul p a u v‖₁ ≤ 3 ‖u‖₁ ‖v‖₁` and `‖balMul p a u v‖∞ ≤ 3 ‖u‖₁ ‖v‖∞` (with
     explicit sharpness witnesses achieving equality `3`) for all `2 ≤ a`, `2a < p`, plus exact
     equivalence of zero-padded length-`512` integer negacyclic convolution followed by `balFold`
     (`p = 251, a = 96`, `2p - 1 = 501 < 512`).
3. **Part III — Generic Rank-`k` Zero-Failure Post-Cyclotomic Module-LWE (`Chiral-ZF`) Core PKE:**
   - Exact algebraic cancellation & 100% deterministic zero decryption failures with zero polynomial
     inversion in KeyGen whenever `4 * (6 * k * w + 1) + 2 ≤ q` (`q` odd), using the exact
     `⌈q/2⌉` encoding and `Compress₁` decoding of `tools/chiral-c/chiral.c`, instantiated for
     `Chiral-ZF-753` (`k=3, w=87`), `Chiral-ZF-1004` (`k=4, w=65`), and `Chiral-ZF-1255` (`k=5, w=52`)
     on `t²⁵¹ - t⁹⁶ - 1, q = 6337`.
4. **Part IV — Machine-Checked Ring Certification (`t²⁵¹ - t⁹⁶ - 1`):**
   - Generalized 2-fold Kronecker-packed Rabin irreducibility + square-free Dedekind `S₂₅₁`
     Galois rigidity (`q = 5419`, `q = 6337`, `ℓ = 569`, degrees `[2, 1, 19, 229]`).

Every public theorem uses zero Mathlib, zero `sorry`, zero `native_decide`, zero `omega`,
zero `Classical.choice`, zero `Quot.sound`, zero `funext`, and zero `set_option` overrides,
and is guarded by `#guard_msgs in #print axioms` showing at most `[propext]`.
-/

namespace BalancedTrinomialPhaseTransition

open BeyondTorsionAndCommutativity
open UniversalMatrixAndPhaseTransition
open ExactPhaseBoundary
open UniversalMagmaRealization
open NonCyclotomicRingCertifier
open PrimeDegreeIrreducibility
open SntrupCorrectness
open NistSpGaloisRigidity

/-! ============================================================================
## PART I — UNIVERSAL PURE-ALGEBRA CODIFFERENT, ANNULUS & INVERSE-VANDERMONDE
##          PHASE-TRANSITION LAWS (ANY `OrderedSqRing K`, ALL `1 ≤ a < p`)
============================================================================ -/

private theorem ite_pos_b {α : Sort _} {c : Prop} [hdec : Decidable c] {a b : α} (h : c) :
    (if c then a else b) = a := by
  cases hdec with
  | isTrue _ => rfl
  | isFalse hn => exact False.elim (hn h)

private theorem ite_neg_b {α : Sort _} {c : Prop} [hdec : Decidable c] {a b : α} (h : ¬ c) :
    (if c then a else b) = b := by
  cases hdec with
  | isTrue hp => exact False.elim (h hp)
  | isFalse _ => rfl

/-- Exponentiation `x^n` in an `OrderedSqRing K`. -/
def rPow {K : Type} (R : OrderedSqRing K) (x : K) : Nat → K
  | 0 => R.one
  | n + 1 => R.mul (rPow R x n) x

private theorem P_rNat_b {K : Type} (R : OrderedSqRing K) : ∀ n : Nat, R.P (rNat R n)
  | 0 => R.P_zero
  | n + 1 => R.P_add R.P_one (P_rNat_b R n)

private theorem rNat_add_b {K : Type} (R : OrderedSqRing K) (m : Nat) : ∀ n : Nat,
    rNat R (m + n) = R.add (rNat R m) (rNat R n)
  | 0 => by rw [Nat.add_zero]; exact (R.add_zero (rNat R m)).symm
  | n + 1 => by
    rw [Nat.add_succ]
    change R.add R.one (rNat R (m + n)) = R.add (rNat R m) (R.add R.one (rNat R n))
    rw [rNat_add_b R m n, ← R.add_assoc R.one, R.add_comm R.one (rNat R m), R.add_assoc]

private theorem rNat_mul_b {K : Type} (R : OrderedSqRing K) (m : Nat) : ∀ n : Nat,
    rNat R (m * n) = R.mul (rNat R m) (rNat R n)
  | 0 => by rw [Nat.mul_zero]; exact (R.mul_zero (rNat R m)).symm
  | n + 1 => by
    rw [Nat.mul_succ, rNat_add_b R (m * n) m, rNat_mul_b R m n]
    change R.add (R.mul (rNat R m) (rNat R n)) (rNat R m) = R.mul (rNat R m) (R.add R.one (rNat R n))
    rw [R.left_distrib, R.mul_one, R.add_comm]

private theorem rNat_sub_b {K : Type} (R : OrderedSqRing K) {m n : Nat} (h : n ≤ m) :
    rNat R (m - n) = R.sub (rNat R m) (rNat R n) := by
  have h1 : rNat R m = R.add (rNat R (m - n)) (rNat R n) := by
    rw [← rNat_add_b R (m - n) n, Nat.sub_add_cancel h]
  rw [h1, R.sub_eq, R.add_assoc, R.add_neg, R.add_zero]

private theorem rPow_add_b {K : Type} (R : OrderedSqRing K) (x : K) (m : Nat) : ∀ n : Nat,
    rPow R x (m + n) = R.mul (rPow R x m) (rPow R x n)
  | 0 => by rw [Nat.add_zero]; exact (R.mul_one _).symm
  | n + 1 => by
    rw [Nat.add_succ]
    change R.mul (rPow R x (m + n)) x = R.mul (rPow R x m) (R.mul (rPow R x n) x)
    rw [rPow_add_b R x m n, R.mul_assoc]

private theorem P_rPow_b {K : Type} (R : OrderedSqRing K) {x : K} (hx : R.P x) : ∀ n : Nat,
    R.P (rPow R x n)
  | 0 => R.P_one
  | n + 1 => R.P_mul (P_rPow_b R hx n) hx

private theorem cNorm_cPowR_b {K : Type} (R : OrderedSqRing K) (z : K × K) : ∀ n : Nat,
    R.cNorm (cPowR R z n) = rPow R (R.cNorm z) n
  | 0 => R.cNorm_one
  | n + 1 => by
    change R.cNorm (R.cMul (cPowR R z n) z) = R.mul (rPow R (R.cNorm z) n) (R.cNorm z)
    rw [R.cNorm_mul, cNorm_cPowR_b R z n]

private theorem rMul_left_comm_b {K : Type} (R : OrderedSqRing K) (a b c : K) :
    R.mul a (R.mul b c) = R.mul b (R.mul a c) := by
  rw [← R.mul_assoc, R.mul_comm a b, R.mul_assoc]

private theorem rAdd_left_comm_b {K : Type} (R : OrderedSqRing K) (a b c : K) :
    R.add a (R.add b c) = R.add b (R.add a c) := by
  rw [← R.add_assoc, R.add_comm a b, R.add_assoc]

private theorem cAdd_comm_b {K : Type} (R : OrderedSqRing K) (x y : K × K) :
    R.cAdd x y = R.cAdd y x := by
  cases x with | mk x1 x2 => cases y with | mk y1 y2 =>
  dsimp only [OrderedSqRing.cAdd]; rw [R.add_comm x1 y1, R.add_comm x2 y2]

private theorem cAdd_assoc_b {K : Type} (R : OrderedSqRing K) (x y z : K × K) :
    R.cAdd (R.cAdd x y) z = R.cAdd x (R.cAdd y z) := by
  cases x with | mk x1 x2 => cases y with | mk y1 y2 => cases z with | mk z1 z2 =>
  dsimp only [OrderedSqRing.cAdd]; rw [R.add_assoc, R.add_assoc]

private theorem cAdd_left_comm_b {K : Type} (R : OrderedSqRing K) (x y z : K × K) :
    R.cAdd x (R.cAdd y z) = R.cAdd y (R.cAdd x z) := by
  rw [← cAdd_assoc_b, cAdd_comm_b R x y, cAdd_assoc_b]

private theorem cAdd_zero_b {K : Type} (R : OrderedSqRing K) (x : K × K) :
    R.cAdd x R.cZero = x := by
  cases x with | mk x1 x2 =>
  dsimp only [OrderedSqRing.cAdd, OrderedSqRing.cZero]; rw [R.add_zero, R.add_zero]

private theorem cZero_add_b {K : Type} (R : OrderedSqRing K) (x : K × K) :
    R.cAdd R.cZero x = x := by
  rw [cAdd_comm_b, cAdd_zero_b]

private theorem cAdd_neg_b {K : Type} (R : OrderedSqRing K) (x : K × K) :
    R.cAdd x (R.cNeg x) = R.cZero := by
  cases x with | mk x1 x2 =>
  dsimp only [OrderedSqRing.cAdd, OrderedSqRing.cNeg, OrderedSqRing.cZero]
  rw [R.add_neg, R.add_neg]

private theorem cMul_comm_b {K : Type} (R : OrderedSqRing K) (x y : K × K) :
    R.cMul x y = R.cMul y x := by
  cases x with | mk x1 x2 => cases y with | mk y1 y2 =>
  dsimp only [OrderedSqRing.cMul]
  apply Prod.ext
  · rw [R.mul_comm x1 y1, R.mul_comm x2 y2]
  · rw [R.mul_comm x1 y2, R.mul_comm x2 y1, R.add_comm]

private theorem cMul_assoc_b {K : Type} (R : OrderedSqRing K) (u v w : K × K) :
    R.cMul (R.cMul u v) w = R.cMul u (R.cMul v w) := by
  cases u with | mk a1 b1 => cases v with | mk a2 b2 => cases w with | mk a3 b3 =>
  dsimp only [OrderedSqRing.cMul]
  apply Prod.ext
  · dsimp only
    rw [R.sub_mul, R.right_distrib, R.mul_sub, R.left_distrib,
        R.mul_assoc, R.mul_assoc, R.mul_assoc, R.mul_assoc,
        R.sub_eq, R.sub_eq, R.sub_eq, R.sub_eq,
        R.neg_add_distrib, R.neg_add_distrib,
        R.add_assoc, R.add_assoc]
    apply congrArg (R.add (R.mul a1 (R.mul a2 a3)))
    rw [rAdd_left_comm_b R (R.neg (R.mul b1 (R.mul b2 a3))) (R.neg (R.mul a1 (R.mul b2 b3))),
        R.add_comm (R.neg (R.mul b1 (R.mul b2 a3))) (R.neg (R.mul b1 (R.mul a2 b3)))]
  · dsimp only
    rw [R.sub_mul, R.right_distrib, R.left_distrib, R.mul_sub,
        R.mul_assoc, R.mul_assoc, R.mul_assoc, R.mul_assoc,
        R.sub_eq, R.sub_eq, R.add_assoc, R.add_assoc]
    apply congrArg (R.add (R.mul a1 (R.mul a2 b3)))
    rw [rAdd_left_comm_b R (R.neg (R.mul b1 (R.mul b2 b3))) (R.mul a1 (R.mul b2 a3)),
        R.add_comm (R.neg (R.mul b1 (R.mul b2 b3))) (R.mul b1 (R.mul a2 a3))]

private theorem cMul_one_b {K : Type} (R : OrderedSqRing K) (x : K × K) :
    R.cMul x R.cOne = x := by
  cases x with | mk x1 x2 =>
  dsimp only [OrderedSqRing.cMul, OrderedSqRing.cOne]
  rw [R.mul_one, R.mul_zero, R.sub_zero, R.mul_zero, R.mul_one, R.zero_add]

private theorem cMul_zero_b {K : Type} (R : OrderedSqRing K) (x : K × K) :
    R.cMul x R.cZero = R.cZero := by
  cases x with | mk x1 x2 =>
  dsimp only [OrderedSqRing.cMul, OrderedSqRing.cZero]
  rw [R.mul_zero, R.mul_zero, R.sub_zero, R.add_zero]

private theorem cMul_add_b {K : Type} (R : OrderedSqRing K) (x y z : K × K) :
    R.cMul x (R.cAdd y z) = R.cAdd (R.cMul x y) (R.cMul x z) := by
  cases x with | mk x1 x2 => cases y with | mk y1 y2 => cases z with | mk z1 z2 =>
  dsimp only [OrderedSqRing.cMul, OrderedSqRing.cAdd]
  apply Prod.ext
  · dsimp only
    rw [R.left_distrib, R.left_distrib, R.sub_eq, R.sub_eq, R.sub_eq, R.neg_add_distrib, R.add4_swap]
  · dsimp only
    rw [R.left_distrib, R.left_distrib, R.add4_swap]

private theorem cMul_neg_b {K : Type} (R : OrderedSqRing K) (x y : K × K) :
    R.cMul x (R.cNeg y) = R.cNeg (R.cMul x y) := by
  cases x with | mk x1 x2 => cases y with | mk y1 y2 =>
  dsimp only [OrderedSqRing.cMul, OrderedSqRing.cNeg]
  apply Prod.ext
  · dsimp only
    rw [R.mul_neg, R.mul_neg, R.sub_eq, R.sub_eq, R.neg_add_distrib]
  · dsimp only
    rw [R.mul_neg, R.mul_neg, R.neg_add_distrib]

private theorem cSub_eq_b {K : Type} (R : OrderedSqRing K) (x y : K × K) :
    R.cSub x y = R.cAdd x (R.cNeg y) := by
  cases x with | mk x1 x2 => cases y with | mk y1 y2 =>
  dsimp only [OrderedSqRing.cSub, OrderedSqRing.cAdd, OrderedSqRing.cNeg]
  rw [R.sub_eq, R.sub_eq]

private theorem cMul_sub_b {K : Type} (R : OrderedSqRing K) (x y z : K × K) :
    R.cMul x (R.cSub y z) = R.cSub (R.cMul x y) (R.cMul x z) := by
  rw [cSub_eq_b, cSub_eq_b, cMul_add_b, cMul_neg_b]

private theorem cPowR_add_b {K : Type} (R : OrderedSqRing K) (z : K × K) (m : Nat) : ∀ n : Nat,
    cPowR R z (m + n) = R.cMul (cPowR R z m) (cPowR R z n)
  | 0 => by rw [Nat.add_zero]; exact (cMul_one_b R _).symm
  | n + 1 => by
    rw [Nat.add_succ]
    change R.cMul (cPowR R z (m + n)) z = R.cMul (cPowR R z m) (R.cMul (cPowR R z n) z)
    rw [cPowR_add_b R z m n, cMul_assoc_b]

/-- Scalar multiplication of `z ∈ R[i]` by `c ∈ K`. -/
def cScale {K : Type} (R : OrderedSqRing K) (c : K) (z : K × K) : K × K :=
  (R.mul c z.1, R.mul c z.2)

/-- Complex derivative `λ · F'_{p,a}(λ) = p · λ^p - a · λ^a` of `F_{p,a}(t) = t^p - t^a - 1`
    in `R[i] = K × K` (scaled by `λ` so zero inverses are needed even for `a = 1`). -/
def trinomLamDeriv {K : Type} (R : OrderedSqRing K) (p a : Nat) (lam : K × K) : K × K :=
  R.cSub (cScale R (rNat R p) (cPowR R lam p)) (cScale R (rNat R a) (cPowR R lam a))

private theorem rNat_two_eq {K : Type} (R : OrderedSqRing K) : rNat R 2 = R.add R.one R.one := by
  dsimp only [rNat]; rw [R.add_zero]

private theorem cNorm_cAdd_one {K : Type} (R : OrderedSqRing K) (z : K × K) :
    R.cNorm (R.cAdd z R.cOne) = R.add (R.add (R.cNorm z) (R.mul (rNat R 2) z.1)) R.one := by
  cases z with | mk x y =>
  dsimp only [OrderedSqRing.cNorm, OrderedSqRing.cAdd, OrderedSqRing.cOne]
  rw [rNat_two_eq, R.add_zero, R.right_distrib, R.left_distrib, R.left_distrib,
      R.mul_one, R.one_mul, R.right_distrib, R.one_mul, R.one_mul]
  rw [R.add_assoc (R.mul x x) x, ← R.add_assoc x x R.one,
      R.add_assoc (R.mul x x), R.add_comm (R.add (R.add x x) R.one) (R.mul y y),
      ← R.add_assoc (R.mul x x) (R.mul y y),
      ← R.add_assoc (R.add (R.mul x x) (R.mul y y)) (R.add x x) R.one]

private theorem cNorm_lin_one {K : Type} (R : OrderedSqRing K) (s t : K) (z : K × K) :
    R.cNorm (R.cAdd (cScale R s R.cOne) (cScale R t z)) =
      R.add (R.add (R.mul s s) (R.mul (rNat R 2) (R.mul s (R.mul t z.1))))
            (R.mul (R.mul t t) (R.cNorm z)) := by
  cases z with | mk x y =>
  dsimp only [OrderedSqRing.cNorm, OrderedSqRing.cAdd, OrderedSqRing.cOne, cScale]
  rw [rNat_two_eq, R.mul_one, R.mul_zero, R.zero_add,
      R.right_distrib, R.left_distrib, R.left_distrib, R.left_distrib,
      R.right_distrib, R.one_mul]
  have h1 : R.mul (R.mul t x) s = R.mul s (R.mul t x) := R.mul_comm _ _
  have h2 : R.mul (R.mul t x) (R.mul t x) = R.mul (R.mul t t) (R.mul x x) := by
    rw [R.mul_assoc, rMul_left_comm_b R x t x, ← R.mul_assoc]
  have h3 : R.mul (R.mul t y) (R.mul t y) = R.mul (R.mul t t) (R.mul y y) := by
    rw [R.mul_assoc, rMul_left_comm_b R y t y, ← R.mul_assoc]
  rw [h1, h2, h3, R.add_assoc (R.mul s s), R.add_assoc (R.mul s s),
      ← R.add_assoc (R.mul s (R.mul t x)) (R.mul s (R.mul t x)),
      R.add_assoc (R.mul s s),
      R.add_assoc (R.add (R.mul s (R.mul t x)) (R.mul s (R.mul t x)))]

/-- **THEOREM 1.1 (Exact Universal Trinomial Codifferent Norm Identity):**
    For EVERY `OrderedSqRing K`, EVERY `a ≤ p`, and EVERY root `λ ∈ R[i]` of `λ^p = λ^a + 1`:
    `N(λ · F'_{p,a}(λ)) = p·a + p(p - a)·N(λ)^p - a(p - a)·N(λ)^a`.
    Pure ring-theoretic identity — zero real numbers, zero trigonometry, zero approximations! -/
theorem trinomial_codifferent_norm_identity {K : Type} (R : OrderedSqRing K)
    {p a : Nat} (hap : a ≤ p) (lam : K × K)
    (hRoot : cPowR R lam p = R.cAdd (cPowR R lam a) R.cOne) :
    R.cNorm (trinomLamDeriv R p a lam) =
      R.sub (R.add (rNat R (p * a)) (R.mul (rNat R (p * (p - a))) (rPow R (R.cNorm lam) p)))
            (R.mul (rNat R (a * (p - a))) (rPow R (R.cNorm lam) a)) := by
  let z := cPowR R lam a
  have hz_norm : R.cNorm z = rPow R (R.cNorm lam) a := cNorm_cPowR_b R lam a
  have hp_norm : R.cNorm (R.cAdd z R.cOne) = rPow R (R.cNorm lam) p := by
    rw [← hRoot, cNorm_cPowR_b R lam p]
  have hderiv_eq : trinomLamDeriv R p a lam =
      R.cAdd (cScale R (rNat R p) R.cOne) (cScale R (rNat R (p - a)) z) := by
    unfold trinomLamDeriv
    rw [hRoot]
    dsimp only [cScale, OrderedSqRing.cAdd, OrderedSqRing.cSub, OrderedSqRing.cOne, z]
    rw [R.add_zero, R.mul_one, R.mul_zero, R.zero_add, R.left_distrib, R.mul_one,
        rNat_sub_b R hap, R.sub_mul, R.sub_mul]
    apply Prod.ext
    · dsimp only
      rw [R.sub_eq, R.sub_eq, R.add_comm (R.mul (rNat R p) (cPowR R lam a).1) (rNat R p),
          R.add_assoc (rNat R p)]
    · dsimp only
  rw [hderiv_eq, cNorm_lin_one R (rNat R p) (rNat R (p - a)) z]
  have h2z : R.mul (rNat R 2) z.1 = R.sub (R.sub (rPow R (R.cNorm lam) p) (R.cNorm z)) R.one := by
    have h := cNorm_cAdd_one R z
    rw [hp_norm] at h
    have h1 := congrArg (fun t => R.sub t R.one) h
    rw [R.sub_eq (a := R.add _ R.one), R.add_assoc, R.add_neg, R.add_zero] at h1
    have h2 := congrArg (fun t => R.sub t (R.cNorm z)) h1
    rw [R.sub_eq (a := R.add (R.cNorm z) _), R.add_comm (R.cNorm z),
        R.add_assoc, R.add_neg, R.add_zero] at h2
    rw [← h2, R.sub_eq, R.sub_eq, R.sub_eq, R.sub_eq,
        R.add_assoc, R.add_comm (R.neg R.one), ← R.add_assoc]
  have hmid : R.mul (rNat R 2) (R.mul (rNat R p) (R.mul (rNat R (p - a)) z.1)) =
      R.mul (rNat R (p * (p - a))) (R.sub (R.sub (rPow R (R.cNorm lam) p) (R.cNorm z)) R.one) := by
    rw [← h2z, rNat_mul_b R p (p - a), R.mul_assoc (rNat R p),
        rMul_left_comm_b R (rNat R 2) (rNat R p), rMul_left_comm_b R (rNat R 2) (rNat R (p - a))]
  rw [hmid, ← rNat_mul_b R p p, ← rNat_mul_b R (p - a) (p - a), hz_norm]
  rw [R.mul_sub, R.mul_sub, R.mul_one]
  have hpp : R.sub (rNat R (p * p)) (rNat R (p * (p - a))) = rNat R (p * a) := by
    have hnat : p * (p - a) + p * a = p * p := by
      rw [← Nat.mul_add, Nat.sub_add_cancel hap]
    rw [← hnat, rNat_add_b R (p * (p - a)) (p * a), R.sub_eq,
        R.add_comm (rNat R (p * (p - a))), R.add_assoc, R.add_neg, R.add_zero]
  have hcoeff_a : R.sub (rNat R (p * (p - a))) (rNat R ((p - a) * (p - a))) = rNat R (a * (p - a)) := by
    have hnat : (p - a) * (p - a) + a * (p - a) = p * (p - a) := by
      rw [← Nat.add_mul, Nat.sub_add_cancel hap]
    rw [← hnat, rNat_add_b R ((p - a) * (p - a)) (a * (p - a)), R.sub_eq,
        R.add_comm (rNat R ((p - a) * (p - a))), R.add_assoc, R.add_neg, R.add_zero]
  let A := rNat R (p * p)
  let B := rNat R (p * (p - a))
  let C := rNat R ((p - a) * (p - a))
  let Up := rPow R (R.cNorm lam) p
  let Ua := rPow R (R.cNorm lam) a
  change R.add (R.add A (R.sub (R.sub (R.mul B Up) (R.mul B Ua)) B)) (R.mul C Ua) =
         R.sub (R.add (rNat R (p * a)) (R.mul B Up)) (R.mul (rNat R (a * (p - a))) Ua)
  rw [← hpp, ← hcoeff_a]
  change R.add (R.add A (R.sub (R.sub (R.mul B Up) (R.mul B Ua)) B)) (R.mul C Ua) =
         R.sub (R.add (R.sub A B) (R.mul B Up)) (R.mul (R.sub B C) Ua)
  rw [R.sub_mul, R.sub_eq, R.sub_eq, R.sub_eq, R.sub_eq, R.sub_eq,
      R.neg_add_distrib, R.neg_neg]
  rw [R.add_assoc A, R.add_assoc A, R.add_assoc A]
  apply congrArg (R.add A)
  rw [R.add_assoc (R.mul B Up), R.add_comm (R.neg (R.mul B Ua)) (R.neg B),
      ← R.add_assoc (R.mul B Up) (R.neg B), R.add_comm (R.mul B Up) (R.neg B),
      R.add_assoc (R.add (R.neg B) (R.mul B Up))]

/-- info: 'BalancedTrinomialPhaseTransition.trinomial_codifferent_norm_identity' depends on axioms: [propext] -/
#guard_msgs in #print axioms trinomial_codifferent_norm_identity

private theorem rPow_le_of_le_one {K : Type} (R : OrderedSqRing K) {x : K}
    (hx0 : R.P x) (hx1 : R.P (R.sub R.one x)) : ∀ n : Nat, R.P (R.sub R.one (rPow R x n))
  | 0 => by change R.P (R.sub R.one R.one); rw [R.sub_self]; exact R.P_zero
  | n + 1 => by
    have ih := rPow_le_of_le_one R hx0 hx1 n
    have h2 := R.P_mul (P_rPow_b R hx0 n) hx1
    have hsum := R.P_add ih h2
    have hid : R.add (R.sub R.one (rPow R x n)) (R.mul (rPow R x n) (R.sub R.one x)) =
        R.sub R.one (R.mul (rPow R x n) x) := by
      rw [R.mul_sub, R.mul_one, R.sub_eq, R.sub_eq, R.sub_eq,
          R.add_assoc, ← R.add_assoc (R.neg (rPow R x n)), R.neg_add, R.zero_add]
    rw [hid] at hsum; exact hsum

private theorem rPow_ge_one_of_ge_one {K : Type} (R : OrderedSqRing K) {x : K}
    (hx1 : R.P (R.sub x R.one)) : ∀ n : Nat, R.P (R.sub (rPow R x n) R.one)
  | 0 => by change R.P (R.sub R.one R.one); rw [R.sub_self]; exact R.P_zero
  | n + 1 => by
    have hx0 : R.P x := by
      have h := R.P_add hx1 R.P_one
      rw [R.sub_eq, R.add_assoc, R.neg_add, R.add_zero] at h; exact h
    have ih := rPow_ge_one_of_ge_one R hx1 n
    have hsum := R.P_add (R.P_mul (P_rPow_b R hx0 n) hx1) ih
    have hid : R.add (R.mul (rPow R x n) (R.sub x R.one)) (R.sub (rPow R x n) R.one) =
        R.sub (R.mul (rPow R x n) x) R.one := by
      rw [R.mul_sub, R.mul_one, R.sub_eq, R.sub_eq, R.sub_eq,
          R.add_assoc, ← R.add_assoc (R.neg (rPow R x n)), R.neg_add, R.zero_add]
    rw [hid] at hsum; exact hsum

private theorem rPow_mono_exp_ge_one {K : Type} (R : OrderedSqRing K) {x : K}
    (hx1 : R.P (R.sub x R.one)) {a p : Nat} (hap : a ≤ p) :
    R.P (R.sub (rPow R x p) (rPow R x a)) := by
  have hx0 : R.P x := by
    have h := R.P_add hx1 R.P_one
    rw [R.sub_eq, R.add_assoc, R.neg_add, R.add_zero] at h; exact h
  have h1 := R.P_mul (P_rPow_b R hx0 a) (rPow_ge_one_of_ge_one R hx1 (p - a))
  rw [R.mul_sub, R.mul_one, ← rPow_add_b R x a (p - a), Nat.add_sub_of_le hap] at h1
  exact h1

/-- **THEOREM 1.2 (Universal Trinomial Codifferent Lower Bound — All `1 ≤ a ≤ p`, Any `OrderedSqRing`):**
    If `R` has total order on `R.P` (`∀ x, R.P x ∨ R.P (-x)`), then for EVERY `a ≤ p` and EVERY
    root `λ ∈ R[i]` of `λ^p = λ^a + 1`:
    `a² ≤ N(λ · F'_{p,a}(λ))`.
    Immediately proves `|λ · F'_{p,a}(λ)| ≥ a = Ω(p)` for EVERY balanced trinomial `a = ⌊α p⌋`! -/
theorem trinomial_codifferent_universal_lower_bound {K : Type} (R : OrderedSqRing K)
    (hTotal : ∀ x : K, R.P x ∨ R.P (R.neg x))
    {p a : Nat} (hap : a ≤ p) (lam : K × K)
    (hRoot : cPowR R lam p = R.cAdd (cPowR R lam a) R.cOne) :
    R.P (R.sub (R.cNorm (trinomLamDeriv R p a lam)) (rNat R (a * a))) := by
  rw [trinomial_codifferent_norm_identity R hap lam hRoot]
  have hN0 : R.P (R.cNorm lam) := R.P_cNorm lam
  cases hTotal (R.sub R.one (R.cNorm lam)) with
  | inl hle1 =>
    have h1 := R.P_mul (P_rNat_b R (p * (p - a))) (P_rPow_b R hN0 p)
    have h2 := R.P_mul (P_rNat_b R (a * (p - a))) (rPow_le_of_le_one R hN0 hle1 a)
    have hsum := R.P_add h1 h2
    have hpa_sub : R.sub (rNat R (p * a)) (rNat R (a * a)) = rNat R (a * (p - a)) := by
      have hnat : a * a + a * (p - a) = p * a := by
        rw [← Nat.mul_add, Nat.add_sub_of_le hap, Nat.mul_comm]
      rw [← hnat, rNat_add_b R (a * a) (a * (p - a)), R.sub_eq,
          R.add_comm (rNat R (a * a)), R.add_assoc, R.add_neg, R.add_zero]
    have hid :
        R.add (R.mul (rNat R (p * (p - a))) (rPow R (R.cNorm lam) p))
              (R.mul (rNat R (a * (p - a))) (R.sub R.one (rPow R (R.cNorm lam) a))) =
        R.sub (R.sub (R.add (rNat R (p * a)) (R.mul (rNat R (p * (p - a))) (rPow R (R.cNorm lam) p)))
                     (R.mul (rNat R (a * (p - a))) (rPow R (R.cNorm lam) a)))
              (rNat R (a * a)) := by
      let X := R.mul (rNat R (p * (p - a))) (rPow R (R.cNorm lam) p)
      let Y := R.mul (rNat R (a * (p - a))) (rPow R (R.cNorm lam) a)
      have hl : R.mul (rNat R (a * (p - a))) (R.sub R.one (rPow R (R.cNorm lam) a)) =
          R.sub (R.sub (rNat R (p * a)) (rNat R (a * a))) Y := by
        rw [R.mul_sub, R.mul_one]
        exact congrArg (fun t => R.sub t Y) hpa_sub.symm
      rw [hl]
      change R.add X (R.sub (R.sub (rNat R (p * a)) (rNat R (a * a))) Y) =
             R.sub (R.sub (R.add (rNat R (p * a)) X) Y) (rNat R (a * a))
      rw [R.sub_eq, R.sub_eq, R.sub_eq, R.sub_eq,
          R.add_assoc (rNat R (p * a)), R.add_assoc (rNat R (p * a)), R.add_assoc (rNat R (p * a)),
          rAdd_left_comm_b R X (rNat R (p * a))]
      apply congrArg (R.add (rNat R (p * a)))
      rw [rAdd_left_comm_b R X (R.neg (rNat R (a * a))), R.add_comm]
    rw [hid] at hsum; exact hsum
  | inr hge1_neg =>
    have hge1 : R.P (R.sub (R.cNorm lam) R.one) := by
      have hid : R.neg (R.sub R.one (R.cNorm lam)) = R.sub (R.cNorm lam) R.one := by
        rw [R.sub_eq, R.sub_eq, R.neg_add_distrib, R.neg_neg, R.add_comm]
      rw [hid] at hge1_neg; exact hge1_neg
    have h0 := P_rNat_b R (a * (p - a))
    have h1 := R.P_mul (P_rNat_b R (p * (p - a))) (rPow_mono_exp_ge_one R hge1 hap)
    have h2 := R.P_mul (P_rNat_b R ((p - a) * (p - a))) (P_rPow_b R hN0 a)
    have hsum := R.P_add h0 (R.P_add h1 h2)
    have hpa_sub : R.sub (rNat R (p * a)) (rNat R (a * a)) = rNat R (a * (p - a)) := by
      have hnat : a * a + a * (p - a) = p * a := by
        rw [← Nat.mul_add, Nat.add_sub_of_le hap, Nat.mul_comm]
      rw [← hnat, rNat_add_b R (a * a) (a * (p - a)), R.sub_eq,
          R.add_comm (rNat R (a * a)), R.add_assoc, R.add_neg, R.add_zero]
    have hdiff_c : R.sub (rNat R (p * (p - a))) (rNat R ((p - a) * (p - a))) = rNat R (a * (p - a)) := by
      have hnat : (p - a) * (p - a) + a * (p - a) = p * (p - a) := by
        rw [← Nat.add_mul, Nat.sub_add_cancel hap]
      rw [← hnat, rNat_add_b R ((p - a) * (p - a)) (a * (p - a)), R.sub_eq,
          R.add_comm (rNat R ((p - a) * (p - a))), R.add_assoc, R.add_neg, R.add_zero]
    have hid :
        R.add (rNat R (a * (p - a)))
              (R.add (R.mul (rNat R (p * (p - a))) (R.sub (rPow R (R.cNorm lam) p) (rPow R (R.cNorm lam) a)))
                     (R.mul (rNat R ((p - a) * (p - a))) (rPow R (R.cNorm lam) a))) =
        R.sub (R.sub (R.add (rNat R (p * a)) (R.mul (rNat R (p * (p - a))) (rPow R (R.cNorm lam) p)))
                     (R.mul (rNat R (a * (p - a))) (rPow R (R.cNorm lam) a)))
              (rNat R (a * a)) := by
      let B := R.mul (rNat R (p * (p - a))) (rPow R (R.cNorm lam) p)
      let Ba := R.mul (rNat R (p * (p - a))) (rPow R (R.cNorm lam) a)
      let Ca := R.mul (rNat R ((p - a) * (p - a))) (rPow R (R.cNorm lam) a)
      have hmid : R.mul (rNat R (a * (p - a))) (rPow R (R.cNorm lam) a) = R.sub Ba Ca := by
        rw [← hdiff_c, R.sub_mul]
      rw [hmid, R.mul_sub]
      change R.add (rNat R (a * (p - a))) (R.add (R.sub B Ba) Ca) =
             R.sub (R.sub (R.add (rNat R (p * a)) B) (R.sub Ba Ca)) (rNat R (a * a))
      rw [← hpa_sub, R.sub_eq, R.sub_eq, R.sub_eq, R.sub_eq, R.sub_eq,
          R.neg_add_distrib, R.neg_neg,
          R.add_assoc (rNat R (p * a)), R.add_assoc (rNat R (p * a)), R.add_assoc (rNat R (p * a))]
      apply congrArg (R.add (rNat R (p * a)))
      rw [R.add_assoc B (R.neg Ba) Ca, rAdd_left_comm_b R (R.neg (rNat R (a * a))) B,
          rAdd_left_comm_b R (R.neg (rNat R (a * a))) (R.neg Ba),
          R.add_comm (R.neg (rNat R (a * a))) Ca,
          ← R.add_assoc (R.neg Ba) Ca, ← R.add_assoc B]
    rw [hid] at hsum; exact hsum

/-- info: 'BalancedTrinomialPhaseTransition.trinomial_codifferent_universal_lower_bound' depends on axioms: [propext] -/
#guard_msgs in #print axioms trinomial_codifferent_universal_lower_bound

/-- **THEOREM 1.3 (Exact Zero-Square-Root Trinomial Annulus Polynomial Law):**
    For EVERY `OrderedSqRing K`, EVERY `p, a`, and EVERY root `λ ∈ R[i]` of `λ^p = λ^a + 1`:
    `(N(λ)^p - N(λ)^a - 1)² ≤ 4 · N(λ)^a`. -/
theorem trinomial_annulus_polynomial_law {K : Type} (R : OrderedSqRing K)
    {p a : Nat} (lam : K × K)
    (hRoot : cPowR R lam p = R.cAdd (cPowR R lam a) R.cOne) :
    let u := rPow R (R.cNorm lam) p
    let v := rPow R (R.cNorm lam) a
    R.P (R.sub (R.mul (rNat R 4) v)
               (R.mul (R.sub (R.sub u v) R.one) (R.sub (R.sub u v) R.one))) := by
  let z := cPowR R lam a
  have hz_norm : R.cNorm z = rPow R (R.cNorm lam) a := cNorm_cPowR_b R lam a
  have hp_norm : R.cNorm (R.cAdd z R.cOne) = rPow R (R.cNorm lam) p := by
    rw [← hRoot, cNorm_cPowR_b R lam p]
  have h2z : R.mul (rNat R 2) z.1 = R.sub (R.sub (rPow R (R.cNorm lam) p) (rPow R (R.cNorm lam) a)) R.one := by
    have h := cNorm_cAdd_one R z
    rw [hp_norm, hz_norm] at h
    have h1 := congrArg (fun t => R.sub t R.one) h
    rw [R.sub_eq (a := R.add _ R.one), R.add_assoc, R.add_neg, R.add_zero] at h1
    have h2 := congrArg (fun t => R.sub t (rPow R (R.cNorm lam) a)) h1
    rw [R.sub_eq (a := R.add (rPow R (R.cNorm lam) a) _),
        R.add_comm (rPow R (R.cNorm lam) a), R.add_assoc, R.add_neg, R.add_zero] at h2
    rw [← h2, R.sub_eq, R.sub_eq, R.sub_eq, R.sub_eq,
        R.add_assoc, R.add_comm (R.neg R.one), ← R.add_assoc]
  have hsq : R.P (R.mul (R.mul (rNat R 2) z.2) (R.mul (rNat R 2) z.2)) := R.P_sq _
  have hid : R.mul (R.mul (rNat R 2) z.2) (R.mul (rNat R 2) z.2) =
      R.sub (R.mul (rNat R 4) (rPow R (R.cNorm lam) a))
            (R.mul (R.sub (R.sub (rPow R (R.cNorm lam) p) (rPow R (R.cNorm lam) a)) R.one)
                   (R.sub (R.sub (rPow R (R.cNorm lam) p) (rPow R (R.cNorm lam) a)) R.one)) := by
    rw [← h2z, ← hz_norm]
    have h4 : rNat R 4 = R.mul (rNat R 2) (rNat R 2) := rNat_mul_b R 2 2
    rw [h4]
    cases z with | mk x y =>
    dsimp only [OrderedSqRing.cNorm]
    rw [R.left_distrib, R.sub_eq,
        R.mul_assoc (rNat R 2) x, rMul_left_comm_b R x (rNat R 2) x, ← R.mul_assoc (rNat R 2) (rNat R 2),
        R.mul_assoc (rNat R 2) y, rMul_left_comm_b R y (rNat R 2) y, ← R.mul_assoc (rNat R 2) (rNat R 2),
        R.add_comm (R.mul (R.mul (rNat R 2) (rNat R 2)) (R.mul x x)),
        R.add_assoc, R.add_neg, R.add_zero]
  rw [hid] at hsq; exact hsq

/-- info: 'BalancedTrinomialPhaseTransition.trinomial_annulus_polynomial_law' does not depend on any axioms -/
#guard_msgs in #print axioms trinomial_annulus_polynomial_law

/-- Piecewise-monomial Lagrange numerator polynomial `Q_{p,a,λ}(t) = λ^a · (F_{p,a}(t) / (t - λ))`
    encoding the exact closed-form columns of `V_F⁻¹` with ZERO cancellation. -/
def trinomLagrangeNum {K : Type} (R : OrderedSqRing K) (p a : Nat) (lam t : K × K) : K × K :=
  R.cAdd
    (cSum R a (fun k => R.cMul (cPowR R lam (a - 1 - k)) (cPowR R t k)))
    (cSum R (p - a) (fun j => R.cMul (cPowR R lam (p - 1 - j)) (cPowR R t (a + j))))

private theorem cSum_congr_b {K : Type} (R : OrderedSqRing K) : ∀ (m : Nat) (f g : Nat → K × K),
    (∀ i, i < m → f i = g i) → cSum R m f = cSum R m g
  | 0, _, _, _ => rfl
  | m + 1, f, g, hfg => by
    change R.cAdd (cSum R m f) (f m) = R.cAdd (cSum R m g) (g m)
    rw [cSum_congr_b R m f g (fun i hi => hfg i (Nat.lt_succ_of_lt hi)), hfg m (Nat.lt_succ_self m)]

private theorem cSum_geom_telescope {K : Type} (R : OrderedSqRing K) (lam t : K × K) :
    ∀ n : Nat,
      R.cMul (R.cSub t lam) (cSum R n (fun k => R.cMul (cPowR R lam (n - 1 - k)) (cPowR R t k))) =
      R.cSub (cPowR R t n) (cPowR R lam n)
  | 0 => by
    change R.cMul (R.cSub t lam) R.cZero = R.cSub R.cOne R.cOne
    rw [cMul_zero_b]
    dsimp only [OrderedSqRing.cSub, OrderedSqRing.cOne, OrderedSqRing.cZero]
    rw [R.sub_self, R.sub_self]
  | n + 1 => by
    have hsplit : cSum R (n + 1) (fun k => R.cMul (cPowR R lam (n - k)) (cPowR R t k)) =
        R.cAdd (R.cMul lam (cSum R n (fun k => R.cMul (cPowR R lam (n - 1 - k)) (cPowR R t k))))
               (cPowR R t n) := by
      change R.cAdd (cSum R n (fun k => R.cMul (cPowR R lam (n - k)) (cPowR R t k)))
                    (R.cMul (cPowR R lam (n - n)) (cPowR R t n)) = _
      have hlast : R.cMul (cPowR R lam (n - n)) (cPowR R t n) = cPowR R t n := by
        rw [Nat.sub_self]; change R.cMul R.cOne (cPowR R t n) = cPowR R t n
        rw [cMul_comm_b, cMul_one_b]
      rw [hlast]
      apply congrArg (fun s => R.cAdd s (cPowR R t n))
      have hpull : ∀ m : Nat, m ≤ n →
          cSum R m (fun k => R.cMul (cPowR R lam (n - k)) (cPowR R t k)) =
          R.cMul lam (cSum R m (fun k => R.cMul (cPowR R lam (n - 1 - k)) (cPowR R t k))) := by
        intro m; induction m with
        | zero => intro _; exact (cMul_zero_b R lam).symm
        | succ m' ih =>
          intro hm
          change R.cAdd (cSum R m' _) (R.cMul (cPowR R lam (n - m')) (cPowR R t m')) =
                 R.cMul lam (R.cAdd (cSum R m' _) (R.cMul (cPowR R lam (n - 1 - m')) (cPowR R t m')))
          rw [cMul_add_b, ih (Nat.le_of_succ_le hm)]
          apply congrArg (R.cAdd _)
          have hsub : n - m' = (n - 1 - m') + 1 := by
            have h2 : 1 ≤ n - m' := Nat.le_sub_of_add_le' hm
            have h3 : n - m' - 1 = n - 1 - m' := by rw [Nat.sub_sub, Nat.add_comm m' 1, ← Nat.sub_sub]
            rw [← h3, Nat.sub_add_cancel h2]
          rw [hsub, cPowR_add_b R lam (n - 1 - m') 1]
          have hpow1 : cPowR R lam 1 = lam := by
            change R.cMul R.cOne lam = lam; rw [cMul_comm_b, cMul_one_b]
          rw [hpow1, cMul_comm_b R (cPowR R lam (n - 1 - m')) lam, cMul_assoc_b]
      exact hpull n (Nat.le_refl n)
    have hcongr : cSum R (n + 1) (fun k => R.cMul (cPowR R lam ((n + 1) - 1 - k)) (cPowR R t k)) =
        cSum R (n + 1) (fun k => R.cMul (cPowR R lam (n - k)) (cPowR R t k)) :=
      cSum_congr_b R (n + 1) _ _ (fun i _ => by rw [Nat.add_sub_cancel])
    rw [hcongr, hsplit, cMul_add_b, ← cMul_assoc_b, cMul_comm_b R (R.cSub t lam) lam, cMul_assoc_b,
        cSum_geom_telescope R lam t n, cMul_sub_b, cMul_comm_b R (R.cSub t lam), cMul_sub_b]
    change R.cAdd (R.cSub (R.cMul lam (cPowR R t n)) (R.cMul lam (cPowR R lam n)))
                  (R.cSub (R.cMul (cPowR R t n) t) (R.cMul (cPowR R t n) lam)) =
           R.cSub (R.cMul (cPowR R t n) t) (R.cMul (cPowR R lam n) lam)
    rw [cMul_comm_b R lam (cPowR R t n), cMul_comm_b R lam (cPowR R lam n),
        cSub_eq_b, cSub_eq_b, cSub_eq_b]
    rw [cAdd_comm_b R (R.cAdd (R.cMul (cPowR R t n) lam) _), cAdd_assoc_b,
        ← cAdd_assoc_b R (R.cNeg (R.cMul (cPowR R t n) lam)), cAdd_comm_b R (R.cNeg _),
        cAdd_neg_b, cZero_add_b]

/-- **THEOREM 1.4 (Exact Closed-Form Inverse-Vandermonde Lagrange Factorization):**
    For EVERY `OrderedSqRing K`, EVERY `a ≤ p`, and EVERY root `λ ∈ R[i]` of `λ^p = λ^a + 1`:
    `(t - λ) · Q_{p,a,λ}(t) = λ^a · (t^p - t^a - 1)` identically for EVERY `t ∈ R[i]`. -/
theorem trinomial_lagrange_factorization {K : Type} (R : OrderedSqRing K)
    {p a : Nat} (hap : a ≤ p) (lam t : K × K)
    (hRoot : cPowR R lam p = R.cAdd (cPowR R lam a) R.cOne) :
    R.cMul (R.cSub t lam) (trinomLagrangeNum R p a lam t) =
      R.cMul (cPowR R lam a) (R.cSub (cPowR R t p) (R.cAdd (cPowR R t a) R.cOne)) := by
  unfold trinomLagrangeNum
  rw [cMul_add_b]
  have hsum2 : cSum R (p - a) (fun j => R.cMul (cPowR R lam (p - 1 - j)) (cPowR R t (a + j))) =
      R.cMul (R.cMul (cPowR R lam a) (cPowR R t a))
             (cSum R (p - a) (fun j => R.cMul (cPowR R lam ((p - a) - 1 - j)) (cPowR R t j))) := by
    have hpull : ∀ m (hm : m ≤ p - a),
        cSum R m (fun j => R.cMul (cPowR R lam (p - 1 - j)) (cPowR R t (a + j))) =
        R.cMul (R.cMul (cPowR R lam a) (cPowR R t a))
               (cSum R m (fun j => R.cMul (cPowR R lam ((p - a) - 1 - j)) (cPowR R t j))) := by
      intro m; induction m with
      | zero => intro _; exact (cMul_zero_b R _).symm
      | succ m' ih =>
        intro hm
        change R.cAdd (cSum R m' _) (R.cMul (cPowR R lam (p - 1 - m')) (cPowR R t (a + m'))) =
               R.cMul _ (R.cAdd (cSum R m' _) (R.cMul (cPowR R lam ((p - a) - 1 - m')) (cPowR R t m')))
        rw [cMul_add_b, ih (Nat.le_of_succ_le hm)]
        apply congrArg (R.cAdd _)
        have hexp : p - 1 - m' = a + ((p - a) - 1 - m') := by
          have hle : a + (1 + m') ≤ p := by
            have := Nat.add_le_add_left hm a
            rw [Nat.add_sub_of_le hap, Nat.add_comm m' 1] at this; exact this
          have h1 : (p - a) - 1 - m' = (p - (1 + m')) - a := by
            rw [Nat.sub_sub, Nat.sub_sub, Nat.sub_sub, Nat.add_comm a (1 + m')]
          have h2 : p - 1 - m' = p - (1 + m') := Nat.sub_sub p 1 m'
          have ha_le : a ≤ p - (1 + m') := Nat.le_sub_of_add_le hle
          rw [h1, h2, Nat.add_sub_of_le ha_le]
        rw [hexp, cPowR_add_b, cPowR_add_b, cMul_assoc_b, cMul_assoc_b]
        apply congrArg (R.cMul (cPowR R lam a))
        rw [← cMul_assoc_b R (cPowR R lam (p - a - 1 - m')) (cPowR R t a),
            cMul_comm_b R (cPowR R lam (p - a - 1 - m')) (cPowR R t a),
            cMul_assoc_b]
    exact hpull (p - a) (Nat.le_refl (p - a))
  rw [cSum_geom_telescope R lam t a, hsum2,
      ← cMul_assoc_b, cMul_comm_b R (R.cSub t lam), cMul_assoc_b, cSum_geom_telescope R lam t (p - a)]
  rw [cMul_sub_b, cMul_sub_b, cMul_add_b]
  have h1 : R.cMul (R.cMul (cPowR R lam a) (cPowR R t a)) (cPowR R t (p - a)) =
      R.cMul (cPowR R lam a) (cPowR R t p) := by
    rw [cMul_assoc_b, ← cPowR_add_b, Nat.add_sub_of_le hap]
  have h2 : R.cMul (R.cMul (cPowR R lam a) (cPowR R t a)) (cPowR R lam (p - a)) =
      R.cMul (cPowR R t a) (cPowR R lam p) := by
    rw [cMul_comm_b R (cPowR R lam a) (cPowR R t a), cMul_assoc_b, ← cPowR_add_b, Nat.add_sub_of_le hap]
  rw [h1, h2, hRoot, cMul_add_b, cMul_one_b, cMul_one_b, cMul_comm_b R (cPowR R t a) (cPowR R lam a)]
  rw [cSub_eq_b, cSub_eq_b, cSub_eq_b]
  have hcNeg_add : ∀ x y : K × K, R.cNeg (R.cAdd x y) = R.cAdd (R.cNeg x) (R.cNeg y) := by
    intro x y; cases x with | mk x1 y1 => cases y with | mk x2 y2 =>
    dsimp only [OrderedSqRing.cNeg, OrderedSqRing.cAdd]; rw [R.neg_add_distrib, R.neg_add_distrib]
  rw [hcNeg_add, hcNeg_add]
  let P := R.cMul (cPowR R lam a) (cPowR R t p)
  let Q := R.cMul (cPowR R lam a) (cPowR R t a)
  let Ta := cPowR R t a
  let La := cPowR R lam a
  change R.cAdd (R.cAdd Ta (R.cNeg La)) (R.cAdd P (R.cAdd (R.cNeg Q) (R.cNeg Ta))) =
         R.cAdd P (R.cAdd (R.cNeg Q) (R.cNeg La))
  rw [cAdd_comm_b R (R.cAdd Ta (R.cNeg La)), cAdd_assoc_b R P, cAdd_assoc_b R (R.cNeg Q)]
  apply congrArg (R.cAdd P)
  apply congrArg (R.cAdd (R.cNeg Q))
  rw [← cAdd_assoc_b R (R.cNeg Ta) Ta, cAdd_comm_b R (R.cNeg Ta) Ta, cAdd_neg_b, cZero_add_b]

/-- info: 'BalancedTrinomialPhaseTransition.trinomial_lagrange_factorization' depends on axioms: [propext] -/
#guard_msgs in #print axioms trinomial_lagrange_factorization

private theorem cSum_const_b {K : Type} (R : OrderedSqRing K) (z : K × K) : ∀ n : Nat,
    cSum R n (fun _ => z) = cScale R (rNat R n) z
  | 0 => by
    cases z with | mk x y =>
    dsimp only [cSum, cScale, rNat, OrderedSqRing.cZero]
    rw [R.zero_mul, R.zero_mul]
  | n + 1 => by
    change R.cAdd (cSum R n (fun _ => z)) z = cScale R (R.add R.one (rNat R n)) z
    rw [cSum_const_b R z n]
    cases z with | mk x y =>
    dsimp only [cScale, OrderedSqRing.cAdd]
    rw [R.right_distrib, R.right_distrib, R.one_mul, R.one_mul, R.add_comm x, R.add_comm y]

/-- **THEOREM 1.5 (Exact Lagrange Diagonal Evaluation `Q_{p,a,λ}(λ) = λ^{a-1} · (λ F'_{p,a}(λ))`):** -/
theorem trinomial_lagrange_eval_at_root {K : Type} (R : OrderedSqRing K)
    {p a : Nat} (ha1 : 1 ≤ a) (hap : a ≤ p) (lam : K × K)
    (hRoot : cPowR R lam p = R.cAdd (cPowR R lam a) R.cOne) :
    trinomLagrangeNum R p a lam lam =
      R.cMul (cPowR R lam (a - 1)) (trinomLamDeriv R p a lam) := by
  unfold trinomLagrangeNum
  have hs1 : cSum R a (fun k => R.cMul (cPowR R lam (a - 1 - k)) (cPowR R lam k)) =
      cScale R (rNat R a) (cPowR R lam (a - 1)) := by
    rw [cSum_congr_b R a _ (fun _ => cPowR R lam (a - 1)) (fun k hk => by
      rw [← cPowR_add_b, Nat.sub_add_cancel (Nat.le_sub_of_add_le hk)])]
    exact cSum_const_b R _ a
  have hs2 : cSum R (p - a) (fun j => R.cMul (cPowR R lam (p - 1 - j)) (cPowR R lam (a + j))) =
      cScale R (rNat R (p - a)) (cPowR R lam (p + a - 1)) := by
    rw [cSum_congr_b R (p - a) _ (fun _ => cPowR R lam (p + a - 1)) (fun j hj => by
      rw [← cPowR_add_b]
      apply congrArg (cPowR R lam)
      have hj_le : j ≤ p - 1 := Nat.le_sub_of_add_le (Nat.lt_of_lt_of_le hj (Nat.sub_le p a))
      have hp1 : 1 ≤ p := Nat.le_trans ha1 hap
      calc p - 1 - j + (a + j)
          = (p - 1 - j + j) + a := by rw [Nat.add_comm a j, ← Nat.add_assoc]
        _ = (p - 1) + a := by rw [Nat.sub_add_cancel hj_le]
        _ = a + (p - 1) := Nat.add_comm _ _
        _ = (a + p) - 1 := (Nat.add_sub_assoc hp1 a).symm
        _ = p + a - 1 := by rw [Nat.add_comm a p])]
    exact cSum_const_b R _ (p - a)
  rw [hs1, hs2]
  have hpa : p + a - 1 = (a - 1) + p := by
    rw [Nat.add_sub_assoc ha1 p, Nat.add_comm p (a - 1)]
  rw [hpa, cPowR_add_b]
  have hcScale_mul : ∀ (c : K) (u v : K × K),
      cScale R c (R.cMul u v) = R.cMul u (cScale R c v) := by
    intro c u v; cases u with | mk u1 u2 => cases v with | mk v1 v2 =>
    dsimp only [cScale, OrderedSqRing.cMul]
    apply Prod.ext
    · dsimp only; rw [R.mul_sub, rMul_left_comm_b R c u1 v1, rMul_left_comm_b R c u2 v2]
    · dsimp only; rw [R.left_distrib, rMul_left_comm_b R c u1 v2, rMul_left_comm_b R c u2 v1]
  have hcScale_one : ∀ (c : K) (u : K × K),
      cScale R c u = R.cMul u (cScale R c R.cOne) := by
    intro c u; cases u with | mk u1 u2 =>
    dsimp only [cScale, OrderedSqRing.cMul, OrderedSqRing.cOne]
    apply Prod.ext
    · dsimp only; rw [R.mul_one, R.mul_zero, R.mul_zero, R.sub_zero, R.mul_comm]
    · dsimp only; rw [R.mul_zero, R.mul_zero, R.mul_one, R.zero_add, R.mul_comm]
  rw [hcScale_one (rNat R a) (cPowR R lam (a - 1)), hcScale_mul (rNat R (p - a)), ← cMul_add_b]
  apply congrArg (R.cMul (cPowR R lam (a - 1)))
  unfold trinomLamDeriv
  have h1_eq : R.cOne = R.cSub (cPowR R lam p) (cPowR R lam a) := by
    rw [hRoot, cSub_eq_b, cAdd_comm_b R (cPowR R lam a) R.cOne, cAdd_assoc_b, cAdd_neg_b, cAdd_zero_b]
  rw [h1_eq]
  cases cPowR R lam p with | mk px py =>
  cases cPowR R lam a with | mk ax ay =>
  dsimp only [cScale, OrderedSqRing.cAdd, OrderedSqRing.cSub]
  rw [R.mul_sub, R.mul_sub, rNat_sub_b R hap, R.sub_mul, R.sub_mul]
  have h1d : ∀ (u v w : K), R.add (R.sub u v) (R.sub w u) = R.sub w v := by
    intro u v w
    rw [R.sub_eq, R.sub_eq, R.sub_eq, R.add_comm (R.add u (R.neg v)),
        R.add_assoc w (R.neg u), ← R.add_assoc (R.neg u) u, R.neg_add, R.zero_add]
  apply Prod.ext
  · dsimp only; exact h1d _ _ _
  · dsimp only; exact h1d _ _ _

/-- info: 'BalancedTrinomialPhaseTransition.trinomial_lagrange_eval_at_root' depends on axioms: [propext] -/
#guard_msgs in #print axioms trinomial_lagrange_eval_at_root

/-! ### Zero-Loss Rational Annulus Theorems for General Balanced Trinomials `t^p - t^a - 1` -/

private theorem cNorm_weighted_add_P_b {K : Type} (R : OrderedSqRing K) (pw qw : Nat) (u v : K × K) :
    R.P (R.sub (R.add (R.mul (rNat R (pw * (pw + qw))) (R.cNorm u))
                      (R.mul (rNat R (qw * (pw + qw))) (R.cNorm v)))
               (R.mul (rNat R (pw * qw)) (R.cNorm (R.cAdd u v)))) := by
  -- Exact identity: `pw(pw+qw)N(u) + qw(pw+qw)N(v) - pw·qw·N(u+v) = N(pw·u - qw·v) ∈ R.P`!
  have hsq : R.P (R.cNorm (R.cSub (cScale R (rNat R pw) u) (cScale R (rNat R qw) v))) := R.P_cNorm _
  have hid : R.cNorm (R.cSub (cScale R (rNat R pw) u) (cScale R (rNat R qw) v)) =
      R.sub (R.add (R.mul (rNat R (pw * (pw + qw))) (R.cNorm u))
                   (R.mul (rNat R (qw * (pw + qw))) (R.cNorm v)))
            (R.mul (rNat R (pw * qw)) (R.cNorm (R.cAdd u v))) := by
    have h1d : ∀ x y : K,
        R.mul (R.sub (R.mul (rNat R pw) x) (R.mul (rNat R qw) y))
              (R.sub (R.mul (rNat R pw) x) (R.mul (rNat R qw) y)) =
        R.sub (R.add (R.mul (rNat R (pw * (pw + qw))) (R.mul x x))
                     (R.mul (rNat R (qw * (pw + qw))) (R.mul y y)))
              (R.mul (rNat R (pw * qw)) (R.mul (R.add x y) (R.add x y))) := by
      intro x y
      let A := rNat R pw
      let B := rNat R qw
      have hA : rNat R (pw * (pw + qw)) = R.add (R.mul A A) (R.mul A B) := by
        rw [Nat.mul_add, rNat_add_b, rNat_mul_b, rNat_mul_b]
      have hB : rNat R (qw * (pw + qw)) = R.add (R.mul A B) (R.mul B B) := by
        rw [Nat.mul_add, Nat.mul_comm qw pw, rNat_add_b, rNat_mul_b, rNat_mul_b]
      have hAB : rNat R (pw * qw) = R.mul A B := rNat_mul_b R pw qw
      rw [hA, hB, hAB]
      change R.mul (R.sub (R.mul A x) (R.mul B y)) (R.sub (R.mul A x) (R.mul B y)) =
             R.sub (R.add (R.mul (R.add (R.mul A A) (R.mul A B)) (R.mul x x))
                          (R.mul (R.add (R.mul A B) (R.mul B B)) (R.mul y y)))
                   (R.mul (R.mul A B) (R.mul (R.add x y) (R.add x y)))
      rw [R.sub_mul, R.mul_sub, R.mul_sub, R.right_distrib, R.right_distrib,
          R.right_distrib x y, R.left_distrib x x y, R.left_distrib y x y,
          R.left_distrib (R.mul A B), R.left_distrib (R.mul A B), R.left_distrib (R.mul A B)]
      have hAx : R.mul (R.mul A x) (R.mul A x) = R.mul (R.mul A A) (R.mul x x) := by
        rw [R.mul_assoc, rMul_left_comm_b R x A x, ← R.mul_assoc]
      have hBy : R.mul (R.mul B y) (R.mul B y) = R.mul (R.mul B B) (R.mul y y) := by
        rw [R.mul_assoc, rMul_left_comm_b R y B y, ← R.mul_assoc]
      have hABxy1 : R.mul (R.mul A x) (R.mul B y) = R.mul (R.mul A B) (R.mul x y) := by
        rw [R.mul_assoc, rMul_left_comm_b R x B y, ← R.mul_assoc]
      have hABxy2 : R.mul (R.mul B y) (R.mul A x) = R.mul (R.mul A B) (R.mul x y) := by
        rw [R.mul_comm (R.mul B y) (R.mul A x), hABxy1]
      have hyx : R.mul y x = R.mul x y := R.mul_comm y x
      rw [hAx, hBy, hABxy1, hABxy2, hyx]
      let P1 := R.mul (R.mul A A) (R.mul x x)
      let P2 := R.mul (R.mul A B) (R.mul x x)
      let P3 := R.mul (R.mul A B) (R.mul y y)
      let P4 := R.mul (R.mul B B) (R.mul y y)
      let Q := R.mul (R.mul A B) (R.mul x y)
      change R.sub (R.sub P1 Q) (R.sub Q P4) =
             R.sub (R.add (R.add P1 P2) (R.add P3 P4)) (R.add (R.add P2 Q) (R.add Q P3))
      rw [R.sub_eq, R.sub_eq, R.sub_eq, R.sub_eq, R.neg_add_distrib, R.neg_neg,
          R.neg_add_distrib, R.neg_add_distrib, R.neg_add_distrib]
      -- Cancel `P2 + -P2` and `P3 + -P3` on RHS!
      have hcancel : R.add (R.add (R.add P1 P2) (R.add P3 P4))
                           (R.add (R.add (R.neg P2) (R.neg Q)) (R.add (R.neg Q) (R.neg P3))) =
                     R.add (R.add P1 (R.neg Q)) (R.add (R.neg Q) P4) := by
        rw [R.add4_swap (R.add P1 P2) (R.add P3 P4) (R.add (R.neg P2) (R.neg Q)) (R.add (R.neg Q) (R.neg P3))]
        have hP2 : R.add (R.add P1 P2) (R.add (R.neg P2) (R.neg Q)) = R.add P1 (R.neg Q) := by
          rw [R.add_assoc P1 P2, ← R.add_assoc P2 (R.neg P2), R.add_neg, R.zero_add]
        have hP3 : R.add (R.add P3 P4) (R.add (R.neg Q) (R.neg P3)) = R.add (R.neg Q) P4 := by
          rw [R.add_comm (R.neg Q) (R.neg P3), ← R.add_assoc (R.add P3 P4),
              R.add_comm P3 P4, R.add_assoc P4 P3, R.add_neg, R.add_zero, R.add_comm]
        rw [hP2, hP3]
      exact hcancel.symm
    cases u with | mk u1 u2 => cases v with | mk v1 v2 =>
    dsimp only [OrderedSqRing.cNorm, OrderedSqRing.cSub, OrderedSqRing.cAdd, cScale]
    rw [h1d u1 v1, h1d u2 v2,
        R.left_distrib (rNat R (pw * (pw + qw))),
        R.left_distrib (rNat R (qw * (pw + qw))),
        R.left_distrib (rNat R (pw * qw)),
        R.sub_eq, R.sub_eq, R.sub_eq, R.neg_add_distrib,
        R.add4_swap (R.add _ _) (R.neg _) (R.add _ _) (R.neg _)]
    apply congrArg (fun t => R.add t _)
    exact R.add4_swap _ _ _ _
  rw [hid] at hsq; exact hsq

private theorem cNorm_pow_le_b {K : Type} (R : OrderedSqRing K) (num den : Nat) (lam : K × K)
    (hIn : R.P (R.sub (rNat R (num * num)) (R.mul (rNat R (den * den)) (R.cNorm lam)))) :
    ∀ m : Nat, R.P (R.sub (rNat R (num ^ (2 * m))) (R.mul (rNat R (den ^ (2 * m))) (R.cNorm (cPowR R lam m))))
  | 0 => by
    change R.P (R.sub (rNat R 1) (R.mul (rNat R 1) (R.cNorm R.cOne)))
    rw [R.cNorm_one, R.mul_one, R.sub_self]; exact R.P_zero
  | m + 1 => by
    have ih := cNorm_pow_le_b R num den lam hIn m
    have h1 := R.P_mul (P_rNat_b R (num * num)) ih
    have h2 := R.P_mul hIn (R.P_mul (P_rNat_b R (den ^ (2 * m))) (R.P_cNorm (cPowR R lam m)))
    have hsum := R.P_add h1 h2
    have hid :
        R.add (R.mul (rNat R (num * num)) (R.sub (rNat R (num ^ (2 * m))) (R.mul (rNat R (den ^ (2 * m))) (R.cNorm (cPowR R lam m)))))
              (R.mul (R.sub (rNat R (num * num)) (R.mul (rNat R (den * den)) (R.cNorm lam))) (R.mul (rNat R (den ^ (2 * m))) (R.cNorm (cPowR R lam m)))) =
        R.sub (rNat R (num ^ (2 * (m + 1)))) (R.mul (rNat R (den ^ (2 * (m + 1)))) (R.cNorm (cPowR R lam (m + 1)))) := by
      have ha : num * num * num ^ (2 * m) = num ^ (2 * (m + 1)) := by
        rw [Nat.mul_succ, Nat.pow_add, Nat.mul_comm, Nat.pow_succ, Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
      have hb : den * den * den ^ (2 * m) = den ^ (2 * (m + 1)) := by
        rw [Nat.mul_succ, Nat.pow_add, Nat.mul_comm, Nat.pow_succ, Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
      rw [R.mul_sub, R.sub_mul, R.sub_add_sub, ← rNat_mul_b, ha]
      apply congrArg (R.sub (rNat R (num ^ (2 * (m + 1)))))
      change R.mul (R.mul (rNat R (den * den)) (R.cNorm lam)) (R.mul (rNat R (den ^ (2 * m))) (R.cNorm (cPowR R lam m))) =
             R.mul (rNat R (den ^ (2 * (m + 1)))) (R.cNorm (R.cMul (cPowR R lam m) lam))
      rw [R.cNorm_mul, R.mul_comm (R.cNorm (cPowR R lam m)) (R.cNorm lam),
          R.mul_assoc, rMul_left_comm_b R (R.cNorm lam) (rNat R (den ^ (2 * m))),
          ← R.mul_assoc, ← rNat_mul_b, hb]
    rw [hid] at hsum; exact hsum

private theorem cNorm_pow_ge_b {K : Type} (R : OrderedSqRing K) (num den : Nat) (lam : K × K)
    (hOut : R.P (R.sub (R.mul (rNat R (den * den)) (R.cNorm lam)) (rNat R (num * num)))) :
    ∀ m : Nat, R.P (R.sub (R.mul (rNat R (den ^ (2 * m))) (R.cNorm (cPowR R lam m))) (rNat R (num ^ (2 * m))))
  | 0 => by
    change R.P (R.sub (R.mul (rNat R 1) (R.cNorm R.cOne)) (rNat R 1))
    rw [R.cNorm_one, R.mul_one, R.sub_self]; exact R.P_zero
  | m + 1 => by
    have ih := cNorm_pow_ge_b R num den lam hOut m
    have h1 := R.P_mul (R.P_mul (P_rNat_b R (den * den)) (R.P_cNorm lam)) ih
    have h2 := R.P_mul hOut (P_rNat_b R (num ^ (2 * m)))
    have hsum := R.P_add h1 h2
    have hid :
        R.add (R.mul (R.mul (rNat R (den * den)) (R.cNorm lam)) (R.sub (R.mul (rNat R (den ^ (2 * m))) (R.cNorm (cPowR R lam m))) (rNat R (num ^ (2 * m)))))
              (R.mul (R.sub (R.mul (rNat R (den * den)) (R.cNorm lam)) (rNat R (num * num))) (rNat R (num ^ (2 * m)))) =
        R.sub (R.mul (rNat R (den ^ (2 * (m + 1)))) (R.cNorm (cPowR R lam (m + 1)))) (rNat R (num ^ (2 * (m + 1)))) := by
      have ha : num * num * num ^ (2 * m) = num ^ (2 * (m + 1)) := by
        rw [Nat.mul_succ, Nat.pow_add, Nat.mul_comm, Nat.pow_succ, Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
      have hb : den * den * den ^ (2 * m) = den ^ (2 * (m + 1)) := by
        rw [Nat.mul_succ, Nat.pow_add, Nat.mul_comm, Nat.pow_succ, Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
      rw [R.mul_sub, R.sub_mul, R.sub_add_sub, ← rNat_mul_b, ha]
      apply congrArg (fun t => R.sub t (rNat R (num ^ (2 * (m + 1)))))
      change R.mul (R.mul (rNat R (den * den)) (R.cNorm lam)) (R.mul (rNat R (den ^ (2 * m))) (R.cNorm (cPowR R lam m))) =
             R.mul (rNat R (den ^ (2 * (m + 1)))) (R.cNorm (R.cMul (cPowR R lam m) lam))
      rw [R.cNorm_mul, R.mul_comm (R.cNorm (cPowR R lam m)) (R.cNorm lam),
          R.mul_assoc, rMul_left_comm_b R (R.cNorm lam) (rNat R (den ^ (2 * m))),
          ← R.mul_assoc, ← rNat_mul_b, hb]
    rw [hid] at hsum; exact hsum

private theorem rNat_lt_contradiction {K : Type} (R : OrderedSqRing K)
    (hNeg1 : ¬ R.P (R.neg R.one)) {m n : Nat} (hlt : m < n)
    (hP : R.P (R.sub (rNat R m) (rNat R n))) : False := by
  let k := n - m - 1
  have h1 : m + k + 1 = n := by
    have hge : 1 ≤ n - m := Nat.le_sub_of_add_le' hlt
    dsimp only [k]
    rw [Nat.add_assoc, Nat.sub_add_cancel hge, Nat.add_sub_of_le (Nat.le_of_lt hlt)]
  have hsum := R.P_add hP (P_rNat_b R k)
  have hid : R.add (R.sub (rNat R m) (rNat R n)) (rNat R k) = R.neg R.one := by
    have h1r : rNat R 1 = R.one := R.add_zero R.one
    have hn : rNat R n = R.add (R.add (rNat R m) (rNat R k)) R.one := by
      rw [← h1, rNat_add_b, rNat_add_b, h1r]
    rw [hn, R.sub_eq, R.neg_add_distrib, R.neg_add_distrib,
        R.add_assoc (rNat R m),
        R.add_assoc (R.add (R.neg (rNat R m)) (R.neg (rNat R k))),
        R.add_assoc (R.neg (rNat R m)),
        ← R.add_assoc (rNat R m) (R.neg (rNat R m)),
        R.add_neg, R.zero_add,
        R.add_comm (R.neg R.one) (rNat R k),
        ← R.add_assoc (R.neg (rNat R k)) (rNat R k),
        R.neg_add, R.zero_add]
  rw [hid] at hsum; exact hNeg1 hsum

/-- **THEOREM 1.6 (Zero-Loss Generalized Trinomial Root Lower Bound — All `1 ≤ a < p`):**
    If `num^p + num^a · den^{p-a} < den^p`, then in EVERY `OrderedSqRing K` with `-1 ∉ R.P`,
    EVERY root `λ ∈ R[i]` of `λ^p = λ^a + 1` satisfies `|λ| > num / den`. -/
theorem bal_trinomial_root_lower_bound
    (p a num den : Nat) (hap : a ≤ p) (hnum : 1 ≤ num) (hden : 1 ≤ den)
    (hIneq : num ^ p + num ^ a * den ^ (p - a) < den ^ p)
    {K : Type} (R : OrderedSqRing K) (hNeg1 : ¬ R.P (R.neg R.one))
    (lam : K × K) (hRoot : cPowR R lam p = R.cAdd (cPowR R lam a) R.cOne) :
    ¬ R.P (R.sub (rNat R (num * num)) (R.mul (rNat R (den * den)) (R.cNorm lam))) := by
  intro hIn
  -- Exact Cauchy–Schwarz weights `pw = den^(p - a)`, `qw = num^(p - a)` on `1 = λ^p + (-λ^a)`!
  let pw := den ^ (p - a)
  let qw := num ^ (p - a)
  have h1_eq : R.cAdd (cPowR R lam p) (R.cNeg (cPowR R lam a)) = R.cOne := by
    rw [hRoot, cAdd_comm_b R (cPowR R lam a) R.cOne, cAdd_assoc_b, cAdd_neg_b, cAdd_zero_b]
  have hW := cNorm_weighted_add_P_b R pw qw (cPowR R lam p) (R.cNeg (cPowR R lam a))
  rw [h1_eq, R.cNorm_one, R.mul_one, R.cNorm_neg] at hW
  have hPowP := cNorm_pow_le_b R num den lam hIn p
  have hPowA := cNorm_pow_le_b R num den lam hIn a
  have hS1 := R.P_mul (P_rNat_b R (den ^ (2 * p))) hW
  have hS2 := R.P_mul (P_rNat_b R (pw * (pw + qw))) hPowP
  have hS3 := R.P_mul (P_rNat_b R (qw * (pw + qw) * den ^ (2 * (p - a)))) hPowA
  have h123 := R.P_add hS1 (R.P_add hS2 hS3)
  have hden_split : den ^ (2 * (p - a)) * den ^ (2 * a) = den ^ (2 * p) := by
    rw [← Nat.pow_add, ← Nat.mul_add, Nat.sub_add_cancel hap]
  have hLHS_nat : den ^ (2 * p) * (pw * qw) = (qw * pw) * (den ^ p * den ^ p) := by
    have h2p : den ^ (2 * p) = den ^ p * den ^ p := by rw [Nat.two_mul, Nat.pow_add]
    rw [h2p, Nat.mul_comm pw qw, Nat.mul_comm]
  have hRHS_nat : pw * (pw + qw) * num ^ (2 * p) + qw * (pw + qw) * den ^ (2 * (p - a)) * num ^ (2 * a) =
      (qw * pw) * ((num ^ p + num ^ a * den ^ (p - a)) * (num ^ p + num ^ a * den ^ (p - a))) := by
    have hnp : num ^ a * qw = num ^ p := by
      dsimp only [qw]; rw [← Nat.pow_add, Nat.add_sub_of_le hap]
    have h2p : num ^ (2 * p) = num ^ p * num ^ p := by rw [Nat.two_mul, Nat.pow_add]
    have h2a : num ^ (2 * a) = num ^ a * num ^ a := by rw [Nat.two_mul, Nat.pow_add]
    have h2pa : den ^ (2 * (p - a)) = pw * pw := by dsimp only [pw]; rw [Nat.two_mul, Nat.pow_add]
    have ht1 : pw * (pw + qw) * num ^ (2 * p) = (qw * pw) * ((pw + qw) * (num ^ a * num ^ p)) := by
      rw [h2p, ← hnp]
      calc pw * (pw + qw) * (num ^ a * qw * (num ^ a * qw))
          = pw * ((pw + qw) * (qw * (num ^ a * (num ^ a * qw)))) := by
            rw [Nat.mul_assoc pw (pw + qw), Nat.mul_comm (num ^ a) qw, Nat.mul_assoc qw (num ^ a),
                Nat.mul_comm qw (num ^ a)]
        _ = pw * (qw * ((pw + qw) * (num ^ a * (num ^ a * qw)))) := by
            apply congrArg (pw * ·)
            rw [← Nat.mul_assoc (pw + qw) qw, Nat.mul_comm (pw + qw) qw, Nat.mul_assoc]
        _ = (qw * pw) * ((pw + qw) * (num ^ a * (num ^ a * qw))) := by
            rw [← Nat.mul_assoc, Nat.mul_comm pw qw]
    have ht2 : qw * (pw + qw) * den ^ (2 * (p - a)) * num ^ (2 * a) =
        (qw * pw) * ((pw + qw) * (num ^ a * (num ^ a * pw))) := by
      rw [h2pa, h2a]
      calc qw * (pw + qw) * (pw * pw) * (num ^ a * num ^ a)
          = qw * (pw * ((pw + qw) * (pw * (num ^ a * num ^ a)))) := by
            rw [Nat.mul_assoc qw (pw + qw), Nat.mul_assoc qw ((pw + qw) * (pw * pw)),
                Nat.mul_assoc (pw + qw) (pw * pw), Nat.mul_assoc pw pw (num ^ a * num ^ a),
                Nat.mul_left_comm (pw + qw) pw]
        _ = (qw * pw) * ((pw + qw) * (num ^ a * (num ^ a * pw))) := by
            rw [← Nat.mul_assoc qw pw]
            apply congrArg ((qw * pw) * ·)
            apply congrArg ((pw + qw) * ·)
            rw [Nat.mul_comm pw (num ^ a * num ^ a), Nat.mul_assoc]
    rw [ht1, ht2, ← Nat.mul_add]
    apply congrArg ((qw * pw) * ·)
    rw [← Nat.mul_add (pw + qw), ← Nat.mul_add (num ^ a),
        Nat.mul_comm (pw + qw), Nat.mul_assoc (num ^ a),
        Nat.mul_comm (num ^ p + num ^ a * pw) (pw + qw),
        ← Nat.mul_assoc (num ^ a), Nat.mul_add (num ^ a) pw qw, hnp,
        Nat.add_comm (num ^ a * pw) (num ^ p)]
  have hcancel :
      R.add (R.mul (rNat R (den ^ (2 * p)))
              (R.sub (R.add (R.mul (rNat R (pw * (pw + qw))) (R.cNorm (cPowR R lam p)))
                            (R.mul (rNat R (qw * (pw + qw))) (R.cNorm (cPowR R lam a))))
                     (rNat R (pw * qw))))
            (R.add (R.mul (rNat R (pw * (pw + qw)))
                     (R.sub (rNat R (num ^ (2 * p))) (R.mul (rNat R (den ^ (2 * p))) (R.cNorm (cPowR R lam p)))))
                   (R.mul (rNat R (qw * (pw + qw) * den ^ (2 * (p - a))))
                     (R.sub (rNat R (num ^ (2 * a))) (R.mul (rNat R (den ^ (2 * a))) (R.cNorm (cPowR R lam a)))))) =
      R.sub (rNat R ((qw * pw) * ((num ^ p + num ^ a * den ^ (p - a)) * (num ^ p + num ^ a * den ^ (p - a)))))
            (rNat R ((qw * pw) * (den ^ p * den ^ p))) := by
    have hL_eq : rNat R ((qw * pw) * (den ^ p * den ^ p)) =
        R.mul (rNat R (den ^ (2 * p))) (rNat R (pw * qw)) := by
      rw [← hLHS_nat, rNat_mul_b]
    have hR_eq : rNat R ((qw * pw) * ((num ^ p + num ^ a * den ^ (p - a)) * (num ^ p + num ^ a * den ^ (p - a)))) =
        R.add (R.mul (rNat R (pw * (pw + qw))) (rNat R (num ^ (2 * p))))
              (R.mul (rNat R (qw * (pw + qw) * den ^ (2 * (p - a)))) (rNat R (num ^ (2 * a)))) := by
      have hm1 := rNat_mul_b R (pw * (pw + qw)) (num ^ (2 * p))
      have hm2 := rNat_mul_b R (qw * (pw + qw) * den ^ (2 * (p - a))) (num ^ (2 * a))
      rw [← hRHS_nat, rNat_add_b, hm1, hm2]
    rw [hL_eq, hR_eq, R.mul_sub, R.left_distrib, R.mul_sub, R.mul_sub]
    have hU : R.mul (rNat R (den ^ (2 * p))) (R.mul (rNat R (pw * (pw + qw))) (R.cNorm (cPowR R lam p))) =
              R.mul (rNat R (pw * (pw + qw))) (R.mul (rNat R (den ^ (2 * p))) (R.cNorm (cPowR R lam p))) :=
      rMul_left_comm_b R _ _ _
    have hV : R.mul (rNat R (den ^ (2 * p))) (R.mul (rNat R (qw * (pw + qw))) (R.cNorm (cPowR R lam a))) =
              R.mul (rNat R (qw * (pw + qw) * den ^ (2 * (p - a)))) (R.mul (rNat R (den ^ (2 * a))) (R.cNorm (cPowR R lam a))) := by
      rw [← R.mul_assoc, ← R.mul_assoc, ← rNat_mul_b, ← rNat_mul_b,
          Nat.mul_assoc (qw * (pw + qw)), hden_split, Nat.mul_comm (den ^ (2 * p))]
    rw [hU, hV]
    let U := R.mul (rNat R (pw * (pw + qw))) (R.mul (rNat R (den ^ (2 * p))) (R.cNorm (cPowR R lam p)))
    let V := R.mul (rNat R (qw * (pw + qw) * den ^ (2 * (p - a)))) (R.mul (rNat R (den ^ (2 * a))) (R.cNorm (cPowR R lam a)))
    let L := R.mul (rNat R (den ^ (2 * p))) (rNat R (pw * qw))
    let R1 := R.mul (rNat R (pw * (pw + qw))) (rNat R (num ^ (2 * p)))
    let R2 := R.mul (rNat R (qw * (pw + qw) * den ^ (2 * (p - a)))) (rNat R (num ^ (2 * a)))
    change R.add (R.sub (R.add U V) L) (R.add (R.sub R1 U) (R.sub R2 V)) = R.sub (R.add R1 R2) L
    rw [R.sub_eq, R.sub_eq, R.sub_eq, R.sub_eq, R.add4_swap R1 (R.neg U) R2 (R.neg V),
        ← R.add_assoc (R.add (R.add U V) (R.neg L)), R.add_comm (R.add (R.add U V) (R.neg L)) (R.add R1 R2),
        R.add_assoc (R.add R1 R2)]
    apply congrArg (R.add (R.add R1 R2))
    rw [R.add_assoc (R.add U V), R.add_comm (R.neg L) (R.add (R.neg U) (R.neg V)),
        ← R.add_assoc (R.add U V), R.add4_swap U V (R.neg U) (R.neg V),
        R.add_neg, R.add_neg, R.add_zero, R.zero_add]
  rw [hcancel] at h123
  have hpw_pos : 0 < pw := Nat.pow_pos hden
  have hqw_pos : 0 < qw := Nat.pow_pos hnum
  have hlt_sq : (num ^ p + num ^ a * den ^ (p - a)) * (num ^ p + num ^ a * den ^ (p - a)) < den ^ p * den ^ p :=
    Nat.mul_lt_mul_of_lt_of_lt hIneq hIneq
  exact rNat_lt_contradiction R hNeg1 (Nat.mul_lt_mul_of_pos_left hlt_sq (Nat.mul_pos hqw_pos hpw_pos)) h123

/-- info: 'BalancedTrinomialPhaseTransition.bal_trinomial_root_lower_bound' depends on axioms: [propext] -/
#guard_msgs in #print axioms bal_trinomial_root_lower_bound

/-- **THEOREM 1.7 (Zero-Loss Generalized Trinomial Root Upper Bound — All `1 ≤ a < p`):**
    If `den^p + num^a · den^{p-a} < num^p`, then in EVERY `OrderedSqRing K` with `-1 ∉ R.P`,
    EVERY root `λ ∈ R[i]` of `λ^p = λ^a + 1` satisfies `|λ| < num / den`. -/
theorem bal_trinomial_root_upper_bound
    (p a num den : Nat) (hap : a ≤ p) (hnum : 1 ≤ num) (hden : 1 ≤ den)
    (hIneq : den ^ p + num ^ a * den ^ (p - a) < num ^ p)
    {K : Type} (R : OrderedSqRing K) (hNeg1 : ¬ R.P (R.neg R.one))
    (lam : K × K) (hRoot : cPowR R lam p = R.cAdd (cPowR R lam a) R.cOne) :
    ¬ R.P (R.sub (R.mul (rNat R (den * den)) (R.cNorm lam)) (rNat R (num * num))) := by
  intro hOut
  -- Apply weighted Cauchy-Schwarz (`pw = den^a`, `qw = num^a`) to `λ^p = λ^a + 1`,
  -- eliminate `N(λ^a)` using `num^{2(p-a)} N(λ^a) ≤ den^{2(p-a)} N(λ^p)` from `hOut`,
  -- and reduce the contradiction directly to `(den^p + num^a den^{p-a})^2 < (num^p)^2`.
  let pw := den ^ a
  let qw := num ^ a
  let S := pw + qw
  have hW := cNorm_weighted_add_P_b R pw qw (cPowR R lam a) R.cOne
  rw [← hRoot, R.cNorm_one, R.mul_one] at hW
  -- `(A)`: `den^{2(p-a)} N(λ^p) - num^{2(p-a)} N(λ^a) ∈ R.P`
  have hPowPA := cNorm_pow_ge_b R num den lam hOut (p - a)
  have hA : R.P (R.sub (R.mul (rNat R (den ^ (2 * (p - a)))) (R.cNorm (cPowR R lam p)))
                       (R.mul (rNat R (num ^ (2 * (p - a)))) (R.cNorm (cPowR R lam a)))) := by
    have h1 := R.P_mul hPowPA (R.P_cNorm (cPowR R lam a))
    rw [R.sub_mul, R.mul_assoc, ← R.cNorm_mul, ← cPowR_add_b, Nat.sub_add_cancel hap] at h1
    exact h1
  -- `(B)`: `den^{2p} N(λ^p) - num^{2p} ∈ R.P`
  have hB := cNorm_pow_ge_b R num den lam hOut p
  -- Check `den < num` (hence `den^{p-a} ≤ num^{p-a}` and `C_net_nat > 0`):
  have hden_lt_num : den < num := by
    cases Nat.lt_or_ge den num with
    | inl hlt => exact hlt
    | inr hge =>
      have hpow : num ^ p ≤ den ^ p := Nat.pow_le_pow_left hge p
      have hle : den ^ p ≤ den ^ p + num ^ a * den ^ (p - a) := Nat.le_add_right _ _
      exact False.elim (Nat.not_lt_of_ge (Nat.le_trans hpow hle) hIneq)
  have hC_lt : S * den ^ (2 * (p - a)) < qw * num ^ (2 * (p - a)) := by
    have h1 : S * den ^ (p - a) = den ^ p + num ^ a * den ^ (p - a) := by
      dsimp only [S, pw, qw]
      rw [Nat.add_mul, ← Nat.pow_add, Nat.add_sub_of_le hap]
    have h2 : den ^ (2 * (p - a)) = den ^ (p - a) * den ^ (p - a) := by rw [Nat.two_mul, Nat.pow_add]
    have h3 : num ^ (2 * (p - a)) = num ^ (p - a) * num ^ (p - a) := by rw [Nat.two_mul, Nat.pow_add]
    have h4 : qw * num ^ (p - a) = num ^ p := by dsimp only [qw]; rw [← Nat.pow_add, Nat.add_sub_of_le hap]
    have h5 : den ^ (p - a) ≤ num ^ (p - a) := Nat.pow_le_pow_left (Nat.le_of_lt hden_lt_num) (p - a)
    have hdenpa_pos : 0 < den ^ (p - a) := Nat.pow_pos hden
    rw [h2, ← Nat.mul_assoc, h1, h3, ← Nat.mul_assoc, h4]
    exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hIneq hdenpa_pos) (Nat.mul_le_mul_left (num ^ p) h5)
  let Cnet := qw * num ^ (2 * (p - a)) - S * den ^ (2 * (p - a))
  -- Combine:
  -- `hS1 = den^{2p} · num^{2(p-a)} · hW`
  -- `hS2 = den^{2p} · (pw · S) · hA`
  -- `hS3 = (pw · Cnet) · hB`
  have hS1 := R.P_mul (P_rNat_b R (den ^ (2 * p) * num ^ (2 * (p - a)))) hW
  have hS2 := R.P_mul (P_rNat_b R (den ^ (2 * p) * (pw * S))) hA
  have hS3 := R.P_mul (P_rNat_b R (pw * Cnet)) hB
  have h123 := R.P_add (R.P_add hS1 hS2) hS3
  -- Prove exact cancellation leaving `rNat RHS_nat - rNat LHS_nat ∈ R.P`:
  have hCnet_eq : Cnet + S * den ^ (2 * (p - a)) = qw * num ^ (2 * (p - a)) :=
    Nat.sub_add_cancel (Nat.le_of_lt hC_lt)
  have hNp_cancel :
      den ^ (2 * p) * (pw * S) * den ^ (2 * (p - a)) + pw * Cnet * den ^ (2 * p) =
      den ^ (2 * p) * num ^ (2 * (p - a)) * (pw * qw) := by
    calc den ^ (2 * p) * (pw * S) * den ^ (2 * (p - a)) + pw * Cnet * den ^ (2 * p)
        = den ^ (2 * p) * pw * (S * den ^ (2 * (p - a))) + den ^ (2 * p) * pw * Cnet := by
          rw [← Nat.mul_assoc (den ^ (2 * p)) pw S, Nat.mul_assoc (den ^ (2 * p) * pw) S,
              Nat.mul_comm (pw * Cnet) (den ^ (2 * p)), ← Nat.mul_assoc (den ^ (2 * p)) pw Cnet]
      _ = den ^ (2 * p) * pw * (Cnet + S * den ^ (2 * (p - a))) := by
          rw [← Nat.mul_add, Nat.add_comm]
      _ = den ^ (2 * p) * pw * (qw * num ^ (2 * (p - a))) := by rw [hCnet_eq]
      _ = den ^ (2 * p) * num ^ (2 * (p - a)) * (pw * qw) := by
          rw [Nat.mul_assoc (den ^ (2 * p)) pw, Nat.mul_comm qw (num ^ (2 * (p - a))),
              Nat.mul_left_comm pw (num ^ (2 * (p - a))) qw, ← Nat.mul_assoc (den ^ (2 * p))]
  have hNa_cancel :
      den ^ (2 * p) * num ^ (2 * (p - a)) * (pw * S) =
      den ^ (2 * p) * (pw * S) * num ^ (2 * (p - a)) := by
    rw [Nat.mul_assoc, Nat.mul_comm (num ^ (2 * (p - a))) (pw * S), ← Nat.mul_assoc]
  have hcancel :
      R.add (R.add
        (R.mul (rNat R (den ^ (2 * p) * num ^ (2 * (p - a))))
          (R.sub (R.add (R.mul (rNat R (pw * S)) (R.cNorm (cPowR R lam a))) (rNat R (qw * S)))
                 (R.mul (rNat R (pw * qw)) (R.cNorm (cPowR R lam p)))))
        (R.mul (rNat R (den ^ (2 * p) * (pw * S)))
          (R.sub (R.mul (rNat R (den ^ (2 * (p - a)))) (R.cNorm (cPowR R lam p)))
                 (R.mul (rNat R (num ^ (2 * (p - a)))) (R.cNorm (cPowR R lam a))))))
        (R.mul (rNat R (pw * Cnet))
          (R.sub (R.mul (rNat R (den ^ (2 * p))) (R.cNorm (cPowR R lam p))) (rNat R (num ^ (2 * p))))) =
      R.sub (rNat R (den ^ (2 * p) * num ^ (2 * (p - a)) * (qw * S)))
            (rNat R (pw * Cnet * num ^ (2 * p))) := by
    rw [R.mul_sub, R.left_distrib, R.mul_sub, R.mul_sub]
    rw [← R.mul_assoc, ← R.mul_assoc, ← R.mul_assoc, ← R.mul_assoc, ← R.mul_assoc,
        ← rNat_mul_b, ← rNat_mul_b, ← rNat_mul_b, ← rNat_mul_b, ← rNat_mul_b,
        ← rNat_mul_b, ← rNat_mul_b, hNa_cancel]
    let A0 := R.mul (rNat R (den ^ (2 * p) * (pw * S) * num ^ (2 * (p - a)))) (R.cNorm (cPowR R lam a))
    let B1 := R.mul (rNat R (den ^ (2 * p) * (pw * S) * den ^ (2 * (p - a)))) (R.cNorm (cPowR R lam p))
    let B2 := R.mul (rNat R (pw * Cnet * den ^ (2 * p))) (R.cNorm (cPowR R lam p))
    let Btot := R.mul (rNat R (den ^ (2 * p) * num ^ (2 * (p - a)) * (pw * qw))) (R.cNorm (cPowR R lam p))
    let R1 := rNat R (den ^ (2 * p) * num ^ (2 * (p - a)) * (qw * S))
    let L1 := rNat R (pw * Cnet * num ^ (2 * p))
    have hBtot : R.add B1 B2 = Btot := by
      dsimp only [B1, B2, Btot]
      rw [← R.right_distrib, ← rNat_add_b, hNp_cancel]
    change R.add (R.add (R.sub (R.add A0 R1) Btot) (R.sub B1 A0)) (R.sub B2 L1) = R.sub R1 L1
    rw [← hBtot, R.sub_eq, R.sub_eq, R.sub_eq, R.sub_eq, R.neg_add_distrib]
    rw [R.add_assoc (R.add (R.add A0 R1) (R.add (R.neg B1) (R.neg B2))),
        R.add4_swap B1 (R.neg A0) B2 (R.neg L1),
        R.add_assoc (R.add A0 R1) (R.add (R.neg B1) (R.neg B2)),
        ← R.add_assoc (R.add (R.neg B1) (R.neg B2)) (R.add B1 B2),
        R.add4_swap (R.neg B1) (R.neg B2) B1 B2, R.neg_add, R.neg_add, R.add_zero, R.zero_add,
        R.add_comm A0 R1, R.add_assoc R1 A0, ← R.add_assoc A0 (R.neg A0), R.add_neg, R.zero_add]
  rw [hcancel] at h123
  -- Finally prove `den^{2p} num^{2(p-a)} (qw S) < pw Cnet num^{2p}` from `hIneq`!
  have hfinal_lt : den ^ (2 * p) * num ^ (2 * (p - a)) * (qw * S) < pw * Cnet * num ^ (2 * p) := by
    have hadd_eq :
        pw * Cnet * num ^ (2 * p) + pw * (S * den ^ (2 * (p - a))) * num ^ (2 * p) =
        pw * qw * num ^ (2 * (p - a)) * num ^ (2 * p) := by
      rw [← Nat.add_mul, ← Nat.mul_add, hCnet_eq, ← Nat.mul_assoc pw qw]
    have hden_add :
        den ^ (2 * p) * num ^ (2 * (p - a)) * (qw * S) + pw * (S * den ^ (2 * (p - a))) * num ^ (2 * p) =
        num ^ (2 * (p - a)) * (pw * qw) * ((den ^ p + num ^ a * den ^ (p - a)) * (den ^ p + num ^ a * den ^ (p - a))) := by
      have h2p_n : num ^ (2 * p) = num ^ (2 * (p - a)) * (qw * qw) := by
        dsimp only [qw]
        have h1 : 2 * p = 2 * (p - a) + (a + a) := by
          rw [← Nat.two_mul, ← Nat.mul_add, Nat.sub_add_cancel hap]
        rw [h1, Nat.pow_add, Nat.pow_add]
      have h2p_d : den ^ (2 * p) = den ^ (2 * (p - a)) * (pw * pw) := by
        dsimp only [pw]
        have h1 : 2 * p = 2 * (p - a) + (a + a) := by
          rw [← Nat.two_mul, ← Nat.mul_add, Nat.sub_add_cancel hap]
        rw [h1, Nat.pow_add, Nat.pow_add]
      have h2pa_d : den ^ (2 * (p - a)) = den ^ (p - a) * den ^ (p - a) := by rw [Nat.two_mul, Nat.pow_add]
      have hS_sq : den ^ (2 * (p - a)) * (S * S) =
          (den ^ p + num ^ a * den ^ (p - a)) * (den ^ p + num ^ a * den ^ (p - a)) := by
        have h1 : den ^ (p - a) * S = den ^ p + num ^ a * den ^ (p - a) := by
          dsimp only [S, pw, qw]
          rw [Nat.mul_add, ← Nat.pow_add, Nat.sub_add_cancel hap, Nat.mul_comm (den ^ (p - a)) (num ^ a)]
        rw [h2pa_d, ← h1]
        calc den ^ (p - a) * den ^ (p - a) * (S * S)
            = den ^ (p - a) * (S * (den ^ (p - a) * S)) := by
              rw [Nat.mul_assoc (den ^ (p - a)), Nat.mul_left_comm (den ^ (p - a)) S S]
          _ = den ^ (p - a) * S * (den ^ (p - a) * S) := by rw [← Nat.mul_assoc]
      rw [h2p_n, h2p_d]
      have ht1 : den ^ (2 * (p - a)) * (pw * pw) * num ^ (2 * (p - a)) * (qw * S) =
          num ^ (2 * (p - a)) * (pw * qw) * (den ^ (2 * (p - a)) * (S * pw)) := by
        calc den ^ (2 * (p - a)) * (pw * pw) * num ^ (2 * (p - a)) * (qw * S)
            = num ^ (2 * (p - a)) * (den ^ (2 * (p - a)) * (pw * pw * (qw * S))) := by
              rw [Nat.mul_comm (den ^ (2 * (p - a)) * (pw * pw)) (num ^ (2 * (p - a))),
                  Nat.mul_assoc (num ^ (2 * (p - a))), Nat.mul_assoc (den ^ (2 * (p - a)))]
          _ = num ^ (2 * (p - a)) * (pw * qw * (den ^ (2 * (p - a)) * (S * pw))) := by
              apply congrArg (num ^ (2 * (p - a)) * ·)
              rw [Nat.mul_assoc pw pw (qw * S), Nat.mul_comm pw (qw * S), Nat.mul_comm qw S,
                  Nat.mul_assoc S qw pw, Nat.mul_left_comm S qw pw,
                  ← Nat.mul_assoc pw qw (S * pw), Nat.mul_left_comm (den ^ (2 * (p - a))) (pw * qw)]
          _ = num ^ (2 * (p - a)) * (pw * qw) * (den ^ (2 * (p - a)) * (S * pw)) := by
              rw [← Nat.mul_assoc]
      have ht2 : pw * (S * den ^ (2 * (p - a))) * (num ^ (2 * (p - a)) * (qw * qw)) =
          num ^ (2 * (p - a)) * (pw * qw) * (den ^ (2 * (p - a)) * (S * qw)) := by
        calc pw * (S * den ^ (2 * (p - a))) * (num ^ (2 * (p - a)) * (qw * qw))
            = num ^ (2 * (p - a)) * (pw * (S * den ^ (2 * (p - a)) * (qw * qw))) := by
              rw [Nat.mul_comm (pw * (S * den ^ (2 * (p - a)))) (num ^ (2 * (p - a)) * (qw * qw)),
                  Nat.mul_assoc (num ^ (2 * (p - a))) (qw * qw),
                  Nat.mul_comm (qw * qw) (pw * (S * den ^ (2 * (p - a)))),
                  Nat.mul_assoc pw (S * den ^ (2 * (p - a))) (qw * qw)]
          _ = num ^ (2 * (p - a)) * (pw * qw * (den ^ (2 * (p - a)) * (S * qw))) := by
              apply congrArg (num ^ (2 * (p - a)) * ·)
              rw [Nat.mul_comm S (den ^ (2 * (p - a))), Nat.mul_assoc (den ^ (2 * (p - a))) S (qw * qw),
                  Nat.mul_left_comm S qw qw, Nat.mul_left_comm (den ^ (2 * (p - a))) qw (S * qw),
                  ← Nat.mul_assoc pw qw]
          _ = num ^ (2 * (p - a)) * (pw * qw) * (den ^ (2 * (p - a)) * (S * qw)) := by
              rw [← Nat.mul_assoc]
      rw [ht1, ht2, ← Nat.mul_add, ← Nat.mul_add, ← Nat.mul_add, hS_sq]
    have hlt_sq : (den ^ p + num ^ a * den ^ (p - a)) * (den ^ p + num ^ a * den ^ (p - a)) < num ^ (2 * p) := by
      have h2p : num ^ (2 * p) = num ^ p * num ^ p := by rw [Nat.two_mul, Nat.pow_add]
      rw [h2p]; exact Nat.mul_lt_mul_of_lt_of_lt hIneq hIneq
    have hpos : 0 < num ^ (2 * (p - a)) * (pw * qw) :=
      Nat.mul_pos (Nat.pow_pos hnum) (Nat.mul_pos (Nat.pow_pos hden) (Nat.pow_pos hnum))
    have hlt_added :
        den ^ (2 * p) * num ^ (2 * (p - a)) * (qw * S) + pw * (S * den ^ (2 * (p - a))) * num ^ (2 * p) <
        pw * Cnet * num ^ (2 * p) + pw * (S * den ^ (2 * (p - a))) * num ^ (2 * p) := by
      rw [hden_add, hadd_eq]
      have hcomm : pw * qw * num ^ (2 * (p - a)) * num ^ (2 * p) =
          num ^ (2 * (p - a)) * (pw * qw) * num ^ (2 * p) := by
        rw [Nat.mul_comm (pw * qw) (num ^ (2 * (p - a)))]
      rw [hcomm]
      exact Nat.mul_lt_mul_of_pos_left hlt_sq hpos
    exact Nat.lt_of_add_lt_add_right hlt_added
  exact rNat_lt_contradiction R hNeg1 hfinal_lt h123

/-- info: 'BalancedTrinomialPhaseTransition.bal_trinomial_root_upper_bound' depends on axioms: [propext] -/
#guard_msgs in #print axioms bal_trinomial_root_upper_bound

/-- **THEOREM 1.8 (Crown-Jewel Ring `t²⁵¹ - t⁹⁶ - 1` Certified Root Annulus & Codifferent Floor):**
    Over EVERY totally-ordered `OrderedSqRing K` with `-1 ∉ R.P` (zero floats, zero real analysis!),
    EVERY root `λ ∈ R[i]` of `t²⁵¹ - t⁹⁶ - 1 = 0` satisfies simultaneously:
    1. **Sharp Root Annulus:** `995/1000 < |λ| < 1004/1000`, AND
    2. **Unconditional Codifferent Lower Bound:** `9216 ≤ N(λ · F'_{251, 96}(λ))` (`|λ F'(λ)| ≥ 96`,
       eliminating NTRU Prime's `Θ(p / ln p)` collapse at `λ ≈ -1`)! -/
theorem crown251_root_annulus_and_codifferent_bounds {K : Type} (R : OrderedSqRing K)
    (hNeg1 : ¬ R.P (R.neg R.one))
    (hTotal : ∀ x : K, R.P x ∨ R.P (R.neg x))
    (lam : K × K) (hRoot : cPowR R lam 251 = R.cAdd (cPowR R lam 96) R.cOne) :
    (¬ R.P (R.sub (rNat R (995 * 995)) (R.mul (rNat R (1000 * 1000)) (R.cNorm lam)))) ∧
    (¬ R.P (R.sub (R.mul (rNat R (1000 * 1000)) (R.cNorm lam)) (rNat R (1004 * 1004)))) ∧
    R.P (R.sub (R.cNorm (trinomLamDeriv R 251 96 lam)) (rNat R (96 * 96))) := by
  have hlo : 995 ^ 251 + 995 ^ 96 * 1000 ^ (251 - 96) < 1000 ^ 251 := by
    rw [← binPow_eq_pow 995 9 251 (by decide), ← binPow_eq_pow 995 9 96 (by decide),
        ← binPow_eq_pow 1000 9 (251 - 96) (by decide), ← binPow_eq_pow 1000 9 251 (by decide)]
    decide
  have hhi : 1000 ^ 251 + 1004 ^ 96 * 1000 ^ (251 - 96) < 1004 ^ 251 := by
    rw [← binPow_eq_pow 1000 9 251 (by decide), ← binPow_eq_pow 1004 9 96 (by decide),
        ← binPow_eq_pow 1000 9 (251 - 96) (by decide), ← binPow_eq_pow 1004 9 251 (by decide)]
    decide
  exact ⟨bal_trinomial_root_lower_bound 251 96 995 1000 (by decide) (by decide) (by decide) hlo R hNeg1 lam hRoot,
         bal_trinomial_root_upper_bound 251 96 1004 1000 (by decide) (by decide) (by decide) hhi R hNeg1 lam hRoot,
         trinomial_codifferent_universal_lower_bound R hTotal (by decide) lam hRoot⟩

/-- info: 'BalancedTrinomialPhaseTransition.crown251_root_annulus_and_codifferent_bounds' depends on axioms: [propext] -/
#guard_msgs in #print axioms crown251_root_annulus_and_codifferent_bounds

/-! ============================================================================
## PART II — UNIVERSAL BALANCED-TRINOMIAL RING ARITHMETIC & EXACT `E₁ = C_{1,∞} = 3`
##           EXPANSION (`R_{p,a} = ℤ[t]/(t^p - t^a - 1)` FOR ALL `2 ≤ a`, `2a < p`)
============================================================================ -/

private theorem int_add4_b (a b c d : Int) : (a + b) + (c + d) = (a + c) + (b + d) := by
  rw [Int.add_assoc a b (c + d), ← Int.add_assoc b c d, Int.add_comm b c,
      Int.add_assoc c b d, ← Int.add_assoc a c (b + d)]

private theorem zSum_congr_b : ∀ (n : Nat) (f g : Nat → Int),
    (∀ i, i < n → f i = g i) → zSum n f = zSum n g
  | 0, _, _, _ => rfl
  | n + 1, f, g, h => by
    dsimp only [zSum]
    rw [zSum_congr_b n f g (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n)]

private theorem zSum_add_b : ∀ (n : Nat) (f g : Nat → Int),
    zSum n (fun i => f i + g i) = zSum n f + zSum n g
  | 0, _, _ => rfl
  | n + 1, f, g => by dsimp only [zSum]; rw [zSum_add_b n f g, int_add4_b]

private theorem zSum_sub_b : ∀ (n : Nat) (f g : Nat → Int),
    zSum n (fun i => f i - g i) = zSum n f - zSum n g
  | 0, _, _ => rfl
  | n + 1, f, g => by
    dsimp only [zSum]
    rw [zSum_sub_b n f g, Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.sub_eq_add_neg,
        Int.neg_add, int_add4_b]

private theorem zSum_scale_left_b (c : Int) : ∀ (n : Nat) (f : Nat → Int),
    zSum n (fun i => c * f i) = c * zSum n f
  | 0, _ => (Int.mul_zero c).symm
  | n + 1, f => by dsimp only [zSum]; rw [zSum_scale_left_b c n f, Int.mul_add]

private theorem zSum_zero_b : ∀ (n : Nat) (f : Nat → Int),
    (∀ i, i < n → f i = 0) → zSum n f = 0
  | 0, _, _ => rfl
  | n + 1, f, h => by
    dsimp only [zSum]
    rw [zSum_zero_b n f (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n), Int.add_zero]

private theorem zSum_single_b : ∀ (n idx : Nat), idx < n → ∀ (f : Nat → Int),
    (∀ i, i < n → i ≠ idx → f i = 0) → zSum n f = f idx
  | 0, _, h, _, _ => by cases h
  | n + 1, idx, hlt, f, hz => by
    dsimp only [zSum]
    cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hlt) with
    | inl hlt' =>
      rw [hz n (Nat.lt_succ_self n) (Nat.ne_of_gt hlt'), Int.add_zero]
      exact zSum_single_b n idx hlt' f (fun i hi hne => hz i (Nat.lt_succ_of_lt hi) hne)
    | inr heq =>
      rw [zSum_zero_b n f (fun i hi => hz i (Nat.lt_succ_of_lt hi) (by rw [heq]; exact Nat.ne_of_lt hi)),
          Int.zero_add, heq]

private theorem zSum_swap_b : ∀ (m n : Nat) (f : Nat → Nat → Int),
    zSum m (fun i => zSum n (fun j => f i j)) = zSum n (fun j => zSum m (fun i => f i j))
  | 0, n, f => (zSum_zero_b n _ (fun _ _ => rfl)).symm
  | m + 1, n, f => by dsimp only [zSum]; rw [zSum_swap_b m n f, ← zSum_add_b]

private theorem zSum_natAbs_le_b : ∀ (n : Nat) (f : Nat → Int),
    (zSum n f).natAbs ≤ nSum n (fun i => (f i).natAbs)
  | 0, _ => Nat.le_refl 0
  | n + 1, f => by
    dsimp only [zSum, nSum]
    exact Nat.le_trans (Int.natAbs_add_le _ _) (Nat.add_le_add_right (zSum_natAbs_le_b n f) _)

private theorem nSum_le_congr_b : ∀ (n : Nat) (f g : Nat → Nat),
    (∀ i, i < n → f i ≤ g i) → nSum n f ≤ nSum n g
  | 0, _, _, _ => Nat.le_refl 0
  | n + 1, f, g, h => by
    dsimp only [nSum]
    exact Nat.add_le_add (nSum_le_congr_b n f g (fun i hi => h i (Nat.lt_succ_of_lt hi))) (h n (Nat.lt_succ_self n))

private theorem nSum_add_b : ∀ (n : Nat) (f g : Nat → Nat),
    nSum n (fun i => f i + g i) = nSum n f + nSum n g
  | 0, _, _ => rfl
  | n + 1, f, g => by
    dsimp only [nSum]
    rw [nSum_add_b n f g, Nat.add_assoc, Nat.add_assoc]
    apply congrArg (nSum n f + ·)
    rw [← Nat.add_assoc (nSum n g), Nat.add_comm (nSum n g) (f n), Nat.add_assoc]

private theorem nSum_const_b (c : Nat) : ∀ n : Nat, nSum n (fun _ => c) = n * c
  | 0 => by rw [Nat.zero_mul]; rfl
  | n + 1 => by dsimp only [nSum]; rw [nSum_const_b c n, Nat.succ_mul]

private theorem nSum_mul_right_b (c : Nat) : ∀ (n : Nat) (f : Nat → Nat),
    nSum n (fun i => f i * c) = nSum n f * c
  | 0, _ => (Nat.zero_mul c).symm
  | n + 1, f => by dsimp only [nSum]; rw [nSum_mul_right_b c n f, Nat.add_mul]

private theorem nSum_mul_left_b (c : Nat) : ∀ (n : Nat) (f : Nat → Nat),
    nSum n (fun i => c * f i) = c * nSum n f
  | 0, _ => (Nat.mul_zero c).symm
  | n + 1, f => by dsimp only [nSum]; rw [nSum_mul_left_b c n f, Nat.mul_add]

private theorem nSum_swap_b : ∀ (m n : Nat) (f : Nat → Nat → Nat),
    nSum m (fun i => nSum n (fun j => f i j)) = nSum n (fun j => nSum m (fun i => f i j))
  | 0, n, f => by
    have hz : ∀ (k : Nat) (g : Nat → Nat), (∀ j, j < k → g j = 0) → nSum k g = 0 := by
      intro k; induction k with
      | zero => intro _ _; rfl
      | succ k' ih => intro g hg; dsimp only [nSum]; rw [ih g (fun j hj => hg j (Nat.lt_succ_of_lt hj)), hg k' (Nat.lt_succ_self k')]
    exact (hz n _ (fun _ _ => rfl)).symm
  | m + 1, n, f => by dsimp only [nSum]; rw [nSum_swap_b m n f, ← nSum_add_b]

private theorem zModEq_refl_b (m : Nat) (a : Int) : zModEq m a a := ⟨0, by rw [Int.sub_self, Int.mul_zero]⟩

private theorem zModEq_symm_b {m : Nat} {a b : Int} (h : zModEq m a b) : zModEq m b a := by
  obtain ⟨k, hk⟩ := h; exact ⟨-k, by rw [Int.mul_neg, ← hk, Int.neg_sub]⟩

private theorem zModEq_trans_b {m : Nat} {a b c : Int} (h1 : zModEq m a b) (h2 : zModEq m b c) :
    zModEq m a c := by
  obtain ⟨k1, hk1⟩ := h1; obtain ⟨k2, hk2⟩ := h2
  refine ⟨k1 + k2, ?_⟩
  rw [Int.mul_add, ← hk1, ← hk2, Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.sub_eq_add_neg,
      Int.add_assoc a (-b), ← Int.add_assoc (-b) b (-c), Int.add_left_neg, Int.zero_add]

private theorem zModEq_add_b {m : Nat} {a1 a2 b1 b2 : Int}
    (h1 : zModEq m a1 a2) (h2 : zModEq m b1 b2) : zModEq m (a1 + b1) (a2 + b2) := by
  obtain ⟨k1, hk1⟩ := h1; obtain ⟨k2, hk2⟩ := h2
  refine ⟨k1 + k2, ?_⟩
  rw [Int.mul_add, ← hk1, ← hk2, Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.sub_eq_add_neg,
      Int.neg_add, int_add4_b]

private theorem zModEq_sub_b {m : Nat} {a1 a2 b1 b2 : Int}
    (h1 : zModEq m a1 a2) (h2 : zModEq m b1 b2) : zModEq m (a1 - b1) (a2 - b2) := by
  obtain ⟨k1, hk1⟩ := h1; obtain ⟨k2, hk2⟩ := h2
  refine ⟨k1 - k2, ?_⟩
  rw [Int.mul_sub, ← hk1, ← hk2,
      Int.sub_eq_add_neg (a := a1 - b1), Int.sub_eq_add_neg (a := a1) (b := b1),
      Int.sub_eq_add_neg (a := a2) (b := b2),
      Int.sub_eq_add_neg (a := a1 - a2), Int.sub_eq_add_neg (a := a1) (b := a2),
      Int.sub_eq_add_neg (a := b1) (b := b2),
      Int.neg_add, Int.neg_neg, Int.neg_add, Int.neg_neg]
  exact int_add4_b a1 (-b1) (-a2) b2

private theorem zModEq_mul_left_b {m : Nat} (c : Int) {a b : Int} (h : zModEq m a b) :
    zModEq m (c * a) (c * b) := by
  obtain ⟨k, hk⟩ := h
  refine ⟨c * k, ?_⟩
  rw [← Int.mul_sub, hk, ← Int.mul_assoc, Int.mul_comm c (Int.ofNat m), Int.mul_assoc]

private theorem zModEq_mul_b {m : Nat} {a1 a2 b1 b2 : Int}
    (h1 : zModEq m a1 a2) (h2 : zModEq m b1 b2) : zModEq m (a1 * b1) (a2 * b2) := by
  have hL := zModEq_mul_left_b a1 h2
  have hR : zModEq m (a1 * b2) (a2 * b2) := by
    rw [Int.mul_comm a1 b2, Int.mul_comm a2 b2]; exact zModEq_mul_left_b b2 h1
  exact zModEq_trans_b hL hR

private theorem zModEq_zSum_b {m : Nat} : ∀ (n : Nat) (f g : Nat → Int),
    (∀ i, i < n → zModEq m (f i) (g i)) → zModEq m (zSum n f) (zSum n g)
  | 0, _, _, _ => zModEq_refl_b m 0
  | n + 1, f, g, h =>
    zModEq_add_b (zModEq_zSum_b n f g (fun i hi => h i (Nat.lt_succ_of_lt hi))) (h n (Nat.lt_succ_self n))

private theorem centerMod_zModEq_b (q : Nat) (x : Int) : zModEq q (centerMod q x) x := by
  have hemd : x % Int.ofNat q - x = -(Int.ofNat q * (x / Int.ofNat q)) := by
    have hdm : Int.ofNat q * (x / Int.ofNat q) + x % Int.ofNat q = x := Int.mul_ediv_add_emod x (Int.ofNat q)
    have h1 : x % Int.ofNat q = x - Int.ofNat q * (x / Int.ofNat q) := by
      have h := congrArg (fun t => t - Int.ofNat q * (x / Int.ofNat q)) hdm
      rw [Int.add_comm (Int.ofNat q * (x / Int.ofNat q)), Int.add_sub_cancel] at h; exact h
    rw [h1, Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.add_comm x, Int.add_assoc,
        Int.add_right_neg, Int.add_zero]
  unfold centerMod; dsimp only
  by_cases hle : x % Int.ofNat q ≤ Int.ofNat (q / 2)
  · rw [ite_pos_b hle]
    exact ⟨-(x / Int.ofNat q), by rw [Int.mul_neg, hemd]⟩
  · rw [ite_neg_b hle]
    refine ⟨-(x / Int.ofNat q) - 1, ?_⟩
    rw [Int.mul_sub, Int.mul_neg, Int.mul_one, ← hemd,
        Int.sub_eq_add_neg (a := x % Int.ofNat q - Int.ofNat q),
        Int.sub_eq_add_neg (a := x % Int.ofNat q) (b := Int.ofNat q),
        Int.sub_eq_add_neg (a := x % Int.ofNat q - x),
        Int.sub_eq_add_neg (a := x % Int.ofNat q) (b := x),
        Int.add_assoc, Int.add_comm (-Int.ofNat q) (-x), ← Int.add_assoc]

/-- Exact 2-fold balanced-trinomial reduction of a degree `< 2p - 1` polynomial `c` modulo `t^p - t^a - 1`
    for all `2 ≤ a`, `2a < p`. Every coefficient `k < p` receives at most 4 terms from `c`
    and every individual monomial `t^m` (`m < 2p - 1`) spreads to at most 3 output coordinates. -/
def balFold (p a : Nat) (c : Nat → Int) (k : Nat) : Int :=
  c k + c (p + k) +
    if k < a then c (2 * p - a + k)
    else c (p + k - a) + (if k < 2 * a then c (2 * p - 2 * a + k) else 0)

/-- Exact multiplication in `R_{p,a} = ℤ[t]/(t^p - t^a - 1)` for all `2 ≤ a`, `2a < p`. -/
def balMul (p a : Nat) (u v : Nat → Int) : Nat → Int :=
  balFold p a (polyConv p u v)

/-- Multiplication by `t` in `R_{p,a} = ℤ[t]/(t^p - t^a - 1)` (`t^p = t^a + 1`). -/
def balShift (p a : Nat) (u : Nat → Int) (k : Nat) : Int :=
  if k = 0 then u (p - 1) else if k = a then u (a - 1) + u (p - 1) else u (k - 1)

/-- Iterated multiplication by `t`: `t^n · u` in `R_{p,a}`. -/
def balShiftIter (p a : Nat) : Nat → (Nat → Int) → (Nat → Int)
  | 0, u => u
  | n + 1, u => balShift p a (balShiftIter p a n u)

private theorem polyConv_congr_b (p : Nat) {u1 u2 v1 v2 : Nat → Int}
    (hu : ∀ i, i < p → u1 i = u2 i) (hv : ∀ j, j < p → v1 j = v2 j) (m : Nat) :
    polyConv p u1 v1 m = polyConv p u2 v2 m := by
  dsimp only [polyConv]
  refine zSum_congr_b p _ _ (fun i hi => ?_)
  by_cases hc : i ≤ m ∧ m - i < p
  · rw [ite_pos_b hc, ite_pos_b hc, hu i hi, hv (m - i) hc.2]
  · rw [ite_neg_b hc, ite_neg_b hc]

private theorem polyConv_comm_b (p : Nat) (u v : Nat → Int) (m : Nat) :
    polyConv p u v m = polyConv p v u m := by
  dsimp only [polyConv]
  have hexp : ∀ (f g : Nat → Int),
      zSum p (fun i => if i ≤ m ∧ m - i < p then f i * g (m - i) else 0) =
      zSum p (fun i => zSum p (fun j => if i + j = m then f i * g j else 0)) := fun f g => by
    refine zSum_congr_b p _ _ (fun i _ => ?_)
    by_cases hc : i ≤ m ∧ m - i < p
    · rw [ite_pos_b hc]
      symm
      rw [zSum_single_b p (m - i) hc.2 _ (fun j _ hne => by
        rw [ite_neg_b (fun heq => hne (by rw [← heq, Nat.add_sub_cancel_left]))])]
      rw [ite_pos_b (Nat.add_sub_of_le hc.1)]
    · rw [ite_neg_b hc]
      symm
      refine zSum_zero_b p _ (fun j hj => ?_)
      rw [ite_neg_b (fun heq => hc ⟨by rw [← heq]; exact Nat.le_add_right i j,
        by rw [← heq, Nat.add_sub_cancel_left]; exact hj⟩)]
  rw [hexp u v, hexp v u, zSum_swap_b]
  refine zSum_congr_b p _ _ (fun j _ => zSum_congr_b p _ _ (fun i _ => ?_))
  rw [Nat.add_comm i j, Int.mul_comm (u i) (v j)]

private theorem polyConv_add_left_b (p : Nat) (u1 u2 v : Nat → Int) (m : Nat) :
    polyConv p (ringAdd u1 u2) v m = polyConv p u1 v m + polyConv p u2 v m := by
  dsimp only [polyConv, ringAdd]
  rw [← zSum_add_b]
  refine zSum_congr_b p _ _ (fun i _ => ?_)
  by_cases hc : i ≤ m ∧ m - i < p
  · rw [ite_pos_b hc, ite_pos_b hc, ite_pos_b hc, Int.add_mul]
  · rw [ite_neg_b hc, ite_neg_b hc, ite_neg_b hc, Int.add_zero]

private theorem polyConv_scale_left_b (p : Nat) (c : Int) (u v : Nat → Int) (m : Nat) :
    polyConv p (ringScale c u) v m = c * polyConv p u v m := by
  dsimp only [polyConv, ringScale]
  rw [← zSum_scale_left_b]
  refine zSum_congr_b p _ _ (fun i _ => ?_)
  by_cases hc : i ≤ m ∧ m - i < p
  · rw [ite_pos_b hc, ite_pos_b hc, Int.mul_assoc]
  · rw [ite_neg_b hc, ite_neg_b hc, Int.mul_zero]

private theorem polyConv_modEq_b {p q : Nat} {u1 u2 v1 v2 : Nat → Int}
    (hu : ringModEq p q u1 u2) (hv : ringModEq p q v1 v2) (m : Nat) :
    zModEq q (polyConv p u1 v1 m) (polyConv p u2 v2 m) := by
  dsimp only [polyConv]
  refine zModEq_zSum_b p _ _ (fun i hi => ?_)
  by_cases hc : i ≤ m ∧ m - i < p
  · rw [ite_pos_b hc, ite_pos_b hc]; exact zModEq_mul_b (hu i hi) (hv (m - i) hc.2)
  · rw [ite_neg_b hc, ite_neg_b hc]; exact zModEq_refl_b q 0

private theorem polyConv_zero_ge_b (p : Nat) (u v : Nat → Int) {m : Nat} (hm : 2 * p - 1 ≤ m) :
    polyConv p u v m = 0 := by
  dsimp only [polyConv]
  refine zSum_zero_b p _ (fun i hi => ?_)
  rw [ite_neg_b (fun hc => by
    have h1 : i + 1 ≤ p := hi
    have h2 : (m - i) + 1 ≤ p := hc.2
    have h3 : m + 2 ≤ 2 * p := by
      have h := Nat.add_le_add h1 h2
      rw [Nat.add_assoc i 1 (m - i + 1), Nat.add_comm 1 (m - i + 1),
          Nat.add_assoc (m - i) 1 1, ← Nat.add_assoc i (m - i) 2,
          Nat.add_sub_of_le hc.1, ← Nat.two_mul] at h
      exact h
    have h4 : 2 * p - 1 + 2 ≤ 2 * p := Nat.le_trans (Nat.add_le_add_right hm 2) h3
    have hpos : 1 ≤ 2 * p := Nat.le_trans (by decide : 1 ≤ 2) (Nat.le_trans (Nat.le_add_left 2 m) h3)
    have h5 : 2 * p + 1 ≤ 2 * p := by
      rw [show 2 * p - 1 + 2 = (2 * p - 1 + 1) + 1 from rfl, Nat.sub_add_cancel hpos] at h4; exact h4
    exact Nat.not_succ_le_self (2 * p) h5)]

private theorem int_add3_b (a1 a2 b1 b2 c1 c2 : Int) :
    ((a1 + a2) + (b1 + b2)) + (c1 + c2) = ((a1 + b1) + c1) + ((a2 + b2) + c2) := by
  rw [int_add4_b a1 a2 b1 b2, int_add4_b (a1 + b1) (a2 + b2) c1 c2]

private theorem balFold_add_b (p a : Nat) (c1 c2 : Nat → Int) (k : Nat) :
    balFold p a (fun m => c1 m + c2 m) k = balFold p a c1 k + balFold p a c2 k := by
  dsimp only [balFold]
  by_cases h1 : k < a
  · rw [ite_pos_b h1, ite_pos_b h1, ite_pos_b h1]; exact int_add3_b _ _ _ _ _ _
  · rw [ite_neg_b h1, ite_neg_b h1, ite_neg_b h1]
    by_cases h2 : k < 2 * a
    · rw [ite_pos_b h2, ite_pos_b h2, ite_pos_b h2, int_add4_b (c1 (p + k - a)), int_add3_b]
    · rw [ite_neg_b h2, ite_neg_b h2, ite_neg_b h2, Int.add_zero, Int.add_zero, Int.add_zero]
      exact int_add3_b _ _ _ _ _ _

private theorem balFold_scale_b (p a : Nat) (s : Int) (c : Nat → Int) (k : Nat) :
    balFold p a (fun m => s * c m) k = s * balFold p a c k := by
  dsimp only [balFold]
  by_cases h1 : k < a
  · rw [ite_pos_b h1, ite_pos_b h1, Int.mul_add, Int.mul_add]
  · rw [ite_neg_b h1, ite_neg_b h1]
    by_cases h2 : k < 2 * a
    · rw [ite_pos_b h2, ite_pos_b h2, Int.mul_add, Int.mul_add, Int.mul_add]
    · rw [ite_neg_b h2, ite_neg_b h2, Int.add_zero, Int.add_zero, Int.mul_add, Int.mul_add]

private theorem balFold_congr_b (p a : Nat) {c1 c2 : Nat → Int} (h : ∀ m, c1 m = c2 m) (k : Nat) :
    balFold p a c1 k = balFold p a c2 k := by
  dsimp only [balFold]
  rw [h k, h (p + k)]
  by_cases h1 : k < a
  · rw [ite_pos_b h1, ite_pos_b h1, h (2 * p - a + k)]
  · rw [ite_neg_b h1, ite_neg_b h1, h (p + k - a)]
    by_cases h2 : k < 2 * a
    · rw [ite_pos_b h2, ite_pos_b h2, h (2 * p - 2 * a + k)]
    · rw [ite_neg_b h2, ite_neg_b h2]

private theorem balFold_zSum_b (p a : Nat) : ∀ (n : Nat) (f : Nat → Nat → Int) (k : Nat),
    balFold p a (fun m => zSum n (fun i => f i m)) k = zSum n (fun i => balFold p a (f i) k)
  | 0, _, k => by
    dsimp only [balFold, zSum]
    by_cases h1 : k < a
    · rw [ite_pos_b h1]; rfl
    · rw [ite_neg_b h1]
      by_cases h2 : k < 2 * a
      · rw [ite_pos_b h2]; rfl
      · rw [ite_neg_b h2]; rfl
  | n + 1, f, k => by
    change balFold p a (fun m => zSum n (fun i => f i m) + f n m) k =
           zSum n (fun i => balFold p a (f i) k) + balFold p a (f n) k
    rw [balFold_add_b, balFold_zSum_b p a n f k]

theorem balMul_congr (p a : Nat) {u1 u2 v1 v2 : Nat → Int}
    (hu : ∀ i, i < p → u1 i = u2 i) (hv : ∀ j, j < p → v1 j = v2 j) (k : Nat) :
    balMul p a u1 v1 k = balMul p a u2 v2 k :=
  balFold_congr_b p a (polyConv_congr_b p hu hv) k

/-- info: 'BalancedTrinomialPhaseTransition.balMul_congr' does not depend on any axioms -/
#guard_msgs in #print axioms balMul_congr

theorem balMul_comm (p a : Nat) (u v : Nat → Int) (k : Nat) :
    balMul p a u v k = balMul p a v u k :=
  balFold_congr_b p a (polyConv_comm_b p u v) k

/-- info: 'BalancedTrinomialPhaseTransition.balMul_comm' depends on axioms: [propext] -/
#guard_msgs in #print axioms balMul_comm

theorem balMul_add_left (p a : Nat) (u1 u2 v : Nat → Int) (k : Nat) :
    balMul p a (ringAdd u1 u2) v k = balMul p a u1 v k + balMul p a u2 v k := by
  unfold balMul
  rw [balFold_congr_b p a (polyConv_add_left_b p u1 u2 v) k, balFold_add_b]

/-- info: 'BalancedTrinomialPhaseTransition.balMul_add_left' depends on axioms: [propext] -/
#guard_msgs in #print axioms balMul_add_left

theorem balMul_add_right (p a : Nat) (u v1 v2 : Nat → Int) (k : Nat) :
    balMul p a u (ringAdd v1 v2) k = balMul p a u v1 k + balMul p a u v2 k := by
  rw [balMul_comm, balMul_add_left, balMul_comm p a v1 u, balMul_comm p a v2 u]

/-- info: 'BalancedTrinomialPhaseTransition.balMul_add_right' depends on axioms: [propext] -/
#guard_msgs in #print axioms balMul_add_right

theorem balMul_scale_left (p a : Nat) (c : Int) (u v : Nat → Int) (k : Nat) :
    balMul p a (ringScale c u) v k = c * balMul p a u v k := by
  unfold balMul
  rw [balFold_congr_b p a (polyConv_scale_left_b p c u v) k, balFold_scale_b]

/-- info: 'BalancedTrinomialPhaseTransition.balMul_scale_left' depends on axioms: [propext] -/
#guard_msgs in #print axioms balMul_scale_left

theorem balMul_scale_right (p a : Nat) (c : Int) (u v : Nat → Int) (k : Nat) :
    balMul p a u (ringScale c v) k = c * balMul p a u v k := by
  rw [balMul_comm, balMul_scale_left, balMul_comm]

/-- info: 'BalancedTrinomialPhaseTransition.balMul_scale_right' depends on axioms: [propext] -/
#guard_msgs in #print axioms balMul_scale_right

theorem balMul_modEq {p a m : Nat} {u1 u2 v1 v2 : Nat → Int}
    (hu : ringModEq p m u1 u2) (hv : ringModEq p m v1 v2) (k : Nat) :
    zModEq m (balMul p a u1 v1 k) (balMul p a u2 v2 k) := by
  unfold balMul balFold
  have h1 := polyConv_modEq_b hu hv k
  have h2 := polyConv_modEq_b hu hv (p + k)
  by_cases ha : k < a
  · rw [ite_pos_b ha, ite_pos_b ha]
    exact zModEq_add_b (zModEq_add_b h1 h2) (polyConv_modEq_b hu hv (2 * p - a + k))
  · rw [ite_neg_b ha, ite_neg_b ha]
    by_cases h2a : k < 2 * a
    · rw [ite_pos_b h2a, ite_pos_b h2a]
      exact zModEq_add_b (zModEq_add_b h1 h2)
        (zModEq_add_b (polyConv_modEq_b hu hv (p + k - a)) (polyConv_modEq_b hu hv (2 * p - 2 * a + k)))
    · rw [ite_neg_b h2a, ite_neg_b h2a, Int.add_zero, Int.add_zero]
      exact zModEq_add_b (zModEq_add_b h1 h2) (polyConv_modEq_b hu hv (p + k - a))

/-- info: 'BalancedTrinomialPhaseTransition.balMul_modEq' depends on axioms: [propext] -/
#guard_msgs in #print axioms balMul_modEq

private theorem balMul_zSum_left_b (p a : Nat) : ∀ (n : Nat) (f : Nat → Nat → Int) (v : Nat → Int) (k : Nat),
    balMul p a (fun i => zSum n (fun j => f j i)) v k = zSum n (fun j => balMul p a (f j) v k)
  | 0, _, v, k => by
    have h0 : ∀ m, polyConv p (fun _ => 0) v m = 0 := fun m => by
      dsimp only [polyConv]
      refine zSum_zero_b p _ (fun i _ => ?_)
      by_cases hc : i ≤ m ∧ m - i < p
      · rw [ite_pos_b hc, Int.zero_mul]
      · rw [ite_neg_b hc]
    change balFold p a (polyConv p (fun _ => 0) v) k = 0
    rw [balFold_congr_b p a h0 k]
    dsimp only [balFold]
    by_cases h1 : k < a
    · rw [ite_pos_b h1]; rfl
    · rw [ite_neg_b h1]
      by_cases h2 : k < 2 * a
      · rw [ite_pos_b h2]; rfl
      · rw [ite_neg_b h2]; rfl
  | n + 1, f, v, k => by
    change balMul p a (ringAdd (fun i => zSum n (fun j => f j i)) (f n)) v k =
           zSum n (fun j => balMul p a (f j) v k) + balMul p a (f n) v k
    rw [balMul_add_left, balMul_zSum_left_b p a n f v k]

theorem balMul_one_left {p a : Nat} (ha2 : 2 ≤ a) (h2ap : 2 * a < p) (u : Nat → Int) {k : Nat} (hk : k < p) :
    balMul p a ringOne u k = u k := by
  have hp0 : 0 < p := Nat.lt_trans (Nat.lt_of_lt_of_le (by decide : 0 < 4) (Nat.mul_le_mul_left 2 ha2)) h2ap
  have hconv : ∀ m, polyConv p ringOne u m = if m < p then u m else 0 := fun m => by
    dsimp only [polyConv, ringOne]
    rw [zSum_single_b p 0 hp0 _ (fun i _ hne => by
      by_cases hc : i ≤ m ∧ m - i < p
      · rw [ite_pos_b hc, ite_neg_b hne, Int.zero_mul]
      · rw [ite_neg_b hc])]
    by_cases hm : m < p
    · rw [ite_pos_b hm, ite_pos_b ⟨Nat.zero_le m, by rw [Nat.sub_zero]; exact hm⟩, ite_pos_b rfl, Int.one_mul, Nat.sub_zero]
    · rw [ite_neg_b hm, ite_neg_b (fun hc => hm (by rw [Nat.sub_zero] at hc; exact hc.2))]
  unfold balMul; rw [balFold_congr_b p a hconv k]
  dsimp only [balFold]
  have hpk : ¬ (p + k < p) := Nat.not_lt_of_ge (Nat.le_add_right p k)
  rw [ite_pos_b hk, ite_neg_b hpk, Int.add_zero]
  have hap : a ≤ p := Nat.le_of_lt (Nat.lt_of_le_of_lt (by rw [Nat.two_mul]; exact Nat.le_add_right a a) h2ap)
  by_cases hka : k < a
  · rw [ite_pos_b hka]
    have hge : p ≤ 2 * p - a + k := by
      have h1 : p ≤ 2 * p - a := by rw [Nat.two_mul]; exact Nat.le_trans (Nat.le_add_right p (p - a)) (by rw [Nat.add_sub_assoc hap p]; exact Nat.le_refl _)
      exact Nat.le_trans h1 (Nat.le_add_right _ k)
    rw [ite_neg_b (Nat.not_lt_of_ge hge), Int.add_zero]
  · rw [ite_neg_b hka]
    have hak : a ≤ k := Nat.le_of_not_lt hka
    have hge1 : p ≤ p + k - a := by rw [Nat.add_sub_assoc hak p]; exact Nat.le_add_right p (k - a)
    rw [ite_neg_b (Nat.not_lt_of_ge hge1), Int.zero_add]
    by_cases hk2a : k < 2 * a
    · rw [ite_pos_b hk2a]
      have hge2 : p ≤ 2 * p - 2 * a + k := by
        have h2a_le : 2 * a ≤ p := Nat.le_of_lt h2ap
        have h1 : p ≤ 2 * p - 2 * a := by
          rw [Nat.two_mul p, Nat.add_sub_assoc h2a_le p]; exact Nat.le_add_right p (p - 2 * a)
        exact Nat.le_trans h1 (Nat.le_add_right _ k)
      rw [ite_neg_b (Nat.not_lt_of_ge hge2), Int.add_zero]
    · rw [ite_neg_b hk2a, Int.add_zero]

/-- info: 'BalancedTrinomialPhaseTransition.balMul_one_left' depends on axioms: [propext] -/
#guard_msgs in #print axioms balMul_one_left

theorem balMul_one_right {p a : Nat} (ha2 : 2 ≤ a) (h2ap : 2 * a < p) (u : Nat → Int) {k : Nat} (hk : k < p) :
    balMul p a u ringOne k = u k := by
  rw [balMul_comm]; exact balMul_one_left ha2 h2ap u hk

/-- info: 'BalancedTrinomialPhaseTransition.balMul_one_right' depends on axioms: [propext] -/
#guard_msgs in #print axioms balMul_one_right

/-! ### Exact Commutation of `balFold` with `balShift` & Associativity of `balMul` -/

private theorem nat_eq_sub_of_add_eq {a b c : Nat} (h : a + b = c) : a = c - b := by
  rw [← h, Nat.add_sub_cancel]

private theorem balFold_shift1 {p a : Nat} (ha2 : 2 ≤ a) (h2ap : 2 * a < p)
    (c : Nat → Int) (hzero : ∀ m, 2 * p - 1 ≤ m → c m = 0) {k : Nat} (hk : k < p) :
    balFold p a (fun m => if m = 0 then 0 else c (m - 1)) k = balShift p a (balFold p a c) k := by
  have ha1 : 1 ≤ a := Nat.le_trans (by decide : 1 ≤ 2) ha2
  have hap : a < p := Nat.lt_of_le_of_lt (by rw [Nat.two_mul]; exact Nat.le_add_right a a) h2ap
  have hp1 : 1 ≤ p := Nat.lt_trans (Nat.lt_of_lt_of_le (by decide : 0 < 2) ha2) hap
  have h2p1 : 1 ≤ 2 * p := Nat.le_trans hp1 (by rw [Nat.two_mul]; exact Nat.le_add_right p p)
  have h2p_sub_a_pos : 1 ≤ 2 * p - a := by
    have : a + 1 ≤ 2 * p := Nat.le_trans hap (by rw [Nat.two_mul]; exact Nat.le_add_right p p)
    exact Nat.le_sub_of_add_le' this
  have h2p_sub_2a_pos : 1 ≤ 2 * p - 2 * a := by
    have : 2 * a + 1 ≤ 2 * p := Nat.le_trans h2ap (by rw [Nat.two_mul]; exact Nat.le_add_right p p)
    exact Nat.le_sub_of_add_le' this
  dsimp only [balFold, balShift]
  by_cases hk0 : k = 0
  · subst hk0
    rw [ite_pos_b rfl, ite_pos_b rfl, Nat.add_zero, ite_neg_b (Nat.ne_of_gt hp1), Int.zero_add]
    have ha0 : 0 < a := Nat.lt_of_lt_of_le (by decide : 0 < 2) ha2
    have hpm1_ge_a : ¬ (p - 1 < a) := Nat.not_lt_of_ge (Nat.le_sub_one_of_lt hap)
    have hpm1_ge_2a : ¬ (p - 1 < 2 * a) := Nat.not_lt_of_ge (Nat.le_sub_one_of_lt h2ap)
    rw [ite_pos_b ha0, ite_neg_b hpm1_ge_a, ite_neg_b hpm1_ge_2a, Int.add_zero]
    have h2pm1 : c (p + (p - 1)) = 0 := hzero _ (by rw [← Nat.add_sub_assoc hp1 p, ← Nat.two_mul]; exact Nat.le_refl _)
    rw [h2pm1, Int.add_zero]
    have h2pa0 : 2 * p - a + 0 ≠ 0 := Nat.ne_of_gt (by rw [Nat.add_zero]; exact h2p_sub_a_pos)
    rw [ite_neg_b h2pa0]
    have heq : 2 * p - a + 0 - 1 = p + (p - 1) - a := by
      rw [Nat.add_zero, ← Nat.add_sub_assoc hp1 p, ← Nat.two_mul, Nat.sub_sub, Nat.sub_sub, Nat.add_comm a 1]
    rw [heq]
  · rw [ite_neg_b hk0, ite_neg_b hk0]
    have hk_pos : 1 ≤ k := Nat.pos_of_ne_zero hk0
    have hpk_ne : p + k ≠ 0 := Nat.ne_of_gt (Nat.lt_of_lt_of_le hp1 (Nat.le_add_right p k))
    have hpk_sub : p + k - 1 = p + (k - 1) := Nat.add_sub_assoc hk_pos p
    rw [ite_neg_b hpk_ne, hpk_sub]
    by_cases hka : k = a
    · rw [hka, ite_pos_b rfl, ite_neg_b (Nat.lt_irrefl a)]
      have ha_lt_2a : a < 2 * a := by
        rw [Nat.two_mul]; exact Nat.lt_add_of_pos_right (Nat.lt_of_lt_of_le (by decide : 0 < 2) ha2)
      rw [ite_pos_b ha_lt_2a]
      have ham1_lt : a - 1 < a := Nat.sub_lt (Nat.lt_of_lt_of_le (by decide : 0 < 2) ha2) (by decide)
      have hpm1_ge_a : ¬ (p - 1 < a) := Nat.not_lt_of_ge (Nat.le_sub_one_of_lt hap)
      have hpm1_ge_2a : ¬ (p - 1 < 2 * a) := Nat.not_lt_of_ge (Nat.le_sub_one_of_lt h2ap)
      rw [ite_pos_b ham1_lt, ite_neg_b hpm1_ge_a, ite_neg_b hpm1_ge_2a, Int.add_zero]
      have h2pm1 : c (p + (p - 1)) = 0 := hzero _ (by rw [← Nat.add_sub_assoc hp1 p, ← Nat.two_mul]; exact Nat.le_refl _)
      rw [h2pm1, Int.add_zero]
      have hpa_ne : p + a - a ≠ 0 := by rw [Nat.add_sub_cancel]; exact Nat.ne_of_gt hp1
      have h2p2a_ne : 2 * p - 2 * a + a ≠ 0 := Nat.ne_of_gt (Nat.lt_of_lt_of_le h2p_sub_2a_pos (Nat.le_add_right _ a))
      rw [ite_neg_b hpa_ne, ite_neg_b h2p2a_ne, Nat.add_sub_cancel]
      have hz2 : c (2 * p - a + (a - 1)) = 0 := hzero _ (by
        have hap2 : a ≤ 2 * p := Nat.le_trans (Nat.le_of_lt hap) (by rw [Nat.two_mul]; exact Nat.le_add_right p p)
        rw [← Nat.add_sub_assoc ha1 (2 * p - a), Nat.sub_add_cancel hap2]; exact Nat.le_refl _)
      have heq_idx : 2 * p - 2 * a + a - 1 = p + (p - 1) - a := by
        have h2a_le : 2 * a ≤ 2 * p := Nat.le_trans (Nat.le_of_lt h2ap) (by rw [Nat.two_mul]; exact Nat.le_add_right p p)
        have h1 : 2 * p - 2 * a + a = 2 * p - a := by
          have : 2 * p - 2 * a + a + a = 2 * p := by
            rw [Nat.add_assoc, ← Nat.two_mul, Nat.sub_add_cancel h2a_le]
          exact nat_eq_sub_of_add_eq this
        rw [h1, ← Nat.add_sub_assoc hp1 p, ← Nat.two_mul, Nat.sub_sub, Nat.sub_sub, Nat.add_comm a 1]
      rw [hz2, Int.add_zero, heq_idx]
    · rw [ite_neg_b hka]
      cases Nat.lt_or_gt_of_ne hka with
      | inl hlt =>
        have hlt1 : k - 1 < a := Nat.lt_of_le_of_lt (Nat.sub_le k 1) hlt
        rw [ite_pos_b hlt, ite_pos_b hlt1]
        have hne : 2 * p - a + k ≠ 0 := Nat.ne_of_gt (Nat.lt_of_lt_of_le h2p_sub_a_pos (Nat.le_add_right _ k))
        rw [ite_neg_b hne, Nat.add_sub_assoc hk_pos (2 * p - a)]
      | inr hgt =>
        have hge_a : ¬ (k < a) := Nat.not_lt_of_ge (Nat.le_of_lt hgt)
        have hkm1_ge_a : ¬ (k - 1 < a) := Nat.not_lt_of_ge (Nat.le_sub_one_of_lt hgt)
        rw [ite_neg_b hge_a, ite_neg_b hkm1_ge_a]
        have hpka_ne : p + k - a ≠ 0 := by
          rw [Nat.add_sub_assoc (Nat.le_of_lt hgt) p]
          exact Nat.ne_of_gt (Nat.lt_of_lt_of_le hp1 (Nat.le_add_right p (k - a)))
        rw [ite_neg_b hpka_ne]
        have heq_pka : p + k - a - 1 = p + (k - 1) - a := by
          rw [Nat.add_sub_assoc (Nat.le_of_lt hgt) p, Nat.add_sub_assoc (Nat.le_sub_one_of_lt hgt) p,
              Nat.add_sub_assoc (Nat.le_sub_of_add_le' hgt) p, Nat.sub_sub, Nat.sub_sub, Nat.add_comm a 1]
        rw [heq_pka]
        by_cases hk2a : k < 2 * a
        · have hkm1_2a : k - 1 < 2 * a := Nat.lt_of_le_of_lt (Nat.sub_le k 1) hk2a
          rw [ite_pos_b hk2a, ite_pos_b hkm1_2a]
          have hne : 2 * p - 2 * a + k ≠ 0 := Nat.ne_of_gt (Nat.lt_of_lt_of_le h2p_sub_2a_pos (Nat.le_add_right _ k))
          rw [ite_neg_b hne, Nat.add_sub_assoc hk_pos (2 * p - 2 * a)]
        · rw [ite_neg_b hk2a]
          cases Nat.eq_or_lt_of_le (Nat.le_of_not_lt hk2a) with
          | inl heq2a =>
            have h2a_pos : 1 ≤ 2 * a := by rw [heq2a]; exact hk_pos
            have hkm1_2a : k - 1 < 2 * a := by
              rw [← heq2a]; exact Nat.sub_lt (Nat.lt_of_lt_of_le (by decide : 0 < 1) h2a_pos) (by decide)
            rw [ite_pos_b hkm1_2a]
            have hzero_term : c (2 * p - 2 * a + (k - 1)) = 0 := hzero _ (by
              rw [← heq2a, ← Nat.add_sub_assoc h2a_pos (2 * p - 2 * a),
                  Nat.sub_add_cancel (Nat.le_trans (Nat.le_of_lt h2ap) (by rw [Nat.two_mul]; exact Nat.le_add_right p p))]
              exact Nat.le_refl _)
            rw [hzero_term]
          | inr hgt2a =>
            have hkm1_ge_2a : ¬ (k - 1 < 2 * a) := Nat.not_lt_of_ge (Nat.le_sub_one_of_lt hgt2a)
            rw [ite_neg_b hkm1_ge_2a]

private theorem balFold_annih_b {p a : Nat} (h2ap : 2 * a < p)
    {i k : Nat} (hi : i < p) (hk : k < p) :
    balFold p a (fun m => (if m = i then (1 : Int) else 0) + (if m = i + a then 1 else 0) - (if m = i + p then 1 else 0)) k = 0 := by
  have hap : a < p := Nat.lt_of_le_of_lt (by rw [Nat.two_mul]; exact Nat.le_add_right a a) h2ap
  have h1 : k ≠ i + p := Nat.ne_of_lt (Nat.lt_of_lt_of_le hk (Nat.le_add_left p i))
  have h2 : p + k ≠ i := Nat.ne_of_gt (Nat.lt_of_lt_of_le hi (Nat.le_add_right p k))
  have h3 : (p + k = i + p) ↔ (k = i) := ⟨fun h => Nat.add_left_cancel (by rw [Nat.add_comm i p] at h; exact h),
    fun h => by rw [h, Nat.add_comm]⟩
  dsimp only [balFold]
  rw [ite_neg_b h1, Int.sub_zero, ite_neg_b h2, Int.zero_add]
  by_cases hka : k < a
  · rw [ite_pos_b hka]
    have h4 : k ≠ i + a := Nat.ne_of_lt (Nat.lt_of_lt_of_le hka (Nat.le_add_left a i))
    have h5 : 2 * p - a + k ≠ i := by
      have hge : p ≤ 2 * p - a + k := by
        have : p ≤ 2 * p - a := by
          rw [Nat.two_mul, Nat.add_sub_assoc (Nat.le_of_lt hap) p]; exact Nat.le_add_right p (p - a)
        exact Nat.le_trans this (Nat.le_add_right _ k)
      exact Nat.ne_of_gt (Nat.lt_of_lt_of_le hi hge)
    have h6 : 2 * p - a + k ≠ i + a := by
      have hge : p + a ≤ 2 * p - a + k := by
        have h1' : p + a ≤ 2 * p - a := by
          have : p + 2 * a ≤ 2 * p := by rw [Nat.two_mul p]; exact Nat.add_le_add_left (Nat.le_of_lt h2ap) p
          exact Nat.le_sub_of_add_le (by rw [Nat.add_assoc p a a, ← Nat.two_mul a]; exact this)
        exact Nat.le_trans h1' (Nat.le_add_right _ k)
      exact Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.add_lt_add_right hi a) hge)
    have h7 : (2 * p - a + k = i + p) ↔ (p + k = i + a) := by
      have hap2 : a ≤ 2 * p := Nat.le_trans (Nat.le_of_lt hap) (by rw [Nat.two_mul]; exact Nat.le_add_right p p)
      constructor
      · intro heq
        have hadd := congrArg (· + a) heq
        rw [Nat.add_right_comm, Nat.sub_add_cancel hap2, Nat.two_mul, Nat.add_assoc p p k,
            Nat.add_assoc i p a, Nat.add_comm p a, ← Nat.add_assoc i a p, Nat.add_comm (i + a) p] at hadd
        exact Nat.add_left_cancel hadd
      · intro heq
        have hadd : p + (p + k) = p + (i + a) := congrArg (p + ·) heq
        rw [← Nat.add_assoc, ← Nat.two_mul, Nat.add_left_comm p i a, ← Nat.add_assoc i p a] at hadd
        have hsub := congrArg (· - a) hadd
        rw [Nat.add_sub_cancel, Nat.sub_add_comm hap2] at hsub
        exact hsub
    rw [ite_neg_b h4, Int.add_zero, ite_neg_b h5, ite_neg_b h6, Int.zero_add, Int.zero_sub]
    have e1 : (if p + k = i + p then (1 : Int) else 0) = (if k = i then 1 else 0) := by
      by_cases h : k = i
      · rw [ite_pos_b h, ite_pos_b (h3.mpr h)]
      · rw [ite_neg_b h, ite_neg_b (fun hc => h (h3.mp hc))]
    have e2 : (if 2 * p - a + k = i + p then (1 : Int) else 0) = (if p + k = i + a then 1 else 0) := by
      by_cases h : p + k = i + a
      · rw [ite_pos_b h, ite_pos_b (h7.mpr h)]
      · rw [ite_neg_b h, ite_neg_b (fun hc => h (h7.mp hc))]
    rw [e1, e2]
    let A : Int := if k = i then 1 else 0
    let B : Int := if p + k = i + a then 1 else 0
    change (A + (B - A)) + (-B) = 0
    rw [Int.sub_eq_add_neg, Int.add_comm B (-A), ← Int.add_assoc A (-A), Int.add_right_neg,
        Int.zero_add, Int.add_right_neg]
  · rw [ite_neg_b hka]
    have hak : a ≤ k := Nat.le_of_not_lt hka
    have hno_pk_ia : p + k ≠ i + a := by
      have : i + a < p + k := Nat.add_lt_add_of_lt_of_le hi hak
      exact Nat.ne_of_gt this
    have hpka_ge_p : p ≤ p + k - a := by rw [Nat.add_sub_assoc hak p]; exact Nat.le_add_right p (k - a)
    have hno_pka_i : p + k - a ≠ i := Nat.ne_of_gt (Nat.lt_of_lt_of_le hi hpka_ge_p)
    have h3' : (p + k - a = i + p) ↔ (k = i + a) := by
      constructor
      · intro heq
        have hadd := congrArg (· + a) heq
        rw [Nat.sub_add_cancel (Nat.le_trans hak (Nat.le_add_left k p)), Nat.add_assoc, Nat.add_comm p a,
            ← Nat.add_assoc, Nat.add_comm i a, Nat.add_comm (a + i) p] at hadd
        have := Nat.add_left_cancel hadd; rw [Nat.add_comm] at this; exact this
      · intro heq
        rw [heq, Nat.add_comm p (i + a), Nat.add_assoc i a p, Nat.add_comm a p,
            ← Nat.add_assoc i p a, Nat.add_sub_cancel]
    rw [ite_neg_b hno_pk_ia, Int.zero_sub, ite_neg_b hno_pka_i, Int.zero_add]
    have e1 : (if p + k = i + p then (1 : Int) else 0) = (if k = i then 1 else 0) := by
      by_cases h : k = i
      · rw [ite_pos_b h, ite_pos_b (h3.mpr h)]
      · rw [ite_neg_b h, ite_neg_b (fun hc => h (h3.mp hc))]
    have e2 : (if p + k - a = i + p then (1 : Int) else 0) = (if k = i + a then 1 else 0) := by
      by_cases h : k = i + a
      · rw [ite_pos_b h, ite_pos_b (h3'.mpr h)]
      · rw [ite_neg_b h, ite_neg_b (fun hc => h (h3'.mp hc))]
    rw [e1, e2]
    by_cases hk2a : k < 2 * a
    · rw [ite_pos_b hk2a]
      have h2a_le : 2 * a ≤ p := Nat.le_of_lt h2ap
      have h2p2a_ge_p : p ≤ 2 * p - 2 * a + k := by
        have h1' : p ≤ 2 * p - 2 * a := by rw [Nat.two_mul p, Nat.add_sub_assoc h2a_le p]; exact Nat.le_add_right p (p - 2 * a)
        exact Nat.le_trans h1' (Nat.le_add_right _ k)
      have hno5 : 2 * p - 2 * a + k ≠ i := Nat.ne_of_gt (Nat.lt_of_lt_of_le hi h2p2a_ge_p)
      have hno6 : 2 * p - 2 * a + k ≠ i + a := by
        have hge : p + a ≤ 2 * p - 2 * a + k := by
          have h1' : p + a ≤ 2 * p - a := by
            have : p + 2 * a ≤ 2 * p := by rw [Nat.two_mul p]; exact Nat.add_le_add_left (Nat.le_of_lt h2ap) p
            exact Nat.le_sub_of_add_le (by rw [Nat.add_assoc p a a, ← Nat.two_mul a]; exact this)
          have h2' : 2 * p - a ≤ 2 * p - 2 * a + k := by
            have h2a2p : 2 * a ≤ 2 * p := Nat.le_trans h2a_le (by rw [Nat.two_mul]; exact Nat.le_add_right p p)
            have heq : 2 * p - 2 * a + a = 2 * p - a := nat_eq_sub_of_add_eq (by rw [Nat.add_assoc, ← Nat.two_mul, Nat.sub_add_cancel h2a2p])
            rw [← heq]; exact Nat.add_le_add_left hak _
          exact Nat.le_trans h1' h2'
        exact Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.add_lt_add_right hi a) hge)
      have h7 : (2 * p - 2 * a + k = i + p) ↔ (p + k - a = i + a) := by
        have h2a2p : 2 * a ≤ 2 * p := Nat.le_trans h2a_le (by rw [Nat.two_mul]; exact Nat.le_add_right p p)
        constructor
        · intro heq
          have hadd := congrArg (· + 2 * a) heq
          rw [Nat.add_right_comm, Nat.sub_add_cancel h2a2p, Nat.two_mul p, Nat.add_assoc p p k,
              Nat.two_mul a, Nat.add_assoc i p (a + a), ← Nat.add_assoc p a a, Nat.add_comm p a,
              Nat.add_assoc a p a, ← Nat.add_assoc i a (p + a), Nat.add_comm p a,
              ← Nat.add_assoc (i + a) a p, Nat.add_comm (i + a + a) p] at hadd
          exact (nat_eq_sub_of_add_eq (Nat.add_left_cancel hadd).symm).symm
        · intro heq
          have hadd := congrArg (· + a) heq
          rw [Nat.sub_add_cancel (Nat.le_trans hak (Nat.le_add_left k p)), Nat.add_assoc i a a, ← Nat.two_mul a] at hadd
          have hadd2 := congrArg (p + ·) hadd
          rw [← Nat.add_assoc, ← Nat.two_mul p, Nat.add_left_comm p i (2 * a), ← Nat.add_assoc i p (2 * a)] at hadd2
          have hsub := congrArg (· - 2 * a) hadd2
          rw [Nat.add_sub_cancel, Nat.sub_add_comm h2a2p] at hsub
          exact hsub
      rw [ite_neg_b hno5, ite_neg_b hno6, Int.zero_add, Int.zero_sub]
      have e3 : (if 2 * p - 2 * a + k = i + p then (1 : Int) else 0) = (if p + k - a = i + a then 1 else 0) := by
        by_cases h : p + k - a = i + a
        · rw [ite_pos_b h, ite_pos_b (h7.mpr h)]
        · rw [ite_neg_b h, ite_neg_b (fun hc => h (h7.mp hc))]
      rw [e3]
      let A : Int := if k = i then 1 else 0
      let B : Int := if k = i + a then 1 else 0
      let C : Int := if p + k - a = i + a then 1 else 0
      change ((A + B) + (-A)) + ((C - B) + (-C)) = 0
      rw [Int.sub_eq_add_neg, Int.add_comm A B, Int.add_assoc B A (-A), Int.add_right_neg, Int.add_zero,
          Int.add_comm C (-B), Int.add_assoc (-B) C (-C), Int.add_right_neg, Int.add_zero, Int.add_right_neg]
    · rw [ite_neg_b hk2a, Int.add_zero]
      have h2ak : 2 * a ≤ k := Nat.le_of_not_lt hk2a
      have hno_pka_ia : p + k - a ≠ i + a := by
        have hge : p + a ≤ p + k - a := by
          rw [Nat.add_sub_assoc hak p]
          apply Nat.add_le_add_left
          exact Nat.le_sub_of_add_le (by rw [← Nat.two_mul]; exact h2ak)
        exact Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.add_lt_add_right hi a) hge)
      rw [ite_neg_b hno_pka_ia, Int.zero_sub]
      let A : Int := if k = i then 1 else 0
      let B : Int := if k = i + a then 1 else 0
      change ((A + B) + (-A)) + (-B) = 0
      rw [Int.add_comm A B, Int.add_assoc B A (-A), Int.add_right_neg, Int.add_zero, Int.add_right_neg]

private theorem balMul_balShift_right {p a : Nat} (ha2 : 2 ≤ a) (h2ap : 2 * a < p)
    (u v : Nat → Int) {k : Nat} (hk : k < p) :
    balMul p a u (balShift p a v) k = balShift p a (balMul p a u v) k := by
  have hap : a < p := Nat.lt_of_le_of_lt (by rw [Nat.two_mul]; exact Nat.le_add_right a a) h2ap
  have hp1 : 1 ≤ p := Nat.lt_trans (Nat.lt_of_lt_of_le (by decide : 0 < 2) ha2) hap
  have hha : a ≠ 0 := Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide : 0 < 2) ha2)
  have hconv_eq : ∀ m,
      polyConv p u (balShift p a v) m =
      (if m = 0 then 0 else polyConv p u v (m - 1)) +
      zSum p (fun i => (u i * v (p - 1)) *
        ((if m = i then (1 : Int) else 0) + (if m = i + a then 1 else 0) - (if m = i + p then 1 else 0))) := fun m => by
    -- Split `balShift p a v j` into `(if j = 0 then 0 else v (j - 1)) + v (p - 1) * ((if j = 0 then 1 else 0) + (if j = a then 1 else 0))`!
    let v_lo : Nat → Int := fun j => if j = 0 then 0 else v (j - 1)
    let v_hi : Nat → Int := fun j => v (p - 1) * ((if j = 0 then 1 else 0) + (if j = a then 1 else 0))
    have hv_eq : ∀ j, j < p → balShift p a v j = ringAdd v_lo v_hi j := fun j _ => by
      dsimp only [balShift, ringAdd, v_lo, v_hi]
      by_cases hj0 : j = 0
      · subst hj0; rw [ite_pos_b rfl, ite_pos_b rfl, ite_pos_b rfl, ite_neg_b hha.symm,
            Int.add_zero, Int.mul_one, Int.zero_add]
      · rw [ite_neg_b hj0, ite_neg_b hj0, ite_neg_b hj0, Int.zero_add]
        by_cases hja : j = a
        · subst hja; rw [ite_pos_b rfl, ite_pos_b rfl, Int.mul_one]
        · rw [ite_neg_b hja, ite_neg_b hja, Int.mul_zero, Int.add_zero]
    rw [polyConv_congr_b p (fun _ _ => rfl) hv_eq m, polyConv_comm_b, polyConv_add_left_b,
        polyConv_comm_b p v_lo u, polyConv_comm_b p v_hi u]
    have hlo_eq : polyConv p u v_lo m =
        (if m = 0 then 0 else polyConv p u v (m - 1)) -
        zSum p (fun i => (u i * v (p - 1)) * (if m = i + p then (1 : Int) else 0)) := by
      by_cases hm0 : m = 0
      · subst hm0
        rw [ite_pos_b rfl]
        have hz1 : polyConv p u v_lo 0 = 0 := by
          dsimp only [polyConv, v_lo]
          refine zSum_zero_b p _ (fun i _ => ?_)
          by_cases hc : i ≤ 0 ∧ 0 - i < p
          · rw [ite_pos_b hc, Nat.zero_sub, ite_pos_b rfl, Int.mul_zero]
          · rw [ite_neg_b hc]
        have hz2 : zSum p (fun i => (u i * v (p - 1)) * (if 0 = i + p then (1 : Int) else 0)) = 0 :=
          zSum_zero_b p _ (fun i _ => by rw [ite_neg_b (Nat.ne_of_lt (Nat.lt_of_lt_of_le hp1 (Nat.le_add_left p i))), Int.mul_zero])
        rw [hz1, hz2, Int.sub_zero]
      · rw [ite_neg_b hm0]
        have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm0
        dsimp only [polyConv, v_lo]
        rw [← zSum_sub_b]
        refine zSum_congr_b p _ _ (fun i hi => ?_)
        by_cases hmi : i ≤ m - 1 ∧ m - 1 - i < p
        · have him : i ≤ m := Nat.le_trans hmi.1 (Nat.sub_le m 1)
          have hmi_pos : 1 ≤ m - i := by
            have : i + 1 ≤ m := by have := Nat.add_le_add_right hmi.1 1; rw [Nat.sub_add_cancel hm1] at this; exact this
            exact Nat.le_sub_of_add_le' this
          have hmi_ne0 : m - i ≠ 0 := Nat.ne_of_gt hmi_pos
          have hsub_eq : m - i - 1 = m - 1 - i := by rw [Nat.sub_sub, Nat.sub_sub, Nat.add_comm i 1]
          by_cases hltp : m - i < p
          · rw [ite_pos_b ⟨him, hltp⟩, ite_neg_b hmi_ne0, hsub_eq, ite_pos_b hmi]
            have hne_ip : m ≠ i + p := fun heq => Nat.not_lt_of_ge (by rw [heq, Nat.add_sub_cancel_left]; exact Nat.le_refl p) hltp
            rw [ite_neg_b hne_ip, Int.mul_zero, Int.sub_zero]
          · have heq_p : m - i = p := by
              have hle : m - i ≤ p := by
                have h1 : m - i - 1 + 1 ≤ p := by rw [hsub_eq]; exact hmi.2
                rw [Nat.sub_add_cancel hmi_pos] at h1; exact h1
              exact Nat.le_antisymm hle (Nat.le_of_not_lt hltp)
            have hm_ip : m = i + p := by rw [← heq_p, Nat.add_sub_of_le him]
            rw [ite_neg_b (fun hc => hltp hc.2), ite_pos_b hmi, ite_pos_b hm_ip, Int.mul_one, ← hsub_eq, heq_p, Int.sub_self]
        · rw [ite_neg_b hmi]
          have hne_ip : m ≠ i + p := fun heq => hmi ⟨by
            have : i + 1 ≤ m := by rw [heq]; exact Nat.add_le_add_left hp1 i
            exact Nat.le_sub_of_add_le this,
            by rw [heq, Nat.add_sub_assoc hp1 i, Nat.add_sub_cancel_left]; exact Nat.sub_lt hp1 (by decide)⟩
          rw [ite_neg_b hne_ip, Int.mul_zero, Int.sub_zero]
          by_cases hc : i ≤ m ∧ m - i < p
          · by_cases hmi0 : m - i = 0
            · rw [ite_pos_b hc, ite_pos_b hmi0, Int.mul_zero]
            · exfalso
              have hpos : 1 ≤ m - i := Nat.pos_of_ne_zero hmi0
              have hi_le : i ≤ m - 1 := by
                have : i + 1 ≤ m := by rw [← Nat.add_sub_of_le hc.1]; exact Nat.add_le_add_left hpos i
                exact Nat.le_sub_of_add_le this
              have hlt : m - 1 - i < p := by
                rw [Nat.sub_sub, Nat.add_comm 1 i, ← Nat.sub_sub]
                exact Nat.lt_of_le_of_lt (Nat.sub_le (m - i) 1) hc.2
              exact hmi ⟨hi_le, hlt⟩
          · rw [ite_neg_b hc]
    have hhi_eq : polyConv p u v_hi m =
        zSum p (fun i => (u i * v (p - 1)) * ((if m = i then (1 : Int) else 0) + (if m = i + a then 1 else 0))) := by
      dsimp only [polyConv, v_hi]
      refine zSum_congr_b p _ _ (fun i _ => ?_)
      by_cases hc : i ≤ m ∧ m - i < p
      · rw [ite_pos_b hc, ← Int.mul_assoc]
        apply congrArg ((u i * v (p - 1)) * ·)
        have e0 : (m - i = 0) ↔ (m = i) := ⟨fun h => Nat.le_antisymm (Nat.le_of_sub_eq_zero h) hc.1, fun h => by rw [h, Nat.sub_self]⟩
        have ea : (m - i = a) ↔ (m = i + a) := ⟨fun h => by rw [← h, Nat.add_sub_of_le hc.1], fun h => by rw [h, Nat.add_sub_cancel_left]⟩
        have h0 : (if m - i = 0 then (1 : Int) else 0) = (if m = i then 1 else 0) := by
          by_cases h : m = i
          · rw [ite_pos_b h, ite_pos_b (e0.mpr h)]
          · rw [ite_neg_b h, ite_neg_b (fun c => h (e0.mp c))]
        have ha' : (if m - i = a then (1 : Int) else 0) = (if m = i + a then 1 else 0) := by
          by_cases h : m = i + a
          · rw [ite_pos_b h, ite_pos_b (ea.mpr h)]
          · rw [ite_neg_b h, ite_neg_b (fun c => h (ea.mp c))]
        rw [h0, ha']
      · rw [ite_neg_b hc]
        have hne0 : m ≠ i := fun heq => hc ⟨by rw [heq]; exact Nat.le_refl i, by rw [heq, Nat.sub_self]; exact hp1⟩
        have hnea : m ≠ i + a := fun heq => hc ⟨by rw [heq]; exact Nat.le_add_right i a, by rw [heq, Nat.add_sub_cancel_left]; exact hap⟩
        rw [ite_neg_b hne0, ite_neg_b hnea, Int.add_zero, Int.mul_zero]
    rw [hlo_eq, hhi_eq]
    have hcomb : ∀ (X : Int) (f g : Nat → Int),
        (X - zSum p f) + zSum p g = X + zSum p (fun i => g i - f i) := fun X f g => by
      rw [zSum_sub_b, Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.add_assoc X, Int.add_comm (-zSum p f)]
    rw [hcomb]
    apply congrArg ((if m = 0 then 0 else polyConv p u v (m - 1)) + ·)
    refine zSum_congr_b p _ _ (fun i _ => ?_)
    rw [Int.mul_sub]
  unfold balMul
  rw [balFold_congr_b p a hconv_eq k, balFold_add_b, balFold_zSum_b]
  have hannih : zSum p (fun i => balFold p a (fun m => (u i * v (p - 1)) *
      ((if m = i then (1 : Int) else 0) + (if m = i + a then 1 else 0) - (if m = i + p then 1 else 0))) k) = 0 :=
    zSum_zero_b p _ (fun i hi => by
      rw [balFold_scale_b, balFold_annih_b h2ap hi hk, Int.mul_zero])
  rw [hannih, Int.add_zero]
  exact balFold_shift1 ha2 h2ap (polyConv p u v) (fun m hm => polyConv_zero_ge_b p u v hm) hk

private theorem balShift_congr_b {p a : Nat} (ha2 : 2 ≤ a) (h2ap : 2 * a < p)
    {u v : Nat → Int} (h : ∀ i, i < p → u i = v i) (k : Nat) (hk : k < p) :
    balShift p a u k = balShift p a v k := by
  have hap : a < p := Nat.lt_of_le_of_lt (by rw [Nat.two_mul]; exact Nat.le_add_right a a) h2ap
  have hp0 : 0 < p := Nat.lt_trans (Nat.lt_of_lt_of_le (by decide : 0 < 2) ha2) hap
  have hpm1 : p - 1 < p := Nat.sub_lt hp0 (by decide)
  dsimp only [balShift]
  by_cases hk0 : k = 0
  · rw [ite_pos_b hk0, ite_pos_b hk0, h (p - 1) hpm1]
  · rw [ite_neg_b hk0, ite_neg_b hk0]
    by_cases hka : k = a
    · rw [ite_pos_b hka, ite_pos_b hka, h (a - 1) (Nat.lt_of_le_of_lt (Nat.sub_le a 1) hap), h (p - 1) hpm1]
    · rw [ite_neg_b hka, ite_neg_b hka, h (k - 1) (Nat.lt_of_le_of_lt (Nat.sub_le k 1) hk)]

private theorem balShiftIter_congr_b {p a : Nat} (ha2 : 2 ≤ a) (h2ap : 2 * a < p) :
    ∀ (n : Nat) {u v : Nat → Int}, (∀ i, i < p → u i = v i) → ∀ k, k < p →
      balShiftIter p a n u k = balShiftIter p a n v k
  | 0, _, _, h, k, hk => h k hk
  | n + 1, _, _, h, k, hk => balShift_congr_b ha2 h2ap (balShiftIter_congr_b ha2 h2ap n h) k hk

private theorem balMul_balShiftIter_right {p a : Nat} (ha2 : 2 ≤ a) (h2ap : 2 * a < p) (u v : Nat → Int) :
    ∀ (n k : Nat), k < p → balMul p a u (balShiftIter p a n v) k = balShiftIter p a n (balMul p a u v) k
  | 0, _, _ => rfl
  | n + 1, k, hk => by
    change balMul p a u (balShift p a (balShiftIter p a n v)) k = balShift p a (balShiftIter p a n (balMul p a u v)) k
    rw [balMul_balShift_right ha2 h2ap u (balShiftIter p a n v) hk]
    exact balShift_congr_b ha2 h2ap (fun j hj => balMul_balShiftIter_right ha2 h2ap u v n j hj) k hk

private theorem balMul_balShiftIter_left {p a : Nat} (ha2 : 2 ≤ a) (h2ap : 2 * a < p)
    (u v : Nat → Int) (n k : Nat) (hk : k < p) :
    balMul p a (balShiftIter p a n u) v k = balShiftIter p a n (balMul p a u v) k := by
  rw [balMul_comm, balMul_balShiftIter_right ha2 h2ap v u n k hk]
  exact balShiftIter_congr_b ha2 h2ap n (fun j _ => balMul_comm p a v u j) k hk

private theorem balShiftIter_ringOne {p a : Nat} (ha2 : 2 ≤ a) (h2ap : 2 * a < p) :
    ∀ (d : Nat), d < p → ∀ k, k < p → balShiftIter p a d ringOne k = (if k = d then 1 else 0)
  | 0, _, _, _ => rfl
  | d + 1, hd, k, hk => by
    change balShift p a (balShiftIter p a d ringOne) k = if k = d + 1 then 1 else 0
    have hap : a < p := Nat.lt_of_le_of_lt (by rw [Nat.two_mul]; exact Nat.le_add_right a a) h2ap
    have hp0 : 0 < p := Nat.lt_trans (Nat.lt_of_lt_of_le (by decide : 0 < 2) ha2) hap
    have hpm1 : p - 1 < p := Nat.sub_lt hp0 (by decide)
    have hpm1_ne : p - 1 ≠ d := Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.lt_succ_self d) (Nat.le_sub_one_of_lt hd))
    have ih := balShiftIter_ringOne ha2 h2ap d (Nat.lt_trans (Nat.lt_succ_self d) hd)
    dsimp only [balShift]
    by_cases hk0 : k = 0
    · rw [ite_pos_b hk0, ih (p - 1) hpm1, ite_neg_b hpm1_ne, ite_neg_b (by rw [hk0]; exact (Nat.succ_ne_zero d).symm)]
    · rw [ite_neg_b hk0]
      have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
      have hkm1_eq : (k - 1 = d) ↔ (k = d + 1) := by
        cases k with
        | zero => exact False.elim (hk0 rfl)
        | succ k' => rw [Nat.succ_sub_one]; exact ⟨congrArg Nat.succ, Nat.succ.inj⟩
      by_cases hka : k = a
      · rw [hka, ite_pos_b rfl, ih (a - 1) (Nat.lt_of_le_of_lt (Nat.sub_le a 1) hap),
            ih (p - 1) hpm1, ite_neg_b hpm1_ne, Int.add_zero]
        have ha1_eq : (a - 1 = d) ↔ (a = d + 1) := by rw [← hka]; exact hkm1_eq
        by_cases h : a - 1 = d
        · rw [ite_pos_b h, ite_pos_b (ha1_eq.mp h)]
        · rw [ite_neg_b h, ite_neg_b (fun c => h (ha1_eq.mpr c))]
      · rw [ite_neg_b hka, ih (k - 1) (Nat.lt_of_le_of_lt (Nat.sub_le k 1) hk)]
        by_cases h : k - 1 = d
        · rw [ite_pos_b h, ite_pos_b (hkm1_eq.mp h)]
        · rw [ite_neg_b h, ite_neg_b (fun c => h (hkm1_eq.mpr c))]

private theorem balMul_eq_balShiftIter_sum {p a : Nat} (ha2 : 2 ≤ a) (h2ap : 2 * a < p)
    (u v : Nat → Int) (k : Nat) (hk : k < p) :
    balMul p a u v k = zSum p (fun i => u i * balShiftIter p a i v k) := by
  have hu_exp : ∀ j, j < p → u j = zSum p (fun i => u i * balShiftIter p a i ringOne j) := fun j hj => by
    rw [zSum_single_b p j hj _ (fun i hi hne => by
      rw [balShiftIter_ringOne ha2 h2ap i hi j hj, ite_neg_b (Ne.symm hne), Int.mul_zero])]
    rw [balShiftIter_ringOne ha2 h2ap j hj j hj, ite_pos_b rfl, Int.mul_one]
  rw [balMul_congr p a hu_exp (fun _ _ => rfl), balMul_zSum_left_b]
  refine zSum_congr_b p _ _ (fun i _ => ?_)
  change balMul p a (ringScale (u i) (balShiftIter p a i ringOne)) v k = _
  rw [balMul_scale_left, balMul_balShiftIter_left ha2 h2ap ringOne v i k hk]
  exact congrArg (u i * ·) (balShiftIter_congr_b ha2 h2ap i (fun j hj => balMul_one_left ha2 h2ap v hj) k hk)

/-- **THEOREM 2.1 (Universal Balanced-Trinomial Multiplication Associativity):**
    For ALL `2 ≤ a`, `2a < p` and ALL `u, v, w ∈ ℤ[t]/(t^p - t^a - 1)`:
    `(u · v) · w = u · (v · w)` identically on every coordinate `k < p`! -/
theorem balMul_assoc {p a : Nat} (ha2 : 2 ≤ a) (h2ap : 2 * a < p)
    (u v w : Nat → Int) {k : Nat} (hk : k < p) :
    balMul p a (balMul p a u v) w k = balMul p a u (balMul p a v w) k := by
  have h1 : ∀ i, i < p → balMul p a u v i = zSum p (fun d => u d * balShiftIter p a d v i) :=
    fun i hi => balMul_eq_balShiftIter_sum ha2 h2ap u v i hi
  rw [balMul_congr p a h1 (fun _ _ => rfl), balMul_zSum_left_b,
      balMul_eq_balShiftIter_sum ha2 h2ap u (balMul p a v w) k hk]
  refine zSum_congr_b p _ _ (fun d _ => ?_)
  change balMul p a (ringScale (u d) (balShiftIter p a d v)) w k = _
  rw [balMul_scale_left, balMul_balShiftIter_left ha2 h2ap v w d k hk]

/-- info: 'BalancedTrinomialPhaseTransition.balMul_assoc' depends on axioms: [propext] -/
#guard_msgs in #print axioms balMul_assoc

/-! ### Exact Universal Expansion Constants `C_{1,∞} = 3` and `E₁ = 3` for ALL `2 ≤ a`, `2a < p` -/

/-- **THEOREM 2.2 (Universal `C_{1,∞} ≤ 3` Expansion Bound for All Balanced Trinomials):**
    For all `2 ≤ a`, `2a < p`, if `∀ j < p, |v j| ≤ B`, then for every coordinate `k < p`:
    `|(balMul p a u v) k| ≤ 3 * ‖u‖₁ * B` (sharp: see `balMul_linf_sharp`; by contrast, the
    boundary trinomial `a = 1` has `C_{1,∞} = 2`, trading lower expansion for `Θ(p / ln p)`
    codifferent blowup). -/
theorem balMul_linf_bound {p a B : Nat} (u v : Nat → Int)
    (hv : ∀ j, j < p → (v j).natAbs ≤ B) (k : Nat) :
    (balMul p a u v k).natAbs ≤ 3 * l1Norm p u * B := by
  -- Express `balMul p a u v k = zSum p (fun i => u i * balFold p a (fun m => if i ≤ m ∧ m - i < p then v (m - i) else 0) k)`:
  have hexp : balMul p a u v k =
      zSum p (fun i => u i * balFold p a (fun m => if i ≤ m ∧ m - i < p then v (m - i) else 0) k) := by
    unfold balMul polyConv
    rw [balFold_zSum_b]
    refine zSum_congr_b p _ _ (fun i _ => ?_)
    rw [← balFold_scale_b]
    refine balFold_congr_b p a (fun m => ?_) k
    by_cases hc : i ≤ m ∧ m - i < p
    · rw [ite_pos_b hc, ite_pos_b hc]
    · rw [ite_neg_b hc, ite_neg_b hc, Int.mul_zero]
  rw [hexp]
  -- Key observation: for fixed `i`, `f k` and `f (p + k)` CANNOT BOTH BE NONZERO (since `(p + k) - k = p`)!
  have hterm : ∀ i, i < p →
      (balFold p a (fun m => if i ≤ m ∧ m - i < p then v (m - i) else 0) k).natAbs ≤ 3 * B := by
    intro i _
    let f : Nat → Int := fun m => if i ≤ m ∧ m - i < p then v (m - i) else 0
    have hf_le : ∀ m, (f m).natAbs ≤ B := fun m => by
      dsimp only [f]
      by_cases hc : i ≤ m ∧ m - i < p
      · rw [ite_pos_b hc]; exact hv (m - i) hc.2
      · rw [ite_neg_b hc]; exact Nat.zero_le B
    have hfk_pk : (f k + f (p + k)).natAbs ≤ B := by
      cases Nat.lt_or_ge k i with
      | inl hlt =>
        have hfk0 : f k = 0 := by dsimp only [f]; rw [ite_neg_b (fun hc => Nat.not_le_of_gt hlt hc.1)]
        rw [hfk0, Int.zero_add]; exact hf_le (p + k)
      | inr hge =>
        have hfpk0 : f (p + k) = 0 := by
          dsimp only [f]
          rw [ite_neg_b (fun hc => by
            have h1 : p ≤ p + k - i := by rw [Nat.add_sub_assoc hge p]; exact Nat.le_add_right p (k - i)
            exact Nat.not_lt_of_ge h1 hc.2)]
        rw [hfpk0, Int.add_zero]; exact hf_le k
    dsimp only [balFold]
    have hrest : (if k < a then f (2 * p - a + k) else f (p + k - a) + if k < 2 * a then f (2 * p - 2 * a + k) else 0).natAbs ≤ 2 * B := by
      by_cases h1 : k < a
      · rw [ite_pos_b h1]
        exact Nat.le_trans (hf_le _) (by rw [Nat.two_mul]; exact Nat.le_add_right B B)
      · rw [ite_neg_b h1]
        by_cases h2 : k < 2 * a
        · rw [ite_pos_b h2]
          have h2B : B + B = 2 * B := (Nat.two_mul B).symm
          rw [← h2B]
          exact Nat.le_trans (Int.natAbs_add_le _ _) (Nat.add_le_add (hf_le _) (hf_le _))
        · rw [ite_neg_b h2, Int.add_zero]
          exact Nat.le_trans (hf_le _) (by rw [Nat.two_mul]; exact Nat.le_add_right B B)
    have hsum := Nat.le_trans (Int.natAbs_add_le _ _) (Nat.add_le_add hfk_pk hrest)
    have h3 : B + 2 * B = 3 * B := by rw [Nat.two_mul, show 3 * B = B + B + B from by rw [Nat.succ_mul, Nat.two_mul], Nat.add_assoc]
    rw [h3] at hsum; exact hsum
  have h1 := zSum_natAbs_le_b p (fun i => u i * balFold p a (fun m => if i ≤ m ∧ m - i < p then v (m - i) else 0) k)
  have h2 : nSum p (fun i => (u i * balFold p a (fun m => if i ≤ m ∧ m - i < p then v (m - i) else 0) k).natAbs) ≤
      l1Norm p u * (3 * B) := by
    have h := nSum_le_congr_b p (fun i => (u i * balFold p a (fun m => if i ≤ m ∧ m - i < p then v (m - i) else 0) k).natAbs)
      (fun i => (u i).natAbs * (3 * B))
      (fun i hi => by rw [Int.natAbs_mul]; exact Nat.mul_le_mul_left _ (hterm i hi))
    rw [nSum_mul_right_b] at h; exact h
  have hre : l1Norm p u * (3 * B) = 3 * l1Norm p u * B := by
    rw [Nat.mul_comm (l1Norm p u) (3 * B), Nat.mul_assoc 3 B (l1Norm p u), Nat.mul_comm B (l1Norm p u), ← Nat.mul_assoc]
  rw [hre] at h2
  exact Nat.le_trans h1 h2

/-- info: 'BalancedTrinomialPhaseTransition.balMul_linf_bound' depends on axioms: [propext] -/
#guard_msgs in #print axioms balMul_linf_bound

/-- **THEOREM 2.3 (Exact Universal `E₁ = 3` L¹-Norm Expansion Bound for All Balanced Trinomials):**
    For ALL `2 ≤ a`, `2a < p` and ALL `u, v ∈ ℤ[t]/(t^p - t^a - 1)`:
    `‖balMul p a u v‖₁ ≤ 3 · ‖u‖₁ · ‖v‖₁`. -/
theorem balMul_l1_bound {p a : Nat} (h2ap : 2 * a < p) (u v : Nat → Int) :
    l1Norm p (balMul p a u v) ≤ 3 * l1Norm p u * l1Norm p v := by
  have hap : a < p := Nat.lt_of_le_of_lt (by rw [Nat.two_mul]; exact Nat.le_add_right a a) h2ap
  let c := polyConv p u v
  -- Step 1: `l1Norm p (balFold p a c) ≤ 3 * nSum (2 * p) (fun m => (c m).natAbs)`!
  -- Wait: bound each piece of `balFold p a c k` cleanly by `nSum (2 * p) (fun m => (c m).natAbs)`:
  -- Let `S := nSum (2 * p) (fun m => (c m).natAbs)`.
  let g : Nat → Nat := fun m => (c m).natAbs
  have hsum_split : ∀ (m n : Nat) (f : Nat → Nat), nSum (m + n) f = nSum m f + nSum n (fun j => f (m + j)) := by
    intro m n f; induction n with
    | zero => rw [Nat.add_zero]; exact (Nat.add_zero _).symm
    | succ k ih => rw [Nat.add_succ]; change nSum (m + k) f + f (m + k) = nSum m f + (nSum k (fun j => f (m + j)) + f (m + k)); rw [ih, Nat.add_assoc]
  have hsum_sub_le : ∀ (lo len N : Nat) (f : Nat → Nat), lo + len ≤ N → nSum len (fun j => f (lo + j)) ≤ nSum N f := by
    intro lo len N f hle
    have h1 : nSum lo f + nSum len (fun j => f (lo + j)) = nSum (lo + len) f := (hsum_split lo len f).symm
    have h2 : nSum (lo + len) f ≤ nSum N f := by
      have h3 : nSum N f = nSum (lo + len) f + nSum (N - (lo + len)) (fun j => f (lo + len + j)) := by
        rw [← hsum_split, Nat.add_sub_of_le hle]
      rw [h3]; exact Nat.le_add_right _ _
    exact Nat.le_trans (Nat.le_add_left _ _) (by rw [h1]; exact h2)
  have hfold_l1 : l1Norm p (balMul p a u v) ≤ 3 * nSum (2 * p) g := by
    unfold l1Norm balMul
    have hpt : ∀ k, k < p → (balFold p a c k).natAbs ≤
        (g k + g (p + k)) + (if k < a then g (2 * p - a + k) else g (p + k - a)) +
        (if a ≤ k ∧ k < 2 * a then g (2 * p - 2 * a + k) else 0) := fun k _ => by
      dsimp only [balFold, g]
      by_cases h1 : k < a
      · rw [ite_pos_b h1, ite_pos_b h1, ite_neg_b (fun hc => Nat.not_le_of_gt h1 hc.1), Nat.add_zero]
        exact Nat.le_trans (Int.natAbs_add_le _ _) (Nat.add_le_add_right (Int.natAbs_add_le _ _) _)
      · rw [ite_neg_b h1, ite_neg_b h1]
        have hak : a ≤ k := Nat.le_of_not_lt h1
        by_cases h2 : k < 2 * a
        · rw [ite_pos_b h2, ite_pos_b ⟨hak, h2⟩]
          have t1 : (c k + c (p + k) + (c (p + k - a) + c (2 * p - 2 * a + k))).natAbs ≤
              (g k + g (p + k)) + (g (p + k - a) + g (2 * p - 2 * a + k)) :=
            Nat.le_trans (Int.natAbs_add_le (c k + c (p + k)) (c (p + k - a) + c (2 * p - 2 * a + k)))
              (Nat.add_le_add (Int.natAbs_add_le (c k) (c (p + k)))
                              (Int.natAbs_add_le (c (p + k - a)) (c (2 * p - 2 * a + k))))
          rw [← Nat.add_assoc] at t1; exact t1
        · rw [ite_neg_b h2, ite_neg_b (fun hc => h2 hc.2), Int.add_zero, Nat.add_zero]
          exact Nat.le_trans (Int.natAbs_add_le _ _) (Nat.add_le_add_right (Int.natAbs_add_le _ _) _)
    have hle1 := nSum_le_congr_b p _ _ hpt
    rw [nSum_add_b, nSum_add_b, nSum_add_b] at hle1
    have hS1 : nSum p g + nSum p (fun k => g (p + k)) = nSum (2 * p) g := by
      rw [Nat.two_mul, hsum_split]
    have hS2 : nSum p (fun k => if k < a then g (2 * p - a + k) else g (p + k - a)) ≤ nSum (2 * p) g := by
      have hsp := hsum_split a (p - a) (fun k => if k < a then g (2 * p - a + k) else g (p + k - a))
      rw [Nat.add_sub_of_le (Nat.le_of_lt hap)] at hsp
      rw [hsp]
      have hcongr : ∀ (n : Nat) (f1 f2 : Nat → Nat), (∀ i, i < n → f1 i = f2 i) → nSum n f1 = nSum n f2 := by
        intro n; induction n with
        | zero => intro _ _ _; rfl
        | succ m ih => intro f1 f2 hf; dsimp only [nSum]; rw [ih f1 f2 (fun i hi => hf i (Nat.lt_succ_of_lt hi)), hf m (Nat.lt_succ_self m)]
      have hleft : nSum a (fun k => if k < a then g (2 * p - a + k) else g (p + k - a)) = nSum a (fun k => g (2 * p - a + k)) :=
        hcongr a _ _ (fun k hk => ite_pos_b hk)
      have hright : nSum (p - a) (fun j => if a + j < a then g (2 * p - a + (a + j)) else g (p + (a + j) - a)) =
          nSum (p - a) (fun j => g (p + j)) :=
        hcongr (p - a) _ _ (fun j _ => by
          rw [ite_neg_b (Nat.not_lt_of_ge (Nat.le_add_right a j)), Nat.add_left_comm p a j, Nat.add_sub_cancel_left])
      rw [hleft, hright, Nat.add_comm]
      have hcomb : nSum (p - a) (fun j => g (p + j)) + nSum a (fun j => g (2 * p - a + j)) =
          nSum p (fun j => g (p + j)) := by
        have h1 : ∀ j, 2 * p - a + j = p + (p - a + j) := fun j => by
          rw [Nat.two_mul p, Nat.add_sub_assoc (Nat.le_of_lt hap) p, Nat.add_assoc]
        rw [hcongr a _ (fun j => g (p + (p - a + j))) (fun j _ => by rw [h1 j])]
        have h2 := hsum_split (p - a) a (fun j => g (p + j))
        rw [Nat.sub_add_cancel (Nat.le_of_lt hap)] at h2
        exact h2.symm
      rw [hcomb]
      exact hsum_sub_le p p (2 * p) g (by rw [Nat.two_mul]; exact Nat.le_refl _)
    have hS3 : nSum p (fun k => if a ≤ k ∧ k < 2 * a then g (2 * p - 2 * a + k) else 0) ≤ nSum (2 * p) g := by
      have hsp1 := hsum_split (2 * a) (p - 2 * a) (fun k => if a ≤ k ∧ k < 2 * a then g (2 * p - 2 * a + k) else 0)
      rw [Nat.add_sub_of_le (Nat.le_of_lt h2ap)] at hsp1
      have hsp2 := hsum_split a a (fun k => if a ≤ k ∧ k < 2 * a then g (2 * p - 2 * a + k) else 0)
      rw [← Nat.two_mul] at hsp2
      rw [hsp1, hsp2]
      have hz : ∀ (n : Nat) (f : Nat → Nat), (∀ i, i < n → f i = 0) → nSum n f = 0 := by
        intro n; induction n with
        | zero => intro _ _; rfl
        | succ m ih => intro f hf; dsimp only [nSum]; rw [ih f (fun i hi => hf i (Nat.lt_succ_of_lt hi)), hf m (Nat.lt_succ_self m)]
      have hz1 : nSum a (fun k => if a ≤ k ∧ k < 2 * a then g (2 * p - 2 * a + k) else 0) = 0 :=
        hz a _ (fun k hk => ite_neg_b (fun hc => Nat.not_le_of_gt hk hc.1))
      have hz2 : nSum (p - 2 * a) (fun j => if a ≤ 2 * a + j ∧ 2 * a + j < 2 * a then g (2 * p - 2 * a + (2 * a + j)) else 0) = 0 :=
        hz (p - 2 * a) _ (fun j _ => ite_neg_b (fun hc => Nat.not_lt_of_ge (Nat.le_add_right (2 * a) j) hc.2))
      rw [hz1, hz2, Nat.zero_add, Nat.add_zero]
      have hcongr : ∀ (n : Nat) (f1 f2 : Nat → Nat), (∀ i, i < n → f1 i = f2 i) → nSum n f1 = nSum n f2 := by
        intro n; induction n with
        | zero => intro _ _ _; rfl
        | succ m ih => intro f1 f2 hf; dsimp only [nSum]; rw [ih f1 f2 (fun i hi => hf i (Nat.lt_succ_of_lt hi)), hf m (Nat.lt_succ_self m)]
      have hmid : nSum a (fun j => if a ≤ a + j ∧ a + j < 2 * a then g (2 * p - 2 * a + (a + j)) else 0) =
          nSum a (fun j => g ((2 * p - a) + j)) :=
        hcongr a _ _ (fun j hj => by
          have hc : a ≤ a + j ∧ a + j < 2 * a := ⟨Nat.le_add_right a j, by rw [Nat.two_mul]; exact Nat.add_lt_add_left hj a⟩
          rw [ite_pos_b hc]
          have h2a2p : 2 * a ≤ 2 * p := Nat.le_trans (Nat.le_of_lt h2ap) (by rw [Nat.two_mul]; exact Nat.le_add_right p p)
          have hidx : 2 * p - 2 * a + (a + j) = 2 * p - a + j := by
            rw [← Nat.add_assoc]
            have h1 : 2 * p - 2 * a + a = 2 * p - a := nat_eq_sub_of_add_eq (by rw [Nat.add_assoc, ← Nat.two_mul, Nat.sub_add_cancel h2a2p])
            rw [h1]
          rw [hidx])
      rw [hmid]
      exact hsum_sub_le (2 * p - a) a (2 * p) g (by
        rw [Nat.sub_add_cancel (Nat.le_trans (Nat.le_of_lt hap) (by rw [Nat.two_mul]; exact Nat.le_add_right p p))]
        exact Nat.le_refl _)
    have htot := Nat.add_le_add (Nat.add_le_add (Nat.le_of_eq hS1) hS2) hS3
    have h3 : ∀ x : Nat, x + x + x = 3 * x := fun x => by
      rw [show (3 : Nat) = 2 + 1 from rfl, Nat.add_mul, Nat.one_mul, Nat.two_mul]
    rw [h3] at htot
    exact Nat.le_trans hle1 htot
  -- Step 2: `nSum (2 * p) (fun m => (polyConv p u v m).natAbs) ≤ l1Norm p u * l1Norm p v`!
  have hconv_l1 : nSum (2 * p) g ≤ l1Norm p u * l1Norm p v := by
    have hpt : ∀ m, m < 2 * p → g m ≤ nSum p (fun i => if i ≤ m ∧ m - i < p then (u i).natAbs * (v (m - i)).natAbs else 0) := fun m _ => by
      dsimp only [g, c, polyConv]
      have h1 := zSum_natAbs_le_b p (fun i => if i ≤ m ∧ m - i < p then u i * v (m - i) else 0)
      refine Nat.le_trans h1 (nSum_le_congr_b p _ _ (fun i _ => ?_))
      by_cases hc : i ≤ m ∧ m - i < p
      · rw [ite_pos_b hc, ite_pos_b hc, Int.natAbs_mul]; exact Nat.le_refl _
      · rw [ite_neg_b hc, ite_neg_b hc]; exact Nat.le_refl 0
    have h1 := nSum_le_congr_b (2 * p) _ _ hpt
    rw [nSum_swap_b] at h1
    have hinner : ∀ i, i < p →
        nSum (2 * p) (fun m => if i ≤ m ∧ m - i < p then (u i).natAbs * (v (m - i)).natAbs else 0) =
        (u i).natAbs * l1Norm p v := fun i hi => by
      have h2p_eq : 2 * p = i + (p + (p - i)) := by
        rw [Nat.add_left_comm i p (p - i), Nat.add_sub_of_le (Nat.le_of_lt hi), ← Nat.two_mul]
      rw [h2p_eq, hsum_split, hsum_split]
      have hz1 : nSum i (fun m => if i ≤ m ∧ m - i < p then (u i).natAbs * (v (m - i)).natAbs else 0) = 0 := by
        have hz : ∀ (n : Nat) (f : Nat → Nat), (∀ k, k < n → f k = 0) → nSum n f = 0 := by
          intro n; induction n with
          | zero => intro _ _; rfl
          | succ m ih => intro f hf; dsimp only [nSum]; rw [ih f (fun k hk => hf k (Nat.lt_succ_of_lt hk)), hf m (Nat.lt_succ_self m)]
        exact hz i _ (fun m hm => ite_neg_b (fun hc => Nat.not_le_of_gt hm hc.1))
      have hz2 : nSum (p - i) (fun j => if i ≤ i + (p + j) ∧ i + (p + j) - i < p then (u i).natAbs * (v (i + (p + j) - i)).natAbs else 0) = 0 := by
        have hz : ∀ (n : Nat) (f : Nat → Nat), (∀ k, k < n → f k = 0) → nSum n f = 0 := by
          intro n; induction n with
          | zero => intro _ _; rfl
          | succ m ih => intro f hf; dsimp only [nSum]; rw [ih f (fun k hk => hf k (Nat.lt_succ_of_lt hk)), hf m (Nat.lt_succ_self m)]
        exact hz (p - i) _ (fun j _ => ite_neg_b (fun hc => by
          rw [Nat.add_sub_cancel_left] at hc; exact Nat.not_lt_of_ge (Nat.le_add_right p j) hc.2))
      rw [hz1, hz2, Nat.zero_add, Nat.add_zero]
      have hmid : nSum p (fun j => if i ≤ i + j ∧ i + j - i < p then (u i).natAbs * (v (i + j - i)).natAbs else 0) =
          nSum p (fun j => (u i).natAbs * (v j).natAbs) := by
        have hcongr : ∀ (n : Nat) (f1 f2 : Nat → Nat), (∀ k, k < n → f1 k = f2 k) → nSum n f1 = nSum n f2 := by
          intro n; induction n with
          | zero => intro _ _ _; rfl
          | succ m ih => intro f1 f2 hf; dsimp only [nSum]; rw [ih f1 f2 (fun k hk => hf k (Nat.lt_succ_of_lt hk)), hf m (Nat.lt_succ_self m)]
        exact hcongr p _ _ (fun j hj => by
          rw [ite_pos_b ⟨Nat.le_add_right i j, by rw [Nat.add_sub_cancel_left]; exact hj⟩, Nat.add_sub_cancel_left])
      rw [hmid, nSum_mul_left_b]; rfl
    have h2 : nSum p (fun i => nSum (2 * p) (fun m => if i ≤ m ∧ m - i < p then (u i).natAbs * (v (m - i)).natAbs else 0)) ≤
        nSum p (fun i => (u i).natAbs * l1Norm p v) :=
      nSum_le_congr_b p _ _ (fun i hi => by rw [hinner i hi]; exact Nat.le_refl _)
    rw [nSum_mul_right_b] at h2
    exact Nat.le_trans h1 h2
  have h3 := Nat.mul_le_mul_left 3 hconv_l1
  rw [← Nat.mul_assoc] at h3
  exact Nat.le_trans hfold_l1 h3

/-- info: 'BalancedTrinomialPhaseTransition.balMul_l1_bound' depends on axioms: [propext] -/
#guard_msgs in #print axioms balMul_l1_bound

private theorem polyConv_monomial_b {p : Nat} {i0 : Nat} (hi0 : i0 < p) (v : Nat → Int) (m : Nat) :
    polyConv p (fun i => if i = i0 then 1 else 0) v m =
      if i0 ≤ m ∧ m - i0 < p then v (m - i0) else 0 := by
  unfold polyConv
  have hsingle : ∀ (n : Nat) (f : Nat → Int), i0 < n → (∀ i, i < n → i ≠ i0 → f i = 0) →
      zSum n f = f i0 := by
    intro n; induction n with
    | zero => intro _ h; exact False.elim (Nat.not_lt_zero i0 h)
    | succ k ih =>
      intro f hlt hf
      dsimp only [zSum]
      cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hlt) with
      | inl heq =>
        subst heq
        have hz : zSum i0 f = 0 := zSum_zero_b i0 f (fun i hi => hf i (Nat.lt_succ_of_lt hi) (Nat.ne_of_lt hi))
        rw [hz, Int.zero_add]
      | inr hlt' =>
        rw [ih f hlt' (fun i hi hne => hf i (Nat.lt_succ_of_lt hi) hne),
            hf k (Nat.lt_succ_self k) (Nat.ne_of_gt hlt'), Int.add_zero]
  have hterm := hsingle p (fun i => if i ≤ m ∧ m - i < p then (if i = i0 then (1 : Int) else 0) * v (m - i) else 0) hi0
    (fun i _ hne => by
      by_cases hc : i ≤ m ∧ m - i < p
      · rw [ite_pos_b hc, ite_neg_b hne, Int.zero_mul]
      · rw [ite_neg_b hc])
  rw [hterm]
  by_cases hc : i0 ≤ m ∧ m - i0 < p
  · rw [ite_pos_b hc, ite_pos_b hc, ite_pos_b rfl, Int.one_mul]
  · rw [ite_neg_b hc, ite_neg_b hc]

/-- **THEOREM 2.3a (Sharpness of `E₁ = 3`):**
    For all `2 ≤ a` and `2a < p`, the monomials `u = t^{p-1}` and `v = t^{p-a+1}` satisfy
    `‖u‖₁ = 1`, `‖v‖₁ = 1`, and `‖balMul p a u v‖₁ = 3` (`t^{2p-a} ≡ 1 + t^a + t^{p-a}`). -/
theorem balMul_l1_sharp {p a : Nat} (ha2 : 2 ≤ a) (h2ap : 2 * a < p) :
    let u : Nat → Int := fun i => if i = p - 1 then 1 else 0
    let v : Nat → Int := fun j => if j = p - a + 1 then 1 else 0
    l1Norm p u = 1 ∧ l1Norm p v = 1 ∧ l1Norm p (balMul p a u v) = 3 := by
  have ha_pos : 0 < a := Nat.lt_of_lt_of_le (by decide : 0 < 2) ha2
  have hap : a < p := Nat.lt_of_le_of_lt (by rw [Nat.two_mul]; exact Nat.le_add_right a a) h2ap
  have hp_pos : 0 < p := Nat.lt_trans ha_pos hap
  have hp1_lt : p - 1 < p := Nat.sub_lt hp_pos (by decide)
  have hpa1_lt : p - a + 1 < p := by
    have h1 : 2 + (p - a) ≤ a + (p - a) := Nat.add_le_add_right ha2 (p - a)
    rw [Nat.add_sub_of_le (Nat.le_of_lt hap)] at h1
    have h2 : p - a + 1 + 1 ≤ p := by rw [Nat.add_comm 2 (p - a)] at h1; exact h1
    exact Nat.lt_of_succ_le h2
  have hnSum_single : ∀ (n idx : Nat) (f : Nat → Nat), idx < n →
      (∀ i, i < n → i ≠ idx → f i = 0) → nSum n f = f idx := by
    intro n; induction n with
    | zero => intro _ _ h _; exact False.elim (Nat.not_lt_zero _ h)
    | succ k ih =>
      intro idx f hlt hf
      dsimp only [nSum]
      cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hlt) with
      | inl heq =>
        subst heq
        have hz : nSum idx f = 0 := by
          have hz0 : ∀ m (g : Nat → Nat), (∀ i, i < m → g i = 0) → nSum m g = 0 := by
            intro m; induction m with
            | zero => intro _ _; rfl
            | succ r ihr => intro g hg; dsimp only [nSum]; rw [ihr g (fun i hi => hg i (Nat.lt_succ_of_lt hi)), hg r (Nat.lt_succ_self r)]
          exact hz0 idx f (fun i hi => hf i (Nat.lt_succ_of_lt hi) (Nat.ne_of_lt hi))
        rw [hz, Nat.zero_add]
      | inr hlt' =>
        rw [ih idx f hlt' (fun i hi hne => hf i (Nat.lt_succ_of_lt hi) hne),
            hf k (Nat.lt_succ_self k) (Nat.ne_of_gt hlt'), Nat.add_zero]
  have hlu : l1Norm p (fun i => if i = p - 1 then (1 : Int) else 0) = 1 := by
    unfold l1Norm
    rw [hnSum_single p (p - 1) _ hp1_lt (fun i _ hne => by dsimp only; rw [ite_neg_b hne]; rfl)]
    dsimp only; rw [ite_pos_b rfl]; rfl
  have hlv : l1Norm p (fun j => if j = p - a + 1 then (1 : Int) else 0) = 1 := by
    unfold l1Norm
    rw [hnSum_single p (p - a + 1) _ hpa1_lt (fun j _ hne => by dsimp only; rw [ite_neg_b hne]; rfl)]
    dsimp only; rw [ite_pos_b rfl]; rfl
  have htarget_eq : (p - 1) + (p - a + 1) = 2 * p - a := by
    have h1 : (p - 1) + 1 = p := Nat.sub_add_cancel hp_pos
    have h2 : (p - 1) + (p - a + 1) = p + (p - a) := by
      rw [← Nat.add_assoc, Nat.add_right_comm (p - 1) (p - a) 1, h1, Nat.add_comm]
    rw [h2, ← Nat.add_sub_assoc (Nat.le_of_lt hap) p, ← Nat.two_mul]
  have hc_eq : ∀ m, polyConv p (fun i => if i = p - 1 then (1 : Int) else 0)
      (fun j => if j = p - a + 1 then (1 : Int) else 0) m = if m = 2 * p - a then 1 else 0 := by
    intro m
    rw [polyConv_monomial_b hp1_lt]
    by_cases hm : m = 2 * p - a
    · subst hm
      have hge : p - 1 ≤ 2 * p - a := by
        rw [← htarget_eq]; exact Nat.le_add_right _ _
      have hsub : 2 * p - a - (p - 1) = p - a + 1 := by
        rw [← htarget_eq, Nat.add_sub_cancel_left]
      rw [ite_pos_b ⟨hge, by rw [hsub]; exact hpa1_lt⟩, hsub, ite_pos_b rfl, ite_pos_b rfl]
    · rw [ite_neg_b hm]
      by_cases hcond : p - 1 ≤ m ∧ m - (p - 1) < p
      · rw [ite_pos_b hcond]
        have hne : m - (p - 1) ≠ p - a + 1 := by
          intro heq
          apply hm
          rw [← htarget_eq, ← heq, Nat.add_sub_of_le hcond.1]
        rw [ite_neg_b hne]
      · rw [ite_neg_b hcond]
  -- Evaluate `balFold p a c k` for every `k < p`: equals `1` iff `k ∈ {0, a, p - a}`!
  have ha_lt_pa : a < p - a := by
    have h1 : a + a < p := by rw [← Nat.two_mul]; exact h2ap
    exact Nat.lt_sub_of_add_lt h1
  have hpa_lt_p : p - a < p := Nat.sub_lt hp_pos ha_pos
  have hbal_eq : ∀ k, k < p → (balMul p a (fun i => if i = p - 1 then (1 : Int) else 0)
      (fun j => if j = p - a + 1 then (1 : Int) else 0) k).natAbs =
      (if k = 0 then 1 else 0) + (if k = a then 1 else 0) + (if k = p - a then 1 else 0) := by
    intro k hkp
    unfold balMul
    rw [balFold_congr_b p a hc_eq k]
    unfold balFold
    have hk_ne : k ≠ 2 * p - a := by
      intro heq
      have h1 : p ≤ 2 * p - a := by
        rw [Nat.two_mul, Nat.add_sub_assoc (Nat.le_of_lt hap) p]; exact Nat.le_add_right p (p - a)
      exact Nat.not_lt_of_ge h1 (by rw [← heq]; exact hkp)
    have hpk_iff : p + k = 2 * p - a ↔ k = p - a := by
      constructor
      · intro h
        have h1 : p + k = p + (p - a) := by
          rw [h, Nat.two_mul, Nat.add_sub_assoc (Nat.le_of_lt hap) p]
        exact Nat.add_left_cancel h1
      · intro h; rw [h, Nat.two_mul, Nat.add_sub_assoc (Nat.le_of_lt hap) p]
    dsimp only
    rw [ite_neg_b hk_ne, Int.zero_add]
    by_cases hka : k < a
    · rw [ite_pos_b hka]
      have hk_ne_a : k ≠ a := Nat.ne_of_lt hka
      have hk_ne_pa : k ≠ p - a := Nat.ne_of_lt (Nat.lt_trans hka ha_lt_pa)
      have hpk_ne : p + k ≠ 2 * p - a := fun h => hk_ne_pa (hpk_iff.mp h)
      have h2pa_iff : 2 * p - a + k = 2 * p - a ↔ k = 0 := by
        constructor
        · intro h; have h1 : (2 * p - a) + k = (2 * p - a) + 0 := h; exact Nat.add_left_cancel h1
        · intro h; rw [h, Nat.add_zero]
      rw [ite_neg_b hpk_ne, Int.zero_add, ite_neg_b hk_ne_a, ite_neg_b hk_ne_pa]
      rw [Nat.add_zero]
      by_cases hk0 : k = 0
      · rw [ite_pos_b (h2pa_iff.mpr hk0), ite_pos_b hk0]; rfl
      · rw [ite_neg_b (fun h => hk0 (h2pa_iff.mp h)), ite_neg_b hk0]; rfl
    · rw [ite_neg_b hka]
      have ha_le_k : a ≤ k := Nat.le_of_not_lt hka
      have hk_ne_0 : k ≠ 0 := Nat.ne_of_gt (Nat.lt_of_lt_of_le ha_pos ha_le_k)
      have hpka_ne : p + k - a ≠ 2 * p - a := by
        intro h
        have h1 : p + k = 2 * p := by
          have h2 := congrArg (fun x => x + a) h
          rw [Nat.sub_add_cancel (Nat.le_trans (Nat.le_of_lt hap) (Nat.le_add_right p k)),
              Nat.sub_add_cancel (Nat.le_trans (Nat.le_of_lt hap) (by rw [Nat.two_mul]; exact Nat.le_add_right p p))] at h2
          exact h2
        rw [Nat.two_mul] at h1
        exact Nat.ne_of_lt hkp (Nat.add_left_cancel h1)
      rw [ite_neg_b hpka_ne, Int.zero_add, ite_neg_b hk_ne_0, Nat.zero_add]
      by_cases hk2a : k < 2 * a
      · rw [ite_pos_b hk2a]
        have h2p2a_iff : 2 * p - 2 * a + k = 2 * p - a ↔ k = a := by
          have hle2a : 2 * a ≤ 2 * p := Nat.le_of_lt (Nat.lt_trans h2ap (by rw [Nat.two_mul]; exact Nat.lt_add_of_pos_right hp_pos))
          have hle_a : a ≤ 2 * p := Nat.le_trans (by rw [Nat.two_mul]; exact Nat.le_add_right a a) hle2a
          constructor
          · intro h
            have h1 := congrArg (fun x => x + 2 * a) h
            rw [Nat.add_right_comm, Nat.sub_add_cancel hle2a] at h1
            have h2 : 2 * p - a + 2 * a = 2 * p + a := by
              rw [Nat.two_mul a, ← Nat.add_assoc, Nat.sub_add_cancel hle_a]
            rw [h2] at h1
            exact Nat.add_left_cancel h1
          · intro h
            rw [h]
            have h1 : 2 * p - 2 * a + a + a = 2 * p - a + a := by
              rw [Nat.add_assoc, ← Nat.two_mul, Nat.sub_add_cancel hle2a, Nat.sub_add_cancel hle_a]
            exact Nat.add_right_cancel h1
        by_cases hka_eq : k = a
        · have hk_ne_pa : k ≠ p - a := by rw [hka_eq]; exact Nat.ne_of_lt ha_lt_pa
          rw [ite_neg_b (fun h => hk_ne_pa (hpk_iff.mp h)), ite_pos_b (h2p2a_iff.mpr hka_eq),
              ite_pos_b hka_eq, ite_neg_b hk_ne_pa]; rfl
        · rw [ite_neg_b (fun h => hka_eq (h2p2a_iff.mp h)), ite_neg_b hka_eq, Int.add_zero, Nat.zero_add]
          by_cases hkpa : k = p - a
          · rw [ite_pos_b (hpk_iff.mpr hkpa), ite_pos_b hkpa]; rfl
          · rw [ite_neg_b (fun h => hkpa (hpk_iff.mp h)), ite_neg_b hkpa]; rfl
      · rw [ite_neg_b hk2a, Int.add_zero]
        have hk_ne_a : k ≠ a := by
          intro heq
          apply hk2a; rw [heq, Nat.two_mul]; exact Nat.lt_add_of_pos_right ha_pos
        rw [ite_neg_b hk_ne_a, Nat.zero_add]
        by_cases hkpa : k = p - a
        · rw [ite_pos_b (hpk_iff.mpr hkpa), ite_pos_b hkpa]; rfl
        · rw [ite_neg_b (fun h => hkpa (hpk_iff.mp h)), ite_neg_b hkpa]; rfl
  have hlprod : l1Norm p (balMul p a (fun i => if i = p - 1 then (1 : Int) else 0)
      (fun j => if j = p - a + 1 then (1 : Int) else 0)) = 3 := by
    unfold l1Norm
    have hcongr : ∀ (n : Nat) (f1 f2 : Nat → Nat), (∀ k, k < n → f1 k = f2 k) → nSum n f1 = nSum n f2 := by
      intro n; induction n with
      | zero => intro _ _ _; rfl
      | succ m ih => intro f1 f2 hf; dsimp only [nSum]; rw [ih f1 f2 (fun k hk => hf k (Nat.lt_succ_of_lt hk)), hf m (Nat.lt_succ_self m)]
    rw [hcongr p _ _ hbal_eq]
    have hadd : ∀ (n : Nat) (f1 f2 : Nat → Nat), nSum n (fun k => f1 k + f2 k) = nSum n f1 + nSum n f2 := by
      intro n; induction n with
      | zero => intro _ _; rfl
      | succ m ih =>
        intro f1 f2; dsimp only [nSum]; rw [ih]
        rw [Nat.add_assoc, Nat.add_left_comm (nSum m f2), ← Nat.add_assoc]
    rw [hadd, hadd]
    rw [hnSum_single p 0 _ hp_pos (fun k _ hne => ite_neg_b hne),
        hnSum_single p a _ hap (fun k _ hne => ite_neg_b hne),
        hnSum_single p (p - a) _ hpa_lt_p (fun k _ hne => ite_neg_b hne)]
    rw [ite_pos_b rfl, ite_pos_b rfl, ite_pos_b rfl]
  exact ⟨hlu, hlv, hlprod⟩

/-- info: 'BalancedTrinomialPhaseTransition.balMul_l1_sharp' depends on axioms: [propext] -/
#guard_msgs in #print axioms balMul_l1_sharp

/-- **THEOREM 2.3b (Sharpness of `C_{1,∞} = 3`):**
    For all `2 ≤ a` and `2a < p`, `u = t^{p-1}` (`‖u‖₁ = 1`) and `v = t + t^{a+1} + t^{p-a+1}`
    (`‖v‖∞ ≤ 1`) attain `|(balMul p a u v) a| = 3 = 3 · ‖u‖₁ · 1`. -/
theorem balMul_linf_sharp {p a : Nat} (ha2 : 2 ≤ a) (h2ap : 2 * a < p) :
    let u : Nat → Int := fun i => if i = p - 1 then 1 else 0
    let v : Nat → Int := fun j => if j = 1 ∨ j = a + 1 ∨ j = p - a + 1 then 1 else 0
    l1Norm p u = 1 ∧ (∀ j, j < p → (v j).natAbs ≤ 1) ∧ (balMul p a u v a).natAbs = 3 := by
  have ha_pos : 0 < a := Nat.lt_of_lt_of_le (by decide : 0 < 2) ha2
  have hap : a < p := Nat.lt_of_le_of_lt (by rw [Nat.two_mul]; exact Nat.le_add_right a a) h2ap
  have hp_pos : 0 < p := Nat.lt_trans ha_pos hap
  have hp1_lt : p - 1 < p := Nat.sub_lt hp_pos (by decide)
  have h1_lt_p : 1 < p := Nat.lt_of_lt_of_le (by decide : 1 < 2) (Nat.le_trans ha2 (Nat.le_of_lt hap))
  have ha1_lt_p : a + 1 < p := by
    have h1 : a + 2 ≤ a + a := Nat.add_le_add_left ha2 a
    rw [← Nat.two_mul] at h1
    exact Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_succ (a + 1)) h1) h2ap
  have hpa1_lt_p : p - a + 1 < p := by
    have h1 : 2 + (p - a) ≤ a + (p - a) := Nat.add_le_add_right ha2 (p - a)
    rw [Nat.add_sub_of_le (Nat.le_of_lt hap)] at h1
    rw [Nat.add_comm 2 (p - a)] at h1
    exact Nat.lt_of_succ_le h1
  have hlu : l1Norm p (fun i => if i = p - 1 then (1 : Int) else 0) = 1 :=
    (balMul_l1_sharp ha2 h2ap).1
  have hv_bd : ∀ j, j < p → ((if j = 1 ∨ j = a + 1 ∨ j = p - a + 1 then (1 : Int) else 0)).natAbs ≤ 1 := by
    intro j _
    by_cases h : j = 1 ∨ j = a + 1 ∨ j = p - a + 1
    · rw [ite_pos_b h]; decide
    · rw [ite_neg_b h]; decide
  have hcoord : (balMul p a (fun i => if i = p - 1 then (1 : Int) else 0)
      (fun j => if j = 1 ∨ j = a + 1 ∨ j = p - a + 1 then (1 : Int) else 0) a).natAbs = 3 := by
    unfold balMul balFold
    rw [ite_neg_b (Nat.lt_irrefl a), ite_pos_b (by rw [Nat.two_mul]; exact Nat.lt_add_of_pos_right ha_pos)]
    rw [polyConv_monomial_b hp1_lt, polyConv_monomial_b hp1_lt, polyConv_monomial_b hp1_lt, polyConv_monomial_b hp1_lt]
    -- Four indices: `a`, `p + a`, `p + a - a = p`, `2p - 2a + a = 2p - a`:
    have h_a_lt : a < p - 1 := by
      have h1 : a + 1 < p := ha1_lt_p
      exact Nat.lt_sub_of_add_lt h1
    have h1_neg : ¬ (p - 1 ≤ a ∧ a - (p - 1) < p) := fun h => Nat.not_le_of_gt h_a_lt h.1
    have h_pa_ge : p - 1 ≤ p + a := Nat.le_trans (Nat.sub_le p 1) (Nat.le_add_right p a)
    have h_pa_sub : p + a - (p - 1) = a + 1 := by
      have : (p - 1) + (a + 1) = p + a := by
        rw [← Nat.add_assoc, Nat.add_right_comm, Nat.sub_add_cancel hp_pos]
      rw [← this, Nat.add_sub_cancel_left]
    have h_p_eq : p + a - a = p := Nat.add_sub_cancel p a
    have h_p_ge : p - 1 ≤ p := Nat.sub_le p 1
    have h_p_sub : p - (p - 1) = 1 := Nat.sub_sub_self hp_pos
    have h_2pa_eq : 2 * p - 2 * a + a = 2 * p - a := by
      have hle2a : 2 * a ≤ 2 * p := Nat.le_of_lt (Nat.lt_trans h2ap (by rw [Nat.two_mul]; exact Nat.lt_add_of_pos_right hp_pos))
      have hle_a : a ≤ 2 * p := Nat.le_trans (by rw [Nat.two_mul]; exact Nat.le_add_right a a) hle2a
      have h1 : 2 * p - 2 * a + a + a = 2 * p - a + a := by
        rw [Nat.add_assoc, ← Nat.two_mul, Nat.sub_add_cancel hle2a, Nat.sub_add_cancel hle_a]
      exact Nat.add_right_cancel h1
    have htarget : (p - 1) + (p - a + 1) = 2 * p - a := by
      have h1 : (p - 1) + (p - a + 1) = p + (p - a) := by
        rw [← Nat.add_assoc, Nat.add_right_comm (p - 1) (p - a) 1, Nat.sub_add_cancel hp_pos, Nat.add_comm]
      rw [h1, ← Nat.add_sub_assoc (Nat.le_of_lt hap) p, ← Nat.two_mul]
    have h_2pa_ge : p - 1 ≤ 2 * p - a := by rw [← htarget]; exact Nat.le_add_right _ _
    have h_2pa_sub : 2 * p - a - (p - 1) = p - a + 1 := by rw [← htarget, Nat.add_sub_cancel_left]
    rw [h_p_eq, h_2pa_eq, ite_neg_b h1_neg,
        ite_pos_b ⟨h_pa_ge, by rw [h_pa_sub]; exact ha1_lt_p⟩, h_pa_sub,
        ite_pos_b (Or.inr (Or.inl rfl)),
        ite_pos_b ⟨h_p_ge, by rw [h_p_sub]; exact h1_lt_p⟩, h_p_sub,
        ite_pos_b (Or.inl rfl),
        ite_pos_b ⟨h_2pa_ge, by rw [h_2pa_sub]; exact hpa1_lt_p⟩, h_2pa_sub,
        ite_pos_b (Or.inr (Or.inr rfl))]
    decide
  exact ⟨hlu, hv_bd, hcoord⟩

/-- info: 'BalancedTrinomialPhaseTransition.balMul_linf_sharp' depends on axioms: [propext] -/
#guard_msgs in #print axioms balMul_linf_sharp

/-- Length-`N` integer negacyclic convolution in `ℤ[t]/(t^N + 1)`:
    when `u, v` are zero-padded from degree `< p` and `2p - 1 ≤ N` (e.g., `p = 251`, `N = 512`),
    zero negacyclic wrap-around occurs over `ℤ`, so this matches `polyConv p u v` identically on `0 .. N - 1`. -/
def negacyclicConv (N : Nat) (u v : Nat → Int) (m : Nat) : Int :=
  zSum N (fun i =>
    if i ≤ m then u i * v (m - i)
    else -(u i * v (N + m - i)))

/-- **THEOREM 2.4 (Exact Soundness of Zero-Padded Length-`N` Integer Negacyclic Convolution + `balFold`):**
    Whenever `2p ≤ N + 1` (e.g., `p = 251, a = 96, N = 512`, since `2·251 = 502 ≤ 513`) and
    `u, v` are zero-padded outside `0 .. p - 1`, length-`N` integer negacyclic convolution
    followed by `balFold p a` computes `balMul p a u v` identically in `ℤ[t]/(t^p - t^a - 1)`.
    (Finite-field NTT butterflies mod `Q = 16760833` and Montgomery/Barrett reductions are verified separately in C/Python.) -/
theorem ntt_acyclic_fold_exact {p a N : Nat} (hN : 2 * p ≤ N + 1)
    {u v : Nat → Int} (hu0 : ∀ i, p ≤ i → u i = 0) (hv0 : ∀ j, p ≤ j → v j = 0) :
    ∀ k, k < p → balFold p a (fun m => if m < N then negacyclicConv N u v m else 0) k = balMul p a u v k := by
  have hp_le_N : p ≤ N := by
    have h1 : p + p ≤ N + 1 := by rw [← Nat.two_mul]; exact hN
    cases p with
    | zero => exact Nat.zero_le N
    | succ p' =>
      have : (p' + 1) + p' ≤ N := Nat.le_of_succ_le_succ (by rw [Nat.add_succ] at h1; exact h1)
      exact Nat.le_trans (Nat.le_add_right (p' + 1) p') this
  have hconv_eq : ∀ m, (if m < N then negacyclicConv N u v m else 0) = polyConv p u v m := fun m => by
    by_cases hmN : m < N
    · rw [ite_pos_b hmN]
      unfold negacyclicConv polyConv
      -- Split `zSum N` at `p` (`N = p + (N - p)`): every `i ≥ p` has `u i = 0`!
      have hsplit : ∀ (m1 m2 : Nat) (f : Nat → Int), zSum (m1 + m2) f = zSum m1 f + zSum m2 (fun j => f (m1 + j)) := by
        intro m1 m2 f; induction m2 with
        | zero => rw [Nat.add_zero]; exact (Int.add_zero _).symm
        | succ t iht =>
          rw [Nat.add_succ]; change zSum (m1 + t) f + f (m1 + t) = zSum m1 f + (zSum t (fun j => f (m1 + j)) + f (m1 + t))
          rw [iht, Int.add_assoc]
      have hsp := hsplit p (N - p) (fun i =>
        if i ≤ m then u i * v (m - i) else -(u i * v (N + m - i)))
      rw [Nat.add_sub_of_le hp_le_N] at hsp
      rw [hsp]
      have htail0 : zSum (N - p) (fun j =>
          if p + j ≤ m then u (p + j) * v (m - (p + j)) else -(u (p + j) * v (N + m - (p + j)))) = 0 :=
        zSum_zero_b (N - p) _ (fun j _ => by
          have hzero : u (p + j) = 0 := hu0 (p + j) (Nat.le_add_right p j)
          by_cases hc : p + j ≤ m
          · rw [ite_pos_b hc, hzero, Int.zero_mul]
          · rw [ite_neg_b hc, hzero, Int.zero_mul]; rfl)
      rw [htail0, Int.add_zero]
      refine zSum_congr_b p _ _ (fun i hi => ?_)
      by_cases him : i ≤ m
      · rw [ite_pos_b him]
        by_cases hltp : m - i < p
        · rw [ite_pos_b ⟨him, hltp⟩]
        · rw [ite_neg_b (fun hc => hltp hc.2), hv0 (m - i) (Nat.le_of_not_lt hltp), Int.mul_zero]
      · rw [ite_neg_b him, ite_neg_b (fun hc => him hc.1)]
        have hgep : p ≤ N + m - i := by
          have h1 : i + p ≤ N + m := by
            have : i + p < p + p := Nat.add_lt_add_right hi p
            have h2 : i + p ≤ 2 * p - 1 := by
              rw [Nat.two_mul]; exact Nat.le_sub_one_of_lt this
            have h3 : 2 * p - 1 ≤ N := Nat.sub_le_of_le_add hN
            exact Nat.le_trans (Nat.le_trans h2 h3) (Nat.le_add_right N m)
          exact Nat.le_sub_of_add_le (by rw [Nat.add_comm]; exact h1)
        rw [hv0 (N + m - i) hgep, Int.mul_zero]; rfl
    · rw [ite_neg_b hmN]
      have hge : 2 * p - 1 ≤ m := Nat.le_trans (Nat.sub_le_of_le_add hN) (Nat.le_of_not_lt hmN)
      exact (polyConv_zero_ge_b p u v hge).symm
  intro k _
  exact balFold_congr_b p a hconv_eq k

/-- info: 'BalancedTrinomialPhaseTransition.ntt_acyclic_fold_exact' depends on axioms: [propext] -/
#guard_msgs in #print axioms ntt_acyclic_fold_exact

/-- Concrete instantiation for the Crown-Jewel ring `t²⁵¹ - t⁹⁶ - 1` with 512-point negacyclic NTT (`2·251 = 502 ≤ 513`). -/
theorem crown251_ntt512_fold_exact {u v : Nat → Int}
    (hu0 : ∀ i, 251 ≤ i → u i = 0) (hv0 : ∀ j, 251 ≤ j → v j = 0) :
    ∀ k, k < 251 → balFold 251 96 (fun m => if m < 512 then negacyclicConv 512 u v m else 0) k = balMul 251 96 u v k :=
  ntt_acyclic_fold_exact (by decide : 2 * 251 ≤ 512 + 1) hu0 hv0

/-- info: 'BalancedTrinomialPhaseTransition.crown251_ntt512_fold_exact' depends on axioms: [propext] -/
#guard_msgs in #print axioms crown251_ntt512_fold_exact

/-! ============================================================================
## PART III — GENERIC RANK-`k` ZERO-FAILURE POST-CYCLOTOMIC MODULE-LWE
##            (`Chiral-ZF-753 / 1004 / 1255`) CORE PKE — ZERO KEYGEN INVERSION!
============================================================================ -/

/-- A rank-`k` vector of ring elements in `R_{p,a}^k`. -/
abbrev PolyVec := Nat → (Nat → Int)

/-- A `k × k` matrix of ring elements in `R_{p,a}^{k × k}`. -/
abbrev PolyMat := Nat → Nat → (Nat → Int)

/-- Module inner product `⟨u, v⟩ = ∑_{i < k} u_i · v_i` in `R_{p,a}`. -/
def modDot (p a k : Nat) (u v : PolyVec) (t : Nat) : Int :=
  zSum k (fun i => balMul p a (u i) (v i) t)

/-- Matrix-vector product `(A s)_i = ∑_{j < k} A_{i,j} · s_j` in `R_{p,a}^k`. -/
def modMatVec (p a k : Nat) (A : PolyMat) (s : PolyVec) : PolyVec :=
  fun i => modDot p a k (A i) s

/-- Transpose matrix-vector product `(A^T r)_j = ∑_{i < k} A_{i,j} · r_i` in `R_{p,a}^k`. -/
def modMatTVec (p a k : Nat) (A : PolyMat) (r : PolyVec) : PolyVec :=
  fun j => modDot p a k (fun i => A i j) r

/-- Canonical representative of `x` modulo `q` in `{0, ..., q - 1}`. -/
def canonMod (q : Nat) (x : Int) : Nat :=
  (x % Int.ofNat q).toNat

/-- Exact `Compress₁` single-bit decoder matching `tools/chiral-c/chiral.c`:
    `Compress₁(d) = ⌊(2·(d mod q) + ⌊q/2⌋) / q⌋ mod 2`. -/
def compress1 (q : Nat) (x : Int) : Nat :=
  ((2 * canonMod q x + q / 2) / q) % 2

/-- **Zero-Inversion Module-LWE KeyGen:** `pk = (A s + e) mod q` in canonical `[0, q-1]`.
    Unlike Streamlined NTRU Prime, zero polynomial inversion in `R/q` or `R/3` is required. -/
def zfKeyGen (p a q k : Nat) (A : PolyMat) (s e : PolyVec) : PolyVec :=
  fun i t => Int.ofNat (canonMod q (modMatVec p a k A s i t + e i t))

/-- **Module-LWE Core PKE Encryption (aligned with `chiral.c`):**
    `u = (A^T r + e₁) mod q`, `v = (⟨pk, r⟩ + e₂ + ⌈q/2⌉ · m) mod q`. -/
def zfEncrypt (p a q k : Nat) (A : PolyMat) (pk r e1 : PolyVec) (e2 : Nat → Int) (m : Nat → Nat) :
    PolyVec × (Nat → Int) :=
  (fun j t => Int.ofNat (canonMod q (modMatTVec p a k A r j t + e1 j t)),
   fun t => Int.ofNat (canonMod q (modDot p a k pk r t + e2 t + Int.ofNat ((q + 1) / 2) * Int.ofNat (m t))))

/-- **Module-LWE Core PKE Decryption (aligned with `chiral.c`):**
    `m' = Compress₁(v - ⟨s, u⟩)`. -/
def zfDecrypt (p a q k : Nat) (s : PolyVec) (ct : PolyVec × (Nat → Int)) (t : Nat) : Nat :=
  compress1 q (ct.2 t - modDot p a k s ct.1 t)

private theorem canonMod_zModEq_b {q : Nat} (hq : 0 < q) (x : Int) :
    zModEq q (Int.ofNat (canonMod q x)) x := by
  unfold canonMod
  have hnn : 0 ≤ x % Int.ofNat q := Int.emod_nonneg x (by intro h; exact Nat.ne_of_gt hq (Int.ofNat.inj h))
  have hto : Int.ofNat (x % Int.ofNat q).toNat = x % Int.ofNat q := Int.toNat_of_nonneg hnn
  rw [hto]
  refine ⟨-(x / Int.ofNat q), ?_⟩
  have hdm : Int.ofNat q * (x / Int.ofNat q) + x % Int.ofNat q = x := Int.mul_ediv_add_emod x (Int.ofNat q)
  rw [Int.mul_neg]
  have h1 : x % Int.ofNat q = x - Int.ofNat q * (x / Int.ofNat q) := by
    have h := congrArg (fun t => t - Int.ofNat q * (x / Int.ofNat q)) hdm
    rw [Int.add_comm (Int.ofNat q * (x / Int.ofNat q)), Int.add_sub_cancel] at h
    exact h
  rw [h1, Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.add_comm x, Int.add_assoc, Int.add_right_neg, Int.add_zero]

private theorem canonMod_eq_of_zModEq_lt_b {q r : Nat} (hr : r < q) {x : Int}
    (hz : zModEq q x (Int.ofNat r)) : canonMod q x = r := by
  unfold canonMod
  rcases hz with ⟨k, hk⟩
  have hx : x = Int.ofNat r + Int.ofNat q * k := by
    have h := congrArg (fun t => t + Int.ofNat r) hk
    rw [Int.sub_add_cancel, Int.add_comm] at h; exact h
  rw [hx, Int.add_mul_emod_self_left]
  have hmod : Int.ofNat r % Int.ofNat q = Int.ofNat (r % q) := rfl
  rw [hmod, Nat.mod_eq_of_lt hr]; rfl

private theorem nat_div_eq_of_bounds_b {q a n : Nat} (hq : 0 < q) (hlo : a * q ≤ n) (hhi : n < (a + 1) * q) :
    n / q = a := by
  have hsplit : n = n - a * q + a * q := (Nat.sub_add_cancel hlo).symm
  have hrem_lt : n - a * q < q := by
    rw [Nat.succ_mul] at hhi
    exact Nat.sub_lt_left_of_lt_add hlo hhi
  rw [hsplit, Nat.add_mul_div_right _ _ hq, Nat.div_eq_of_lt hrem_lt, Nat.zero_add]

private theorem modDot_modEq_b {p a q k : Nat} {u1 u2 v1 v2 : PolyVec}
    (hu : ∀ i, i < k → ringModEq p q (u1 i) (u2 i))
    (hv : ∀ i, i < k → ringModEq p q (v1 i) (v2 i)) (t : Nat) :
    zModEq q (modDot p a k u1 v1 t) (modDot p a k u2 v2 t) :=
  zModEq_zSum_b k _ _ (fun i hi => balMul_modEq (hu i hi) (hv i hi) t)

private theorem modDot_bilinear_cancel {p a k : Nat} (ha2 : 2 ≤ a) (h2ap : 2 * a < p)
    (A : PolyMat) (s r : PolyVec) {t : Nat} (ht : t < p) :
    modDot p a k (modMatVec p a k A s) r t = modDot p a k s (modMatTVec p a k A r) t := by
  change (zSum k fun i => balMul p a (fun x => zSum k fun j => balMul p a (A i j) (s j) x) (r i) t) =
         (zSum k fun j => balMul p a (s j) (fun x => zSum k fun i => balMul p a (A i j) (r i) x) t)
  have hL : zSum k (fun i => balMul p a (fun x => zSum k (fun j => balMul p a (A i j) (s j) x)) (r i) t) =
            zSum k (fun i => zSum k (fun j => balMul p a (balMul p a (A i j) (s j)) (r i) t)) :=
    zSum_congr_b k _ _ (fun i _ => balMul_zSum_left_b p a k (fun j => balMul p a (A i j) (s j)) (r i) t)
  have hR : zSum k (fun j => balMul p a (s j) (fun x => zSum k (fun i => balMul p a (A i j) (r i) x)) t) =
            zSum k (fun j => zSum k (fun i => balMul p a (s j) (balMul p a (A i j) (r i)) t)) :=
    zSum_congr_b k _ _ (fun j _ => by
      rw [balMul_comm, balMul_zSum_left_b]
      exact zSum_congr_b k _ _ (fun i _ => balMul_comm p a _ (s j) t))
  rw [hL, hR, zSum_swap_b]
  refine zSum_congr_b k _ _ (fun j _ => zSum_congr_b k _ _ (fun i _ => ?_))
  rw [balMul_congr p a (fun x _ => balMul_comm p a (A i j) (s j) x) (fun _ _ => rfl),
      balMul_assoc ha2 h2ap (s j) (A i j) (r i) ht]

/-- **THEOREM 3.1 (Exact Algebraic Cancellation for Balanced-Trinomial Module-LWE):**
    For all `2 ≤ a`, `2a < p`, all positive moduli `q`, all module ranks `k`, and all inputs:
    `v - ⟨s, u⟩ ≡ (⟨e, r⟩ - ⟨s, e₁⟩ + e₂) + ⌈q/2⌉ · m (mod q)` on every coordinate `t < p`. -/
theorem chiral_mlwe_algebraic_cancellation {p a q k : Nat} (ha2 : 2 ≤ a) (h2ap : 2 * a < p) (hq : 0 < q)
    (A : PolyMat) (s e r e1 : PolyVec) (e2 : Nat → Int) (m : Nat → Nat) {t : Nat} (ht : t < p) :
    let pk := zfKeyGen p a q k A s e
    let ct := zfEncrypt p a q k A pk r e1 e2 m
    zModEq q (ct.2 t - modDot p a k s ct.1 t)
      (modDot p a k e r t - modDot p a k s e1 t + e2 t + Int.ofNat ((q + 1) / 2) * Int.ofNat (m t)) := by
  dsimp only [zfKeyGen, zfEncrypt]
  have hpk_eq : ∀ i, i < k → ringModEq p q (fun x => Int.ofNat (canonMod q (modMatVec p a k A s i x + e i x)))
      (ringAdd (modMatVec p a k A s i) (e i)) :=
    fun i _ x _ => canonMod_zModEq_b hq _
  have hu_eq : ∀ j, j < k → ringModEq p q (fun x => Int.ofNat (canonMod q (modMatTVec p a k A r j x + e1 j x)))
      (ringAdd (modMatTVec p a k A r j) (e1 j)) :=
    fun j _ x _ => canonMod_zModEq_b hq _
  have hv_mod : zModEq q
      (Int.ofNat (canonMod q (modDot p a k (fun i x => Int.ofNat (canonMod q (modMatVec p a k A s i x + e i x))) r t + e2 t + Int.ofNat ((q + 1) / 2) * Int.ofNat (m t))))
      (modDot p a k (fun i => ringAdd (modMatVec p a k A s i) (e i)) r t + e2 t + Int.ofNat ((q + 1) / 2) * Int.ofNat (m t)) :=
    zModEq_trans_b (canonMod_zModEq_b hq _)
      (zModEq_add_b (zModEq_add_b (modDot_modEq_b hpk_eq (fun i _ x _ => zModEq_refl_b q _) t) (zModEq_refl_b q _))
                    (zModEq_refl_b q _))
  have hsu_mod : zModEq q
      (modDot p a k s (fun j x => Int.ofNat (canonMod q (modMatTVec p a k A r j x + e1 j x))) t)
      (modDot p a k s (fun j => ringAdd (modMatTVec p a k A r j) (e1 j)) t) :=
    modDot_modEq_b (fun j _ x _ => zModEq_refl_b q _) hu_eq t
  have hsub := zModEq_sub_b hv_mod hsu_mod
  have hL_split : modDot p a k (fun i => ringAdd (modMatVec p a k A s i) (e i)) r t =
      modDot p a k (modMatVec p a k A s) r t + modDot p a k e r t := by
    dsimp only [modDot]
    rw [← zSum_add_b]
    exact zSum_congr_b k _ _ (fun i _ => balMul_add_left p a _ _ _ t)
  have hR_split : modDot p a k s (fun j => ringAdd (modMatTVec p a k A r j) (e1 j)) t =
      modDot p a k s (modMatTVec p a k A r) t + modDot p a k s e1 t := by
    dsimp only [modDot]
    rw [← zSum_add_b]
    exact zSum_congr_b k _ _ (fun j _ => balMul_add_right p a _ _ _ t)
  rw [hL_split, hR_split, modDot_bilinear_cancel ha2 h2ap A s r ht] at hsub
  have hcancel : ∀ (X E1 E2 Y Z : Int), ((X + E1) + Y + Z) - (X + E2) = (E1 - E2) + Y + Z := fun X E1 E2 Y Z => by
    rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg (a := E1), Int.neg_add,
        Int.add_assoc X E1 Y, Int.add_assoc X (E1 + Y) Z, Int.add_comm X,
        Int.add_assoc ((E1 + Y) + Z) X, ← Int.add_assoc X (-X), Int.add_right_neg, Int.zero_add,
        Int.add_assoc E1 Y Z, Int.add_assoc E1 (Y + Z) (-E2), Int.add_comm (Y + Z) (-E2),
        ← Int.add_assoc E1 (-E2), ← Int.add_assoc (E1 + -E2) Y Z]
  rw [hcancel] at hsub
  exact hsub

/-- info: 'BalancedTrinomialPhaseTransition.chiral_mlwe_algebraic_cancellation' depends on axioms: [propext] -/
#guard_msgs in #print axioms chiral_mlwe_algebraic_cancellation

private theorem compress1_odd_core {h B : Nat} (hmargin : 4 * B + 2 ≤ 2 * h + 1)
    {d noise : Int} {bit : Nat}
    (hd : zModEq (2 * h + 1) d (noise + Int.ofNat (h + 1) * Int.ofNat bit))
    (hnoise : noise.natAbs ≤ B) (hbit : bit = 0 ∨ bit = 1) :
    ((2 * canonMod (2 * h + 1) d + h) / (2 * h + 1)) % 2 = bit := by
  have hq_pos : 0 < 2 * h + 1 := Nat.succ_pos _
  have h2B_lt_h : 2 * B < h := by
    cases Nat.lt_or_ge (2 * B) h with
    | inl hlt => exact hlt
    | inr hge =>
      have h1 : 2 * h ≤ 4 * B := by
        have := Nat.mul_le_mul_left 2 hge; rw [← Nat.mul_assoc] at this; exact this
      have h2 : 2 * h + 2 ≤ 4 * B + 2 := Nat.add_le_add_right h1 2
      exact False.elim (Nat.not_lt_of_ge hmargin (Nat.lt_of_lt_of_le (Nat.lt_succ_self (2 * h + 1)) h2))
  have hB_le_h : B ≤ h := Nat.le_trans (Nat.le_mul_of_pos_left B (by decide)) (Nat.le_of_lt h2B_lt_h)
  have hh_lt_q : h < 2 * h + 1 := by
    rw [Nat.two_mul, Nat.add_assoc]; exact Nat.lt_add_of_pos_right (Nat.succ_pos h)
  have hB_lt_q : B < 2 * h + 1 := Nat.lt_of_le_of_lt hB_le_h hh_lt_q
  cases hbit with
  | inl h0 =>
    subst h0
    change zModEq (2 * h + 1) d (noise + Int.ofNat (h + 1) * 0) at hd
    rw [Int.mul_zero, Int.add_zero] at hd
    cases hne : noise with
    | ofNat n =>
      rw [hne] at hd hnoise
      have hn_lt_q : n < 2 * h + 1 := Nat.lt_of_le_of_lt hnoise hB_lt_q
      rw [canonMod_eq_of_zModEq_lt_b hn_lt_q hd]
      have hhi : 2 * n + h < 2 * h + 1 := by
        have h1 : 2 * n < h := Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 2 hnoise) h2B_lt_h
        have h2 : 2 * n + h < h + h := Nat.add_lt_add_right h1 h
        rw [← Nat.two_mul] at h2
        exact Nat.lt_trans h2 (Nat.lt_succ_self _)
      rw [Nat.div_eq_of_lt hhi]
    | negSucc m =>
      rw [hne] at hd hnoise
      change m + 1 ≤ B at hnoise
      have hm1_lt_q : m + 1 < 2 * h + 1 := Nat.lt_of_le_of_lt hnoise hB_lt_q
      have hrem_lt : (2 * h + 1) - (m + 1) < 2 * h + 1 := Nat.sub_lt hq_pos (Nat.succ_pos m)
      have hz_rem : zModEq (2 * h + 1) d (Int.ofNat ((2 * h + 1) - (m + 1))) := by
        refine zModEq_trans_b hd ⟨-1, ?_⟩
        rw [Int.mul_neg, Int.mul_one]
        have hneg : Int.negSucc m = -(Int.ofNat (m + 1)) := rfl
        rw [hneg, Int.sub_eq_add_neg, ← Int.neg_add]
        exact congrArg Neg.neg (congrArg Int.ofNat (Nat.add_sub_of_le (Nat.le_of_lt hm1_lt_q)))
      rw [canonMod_eq_of_zModEq_lt_b hrem_lt hz_rem]
      have hlo : 2 * (2 * h + 1) ≤ 2 * ((2 * h + 1) - (m + 1)) + h := by
        have h2m_le : 2 * (m + 1) ≤ h := Nat.le_of_lt (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 2 hnoise) h2B_lt_h)
        have h1 : 2 * ((2 * h + 1) - (m + 1)) + 2 * (m + 1) = 2 * (2 * h + 1) := by
          rw [← Nat.mul_add, Nat.sub_add_cancel (Nat.le_of_lt hm1_lt_q)]
        rw [← h1]; exact Nat.add_le_add_left h2m_le _
      have hhi : 2 * ((2 * h + 1) - (m + 1)) + h < (2 + 1) * (2 * h + 1) := by
        have h1 : 2 * ((2 * h + 1) - (m + 1)) ≤ 2 * (2 * h + 1) := Nat.mul_le_mul_left 2 (Nat.sub_le _ _)
        rw [show (2 + 1) * (2 * h + 1) = 2 * (2 * h + 1) + (2 * h + 1) from Nat.succ_mul 2 _]
        exact Nat.lt_of_le_of_lt (Nat.add_le_add_right h1 h) (Nat.add_lt_add_left hh_lt_q _)
      rw [nat_div_eq_of_bounds_b hq_pos hlo hhi]
  | inr h1 =>
    subst h1
    change zModEq (2 * h + 1) d (noise + Int.ofNat (h + 1) * 1) at hd
    rw [Int.mul_one] at hd
    cases hne : noise with
    | ofNat n =>
      rw [hne] at hd hnoise
      have h2n : 2 * n < h := Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 2 hnoise) h2B_lt_h
      have hn_lt_h : n < h := Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_left n (by decide)) h2n
      have hr_lt : n + (h + 1) < 2 * h + 1 := by
        rw [Nat.two_mul, ← Nat.add_assoc n h 1]
        exact Nat.add_lt_add_right (Nat.add_lt_add_right hn_lt_h h) 1
      rw [canonMod_eq_of_zModEq_lt_b hr_lt hd]
      have hlo : 1 * (2 * h + 1) ≤ 2 * (n + (h + 1)) + h := by
        rw [Nat.one_mul, Nat.mul_add, Nat.mul_add]
        have h0 : 2 * h + 1 ≤ 2 * h + 2 * 1 := Nat.add_le_add_left (by decide) _
        exact Nat.le_trans (Nat.le_trans h0 (Nat.le_add_left _ (2 * n))) (Nat.le_add_right _ h)
      have hhi : 2 * (n + (h + 1)) + h < (1 + 1) * (2 * h + 1) := by
        have hL : 2 * (n + (h + 1)) + h = (2 * h + 1) + (2 * n + h + 1) := by
          rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]
          rw [← Nat.add_assoc (2 * h) 1 1, Nat.add_left_comm (2 * n) (2 * h + 1) 1,
              Nat.add_assoc (2 * h + 1) (2 * n + 1) h,
              Nat.add_right_comm (2 * n) 1 h]
        rw [hL, show (1 + 1) * (2 * h + 1) = (2 * h + 1) + (2 * h + 1) from Nat.two_mul _]
        refine Nat.add_lt_add_left ?_ (2 * h + 1)
        have h2 : 2 * n + h + 1 < h + h + 1 := Nat.add_lt_add_right (Nat.add_lt_add_right h2n h) 1
        rw [← Nat.two_mul] at h2; exact h2
      rw [nat_div_eq_of_bounds_b hq_pos hlo hhi]
    | negSucc m =>
      rw [hne] at hd hnoise
      change m + 1 ≤ B at hnoise
      have hm1_le_h : m + 1 ≤ h := Nat.le_trans hnoise hB_le_h
      have hm1_le_h1 : m + 1 ≤ h + 1 := Nat.le_trans hm1_le_h (Nat.le_succ h)
      have hle_h : (h + 1) - (m + 1) ≤ h := by rw [Nat.succ_sub_succ]; exact Nat.sub_le h m
      have hr_lt : (h + 1) - (m + 1) < 2 * h + 1 := Nat.lt_of_le_of_lt hle_h hh_lt_q
      have hadd_eq : Int.negSucc m + Int.ofNat (h + 1) = Int.ofNat ((h + 1) - (m + 1)) := by
        have h1 : Int.ofNat (m + 1) + Int.ofNat ((h + 1) - (m + 1)) = Int.ofNat (h + 1) :=
          congrArg Int.ofNat (Nat.add_sub_of_le hm1_le_h1)
        have hneg : Int.negSucc m = -(Int.ofNat (m + 1)) := rfl
        rw [hneg, ← h1, ← Int.add_assoc, Int.add_left_neg, Int.zero_add]
      rw [hadd_eq] at hd
      rw [canonMod_eq_of_zModEq_lt_b hr_lt hd]
      have hlo : 1 * (2 * h + 1) ≤ 2 * ((h + 1) - (m + 1)) + h := by
        rw [Nat.one_mul]
        have h2m : 2 * (m + 1) ≤ h := Nat.le_of_lt (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 2 hnoise) h2B_lt_h)
        have hsub : 2 * ((h + 1) - (m + 1)) + 2 * (m + 1) = 2 * (h + 1) := by
          rw [← Nat.mul_add, Nat.sub_add_cancel hm1_le_h1]
        have h1 : (2 * h + 1) + 2 * (m + 1) ≤ 2 * (h + 1) + h := by
          have : 2 * h + 1 ≤ 2 * (h + 1) := by rw [Nat.mul_add]; exact Nat.add_le_add_left (by decide) _
          exact Nat.add_le_add this h2m
        rw [← hsub, Nat.add_right_comm (2 * ((h + 1) - (m + 1))) (2 * (m + 1)) h] at h1
        exact Nat.le_of_add_le_add_right h1
      have hhi : 2 * ((h + 1) - (m + 1)) + h < (1 + 1) * (2 * h + 1) := by
        have h1 : 2 * ((h + 1) - (m + 1)) + h ≤ 2 * h + h := Nat.add_le_add_right (Nat.mul_le_mul_left 2 hle_h) h
        have h2 : 2 * h + h < (2 * h + 1) + (2 * h + 1) := Nat.add_lt_add (Nat.lt_succ_self _) hh_lt_q
        rw [show (1 + 1) * (2 * h + 1) = (2 * h + 1) + (2 * h + 1) from Nat.two_mul _]
        exact Nat.lt_of_le_of_lt h1 h2
      rw [nat_div_eq_of_bounds_b hq_pos hlo hhi]

private theorem compress1_exact_of_noise_bound {q B : Nat} (hq_odd : q % 2 = 1)
    (hmargin : 4 * B + 2 ≤ q) {d noise : Int} {bit : Nat}
    (hd : zModEq q d (noise + Int.ofNat ((q + 1) / 2) * Int.ofNat bit))
    (hnoise : noise.natAbs ≤ B) (hbit : bit = 0 ∨ bit = 1) :
    compress1 q d = bit := by
  have hdm : 2 * (q / 2) + 1 = q := by have h := Nat.div_add_mod q 2; rw [hq_odd] at h; exact h
  have hhalf_up : (q + 1) / 2 = q / 2 + 1 := by
    have hq1 : q + 1 = (q / 2 + 1) * 2 := by
      have h1 : (q / 2 + 1) * 2 = 2 * (q / 2) + 1 + 1 := by
        rw [Nat.mul_comm, Nat.mul_add, Nat.mul_one, show (2 : Nat) = 1 + 1 from rfl, ← Nat.add_assoc]
      exact Eq.trans (congrArg (· + 1) hdm.symm) h1.symm
    rw [hq1, Nat.mul_div_cancel _ (by decide : 0 < 2)]
  rw [hhalf_up] at hd
  unfold compress1
  generalize hh : q / 2 = h at hdm hd ⊢
  subst hdm
  exact compress1_odd_core hmargin hd hnoise hbit

/-- **THEOREM 3.2 (Generic Zero-Failure Post-Cyclotomic Module-LWE Core PKE Theorem):**
    For every balanced trinomial `t^p - t^a - 1` (`2 ≤ a`, `2a < p`), every odd modulus `q`,
    every module rank `k`, and every short-secret weight `w` satisfying `4 * (6 * k * w + 1) + 2 ≤ q`:
    with zero polynomial inversion in KeyGen, `Compress₁` decryption recovers every message bit
    `m(t) ∈ {0, 1}` with **100% deterministic zero decryption failures**. -/
theorem chiral_mlwe_zero_decryption_failure {p a q k w : Nat}
    (ha2 : 2 ≤ a) (h2ap : 2 * a < p) (hq_odd : q % 2 = 1)
    (hmargin : 4 * (6 * k * w + 1) + 2 ≤ q)
    (A : PolyMat) (s e r e1 : PolyVec) (e2 : Nat → Int) (m : Nat → Nat)
    (hs : ∀ i, i < k → l1Norm p (s i) ≤ w)
    (hr : ∀ i, i < k → l1Norm p (r i) ≤ w)
    (he : ∀ i, i < k → IsSmall p (e i))
    (he1 : ∀ i, i < k → IsSmall p (e1 i))
    (he2 : IsSmall p e2)
    (hm : ∀ t, t < p → m t = 0 ∨ m t = 1) :
    let pk := zfKeyGen p a q k A s e
    let ct := zfEncrypt p a q k A pk r e1 e2 m
    ∀ t, t < p → zfDecrypt p a q k s ct t = m t := by
  dsimp only
  intro t ht
  unfold zfDecrypt
  have hq_pos : 0 < q := by
    have h := Nat.div_add_mod q 2; rw [hq_odd] at h; rw [← h]; exact Nat.succ_pos _
  have hcancel := @chiral_mlwe_algebraic_cancellation p a q k ha2 h2ap hq_pos A s e r e1 e2 m t ht
  have hbd_er : (modDot p a k e r t).natAbs ≤ 3 * k * w := by
    unfold modDot
    have h1 := zSum_natAbs_le_b k (fun i => balMul p a (e i) (r i) t)
    have h2 : nSum k (fun i => (balMul p a (e i) (r i) t).natAbs) ≤ nSum k (fun _ => 3 * w) :=
      nSum_le_congr_b k _ _ (fun i hi => by
        rw [balMul_comm]
        have hb := @balMul_linf_bound p a 1 (r i) (e i) (he i hi) t
        rw [Nat.mul_one] at hb
        exact Nat.le_trans hb (Nat.mul_le_mul_left 3 (hr i hi)))
    rw [nSum_const_b, Nat.mul_left_comm, ← Nat.mul_assoc] at h2
    exact Nat.le_trans h1 h2
  have hbd_se1 : (modDot p a k s e1 t).natAbs ≤ 3 * k * w := by
    unfold modDot
    have h1 := zSum_natAbs_le_b k (fun i => balMul p a (s i) (e1 i) t)
    have h2 : nSum k (fun i => (balMul p a (s i) (e1 i) t).natAbs) ≤ nSum k (fun _ => 3 * w) :=
      nSum_le_congr_b k _ _ (fun i hi => by
        have hb := @balMul_linf_bound p a 1 (s i) (e1 i) (he1 i hi) t
        rw [Nat.mul_one] at hb
        exact Nat.le_trans hb (Nat.mul_le_mul_left 3 (hs i hi)))
    rw [nSum_const_b, Nat.mul_left_comm, ← Nat.mul_assoc] at h2
    exact Nat.le_trans h1 h2
  have hnoise_bd : (modDot p a k e r t - modDot p a k s e1 t + e2 t).natAbs ≤ 6 * k * w + 1 := by
    have h1 := Int.natAbs_add_le (modDot p a k e r t - modDot p a k s e1 t) (e2 t)
    have h2 : (modDot p a k e r t - modDot p a k s e1 t).natAbs ≤ 6 * k * w := by
      rw [Int.sub_eq_add_neg]
      have htri := Int.natAbs_add_le (modDot p a k e r t) (-(modDot p a k s e1 t))
      rw [Int.natAbs_neg] at htri
      have h6 : 3 * k * w + 3 * k * w = 6 * k * w := by
        rw [← Nat.add_mul, ← Nat.add_mul]
      rw [← h6]
      exact Nat.le_trans htri (Nat.add_le_add hbd_er hbd_se1)
    exact Nat.le_trans h1 (Nat.add_le_add h2 (he2 t ht))
  exact compress1_exact_of_noise_bound hq_odd hmargin hcancel hnoise_bd (hm t ht)

/-- info: 'BalancedTrinomialPhaseTransition.chiral_mlwe_zero_decryption_failure' depends on axioms: [propext] -/
#guard_msgs in #print axioms chiral_mlwe_zero_decryption_failure

/-- **THEOREM 3.3 (`Chiral-ZF-753` — `p=251, a=96, q=6337, k=3, w=87`):**
    100% deterministic zero decryption failures (`4·(6·3·87 + 1) + 2 = 6270 ≤ 6337`). -/
theorem chiral_zf_753_zero_failure
    (A : PolyMat) (s e r e1 : PolyVec) (e2 : Nat → Int) (m : Nat → Nat)
    (hs : ∀ i, i < 3 → l1Norm 251 (s i) ≤ 87) (hr : ∀ i, i < 3 → l1Norm 251 (r i) ≤ 87)
    (he : ∀ i, i < 3 → IsSmall 251 (e i)) (he1 : ∀ i, i < 3 → IsSmall 251 (e1 i))
    (he2 : IsSmall 251 e2) (hm : ∀ t, t < 251 → m t = 0 ∨ m t = 1) :
    let pk := zfKeyGen 251 96 6337 3 A s e
    let ct := zfEncrypt 251 96 6337 3 A pk r e1 e2 m
    ∀ t, t < 251 → zfDecrypt 251 96 6337 3 s ct t = m t :=
  chiral_mlwe_zero_decryption_failure (by decide) (by decide) (by decide) (by decide)
    A s e r e1 e2 m hs hr he he1 he2 hm

/-- info: 'BalancedTrinomialPhaseTransition.chiral_zf_753_zero_failure' depends on axioms: [propext] -/
#guard_msgs in #print axioms chiral_zf_753_zero_failure

/-- **THEOREM 3.4 (`Chiral-ZF-1004` — `p=251, a=96, q=6337, k=4, w=65`):**
    100% deterministic zero decryption failures (`4·(6·4·65 + 1) + 2 = 6246 ≤ 6337`). -/
theorem chiral_zf_1004_zero_failure
    (A : PolyMat) (s e r e1 : PolyVec) (e2 : Nat → Int) (m : Nat → Nat)
    (hs : ∀ i, i < 4 → l1Norm 251 (s i) ≤ 65) (hr : ∀ i, i < 4 → l1Norm 251 (r i) ≤ 65)
    (he : ∀ i, i < 4 → IsSmall 251 (e i)) (he1 : ∀ i, i < 4 → IsSmall 251 (e1 i))
    (he2 : IsSmall 251 e2) (hm : ∀ t, t < 251 → m t = 0 ∨ m t = 1) :
    let pk := zfKeyGen 251 96 6337 4 A s e
    let ct := zfEncrypt 251 96 6337 4 A pk r e1 e2 m
    ∀ t, t < 251 → zfDecrypt 251 96 6337 4 s ct t = m t :=
  chiral_mlwe_zero_decryption_failure (by decide) (by decide) (by decide) (by decide)
    A s e r e1 e2 m hs hr he he1 he2 hm

/-- info: 'BalancedTrinomialPhaseTransition.chiral_zf_1004_zero_failure' depends on axioms: [propext] -/
#guard_msgs in #print axioms chiral_zf_1004_zero_failure

/-- **THEOREM 3.5 (`Chiral-ZF-1255` — `p=251, a=96, q=6337, k=5, w=52`):**
    100% deterministic zero decryption failures (`4·(6·5·52 + 1) + 2 = 6246 ≤ 6337`). -/
theorem chiral_zf_1255_zero_failure
    (A : PolyMat) (s e r e1 : PolyVec) (e2 : Nat → Int) (m : Nat → Nat)
    (hs : ∀ i, i < 5 → l1Norm 251 (s i) ≤ 52) (hr : ∀ i, i < 5 → l1Norm 251 (r i) ≤ 52)
    (he : ∀ i, i < 5 → IsSmall 251 (e i)) (he1 : ∀ i, i < 5 → IsSmall 251 (e1 i))
    (he2 : IsSmall 251 e2) (hm : ∀ t, t < 251 → m t = 0 ∨ m t = 1) :
    let pk := zfKeyGen 251 96 6337 5 A s e
    let ct := zfEncrypt 251 96 6337 5 A pk r e1 e2 m
    ∀ t, t < 251 → zfDecrypt 251 96 6337 5 s ct t = m t :=
  chiral_mlwe_zero_decryption_failure (by decide) (by decide) (by decide) (by decide)
    A s e r e1 e2 m hs hr he he1 he2 hm

/-- info: 'BalancedTrinomialPhaseTransition.chiral_zf_1255_zero_failure' depends on axioms: [propext] -/
#guard_msgs in #print axioms chiral_zf_1255_zero_failure

/-! ============================================================================
## PART IV — MACHINE-CHECKED CROWN-JEWEL RING CERTIFICATION (`t²⁵¹ - t⁹⁶ - 1`)
##           GENERALIZED 2-FOLD KRONECKER FROBENIUS ENGINE + RABIN IRREDUCIBILITY
##           (`q = 5419`, `q = 6337`) + DEDEKIND `S₂₅₁` GALOIS RIGIDITY (`ℓ = 569`)
============================================================================ -/

/-- Coefficient vector of `t^p - t^a - 1` (`-1` at `0` and `a`, `0` elsewhere). -/
def balTrinomVecZ (p a : Nat) : VecZ p :=
  vecZOfFn p (fun i => if i.1 = 0 ∨ i.1 = a then -1 else 0)

/-- Monic integer polynomial `F_{p,a}(t) = t^p - t^a - 1 ∈ ℤ[t]` of exact degree `p`. -/
def balTrinomZPoly (p a : Nat) : BeyondTorsionAndCommutativity.ZPoly :=
  monicZPoly (balTrinomVecZ p a)

/-- Modular balanced trinomial `t^p - t^a - 1 ∈ 𝔽_q[t]`. -/
def balTrinomPM (p a q : Nat) : PolyMod :=
  pmSub q (pmPow q pmT p) (pmAdd q (pmPow q pmT a) [1])

/-- Packed Kronecker representation of `t^p + (ell - 1)·t^a + (ell - 1) ≡ t^p - t^a - 1 (mod ell)`. -/
def balTrinomKron (p a ell : Nat) : Nat :=
  fastPow KBase p + (ell - 1) * fastPow KBase a + (ell - 1)

private theorem dite_pos_b {α : Sort _} {c : Prop} [hdec : Decidable c] {t : c → α} {e : ¬ c → α} (h : c) :
    (if hc : c then t hc else e hc) = t h := by
  cases hdec with
  | isTrue _ => rfl
  | isFalse hn => exact False.elim (hn h)

private theorem dite_neg_b {α : Sort _} {c : Prop} [hdec : Decidable c] {t : c → α} {e : ¬ c → α} (h : ¬ c) :
    (if hc : c then t hc else e hc) = e h := by
  cases hdec with
  | isTrue hp => exact False.elim (h hp)
  | isFalse _ => rfl

private theorem nat_lt_of_mul_lt_mul_left_b {a b c : Nat} (h : a * b < a * c) : b < c := by
  cases Nat.lt_or_ge b c with
  | inl hlt => exact hlt
  | inr hge => exact False.elim (Nat.not_lt_of_ge (Nat.mul_le_mul_left a hge) h)

private theorem mul_lt_mul_of_lt_lt_b {a b c d : Nat} (h1 : a < c) (h2 : b < d) : a * b < c * d :=
  Nat.lt_of_le_of_lt (Nat.mul_le_mul_right b (Nat.le_of_lt h1))
    (Nat.mul_lt_mul_of_pos_left h2 (Nat.lt_of_le_of_lt (Nat.zero_le a) h1))

private theorem nat_beq_eq_true_b {a b : Nat} : (a == b) = true ↔ a = b :=
  ⟨Nat.eq_of_beq_eq_true, fun h => h ▸ Nat.beq_refl a⟩

private theorem nSum_zero_b : ∀ (n : Nat) (f : Nat → Nat), (∀ i, i < n → f i = 0) → nSum n f = 0
  | 0, _, _ => rfl
  | n + 1, f, h => by dsimp only [nSum]; rw [nSum_zero_b n f (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n)]

private theorem nSum_congr_b : ∀ (n : Nat) (f g : Nat → Nat), (∀ i, i < n → f i = g i) → nSum n f = nSum n g
  | 0, _, _, _ => rfl
  | n + 1, f, g, h => by dsimp only [nSum]; rw [nSum_congr_b n f g (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n)]

private theorem nSum_single_b : ∀ (n idx : Nat), idx < n → ∀ (f : Nat → Nat),
    (∀ i, i < n → i ≠ idx → f i = 0) → nSum n f = f idx
  | 0, _, h, _, _ => by cases h
  | n + 1, idx, hlt, f, hz => by
    dsimp only [nSum]
    cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hlt) with
    | inl hlt' =>
      rw [hz n (Nat.lt_succ_self n) (Nat.ne_of_gt hlt'), Nat.add_zero]
      exact nSum_single_b n idx hlt' f (fun i hi hne => hz i (Nat.lt_succ_of_lt hi) hne)
    | inr heq =>
      rw [nSum_zero_b n f (fun i hi => hz i (Nat.lt_succ_of_lt hi) (by rw [heq]; exact Nat.ne_of_lt hi)),
          Nat.zero_add, heq]

private theorem nSum_mod_congr_b (M : Nat) : ∀ (n : Nat) (f g : Nat → Nat),
    (∀ i, i < n → f i % M = g i % M) → nSum n f % M = nSum n g % M
  | 0, _, _, _ => rfl
  | n + 1, f, g, h => by
    change (nSum n f + f n) % M = (nSum n g + g n) % M
    rw [Nat.add_mod, nSum_mod_congr_b M n f g (fun i hi => h i (Nat.lt_succ_of_lt hi)),
        h n (Nat.lt_succ_self n), ← Nat.add_mod]

private theorem nSum_bound_b : ∀ (n bound : Nat) (f : Nat → Nat),
    (∀ i, i < n → f i ≤ bound) → nSum n f ≤ n * bound
  | 0, bound, _, _ => by change 0 ≤ 0 * bound; rw [Nat.zero_mul]; exact Nat.le_refl 0
  | n + 1, bound, f, h => by
    dsimp only [nSum]; rw [Nat.succ_mul]
    exact Nat.add_le_add (nSum_bound_b n bound f (fun i hi => h i (Nat.lt_succ_of_lt hi))) (h n (Nat.lt_succ_self n))

private theorem pmCoeff_ge_len_b : ∀ (L : PolyMod) (j : Nat), L.length ≤ j → pmCoeff L j = 0
  | [], _, _ => rfl
  | _ :: _, 0, h => by cases h
  | _ :: xs, j + 1, h => pmCoeff_ge_len_b xs j (Nat.le_of_succ_le_succ h)

private theorem pmCoeff_pmTrim_b (q : Nat) : ∀ (P : PolyMod) (j : Nat),
    pmCoeff (pmTrim q P) j = pmCoeff P j % q
  | [], _ => (Nat.zero_mod q).symm
  | c :: cs, j => by
    have hcons : pmTrim q (c :: cs) =
        match pmTrim q cs with
        | [] => match c % q with | 0 => [] | r + 1 => [r + 1]
        | t  => (c % q) :: t := rfl
    rw [hcons]
    cases htl : pmTrim q cs with
    | nil =>
      cases j with
      | zero => cases hcm : c % q with | zero => exact hcm.symm | succ _ => exact hcm.symm
      | succ j' =>
        have hih := pmCoeff_pmTrim_b q cs j'; rw [htl] at hih
        change pmCoeff (match c % q with | 0 => [] | r + 1 => [r + 1]) (j' + 1) = pmCoeff cs j' % q
        rw [← hih]; cases c % q with | zero => rfl | succ _ => rfl
    | cons _ _ =>
      cases j with
      | zero => rfl
      | succ j' => have hih := pmCoeff_pmTrim_b q cs j'; rw [htl] at hih; exact hih

private theorem pmCoeff_pmNeg_b (q : Nat) : ∀ (P : PolyMod) (j : Nat),
    pmCoeff (pmNeg q P) j = (q - pmCoeff P j % q) % q
  | [], _ => by change 0 = (q - 0 % q) % q; rw [Nat.zero_mod, Nat.sub_zero, Nat.mod_self]
  | c :: cs, j => by
    change pmCoeff (pmTrim q ((q - c % q) % q :: pmNeg q cs)) j = _
    rw [pmCoeff_pmTrim_b]
    cases j with
    | zero => change ((q - c % q) % q) % q = (q - c % q) % q; exact Nat.mod_mod _ _
    | succ j' =>
      change pmCoeff (pmNeg q cs) j' % q = (q - pmCoeff cs j' % q) % q
      rw [pmCoeff_pmNeg_b q cs j', Nat.mod_mod]

private theorem pmCoeff_pmSub_b (q : Nat) (P Q : PolyMod) (j : Nat) :
    pmCoeff (pmSub q P Q) j = (pmCoeff P j + (q - pmCoeff Q j % q) % q) % q := by
  unfold pmSub; rw [pmCoeff_pmAdd, pmCoeff_pmNeg_b]

private theorem pmCoeff_kronToPM_b (q p x j : Nat) :
    pmCoeff (kronToPM q p x) j = if j < p then limb x j % q else 0 := by
  unfold kronToPM; rw [pmCoeff_pmTrim_b, pmCoeff_kronToPMRaw]
  cases Nat.lt_or_ge j p with
  | inl hlt => rw [ite_pos_b hlt, Nat.mod_mod]
  | inr hge => rw [ite_neg_b (Nat.not_lt_of_ge hge), Nat.zero_mod]

private theorem pmCoeff_pmPow_pmT_b {q : Nat} (hq : 2 ≤ q) : ∀ (m j : Nat),
    pmCoeff (pmPow q pmT m) j = if j = m then 1 else 0
  | 0, j => by
    cases j with
    | zero => rfl
    | succ j' => change 0 = if j' + 1 = 0 then 1 else 0; rw [ite_neg_b (Nat.succ_ne_zero j')]
  | m + 1, j => by
    change pmCoeff (pmMul q (pmPow q pmT m) pmT) j = _
    rw [pmMul_comm, pmCoeff_pmMul]
    cases j with
    | zero =>
      change (0 + 0 * pmCoeff (pmPow q pmT m) 0) % q = if 0 = m + 1 then 1 else 0
      rw [Nat.zero_mul, Nat.add_zero, Nat.zero_mod, ite_neg_b (Nat.succ_ne_zero m).symm]
    | succ j' =>
      have haux : ∀ t : Nat, nSum (t + 2) (fun i => pmCoeff pmT i * pmCoeff (pmPow q pmT m) (j' + 1 - i)) =
          pmCoeff (pmPow q pmT m) j' := fun t => by
        induction t with
        | zero =>
          change (0 + 0 * _) + 1 * pmCoeff (pmPow q pmT m) (j' + 1 - 1) = _
          rw [Nat.zero_mul, Nat.add_zero, Nat.zero_add, Nat.one_mul, Nat.succ_sub_one]
        | succ s ihs => change nSum (s + 2) _ + 0 * _ = _; rw [ihs, Nat.zero_mul, Nat.add_zero]
      rw [haux j', pmCoeff_pmPow_pmT_b hq m j']
      by_cases hjm : j' = m
      · rw [ite_pos_b hjm, ite_pos_b (congrArg Nat.succ hjm), Nat.mod_eq_of_lt hq]
      · rw [ite_neg_b hjm, ite_neg_b (fun h => hjm (Nat.succ.inj h)), Nat.zero_mod]

private theorem pmCoeff_pmMul_pmPow_pmT_b {M : Nat} (hM : 2 ≤ M) (P : PolyMod) (m j : Nat) :
    pmCoeff (pmMul M P (pmPow M pmT m)) j = if j < m then 0 else pmCoeff P (j - m) % M := by
  rw [pmCoeff_pmMul]
  cases Nat.lt_or_ge j m with
  | inl hlt =>
    rw [ite_pos_b hlt]
    have hz : nSum (j + 1) (fun i => pmCoeff P i * pmCoeff (pmPow M pmT m) (j - i)) = 0 :=
      nSum_zero_b (j + 1) _ (fun i _ => by
        rw [pmCoeff_pmPow_pmT_b hM m (j - i), ite_neg_b (Nat.ne_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le j i) hlt)), Nat.mul_zero])
    rw [hz, Nat.zero_mod]
  | inr hge =>
    rw [ite_neg_b (Nat.not_lt_of_ge hge)]
    have hidx : j - m < j + 1 := Nat.lt_succ_of_le (Nat.sub_le j m)
    rw [nSum_single_b (j + 1) (j - m) hidx _ (fun i hi hne => by
      rw [pmCoeff_pmPow_pmT_b hM m (j - i)]
      have hne2 : j - i ≠ m := fun heq => hne (by
        have h1 : j = m + i := by rw [← heq, Nat.sub_add_cancel (Nat.le_of_lt_succ hi)]
        rw [h1, Nat.add_sub_cancel_left])
      rw [ite_neg_b hne2, Nat.mul_zero])]
    rw [Nat.sub_sub_self hge, pmCoeff_pmPow_pmT_b hM m m, ite_pos_b rfl, Nat.mul_one]

private theorem limb_recombine_b {lo hi m : Nat} (hlo : lo < KBase ^ m) (j : Nat) :
    limb (lo + KBase ^ m * hi) j = if j < m then limb lo j else limb hi (j - m) := by
  cases Nat.lt_or_ge j m with
  | inl hlt =>
    rw [ite_pos_b hlt]
    have h1 := limb_mod_pow (lo + KBase ^ m * hi) m j
    rw [ite_pos_b hlt] at h1
    have hmod : (lo + KBase ^ m * hi) % KBase ^ m = lo := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlo]
    rw [hmod] at h1; exact h1.symm
  | inr hge =>
    rw [ite_neg_b (Nat.not_lt_of_ge hge)]
    have h1 := limb_div_pow (lo + KBase ^ m * hi) m (j - m)
    rw [Nat.add_sub_of_le hge] at h1
    have hdiv : (lo + KBase ^ m * hi) / KBase ^ m = hi := by
      rw [Nat.add_mul_div_left _ _ (Nat.pow_pos KBase_pos), Nat.div_eq_of_lt hlo, Nat.zero_add]
    rw [hdiv] at h1; exact h1.symm

private theorem pmTrim_len_le_of_zero_above_b (M : Nat) : ∀ (P : PolyMod) (d : Nat),
    (∀ j, d ≤ j → pmCoeff P j % M = 0) → (pmTrim M P).length ≤ d
  | [], d, _ => Nat.zero_le d
  | c :: cs, 0, h => by
    have hcs : pmTrim M cs = [] := by
      have hlen := pmTrim_len_le_of_zero_above_b M cs 0 (fun j _ => h (j + 1) (Nat.zero_le _))
      cases ht : pmTrim M cs with | nil => rfl | cons _ _ => rw [ht] at hlen; cases hlen
    have hc0 : c % M = 0 := h 0 (Nat.le_refl 0)
    change (match pmTrim M cs with | [] => (match c % M with | 0 => [] | r + 1 => [r + 1]) | t => (c % M) :: t).length ≤ 0
    rw [hcs]; dsimp only; rw [hc0]; exact Nat.le_refl 0
  | c :: cs, d + 1, h => by
    have ih := pmTrim_len_le_of_zero_above_b M cs d (fun j hj => h (j + 1) (Nat.succ_le_succ hj))
    change (match pmTrim M cs with | [] => (match c % M with | 0 => [] | r + 1 => [r + 1]) | t => (c % M) :: t).length ≤ d + 1
    cases htl : pmTrim M cs with
    | nil => cases c % M with | zero => exact Nat.zero_le _ | succ _ => exact Nat.succ_le_succ (Nat.zero_le d)
    | cons _ _ => rw [htl] at ih; exact Nat.succ_le_succ ih

private theorem pmTrim_lead_nz_b {q : Nat} (hq : 0 < q) : ∀ (L : PolyMod),
    pmTrim q L = L → L ≠ [] → pmCoeff L (L.length - 1) ≠ 0 ∧ pmCoeff L (L.length - 1) < q
  | [], _, hne => False.elim (hne rfl)
  | x :: xs, ht, _ => by
    cases xs with
    | nil =>
      have h1 : pmTrim q [x] = match x % q with | 0 => [] | r + 1 => [r + 1] := rfl
      rw [h1] at ht
      cases hxm : x % q with
      | zero => rw [hxm] at ht; cases ht
      | succ r =>
        rw [hxm] at ht; injection ht with hxr
        have hlt := Nat.mod_lt x hq; rw [hxm] at hlt
        exact ⟨by change x ≠ 0; rw [← hxr]; exact Nat.succ_ne_zero r, by change x < q; rw [← hxr]; exact hlt⟩
    | cons y ys =>
      have hcons : pmTrim q (x :: y :: ys) =
          match pmTrim q (y :: ys) with
          | [] => match x % q with | 0 => [] | r + 1 => [r + 1]
          | t  => (x % q) :: t := rfl
      rw [hcons] at ht
      cases htb : pmTrim q (y :: ys) with
      | nil => rw [htb] at ht; cases hxm : x % q with | zero => rw [hxm] at ht; cases ht | succ _ => rw [hxm] at ht; cases ht
      | cons _ _ =>
        rw [htb] at ht; injection ht with _ htail
        exact pmTrim_lead_nz_b hq (y :: ys) (htb.trans htail) (fun h => by cases h)

private theorem pmCoeff_balTrinomPM {p a q : Nat} (ha1 : 1 ≤ a) (hap : a < p) (hq : 2 ≤ q) (j : Nat) :
    pmCoeff (balTrinomPM p a q) j = if j = p then 1 else if j = 0 ∨ j = a then q - 1 else 0 := by
  have hq0 : 0 < q := Nat.lt_of_lt_of_le (by decide : 0 < 2) hq
  have ha0 : a ≠ 0 := Nat.ne_of_gt ha1
  have hp0 : p ≠ 0 := Nat.ne_of_gt (Nat.lt_trans ha1 hap)
  unfold balTrinomPM
  rw [pmCoeff_pmSub_b, pmCoeff_pmPow_pmT_b hq p j, pmCoeff_pmAdd, pmCoeff_pmPow_pmT_b hq a j]
  have hc1 : pmCoeff [1] j = if j = 0 then 1 else 0 := by cases j with | zero => rfl | succ _ => rfl
  rw [hc1]
  by_cases hjp : j = p
  · rw [hjp, ite_pos_b rfl, ite_pos_b rfl, ite_neg_b (Nat.ne_of_gt hap), ite_neg_b hp0,
        Nat.add_zero, Nat.zero_mod, Nat.zero_mod, Nat.sub_zero, Nat.mod_self, Nat.add_zero, Nat.mod_eq_of_lt hq]
  · rw [ite_neg_b hjp, ite_neg_b hjp, Nat.zero_add]
    by_cases hj0 : j = 0
    · rw [hj0, ite_pos_b (Or.inl rfl), ite_neg_b ha0.symm, ite_pos_b rfl, Nat.zero_add,
          Nat.mod_eq_of_lt hq, Nat.mod_eq_of_lt hq, Nat.mod_mod,
          Nat.mod_eq_of_lt (Nat.sub_lt hq0 (by decide : 0 < 1))]
    · by_cases hja : j = a
      · rw [hja, ite_pos_b (Or.inr rfl), ite_pos_b rfl, ite_neg_b ha0, Nat.add_zero,
            Nat.mod_eq_of_lt hq, Nat.mod_eq_of_lt hq, Nat.mod_mod,
            Nat.mod_eq_of_lt (Nat.sub_lt hq0 (by decide : 0 < 1))]
      · rw [ite_neg_b hja, ite_neg_b hj0, ite_neg_b (fun h => h.elim hj0 hja),
            Nat.add_zero, Nat.zero_mod, Nat.zero_mod, Nat.sub_zero, Nat.mod_self, Nat.zero_mod]

private theorem balTrinomPM_monic_deg {p a q : Nat} (ha1 : 1 ≤ a) (hap : a < p) (hq : 2 ≤ q) :
    pmIsMonic q (balTrinomPM p a q) ∧ pmDeg (balTrinomPM p a q) = p := by
  have hlen_le : (balTrinomPM p a q).length ≤ p + 1 := by
    have htr : pmTrim q (balTrinomPM p a q) = balTrinomPM p a q := pmTrim_pmSub q _ _
    rw [← htr]
    refine pmTrim_len_le_of_zero_above_b q _ (p + 1) (fun j hj => ?_)
    rw [pmCoeff_balTrinomPM ha1 hap hq j, ite_neg_b (Nat.ne_of_gt hj)]
    have hnot : ¬ (j = 0 ∨ j = a) := fun h => h.elim
      (fun h0 => by rw [h0] at hj; cases hj)
      (fun ha => by rw [ha] at hj; exact Nat.not_lt_of_ge (Nat.le_of_lt hj) hap)
    rw [ite_neg_b hnot, Nat.zero_mod]
  have hlen_ge : p + 1 ≤ (balTrinomPM p a q).length := by
    cases Nat.lt_or_ge (balTrinomPM p a q).length (p + 1) with
    | inr hge => exact hge
    | inl hlt =>
      have h0 := pmCoeff_ge_len_b (balTrinomPM p a q) p (Nat.le_of_lt_succ hlt)
      rw [pmCoeff_balTrinomPM ha1 hap hq p, ite_pos_b rfl] at h0; cases h0
  have hlen : (balTrinomPM p a q).length = p + 1 := Nat.le_antisymm hlen_le hlen_ge
  refine ⟨⟨pmTrim_pmSub q _ _, by rw [hlen]; exact Nat.succ_pos p, ?_⟩, ?_⟩
  · unfold pmLead pmDeg; rw [hlen, Nat.succ_sub_one, pmCoeff_balTrinomPM ha1 hap hq p, ite_pos_b rfl, Nat.mod_eq_of_lt hq]
  · unfold pmDeg; rw [hlen, Nat.succ_sub_one]

private theorem balTrinomPM_eq_ZPoly {p a q : Nat} (ha1 : 1 ≤ a) (hap : a < p) (hq : 2 ≤ q) :
    pmOfPoly q (balTrinomZPoly p a) = balTrinomPM p a q := by
  have hq0 : 0 < q := Nat.lt_of_lt_of_le (by decide : 0 < 2) hq
  have hvec : ∀ {d : Nat} (f : Fin d → Int) (i : Nat),
      pmCoeff ((vecZToList (vecZOfFn d f)).map (fun c => (c % Int.ofNat q).toNat)) i =
      if h : i < d then ((f ⟨i, h⟩) % Int.ofNat q).toNat else 0 := by
    intro d; induction d with
    | zero => intro f i; rw [dite_neg_b (Nat.not_lt_zero i)]; rfl
    | succ m ih =>
      intro f i; cases i with
      | zero => rw [dite_pos_b (Nat.zero_lt_succ m)]; rfl
      | succ i' =>
        change pmCoeff ((vecZToList (vecZOfFn m (fun k => f ⟨k.1 + 1, Nat.succ_lt_succ k.2⟩))).map _) i' = _
        rw [ih]
        cases Nat.lt_or_ge i' m with
        | inl hlt => rw [dite_pos_b hlt, dite_pos_b (Nat.succ_lt_succ hlt)]
        | inr hge => rw [dite_neg_b (Nat.not_lt_of_ge hge), dite_neg_b (Nat.not_lt_of_ge (Nat.succ_le_succ hge))]
  have hlen_vec : ∀ {d : Nat} (v : VecZ d), (vecZToList v).length = d := by
    intro d; induction d with
    | zero => intro v; cases v; rfl
    | succ m ih => intro v; cases v with | cons _ tl => exact congrArg Nat.succ (ih tl)
  have happ : ∀ (L1 L2 : PolyMod) (i : Nat),
      pmCoeff (L1 ++ L2) i = if i < L1.length then pmCoeff L1 i else pmCoeff L2 (i - L1.length) := by
    intro L1; induction L1 with
    | nil => intro L2 i; change pmCoeff L2 i = if i < 0 then pmCoeff [] i else pmCoeff L2 (i - 0); rw [ite_neg_b (Nat.not_lt_zero i), Nat.sub_zero]
    | cons x xs ih =>
      intro L2 i; cases i with
      | zero => change x = if 0 < xs.length + 1 then x else _; rw [ite_pos_b (Nat.zero_lt_succ xs.length)]
      | succ i' =>
        change pmCoeff (xs ++ L2) i' = if i' + 1 < xs.length + 1 then pmCoeff xs i' else pmCoeff L2 (i' + 1 - (xs.length + 1))
        rw [ih L2 i', Nat.succ_sub_succ]
        cases Nat.lt_or_ge i' xs.length with
        | inl hlt => rw [ite_pos_b hlt, ite_pos_b (Nat.succ_lt_succ hlt)]
        | inr hge => rw [ite_neg_b (Nat.not_lt_of_ge hge), ite_neg_b (Nat.not_lt_of_ge (Nat.succ_le_succ hge))]
  have hneg1 : ((-1 : Int) % Int.ofNat q).toNat = q - 1 := by
    cases hq_eq : q with
    | zero => rw [hq_eq] at hq; cases hq
    | succ q' =>
      have h1 : Int.emod (Int.negSucc 0) (Int.ofNat (q' + 1)) = Int.ofNat q' := by
        change Int.subNatNat (q' + 1) (Nat.succ (0 % (q' + 1))) = Int.ofNat q'
        rw [Nat.zero_mod]; unfold Int.subNatNat
        have hsub0 : 1 - (q' + 1) = 0 := Nat.sub_eq_zero_of_le (Nat.succ_pos q')
        change (match (1 : Nat) - (q' + 1) with | 0 => Int.ofNat ((q' + 1) - 1) | Nat.succ k => Int.negSucc k) = Int.ofNat q'
        rw [hsub0, Nat.succ_sub_one]
      change (Int.emod (Int.negSucc 0) (Int.ofNat (q' + 1))).toNat = q' + 1 - 1
      rw [h1, Nat.succ_sub_one]; rfl
  have hpos1 : ((1 : Int) % Int.ofNat q).toNat = 1 := by
    have : ((1 : Int) % Int.ofNat q) = Int.ofNat (1 % q) := rfl
    rw [this, Nat.mod_eq_of_lt hq]; rfl
  have hzero : ((0 : Int) % Int.ofNat q).toNat = 0 := by
    have : ((0 : Int) % Int.ofNat q) = Int.ofNat (0 % q) := rfl
    rw [this, Nat.zero_mod]; rfl
  refine pmEq_of_trim_coeff (pmTrim_idem q _) (pmTrim_pmSub q _ _) (fun j => ?_)
  rw [pmCoeff_balTrinomPM ha1 hap hq j]
  unfold pmOfPoly balTrinomZPoly monicZPoly balTrinomVecZ
  rw [pmCoeff_pmTrim_b, List.map_append, happ, List.length_map, hlen_vec]
  cases Nat.lt_or_ge j p with
  | inl hlt =>
    rw [ite_pos_b hlt, ite_neg_b (Nat.ne_of_lt hlt), hvec, dite_pos_b hlt]
    by_cases hc : j = 0 ∨ j = a
    · rw [ite_pos_b hc, ite_pos_b hc, hneg1, Nat.mod_mod, Nat.mod_eq_of_lt (Nat.sub_lt hq0 (by decide : 0 < 1))]
    · rw [ite_neg_b hc, ite_neg_b hc, hzero, Nat.zero_mod, Nat.zero_mod]
  | inr hge =>
    rw [ite_neg_b (Nat.not_lt_of_ge hge)]
    cases Nat.eq_or_lt_of_le hge with
    | inl heq =>
      rw [heq, ite_pos_b rfl, Nat.sub_self]
      change ((1 : Int) % Int.ofNat q).toNat % q % q = 1 % q
      rw [hpos1, Nat.mod_mod]
    | inr hgt =>
      rw [ite_neg_b (Nat.ne_of_gt hgt)]
      have hnot : ¬ (j = 0 ∨ j = a) := fun h => h.elim
        (fun h0 => by rw [h0] at hgt; cases hgt)
        (fun ha => by rw [ha] at hgt; exact Nat.not_lt_of_ge (Nat.le_of_lt hap) hgt)
      rw [ite_neg_b hnot]
      cases hsub : j - p with
      | zero => exact False.elim (Nat.not_le_of_gt hgt (Nat.le_of_sub_eq_zero hsub))
      | succ _ => change 0 % q = 0; exact Nat.zero_mod q

private theorem pmCong_balTrinom_pow_p {p a q : Nat} :
    pmCong q (balTrinomPM p a q) (pmPow q pmT p) (pmAdd q (pmPow q pmT a) [1]) :=
  ⟨[1], by unfold balTrinomPM; rw [pmMul_one_left, pmTrim_pmSub]⟩

/-! ### Generalized 2-Fold Kronecker Balanced-Trinomial Frobenius Engine -/

/-- One reduction step `t^p ↦ t^a + 1` in base-`KBase` Kronecker packing (`bp = KBase^p`, `ba = KBase^a`). -/
def foldBal1 (bp ba x : Nat) : Nat :=
  (x % bp) + (x / bp) * (ba + 1)

/-- Full 2-step balanced-trinomial reduction (`2a ≤ p + 1`): reduces any `< 2p - 1` limbs into `< p` limbs! -/
def foldBal (bp ba prod : Nat) : Nat :=
  foldBal1 bp ba (foldBal1 bp ba prod)

/-- Modular balanced-trinomial Kronecker multiplication. -/
def kronMulBal8 (bp ba q : Nat) (splits : List Nat) (a b : Nat) : Nat :=
  modLimbs8 q splits (foldBal bp ba (a * b))

/-- Binary exponentiation loop modulo `(t^p - t^a - 1, q)`. -/
def kronPowLoopBal8 (bp ba q : Nat) (splits : List Nat) : Nat → Nat → Nat → Nat → Nat
  | 0, _, _, acc => acc
  | fuel + 1, e, base, acc =>
    match e == 0 with
    | true => acc
    | false =>
      let acc' := match e % 2 with
        | 0 => acc
        | _ => kronMulBal8 bp ba q splits acc base
      let base' := kronMulBal8 bp ba q splits base base
      kronPowLoopBal8 bp ba q splits fuel (e / 2) base' acc'

/-- Build descending squaring chain `[b^(2^(k-1)), ..., b^2, b]` and `b^(2^k)` mod `(t^p - t^a - 1, q)`. -/
def buildPowRevBal (bp ba q : Nat) (splits : List Nat) : Nat → Nat → List Nat → (List Nat × Nat)
  | 0, cur, acc => (acc, cur)
  | k + 1, cur, acc => buildPowRevBal bp ba q splits k (kronMulBal8 bp ba q splits cur cur) (cur :: acc)

/-- Build complete binary tree of baby-step powers `b^0, ..., b^(2^kb - 1)` mod `(t^p - t^a - 1, q)`. -/
def buildBabyTreeBal (bp ba q : Nat) (splits : List Nat) : List Nat → Nat → BTree
  | [], base => BTree.leaf base
  | pwr :: ps, base =>
    let hi := kronMulBal8 bp ba q splits base pwr
    BTree.node (buildBabyTreeBal bp ba q splits ps base) (buildBabyTreeBal bp ba q splits ps hi)

/-- Giant-step composition tree evaluating `a(b) mod (t^p - t^a - 1, q)` with leaf reduction (`LimbsBounded q p` at every node!). -/
def compTreeBal (bp ba q : Nat) (splits : List Nat) (babySplits : List Nat) (bt : BTree) :
    List Nat → List Nat → Nat → Nat
  | [], [], a => modLimbs8 q splits (dotBTree babySplits a bt)
  | gs :: gss, gp :: gps, a =>
    let lo := compTreeBal bp ba q splits babySplits bt gss gps (a % gs)
    let hi := compTreeBal bp ba q splits babySplits bt gss gps (a / gs)
    modLimbs8 q splits (lo + kronMulBal8 bp ba q splits hi gp)
  | _, _, _ => 0

/-- Brent–Kung modular composition `a(b) mod (t^p - t^a - 1, q)` (`kb = 4, kg = 4` for `p = 251`). -/
def kronCompBal8 (bp ba q : Nat) (splits : List Nat) (kb kg : Nat) (a b : Nat) : Nat :=
  let (bPows, bg) := buildPowRevBal bp ba q splits kb b []
  let (gPows, _)  := buildPowRevBal bp ba q splits kg bg []
  let bt := buildBabyTreeBal bp ba q splits bPows 1
  let babySplits := buildSplitPows kb KBase []
  let giantSplits := buildSplitPows kg (fastPow KBase (2 ^ kb)) []
  compTreeBal bp ba q splits babySplits bt giantSplits gPows a

/-- Numeric preconditions for carry-free balanced-trinomial Kronecker arithmetic at `(p, a, q, k)`. -/
def ValidBalKronParams (p a q k : Nat) : Prop :=
  2 ≤ a ∧ 2 * a < p ∧ 2 ≤ q ∧ p ≤ 8 * 2 ^ k ∧ 16 * q * q + 9 * p * q * q < KBase

private theorem validBalKron_q_lt_KBase {p a q k : Nat} (hv : ValidBalKronParams p a q k) : q < KBase := by
  have hq1 : 1 ≤ q := Nat.le_trans (by decide : 1 ≤ 2) hv.2.2.1
  have h1 : q ≤ 16 * q * q := by
    have h16 : 1 ≤ 16 * q := Nat.le_trans (by decide : 1 ≤ 16) (Nat.le_mul_of_pos_right 16 hq1)
    have h2 := Nat.mul_le_mul_right q h16; rw [Nat.one_mul] at h2; exact h2
  exact Nat.lt_of_le_of_lt (Nat.le_trans h1 (Nat.le_add_right _ _)) hv.2.2.2.2

/-- Soundness of one reduction step `foldBal1 (KBase^p) (KBase^a) x` on an integer with `< p + m` limbs each `≤ M`. -/
private theorem foldBal1_sound {p a q m M x : Nat}
    (hap : a < p) (hq : 2 ≤ q) (hm : m ≤ p)
    (hx_lt : x < KBase ^ (p + m)) (hx_bd : ∀ j, limb x j ≤ M) (hcarry : 3 * M < KBase) :
    let outLen := if p ≤ a + m then a + m else p
    foldBal1 (KBase ^ p) (KBase ^ a) x < KBase ^ outLen ∧
    (∀ j, limb (foldBal1 (KBase ^ p) (KBase ^ a) x) j ≤ 3 * M) ∧
    pmCong q (balTrinomPM p a q)
      (kronToPM q outLen (foldBal1 (KBase ^ p) (KBase ^ a) x))
      (kronToPM q (p + m) x) := by
  have hq0 : 0 < q := Nat.lt_of_lt_of_le (by decide : 0 < 2) hq
  let lo := x % KBase ^ p
  let hi := x / KBase ^ p
  have hlo_limb : ∀ j, limb lo j = if j < p then limb x j else 0 := limb_mod_pow x p
  have hhi_limb : ∀ j, limb hi j = limb x (p + j) := limb_div_pow x p
  have hhi_zero : ∀ j, m ≤ j → limb hi j = 0 := fun j hj => by
    rw [hhi_limb j]; exact limb_ge_zero hx_lt (Nat.add_le_add_left hj p)
  have hhi_mul_eq : hi * (KBase ^ a + 1) = hi + KBase ^ a * hi := by
    rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm hi (KBase ^ a), Nat.add_comm]
  have hKhi_limb : ∀ j, limb (KBase ^ a * hi) j = if j < a then 0 else limb hi (j - a) := fun j => by
    have hre := limb_recombine_b (lo := 0) (hi := hi) (m := a) (Nat.pow_pos KBase_pos) j
    rw [Nat.zero_add] at hre; rw [hre]
    cases Nat.lt_or_ge j a with
    | inl hlt => rw [ite_pos_b hlt, ite_pos_b hlt, limb_zero]
    | inr hge => rw [ite_neg_b (Nat.not_lt_of_ge hge), ite_neg_b (Nat.not_lt_of_ge hge)]
  have hhi_sum_le : ∀ j, limb hi j + limb (KBase ^ a * hi) j ≤ 2 * M := fun j => by
    rw [Nat.two_mul]
    apply Nat.add_le_add (by rw [hhi_limb]; exact hx_bd (p + j))
    rw [hKhi_limb]
    cases Nat.lt_or_ge j a with
    | inl hlt => rw [ite_pos_b hlt]; exact Nat.zero_le M
    | inr hge => rw [ite_neg_b (Nat.not_lt_of_ge hge), hhi_limb]; exact hx_bd (p + (j - a))
  have h2le3 : 2 * M ≤ 3 * M := Nat.mul_le_mul_right M (by decide : 2 ≤ 3)
  have hhi_fold_limb : ∀ j, limb (hi * (KBase ^ a + 1)) j = limb hi j + limb (KBase ^ a * hi) j := fun j => by
    rw [hhi_mul_eq]
    exact limb_add_no_carry j hi (KBase ^ a * hi) (fun i _ => Nat.lt_of_le_of_lt (Nat.le_trans (hhi_sum_le i) h2le3) hcarry)
  have hfold_le : ∀ j, limb lo j + limb (hi * (KBase ^ a + 1)) j ≤ 3 * M := fun j => by
    rw [hhi_fold_limb j]
    have h1 : limb lo j ≤ M := by
      rw [hlo_limb j]
      cases Nat.lt_or_ge j p with
      | inl hlt => rw [ite_pos_b hlt]; exact hx_bd j
      | inr hge => rw [ite_neg_b (Nat.not_lt_of_ge hge)]; exact Nat.zero_le M
    have h3 : 3 * M = M + 2 * M := by rw [Nat.succ_mul 2, Nat.add_comm]
    rw [h3]; exact Nat.add_le_add h1 (hhi_sum_le j)
  have hfold_limb : ∀ j, limb (foldBal1 (KBase ^ p) (KBase ^ a) x) j = limb lo j + limb hi j + limb (KBase ^ a * hi) j := fun j => by
    change limb (lo + hi * (KBase ^ a + 1)) j = _
    rw [limb_add_no_carry j lo (hi * (KBase ^ a + 1)) (fun i _ => Nat.lt_of_le_of_lt (hfold_le i) hcarry),
        hhi_fold_limb j, Nat.add_assoc]
  let outLen := if p ≤ a + m then a + m else p
  have hp_le_out : p ≤ outLen := by
    dsimp only [outLen]; by_cases h : p ≤ a + m
    · rw [ite_pos_b h]; exact h
    · rw [ite_neg_b h]; exact Nat.le_refl p
  have ham_le_out : a + m ≤ outLen := by
    dsimp only [outLen]; by_cases h : p ≤ a + m
    · rw [ite_pos_b h]; exact Nat.le_refl _
    · rw [ite_neg_b h]; exact Nat.le_of_lt (Nat.lt_of_not_ge h)
  have hfold_zero : ∀ j, outLen ≤ j → limb (foldBal1 (KBase ^ p) (KBase ^ a) x) j = 0 := fun j hj => by
    rw [hfold_limb j, hlo_limb j, ite_neg_b (Nat.not_lt_of_ge (Nat.le_trans hp_le_out hj)), Nat.zero_add,
        hhi_zero j (Nat.le_trans hm (Nat.le_trans hp_le_out hj)), Nat.zero_add, hKhi_limb j]
    have ha_le_j : a ≤ j := Nat.le_trans (Nat.le_of_lt hap) (Nat.le_trans hp_le_out hj)
    rw [ite_neg_b (Nat.not_lt_of_ge ha_le_j)]
    exact hhi_zero (j - a) (Nat.le_sub_of_add_le (by rw [Nat.add_comm]; exact Nat.le_trans ham_le_out hj))
  refine ⟨limb_eq_lt_pow outLen _ hfold_zero, fun j => by rw [hfold_limb j, Nat.add_assoc, ← hhi_fold_limb j]; exact hfold_le j, ?_⟩
  let Plo := kronToPM q p lo
  let Phi := kronToPM q m hi
  have hx_eq : kronToPM q (p + m) x = pmAdd q Plo (pmMul q Phi (pmPow q pmT p)) := by
    refine pmEq_of_trim_coeff (pmTrim_kronToPM q _ _) (pmTrim_pmAdd q _ _) (fun j => ?_)
    rw [pmCoeff_kronToPM_b, pmCoeff_pmAdd, pmCoeff_kronToPM_b, pmCoeff_pmMul_pmPow_pmT_b hq,
        pmCoeff_kronToPM_b]
    cases Nat.lt_or_ge j p with
    | inl hlt =>
      have hlt2 : j < p + m := Nat.lt_of_lt_of_le hlt (Nat.le_add_right p m)
      rw [ite_pos_b hlt2, ite_pos_b hlt, ite_pos_b hlt, hlo_limb j, ite_pos_b hlt, Nat.add_zero, Nat.mod_mod, Nat.mod_mod]
    | inr hge =>
      rw [ite_neg_b (Nat.not_lt_of_ge hge), ite_neg_b (Nat.not_lt_of_ge hge), Nat.zero_add]
      cases Nat.lt_or_ge (j - p) m with
      | inl hlt2 =>
        have hlt_pm : j < p + m := by
          have := Nat.add_lt_add_left hlt2 p; rw [Nat.add_sub_of_le hge] at this; exact this
        rw [ite_pos_b hlt_pm, ite_pos_b hlt2, hhi_limb (j - p), Nat.add_sub_of_le hge, Nat.mod_mod, Nat.mod_mod, Nat.mod_mod]
      | inr hge2 =>
        have hge_pm : p + m ≤ j := by
          have := Nat.add_le_add_left hge2 p; rw [Nat.add_sub_of_le hge] at this; exact this
        rw [ite_neg_b (Nat.not_lt_of_ge hge_pm), ite_neg_b (Nat.not_lt_of_ge hge2), Nat.zero_mod, Nat.zero_mod, Nat.zero_mod]
  have hfold_eq : kronToPM q outLen (foldBal1 (KBase ^ p) (KBase ^ a) x) =
      pmAdd q Plo (pmMul q Phi (pmAdd q (pmPow q pmT a) [1])) := by
    refine pmEq_of_trim_coeff (pmTrim_kronToPM q _ _) (pmTrim_pmAdd q _ _) (fun j => ?_)
    rw [pmCoeff_kronToPM_b, pmCoeff_pmAdd, pmCoeff_kronToPM_b, pmMul_add_right, pmMul_one_right,
        pmTrim_kronToPM, pmCoeff_pmAdd, pmCoeff_pmMul_pmPow_pmT_b hq, pmCoeff_kronToPM_b, pmCoeff_kronToPM_b]
    cases Nat.lt_or_ge j outLen with
    | inr hge =>
      rw [ite_neg_b (Nat.not_lt_of_ge hge), ite_neg_b (Nat.not_lt_of_ge (Nat.le_trans hp_le_out hge)), Nat.zero_add,
          ite_neg_b (Nat.not_lt_of_ge (Nat.le_trans hm (Nat.le_trans hp_le_out hge))), Nat.add_zero]
      have ha_le_j : a ≤ j := Nat.le_trans (Nat.le_of_lt hap) (Nat.le_trans hp_le_out hge)
      rw [ite_neg_b (Nat.not_lt_of_ge ha_le_j),
          ite_neg_b (Nat.not_lt_of_ge (Nat.le_sub_of_add_le (by rw [Nat.add_comm]; exact Nat.le_trans ham_le_out hge))),
          Nat.zero_mod, Nat.zero_mod, Nat.zero_mod, Nat.zero_mod]
    | inl hlt =>
      rw [ite_pos_b hlt, hfold_limb j, Nat.mod_mod]
      have hlo_j : (if j < p then limb lo j % q else 0) = limb lo j % q := by
        cases Nat.lt_or_ge j p with
        | inl h1 => rw [ite_pos_b h1]
        | inr h1 => rw [ite_neg_b (Nat.not_lt_of_ge h1), hlo_limb j, ite_neg_b (Nat.not_lt_of_ge h1), Nat.zero_mod]
      have hhi_j : (if j < m then limb hi j % q else 0) = limb hi j % q := by
        cases Nat.lt_or_ge j m with
        | inl h1 => rw [ite_pos_b h1]
        | inr h1 => rw [ite_neg_b (Nat.not_lt_of_ge h1), hhi_zero j h1, Nat.zero_mod]
      have hKhi_j : (if j < a then 0 else (if j - a < m then limb hi (j - a) % q else 0) % q) = limb (KBase ^ a * hi) j % q := by
        rw [hKhi_limb j]
        cases Nat.lt_or_ge j a with
        | inl h1 => rw [ite_pos_b h1, ite_pos_b h1, Nat.zero_mod]
        | inr h1 =>
          rw [ite_neg_b (Nat.not_lt_of_ge h1), ite_neg_b (Nat.not_lt_of_ge h1)]
          cases Nat.lt_or_ge (j - a) m with
          | inl h2 => rw [ite_pos_b h2, Nat.mod_mod]
          | inr h2 => rw [ite_neg_b (Nat.not_lt_of_ge h2), hhi_zero (j - a) h2, Nat.zero_mod]
      rw [hlo_j, hhi_j, hKhi_j, Nat.mod_mod, Nat.add_comm (limb (KBase ^ a * hi) j % q),
          ← Nat.add_mod (limb hi j), ← Nat.add_mod (limb lo j), ← Nat.add_assoc]
  rw [hfold_eq, hx_eq]
  exact pmCong_add hq0 (pmCong_refl hq0 _ Plo)
    (pmCong_mul hq0 (pmCong_refl hq0 _ Phi) (pmCong_symm hq0 pmCong_balTrinom_pow_p))

/-- Soundness of 2-fold Kronecker multiplication `foldBal (KBase^p) (KBase^a) (x * y)` modulo `(t^p - t^a - 1, q)`. -/
private theorem foldBal_mul_sound {p a q x y : Nat}
    (ha2 : 2 ≤ a) (h2ap : 2 * a < p) (hq : 2 ≤ q)
    (hx : LimbsBounded q p x) (hy : LimbsBounded q p y)
    (hcarry : 9 * (p * (q * q)) < KBase) :
    foldBal (KBase ^ p) (KBase ^ a) (x * y) < KBase ^ p ∧
    pmCong q (balTrinomPM p a q)
      (kronToPM q p (foldBal (KBase ^ p) (KBase ^ a) (x * y)))
      (pmMul q (kronToPM q p x) (kronToPM q p y)) := by
  have ha1 : 1 ≤ a := Nat.le_trans (by decide : 1 ≤ 2) ha2
  have hap : a < p := Nat.lt_of_le_of_lt (by rw [Nat.two_mul]; exact Nat.le_add_right a a) h2ap
  have hq0 : 0 < q := Nat.lt_of_lt_of_le (by decide : 0 < 2) hq
  have hp1 : 1 ≤ p := Nat.lt_trans ha1 hap
  -- Step 1: exact limbs of `x * y` (each `≤ p * (q * q)`), and `x * y < KBase ^ (p + (p - 1))`!
  have hconv_le : ∀ j, nSum (j + 1) (fun i => limb x i * limb y (j - i)) ≤ p * (q * q) := fun j => by
    have hsplit_le : ∀ n, nSum n (fun i => limb x i * limb y (j - i)) ≤ p * (q * q) := fun n => by
      cases Nat.le_total n p with
      | inl hle =>
        refine Nat.le_trans (nSum_bound_b n (q * q) _ (fun i hi => ?_)) (Nat.mul_le_mul_right _ hle)
        cases Nat.lt_or_ge (j - i) p with
        | inl hlt2 => exact Nat.mul_le_mul (Nat.le_of_lt (hx.2 i (Nat.lt_of_lt_of_le hi hle))) (Nat.le_of_lt (hy.2 (j - i) hlt2))
        | inr hge2 => rw [limb_ge_zero hy.1 hge2, Nat.mul_zero]; exact Nat.zero_le _
      | inr hge =>
        have hsp : ∀ (m1 m2 : Nat) (f : Nat → Nat), nSum (m1 + m2) f = nSum m1 f + nSum m2 (fun t => f (m1 + t)) := by
          intro m1 m2 f; induction m2 with
          | zero => rw [Nat.add_zero]; exact (Nat.add_zero _).symm
          | succ t iht => rw [Nat.add_succ]; change nSum (m1 + t) f + f (m1 + t) = _; rw [iht, Nat.add_assoc]; rfl
        have heq := hsp p (n - p) (fun i => limb x i * limb y (j - i))
        rw [Nat.add_sub_of_le hge] at heq; rw [heq]
        have hz : nSum (n - p) (fun t => limb x (p + t) * limb y (j - (p + t))) = 0 :=
          nSum_zero_b (n - p) _ (fun t _ => by rw [limb_ge_zero hx.1 (Nat.le_add_right p t), Nat.zero_mul])
        rw [hz, Nat.add_zero]
        refine nSum_bound_b p (q * q) _ (fun i hi => ?_)
        cases Nat.lt_or_ge (j - i) p with
        | inl hlt2 => exact Nat.mul_le_mul (Nat.le_of_lt (hx.2 i hi)) (Nat.le_of_lt (hy.2 (j - i) hlt2))
        | inr hge2 => rw [limb_ge_zero hy.1 hge2, Nat.mul_zero]; exact Nat.zero_le _
    exact hsplit_le (j + 1)
  have h1le9 : 1 * (p * (q * q)) ≤ 9 * (p * (q * q)) := Nat.mul_le_mul_right _ (by decide : 1 ≤ 9)
  have h3le9 : 3 * (p * (q * q)) ≤ 9 * (p * (q * q)) := Nat.mul_le_mul_right _ (by decide : 3 ≤ 9)
  have hprod_limb : ∀ j, limb (x * y) j = nSum (j + 1) (fun i => limb x i * limb y (j - i)) :=
    limb_mul_no_carry p x y hx.1 (fun j => Nat.lt_of_le_of_lt (hconv_le j) (Nat.lt_of_le_of_lt (by rw [Nat.one_mul] at h1le9; exact h1le9) hcarry))
  have hprod_zero_hi : ∀ j, p + (p - 1) ≤ j → limb (x * y) j = 0 := fun j hj => by
    rw [hprod_limb j]
    refine nSum_zero_b (j + 1) _ (fun i _ => ?_)
    cases Nat.lt_or_ge i p with
    | inr hge => rw [limb_ge_zero hx.1 hge, Nat.zero_mul]
    | inl hlt =>
      have hge_y : p ≤ j - i := by
        have h1 : i + p ≤ p + (p - 1) := by
          rw [Nat.add_comm i p]; exact Nat.add_le_add_left (Nat.le_sub_one_of_lt hlt) p
        exact Nat.le_sub_of_add_le' (Nat.le_trans h1 hj)
      rw [limb_ge_zero hy.1 hge_y, Nat.mul_zero]
  have hprod_lt : x * y < KBase ^ (p + (p - 1)) := limb_eq_lt_pow (p + (p - 1)) (x * y) hprod_zero_hi
  have hprod_pm : kronToPM q (p + (p - 1)) (x * y) = pmMul q (kronToPM q p x) (kronToPM q p y) := by
    refine pmEq_of_trim_coeff (pmTrim_kronToPM q _ _) (pmTrim_pmMul q _ _) (fun j => ?_)
    rw [pmCoeff_kronToPM_b, pmCoeff_pmMul]
    have hsum_eq : nSum (j + 1) (fun i => pmCoeff (kronToPM q p x) i * pmCoeff (kronToPM q p y) (j - i)) % q =
                   limb (x * y) j % q := by
      rw [hprod_limb j]
      refine nSum_mod_congr_b q (j + 1) _ _ (fun i _ => ?_)
      rw [pmCoeff_kronToPM_b, pmCoeff_kronToPM_b]
      have hx_c : (if i < p then limb x i % q else 0) = limb x i % q := by
        cases Nat.lt_or_ge i p with
        | inl h1 => rw [ite_pos_b h1]
        | inr h1 => rw [ite_neg_b (Nat.not_lt_of_ge h1), limb_ge_zero hx.1 h1, Nat.zero_mod]
      have hy_c : (if j - i < p then limb y (j - i) % q else 0) = limb y (j - i) % q := by
        cases Nat.lt_or_ge (j - i) p with
        | inl h1 => rw [ite_pos_b h1]
        | inr h1 => rw [ite_neg_b (Nat.not_lt_of_ge h1), limb_ge_zero hy.1 h1, Nat.zero_mod]
      rw [hx_c, hy_c, ← Nat.mul_mod]
    rw [hsum_eq]
    cases Nat.lt_or_ge j (p + (p - 1)) with
    | inl hlt => rw [ite_pos_b hlt, Nat.mod_mod]
    | inr hge => rw [ite_neg_b (Nat.not_lt_of_ge hge), hprod_zero_hi j hge, Nat.zero_mod, Nat.zero_mod]
  -- Step 2: Apply `foldBal1_sound` ONCE (`m = p - 1`, `M = p * (q * q)`)!
  have h1_carry : 3 * (p * (q * q)) < KBase := Nat.lt_of_le_of_lt h3le9 hcarry
  have ⟨hs1_lt, hs1_bd, hs1_c⟩ := foldBal1_sound hap hq (Nat.sub_le p 1) hprod_lt
    (fun j => by rw [hprod_limb j]; exact hconv_le j) h1_carry
  have hp_le_ap1 : p ≤ a + (p - 1) := by
    have h1 : 1 + (p - 1) ≤ a + (p - 1) := Nat.add_le_add_right ha1 (p - 1)
    rw [Nat.add_comm 1 (p - 1), Nat.sub_add_cancel hp1] at h1; exact h1
  have hout1 : (if p ≤ a + (p - 1) then a + (p - 1) else p) = p + (a - 1) := by
    rw [ite_pos_b hp_le_ap1, ← Nat.add_sub_assoc hp1 a, Nat.add_comm a p, Nat.add_sub_assoc ha1 p]
  rw [hout1] at hs1_lt hs1_c
  -- Step 3: Apply `foldBal1_sound` A SECOND TIME (`m = a - 1`, `M = 3 * (p * (q * q))`)!
  have h2_carry : 3 * (3 * (p * (q * q))) < KBase := by rw [← Nat.mul_assoc]; exact hcarry
  have ⟨hs2_lt, _, hs2_c⟩ := foldBal1_sound hap hq (Nat.le_trans (Nat.sub_le a 1) (Nat.le_of_lt hap)) hs1_lt hs1_bd h2_carry
  have ha_am1_lt_p : ¬ (p ≤ a + (a - 1)) := by
    have h1 : a + (a - 1) < 2 * a := by
      rw [Nat.two_mul]; exact Nat.add_lt_add_left (Nat.sub_lt ha1 (by decide : 0 < 1)) a
    exact Nat.not_le_of_gt (Nat.lt_trans h1 h2ap)
  have hout2 : (if p ≤ a + (a - 1) then a + (a - 1) else p) = p := ite_neg_b ha_am1_lt_p
  rw [hout2] at hs2_lt hs2_c
  refine ⟨hs2_lt, ?_⟩
  unfold foldBal
  rw [← hprod_pm]
  exact pmCong_trans hq0 hs2_c hs1_c

private theorem kronMulBal8_sound {p a q k : Nat} {splits : List Nat}
    (hv : ValidBalKronParams p a q k) (hsp : IsSplitChain KBase8 k splits)
    {x y : Nat} (hx : LimbsBounded q p x) (hy : LimbsBounded q p y) :
    LimbsBounded q p (kronMulBal8 (KBase ^ p) (KBase ^ a) q splits x y) ∧
    pmCong q (balTrinomPM p a q)
      (kronToPM q p (kronMulBal8 (KBase ^ p) (KBase ^ a) q splits x y))
      (pmMul q (kronToPM q p x) (kronToPM q p y)) := by
  have hq0 : 0 < q := Nat.lt_of_lt_of_le (by decide : 0 < 2) hv.2.2.1
  have hqK : q ≤ KBase := Nat.le_of_lt (validBalKron_q_lt_KBase hv)
  have hcarry : 9 * (p * (q * q)) < KBase := by
    have h1 : 9 * (p * (q * q)) = 9 * p * q * q := by rw [← Nat.mul_assoc 9 p, ← Nat.mul_assoc (9 * p) q]
    rw [h1]; exact Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hv.2.2.2.2
  have ⟨hfold_lt, hfold_c⟩ := foldBal_mul_sound hv.1 hv.2.1 hv.2.2.1 hx hy hcarry
  have ⟨hbd, hpm⟩ := modLimbs8_sound hq0 hqK hv.2.2.2.1 hsp hfold_lt
  refine ⟨hbd, ?_⟩
  unfold kronMulBal8; rw [hpm]; exact hfold_c

private theorem pmPow_mul_b {M : Nat} (hM : 2 ≤ M) (A : PolyMod) (m : Nat) : ∀ n : Nat,
    pmPow M (pmPow M A m) n = pmPow M A (m * n)
  | 0 => by rw [Nat.mul_zero]; rfl
  | n + 1 => by
    have hadd : ∀ r s : Nat, pmPow M A (r + s) = pmMul M (pmPow M A r) (pmPow M A s) := by
      intro r s; induction s with
      | zero =>
        rw [Nat.add_zero]; change pmPow M A r = pmMul M (pmPow M A r) [1]
        rw [pmMul_one_right]
        cases r with
        | zero =>
          change [1] = pmTrim M [1]
          change [1] = match 1 % M with | 0 => [] | k + 1 => [k + 1]
          rw [Nat.mod_eq_of_lt hM]
        | succ r' => exact (pmTrim_pmMul M _ _).symm
      | succ s' ihs =>
        rw [Nat.add_succ]
        change pmMul M (pmPow M A (r + s')) A = pmMul M (pmPow M A r) (pmMul M (pmPow M A s') A)
        rw [ihs, pmMul_assoc]
    change pmMul M (pmPow M (pmPow M A m) n) (pmPow M A m) = _
    rw [pmPow_mul_b hM A m n, Nat.mul_succ, hadd]

private theorem pmCong_pow_b {M : Nat} (hM : 0 < M) {g A B : PolyMod}
    (h : pmCong M g A B) : ∀ n : Nat, pmCong M g (pmPow M A n) (pmPow M B n)
  | 0 => pmCong_refl hM g [1]
  | n + 1 => pmCong_mul hM (pmCong_pow_b hM h n) h

private theorem kronPowLoopBal8_sound {p a q k : Nat} {splits : List Nat}
    (hv : ValidBalKronParams p a q k) (hsp : IsSplitChain KBase8 k splits) :
    ∀ (fuel e base acc : Nat), e < 2 ^ fuel →
      LimbsBounded q p base → LimbsBounded q p acc →
      LimbsBounded q p (kronPowLoopBal8 (KBase ^ p) (KBase ^ a) q splits fuel e base acc) ∧
      pmCong q (balTrinomPM p a q)
        (kronToPM q p (kronPowLoopBal8 (KBase ^ p) (KBase ^ a) q splits fuel e base acc))
        (pmMul q (kronToPM q p acc) (pmPow q (kronToPM q p base) e))
  | 0, e, base, acc, he, _, hacc => by
    have hq0 : 0 < q := Nat.lt_of_lt_of_le (by decide : 0 < 2) hv.2.2.1
    rw [Nat.lt_one_iff.mp he]
    refine ⟨hacc, ?_⟩
    change pmCong q _ (kronToPM q p acc) (pmMul q (kronToPM q p acc) [1])
    rw [pmMul_one_right, pmTrim_kronToPM]; exact pmCong_refl hq0 _ _
  | fuel + 1, e, base, acc, he, hbase, hacc => by
    have hq0 : 0 < q := Nat.lt_of_lt_of_le (by decide : 0 < 2) hv.2.2.1
    unfold kronPowLoopBal8
    cases he0 : (e == 0) with
    | true =>
      rw [nat_beq_eq_true_b.mp he0]
      refine ⟨hacc, ?_⟩
      change pmCong q _ (kronToPM q p acc) (pmMul q (kronToPM q p acc) [1])
      rw [pmMul_one_right, pmTrim_kronToPM]; exact pmCong_refl hq0 _ _
    | false =>
      have hdiv_lt : e / 2 < 2 ^ fuel := by
        apply nat_lt_of_mul_lt_mul_left_b (a := 2)
        have hle : 2 * (e / 2) ≤ e := by
          have hdm := Nat.div_add_mod e 2
          have h1 : 2 * (e / 2) ≤ 2 * (e / 2) + e % 2 := Nat.le_add_right _ _
          rw [hdm] at h1; exact h1
        rw [Nat.mul_comm 2 (2 ^ fuel)]; exact Nat.lt_of_le_of_lt hle he
      dsimp only
      have ⟨hsq_bd, hsq_c⟩ := kronMulBal8_sound hv hsp hbase hbase
      have hsq2 : pmMul q (kronToPM q p base) (kronToPM q p base) = pmPow q (kronToPM q p base) 2 := by
        change pmMul q (kronToPM q p base) (kronToPM q p base) = pmMul q (pmMul q [1] (kronToPM q p base)) (kronToPM q p base)
        rw [pmMul_one_left, pmTrim_kronToPM]
      cases hrem : e % 2 with
      | zero =>
        change LimbsBounded q p (kronPowLoopBal8 (KBase ^ p) (KBase ^ a) q splits fuel (e / 2) _ acc) ∧ _
        have ⟨hbd, hrec⟩ := kronPowLoopBal8_sound hv hsp fuel (e / 2) _ acc hdiv_lt hsq_bd hacc
        refine ⟨hbd, ?_⟩
        have h1 := pmCong_pow_b hq0 hsq_c (e / 2)
        have hdm := Nat.div_add_mod e 2; rw [hrem, Nat.add_zero] at hdm
        rw [hsq2, pmPow_mul_b hv.2.2.1, hdm] at h1
        exact pmCong_trans hq0 hrec (pmCong_mul hq0 (pmCong_refl hq0 _ _) h1)
      | succ r =>
        have hr0 : r = 0 := by
          have hlt := Nat.mod_lt e (by decide : 0 < 2); rw [hrem] at hlt
          exact Nat.lt_one_iff.mp (Nat.lt_of_succ_lt_succ hlt)
        subst hr0
        change LimbsBounded q p (kronPowLoopBal8 (KBase ^ p) (KBase ^ a) q splits fuel (e / 2) _ _) ∧ _
        have ⟨hacc'_bd, hacc'_c⟩ := kronMulBal8_sound hv hsp hacc hbase
        have ⟨hbd, hrec⟩ := kronPowLoopBal8_sound hv hsp fuel (e / 2) _ _ hdiv_lt hsq_bd hacc'_bd
        refine ⟨hbd, ?_⟩
        have h1 := pmCong_pow_b hq0 hsq_c (e / 2)
        rw [hsq2, pmPow_mul_b hv.2.2.1] at h1
        have hcomb := pmCong_mul hq0 hacc'_c h1
        have hdm := Nat.div_add_mod e 2; rw [hrem] at hdm
        have heq_m : pmMul q (pmMul q (kronToPM q p acc) (kronToPM q p base)) (pmPow q (kronToPM q p base) (2 * (e / 2))) =
                     pmMul q (kronToPM q p acc) (pmPow q (kronToPM q p base) e) := by
          rw [pmMul_assoc, pmMul_comm q (kronToPM q p base)]
          change pmMul q (kronToPM q p acc) (pmPow q (kronToPM q p base) (2 * (e / 2) + 1)) = _
          rw [hdm]
        rw [heq_m] at hcomb
        exact pmCong_trans hq0 hrec hcomb

/-! ### Clean Soundness of `kronCompBal8` (`kb = 4`, `kg = 4`, Leaf-Reduced Brent–Kung) -/

private inductive IsBalPowChain (p a q : Nat) (B : PolyMod) : Nat → List Nat → Prop
  | zero : IsBalPowChain p a q B 0 []
  | succ {k x xs} :
      LimbsBounded q p x →
      pmCong q (balTrinomPM p a q) (kronToPM q p x) (pmPow q B (2 ^ k)) →
      IsBalPowChain p a q B k xs →
      IsBalPowChain p a q B (k + 1) (x :: xs)

private inductive IsBalBabyTree (p a q : Nat) (B : PolyMod) : Nat → Nat → BTree → Prop
  | leaf {off x} :
      LimbsBounded q p x →
      pmCong q (balTrinomPM p a q) (kronToPM q p x) (pmPow q B off) →
      IsBalBabyTree p a q B 0 off (BTree.leaf x)
  | node {d off l r} :
      IsBalBabyTree p a q B d off l →
      IsBalBabyTree p a q B d (off + 2 ^ d) r →
      IsBalBabyTree p a q B (d + 1) off (BTree.node l r)

private theorem buildPowRevBal_spec {p a q k_sp : Nat} {splits : List Nat}
    (hv : ValidBalKronParams p a q k_sp) (hsp : IsSplitChain KBase8 k_sp splits) (B : PolyMod) :
    ∀ (k t cur : Nat) (acc : List Nat),
      LimbsBounded q p cur →
      pmCong q (balTrinomPM p a q) (kronToPM q p cur) (pmPow q B (2 ^ t)) →
      IsBalPowChain p a q B t acc →
      IsBalPowChain p a q B (k + t) (buildPowRevBal (KBase ^ p) (KBase ^ a) q splits k cur acc).1 ∧
      LimbsBounded q p (buildPowRevBal (KBase ^ p) (KBase ^ a) q splits k cur acc).2 ∧
      pmCong q (balTrinomPM p a q) (kronToPM q p (buildPowRevBal (KBase ^ p) (KBase ^ a) q splits k cur acc).2)
                                   (pmPow q B (2 ^ (k + t)))
  | 0, t, cur, acc, hcur, hc, hacc => by rw [Nat.zero_add]; exact ⟨hacc, hcur, hc⟩
  | k + 1, t, cur, acc, hcur, hc, hacc => by
    have hq0 : 0 < q := Nat.lt_of_lt_of_le (by decide : 0 < 2) hv.2.2.1
    have ⟨hsq_bd, hsq_c⟩ := kronMulBal8_sound hv hsp hcur hcur
    have hsq_pow : pmCong q (balTrinomPM p a q) (kronToPM q p (kronMulBal8 (KBase ^ p) (KBase ^ a) q splits cur cur))
                          (pmPow q B (2 ^ (t + 1))) := by
      have h1 := pmCong_trans hq0 hsq_c (pmCong_mul hq0 hc hc)
      have h2 : pmMul q (pmPow q B (2 ^ t)) (pmPow q B (2 ^ t)) = pmPow q B (2 ^ (t + 1)) := by
        have hadd : ∀ r s : Nat, pmPow q B (r + s) = pmMul q (pmPow q B r) (pmPow q B s) := by
          intro r s; induction s with
          | zero =>
            rw [Nat.add_zero]; change pmPow q B r = pmMul q (pmPow q B r) [1]
            rw [pmMul_one_right]
            cases r with
            | zero =>
              change [1] = pmTrim q [1]; change [1] = match 1 % q with | 0 => [] | k + 1 => [k + 1]
              rw [Nat.mod_eq_of_lt hv.2.2.1]
            | succ _ => exact (pmTrim_pmMul q _ _).symm
          | succ s' ihs =>
            rw [Nat.add_succ]
            change pmMul q (pmPow q B (r + s')) B = pmMul q (pmPow q B r) (pmMul q (pmPow q B s') B)
            rw [ihs, pmMul_assoc]
        rw [← hadd, ← Nat.mul_two, ← Nat.pow_succ]
      rw [h2] at h1; exact h1
    have hstep := buildPowRevBal_spec hv hsp B k (t + 1) _ (cur :: acc) hsq_bd hsq_pow (IsBalPowChain.succ hcur hc hacc)
    rw [Nat.add_succ, ← Nat.succ_add] at hstep
    exact hstep

private theorem buildBabyTreeBal_spec {p a q k_sp : Nat} {splits : List Nat}
    (hv : ValidBalKronParams p a q k_sp) (hsp : IsSplitChain KBase8 k_sp splits) (B : PolyMod) :
    ∀ {d : Nat} {pows : List Nat}, IsBalPowChain p a q B d pows →
      ∀ (off base : Nat), LimbsBounded q p base →
        pmCong q (balTrinomPM p a q) (kronToPM q p base) (pmPow q B off) →
        IsBalBabyTree p a q B d off (buildBabyTreeBal (KBase ^ p) (KBase ^ a) q splits pows base)
  | 0, _, .zero, _, _, hbd, hc => IsBalBabyTree.leaf hbd hc
  | d + 1, pw :: _, .succ hpw_bd hpw_c htl, off, base, hbd, hc => by
    have hq0 : 0 < q := Nat.lt_of_lt_of_le (by decide : 0 < 2) hv.2.2.1
    have ⟨hhi_bd, hhi_c⟩ := kronMulBal8_sound hv hsp hbd hpw_bd
    have hhi_pow : pmCong q (balTrinomPM p a q) (kronToPM q p (kronMulBal8 (KBase ^ p) (KBase ^ a) q splits base pw))
                          (pmPow q B (off + 2 ^ d)) := by
      have h1 := pmCong_trans hq0 hhi_c (pmCong_mul hq0 hc hpw_c)
      have hadd : ∀ r s : Nat, pmPow q B (r + s) = pmMul q (pmPow q B r) (pmPow q B s) := by
        intro r s; induction s with
        | zero =>
          rw [Nat.add_zero]; change pmPow q B r = pmMul q (pmPow q B r) [1]
          rw [pmMul_one_right]
          cases r with
          | zero =>
            change [1] = pmTrim q [1]; change [1] = match 1 % q with | 0 => [] | k + 1 => [k + 1]
            rw [Nat.mod_eq_of_lt hv.2.2.1]
          | succ _ => exact (pmTrim_pmMul q _ _).symm
        | succ s' ihs =>
          rw [Nat.add_succ]
          change pmMul q (pmPow q B (r + s')) B = pmMul q (pmPow q B r) (pmMul q (pmPow q B s') B)
          rw [ihs, pmMul_assoc]
      rw [← hadd] at h1; exact h1
    exact IsBalBabyTree.node (buildBabyTreeBal_spec hv hsp B htl off base hbd hc)
                             (buildBabyTreeBal_spec hv hsp B htl (off + 2 ^ d) _ hhi_bd hhi_pow)

private theorem pmEvalPoly_kron_split_b {q : Nat} (B : PolyMod) :
    ∀ (m1 m2 x : Nat),
      pmEvalPoly q (kronToPM q (m1 + m2) x) B =
      pmAdd q (pmEvalPoly q (kronToPM q m1 (x % KBase ^ m1)) B)
              (pmMul q (pmPow q B m1) (pmEvalPoly q (kronToPM q m2 (x / KBase ^ m1)) B)) := by
  have heval_trim : ∀ P : PolyMod, pmEvalPoly q (pmTrim q P) B = pmEvalPoly q P B := by
    intro P; induction P with
    | nil => rfl
    | cons c cs ih =>
      have hcons : pmTrim q (c :: cs) = match pmTrim q cs with | [] => (match c % q with | 0 => [] | r + 1 => [r + 1]) | t => (c % q) :: t := rfl
      rw [hcons]
      cases hcs : pmTrim q cs with
      | nil =>
        rw [hcs] at ih
        have hcs0 : pmEvalPoly q cs B = [] := ih.symm
        change pmEvalPoly q (match c % q with | 0 => [] | r + 1 => [r + 1]) B =
               pmAdd q [c % q] (pmMul q B (pmEvalPoly q cs B))
        have hmz : pmMul q B [] = [] := by
          refine pmEq_of_trim_coeff (pmTrim_pmMul q _ _) rfl (fun j => ?_)
          rw [pmCoeff_pmMul]
          have hz : nSum (j + 1) (fun i => pmCoeff B i * pmCoeff [] (j - i)) = 0 :=
            nSum_zero_b (j + 1) _ (fun i _ => by change pmCoeff B i * 0 = 0; exact Nat.mul_zero _)
          rw [hz, Nat.zero_mod]; rfl
        rw [hcs0, hmz, pmAdd_zero_right]
        cases hc : c % q with
        | zero => change [] = pmTrim q [0]; change [] = match 0 % q with | 0 => [] | r + 1 => [r + 1]; rw [Nat.zero_mod]
        | succ r =>
          change pmAdd q [(r + 1) % q] (pmMul q B []) = pmTrim q [r + 1]
          rw [hmz, pmAdd_zero_right]
          change (match (r + 1) % q % q with | 0 => [] | k + 1 => [k + 1]) = (match (r + 1) % q with | 0 => [] | k + 1 => [k + 1])
          rw [Nat.mod_mod]
      | cons t ts =>
        rw [hcs] at ih
        change pmAdd q [c % q % q] (pmMul q B (pmEvalPoly q (t :: ts) B)) =
               pmAdd q [c % q] (pmMul q B (pmEvalPoly q cs B))
        rw [Nat.mod_mod, ih]
  intro m1; induction m1 with
  | zero =>
    intro m2 x
    rw [Nat.zero_add, Nat.pow_zero, Nat.div_one]
    change pmEvalPoly q (kronToPM q m2 x) B = pmAdd q [] (pmMul q [1] (pmEvalPoly q (kronToPM q m2 x) B))
    rw [pmMul_one_left, pmAdd_zero_left, pmTrim_idem]
    have htr : ∀ P : PolyMod, pmTrim q (pmEvalPoly q P B) = pmEvalPoly q P B := fun P => by
      cases P with | nil => rfl | cons _ _ => exact pmTrim_pmAdd q _ _
    exact (htr _).symm
  | succ k ih =>
    intro m2 x
    unfold kronToPM; rw [heval_trim, heval_trim, heval_trim, Nat.succ_add]
    change pmAdd q [x % KBase % q % q] (pmMul q B (pmEvalPoly q (kronToPMRaw q (k + m2) (x / KBase)) B)) =
           pmAdd q (pmAdd q [x % KBase ^ (k + 1) % KBase % q % q] (pmMul q B (pmEvalPoly q (kronToPMRaw q k (x % KBase ^ (k + 1) / KBase)) B)))
                   (pmMul q (pmMul q (pmPow q B k) B) (pmEvalPoly q (kronToPMRaw q m2 (x / KBase ^ (k + 1))) B))
    have hrec := ih m2 (x / KBase)
    unfold kronToPM at hrec; rw [heval_trim, heval_trim, heval_trim] at hrec
    have hmod0 : x % KBase ^ (k + 1) % KBase = x % KBase := by
      have h1 := limb_mod_pow x (k + 1) 0; rw [ite_pos_b (Nat.zero_lt_succ k)] at h1
      unfold limb at h1; rw [Nat.pow_zero, Nat.div_one, Nat.div_one] at h1; exact h1
    have hdiv_mod : x % KBase ^ (k + 1) / KBase = (x / KBase) % KBase ^ k := by
      have h1 : ∀ j, limb (x % KBase ^ (k + 1) / KBase) j = limb ((x / KBase) % KBase ^ k) j := fun j => by
        have hL := limb_div_pow (x % KBase ^ (k + 1)) 1 j; rw [Nat.pow_one] at hL; rw [hL, limb_mod_pow, limb_mod_pow]
        have hR := limb_div_pow x 1 j; rw [Nat.pow_one] at hR; rw [hR]
        cases Nat.lt_or_ge j k with
        | inl hlt => rw [ite_pos_b hlt, ite_pos_b (by rw [Nat.add_comm]; exact Nat.succ_lt_succ hlt)]
        | inr hge => rw [ite_neg_b (Nat.not_lt_of_ge hge), ite_neg_b (Nat.not_lt_of_ge (by rw [Nat.add_comm 1 j]; exact Nat.succ_le_succ hge))]
      have heq_limbs : ∀ n u v, u < KBase ^ n → v < KBase ^ n → (∀ j, limb u j = limb v j) → u = v := by
        intro n; induction n with
        | zero => intro u v hu hv _; exact (Nat.lt_one_iff.mp hu).trans (Nat.lt_one_iff.mp hv).symm
        | succ r ihr =>
          intro u v hu hv hl
          have hdm_u := Nat.div_add_mod u KBase; have hdm_v := Nat.div_add_mod v KBase
          have hm : u % KBase = v % KBase := by
            have := hl 0; unfold limb at this; rw [Nat.pow_zero, Nat.div_one, Nat.div_one] at this; exact this
          have hdu : u / KBase < KBase ^ r := by
            apply nat_lt_of_mul_lt_mul_left_b (a := KBase)
            have hle : KBase * (u / KBase) ≤ u := by
              have h1 := Nat.le_add_right (KBase * (u / KBase)) (u % KBase); rw [hdm_u] at h1; exact h1
            rw [Nat.mul_comm KBase (KBase ^ r), ← Nat.pow_succ]; exact Nat.lt_of_le_of_lt hle hu
          have hdv : v / KBase < KBase ^ r := by
            apply nat_lt_of_mul_lt_mul_left_b (a := KBase)
            have hle : KBase * (v / KBase) ≤ v := by
              have h1 := Nat.le_add_right (KBase * (v / KBase)) (v % KBase); rw [hdm_v] at h1; exact h1
            rw [Nat.mul_comm KBase (KBase ^ r), ← Nat.pow_succ]; exact Nat.lt_of_le_of_lt hle hv
          have hd : u / KBase = v / KBase := ihr _ _ hdu hdv (fun j => by
            have h1' := limb_div_pow u 1 j; have h2' := limb_div_pow v 1 j
            rw [Nat.pow_one] at h1' h2'; rw [h1', h2']; exact hl (1 + j))
          rw [← hdm_u, ← hdm_v, hd, hm]
      have hL_lt : x % KBase ^ (k + 1) / KBase < KBase ^ k := by
        apply nat_lt_of_mul_lt_mul_left_b (a := KBase)
        have hdm := Nat.div_add_mod (x % KBase ^ (k + 1)) KBase
        have hle : KBase * (x % KBase ^ (k + 1) / KBase) ≤ x % KBase ^ (k + 1) := by
          have h1' := Nat.le_add_right (KBase * (x % KBase ^ (k + 1) / KBase)) (x % KBase ^ (k + 1) % KBase)
          rw [hdm] at h1'; exact h1'
        rw [Nat.mul_comm KBase (KBase ^ k), ← Nat.pow_succ]
        exact Nat.lt_of_le_of_lt hle (Nat.mod_lt x (Nat.pow_pos KBase_pos))
      exact heq_limbs k _ _ hL_lt (Nat.mod_lt _ (Nat.pow_pos KBase_pos)) h1
    have hdiv_div : x / KBase / KBase ^ k = x / KBase ^ (k + 1) := by
      rw [Nat.div_div_eq_div_mul, Nat.mul_comm KBase (KBase ^ k), ← Nat.pow_succ]
    rw [hdiv_div] at hrec
    rw [hrec, hmod0, hdiv_mod, pmMul_add_right, pmAdd_assoc]
    apply congrArg (pmAdd q _); apply congrArg (pmAdd q _)
    rw [← pmMul_assoc, pmMul_comm q B (pmPow q B k)]

private theorem dotBTree_bal_sound {p a q k_sp : Nat}
    (hv : ValidBalKronParams p a q k_sp) (B : PolyMod) :
    ∀ {d : Nat} {sp : List Nat} {off : Nat} {bt : BTree},
      d ≤ 4 → IsSplitChain KBase d sp → IsBalBabyTree p a q B d off bt →
      ∀ x : Nat, (∀ j, j < 2 ^ d → limb x j < q) →
        LimbsBounded (2 ^ d * (q * q)) p (dotBTree sp x bt) ∧
        pmCong q (balTrinomPM p a q)
          (kronToPM q p (dotBTree sp x bt))
          (pmMul q (pmPow q B off) (pmEvalPoly q (kronToPM q (2 ^ d) x) B))
  | 0, _, off, BTree.leaf v, _, .zero, .leaf hbx hbc, x, hx => by
    have hq0 : 0 < q := Nat.lt_of_lt_of_le (by decide : 0 < 2) hv.2.2.1
    have hx0 : x % KBase < q := by
      have := hx 0 (by decide : 0 < 2 ^ 0); unfold limb at this; rw [Nat.pow_zero, Nat.div_one] at this; exact this
    have hq2K : q * q < KBase := by
      have h1 : q * q ≤ 16 * q * q := by
        rw [Nat.mul_assoc 16 q q]; exact Nat.le_mul_of_pos_left _ (by decide : 0 < 16)
      exact Nat.lt_of_le_of_lt (Nat.le_trans h1 (Nat.le_add_right _ _)) hv.2.2.2.2
    have hscale_limb : ∀ j, limb ((x % KBase) * v) j = (x % KBase) * limb v j := fun j => by
      have hL : ∀ k, nSum (k + 1) (fun i => limb (x % KBase) i * limb v (k - i)) < KBase := fun k => by
        rw [nSum_single_b (k + 1) 0 (Nat.succ_pos k) _ (fun i _ hne => by
          rw [limb_ge_zero (p := 1) (by rw [Nat.pow_one]; exact Nat.mod_lt x KBase_pos) (Nat.pos_of_ne_zero hne), Nat.zero_mul])]
        rw [Nat.sub_zero]
        have h0 : limb (x % KBase) 0 = x % KBase := by unfold limb; rw [Nat.pow_zero, Nat.div_one, Nat.mod_mod]
        rw [h0]
        cases Nat.lt_or_ge k p with
        | inl hlt => exact Nat.lt_trans (mul_lt_mul_of_lt_lt_b hx0 (hbx.2 k hlt)) hq2K
        | inr hge => rw [limb_ge_zero hbx.1 hge, Nat.mul_zero]; exact KBase_pos
      have hm := limb_mul_no_carry 1 (x % KBase) v (by rw [Nat.pow_one]; exact Nat.mod_lt x KBase_pos) hL j
      rw [hm, nSum_single_b (j + 1) 0 (Nat.succ_pos j) _ (fun i _ hne => by
        rw [limb_ge_zero (p := 1) (by rw [Nat.pow_one]; exact Nat.mod_lt x KBase_pos) (Nat.pos_of_ne_zero hne), Nat.zero_mul]),
        Nat.sub_zero]
      have h0 : limb (x % KBase) 0 = x % KBase := by unfold limb; rw [Nat.pow_zero, Nat.div_one, Nat.mod_mod]
      rw [h0]
    have hltp : (x % KBase) * v < KBase ^ p :=
      limb_eq_lt_pow p _ (fun j hj => by rw [hscale_limb j, limb_ge_zero hbx.1 hj, Nat.mul_zero])
    dsimp only [dotBTree]
    refine ⟨⟨hltp, fun j hj => by rw [hscale_limb j, Nat.pow_zero, Nat.one_mul]; exact mul_lt_mul_of_lt_lt_b hx0 (hbx.2 j hj)⟩, ?_⟩
    change pmCong q (balTrinomPM p a q) (kronToPM q p ((x % KBase) * v))
           (pmMul q (pmPow q B off) (pmEvalPoly q (kronToPM q 1 x) B))
    have h1pm : pmEvalPoly q (kronToPM q 1 x) B = pmTrim q [x % KBase % q] := by
      unfold kronToPM kronToPMRaw
      have hmz : pmMul q B [] = [] := by
        refine pmEq_of_trim_coeff (pmTrim_pmMul q _ _) rfl (fun j => ?_)
        rw [pmCoeff_pmMul]
        have hz : nSum (j + 1) (fun i => pmCoeff B i * pmCoeff [] (j - i)) = 0 :=
          nSum_zero_b (j + 1) _ (fun i _ => by change pmCoeff B i * 0 = 0; exact Nat.mul_zero _)
        rw [hz, Nat.zero_mod]; rfl
      change pmEvalPoly q (match x % KBase % q % q with | 0 => [] | r + 1 => [r + 1]) B =
             match x % KBase % q % q with | 0 => [] | r + 1 => [r + 1]
      cases hm : x % KBase % q % q with
      | zero => rfl
      | succ r =>
        change pmAdd q [(r + 1) % q] (pmMul q B []) = [r + 1]
        rw [hmz, pmAdd_zero_right]
        have hltq : r + 1 < q := by rw [← hm]; exact Nat.mod_lt _ hq0
        change (match (r + 1) % q % q with | 0 => [] | k + 1 => [k + 1]) = [r + 1]
        rw [Nat.mod_eq_of_lt hltq, Nat.mod_eq_of_lt hltq]
    rw [h1pm, pmMul_trim_right]
    have hsc_pm : kronToPM q p ((x % KBase) * v) = pmMul q (kronToPM q p v) [x % KBase % q] := by
      refine pmEq_of_trim_coeff (pmTrim_kronToPM q _ _) (pmTrim_pmMul q _ _) (fun j => ?_)
      rw [pmCoeff_kronToPM_b, pmCoeff_pmMul]
      have hsingle : nSum (j + 1) (fun i => pmCoeff (kronToPM q p v) i * pmCoeff [x % KBase % q] (j - i)) =
                     pmCoeff (kronToPM q p v) j * (x % KBase % q) := by
        rw [nSum_single_b (j + 1) j (Nat.lt_succ_self j) _ (fun i hi hne => by
          cases hsub : j - i with
          | zero => exact False.elim (hne (Nat.le_antisymm (Nat.le_of_lt_succ hi) (Nat.le_of_sub_eq_zero hsub)))
          | succ _ => exact Nat.mul_zero _)]
        rw [Nat.sub_self]; rfl
      rw [hsingle, pmCoeff_kronToPM_b]
      cases Nat.lt_or_ge j p with
      | inl hlt => rw [ite_pos_b hlt, ite_pos_b hlt, hscale_limb j, Nat.mul_comm (x % KBase), Nat.mul_mod, Nat.mod_mod]
      | inr hge => rw [ite_neg_b (Nat.not_lt_of_ge hge), ite_neg_b (Nat.not_lt_of_ge hge), Nat.zero_mul, Nat.zero_mod, Nat.zero_mod]
    rw [hsc_pm]
    exact pmCong_mul hq0 hbc (pmCong_refl hq0 _ _)
  | d + 1, _ :: sp_tl, off, BTree.node l r, hd4, .succ hsp_tl, .node hbt_l hbt_r, x, hx => by
    have hq0 : 0 < q := Nat.lt_of_lt_of_le (by decide : 0 < 2) hv.2.2.1
    dsimp only [dotBTree]
    cases hx0 : (x == 0) with
    | true =>
      have hx_eq : x = 0 := nat_beq_eq_true_b.mp hx0
      rw [hx_eq]
      refine ⟨⟨Nat.pow_pos KBase_pos, fun j _ => ?_⟩, ?_⟩
      · unfold limb; rw [Nat.zero_div, Nat.zero_mod]
        exact Nat.mul_pos (Nat.pow_pos (by decide : 0 < 2)) (Nat.mul_pos hq0 hq0)
      · rw [kronToPM_zero, kronToPM_zero]
        have hmz : pmMul q (pmPow q B off) [] = [] := by
          refine pmEq_of_trim_coeff (pmTrim_pmMul q _ _) rfl (fun j => ?_)
          rw [pmCoeff_pmMul]
          have hz : nSum (j + 1) (fun i => pmCoeff (pmPow q B off) i * pmCoeff [] (j - i)) = 0 :=
            nSum_zero_b (j + 1) _ (fun i _ => by change pmCoeff (pmPow q B off) i * 0 = 0; exact Nat.mul_zero _)
          rw [hz, Nat.zero_mod]; rfl
        change pmCong q (balTrinomPM p a q) [] (pmMul q (pmPow q B off) [])
        rw [hmz]; exact pmCong_refl hq0 _ _
    | false =>
      have hd_le : d ≤ 4 := Nat.le_of_succ_le hd4
      have hlo_x : ∀ j, j < 2 ^ d → limb (x % KBase ^ (2 ^ d)) j < q := fun j hj => by
        rw [limb_mod_pow, ite_pos_b hj]; exact hx j (Nat.lt_of_lt_of_le hj (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_succ d)))
      have hhi_x : ∀ j, j < 2 ^ d → limb (x / KBase ^ (2 ^ d)) j < q := fun j hj => by
        rw [limb_div_pow]; exact hx (2 ^ d + j) (by rw [Nat.pow_succ, Nat.mul_two]; exact Nat.add_lt_add_left hj (2 ^ d))
      have ⟨hl_bd, hl_c⟩ := dotBTree_bal_sound hv B hd_le hsp_tl hbt_l (x % KBase ^ (2 ^ d)) hlo_x
      have ⟨hr_bd, hr_c⟩ := dotBTree_bal_sound hv B hd_le hsp_tl hbt_r (x / KBase ^ (2 ^ d)) hhi_x
      have hpow_le16 : 2 ^ (d + 1) ≤ 16 := Nat.pow_le_pow_right (by decide : 0 < 2) hd4
      have h2d_eq : 2 ^ d * (q * q) + 2 ^ d * (q * q) = 2 ^ (d + 1) * (q * q) := by
        rw [Nat.pow_succ, Nat.mul_two, Nat.add_mul]
      have hboundK : 2 ^ (d + 1) * (q * q) < KBase := by
        have h1 : 2 ^ (d + 1) * (q * q) ≤ 16 * q * q := by
          rw [Nat.mul_assoc 16 q q]; exact Nat.mul_le_mul_right _ hpow_le16
        exact Nat.lt_of_le_of_lt (Nat.le_trans h1 (Nat.le_add_right _ _)) hv.2.2.2.2
      have hadd_lt : ∀ i, limb (dotBTree sp_tl (x % KBase ^ (2 ^ d)) l) i + limb (dotBTree sp_tl (x / KBase ^ (2 ^ d)) r) i < KBase := fun i => by
        cases Nat.lt_or_ge i p with
        | inl hi =>
          exact Nat.lt_of_lt_of_le (Nat.add_lt_add (hl_bd.2 i hi) (hr_bd.2 i hi)) (by rw [h2d_eq]; exact Nat.le_of_lt hboundK)
        | inr hi => rw [limb_ge_zero hl_bd.1 hi, limb_ge_zero hr_bd.1 hi]; exact KBase_pos
      have hadd_limb : ∀ j, limb (dotBTree sp_tl (x % KBase ^ (2 ^ d)) l + dotBTree sp_tl (x / KBase ^ (2 ^ d)) r) j =
          limb (dotBTree sp_tl (x % KBase ^ (2 ^ d)) l) j + limb (dotBTree sp_tl (x / KBase ^ (2 ^ d)) r) j := fun j =>
        limb_add_no_carry j _ _ (fun i _ => hadd_lt i)
      have hsum_ltp : dotBTree sp_tl (x % KBase ^ (2 ^ d)) l + dotBTree sp_tl (x / KBase ^ (2 ^ d)) r < KBase ^ p :=
        limb_eq_lt_pow p _ (fun j hj => by rw [hadd_limb j, limb_ge_zero hl_bd.1 hj, limb_ge_zero hr_bd.1 hj])
      refine ⟨⟨hsum_ltp, fun j hj => by rw [hadd_limb j, ← h2d_eq]; exact Nat.add_lt_add (hl_bd.2 j hj) (hr_bd.2 j hj)⟩, ?_⟩
      have hadd_pm : kronToPM q p (dotBTree sp_tl (x % KBase ^ (2 ^ d)) l + dotBTree sp_tl (x / KBase ^ (2 ^ d)) r) =
          pmAdd q (kronToPM q p (dotBTree sp_tl (x % KBase ^ (2 ^ d)) l)) (kronToPM q p (dotBTree sp_tl (x / KBase ^ (2 ^ d)) r)) := by
        refine pmEq_of_trim_coeff (pmTrim_kronToPM q _ _) (pmTrim_pmAdd q _ _) (fun j => ?_)
        rw [pmCoeff_kronToPM_b, pmCoeff_pmAdd, pmCoeff_kronToPM_b, pmCoeff_kronToPM_b]
        cases Nat.lt_or_ge j p with
        | inl hj => rw [ite_pos_b hj, ite_pos_b hj, ite_pos_b hj, hadd_limb j, Nat.add_mod, Nat.mod_mod]
        | inr hj => rw [ite_neg_b (Nat.not_lt_of_ge hj), ite_neg_b (Nat.not_lt_of_ge hj), ite_neg_b (Nat.not_lt_of_ge hj), Nat.add_zero, Nat.zero_mod, Nat.zero_mod]
      rw [hadd_pm]
      have h2d : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [Nat.pow_succ, Nat.mul_two]
      rw [h2d, pmEvalPoly_kron_split_b B (2 ^ d) (2 ^ d) x, pmMul_add_right]
      have hpow_add : pmPow q B (off + 2 ^ d) = pmMul q (pmPow q B off) (pmPow q B (2 ^ d)) := by
        have hadd : ∀ r s : Nat, pmPow q B (r + s) = pmMul q (pmPow q B r) (pmPow q B s) := by
          intro r s; induction s with
          | zero =>
            rw [Nat.add_zero]; change pmPow q B r = pmMul q (pmPow q B r) [1]
            rw [pmMul_one_right]
            cases r with
            | zero =>
              change [1] = pmTrim q [1]; change [1] = match 1 % q with | 0 => [] | k + 1 => [k + 1]
              rw [Nat.mod_eq_of_lt hv.2.2.1]
            | succ _ => exact (pmTrim_pmMul q _ _).symm
          | succ s' ihs =>
            rw [Nat.add_succ]
            change pmMul q (pmPow q B (r + s')) B = pmMul q (pmPow q B r) (pmMul q (pmPow q B s') B)
            rw [ihs, pmMul_assoc]
        exact hadd off (2 ^ d)
      rw [hpow_add, pmMul_assoc] at hr_c
      exact pmCong_add hq0 hl_c hr_c

private theorem compTreeBal_sound {p a q k_sp kb : Nat} {splits babySplits : List Nat} {bt : BTree} {B : PolyMod}
    (hv : ValidBalKronParams p a q k_sp) (hsp : IsSplitChain KBase8 k_sp splits)
    (hkb4 : kb ≤ 4) (hbsp : IsSplitChain KBase kb babySplits) (hbt : IsBalBabyTree p a q B kb 0 bt) :
    ∀ {kg : Nat} {gSp gPows : List Nat},
      IsSplitChain (KBase ^ (2 ^ kb)) kg gSp →
      IsBalPowChain p a q (pmPow q B (2 ^ kb)) kg gPows →
      ∀ x : Nat, (∀ j, j < 2 ^ (kb + kg) → limb x j < q) →
        LimbsBounded q p (compTreeBal (KBase ^ p) (KBase ^ a) q splits babySplits bt gSp gPows x) ∧
        pmCong q (balTrinomPM p a q)
          (kronToPM q p (compTreeBal (KBase ^ p) (KBase ^ a) q splits babySplits bt gSp gPows x))
          (pmEvalPoly q (kronToPM q (2 ^ (kb + kg)) x) B)
  | 0, _, _, .zero, .zero, x, hx => by
    have hq0 : 0 < q := Nat.lt_of_lt_of_le (by decide : 0 < 2) hv.2.2.1
    have hqK : q ≤ KBase := Nat.le_of_lt (validBalKron_q_lt_KBase hv)
    rw [Nat.add_zero] at hx ⊢
    have ⟨hdot_bd, hdot_c⟩ := dotBTree_bal_sound hv B hkb4 hbsp hbt x hx
    have ⟨hmod_bd, hmod_pm⟩ := modLimbs8_sound hq0 hqK hv.2.2.2.1 hsp hdot_bd.1
    refine ⟨hmod_bd, ?_⟩
    change pmCong q _ (kronToPM q p (modLimbs8 q splits (dotBTree babySplits x bt))) _
    rw [hmod_pm]
    change pmCong q _ (kronToPM q p (dotBTree babySplits x bt)) (pmMul q [1] (pmEvalPoly q (kronToPM q (2 ^ kb) x) B)) at hdot_c
    rw [pmMul_one_left] at hdot_c
    have htr : ∀ P : PolyMod, pmTrim q (pmEvalPoly q P B) = pmEvalPoly q P B := fun P => by
      cases P with | nil => rfl | cons _ _ => exact pmTrim_pmAdd q _ _
    rw [htr] at hdot_c; exact hdot_c
  | kg + 1, _ :: gss, gp :: gps, .succ hgsp_tl, .succ hgp_bd hgp_c hgp_tl, x, hx => by
    have hq0 : 0 < q := Nat.lt_of_lt_of_le (by decide : 0 < 2) hv.2.2.1
    have hqK : q ≤ KBase := Nat.le_of_lt (validBalKron_q_lt_KBase hv)
    have hpow_eq : (KBase ^ (2 ^ kb)) ^ (2 ^ kg) = KBase ^ (2 ^ (kb + kg)) := by
      rw [← Nat.pow_mul, ← Nat.pow_add]
    have hlo_x : ∀ j, j < 2 ^ (kb + kg) → limb (x % (KBase ^ (2 ^ kb)) ^ (2 ^ kg)) j < q := fun j hj => by
      rw [hpow_eq, limb_mod_pow, ite_pos_b hj]
      exact hx j (Nat.lt_of_lt_of_le hj (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_succ _)))
    have hhi_x : ∀ j, j < 2 ^ (kb + kg) → limb (x / (KBase ^ (2 ^ kb)) ^ (2 ^ kg)) j < q := fun j hj => by
      rw [hpow_eq, limb_div_pow]
      exact hx (2 ^ (kb + kg) + j) (by rw [Nat.add_succ, Nat.pow_succ, Nat.mul_two]; exact Nat.add_lt_add_left hj _)
    let loVal := compTreeBal (KBase ^ p) (KBase ^ a) q splits babySplits bt gss gps (x % (KBase ^ (2 ^ kb)) ^ (2 ^ kg))
    let hiVal := compTreeBal (KBase ^ p) (KBase ^ a) q splits babySplits bt gss gps (x / (KBase ^ (2 ^ kb)) ^ (2 ^ kg))
    let mulVal := kronMulBal8 (KBase ^ p) (KBase ^ a) q splits hiVal gp
    have ⟨hlo_bd, hlo_c⟩ := compTreeBal_sound hv hsp hkb4 hbsp hbt hgsp_tl hgp_tl (x % (KBase ^ (2 ^ kb)) ^ (2 ^ kg)) hlo_x
    have ⟨hhi_bd, hhi_c⟩ := compTreeBal_sound hv hsp hkb4 hbsp hbt hgsp_tl hgp_tl (x / (KBase ^ (2 ^ kb)) ^ (2 ^ kg)) hhi_x
    have ⟨hmul_bd, hmul_c⟩ := kronMulBal8_sound hv hsp hhi_bd hgp_bd
    have h2qK : q + q < KBase := by
      have h1 : q + q ≤ 16 * q * q := by
        rw [← Nat.two_mul]
        have hq1 : 1 ≤ q := Nat.le_trans (by decide : 1 ≤ 2) hv.2.2.1
        have h16 : 2 ≤ 16 * q := Nat.le_trans (by decide : 2 ≤ 16) (Nat.le_mul_of_pos_right 16 hq1)
        exact Nat.mul_le_mul_right q h16
      exact Nat.lt_of_le_of_lt (Nat.le_trans h1 (Nat.le_add_right _ _)) hv.2.2.2.2
    have hadd_limb : ∀ j, limb (loVal + mulVal) j = limb loVal j + limb mulVal j := fun j =>
      limb_add_no_carry j loVal mulVal (fun i _ => by
        cases Nat.lt_or_ge i p with
        | inl hi => exact Nat.lt_trans (Nat.add_lt_add (hlo_bd.2 i hi) (hmul_bd.2 i hi)) h2qK
        | inr hi => rw [limb_ge_zero hlo_bd.1 hi, limb_ge_zero hmul_bd.1 hi]; exact KBase_pos)
    have hsum_ltp : loVal + mulVal < KBase ^ p :=
      limb_eq_lt_pow p _ (fun j hj => by rw [hadd_limb j, limb_ge_zero hlo_bd.1 hj, limb_ge_zero hmul_bd.1 hj])
    have ⟨hmod_bd, hmod_pm⟩ := modLimbs8_sound hq0 hqK hv.2.2.2.1 hsp hsum_ltp
    dsimp only [compTreeBal]
    refine ⟨hmod_bd, ?_⟩
    change pmCong q (balTrinomPM p a q) (kronToPM q p (modLimbs8 q splits (loVal + mulVal))) _
    rw [hmod_pm]
    have hadd_pm : kronToPM q p (loVal + mulVal) = pmAdd q (kronToPM q p loVal) (kronToPM q p mulVal) := by
      refine pmEq_of_trim_coeff (pmTrim_kronToPM q _ _) (pmTrim_pmAdd q _ _) (fun j => ?_)
      rw [pmCoeff_kronToPM_b, pmCoeff_pmAdd, pmCoeff_kronToPM_b, pmCoeff_kronToPM_b]
      cases Nat.lt_or_ge j p with
      | inl hj => rw [ite_pos_b hj, ite_pos_b hj, ite_pos_b hj, hadd_limb j, Nat.add_mod, Nat.mod_mod]
      | inr hj => rw [ite_neg_b (Nat.not_lt_of_ge hj), ite_neg_b (Nat.not_lt_of_ge hj), ite_neg_b (Nat.not_lt_of_ge hj), Nat.add_zero, Nat.zero_mod, Nat.zero_mod]
    rw [hadd_pm]
    have hsplit : 2 ^ (kb + (kg + 1)) = 2 ^ (kb + kg) + 2 ^ (kb + kg) := by
      rw [Nat.add_succ, Nat.pow_succ, Nat.mul_two]
    rw [hsplit, pmEvalPoly_kron_split_b B _ _ x, ← hpow_eq]
    rw [pmPow_mul_b hv.2.2.1, ← Nat.pow_add] at hgp_c
    have hhi_tot : pmCong q (balTrinomPM p a q)
        (kronToPM q p mulVal)
        (pmMul q (pmPow q B (2 ^ (kb + kg))) (pmEvalPoly q (kronToPM q (2 ^ (kb + kg)) (x / (KBase ^ (2 ^ kb)) ^ (2 ^ kg))) B)) := by
      have h1 := pmCong_trans hq0 hmul_c (pmCong_mul hq0 hhi_c hgp_c)
      rw [pmMul_comm q _ (pmPow q B (2 ^ (kb + kg)))] at h1; exact h1
    exact pmCong_add hq0 hlo_c hhi_tot

private theorem kronCompBal8_sound {p a q k_sp kb kg : Nat} {splits : List Nat}
    (hv : ValidBalKronParams p a q k_sp) (hsp : IsSplitChain KBase8 k_sp splits)
    (hkb4 : kb ≤ 4) (hdeg : p ≤ 2 ^ (kb + kg))
    {x y : Nat} (hx : LimbsBounded q p x) (hy : LimbsBounded q p y) :
    LimbsBounded q p (kronCompBal8 (KBase ^ p) (KBase ^ a) q splits kb kg x y) ∧
    pmCong q (balTrinomPM p a q)
      (kronToPM q p (kronCompBal8 (KBase ^ p) (KBase ^ a) q splits kb kg x y))
      (pmEvalPoly q (kronToPM q p x) (kronToPM q p y)) := by
  have hq0 : 0 < q := Nat.lt_of_lt_of_le (by decide : 0 < 2) hv.2.2.1
  have hp1 : 1 ≤ p := Nat.lt_trans (Nat.lt_of_lt_of_le (by decide : 0 < 2) hv.1)
    (Nat.lt_of_le_of_lt (by rw [Nat.two_mul]; exact Nat.le_add_right a a) hv.2.1)
  have h1_bd : LimbsBounded q p 1 := ⟨
    Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (by decide : 1 < 2) KBase_ge2)
      (by have := Nat.pow_le_pow_right KBase_pos hp1; rw [Nat.pow_one] at this; exact this),
    fun j _ => by
      cases j with
      | zero => unfold limb; rw [Nat.pow_zero, Nat.div_one, Nat.mod_eq_of_lt KBase_ge2]; exact Nat.lt_of_lt_of_le (by decide : 1 < 2) hv.2.2.1
      | succ j' =>
        unfold limb
        have hlt : 1 < KBase ^ (j' + 1) := by
          have := Nat.pow_le_pow_right KBase_pos (Nat.succ_pos j'); rw [Nat.pow_one] at this
          exact Nat.lt_of_lt_of_le (by decide : 1 < 2) (Nat.le_trans KBase_ge2 this)
        rw [Nat.div_eq_of_lt hlt, Nat.zero_mod]; exact hq0⟩
  have hy_pow0 : pmCong q (balTrinomPM p a q) (kronToPM q p y) (pmPow q (kronToPM q p y) (2 ^ 0)) := by
    rw [Nat.pow_zero]; change pmCong q _ (kronToPM q p y) (pmMul q [1] (kronToPM q p y))
    rw [pmMul_one_left, pmTrim_kronToPM]; exact pmCong_refl hq0 _ _
  have ⟨hbp_chain, hbg_bd, hbg_c⟩ := buildPowRevBal_spec hv hsp (kronToPM q p y) kb 0 y [] hy hy_pow0 IsBalPowChain.zero
  rw [Nat.add_zero] at hbp_chain hbg_c
  have hbg_pow0 : pmCong q (balTrinomPM p a q) (kronToPM q p (buildPowRevBal (KBase ^ p) (KBase ^ a) q splits kb y []).2)
                         (pmPow q (pmPow q (kronToPM q p y) (2 ^ kb)) (2 ^ 0)) := by
    rw [Nat.pow_zero]; change pmCong q _ _ (pmMul q [1] (pmPow q (kronToPM q p y) (2 ^ kb)))
    rw [pmMul_one_left]
    have htr : pmTrim q (pmPow q (kronToPM q p y) (2 ^ kb)) = pmPow q (kronToPM q p y) (2 ^ kb) := by
      have hpos : 1 ≤ 2 ^ kb := Nat.pow_pos (by decide : 0 < 2)
      cases h2 : 2 ^ kb with
      | zero => rw [h2] at hpos; cases hpos
      | succ _ => exact pmTrim_pmMul q _ _
    rw [htr]; exact hbg_c
  have ⟨hgp_chain, _, _⟩ := buildPowRevBal_spec hv hsp (pmPow q (kronToPM q p y) (2 ^ kb)) kg 0 _ [] hbg_bd hbg_pow0 IsBalPowChain.zero
  rw [Nat.add_zero] at hgp_chain
  have hbt := buildBabyTreeBal_spec hv hsp (kronToPM q p y) hbp_chain 0 1 h1_bd
    (by rw [kronToPM_one hv.2.2.1 hp1]; exact pmCong_refl hq0 _ _)
  have h2kb_lt : 2 ^ kb < 2 ^ 20 :=
    Nat.lt_of_le_of_lt (Nat.pow_le_pow_right (by decide : 0 < 2) hkb4) (by decide : 2 ^ 4 < 2 ^ 20)
  have hfp : fastPow KBase (2 ^ kb) = KBase ^ (2 ^ kb) := fastPow_eq h2kb_lt
  have hx_all : ∀ j, j < 2 ^ (kb + kg) → limb x j < q := fun j _ => by
    cases Nat.lt_or_ge j p with
    | inl hlt => exact hx.2 j hlt
    | inr hge => rw [limb_ge_zero hx.1 hge]; exact hq0
  unfold kronCompBal8; dsimp only; rw [hfp]
  have ⟨hc_bd, hc_c⟩ := compTreeBal_sound hv hsp hkb4 (buildSplitPows_chain KBase kb) hbt
    (buildSplitPows_chain (KBase ^ (2 ^ kb)) kg) hgp_chain x hx_all
  refine ⟨hc_bd, ?_⟩
  rw [← kronToPM_enlarge hdeg hx.1]; exact hc_c

/-! ### Balanced-Trinomial Frobenius Chain & Rabin Irreducibility Certifiers -/

/-- Valid balanced-trinomial Frobenius trace invariant: `x` encodes `t^(q^e) mod (t^p - t^a - 1, q)`. -/
def BalFrobValid (p a q e x : Nat) : Prop :=
  LimbsBounded q p x ∧ pmCong q (balTrinomPM p a q) (kronToPM q p x) (pmPow q pmT (q ^ e))

private theorem balFrobValid_base_fast {p a q k_sp bp ba x : Nat} {splits : List Nat}
    (hv : ValidBalKronParams p a q k_sp) (hsp : IsSplitChain KBase8 k_sp splits)
    (hp20 : p < 2 ^ 20) (hq14 : q < 2 ^ 14)
    (hbp : bp = fastPow KBase p) (hba : ba = fastPow KBase a)
    (hx : kronPowLoopBal8 bp ba q splits 14 q KBase 1 = x) :
    BalFrobValid p a q 1 x := by
  have ha20 : a < 2 ^ 20 := Nat.lt_trans (Nat.lt_of_le_of_lt (by rw [Nat.two_mul]; exact Nat.le_add_right a a) hv.2.1) hp20
  rw [hbp, fastPow_eq hp20, hba, fastPow_eq ha20] at hx
  have hq0 : 0 < q := Nat.lt_of_lt_of_le (by decide : 0 < 2) hv.2.2.1
  have hp2 : 2 ≤ p := Nat.le_trans hv.1 (Nat.le_of_lt (Nat.lt_of_le_of_lt (by rw [Nat.two_mul]; exact Nat.le_add_right a a) hv.2.1))
  have hp1 : 1 ≤ p := Nat.le_trans (by decide : 1 ≤ 2) hp2
  have h1_bd : LimbsBounded q p 1 := ⟨
    Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (by decide : 1 < 2) KBase_ge2)
      (by have := Nat.pow_le_pow_right KBase_pos hp1; rw [Nat.pow_one] at this; exact this),
    fun j _ => by
      cases j with
      | zero => unfold limb; rw [Nat.pow_zero, Nat.div_one, Nat.mod_eq_of_lt KBase_ge2]; exact Nat.lt_of_lt_of_le (by decide : 1 < 2) hv.2.2.1
      | succ j' =>
        unfold limb
        have hlt : 1 < KBase ^ (j' + 1) := by
          have := Nat.pow_le_pow_right KBase_pos (Nat.succ_pos j'); rw [Nat.pow_one] at this
          exact Nat.lt_of_lt_of_le (by decide : 1 < 2) (Nat.le_trans KBase_ge2 this)
        rw [Nat.div_eq_of_lt hlt, Nat.zero_mod]; exact hq0⟩
  have hK_bd : LimbsBounded q p KBase := ⟨
    Nat.lt_of_lt_of_le (by rw [Nat.pow_two]; have := Nat.mul_lt_mul_of_pos_left KBase_ge2 KBase_pos; rw [Nat.mul_one] at this; exact this)
      (Nat.pow_le_pow_right KBase_pos hp2),
    fun j _ => by
      cases j with
      | zero => unfold limb; rw [Nat.pow_zero, Nat.div_one, Nat.mod_self]; exact hq0
      | succ j' =>
        cases j' with
        | zero => unfold limb; rw [Nat.pow_one, Nat.div_self KBase_pos, Nat.mod_eq_of_lt KBase_ge2]; exact Nat.lt_of_lt_of_le (by decide : 1 < 2) hv.2.2.1
        | succ j'' =>
          unfold limb
          have hlt : KBase < KBase ^ (j'' + 2) := by
            have hpow : 2 ≤ KBase ^ (j'' + 1) := Nat.le_trans KBase_ge2 (Nat.le_self_pow (Nat.succ_ne_zero j'') KBase)
            have h2 := Nat.mul_lt_mul_of_pos_left hpow KBase_pos; rw [Nat.mul_one, Nat.mul_comm] at h2; exact h2
          rw [Nat.div_eq_of_lt hlt, Nat.zero_mod]; exact hq0⟩
  have ⟨hbd, hc⟩ := kronPowLoopBal8_sound hv hsp 14 q KBase 1 hq14 hK_bd h1_bd
  rw [hx, kronToPM_one hv.2.2.1 hp1, kronToPM_KBase hv.2.2.1 hp2, pmMul_one_left] at hc
  rw [hx] at hbd
  have htr : pmTrim q (pmPow q pmT q) = pmPow q pmT q := by
    cases hq_eq : q with
    | zero => rw [hq_eq] at hq0; cases hq0
    | succ _ => exact pmTrim_pmMul _ _ _
  rw [htr] at hc
  exact ⟨hbd, by rw [Nat.pow_one]; exact hc⟩

private theorem balFrobValid_comp_fast {p a q k_sp kb kg e1 e2 bp ba x y z : Nat} {splits : List Nat}
    (hv : ValidBalKronParams p a q k_sp) (hsp : IsSplitChain KBase8 k_sp splits)
    (hq : IsPrimeNat q) (hp20 : p < 2 ^ 20) (hkb4 : kb ≤ 4) (hdeg : p ≤ 2 ^ (kb + kg))
    (hbp : bp = fastPow KBase p) (hba : ba = fastPow KBase a)
    (hx : BalFrobValid p a q e1 x) (hy : BalFrobValid p a q e2 y)
    (hz : kronCompBal8 bp ba q splits kb kg x y = z) :
    BalFrobValid p a q (e1 + e2) z := by
  have ha20 : a < 2 ^ 20 := Nat.lt_trans (Nat.lt_of_le_of_lt (by rw [Nat.two_mul]; exact Nat.le_add_right a a) hv.2.1) hp20
  rw [hbp, fastPow_eq hp20, hba, fastPow_eq ha20] at hz
  have hq0 : 0 < q := Nat.lt_of_lt_of_le (by decide : 0 < 2) hv.2.2.1
  have ⟨hbd, hc⟩ := kronCompBal8_sound hv hsp hkb4 hdeg hx.1 hy.1
  rw [hz] at hbd hc
  exact ⟨hbd, pmCong_trans hq0 hc (frob_compose_step hq hx.2 hy.2)⟩

private theorem balFrobValid_pow_q_fast {p a q k_sp e bp ba x z : Nat} {splits : List Nat}
    (hv : ValidBalKronParams p a q k_sp) (hsp : IsSplitChain KBase8 k_sp splits)
    (hq : IsPrimeNat q) (hp20 : p < 2 ^ 20) (hq14 : q < 2 ^ 14)
    (hbp : bp = fastPow KBase p) (hba : ba = fastPow KBase a)
    (hx : BalFrobValid p a q e x)
    (hz : kronPowLoopBal8 bp ba q splits 14 q x 1 = z) :
    BalFrobValid p a q (e + 1) z := by
  have ha20 : a < 2 ^ 20 := Nat.lt_trans (Nat.lt_of_le_of_lt (by rw [Nat.two_mul]; exact Nat.le_add_right a a) hv.2.1) hp20
  rw [hbp, fastPow_eq hp20, hba, fastPow_eq ha20] at hz
  have hq0 : 0 < q := Nat.lt_of_lt_of_le (by decide : 0 < 2) hv.2.2.1
  have hp1 : 1 ≤ p := Nat.lt_trans (Nat.lt_of_lt_of_le (by decide : 0 < 2) hv.1)
    (Nat.lt_of_le_of_lt (by rw [Nat.two_mul]; exact Nat.le_add_right a a) hv.2.1)
  have h1_bd : LimbsBounded q p 1 := ⟨
    Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (by decide : 1 < 2) KBase_ge2)
      (by have := Nat.pow_le_pow_right KBase_pos hp1; rw [Nat.pow_one] at this; exact this),
    fun j _ => by
      cases j with
      | zero => unfold limb; rw [Nat.pow_zero, Nat.div_one, Nat.mod_eq_of_lt KBase_ge2]; exact Nat.lt_of_lt_of_le (by decide : 1 < 2) hv.2.2.1
      | succ j' =>
        unfold limb
        have hlt : 1 < KBase ^ (j' + 1) := by
          have := Nat.pow_le_pow_right KBase_pos (Nat.succ_pos j'); rw [Nat.pow_one] at this
          exact Nat.lt_of_lt_of_le (by decide : 1 < 2) (Nat.le_trans KBase_ge2 this)
        rw [Nat.div_eq_of_lt hlt, Nat.zero_mod]; exact hq0⟩
  have ⟨hbd, hc⟩ := kronPowLoopBal8_sound hv hsp 14 q x 1 hq14 hx.1 h1_bd
  rw [hz, kronToPM_one hv.2.2.1 hp1, pmMul_one_left] at hc
  rw [hz] at hbd
  have htr : pmTrim q (pmPow q (kronToPM q p x) q) = pmPow q (kronToPM q p x) q := by
    cases hq_eq : q with
    | zero => rw [hq_eq] at hq0; cases hq0
    | succ _ => exact pmTrim_pmMul _ _ _
  rw [htr] at hc
  exact ⟨hbd, pmCong_trans hq0 hc (frob_pow_q_step hq hx.2)⟩

/-- Balanced-tree root check: verifies `t^p - t^a - 1` has NO roots in `𝔽_q`. -/
def checkNoRootBalTrinom (p a q : Nat) : Bool :=
  if p < 4096 then
    allRangeTreeFuel 15 0 q (fun x =>
      ((natPowModLoop q 12 (x % q) p 1 + (q - natPowModLoop q 12 (x % q) a 1) + (q - 1)) % q) != 0)
  else false

/-- Balanced-tree root check excluding one known root `root` (for Dedekind square-free splitting). -/
def checkBalTrinomRootsExcept (p a q root fuel lo len : Nat) : Bool :=
  if p < 4096 then
    allRangeTreeFuel fuel lo len (fun x =>
      (x == root) || (((natPowModLoop q 12 (x % q) p 1 + (q - natPowModLoop q 12 (x % q) a 1) + (q - 1)) % q) != 0))
  else false

private theorem eval_balTrinomPM_eq {p a q x : Nat} (hq : 2 ≤ q) :
    pmEvalNat q (balTrinomPM p a q) x = (x ^ p % q + (q - x ^ a % q) + (q - 1)) % q := by
  have hq0 : 0 < q := Nat.lt_of_lt_of_le (by decide : 0 < 2) hq
  unfold balTrinomPM
  rw [pmEvalNat_sub hq0, pmEvalNat_pow hq, pmEvalNat_pmT, pmEvalNat_add hq0, pmEvalNat_pow hq, pmEvalNat_pmT]
  have he1 : pmEvalNat q [1] x = 1 % q := by change (1 + x * 0) % q = 1 % q; rw [Nat.mul_zero, Nat.add_zero]
  have hrmod : ∀ n : Nat, (x % q) ^ n % q = x ^ n % q := fun n => by
    induction n with
    | zero => rfl
    | succ n' ihn => rw [Nat.pow_succ, Nat.pow_succ, Nat.mul_mod, ihn, Nat.mod_mod, ← Nat.mul_mod]
  rw [he1, Nat.mod_eq_of_lt hq, hrmod p, hrmod a]
  let B := x ^ a % q
  have hB : B < q := Nat.mod_lt _ hq0
  have h1 : (q - (B + 1) % q) % q = ((q - B) + (q - 1)) % q := by
    have hsum : ((B + 1) % q + ((q - B) + (q - 1))) % q = 0 := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have hrearr : (B + 1) + ((q - B) + (q - 1)) = q + q := by
        have hq1 : 1 ≤ q := Nat.le_trans (by decide : 1 ≤ 2) hq
        rw [Nat.add_assoc B 1, ← Nat.add_assoc 1 (q - B), Nat.add_comm 1 (q - B),
            Nat.add_assoc (q - B) 1 (q - 1), ← Nat.add_assoc B,
            Nat.add_sub_of_le (Nat.le_of_lt hB), Nat.add_sub_of_le hq1]
      rw [hrearr, ← Nat.two_mul, Nat.mul_mod_left]
    have hle_m : (B + 1) % q ≤ q := Nat.le_of_lt (Nat.mod_lt _ hq0)
    have hcan : ∀ u v : Nat, u < q → v < q → ((B + 1) % q + u) % q = 0 → ((B + 1) % q + v) % q = 0 → u = v := by
      intro u v hu hv h0u h0v
      have hs1 : ((q - (B + 1) % q) + ((B + 1) % q + u)) % q = u := by
        rw [← Nat.add_assoc, Nat.sub_add_cancel hle_m, Nat.add_mod, Nat.mod_self, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hu]
      have hs2 : ((q - (B + 1) % q) + ((B + 1) % q + u)) % q = (q - (B + 1) % q) % q := by
        rw [Nat.add_mod, h0u, Nat.add_zero, Nat.mod_mod]
      have ht1 : ((q - (B + 1) % q) + ((B + 1) % q + v)) % q = v := by
        rw [← Nat.add_assoc, Nat.sub_add_cancel hle_m, Nat.add_mod, Nat.mod_self, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hv]
      have ht2 : ((q - (B + 1) % q) + ((B + 1) % q + v)) % q = (q - (B + 1) % q) % q := by
        rw [Nat.add_mod, h0v, Nat.add_zero, Nat.mod_mod]
      exact (hs1.symm.trans hs2).trans (ht2.symm.trans ht1)
    refine hcan _ _ (Nat.mod_lt _ hq0) (Nat.mod_lt _ hq0) ?_ ?_
    · rw [Nat.add_mod ((B + 1) % q) ((q - (B + 1) % q) % q), Nat.mod_mod (q - (B + 1) % q),
          ← Nat.add_mod ((B + 1) % q) (q - (B + 1) % q), Nat.add_sub_of_le hle_m, Nat.mod_self]
    · rw [Nat.add_mod ((B + 1) % q), Nat.mod_mod] at hsum
      rw [Nat.add_mod ((B + 1) % q), Nat.mod_mod, Nat.mod_mod]; exact hsum
  rw [Nat.mod_mod, Nat.add_mod (x ^ p % q), Nat.mod_mod, h1, Nat.add_assoc, Nat.mod_mod]
  conv => rhs; rw [Nat.add_mod, Nat.mod_mod]

private theorem checkNoRootBalTrinom_sound {p a q : Nat}
    (hap : a < p) (hp12 : p < 2 ^ 12) (hq : 2 ≤ q) (hck : checkNoRootBalTrinom p a q = true) :
    ∀ x : Nat, x < q → pmEvalNat q (balTrinomPM p a q) x ≠ 0 := by
  have hq0 : 0 < q := Nat.lt_of_lt_of_le (by decide : 0 < 2) hq
  have ha12 : a < 2 ^ 12 := Nat.lt_trans hap hp12
  unfold checkNoRootBalTrinom at hck; rw [ite_pos_b (hp12 : p < 4096)] at hck
  intro x hx hz
  have hpred := allRangeTreeFuel_sound 15 0 q _ hck x (Nat.zero_le x) (by rw [Nat.zero_add]; exact hx)
  have hp_pow : natPowModLoop q 12 (x % q) p 1 = x ^ p % q := by
    have h := natPowModLoop_eq hq0 12 x p 1 hp12; rw [Nat.mod_eq_of_lt hq, Nat.one_mul] at h; exact h
  have ha_pow : natPowModLoop q 12 (x % q) a 1 = x ^ a % q := by
    have h := natPowModLoop_eq hq0 12 x a 1 ha12; rw [Nat.mod_eq_of_lt hq, Nat.one_mul] at h; exact h
  rw [hp_pow, ha_pow, ← eval_balTrinomPM_eq hq, hz] at hpred; cases hpred

private theorem checkBalTrinomRootsExcept_sound {p a q root fuel lo len : Nat}
    (hap : a < p) (hp12 : p < 2 ^ 12) (hq : 2 ≤ q)
    (hck : checkBalTrinomRootsExcept p a q root fuel lo len = true) :
    ∀ x : Nat, lo ≤ x → x < lo + len → x ≠ root → pmEvalNat q (balTrinomPM p a q) x ≠ 0 := by
  have hq0 : 0 < q := Nat.lt_of_lt_of_le (by decide : 0 < 2) hq
  have ha12 : a < 2 ^ 12 := Nat.lt_trans hap hp12
  unfold checkBalTrinomRootsExcept at hck; rw [ite_pos_b (hp12 : p < 4096)] at hck
  intro x hlo hhi hne hz
  have hpred := allRangeTreeFuel_sound fuel lo len _ hck x hlo hhi
  have hbeq : (x == root) = false := by
    cases h : (x == root) with
    | false => rfl
    | true => exact False.elim (hne (nat_beq_eq_true_b.mp h))
  rw [hbeq] at hpred
  have hp_pow : natPowModLoop q 12 (x % q) p 1 = x ^ p % q := by
    have h := natPowModLoop_eq hq0 12 x p 1 hp12; rw [Nat.mod_eq_of_lt hq, Nat.one_mul] at h; exact h
  have ha_pow : natPowModLoop q 12 (x % q) a 1 = x ^ a % q := by
    have h := natPowModLoop_eq hq0 12 x a 1 ha12; rw [Nat.mod_eq_of_lt hq, Nat.one_mul] at h; exact h
  rw [hp_pow, ha_pow, ← eval_balTrinomPM_eq hq, hz] at hpred; cases hpred

private theorem balTrinom_irred_of_frob_cert {p a q : Nat}
    (ha2 : 2 ≤ a) (h2ap : 2 * a < p) (hp12 : p < 2 ^ 12)
    (hp : IsPrimeNat p) (hq : IsPrimeNat q)
    (hfrob : BalFrobValid p a q p KBase)
    (hnoRoot : checkNoRootBalTrinom p a q = true) :
    fpIsIrred q (pmOfPoly q (balTrinomZPoly p a)) ∧
    (∀ A B : BeyondTorsionAndCommutativity.ZPoly,
      zPolyIsMonic A → zPolyIsMonic B → polyMul A B = balTrinomZPoly p a → A = [1] ∨ B = [1]) := by
  have ha1 : 1 ≤ a := Nat.le_trans (by decide : 1 ≤ 2) ha2
  have hap : a < p := Nat.lt_of_le_of_lt (by rw [Nat.two_mul]; exact Nat.le_add_right a a) h2ap
  have hp2 : 2 ≤ p := Nat.le_trans ha2 (Nat.le_of_lt hap)
  have hq0 : 0 < q := Nat.lt_of_lt_of_le (by decide : 0 < 2) hq.1
  have ⟨hmon, hdeg⟩ := balTrinomPM_monic_deg ha1 hap hq.1
  have hfc : pmCong q (balTrinomPM p a q) (pmPow q pmT (q ^ p)) pmT := by
    have h1 := pmCong_symm hq0 hfrob.2
    rw [kronToPM_KBase hq.1 hp2] at h1; exact h1
  have hirr_pm : fpIsIrred q (balTrinomPM p a q) :=
    fpIsIrred_of_rabin_prime hq hp hmon hdeg (checkNoRootBalTrinom_sound hap hp12 hq.1 hnoRoot) hfc
  have hirr_z : fpIsIrred q (pmOfPoly q (balTrinomZPoly p a)) := by
    rw [balTrinomPM_eq_ZPoly ha1 hap hq.1]; exact hirr_pm
  exact ⟨hirr_z, fun A B hA hB hM => int_monic_irred_of_fpIsIrred hirr_z A B hA hB hM⟩

/-! ### Dedekind Factorization, Quotient, & Evaluation Bridges for Balanced Trinomials -/

private theorem fpIsIrred_factor_of_balTrinom_frob {p a ell r A : Nat} {h Q : PolyMod}
    (ha1 : 1 ≤ a) (hap : a < p) (hell : IsPrimeNat ell) (hr : IsPrimeNat r)
    (hh_mon : pmIsMonic ell h) (hh_deg : pmDeg h = r)
    (hh_dvd : pmDvd ell h (balTrinomPM p a ell))
    (hNoRoot : ∀ x : Nat, x < ell → pmEvalNat ell h x ≠ 0)
    (hfrob : BalFrobValid p a ell r A)
    (hdiv : pmAdd ell (pmMul ell Q h) pmT = kronToPM ell p A) :
    fpIsIrred ell h := by
  have hell0 : 0 < ell := Nat.lt_of_lt_of_le (by decide : 0 < 2) hell.1
  have ⟨htmon, _⟩ := balTrinomPM_monic_deg ha1 hap hell.1
  have hhd1 : 1 ≤ pmDeg h := by rw [hh_deg]; exact Nat.le_trans (by decide : 1 ≤ 2) hr.1
  have hdvd_ex : ∃ H : PolyMod, pmMul ell H h = balTrinomPM p a ell := by
    obtain ⟨H, hH⟩ := (pmDvd_iff_exists_mul hell.1 hh_mon hhd1).mp hh_dvd
    rw [htmon.1] at hH; exact ⟨H, hH⟩
  have hc1 : pmCong ell h (pmPow ell pmT (ell ^ r)) (kronToPM ell p A) :=
    pmCong_of_dvd hdvd_ex (pmCong_symm hell0 hfrob.2)
  have hQh0 : pmCong ell h (pmMul ell Q h) [] := by
    rw [pmCong_iff_dvd_sub hell.1 hh_mon hhd1]
    have hsub0 : pmSub ell (pmMul ell Q h) [] = pmMul ell Q h := by
      unfold pmSub; change pmAdd ell _ [] = _; rw [pmAdd_zero_right, pmTrim_pmMul]
    rw [hsub0, pmDvd_iff_exists_mul hell.1 hh_mon hhd1]
    exact ⟨Q, by rw [pmTrim_pmMul]⟩
  have hc2 : pmCong ell h (kronToPM ell p A) pmT := by
    have ha' := pmCong_add hell0 hQh0 (pmCong_refl hell0 h pmT)
    rw [hdiv, pmAdd_zero_left] at ha'
    have ht_tr : pmTrim ell pmT = pmT := by
      change (match (match 1 % ell with | 0 => [] | r + 1 => [r + 1]) with
        | [] => match 0 % ell with | 0 => [] | r + 1 => [r + 1]
        | t  => (0 % ell) :: t) = [0, 1]
      rw [Nat.mod_eq_of_lt hell.1, Nat.zero_mod]
    rw [ht_tr] at ha'; exact ha'
  exact fpIsIrred_of_rabin_prime hell hr hh_mon hh_deg hNoRoot (pmCong_trans hell0 hc1 hc2)

private theorem kronToPM_balTrinomKron {p a ell : Nat}
    (ha1 : 1 ≤ a) (hap : a < p) (hp20 : p < 2 ^ 20) (hell : 2 ≤ ell) (hellK : ell ≤ KBase) :
    balTrinomKron p a ell < KBase ^ (p + 1) ∧
    kronToPM ell (p + 1) (balTrinomKron p a ell) = balTrinomPM p a ell := by
  have hell0 : 0 < ell := Nat.lt_of_lt_of_le (by decide : 0 < 2) hell
  have hlt1 : ell - 1 < KBase := Nat.lt_of_lt_of_le (Nat.sub_lt hell0 (by decide : 0 < 1)) hellK
  have ha20 : a < 2 ^ 20 := Nat.lt_trans hap hp20
  have htk : balTrinomKron p a ell = ((ell - 1) + KBase ^ a * (ell - 1)) + KBase ^ p * 1 := by
    unfold balTrinomKron
    rw [fastPow_eq hp20, fastPow_eq ha20, Nat.mul_one, Nat.mul_comm (ell - 1) (KBase ^ a),
        Nat.add_comm (KBase ^ p + KBase ^ a * (ell - 1)) (ell - 1),
        ← Nat.add_assoc, Nat.add_comm (ell - 1) (KBase ^ p), Nat.add_assoc, Nat.add_comm (KBase ^ p)]
  have hlo_a : ell - 1 < KBase ^ a := by
    have h1 : KBase ≤ KBase ^ a := by have := Nat.pow_le_pow_right KBase_pos ha1; rw [Nat.pow_one] at this; exact this
    exact Nat.lt_of_lt_of_le hlt1 h1
  have hlo_a1 : (ell - 1) + KBase ^ a * (ell - 1) < KBase ^ (a + 1) := by
    have h1 : (ell - 1) + KBase ^ a * (ell - 1) < KBase ^ a + KBase ^ a * (ell - 1) := Nat.add_lt_add_right hlo_a _
    have h2 : KBase ^ a + KBase ^ a * (ell - 1) = KBase ^ a * (1 + (ell - 1)) := by rw [Nat.mul_add, Nat.mul_one]
    have h3 : 1 + (ell - 1) ≤ KBase := by rw [Nat.add_comm, Nat.sub_add_cancel (Nat.le_trans (by decide : 1 ≤ 2) hell)]; exact hellK
    rw [Nat.pow_succ]; exact Nat.lt_of_lt_of_le h1 (by rw [h2]; exact Nat.mul_le_mul_left _ h3)
  have hlo_p : (ell - 1) + KBase ^ a * (ell - 1) < KBase ^ p :=
    Nat.lt_of_lt_of_le hlo_a1 (Nat.pow_le_pow_right KBase_pos hap)
  have hlt_p1 : balTrinomKron p a ell < KBase ^ (p + 1) := by
    rw [htk, Nat.mul_one, Nat.pow_succ, Nat.mul_comm (KBase ^ p) KBase]
    have h1 : ((ell - 1) + KBase ^ a * (ell - 1)) + KBase ^ p < KBase ^ p + KBase ^ p := Nat.add_lt_add_right hlo_p _
    have h2 : KBase ^ p + KBase ^ p = 2 * KBase ^ p := (Nat.two_mul _).symm
    exact Nat.lt_of_lt_of_le h1 (by rw [h2]; exact Nat.mul_le_mul_right _ KBase_ge2)
  have hlimb : ∀ j, limb (balTrinomKron p a ell) j = if j = p then 1 else if j = 0 ∨ j = a then ell - 1 else 0 := fun j => by
    rw [htk, limb_recombine_b hlo_p j]
    cases Nat.lt_or_ge j p with
    | inl hlt =>
      rw [ite_pos_b hlt, ite_neg_b (Nat.ne_of_lt hlt), limb_recombine_b hlo_a j]
      cases Nat.lt_or_ge j a with
      | inl hlta =>
        rw [ite_pos_b hlta]
        cases j with
        | zero =>
          rw [ite_pos_b (Or.inl rfl)]; unfold limb; rw [Nat.pow_zero, Nat.div_one, Nat.mod_eq_of_lt hlt1]
        | succ j' =>
          have hne : ¬ (j' + 1 = 0 ∨ j' + 1 = a) := fun h => h.elim (Nat.succ_ne_zero j') (Nat.ne_of_lt hlta)
          rw [ite_neg_b hne]
          exact limb_ge_zero (p := 1) (by rw [Nat.pow_one]; exact hlt1) (Nat.succ_pos j')
      | inr hgea =>
        rw [ite_neg_b (Nat.not_lt_of_ge hgea)]
        cases Nat.eq_or_lt_of_le hgea with
        | inl heq =>
          rw [ite_pos_b (Or.inr heq.symm), ← heq, Nat.sub_self]
          unfold limb; rw [Nat.pow_zero, Nat.div_one, Nat.mod_eq_of_lt hlt1]
        | inr hgta =>
          have hne : ¬ (j = 0 ∨ j = a) := fun h => h.elim (fun h0 => by rw [h0] at hgta; cases hgta) (Nat.ne_of_gt hgta)
          rw [ite_neg_b hne]
          exact limb_ge_zero (p := 1) (by rw [Nat.pow_one]; exact hlt1) (Nat.sub_pos_of_lt hgta)
    | inr hge =>
      rw [ite_neg_b (Nat.not_lt_of_ge hge)]
      cases Nat.eq_or_lt_of_le hge with
      | inl heq =>
        rw [ite_pos_b heq.symm, ← heq, Nat.sub_self]; unfold limb; rw [Nat.pow_zero, Nat.div_one, Nat.mod_eq_of_lt KBase_ge2]
      | inr hgt =>
        have hne : ¬ (j = 0 ∨ j = a) := fun h => h.elim (fun h0 => by rw [h0] at hgt; cases hgt)
          (fun ha => by rw [ha] at hgt; exact Nat.not_lt_of_ge (Nat.le_of_lt hap) hgt)
        rw [ite_neg_b (Nat.ne_of_gt hgt), ite_neg_b hne]
        exact limb_ge_zero (p := 1) (by rw [Nat.pow_one]; exact KBase_ge2) (Nat.sub_pos_of_lt hgt)
  refine ⟨hlt_p1, pmEq_of_trim_coeff (pmTrim_kronToPM ell _ _) (pmTrim_pmSub ell _ _) (fun j => ?_)⟩
  rw [pmCoeff_kronToPM_b, hlimb j, pmCoeff_balTrinomPM ha1 hap hell j]
  cases Nat.lt_or_ge j (p + 1) with
  | inl hlt =>
    rw [ite_pos_b hlt]
    by_cases hjp : j = p
    · rw [ite_pos_b hjp, Nat.mod_mod, Nat.mod_eq_of_lt hell]
    · rw [ite_neg_b hjp]
      by_cases h0a : j = 0 ∨ j = a
      · rw [ite_pos_b h0a, Nat.mod_mod, Nat.mod_eq_of_lt (Nat.sub_lt hell0 (by decide : 0 < 1))]
      · rw [ite_neg_b h0a, Nat.zero_mod, Nat.zero_mod]
  | inr hge =>
    have hgt : p < j := hge
    have hne : ¬ (j = 0 ∨ j = a) := fun h => h.elim (fun h0 => by rw [h0] at hgt; cases hgt)
      (fun ha => by rw [ha] at hgt; exact Nat.not_lt_of_ge (Nat.le_of_lt hap) hgt)
    rw [ite_neg_b (Nat.not_lt_of_ge hge), ite_neg_b (Nat.ne_of_gt hgt), ite_neg_b hne]

private theorem kron_monic_deg_of_div_one_b {ell d k x : Nat} {splits : List Nat}
    (hell : 2 ≤ ell) (hellK : ell ≤ KBase) (hd20 : d < 2 ^ 20) (hdk : d + 1 ≤ 8 * 2 ^ k)
    (hsp : IsSplitChain KBase8 k splits)
    (hmod : modLimbs8 ell splits x = x) (htop : x / fastPow KBase d = 1) :
    LimbsBounded ell (d + 1) x ∧ pmIsMonic ell (kronToPM ell (d + 1) x) ∧ pmDeg (kronToPM ell (d + 1) x) = d := by
  have hell0 : 0 < ell := Nat.lt_of_lt_of_le (by decide : 0 < 2) hell
  rw [fastPow_eq hd20] at htop
  have hlt : x < KBase ^ (d + 1) := by
    have hdm := Nat.div_add_mod x (KBase ^ d); rw [htop, Nat.mul_one] at hdm
    have h1 : x < KBase ^ d + KBase ^ d := by rw [← hdm]; exact Nat.add_lt_add_left (Nat.mod_lt x (Nat.pow_pos KBase_pos)) _
    rw [Nat.pow_succ, Nat.mul_comm (KBase ^ d) KBase]
    exact Nat.lt_of_lt_of_le h1 (by rw [← Nat.two_mul]; exact Nat.mul_le_mul_right _ KBase_ge2)
  have ⟨hbd, _⟩ := modLimbs8_sound hell0 hellK hdk hsp hlt; rw [hmod] at hbd
  have hcd : pmCoeff (kronToPM ell (d + 1) x) d = 1 := by
    rw [pmCoeff_kronToPM_b, ite_pos_b (Nat.lt_succ_self d)]
    unfold limb; rw [htop, Nat.mod_eq_of_lt KBase_ge2, Nat.mod_eq_of_lt hell]
  have hhi : ∀ j, d < j → pmCoeff (kronToPM ell (d + 1) x) j = 0 := fun j hj => by
    rw [pmCoeff_kronToPM_b, ite_neg_b (Nat.not_lt_of_ge hj)]
  have hne : kronToPM ell (d + 1) x ≠ [] := fun h0 => by
    have hc := congrArg (fun P => pmCoeff P d) h0; rw [hcd] at hc; cases hc
  have htr : pmTrim ell (kronToPM ell (d + 1) x) = kronToPM ell (d + 1) x := pmTrim_kronToPM ell _ _
  have ⟨hl_ne, _⟩ := pmTrim_lead_nz_b hell0 _ htr hne
  have hdeg : pmDeg (kronToPM ell (d + 1) x) = d := by
    refine Nat.le_antisymm ?_ ?_
    · cases Nat.lt_or_ge d (pmDeg (kronToPM ell (d + 1) x)) with
      | inl hgt => exact False.elim (hl_ne (hhi _ hgt)) | inr h => exact h
    · cases Nat.lt_or_ge (pmDeg (kronToPM ell (d + 1) x)) d with
      | inr h => exact h
      | inl hgt =>
        have hpos : 1 ≤ (kronToPM ell (d + 1) x).length := by
          cases hP : kronToPM ell (d + 1) x with | nil => exact False.elim (hne hP) | cons _ _ => exact Nat.succ_pos _
        have hlen : (kronToPM ell (d + 1) x).length ≤ d := by have := Nat.sub_add_cancel hpos; rw [← this]; exact hgt
        have hz := pmCoeff_ge_len_b _ d hlen; rw [hcd] at hz; cases hz
  have hlen1 : 1 ≤ (kronToPM ell (d + 1) x).length := by
    cases hP : kronToPM ell (d + 1) x with | nil => exact False.elim (hne hP) | cons _ _ => exact Nat.succ_pos _
  exact ⟨hbd, ⟨htr, hlen1, by unfold pmLead; rw [hdeg, hcd, Nat.mod_eq_of_lt hell]⟩, hdeg⟩

private theorem kron_bounded_of_div_zero_b {ell d k x : Nat} {splits : List Nat}
    (hell : 2 ≤ ell) (hellK : ell ≤ KBase) (hd20 : d < 2 ^ 20) (hdk : d ≤ 8 * 2 ^ k)
    (hsp : IsSplitChain KBase8 k splits)
    (hmod : modLimbs8 ell splits x = x) (hdiv0 : x / fastPow KBase d = 0) :
    LimbsBounded ell d x := by
  have hell0 : 0 < ell := Nat.lt_of_lt_of_le (by decide : 0 < 2) hell
  rw [fastPow_eq hd20] at hdiv0
  have hlt : x < KBase ^ d := by
    have hdm := Nat.div_add_mod x (KBase ^ d); rw [hdiv0, Nat.mul_zero, Nat.zero_add] at hdm
    rw [← hdm]; exact Nat.mod_lt x (Nat.pow_pos KBase_pos)
  have ⟨hbd, _⟩ := modLimbs8_sound hell0 hellK hdk hsp hlt; rw [hmod] at hbd; exact hbd

private theorem limb_mul_bound_b {ell n1 n2 a b : Nat}
    (ha : LimbsBounded ell n1 a) (hb : LimbsBounded ell n2 b) (j : Nat) :
    nSum (j + 1) (fun i => limb a i * limb b (j - i)) ≤ n1 * (ell * ell) := by
  have hsp : ∀ (m1 m2 : Nat) (f : Nat → Nat), nSum (m1 + m2) f = nSum m1 f + nSum m2 (fun t => f (m1 + t)) := by
    intro m1 m2 f; induction m2 with
    | zero => rw [Nat.add_zero]; exact (Nat.add_zero _).symm
    | succ t iht => rw [Nat.add_succ]; change nSum (m1 + t) f + f (m1 + t) = _; rw [iht, Nat.add_assoc]; rfl
  cases Nat.le_total (j + 1) n1 with
  | inl hle =>
    refine Nat.le_trans (nSum_bound_b (j + 1) (ell * ell) _ (fun i hi => ?_)) (Nat.mul_le_mul_right _ hle)
    cases Nat.lt_or_ge (j - i) n2 with
    | inl hlt2 => exact Nat.mul_le_mul (Nat.le_of_lt (ha.2 i (Nat.lt_of_lt_of_le hi hle))) (Nat.le_of_lt (hb.2 (j - i) hlt2))
    | inr hge2 => rw [limb_ge_zero hb.1 hge2, Nat.mul_zero]; exact Nat.zero_le _
  | inr hge =>
    have heq := hsp n1 (j + 1 - n1) (fun i => limb a i * limb b (j - i))
    rw [Nat.add_sub_of_le hge] at heq; rw [heq]
    have hz : nSum (j + 1 - n1) (fun t => limb a (n1 + t) * limb b (j - (n1 + t))) = 0 :=
      nSum_zero_b _ _ (fun t _ => by rw [limb_ge_zero ha.1 (Nat.le_add_right n1 t), Nat.zero_mul])
    rw [hz, Nat.add_zero]
    refine nSum_bound_b n1 (ell * ell) _ (fun i hi => ?_)
    cases Nat.lt_or_ge (j - i) n2 with
    | inl hlt2 => exact Nat.mul_le_mul (Nat.le_of_lt (ha.2 i hi)) (Nat.le_of_lt (hb.2 (j - i) hlt2))
    | inr hge2 => rw [limb_ge_zero hb.1 hge2, Nat.mul_zero]; exact Nat.zero_le _

private theorem kronMulPlain_sound_b {ell n1 n2 k a b c : Nat} {splits : List Nat}
    (hell : 2 ≤ ell) (hellK : ell ≤ KBase) (hsp : IsSplitChain KBase8 k splits)
    (ha : LimbsBounded ell n1 a) (hb : LimbsBounded ell n2 b)
    (hnc : n1 * (ell * ell) < KBase) (hsumk : n1 + n2 ≤ 8 * 2 ^ k)
    (hres : modLimbs8 ell splits (a * b) = c) :
    LimbsBounded ell (n1 + n2) c ∧
    kronToPM ell (n1 + n2) c = pmMul ell (kronToPM ell n1 a) (kronToPM ell n2 b) := by
  have hell0 : 0 < ell := Nat.lt_of_lt_of_le (by decide : 0 < 2) hell
  have hab_lt : a * b < KBase ^ (n1 + n2) := by rw [Nat.pow_add]; exact mul_lt_mul_of_lt_lt_b ha.1 hb.1
  have hlimbs : ∀ j, limb (a * b) j = nSum (j + 1) (fun i => limb a i * limb b (j - i)) :=
    limb_mul_no_carry n1 a b ha.1 (fun j => Nat.lt_of_le_of_lt (limb_mul_bound_b ha hb j) hnc)
  have ⟨hcbd, hcpm⟩ := modLimbs8_sound hell0 hellK hsumk hsp hab_lt
  rw [hres] at hcbd hcpm
  refine ⟨hcbd, hcpm.trans (pmEq_of_trim_coeff (pmTrim_kronToPM ell _ _) (pmTrim_pmMul ell _ _) (fun j => ?_))⟩
  rw [pmCoeff_kronToPM_b, pmCoeff_pmMul]
  cases Nat.lt_or_ge j (n1 + n2) with
  | inl hlt =>
    rw [ite_pos_b hlt, hlimbs j, Nat.mod_mod, Nat.mod_mod]
    refine nSum_mod_congr_b ell (j + 1) _ _ (fun i _ => ?_)
    rw [pmCoeff_kronToPM_b, pmCoeff_kronToPM_b]
    have ha_c : (if i < n1 then limb a i % ell else 0) = limb a i % ell := by
      cases Nat.lt_or_ge i n1 with
      | inl hi => rw [ite_pos_b hi]
      | inr hi => rw [ite_neg_b (Nat.not_lt_of_ge hi), limb_ge_zero ha.1 hi, Nat.zero_mod]
    have hb_c : (if j - i < n2 then limb b (j - i) % ell else 0) = limb b (j - i) % ell := by
      cases Nat.lt_or_ge (j - i) n2 with
      | inl hi => rw [ite_pos_b hi]
      | inr hi => rw [ite_neg_b (Nat.not_lt_of_ge hi), limb_ge_zero hb.1 hi, Nat.zero_mod]
    rw [ha_c, hb_c, ← Nat.mul_mod]
  | inr hge =>
    rw [ite_neg_b (Nat.not_lt_of_ge hge), Nat.zero_mod, Nat.mod_mod]; symm
    have hz : nSum (j + 1) (fun i => pmCoeff (kronToPM ell n1 a) i * pmCoeff (kronToPM ell n2 b) (j - i)) = 0 :=
      nSum_zero_b (j + 1) _ (fun i _ => by
        rw [pmCoeff_kronToPM_b, pmCoeff_kronToPM_b]
        cases Nat.lt_or_ge i n1 with
        | inr hi => rw [ite_neg_b (Nat.not_lt_of_ge hi), Nat.zero_mul]
        | inl hi =>
          have hj_ge : n2 ≤ j - i := by
            have h1 := Nat.sub_le_sub_right (Nat.le_trans (Nat.add_le_add_right (Nat.le_of_lt hi) n2) hge) i
            rw [Nat.add_sub_cancel_left] at h1; exact h1
          rw [ite_neg_b (Nat.not_lt_of_ge hj_ge), Nat.mul_zero])
    rw [hz, Nat.zero_mod]

private theorem kronAddKBase_mul_sound_b {p ell n1 n2 k Q h A : Nat} {splits : List Nat}
    (hell : 2 ≤ ell) (hellK : ell ≤ KBase) (hsp : IsSplitChain KBase8 k splits)
    (hQ : LimbsBounded ell n1 Q) (hh : LimbsBounded ell n2 h)
    (hnc : n1 * (ell * ell) + 1 < KBase) (h2le : 2 ≤ n1 + n2)
    (hp_le : p ≤ n1 + n2) (hsumk : n1 + n2 ≤ 8 * 2 ^ k)
    (hA_lt : A < KBase ^ p) (hres : modLimbs8 ell splits (Q * h + KBase) = A) :
    pmAdd ell (pmMul ell (kronToPM ell n1 Q) (kronToPM ell n2 h)) pmT = kronToPM ell p A := by
  have hell0 : 0 < ell := Nat.lt_of_lt_of_le (by decide : 0 < 2) hell
  have hnc_mul : n1 * (ell * ell) < KBase := Nat.lt_trans (Nat.lt_succ_self _) hnc
  have hQh_limbs : ∀ j, limb (Q * h) j = nSum (j + 1) (fun i => limb Q i * limb h (j - i)) :=
    limb_mul_no_carry n1 Q h hQ.1 (fun j => Nat.lt_of_le_of_lt (limb_mul_bound_b hQ hh j) hnc_mul)
  have hKB_limb : ∀ j, limb KBase j = if j = 1 then 1 else 0 := fun j => by
    cases j with
    | zero => unfold limb; rw [Nat.pow_zero, Nat.div_one, Nat.mod_self]; rfl
    | succ j' =>
      cases j' with
      | zero => unfold limb; rw [Nat.pow_one, Nat.div_self KBase_pos, Nat.mod_eq_of_lt KBase_ge2]; rfl
      | succ j'' =>
        rw [ite_neg_b (fun e => Nat.succ_ne_zero j'' (Nat.succ.inj e))]
        have hlt : KBase < KBase ^ (j'' + 2) := by
          have hpow : 2 ≤ KBase ^ (j'' + 1) := Nat.le_trans KBase_ge2 (Nat.le_self_pow (Nat.succ_ne_zero j'') KBase)
          have h2 := Nat.mul_lt_mul_of_pos_left hpow KBase_pos; rw [Nat.mul_one, Nat.mul_comm] at h2; exact h2
        unfold limb; rw [Nat.div_eq_of_lt hlt, Nat.zero_mod]
  have hadd_limb : ∀ j, limb (Q * h + KBase) j = limb (Q * h) j + limb KBase j := fun j =>
    limb_add_no_carry j (Q * h) KBase (fun i _ => by
      have h1 : limb (Q * h) i ≤ n1 * (ell * ell) := by rw [hQh_limbs i]; exact limb_mul_bound_b hQ hh i
      have h2 : limb KBase i ≤ 1 := by
        rw [hKB_limb i]; by_cases hi1 : i = 1
        · rw [ite_pos_b hi1]; exact Nat.le_refl 1
        · rw [ite_neg_b hi1]; exact Nat.zero_le 1
      exact Nat.lt_of_le_of_lt (Nat.add_le_add h1 h2) hnc)
  have hQh_lt : Q * h < KBase ^ (n1 + n2) := by rw [Nat.pow_add]; exact mul_lt_mul_of_lt_lt_b hQ.1 hh.1
  have htot_lt : Q * h + KBase < KBase ^ (n1 + n2) :=
    limb_eq_lt_pow (n1 + n2) _ (fun j hj => by
      rw [hadd_limb j, limb_ge_zero hQh_lt hj, hKB_limb j,
          ite_neg_b (Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide : 1 < 2) (Nat.le_trans h2le hj)))])
  have ⟨_, hApm⟩ := modLimbs8_sound hell0 hellK hsumk hsp htot_lt
  rw [hres, kronToPM_enlarge hp_le hA_lt] at hApm; rw [hApm]
  refine pmEq_of_trim_coeff (pmTrim_pmAdd ell _ _) (pmTrim_kronToPM ell _ _) (fun j => ?_)
  rw [pmCoeff_pmAdd, pmCoeff_pmMul, pmCoeff_kronToPM_b]
  have ht_c : pmCoeff pmT j = if j = 1 then 1 else 0 := by
    cases j with | zero => rfl | succ j' => cases j' with | zero => rfl | succ j'' =>
      rw [ite_neg_b (fun e => Nat.succ_ne_zero j'' (Nat.succ.inj e))]; rfl
  rw [ht_c]
  cases Nat.lt_or_ge j (n1 + n2) with
  | inl hlt =>
    rw [ite_pos_b hlt, hadd_limb j, hQh_limbs j, hKB_limb j, Nat.mod_mod, Nat.mod_mod,
        Nat.add_mod (nSum (j + 1) _ % ell), Nat.mod_mod]
    have hsum_eq : nSum (j + 1) (fun i => pmCoeff (kronToPM ell n1 Q) i * pmCoeff (kronToPM ell n2 h) (j - i)) % ell =
                   nSum (j + 1) (fun i => limb Q i * limb h (j - i)) % ell :=
      nSum_mod_congr_b ell (j + 1) _ _ (fun i _ => by
        rw [pmCoeff_kronToPM_b, pmCoeff_kronToPM_b]
        have hQ_c : (if i < n1 then limb Q i % ell else 0) = limb Q i % ell := by
          cases Nat.lt_or_ge i n1 with
          | inl hi => rw [ite_pos_b hi]
          | inr hi => rw [ite_neg_b (Nat.not_lt_of_ge hi), limb_ge_zero hQ.1 hi, Nat.zero_mod]
        have hh_c : (if j - i < n2 then limb h (j - i) % ell else 0) = limb h (j - i) % ell := by
          cases Nat.lt_or_ge (j - i) n2 with
          | inl hi => rw [ite_pos_b hi]
          | inr hi => rw [ite_neg_b (Nat.not_lt_of_ge hi), limb_ge_zero hh.1 hi, Nat.zero_mod]
        rw [hQ_c, hh_c, ← Nat.mul_mod])
    rw [hsum_eq, ← Nat.add_mod]
  | inr hge =>
    have hne1 : j ≠ 1 := Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide : 1 < 2) (Nat.le_trans h2le hge))
    rw [ite_neg_b (Nat.not_lt_of_ge hge), ite_neg_b hne1, Nat.add_zero, Nat.zero_mod, Nat.mod_mod]
    have hz : nSum (j + 1) (fun i => pmCoeff (kronToPM ell n1 Q) i * pmCoeff (kronToPM ell n2 h) (j - i)) = 0 :=
      nSum_zero_b (j + 1) _ (fun i _ => by
        rw [pmCoeff_kronToPM_b, pmCoeff_kronToPM_b]
        cases Nat.lt_or_ge i n1 with
        | inr hi => rw [ite_neg_b (Nat.not_lt_of_ge hi), Nat.zero_mul]
        | inl hi =>
          have hj_ge : n2 ≤ j - i := by
            have h1 := Nat.sub_le_sub_right (Nat.le_trans (Nat.add_le_add_right (Nat.le_of_lt hi) n2) hge) i
            rw [Nat.add_sub_cancel_left] at h1; exact h1
          rw [ite_neg_b (Nat.not_lt_of_ge hj_ge), Nat.mul_zero])
    rw [hz, Nat.zero_mod, Nat.zero_mod]

private def IsModPowChain_b (q r : Nat) : Nat → List Nat → Prop
  | 0, [] => True
  | k + 1, h :: tl => h = (r ^ (2 ^ k)) % q ∧ IsModPowChain_b q r k tl
  | _, _ => False

private theorem buildModPowChain_spec_b (q r : Nat) (hq : 0 < q) :
    ∀ (k t : Nat) (acc : List Nat), IsModPowChain_b q r t acc →
      IsModPowChain_b q r (k + t) (buildModPowChain q k ((r ^ (2 ^ t)) % q) acc)
  | 0, _, _, hacc => by rw [Nat.zero_add]; exact hacc
  | k + 1, t, acc, hacc => by
    unfold buildModPowChain; dsimp only; rw [Nat.mod_mod]
    have hsq : ((r ^ (2 ^ t)) % q * ((r ^ (2 ^ t)) % q)) % q = (r ^ (2 ^ (t + 1))) % q := by
      rw [← Nat.mul_mod, ← Nat.pow_add, ← Nat.mul_two, ← Nat.pow_succ]
    rw [hsq]
    have hstep := buildModPowChain_spec_b q r hq k (t + 1) (((r ^ (2 ^ t)) % q) :: acc) ⟨rfl, hacc⟩
    rw [Nat.add_succ, ← Nat.succ_add] at hstep; exact hstep

private theorem kronToPM_split_pow_b {q m x : Nat} (hq : 2 ≤ q) :
    kronToPM q (m + m) x =
    pmAdd q (kronToPM q m (x % KBase ^ m))
            (pmMul q (pmPow q pmT m) (kronToPM q m (x / KBase ^ m))) := by
  have hlo_lt : x % KBase ^ m < KBase ^ m := Nat.mod_lt x (Nat.pow_pos KBase_pos)
  have hdm : x % KBase ^ m + KBase ^ m * (x / KBase ^ m) = x := by rw [Nat.add_comm]; exact Nat.div_add_mod x (KBase ^ m)
  refine pmEq_of_trim_coeff (pmTrim_kronToPM q _ _) (pmTrim_pmAdd q _ _) (fun j => ?_)
  rw [pmCoeff_kronToPM_b, pmCoeff_pmAdd, pmCoeff_kronToPM_b, pmMul_comm, pmCoeff_pmMul_pmPow_pmT_b hq,
      pmCoeff_kronToPM_b]
  have hlj : limb x j = if j < m then limb (x % KBase ^ m) j else limb (x / KBase ^ m) (j - m) := by
    conv => lhs; rw [← hdm]
    exact limb_recombine_b hlo_lt j
  cases Nat.lt_or_ge j m with
  | inl hlt =>
    rw [ite_pos_b (Nat.lt_of_lt_of_le hlt (Nat.le_add_right m m)), ite_pos_b hlt, ite_pos_b hlt,
        hlj, ite_pos_b hlt, Nat.add_zero, Nat.mod_mod, Nat.mod_mod]
  | inr hge =>
    rw [ite_neg_b (Nat.not_lt_of_ge hge), ite_neg_b (Nat.not_lt_of_ge hge), hlj, ite_neg_b (Nat.not_lt_of_ge hge), Nat.zero_add]
    cases Nat.lt_or_ge j (m + m) with
    | inl hlt2 =>
      have hsub : j - m < m := by have h := Nat.sub_lt_sub_right hge hlt2; rw [Nat.add_sub_cancel_left] at h; exact h
      rw [ite_pos_b hlt2, ite_pos_b hsub, Nat.mod_mod, Nat.mod_mod, Nat.mod_mod]
    | inr hge2 =>
      have hsub : m ≤ j - m := by have h := Nat.sub_le_sub_right hge2 m; rw [Nat.add_sub_cancel_left] at h; exact h
      rw [ite_neg_b (Nat.not_lt_of_ge hge2), ite_neg_b (Nat.not_lt_of_ge hsub), Nat.zero_mod, Nat.zero_mod, Nat.zero_mod]

private theorem kronEvalTree_sound_b {q r : Nat} (hq : 2 ≤ q) :
    ∀ (k : Nat) {kss rps : List Nat},
      IsSplitChain KBase k kss → IsModPowChain_b q r k rps →
      ∀ x : Nat, x < KBase ^ (2 ^ k) →
        kronEvalTree q kss rps x = pmEvalNat q (kronToPM q (2 ^ k) x) r
  | 0, _, rps, .zero, hrp, x, hx => by
    cases rps with
    | cons _ _ => cases hrp
    | nil =>
      have hq0 : 0 < q := Nat.lt_of_lt_of_le (by decide : 0 < 2) hq
      rw [Nat.pow_zero, Nat.pow_one] at hx
      change x % q = pmEvalNat q (pmTrim q [x % KBase % q]) r
      rw [pmEvalNat_trim hq0]; change x % q = (x % KBase % q + r * 0) % q
      rw [Nat.mul_zero, Nat.add_zero, Nat.mod_eq_of_lt hx, Nat.mod_mod]
  | k + 1, _, rps, .succ hsp_tl, hrp, x, hx => by
    cases rps with
    | nil => cases hrp
    | cons rp rps_tl =>
      have hq0 : 0 < q := Nat.lt_of_lt_of_le (by decide : 0 < 2) hq
      cases hx0 : (x == 0) with
      | true =>
        change (match x == 0 with | true => 0 | false => _) = _
        rw [hx0, nat_beq_eq_true_b.mp hx0, kronToPM_zero]; rfl
      | false =>
        change (match x == 0 with | true => 0 | false => _) = _
        rw [hx0]
        have h2k : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ, Nat.mul_two]
        have hlo_lt : x % KBase ^ (2 ^ k) < KBase ^ (2 ^ k) := Nat.mod_lt x (Nat.pow_pos KBase_pos)
        have hhi_lt : x / KBase ^ (2 ^ k) < KBase ^ (2 ^ k) := by
          apply nat_lt_of_mul_lt_mul_left_b (a := KBase ^ (2 ^ k))
          have hle : KBase ^ (2 ^ k) * (x / KBase ^ (2 ^ k)) ≤ x := by
            have h1 := Nat.le_add_right (KBase ^ (2 ^ k) * (x / KBase ^ (2 ^ k))) (x % KBase ^ (2 ^ k))
            rw [Nat.div_add_mod] at h1; exact h1
          rw [← Nat.pow_add, ← h2k]; exact Nat.lt_of_le_of_lt hle hx
        rw [kronEvalTree_sound_b hq k hsp_tl hrp.2 _ hlo_lt,
            kronEvalTree_sound_b hq k hsp_tl hrp.2 _ hhi_lt,
            h2k, kronToPM_split_pow_b hq, pmEvalNat_add hq0, pmEvalNat_mul hq0,
            pmEvalNat_pow hq, pmEvalNat_pmT, hrp.1]
        have hrmod : ∀ n : Nat, (r % q) ^ n % q = r ^ n % q := fun n => by
          induction n with
          | zero => rfl
          | succ n' ihn => rw [Nat.pow_succ, Nat.pow_succ, Nat.mul_mod, ihn, Nat.mod_mod, ← Nat.mul_mod]
        dsimp only; rw [hrmod (2 ^ k)]
        conv => rhs; rw [Nat.add_mod, Nat.mod_mod]
        exact Nat.add_mod _ _ q

private theorem kronEvalTree_ne_zero_b {q r k d x : Nat} {kss : List Nat}
    (hq : 2 ≤ q) (hsp : IsSplitChain KBase k kss) (hd : d ≤ 2 ^ k) (hx : x < KBase ^ d)
    (hck : (kronEvalTree q kss (buildModPowChain q k r []) x == 0) = false) :
    pmEvalNat q (kronToPM q d x) r ≠ 0 := by
  have hq0 : 0 < q := Nat.lt_of_lt_of_le (by decide : 0 < 2) hq
  have hchain : IsModPowChain_b q r k (buildModPowChain q k r []) := by
    have h := buildModPowChain_spec_b q r hq0 k 0 [] trivial
    rw [Nat.pow_zero, Nat.pow_one, Nat.add_zero] at h
    cases k with
    | zero => exact h
    | succ _ => unfold buildModPowChain at h ⊢; dsimp only at h ⊢; rw [Nat.mod_mod] at h; exact h
  have hx2 : x < KBase ^ (2 ^ k) := Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right KBase_pos hd)
  have hev := kronEvalTree_sound_b hq k hsp hchain x hx2
  rw [kronToPM_enlarge hd hx] at hev
  intro hz; rw [hz] at hev; rw [hev] at hck; cases hck

private theorem pmDvd_of_mul_eq_b {ell : Nat} (hell : 2 ≤ ell) {A B F : PolyMod}
    (hAmon : pmIsMonic ell A) (hAd1 : 1 ≤ pmDeg A) (heq : pmMul ell A B = F) :
    pmDvd ell A F := by
  rw [pmDvd_iff_exists_mul hell hAmon hAd1]; refine ⟨B, ?_⟩
  rw [pmMul_comm, heq, ← heq, pmTrim_pmMul]

private theorem no_root_of_dvd_except_b {p a ell r : Nat} {h : PolyMod}
    (hell : 2 ≤ ell) (hh_mon : pmIsMonic ell h) (hh_d1 : 1 ≤ pmDeg h)
    (hh_dvd : pmDvd ell h (balTrinomPM p a ell))
    (hOther : ∀ x : Nat, x < ell → x ≠ r → pmEvalNat ell (balTrinomPM p a ell) x ≠ 0)
    (hAtR : pmEvalNat ell h r ≠ 0) :
    ∀ x : Nat, x < ell → pmEvalNat ell h x ≠ 0 := by
  have hell0 : 0 < ell := Nat.lt_of_lt_of_le (by decide : 0 < 2) hell
  obtain ⟨Q, hQ⟩ := (pmDvd_iff_exists_mul hell hh_mon hh_d1).mp hh_dvd
  intro x hx hz
  by_cases hxr : x = r
  · rw [hxr] at hz; exact hAtR hz
  · have htr0 : pmEvalNat ell (balTrinomPM p a ell) x = 0 := by
      have h1 := congrArg (fun P => pmEvalNat ell P x) hQ
      rw [pmEvalNat_mul hell0, pmEvalNat_trim hell0, hz, Nat.mul_zero, Nat.zero_mod] at h1
      exact h1.symm
    exact hOther x hx hxr htr0

private theorem vecZToList_length_b : ∀ {d : Nat} (v : VecZ d), (vecZToList v).length = d
  | 0, .nil => rfl
  | _ + 1, .cons _ as => congrArg Nat.succ (vecZToList_length_b as)

private theorem zPolyCoeff_append_one_b : ∀ (xs : List Int), zPolyCoeff (xs ++ [1]) xs.length = 1
  | [] => rfl
  | _ :: tl => zPolyCoeff_append_one_b tl

private theorem monicZPoly_deg_and_monic_b {d : Nat} (v : VecZ d) :
    zPolyIsMonic (monicZPoly v) ∧ (monicZPoly v).length = d + 1 := by
  have hlen : (monicZPoly v).length = d + 1 := by unfold monicZPoly; rw [List.length_append, vecZToList_length_b v]; rfl
  refine ⟨⟨by rw [hlen]; exact Nat.succ_pos d, ?_⟩, hlen⟩
  rw [hlen, Nat.add_sub_cancel]; unfold monicZPoly
  have h := zPolyCoeff_append_one_b (vecZToList v); rw [vecZToList_length_b v] at h; exact h

private theorem build_bal_four_factor_dedekind_cert {p a q ell : Nat} {g2 o0 o1 o2 : PolyMod}
    (ha1 : 1 ≤ a) (hap : a < p) (hp : IsPrimeNat p) (hp3 : 3 ≤ p) (hq : IsPrimeNat q) (hell : IsPrimeNat ell)
    (hirr_q : fpIsIrred q (pmOfPoly q (balTrinomZPoly p a)))
    (hprod : pmMul ell (pmMul ell (pmMul ell o0 o1) g2) o2 = balTrinomPM p a ell)
    (hg2_irred : fpIsIrred ell g2) (hg2_deg : pmDeg g2 = 2)
    (ho0_irred : fpIsIrred ell o0) (ho0_odd : pmDeg o0 % 2 = 1)
    (ho1_irred : fpIsIrred ell o1) (ho1_odd : pmDeg o1 % 2 = 1)
    (ho2_irred : fpIsIrred ell o2) (ho2_odd : pmDeg o2 % 2 = 1)
    (hd_sum : 2 + (pmDeg o0 + (pmDeg o1 + (pmDeg o2 + 0))) = p)
    (hne_g2_o0 : pmDeg g2 ≠ pmDeg o0) (hne_g2_o1 : pmDeg g2 ≠ pmDeg o1) (hne_g2_o2 : pmDeg g2 ≠ pmDeg o2)
    (hne_o0_o1 : pmDeg o0 ≠ pmDeg o1) (hne_o0_o2 : pmDeg o0 ≠ pmDeg o2) (hne_o1_o2 : pmDeg o1 ≠ pmDeg o2) :
    DedekindOddSplitCertificate p (balTrinomZPoly p a) q ell g2 [o0, o1, o2] := by
  have ⟨hmon_F, hdeg_F⟩ := monicZPoly_deg_and_monic_b (balTrinomVecZ p a)
  have hprod_list : pmProdList ell [g2, o0, o1, o2] = pmOfPoly ell (balTrinomZPoly p a) := by
    rw [balTrinomPM_eq_ZPoly ha1 hap hell.1, ← hprod]
    dsimp only [pmProdList]
    rw [pmMul_one_right, ho2_irred.2.1.1, pmMul_comm ell (pmMul ell o0 o1) g2, pmMul_assoc, pmMul_assoc]
  have hodd_irred : ∀ f, f ∈ [o0, o1, o2] → fpIsIrred ell f := fun f hf => by
    cases hf with
    | head => exact ho0_irred
    | tail _ hf1 => cases hf1 with | head => exact ho1_irred | tail _ hf2 => cases hf2 with | head => exact ho2_irred | tail _ hf3 => cases hf3
  have hodd_degs : ∀ f, f ∈ [o0, o1, o2] → pmDeg f % 2 = 1 := fun f hf => by
    cases hf with
    | head => exact ho0_odd
    | tail _ hf1 => cases hf1 with | head => exact ho1_odd | tail _ hf2 => cases hf2 with | head => exact ho2_odd | tail _ hf3 => cases hf3
  have hall_irred : ∀ f, f ∈ [g2, o0, o1, o2] → fpIsIrred ell f := fun f hf => by
    cases hf with | head => exact hg2_irred | tail _ hf' => exact hodd_irred f hf'
  have hpw : ListPairwiseNe [g2, o0, o1, o2] := by
    refine ⟨fun y hy heq => ?_, fun y hy heq => ?_, fun y hy heq => ?_, ⟨(fun _ hy => by cases hy), trivial⟩⟩
    · cases hy with
      | head => exact hne_g2_o0 (congrArg pmDeg heq)
      | tail _ hy1 =>
        cases hy1 with
        | head => exact hne_g2_o1 (congrArg pmDeg heq)
        | tail _ hy2 =>
          cases hy2 with
          | head => exact hne_g2_o2 (congrArg pmDeg heq)
          | tail _ hy3 => cases hy3
    · cases hy with
      | head => exact hne_o0_o1 (congrArg pmDeg heq)
      | tail _ hy1 =>
        cases hy1 with
        | head => exact hne_o0_o2 (congrArg pmDeg heq)
        | tail _ hy2 => cases hy2
    · cases hy with
      | head => exact hne_o1_o2 (congrArg pmDeg heq)
      | tail _ hy1 => cases hy1
  have hsqf : ∀ P : PolyMod, fpIsIrred ell P → ¬ pmDvd ell (pmMul ell P P) (pmOfPoly ell (balTrinomZPoly p a)) := fun P hP => by
    rw [← hprod_list]; exact square_free_of_distinct_irred_prod [g2, o0, o1, o2] hall_irred hpw P hP
  exact ⟨hp, hp3, hq, hell, hmon_F, hdeg_F, hirr_q,
    fun A B hA hB hM => int_monic_irred_of_fpIsIrred hirr_q A B hA hB hM,
    no_intermediate_subfield_degree_of_prime hp,
    hprod_list, hg2_irred, hg2_deg, hodd_irred, hodd_degs,
    by dsimp only [pmDegSum]; rw [hg2_deg]; exact hd_sum,
    hpw, hsqf,
    fun H σ τ hσ hτ hC a' b' hab hτa hτb hodd =>
      perm_pcycle_and_two_odd_cycles_generate_Sp hp H σ τ hσ hτ hC a' b' hab hτa hτb hodd,
    Sp_nonabelian hp3,
    fun σ hN => Sp_point_stabilizer_self_normalizing hp3 σ hN⟩

/-! ### Crown-Jewel Ring `t²⁵¹ - t⁹⁶ - 1` Verified Kronecker Witnesses & Certificates -/

private def sp5 : List Nat := buildSplitPows 5 KBase8 []
private def pSplits9 : List Nat := buildSplitPows 9 PBase []
private def kSplits9 : List Nat := buildSplitPows 9 KBase []
private def c251_bp : Nat := fastPow KBase 251
private def c251_ba : Nat := fastPow KBase 96

-- Frobenius chain for t^251 - t^96 - 1 mod 5419: [1, 2, 3, 6, 7, 14, 15, 30, 31, 62, 124, 125, 250, 251]
private def c5419_f1 : Nat := unpackTree pSplits9 kSplits9 0x150000000000000000000000000412000000000000000000000000111200000000000000000000000000000d4d0000000000000000000000000c16000000000000000000000000002100000000000000000000000000000ba60000000000000000000000000c20000000000000000000000000000006040000000000000000000000001450000000000000000000000000136000000000000000000000000000000f42000000000000000000000000012900000000000000000000000000010001000000000000000000000000060300000000000000000000000007820000000000000000000000000000046f0000000000000000000000000e7f00000000000000000000000002100000000000000000000000000000044f0000000000000000000000000e5b000000000000000000000000000000d20000000000000000000000000ff5000000000000000000000000118f000000000000000000000000000005160000000000000000000000000bca000000000000000000000000000100000000000000000000000000000d97000000000000000000000000064c0000000000000000000000000000076800000000000000000000000010e100000000000000000000000001f0000000000000000000000000000005f5000000000000000000000000006c0000
private def c5419_f2 : Nat := unpackTree pSplits9 kSplits9 0xd3309b409f313050c75089e066a00ce12f10b7106340df1023d14ee07a4050f009506e608d201390e2b121d00ea098c0a7d0cda00460acc0ae70ca50039126012ac110e03c304e1088f064b0419129311d708ca004d02f304e301760d0d143900e70b4810dc074e0f150778136e018c0386005512af03110c2b0ce204c9040d0f85116c06611250109a040512281428124e07e90daa08ef0b8e07230fb70a4900cc072611a70187107c11560c0200a1056813bd00760d8d03630060061c076d121603a103d4125a10d110970a4602ea0b9f01da118310a705ab10e4092a07fa08a707a8017304bb0ac312270c3613e10f5f04c7091906670c7004ce0c92080a03ab0a7c10b904f50a8612ab115d0d9703b70e3705cf0aac07680d580f980642044e02db0bcc07f10dee02db0b3f0ee70f8913b1135103d30ccc058207ec149c145a1452024a10ba065208eb0d2609c8105f0b3007d902e7132c13c704a2029e13cb00950c6702b5061d0fe70a0a08d300cd12180cb10564104411910403075a07e8061b00010f8d0672050d077c0e38042a046111e91016094f047703ba032802980d800836018109400157024a0a3502a1096d015b0710065e0b38144c13c80b9f033506dd090e09f1087707250ad105c6140e0a7602c20cb9124e02f009e705c0103407f00e4902760242021c0540016905d80f92
private def c5419_f3 : Nat := unpackTree pSplits9 kSplits9 0x11af0ed60c780dbe0f350f5d0d40025a0b9e117d0e33061b02130a360ebf074208300ca2012d129910ba019100f00f010927023306420b99087b0841001100d801090502120e115312ab04a60c40128508240276021f10c4055f06851095061d069811e911040c53135b0e5e123a07150964077f0c3511250a4512020cc600fa0afd033200de11c0148e0d3d0bbe09db0c29039410d90270046301e50a050ad4004c0828007e08e0117509dc031b055a13500e95060007e707950b420d640a080a4f0e2214cd125f052b03a814ea00c10b4c0f811008111d072f047d0360145e09d400390abb0b7914c9118e01c20b2102060718102002570f16071914500d330c1f0520098d03c20e65069d038e084e01740ef2055e1136005f06150dfd0a431332062002d80857086c0470119c06e513b714500ec3031712d8138f0be7082510f30d5a11e30cba067a0bf6071414b70b200a6b0569021507570a680b14063112820aed0f6609c90d1e0ea10f15084b04ce14a002a7069f023809c6117c05d70f270a50097908390c8302eb0b2209a1072c07d20cc303580a760bde082f068112e00b9c092000dd04320c5503ee03f401810b790a0d06fa13a112bf07730f150372111c09d40b83014f148a01750fdf12c313cb11fd12a301c40c2d00d0102904900892034b0d8900b609a8136605b30f39069f1218
private def c5419_f6 : Nat := unpackTree pSplits9 kSplits9 0x3e8011b14e2063c0e47106704d90834029200df1005037c0fa5136709b20a05087606c80d14150a069002221329029f03fc03240246121712e50928121714270d3c0c680e8a0cfb14970f0012cf009f0fa410ce054310e613f50034085f05a20abc0b2f08d4002e0a1b0bee03d4143c081a07310422132102660b0900d805580646060e106705230fbc14640da60acc0a220799082807b1029d0167133009070b970250034a090f0985016710430a7c14b6052d0d4901640fd7081807b0040c0f130a8c123c08321493078b0807134b007f0dc2061909ea14b713520bef06fd02d3130e11f50831098706a005320172032309d204d602cc084a04a8097a02c704c7039b0e3503c0059a071a0d03001c071c034d140d0d060f8203a80ec5089d0b8610480ed60fba02e3094d138106ea00c503c4123a08851174039311d60263128b06ba05e40a33027e0a7c029a0db4026b0f220aee00eb056a024807f606e90c590e5e064a038d0ff807d0072c13b311ce080c152a12390c7d0e4e09b903d906e60e000e3c00b31443111407d4092906750e800e6a0be9110f0afe141b06b802740b2c11730aa20f121404150c054d0f4900bf08f210e314be135c04ce071101b00a6b051f14861229024d09c8011207a604da1040030002960723144a01760e6f011204a20670063e0c48123110c7097f0fd50455
private def c5419_f7 : Nat := unpackTree pSplits9 kSplits9 0x2a0084122809940e9300da08100c2e03300e25017214c70c3e042001390fb002db057306ed065208b709c50c43111c0cbd0e750516147b01d1109308ee077f10ab0c0412c4041413700e510505129d1054098f0bd901f50a3d0d7d0e8f07eb02ea07a2074e11190142029113c10bf50059124803d404780c190cb10469134112bc082a0cd0142c109e093d05710dd708a2108a0e150dd00450116b14db054104dc03eb0759087012dd0e400473029b07ff088102e713d602690208149d126105b910d6046a081814b3058d0c0a063f06ed11b6133002c711100f2800620bd80fbd07e90af3081f0b7206e4041012f1104c08250712051a108010660566011f0722138c044c059f070a03ae03770e35066e02be00d3081e08220a9907f108d008611396006e0dc201bb09030fd305bc091e01df053f14b20cde04880ec802f10ff90ef00c42038501f10e750f37074b12720e9a091606ac0db70c2700ec04c812c40cd20d13136e069b061f103a0afe01fd0ec70fa6115404f503ec11fc02b41049062109e2074509ad108502e510da0fb001190ed3137811b101c0098f0a8b13500311044c0012009c01f80870071c10b113bd1411119904cd13c60e14130505d00a320299061e11680d610813128514d5049605c909f5012904e4106a10b5044e1150149109f800e6072410e90bd200c905641153
private def c5419_f14 : Nat := unpackTree pSplits9 kSplits9 0x4c11192044612f60f920cf8104b0ce304a3076f0aa30aab03e5038e0d6005980d68030312aa0a06104b0348074b13210345046710ec0a500e2e0f1b05380abc08b4046507ce01ec0d7e148703ed14d911ad00d50b510e840ff30fcc02410fcf135a0f720224116d10380b0504ef04e808bc0aa009db0e43006211f904880163097813c5143f009814c301a60a7611d00fc0006d0478099c0669039601ba085c048c07d3003013ca0323014c0c1806ca080c06a5078b01c6080507960ae307fa077a065214c411eb02e6070e026c146113010e510b1010ea10fc063b043311cf10d60ad513bb00a2039b07670bcd0ca409ea0c9609b001c2121d12690e2803fd006f086d0043092b11b500790ff70b5915040b620911020f13310b690ccb0ab90fb713540758062a14b904ba0db80ea60d6311c004dc08d6139b05b41515128509d012b9108d10a703e709b710960ff3115505570abf1209042a01ab01b00e6606f90e5f0d030ba303ca0804149d0e1308e110630f4c0bcb0cbe045e0c2612410fa3121f051e0ff101d2140910f50cfe08d106210792010708a011f506390a5f055711a605a00d4712ff04c609ee0ae00bb403d607ba0bd702fa0e0c031f1204032d000c1085073400b80650135514d811a6091304d70097015d13ae0f3110bd08a30a3a014a013c10d91292071208d3041812c11388
private def c5419_f15 : Nat := unpackTree pSplits9 kSplits9 0x189022901f6114609600ee4093e07c201e20c30092a0da6073d04cb0fe6090c085a0abf14a2004603830f5d0dea151611220de601dd0c3e100d01c70b451413003312d9142a11d4147014d001870f4c0e750bec0cad137100bf08070e7512020e3b00ad0ecd10a0117208a21493080c0e2305a301130c0013c70a7a108f112b012e103f0cb212aa049114e411f10b9900ff13dc0a1c12a5106f0d450b670068021d020914800beb0efe09890b501220062c013b044308fe030008940a7108f310e700f407740c200dc60b240a1c07cd137a036902330486089a0d7a0e5a043b121f072d035b14ab11e7080013d30e9b12c513b713640d6f0df708700b3607cd0f62126913e112970d8c07ba00e50ab905090c080d0f0f2108a208e8045410f40d06109e083c041900d70098014a0bd00ba5069c137e1457094a050109810c7701fa02520711004e09c60e9c0992081d024d0a94043304cf0f8b0c42087e14f804200d8a10d700520f8c083f0284013d11c2139214b609db00c2118c0e0b120610a705910d9412f00ec607471425084d0e9a0a62024d0a4a0c7c0d3b055d146b0502033a03a2104e0c0204f7069601c1099300ff037906b8080e0cc8120c1259119312150a3f0c750c870ee4072a03a20eb3104606180053149109ba08fb09d611e30233098c088504c900910e531275149b019b014e
private def c5419_f30 : Nat := unpackTree pSplits9 kSplits9 0xd0c053e101a0a21104512d20e680fca03870870073808150b410ed70f53055b11b912210c3b0dcd00741258055010060e1f081e04a0033c0fc312d30908013a0cbf038104ef09800f30114409f90d6c0df813b70f06145a00f903b407e40d7f0ee914120be5074c1110141c005007260ceb06a003c810e906660ee004eb104b02c505c808a000100d7e05b1107901d50a2a006d143f069802810dd710c8004a0ff5146b06c614470a570b57011203ba0e5a0f290f8814a914670f2c0e1713be075408590c31012b0ffb0f12049d0bb7018911c707c802630e540a52121a0cd30fb40da1021a085a0a93063e09a701d108d50bb30e8b0ac602500ec60d6210310de914a20c3d05d80af014000da303ca0e210d140ef9106a0b17038400f40c9509190b630514104608ba112106f40ab312a90b48141a13a303c1126f14c901750f5d12c91249121604520fd710f10307066b015112bc058005001470101f01790c6010e1073012bc093f14d30337095e0c0800f4057509b30413120400160b821268056d10ce0eda07be050b0a0e078b03ca01350b2b120405df081a0b65023e03d90c1b094513c1032901b210a213e7138b0e200dde0f4414670b7f1237064e037903bd04f002ba11540020028c0d7a13f807aa052611751485047e09fe0320055002370a420b9f05c500bf12cf0d13128202f60c44
private def c5419_f31 : Nat := unpackTree pSplits9 kSplits9 0x104004010655141002580e0502e50e8005c005cf05ff0eec0428139a0e9b002d0687048109500dca033d0d2004d1120a13a0014c0c4804b40575046a0bc7083a137304eb01f613af0043015f10d90bd114ca069007ed14290ecb0235107602a2105314b004a70b940fe300f20b210ae4112e0ab7125f00710275043f05f401e00cd60cbd019102980c0000d102150f690ee5056b015f12b60d04136a0e050b020998130d104808a70f3e0f7e0c0904b407730360085f099a015800c404af138905b3004404aa11100dac0767065f127d12c605630abe0774018f01dd14cb00d70f8a052a0ee10e6312a70769042d144f027c00ef0b6a09371328097708dc0f86096a01c80ed0010d0ff4131f115c084110d4002e134f0f580ce801481254140111bb10b113ba0c6f0929069d01a50f9b106b046d01840c7d002a0a580d6b0eab0f3e0c050bda07e002380af4117400490aa00b97145709e70648002a079b09e80ce5092213b0129d059d0d15111614d00bb8106c06bc11170ac600720d8b03160952101604640c2110d90f4600da1021019e009400c80d110f120f010b030dca097a0ed905f00fee147809a40a6102d30e181220126a0c71089404ad036a067c0daa0d0014ea09c2084702cc085a05390f47112001250bd00524033012ac0b3f1296139608b910900cf00baf07dc019b0586152a006b
private def c5419_f62 : Nat := unpackTree pSplits9 kSplits9 0x1316025b131a0c8f052c142509d4145c04ac0a39080601e50099106d14a601fa04df04a20f0a098d0ee410e406c403660afe09ce01b80787007103a80b1414180e4105d601cb0c660a030d820d330b42031104f4087213f50e47095c03b203e012e305430c3a10b20629112c0f0a085a0c1d0dbb0ef20dae0645125b009c030113490fc104e6031e01b10e5106270fa607ea0c14024c02bc07d115070d5e12270b4c0e5a08c206030faf075c010709470a3f0c6e125b072912ab0505136b0cd80173100d1259052309891482089908f802c70de105b0124a0aba09f20f8a08e206f5078611e4054909e60a3d0a2705e8123008460cc6017812fb075c0b1e10f805bb0f8c01280198148f03f709400f850a4d14a2012e13b90bc10c720b6512e5031a076013a400ff0f4a00f101330fa41052096406170e9c0b2812ed0893098a0eb50a62008e022413820672101b13bc0ea014ff0e4911da13ca14f5023814320d36101d0cb404a9023000be092411810480112e0c9709d60fc8145008ed075605ef08690bd8012f02da0c0b122b09da05c00a650eb514140a25096c082d0ca60f400acd0563095711cf0d310349046e00ef0a1e0477003c07b8014d017906d41369008612990d9e13be025b03df0780143f0978105a136c03cf12f6080d0c94052b128c00470fba0684011011f412de10cf0fb30b4c
private def c5419_f124 : Nat := unpackTree pSplits9 kSplits9 0x91e122b02b30cd609c20959137e043002a005a3059d0f0c05aa046000860072025b02470552134d0c1f134f0c0707040359047f03f611da00ca06160a1c114900e203fe0397066b0e4b0ff30b7109b112be066b0ba010a60e97099f08b311200b93007b0d82017a11b910440c8f0d530f910a2c0d8d0ae10afb069a0c8c0ec402ad07580b7b0daf063b137212d3044902470c0a0c71122208e80f6706c20c6801970a99079c02990bba1100108206ab06b30b7209c8045010820de613e30ef90eea041006a903bc009801b506190ed70de60c7504c902cc0efa121e11ca06c5068908c1128615200e0b151c087f01d00a7013d904ed0d89035912c502bc0ac601350efd0c03095213e912a1064f0f240da7123a0d55048714c1092901a20f9b10980f39055d1263044f084f03c60cd911f10b9106bb005c0c590b06033c00750fef0e1a021514ae04200b60071408a803720b2f0f050cf2149f0769075409a100d20d7304d90ab60b4600b5102e0fb404a703b00e2710f90ed9086608a20e4b13ec0d4f00ac05880d9e10260a790e7911af14ce01b4095a03a40655084811840f4902d005230f02051714270c8512f7026904c5066e10f105200697070806a80670142f14390c4d0a680ac314b70c87122905af08c111fc13d803f51115146e00e505b202280d9609c70bf60894006c117406921280
private def c5419_f125 : Nat := unpackTree pSplits9 kSplits9 0x332036e060b0bb7013106aa1199120506690b930c2f100706e5072b01d90bcc1002085e0ada066f05fa0e5302c00d71028d0b5c0e47026414b81381044d103a10dc0e160eb40f940b200f27091f12040df710bc05fc037805950637013c0f76107f08310e4b1173149f104600ed14f908040e1f019a0a74144105710d7314490980087c142703890e410d5d133204880dea0ed8102b0366120b012f128e027a148c054f1128098e0e38008207d10c9b1299047a0f910ffa14bb05e604c8140011c10aaa139d012813e802f80027014d113e0d0b0def003c11f001090a8400c310b5054b0a5e0faa092c0d5005780e2a10b50a5308650bea009a01f905cc03d406b912be0a8008d405c809a2113f008e100c0d0b13f4058a0da50e6e0aa6022713d601f3073901c9068a071f0a62025811a01041034f01290c5a02140eff02e00e43140104941120086f104f1515129701690dee1045003201bd02ca0c680f8e065504f1048a02b8134d0b2b130001bf0b350f5c070314f30c490c581485122c11a805690a0e0f5f0dea103a0701085e11440cd310e70ae102f6140e11460ff208660f8610af0a2314970d8f00340e810df50dd712e6045409620ad90aca0b7b0cf300f6021c016e05980d5f134e048d02c60ff410bb0e08135903dd032504770beb134012f0065e04ed09c811f6007908440d97010f
private def c5419_f250 : Nat := unpackTree pSplits9 kSplits9 0x66607a4128c15130e0912a10d50040b0d9b0ec30db0000c0a89152a13670ad00dd60ca413e105e20490092810b60a8809c2001e043e13bd05d902a00a8e08a9031b0434132008330c860aab003f0a4c0f8300cd0b7f09c2139305c601e0063b0cf201d802c70b060e3408e2089e022613a804e303cb0f6e0a2307130c52134a019b11f712c409f5150c0be600c3117e140c0fde03bc03db11ad09610f000d6c011b022704f91486007c11f40daa032007ae141d09610dcf0c0f147406ad0ded09080ab509d80a42115e086504c8062a0d05025b10ba0b1310ce143b10d110de0e2011f408c8131511e60518048609ea0157000f02780d6007a610700b130d410c28049814ee115e084d093f151a04c701e904bb039712ab14b10015114b1475149d06160f9203fc017109d4044501ba0f8d03ea033504d70e0610e210210a2709570987113109420ba500590a5414de03e6089b0cd40cea0016108a107d007306ce119b0c7d015e0b89086d0e6b14b0090f02b00ad000f70ac209120f2f088412120f460c5e0f50049509540a790b710c59109d14a30a860eef10cf0fba09720044140b0e9a085a06460938086b0bae13cb0a7c0ce405220a7d065307fa0f4a05f008090be5146e0d6c00c50e990a9b110a06e6089b039f137a0d270bea12af0f8009480dca0e781378019213db06d90705116206eb
-- Frobenius chain for t^251 - t^96 - 1 mod 6337: [1, 2, 3, 6, 7, 14, 15, 30, 31, 62, 124, 125, 250, 251]
private def c6337_f1 : Nat := unpackTree pSplits9 kSplits9 0x1b200000000000000000000000003c300000000000000000000000000000352000000000000000000000000159a0000000000000000000000000a73000000000000000000000000000008c20000000000000000000000001864000000000000000000000000002708e40000000000000000000000001147000000000000000000000000091d0000000000000000000000000000171300000000000000000000000012840000000000000000000000000833001900000000000000000000000004af00000000000000000000000000ca0000000000000000000000000001119c0000000000000000000000001200000000000000000000000000137500000000000000000000000000000e170000000000000000000000000b7800000000000000000000000002e50a2800000000000000000000000004af00000000000000000000000003780000000000000000000000000000084d0000000000000000000000000c580000000000000000000000000599000100000000000000000000000003d600000000000000000000000002bb0000000000000000000000000001096a0000000000000000000000000ab00000000000000000000000000c25000000000000000000000000000015900000000000000000000000000b0200000000000000000000000002bf012c000000000000
private def c6337_f2 : Nat := unpackTree pSplits9 kSplits9 0xe21486129614840d9a14980811147502d01645156b07cb131f08f705790a01120a1766092200d313c7074e08ed06c7000014e3098c021b0ee80d5700a00ddb176206bf09cd01cd0fe40fbc17e20ba10f08106c118316c3026f18a603dd0a9f146e0f871399114302ef05b716ca131610af03d301f105590e1609921065057d0bb3017c14c908a716b00cd813270be503440692177707fc0d6d0baf17cd07af0c550917156c0a46060f0a851003184e0f40108815be0c8b077a09ec06cf019e04cd0dba16a501c5170607bc0fe410ba15350a3a0acc17f30a45052a0556178c1501168a133f1737138d11cd0e0915a118a60f1e04d5016e021a14b20c6805770f1317a409d40c7408b9041d04f506d917790a9a087b150d041306900c4400450b4e05a20765188e0d4b11831569006710a800f30df70d8105ae06e009f80dae0ad118100e69120c122c12711437155b13a605410182147f01ce039c1079021910d9004e0f4b0af0149501ad166d016303df15720a1303620750144515bf017d16b4135205200a3e0428137c02bd03a003b90bda14c00f5918680f3216380fbd18980e730885156a01a10d3605b108fe036114e204111018031500d90ea40cf60ed20c32152f180c0d4a057809b017d70014063f010902ca129f116e00bb02c115e7117f175f0f9d04f40f3b03940d9a12cd11a9020f
private def c6337_f3 : Nat := unpackTree pSplits9 kSplits9 0x17dc0934000b122e185f03030f7b09110dc111020067187715e705e00be806b10aeb06d6087101d90cce114f04fc023c08c101c40ca4102d1201018309cc159b161b0cc617fc135c034a15a1105801f91195041a0c7c137f13d40478070c022d0efe0105154f15aa05fd04631602075717d30d0b105e1419042c0e1711ee16140e5d0be110e70be70532182505450e7810a303af179f119507f90c07177f057b15570fe80a2c089b0ba004880ecf0dd306a602bc03dc102508d1099005cb0891134d0051117a0e170288187904cf10ef14ba024908bd142e16bc0c84026c030104350241001c09021534072f006e01271511006a12b109a41682119b09bc08ae160309cd13de0de7085b16bf13aa18630132039f021817f60a6208c914670ff90e0a05f21677139b136105bd140a0fa80ccf11231043150508ad0c86173c16891198042f0fe8175a0b0e13a5121b07021000161f0f4c156b0c7910c9140f01a2006903bc0a4301cd087a065b08c6094507b6176b02a90ba60d070d3a00350f3302e805f9077a16cf08c50ddd064113e00d0a12e615b90bfe04180ea4058d04930949075c0c0301b610c112a000b300430c1f185a0eeb143c15730ac7180612f00dab0d6407750fbf11380c8c0c0c18500417059f109805fe097a1625108208c914d101450ef20a8a011214cf0ef7144a05350b6a0331
private def c6337_f6 : Nat := unpackTree pSplits9 kSplits9 0x11d406c30b5f028d0eb706c6092404a00782095706fd055614b1045a01ea00c1175007370df313e2102d03630438151218400f2d14ec09c202e4166c0ef1183414cc07cf01f60ced003e157207b50dd2159311f1068f09900efc028313a901a310d115980a3112cb1364085408aa02170f5b11700bde17aa130e0cd901b60619178900d30a3808a20803016801d314380d8d0cf413e70b7f141701fb014715bb091b019e16f102ea0a05117c00c6150e0ccd110a16f8006f0db1137108380da30c5007cf0bad03ea002015b412710a9513ec128107eb1555114e056915d7078c0a8605e0086d004801d10ae317c40d0b129d160d0f3d0efc0eaa0af3034d14c515040e89057a10270ca913810adb05431751092617120ea315da0b1f08a50669111408c50fbb0cc0187d10ad04991015009f112c05a016a00dc916de085915ae12af09ba0bb516e0115a03b304460a15086104810b3b0e37178c051205360f8c185d173f031411821415027a102d12b716a0005b17d80dec029b0bfb08d401f1090b11d6025705e0067915cc0ce717640d740a81141314a6155a171915b90bf2086100ec068916a118770e8b1855032908340772013d17771813051d009c13d60e1e062b0abe01f815f004ba04ae1863188508471813101b049a0e38051809fc1326141f02820d170faa16b8100e142f16ff0118170a
private def c6337_f7 : Nat := unpackTree pSplits9 kSplits9 0x130c01dc0b9d0f3c0f7e14df08721305189002a40cd1100e0e1301c9117e15c5163114790cb00cae178e044b008316f2093015ce05690c151180005110e70b4a0d5616600b5f0fc216f80bca0c650b1812e012d201f30d7004740fdd028d02330f0804c90af310cf00bb0f7c0e0f0ad708ce099c02c1011812a407110cfc16750e8502d20724002c0cfb008402ab045c03a0179115cf02a31605154a096a095008f9081d0627138f0a5206a504fc0fba01ff15c417d215c218b10e8b0a550d3d060e0d1f15720f4607e4059e068f042b00b6138c077b16bf003d17e60006126516c11320093614710faa12410ba41890080f038608370a77063c0f0b02e10de80c80012a0bf9103918af0c9d136f0e6d07690fef1405082e1215088f149311500216106d160705ac14be07f70a15093a176608fc181a0a410c9a02970c6c12f512580e9300ab0082045b133e173414b6017c13eb0fc610c70a541272140c025712ea0c7307ad119e1487136617cd04650d250ad70d2004c116da05370938184d1817085c0f6f06fd04550ede0bfb14fc04b90e4a0b4a171210d507ed149101d6017d02a2105715a708590d430a15102411a1128003510ed612b30f7104be136c077c0a5705040f0b13f0188a185d0e4509eb0af0011809ad07f414c202be03cf14e20566108d01f21698004b04ba089f08ae166816e4
private def c6337_f14 : Nat := unpackTree pSplits9 kSplits9 0x15000a0a05d3015413c906a705a50d29122d0a4b17de040808680e8e063f062d0bc308970b51015a180406a905c7181c0b34025118980b8e0fba04ef0f4c043f00b709f90f640e4315101399090b033308b8018906c0002f0fb813e0170d12f6155b185a165a03680cb408fd0b510c280b7f0dc1107d157e186e16c612b302c913340ea613de18600b5e067908f3035c07c400a9032405110a5903191845021d027c075b0ed511d50319026e12d3154e022e0bb216b4018511480c2d14ab04620da70cb31482036810e507ed0de90ed90a2707b712f112e80e2b08b60838178a124809de13bb027d0d5f0be1044215000fab0a82059c0d91024404870f2e0ba70c6603f318bf06cd12cc0e50116d12cd07bf046a18a2115614ed09c9018610930252189f09390c5d04ca16150ec30aed0fea0e80113911ef17650db5135811351609059c00610f1501901656001a0e6f030507c8178e01e400ac13b515050e970341189214c8178f0d0011480d5a00770ff615d613d005d710af068811c40c390f2b023215341256059512280bc30ee61687045c0d4606d4150e076213b401bf0edb08aa13d312440c4608220eeb18b506f90d2007d00dc807810a8a1773051a0ada0a6b17b01265055a005711c618680bcc0e5c117b042f179708c210d6023006cd1067144816840c1f08ee095c0cd106f011ea01a2
private def c6337_f15 : Nat := unpackTree pSplits9 kSplits9 0x94c09d5068f0dac1282011407d012f400f805ad0c7203550b6b18a8074d0286177d07320dc403c914b20acc018e10580da80e74185f090517ac162414070470164908e91675050f15ad11d3031e0ca1009115ca13bb13880dd116ae17e000b302501062088d123e116f18ba0f1c020513ad0e7b04c7061d059b07a609fa1387068405340d3117df07e301e609a1154e16c40ae6155c0f8f0c6a02ce12d6058a016301640e2a13110b2315cc0cd00d7314910e4c0a73021a16e814c8125b083f0c1b14fb02e006ba023d04fd031212ae18b9002d0b07120d0713091f15c405d70e720b7c147d0d9e10bc12440daf0e66189d040703a40af7168b0cb118381415116a04a8011e030f0efd07fc0dbd08710f7202aa11a9068516b214390e900a410d56030a09fa00dc0598125106a70c080a320cf90ca70899015a149608ee09d20c4516b209190e630752105d13520c3d1649094b169110f10790022d0080173001060c3812bb025f11dd0ae7082109c916ca189c0d45101c007105bd0f46092f15680c260980011007c116240e25022f006c18b915bf17a8174401c709ec07e80995098117bd0123099d051e17ef0e8b143c065512e4179f05b711c80bd5063316df081b18840c6b145216c10df5050108ab0c6d18290aa100a00a20152f01340d4f12b2115111ce13111581063804f4113b15aa07ed
private def c6337_f30 : Nat := unpackTree pSplits9 kSplits9 0x32c038800530b64094808cc0c96051101fc10c61586147604f000d10c120a1d048b0f010e4f0efe02da0f1811350f4b085812c20b8a136b120a04520d190e9909090ae40a01158b021112ac124e16be12bf17f514f6141a13d90d0915b705980d130bf803db02dd04c30c3c0a8f130f145c10fd0a490a1a038000f211fa021001e8036a18b20ec8040602c108740eab17810be40b1113fe168701770b4d158302d90f1d086d0e6e11f315ee01160afe085116130ac6125e0b920280116f06e106f80f36043800321631027409a214f1060307dc108308ca17f3085b0bb80fdc143e08c811c20c840f5f0fac11a311f3175704440b32117e05651624173f0119134b15fe11ba04031011106f039d08810e06133d15f80d600c3014f407f1061a07ea0b3503840def13c70b0c0fcb0df8138e11fd0ab30b1609cd017a11cc073601830948118d0def17f50180089702b415dd0daa1893172806920d370f13134e086a11e205ec12160586183d027c011004210dce07ad0e0f0b910777107c064313890c840d03060a0b460a1c14821453012f094a03f10828045d13fd15f808df16ec0ad509860d8008bb03d913a700de091e08c910dc084c087c029a153202251018135511f212470d96026d04db02f8169f03bb03db176d03ad012a09ff0a49175106eb18490137113e063c0d6801801391122f157e
private def c6337_f31 : Nat := unpackTree pSplits9 kSplits9 0xcd31044103a07b608380bb4128f0d9e04ea0a57000301180cd0018c033f151c15a017a0024a16ba0f730b241225045c034407860770128213a6091314830dac11f8113b06e6061814c30a4415470cf11480128209120002111a0a48009d11f705b510e00f5f0f9f02cb08210456102304f517be12f816860e69113c042c0ad200e707ff0cb912780bc90cd2063700620f920ffa088b16cd09d3094f0517061a12e713e5041c10120ab2001f08461604082f01d811270e19024d044806240d91010e081610e30f8111590d3b08ae15400c2c007e0dda0cd914820d400d010ba4111a16df0d9b0a960dbc10be0bd002270f561822046112b9053b096501570de5072b0b3401fc07eb06e215280ff51377157d16720f5f0da2139106aa03420db0136c138d10a10609174404cf07af0f1700221265091f046d03471077167400c314ca0ad00250144d09c60cd808ff0a8101260f8a164e07cb127401f9172e0481020c10f116e103fc17d815e9169c0680133101ad17de07ae0e09181e01c116bb10670a060cbd0bfc14cf0fd60476166103471738187a174b186d0fb3073c186a086117300c11163f069f1322179a14f818aa123413ae0d8c06530db815530b6c17c6018c07f70edf07760feb14a312970e5a16ca15c7031507ca0e8e017d09d410220e12028a144c12bc03860d4e064b0784112812a5
private def c6337_f62 : Nat := unpackTree pSplits9 kSplits9 0xaa010540d44071a12ac0c52183111be16450b811077163b022217a0142d035608e10f3315e00e3d0cde08ec065b152406fb13871170034810c511b50ec01094131413240f3500ea10e6046b06591578102a0d1a18630c4912e714cc1402025005580c660df4127f149307a311c6003b16c00ced141e168213e7008608040cd50d000d650d880fee152d02c611920cf90b3009f707900a34023c10b4170104eb02a70f640e181167033310d90bc800ef1186129c04e3139e09d908aa06ec04c70e8e013c089f02eb14f1082d1383077106e5069b102f05d6002c00ac011214650d6f10af0cce18800128128214c213f90b3b085f121f0f7b12c5079315a6014d146d04ef0a0400be0fa41792098a06f0058306b2132803430ca2078903fc0ea9173507c21706013112e60de7096c07590348086e14ea105a07fa1306124806070d9f14d00a050f700f7f15b80576121b0d5c0efc01f80909071603460bb810a8183e069a08c9112c10d10a91148105640aab00b9142715ef152a0f111096057e178a0b67059e0eff01b406ca05cb0ef205420614139608f6146b0674029c11400e7f064d095a008311ba16e30b67119511bc146a1110170a08ae0cea02fb048505a6171915ee14b10853149017570e10165011c614da158c0f1605a90344136402e00dde084e0be91830151a1745047b0f8b0d120dea
private def c6337_f124 : Nat := unpackTree pSplits9 kSplits9 0x870046b0eec01f1173705f1100915f0054b1146174a0176059811c4006818b104b707f814730b4e0561030112290221098706e00d1a15ff08da0f5e184c02f7025917970d0501e00ea306300cb20b0c01280e16029a08c0159a12c50e8a08cc09bf12af17690091168d0a47061f010a103a10ef120d000811920dd0092400a30eb70988143601be1436102f10b20e3011d600cb0df004d002150cb0005408f60c0d086d0e7404b017d7127907e7152d0535096015600224150c12a616f4119312fb0d110f4a0b3d0a35157c12de0365025f0da10faa01c40c79098911d40fe109a6037006ad0ed302fa0a43090800a812240e980e9d11b4133d0bed01c4022c11700b1f14a30b2f05860c8e0a6213ee106006a90f190900080509d0033b11ff040e10ff03070347050d17770481087700690e13046f168703cb00a10ba704c1087202121475126f08d910800a8404401812058100a90e8d0e3f038e129d0d6209730dd411dc0a810cc612e20a141111153202910d2910870463051f0e790d7917720dea0d5c0ced10050c8710c3154b125f093001d711e5060f14ac178207fc0bc3053f039005960fcb06ce090d0c2606e8065a0061161300280ccb01d30a63082804d804d601d00cc008cf0a071492021c080507a2087d0fbe0c8e0434013f08e404f509860b6d0dfa04b6163f0d8100700d591598
private def c6337_f125 : Nat := unpackTree pSplits9 kSplits9 0x58e111216b101ed0e5306b30c120d29168b09ab056b001909fb01e416f411f600f111c005e00c2a09e402ec1789013216e0056d16e30e7c0bec102e043a043a05311854005d1378081a0d0a006d07460b200c29188101be024f0ead09571864179418561821110817e811a8183311ad0ecc130e03f901c307790f3d07d809cd10ce0a12121a064504c713c809691076153c1878132710520c9d0d8509bd0bb40a0c01e614de03a6053b0e9c17d8067e07b8107910e301d700a904ad013a067506850356130912bd07500f5e02120f8508da134a13fb0aac10cd00f00c2f03fc16350cce10e905fb0f5d04660b3a078e16ce0d61156402cc126602070ef5069c0efa0874172513b101670e26040518040bf40f851173157b021b055d05a400e0085808cd157210c2082f0e01141f0b8a12490f32188808f20d780b2b18b117c20c0516ee059a023c11c216621061066518a2172d108b015f046d189d0503165414270466139403a50d9117cb1564168e0e18100908ec0ca50b7f0070098907041088031009d400730a9613ad158807d5149515f80aff05160587111e118714d5108a14c10c8318990774156b0db502301743131c00c508b513eb11dd08f3064e17af14c8127e10a112060cbc01e2074911360068042007b903d90aec0cef14ed02cf03e204d401790077185812680cd116ae139b13e1
private def c6337_f250 : Nat := unpackTree pSplits9 kSplits9 0x15de02eb033f0c0d0cbf01c6142a0074121418710cb6105616381779175518b716230a1917bf03c711b305ae0be504f407fd0028100113bb14e0102f03da00801532105a039e0c8811e90037113b112409490d88133718520f6b11e30ac201e30dcf0b590cab11f4051007bc09ee0b430552133f0fc8063810b9086f149313790d5f103b093f0b84076b086e09a8088a036118680cc8142b0878151b159911060b230ed31203187d0e461631057a05f4110b10780f77165a079d0f590e1c13df1785166e04ce07f1058d06fb11b806ae17e1095909050e31155d036b10461454173e1406150f0efa0b51011007e802f8184b158f161007a10edd05210c0005e30f20047d00ef0a9216490aba0b35153d175b050b08e20eb114280c9a038b079800a20128063b08e101b20bfa14e403410261029111860bf1052e158e0f59173600d40edd0c0d019801c50f8e0a830e25113d155e0e940c810d640829024c080d124f0ad807db0fba12050cd409c5050f15be08dc134403c20cd918a80e2103070df70cac15f710c50f7712bb04340d5b12d513c2000d0af7021c01b6095a06d40ef3029e094418b2107c17a31666139112c71412154d0e1105b30abc06e3052205dd162e142907240f47170d0f6d0aad0189163410700dd4085e0baa0836033b0da9051a02aa112d0d2b125d08530df30634035210a0

-- Dedekind S_251 witnesses mod ell = 569, r0 = 194
private def sp251_g2 : Nat := unpackTree pSplits9 kSplits9 0x1004d00a5
private def sp251_o0 : Nat := unpackTree pSplits9 kSplits9 0x10177
private def sp251_o1 : Nat := unpackTree pSplits9 kSplits9 0x1012f018400d6006800db014101e101680171009101da013e005f0068009a0030012600630055
private def sp251_o2 : Nat := unpackTree pSplits9 kSplits9 0x1017f00dc0194018c003e01c40016020a005801b700e001c2017a00cb00bc019a01220085014c0119005100d901ad005900470199012c01b9021e007a00e300130048019600470018018b006901ec0237020a01b401b400b300870168013d005200e300be011c004b0158002500c2017a00ad01180187007500a8005600cd00ea018601a7002f0150008200cb01de0083012c0193002400d8009e00bf009a01b800a3002d01aa021401220053021c00ac009400ad017900ea0085008d0103012e0218007a01e0000501be021100b6019000fd0117017e00b401b1015f016c018300d30072018700ad000b007c0201020c01d40113003f010600d7017b003c00610159015f003d01d001a901310093000401fa018f00a7015501680009011600dd0143017b004000b5011100590177003200d700b9018401530025019301d101e2011a0160021f01ff01f9009301a3004d013a01e10054021c00cc013d002101a6016a020c00b500db009d00f901eb018d0023019d01c4010300f6012701600235003a01c7009b021501540167011a013601d00076022d01b6015600de00bc011100c602210224003e00f101c60057018901bc014601610067007d0207014300b000ef005000e1012e00d8
private def sp251_p01 : Nat := unpackTree pSplits9 kSplits9 0x1006d00d50032007d020f01fe00e4016a020400fd00e1021c01a801c301ce01490056021400e1000b
private def sp251_p012 : Nat := unpackTree pSplits9 kSplits9 0x100ba00ec012801ac00c20106008700d90006008c009601b2002601b101c501f5016f022c00ba01a401a2006c
private def sp251_Q1 : Nat := unpackTree pSplits9 kSplits9 0x9101e70185004a004a006701dc00d9012000f3010a01b201e500f1018c00b101b70230004b000e01bd004c0188001c0215001600cc002700d000ed00d2006c01160121016a009101f901410200014e011c0158001c02290012014a01e2009502360074004001e7004f0198019a009401b60109007201eb014d01be00b5009c0096004f0084013501ac009f014e01ce01fb01bc013b000a004c010101670114021a004c004d01b80012018b007700a90110011f008c00fc00be00840126017e019400e402350141010a00dc00f001e6014201ab00a8014101ee01d5021d0154016d01c501c40129009301f801b40030005b0041017300fe022800cd012600cf007201d0020c017f0086002201b80031009800970009007400b500290159006c0179012a00a600410058006301f70207019b01e1005a01f40077011b001a00de001700a4004e01de006f0214016c0233016701e0009a001901ef000400b4021d0078018700a40047015400b00159000200d30135019e005d018e016d012e018301ad01d801b800090225022d01bd010f01d2001300ef01fb00680053019f020c020f01490215012e021301200160000d00a2001f01260076019900a501e4014101b90059006b02360194022b018b00cb
private def sp251_Q2 : Nat := unpackTree pSplits9 kSplits9 0x16b01360052011d00aa020401ed01100238000701a3012f014a00ff00d4014800360107023701c2008c01f1
private def sp251_f1 : Nat := unpackTree pSplits9 kSplits9 0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000
private def sp251_f2 : Nat := unpackTree pSplits9 kSplits9 0x30016d020700c8016a001d000c012b00b601d8002f015d01db01b3007801b700a90041006f013e015a00a80025005d00e00032015f01cb00ef01f70023006901ab01cf011c019f0010018f005c00250096010c018e00c50050015200c7003a01dc01170005013701fe00dc022d018a01fa017a018602210168019a01fb018100110111017c000001c1016f0057019c00f800bd01fa023000530022006f00d800b7012f01450050009d0223007a002b0182022d01d2020201f5022e019501f100e002360072002601d501450179014a0010006101780064016c01c70194020001d200e5015b021b0187012201af000c00ab0050000500d10160008e014f0068015300ff0004004d0238006801a100400219020201bc00ec00ed01ef022d015e010901a302190040013a000f011a008c01da000c010d00b300e700110062017900b8015f009f010400f9001901e4014200f9016f021301d1013500db009801b80148010c00d201e6009300520176004a000501b401bf016800a2004601990072010201a7008601c900be00b101f30062016001fd00d70173012100e4023401a400fc00d500ea0118011701460064014b00c60058011300e9003d005e00d1013300e3004a00250164006d01a301260194008f005a007901ac014e006e007b00cd01ff0148009c00e40113005301940170019001270053
private def sp251_f3 : Nat := unpackTree pSplits9 kSplits9 0x75012900800012016a019f01b2003200830079010500ad00e9021f004e0026022401390021005600a601c001c0016a005f00d800b601e001ef012401c7010901c901c2004900d201bb007f015a0173008c011e01bf00bc023300d701c4020601fa00d601de015d0003007c008700ba012e01ea00cf00c601ea01c9017b004a005b00f0003b00ef01bc018201b1005f01b6000c018301ed013602020025002701bd01e2020401940197000f00ba005c00e501b801fa0036009f00de0150008200b6002100c0011000600192012000e10066001c008a00650190004b0119018100ba0207001700c1009701de01920094021f014400870101020d0214015e0045001a016b00b601bc021101a001ed02140068016801dc01cc023801fb00df0133021801c50166007d002201080154007f02060046004f000300a400ed015c004601270209000d009b018c0029012a017000f301940066014900e0016e012e018a004d016101ec008001e3010c003e011c017901a601fb01d600cf01e500b4018c017100d5001401fc010000da00e301280236016b01f1000d01110052009701da00b7016c018400f901f4007c003c01db00ef01f8010c003c015001db00950096022c0047018a008d003801ae00b801fd00af018f021d00be010b006b018e021400880202013b020301d6020a0107012a01a101740018
private def sp251_f4 : Nat := unpackTree pSplits9 kSplits9 0x4701a8020d012a00ec0015010c003e00d301b0012e00b100ed00df007100e50193018201bb00d10104004e022001e401df019a01f901b20066000600200024006e00db0058009601660069015301eb01b8005600550201000e01a0008f00d501ac016e00d301d0004b016d021500fb00c7016e0164022c00ee02170164002100cc0058013400ff022e006d00e2016100ec000f01000109001800f9010b00f1004b016e010100ca0164004d002601ca00d00207022601c1011d00ad00930114020201ab00fc001b0084010700ac01cf018f00ee013300a101d10032018500e0000c008b0191007d02380150015b0030002000f001eb007f011501be015801c3018f0061003b01d100fd00a50001000100cb018e021802270169018901e300e600ea01c60000005e01a501e30136017600a2018000cc002d0051022f014f01c701cc0098012001a400d201e300b101cc008a00ef021600b80004018601d3008500a3023200f100b300f6008901830141011400e600c001c30104014600a40062012b00fb005e013500d30058022d011d0207013801240100004702240202000e023300c100a900ed011e01dd00d400cd00ff020501bb0172022d01990181000a00c60214002d01bc00840054006f022b0164015d01b000500111015a01f7001e00d30218006500a8001d0201002e01c001420188009c
private def sp251_f6 : Nat := unpackTree pSplits9 kSplits9 0x1d2009700c4000101a300c701dc005500d3000c000d01fe00ae00a1018d009a00a3006d0232016b012d0034010400e0002e000c001000650236004c00aa018f0163021e01ef01b5003900650238013301890084004800d0008700c1009e000c013b0023020e01b2000d0129021b005a01e0018b008e0163011d013601750199000501ba00b7020901c800a300a4016900e502090039009701c90019001a0228015400d801f0014001000053003b014f022500e1020d01f7015e001c00ea01b101c001c000f501e10150003300e90097001b008800090225010900d001ef0143000b0222003c019401270202011f020902230029020800a5015c01b201ab00510191008901b601fc00b4005300470021019f01d6002d01940217019101fb011701ef006900da01c4000200b901ad01d800f101130014007801a501f501b3019f011a018e01b90109019d013701d800ee005100fd008c005400f100b301ae00de00fd004f01ff0020006901720154011d009a01c800ec00f101ce019f0019007c004b014d018b01ff010900bf019e0078011d01700138022e00fb0228005b00d30053010700920049020501230012015b020e020b000e00de01a0013100a001c90003022a003c0217020901d001a301cc010e01eb0186018b0111010f019701a900de0217011401ad00e201a101c8019b019d00eb00dc
private def sp251_f7 : Nat := unpackTree pSplits9 kSplits9 0x16e007a00d8019800ba00de0147012e0164004c007e0016019901d6019801c1014a01a1007800ef01ea007201c500c4002b01de010300e701ec01d3003e00570055004f015f00a800df00600074004f013e0119016e01e0016e0169002d0074007a0117000d017d016f003a021d01320071002a01b00055007400b80211008b01d0010101e901120070016501f100960169003101db00ca00d00093001a0204021901d90193021500cb0208008301d70129012e008c01f202040085009e00f0008f00a0015f00c201c000b5021601e0007e001b0166019800f3021b01bc001c00510096010b00e0011301dc021301c4018b00330142016601f8004f022d0234016901c201e3007e00cc007e0056012c00c3000000b5005f00d1006d015501e301c3005c0147017002190139008a003800b2010f001e021401e700fe0012021300ea01de008f015d00c00087012c00bb008c0067005c00da0211010801ad01a1008d017500350009002601e8012100ea018501bd0104007501860105008200480074018c0102016000a0000801cc0175006701d001530191000702330027023500c4012001c201a6006b0143010e00eb0059005101ee015a009a001301a30018010f01690102008c00bc01e50096022e005c00b8000a005900e2016400580078000900fd00cc004b016c000600b8007b017b00ae01e2
private def sp251_f8 : Nat := unpackTree pSplits9 kSplits9 0x1a1008701e300dc01e8021f009a01f40207006c020f00b201d100de00d8003a0158001f0029020c01a9003d022b0053017901ee014900db002201b001dc005601c4001201fb0237018c00f100c200120185002a014501d001bc00bb0130016401e60059017e014b017f005301db018e001a011c01ee0050003b005f011b01e001750126023100ed01c8014f004d01cd001801310189007200b70098018001bd00e601b201f101e3013b015d022501410157005b021b019f000700c0014e000c00cc00e1003c00290214001b0079003601be01b200280166022801fe00a9009f00b001ac001200d4008e01c7004001fe021e006200da01990121001b0173010601de020700960128014001250143017900b601c60205004f00ca01e601e90117012200000149019a0147000600bb016c020d014001e901e8014a0073004400ae0225002500c3003e01ee0052009501160021005501c2019f020f0025009b006c0004007d0112004c019901bc002a012201eb002c01c801270018005c006400dd011d01eb020200d400df0209000000b6004b00b10230019a021801db0188014e010800830002013d009401af01a7005d00560152014c0101014700bf01a00150021401bf01fe0078012701a301d2016700af01ea008c009d021a0176004d00c20176014c0076016a0215019c0162013700ef00310051
private def sp251_f9 : Nat := unpackTree pSplits9 kSplits9 0xc0002d0145006e014901280164018801a401c600130070003c00e6003d01a3017d01f401f3007a009d010e0116000d01f6013b00de007e00580127010d0123004c012200e100d60237018c01ba00a3010601d90229007c0079005a003d011200c70078017a00790061000c00e101e50101000401e100e9004301ea004c004b00ca020a00cb016e002101be01420068000a01e7021301f1014d011b010501fe001c0182022a01d9005501b3015501d00109005f014d01320190011300e20016023400ce000d008d01800072013000e801ac014001fc00070097021900bf021c016e007a0190005901c8021f0169001d004301ee005c00c201ce0002014801760203002d00a0000300c4003a00020228001e002600f501530155022d01e00016007e013e01dc015401df00cb001f000700df005700fc013600a20082010a021a019c01df00fe015f00bd01a8010d011101220044004800e400fd001b007a01cb0217009000c5021901b00099000a00fd01bc013d000f00fe005300440000013c00e3018b00e00123007a0209021901bb010d00a80036018100a4003b0011002c00a001c30093010f002501f70143004a020101be02260034012a00bd01a901c4020e00a000b50195000c00c701d3004200160063002601770171009f001500ac012c00df00b7004801ce0228014a008400dc014601b1
private def sp251_f14 : Nat := unpackTree pSplits9 kSplits9 0x610018013600000101020a010101680222002a01420044012c019b01c700e800b0008e0157006d0233021f017d0138008800eb011000350200002a00460218007b01960138023801f401c8012501740214021b017200b20117003b01a8006e01aa00d2000700730071005e022001c1007a00ba00ce002f022601600155018600ed00bb019701f3004600fc00ee003001de0198004b010200bc004601c3006c0186006c009e00f200ff008e01b500d30228004200ed018f000001f300bb013f004f023200dc0202023601aa014e01570180002c0008010c00a6012a023700a1008d011700dd01e90022016e00ab01a4020001b000f5022f005100cf009900880153003d0052014f020001800076015500110222005801cf014901f90173002a004e000400d2020b0030020c002b0093017b01df005401b7017500000190019900e201640209022100e6003d01da0003022e00b9020d00c80226005100fd01ae013201ee001e006400740175017e0236011e001700890062006e017d0169020201f200f5014602280114022700dd01b7002b01940106013a002e003f0022001c022800ef0180009400120086011a02230131011b006d019f014e01a101d0019201150192002601d0006202320041012901c601ea01b200c201ab020200aa0177016200f501ff00ae00d901da0196010401e602040130
private def sp251_f18 : Nat := unpackTree pSplits9 kSplits9 0x5f00b701880153007900a101a1000a0049014e01130006011a0086018c0160012d002e016500f70173012f0101007e020c00b1005401e5022c008a01b50155021e01bd00080125013b01ab014d009d00dc01b901ab01ea003c021d0054022701520009014700d6004000c501120199015500bd018601a3023100b500e200760049006401d300b9016a00a40033008200cb008100cd01820149017701c60150023400a601b3017701290062015f00a002080103002f0207004a00e4003f01a5019c009b01e40001009e01b0001c004a0132021801ff00fb0062017902180012005900bd00f2006001ed018a016900bf01dc007a019900d4009c013d018a01e1017002380143016c006600ae01d4010401b801bc0225015d00bc01da00720183010f016400780065013f010a00e800fc01260032011d00600169001b010200f501b601720020006900d502170023003301e2004101d2004301b301c40011002e00e90019000800a7019600b000a7010f01420122008c00ad0041009d01a2014c012d008d006901b800f4014c01df01f400520151022f003c01cb00be00140139007501a2003d01cf01ea019000b101bb006201d4019e00c301d700270133016e01ef01050205017101dd010c01c9003a02300173000901e301be0067005200480113019801be00e701b90006012a00d501b801a2008b
private def sp251_f19 : Nat := unpackTree pSplits9 kSplits9 0x91002801fc01fe0104006100b50114009701d9019102180061006d0195016001b101f400da01cf02300099009d007f02000238021f01d4015001270094020d00bd02060122019400a7022801e201e5019501cc00d5009d014d013400a90011001600730181020501b101d001cd011900a7001501c501d701350088008601850149006f00dc00e1005101a1021b00e0021d0011013201cb00290069015f00da01bc013701e8006a014b021101c801040188009500d8021000190119016700c4016e0157013701a8016a01be0041018e004d002a00ff0209003f011900af019c01070124012d0223017800df01e1008a012f01c600a500b3002a010401be01c2006c00a1022b00e1010e002e004b01f60215016a00cc020300e7001a021d015f0088007200a90170002700500070019f00f7000200dd0190017800f60206022b001b0159003f019d01ce00c9001a021000a600ff020f00ed022c00250155017300e30118007f00f900fa00c500b900ec00870074006e00cb019200bd00730113020d01d9020400a101f9015902190101020d022d018600d900c5016f01a701ba0202010a015300ed00c801780182000900cc01c900d500910132006900350065001a003400860195022f0005020d00ee012001ba00f001d0016c0180020400ca011900c4008e014b01a7001501f1004d012a00bb00b9
private def sp251_f28 : Nat := unpackTree pSplits9 kSplits9 0x52015b0018017e0051006701720029004501f200a30121017d0076003f018801b400150102010f01f1012200180147015e01cb01e20151002900c00119004900d4006b00eb001a013501b40116023701980074016b00370228012b01ee014901bc022d01b001d5016c0120004b0077007d018d01af007c0146001c005c003d0226017001a7005301c1011700bd01a401f4009f01c70067017f0186017f007a00e60000018001ee0065007e020d01d5016e0197012401c50022012301ab0125013700bd01860178015b006d01940110000e022700570201010301940190007a004c011b0215018d018302160128001801730210009301f000a9022c01b501a0000b004701d900790192019a01fe00c500e900f3020600ff00a501980086015d021a004d01110176001e01af003c0187008c01a700ad007a022401b800eb00320226015100a8019601550047016100590151013501bb002600b6013f009b01bf011c008c00660112005600ee008a0210008500480087019c00d2006f0093014300a4007f005901cd01ed00e0014301d40016015802310200007500db00610044001f022400eb000b020c008400bf01e1001600f701c70158007c0106012801db01b701d3015c006e0113000902090220012a00a900f4005a021d01b5002c013c0134022e0024016500ac013c01ac01640192002d019d
private def sp251_f56 : Nat := unpackTree pSplits9 kSplits9 0x11c00d3013d00b80087020800b3005000b20071017e0020009e015401280163013000e2016a0132018c00e7003f0000003e009a00030206021e011f01c600f801a500fd00d7000a000100e800ff000d017c00a701610003021d0218010f020101b10046023800f10230014f007c0192001b00b501e8013c01d401d102110058019f0064004d0101016f010d01e6020600cb008b00bc0127009a010a019201ec00fc016a011600660002013f012f01fd00ed010f01ca020c01540180009201580193006d01d200d700ed008500a6008a013900ff00020197003f00ba019501430129007801d90083005b0029014901d60075011900fb021f000a010c00bd017f00e5019f000a01b0015b01e400f701450090022f00dd019300120217013d01fe003301b800de01cf01c401be002e018f023300d6015b016c0046001700ae01a50028015a011e00d60174000101ea019001b6001a015601660202009e00e40070008c0211016400b10104014900e0007b002700730212015d01df0141003f003700a002130083007100fb01de001a0127016601ae00bf017a0122020f004a018901a8017700ec00d000ef012b011e01a401ee005101a2015f0120019a008e00df012c01fe0166003801b5012b01960039016b00bf018200a40113012500bd00a9003b01a2006701d000c800a000c100be01dd000b002e
private def sp251_f57 : Nat := unpackTree pSplits9 kSplits9 0x22e00ae01070142022901d3000c017f016b015900930079000000520156001d005a000a002f001000fc00c901bd007401c401100069005b01c602330202000701f5010f02130019002d018c022f014e005a010c01be00a60222004e00a5010a0194010902030085000d01c4002d01b700dd004d019301b9022900830191015101ec0059004700470139004a0115012a00750101017f00ac017b020d015c009f01070230022301a400ac014201d801d7008a01e7013b018a013601b00152009e022001a1018b021701f700ed01d5022f00a2006b00be01e00060018e00f20148000f0009004c00c901d2010700d701bd01eb00c6020600ef003a0159020201e5005600bc000f0043013e008e001f00df00aa00da0019000700e300b1014d000b01ea0024000701c2003d01300048001a015600d3021500d500bd006a00d00042015f0044014c0069021a00e2016400eb01bc00b0013000cf010f009f023200ef0074009b002900b201f501470104020f0230013d022b002501d100ac00f401a3001e01c5022b006b02300190014a01db01c800d6016b01b20204014f02070042015b004a00cc001a019b0124019f01a00007012a01b300e6002c01f8000a017c011701360012003100ff0078021201b301720143014d006d01ea01d5009101c2006600f4015f022401e400f6022700d0001c001500d5
private def sp251_f114 : Nat := unpackTree pSplits9 kSplits9 0xfc006401f600c600f0004c00010175018c013601b00177000a01620113020f021f00de00fd002600ba0087022201aa00220008000c01ce0075006101be007401ae001c022301d800950128019800b80082013001780190014000a9002b015a021d01ab02140091012b0134004e006d0159009a009f011b0094011b00c9019e00d7000d01a500b401a001f5018c000300c101cd005c019e012101ce008701d200e601e6004300b300ce02180079004800da022f017101e90002008c01b5016300e800af009300c2011c000f005400be00f300d50161002d014a0129005401790044007a01af023201360146008601a00189016100cb011a0130013f008a012400b4003000540156010c01fc01e10096001801c100700121020c004f0150022301990227009a0029018601ce00fa013a00910067008f0018007b00e601eb00d401990076010d0043020401ce0095002f0040001d003200b6015b0061011900df01c700650019015200de002a0181016b0203002a009600d70064006400b001530016000a011000e8000500b5005d00d601eb00c5017900bf005f00000160016d000c020d020a01fa01da00090233009c00810025011301f0011c017401490048009601e60233005e00a301c101a1005d0152020701c80161003c010f01440073022f0164001a019a018501b601d201c7015401b20223
private def sp251_f228 : Nat := unpackTree pSplits9 kSplits9 0xc2010e00d901d70028009e009700d2013f006700ea0160001d016b010200b001f500b501ee01840220002a001c000701fe0075013f01d101fa002400a20224014a006d019e00b40019011e00b40082023301cf010401cf01d4002f006301a500d1013d000a01ea00ef015001ad020500a50233014200e80033010100d900fa003a00090203009c01a4006701c2013e00090089017e016301e700bf012a010801de0179000d014c017400ed01c1002e010601970123013d00c101220205002601e600b0020b007d00f1021c01a50025004c00500124006401d501b401ff00a800cb016b002500500139022c00a2002901c7009701ce01c900e100d1007a00d0006f019500b50107008401030170008202120214006a023301e500fc00f500c60017006e022600d4008700ef021401cd00fd018601980062010500c100c501e8012f01020231004b0129018c01930233010e014d013600a900cc01c0005d004100f202340007012800df00c7004e00c3005b00460141010d01d0008e021001320113017701d800600234023300d20131003600760233000200da000d005001e4004a0133003d0016000b0180006a004b01ce003f0029011e00c400f001dc020900ae0144010e00ed01bc008b001701220042020100f1017f018b01c902220158009f01e401ee00e9013a002301ba0164010b0142021d
private def sp251_f229 : Nat := unpackTree pSplits9 kSplits9 0x16b01f7005b00a60149001d0112003d014800a201d1009a00ff009b014400fd00d001e6006c0091017c012f018400f101a4007a00ba014d004c0229019200ed020d0033013300fb00b2016a01e401cc00e702040187002e000f016901b800a800e501c70170003d01f0022500cd00750013015501ea009401d4021b0190012b015301c8011f01bf00d8017a01df01ad00ba014001ec01de005301a800c200a501490231016d017200a301fd012d00ca0207022a00ce000c01bf0163022d021d0012014c009e001601ca016b011b017800e2015e012400270105015d004a0206011e003e005e0158022a001d013b019e01a20139010d001d01fb008401d401ef016a02380187019a00c000080108014f007e01a0017401110228004a0213018d020b00f100d5005500f60140019f01de01c80097023200f9012f0114009c00c2002800d401e801f4020c002b01b301bd007700700105003a020e01e9016401f001ec020d018b0060005d019e000d0098014000850167022b013f00df01d400b70201009c00d2006a00a9000c01dd011b011800e7022e0044014501c701d6003b00590048015a0125017c01ad003300830011006801be0019009d022a022b022b01d0018b001101bf00ab02130075001a007101710068002c01380070000301fa00a6016b01c4001b00c10039005c00b501780213017c

-- Verified Frobenius & Dedekind step equalities (kernel-checked by `rfl`):
private theorem c5419_s1 : kronPowLoopBal8 c251_bp c251_ba 5419 sp5 14 5419 KBase 1 = c5419_f1 := by rfl
private theorem c5419_s2 : kronCompBal8 c251_bp c251_ba 5419 sp5 4 4 c5419_f1 c5419_f1 = c5419_f2 := by rfl
private theorem c5419_s3 : kronPowLoopBal8 c251_bp c251_ba 5419 sp5 14 5419 c5419_f2 1 = c5419_f3 := by rfl
private theorem c5419_s6 : kronCompBal8 c251_bp c251_ba 5419 sp5 4 4 c5419_f3 c5419_f3 = c5419_f6 := by rfl
private theorem c5419_s7 : kronPowLoopBal8 c251_bp c251_ba 5419 sp5 14 5419 c5419_f6 1 = c5419_f7 := by rfl
private theorem c5419_s14 : kronCompBal8 c251_bp c251_ba 5419 sp5 4 4 c5419_f7 c5419_f7 = c5419_f14 := by rfl
private theorem c5419_s15 : kronPowLoopBal8 c251_bp c251_ba 5419 sp5 14 5419 c5419_f14 1 = c5419_f15 := by rfl
private theorem c5419_s30 : kronCompBal8 c251_bp c251_ba 5419 sp5 4 4 c5419_f15 c5419_f15 = c5419_f30 := by rfl
private theorem c5419_s31 : kronPowLoopBal8 c251_bp c251_ba 5419 sp5 14 5419 c5419_f30 1 = c5419_f31 := by rfl
private theorem c5419_s62 : kronCompBal8 c251_bp c251_ba 5419 sp5 4 4 c5419_f31 c5419_f31 = c5419_f62 := by rfl
private theorem c5419_s124 : kronCompBal8 c251_bp c251_ba 5419 sp5 4 4 c5419_f62 c5419_f62 = c5419_f124 := by rfl
private theorem c5419_s125 : kronPowLoopBal8 c251_bp c251_ba 5419 sp5 14 5419 c5419_f124 1 = c5419_f125 := by rfl
private theorem c5419_s250 : kronCompBal8 c251_bp c251_ba 5419 sp5 4 4 c5419_f125 c5419_f125 = c5419_f250 := by rfl
private theorem c5419_s251 : kronPowLoopBal8 c251_bp c251_ba 5419 sp5 14 5419 c5419_f250 1 = KBase := by rfl

private theorem c6337_s1 : kronPowLoopBal8 c251_bp c251_ba 6337 sp5 14 6337 KBase 1 = c6337_f1 := by rfl
private theorem c6337_s2 : kronCompBal8 c251_bp c251_ba 6337 sp5 4 4 c6337_f1 c6337_f1 = c6337_f2 := by rfl
private theorem c6337_s3 : kronPowLoopBal8 c251_bp c251_ba 6337 sp5 14 6337 c6337_f2 1 = c6337_f3 := by rfl
private theorem c6337_s6 : kronCompBal8 c251_bp c251_ba 6337 sp5 4 4 c6337_f3 c6337_f3 = c6337_f6 := by rfl
private theorem c6337_s7 : kronPowLoopBal8 c251_bp c251_ba 6337 sp5 14 6337 c6337_f6 1 = c6337_f7 := by rfl
private theorem c6337_s14 : kronCompBal8 c251_bp c251_ba 6337 sp5 4 4 c6337_f7 c6337_f7 = c6337_f14 := by rfl
private theorem c6337_s15 : kronPowLoopBal8 c251_bp c251_ba 6337 sp5 14 6337 c6337_f14 1 = c6337_f15 := by rfl
private theorem c6337_s30 : kronCompBal8 c251_bp c251_ba 6337 sp5 4 4 c6337_f15 c6337_f15 = c6337_f30 := by rfl
private theorem c6337_s31 : kronPowLoopBal8 c251_bp c251_ba 6337 sp5 14 6337 c6337_f30 1 = c6337_f31 := by rfl
private theorem c6337_s62 : kronCompBal8 c251_bp c251_ba 6337 sp5 4 4 c6337_f31 c6337_f31 = c6337_f62 := by rfl
private theorem c6337_s124 : kronCompBal8 c251_bp c251_ba 6337 sp5 4 4 c6337_f62 c6337_f62 = c6337_f124 := by rfl
private theorem c6337_s125 : kronPowLoopBal8 c251_bp c251_ba 6337 sp5 14 6337 c6337_f124 1 = c6337_f125 := by rfl
private theorem c6337_s250 : kronCompBal8 c251_bp c251_ba 6337 sp5 4 4 c6337_f125 c6337_f125 = c6337_f250 := by rfl
private theorem c6337_s251 : kronPowLoopBal8 c251_bp c251_ba 6337 sp5 14 6337 c6337_f250 1 = KBase := by rfl

private theorem sp251_s1 : kronPowLoopBal8 c251_bp c251_ba 569 sp5 14 569 KBase 1 = sp251_f1 := by rfl
private theorem sp251_s2 : kronCompBal8 c251_bp c251_ba 569 sp5 4 4 sp251_f1 sp251_f1 = sp251_f2 := by rfl
private theorem sp251_s3 : kronPowLoopBal8 c251_bp c251_ba 569 sp5 14 569 sp251_f2 1 = sp251_f3 := by rfl
private theorem sp251_s4 : kronCompBal8 c251_bp c251_ba 569 sp5 4 4 sp251_f2 sp251_f2 = sp251_f4 := by rfl
private theorem sp251_s6 : kronCompBal8 c251_bp c251_ba 569 sp5 4 4 sp251_f3 sp251_f3 = sp251_f6 := by rfl
private theorem sp251_s7 : kronPowLoopBal8 c251_bp c251_ba 569 sp5 14 569 sp251_f6 1 = sp251_f7 := by rfl
private theorem sp251_s8 : kronCompBal8 c251_bp c251_ba 569 sp5 4 4 sp251_f4 sp251_f4 = sp251_f8 := by rfl
private theorem sp251_s9 : kronPowLoopBal8 c251_bp c251_ba 569 sp5 14 569 sp251_f8 1 = sp251_f9 := by rfl
private theorem sp251_s14 : kronCompBal8 c251_bp c251_ba 569 sp5 4 4 sp251_f7 sp251_f7 = sp251_f14 := by rfl
private theorem sp251_s18 : kronCompBal8 c251_bp c251_ba 569 sp5 4 4 sp251_f9 sp251_f9 = sp251_f18 := by rfl
private theorem sp251_s19 : kronPowLoopBal8 c251_bp c251_ba 569 sp5 14 569 sp251_f18 1 = sp251_f19 := by rfl
private theorem sp251_s28 : kronCompBal8 c251_bp c251_ba 569 sp5 4 4 sp251_f14 sp251_f14 = sp251_f28 := by rfl
private theorem sp251_s56 : kronCompBal8 c251_bp c251_ba 569 sp5 4 4 sp251_f28 sp251_f28 = sp251_f56 := by rfl
private theorem sp251_s57 : kronPowLoopBal8 c251_bp c251_ba 569 sp5 14 569 sp251_f56 1 = sp251_f57 := by rfl
private theorem sp251_s114 : kronCompBal8 c251_bp c251_ba 569 sp5 4 4 sp251_f57 sp251_f57 = sp251_f114 := by rfl
private theorem sp251_s228 : kronCompBal8 c251_bp c251_ba 569 sp5 4 4 sp251_f114 sp251_f114 = sp251_f228 := by rfl
private theorem sp251_s229 : kronPowLoopBal8 c251_bp c251_ba 569 sp5 14 569 sp251_f228 1 = sp251_f229 := by rfl

private theorem sp251_g2_mod : modLimbs8 569 sp5 sp251_g2 = sp251_g2 := by rfl
private theorem sp251_g2_top : sp251_g2 / fastPow KBase 2 = 1 := by rfl
private theorem sp251_o0_mod : modLimbs8 569 sp5 sp251_o0 = sp251_o0 := by rfl
private theorem sp251_o0_top : sp251_o0 / fastPow KBase 1 = 1 := by rfl
private theorem sp251_o1_mod : modLimbs8 569 sp5 sp251_o1 = sp251_o1 := by rfl
private theorem sp251_o1_top : sp251_o1 / fastPow KBase 19 = 1 := by rfl
private theorem sp251_o2_mod : modLimbs8 569 sp5 sp251_o2 = sp251_o2 := by rfl
private theorem sp251_o2_top : sp251_o2 / fastPow KBase 229 = 1 := by rfl
private theorem sp251_p01_mul : modLimbs8 569 sp5 (sp251_o0 * sp251_o1) = sp251_p01 := by rfl
private theorem sp251_p01_mod : modLimbs8 569 sp5 sp251_p01 = sp251_p01 := by rfl
private theorem sp251_p01_div : sp251_p01 / fastPow KBase 21 = 0 := by rfl
private theorem sp251_p012_mul : modLimbs8 569 sp5 (sp251_p01 * sp251_g2) = sp251_p012 := by rfl
private theorem sp251_p012_mod : modLimbs8 569 sp5 sp251_p012 = sp251_p012 := by rfl
private theorem sp251_p012_div : sp251_p012 / fastPow KBase 23 = 0 := by rfl
private theorem sp251_tot_mul : modLimbs8 569 sp5 (sp251_p012 * sp251_o2) = balTrinomKron 251 96 569 := by rfl
private theorem sp251_Q1_mod : modLimbs8 569 sp5 sp251_Q1 = sp251_Q1 := by rfl
private theorem sp251_Q1_div : sp251_Q1 / fastPow KBase 232 = 0 := by rfl
private theorem sp251_div1 : modLimbs8 569 sp5 (sp251_Q1 * sp251_o1 + KBase) = sp251_f19 := by rfl
private theorem sp251_Q2_mod : modLimbs8 569 sp5 sp251_Q2 = sp251_Q2 := by rfl
private theorem sp251_Q2_div : sp251_Q2 / fastPow KBase 22 = 0 := by rfl
private theorem sp251_div2 : modLimbs8 569 sp5 (sp251_Q2 * sp251_o2 + KBase) = sp251_f229 := by rfl

/-- **THEOREM 4.1 (`t²⁵¹ - t⁹⁶ - 1` Certified Irreducible mod `q = 5419` and over `ℤ[t]`):**
    Certifies `Chiral-753` ciphertext field `𝔽₅₄₁₉[t]/(t²⁵¹ - t⁹⁶ - 1)` is a genuine prime-degree
    finite field AND `t²⁵¹ - t⁹⁶ - 1` is monic-irreducible over `ℤ[t]` with prime degree `251`! -/
theorem crown251_irred_mod_5419 :
    IsPrimeNat 251 ∧ IsPrimeNat 5419 ∧
    fpIsIrred 5419 (pmOfPoly 5419 (balTrinomZPoly 251 96)) ∧
    (∀ A B : BeyondTorsionAndCommutativity.ZPoly,
      zPolyIsMonic A → zPolyIsMonic B → polyMul A B = balTrinomZPoly 251 96 → A = [1] ∨ B = [1]) := by
  have hp : IsPrimeNat 251 := isPrimeNat_of_tree_check (bound := 16) (by decide) (by decide) (by decide) rfl
  have hq : IsPrimeNat 5419 := isPrimeNat_of_tree_check (bound := 74) (by decide) (by decide) (by decide) rfl
  have hv : ValidBalKronParams 251 96 5419 5 := ⟨by decide, by decide, by decide, by decide, by decide⟩
  have hsp : IsSplitChain KBase8 5 sp5 := buildSplitPows_chain KBase8 5
  have hp20 : 251 < 2 ^ 20 := by decide
  have hq14 : 5419 < 2 ^ 14 := by decide
  have hkb4 : 4 ≤ 4 := by decide
  have hdeg : 251 ≤ 2 ^ (4 + 4) := by decide
  have hbp : c251_bp = fastPow KBase 251 := rfl
  have hba : c251_ba = fastPow KBase 96 := rfl
  have hf1 := balFrobValid_base_fast hv hsp hp20 hq14 hbp hba c5419_s1
  have hf2 := balFrobValid_comp_fast hv hsp hq hp20 hkb4 hdeg hbp hba hf1 hf1 c5419_s2
  have hf3 := balFrobValid_pow_q_fast hv hsp hq hp20 hq14 hbp hba hf2 c5419_s3
  have hf6 := balFrobValid_comp_fast hv hsp hq hp20 hkb4 hdeg hbp hba hf3 hf3 c5419_s6
  have hf7 := balFrobValid_pow_q_fast hv hsp hq hp20 hq14 hbp hba hf6 c5419_s7
  have hf14 := balFrobValid_comp_fast hv hsp hq hp20 hkb4 hdeg hbp hba hf7 hf7 c5419_s14
  have hf15 := balFrobValid_pow_q_fast hv hsp hq hp20 hq14 hbp hba hf14 c5419_s15
  have hf30 := balFrobValid_comp_fast hv hsp hq hp20 hkb4 hdeg hbp hba hf15 hf15 c5419_s30
  have hf31 := balFrobValid_pow_q_fast hv hsp hq hp20 hq14 hbp hba hf30 c5419_s31
  have hf62 := balFrobValid_comp_fast hv hsp hq hp20 hkb4 hdeg hbp hba hf31 hf31 c5419_s62
  have hf124 := balFrobValid_comp_fast hv hsp hq hp20 hkb4 hdeg hbp hba hf62 hf62 c5419_s124
  have hf125 := balFrobValid_pow_q_fast hv hsp hq hp20 hq14 hbp hba hf124 c5419_s125
  have hf250 := balFrobValid_comp_fast hv hsp hq hp20 hkb4 hdeg hbp hba hf125 hf125 c5419_s250
  have hf251 := balFrobValid_pow_q_fast hv hsp hq hp20 hq14 hbp hba hf250 c5419_s251
  have ⟨hirr, hint⟩ := balTrinom_irred_of_frob_cert (by decide) (by decide) (by decide) hp hq hf251 rfl
  exact ⟨hp, hq, hirr, hint⟩

/-- info: 'BalancedTrinomialPhaseTransition.crown251_irred_mod_5419' depends on axioms: [propext] -/
#guard_msgs in #print axioms crown251_irred_mod_5419

/-- **THEOREM 4.2 (`t²⁵¹ - t⁹⁶ - 1` Certified Irreducible mod `q = 6337` and over `ℤ[t]`):**
    Certifies `Chiral-1004/1255` and `Chiral-ZF-753/1004/1255` ciphertext field
    `𝔽₆₃₃₇[t]/(t²⁵¹ - t⁹⁶ - 1)` is a genuine prime-degree finite field! -/
theorem crown251_irred_mod_6337 :
    IsPrimeNat 251 ∧ IsPrimeNat 6337 ∧
    fpIsIrred 6337 (pmOfPoly 6337 (balTrinomZPoly 251 96)) ∧
    (∀ A B : BeyondTorsionAndCommutativity.ZPoly,
      zPolyIsMonic A → zPolyIsMonic B → polyMul A B = balTrinomZPoly 251 96 → A = [1] ∨ B = [1]) := by
  have hp : IsPrimeNat 251 := isPrimeNat_of_tree_check (bound := 16) (by decide) (by decide) (by decide) rfl
  have hq : IsPrimeNat 6337 := isPrimeNat_of_tree_check (bound := 80) (by decide) (by decide) (by decide) rfl
  have hv : ValidBalKronParams 251 96 6337 5 := ⟨by decide, by decide, by decide, by decide, by decide⟩
  have hsp : IsSplitChain KBase8 5 sp5 := buildSplitPows_chain KBase8 5
  have hp20 : 251 < 2 ^ 20 := by decide
  have hq14 : 6337 < 2 ^ 14 := by decide
  have hkb4 : 4 ≤ 4 := by decide
  have hdeg : 251 ≤ 2 ^ (4 + 4) := by decide
  have hbp : c251_bp = fastPow KBase 251 := rfl
  have hba : c251_ba = fastPow KBase 96 := rfl
  have hf1 := balFrobValid_base_fast hv hsp hp20 hq14 hbp hba c6337_s1
  have hf2 := balFrobValid_comp_fast hv hsp hq hp20 hkb4 hdeg hbp hba hf1 hf1 c6337_s2
  have hf3 := balFrobValid_pow_q_fast hv hsp hq hp20 hq14 hbp hba hf2 c6337_s3
  have hf6 := balFrobValid_comp_fast hv hsp hq hp20 hkb4 hdeg hbp hba hf3 hf3 c6337_s6
  have hf7 := balFrobValid_pow_q_fast hv hsp hq hp20 hq14 hbp hba hf6 c6337_s7
  have hf14 := balFrobValid_comp_fast hv hsp hq hp20 hkb4 hdeg hbp hba hf7 hf7 c6337_s14
  have hf15 := balFrobValid_pow_q_fast hv hsp hq hp20 hq14 hbp hba hf14 c6337_s15
  have hf30 := balFrobValid_comp_fast hv hsp hq hp20 hkb4 hdeg hbp hba hf15 hf15 c6337_s30
  have hf31 := balFrobValid_pow_q_fast hv hsp hq hp20 hq14 hbp hba hf30 c6337_s31
  have hf62 := balFrobValid_comp_fast hv hsp hq hp20 hkb4 hdeg hbp hba hf31 hf31 c6337_s62
  have hf124 := balFrobValid_comp_fast hv hsp hq hp20 hkb4 hdeg hbp hba hf62 hf62 c6337_s124
  have hf125 := balFrobValid_pow_q_fast hv hsp hq hp20 hq14 hbp hba hf124 c6337_s125
  have hf250 := balFrobValid_comp_fast hv hsp hq hp20 hkb4 hdeg hbp hba hf125 hf125 c6337_s250
  have hf251 := balFrobValid_pow_q_fast hv hsp hq hp20 hq14 hbp hba hf250 c6337_s251
  have ⟨hirr, hint⟩ := balTrinom_irred_of_frob_cert (by decide) (by decide) (by decide) hp hq hf251 rfl
  exact ⟨hp, hq, hirr, hint⟩

/-- info: 'BalancedTrinomialPhaseTransition.crown251_irred_mod_6337' depends on axioms: [propext] -/
#guard_msgs in #print axioms crown251_irred_mod_6337

/-- **THEOREM 4.3 (`t²⁵¹ - t⁹⁶ - 1` Full Dedekind `S₂₅₁` Galois Rigidity Certificate):**
    Formally certifies ALL integer-polynomial, finite-field Dedekind factorization (`q = 6337` inert,
    `ℓ = 569` square-free split `[deg 2, deg 1, deg 19, deg 229]`), pairwise distinctness,
    genuine square-freeness, and `S₂₅₁` permutation-group closure hypotheses for the Crown-Jewel
    ring `t²⁵¹ - t⁹⁶ - 1` (ruling out subfield towers, cyclotomic structure, and non-trivial automorphisms
    via Dedekind's theorem + Galois theory)! -/
theorem crown251_dedekind_Sp_cert :
    DedekindOddSplitCertificate 251 (balTrinomZPoly 251 96) 6337 569
      (kronToPM 569 3 sp251_g2)
      [kronToPM 569 2 sp251_o0, kronToPM 569 20 sp251_o1, kronToPM 569 230 sp251_o2] := by
  have ⟨hp, hq, hirr_q, _⟩ := crown251_irred_mod_6337
  have hell : IsPrimeNat 569 := isPrimeNat_of_tree_check (bound := 24) (by decide) (by decide) (by decide) rfl
  have hr19 : IsPrimeNat 19 := isPrimeNat_of_tree_check (bound := 5) (by decide) (by decide) (by decide) rfl
  have hr229 : IsPrimeNat 229 := isPrimeNat_of_tree_check (bound := 16) (by decide) (by decide) (by decide) rfl
  have hsp : IsSplitChain KBase8 5 sp5 := buildSplitPows_chain KBase8 5
  have hksp : IsSplitChain KBase 9 kSplits9 := buildSplitPows_chain KBase 9
  have hv : ValidBalKronParams 251 96 569 5 := ⟨by decide, by decide, by decide, by decide, by decide⟩
  -- Monicity & exact degrees of the 4 factors:
  have ⟨hg2_bd, hg2_mon, hg2_deg⟩ := kron_monic_deg_of_div_one_b (by decide) (by decide) (by decide) (by decide) hsp sp251_g2_mod sp251_g2_top
  have ⟨ho0_bd, ho0_mon, ho0_deg⟩ := kron_monic_deg_of_div_one_b (by decide) (by decide) (by decide) (by decide) hsp sp251_o0_mod sp251_o0_top
  have ⟨ho1_bd, ho1_mon, ho1_deg⟩ := kron_monic_deg_of_div_one_b (by decide) (by decide) (by decide) (by decide) hsp sp251_o1_mod sp251_o1_top
  have ⟨ho2_bd, ho2_mon, ho2_deg⟩ := kron_monic_deg_of_div_one_b (by decide) (by decide) (by decide) (by decide) hsp sp251_o2_mod sp251_o2_top
  -- Product chain `((o0 * o1) * g2) * o2 = balTrinomPM 251 96 569`:
  have ⟨_, hp01_pm22⟩ := kronMulPlain_sound_b (by decide) (by decide) hsp ho0_bd ho1_bd (by decide) (by decide) sp251_p01_mul
  have hp01_bd : LimbsBounded 569 21 sp251_p01 := kron_bounded_of_div_zero_b (by decide) (by decide) (by decide) (by decide) hsp sp251_p01_mod sp251_p01_div
  have hp01_pm : kronToPM 569 21 sp251_p01 = pmMul 569 (kronToPM 569 2 sp251_o0) (kronToPM 569 20 sp251_o1) := by
    rw [← kronToPM_enlarge (by decide : 21 ≤ 22) hp01_bd.1]; exact hp01_pm22
  have ⟨_, hp012_pm24⟩ := kronMulPlain_sound_b (by decide) (by decide) hsp hp01_bd hg2_bd (by decide) (by decide) sp251_p012_mul
  have hp012_bd : LimbsBounded 569 23 sp251_p012 := kron_bounded_of_div_zero_b (by decide) (by decide) (by decide) (by decide) hsp sp251_p012_mod sp251_p012_div
  have hp012_pm : kronToPM 569 23 sp251_p012 = pmMul 569 (kronToPM 569 21 sp251_p01) (kronToPM 569 3 sp251_g2) := by
    rw [← kronToPM_enlarge (by decide : 23 ≤ 24) hp012_bd.1]; exact hp012_pm24
  have ⟨_, htot_pm253⟩ := kronMulPlain_sound_b (by decide) (by decide) hsp hp012_bd ho2_bd (by decide) (by decide) sp251_tot_mul
  have ⟨htk_lt, htk_pm⟩ := kronToPM_balTrinomKron (p := 251) (a := 96) (ell := 569)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have hprod : pmMul 569 (pmMul 569 (pmMul 569 (kronToPM 569 2 sp251_o0) (kronToPM 569 20 sp251_o1)) (kronToPM 569 3 sp251_g2))
      (kronToPM 569 230 sp251_o2) = balTrinomPM 251 96 569 := by
    rw [← hp01_pm, ← hp012_pm, ← htot_pm253, kronToPM_enlarge (by decide : 252 ≤ 253) htk_lt, htk_pm]
  -- Divisibility of g2, o1, o2 into balTrinomPM 251 96 569:
  have hg2_dvd : pmDvd 569 (kronToPM 569 3 sp251_g2) (balTrinomPM 251 96 569) :=
    pmDvd_of_mul_eq_b (by decide) hg2_mon (by rw [hg2_deg]; decide) (by
      rw [← hprod, pmMul_comm 569 (pmMul 569 _ _) (kronToPM 569 3 sp251_g2), pmMul_assoc])
  have ho1_dvd : pmDvd 569 (kronToPM 569 20 sp251_o1) (balTrinomPM 251 96 569) :=
    pmDvd_of_mul_eq_b (by decide) ho1_mon (by rw [ho1_deg]; decide) (by
      rw [← hprod, pmMul_comm 569 (kronToPM 569 2 sp251_o0) (kronToPM 569 20 sp251_o1),
          pmMul_assoc, pmMul_assoc])
  have ho2_dvd : pmDvd 569 (kronToPM 569 230 sp251_o2) (balTrinomPM 251 96 569) :=
    pmDvd_of_mul_eq_b (by decide) ho2_mon (by rw [ho2_deg]; decide) (by
      rw [← hprod, pmMul_comm])
  -- Unique root r0 = 194 of balTrinomPM 251 96 569 mod 569 + non-vanishing of g2, o1, o2 at 194:
  have hOther : ∀ x : Nat, x < 569 → x ≠ 194 → pmEvalNat 569 (balTrinomPM 251 96 569) x ≠ 0 :=
    fun x hx hne => checkBalTrinomRootsExcept_sound (p := 251) (a := 96) (q := 569) (root := 194)
      (fuel := 11) (lo := 0) (len := 569) (by decide) (by decide) (by decide) rfl x (Nat.zero_le x) hx hne
  have hg2_at194 : pmEvalNat 569 (kronToPM 569 3 sp251_g2) 194 ≠ 0 :=
    kronEvalTree_ne_zero_b (by decide) hksp (by decide) hg2_bd.1 (by decide)
  have ho1_at194 : pmEvalNat 569 (kronToPM 569 20 sp251_o1) 194 ≠ 0 :=
    kronEvalTree_ne_zero_b (by decide) hksp (by decide) ho1_bd.1 (by decide)
  have ho2_at194 : pmEvalNat 569 (kronToPM 569 230 sp251_o2) 194 ≠ 0 :=
    kronEvalTree_ne_zero_b (by decide) hksp (by decide) ho2_bd.1 (by decide)
  have hg2_noRoot := no_root_of_dvd_except_b (by decide) hg2_mon (by rw [hg2_deg]; decide) hg2_dvd hOther hg2_at194
  have ho1_noRoot := no_root_of_dvd_except_b (by decide) ho1_mon (by rw [ho1_deg]; decide) ho1_dvd hOther ho1_at194
  have ho2_noRoot := no_root_of_dvd_except_b (by decide) ho2_mon (by rw [ho2_deg]; decide) ho2_dvd hOther ho2_at194
  -- Irreducibility of g2 (deg 2) and o0 (deg 1):
  have hg2_irred : fpIsIrred 569 (kronToPM 569 3 sp251_g2) := fpIsIrred_deg2_of_no_root hell hg2_mon hg2_deg hg2_noRoot
  have ho0_irred : fpIsIrred 569 (kronToPM 569 2 sp251_o0) := fpIsIrred_deg1 hell ho0_mon ho0_deg
  -- Frobenius chain mod 569 reaching e = 19 and e = 229:
  have hp20 : 251 < 2 ^ 20 := by decide
  have hell14 : 569 < 2 ^ 14 := by decide
  have hkb4 : 4 ≤ 4 := by decide
  have hdeg : 251 ≤ 2 ^ (4 + 4) := by decide
  have hbp : c251_bp = fastPow KBase 251 := rfl
  have hba : c251_ba = fastPow KBase 96 := rfl
  have hf1 := balFrobValid_base_fast hv hsp hp20 hell14 hbp hba sp251_s1
  have hf2 := balFrobValid_comp_fast hv hsp hell hp20 hkb4 hdeg hbp hba hf1 hf1 sp251_s2
  have hf3 := balFrobValid_pow_q_fast hv hsp hell hp20 hell14 hbp hba hf2 sp251_s3
  have hf4 := balFrobValid_comp_fast hv hsp hell hp20 hkb4 hdeg hbp hba hf2 hf2 sp251_s4
  have hf6 := balFrobValid_comp_fast hv hsp hell hp20 hkb4 hdeg hbp hba hf3 hf3 sp251_s6
  have hf7 := balFrobValid_pow_q_fast hv hsp hell hp20 hell14 hbp hba hf6 sp251_s7
  have hf8 := balFrobValid_comp_fast hv hsp hell hp20 hkb4 hdeg hbp hba hf4 hf4 sp251_s8
  have hf9 := balFrobValid_pow_q_fast hv hsp hell hp20 hell14 hbp hba hf8 sp251_s9
  have hf14 := balFrobValid_comp_fast hv hsp hell hp20 hkb4 hdeg hbp hba hf7 hf7 sp251_s14
  have hf18 := balFrobValid_comp_fast hv hsp hell hp20 hkb4 hdeg hbp hba hf9 hf9 sp251_s18
  have hf19 := balFrobValid_pow_q_fast hv hsp hell hp20 hell14 hbp hba hf18 sp251_s19
  have hf28 := balFrobValid_comp_fast hv hsp hell hp20 hkb4 hdeg hbp hba hf14 hf14 sp251_s28
  have hf56 := balFrobValid_comp_fast hv hsp hell hp20 hkb4 hdeg hbp hba hf28 hf28 sp251_s56
  have hf57 := balFrobValid_pow_q_fast hv hsp hell hp20 hell14 hbp hba hf56 sp251_s57
  have hf114 := balFrobValid_comp_fast hv hsp hell hp20 hkb4 hdeg hbp hba hf57 hf57 sp251_s114
  have hf228 := balFrobValid_comp_fast hv hsp hell hp20 hkb4 hdeg hbp hba hf114 hf114 sp251_s228
  have hf229 := balFrobValid_pow_q_fast hv hsp hell hp20 hell14 hbp hba hf228 sp251_s229
  -- Quotients certifying o1 | (f19 - t) and o2 | (f229 - t):
  have hQ1_bd : LimbsBounded 569 232 sp251_Q1 := kron_bounded_of_div_zero_b (by decide) (by decide) (by decide) (by decide) hsp sp251_Q1_mod sp251_Q1_div
  have hdiv1 := kronAddKBase_mul_sound_b (p := 251) (by decide) (by decide) hsp hQ1_bd ho1_bd (by decide) (by decide) (by decide) (by decide) hf19.1.1 sp251_div1
  have ho1_irred : fpIsIrred 569 (kronToPM 569 20 sp251_o1) :=
    fpIsIrred_factor_of_balTrinom_frob (by decide) (by decide) hell hr19 ho1_mon ho1_deg ho1_dvd ho1_noRoot hf19 hdiv1
  have hQ2_bd : LimbsBounded 569 22 sp251_Q2 := kron_bounded_of_div_zero_b (by decide) (by decide) (by decide) (by decide) hsp sp251_Q2_mod sp251_Q2_div
  have hdiv2 := kronAddKBase_mul_sound_b (p := 251) (by decide) (by decide) hsp hQ2_bd ho2_bd (by decide) (by decide) (by decide) (by decide) hf229.1.1 sp251_div2
  have ho2_irred : fpIsIrred 569 (kronToPM 569 230 sp251_o2) :=
    fpIsIrred_factor_of_balTrinom_frob (by decide) (by decide) hell hr229 ho2_mon ho2_deg ho2_dvd ho2_noRoot hf229 hdiv2
  exact build_bal_four_factor_dedekind_cert (by decide) (by decide) hp (by decide) hq hell hirr_q hprod
    hg2_irred hg2_deg ho0_irred (by rw [ho0_deg]) ho1_irred (by rw [ho1_deg]) ho2_irred (by rw [ho2_deg])
    (by rw [ho0_deg, ho1_deg, ho2_deg])
    (by rw [hg2_deg, ho0_deg]; decide) (by rw [hg2_deg, ho1_deg]; decide) (by rw [hg2_deg, ho2_deg]; decide)
    (by rw [ho0_deg, ho1_deg]; decide) (by rw [ho0_deg, ho2_deg]; decide) (by rw [ho1_deg, ho2_deg]; decide)

/-- info: 'BalancedTrinomialPhaseTransition.crown251_dedekind_Sp_cert' depends on axioms: [propext] -/
#guard_msgs in #print axioms crown251_dedekind_Sp_cert

/-- **THEOREM 4.4 (Unified Post-Cyclotomic Certification for `t²⁵¹ - t⁹⁶ - 1`):**
    Bundles all four pillars in a single zero-Mathlib, `[propext]`-only Lean 4 theorem:
    1. **Number-Theoretic / Galois Rigidity Pillar:** Inert fields at both `q = 5419` and `q = 6337`,
       and full square-free Dedekind `S₂₅₁` certificate at `ℓ = 569`,
    2. **Analytic/Geometric Pillar:** Root annulus `995/1000 < |λ| < 1004/1000` and unconditional
       codifferent floor `|λ · F'_{251,96}(λ)| ≥ 96` over every totally ordered `OrderedSqRing K`,
    3. **Algebraic/Convolution Pillar:** Exact length-`512` integer negacyclic convolution + `balFold`
       equivalence for `t²⁵¹ - t⁹⁶ - 1`,
    4. **Cryptographic Zero-Failure Pillar:** Zero-inversion `Chiral-ZF-753/1004/1255` deterministic
       `Compress₁` decryption correctness at `q = 6337`. -/
theorem chiral_crown251_complete_certified :
    (IsPrimeNat 251 ∧ IsPrimeNat 5419 ∧ fpIsIrred 5419 (pmOfPoly 5419 (balTrinomZPoly 251 96))) ∧
    (IsPrimeNat 6337 ∧ fpIsIrred 6337 (pmOfPoly 6337 (balTrinomZPoly 251 96))) ∧
    DedekindOddSplitCertificate 251 (balTrinomZPoly 251 96) 6337 569
      (kronToPM 569 3 sp251_g2)
      [kronToPM 569 2 sp251_o0, kronToPM 569 20 sp251_o1, kronToPM 569 230 sp251_o2] ∧
    (∀ {K : Type} (R : OrderedSqRing K), ¬ R.P (R.neg R.one) → (∀ x : K, R.P x ∨ R.P (R.neg x)) →
      ∀ lam : K × K, cPowR R lam 251 = R.cAdd (cPowR R lam 96) R.cOne →
        (¬ R.P (R.sub (rNat R (995 * 995)) (R.mul (rNat R (1000 * 1000)) (R.cNorm lam)))) ∧
        (¬ R.P (R.sub (R.mul (rNat R (1000 * 1000)) (R.cNorm lam)) (rNat R (1004 * 1004)))) ∧
        R.P (R.sub (R.cNorm (trinomLamDeriv R 251 96 lam)) (rNat R (96 * 96)))) ∧
    (∀ (u v : Nat → Int), (∀ i, 251 ≤ i → u i = 0) → (∀ j, 251 ≤ j → v j = 0) →
      ∀ k, k < 251 → balFold 251 96 (fun m => if m < 512 then negacyclicConv 512 u v m else 0) k = balMul 251 96 u v k) ∧
    (∀ A s e r e1 e2 m,
      (∀ i, i < 3 → l1Norm 251 (s i) ≤ 87) → (∀ i, i < 3 → l1Norm 251 (r i) ≤ 87) →
      (∀ i, i < 3 → IsSmall 251 (e i)) → (∀ i, i < 3 → IsSmall 251 (e1 i)) →
      IsSmall 251 e2 → (∀ t, t < 251 → m t = 0 ∨ m t = 1) →
      ∀ t, t < 251 → zfDecrypt 251 96 6337 3 s (zfEncrypt 251 96 6337 3 A (zfKeyGen 251 96 6337 3 A s e) r e1 e2 m) t = m t) ∧
    (∀ A s e r e1 e2 m,
      (∀ i, i < 4 → l1Norm 251 (s i) ≤ 65) → (∀ i, i < 4 → l1Norm 251 (r i) ≤ 65) →
      (∀ i, i < 4 → IsSmall 251 (e i)) → (∀ i, i < 4 → IsSmall 251 (e1 i)) →
      IsSmall 251 e2 → (∀ t, t < 251 → m t = 0 ∨ m t = 1) →
      ∀ t, t < 251 → zfDecrypt 251 96 6337 4 s (zfEncrypt 251 96 6337 4 A (zfKeyGen 251 96 6337 4 A s e) r e1 e2 m) t = m t) ∧
    (∀ A s e r e1 e2 m,
      (∀ i, i < 5 → l1Norm 251 (s i) ≤ 52) → (∀ i, i < 5 → l1Norm 251 (r i) ≤ 52) →
      (∀ i, i < 5 → IsSmall 251 (e i)) → (∀ i, i < 5 → IsSmall 251 (e1 i)) →
      IsSmall 251 e2 → (∀ t, t < 251 → m t = 0 ∨ m t = 1) →
      ∀ t, t < 251 → zfDecrypt 251 96 6337 5 s (zfEncrypt 251 96 6337 5 A (zfKeyGen 251 96 6337 5 A s e) r e1 e2 m) t = m t) :=
  ⟨⟨crown251_irred_mod_5419.1, crown251_irred_mod_5419.2.1, crown251_irred_mod_5419.2.2.1⟩,
   ⟨crown251_irred_mod_6337.2.1, crown251_irred_mod_6337.2.2.1⟩,
   crown251_dedekind_Sp_cert,
   fun R hNeg1 hTotal lam hRoot => crown251_root_annulus_and_codifferent_bounds R hNeg1 hTotal lam hRoot,
   fun _ _ hu0 hv0 => crown251_ntt512_fold_exact hu0 hv0,
   fun A s e r e1 e2 m hs hr he he1 he2 hm => chiral_zf_753_zero_failure A s e r e1 e2 m hs hr he he1 he2 hm,
   fun A s e r e1 e2 m hs hr he he1 he2 hm => chiral_zf_1004_zero_failure A s e r e1 e2 m hs hr he he1 he2 hm,
   fun A s e r e1 e2 m hs hr he he1 he2 hm => chiral_zf_1255_zero_failure A s e r e1 e2 m hs hr he he1 he2 hm⟩

/-- info: 'BalancedTrinomialPhaseTransition.chiral_crown251_complete_certified' depends on axioms: [propext] -/
#guard_msgs in #print axioms chiral_crown251_complete_certified


end BalancedTrinomialPhaseTransition

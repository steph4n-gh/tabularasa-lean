import Discovered.TernaryAustin

/-!
# TabulaRasa v3 — The Fermat–Mersenne Magma Spectrum Theorem

100% standalone, **zero-Mathlib, zero-`sorry`, zero-`native_decide`, zero-`Classical.choice`,
zero-`Quot.sound`, zero-`Lean.ofReduceBool`, zero-`maxHeartbeats`** Lean 4 formalization of our
Cycle-3 discovery: a uniform 1-parameter family of 3-variable magma single axioms

$$E_{2m}(\operatorname{op}) \quad:\equiv\quad \forall x\,y\,z,\quad \operatorname{op} x \big(\operatorname{iterL} \operatorname{op} y\,(2m)\,(\operatorname{op} z\,(\operatorname{op} y\,x))\big) = z$$

($2m + 3$ binary operations, $3$ variables) whose finite spectra sweep **all Fermat primes**
$F_n = 2^{2^n} + 1$ and **squares of all Mersenne primes** $M_{4q+1} = 2^{4q+1} - 1$:

## Part I — Universal Algebra of $E_{2m}$ (ZERO axioms, ALL $m \ge 0$, finite or infinite)

1. **Structural Laws (`E2m_idem`, `E2m_lkr`, `E2m_swap_cancel`, `E2m_flex1`, `E2m_flex2`,
   `E2m_quasigroup`, `E2m_vanishX`):**
   Every model of $E_{2m}$ on **any** type `α` is an idempotent flexible quasigroup satisfying
   the variable-elimination law `(x * y) * (z * x) = y * (z * y)`.
2. **Abelian-Gaussian Representation & Master Characteristic Equation (`E2m_abelian_and_gaussian`,
   `E2m_medial_and_distributive`):**
   Via a Reidemeister loop-isotopy + anti-automorphism commutativity proof, fixing any basepoint
   `e0 : α`, the isotopic operation `add x y := op (A⁻¹ x) (B⁻¹ y)` is an **Abelian group** with
   commuting automorphisms `A x = op x e0`, `B x = op e0 x`, `op x y = add (A x) (B y)`,
   a **Gaussian endomorphism** `J x := add (B (B x)) (B (B x))` satisfying `J (J x) = neg x`,
   unconditional **mediality, left-distributivity, and right-distributivity**, and the
   **Master Characteristic Equation**:
   $$2^{m+1} \bullet x = J^m(x).$$
3. **Four-Way Number-Theoretic Splitting:**
   - `m = 0` (`E0_trivial`): singleton collapse (`∀ x y, x = y`).
   - Odd `m = 2r + 1` (`E2m_odd_fermat_char`): characteristic divides $2^{2m+2} + 1$ AND
     `op x y = (a • x) + (b • y)` is uniquely determined by integer multiples (`Fermat tower`:
     $m = 2^{n-1} - 1$ gives $F_n = 2^{2^n} + 1$).
   - `m = 4q + 2` (`E2m_4q2_char`): characteristic divides $2^{4q+3} + 1$ with $J^2 = -\mathrm{id}$
     ($q = 0 \implies 9$).
   - `m = 4q` (`E2m_mersenne_char`): characteristic divides $M_{4q+1} = 2^{4q+1} - 1$ with
     $J^2 = -\mathrm{id}$ (`Mersenne tower`).

## Part II — General Infinite-Tower Exact Spectrum & Categoricity Theorems (`[propext]` only)

Constructive zero-Mathlib trial-division primality, Bézout modular inverse, Fermat's Little
Theorem, Euler's criterion for primes $p \equiv 3 \pmod 4$, and a unified coset-quotient engine:

- `E_odd_prime_exact_finite_spectrum`: For **every** odd $m = 2r + 1$ such that
  $p = 2^{2m+2} + 1$ is prime, `Fin n` ($n \ge 1$) admits a model of $E_{2m}$ iff $n = p^k$.
- `E_odd_prime_categorical`: Every finite model of $E_{2m}$ ($n \ge 1$, $p = 2^{2m+2} + 1$ prime)
  is **unique up to magma isomorphism** at each prime power $p^k$ (`MagmaIso`).
- `E_mersenne_prime_exact_finite_spectrum`: For **every** $q \ge 1$ such that the Mersenne number
  $p = 2^{4q+1} - 1$ is prime, `Fin n` ($n \ge 1$) admits a model of $E_{8q}$ iff $n = (p^2)^k$.

## Part III — Concrete Flagship Instantiations (`[propext]` only, ZERO `maxHeartbeats`)

- `E2_exact_finite_spectrum` & `E2_categorical`: **5 ops** (`gap17_1`), exact spectrum $\{17^k\}$,
  categorical — completely resolving the Cycle-2 open problem unconditionally without assuming mediality.
- `E4_exact_finite_spectrum`: **7 ops**, exact spectrum $\{9^k\}$.
- `E6_exact_finite_spectrum` & `E6_categorical`: **9 ops**, exact spectrum $\{257^k\}$, categorical.
- `E8_exact_finite_spectrum`: **11 ops**, exact spectrum $\{961^k\}$ ($31^2$).
- `E14_exact_finite_spectrum` & `E14_categorical`: **17 ops**, exact spectrum $\{65537^k\}$, categorical.
- `E24_exact_finite_spectrum`: **27 ops**, exact spectrum $\{67{,}092{,}481^k\}$ ($8191^2$).
- `E32_exact_finite_spectrum`: **35 ops**, exact spectrum $\{17{,}179{,}607{,}041^k\}$ ($131071^2$).
-/

namespace TabulaRasa.Discovered.FermatMersenneSpectrum

open TabulaRasa.Discovered.TernaryAustin

/-! ### Core Definitions -/

/-- Left-iterated multiplication: `iterL op y n z = y * (y * ... (y * z)...)` (`n` times). -/
def iterL {α : Type} (op : α → α → α) (y : α) : Nat → α → α
  | 0, z     => z
  | n + 1, z => op y (iterL op y n z)

/-- Function iteration: `iter f n x = f^n(x)`. -/
def iter {α : Type} (f : α → α) : Nat → α → α
  | 0, x     => x
  | n + 1, x => f (iter f n x)

/-- Repeated addition in an additive magma `(α, add, e0)`. -/
def addN {α : Type} (add : α → α → α) (e0 : α) : Nat → α → α
  | 0, _     => e0
  | n + 1, x => add x (addN add e0 n x)

/-- The `m`-th Fermat–Mersenne magma single axiom `E_{2m}` (`2m + 3` ops, 3 variables):
    `x * L_y^{2m}(z * (y * x)) = z`. -/
def SatisfiesE2m {α : Type} (m : Nat) (op : α → α → α) : Prop :=
  ∀ x y z : α, op x (iterL op y (2 * m) (op z (op y x))) = z

/-- Constructive primality specification (zero Mathlib): `p ≥ 2` has no divisor `2 ≤ d ≤ √p`. -/
def IsPrimeSpec (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d : Nat, 2 ≤ d → d * d ≤ p → p % d ≠ 0

/-- Explicit magma isomorphism `(α, op1) ≃ (β, op2)`. -/
def MagmaIso {α β : Type} (op1 : α → α → α) (op2 : β → β → β) : Prop :=
  ∃ (f : α → β) (g : β → α),
    (∀ y : β, f (g y) = y) ∧
    (∀ x : α, g (f x) = x) ∧
    (∀ x y : α, f (op1 x y) = op2 (f x) (f y))

/-! ### Part I — Universal Algebra of `E_{2m}` (ZERO axioms, ALL `m : Nat`) -/

private theorem iterL_add {α : Type} (op : α → α → α) (y : α) (a b : Nat) (z : α) :
    iterL op y (a + b) z = iterL op y a (iterL op y b z) := by
  induction a with
  | zero => rw [Nat.zero_add]; rfl
  | succ n ih =>
    rw [Nat.succ_add]
    exact congrArg (op y) ih

private theorem iterL_succ_right {α : Type} (op : α → α → α) (y : α) (n : Nat) (z : α) :
    iterL op y (n + 1) z = iterL op y n (op y z) := by
  induction n with
  | zero => rfl
  | succ k ih => exact congrArg (op y) ih

private theorem iter_add {α : Type} (f : α → α) (a b : Nat) (x : α) :
    iter f (a + b) x = iter f a (iter f b x) := by
  induction a with
  | zero => rw [Nat.zero_add]; rfl
  | succ n ih =>
    rw [Nat.succ_add]
    exact congrArg f ih

private theorem iter_succ_right {α : Type} (f : α → α) (n : Nat) (x : α) :
    iter f (n + 1) x = iter f n (f x) := by
  induction n with
  | zero => rfl
  | succ k ih => exact congrArg f ih

private theorem iterL_eq_iter {α : Type} (op : α → α → α) (y : α) (n : Nat) (z : α) :
    iterL op y n z = iter (op y) n z := by
  induction n with
  | zero => rfl
  | succ k ih => exact congrArg (op y) ih

private theorem nat_even_or_odd (m : Nat) : (∃ q, m = 2 * q) ∨ (∃ q, m = 2 * q + 1) := by
  induction m with
  | zero => exact Or.inl ⟨0, rfl⟩
  | succ n ih =>
    cases ih with
    | inl h =>
      obtain ⟨q, hq⟩ := h
      exact Or.inr ⟨q, congrArg Nat.succ hq⟩
    | inr h =>
      obtain ⟨q, hq⟩ := h
      refine Or.inl ⟨q + 1, ?_⟩
      rw [hq, Nat.mul_succ]

private theorem natMulAssoc (a b c : Nat) : a * b * c = a * (b * c) := by
  induction c with
  | zero => rfl
  | succ k ih => rw [Nat.mul_succ (a * b) k, Nat.mul_succ b k, Nat.mul_add, ih]

private theorem natPowAdd (a b c : Nat) : a ^ (b + c) = a ^ b * a ^ c := by
  induction c with
  | zero => rw [Nat.add_zero, Nat.pow_zero, Nat.mul_one]
  | succ k ih => rw [Nat.add_succ, Nat.pow_succ, Nat.pow_succ, ih, natMulAssoc]

private theorem natSubAddCancel : ∀ {a b : Nat}, b ≤ a → a - b + b = a := by
  intro a b h
  induction b generalizing a with
  | zero => exact Nat.add_zero (a - 0)
  | succ k ih =>
    cases a with
    | zero => cases h
    | succ m =>
      rw [Nat.succ_sub_succ, Nat.add_succ]
      exact congrArg Nat.succ (ih (Nat.le_of_succ_le_succ h))

/-- Constructive parity predicate (zero axioms, avoids `%`). -/
def natIsEven : Nat → Bool
  | 0 => true
  | 1 => false
  | n + 2 => natIsEven n

private theorem natIsEven_double (q : Nat) : natIsEven (2 * q) = true := by
  induction q with
  | zero => rfl
  | succ k ih =>
    rw [Nat.mul_succ]
    exact ih

private theorem natIsEven_double_succ (q : Nat) : natIsEven (2 * q + 1) = false := by
  induction q with
  | zero => rfl
  | succ k ih =>
    rw [Nat.mul_succ, Nat.add_assoc (2 * k) 2 1, Nat.add_comm 2 1, ← Nat.add_assoc (2 * k) 1 2]
    exact ih

private theorem iterL_period4 {α : Type} (op : α → α → α) (x : α)
    (h4 : iterL op x 4 x = x) (r q : Nat) :
    iterL op x (r + 4 * q) x = iterL op x r x := by
  induction q with
  | zero => rw [Nat.mul_zero, Nat.add_zero]
  | succ n ih =>
    rw [Nat.mul_succ, ← Nat.add_assoc, iterL_add, h4]
    exact ih

/-- Every model of `E_{2m}` (for ANY `m : Nat`) is idempotent: `op x x = x` (ZERO axioms). -/
theorem E2m_idem (α : Type) (m : Nat) (op : α → α → α) (ax : SatisfiesE2m m op) :
    ∀ x : α, op x x = x := by
  intro x
  let k := 2 * m
  let u := op x (op x x)
  have h1 : iterL op x (k + 1) u = x := ax x x x
  have hA : op u (op x x) = x := by
    have h := ax u x x
    have hstep : iterL op x k (op x (op x u)) = op x x := by
      have heq : iterL op x k (op x (op x u)) = op x (iterL op x (k + 1) u) := by
        calc iterL op x k (op x (op x u))
            = iterL op x k (iterL op x 2 u) := rfl
          _ = iterL op x (k + 2) u := (iterL_add op x k 2 u).symm
          _ = iterL op x (1 + (k + 1)) u := by
                have hk : k + 2 = 1 + (k + 1) := by rw [Nat.add_comm 1 (k + 1), Nat.add_assoc]
                rw [hk]
          _ = op x (iterL op x (k + 1) u) := iterL_add op x 1 (k + 1) u
      rw [heq, h1]
    rw [hstep] at h
    exact h
  have h3 : iterL op x (k + 1) x = iterL op x 2 x := by
    have h := ax x x u
    rw [hA] at h
    exact h
  have h4 : iterL op x 4 x = x := by
    calc iterL op x 4 x
        = iterL op x (2 + 2) x := rfl
      _ = iterL op x 2 (iterL op x 2 x) := iterL_add op x 2 2 x
      _ = iterL op x 2 (iterL op x (k + 1) x) := by rw [← h3]
      _ = iterL op x (2 + (k + 1)) x := (iterL_add op x 2 (k + 1) x).symm
      _ = iterL op x ((k + 1) + 2) x := by rw [Nat.add_comm 2 (k + 1)]
      _ = iterL op x (k + 1) (iterL op x 2 x) := iterL_add op x (k + 1) 2 x
      _ = x := h1
  have hk3 : iterL op x (k + 3) x = x := by
    calc iterL op x (k + 3) x
        = iterL op x ((k + 1) + 2) x := by rw [Nat.add_assoc]
      _ = iterL op x (k + 1) (iterL op x 2 x) := iterL_add op x (k + 1) 2 x
      _ = x := h1
  cases nat_even_or_odd m with
  | inr hodd =>
    obtain ⟨q, hq⟩ := hodd
    have hsum : k + 3 = 1 + 4 * (q + 1) := by
      change 2 * m + 3 = 1 + 4 * (q + 1)
      rw [hq, Nat.mul_add, ← natMulAssoc, Nat.mul_succ]
      change 4 * q + 2 + 3 = 1 + (4 * q + 4)
      rw [Nat.add_assoc (4 * q) 2 3, Nat.add_comm 1 (4 * q + 4), Nat.add_assoc (4 * q) 4 1]
    rw [hsum, iterL_period4 op x h4 1 (q + 1)] at hk3
    exact hk3
  | inl heven =>
    obtain ⟨q, hq⟩ := heven
    have hsum : k + 3 = 3 + 4 * q := by
      change 2 * m + 3 = 3 + 4 * q
      rw [hq, ← natMulAssoc, Nat.add_comm 3 (4 * q)]
    rw [hsum, iterL_period4 op x h4 3 q] at hk3
    calc op x x
        = op x (iterL op x 3 x) := congrArg (op x) hk3.symm
      _ = iterL op x 4 x := rfl
      _ = x := h4

/-- `E_{2m}` universally implies `L_x^{2m+1}(y * x) = y` (ZERO axioms). -/
theorem E2m_lkr (α : Type) (m : Nat) (op : α → α → α) (ax : SatisfiesE2m m op) :
    ∀ x y : α, iterL op x (2 * m + 1) (op y x) = y := by
  intro x y
  have hidem := E2m_idem α m op ax
  have h := ax x x y
  rw [hidem x] at h
  exact h

/-- `E_{2m}` universally implies `(y * x) * (x * y) = x` (ZERO axioms). -/
theorem E2m_swap_cancel (α : Type) (m : Nat) (op : α → α → α) (ax : SatisfiesE2m m op) :
    ∀ x y : α, op (op y x) (op x y) = x := by
  intro x y
  have hlkr := E2m_lkr α m op ax
  have hstep : iterL op x (2 * m) (op x (op x (op y x))) = op x y := by
    calc iterL op x (2 * m) (op x (op x (op y x)))
        = iterL op x (2 * m) (iterL op x 2 (op y x)) := rfl
      _ = iterL op x (2 * m + 2) (op y x) := (iterL_add op x (2 * m) 2 (op y x)).symm
      _ = iterL op x (1 + (2 * m + 1)) (op y x) := by
            have hk : 2 * m + 2 = 1 + (2 * m + 1) := by
              rw [Nat.add_comm 1 (2 * m + 1), Nat.add_assoc]
            rw [hk]
      _ = op x (iterL op x (2 * m + 1) (op y x)) := iterL_add op x 1 (2 * m + 1) (op y x)
      _ = op x y := congrArg (op x) (hlkr x y)
  have h := ax (op y x) x x
  rw [hstep] at h
  exact h

/-- `E_{2m}` universally implies flexibility `(x * y) * x = x * (y * x)` (ZERO axioms). -/
theorem E2m_flex1 (α : Type) (m : Nat) (op : α → α → α) (ax : SatisfiesE2m m op) :
    ∀ x y : α, op (op x y) x = op x (op y x) := by
  intro x y
  have hidem := E2m_idem α m op ax
  have hlkr := E2m_lkr α m op ax
  have hsc := E2m_swap_cancel α m op ax
  let u := op x y
  let v := op y x
  have hvu : op v u = x := hsc x y
  calc op u x
      = op u (op v u) := congrArg (op u) hvu.symm
    _ = op (op v u) (iterL op u (2 * m) (op (op u (op v u)) (op u (op v u)))) :=
          (ax (op v u) u (op u (op v u))).symm
    _ = op (op v u) (iterL op u (2 * m) (op u (op v u))) := by rw [hidem (op u (op v u))]
    _ = op (op v u) (iterL op u (2 * m + 1) (op v u)) := by
          rw [← iterL_succ_right op u (2 * m) (op v u)]
    _ = op (op v u) v := congrArg (op (op v u)) (hlkr u v)
    _ = op x v := by rw [hvu]

/-- `E_{2m}` universally implies symmetric flexibility `x * (y * x) = y * (x * y)` (ZERO axioms). -/
theorem E2m_flex2 (α : Type) (m : Nat) (op : α → α → α) (ax : SatisfiesE2m m op) :
    ∀ x y : α, op x (op y x) = op y (op x y) := by
  intro x y
  have hidem := E2m_idem α m op ax
  have hlkr := E2m_lkr α m op ax
  let a := op x (op y x)
  let c := op x a
  have hxy : op x y = iterL op x (2 * m) c := by
    calc op x y
        = op x (iterL op x (2 * m + 1) (op y x)) := congrArg (op x) (hlkr x y).symm
      _ = op x (iterL op x (2 * m) a) := by rw [iterL_succ_right op x (2 * m) (op y x)]
      _ = iterL op x (2 * m + 1) a := rfl
      _ = iterL op x (2 * m) c := iterL_succ_right op x (2 * m) a
  calc a
      = op y (iterL op x (2 * m) (op a (op x y))) := (ax y x a).symm
    _ = op y (iterL op x (2 * m) (op a (iterL op x (2 * m) c))) := by rw [hxy]
    _ = op y (iterL op x (2 * m) (op a (iterL op x (2 * m) (op c (op x a))))) := by
          rw [hidem c]
    _ = op y (iterL op x (2 * m) c) := by rw [ax a x c]
    _ = op y (op x y) := by rw [← hxy]

private theorem E2m_iterL_comm_R {α : Type} {op : α → α → α}
    (hflex1 : ∀ x y : α, op (op x y) x = op x (op y x)) (x : α) (r : Nat) (y : α) :
    op (iterL op x r y) x = iterL op x r (op y x) := by
  induction r with
  | zero => rfl
  | succ k ih =>
    calc op (op x (iterL op x k y)) x
        = op x (op (iterL op x k y) x) := hflex1 x (iterL op x k y)
      _ = op x (iterL op x k (op y x)) := congrArg (op x) ih

/-- `E_{2m}` universally implies an explicit polynomial quasigroup structure with two-sided
    inverses for all left and right multiplications (ZERO axioms). -/
theorem E2m_quasigroup (α : Type) (m : Nat) (op : α → α → α) (ax : SatisfiesE2m m op) :
    (∀ x y : α, op x (iterL op x (2 * m) (op y x)) = y) ∧
    (∀ x y : α, iterL op x (2 * m) (op (op x y) x) = y) ∧
    (∀ x y : α, op (iterL op x (2 * m + 1) y) x = y) ∧
    (∀ x y : α, iterL op x (2 * m + 1) (op y x) = y) := by
  have hlkr := E2m_lkr α m op ax
  have hflex1 := E2m_flex1 α m op ax
  refine ⟨fun x y => hlkr x y, ?_, ?_, hlkr⟩
  · intro x y
    calc iterL op x (2 * m) (op (op x y) x)
        = iterL op x (2 * m) (op x (op y x)) := by rw [hflex1 x y]
      _ = iterL op x (2 * m + 1) (op y x) := (iterL_succ_right op x (2 * m) (op y x)).symm
      _ = y := hlkr x y
  · intro x y
    rw [E2m_iterL_comm_R hflex1 x (2 * m + 1) y, hlkr x y]

/-- `E_{2m}` universally implies the variable-elimination law `(x * y) * (z * x) = y * (z * y)`
    (ZERO axioms). -/
theorem E2m_vanishX (α : Type) (m : Nat) (op : α → α → α) (ax : SatisfiesE2m m op) :
    ∀ x y z : α, op (op x y) (op z x) = op y (op z y) := by
  intro x y z
  have hlkr := E2m_lkr α m op ax
  have hflex1 := E2m_flex1 α m op ax
  have hflex2 := E2m_flex2 α m op ax
  have ⟨_, _, hRinv, _⟩ := E2m_quasigroup α m op ax
  have hlkLaw : ∀ a b c : α, op a (iterL op b (2 * m) c) = iterL op (op b a) (2 * m + 1) c := by
    intro a b c
    let w := iterL op (op b a) (2 * m + 1) c
    have hw : op w (op b a) = c := hRinv (op b a) c
    have h := ax a b w
    rw [hw] at h
    exact h
  calc op (op x y) (op z x)
      = op (op x (iterL op z (2 * m + 1) (op y z))) (op z x) := by rw [hlkr z y]
    _ = op (op x (iterL op z (2 * m) (op z (op y z)))) (op z x) := by
          rw [iterL_succ_right op z (2 * m) (op y z)]
    _ = op (iterL op (op z x) (2 * m + 1) (op z (op y z))) (op z x) := by
          rw [hlkLaw x z (op z (op y z))]
    _ = iterL op (op z x) (2 * m + 1) (op (op z (op y z)) (op z x)) :=
          E2m_iterL_comm_R hflex1 (op z x) (2 * m + 1) (op z (op y z))
    _ = op z (op y z) := hlkr (op z x) (op z (op y z))
    _ = op y (op z y) := hflex2 z y

/-- **Abelian-Gaussian Representation & Master Characteristic Equation (ZERO axioms, ALL `m : Nat`):**
    Fixing any basepoint `e0 : α` in ANY model `(α, op)` of `E_{2m}` (finite or infinite), let
    `A x = op x e0`, `B x = op e0 x`, `add x y = op (A⁻¹ x) (B⁻¹ y)`, `neg x = B (B (A⁻¹ (A⁻¹ x)))`,
    and `J x = add (B (B x)) (B (B x))`. Then:
    1. `(α, add, e0, neg)` is an **Abelian group**,
    2. `A` and `B` are commuting automorphisms with `op x y = add (A x) (B y)`, `add (A x) (B x) = x`,
       and `add (A (A x)) (B (B x)) = e0`,
    3. `J` is an endomorphism of `(α, add)` with **`J (J x) = neg x`**, `add (J x) x = add (B x) (B x)`,
       and **`iter B (2 * m) x = add x x`**,
    4. **Master Characteristic Equation:** `addN add e0 (2 ^ (m + 1)) x = iter J m x`. -/
theorem E2m_abelian_and_gaussian (α : Type) (m : Nat) (op : α → α → α) (e0 : α)
    (ax : SatisfiesE2m m op) :
    let A    : α → α := fun x => op x e0
    let Ainv : α → α := fun x => iterL op e0 (2 * m + 1) x
    let B    : α → α := fun x => op e0 x
    let Binv : α → α := fun x => iterL op e0 (2 * m) (op x e0)
    let add  : α → α → α := fun x y => op (Ainv x) (Binv y)
    let neg  : α → α := fun x => B (B (Ainv (Ainv x)))
    let J    : α → α := fun x => add (B (B x)) (B (B x))
    (∀ x, add x e0 = x) ∧
    (∀ x, add e0 x = x) ∧
    (∀ x y, add x y = add y x) ∧
    (∀ x y z, add (add x y) z = add x (add y z)) ∧
    (∀ x, add x (neg x) = e0) ∧
    (∀ x y, op x y = add (A x) (B y)) ∧
    (∀ x y, A (add x y) = add (A x) (A y)) ∧
    (∀ x y, B (add x y) = add (B x) (B y)) ∧
    (∀ x, A (B x) = B (A x)) ∧
    (∀ x, add (A x) (B x) = x) ∧
    (∀ x y, J (add x y) = add (J x) (J y)) ∧
    (∀ x, J (J x) = neg x) ∧
    (∀ x, add (J x) x = add (B x) (B x)) ∧
    (∀ x, addN add e0 (2 ^ (m + 1)) x = iter J m x) := by
  have hidem := E2m_idem α m op ax
  have hlkr := E2m_lkr α m op ax
  have hflex1 := E2m_flex1 α m op ax
  have hvan := E2m_vanishX α m op ax
  have ⟨hLinvR, hLinvL, hRinvR, hRinvL⟩ := E2m_quasigroup α m op ax
  let A    : α → α := fun x => op x e0
  let Ainv : α → α := fun x => iterL op e0 (2 * m + 1) x
  let B    : α → α := fun x => op e0 x
  let Binv : α → α := fun x => iterL op e0 (2 * m) (op x e0)
  let add  : α → α → α := fun x y => op (Ainv x) (Binv y)
  let neg  : α → α := fun x => B (B (Ainv (Ainv x)))
  let J    : α → α := fun x => add (B (B x)) (B (B x))
  have hAAi : ∀ x, A (Ainv x) = x := fun x => hRinvR e0 x
  have hAiA : ∀ x, Ainv (A x) = x := fun x => hRinvL e0 x
  have hBBi : ∀ x, B (Binv x) = x := fun x => hLinvR e0 x
  have hBiB : ∀ x, Binv (B x) = x := fun x => hLinvL e0 x
  have hAe0 : A e0 = e0 := hidem e0
  have hBe0 : B e0 = e0 := hidem e0
  have hAie0 : Ainv e0 = e0 := by
    calc Ainv e0 = Ainv (A e0) := congrArg Ainv hAe0.symm
         _ = e0 := hAiA e0
  have hBie0 : Binv e0 = e0 := by
    calc Binv e0 = Binv (B e0) := congrArg Binv hBe0.symm
         _ = e0 := hBiB e0
  have hAB : ∀ x, A (B x) = B (A x) := fun x => hflex1 e0 x
  have hadd_e0 : ∀ x, add x e0 = x := fun x => by
    change op (Ainv x) (Binv e0) = x
    rw [hBie0]
    exact hAAi x
  have he0_add : ∀ x, add e0 x = x := fun x => by
    change op (Ainv e0) (Binv x) = x
    rw [hAie0]
    exact hBBi x
  have hop_add : ∀ x y, op x y = add (A x) (B y) := fun x y => by
    change op x y = op (Ainv (A x)) (Binv (B y))
    rw [hAiA x, hBiB y]
  have hAB_sum : ∀ x, add (A x) (B x) = x := fun x => (hop_add x x).symm.trans (hidem x)
  have hadd_cancel_l : ∀ p a b, add p a = add p b → a = b := fun p a b h => by
    have h1 := congrArg (fun t => iterL op (Ainv p) (2 * m) (op t (Ainv p))) h
    rw [hLinvL (Ainv p) (Binv a), hLinvL (Ainv p) (Binv b)] at h1
    calc a = B (Binv a) := (hBBi a).symm
         _ = B (Binv b) := congrArg B h1
         _ = b := hBBi b
  have hadd_cancel_r : ∀ p a b, add a p = add b p → a = b := fun p a b h => by
    have h1 := congrArg (fun t => iterL op (Binv p) (2 * m + 1) t) h
    rw [hRinvL (Binv p) (Ainv a), hRinvL (Binv p) (Ainv b)] at h1
    calc a = A (Ainv a) := (hAAi a).symm
         _ = A (Ainv b) := congrArg A h1
         _ = b := hAAi b
  let ldiv_add : α → α → α := fun p r => B (iterL op (Ainv p) (2 * m) (op r (Ainv p)))
  let rdiv_add : α → α → α := fun q p => A (iterL op (Binv p) (2 * m + 1) q)
  have hldiv : ∀ p r, add p (ldiv_add p r) = r := fun p r => by
    change op (Ainv p) (Binv (B (iterL op (Ainv p) (2 * m) (op r (Ainv p))))) = r
    rw [hBiB]
    exact hLinvR (Ainv p) r
  have hrdiv : ∀ q p, add (rdiv_add q p) p = q := fun q p => by
    change op (Ainv (A (iterL op (Binv p) (2 * m + 1) q))) (Binv p) = q
    rw [hAiA]
    exact hRinvR (Binv p) q
  have hV : ∀ x u v, add (A (add (A x) u)) (B (add v (B x))) = add (A u) (B v) := fun x u v => by
    have hv := (hvan x (Binv u) (Ainv v)).trans (hvan e0 (Binv u) (Ainv v)).symm
    have hLHS : op (op x (Binv u)) (op (Ainv v) x) = add (A (add (A x) u)) (B (add v (B x))) := by
      rw [hop_add (op x (Binv u)) (op (Ainv v) x), hop_add x (Binv u), hop_add (Ainv v) x,
          hBBi u, hAAi v]
    have hRHS : op (op e0 (Binv u)) (op (Ainv v) e0) = add (A u) (B v) := by
      change op (B (Binv u)) (A (Ainv v)) = add (A u) (B v)
      rw [hBBi u, hAAi v, hop_add u v]
    rw [← hLHS, ← hRHS]
    exact hv
  have hV1 : ∀ x v, add (A (A x)) (B (add v (B x))) = B v := fun x v => by
    have h := hV x e0 v
    rw [hadd_e0 (A x), hAe0, he0_add (B v)] at h
    exact h
  have hV2 : ∀ x u, add (A (add (A x) u)) (B (B x)) = A u := fun x u => by
    have h := hV x u e0
    rw [he0_add (B x), hBe0, hadd_e0 (A u)] at h
    exact h
  have hA2B2 : ∀ x, add (A (A x)) (B (B x)) = e0 := fun x => by
    have h := hV1 x e0
    rw [he0_add (B x), hBe0] at h
    exact h
  have hadd_neg : ∀ p, add p (neg p) = e0 := fun p => by
    have h := hA2B2 (Ainv (Ainv p))
    rw [hAAi (Ainv p), hAAi p] at h
    exact h
  have hV1_div : ∀ x v, B (add v (B x)) = ldiv_add (A (A x)) (B v) := fun x v =>
    hadd_cancel_l (A (A x)) _ _ ((hV1 x v).trans (hldiv (A (A x)) (B v)).symm)
  have hV2_div : ∀ x u, A (add (A x) u) = rdiv_add (A u) (B (B x)) := fun x u =>
    hadd_cancel_r (B (B x)) _ _ ((hV2 x u).trans (hrdiv (A u) (B (B x))).symm)
  have hDiv : ∀ p q r, add (rdiv_add q (neg p)) (ldiv_add p r) = add q r := fun p q r => by
    let x := Ainv (Ainv p)
    have hAx : A (A x) = p := by rw [hAAi (Ainv p), hAAi p]
    have hBx : B (B x) = neg p := rfl
    have h := hV x (Ainv q) (Binv r)
    rw [hV2_div x (Ainv q), hV1_div x (Binv r), hAx, hBx, hAAi q, hBBi r] at h
    exact h
  have hAssoc0 : ∀ p t s, add t s = add (add t (neg p)) (add p s) := fun p t s => by
    have hq : rdiv_add (add t (neg p)) (neg p) = t :=
      hadd_cancel_r (neg p) _ _ (hrdiv (add t (neg p)) (neg p))
    have hr : ldiv_add p (add p s) = s :=
      hadd_cancel_l p _ _ (hldiv p (add p s))
    have h := hDiv p (add t (neg p)) (add p s)
    rw [hq, hr] at h
    exact h
  have hneg_add_cancel : ∀ p s, add (neg p) (add p s) = s := fun p s => by
    have h := (hAssoc0 p e0 s).symm
    rw [he0_add s, he0_add (neg p)] at h
    exact h
  have hneg_add : ∀ p, add (neg p) p = e0 := fun p => by
    have h := hneg_add_cancel p e0
    rw [hadd_e0 p] at h
    exact h
  have hadd_neg_cancel : ∀ p t, add (add t (neg p)) p = t := fun p t => by
    have h := (hAssoc0 p t e0).symm
    rw [hadd_e0 t, hadd_e0 p] at h
    exact h
  have hadd_pos_neg : ∀ p t, add (add t p) (neg p) = t := fun p t =>
    hadd_cancel_r p _ _ (hadd_neg_cancel p (add t p))
  have hadd_assoc : ∀ t p s, add (add t p) s = add t (add p s) := fun t p s => by
    have h := hAssoc0 p (add t p) s
    rw [hadd_pos_neg p t] at h
    exact h
  have hB2_A2 : ∀ x, add (B (B x)) (A (A x)) = e0 := fun x => by
    have h := hneg_add (A (A x))
    have hnegA2 : neg (A (A x)) = B (B x) := by
      change B (B (Ainv (Ainv (A (A x))))) = B (B x)
      rw [hAiA (A x), hAiA x]
    rw [hnegA2] at h
    exact h
  have hB_anti : ∀ v w, B (add v w) = add (B w) (B v) := fun v w => by
    let x := Binv w
    have hBx : B x = w := hBBi w
    calc B (add v w)
        = B (add v (B x)) := by rw [hBx]
      _ = add e0 (B (add v (B x))) := (he0_add _).symm
      _ = add (add (B (B x)) (A (A x))) (B (add v (B x))) := by rw [hB2_A2 x]
      _ = add (B (B x)) (add (A (A x)) (B (add v (B x)))) := hadd_assoc _ _ _
      _ = add (B (B x)) (B v) := by rw [hV1 x v]
      _ = add (B w) (B v) := by rw [hBx]
  have hA_anti : ∀ w u, A (add w u) = add (A u) (A w) := fun w u => by
    let x := Ainv w
    have hAx : A x = w := hAAi w
    calc A (add w u)
        = A (add (A x) u) := by rw [hAx]
      _ = add (A (add (A x) u)) e0 := (hadd_e0 _).symm
      _ = add (A (add (A x) u)) (add (B (B x)) (A (A x))) := by rw [hB2_A2 x]
      _ = add (add (A (add (A x) u)) (B (B x))) (A (A x)) := (hadd_assoc _ _ _).symm
      _ = add (A u) (A (A x)) := by rw [hV2 x u]
      _ = add (A u) (A w) := by rw [hAx]
  have hB2_hom : ∀ x y, B (B (add x y)) = add (B (B x)) (B (B y)) := fun x y => by
    rw [hB_anti x y, hB_anti (B y) (B x)]
  have hA2_hom : ∀ x y, A (A (add x y)) = add (A (A x)) (A (A y)) := fun x y => by
    rw [hA_anti x y, hA_anti (A y) (A x)]
  have hneg_anti : ∀ a b, neg (add a b) = add (neg b) (neg a) := fun a b => by
    apply hadd_cancel_l (add a b)
    rw [hadd_neg (add a b)]
    calc e0 = add a (neg a) := (hadd_neg a).symm
         _ = add a (add e0 (neg a)) := by rw [he0_add]
         _ = add a (add (add b (neg b)) (neg a)) := by rw [hadd_neg b]
         _ = add a (add b (add (neg b) (neg a))) := by rw [hadd_assoc]
         _ = add (add a b) (add (neg b) (neg a)) := (hadd_assoc a b _).symm
  have hB2_eq_negA2 : ∀ x, B (B x) = neg (A (A x)) := fun x =>
    hadd_cancel_l (A (A x)) _ _ ((hA2B2 x).trans (hadd_neg (A (A x))).symm)
  have hadd_comm : ∀ a b, add a b = add b a := fun a b => by
    let x := Binv (Binv a)
    let y := Binv (Binv b)
    have hBx : B (B x) = a := by rw [hBBi (Binv a), hBBi a]
    have hBy : B (B y) = b := by rw [hBBi (Binv b), hBBi b]
    calc add a b
        = add (B (B x)) (B (B y)) := by rw [hBx, hBy]
      _ = B (B (add x y)) := (hB2_hom x y).symm
      _ = neg (A (A (add x y))) := hB2_eq_negA2 (add x y)
      _ = neg (add (A (A x)) (A (A y))) := by rw [hA2_hom x y]
      _ = add (neg (A (A y))) (neg (A (A x))) := hneg_anti (A (A x)) (A (A y))
      _ = add (B (B y)) (B (B x)) := by rw [← hB2_eq_negA2 y, ← hB2_eq_negA2 x]
      _ = add b a := by rw [hBx, hBy]
  have hA_hom : ∀ x y, A (add x y) = add (A x) (A y) := fun x y =>
    (hA_anti x y).trans (hadd_comm (A y) (A x))
  have hB_hom : ∀ x y, B (add x y) = add (B x) (B y) := fun x y =>
    (hB_anti x y).trans (hadd_comm (B y) (B x))
  have hiterB_hom : ∀ r x y, iter B r (add x y) = add (iter B r x) (iter B r y) := by
    intro r x y
    induction r with
    | zero => rfl
    | succ n ih => exact (congrArg B ih).trans (hB_hom _ _)
  -- Step 1: `iter B (2 * m) x = add x x`
  have hB2m : ∀ x, iter B (2 * m) x = add x x := by
    intro x
    have hLkrB : ∀ y, iter B (2 * m + 1) (A y) = y := fun y => by
      have h := hlkr e0 y
      rw [iterL_eq_iter] at h
      exact h
    have hStep3 : ∀ y, add y (iter B (2 * m + 2) y) = iter B (2 * m + 1) y := fun y => by
      have h1 := hiterB_hom (2 * m + 1) (A y) (B y)
      rw [hAB_sum y, hLkrB y, ← iter_succ_right B (2 * m + 1) y] at h1
      exact h1.symm
    have hStep4 : add (A x) (iter B (2 * m + 3) x) = e0 := by
      have h := ax x e0 e0
      rw [hop_add, iterL_eq_iter] at h
      have hcomb : B (iter B (2 * m) (B (B x))) = iter B (2 * m + 3) x := by
        calc B (iter B (2 * m) (B (B x)))
            = iter B (2 * m + 1) (iter B 2 x) := rfl
          _ = iter B ((2 * m + 1) + 2) x := (iter_add B (2 * m + 1) 2 x).symm
          _ = iter B (2 * m + 3) x := by rw [Nat.add_assoc]
      rw [hcomb] at h
      exact h
    have hB2m3 : iter B (2 * m + 3) x = add (B x) (neg x) := by
      apply hadd_cancel_l (A x)
      rw [hStep4, ← hadd_assoc, hAB_sum x, hadd_neg x]
    have hB2m2 : iter B (2 * m + 2) x = add (add (B x) (B x)) (neg x) := by
      have h := hStep3 (B x)
      rw [← iter_succ_right B (2 * m + 2) x, ← iter_succ_right B (2 * m + 1) x, hB2m3,
          ← hadd_assoc] at h
      exact h.symm
    have hB2m1 : iter B (2 * m + 1) x = add (B x) (B x) := by
      have h := hStep3 x
      rw [hB2m2] at h
      rw [← h, hadd_comm x (add (add (B x) (B x)) (neg x)), hadd_assoc, hneg_add x, hadd_e0]
    have hB_inj : ∀ a b, B a = B b → a = b := fun a b h => by
      calc a = Binv (B a) := (hBiB a).symm
           _ = Binv (B b) := congrArg Binv h
           _ = b := hBiB b
    apply hB_inj
    exact hB2m1.trans (hB_hom x x).symm
  -- Step 2: `add (J x) x = add (B x) (B x)` (i.e. `2B² + 1 = 2B`)
  have h2B2 : ∀ x, add (J x) x = add (B x) (B x) := fun x => by
    have h1 : add (A (A x)) (B (A x)) = A x := by
      have h := hA_hom (A x) (B x)
      rw [hAB_sum x, hAB x] at h
      exact h.symm
    have h2 : add (B (A x)) (B (B x)) = B x := by
      have h := hB_hom (A x) (B x)
      rw [hAB_sum x] at h
      exact h.symm
    have h2AB : add (B (A x)) (B (A x)) = x := by
      calc add (B (A x)) (B (A x))
          = add e0 (add (B (A x)) (B (A x))) := (he0_add _).symm
        _ = add (add (A (A x)) (B (B x))) (add (B (A x)) (B (A x))) := by rw [hA2B2 x]
        _ = add (add (A (A x)) (B (A x))) (add (B (A x)) (B (B x))) := by
              rw [hadd_assoc (A (A x)) (B (B x)),
                  hadd_comm (B (B x)) (add (B (A x)) (B (A x))),
                  hadd_assoc (B (A x)) (B (A x)) (B (B x)),
                  ← hadd_assoc (A (A x)) (B (A x))]
        _ = add (A x) (B x) := by rw [h1, h2]
        _ = x := hAB_sum x
    calc add (J x) x
        = add (add (B (B x)) (B (B x))) (add (B (A x)) (B (A x))) := by rw [h2AB]
      _ = add (add (B (A x)) (B (B x))) (add (B (A x)) (B (B x))) := by
            rw [hadd_comm (add (B (B x)) (B (B x))),
                hadd_assoc (B (A x)) (B (A x)),
                hadd_comm (B (A x)) (add (B (B x)) (B (B x))),
                hadd_assoc (B (B x)) (B (B x)) (B (A x)),
                hadd_comm (B (B x)) (B (A x)),
                ← hadd_assoc (B (A x)) (B (B x))]
      _ = add (B x) (B x) := by rw [h2]
  -- Step 3: `J` is a homomorphism commuting with `B`, and `J (J x) = neg x`
  have hJ_hom : ∀ x y, J (add x y) = add (J x) (J y) := fun x y => by
    change add (B (B (add x y))) (B (B (add x y))) =
      add (add (B (B x)) (B (B x))) (add (B (B y)) (B (B y)))
    rw [hB2_hom x y]
    rw [hadd_assoc (B (B x)) (B (B y)),
        hadd_comm (B (B y)) (add (B (B x)) (B (B y))),
        hadd_assoc (B (B x)) (B (B y)) (B (B y)),
        ← hadd_assoc (B (B x)) (B (B x))]
  have hJB : ∀ x, J (B x) = B (J x) := fun x => by
    change add (B (B (B x))) (B (B (B x))) = B (add (B (B x)) (B (B x)))
    exact (hB_hom (B (B x)) (B (B x))).symm
  have hJ2 : ∀ x, J (J x) = neg x := fun x => by
    have h2 : add (J (B x)) (B x) = J x := h2B2 (B x)
    have h3 : add (B (J (B x))) (B (B x)) = J (B x) := by
      have h := congrArg B h2
      rw [hB_hom, ← hJB x] at h
      exact h
    have h4 : add (J (J x)) (J x) = add (J (B x)) (J (B x)) := by
      have hBJB : B (J (B x)) = B (B (J x)) := by rw [hJB x]
      calc add (J (J x)) (J x)
          = add (add (B (B (J x))) (B (B (J x)))) (add (B (B x)) (B (B x))) := rfl
        _ = add (add (B (J (B x))) (B (B x))) (add (B (J (B x))) (B (B x))) := by
              rw [← hBJB,
                  hadd_assoc (B (J (B x))) (B (J (B x))),
                  hadd_comm (B (J (B x))) (add (B (B x)) (B (B x))),
                  hadd_assoc (B (B x)) (B (B x)) (B (J (B x))),
                  hadd_comm (B (B x)) (B (J (B x))),
                  ← hadd_assoc (B (J (B x))) (B (B x))]
        _ = add (J (B x)) (J (B x)) := by rw [h3]
    have h5 : add (add (J (B x)) (J (B x))) (add (B x) (B x)) = add (J x) (J x) := by
      calc add (add (J (B x)) (J (B x))) (add (B x) (B x))
          = add (add (J (B x)) (B x)) (add (J (B x)) (B x)) := by
              rw [hadd_assoc (J (B x)) (J (B x)),
                  hadd_comm (J (B x)) (add (B x) (B x)),
                  hadd_assoc (B x) (B x) (J (B x)),
                  hadd_comm (B x) (J (B x)),
                  ← hadd_assoc (J (B x)) (B x)]
        _ = add (J x) (J x) := by rw [h2]
    rw [← h4, ← h2B2 x] at h5
    have h6 : add (add (J (J x)) x) (add (J x) (J x)) = add e0 (add (J x) (J x)) := by
      rw [he0_add]
      calc add (add (J (J x)) x) (add (J x) (J x))
          = add (add (J (J x)) (J x)) (add (J x) x) := by
              rw [hadd_assoc (J (J x)) x,
                  hadd_comm x (add (J x) (J x)),
                  hadd_assoc (J x) (J x) x,
                  ← hadd_assoc (J (J x)) (J x)]
        _ = add (J x) (J x) := h5
    have h7 : add (J (J x)) x = e0 := hadd_cancel_r (add (J x) (J x)) _ _ h6
    apply hadd_cancel_l x
    rw [hadd_comm x (J (J x)), h7, hadd_neg x]
  -- Step 4: Master Characteristic Equation `addN (2^(m+1)) x = iter J m x`
  have haddN_add : ∀ r s y, add (addN add e0 r y) (addN add e0 s y) = addN add e0 (r + s) y := by
    intro r s y
    induction r with
    | zero => rw [Nat.zero_add]; exact he0_add _
    | succ k ih =>
      rw [Nat.succ_add]
      change add (add y (addN add e0 k y)) (addN add e0 s y) = add y (addN add e0 (k + s) y)
      rw [hadd_assoc, ih]
  have haddN_mul : ∀ r s y, addN add e0 (r * s) y = addN add e0 r (addN add e0 s y) := by
    intro r s y
    induction r with
    | zero => rw [Nat.zero_mul]; rfl
    | succ k ih =>
      rw [Nat.succ_mul, Nat.add_comm]
      change addN add e0 (s + k * s) y = add (addN add e0 s y) (addN add e0 k (addN add e0 s y))
      rw [← haddN_add s (k * s) y, ih]
  have haddN_J : ∀ r y, J (addN add e0 r y) = addN add e0 r (J y) := by
    intro r y
    have hJe0 : J e0 = e0 := by
      change add (B (B e0)) (B (B e0)) = e0
      rw [hBe0, hBe0, hadd_e0]
    induction r with
    | zero => exact hJe0
    | succ k ih =>
      change J (add y (addN add e0 k y)) = add (J y) (addN add e0 k (J y))
      rw [hJ_hom, ih]
  have hPowJ : ∀ r y, addN add e0 (2 ^ r) (iter B (2 * r) y) = iter J r y := by
    intro r
    induction r with
    | zero =>
      intro y
      change add y e0 = y
      exact hadd_e0 y
    | succ k ih =>
      intro y
      have h2k : 2 ^ (k + 1) = 2 ^ k * 2 := Nat.pow_succ 2 k
      have hB2k : iter B (2 * (k + 1)) y = iter B 2 (iter B (2 * k) y) := by
        rw [Nat.mul_succ, Nat.add_comm (2 * k) 2]
        exact iter_add B 2 (2 * k) y
      have h2add : ∀ z, addN add e0 2 z = add z z := fun z => by
        change add z (add z e0) = add z z
        rw [hadd_e0]
      calc addN add e0 (2 ^ (k + 1)) (iter B (2 * (k + 1)) y)
          = addN add e0 (2 ^ k) (addN add e0 2 (iter B 2 (iter B (2 * k) y))) := by
              rw [h2k, hB2k, haddN_mul]
        _ = addN add e0 (2 ^ k) (J (iter B (2 * k) y)) := by rw [h2add]; rfl
        _ = J (addN add e0 (2 ^ k) (iter B (2 * k) y)) := (haddN_J (2 ^ k) _).symm
        _ = J (iter J k y) := congrArg J (ih y)
        _ = iter J (k + 1) y := rfl
  have hMaster : ∀ x, addN add e0 (2 ^ (m + 1)) x = iter J m x := fun x => by
    have h2 : addN add e0 2 x = add x x := by
      change add x (add x e0) = add x x
      rw [hadd_e0]
    calc addN add e0 (2 ^ (m + 1)) x
        = addN add e0 (2 ^ m * 2) x := by rw [Nat.pow_succ]
      _ = addN add e0 (2 ^ m) (addN add e0 2 x) := haddN_mul (2 ^ m) 2 x
      _ = addN add e0 (2 ^ m) (iter B (2 * m) x) := by rw [h2, hB2m x]
      _ = iter J m x := hPowJ m x
  exact ⟨hadd_e0, he0_add, hadd_comm, hadd_assoc, hadd_neg, hop_add, hA_hom, hB_hom, hAB,
    hAB_sum, hJ_hom, hJ2, h2B2, hMaster⟩

private theorem ab_rearrange {α : Type} (add : α → α → α)
    (hcomm : ∀ x y, add x y = add y x) (hassoc : ∀ x y z, add (add x y) z = add x (add y z))
    (p q r s : α) :
    add (add p q) (add r s) = add (add p r) (add q s) := by
  rw [hassoc p q (add r s), ← hassoc q r s, hcomm q r, hassoc r q s, ← hassoc p r (add q s)]

/-- **Unconditional Mediality and Two-Sided Distributivity (ZERO axioms, ALL `m : Nat`):**
    Every model of `E_{2m}` on ANY type `α` (finite or infinite) is medial, left-distributive,
    and right-distributive. -/
theorem E2m_medial_and_distributive (α : Type) (m : Nat) (op : α → α → α)
    (ax : SatisfiesE2m m op) :
    (∀ a b c d : α, op (op a b) (op c d) = op (op a c) (op b d)) ∧
    (∀ x y z : α, op x (op y z) = op (op x y) (op x z)) ∧
    (∀ x y z : α, op (op x y) z = op (op x z) (op y z)) := by
  have hidem := E2m_idem α m op ax
  have hmed : ∀ a b c d : α, op (op a b) (op c d) = op (op a c) (op b d) := by
    intro a b c d
    have ⟨_, _, hcomm, hassoc, _, hop_add, hAhom, hBhom, hAB, _, _, _, _, _⟩ :=
      E2m_abelian_and_gaussian α m op a ax
    rw [hop_add (op a b) (op c d), hop_add a b, hop_add c d,
        hop_add (op a c) (op b d), hop_add a c, hop_add b d,
        hAhom, hBhom, hAhom, hBhom, hAB c, hAB b]
    exact ab_rearrange _ hcomm hassoc _ _ _ _
  exact ⟨hmed,
    fun x y z => by rw [← hidem x, hmed x x y z, hidem x],
    fun x y z => by rw [← hidem z, hmed x y z z, hidem z]⟩

/-! ### Helper Abelian-Group Lemmas (ZERO axioms) -/

private theorem ab_cancel_l {α : Type} (add : α → α → α) (e0 : α) (neg : α → α)
    (he0_add : ∀ x, add e0 x = x) (hcomm : ∀ x y, add x y = add y x)
    (hassoc : ∀ x y z, add (add x y) z = add x (add y z)) (hneg : ∀ x, add x (neg x) = e0)
    (c x y : α) (h : add c x = add c y) : x = y := by
  calc x = add e0 x := (he0_add x).symm
       _ = add (add (neg c) c) x := by rw [hcomm (neg c) c, hneg c]
       _ = add (neg c) (add c x) := hassoc (neg c) c x
       _ = add (neg c) (add c y) := congrArg (add (neg c)) h
       _ = add (add (neg c) c) y := (hassoc (neg c) c y).symm
       _ = add e0 y := by rw [hcomm (neg c) c, hneg c]
       _ = y := he0_add y

private theorem ab_neg_neg {α : Type} (add : α → α → α) (e0 : α) (neg : α → α)
    (he0_add : ∀ x, add e0 x = x) (hcomm : ∀ x y, add x y = add y x)
    (hassoc : ∀ x y z, add (add x y) z = add x (add y z)) (hneg : ∀ x, add x (neg x) = e0)
    (x : α) : neg (neg x) = x :=
  ab_cancel_l add e0 neg he0_add hcomm hassoc hneg (neg x) (neg (neg x)) x
    ((hneg (neg x)).trans ((hcomm (neg x) x).trans (hneg x)).symm)

private theorem ab_neg_hom {α : Type} (add : α → α → α) (e0 : α) (neg : α → α)
    (he0_add : ∀ x, add e0 x = x) (hcomm : ∀ x y, add x y = add y x)
    (hassoc : ∀ x y z, add (add x y) z = add x (add y z)) (hneg : ∀ x, add x (neg x) = e0)
    (x y : α) : neg (add x y) = add (neg x) (neg y) := by
  apply ab_cancel_l add e0 neg he0_add hcomm hassoc hneg (add x y)
  rw [hneg (add x y), ab_rearrange add hcomm hassoc x y (neg x) (neg y), hneg x, hneg y, he0_add]

private theorem ab_addN_add {α : Type} (add : α → α → α) (e0 : α)
    (he0_add : ∀ x, add e0 x = x) (hassoc : ∀ x y z, add (add x y) z = add x (add y z))
    (r s : Nat) (x : α) :
    add (addN add e0 r x) (addN add e0 s x) = addN add e0 (r + s) x := by
  induction r with
  | zero => rw [Nat.zero_add]; exact he0_add _
  | succ k ih =>
    rw [Nat.succ_add]
    change add (add x (addN add e0 k x)) (addN add e0 s x) = add x (addN add e0 (k + s) x)
    rw [hassoc, ih]

private theorem ab_addN_zero {α : Type} (add : α → α → α) (e0 : α)
    (he0_add : ∀ x, add e0 x = x) (r : Nat) : addN add e0 r e0 = e0 := by
  induction r with
  | zero => rfl
  | succ k ih =>
    change add e0 (addN add e0 k e0) = e0
    rw [ih, he0_add]

private theorem ab_addN_mul {α : Type} (add : α → α → α) (e0 : α)
    (he0_add : ∀ x, add e0 x = x) (hassoc : ∀ x y z, add (add x y) z = add x (add y z))
    (r s : Nat) (x : α) :
    addN add e0 (r * s) x = addN add e0 r (addN add e0 s x) := by
  induction r with
  | zero => rw [Nat.zero_mul]; rfl
  | succ k ih =>
    rw [Nat.succ_mul, Nat.add_comm]
    change addN add e0 (s + k * s) x = add (addN add e0 s x) (addN add e0 k (addN add e0 s x))
    rw [← ab_addN_add add e0 he0_add hassoc s (k * s) x, ih]

private theorem ab_addN_dist {α : Type} (add : α → α → α) (e0 : α)
    (he0_add : ∀ x, add e0 x = x) (hcomm : ∀ x y, add x y = add y x)
    (hassoc : ∀ x y z, add (add x y) z = add x (add y z))
    (r : Nat) (x y : α) :
    addN add e0 r (add x y) = add (addN add e0 r x) (addN add e0 r y) := by
  induction r with
  | zero => exact (he0_add e0).symm
  | succ k ih =>
    change add (add x y) (addN add e0 k (add x y)) =
      add (add x (addN add e0 k x)) (add y (addN add e0 k y))
    rw [ih, ab_rearrange add hcomm hassoc]

private theorem ab_hom_e0 {α : Type} (add : α → α → α) (e0 : α) (neg : α → α)
    (he0_add : ∀ x, add e0 x = x) (hcomm : ∀ x y, add x y = add y x)
    (hassoc : ∀ x y z, add (add x y) z = add x (add y z)) (hneg : ∀ x, add x (neg x) = e0)
    (f : α → α) (hf : ∀ x y, f (add x y) = add (f x) (f y)) : f e0 = e0 := by
  apply ab_cancel_l add e0 neg he0_add hcomm hassoc hneg (f e0)
  rw [← hf e0 e0, he0_add e0, hcomm (f e0) e0, he0_add (f e0)]

private theorem ab_hom_neg {α : Type} (add : α → α → α) (e0 : α) (neg : α → α)
    (he0_add : ∀ x, add e0 x = x) (hcomm : ∀ x y, add x y = add y x)
    (hassoc : ∀ x y z, add (add x y) z = add x (add y z)) (hneg : ∀ x, add x (neg x) = e0)
    (f : α → α) (hf : ∀ x y, f (add x y) = add (f x) (f y)) (x : α) : f (neg x) = neg (f x) := by
  apply ab_cancel_l add e0 neg he0_add hcomm hassoc hneg (f x)
  rw [← hf x (neg x), hneg x, ab_hom_e0 add e0 neg he0_add hcomm hassoc hneg f hf, hneg (f x)]

private theorem ab_hom_addN {α : Type} (add : α → α → α) (e0 : α) (neg : α → α)
    (he0_add : ∀ x, add e0 x = x) (hcomm : ∀ x y, add x y = add y x)
    (hassoc : ∀ x y z, add (add x y) z = add x (add y z)) (hneg : ∀ x, add x (neg x) = e0)
    (f : α → α) (hf : ∀ x y, f (add x y) = add (f x) (f y)) (r : Nat) (x : α) :
    f (addN add e0 r x) = addN add e0 r (f x) := by
  induction r with
  | zero => exact ab_hom_e0 add e0 neg he0_add hcomm hassoc hneg f hf
  | succ k ih =>
    change f (add x (addN add e0 k x)) = add (f x) (addN add e0 k (f x))
    rw [hf, ih]

private theorem iterJ_4q {α : Type} (add : α → α → α) (e0 : α) (neg J : α → α)
    (he0_add : ∀ x, add e0 x = x) (hcomm : ∀ x y, add x y = add y x)
    (hassoc : ∀ x y z, add (add x y) z = add x (add y z)) (hneg : ∀ x, add x (neg x) = e0)
    (hJ2 : ∀ x, J (J x) = neg x) (q : Nat) (x : α) :
    iter J (4 * q) x = x := by
  induction q with
  | zero => rfl
  | succ k ih =>
    rw [Nat.mul_succ, Nat.add_comm (4 * k) 4, iter_add, ih]
    change J (J (J (J x))) = x
    rw [hJ2 x, hJ2 (neg x), ab_neg_neg add e0 neg he0_add hcomm hassoc hneg x]

/-- `E_0` (`op x (op z (op y x)) = z`) universally collapses every model to a singleton (ZERO axioms). -/
theorem E0_trivial (α : Type) (op : α → α → α)
    (ax : ∀ x y z : α, op x (op z (op y x)) = z) :
    ∀ x y : α, x = y := by
  intro x y
  let Ainv : α → α := fun u => iterL op x 1 u
  let Binv : α → α := fun u => iterL op x 0 (op u x)
  let add  : α → α → α := fun u v => op (Ainv u) (Binv v)
  let neg  : α → α := fun u => op x (op x (Ainv (Ainv u)))
  let J    : α → α := fun u => add (op x (op x u)) (op x (op x u))
  have hAG :
      (∀ u, add u x = u) ∧ (∀ u, add x u = u) ∧
      (∀ u v, add u v = add v u) ∧ (∀ u v w, add (add u v) w = add u (add v w)) ∧
      (∀ u, add u (neg u) = x) ∧ (∀ u v, op u v = add (op u x) (op x v)) ∧
      (∀ u v, op (add u v) x = add (op u x) (op v x)) ∧
      (∀ u v, op x (add u v) = add (op x u) (op x v)) ∧
      (∀ u, op (op x u) x = op x (op u x)) ∧ (∀ u, add (op u x) (op x u) = u) ∧
      (∀ u v, J (add u v) = add (J u) (J v)) ∧ (∀ u, J (J u) = neg u) ∧
      (∀ u, add (J u) u = add (op x u) (op x u)) ∧
      (∀ u, addN add x 2 u = iter J 0 u) :=
    E2m_abelian_and_gaussian α 0 op x ax
  obtain ⟨hadd_e0, he0_add, hcomm, hassoc, hneg, _, _, _, _, _, _, _, _, hMaster⟩ := hAG
  have hy : add y (add y x) = y := hMaster y
  rw [hadd_e0 y] at hy
  have hyx : add y y = add y x := hy.trans (hadd_e0 y).symm
  exact (ab_cancel_l add x neg he0_add hcomm hassoc hneg y y x hyx).symm

/-- Canonical Fermat-branch modulus `2^(2m+2) + 1`. -/
def fermatMod (m : Nat) : Nat := 2 ^ (2 * m + 2) + 1

/-- Canonical Fermat-branch coefficient `a` for odd `m = 2r + 1`. -/
def fermatCoeffA (r : Nat) : Nat :=
  let m := 2 * r + 1
  match natIsEven r with
  | true  => 2 ^ (2 * m + 1) + 1 - 2 ^ m
  | false => 2 ^ (2 * m + 1) + 1 + 2 ^ m

/-- Canonical Fermat-branch coefficient `b` for odd `m = 2r + 1`. -/
def fermatCoeffB (r : Nat) : Nat :=
  let m := 2 * r + 1
  match natIsEven r with
  | true  => 2 ^ (2 * m + 1) + 1 + 2 ^ m
  | false => 2 ^ (2 * m + 1) + 1 - 2 ^ m

private theorem pow2_le_pow2_of_le {a b : Nat} (h : a ≤ b) : 2 ^ a ≤ 2 ^ b := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih =>
    rw [Nat.pow_succ, Nat.mul_succ, Nat.mul_one]
    exact Nat.le_trans ih (Nat.le_add_right _ _)

/-- **Fermat Tower Characteristic & Unique-Affine Law (ZERO axioms, ALL odd `m = 2r + 1`):**
    In ANY model `(α, op)` of `E_{2(2r+1)}` (finite or infinite), fixing any `e0 : α`, the isotopic
    Abelian group `(α, add, e0)` satisfies `(2^(2m+2) + 1) • x = e0` AND the binary operation is
    **uniquely determined** by integer multiples:
    `op x y = add (addN add e0 (fermatCoeffA r) x) (addN add e0 (fermatCoeffB r) y)`.
    In particular, taking `m = 2^(n-1) - 1` yields the `n`-th Fermat number `F_n = 2^(2^n) + 1`. -/
theorem E2m_odd_fermat_char (α : Type) (r : Nat) (op : α → α → α) (e0 : α)
    (ax : SatisfiesE2m (2 * r + 1) op) :
    let m := 2 * r + 1
    let Ainv : α → α := fun x => iterL op e0 (2 * m + 1) x
    let Binv : α → α := fun x => iterL op e0 (2 * m) (op x e0)
    let add  : α → α → α := fun x y => op (Ainv x) (Binv y)
    (∀ x, addN add e0 (fermatMod m) x = e0) ∧
    (∀ x y, op x y = add (addN add e0 (fermatCoeffA r) x) (addN add e0 (fermatCoeffB r) y)) := by
  let m := 2 * r + 1
  let A    : α → α := fun x => op x e0
  let Ainv : α → α := fun x => iterL op e0 (2 * m + 1) x
  let B    : α → α := fun x => op e0 x
  let Binv : α → α := fun x => iterL op e0 (2 * m) (op x e0)
  let add  : α → α → α := fun x y => op (Ainv x) (Binv y)
  let neg  : α → α := fun x => B (B (Ainv (Ainv x)))
  let J    : α → α := fun x => add (B (B x)) (B (B x))
  have hAG :
      (∀ x, add x e0 = x) ∧ (∀ x, add e0 x = x) ∧
      (∀ x y, add x y = add y x) ∧ (∀ x y z, add (add x y) z = add x (add y z)) ∧
      (∀ x, add x (neg x) = e0) ∧ (∀ x y, op x y = add (A x) (B y)) ∧
      (∀ x y, A (add x y) = add (A x) (A y)) ∧ (∀ x y, B (add x y) = add (B x) (B y)) ∧
      (∀ x, A (B x) = B (A x)) ∧ (∀ x, add (A x) (B x) = x) ∧
      (∀ x y, J (add x y) = add (J x) (J y)) ∧ (∀ x, J (J x) = neg x) ∧
      (∀ x, add (J x) x = add (B x) (B x)) ∧
      (∀ x, addN add e0 (2 ^ (m + 1)) x = iter J m x) :=
    E2m_abelian_and_gaussian α m op e0 ax
  obtain ⟨hadd_e0, he0_add, hcomm, hassoc, hneg, hop_add, _, _, _, hABsum,
          hJhom, hJ2, h2B2, hMaster⟩ := hAG
  have hiterJ_hom : ∀ s x y, iter J s (add x y) = add (iter J s x) (iter J s y) := by
    intro s x y
    induction s with
    | zero => rfl
    | succ k ih => exact (congrArg J ih).trans (hJhom _ _)
  have hChar : ∀ x, addN add e0 (fermatMod m) x = e0 := fun x => by
    have h1 : addN add e0 (2 ^ (2 * m + 2)) x = neg x := by
      have hexp : 2 ^ (2 * m + 2) = 2 ^ (m + 1) * 2 ^ (m + 1) := by
        rw [← natPowAdd]
        have h : (m + 1) + (m + 1) = 2 * m + 2 := by
          rw [Nat.mul_comm 2 m, Nat.mul_succ, Nat.mul_one,
              Nat.add_assoc m 1 (m + 1), Nat.add_comm 1 (m + 1), ← Nat.add_assoc m m 2]
        rw [h]
      have hJ2m : iter J (2 * m) x = neg x := by
        have hm2 : 2 * m = 2 + 4 * r := by
          change 2 * (2 * r + 1) = 2 + 4 * r
          rw [Nat.mul_add, ← natMulAssoc, Nat.add_comm (4 * r) 2]
        rw [hm2, iter_add, iterJ_4q add e0 neg J he0_add hcomm hassoc hneg hJ2 r x]
        exact hJ2 x
      calc addN add e0 (2 ^ (2 * m + 2)) x
          = addN add e0 (2 ^ (m + 1)) (addN add e0 (2 ^ (m + 1)) x) := by
              rw [hexp, ab_addN_mul add e0 he0_add hassoc]
        _ = addN add e0 (2 ^ (m + 1)) (iter J m x) := by rw [hMaster x]
        _ = iter J m (iter J m x) := hMaster (iter J m x)
        _ = iter J (m + m) x := (iter_add J m m x).symm
        _ = iter J (2 * m) x := by
              have h : m + m = 2 * m := by rw [Nat.mul_comm 2 m, Nat.mul_succ, Nat.mul_one]
              rw [h]
        _ = neg x := hJ2m
    change add x (addN add e0 (2 ^ (2 * m + 2)) x) = e0
    rw [h1, hneg x]
  -- Uniqueness of `2 • u = 2 • v → u = v` from odd characteristic `2^(2m+2) + 1`:
  have h2_inj : ∀ u v, add u u = add v v → u = v := fun u v huv => by
    have h2 : ∀ z, addN add e0 2 z = add z z := fun z => by
      change add z (add z e0) = add z z; rw [hadd_e0]
    have hmul : addN add e0 (2 ^ (2 * m + 2)) u = addN add e0 (2 ^ (2 * m + 2)) v := by
      have h2exp : 2 ^ (2 * m + 2) = 2 ^ (2 * m + 1) * 2 := Nat.pow_succ 2 (2 * m + 1)
      rw [h2exp, ab_addN_mul add e0 he0_add hassoc, ab_addN_mul add e0 he0_add hassoc,
          h2 u, h2 v, huv]
    have hu : add u (addN add e0 (2 ^ (2 * m + 2)) u) = e0 := hChar u
    have hv : add v (addN add e0 (2 ^ (2 * m + 2)) v) = e0 := hChar v
    rw [hmul] at hu
    apply ab_cancel_l add e0 neg he0_add hcomm hassoc hneg (addN add e0 (2 ^ (2 * m + 2)) v)
    rw [hcomm _ u, hcomm _ v, hu, hv]
  have hpow_le : 2 ^ m ≤ 2 ^ (2 * m + 1) :=
    pow2_le_pow2_of_le (Nat.le_trans (Nat.le_add_right m m)
      (by rw [Nat.mul_comm 2 m, Nat.mul_succ, Nat.mul_one]; exact Nat.le_succ _))
  have hB_eq : ∀ x, B x = addN add e0 (fermatCoeffB r) x := fun x => by
    apply h2_inj
    rw [← h2B2 x, ab_addN_add add e0 he0_add hassoc]
    cases nat_even_or_odd r with
    | inl hre =>
      obtain ⟨q, hq⟩ := hre
      have hmod : natIsEven r = true := by rw [hq]; exact natIsEven_double q
      have hJm : iter J m x = J x := by
        have hm : m = 1 + 4 * q := by
          change 2 * r + 1 = 1 + 4 * q
          rw [hq, ← natMulAssoc, Nat.add_comm (4 * q) 1]
        rw [hm, iter_add, iterJ_4q add e0 neg J he0_add hcomm hassoc hneg hJ2 q x]
        rfl
      have hJx : J x = addN add e0 (2 ^ (m + 1)) x := (hMaster x).trans hJm |>.symm
      have hbval : fermatCoeffB r = 2 ^ (2 * m + 1) + 1 + 2 ^ m := by
        dsimp only [fermatCoeffB]; rw [hmod]
      have hsum : fermatCoeffB r + fermatCoeffB r = fermatMod m + (2 ^ (m + 1) + 1) := by
        rw [hbval]
        have h1 : 2 ^ (2 * m + 1) + 2 ^ (2 * m + 1) = 2 ^ (2 * m + 2) := by
          rw [Nat.pow_succ 2 (2 * m + 1), Nat.mul_succ _ 1, Nat.mul_one]
        have h2 : 2 ^ m + 2 ^ m = 2 ^ (m + 1) := by
          rw [Nat.pow_succ 2 m, Nat.mul_succ _ 1, Nat.mul_one]
        change (2 ^ (2 * m + 1) + 1 + 2 ^ m) + (2 ^ (2 * m + 1) + 1 + 2 ^ m) =
          (2 ^ (2 * m + 2) + 1) + (2 ^ (m + 1) + 1)
        rw [← h1, ← h2]
        rw [Nat.add_assoc (2 ^ (2 * m + 1) + 1) (2 ^ m),
            Nat.add_comm (2 ^ m) (2 ^ (2 * m + 1) + 1 + 2 ^ m),
            Nat.add_assoc (2 ^ (2 * m + 1) + 1) (2 ^ m) (2 ^ m),
            ← Nat.add_assoc (2 ^ (2 * m + 1) + 1) (2 ^ (2 * m + 1) + 1),
            Nat.add_assoc (2 ^ (2 * m + 1)) 1 (2 ^ (2 * m + 1) + 1),
            Nat.add_comm 1 (2 ^ (2 * m + 1) + 1),
            ← Nat.add_assoc (2 ^ (2 * m + 1)) (2 ^ (2 * m + 1) + 1) 1,
            ← Nat.add_assoc (2 ^ (2 * m + 1)) (2 ^ (2 * m + 1)) 1,
            Nat.add_assoc (2 ^ (2 * m + 1) + 2 ^ (2 * m + 1) + 1) 1 (2 ^ m + 2 ^ m),
            Nat.add_comm 1 (2 ^ m + 2 ^ m)]
      have h1x : addN add e0 1 x = x := hadd_e0 x
      calc add (J x) x
          = add (addN add e0 (2 ^ (m + 1)) x) (addN add e0 1 x) := by rw [hJx, h1x]
        _ = addN add e0 (2 ^ (m + 1) + 1) x := ab_addN_add add e0 he0_add hassoc (2 ^ (m + 1)) 1 x
        _ = add (addN add e0 (fermatMod m) x) (addN add e0 (2 ^ (m + 1) + 1) x) := by
              rw [hChar x, he0_add]
        _ = addN add e0 (fermatMod m + (2 ^ (m + 1) + 1)) x :=
              ab_addN_add add e0 he0_add hassoc (fermatMod m) (2 ^ (m + 1) + 1) x
        _ = addN add e0 (fermatCoeffB r + fermatCoeffB r) x := by rw [← hsum]
    | inr hro =>
      obtain ⟨q, hq⟩ := hro
      have hmod : natIsEven r = false := by rw [hq]; exact natIsEven_double_succ q
      have hJm : iter J m x = neg (J x) := by
        have hm : m = 3 + 4 * q := by
          change 2 * r + 1 = 3 + 4 * q
          rw [hq, Nat.mul_add, ← natMulAssoc, Nat.add_assoc (4 * q) 2 1, Nat.add_comm (4 * q) 3]
        rw [hm, iter_add, iterJ_4q add e0 neg J he0_add hcomm hassoc hneg hJ2 q x]
        change J (J (J x)) = neg (J x)
        exact hJ2 (J x)
      have hJx_neg : add (J x) (addN add e0 (2 ^ (m + 1)) x) = e0 := by
        rw [hMaster x, hJm, hneg (J x)]
      have hbval : fermatCoeffB r = 2 ^ (2 * m + 1) + 1 - 2 ^ m := by
        dsimp only [fermatCoeffB]; rw [hmod]
      have hsum : (fermatCoeffB r + fermatCoeffB r) + 2 ^ (m + 1) = fermatMod m + 1 := by
        rw [hbval]
        have h1 : 2 ^ (2 * m + 1) + 2 ^ (2 * m + 1) = 2 ^ (2 * m + 2) := by
          rw [Nat.pow_succ 2 (2 * m + 1), Nat.mul_succ _ 1, Nat.mul_one]
        have h2 : 2 ^ m + 2 ^ m = 2 ^ (m + 1) := by
          rw [Nat.pow_succ 2 m, Nat.mul_succ _ 1, Nat.mul_one]
        have hsub : (2 ^ (2 * m + 1) + 1 - 2 ^ m) + 2 ^ m = 2 ^ (2 * m + 1) + 1 :=
          natSubAddCancel (Nat.le_trans hpow_le (Nat.le_succ _))
        rw [← h2, ← Nat.add_assoc, Nat.add_assoc (2 ^ (2 * m + 1) + 1 - 2 ^ m),
            hsub, Nat.add_comm (2 ^ (2 * m + 1) + 1 - 2 ^ m),
            Nat.add_assoc (2 ^ (2 * m + 1) + 1), hsub]
        change (2 ^ (2 * m + 1) + 1) + (2 ^ (2 * m + 1) + 1) = (2 ^ (2 * m + 2) + 1) + 1
        rw [← h1, Nat.add_assoc (2 ^ (2 * m + 1)) 1 (2 ^ (2 * m + 1) + 1),
            Nat.add_comm 1 (2 ^ (2 * m + 1) + 1),
            ← Nat.add_assoc (2 ^ (2 * m + 1)) (2 ^ (2 * m + 1) + 1) 1,
            ← Nat.add_assoc (2 ^ (2 * m + 1)) (2 ^ (2 * m + 1)) 1]
      apply ab_cancel_l add e0 neg he0_add hcomm hassoc hneg (addN add e0 (2 ^ (m + 1)) x)
      rw [hcomm (addN add e0 (2 ^ (m + 1)) x) (add (J x) x),
          hassoc (J x) x, hcomm x (addN add e0 (2 ^ (m + 1)) x),
          ← hassoc (J x) (addN add e0 (2 ^ (m + 1)) x) x, hJx_neg, he0_add,
          hcomm (addN add e0 (2 ^ (m + 1)) x), ab_addN_add add e0 he0_add hassoc, hsum,
          ← ab_addN_add add e0 he0_add hassoc (fermatMod m) 1 x, hChar x, he0_add]
      exact (hadd_e0 x).symm
  have hAB_coeff : fermatCoeffA r + fermatCoeffB r = fermatMod m + 1 := by
    have h1 : 2 ^ (2 * m + 1) + 2 ^ (2 * m + 1) = 2 ^ (2 * m + 2) := by
      rw [Nat.pow_succ 2 (2 * m + 1), Nat.mul_succ _ 1, Nat.mul_one]
    have hsub : (2 ^ (2 * m + 1) + 1 - 2 ^ m) + 2 ^ m = 2 ^ (2 * m + 1) + 1 :=
      natSubAddCancel (Nat.le_trans hpow_le (Nat.le_succ _))
    dsimp only [fermatCoeffA, fermatCoeffB]
    cases natIsEven r with
    | true =>
      change (2 ^ (2 * m + 1) + 1 - 2 ^ m) + (2 ^ (2 * m + 1) + 1 + 2 ^ m) = (2 ^ (2 * m + 2) + 1) + 1
      rw [← Nat.add_assoc, Nat.add_comm (2 ^ (2 * m + 1) + 1 - 2 ^ m) (2 ^ (2 * m + 1) + 1),
          Nat.add_assoc (2 ^ (2 * m + 1) + 1), hsub,
          ← h1, Nat.add_assoc (2 ^ (2 * m + 1)) 1 (2 ^ (2 * m + 1) + 1),
          Nat.add_comm 1 (2 ^ (2 * m + 1) + 1),
          ← Nat.add_assoc (2 ^ (2 * m + 1)) (2 ^ (2 * m + 1) + 1) 1,
          ← Nat.add_assoc (2 ^ (2 * m + 1)) (2 ^ (2 * m + 1)) 1]
    | false =>
      change (2 ^ (2 * m + 1) + 1 + 2 ^ m) + (2 ^ (2 * m + 1) + 1 - 2 ^ m) = (2 ^ (2 * m + 2) + 1) + 1
      rw [Nat.add_assoc (2 ^ (2 * m + 1) + 1) (2 ^ m), Nat.add_comm (2 ^ m), hsub,
          ← h1, Nat.add_assoc (2 ^ (2 * m + 1)) 1 (2 ^ (2 * m + 1) + 1),
          Nat.add_comm 1 (2 ^ (2 * m + 1) + 1),
          ← Nat.add_assoc (2 ^ (2 * m + 1)) (2 ^ (2 * m + 1) + 1) 1,
          ← Nat.add_assoc (2 ^ (2 * m + 1)) (2 ^ (2 * m + 1)) 1]
  have hA_eq : ∀ x, A x = addN add e0 (fermatCoeffA r) x := fun x => by
    apply ab_cancel_l add e0 neg he0_add hcomm hassoc hneg (B x)
    rw [hcomm (B x) (A x), hABsum x, hB_eq x, hcomm (addN add e0 (fermatCoeffB r) x),
        ab_addN_add add e0 he0_add hassoc, hAB_coeff,
        ← ab_addN_add add e0 he0_add hassoc (fermatMod m) 1 x, hChar x, he0_add]
    exact (hadd_e0 x).symm
  exact ⟨hChar, fun x y => by rw [hop_add x y, hA_eq x, hB_eq y]⟩

/-- **Characteristic Law for `m = 4q + 2` (ZERO axioms):**
    In ANY model of `E_{8q+4}`, `(2^(4q+3) + 1) • x = e0` and `J (J x) = neg x`
    (for `q = 0`, `E_4` forces `9 • x = e0` and `J² = -id`). -/
theorem E2m_4q2_char (α : Type) (q : Nat) (op : α → α → α) (e0 : α)
    (ax : SatisfiesE2m (4 * q + 2) op) :
    let m := 4 * q + 2
    let Ainv : α → α := fun x => iterL op e0 (2 * m + 1) x
    let Binv : α → α := fun x => iterL op e0 (2 * m) (op x e0)
    let add  : α → α → α := fun x y => op (Ainv x) (Binv y)
    let neg  : α → α := fun x => op e0 (op e0 (Ainv (Ainv x)))
    let J    : α → α := fun x => add (op e0 (op e0 x)) (op e0 (op e0 x))
    (∀ x, addN add e0 (2 ^ (4 * q + 3) + 1) x = e0) ∧
    (∀ x, J (J x) = neg x) := by
  let m := 4 * q + 2
  let Ainv : α → α := fun x => iterL op e0 (2 * m + 1) x
  let Binv : α → α := fun x => iterL op e0 (2 * m) (op x e0)
  let add  : α → α → α := fun x y => op (Ainv x) (Binv y)
  let neg  : α → α := fun x => op e0 (op e0 (Ainv (Ainv x)))
  let J    : α → α := fun x => add (op e0 (op e0 x)) (op e0 (op e0 x))
  have hAG :
      (∀ x, add x e0 = x) ∧ (∀ x, add e0 x = x) ∧
      (∀ x y, add x y = add y x) ∧ (∀ x y z, add (add x y) z = add x (add y z)) ∧
      (∀ x, add x (neg x) = e0) ∧ (∀ x y, op x y = add (op x e0) (op e0 y)) ∧
      (∀ x y, op (add x y) e0 = add (op x e0) (op y e0)) ∧
      (∀ x y, op e0 (add x y) = add (op e0 x) (op e0 y)) ∧
      (∀ x, op (op e0 x) e0 = op e0 (op x e0)) ∧ (∀ x, add (op x e0) (op e0 x) = x) ∧
      (∀ x y, J (add x y) = add (J x) (J y)) ∧ (∀ x, J (J x) = neg x) ∧
      (∀ x, add (J x) x = add (op e0 x) (op e0 x)) ∧
      (∀ x, addN add e0 (2 ^ (m + 1)) x = iter J m x) :=
    E2m_abelian_and_gaussian α m op e0 ax
  obtain ⟨_, he0_add, hcomm, hassoc, hneg, _, _, _, _, _, _, hJ2, _, hMaster⟩ := hAG
  refine ⟨fun x => ?_, hJ2⟩
  have h1 : iter J m x = neg x := by
    have hm : m = 2 + 4 * q := Nat.add_comm (4 * q) 2
    rw [hm, iter_add, iterJ_4q add e0 neg J he0_add hcomm hassoc hneg hJ2 q x]
    exact hJ2 x
  have hMx : addN add e0 (2 ^ (4 * q + 3)) x = neg x := (hMaster x).trans h1
  change add x (addN add e0 (2 ^ (4 * q + 3)) x) = e0
  rw [hMx, hneg x]

/-- **Mersenne Tower Characteristic Law (ZERO axioms, ALL `q : Nat`):**
    In ANY model of `E_{8q}`, the isotopic Abelian group satisfies
    `(2^(4q+1) - 1) • x = e0` (the Mersenne number `M_{4q+1}`) AND `J (J x) = neg x`. -/
theorem E2m_mersenne_char (α : Type) (q : Nat) (op : α → α → α) (e0 : α)
    (ax : SatisfiesE2m (4 * q) op) :
    let m := 4 * q
    let Ainv : α → α := fun x => iterL op e0 (2 * m + 1) x
    let Binv : α → α := fun x => iterL op e0 (2 * m) (op x e0)
    let add  : α → α → α := fun x y => op (Ainv x) (Binv y)
    let neg  : α → α := fun x => op e0 (op e0 (Ainv (Ainv x)))
    let J    : α → α := fun x => add (op e0 (op e0 x)) (op e0 (op e0 x))
    (∀ x, addN add e0 (2 ^ (4 * q + 1) - 1) x = e0) ∧
    (∀ x, J (J x) = neg x) := by
  let m := 4 * q
  let Ainv : α → α := fun x => iterL op e0 (2 * m + 1) x
  let Binv : α → α := fun x => iterL op e0 (2 * m) (op x e0)
  let add  : α → α → α := fun x y => op (Ainv x) (Binv y)
  let neg  : α → α := fun x => op e0 (op e0 (Ainv (Ainv x)))
  let J    : α → α := fun x => add (op e0 (op e0 x)) (op e0 (op e0 x))
  have hAG :
      (∀ x, add x e0 = x) ∧ (∀ x, add e0 x = x) ∧
      (∀ x y, add x y = add y x) ∧ (∀ x y z, add (add x y) z = add x (add y z)) ∧
      (∀ x, add x (neg x) = e0) ∧ (∀ x y, op x y = add (op x e0) (op e0 y)) ∧
      (∀ x y, op (add x y) e0 = add (op x e0) (op y e0)) ∧
      (∀ x y, op e0 (add x y) = add (op e0 x) (op e0 y)) ∧
      (∀ x, op (op e0 x) e0 = op e0 (op x e0)) ∧ (∀ x, add (op x e0) (op e0 x) = x) ∧
      (∀ x y, J (add x y) = add (J x) (J y)) ∧ (∀ x, J (J x) = neg x) ∧
      (∀ x, add (J x) x = add (op e0 x) (op e0 x)) ∧
      (∀ x, addN add e0 (2 ^ (m + 1)) x = iter J m x) :=
    E2m_abelian_and_gaussian α m op e0 ax
  obtain ⟨hadd_e0, he0_add, hcomm, hassoc, hneg, _, _, _, _, _, _, hJ2, _, hMaster⟩ := hAG
  refine ⟨fun x => ?_, hJ2⟩
  have h1 : iter J m x = x := iterJ_4q add e0 neg J he0_add hcomm hassoc hneg hJ2 q x
  have hMx : addN add e0 (2 ^ (4 * q + 1)) x = x := (hMaster x).trans h1
  have hpos : 1 ≤ 2 ^ (4 * q + 1) := pow2_le_pow2_of_le (Nat.zero_le _)
  have hsplit : (2 ^ (4 * q + 1) - 1) + 1 = 2 ^ (4 * q + 1) := natSubAddCancel hpos
  rw [← hsplit, ← ab_addN_add add e0 he0_add hassoc] at hMx
  have h1x : addN add e0 1 x = x := hadd_e0 x
  rw [h1x, hcomm] at hMx
  exact ab_cancel_l add e0 neg he0_add hcomm hassoc hneg x _ e0 (hMx.trans (hadd_e0 x).symm)

/-! ### Part II — Constructive Zero-Mathlib Number Theory, Coset Quotients & Infinite-Tower Spectra -/

private def natEqBool : Nat → Nat → Bool
  | 0, 0         => true
  | m + 1, n + 1 => natEqBool m n
  | _, _         => false

private theorem natEqBool_refl (k : Nat) : natEqBool k k = true := by
  induction k with
  | zero => rfl
  | succ _ ih => exact ih

private theorem natEqBool_eq {a b : Nat} : natEqBool a b = true → a = b := by
  induction a generalizing b with
  | zero =>
    cases b with
    | zero => intro _; rfl
    | succ _ => intro h; cases h
  | succ _ ih =>
    cases b with
    | zero => intro h; cases h
    | succ _ => intro h; exact congrArg Nat.succ (ih h)

private theorem finEq_of_natEqBool {n : Nat} {a b : Fin n} (h : natEqBool a.val b.val = true) :
    a = b :=
  Fin.ext (natEqBool_eq h)

private def listGet {α : Type} : (xs : List α) → Fin xs.length → α
  | x :: _, ⟨0, _⟩ => x
  | _ :: xs, ⟨k + 1, hk⟩ => listGet xs ⟨k, Nat.lt_of_succ_lt_succ hk⟩
  | [], ⟨_, hk⟩ => absurd hk (Nat.not_lt_zero _)

private theorem div_lt_of_lt_mul {d x m : Nat} (hd : 0 < d) (h : x < m * d) : x / d < m := by
  cases Nat.lt_or_ge (x / d) m with
  | inl hlt => exact hlt
  | inr hge =>
    have h1 : m * d ≤ (x / d) * d := Nat.mul_le_mul_right d hge
    have h2 : (x / d) * d ≤ x := by
      have hda : d * (x / d) + x % d = x := Nat.div_add_mod x d
      rw [Nat.mul_comm (x / d) d]
      exact Nat.le_trans (Nat.le_add_right (d * (x / d)) (x % d)) (Nat.le_of_eq hda)
    have _ := hd
    exact absurd (Nat.lt_of_lt_of_le h (Nat.le_trans h1 h2)) (Nat.lt_irrefl x)

private theorem mul_add_div_eq {d : Nat} (hd : 0 < d) (q r : Nat) (hr : r < d) :
    (q * d + r) / d = q := by
  let Q := (q * d + r) / d
  let R := (q * d + r) % d
  have heq : d * Q + R = q * d + r := Nat.div_add_mod (q * d + r) d
  have hR : R < d := Nat.mod_lt _ hd
  cases Nat.lt_or_ge Q q with
  | inl hlt =>
    have h1 : d * Q + R < d * (Q + 1) :=
      Nat.lt_of_lt_of_eq (Nat.add_lt_add_left hR (d * Q)) (Nat.mul_succ d Q).symm
    have h2 : d * (Q + 1) ≤ d * q := Nat.mul_le_mul_left d hlt
    have h3 : d * q ≤ q * d + r := by rw [Nat.mul_comm]; exact Nat.le_add_right _ _
    have hlt' : d * Q + R < q * d + r := Nat.lt_of_lt_of_le h1 (Nat.le_trans h2 h3)
    rw [heq] at hlt'; exact absurd hlt' (Nat.lt_irrefl _)
  | inr hge =>
    cases Nat.eq_or_lt_of_le hge with
    | inl hEq => exact hEq.symm
    | inr hgt =>
      have h1 : d * q + r < d * (q + 1) :=
        Nat.lt_of_lt_of_eq (Nat.add_lt_add_left hr (d * q)) (Nat.mul_succ d q).symm
      have h2 : d * (q + 1) ≤ d * Q := Nat.mul_le_mul_left d hgt
      have h3 : d * Q ≤ d * Q + R := Nat.le_add_right _ _
      have hlt' : q * d + r < d * Q + R := by
        rw [Nat.mul_comm q d]
        exact Nat.lt_of_lt_of_le h1 (Nat.le_trans h2 h3)
      rw [heq] at hlt'; exact absurd hlt' (Nat.lt_irrefl _)

private theorem mul_add_mod_eq {d : Nat} (q r : Nat) (hr : r < d) :
    (q * d + r) % d = r := by
  rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]

private theorem scanDup {n : Nat} (g : Fin (n + 1) → Fin n) (m : Nat) (hk : m < n) :
    ∀ r : Nat, r ≤ m →
    (∃ i : Fin n, i.val < r ∧ g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ = g ⟨m, Nat.lt_succ_of_lt hk⟩) ∨
    (∀ i : Fin n, i.val < r → g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ ≠ g ⟨m, Nat.lt_succ_of_lt hk⟩) := by
  intro r hr
  induction r with
  | zero => exact Or.inr fun _ hi => absurd hi (Nat.not_lt_zero _)
  | succ r' ih =>
    have hr'lt : r' < n := Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.lt_succ_self r') hr) (Nat.le_of_lt hk)
    cases hbeq : natEqBool (g ⟨r', Nat.lt_succ_of_lt hr'lt⟩).val (g ⟨m, Nat.lt_succ_of_lt hk⟩).val with
    | true => exact Or.inl ⟨⟨r', hr'lt⟩, Nat.lt_succ_self r', finEq_of_natEqBool hbeq⟩
    | false =>
      cases ih (Nat.le_of_lt hr) with
      | inl hex =>
        obtain ⟨i, hi, heq⟩ := hex
        exact Or.inl ⟨i, Nat.lt_succ_of_lt hi, heq⟩
      | inr hno =>
        refine Or.inr fun i hi heq => ?_
        cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with
        | inl hir =>
          have hiEq : (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (n + 1)) = ⟨r', Nat.lt_succ_of_lt hr'lt⟩ := Fin.ext hir
          rw [hiEq] at heq
          have hb : natEqBool (g ⟨r', Nat.lt_succ_of_lt hr'lt⟩).val (g ⟨m, Nat.lt_succ_of_lt hk⟩).val = true := by
            rw [heq]; exact natEqBool_refl _
          rw [hbeq] at hb; cases hb
        | inr hlt => exact hno i hlt heq

private theorem findDupAux {n : Nat} (g : Fin (n + 1) → Fin n) :
    ∀ k : Nat, k ≤ n →
    (∃ i j : Fin n, i.val < k ∧ j.val < k ∧ i.val < j.val ∧
      g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ = g ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) ∨
    (∀ i j : Fin n, i.val < k → j.val < k →
      g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ = g ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ → i = j) := by
  intro k hk
  induction k with
  | zero => exact Or.inr fun _ _ hi => absurd hi (Nat.not_lt_zero _)
  | succ m ih =>
    cases ih (Nat.le_of_lt hk) with
    | inl hdup =>
      obtain ⟨i, j, hi, hj, hij, heq⟩ := hdup
      exact Or.inl ⟨i, j, Nat.lt_succ_of_lt hi, Nat.lt_succ_of_lt hj, hij, heq⟩
    | inr hinj =>
      cases scanDup g m hk m (Nat.le_refl m) with
      | inl hex =>
        obtain ⟨i, him, heq⟩ := hex
        exact Or.inl ⟨i, ⟨m, hk⟩, Nat.lt_succ_of_lt him, Nat.lt_succ_self m, him, heq⟩
      | inr hno =>
        refine Or.inr fun i j hi hj heq => ?_
        cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with
        | inl him =>
          cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with
          | inl hjm => exact Fin.ext (him.trans hjm.symm)
          | inr hjl =>
            have h1 : g ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ = g ⟨m, Nat.lt_succ_of_lt hk⟩ := by
              rw [← heq]; exact congrArg g (Fin.ext him)
            exact absurd h1 (hno j hjl)
        | inr hil =>
          cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with
          | inl hjm =>
            have h1 : g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ = g ⟨m, Nat.lt_succ_of_lt hk⟩ := by
              rw [heq]; exact congrArg g (Fin.ext hjm)
            exact absurd h1 (hno i hil)
          | inr hjl => exact hinj i j hil hjl heq

private theorem fin_pigeonhole {n : Nat} (g : Fin (n + 1) → Fin n) :
    ∃ i j : Fin (n + 1), i.val < j.val ∧ g i = g j := by
  cases findDupAux g n (Nat.le_refl n) with
  | inl hdup =>
    obtain ⟨i, j, _, _, hij, heq⟩ := hdup
    exact ⟨⟨i.val, Nat.lt_succ_of_lt i.isLt⟩, ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩, hij, heq⟩
  | inr hinj =>
    let h : Fin n → Fin n := fun i => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
    have hh_inj : ∀ a b : Fin n, h a = h b → a = b := fun a b hab => hinj a b a.isLt b.isLt hab
    obtain ⟨i, hi⟩ := fin_injective_surjective hh_inj (g ⟨n, Nat.lt_succ_self n⟩)
    exact ⟨⟨i.val, Nat.lt_succ_of_lt i.isLt⟩, ⟨n, Nat.lt_succ_self n⟩, i.isLt, hi⟩

private theorem fin_inj_le {a b : Nat} (f : Fin a → Fin b)
    (hinj : ∀ x y : Fin a, f x = f y → x = y) : a ≤ b := by
  cases Nat.lt_or_ge b a with
  | inr hle => exact hle
  | inl hgt =>
    have hle : b + 1 ≤ a := hgt
    let g : Fin (b + 1) → Fin b := fun i => f ⟨i.val, Nat.lt_of_lt_of_le i.isLt hle⟩
    obtain ⟨i, j, hij, heq⟩ := fin_pigeonhole g
    have hEq := hinj ⟨i.val, Nat.lt_of_lt_of_le i.isLt hle⟩ ⟨j.val, Nat.lt_of_lt_of_le j.isLt hle⟩ heq
    exact absurd (congrArg Fin.val hEq) (Nat.ne_of_lt hij)

private theorem fin_bij_eq {a b : Nat} (f : Fin a → Fin b) (g : Fin b → Fin a)
    (hfg : ∀ y : Fin b, f (g y) = y) (hgf : ∀ x : Fin a, g (f x) = x) : a = b := by
  have hf_inj : ∀ x y : Fin a, f x = f y → x = y := fun x y h => by
    calc x = g (f x) := (hgf x).symm
         _ = g (f y) := congrArg g h
         _ = y       := hgf y
  have hg_inj : ∀ x y : Fin b, g x = g y → x = y := fun x y h => by
    calc x = f (g x) := (hfg x).symm
         _ = f (g y) := congrArg f h
         _ = y       := hfg y
  exact Nat.le_antisymm (fin_inj_le f hf_inj) (fin_inj_le g hg_inj)

private def findPreimageAux {n : Nat} (f : Fin n → Fin n) (y : Fin n) :
    (k : Nat) → k ≤ n → Option (Fin n)
  | 0, _ => none
  | k + 1, hk =>
    match natEqBool (f ⟨k, hk⟩).val y.val with
    | true  => some ⟨k, hk⟩
    | false => findPreimageAux f y k (Nat.le_of_lt hk)

private theorem findPreimageAux_some {n : Nat} (f : Fin n → Fin n) (y : Fin n)
    (k : Nat) (hk : k ≤ n) {x : Fin n} (h : findPreimageAux f y k hk = some x) :
    f x = y := by
  induction k with
  | zero => cases h
  | succ m ih =>
    change (match natEqBool (f ⟨m, hk⟩).val y.val with
            | true  => some ⟨m, hk⟩
            | false => findPreimageAux f y m (Nat.le_of_lt hk)) = some x at h
    cases heq : natEqBool (f ⟨m, hk⟩).val y.val with
    | true => rw [heq] at h; cases h; exact finEq_of_natEqBool heq
    | false => rw [heq] at h; exact ih (Nat.le_of_lt hk) h

private theorem findPreimageAux_exists {n : Nat} (f : Fin n → Fin n) (y : Fin n)
    (k : Nat) (hk : k ≤ n) (hex : ∃ x : Fin n, x.val < k ∧ f x = y) :
    ∃ x : Fin n, findPreimageAux f y k hk = some x := by
  induction k with
  | zero => obtain ⟨_, hx, _⟩ := hex; cases hx
  | succ m ih =>
    change ∃ x : Fin n, (match natEqBool (f ⟨m, hk⟩).val y.val with
            | true  => some ⟨m, hk⟩
            | false => findPreimageAux f y m (Nat.le_of_lt hk)) = some x
    cases heq : natEqBool (f ⟨m, hk⟩).val y.val with
    | true => exact ⟨⟨m, hk⟩, rfl⟩
    | false =>
      have hex' : ∃ x : Fin n, x.val < m ∧ f x = y := by
        obtain ⟨x, hlt, hfx⟩ := hex
        have hne : x.val ≠ m := fun hxm => by
          have hxEq : x = ⟨m, hk⟩ := Fin.ext hxm
          rw [hxEq] at hfx
          have hb : natEqBool (f ⟨m, hk⟩).val y.val = true := by rw [hfx]; exact natEqBool_refl y.val
          rw [heq] at hb; cases hb
        exact ⟨x, Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hlt) hne, hfx⟩
      exact ih (Nat.le_of_lt hk) hex'

private def finInv {n : Nat} (f : Fin n → Fin n) (y : Fin n) : Fin n :=
  match findPreimageAux f y n (Nat.le_refl n) with
  | some x => x
  | none   => y

private theorem finInv_right {n : Nat} {f : Fin n → Fin n}
    (hinj : ∀ a b : Fin n, f a = f b → a = b) (y : Fin n) :
    f (finInv f y) = y := by
  have hsurj := fin_injective_surjective hinj
  obtain ⟨x0, hx0⟩ := hsurj y
  obtain ⟨x, hx⟩ := findPreimageAux_exists f y n (Nat.le_refl n) ⟨x0, x0.isLt, hx0⟩
  unfold finInv
  rw [hx]
  exact findPreimageAux_some f y n (Nat.le_refl n) hx

private theorem finInv_left {n : Nat} {f : Fin n → Fin n}
    (hinj : ∀ a b : Fin n, f a = f b → a = b) (x : Fin n) :
    finInv f (f x) = x :=
  hinj _ _ (finInv_right hinj (f x))

/-! #### Constructive Primality Checker, Bézout Inverse, Fermat's Little Theorem & Euler's Criterion -/

private def checkTrialDivRange (p lo : Nat) : Nat → Bool
  | 0 =>
    match Nat.blt p (lo * lo) with
    | true  => true
    | false =>
      match natEqBool (p % lo) 0 with
      | true  => false
      | false => true
  | depth + 1 =>
    checkTrialDivRange p lo depth && checkTrialDivRange p (lo + 2 ^ depth) depth

private theorem checkTrialDivRange_sound (p : Nat) :
    ∀ (depth lo : Nat), checkTrialDivRange p lo depth = true →
    ∀ k : Nat, lo ≤ k → k < lo + 2 ^ depth → k * k ≤ p → p % k ≠ 0 := by
  intro depth
  induction depth with
  | zero =>
    intro lo hchk k hlo hklt hk2
    have hkl : k = lo := Nat.le_antisymm (Nat.le_of_lt_succ hklt) hlo
    rw [hkl] at hk2 ⊢
    dsimp only [checkTrialDivRange] at hchk
    cases hlt : Nat.blt p (lo * lo) with
    | true =>
      exact absurd (Nat.lt_of_lt_of_le (Nat.blt_eq.mp hlt) hk2) (Nat.lt_irrefl p)
    | false =>
      rw [hlt] at hchk
      cases hmod : natEqBool (p % lo) 0 with
      | true => rw [hmod] at hchk; cases hchk
      | false =>
        intro h0; rw [h0] at hmod; cases hmod
  | succ d ih =>
    intro lo hchk k hlo hklt hk2
    dsimp only [checkTrialDivRange] at hchk
    cases hL : checkTrialDivRange p lo d with
    | false => rw [hL] at hchk; cases hchk
    | true =>
      rw [hL] at hchk
      cases Nat.lt_or_ge k (lo + 2 ^ d) with
      | inl hlt1 => exact ih lo hL k hlo hlt1 hk2
      | inr hge1 =>
        have hklt2 : k < (lo + 2 ^ d) + 2 ^ d := by
          have h2 : 2 ^ d + 2 ^ d = 2 ^ (d + 1) := by
            rw [Nat.pow_succ 2 d, Nat.mul_succ _ 1, Nat.mul_one]
          rw [Nat.add_assoc, h2]
          exact hklt
        exact ih (lo + 2 ^ d) hchk k hge1 hklt2 hk2

private theorem prime_of_trial_div (p depth : Nat) (h2 : 2 ≤ p)
    (hlim : p < (2 + 2 ^ depth) * (2 + 2 ^ depth)) (hchk : checkTrialDivRange p 2 depth = true) :
    IsPrimeSpec p := by
  refine ⟨h2, fun k hk2 hk2p => ?_⟩
  cases Nat.lt_or_ge k (2 + 2 ^ depth) with
  | inl hlt => exact checkTrialDivRange_sound p depth 2 hchk k hk2 hlt hk2p
  | inr hge =>
    have hsq : (2 + 2 ^ depth) * (2 + 2 ^ depth) ≤ k * k := Nat.mul_le_mul hge hge
    exact absurd (Nat.lt_of_lt_of_le hlim (Nat.le_trans hsq hk2p)) (Nat.lt_irrefl p)

private theorem prime_no_proper_div {p : Nat} (hp : IsPrimeSpec p) {d : Nat}
    (hd2 : 2 ≤ d) (hdp : d < p) : p % d ≠ 0 := by
  intro hmod
  let q := p / d
  have hmul : d * q = p := by
    have h := Nat.div_add_mod p d
    rw [hmod, Nat.add_zero] at h
    exact h
  have hq2 : 2 ≤ q := by
    cases hq : q with
    | zero => rw [hq, Nat.mul_zero] at hmul; rw [← hmul] at hp; cases hp.1
    | succ q' =>
      cases q' with
      | zero => rw [hq, Nat.mul_one] at hmul; exact absurd hmul (Nat.ne_of_lt hdp)
      | succ _ => exact Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le _))
  cases Nat.lt_or_ge q d with
  | inr hdq =>
    have hd2_le : d * d ≤ p := by
      rw [← hmul]; exact Nat.mul_le_mul_left d hdq
    exact hp.2 d hd2 hd2_le hmod
  | inl hqd =>
    have hq2_le : q * q ≤ p := by
      rw [← hmul, Nat.mul_comm d q]; exact Nat.mul_le_mul_left q (Nat.le_of_lt hqd)
    have hqmod : p % q = 0 := by
      rw [← hmul, Nat.mul_mod_left]
    exact hp.2 q hq2 hq2_le hqmod

private theorem mod_add_cancel_right {p : Nat} (a b : Nat) (hb : b < p) :
    ((a + (p - b)) + b) % p = a % p := by
  rw [Nat.add_assoc, Nat.sub_add_cancel (Nat.le_of_lt hb), Nat.add_mod, Nat.mod_self,
      Nat.add_zero, Nat.mod_mod]

private theorem prime_mod_inv {p : Nat} (hp : IsPrimeSpec p) :
    ∀ k : Nat, 0 < k → k < p → ∃ u : Nat, u < p ∧ (u * k) % p = 1 := by
  have hp_pos : 0 < p := Nat.lt_of_lt_of_le (by decide) hp.1
  have hstrong : ∀ m k : Nat, k ≤ m → 0 < k → k < p → ∃ u : Nat, u < p ∧ (u * k) % p = 1 := by
    intro m
    induction m with
    | zero =>
      intro k hkm hkpos _
      exact absurd (Nat.lt_of_lt_of_le hkpos hkm) (Nat.lt_irrefl 0)
    | succ m' ih =>
      intro k hkm hkpos hkp
      cases Nat.eq_or_lt_of_le hkpos with
      | inl hk1 =>
        refine ⟨1, Nat.lt_of_lt_of_le (by decide) hp.1, ?_⟩
        rw [← hk1, Nat.mul_one, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (by decide) hp.1)]
      | inr hk2 =>
        let q := p / k
        let r := p % k
        have hr_ne : r ≠ 0 := prime_no_proper_div hp hk2 hkp
        have hr_pos : 0 < r := Nat.pos_of_ne_zero hr_ne
        have hr_lt_k : r < k := Nat.mod_lt p hkpos
        have hr_le : r ≤ m' := Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hr_lt_k hkm)
        have hr_lt_p : r < p := Nat.lt_trans hr_lt_k hkp
        obtain ⟨v, _, hvr⟩ := ih r hr_le hr_pos hr_lt_p
        let c := (v * q) % p
        let u := (p - c) % p
        have hc_lt : c < p := Nat.mod_lt _ hp_pos
        have hu_lt : u < p := Nat.mod_lt _ hp_pos
        have huc : (u + v * q) % p = 0 := by
          have h1 : ((p - c) + c) % p = ((p - c) % p + c % p) % p := Nat.add_mod (p - c) c p
          have hcm : c % p = c := Nat.mod_eq_of_lt hc_lt
          rw [hcm] at h1
          rw [Nat.add_mod u (v * q) p]
          change (((p - c) % p) % p + c) % p = 0
          rw [Nat.mod_mod, ← h1, Nat.sub_add_cancel (Nat.le_of_lt hc_lt), Nat.mod_self]
        have hmul_eq : (u + v * q) * k + v * r = u * k + v * p := by
          have hdiv : q * k + r = p := by rw [Nat.mul_comm q k]; exact Nat.div_add_mod p k
          rw [Nat.add_mul, Nat.add_assoc, Nat.mul_assoc v q k, ← Nat.mul_add v (q * k) r, hdiv]
        have huk : (u * k) % p = 1 := by
          have h1 : (u * k) % p = (u * k + v * p) % p := by
            rw [Nat.add_mod, Nat.mul_mod_left, Nat.add_zero, Nat.mod_mod]
          rw [h1, ← hmul_eq, Nat.add_mod, Nat.mul_mod (u + v * q) k p, huc, Nat.zero_mul,
              Nat.zero_mod, Nat.zero_add, hvr, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (by decide) hp.1)]
        exact ⟨u, hu_lt, huk⟩
  intro k hkpos hkp
  exact hstrong k k (Nat.le_refl k) hkpos hkp

/-! #### Constructive Fermat's Little Theorem & Euler's Criterion (`p ≡ 3 (mod 4)`) -/

private def natFact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * natFact n

private def natChoose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => natChoose n k + natChoose n (k + 1)

private theorem natChoose_zero (n : Nat) : natChoose n 0 = 1 := by
  cases n <;> rfl

private theorem natChoose_self (n : Nat) : natChoose n n = 1 := by
  induction n with
  | zero => rfl
  | succ k ih =>
    have hgt : ∀ m r, m < r → natChoose m r = 0 := by
      intro m
      induction m with
      | zero => intro r hr; cases r with | zero => cases hr | succ _ => rfl
      | succ m' ihm =>
        intro r hr
        cases r with
        | zero => cases hr
        | succ r' =>
          dsimp only [natChoose]
          rw [ihm r' (Nat.lt_of_succ_lt_succ hr), ihm (r' + 1) (Nat.lt_succ_of_lt (Nat.lt_of_succ_lt_succ hr))]
    dsimp only [natChoose]
    rw [ih, hgt k (k + 1) (Nat.lt_succ_self k)]

private theorem natChoose_mul_fact :
    ∀ (n k : Nat), k ≤ n → natChoose n k * natFact k * natFact (n - k) = natFact n := by
  intro n
  induction n with
  | zero =>
    intro k hk
    cases k with
    | zero => rfl
    | succ _ => cases hk
  | succ m ih =>
    intro k hk
    cases k with
    | zero =>
      dsimp only [natChoose]
      rw [Nat.sub_zero, Nat.one_mul]
      change 1 * natFact (m + 1) = natFact (m + 1)
      rw [Nat.one_mul]
    | succ r =>
      cases Nat.eq_or_lt_of_le hk with
      | inl heq =>
        rw [heq, natChoose_self, Nat.sub_self]
        dsimp only [natFact]
        rw [Nat.one_mul, Nat.mul_one]
      | inr hlt =>
        have hr_le : r ≤ m := Nat.le_of_lt_succ (Nat.lt_of_lt_of_le (Nat.lt_succ_self r) hk)
        have hr1_le : r + 1 ≤ m := Nat.le_of_lt_succ hlt
        have hsub : m + 1 - (r + 1) = m - r := Nat.succ_sub_succ m r
        have hsub2 : m - r = (m - (r + 1)) + 1 := by
          have h1 : (m - (r + 1)) + (r + 1) = m := Nat.sub_add_cancel hr1_le
          have h2 : ((m - (r + 1)) + 1) + r = m := by
            rw [Nat.add_assoc, Nat.add_comm 1 r]; exact h1
          have h3 : (m - r) + r = m := Nat.sub_add_cancel hr_le
          exact Nat.add_right_cancel (h3.trans h2.symm)
        dsimp only [natChoose]
        rw [hsub, Nat.add_mul, Nat.add_mul]
        have t1 : natChoose m r * natFact (r + 1) * natFact (m - r) = (r + 1) * natFact m := by
          dsimp only [natFact]
          calc natChoose m r * ((r + 1) * natFact r) * natFact (m - r)
              = (r + 1) * (natChoose m r * natFact r * natFact (m - r)) := by
                  rw [Nat.mul_left_comm (natChoose m r) (r + 1) (natFact r),
                      Nat.mul_assoc (r + 1)]
            _ = (r + 1) * natFact m := congrArg ((r + 1) * ·) (ih r hr_le)
        have t2 : natChoose m (r + 1) * natFact (r + 1) * natFact (m - r) = (m - r) * natFact m := by
          rw [hsub2]
          dsimp only [natFact]
          calc natChoose m (r + 1) * natFact (r + 1) * ((m - (r + 1) + 1) * natFact (m - (r + 1)))
              = (m - (r + 1) + 1) * (natChoose m (r + 1) * natFact (r + 1) * natFact (m - (r + 1))) := by
                  rw [Nat.mul_left_comm (natChoose m (r + 1) * natFact (r + 1))
                        (m - (r + 1) + 1) (natFact (m - (r + 1)))]
            _ = (m - (r + 1) + 1) * natFact m := congrArg ((m - (r + 1) + 1) * ·) (ih (r + 1) hr1_le)
        rw [t1, t2, ← Nat.add_mul, Nat.add_comm (r + 1) (m - r),
            ← Nat.add_assoc (m - r) r 1, Nat.sub_add_cancel hr_le]
        rfl

private theorem fact_mod_inv {p : Nat} (hp : IsPrimeSpec p) :
    ∀ m : Nat, m < p → ∃ u : Nat, (u * natFact m) % p = 1 := by
  intro m
  induction m with
  | zero =>
    intro _
    exact ⟨1, by rw [Nat.one_mul]; exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (by decide) hp.1)⟩
  | succ k ih =>
    intro hk
    obtain ⟨u1, hu1⟩ := ih (Nat.lt_of_succ_lt hk)
    obtain ⟨u2, _, hu2⟩ := prime_mod_inv hp (k + 1) (Nat.zero_lt_succ k) hk
    refine ⟨u1 * u2, ?_⟩
    dsimp only [natFact]
    have hassoc : (u1 * u2) * ((k + 1) * natFact k) = (u2 * (k + 1)) * (u1 * natFact k) := by
      rw [Nat.mul_assoc u1 u2, ← Nat.mul_assoc u2 (k + 1) (natFact k),
          Nat.mul_left_comm u1 (u2 * (k + 1)) (natFact k)]
    rw [hassoc, Nat.mul_mod, hu2, hu1, Nat.one_mul,
        Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (by decide) hp.1)]

private theorem choose_prime_mod_zero {p : Nat} (hp : IsPrimeSpec p) {k : Nat}
    (hk0 : 0 < k) (hkp : k < p) : natChoose p k % p = 0 := by
  have h1 := natChoose_mul_fact p k (Nat.le_of_lt hkp)
  have hsub_lt : p - k < p := Nat.sub_lt (Nat.lt_of_lt_of_le (by decide) hp.1) hk0
  obtain ⟨u1, hu1⟩ := fact_mod_inv hp k hkp
  obtain ⟨u2, hu2⟩ := fact_mod_inv hp (p - k) hsub_lt
  have hfact_p : natFact p % p = 0 := by
    cases hpeq : p with
    | zero => rw [hpeq] at hp; cases hp.1
    | succ pm =>
      dsimp only [natFact]
      rw [Nat.mul_mod_right]
  have hprod0 : (natChoose p k * natFact k * natFact (p - k)) % p = 0 := by
    rw [h1]; exact hfact_p
  calc natChoose p k % p
      = ((natChoose p k % p) * 1 * 1) % p := by rw [Nat.mul_one, Nat.mul_one, Nat.mod_mod]
    _ = ((natChoose p k % p) * ((u1 * natFact k) % p) * ((u2 * natFact (p - k)) % p)) % p := by
          rw [hu1, hu2]
    _ = (natChoose p k * (u1 * natFact k) * (u2 * natFact (p - k))) % p := by
          rw [Nat.mul_mod (natChoose p k * (u1 * natFact k)) (u2 * natFact (p - k)) p,
              Nat.mul_mod (natChoose p k) (u1 * natFact k) p,
              Nat.mul_mod (natChoose p k % p * (u1 * natFact k % p)) (u2 * natFact (p - k) % p) p,
              Nat.mod_mod]
    _ = ((u1 * u2) * (natChoose p k * natFact k * natFact (p - k))) % p := by
          have heq : natChoose p k * (u1 * natFact k) * (u2 * natFact (p - k)) =
              (u1 * u2) * (natChoose p k * natFact k * natFact (p - k)) := by
            rw [Nat.mul_left_comm (natChoose p k) u1 (natFact k),
                Nat.mul_assoc u1 (natChoose p k * natFact k) (u2 * natFact (p - k)),
                Nat.mul_left_comm (natChoose p k * natFact k) u2 (natFact (p - k)),
                ← Nat.mul_assoc u1 u2, Nat.mul_assoc (natChoose p k) (natFact k) (natFact (p - k)),
                ← Nat.mul_assoc (natChoose p k) (natFact k) (natFact (p - k))]
          rw [heq]
    _ = (((u1 * u2) % p) * ((natChoose p k * natFact k * natFact (p - k)) % p)) % p :=
          Nat.mul_mod _ _ p
    _ = 0 := by rw [hprod0, Nat.mul_zero, Nat.zero_mod]

private def binomSum (a n : Nat) : Nat → Nat
  | 0 => natChoose n 0
  | k + 1 => binomSum a n k + natChoose n (k + 1) * a ^ (k + 1)

private theorem binomSum_succ_n (a n : Nat) :
    ∀ k : Nat, binomSum a (n + 1) k + natChoose n k * a ^ (k + 1) =
      (a + 1) * binomSum a n k := by
  intro k
  induction k with
  | zero =>
    dsimp only [binomSum]
    rw [natChoose_zero (n + 1), natChoose_zero n, Nat.pow_succ, Nat.pow_zero,
        Nat.one_mul, Nat.one_mul, Nat.mul_one, Nat.add_comm]
  | succ r ih =>
    dsimp only [binomSum, natChoose]
    rw [Nat.mul_add (a + 1), ← ih, Nat.add_mul (natChoose n r) (natChoose n (r + 1))]
    have hpow : a * (natChoose n (r + 1) * a ^ (r + 1)) = natChoose n (r + 1) * a ^ (r + 2) := by
      rw [Nat.mul_left_comm a (natChoose n (r + 1)) (a ^ (r + 1)), Nat.mul_comm a (a ^ (r + 1))]
      rfl
    rw [Nat.add_mul a 1 (natChoose n (r + 1) * a ^ (r + 1)), Nat.one_mul, hpow]
    rw [← Nat.add_assoc (binomSum a (n + 1) r) (natChoose n r * a ^ (r + 1)),
        Nat.add_assoc (binomSum a (n + 1) r + natChoose n r * a ^ (r + 1)),
        Nat.add_comm (natChoose n (r + 1) * a ^ (r + 1))]

private theorem pow_add_one_eq_binomSum (a n : Nat) : (a + 1) ^ n = binomSum a n n := by
  induction n with
  | zero => rfl
  | succ m ih =>
    have h := binomSum_succ_n a m m
    rw [← ih, natChoose_self m, Nat.one_mul, Nat.mul_comm (a + 1) ((a + 1) ^ m)] at h
    rw [Nat.pow_succ, ← h]
    dsimp only [binomSum]
    rw [natChoose_self (m + 1), Nat.one_mul]

private theorem binomSum_prime_mod {p : Nat} (hp : IsPrimeSpec p) (a : Nat) :
    ∀ k : Nat, k < p → binomSum a p k % p = 1 % p := by
  intro k
  induction k with
  | zero => intro _; change natChoose p 0 % p = 1 % p; rw [natChoose_zero]
  | succ r ih =>
    intro hrp
    dsimp only [binomSum]
    rw [Nat.add_mod, ih (Nat.lt_of_succ_lt hrp),
        Nat.mul_mod (natChoose p (r + 1)) (a ^ (r + 1)) p,
        choose_prime_mod_zero hp (Nat.zero_lt_succ r) hrp,
        Nat.zero_mul, Nat.zero_mod, Nat.add_zero, Nat.mod_mod]

private theorem freshman_dream {p : Nat} (hp : IsPrimeSpec p) (a : Nat) :
    ((a + 1) ^ p) % p = (a ^ p + 1) % p := by
  rw [pow_add_one_eq_binomSum a p]
  cases hpeq : p with
  | zero => rw [hpeq] at hp; cases hp.1
  | succ pm =>
    dsimp only [binomSum]
    have hp' : IsPrimeSpec (pm + 1) := by rw [← hpeq]; exact hp
    rw [natChoose_self (pm + 1), Nat.one_mul, Nat.add_mod,
        binomSum_prime_mod hp' a pm (Nat.lt_succ_self pm),
        Nat.add_comm (1 % (pm + 1)), ← Nat.add_mod]

private theorem fermat_pow_p {p : Nat} (hp : IsPrimeSpec p) (c : Nat) :
    (c ^ p) % p = c % p := by
  induction c with
  | zero =>
    cases hpeq : p with
    | zero => rw [hpeq] at hp; cases hp.1
    | succ pm => rw [Nat.pow_succ, Nat.mul_zero]
  | succ k ih =>
    rw [freshman_dream hp k, Nat.add_mod, ih, ← Nat.add_mod]

private theorem fermat_little {p : Nat} (hp : IsPrimeSpec p) {c : Nat}
    (hc0 : 0 < c) (hcp : c < p) : (c ^ (p - 1)) % p = 1 := by
  obtain ⟨u, _, hu⟩ := prime_mod_inv hp c hc0 hcp
  have hp1 : 1 ≤ p := Nat.le_trans (by decide) hp.1
  have hpow : c * c ^ (p - 1) = c ^ p := by
    rw [Nat.mul_comm, ← Nat.pow_succ]
    change c ^ ((p - 1) + 1) = c ^ p
    rw [Nat.sub_add_cancel hp1]
  calc (c ^ (p - 1)) % p
      = (1 * (c ^ (p - 1) % p)) % p := by rw [Nat.one_mul, Nat.mod_mod]
    _ = (((u * c) % p) * (c ^ (p - 1) % p)) % p := by rw [hu]
    _ = (u * (c * c ^ (p - 1))) % p := by rw [← Nat.mul_mod, Nat.mul_assoc]
    _ = ((u % p) * ((c ^ p) % p)) % p := by rw [hpow, Nat.mul_mod]
    _ = ((u % p) * (c % p)) % p := by rw [fermat_pow_p hp c]
    _ = (u * c) % p := (Nat.mul_mod u c p).symm
    _ = 1 := hu

private theorem pow_mod_eq (p a b k : Nat) (h : a % p = b % p) : (a ^ k) % p = (b ^ k) % p := by
  induction k with
  | zero => rfl
  | succ r ih => rw [Nat.pow_succ, Nat.pow_succ, Nat.mul_mod (a ^ r) a p, Nat.mul_mod (b ^ r) b p, ih, h]

private theorem neg1_pow_even {p : Nat} (hp : 2 ≤ p) (q : Nat) :
    ((p - 1) ^ (2 * q)) % p = 1 := by
  have hsq : ((p - 1) * (p - 1)) % p = 1 := by
    have h1lt : 1 < p := Nat.lt_of_lt_of_le (by decide) hp
    let r := p - 2
    have hpr : r + 2 = p := Nat.sub_add_cancel hp
    have hp1 : p - 1 = r + 1 := by
      rw [← hpr]; exact Nat.add_sub_cancel (r + 1) 1
    rw [hp1]
    have hid : (r + 1) * (r + 1) = r * p + 1 := by
      rw [← hpr, Nat.mul_add, Nat.add_mul, Nat.one_mul, Nat.mul_one,
          Nat.mul_add r r 2, Nat.mul_succ r 1, Nat.mul_one,
          ← Nat.add_assoc (r * r + r) r 1, Nat.add_assoc (r * r) r r]
    rw [hid, mul_add_mod_eq r 1 h1lt]
  induction q with
  | zero =>
    rw [Nat.mul_zero, Nat.pow_zero]
    exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (by decide) hp)
  | succ k ih =>
    rw [Nat.mul_succ, Nat.pow_add, Nat.mul_mod, ih, Nat.one_mul,
        Nat.pow_succ, Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mod_mod, hsq]

/-- **Euler's Criterion (`[propext]` only, ZERO Mathlib):**
    For any prime `p ≡ 3 (mod 4)`, `a² + b² ≡ 0 (mod p)` with `a, b < p` implies `a = 0 ∧ b = 0`. -/
private theorem euler_mod4_3 {p : Nat} (hp : IsPrimeSpec p) (hp4 : p % 4 = 3)
    {a b : Nat} (ha : a < p) (hb : b < p) (h : (a * a + b * b) % p = 0) :
    a = 0 ∧ b = 0 := by
  have h1lt : 1 < p := Nat.lt_of_lt_of_le (by decide) hp.1
  have hp_pos : 0 < p := Nat.lt_of_lt_of_le (by decide) hp.1
  cases Nat.eq_zero_or_pos a with
  | inl ha0 =>
    refine ⟨ha0, ?_⟩
    rw [ha0, Nat.zero_mul, Nat.zero_add] at h
    cases Nat.eq_zero_or_pos b with
    | inl hb0 => exact hb0
    | inr hbpos =>
      obtain ⟨v, _, hv⟩ := prime_mod_inv hp b hbpos hb
      have hbad : (1 : Nat) = 0 := by
        calc 1 = (1 * 1) % p := by rw [Nat.one_mul, Nat.mod_eq_of_lt h1lt]
             _ = (((v * b) % p) * ((v * b) % p)) % p := by rw [hv]
             _ = ((v * b) * (v * b)) % p := (Nat.mul_mod _ _ p).symm
             _ = ((v * v) * (b * b)) % p := by
                   rw [Nat.mul_assoc v b, Nat.mul_left_comm b v b, ← Nat.mul_assoc v v]
             _ = (((v * v) % p) * ((b * b) % p)) % p := Nat.mul_mod _ _ p
             _ = 0 := by rw [h, Nat.mul_zero, Nat.zero_mod]
      cases hbad
  | inr hapos =>
    obtain ⟨u, _, hu⟩ := prime_mod_inv hp a hapos ha
    let c := (u * b) % p
    have hc_lt : c < p := Nat.mod_lt _ hp_pos
    have hc2_1 : (c * c + 1) % p = 0 := by
      have hcc : (c * c) % p = ((u * u) * (b * b)) % p := by
        rw [Nat.mul_mod c c p]
        change (((u * b) % p % p) * ((u * b) % p % p)) % p = _
        rw [Nat.mod_mod, ← Nat.mul_mod (u * b) (u * b) p,
            Nat.mul_assoc u b, Nat.mul_left_comm b u b, ← Nat.mul_assoc u u]
      have hua2 : ((u * u) * (a * a)) % p = 1 := by
        have heq : (u * u) * (a * a) = (u * a) * (u * a) := by
          rw [Nat.mul_assoc u u, Nat.mul_left_comm u a a, ← Nat.mul_assoc u a]
        rw [heq, Nat.mul_mod, hu, Nat.one_mul, Nat.mod_eq_of_lt h1lt]
      calc (c * c + 1) % p
          = ((c * c) % p + 1 % p) % p := Nat.add_mod _ _ p
        _ = (((u * u) * (b * b)) % p + ((u * u) * (a * a)) % p) % p := by
              rw [hcc, hua2, Nat.mod_eq_of_lt h1lt]
        _ = ((u * u) * (b * b) + (u * u) * (a * a)) % p := (Nat.add_mod _ _ p).symm
        _ = ((u * u) * (a * a + b * b)) % p := by rw [← Nat.mul_add, Nat.add_comm (b * b)]
        _ = (((u * u) % p) * ((a * a + b * b) % p)) % p := Nat.mul_mod _ _ p
        _ = 0 := by rw [h, Nat.mul_zero, Nat.zero_mod]
    have hc_pos : 0 < c := by
      cases Nat.eq_zero_or_pos c with
      | inr hp' => exact hp'
      | inl hc0 =>
        rw [hc0, Nat.zero_mul, Nat.zero_add, Nat.mod_eq_of_lt h1lt] at hc2_1
        cases hc2_1
    have hc2_neg1 : (c * c) % p = (p - 1) % p := by
      let r := (c * c) % p
      have hr_lt : r < p := Nat.mod_lt _ hp_pos
      have hr1 : (r + 1) % p = 0 := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]; exact hc2_1
      have hr1_le : r + 1 ≤ p := hr_lt
      cases Nat.eq_or_lt_of_le hr1_le with
      | inl heq =>
        have hr_eq : r = p - 1 := by rw [← heq]; exact (Nat.add_sub_cancel r 1).symm
        change r = (p - 1) % p
        rw [hr_eq, Nat.mod_eq_of_lt (Nat.sub_lt hp_pos (by decide))]
      | inr hlt =>
        rw [Nat.mod_eq_of_lt hlt] at hr1
        cases hr1
    let q := p / 4
    have hp_eq : p = 4 * q + 3 := by
      have hdiv := Nat.div_add_mod p 4
      rw [hp4] at hdiv
      exact hdiv.symm
    have hp_sub1 : p - 1 = 2 * (2 * q + 1) := by
      rw [hp_eq]
      change 4 * q + 2 = 2 * (2 * q + 1)
      rw [Nat.mul_add 2 (2 * q) 1, ← Nat.mul_assoc 2 2 q, Nat.mul_one]
    have hflt : (c ^ (p - 1)) % p = 1 := fermat_little hp hc_pos hc_lt
    have hodd : (c ^ (p - 1)) % p = p - 1 := by
      have h2c : c ^ (2 * (2 * q + 1)) = (c * c) ^ (2 * q + 1) := by
        rw [Nat.pow_mul, Nat.pow_succ c 1, Nat.pow_succ c 0, Nat.pow_zero, Nat.one_mul]
      calc (c ^ (p - 1)) % p
          = (c ^ (2 * (2 * q + 1))) % p := by rw [hp_sub1]
        _ = ((c * c) ^ (2 * q + 1)) % p := by rw [h2c]
        _ = ((p - 1) ^ (2 * q + 1)) % p := pow_mod_eq p (c * c) (p - 1) (2 * q + 1) hc2_neg1
        _ = p - 1 := by
              rw [Nat.pow_succ, Nat.mul_mod, neg1_pow_even hp.1 q, Nat.one_mul, Nat.mod_mod,
                  Nat.mod_eq_of_lt (Nat.sub_lt hp_pos (by decide))]
    have hbad : 1 = p - 1 := hflt.symm.trans hodd
    have hp2 : p = 2 := by
      have h := congrArg (· + 1) hbad
      rw [Nat.sub_add_cancel (Nat.le_trans (by decide) hp.1)] at h
      exact h.symm
    rw [hp2] at hp4
    cases hp4

/-! #### Unified Constructive Finite Abelian Coset-Quotient Engine (`[propext]` only) -/

private def minOrbH {n d : Nat} (add : Fin n → Fin n → Fin n) (H : Fin d → Fin n)
    (x : Fin n) : (k : Nat) → k < d → Fin n
  | 0, h0 => add x (H ⟨0, h0⟩)
  | k + 1, hk =>
    let cur := add x (H ⟨k + 1, hk⟩)
    let prev := minOrbH add H x k (Nat.lt_of_succ_lt hk)
    match Nat.blt cur.val prev.val with
    | true  => cur
    | false => prev

private theorem minOrbH_in {n d : Nat} (add : Fin n → Fin n → Fin n) (H : Fin d → Fin n)
    (x : Fin n) : ∀ (k : Nat) (hk : k < d),
    ∃ j : Fin d, j.val ≤ k ∧ minOrbH add H x k hk = add x (H j) := by
  intro k
  induction k with
  | zero => intro h0; exact ⟨⟨0, h0⟩, Nat.le_refl 0, rfl⟩
  | succ m ih =>
    intro hm
    dsimp only [minOrbH]
    cases hb : Nat.blt (add x (H ⟨m + 1, hm⟩)).val (minOrbH add H x m (Nat.lt_of_succ_lt hm)).val with
    | true => exact ⟨⟨m + 1, hm⟩, Nat.le_refl (m + 1), rfl⟩
    | false =>
      obtain ⟨j, hjm, hj⟩ := ih (Nat.lt_of_succ_lt hm)
      exact ⟨j, Nat.le_succ_of_le hjm, hj⟩

private theorem minOrbH_le {n d : Nat} (add : Fin n → Fin n → Fin n) (H : Fin d → Fin n)
    (x : Fin n) : ∀ (k : Nat) (hk : k < d) (j : Fin d),
    j.val ≤ k → (minOrbH add H x k hk).val ≤ (add x (H j)).val := by
  intro k
  induction k with
  | zero =>
    intro h0 j hj
    have hj0 : j = ⟨0, h0⟩ := Fin.ext (Nat.le_antisymm hj (Nat.zero_le _))
    rw [hj0]; exact Nat.le_refl _
  | succ m ih =>
    intro hm j hj
    dsimp only [minOrbH]
    cases hb : Nat.blt (add x (H ⟨m + 1, hm⟩)).val (minOrbH add H x m (Nat.lt_of_succ_lt hm)).val with
    | true =>
      have hlt : (add x (H ⟨m + 1, hm⟩)).val < (minOrbH add H x m (Nat.lt_of_succ_lt hm)).val :=
        Nat.blt_eq.mp hb
      cases Nat.eq_or_lt_of_le hj with
      | inl heq =>
        have hjEq : j = ⟨m + 1, hm⟩ := Fin.ext heq
        rw [hjEq]; exact Nat.le_refl _
      | inr hltj =>
        exact Nat.le_of_lt (Nat.lt_of_lt_of_le hlt (ih (Nat.lt_of_succ_lt hm) j (Nat.le_of_lt_succ hltj)))
    | false =>
      have hge : (minOrbH add H x m (Nat.lt_of_succ_lt hm)).val ≤ (add x (H ⟨m + 1, hm⟩)).val := by
        cases Nat.lt_or_ge (add x (H ⟨m + 1, hm⟩)).val (minOrbH add H x m (Nat.lt_of_succ_lt hm)).val with
        | inl hlt =>
          have hbt : Nat.blt (add x (H ⟨m + 1, hm⟩)).val (minOrbH add H x m (Nat.lt_of_succ_lt hm)).val = true :=
            Nat.blt_eq.mpr hlt
          rw [hb] at hbt; cases hbt
        | inr hle => exact hle
      cases Nat.eq_or_lt_of_le hj with
      | inl heq =>
        have hjEq : j = ⟨m + 1, hm⟩ := Fin.ext heq
        rw [hjEq]; exact hge
      | inr hltj => exact ih (Nat.lt_of_succ_lt hm) j (Nat.le_of_lt_succ hltj)

private def findShiftHAux {n d : Nat} (add : Fin n → Fin n → Fin n) (H : Fin d → Fin n)
    (r x : Fin n) : (k : Nat) → k ≤ d → Option (Fin d)
  | 0, _ => none
  | k + 1, hk =>
    match natEqBool (add r (H ⟨k, hk⟩)).val x.val with
    | true  => some ⟨k, hk⟩
    | false => findShiftHAux add H r x k (Nat.le_of_lt hk)

private theorem findShiftHAux_some {n d : Nat} (add : Fin n → Fin n → Fin n) (H : Fin d → Fin n)
    (r x : Fin n) (k : Nat) (hk : k ≤ d) {j : Fin d}
    (h : findShiftHAux add H r x k hk = some j) : add r (H j) = x := by
  induction k with
  | zero => cases h
  | succ m ih =>
    dsimp only [findShiftHAux] at h
    cases heq : natEqBool (add r (H ⟨m, hk⟩)).val x.val with
    | true => rw [heq] at h; cases h; exact finEq_of_natEqBool heq
    | false => rw [heq] at h; exact ih (Nat.le_of_lt hk) h

private theorem findShiftHAux_exists {n d : Nat} (add : Fin n → Fin n → Fin n) (H : Fin d → Fin n)
    (r x : Fin n) (k : Nat) (hk : k ≤ d) (hex : ∃ j : Fin d, j.val < k ∧ add r (H j) = x) :
    ∃ j : Fin d, findShiftHAux add H r x k hk = some j := by
  induction k with
  | zero => obtain ⟨_, h, _⟩ := hex; cases h
  | succ m ih =>
    dsimp only [findShiftHAux]
    cases heq : natEqBool (add r (H ⟨m, hk⟩)).val x.val with
    | true => exact ⟨⟨m, hk⟩, rfl⟩
    | false =>
      have hex' : ∃ j : Fin d, j.val < m ∧ add r (H j) = x := by
        obtain ⟨j, hjlt, hjeq⟩ := hex
        have hne : j.val ≠ m := fun hjm => by
          have hjEq : j = ⟨m, hk⟩ := Fin.ext hjm
          rw [hjEq] at hjeq
          have hb : natEqBool (add r (H ⟨m, hk⟩)).val x.val = true := by rw [hjeq]; exact natEqBool_refl _
          rw [heq] at hb; cases hb
        exact ⟨j, Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hjlt) hne, hjeq⟩
      exact ih (Nat.le_of_lt hk) hex'

private def buildLeaders {n : Nat} (isLeader : Fin n → Bool) : (k : Nat) → k ≤ n → List (Fin n)
  | 0, _ => []
  | k + 1, hk =>
    match isLeader ⟨k, hk⟩ with
    | true  => ⟨k, hk⟩ :: buildLeaders isLeader k (Nat.le_of_lt hk)
    | false => buildLeaders isLeader k (Nat.le_of_lt hk)

private theorem buildLeaders_spec {n : Nat} (isLeader : Fin n → Bool) :
    ∀ (k : Nat) (hk : k ≤ n),
    (∀ i : Fin (buildLeaders isLeader k hk).length,
      let x := listGet (buildLeaders isLeader k hk) i
      x.val < k ∧ isLeader x = true) ∧
    (∀ i j : Fin (buildLeaders isLeader k hk).length,
      listGet (buildLeaders isLeader k hk) i = listGet (buildLeaders isLeader k hk) j → i = j) ∧
    (∀ x : Fin n, x.val < k → isLeader x = true →
      ∃ i : Fin (buildLeaders isLeader k hk).length, listGet (buildLeaders isLeader k hk) i = x) := by
  intro k hk
  induction k with
  | zero =>
    refine ⟨fun i => i.elim0, fun i _ _ => i.elim0, fun _ hx _ => absurd hx (Nat.not_lt_zero _)⟩
  | succ m ih =>
    obtain ⟨hmem, hinj, hcov⟩ := ih (Nat.le_of_lt hk)
    dsimp only [buildLeaders]
    suffices ∀ (b : Bool), isLeader ⟨m, hk⟩ = b →
        let L : List (Fin n) := match b with
                 | true  => (⟨m, hk⟩ : Fin n) :: buildLeaders isLeader m (Nat.le_of_lt hk)
                 | false => buildLeaders isLeader m (Nat.le_of_lt hk)
        (∀ i : Fin L.length, let x := listGet L i; x.val < m + 1 ∧ isLeader x = true) ∧
        (∀ i j : Fin L.length, listGet L i = listGet L j → i = j) ∧
        (∀ x : Fin n, x.val < m + 1 → isLeader x = true → ∃ i : Fin L.length, listGet L i = x)
      from this (isLeader ⟨m, hk⟩) rfl
    intro b hl
    cases b with
    | false =>
      refine ⟨fun i => ⟨Nat.lt_succ_of_lt (hmem i).1, (hmem i).2⟩, hinj, fun x hx hxl => ?_⟩
      have hne : x.val ≠ m := fun hxm => by
        have hxEq : x = ⟨m, hk⟩ := Fin.ext hxm
        rw [hxEq, hl] at hxl; cases hxl
      exact hcov x (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hx) hne) hxl
    | true =>
      refine ⟨?_, ?_, ?_⟩
      · intro ⟨iv, hiv⟩
        cases iv with
        | zero => exact ⟨Nat.lt_succ_self m, hl⟩
        | succ p =>
          have hp : p < (buildLeaders isLeader m (Nat.le_of_lt hk)).length := Nat.lt_of_succ_lt_succ hiv
          exact ⟨Nat.lt_succ_of_lt (hmem ⟨p, hp⟩).1, (hmem ⟨p, hp⟩).2⟩
      · intro ⟨iv, hiv⟩ ⟨jv, hjv⟩ hij
        cases iv with
        | zero =>
          cases jv with
          | zero => rfl
          | succ q =>
            have hq : q < (buildLeaders isLeader m (Nat.le_of_lt hk)).length := Nat.lt_of_succ_lt_succ hjv
            exact absurd (congrArg Fin.val hij.symm) (Nat.ne_of_lt (hmem ⟨q, hq⟩).1)
        | succ p =>
          cases jv with
          | zero =>
            have hp : p < (buildLeaders isLeader m (Nat.le_of_lt hk)).length := Nat.lt_of_succ_lt_succ hiv
            exact absurd (congrArg Fin.val hij) (Nat.ne_of_lt (hmem ⟨p, hp⟩).1)
          | succ q =>
            have hp : p < (buildLeaders isLeader m (Nat.le_of_lt hk)).length := Nat.lt_of_succ_lt_succ hiv
            have hq : q < (buildLeaders isLeader m (Nat.le_of_lt hk)).length := Nat.lt_of_succ_lt_succ hjv
            have hpq := congrArg Fin.val (hinj ⟨p, hp⟩ ⟨q, hq⟩ hij)
            exact Fin.ext (congrArg Nat.succ hpq)
      · intro x hx hxl
        cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hx) with
        | inl hxm => exact ⟨⟨0, Nat.zero_lt_succ _⟩, Fin.ext hxm.symm⟩
        | inr hlt =>
          obtain ⟨i, hi⟩ := hcov x hlt hxl
          exact ⟨⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩, hi⟩

private def findListIdxAux {n : Nat} (xs : List (Fin n)) (target : Fin n) :
    (k : Nat) → k ≤ xs.length → Option (Fin xs.length)
  | 0, _ => none
  | k + 1, hk =>
    match natEqBool (listGet xs ⟨k, hk⟩).val target.val with
    | true  => some ⟨k, hk⟩
    | false => findListIdxAux xs target k (Nat.le_of_lt hk)

private theorem findListIdxAux_some {n : Nat} (xs : List (Fin n)) (target : Fin n)
    (k : Nat) (hk : k ≤ xs.length) {i : Fin xs.length}
    (h : findListIdxAux xs target k hk = some i) : listGet xs i = target := by
  induction k with
  | zero => cases h
  | succ m ih =>
    dsimp only [findListIdxAux] at h
    cases heq : natEqBool (listGet xs ⟨m, hk⟩).val target.val with
    | true => rw [heq] at h; cases h; exact finEq_of_natEqBool heq
    | false => rw [heq] at h; exact ih (Nat.le_of_lt hk) h

private theorem findListIdxAux_exists {n : Nat} (xs : List (Fin n)) (target : Fin n)
    (k : Nat) (hk : k ≤ xs.length) (hex : ∃ i : Fin xs.length, i.val < k ∧ listGet xs i = target) :
    ∃ i : Fin xs.length, findListIdxAux xs target k hk = some i := by
  induction k with
  | zero => obtain ⟨_, h, _⟩ := hex; cases h
  | succ m ih =>
    dsimp only [findListIdxAux]
    cases heq : natEqBool (listGet xs ⟨m, hk⟩).val target.val with
    | true => exact ⟨⟨m, hk⟩, rfl⟩
    | false =>
      have hex' : ∃ i : Fin xs.length, i.val < m ∧ listGet xs i = target := by
        obtain ⟨i, hilt, hieq⟩ := hex
        have hne : i.val ≠ m := fun him => by
          have hiEq : i = ⟨m, hk⟩ := Fin.ext him
          rw [hiEq] at hieq
          have hb : natEqBool (listGet xs ⟨m, hk⟩).val target.val = true := by rw [hieq]; exact natEqBool_refl _
          rw [heq] at hb; cases hb
        exact ⟨i, Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hilt) hne, hieq⟩
      exact ih (Nat.le_of_lt hk) hex'

/-- **Unified Finite Abelian Quotient Theorem (`[propext]` only, ZERO Mathlib):**
    Given an Abelian group `(Fin n, add, e0, neg)` and an injective subgroup `H : Fin d → Fin n`
    (`0 < d`), produces a quotient Abelian group `(Fin m, addQ, e0Q, negQ)` with `n = m * d`,
    `0 < m`, surjective homomorphism `proj : Fin n → Fin m`, section `repr : Fin m → Fin n`
    (`proj (repr i) = i`), kernel characterization `proj x = e0Q ↔ ∃ k, x = H k`, AND
    lifting of any `H`-preserving endomorphism `J`. -/
private theorem fin_abelian_quotient {n d : Nat} (hd : 0 < d)
    (add : Fin n → Fin n → Fin n) (e0 : Fin n) (neg : Fin n → Fin n)
    (hadd_e0 : ∀ x, add x e0 = x) (he0_add : ∀ x, add e0 x = x)
    (hcomm : ∀ x y, add x y = add y x) (hassoc : ∀ x y z, add (add x y) z = add x (add y z))
    (hneg : ∀ x, add x (neg x) = e0)
    (H : Fin d → Fin n)
    (hH_inj : ∀ i j : Fin d, H i = H j → i = j)
    (hH_add : ∀ i j : Fin d, ∃ k : Fin d, add (H i) (H j) = H k)
    (hH_neg : ∀ i : Fin d, ∃ j : Fin d, neg (H i) = H j) :
    ∃ (m : Nat) (addQ : Fin m → Fin m → Fin m) (e0Q : Fin m) (negQ : Fin m → Fin m)
      (proj : Fin n → Fin m) (repr : Fin m → Fin n),
      n = m * d ∧
      0 < m ∧
      (∀ i, proj (repr i) = i) ∧
      (∀ x y, proj x = proj y ↔ ∃ k : Fin d, y = add x (H k)) ∧
      (proj e0 = e0Q) ∧
      (∀ x y, proj (add x y) = addQ (proj x) (proj y)) ∧
      (∀ x, proj (neg x) = negQ (proj x)) ∧
      (∀ i, addQ i e0Q = i) ∧
      (∀ i, addQ e0Q i = i) ∧
      (∀ i j, addQ i j = addQ j i) ∧
      (∀ i j k, addQ (addQ i j) k = addQ i (addQ j k)) ∧
      (∀ i, addQ i (negQ i) = e0Q) := by
  have hd_sub : d - 1 < d := Nat.sub_lt hd (by decide)
  let minOrb : Fin n → Fin n := fun x => minOrbH add H x (d - 1) hd_sub
  have hmin_in : ∀ x, ∃ j : Fin d, minOrb x = add x (H j) := fun x => by
    obtain ⟨j, _, hj⟩ := minOrbH_in add H x (d - 1) hd_sub
    exact ⟨j, hj⟩
  have hmin_le : ∀ x (j : Fin d), (minOrb x).val ≤ (add x (H j)).val := fun x j => by
    have hj_le : j.val ≤ d - 1 := by
      have h1 : j.val + 1 ≤ (d - 1) + 1 := by rw [Nat.sub_add_cancel hd]; exact j.isLt
      exact Nat.le_of_succ_le_succ h1
    exact minOrbH_le add H x (d - 1) hd_sub j hj_le
  have hmin_inv : ∀ x (i : Fin d), minOrb (add x (H i)) = minOrb x := fun x i => by
    obtain ⟨j1, hj1⟩ := hmin_in (add x (H i))
    obtain ⟨j2, hj2⟩ := hmin_in x
    obtain ⟨k1, hk1⟩ := hH_add i j1
    obtain ⟨ni, hni⟩ := hH_neg i
    obtain ⟨k2, hk2⟩ := hH_add ni j2
    have hle1 : (minOrb x).val ≤ (minOrb (add x (H i))).val := by
      rw [hj1, hassoc, hk1]
      exact hmin_le x k1
    have hle2 : (minOrb (add x (H i))).val ≤ (minOrb x).val := by
      have hre : minOrb x = add (add x (H i)) (H k2) := by
        rw [hj2, hassoc, ← hk2, ← hassoc (H i) (H ni) (H j2), ← hni, hneg (H i), he0_add]
      rw [hre]
      exact hmin_le (add x (H i)) k2
    exact Fin.ext (Nat.le_antisymm hle2 hle1)
  have hmin_idem : ∀ x, minOrb (minOrb x) = minOrb x := fun x => by
    obtain ⟨j, hj⟩ := hmin_in x
    calc minOrb (minOrb x) = minOrb (add x (H j)) := congrArg minOrb hj
         _ = minOrb x := hmin_inv x j
  have hshift_ex : ∀ x, ∃ j : Fin d, add (minOrb x) (H j) = x := fun x => by
    obtain ⟨i, hi⟩ := hmin_in x
    obtain ⟨ni, hni⟩ := hH_neg i
    refine ⟨ni, ?_⟩
    rw [hi, hassoc, ← hni, hneg (H i), hadd_e0]
  let isLeader : Fin n → Bool := fun x => natEqBool (minOrb x).val x.val
  let leaders : List (Fin n) := buildLeaders isLeader n (Nat.le_refl n)
  obtain ⟨hl_mem, hl_inj, hl_cov⟩ := buildLeaders_spec isLeader n (Nat.le_refl n)
  let m := leaders.length
  have hfindShift : ∀ x, ∃ j : Fin d, findShiftHAux add H (minOrb x) x d (Nat.le_refl d) = some j ∧
      add (minOrb x) (H j) = x := fun x => by
    obtain ⟨j0, hj0⟩ := hshift_ex x
    obtain ⟨j, hj⟩ := findShiftHAux_exists add H (minOrb x) x d (Nat.le_refl d) ⟨j0, j0.isLt, hj0⟩
    exact ⟨j, hj, findShiftHAux_some add H (minOrb x) x d (Nat.le_refl d) hj⟩
  let shiftOf : Fin n → Fin d := fun x =>
    match findShiftHAux add H (minOrb x) x d (Nat.le_refl d) with
    | some j => j
    | none   => ⟨0, hd⟩
  have hshiftOf_spec : ∀ x, add (minOrb x) (H (shiftOf x)) = x := fun x => by
    dsimp only [shiftOf]
    obtain ⟨j, hj, hst⟩ := hfindShift x
    rw [hj]; exact hst
  have hfindLeader : ∀ x, ∃ i : Fin m, findListIdxAux leaders (minOrb x) m (Nat.le_refl m) = some i ∧
      listGet leaders i = minOrb x := fun x => by
    have hL : isLeader (minOrb x) = true := by
      change natEqBool (minOrb (minOrb x)).val (minOrb x).val = true
      rw [hmin_idem x]; exact natEqBool_refl _
    obtain ⟨i0, hi0⟩ := hl_cov (minOrb x) (minOrb x).isLt hL
    obtain ⟨i, hi⟩ := findListIdxAux_exists leaders (minOrb x) m (Nat.le_refl m) ⟨i0, i0.isLt, hi0⟩
    exact ⟨i, hi, findListIdxAux_some leaders (minOrb x) m (Nat.le_refl m) hi⟩
  have hm_pos : 0 < m := by
    obtain ⟨i, _⟩ := hfindLeader e0
    exact Nat.lt_of_le_of_lt (Nat.zero_le i.val) i.isLt
  let proj : Fin n → Fin m := fun x =>
    match findListIdxAux leaders (minOrb x) m (Nat.le_refl m) with
    | some i => i
    | none   => ⟨0, hm_pos⟩
  let repr : Fin m → Fin n := fun i => listGet leaders i
  have hrepr_proj : ∀ x, repr (proj x) = minOrb x := fun x => by
    obtain ⟨i, hi, hget⟩ := hfindLeader x
    have hli : proj x = i := by dsimp only [proj]; rw [hi]
    rw [hli]; exact hget
  have hproj_repr : ∀ i : Fin m, proj (repr i) = i := fun i => by
    apply hl_inj
    change repr (proj (repr i)) = repr i
    have hmin_r : minOrb (repr i) = repr i := finEq_of_natEqBool (hl_mem i).2
    rw [hrepr_proj (repr i), hmin_r]
  have hstep_inj : ∀ r (j k : Fin d), add r (H j) = add r (H k) → j = k := fun r j k h =>
    hH_inj j k (ab_cancel_l add e0 neg he0_add hcomm hassoc hneg r (H j) (H k) h)
  -- Bijection `Fin (m * d) ↔ Fin n` giving `n = m * d`
  let f : Fin (m * d) → Fin n := fun idx =>
    have hq : idx.val / d < m := div_lt_of_lt_mul hd idx.isLt
    add (repr ⟨idx.val / d, hq⟩) (H ⟨idx.val % d, Nat.mod_lt idx.val hd⟩)
  let g : Fin n → Fin (m * d) := fun x =>
    have hlt : (proj x).val * d + (shiftOf x).val < m * d := by
      have h1 : ((proj x).val + 1) * d ≤ m * d :=
        Nat.mul_le_mul_right d (Nat.succ_le_of_lt (proj x).isLt)
      rw [Nat.succ_mul] at h1
      exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left (shiftOf x).isLt _) h1
    ⟨(proj x).val * d + (shiftOf x).val, hlt⟩
  have hfg : ∀ x : Fin n, f (g x) = x := fun x => by
    dsimp only [f, g]
    have hdiv : ((proj x).val * d + (shiftOf x).val) / d = (proj x).val :=
      mul_add_div_eq hd (proj x).val (shiftOf x).val (shiftOf x).isLt
    have hmod : ((proj x).val * d + (shiftOf x).val) % d = (shiftOf x).val :=
      mul_add_mod_eq (proj x).val (shiftOf x).val (shiftOf x).isLt
    have hq : ((proj x).val * d + (shiftOf x).val) / d < m := by rw [hdiv]; exact (proj x).isLt
    have hget : repr ⟨((proj x).val * d + (shiftOf x).val) / d, hq⟩ = repr (proj x) :=
      congrArg repr (Fin.ext hdiv)
    have hsh : (⟨((proj x).val * d + (shiftOf x).val) % d, Nat.mod_lt _ hd⟩ : Fin d) = shiftOf x :=
      Fin.ext hmod
    rw [hget, hsh, hrepr_proj x, hshiftOf_spec x]
  have hgf : ∀ idx : Fin (m * d), g (f idx) = idx := fun idx => by
    have hq : idx.val / d < m := div_lt_of_lt_mul hd idx.isLt
    let r : Fin n := repr ⟨idx.val / d, hq⟩
    let k : Fin d := ⟨idx.val % d, Nat.mod_lt idx.val hd⟩
    have hr_lead : minOrb r = r := finEq_of_natEqBool (hl_mem ⟨idx.val / d, hq⟩).2
    have hmin_fx : minOrb (f idx) = r := by
      change minOrb (add r (H k)) = r
      rw [hmin_inv r k, hr_lead]
    have hli : proj (f idx) = ⟨idx.val / d, hq⟩ := by
      apply hl_inj
      change repr (proj (f idx)) = repr ⟨idx.val / d, hq⟩
      rw [hrepr_proj (f idx), hmin_fx]
    have hsh : shiftOf (f idx) = k := by
      apply hstep_inj r
      have hs := hshiftOf_spec (f idx)
      rw [hmin_fx] at hs
      exact hs
    apply Fin.ext
    change (proj (f idx)).val * d + (shiftOf (f idx)).val = idx.val
    rw [hli, hsh]
    change (idx.val / d) * d + idx.val % d = idx.val
    rw [Nat.mul_comm]
    exact Nat.div_add_mod idx.val d
  have hn_eq : n = m * d := (fin_bij_eq f g hfg hgf).symm
  -- Kernel characterization and quotient group laws
  have hproj_iff : ∀ x y, proj x = proj y ↔ ∃ k : Fin d, y = add x (H k) := fun x y => by
    constructor
    · intro hxy
      have hm_eq : minOrb x = minOrb y := by rw [← hrepr_proj x, ← hrepr_proj y, hxy]
      obtain ⟨i, hi⟩ := hmin_in x
      obtain ⟨j, hj⟩ := hmin_in y
      obtain ⟨nj, hnj⟩ := hH_neg j
      obtain ⟨k, hk⟩ := hH_add i nj
      refine ⟨k, ?_⟩
      calc y = add y e0 := (hadd_e0 y).symm
           _ = add y (add (H j) (neg (H j))) := by rw [hneg (H j)]
           _ = add (add y (H j)) (H nj) := by rw [← hassoc, hnj]
           _ = add (minOrb y) (H nj) := by rw [← hj]
           _ = add (minOrb x) (H nj) := by rw [hm_eq]
           _ = add (add x (H i)) (H nj) := by rw [hi]
           _ = add x (add (H i) (H nj)) := hassoc x (H i) (H nj)
           _ = add x (H k) := by rw [hk]
    · rintro ⟨k, rfl⟩
      apply hl_inj
      change repr (proj x) = repr (proj (add x (H k)))
      rw [hrepr_proj x, hrepr_proj (add x (H k)), hmin_inv x k]
  let e0Q : Fin m := proj e0
  let addQ : Fin m → Fin m → Fin m := fun i j => proj (add (repr i) (repr j))
  let negQ : Fin m → Fin m := fun i => proj (neg (repr i))
  have hproj_add : ∀ x y, proj (add x y) = addQ (proj x) (proj y) := fun x y => by
    dsimp only [addQ]
    have hx : ∃ k1 : Fin d, repr (proj x) = add x (H k1) :=
      (hproj_iff x (repr (proj x))).mp (hproj_repr (proj x)).symm
    have hy : ∃ k2 : Fin d, repr (proj y) = add y (H k2) :=
      (hproj_iff y (repr (proj y))).mp (hproj_repr (proj y)).symm
    obtain ⟨k1, hk1⟩ := hx
    obtain ⟨k2, hk2⟩ := hy
    obtain ⟨k3, hk3⟩ := hH_add k1 k2
    apply (hproj_iff _ _).mpr
    refine ⟨k3, ?_⟩
    rw [hk1, hk2, ab_rearrange add hcomm hassoc x (H k1) y (H k2), hk3]
  have hproj_neg : ∀ x, proj (neg x) = negQ (proj x) := fun x => by
    dsimp only [negQ]
    obtain ⟨k, hk⟩ := (hproj_iff x (repr (proj x))).mp (hproj_repr (proj x)).symm
    obtain ⟨nk, hnk⟩ := hH_neg k
    apply (hproj_iff _ _).mpr
    refine ⟨nk, ?_⟩
    rw [hk, ab_neg_hom add e0 neg he0_add hcomm hassoc hneg x (H k), hnk]
  have haddQ_e0 : ∀ i, addQ i e0Q = i := fun i => by
    calc addQ i e0Q = addQ (proj (repr i)) (proj e0) := by rw [hproj_repr i]
         _ = proj (add (repr i) e0) := (hproj_add (repr i) e0).symm
         _ = proj (repr i) := by rw [hadd_e0]
         _ = i := hproj_repr i
  have he0_addQ : ∀ i, addQ e0Q i = i := fun i => by
    calc addQ e0Q i = addQ (proj e0) (proj (repr i)) := by rw [hproj_repr i]
         _ = proj (add e0 (repr i)) := (hproj_add e0 (repr i)).symm
         _ = proj (repr i) := by rw [he0_add]
         _ = i := hproj_repr i
  have haddQ_comm : ∀ i j, addQ i j = addQ j i := fun i j => by
    dsimp only [addQ]; rw [hcomm]
  have haddQ_assoc : ∀ i j k, addQ (addQ i j) k = addQ i (addQ j k) := fun i j k => by
    calc addQ (addQ i j) k
        = addQ (addQ (proj (repr i)) (proj (repr j))) (proj (repr k)) := by
            rw [hproj_repr i, hproj_repr j, hproj_repr k]
      _ = addQ (proj (add (repr i) (repr j))) (proj (repr k)) := by
            rw [← hproj_add (repr i) (repr j)]
      _ = proj (add (add (repr i) (repr j)) (repr k)) := (hproj_add (add (repr i) (repr j)) (repr k)).symm
      _ = proj (add (repr i) (add (repr j) (repr k))) := by rw [hassoc]
      _ = addQ (proj (repr i)) (proj (add (repr j) (repr k))) := hproj_add (repr i) (add (repr j) (repr k))
      _ = addQ (proj (repr i)) (addQ (proj (repr j)) (proj (repr k))) := by rw [hproj_add (repr j) (repr k)]
      _ = addQ i (addQ j k) := by rw [hproj_repr i, hproj_repr j, hproj_repr k]
  have haddQ_neg : ∀ i, addQ i (negQ i) = e0Q := fun i => by
    calc addQ i (negQ i)
        = addQ (proj (repr i)) (negQ (proj (repr i))) := by rw [hproj_repr i]
      _ = proj (add (repr i) (neg (repr i))) := by rw [← hproj_neg, ← hproj_add]
      _ = proj e0 := by rw [hneg]
      _ = e0Q := rfl
  exact ⟨m, addQ, e0Q, negQ, proj, repr, hn_eq, hm_pos, hproj_repr, hproj_iff, rfl,
    hproj_add, hproj_neg, haddQ_e0, he0_addQ, haddQ_comm, haddQ_assoc, haddQ_neg⟩

private theorem proj_addN {n m : Nat}
    (add : Fin n → Fin n → Fin n) (e0 : Fin n)
    (addQ : Fin m → Fin m → Fin m) (e0Q : Fin m)
    (proj : Fin n → Fin m) (h0 : proj e0 = e0Q)
    (hadd : ∀ x y, proj (add x y) = addQ (proj x) (proj y))
    (r : Nat) (x : Fin n) :
    proj (addN add e0 r x) = addN addQ e0Q r (proj x) := by
  induction r with
  | zero => exact h0
  | succ k ih =>
    change proj (add x (addN add e0 k x)) = addQ (proj x) (addN addQ e0Q k (proj x))
    rw [hadd, ih]

private theorem ab_addN_mod {α : Type} (add : α → α → α) (e0 : α) (p : Nat)
    (he0_add : ∀ x, add e0 x = x) (hassoc : ∀ x y z, add (add x y) z = add x (add y z))
    (hchar : ∀ x, addN add e0 p x = e0) (r : Nat) (x : α) :
    addN add e0 r x = addN add e0 (r % p) x := by
  have hdiv : p * (r / p) + r % p = r := Nat.div_add_mod r p
  calc addN add e0 r x
      = addN add e0 (p * (r / p) + r % p) x := by rw [hdiv]
    _ = add (addN add e0 (p * (r / p)) x) (addN add e0 (r % p) x) :=
          (ab_addN_add add e0 he0_add hassoc _ _ x).symm
    _ = add (addN add e0 (r / p) (addN add e0 p x)) (addN add e0 (r % p) x) := by
          rw [Nat.mul_comm p (r / p), ab_addN_mul add e0 he0_add hassoc]
    _ = addN add e0 (r % p) x := by rw [hchar x, ab_addN_zero add e0 he0_add, he0_add]

/-! #### Direct-Product Power Functor `opPow` & Basis Evaluation (for Categoricity & Converse Models) -/

/-- `k`-fold direct product of any finite magma `(Fin d, baseOp)` on `Fin (d ^ k)`. -/
def opPow {d : Nat} (hd : 0 < d) (baseOp : Fin d → Fin d → Fin d) :
    (k : Nat) → Fin (d ^ k) → Fin (d ^ k) → Fin (d ^ k)
  | 0, _, _ => ⟨0, Nat.zero_lt_succ 0⟩
  | k + 1, x, y =>
    let xHi : Fin (d ^ k) := ⟨x.val / d, div_lt_of_lt_mul hd x.isLt⟩
    let yHi : Fin (d ^ k) := ⟨y.val / d, div_lt_of_lt_mul hd y.isLt⟩
    let xLo : Fin d := ⟨x.val % d, Nat.mod_lt x.val hd⟩
    let yLo : Fin d := ⟨y.val % d, Nat.mod_lt y.val hd⟩
    let hi := opPow hd baseOp k xHi yHi
    let lo := baseOp xLo yLo
    have hlt : hi.val * d + lo.val < d ^ k * d := by
      have h1 : (hi.val + 1) * d ≤ d ^ k * d := Nat.mul_le_mul_right d (Nat.succ_le_of_lt hi.isLt)
      rw [Nat.succ_mul] at h1
      exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left lo.isLt _) h1
    ⟨hi.val * d + lo.val, hlt⟩

private theorem opPow_div_mod {d : Nat} (hd : 0 < d) (baseOp : Fin d → Fin d → Fin d) (k : Nat)
    (x y : Fin (d ^ (k + 1))) :
    ((opPow hd baseOp (k + 1) x y).val / d =
      (opPow hd baseOp k ⟨x.val / d, div_lt_of_lt_mul hd x.isLt⟩
                         ⟨y.val / d, div_lt_of_lt_mul hd y.isLt⟩).val) ∧
    ((opPow hd baseOp (k + 1) x y).val % d =
      (baseOp ⟨x.val % d, Nat.mod_lt x.val hd⟩ ⟨y.val % d, Nat.mod_lt y.val hd⟩).val) := by
  dsimp only [opPow]
  exact ⟨mul_add_div_eq hd _ _ (baseOp _ _).isLt, mul_add_mod_eq _ _ (baseOp _ _).isLt⟩

private theorem iterL_opPow {d : Nat} (hd : 0 < d) (baseOp : Fin d → Fin d → Fin d) (k : Nat)
    (y : Fin (d ^ (k + 1))) (r : Nat) (z : Fin (d ^ (k + 1))) :
    ((iterL (opPow hd baseOp (k + 1)) y r z).val / d =
      (iterL (opPow hd baseOp k) ⟨y.val / d, div_lt_of_lt_mul hd y.isLt⟩ r
        ⟨z.val / d, div_lt_of_lt_mul hd z.isLt⟩).val) ∧
    ((iterL (opPow hd baseOp (k + 1)) y r z).val % d =
      (iterL baseOp ⟨y.val % d, Nat.mod_lt y.val hd⟩ r
        ⟨z.val % d, Nat.mod_lt z.val hd⟩).val) := by
  induction r with
  | zero => exact ⟨rfl, rfl⟩
  | succ s ih =>
    obtain ⟨ihDiv, ihMod⟩ := ih
    obtain ⟨hDiv, hMod⟩ := opPow_div_mod hd baseOp k y (iterL (opPow hd baseOp (k + 1)) y s z)
    dsimp only [iterL]
    refine ⟨?_, ?_⟩
    · rw [hDiv]
      exact congrArg (fun u => (opPow hd baseOp k ⟨y.val / d, div_lt_of_lt_mul hd y.isLt⟩ u).val)
        (Fin.ext ihDiv)
    · rw [hMod]
      exact congrArg (fun u => (baseOp ⟨y.val % d, Nat.mod_lt y.val hd⟩ u).val) (Fin.ext ihMod)

private theorem opPow_satisfies_E2m {d m : Nat} (hd : 0 < d) (baseOp : Fin d → Fin d → Fin d)
    (hbase : SatisfiesE2m m baseOp) (k : Nat) :
    SatisfiesE2m m (opPow hd baseOp k) := by
  induction k with
  | zero =>
    intro x y z
    apply Fin.ext
    have hz : z.val = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ z.isLt)
    exact hz.symm
  | succ r ih =>
    intro x y z
    let P := opPow hd baseOp (r + 1)
    let inner := iterL P y (2 * m) (P z (P y x))
    have hDivMod := opPow_div_mod hd baseOp r x inner
    have hIter := iterL_opPow hd baseOp r y (2 * m) (P z (P y x))
    have hZ := opPow_div_mod hd baseOp r z (P y x)
    have hYX := opPow_div_mod hd baseOp r y x
    have hLo : (P x inner).val % d = z.val % d := by
      rw [hDivMod.2]
      have h1 : (⟨inner.val % d, Nat.mod_lt inner.val hd⟩ : Fin d) =
          iterL baseOp ⟨y.val % d, Nat.mod_lt y.val hd⟩ (2 * m)
            (baseOp ⟨z.val % d, Nat.mod_lt z.val hd⟩
              (baseOp ⟨y.val % d, Nat.mod_lt y.val hd⟩ ⟨x.val % d, Nat.mod_lt x.val hd⟩)) := by
        apply Fin.ext
        change inner.val % d = _
        rw [hIter.2]
        exact congrArg (fun u => (iterL baseOp ⟨y.val % d, Nat.mod_lt y.val hd⟩ (2 * m) u).val)
          (Fin.ext (by
            change (P z (P y x)).val % d = _
            rw [hZ.2]
            exact congrArg (fun v => (baseOp ⟨z.val % d, Nat.mod_lt z.val hd⟩ v).val)
              (Fin.ext hYX.2)))
      rw [h1]
      exact congrArg Fin.val (hbase ⟨x.val % d, Nat.mod_lt x.val hd⟩
        ⟨y.val % d, Nat.mod_lt y.val hd⟩ ⟨z.val % d, Nat.mod_lt z.val hd⟩)
    have hHi : (P x inner).val / d = z.val / d := by
      rw [hDivMod.1]
      have h1 : (⟨inner.val / d, div_lt_of_lt_mul hd inner.isLt⟩ : Fin (d ^ r)) =
          iterL (opPow hd baseOp r) ⟨y.val / d, div_lt_of_lt_mul hd y.isLt⟩ (2 * m)
            (opPow hd baseOp r ⟨z.val / d, div_lt_of_lt_mul hd z.isLt⟩
              (opPow hd baseOp r ⟨y.val / d, div_lt_of_lt_mul hd y.isLt⟩
                ⟨x.val / d, div_lt_of_lt_mul hd x.isLt⟩)) := by
        apply Fin.ext
        change inner.val / d = _
        rw [hIter.1]
        exact congrArg (fun u => (iterL (opPow hd baseOp r) ⟨y.val / d, div_lt_of_lt_mul hd y.isLt⟩ (2 * m) u).val)
          (Fin.ext (by
            change (P z (P y x)).val / d = _
            rw [hZ.1]
            exact congrArg (fun v => (opPow hd baseOp r ⟨z.val / d, div_lt_of_lt_mul hd z.isLt⟩ v).val)
              (Fin.ext hYX.1)))
      rw [h1]
      exact congrArg Fin.val (ih ⟨x.val / d, div_lt_of_lt_mul hd x.isLt⟩
        ⟨y.val / d, div_lt_of_lt_mul hd y.isLt⟩ ⟨z.val / d, div_lt_of_lt_mul hd z.isLt⟩)
    apply Fin.ext
    rw [← Nat.div_add_mod (P x inner).val d, ← Nat.div_add_mod z.val d, hHi, hLo]

/-- Scalar affine operation `op x y = (a * x + b * y) % p` on `Fin p`. -/
def opAffineFp {p : Nat} (hp : 0 < p) (a b : Nat) (x y : Fin p) : Fin p :=
  ⟨(a * x.val + b * y.val) % p, Nat.mod_lt _ hp⟩

/-- Canonical `k`-dimensional Fermat-branch magma operation on `Fin ((fermatMod (2*r+1)) ^ k)`. -/
def canonicalFermatOp (r k : Nat) :
    Fin ((fermatMod (2 * r + 1)) ^ k) →
    Fin ((fermatMod (2 * r + 1)) ^ k) →
    Fin ((fermatMod (2 * r + 1)) ^ k) :=
  let p := fermatMod (2 * r + 1)
  have hp : 0 < p := Nat.zero_lt_succ _
  opPow hp (opAffineFp hp (fermatCoeffA r) (fermatCoeffB r)) k

private def evalBasis {n : Nat} (p : Nat) (add : Fin n → Fin n → Fin n) (e0 : Fin n) :
    (bs : List (Fin n)) → Nat → Fin n
  | [], _ => e0
  | b :: bs, x => add (addN add e0 (x % p) b) (evalBasis p add e0 bs (x / p))

private theorem evalBasis_opPow {n p a b : Nat} (hp : 0 < p)
    (add : Fin n → Fin n → Fin n) (e0 : Fin n)
    (hadd_e0 : ∀ x, add x e0 = x) (he0_add : ∀ x, add e0 x = x)
    (hcomm : ∀ x y, add x y = add y x) (hassoc : ∀ x y z, add (add x y) z = add x (add y z))
    (hchar : ∀ x, addN add e0 p x = e0)
    (bs : List (Fin n)) :
    ∀ x y : Fin (p ^ bs.length),
      evalBasis p add e0 bs (opPow hp (opAffineFp hp a b) bs.length x y).val =
      add (addN add e0 a (evalBasis p add e0 bs x.val))
          (addN add e0 b (evalBasis p add e0 bs y.val)) := by
  induction bs with
  | nil =>
    intro _ _
    dsimp only [evalBasis]
    rw [ab_addN_zero add e0 he0_add a, ab_addN_zero add e0 he0_add b, hadd_e0]
  | cons u us ih =>
    intro x y
    change evalBasis p add e0 (u :: us) (opPow hp (opAffineFp hp a b) (us.length + 1) x y).val = _
    dsimp only [evalBasis]
    obtain ⟨hDiv, hMod⟩ := opPow_div_mod hp (opAffineFp hp a b) us.length x y
    rw [hDiv, hMod]
    dsimp only [opAffineFp]
    rw [ih ⟨x.val / p, div_lt_of_lt_mul hp x.isLt⟩ ⟨y.val / p, div_lt_of_lt_mul hp y.isLt⟩,
        ← ab_addN_mod add e0 p he0_add hassoc hchar,
        ← ab_addN_add add e0 he0_add hassoc,
        ab_addN_mul add e0 he0_add hassoc a (x.val % p) u,
        ab_addN_mul add e0 he0_add hassoc b (y.val % p) u,
        ab_addN_dist add e0 he0_add hcomm hassoc a,
        ab_addN_dist add e0 he0_add hcomm hassoc b,
        ab_rearrange add hcomm hassoc]

private theorem evalBasis_proj {n m p : Nat}
    (add : Fin n → Fin n → Fin n) (e0 : Fin n)
    (addQ : Fin m → Fin m → Fin m) (e0Q : Fin m)
    (proj : Fin n → Fin m) (repr : Fin m → Fin n)
    (h0 : proj e0 = e0Q) (hadd : ∀ x y, proj (add x y) = addQ (proj x) (proj y))
    (hpr : ∀ i, proj (repr i) = i) (bsQ : List (Fin m)) (x : Nat) :
    proj (evalBasis p add e0 (bsQ.map repr) x) = evalBasis p addQ e0Q bsQ x := by
  induction bsQ generalizing x with
  | nil => exact h0
  | cons u us ih =>
    dsimp only [List.map, evalBasis]
    rw [hadd, proj_addN add e0 addQ e0Q proj h0 hadd, hpr u, ih (x / p)]

/-- **Constructive Finite Vector Space & Basis Theorem (`[propext]` only, ZERO Mathlib):**
    For any prime `p` and any Abelian group `(Fin n, add, e0, neg)` (`n ≥ 1`) of exponent `p`,
    there exists `k : Nat` and a basis `bs : List (Fin n)` of length `k` such that `n = p ^ k`
    and `evalBasis p add e0 bs : Fin (p ^ k) → Fin n` is injective (hence bijective). -/
private theorem fin_abelian_exp_prime_basis {p : Nat} (hp : IsPrimeSpec p) :
    ∀ (bound n : Nat), n ≤ bound → 1 ≤ n →
    ∀ (add : Fin n → Fin n → Fin n) (e0 : Fin n) (neg : Fin n → Fin n),
      (∀ x, add x e0 = x) → (∀ x, add e0 x = x) →
      (∀ x y, add x y = add y x) → (∀ x y z, add (add x y) z = add x (add y z)) →
      (∀ x, add x (neg x) = e0) → (∀ x, addN add e0 p x = e0) →
      ∃ (bs : List (Fin n)),
        n = p ^ bs.length ∧
        ∀ x y : Fin (p ^ bs.length), evalBasis p add e0 bs x.val = evalBasis p add e0 bs y.val → x = y := by
  have hp_pos : 0 < p := Nat.lt_of_lt_of_le (by decide) hp.1
  intro bound
  induction bound with
  | zero =>
    intro n hn h1; exact absurd (Nat.le_trans h1 hn) (by decide)
  | succ b ih =>
    intro n hnb h1 add e0 neg hadd_e0 he0_add hcomm hassoc hneg hchar
    cases Nat.eq_or_lt_of_le h1 with
    | inl hn1 =>
      refine ⟨[], hn1.symm, fun x y _ => ?_⟩
      apply Fin.ext
      have hx : x.val = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ x.isLt)
      have hy : y.val = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ y.isLt)
      exact hx.trans hy.symm
    | inr hn2 =>
      -- Pick a non-zero element `a ≠ e0` (`0` or `1` differs from `e0`)
      let x0 : Fin n := ⟨0, h1⟩
      let x1 : Fin n := ⟨1, hn2⟩
      let a : Fin n := match natEqBool e0.val 0 with | true => x1 | false => x0
      have ha_ne : a ≠ e0 := by
        dsimp only [a]
        cases h0 : natEqBool e0.val 0 with
        | true =>
          have he0 : e0.val = 0 := natEqBool_eq h0
          intro h; have h10 := congrArg Fin.val h; rw [he0] at h10; cases h10
        | false =>
          intro h; have h0e := congrArg Fin.val h
          rw [← h0e] at h0; cases h0
      have hord : ∀ k : Fin p, k.val ≠ 0 → addN add e0 k.val a ≠ e0 := by
        intro k hk hzero
        obtain ⟨u, _, hu⟩ := prime_mod_inv hp k.val (Nat.pos_of_ne_zero hk) k.isLt
        have h1a : addN add e0 1 a = e0 := by
          calc addN add e0 1 a
              = addN add e0 ((u * k.val) % p) a := by rw [hu]
            _ = addN add e0 (u * k.val) a := (ab_addN_mod add e0 p he0_add hassoc hchar _ a).symm
            _ = addN add e0 u (addN add e0 k.val a) := ab_addN_mul add e0 he0_add hassoc u k.val a
            _ = addN add e0 u e0 := by rw [hzero]
            _ = e0 := ab_addN_zero add e0 he0_add u
        exact ha_ne ((hadd_e0 a).symm.trans h1a)
      let H : Fin p → Fin n := fun i => addN add e0 i.val a
      have hH_inj : ∀ i j : Fin p, H i = H j → i = j := by
        intro i j hij
        let diff := (i.val + (p - j.val)) % p
        have hdiff_lt : diff < p := Nat.mod_lt _ hp_pos
        have hzero : addN add e0 diff a = e0 := by
          calc addN add e0 diff a
              = addN add e0 (i.val + (p - j.val)) a :=
                  (ab_addN_mod add e0 p he0_add hassoc hchar _ a).symm
            _ = add (addN add e0 i.val a) (addN add e0 (p - j.val) a) :=
                  (ab_addN_add add e0 he0_add hassoc _ _ a).symm
            _ = add (addN add e0 j.val a) (addN add e0 (p - j.val) a) := by
                  change add (H i) _ = add (H j) _; rw [hij]
            _ = addN add e0 (j.val + (p - j.val)) a := ab_addN_add add e0 he0_add hassoc _ _ a
            _ = addN add e0 p a := by rw [Nat.add_comm, Nat.sub_add_cancel (Nat.le_of_lt j.isLt)]
            _ = e0 := hchar a
        have hd0 : diff = 0 := by
          cases Nat.eq_zero_or_pos diff with
          | inl h0 => exact h0
          | inr hpos => exact absurd hzero (hord ⟨diff, hdiff_lt⟩ (Nat.ne_of_gt hpos))
        have hsum_mod : (i.val + (p - j.val)) % p = 0 := hd0
        have hi_eq_j : i.val = j.val := by
          have h1' : ((i.val + (p - j.val)) + j.val) % p = j.val % p := by
            rw [Nat.add_mod, hsum_mod, Nat.zero_add, Nat.mod_mod]
          rw [mod_add_cancel_right i.val j.val j.isLt,
              Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt j.isLt] at h1'
          exact h1'
        exact Fin.ext hi_eq_j
      have hH_add : ∀ i j : Fin p, ∃ k : Fin p, add (H i) (H j) = H k := fun i j =>
        ⟨⟨(i.val + j.val) % p, Nat.mod_lt _ hp_pos⟩,
          (ab_addN_add add e0 he0_add hassoc i.val j.val a).trans
            (ab_addN_mod add e0 p he0_add hassoc hchar (i.val + j.val) a)⟩
      have hH_neg : ∀ i : Fin p, ∃ j : Fin p, neg (H i) = H j := fun i => by
        refine ⟨⟨(p - i.val) % p, Nat.mod_lt _ hp_pos⟩, ?_⟩
        apply ab_cancel_l add e0 neg he0_add hcomm hassoc hneg (H i)
        rw [hneg (H i)]
        change e0 = add (addN add e0 i.val a) (addN add e0 ((p - i.val) % p) a)
        rw [← ab_addN_mod add e0 p he0_add hassoc hchar (p - i.val) a,
            ab_addN_add add e0 he0_add hassoc, Nat.add_comm i.val (p - i.val),
            Nat.sub_add_cancel (Nat.le_of_lt i.isLt), hchar a]
      obtain ⟨m, addQ, e0Q, negQ, proj, repr, hn_eq, hm_pos, hpr, hproj_iff, hpe0,
              hproj_add, _, haddQ_e0, he0_addQ, haddQ_comm, haddQ_assoc, haddQ_neg⟩ :=
        fin_abelian_quotient hp_pos add e0 neg hadd_e0 he0_add hcomm hassoc hneg H hH_inj hH_add hH_neg
      have hm_lt_n : m < n := by
        have h2 : m * 2 ≤ m * p := Nat.mul_le_mul_left m hp.1
        rw [Nat.mul_succ, Nat.mul_one] at h2
        rw [hn_eq]
        exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hm_pos m) h2
      have hm_le_b : m ≤ b := Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hm_lt_n hnb)
      have hcharQ : ∀ i : Fin m, addN addQ e0Q p i = e0Q := fun i => by
        rw [← hpr i, ← proj_addN add e0 addQ e0Q proj hpe0 hproj_add p (repr i), hchar, hpe0]
      obtain ⟨bsQ, hm_pow, hbsQ_inj⟩ :=
        ih m hm_le_b hm_pos addQ e0Q negQ haddQ_e0 he0_addQ haddQ_comm haddQ_assoc haddQ_neg hcharQ
      let bs : List (Fin n) := a :: bsQ.map repr
      have hlen : bs.length = bsQ.length + 1 := by simp [bs]
      have hn_pow : n = p ^ bs.length := by
        rw [hlen, Nat.pow_succ, ← hm_pow, hn_eq]
      refine ⟨bs, hn_pow, ?_⟩
      intro x y hxy
      dsimp only [bs, evalBasis] at hxy
      have hproj_a : ∀ r : Nat, proj (addN add e0 r a) = e0Q := fun r => by
        rw [ab_addN_mod add e0 p he0_add hassoc hchar r a]
        have h := (hproj_iff e0 (H ⟨r % p, Nat.mod_lt r hp_pos⟩)).mpr
          ⟨⟨r % p, Nat.mod_lt r hp_pos⟩, (he0_add _).symm⟩
        exact h.symm.trans hpe0
      have hp_eq := congrArg proj hxy
      rw [hproj_add, hproj_add, hproj_a, hproj_a, he0_addQ, he0_addQ,
          evalBasis_proj add e0 addQ e0Q proj repr hpe0 hproj_add hpr bsQ (x.val / p),
          evalBasis_proj add e0 addQ e0Q proj repr hpe0 hproj_add hpr bsQ (y.val / p)] at hp_eq
      have hx_div_lt : x.val / p < p ^ bsQ.length :=
        div_lt_of_lt_mul hp_pos (Nat.lt_of_lt_of_eq x.isLt (by rw [hlen, Nat.pow_succ]))
      have hy_div_lt : y.val / p < p ^ bsQ.length :=
        div_lt_of_lt_mul hp_pos (Nat.lt_of_lt_of_eq y.isLt (by rw [hlen, Nat.pow_succ]))
      have hdiv_eq : x.val / p = y.val / p :=
        congrArg Fin.val (hbsQ_inj ⟨x.val / p, hx_div_lt⟩ ⟨y.val / p, hy_div_lt⟩ hp_eq)
      rw [hdiv_eq] at hxy
      rw [hcomm (addN add e0 (x.val % p) a), hcomm (addN add e0 (y.val % p) a)] at hxy
      have hlo_eq := ab_cancel_l add e0 neg he0_add hcomm hassoc hneg _ _ _ hxy
      have hmod_eq : x.val % p = y.val % p :=
        congrArg Fin.val (hH_inj ⟨x.val % p, Nat.mod_lt _ hp_pos⟩ ⟨y.val % p, Nat.mod_lt _ hp_pos⟩ hlo_eq)
      apply Fin.ext
      rw [← Nat.div_add_mod x.val p, ← Nat.div_add_mod y.val p, hdiv_eq, hmod_eq]

/-- **Gaussian Prime-Square Spectrum Engine (`[propext]` only, ZERO Mathlib):**
    For any prime `p ≡ 3 (mod 4)`, every finite Abelian group `(Fin n, add, e0, neg)` (`n ≥ 1`)
    of exponent `p` with a Gaussian endomorphism `J` (`J (J x) = neg x`) has `∃ k, n = (p * p) ^ k`. -/
private theorem fin_abelian_gaussian_prime_sq {p : Nat} (hp : IsPrimeSpec p) (hp4 : p % 4 = 3) :
    ∀ (bound n : Nat), n ≤ bound → 1 ≤ n →
    ∀ (add : Fin n → Fin n → Fin n) (e0 : Fin n) (neg J : Fin n → Fin n),
      (∀ x, add x e0 = x) → (∀ x, add e0 x = x) →
      (∀ x y, add x y = add y x) → (∀ x y z, add (add x y) z = add x (add y z)) →
      (∀ x, add x (neg x) = e0) → (∀ x, addN add e0 p x = e0) →
      (∀ x y, J (add x y) = add (J x) (J y)) → (∀ x, J (J x) = neg x) →
      ∃ k : Nat, n = (p * p) ^ k := by
  have hp_pos : 0 < p := Nat.lt_of_lt_of_le (by decide) hp.1
  have hd_pos : 0 < p * p := Nat.mul_pos hp_pos hp_pos
  have hd_ge2 : 2 ≤ p * p := by
    have h := Nat.mul_le_mul hp.1 hp.1
    exact Nat.le_trans (by decide) h
  intro bound
  induction bound with
  | zero => intro n hn h1; exact absurd (Nat.le_trans h1 hn) (by decide)
  | succ b ih =>
    intro n hnb h1 add e0 neg J hadd_e0 he0_add hcomm hassoc hneg hchar hJhom hJ2
    cases Nat.eq_or_lt_of_le h1 with
    | inl hn1 => exact ⟨0, hn1.symm⟩
    | inr hn2 =>
      let x0 : Fin n := ⟨0, h1⟩
      let x1 : Fin n := ⟨1, hn2⟩
      let a : Fin n := match natEqBool e0.val 0 with | true => x1 | false => x0
      have ha_ne : a ≠ e0 := by
        dsimp only [a]
        cases h0 : natEqBool e0.val 0 with
        | true =>
          have he0 : e0.val = 0 := natEqBool_eq h0
          intro h; have h10 := congrArg Fin.val h; rw [he0] at h10; cases h10
        | false =>
          intro h; have h0e := congrArg Fin.val h
          rw [← h0e] at h0; cases h0
      have hord : ∀ k : Nat, k % p ≠ 0 → addN add e0 k a ≠ e0 := by
        intro k hk hzero
        rw [ab_addN_mod add e0 p he0_add hassoc hchar k a] at hzero
        obtain ⟨u, _, hu⟩ := prime_mod_inv hp (k % p) (Nat.pos_of_ne_zero hk) (Nat.mod_lt k hp_pos)
        have h1a : addN add e0 1 a = e0 := by
          calc addN add e0 1 a
              = addN add e0 ((u * (k % p)) % p) a := by rw [hu]
            _ = addN add e0 (u * (k % p)) a := (ab_addN_mod add e0 p he0_add hassoc hchar _ a).symm
            _ = addN add e0 u (addN add e0 (k % p) a) := ab_addN_mul add e0 he0_add hassoc u _ a
            _ = addN add e0 u e0 := by rw [hzero]
            _ = e0 := ab_addN_zero add e0 he0_add u
        exact ha_ne ((hadd_e0 a).symm.trans h1a)
      have hJe0 : J e0 = e0 := ab_hom_e0 add e0 neg he0_add hcomm hassoc hneg J hJhom
      have hJaddN : ∀ r x, J (addN add e0 r x) = addN add e0 r (J x) :=
        ab_hom_addN add e0 neg he0_add hcomm hassoc hneg J hJhom
      have hneg_addN : ∀ r x, neg (addN add e0 r x) = addN add e0 r (neg x) :=
        ab_hom_addN add e0 neg he0_add hcomm hassoc hneg neg
          (ab_neg_hom add e0 neg he0_add hcomm hassoc hneg)
      let H : Fin (p * p) → Fin n := fun idx =>
        add (addN add e0 (idx.val / p) a) (addN add e0 (idx.val % p) (J a))
      have hlin_zero : ∀ r s : Nat, r < p → s < p →
          add (addN add e0 r a) (addN add e0 s (J a)) = e0 → r = 0 ∧ s = 0 := by
        intro r s hr hs hrs
        have h1' : add (addN add e0 r (J a)) (addN add e0 s (neg a)) = e0 := by
          have h := congrArg J hrs
          rw [hJhom, hJaddN r a, hJaddN s (J a), hJ2 a, hJe0] at h
          exact h
        have h2' : addN add e0 (r * r + s * s) a = e0 := by
          have hr_eq : addN add e0 r a = neg (addN add e0 s (J a)) :=
            ab_cancel_l add e0 neg he0_add hcomm hassoc hneg (addN add e0 s (J a)) _ _
              ((hcomm _ _).trans (hrs.trans (hneg _).symm))
          have hs_eq : addN add e0 s a = addN add e0 r (J a) := by
            have h3 := h1'
            rw [← hneg_addN s a] at h3
            exact ab_cancel_l add e0 neg he0_add hcomm hassoc hneg (neg (addN add e0 s a)) _ _
              ((hcomm _ _).trans ((hneg _).trans ((hcomm _ _).trans h3).symm))
          calc addN add e0 (r * r + s * s) a
              = add (addN add e0 (r * r) a) (addN add e0 (s * s) a) :=
                  (ab_addN_add add e0 he0_add hassoc _ _ a).symm
            _ = add (addN add e0 r (addN add e0 r a)) (addN add e0 s (addN add e0 s a)) := by
                  rw [ab_addN_mul add e0 he0_add hassoc, ab_addN_mul add e0 he0_add hassoc]
            _ = add (addN add e0 r (neg (addN add e0 s (J a))))
                    (addN add e0 s (addN add e0 r (J a))) := by rw [hr_eq, hs_eq]
            _ = add (neg (addN add e0 (r * s) (J a))) (addN add e0 (r * s) (J a)) := by
                  rw [← hneg_addN r, ← ab_addN_mul add e0 he0_add hassoc r s (J a),
                      ← ab_addN_mul add e0 he0_add hassoc s r (J a), Nat.mul_comm s r]
            _ = e0 := (hcomm _ _).trans (hneg _)
        have hmod0 : (r * r + s * s) % p = 0 := by
          cases Nat.eq_zero_or_pos ((r * r + s * s) % p) with
          | inl h0 => exact h0
          | inr hpos => exact absurd h2' (hord (r * r + s * s) (Nat.ne_of_gt hpos))
        exact euler_mod4_3 hp hp4 hr hs hmod0
      have hH_inj : ∀ i j : Fin (p * p), H i = H j → i = j := by
        intro i j hij
        have hi1 : i.val / p < p := div_lt_of_lt_mul hp_pos i.isLt
        have hj1 : j.val / p < p := div_lt_of_lt_mul hp_pos j.isLt
        have hi2 : i.val % p < p := Nat.mod_lt _ hp_pos
        have hj2 : j.val % p < p := Nat.mod_lt _ hp_pos
        let dr := (i.val / p + (p - j.val / p)) % p
        let ds := (i.val % p + (p - j.val % p)) % p
        have hdiff : add (addN add e0 dr a) (addN add e0 ds (J a)) = e0 := by
          rw [← ab_addN_mod add e0 p he0_add hassoc hchar _ a,
              ← ab_addN_mod add e0 p he0_add hassoc hchar _ (J a),
              ← ab_addN_add add e0 he0_add hassoc, ← ab_addN_add add e0 he0_add hassoc,
              ab_rearrange add hcomm hassoc]
          change add (H i) _ = e0
          rw [hij]
          dsimp only [H]
          rw [ab_rearrange add hcomm hassoc,
              ab_addN_add add e0 he0_add hassoc, ab_addN_add add e0 he0_add hassoc,
              Nat.add_comm (j.val / p), Nat.sub_add_cancel (Nat.le_of_lt hj1),
              Nat.add_comm (j.val % p), Nat.sub_add_cancel (Nat.le_of_lt hj2),
              hchar a, hchar (J a), hadd_e0]
        obtain ⟨hdr0, hds0⟩ := hlin_zero dr ds (Nat.mod_lt _ hp_pos) (Nat.mod_lt _ hp_pos) hdiff
        have hdr0' : (i.val / p + (p - j.val / p)) % p = 0 := hdr0
        have hds0' : (i.val % p + (p - j.val % p)) % p = 0 := hds0
        have hdiv_eq : i.val / p = j.val / p := by
          have h1' : ((i.val / p + (p - j.val / p)) + j.val / p) % p = (j.val / p) % p := by
            rw [Nat.add_mod, hdr0', Nat.zero_add, Nat.mod_mod]
          rw [mod_add_cancel_right _ _ hj1, Nat.mod_eq_of_lt hi1, Nat.mod_eq_of_lt hj1] at h1'
          exact h1'
        have hmod_eq : i.val % p = j.val % p := by
          have h1' : ((i.val % p + (p - j.val % p)) + j.val % p) % p = (j.val % p) % p := by
            rw [Nat.add_mod, hds0', Nat.zero_add, Nat.mod_mod]
          rw [mod_add_cancel_right _ _ hj2, Nat.mod_eq_of_lt hi2, Nat.mod_eq_of_lt hj2] at h1'
          exact h1'
        apply Fin.ext
        rw [← Nat.div_add_mod i.val p, ← Nat.div_add_mod j.val p, hdiv_eq, hmod_eq]
      have hmkIdx : ∀ r s : Nat, r < p → s < p →
          ∃ k : Fin (p * p), k.val / p = r ∧ k.val % p = s := fun r s hr hs => by
        have hlt : r * p + s < p * p := by
          have h1' : (r + 1) * p ≤ p * p := Nat.mul_le_mul_right p hr
          rw [Nat.succ_mul] at h1'
          exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hs _) h1'
        exact ⟨⟨r * p + s, hlt⟩, mul_add_div_eq hp_pos r s hs, mul_add_mod_eq r s hs⟩
      have hH_add : ∀ i j : Fin (p * p), ∃ k : Fin (p * p), add (H i) (H j) = H k := fun i j => by
        obtain ⟨k, hk1, hk2⟩ := hmkIdx ((i.val / p + j.val / p) % p) ((i.val % p + j.val % p) % p)
          (Nat.mod_lt _ hp_pos) (Nat.mod_lt _ hp_pos)
        refine ⟨k, ?_⟩
        dsimp only [H]
        rw [hk1, hk2, ab_rearrange add hcomm hassoc,
            ab_addN_add add e0 he0_add hassoc, ab_addN_add add e0 he0_add hassoc,
            ab_addN_mod add e0 p he0_add hassoc hchar _ a,
            ab_addN_mod add e0 p he0_add hassoc hchar _ (J a)]
      have hH_neg : ∀ i : Fin (p * p), ∃ j : Fin (p * p), neg (H i) = H j := fun i => by
        have hneg_elem : ∀ u : Fin n, ∀ r : Nat, r < p → neg (addN add e0 r u) = addN add e0 ((p - r) % p) u := by
          intro u r hr
          apply ab_cancel_l add e0 neg he0_add hcomm hassoc hneg (addN add e0 r u)
          rw [hneg, ← ab_addN_mod add e0 p he0_add hassoc hchar (p - r) u,
              ab_addN_add add e0 he0_add hassoc, Nat.add_comm r (p - r),
              Nat.sub_add_cancel (Nat.le_of_lt hr), hchar u]
        obtain ⟨j, hj1, hj2⟩ := hmkIdx ((p - i.val / p) % p) ((p - i.val % p) % p)
          (Nat.mod_lt _ hp_pos) (Nat.mod_lt _ hp_pos)
        refine ⟨j, ?_⟩
        dsimp only [H]
        rw [hj1, hj2, ab_neg_hom add e0 neg he0_add hcomm hassoc hneg,
            hneg_elem a (i.val / p) (div_lt_of_lt_mul hp_pos i.isLt),
            hneg_elem (J a) (i.val % p) (Nat.mod_lt _ hp_pos)]
      have hH_J : ∀ i : Fin (p * p), ∃ j : Fin (p * p), J (H i) = H j := fun i => by
        have hneg_elem : ∀ r : Nat, r < p → addN add e0 r (neg a) = addN add e0 ((p - r) % p) a := by
          intro r hr
          rw [← hneg_addN r a]
          apply ab_cancel_l add e0 neg he0_add hcomm hassoc hneg (addN add e0 r a)
          rw [hneg, ← ab_addN_mod add e0 p he0_add hassoc hchar (p - r) a,
              ab_addN_add add e0 he0_add hassoc, Nat.add_comm r (p - r),
              Nat.sub_add_cancel (Nat.le_of_lt hr), hchar a]
        obtain ⟨j, hj1, hj2⟩ := hmkIdx ((p - i.val % p) % p) (i.val / p)
          (Nat.mod_lt _ hp_pos) (div_lt_of_lt_mul hp_pos i.isLt)
        refine ⟨j, ?_⟩
        dsimp only [H]
        rw [hj1, hj2, hJhom, hJaddN, hJaddN, hJ2 a, hneg_elem (i.val % p) (Nat.mod_lt _ hp_pos), hcomm]
      obtain ⟨m, addQ, e0Q, negQ, proj, repr, hn_eq, hm_pos, hpr, hproj_iff, hpe0,
              hproj_add, hproj_neg, haddQ_e0, he0_addQ, haddQ_comm, haddQ_assoc, haddQ_neg⟩ :=
        fin_abelian_quotient hd_pos add e0 neg hadd_e0 he0_add hcomm hassoc hneg H hH_inj hH_add hH_neg
      have hm_lt_n : m < n := by
        have h2 : m * 2 ≤ m * (p * p) := Nat.mul_le_mul_left m hd_ge2
        rw [Nat.mul_succ, Nat.mul_one] at h2
        rw [hn_eq]
        exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hm_pos m) h2
      have hm_le_b : m ≤ b := Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hm_lt_n hnb)
      have hcharQ : ∀ i : Fin m, addN addQ e0Q p i = e0Q := fun i => by
        rw [← hpr i, ← proj_addN add e0 addQ e0Q proj hpe0 hproj_add p (repr i), hchar, hpe0]
      let JQ : Fin m → Fin m := fun i => proj (J (repr i))
      have hproj_J : ∀ x, proj (J x) = JQ (proj x) := fun x => by
        dsimp only [JQ]
        obtain ⟨k, hk⟩ := (hproj_iff x (repr (proj x))).mp (hpr (proj x)).symm
        obtain ⟨k', hk'⟩ := hH_J k
        apply (hproj_iff _ _).mpr
        refine ⟨k', ?_⟩
        rw [hk, hJhom, hk']
      have hJQ_hom : ∀ i j, JQ (addQ i j) = addQ (JQ i) (JQ j) := fun i j => by
        calc JQ (addQ i j)
            = JQ (addQ (proj (repr i)) (proj (repr j))) := by rw [hpr i, hpr j]
          _ = JQ (proj (add (repr i) (repr j))) := by rw [← hproj_add]
          _ = proj (J (add (repr i) (repr j))) := (hproj_J _).symm
          _ = proj (add (J (repr i)) (J (repr j))) := by rw [hJhom]
          _ = addQ (JQ i) (JQ j) := hproj_add _ _
      have hJQ_2 : ∀ i, JQ (JQ i) = negQ i := fun i => by
        calc JQ (JQ i) = proj (J (J (repr i))) := by rw [← hproj_J (J (repr i))]
             _ = proj (neg (repr i)) := by rw [hJ2]
             _ = negQ i := by rw [hproj_neg, hpr i]
      obtain ⟨k, hm_pow⟩ :=
        ih m hm_le_b hm_pos addQ e0Q negQ JQ haddQ_e0 he0_addQ haddQ_comm haddQ_assoc haddQ_neg
          hcharQ hJQ_hom hJQ_2
      refine ⟨k + 1, ?_⟩
      rw [hn_eq, hm_pow, Nat.pow_succ]

/-- **Gaussian Order-9 Spectrum Engine (`[propext]` only, ZERO Mathlib):**
    Every finite Abelian group `(Fin n, add, e0, neg)` (`n ≥ 1`) with `9 • x = e0` and Gaussian
    endomorphism `J` (`J² = -id`) satisfies `∃ k, n = 9 ^ k`. -/
private theorem fin_abelian_gaussian_9_pow :
    ∀ (bound n : Nat), n ≤ bound → 1 ≤ n →
    ∀ (add : Fin n → Fin n → Fin n) (e0 : Fin n) (neg J : Fin n → Fin n),
      (∀ x, add x e0 = x) → (∀ x, add e0 x = x) →
      (∀ x y, add x y = add y x) → (∀ x y z, add (add x y) z = add x (add y z)) →
      (∀ x, add x (neg x) = e0) → (∀ x, addN add e0 9 x = e0) →
      (∀ x y, J (add x y) = add (J x) (J y)) → (∀ x, J (J x) = neg x) →
      ∃ k : Nat, n = 9 ^ k := by
  have hp3 : IsPrimeSpec 3 := prime_of_trial_div 3 1 (by decide) (by decide) rfl
  have hp3_4 : 3 % 4 = 3 := rfl
  have hp3_pos : 0 < 3 := by decide
  have hd_pos : 0 < 9 := by decide
  intro bound
  induction bound with
  | zero => intro n hn h1; exact absurd (Nat.le_trans h1 hn) (by decide)
  | succ b ih =>
    intro n hnb h1 add e0 neg J hadd_e0 he0_add hcomm hassoc hneg hchar9 hJhom hJ2
    cases Nat.eq_or_lt_of_le h1 with
    | inl hn1 => exact ⟨0, hn1.symm⟩
    | inr hn2 =>
      let x0 : Fin n := ⟨0, h1⟩
      let x1 : Fin n := ⟨1, hn2⟩
      let a0 : Fin n := match natEqBool e0.val 0 with | true => x1 | false => x0
      have ha0_ne : a0 ≠ e0 := by
        dsimp only [a0]
        cases h0 : natEqBool e0.val 0 with
        | true =>
          have he0 : e0.val = 0 := natEqBool_eq h0
          intro h; have h10 := congrArg Fin.val h; rw [he0] at h10; cases h10
        | false =>
          intro h; have h0e := congrArg Fin.val h
          rw [← h0e] at h0; cases h0
      -- Pick element `a` of exact order 3 (`a ≠ e0 ∧ addN 3 a = e0`)
      let a : Fin n := match natEqBool (addN add e0 3 a0).val e0.val with
                       | true  => a0
                       | false => addN add e0 3 a0
      have ha_ne : a ≠ e0 := by
        dsimp only [a]
        cases h3 : natEqBool (addN add e0 3 a0).val e0.val with
        | true => exact ha0_ne
        | false =>
          intro h; have hv := congrArg Fin.val h
          rw [hv, natEqBool_refl] at h3; cases h3
      have ha_ord3 : addN add e0 3 a = e0 := by
        dsimp only [a]
        cases h3 : natEqBool (addN add e0 3 a0).val e0.val with
        | true => exact finEq_of_natEqBool h3
        | false =>
          rw [← ab_addN_mul add e0 he0_add hassoc 3 3 a0]
          exact hchar9 a0
      have hJe0 : J e0 = e0 := ab_hom_e0 add e0 neg he0_add hcomm hassoc hneg J hJhom
      have hJaddN : ∀ r x, J (addN add e0 r x) = addN add e0 r (J x) :=
        ab_hom_addN add e0 neg he0_add hcomm hassoc hneg J hJhom
      have hneg_addN : ∀ r x, neg (addN add e0 r x) = addN add e0 r (neg x) :=
        ab_hom_addN add e0 neg he0_add hcomm hassoc hneg neg
          (ab_neg_hom add e0 neg he0_add hcomm hassoc hneg)
      have hJa_ord3 : addN add e0 3 (J a) = e0 := by
        rw [← hJaddN 3 a, ha_ord3, hJe0]
      have hmod3_elem : ∀ u : Fin n, addN add e0 3 u = e0 → ∀ r, addN add e0 r u = addN add e0 (r % 3) u := by
        intro u hu3 r
        have hdiv : 3 * (r / 3) + r % 3 = r := Nat.div_add_mod r 3
        calc addN add e0 r u
            = addN add e0 (3 * (r / 3) + r % 3) u := by rw [hdiv]
          _ = add (addN add e0 (3 * (r / 3)) u) (addN add e0 (r % 3) u) :=
                (ab_addN_add add e0 he0_add hassoc _ _ u).symm
          _ = add (addN add e0 (r / 3) (addN add e0 3 u)) (addN add e0 (r % 3) u) := by
                rw [Nat.mul_comm 3 (r / 3), ab_addN_mul add e0 he0_add hassoc]
          _ = addN add e0 (r % 3) u := by rw [hu3, ab_addN_zero add e0 he0_add, he0_add]
      have hord : ∀ k : Nat, k % 3 ≠ 0 → addN add e0 k a ≠ e0 := by
        intro k hk hzero
        rw [hmod3_elem a ha_ord3 k] at hzero
        obtain ⟨u, _, hu⟩ := prime_mod_inv hp3 (k % 3) (Nat.pos_of_ne_zero hk) (Nat.mod_lt k hp3_pos)
        have h1a : addN add e0 1 a = e0 := by
          calc addN add e0 1 a
              = addN add e0 ((u * (k % 3)) % 3) a := by rw [hu]
            _ = addN add e0 (u * (k % 3)) a := (hmod3_elem a ha_ord3 _).symm
            _ = addN add e0 u (addN add e0 (k % 3) a) := ab_addN_mul add e0 he0_add hassoc u _ a
            _ = addN add e0 u e0 := by rw [hzero]
            _ = e0 := ab_addN_zero add e0 he0_add u
        exact ha_ne ((hadd_e0 a).symm.trans h1a)
      let H : Fin 9 → Fin n := fun idx =>
        add (addN add e0 (idx.val / 3) a) (addN add e0 (idx.val % 3) (J a))
      have hlin_zero : ∀ r s : Nat, r < 3 → s < 3 →
          add (addN add e0 r a) (addN add e0 s (J a)) = e0 → r = 0 ∧ s = 0 := by
        intro r s hr hs hrs
        have h1' : add (addN add e0 r (J a)) (addN add e0 s (neg a)) = e0 := by
          have h := congrArg J hrs
          rw [hJhom, hJaddN r a, hJaddN s (J a), hJ2 a, hJe0] at h
          exact h
        have h2' : addN add e0 (r * r + s * s) a = e0 := by
          have hr_eq : addN add e0 r a = neg (addN add e0 s (J a)) :=
            ab_cancel_l add e0 neg he0_add hcomm hassoc hneg (addN add e0 s (J a)) _ _
              ((hcomm _ _).trans (hrs.trans (hneg _).symm))
          have hs_eq : addN add e0 s a = addN add e0 r (J a) := by
            have h3 := h1'
            rw [← hneg_addN s a] at h3
            exact ab_cancel_l add e0 neg he0_add hcomm hassoc hneg (neg (addN add e0 s a)) _ _
              ((hcomm _ _).trans ((hneg _).trans ((hcomm _ _).trans h3).symm))
          calc addN add e0 (r * r + s * s) a
              = add (addN add e0 (r * r) a) (addN add e0 (s * s) a) :=
                  (ab_addN_add add e0 he0_add hassoc _ _ a).symm
            _ = add (addN add e0 r (addN add e0 r a)) (addN add e0 s (addN add e0 s a)) := by
                  rw [ab_addN_mul add e0 he0_add hassoc, ab_addN_mul add e0 he0_add hassoc]
            _ = add (addN add e0 r (neg (addN add e0 s (J a))))
                    (addN add e0 s (addN add e0 r (J a))) := by rw [hr_eq, hs_eq]
            _ = add (neg (addN add e0 (r * s) (J a))) (addN add e0 (r * s) (J a)) := by
                  rw [← hneg_addN r, ← ab_addN_mul add e0 he0_add hassoc r s (J a),
                      ← ab_addN_mul add e0 he0_add hassoc s r (J a), Nat.mul_comm s r]
            _ = e0 := (hcomm _ _).trans (hneg _)
        have hmod0 : (r * r + s * s) % 3 = 0 := by
          cases Nat.eq_zero_or_pos ((r * r + s * s) % 3) with
          | inl h0 => exact h0
          | inr hpos => exact absurd h2' (hord (r * r + s * s) (Nat.ne_of_gt hpos))
        exact euler_mod4_3 hp3 hp3_4 hr hs hmod0
      have hH_inj : ∀ i j : Fin 9, H i = H j → i = j := by
        intro i j hij
        have hi1 : i.val / 3 < 3 := div_lt_of_lt_mul hp3_pos i.isLt
        have hj1 : j.val / 3 < 3 := div_lt_of_lt_mul hp3_pos j.isLt
        have hi2 : i.val % 3 < 3 := Nat.mod_lt _ hp3_pos
        have hj2 : j.val % 3 < 3 := Nat.mod_lt _ hp3_pos
        let dr := (i.val / 3 + (3 - j.val / 3)) % 3
        let ds := (i.val % 3 + (3 - j.val % 3)) % 3
        have hdiff : add (addN add e0 dr a) (addN add e0 ds (J a)) = e0 := by
          rw [← hmod3_elem a ha_ord3, ← hmod3_elem (J a) hJa_ord3,
              ← ab_addN_add add e0 he0_add hassoc, ← ab_addN_add add e0 he0_add hassoc,
              ab_rearrange add hcomm hassoc]
          change add (H i) _ = e0
          rw [hij]
          dsimp only [H]
          rw [ab_rearrange add hcomm hassoc,
              ab_addN_add add e0 he0_add hassoc, ab_addN_add add e0 he0_add hassoc,
              Nat.add_comm (j.val / 3), Nat.sub_add_cancel (Nat.le_of_lt hj1),
              Nat.add_comm (j.val % 3), Nat.sub_add_cancel (Nat.le_of_lt hj2),
              ha_ord3, hJa_ord3, hadd_e0]
        obtain ⟨hdr0, hds0⟩ := hlin_zero dr ds (Nat.mod_lt _ hp3_pos) (Nat.mod_lt _ hp3_pos) hdiff
        have hdr0' : (i.val / 3 + (3 - j.val / 3)) % 3 = 0 := hdr0
        have hds0' : (i.val % 3 + (3 - j.val % 3)) % 3 = 0 := hds0
        have hdiv_eq : i.val / 3 = j.val / 3 := by
          have h1' : ((i.val / 3 + (3 - j.val / 3)) + j.val / 3) % 3 = (j.val / 3) % 3 := by
            rw [Nat.add_mod, hdr0', Nat.zero_add, Nat.mod_mod]
          rw [mod_add_cancel_right _ _ hj1, Nat.mod_eq_of_lt hi1, Nat.mod_eq_of_lt hj1] at h1'
          exact h1'
        have hmod_eq : i.val % 3 = j.val % 3 := by
          have h1' : ((i.val % 3 + (3 - j.val % 3)) + j.val % 3) % 3 = (j.val % 3) % 3 := by
            rw [Nat.add_mod, hds0', Nat.zero_add, Nat.mod_mod]
          rw [mod_add_cancel_right _ _ hj2, Nat.mod_eq_of_lt hi2, Nat.mod_eq_of_lt hj2] at h1'
          exact h1'
        apply Fin.ext
        rw [← Nat.div_add_mod i.val 3, ← Nat.div_add_mod j.val 3, hdiv_eq, hmod_eq]
      have hmkIdx : ∀ r s : Nat, r < 3 → s < 3 →
          ∃ k : Fin 9, k.val / 3 = r ∧ k.val % 3 = s := fun r s hr hs => by
        have hlt : r * 3 + s < 9 := by
          have h1' : (r + 1) * 3 ≤ 9 := Nat.mul_le_mul_right 3 hr
          rw [Nat.succ_mul] at h1'
          exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hs _) h1'
        exact ⟨⟨r * 3 + s, hlt⟩, mul_add_div_eq hp3_pos r s hs, mul_add_mod_eq r s hs⟩
      have hH_add : ∀ i j : Fin 9, ∃ k : Fin 9, add (H i) (H j) = H k := fun i j => by
        obtain ⟨k, hk1, hk2⟩ := hmkIdx ((i.val / 3 + j.val / 3) % 3) ((i.val % 3 + j.val % 3) % 3)
          (Nat.mod_lt _ hp3_pos) (Nat.mod_lt _ hp3_pos)
        refine ⟨k, ?_⟩
        dsimp only [H]
        rw [hk1, hk2, ab_rearrange add hcomm hassoc,
            ab_addN_add add e0 he0_add hassoc, ab_addN_add add e0 he0_add hassoc,
            hmod3_elem a ha_ord3, hmod3_elem (J a) hJa_ord3]
      have hH_neg : ∀ i : Fin 9, ∃ j : Fin 9, neg (H i) = H j := fun i => by
        have hneg_elem : ∀ u : Fin n, addN add e0 3 u = e0 → ∀ r : Nat, r < 3 →
            neg (addN add e0 r u) = addN add e0 ((3 - r) % 3) u := by
          intro u hu3 r hr
          apply ab_cancel_l add e0 neg he0_add hcomm hassoc hneg (addN add e0 r u)
          rw [hneg, ← hmod3_elem u hu3 (3 - r), ab_addN_add add e0 he0_add hassoc,
              Nat.add_comm r (3 - r), Nat.sub_add_cancel (Nat.le_of_lt hr), hu3]
        obtain ⟨j, hj1, hj2⟩ := hmkIdx ((3 - i.val / 3) % 3) ((3 - i.val % 3) % 3)
          (Nat.mod_lt _ hp3_pos) (Nat.mod_lt _ hp3_pos)
        refine ⟨j, ?_⟩
        dsimp only [H]
        rw [hj1, hj2, ab_neg_hom add e0 neg he0_add hcomm hassoc hneg,
            hneg_elem a ha_ord3 (i.val / 3) (div_lt_of_lt_mul hp3_pos i.isLt),
            hneg_elem (J a) hJa_ord3 (i.val % 3) (Nat.mod_lt _ hp3_pos)]
      have hH_J : ∀ i : Fin 9, ∃ j : Fin 9, J (H i) = H j := fun i => by
        have hneg_elem : ∀ r : Nat, r < 3 → addN add e0 r (neg a) = addN add e0 ((3 - r) % 3) a := by
          intro r hr
          rw [← hneg_addN r a]
          apply ab_cancel_l add e0 neg he0_add hcomm hassoc hneg (addN add e0 r a)
          rw [hneg, ← hmod3_elem a ha_ord3 (3 - r), ab_addN_add add e0 he0_add hassoc,
              Nat.add_comm r (3 - r), Nat.sub_add_cancel (Nat.le_of_lt hr), ha_ord3]
        obtain ⟨j, hj1, hj2⟩ := hmkIdx ((3 - i.val % 3) % 3) (i.val / 3)
          (Nat.mod_lt _ hp3_pos) (div_lt_of_lt_mul hp3_pos i.isLt)
        refine ⟨j, ?_⟩
        dsimp only [H]
        rw [hj1, hj2, hJhom, hJaddN, hJaddN, hJ2 a, hneg_elem (i.val % 3) (Nat.mod_lt _ hp3_pos), hcomm]
      obtain ⟨m, addQ, e0Q, negQ, proj, repr, hn_eq, hm_pos, hpr, hproj_iff, hpe0,
              hproj_add, hproj_neg, haddQ_e0, he0_addQ, haddQ_comm, haddQ_assoc, haddQ_neg⟩ :=
        fin_abelian_quotient hd_pos add e0 neg hadd_e0 he0_add hcomm hassoc hneg H hH_inj hH_add hH_neg
      have hm_lt_n : m < n := by
        have h2 : m * 2 ≤ m * 9 := Nat.mul_le_mul_left m (by decide)
        rw [Nat.mul_succ, Nat.mul_one] at h2
        rw [hn_eq]
        exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hm_pos m) h2
      have hm_le_b : m ≤ b := Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hm_lt_n hnb)
      have hcharQ : ∀ i : Fin m, addN addQ e0Q 9 i = e0Q := fun i => by
        rw [← hpr i, ← proj_addN add e0 addQ e0Q proj hpe0 hproj_add 9 (repr i), hchar9, hpe0]
      let JQ : Fin m → Fin m := fun i => proj (J (repr i))
      have hproj_J : ∀ x, proj (J x) = JQ (proj x) := fun x => by
        dsimp only [JQ]
        obtain ⟨k, hk⟩ := (hproj_iff x (repr (proj x))).mp (hpr (proj x)).symm
        obtain ⟨k', hk'⟩ := hH_J k
        apply (hproj_iff _ _).mpr
        refine ⟨k', ?_⟩
        rw [hk, hJhom, hk']
      have hJQ_hom : ∀ i j, JQ (addQ i j) = addQ (JQ i) (JQ j) := fun i j => by
        calc JQ (addQ i j)
            = JQ (addQ (proj (repr i)) (proj (repr j))) := by rw [hpr i, hpr j]
          _ = JQ (proj (add (repr i) (repr j))) := by rw [← hproj_add]
          _ = proj (J (add (repr i) (repr j))) := (hproj_J _).symm
          _ = proj (add (J (repr i)) (J (repr j))) := by rw [hJhom]
          _ = addQ (JQ i) (JQ j) := hproj_add _ _
      have hJQ_2 : ∀ i, JQ (JQ i) = negQ i := fun i => by
        calc JQ (JQ i) = proj (J (J (repr i))) := by rw [← hproj_J (J (repr i))]
             _ = proj (neg (repr i)) := by rw [hJ2]
             _ = negQ i := by rw [hproj_neg, hpr i]
      obtain ⟨k, hm_pow⟩ :=
        ih m hm_le_b hm_pos addQ e0Q negQ JQ haddQ_e0 he0_addQ haddQ_comm haddQ_assoc haddQ_neg
          hcharQ hJQ_hom hJQ_2
      refine ⟨k + 1, ?_⟩
      rw [hn_eq, hm_pow, Nat.pow_succ]

/-! #### Constructive Converse Models Over `ℤ/Pℤ` and `(ℤ/Mℤ)[i]` (ALL `r`, ALL `q ≥ 1`!) -/

private theorem mod_add_cancel {p : Nat} (hp : 0 < p) (x y c : Nat)
    (h : (x + c) % p = (y + c) % p) : x % p = y % p := by
  let c' := p - c % p
  have hcc : (c + c') % p = 0 := by
    have h1 : (c % p + (p - c % p)) % p = ((c % p) % p + (p - c % p) % p) % p :=
      Nat.add_mod (c % p) (p - c % p) p
    rw [Nat.mod_mod] at h1
    rw [Nat.add_mod c c' p]
    change (c % p + (p - c % p) % p) % p = 0
    rw [← h1, Nat.add_comm (c % p), Nat.sub_add_cancel (Nat.le_of_lt (Nat.mod_lt c hp)), Nat.mod_self]
  calc x % p = (x % p + (c + c') % p) % p := by rw [hcc, Nat.add_zero, Nat.mod_mod]
       _ = ((x + c) + c') % p := by rw [← Nat.add_mod, Nat.add_assoc]
       _ = (((x + c) % p) + c' % p) % p := Nat.add_mod _ _ p
       _ = (((y + c) % p) + c' % p) % p := by rw [h]
       _ = ((y + c) + c') % p := (Nat.add_mod _ _ p).symm
       _ = (y % p + (c + c') % p) % p := by rw [Nat.add_assoc, Nat.add_mod]
       _ = y % p := by rw [hcc, Nat.add_zero, Nat.mod_mod]

private theorem ring_affine_E2m {p m a b : Nat} (hp : 0 < p)
    (hab1 : (a + b) % p = 1 % p)
    (h2ab : (2 * a * b) % p = 1 % p)
    (hb2m : (b ^ (2 * m)) % p = 2 % p) :
    SatisfiesE2m m (opAffineFp hp a b) := by
  have hiter : ∀ (y z : Fin p) (r : Nat),
      ((iterL (opAffineFp hp a b) y r z).val + b ^ r * y.val) % p =
      (y.val + b ^ r * z.val) % p := by
    intro y z r
    induction r with
    | zero =>
      rw [Nat.pow_zero, Nat.one_mul, Nat.one_mul]
      change (z.val + y.val) % p = (y.val + z.val) % p
      rw [Nat.add_comm]
    | succ s ih =>
      dsimp only [iterL, opAffineFp]
      have hstep : ((a * y.val + b * (iterL (opAffineFp hp a b) y s z).val) % p + b ^ (s + 1) * y.val) % p =
          ((a * y.val + b * ((iterL (opAffineFp hp a b) y s z).val + b ^ s * y.val))) % p := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.pow_succ, Nat.mul_comm (b ^ s) b,
            Nat.mul_assoc b (b ^ s) y.val, Nat.add_assoc (a * y.val), ← Nat.mul_add b]
      rw [hstep, Nat.add_mod, Nat.mul_mod b, ih, ← Nat.mul_mod b, ← Nat.add_mod,
          Nat.mul_add b y.val (b ^ s * z.val), ← Nat.add_assoc (a * y.val) (b * y.val),
          ← Nat.add_mul a b y.val, Nat.add_mod, Nat.mul_mod (a + b) y.val p, hab1,
          ← Nat.mul_mod 1 y.val p, Nat.one_mul, ← Nat.add_mod,
          ← Nat.mul_assoc b (b ^ s) z.val, Nat.mul_comm b (b ^ s), ← Nat.pow_succ]
  intro x y z
  apply Fin.ext
  have h1 := hiter y (opAffineFp hp a b z (opAffineFp hp a b y x)) (2 * m)
  rw [Nat.add_mod, Nat.mul_mod (b ^ (2 * m)) y.val p, hb2m, ← Nat.mul_mod 2 y.val p, ← Nat.add_mod] at h1
  rw [Nat.add_mod y.val, Nat.mul_mod (b ^ (2 * m)), hb2m, ← Nat.mul_mod 2, ← Nat.add_mod] at h1
  dsimp only [opAffineFp] at h1 ⊢
  -- Multiply `h1` by `b` and add `a * x.val`:
  -- `(a*x + b*inner + b*2*y) ≡ (a*x + b*y + 2*b*(a*z + b*(a*y + b*x)))`
  have h2 : (a * x.val + b * (iterL (opAffineFp hp a b) y (2 * m)
      (opAffineFp hp a b z (opAffineFp hp a b y x))).val + 2 * b * y.val) % p =
      (a * x.val + b * y.val + 2 * b * (a * z.val + b * (a * y.val + b * x.val))) % p := by
    have hL : (a * x.val + b * (iterL (opAffineFp hp a b) y (2 * m)
        (opAffineFp hp a b z (opAffineFp hp a b y x))).val + 2 * b * y.val) % p =
        (a * x.val + b * ((iterL (opAffineFp hp a b) y (2 * m)
        (opAffineFp hp a b z (opAffineFp hp a b y x))).val + 2 * y.val)) % p := by
      have heq : a * x.val + b * ((iterL (opAffineFp hp a b) y (2 * m)
          (opAffineFp hp a b z (opAffineFp hp a b y x))).val + 2 * y.val) =
          a * x.val + b * (iterL (opAffineFp hp a b) y (2 * m)
          (opAffineFp hp a b z (opAffineFp hp a b y x))).val + 2 * b * y.val := by
        rw [Nat.mul_add b, ← Nat.add_assoc (a * x.val), Nat.mul_left_comm b 2 y.val, ← Nat.mul_assoc 2 b y.val]
      rw [heq]
    have hR : (a * x.val + b * y.val + 2 * b * (a * z.val + b * (a * y.val + b * x.val))) % p =
        (a * x.val + b * (y.val + 2 * ((a * z.val + b * ((a * y.val + b * x.val) % p)) % p))) % p := by
      have heq : a * x.val + b * y.val + 2 * b * (a * z.val + b * (a * y.val + b * x.val)) =
          a * x.val + b * (y.val + 2 * (a * z.val + b * (a * y.val + b * x.val))) := by
        rw [Nat.mul_add b y.val, ← Nat.add_assoc (a * x.val), Nat.mul_left_comm b 2, ← Nat.mul_assoc 2 b]
      have hinner : (a * z.val + b * (a * y.val + b * x.val)) % p =
          ((a * z.val + b * ((a * y.val + b * x.val) % p)) % p) % p := by
        rw [Nat.mod_mod, Nat.add_mod (a * z.val), Nat.add_mod (a * z.val),
            Nat.mul_mod b (a * y.val + b * x.val) p, Nat.mul_mod b ((a * y.val + b * x.val) % p) p, Nat.mod_mod]
      rw [heq, Nat.add_mod (a * x.val), Nat.add_mod (a * x.val) (b * (y.val + _)),
          Nat.mul_mod b (y.val + _), Nat.mul_mod b (y.val + 2 * _),
          Nat.add_mod y.val (2 * _), Nat.add_mod y.val (2 * ((a * z.val + _) % p)),
          Nat.mul_mod 2 (a * z.val + _), Nat.mul_mod 2 ((a * z.val + _) % p), hinner]
    have h1' : ((iterL (opAffineFp hp a b) y (2 * m) (opAffineFp hp a b z (opAffineFp hp a b y x))).val + 2 * y.val) % p =
        (y.val + 2 * ((a * z.val + b * ((a * y.val + b * x.val) % p)) % p)) % p := h1
    rw [hL, hR, Nat.add_mod (a * x.val), Nat.add_mod (a * x.val) (b * (y.val + _)),
        Nat.mul_mod b, Nat.mul_mod b (y.val + _), h1']
  -- Now prove the RHS equals `(z.val + 2 * b * y.val) % p`!
  -- First note `(2 * b * b + 1) % p = (2 * b) % p`:
  -- Because `2 * b * (a + b) = 2*a*b + 2*b*b ≡ 1 + 2*b*b`, and `2 * b * (a + b) ≡ 2 * b`!
  have h2b2 : (2 * b * b + 1) % p = (2 * b) % p := by
    calc (2 * b * b + 1) % p
        = ((2 * b * b) % p + 1 % p) % p := Nat.add_mod _ _ p
      _ = ((2 * b * b) % p + (2 * a * b) % p) % p := by rw [← h2ab]
      _ = (2 * b * b + 2 * a * b) % p := (Nat.add_mod _ _ p).symm
      _ = (2 * b * (a + b)) % p := by
            rw [Nat.mul_add (2 * b) a b, Nat.mul_right_comm 2 b a, Nat.add_comm]
      _ = ((2 * b) % p * ((a + b) % p)) % p := Nat.mul_mod _ _ p
      _ = ((2 * b) % p * (1 % p)) % p := by rw [hab1]
      _ = (2 * b * 1) % p := (Nat.mul_mod _ _ p).symm
      _ = (2 * b) % p := by rw [Nat.mul_one]
  -- Next note `(a + 2 * b * b * b) % p = 0`:
  -- Add `b` to both sides: `(a + b) + 2*b^3 ≡ 1 + b*(2*b*b)` and `(1 + 2*b*b) ≡ 2*b` so:
  -- `(a + 2*b^3) + b ≡ 1 + 2*b^3`? Even cleaner: add `b` to `a + 2*b^3`:
  -- `a + b + 2*b^3 = (a + b) + b*(2*b*b)`: wait `b + 2*b^3 = b*(1 + 2*b*b) ≡ b*(2*b) = 2*b*b`!
  -- So `(a + 2*b^3) + b + 1 = a + (b + 2*b^3) + 1 ≡ a + 2*b*b + 1 ≡ a + 2*b = (a + b) + b ≡ 1 + b`!
  have hcx0 : (a + 2 * b * b * b) % p = 0 := by
    apply mod_add_cancel hp _ 0 (b + 1)
    rw [Nat.zero_add]
    have hL1 : (a + 2 * b * b * b + (b + 1)) % p = (a + (b * (2 * b * b + 1)) + 1) % p := by
      have heq : a + 2 * b * b * b + (b + 1) = a + b * (2 * b * b + 1) + 1 := by
        rw [Nat.mul_add b (2 * b * b) 1, Nat.mul_one, Nat.mul_comm b (2 * b * b),
            ← Nat.add_assoc (a + 2 * b * b * b) b 1, Nat.add_assoc a (2 * b * b * b) b]
      rw [heq]
    rw [hL1, Nat.add_mod (a + b * (2 * b * b + 1)) 1 p, Nat.add_mod a, Nat.mul_mod b (2 * b * b + 1) p,
        h2b2, ← Nat.mul_mod b (2 * b) p, ← Nat.add_mod a, ← Nat.add_mod]
    have hL2 : a + b * (2 * b) + 1 = a + (2 * b * b + 1) := by
      rw [Nat.mul_comm b (2 * b), Nat.add_assoc]
    rw [hL2, Nat.add_mod a (2 * b * b + 1) p, h2b2, ← Nat.add_mod a (2 * b) p]
    have hL3 : a + 2 * b = (a + b) + b := by
      rw [Nat.mul_comm 2 b, Nat.mul_succ, Nat.mul_one, Nat.add_assoc]
    rw [hL3, Nat.add_mod (a + b) b p, hab1, ← Nat.add_mod 1 b p, Nat.add_comm 1 b]
  -- Next note `(b + 2 * b * b * a) % p = (2 * b) % p`:
  have hcy : (b + 2 * b * b * a) % p = (2 * b) % p := by
    have heq : 2 * b * b * a = b * (2 * a * b) := by
      rw [Nat.mul_right_comm (2 * b) b a, Nat.mul_comm (2 * b * a) b, Nat.mul_right_comm 2 b a]
    rw [heq, Nat.add_mod b, Nat.mul_mod b (2 * a * b) p, h2ab, ← Nat.mul_mod b 1 p,
        Nat.mul_one, ← Nat.add_mod b b p, Nat.mul_comm 2 b, Nat.mul_succ, Nat.mul_one]
  -- Expand RHS of `h2`:
  have hR_simp : (a * x.val + b * y.val + 2 * b * (a * z.val + b * (a * y.val + b * x.val))) % p =
      (z.val + 2 * b * y.val) % p := by
    have hexp : a * x.val + b * y.val + 2 * b * (a * z.val + b * (a * y.val + b * x.val)) =
        (a + 2 * b * b * b) * x.val + (b + 2 * b * b * a) * y.val + (2 * a * b) * z.val := by
      rw [Nat.mul_add (2 * b), Nat.mul_add b (a * y.val) (b * x.val), Nat.mul_add (2 * b),
          Nat.add_mul a (2 * b * b * b) x.val, Nat.add_mul b (2 * b * b * a) y.val,
          ← Nat.mul_assoc (2 * b) a z.val, Nat.mul_right_comm 2 b a,
          ← Nat.mul_assoc (2 * b) b (a * y.val), ← Nat.mul_assoc (2 * b * b) a y.val,
          ← Nat.mul_assoc (2 * b) b (b * x.val), ← Nat.mul_assoc (2 * b * b) b x.val]
      rw [Nat.add_comm (2 * a * b * z.val) (2 * b * b * a * y.val + 2 * b * b * b * x.val),
          ← Nat.add_assoc (a * x.val + b * y.val) (2 * b * b * a * y.val + 2 * b * b * b * x.val) (2 * a * b * z.val),
          Nat.add_assoc (a * x.val) (b * y.val) (2 * b * b * a * y.val + 2 * b * b * b * x.val),
          ← Nat.add_assoc (b * y.val) (2 * b * b * a * y.val) (2 * b * b * b * x.val),
          Nat.add_comm (b * y.val + 2 * b * b * a * y.val) (2 * b * b * b * x.val),
          ← Nat.add_assoc (a * x.val) (2 * b * b * b * x.val) (b * y.val + 2 * b * b * a * y.val)]
    rw [hexp, Nat.add_mod, Nat.add_mod ((a + 2 * b * b * b) * x.val),
        Nat.mul_mod (a + 2 * b * b * b) x.val p, hcx0, Nat.zero_mul, Nat.zero_mod, Nat.zero_add,
        Nat.mod_mod, Nat.mul_mod (b + 2 * b * b * a) y.val p, hcy, ← Nat.mul_mod (2 * b) y.val p,
        Nat.mul_mod (2 * a * b) z.val p, h2ab, ← Nat.mul_mod 1 z.val p, Nat.one_mul,
        ← Nat.add_mod, Nat.add_comm]
  rw [hR_simp] at h2
  have hfin := mod_add_cancel hp _ z.val (2 * b * y.val) h2
  rw [Nat.mod_eq_of_lt z.isLt] at hfin
  exact hfin

/-- For EVERY `r : Nat` (odd `m = 2*r + 1`), `(fermatCoeffA r, fermatCoeffB r)` satisfies
    `SatisfiesE2m (2*r + 1) (opAffineFp _ a b)` over `ℤ / (2^(2m+2) + 1) ℤ`! -/
private theorem fermat_scalar_satisfies_E2m (r : Nat) :
    let m := 2 * r + 1
    let p := fermatMod m
    SatisfiesE2m m (opAffineFp (p := p) (Nat.zero_lt_succ _) (fermatCoeffA r) (fermatCoeffB r)) := by
  let m := 2 * r + 1
  let p := fermatMod m
  have hp : 0 < p := Nat.zero_lt_succ _
  have hpow_le : 2 ^ m ≤ 2 ^ (2 * m + 1) :=
    pow2_le_pow2_of_le (Nat.le_trans (Nat.le_add_right m m)
      (by rw [Nat.mul_comm 2 m, Nat.mul_succ, Nat.mul_one]; exact Nat.le_succ _))
  have hpow_sub : (2 ^ (2 * m + 1) + 1 - 2 ^ m) + 2 ^ m = 2 ^ (2 * m + 1) + 1 :=
    Nat.sub_add_cancel (Nat.le_trans hpow_le (Nat.le_succ _))
  have h2pow : 2 ^ (2 * m + 1) + 2 ^ (2 * m + 1) = 2 ^ (2 * m + 2) := by
    rw [Nat.pow_succ 2 (2 * m + 1), Nat.mul_succ _ 1, Nat.mul_one]
  have hAB : fermatCoeffA r + fermatCoeffB r = p + 1 := by
    dsimp only [fermatCoeffA, fermatCoeffB, p, fermatMod]
    cases natIsEven r with
    | true =>
      change (2 ^ (2 * m + 1) + 1 - 2 ^ m) + (2 ^ (2 * m + 1) + 1 + 2 ^ m) = (2 ^ (2 * m + 2) + 1) + 1
      rw [← Nat.add_assoc, Nat.add_comm (2 ^ (2 * m + 1) + 1 - 2 ^ m) (2 ^ (2 * m + 1) + 1),
          Nat.add_assoc (2 ^ (2 * m + 1) + 1), hpow_sub,
          ← h2pow, Nat.add_assoc (2 ^ (2 * m + 1)) 1 (2 ^ (2 * m + 1) + 1),
          Nat.add_comm 1 (2 ^ (2 * m + 1) + 1),
          ← Nat.add_assoc (2 ^ (2 * m + 1)) (2 ^ (2 * m + 1) + 1) 1,
          ← Nat.add_assoc (2 ^ (2 * m + 1)) (2 ^ (2 * m + 1)) 1]
    | false =>
      change (2 ^ (2 * m + 1) + 1 + 2 ^ m) + (2 ^ (2 * m + 1) + 1 - 2 ^ m) = (2 ^ (2 * m + 2) + 1) + 1
      rw [Nat.add_assoc (2 ^ (2 * m + 1) + 1) (2 ^ m), Nat.add_comm (2 ^ m), hpow_sub,
          ← h2pow, Nat.add_assoc (2 ^ (2 * m + 1)) 1 (2 ^ (2 * m + 1) + 1),
          Nat.add_comm 1 (2 ^ (2 * m + 1) + 1),
          ← Nat.add_assoc (2 ^ (2 * m + 1)) (2 ^ (2 * m + 1) + 1) 1,
          ← Nat.add_assoc (2 ^ (2 * m + 1)) (2 ^ (2 * m + 1)) 1]
  have hab1 : (fermatCoeffA r + fermatCoeffB r) % p = 1 % p := by
    rw [hAB, Nat.add_mod, Nat.mod_self, Nat.zero_add, Nat.mod_mod]
  -- Cancel `2` mod odd `p = 2^(2m+2) + 1`:
  have hmul2_cancel : ∀ x y : Nat, (2 * x) % p = (2 * y) % p → x % p = y % p := fun x y hxy => by
    let inv2 := 2 ^ (2 * m + 1) + 1
    have h2inv : (inv2 * 2) % p = 1 % p := by
      have heq : inv2 * 2 = p + 1 := by
        dsimp only [inv2, p, fermatMod]
        rw [Nat.add_mul, Nat.one_mul, ← Nat.pow_succ]
      rw [heq, Nat.add_mod, Nat.mod_self, Nat.zero_add, Nat.mod_mod]
    calc x % p = (1 * x) % p := by rw [Nat.one_mul]
         _ = (((inv2 * 2) % p) * (x % p)) % p := by rw [Nat.mul_mod, ← h2inv]
         _ = (inv2 * (2 * x)) % p := by rw [← Nat.mul_mod, Nat.mul_assoc]
         _ = ((inv2 % p) * ((2 * x) % p)) % p := Nat.mul_mod _ _ p
         _ = ((inv2 % p) * ((2 * y) % p)) % p := by rw [hxy]
         _ = (inv2 * (2 * y)) % p := (Nat.mul_mod _ _ p).symm
         _ = (((inv2 * 2) % p) * (y % p)) % p := by rw [← Nat.mul_assoc, Nat.mul_mod]
         _ = (1 * y) % p := by rw [h2inv, ← Nat.mul_mod]
         _ = y % p := by rw [Nat.one_mul]
  -- Compute `(2 * a * b) % p = 1 % p` via `4 * a * b + 4 * v^2 = (2 * u)^2 = (p + 1)^2`
  let u := 2 ^ (2 * m + 1) + 1
  let v := 2 ^ m
  have huv_le : v ≤ u := Nat.le_trans hpow_le (Nat.le_succ _)
  have hdiff_sq : (u - v) * (u + v) + v * v = u * u := by
    have h1 : (u - v) * (u + v) + v * (u + v) = u * (u + v) := by
      rw [← Nat.add_mul, Nat.sub_add_cancel huv_le]
    rw [Nat.mul_add v u v, Nat.mul_add u u v, Nat.mul_comm v u,
        ← Nat.add_assoc ((u - v) * (u + v)) (u * v) (v * v),
        Nat.add_right_comm ((u - v) * (u + v)) (u * v) (v * v)] at h1
    exact Nat.add_right_cancel h1
  have hab_prod : fermatCoeffA r * fermatCoeffB r + v * v = u * u := by
    dsimp only [fermatCoeffA, fermatCoeffB]
    cases natIsEven r with
    | true => exact hdiff_sq
    | false => rw [Nat.mul_comm]; exact hdiff_sq
  have h4v2 : 4 * (v * v) + 1 = p := by
    dsimp only [v, p, fermatMod]
    have hvv : v * v = 2 ^ (2 * m) := by
      dsimp only [v]
      rw [← Nat.pow_add, Nat.mul_comm 2 m, Nat.mul_succ, Nat.mul_one]
    have h4 : 4 * 2 ^ (2 * m) = 2 ^ (2 * m + 2) := by
      rw [Nat.pow_succ, Nat.pow_succ, Nat.mul_assoc, Nat.mul_comm (2 ^ (2 * m)) (2 * 2)]
    rw [hvv, h4]
  have h2u : 2 * u = p + 1 := by
    dsimp only [u, p, fermatMod]
    rw [Nat.mul_add 2 (2 ^ (2 * m + 1)) 1, Nat.mul_one, Nat.mul_comm 2 (2 ^ (2 * m + 1)),
        ← Nat.pow_succ]
  have h2ab : (2 * fermatCoeffA r * fermatCoeffB r) % p = 1 % p := by
    apply hmul2_cancel
    have h4eq : 2 * (2 * fermatCoeffA r * fermatCoeffB r) + 4 * (v * v) = (p + 1) * (p + 1) := by
      calc 2 * (2 * fermatCoeffA r * fermatCoeffB r) + 4 * (v * v)
          = 4 * (fermatCoeffA r * fermatCoeffB r + v * v) := by
              rw [Nat.mul_add 4, Nat.mul_assoc 2 (fermatCoeffA r) (fermatCoeffB r),
                  ← Nat.mul_assoc 2 2 (fermatCoeffA r * fermatCoeffB r)]
        _ = 4 * (u * u) := by rw [hab_prod]
        _ = (2 * u) * (2 * u) := by
              rw [Nat.mul_assoc 2 u (2 * u), Nat.mul_left_comm u 2 u, ← Nat.mul_assoc 2 2]
        _ = (p + 1) * (p + 1) := by rw [h2u]
    have hmod_lhs : (2 * (2 * fermatCoeffA r * fermatCoeffB r) + (4 * (v * v) + 1)) % p =
        (2 * (2 * fermatCoeffA r * fermatCoeffB r)) % p := by
      rw [h4v2, Nat.add_mod, Nat.mod_self, Nat.add_zero, Nat.mod_mod]
    rw [← hmod_lhs, ← Nat.add_assoc, h4eq, Nat.add_mod ((p + 1) * (p + 1)) 1 p,
        Nat.mul_mod (p + 1) (p + 1) p, Nat.add_mod p 1 p, Nat.mod_self, Nat.zero_add,
        Nat.mod_mod, ← Nat.mul_mod 1 1 p, Nat.one_mul, ← Nat.add_mod 1 1 p]
  -- Compute `(b ^ (2 * m)) % p = 2 % p`
  have h2_2m2 : (2 ^ (2 * m + 2)) % p = (p - 1) % p := by
    have h : p - 1 = 2 ^ (2 * m + 2) := Nat.add_sub_cancel (2 ^ (2 * m + 2)) 1
    rw [h]
  have hp2 : 2 ≤ p := by
    have h1 : 1 ≤ 2 ^ (2 * m + 2) := pow2_le_pow2_of_le (Nat.zero_le _)
    exact Nat.succ_le_succ h1
  have h2_4m4 : (2 ^ (4 * m + 4)) % p = 1 % p := by
    have hexp : 4 * m + 4 = (2 * m + 2) + (2 * m + 2) := by
      have h1 : 4 * m = 2 * m + 2 * m := by
        rw [Nat.mul_comm 4 m, Nat.mul_comm 2 m, ← Nat.mul_add m 2 2]
      rw [h1, Nat.add_assoc (2 * m) (2 * m) 4,
          Nat.add_comm (2 * m) 4, ← Nat.add_assoc (2 * m) 4 (2 * m)]
      change 2 * m + (2 + 2) + 2 * m = 2 * m + 2 + (2 * m + 2)
      rw [← Nat.add_assoc (2 * m) 2 2, Nat.add_assoc (2 * m + 2) 2 (2 * m), Nat.add_comm 2 (2 * m)]
    have hsq : ((p - 1) * (p - 1)) % p = 1 := by
      have h := neg1_pow_even hp2 1
      rw [Nat.mul_one, Nat.pow_succ, Nat.pow_succ, Nat.pow_zero, Nat.one_mul] at h
      exact h
    rw [hexp, Nat.pow_add, Nat.mul_mod, h2_2m2, ← Nat.mul_mod, hsq,
        Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (by decide) hp2)]
  have h2_mul_4m4 : ∀ q : Nat, (2 ^ (q * (4 * m + 4))) % p = 1 % p := by
    intro q
    induction q with
    | zero => rw [Nat.zero_mul, Nat.pow_zero]
    | succ k ih =>
      rw [Nat.succ_mul, Nat.pow_add, Nat.mul_mod, ih, h2_4m4, ← Nat.mul_mod, Nat.one_mul]
  have hb2m : (fermatCoeffB r ^ (2 * m)) % p = 2 % p := by
    cases nat_even_or_odd r with
    | inl hre =>
      obtain ⟨q, hq⟩ := hre
      have hmod0 : natIsEven r = true := by rw [hq]; exact natIsEven_double q
      have hb_eq : fermatCoeffB r = u + v := by dsimp only [fermatCoeffB]; rw [hmod0]
      have hb2 : (fermatCoeffB r * fermatCoeffB r) % p = (2 ^ m) % p := by
        apply hmul2_cancel; apply hmul2_cancel
        have h2b : 2 * fermatCoeffB r = p + (1 + 2 ^ (m + 1)) := by
          rw [hb_eq, Nat.mul_add 2 u v, h2u, Nat.add_assoc p 1,
              Nat.mul_comm 2 (2 ^ m), ← Nat.pow_succ]
        have h4b2 : 2 * (2 * (fermatCoeffB r * fermatCoeffB r)) = (2 * fermatCoeffB r) * (2 * fermatCoeffB r) := by
          rw [← Nat.mul_assoc 2 2, Nat.mul_assoc 2 (fermatCoeffB r),
              Nat.mul_left_comm (fermatCoeffB r) 2 (fermatCoeffB r), ← Nat.mul_assoc 2 2]
        have h4v : 2 * (2 * 2 ^ m) = 2 ^ (m + 2) := by
          rw [Nat.pow_succ 2 (m + 1), Nat.pow_succ 2 m, Nat.mul_comm (2 ^ m) 2, Nat.mul_comm (2 * 2 ^ m) 2]
        have hsq_exp : (1 + 2 ^ (m + 1)) * (1 + 2 ^ (m + 1)) = p + 2 ^ (m + 2) := by
          rw [Nat.mul_add, Nat.add_mul, Nat.add_mul, Nat.one_mul, Nat.mul_one, Nat.one_mul,
              ← Nat.pow_add]
          have he1 : (m + 1) + (m + 1) = 2 * m + 2 := by
            rw [Nat.mul_comm 2 m, Nat.mul_succ, Nat.mul_one,
                Nat.add_assoc m 1 (m + 1), Nat.add_comm 1 (m + 1), ← Nat.add_assoc m m 2]
          have he2 : 2 ^ (m + 1) + 2 ^ (m + 1) = 2 ^ (m + 2) := by
            rw [Nat.pow_succ 2 (m + 1), Nat.mul_succ _ 1, Nat.mul_one]
          rw [he1, ← Nat.add_assoc (1 + 2 ^ (m + 1)) (2 ^ (m + 1)) (2 ^ (2 * m + 2)),
              Nat.add_assoc 1 (2 ^ (m + 1)) (2 ^ (m + 1)), he2,
              Nat.add_assoc 1 (2 ^ (m + 2)) (2 ^ (2 * m + 2)),
              Nat.add_comm (2 ^ (m + 2)) (2 ^ (2 * m + 2)),
              ← Nat.add_assoc 1 (2 ^ (2 * m + 2)) (2 ^ (m + 2)),
              Nat.add_comm 1 (2 ^ (2 * m + 2))]
          rfl
        rw [h4b2, h4v, h2b, Nat.mul_mod, Nat.add_mod p (1 + 2 ^ (m + 1)) p, Nat.mod_self,
            Nat.zero_add, Nat.mod_mod, ← Nat.mul_mod, hsq_exp,
            Nat.add_mod p (2 ^ (m + 2)) p, Nat.mod_self, Nat.zero_add, Nat.mod_mod]
      have hmq : m = 4 * q + 1 := by
        change 2 * r + 1 = 4 * q + 1
        rw [hq, ← Nat.mul_assoc]
      have hm2 : m * m = q * (4 * m + 4) + 1 := by
        rw [hmq]
        have h4m4 : 4 * (4 * q + 1) + 4 = 16 * q + 8 := by
          rw [Nat.mul_add 4 (4 * q) 1, ← Nat.mul_assoc 4 4 q, Nat.mul_one, Nat.add_assoc]
        rw [h4m4, Nat.mul_add q (16 * q) 8, Nat.mul_add (4 * q + 1) (4 * q) 1,
            Nat.add_mul (4 * q) 1 (4 * q), Nat.mul_one, Nat.one_mul,
            Nat.add_assoc (4 * q * (4 * q)) (4 * q) (4 * q + 1),
            ← Nat.add_assoc (4 * q) (4 * q) 1, ← Nat.add_assoc (4 * q * (4 * q))]
        have h16 : 4 * q * (4 * q) = q * (16 * q) := by
          calc 4 * q * (4 * q) = q * (4 * (4 * q)) := by rw [Nat.mul_comm 4 q, Nat.mul_assoc]
               _ = q * (16 * q) := by rw [← Nat.mul_assoc 4 4 q]
        have h8 : 4 * q + 4 * q = q * 8 := by
          rw [← Nat.add_mul 4 4 q, Nat.mul_comm 8 q]
        rw [h16, h8]
      have h2m_pow : fermatCoeffB r ^ (2 * m) = (fermatCoeffB r * fermatCoeffB r) ^ m := by
        rw [Nat.pow_mul, Nat.pow_succ (fermatCoeffB r) 1, Nat.pow_succ (fermatCoeffB r) 0,
            Nat.pow_zero, Nat.one_mul]
      rw [h2m_pow, pow_mod_eq p (fermatCoeffB r * fermatCoeffB r) (2 ^ m) m hb2,
          ← Nat.pow_mul, hm2, Nat.pow_add, Nat.pow_succ, Nat.pow_zero, Nat.one_mul,
          Nat.mul_mod, h2_mul_4m4 q, ← Nat.mul_mod, Nat.one_mul]
    | inr hro =>
      obtain ⟨q, hq⟩ := hro
      have hmod1 : natIsEven r = false := by rw [hq]; exact natIsEven_double_succ q
      have hb_eq : fermatCoeffB r = u - v := by dsimp only [fermatCoeffB]; rw [hmod1]
      have hb2_sum : (fermatCoeffB r * fermatCoeffB r + 2 ^ m) % p = 0 := by
        change (fermatCoeffB r * fermatCoeffB r + 2 ^ m) % p = 0 % p
        apply hmul2_cancel; apply hmul2_cancel
        rw [Nat.zero_mod]
        have h2b_add : 2 * fermatCoeffB r + 2 ^ (m + 1) = p + 1 := by
          have h2v : 2 ^ (m + 1) = 2 * v := by rw [Nat.pow_succ, Nat.mul_comm]
          rw [hb_eq, h2v, ← Nat.mul_add 2 (u - v) v, Nat.sub_add_cancel huv_le, h2u]
        have hident : (2 * fermatCoeffB r + 2 ^ (m + 1)) * (2 * fermatCoeffB r + 2 ^ (m + 1)) +
            2 ^ (2 * m + 2) =
            2 * (2 * (fermatCoeffB r * fermatCoeffB r)) + (p + 1) * 2 ^ (m + 2) := by
          have he1 : 2 ^ (m + 1) * 2 ^ (m + 1) = 2 ^ (2 * m + 2) := by
            rw [← Nat.pow_add]
            have h : (m + 1) + (m + 1) = 2 * m + 2 := by
              rw [Nat.mul_comm 2 m, Nat.mul_succ, Nat.mul_one,
                  Nat.add_assoc m 1 (m + 1), Nat.add_comm 1 (m + 1), ← Nat.add_assoc m m 2]
            rw [h]
          have h4b2 : (2 * fermatCoeffB r) * (2 * fermatCoeffB r) =
              2 * (2 * (fermatCoeffB r * fermatCoeffB r)) := by
            rw [Nat.mul_assoc 2 (fermatCoeffB r), Nat.mul_left_comm (fermatCoeffB r) 2 (fermatCoeffB r),
                ← Nat.mul_assoc 2 2, Nat.mul_assoc 2 2]
          have h2pow : 2 * 2 ^ (m + 1) = 2 ^ (m + 2) := by
            rw [Nat.pow_succ 2 (m + 1), Nat.mul_comm]
          have hcross : (2 * fermatCoeffB r) * 2 ^ (m + 2) =
              2 * fermatCoeffB r * 2 ^ (m + 1) + 2 * fermatCoeffB r * 2 ^ (m + 1) := by
            rw [← h2pow, ← Nat.mul_assoc, Nat.mul_right_comm (2 * fermatCoeffB r) 2 (2 ^ (m + 1)),
                Nat.mul_succ _ 1, Nat.mul_one]
          have hsq2 : 2 ^ (m + 1) * 2 ^ (m + 2) = 2 ^ (2 * m + 2) + 2 ^ (2 * m + 2) := by
            rw [← h2pow, Nat.mul_left_comm (2 ^ (m + 1)) 2 (2 ^ (m + 1)), he1,
                Nat.mul_comm 2, Nat.mul_succ _ 1, Nat.mul_one]
          rw [Nat.mul_add, Nat.add_mul, Nat.add_mul, h4b2, he1,
              Nat.mul_comm (2 ^ (m + 1)) (2 * fermatCoeffB r),
              ← h2b_add, Nat.add_mul (2 * fermatCoeffB r) (2 ^ (m + 1)) (2 ^ (m + 2)),
              hcross, hsq2]
          let A := 2 * (2 * (fermatCoeffB r * fermatCoeffB r))
          let B := 2 * fermatCoeffB r * 2 ^ (m + 1)
          let C := 2 ^ (2 * m + 2)
          change ((A + B) + (B + C)) + C = A + ((B + B) + (C + C))
          rw [Nat.add_assoc (A + B) (B + C) C, Nat.add_assoc B C C,
              Nat.add_assoc A B (B + (C + C)), ← Nat.add_assoc B B (C + C)]
        have hLHS0 : ((2 * fermatCoeffB r + 2 ^ (m + 1)) * (2 * fermatCoeffB r + 2 ^ (m + 1)) +
            2 ^ (2 * m + 2)) % p = 0 := by
          rw [h2b_add, Nat.add_mod, Nat.mul_mod (p + 1) (p + 1) p, Nat.add_mod p 1 p, Nat.mod_self,
              Nat.zero_add, Nat.mod_mod, ← Nat.mul_mod 1 1 p, Nat.one_mul, h2_2m2, ← Nat.add_mod,
              Nat.add_comm 1 (p - 1), Nat.sub_add_cancel (Nat.le_trans (by decide) hp2), Nat.mod_self]
        have h4v : 2 * (2 * 2 ^ m) = 2 ^ (m + 2) := by
          rw [Nat.pow_succ 2 (m + 1), Nat.pow_succ 2 m, Nat.mul_comm (2 ^ m) 2, Nat.mul_comm (2 * 2 ^ m) 2]
        rw [Nat.mul_add 2, Nat.mul_add 2, h4v]
        calc (2 * (2 * (fermatCoeffB r * fermatCoeffB r)) + 2 ^ (m + 2)) % p
            = (2 * (2 * (fermatCoeffB r * fermatCoeffB r)) + (p + 1) * 2 ^ (m + 2)) % p := by
                rw [Nat.add_mod, Nat.add_mod _ ((p + 1) * 2 ^ (m + 2)) p,
                    Nat.mul_mod (p + 1) (2 ^ (m + 2)) p, Nat.add_mod p 1 p, Nat.mod_self,
                    Nat.zero_add, Nat.mod_mod, ← Nat.mul_mod 1 (2 ^ (m + 2)) p, Nat.one_mul]
          _ = 0 := by rw [← hident]; exact hLHS0
      have hb2 : (fermatCoeffB r * fermatCoeffB r) % p = ((p - 1) * 2 ^ m) % p := by
        apply mod_add_cancel hp _ _ (2 ^ m)
        rw [hb2_sum]
        have heq : (p - 1) * 2 ^ m + 2 ^ m = p * 2 ^ m := by
          have h1 : (p - 1) * 2 ^ m + 1 * 2 ^ m = ((p - 1) + 1) * 2 ^ m := (Nat.add_mul (p - 1) 1 (2 ^ m)).symm
          rw [Nat.one_mul, Nat.sub_add_cancel (Nat.le_trans (by decide) hp2)] at h1
          exact h1
        rw [heq, Nat.mul_mod_right]
      have hmq : m = 4 * q + 3 := by
        change 2 * r + 1 = 4 * q + 3
        rw [hq, Nat.mul_add 2 (2 * q) 1, ← Nat.mul_assoc 2 2 q, Nat.add_assoc]
      have hm2 : m * m = q * (4 * m + 4) + (2 * m + 2) + 1 := by
        rw [hmq]
        have h4m4 : 4 * (4 * q + 3) + 4 = 16 * q + 16 := by
          rw [Nat.mul_add 4 (4 * q) 3, ← Nat.mul_assoc 4 4 q, Nat.add_assoc]
        have h2m2 : 2 * (4 * q + 3) + 2 = 8 * q + 8 := by
          rw [Nat.mul_add 2 (4 * q) 3, ← Nat.mul_assoc 2 4 q, Nat.add_assoc]
        rw [h4m4, h2m2, Nat.mul_add q (16 * q) 16, Nat.mul_add (4 * q + 3) (4 * q) 3,
            Nat.add_mul (4 * q) 3 (4 * q), Nat.add_mul (4 * q) 3 3]
        have h16 : 4 * q * (4 * q) = q * (16 * q) := by
          calc 4 * q * (4 * q) = q * (4 * (4 * q)) := by rw [Nat.mul_comm 4 q, Nat.mul_assoc]
               _ = q * (16 * q) := by rw [← Nat.mul_assoc 4 4 q]
        have h24 : 3 * (4 * q) + 4 * q * 3 = q * 16 + 8 * q := by
          rw [← Nat.mul_assoc 3 4 q, Nat.mul_right_comm 4 q 3, ← Nat.add_mul 12 12 q,
              Nat.mul_comm q 16, ← Nat.add_mul 16 8 q]
        rw [h16, Nat.add_assoc (q * (16 * q)) (3 * (4 * q)) (4 * q * 3 + 3 * 3),
            ← Nat.add_assoc (3 * (4 * q)) (4 * q * 3) (3 * 3), h24,
            ← Nat.add_assoc (q * (16 * q)) (q * 16 + 8 * q) 9,
            ← Nat.add_assoc (q * (16 * q)) (q * 16) (8 * q),
            Nat.add_assoc (q * (16 * q) + q * 16) (8 * q) 9,
            Nat.add_assoc (q * (16 * q) + q * 16) (8 * q + 8) 1,
            Nat.add_assoc (8 * q) 8 1]
      have hneg1_m : ((p - 1) ^ m) % p = (p - 1) % p := by
        change ((p - 1) ^ (2 * r + 1)) % p = (p - 1) % p
        rw [Nat.pow_succ, Nat.mul_mod, neg1_pow_even hp2 r, Nat.one_mul, Nat.mod_mod]
      have hneg1_sq : ((p - 1) * (p - 1)) % p = 1 := by
        have h := neg1_pow_even hp2 1
        rw [Nat.mul_one, Nat.pow_succ, Nat.pow_succ, Nat.pow_zero, Nat.one_mul] at h
        exact h
      have h2m_pow : fermatCoeffB r ^ (2 * m) = (fermatCoeffB r * fermatCoeffB r) ^ m := by
        rw [Nat.pow_mul, Nat.pow_succ (fermatCoeffB r) 1, Nat.pow_succ (fermatCoeffB r) 0,
            Nat.pow_zero, Nat.one_mul]
      rw [h2m_pow, pow_mod_eq p (fermatCoeffB r * fermatCoeffB r) ((p - 1) * 2 ^ m) m hb2,
          Nat.mul_pow, Nat.mul_mod ((p - 1) ^ m), hneg1_m, ← Nat.pow_mul, hm2,
          Nat.pow_add, Nat.pow_add, Nat.pow_succ 2 0, Nat.pow_zero, Nat.one_mul,
          Nat.mul_mod (2 ^ (q * (4 * m + 4)) * 2 ^ (2 * m + 2)) 2 p,
          Nat.mul_mod (2 ^ (q * (4 * m + 4))) (2 ^ (2 * m + 2)) p,
          h2_mul_4m4 q, h2_2m2, ← Nat.mul_mod 1 (p - 1) p, Nat.one_mul,
          ← Nat.mul_mod (p - 1) 2 p, ← Nat.mul_mod (p - 1) ((p - 1) * 2) p,
          ← Nat.mul_assoc (p - 1) (p - 1) 2, Nat.mul_mod ((p - 1) * (p - 1)) 2 p,
          hneg1_sq, Nat.one_mul, Nat.mod_mod]
  exact ring_affine_E2m hp hab1 h2ab hb2m

/-! #### Gaussian Ring `(ℤ / M ℤ)[i]` Converse Models (`E_4` & Entire Mersenne Tower `E_{8q}`) -/

private def gAdd (M : Nat) (u v : Nat × Nat) : Nat × Nat :=
  ((u.1 + v.1) % M, (u.2 + v.2) % M)

private def gMul (M : Nat) (u v : Nat × Nat) : Nat × Nat :=
  ((u.1 * v.1 + (M - (u.2 * v.2) % M)) % M, (u.1 * v.2 + u.2 * v.1) % M)

private def gPow (M : Nat) (b : Nat × Nat) : Nat → Nat × Nat
  | 0 => (1 % M, 0)
  | r + 1 => gMul M (gPow M b r) b

private def gEq (M : Nat) (u v : Nat × Nat) : Prop :=
  u.1 % M = v.1 % M ∧ u.2 % M = v.2 % M

private theorem gEq_refl (M : Nat) (u : Nat × Nat) : gEq M u u := ⟨rfl, rfl⟩
private theorem gEq_symm {M : Nat} {u v : Nat × Nat} (h : gEq M u v) : gEq M v u := ⟨h.1.symm, h.2.symm⟩
private theorem gEq_trans {M : Nat} {u v w : Nat × Nat} (h1 : gEq M u v) (h2 : gEq M v w) :
    gEq M u w := ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩

private theorem gAdd_congr {M : Nat} {u1 u2 v1 v2 : Nat × Nat}
    (hu : gEq M u1 u2) (hv : gEq M v1 v2) : gEq M (gAdd M u1 v1) (gAdd M u2 v2) := by
  dsimp only [gEq, gAdd]
  exact ⟨by rw [Nat.mod_mod, Nat.mod_mod, Nat.add_mod, Nat.add_mod u2.1, hu.1, hv.1],
         by rw [Nat.mod_mod, Nat.mod_mod, Nat.add_mod, Nat.add_mod u2.2, hu.2, hv.2]⟩

private theorem gAdd_comm {M : Nat} (u v : Nat × Nat) : gEq M (gAdd M u v) (gAdd M v u) := by
  dsimp only [gEq, gAdd]; rw [Nat.add_comm u.1 v.1, Nat.add_comm u.2 v.2]; exact ⟨rfl, rfl⟩

private theorem gAdd_assoc {M : Nat} (u v w : Nat × Nat) :
    gEq M (gAdd M (gAdd M u v) w) (gAdd M u (gAdd M v w)) := by
  dsimp only [gEq, gAdd]
  constructor
  · rw [Nat.mod_mod, Nat.mod_mod, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
        Nat.add_mod u.1, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
  · rw [Nat.mod_mod, Nat.mod_mod, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
        Nat.add_mod u.2, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]

private theorem gAdd_zero_left {M : Nat} (u : Nat × Nat) : gEq M (gAdd M (0, 0) u) u := by
  dsimp only [gEq, gAdd]; rw [Nat.zero_add, Nat.zero_add, Nat.mod_mod, Nat.mod_mod]; exact ⟨rfl, rfl⟩

private theorem gAdd_cancel {M : Nat} (hM : 0 < M) {u v c : Nat × Nat}
    (h : gEq M (gAdd M u c) (gAdd M v c)) : gEq M u v := by
  have h1 := h.1
  have h2 := h.2
  dsimp only [gAdd] at h1 h2
  rw [Nat.mod_mod, Nat.mod_mod] at h1 h2
  exact ⟨mod_add_cancel hM u.1 v.1 c.1 h1, mod_add_cancel hM u.2 v.2 c.2 h2⟩

private theorem gMul_re_spec {M : Nat} (hM : 0 < M) (u v : Nat × Nat) :
    ((gMul M u v).1 + u.2 * v.2) % M = (u.1 * v.1) % M := by
  dsimp only [gMul]
  have hsub : (M - (u.2 * v.2) % M + u.2 * v.2) % M = 0 := by
    have h1 : (M - (u.2 * v.2) % M + (u.2 * v.2) % M) % M =
        ((M - (u.2 * v.2) % M) % M + (u.2 * v.2) % M % M) % M := Nat.add_mod _ _ M
    rw [Nat.mod_mod] at h1
    rw [Nat.add_mod, ← h1, Nat.sub_add_cancel (Nat.le_of_lt (Nat.mod_lt _ hM)), Nat.mod_self]
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc, Nat.add_mod (u.1 * v.1),
      hsub, Nat.add_zero, Nat.mod_mod]

private theorem gMul_congr {M : Nat} (hM : 0 < M) {u1 u2 v1 v2 : Nat × Nat}
    (hu : gEq M u1 u2) (hv : gEq M v1 v2) : gEq M (gMul M u1 v1) (gMul M u2 v2) := by
  constructor
  · apply mod_add_cancel hM _ _ (u1.2 * v1.2)
    rw [gMul_re_spec hM u1 v1]
    have h2 : (u1.2 * v1.2) % M = (u2.2 * v2.2) % M := by
      rw [Nat.mul_mod, Nat.mul_mod u2.2, hu.2, hv.2]
    rw [Nat.add_mod (gMul M u2 v2).1, h2, ← Nat.add_mod, gMul_re_spec hM u2 v2,
        Nat.mul_mod, Nat.mul_mod u2.1, hu.1, hv.1]
  · dsimp only [gMul]
    rw [Nat.mod_mod, Nat.mod_mod, Nat.add_mod, Nat.add_mod (u2.1 * v2.2),
        Nat.mul_mod u1.1 v1.2, Nat.mul_mod u2.1 v2.2, Nat.mul_mod u1.2 v1.1, Nat.mul_mod u2.2 v2.1,
        hu.1, hu.2, hv.1, hv.2]

private theorem gMul_comm {M : Nat} (hM : 0 < M) (u v : Nat × Nat) :
    gEq M (gMul M u v) (gMul M v u) := by
  constructor
  · apply mod_add_cancel hM _ _ (u.2 * v.2)
    rw [gMul_re_spec hM u v, Nat.mul_comm u.2 v.2, gMul_re_spec hM v u, Nat.mul_comm u.1 v.1]
  · dsimp only [gMul]
    rw [Nat.mod_mod, Nat.mod_mod, Nat.mul_comm u.1 v.2, Nat.mul_comm u.2 v.1, Nat.add_comm]

private theorem gMul_one_left {M : Nat} (hM : 0 < M) (u : Nat × Nat) :
    gEq M (gMul M (1, 0) u) u := by
  constructor
  · apply mod_add_cancel hM _ _ (0 * u.2)
    rw [gMul_re_spec hM (1, 0) u, Nat.one_mul, Nat.zero_mul, Nat.add_zero]
  · dsimp only [gMul]; rw [Nat.one_mul, Nat.zero_mul, Nat.add_zero, Nat.mod_mod]

private theorem gMul_zero_left {M : Nat} (hM : 0 < M) (u : Nat × Nat) :
    gEq M (gMul M (0, 0) u) (0, 0) := by
  constructor
  · apply mod_add_cancel hM _ _ (0 * u.2)
    rw [gMul_re_spec hM (0, 0) u, Nat.zero_mul, Nat.zero_mul, Nat.add_zero]
  · dsimp only [gMul]; rw [Nat.zero_mul, Nat.zero_mul, Nat.add_zero, Nat.mod_mod]

private theorem gMul_add_left {M : Nat} (hM : 0 < M) (u v w : Nat × Nat) :
    gEq M (gMul M u (gAdd M v w)) (gAdd M (gMul M u v) (gMul M u w)) := by
  constructor
  · apply mod_add_cancel hM _ _ (u.2 * v.2 + u.2 * w.2)
    have hL : ((gMul M u (gAdd M v w)).1 + (u.2 * v.2 + u.2 * w.2)) % M =
        (u.1 * (v.1 + w.1)) % M := by
      have hvw : (u.2 * v.2 + u.2 * w.2) % M = (u.2 * (gAdd M v w).2) % M := by
        dsimp only [gAdd]
        rw [← Nat.mul_add, Nat.mul_mod u.2 (v.2 + w.2) M, Nat.mul_mod u.2 ((v.2 + w.2) % M) M, Nat.mod_mod]
      rw [Nat.add_mod, hvw, ← Nat.add_mod, gMul_re_spec hM u (gAdd M v w)]
      dsimp only [gAdd]
      rw [Nat.mul_mod u.1 ((v.1 + w.1) % M) M, Nat.mod_mod, ← Nat.mul_mod]
    have hR : ((gAdd M (gMul M u v) (gMul M u w)).1 + (u.2 * v.2 + u.2 * w.2)) % M =
        (u.1 * (v.1 + w.1)) % M := by
      dsimp only [gAdd]
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
          Nat.add_assoc (gMul M u v).1 (gMul M u w).1,
          Nat.add_left_comm (gMul M u w).1 (u.2 * v.2) (u.2 * w.2),
          ← Nat.add_assoc (gMul M u v).1 (u.2 * v.2),
          Nat.add_mod ((gMul M u v).1 + u.2 * v.2),
          gMul_re_spec hM u v, gMul_re_spec hM u w, ← Nat.add_mod, ← Nat.mul_add]
    exact hL.trans hR.symm
  · dsimp only [gAdd, gMul]
    rw [Nat.mod_mod, Nat.mod_mod, Nat.add_mod (u.1 * _),
        Nat.mul_mod u.1 ((v.2 + w.2) % M) M, Nat.mod_mod, ← Nat.mul_mod,
        Nat.mul_mod u.2 ((v.1 + w.1) % M) M, Nat.mod_mod, ← Nat.mul_mod,
        ← Nat.add_mod, Nat.mul_add u.1 v.2 w.2, Nat.mul_add u.2 v.1 w.1,
        Nat.add_mod ((u.1 * v.2 + u.2 * v.1) % M), Nat.mod_mod, Nat.mod_mod, ← Nat.add_mod]
    rw [Nat.add_assoc (u.1 * v.2) (u.1 * w.2),
        Nat.add_left_comm (u.1 * w.2) (u.2 * v.1) (u.2 * w.1),
        ← Nat.add_assoc (u.1 * v.2) (u.2 * v.1)]

private theorem gMul_add_right {M : Nat} (hM : 0 < M) (u v w : Nat × Nat) :
    gEq M (gMul M (gAdd M u v) w) (gAdd M (gMul M u w) (gMul M v w)) :=
  gEq_trans (gMul_comm hM _ _)
    (gEq_trans (gMul_add_left hM w u v) (gAdd_congr (gMul_comm hM w u) (gMul_comm hM w v)))

private theorem gMul_assoc {M : Nat} (hM : 0 < M) (u v w : Nat × Nat) :
    gEq M (gMul M (gMul M u v) w) (gMul M u (gMul M v w)) := by
  constructor
  · apply mod_add_cancel hM _ _ (u.1 * v.2 * w.2 + u.2 * v.1 * w.2 + u.2 * v.2 * w.1)
    have hL : ((gMul M (gMul M u v) w).1 + (u.1 * v.2 * w.2 + u.2 * v.1 * w.2 + u.2 * v.2 * w.1)) % M =
        (u.1 * v.1 * w.1) % M := by
      have h1 : (u.1 * v.2 * w.2 + u.2 * v.1 * w.2) % M = ((gMul M u v).2 * w.2) % M := by
        dsimp only [gMul]
        rw [Nat.mul_mod ((u.1 * v.2 + u.2 * v.1) % M) w.2 M, Nat.mod_mod, ← Nat.mul_mod, Nat.add_mul]
      have h2 : ((gMul M (gMul M u v) w).1 + (u.1 * v.2 * w.2 + u.2 * v.1 * w.2)) % M =
          ((gMul M u v).1 * w.1) % M := by
        rw [Nat.add_mod, h1, ← Nat.add_mod, gMul_re_spec hM (gMul M u v) w]
      rw [← Nat.add_assoc (gMul M (gMul M u v) w).1,
          Nat.add_mod ((gMul M (gMul M u v) w).1 + (u.1 * v.2 * w.2 + u.2 * v.1 * w.2)),
          h2, ← Nat.add_mod, ← Nat.add_mul (gMul M u v).1 (u.2 * v.2) w.1,
          Nat.mul_mod, gMul_re_spec hM u v, ← Nat.mul_mod]
    have hR : ((gMul M u (gMul M v w)).1 + (u.1 * v.2 * w.2 + u.2 * v.1 * w.2 + u.2 * v.2 * w.1)) % M =
        (u.1 * v.1 * w.1) % M := by
      have h1 : (u.2 * v.1 * w.2 + u.2 * v.2 * w.1) % M = (u.2 * (gMul M v w).2) % M := by
        dsimp only [gMul]
        rw [Nat.mul_mod u.2 ((v.1 * w.2 + v.2 * w.1) % M) M, Nat.mod_mod, ← Nat.mul_mod,
            Nat.mul_add, ← Nat.mul_assoc, ← Nat.mul_assoc]
      have h2 : ((gMul M u (gMul M v w)).1 + (u.2 * v.1 * w.2 + u.2 * v.2 * w.1)) % M =
          (u.1 * (gMul M v w).1) % M := by
        rw [Nat.add_mod, h1, ← Nat.add_mod, gMul_re_spec hM u (gMul M v w)]
      rw [Nat.add_assoc (u.1 * v.2 * w.2) (u.2 * v.1 * w.2) (u.2 * v.2 * w.1),
          Nat.add_comm (u.1 * v.2 * w.2) (u.2 * v.1 * w.2 + u.2 * v.2 * w.1),
          ← Nat.add_assoc (gMul M u (gMul M v w)).1,
          Nat.add_mod ((gMul M u (gMul M v w)).1 + (u.2 * v.1 * w.2 + u.2 * v.2 * w.1)),
          h2, ← Nat.add_mod,
          Nat.mul_assoc u.1 v.2 w.2, ← Nat.mul_add u.1 (gMul M v w).1 (v.2 * w.2),
          Nat.mul_mod, gMul_re_spec hM v w, ← Nat.mul_mod, Nat.mul_assoc]
    exact hL.trans hR.symm
  · apply mod_add_cancel hM _ _ (u.2 * v.2 * w.2)
    have hL : ((gMul M (gMul M u v) w).2 + u.2 * v.2 * w.2) % M =
        (u.1 * v.1 * w.2 + u.1 * v.2 * w.1 + u.2 * v.1 * w.1) % M := by
      have h2_eq : (gMul M (gMul M u v) w).2 = ((gMul M u v).1 * w.2 + (gMul M u v).2 * w.1) % M := rfl
      rw [h2_eq, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
          Nat.add_right_comm ((gMul M u v).1 * w.2) ((gMul M u v).2 * w.1) (u.2 * v.2 * w.2),
          ← Nat.add_mul (gMul M u v).1 (u.2 * v.2) w.2,
          Nat.add_mod (((gMul M u v).1 + u.2 * v.2) * w.2),
          Nat.mul_mod ((gMul M u v).1 + u.2 * v.2) w.2 M, gMul_re_spec hM u v, ← Nat.mul_mod]
      have h2uv : ((gMul M u v).2 * w.1) % M = (u.1 * v.2 * w.1 + u.2 * v.1 * w.1) % M := by
        dsimp only [gMul]
        rw [Nat.mul_mod ((u.1 * v.2 + u.2 * v.1) % M) w.1 M, Nat.mod_mod, ← Nat.mul_mod, Nat.add_mul]
      rw [h2uv, ← Nat.add_mod, Nat.add_assoc]
    have hR : ((gMul M u (gMul M v w)).2 + u.2 * v.2 * w.2) % M =
        (u.1 * v.1 * w.2 + u.1 * v.2 * w.1 + u.2 * v.1 * w.1) % M := by
      have h2_eq : (gMul M u (gMul M v w)).2 = (u.1 * (gMul M v w).2 + u.2 * (gMul M v w).1) % M := rfl
      rw [h2_eq, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
          Nat.add_assoc (u.1 * (gMul M v w).2),
          Nat.mul_assoc u.2 v.2 w.2, ← Nat.mul_add u.2 (gMul M v w).1 (v.2 * w.2),
          Nat.add_mod (u.1 * (gMul M v w).2),
          Nat.mul_mod u.2 ((gMul M v w).1 + v.2 * w.2) M, gMul_re_spec hM v w, ← Nat.mul_mod]
      have h2vw : (u.1 * (gMul M v w).2) % M = (u.1 * v.1 * w.2 + u.1 * v.2 * w.1) % M := by
        dsimp only [gMul]
        rw [Nat.mul_mod u.1 ((v.1 * w.2 + v.2 * w.1) % M) M, Nat.mod_mod, ← Nat.mul_mod,
            Nat.mul_add, ← Nat.mul_assoc, ← Nat.mul_assoc]
      rw [h2vw, ← Nat.add_mod, ← Nat.mul_assoc]
    exact hL.trans hR.symm

/-- Gaussian affine operation `a * x + b * y` on `Fin (M * M) ≃ (ℤ / M ℤ)[i]`. -/
def opGaussFin {M : Nat} (hM : 0 < M) (a b : Nat × Nat) (x y : Fin (M * M)) : Fin (M * M) :=
  let xv : Nat × Nat := (x.val / M, x.val % M)
  let yv : Nat × Nat := (y.val / M, y.val % M)
  let res := gAdd M (gMul M a xv) (gMul M b yv)
  have hlt : res.1 * M + res.2 < M * M := by
    have hr1 : res.1 < M := Nat.mod_lt _ hM
    have hr2 : res.2 < M := Nat.mod_lt _ hM
    have h1 : (res.1 + 1) * M ≤ M * M := Nat.mul_le_mul_right M hr1
    rw [Nat.succ_mul] at h1
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hr2 _) h1
  ⟨res.1 * M + res.2, hlt⟩

private theorem gauss_ring_affine_E2m {M m : Nat} (hM : 0 < M) (a b : Nat × Nat)
    (hab1 : gEq M (gAdd M a b) (1, 0))
    (h2ab : gEq M (gMul M (2, 0) (gMul M a b)) (1, 0))
    (hb2m : gEq M (gPow M b (2 * m)) (2, 0)) :
    SatisfiesE2m m (opGaussFin hM a b) := by
  let enc : Fin (M * M) → Nat × Nat := fun x => (x.val / M, x.val % M)
  have henc_op : ∀ x y : Fin (M * M),
      gEq M (enc (opGaussFin hM a b x y)) (gAdd M (gMul M a (enc x)) (gMul M b (enc y))) := by
    intro x y
    dsimp only [enc, opGaussFin]
    have hr2 : (gAdd M (gMul M a (x.val / M, x.val % M)) (gMul M b (y.val / M, y.val % M))).2 < M :=
      Nat.mod_lt _ hM
    rw [mul_add_div_eq hM _ _ hr2, mul_add_mod_eq _ _ hr2]
    exact gEq_refl M _
  have hiter : ∀ (y z : Fin (M * M)) (r : Nat),
      gEq M (gAdd M (enc (iterL (opGaussFin hM a b) y r z)) (gMul M (gPow M b r) (enc y)))
            (gAdd M (enc y) (gMul M (gPow M b r) (enc z))) := by
    intro y z r
    induction r with
    | zero =>
      dsimp only [iterL, gPow]
      have h1 : gEq M (1 % M, 0) (1, 0) := ⟨Nat.mod_mod 1 M, rfl⟩
      exact gEq_trans (gAdd_congr (gEq_refl M _) (gEq_trans (gMul_congr hM h1 (gEq_refl M _)) (gMul_one_left hM _)))
        (gEq_trans (gAdd_comm _ _)
          (gAdd_congr (gEq_refl M _) (gEq_symm (gEq_trans (gMul_congr hM h1 (gEq_refl M _)) (gMul_one_left hM _)))))
    | succ s ih =>
      dsimp only [iterL, gPow]
      have hstep1 := gAdd_congr (henc_op y (iterL (opGaussFin hM a b) y s z))
        (gEq_trans (gMul_congr hM (gMul_comm hM (gPow M b s) b) (gEq_refl M _))
          (gMul_assoc hM b (gPow M b s) (enc y)))
      have hstep2 := gEq_trans hstep1 (gAdd_assoc _ _ _)
      have hstep3 := gEq_trans hstep2
        (gAdd_congr (gEq_refl M _) (gEq_symm (gMul_add_left hM b _ _)))
      have hstep4 := gEq_trans hstep3
        (gAdd_congr (gEq_refl M _) (gMul_congr hM (gEq_refl M _) ih))
      have hstep5 := gEq_trans hstep4
        (gAdd_congr (gEq_refl M _) (gMul_add_left hM b (enc y) (gMul M (gPow M b s) (enc z))))
      have hstep6 := gEq_trans hstep5 (gEq_symm (gAdd_assoc _ _ _))
      have hstep7 := gEq_trans hstep6
        (gAdd_congr
          (gEq_trans (gEq_symm (gMul_add_right hM a b (enc y)))
            (gEq_trans (gMul_congr hM hab1 (gEq_refl M _)) (gMul_one_left hM (enc y))))
          (gEq_trans (gEq_symm (gMul_assoc hM b (gPow M b s) (enc z)))
            (gMul_congr hM (gMul_comm hM b (gPow M b s)) (gEq_refl M _))))
      exact hstep7
  -- Ring identities from `a + b = 1` and `2*a*b = 1` in `(ℤ / M ℤ)[i]`
  let two : Nat × Nat := (2, 0)
  have h2b2 : gEq M (gAdd M (gMul M two (gMul M b b)) (1, 0)) (gMul M two b) := by
    have h1 := gAdd_congr (gEq_refl M (gMul M two (gMul M b b))) (gEq_symm h2ab)
    have h2 : gEq M (gAdd M (gMul M two (gMul M b b)) (gMul M two (gMul M a b)))
                    (gMul M two (gMul M (gAdd M a b) b)) :=
      gEq_trans (gEq_symm (gMul_add_left hM two (gMul M b b) (gMul M a b)))
        (gMul_congr hM (gEq_refl M two)
          (gEq_trans (gAdd_comm _ _) (gEq_symm (gMul_add_right hM a b b))))
    have h3 : gEq M (gMul M two (gMul M (gAdd M a b) b)) (gMul M two b) :=
      gMul_congr hM (gEq_refl M two) (gEq_trans (gMul_congr hM hab1 (gEq_refl M b)) (gMul_one_left hM b))
    exact gEq_trans h1 (gEq_trans h2 h3)
  have hcx0 : gEq M (gAdd M a (gMul M two (gMul M b (gMul M b b)))) (0, 0) := by
    apply gAdd_cancel hM (c := gAdd M b (1, 0))
    have hR := gAdd_zero_left (M := M) (gAdd M b (1, 0))
    -- `(a + 2*b^3) + (b + 1) = (a + b*(2*b^2 + 1)) + 1 = (a + 2*b^2) + 1 = a + (2*b^2 + 1) = a + 2*b = (a + b) + b = 1 + b`
    have h1 : gEq M (gAdd M (gAdd M a (gMul M two (gMul M b (gMul M b b)))) (gAdd M b (1, 0)))
                    (gAdd M (gAdd M a (gMul M b (gAdd M (gMul M two (gMul M b b)) (1, 0)))) (1, 0)) := by
      have hsub : gEq M (gAdd M (gMul M two (gMul M b (gMul M b b))) b)
                        (gMul M b (gAdd M (gMul M two (gMul M b b)) (1, 0))) := by
        have h3b : gEq M (gMul M two (gMul M b (gMul M b b)))
                         (gMul M b (gMul M two (gMul M b b))) :=
          gEq_trans (gEq_symm (gMul_assoc hM two b (gMul M b b)))
            (gEq_trans (gMul_congr hM (gMul_comm hM two b) (gEq_refl M _))
              (gMul_assoc hM b two (gMul M b b)))
        exact gEq_trans (gAdd_congr h3b (gEq_symm (gEq_trans (gMul_comm hM b (1, 0)) (gMul_one_left hM b))))
          (gEq_symm (gMul_add_left hM b (gMul M two (gMul M b b)) (1, 0)))
      exact gEq_trans (gEq_symm (gAdd_assoc _ b (1, 0)))
        (gAdd_congr (gEq_trans (gAdd_assoc a _ b) (gAdd_congr (gEq_refl M a) hsub)) (gEq_refl M (1, 0)))
    have h2 : gEq M (gAdd M (gAdd M a (gMul M b (gAdd M (gMul M two (gMul M b b)) (1, 0)))) (1, 0))
                    (gAdd M a (gAdd M (gMul M two (gMul M b b)) (1, 0))) := by
      have hb2b : gEq M (gMul M b (gMul M two b)) (gMul M two (gMul M b b)) :=
        gEq_trans (gEq_symm (gMul_assoc hM b two b))
          (gEq_trans (gMul_congr hM (gMul_comm hM b two) (gEq_refl M b)) (gMul_assoc hM two b b))
      exact gEq_trans
        (gAdd_congr (gAdd_congr (gEq_refl M a) (gEq_trans (gMul_congr hM (gEq_refl M b) h2b2) hb2b)) (gEq_refl M (1, 0)))
        (gAdd_assoc a _ (1, 0))
    have h3 : gEq M (gAdd M a (gAdd M (gMul M two (gMul M b b)) (1, 0))) (gAdd M b (1, 0)) := by
      have h2b_eq : gEq M (gMul M two b) (gAdd M b b) := by
        dsimp only [gEq, gMul, gAdd, two]
        refine ⟨?_, ?_⟩
        · rw [Nat.mod_mod, Nat.mod_mod, Nat.zero_mul, Nat.zero_mod, Nat.sub_zero,
              Nat.add_mod, Nat.mod_self, Nat.add_zero, Nat.mod_mod,
              Nat.mul_comm 2 b.1, Nat.mul_succ, Nat.mul_one]
        · rw [Nat.mod_mod, Nat.mod_mod, Nat.zero_mul, Nat.add_zero,
              Nat.mul_comm 2 b.2, Nat.mul_succ, Nat.mul_one]
      exact gEq_trans (gAdd_congr (gEq_refl M a) (gEq_trans h2b2 h2b_eq))
        (gEq_trans (gEq_symm (gAdd_assoc a b b))
          (gEq_trans (gAdd_congr hab1 (gEq_refl M b)) (gAdd_comm (1, 0) b)))
    exact gEq_trans h1 (gEq_trans h2 (gEq_trans h3 (gEq_symm hR)))
  have hcy : gEq M (gAdd M b (gMul M two (gMul M b (gMul M b a)))) (gMul M two b) := by
    have h2b : gEq M (gMul M two b) (gAdd M b b) := by
      dsimp only [gEq, gMul, gAdd, two]
      rw [Nat.mod_mod, Nat.mod_mod]
      refine ⟨?_, ?_⟩
      · rw [Nat.zero_mul, Nat.zero_mod, Nat.sub_zero, Nat.add_mod, Nat.mod_self, Nat.add_zero,
            Nat.mod_mod, Nat.mul_comm 2 b.1, Nat.mul_succ, Nat.mul_one]
      · rw [Nat.zero_mul, Nat.add_zero, Nat.mul_comm 2 b.2, Nat.mul_succ, Nat.mul_one]
    have hterm : gEq M (gMul M two (gMul M b (gMul M b a))) b :=
      gEq_trans (gEq_symm (gMul_assoc hM two b (gMul M b a)))
        (gEq_trans (gMul_congr hM (gMul_comm hM two b) (gEq_refl M _))
          (gEq_trans (gMul_assoc hM b two (gMul M b a))
            (gEq_trans (gMul_congr hM (gEq_refl M b)
              (gEq_trans (gMul_congr hM (gEq_refl M two) (gMul_comm hM b a)) h2ab))
              (gEq_trans (gMul_comm hM b (1, 0)) (gMul_one_left hM b)))))
    exact gEq_trans (gAdd_congr (gEq_refl M b) hterm) (gEq_symm h2b)
  intro x y z
  let inner := iterL (opGaussFin hM a b) y (2 * m) (opGaussFin hM a b z (opGaussFin hM a b y x))
  have h1 : gEq M (gAdd M (enc inner) (gMul M two (enc y)))
                  (gAdd M (enc y) (gMul M two (gAdd M (gMul M a (enc z))
                    (gMul M b (gAdd M (gMul M a (enc y)) (gMul M b (enc x))))))) := by
    have hi := hiter y (opGaussFin hM a b z (opGaussFin hM a b y x)) (2 * m)
    have hL := gAdd_congr (gEq_refl M (enc inner)) (gMul_congr hM (gEq_symm hb2m) (gEq_refl M (enc y)))
    have hR := gAdd_congr (gEq_refl M (enc y))
      (gMul_congr hM hb2m (gEq_trans (henc_op z (opGaussFin hM a b y x))
        (gAdd_congr (gEq_refl M _) (gMul_congr hM (gEq_refl M b) (henc_op y x)))))
    exact gEq_trans hL (gEq_trans hi hR)
  have h2 : gEq M (gAdd M (enc (opGaussFin hM a b x inner)) (gMul M (gMul M two b) (enc y)))
                  (gAdd M (enc z) (gMul M (gMul M two b) (enc y))) := by
    -- LHS `= a*x + b*inner + 2*b*y = a*x + b*(inner + 2*y) = a*x + b*(y + 2*(a*z + b*(a*y + b*x)))`
    have hLHS : gEq M (gAdd M (enc (opGaussFin hM a b x inner)) (gMul M (gMul M two b) (enc y)))
                      (gAdd M (gMul M a (enc x)) (gMul M b (gAdd M (enc inner) (gMul M two (enc y))))) := by
      have h2by : gEq M (gMul M (gMul M two b) (enc y)) (gMul M b (gMul M two (enc y))) :=
        gEq_trans (gMul_congr hM (gMul_comm hM two b) (gEq_refl M _)) (gMul_assoc hM b two (enc y))
      exact gEq_trans (gAdd_congr (henc_op x inner) h2by)
        (gEq_trans (gAdd_assoc _ _ _) (gAdd_congr (gEq_refl M _) (gEq_symm (gMul_add_left hM b _ _))))
    have hMid := gEq_trans hLHS (gAdd_congr (gEq_refl M _) (gMul_congr hM (gEq_refl M b) h1))
    -- Expand RHS into `(a + 2*b^3)*x + (b + 2*b^2*a)*y + (2*a*b)*z`
    let cx := gAdd M a (gMul M two (gMul M b (gMul M b b)))
    let cy := gAdd M b (gMul M two (gMul M b (gMul M b a)))
    let cz := gMul M two (gMul M a b)
    have hExp : gEq M (gAdd M (gMul M a (enc x))
                        (gMul M b (gAdd M (enc y) (gMul M two (gAdd M (gMul M a (enc z))
                          (gMul M b (gAdd M (gMul M a (enc y)) (gMul M b (enc x)))))))))
                      (gAdd M (gMul M cx (enc x)) (gAdd M (gMul M cy (enc y)) (gMul M cz (enc z)))) := by
      have hstepA : gEq M (gMul M b (gAdd M (enc y) (gMul M two (gAdd M (gMul M a (enc z))
                            (gMul M b (gAdd M (gMul M a (enc y)) (gMul M b (enc x))))))))
                          (gAdd M (gMul M b (enc y))
                            (gAdd M (gMul M cz (enc z))
                              (gAdd M (gMul M (gMul M two (gMul M b (gMul M b a))) (enc y))
                                      (gMul M (gMul M two (gMul M b (gMul M b b))) (enc x))))) := by
        have h_t1 : gEq M (gMul M b (gMul M two (gMul M a (enc z)))) (gMul M cz (enc z)) :=
          gEq_trans (gEq_symm (gMul_assoc hM b two _))
            (gEq_trans (gMul_congr hM (gMul_comm hM b two) (gEq_refl M _))
              (gEq_trans (gMul_assoc hM two b _)
                (gEq_trans (gMul_congr hM (gEq_refl M two) (gEq_trans (gEq_symm (gMul_assoc hM b a _))
                  (gMul_congr hM (gMul_comm hM b a) (gEq_refl M _))))
                  (gEq_symm (gMul_assoc hM two (gMul M a b) (enc z))))))
        have h_t2 : ∀ c u : Nat × Nat,
            gEq M (gMul M b (gMul M two (gMul M b (gMul M c u))))
                  (gMul M (gMul M two (gMul M b (gMul M b c))) u) := fun c u =>
          gEq_trans (gEq_symm (gMul_assoc hM b two _))
            (gEq_trans (gMul_congr hM (gMul_comm hM b two) (gEq_refl M _))
              (gEq_trans (gMul_assoc hM two b _)
                (gEq_trans (gMul_congr hM (gEq_refl M two)
                  (gEq_trans (gMul_congr hM (gEq_refl M b) (gEq_symm (gMul_assoc hM b c u)))
                    (gEq_symm (gMul_assoc hM b (gMul M b c) u))))
                  (gEq_symm (gMul_assoc hM two (gMul M b (gMul M b c)) u)))))
        have h_in1 := gMul_add_left hM b (gMul M a (enc y)) (gMul M b (enc x))
        have h_in2 := gEq_trans (gMul_add_left hM two (gMul M a (enc z)) _)
          (gAdd_congr (gEq_refl M _) (gEq_trans (gMul_congr hM (gEq_refl M two) h_in1) (gMul_add_left hM two _ _)))
        have h_in3 := gEq_trans (gMul_add_left hM b (enc y) _)
          (gAdd_congr (gEq_refl M _)
            (gEq_trans (gMul_congr hM (gEq_refl M b) h_in2)
              (gEq_trans (gMul_add_left hM b _ _)
                (gAdd_congr h_t1
                  (gEq_trans (gMul_add_left hM b _ _) (gAdd_congr (h_t2 a (enc y)) (h_t2 b (enc x))))))))
        exact h_in3
      -- Rearrange `a*x + (b*y + (cz*z + (2b^2a*y + 2b^3*x)))` = `(a + 2b^3)*x + ((b + 2b^2a)*y + cz*z)`
      let t_ax := gMul M a (enc x)
      let t_by := gMul M b (enc y)
      let t_cz := gMul M cz (enc z)
      let t_y2 := gMul M (gMul M two (gMul M b (gMul M b a))) (enc y)
      let t_x2 := gMul M (gMul M two (gMul M b (gMul M b b))) (enc x)
      have hrearr : gEq M (gAdd M t_ax (gAdd M t_by (gAdd M t_cz (gAdd M t_y2 t_x2))))
                          (gAdd M (gAdd M t_ax t_x2) (gAdd M (gAdd M t_by t_y2) t_cz)) := by
        have h_inner : gEq M (gAdd M t_by (gAdd M t_cz (gAdd M t_y2 t_x2)))
                             (gAdd M t_x2 (gAdd M (gAdd M t_by t_y2) t_cz)) :=
          gEq_trans (gAdd_congr (gEq_refl M t_by)
            (gEq_trans (gAdd_congr (gEq_refl M t_cz) (gAdd_comm t_y2 t_x2))
              (gEq_trans (gEq_symm (gAdd_assoc t_cz t_x2 t_y2))
                (gEq_trans (gAdd_congr (gAdd_comm t_cz t_x2) (gEq_refl M t_y2))
                  (gAdd_assoc t_x2 t_cz t_y2)))))
            (gEq_trans (gEq_symm (gAdd_assoc t_by t_x2 (gAdd M t_cz t_y2)))
              (gEq_trans (gAdd_congr (gAdd_comm t_by t_x2) (gEq_refl M _))
                (gEq_trans (gAdd_assoc t_x2 t_by (gAdd M t_cz t_y2))
                  (gAdd_congr (gEq_refl M t_x2)
                    (gEq_trans (gAdd_congr (gEq_refl M t_by) (gAdd_comm t_cz t_y2))
                      (gEq_symm (gAdd_assoc t_by t_y2 t_cz)))))))
        exact gEq_trans (gAdd_congr (gEq_refl M t_ax) h_inner)
          (gEq_symm (gAdd_assoc t_ax t_x2 (gAdd M (gAdd M t_by t_y2) t_cz)))
      exact gEq_trans (gAdd_congr (gEq_refl M t_ax) hstepA)
        (gEq_trans hrearr
          (gAdd_congr (gEq_symm (gMul_add_right hM a _ (enc x)))
            (gAdd_congr (gEq_symm (gMul_add_right hM b _ (enc y))) (gEq_refl M t_cz))))
    have hSimp : gEq M (gAdd M (gMul M cx (enc x)) (gAdd M (gMul M cy (enc y)) (gMul M cz (enc z))))
                       (gAdd M (enc z) (gMul M (gMul M two b) (enc y))) :=
      gEq_trans (gAdd_congr (gEq_trans (gMul_congr hM hcx0 (gEq_refl M _)) (gMul_zero_left hM _))
        (gAdd_congr (gMul_congr hM hcy (gEq_refl M _))
          (gEq_trans (gMul_congr hM h2ab (gEq_refl M _)) (gMul_one_left hM _))))
        (gEq_trans (gAdd_zero_left _) (gAdd_comm _ _))
    exact gEq_trans hMid (gEq_trans hExp hSimp)
  have hfin := gAdd_cancel hM h2
  apply Fin.ext
  have hx1 : (opGaussFin hM a b x inner).val / M < M := div_lt_of_lt_mul hM (opGaussFin hM a b x inner).isLt
  have hz1 : z.val / M < M := div_lt_of_lt_mul hM z.isLt
  have hx2 : (opGaussFin hM a b x inner).val % M < M := Nat.mod_lt _ hM
  have hz2 : z.val % M < M := Nat.mod_lt _ hM
  have hd_eq : (opGaussFin hM a b x inner).val / M = z.val / M := by
    have h := hfin.1; rw [Nat.mod_eq_of_lt hx1, Nat.mod_eq_of_lt hz1] at h; exact h
  have hm_eq : (opGaussFin hM a b x inner).val % M = z.val % M := by
    have h := hfin.2; rw [Nat.mod_eq_of_lt hx2, Nat.mod_eq_of_lt hz2] at h; exact h
  rw [← Nat.div_add_mod (opGaussFin hM a b x inner).val M, ← Nat.div_add_mod z.val M, hd_eq, hm_eq]

/-- For EVERY `q ≥ 1`, `(ℤ / (2^(4q+1) - 1) ℤ)[i]` admits an exact affine model of `E_{8q}`! -/
private theorem mersenne_gauss_satisfies_E8q (q : Nat) (hq : 1 ≤ q) :
    let M := 2 ^ (4 * q + 1) - 1
    let inv2 := 2 ^ (4 * q)
    have hM : 0 < M := by
      have h2 : 2 ≤ 2 ^ (4 * q + 1) := pow2_le_pow2_of_le (Nat.succ_le_succ (Nat.zero_le _))
      exact Nat.sub_pos_of_lt (Nat.lt_of_lt_of_le (by decide) h2)
    SatisfiesE2m (4 * q) (opGaussFin hM (inv2, M - inv2) (inv2, inv2)) := by
  let M := 2 ^ (4 * q + 1) - 1
  let inv2 := 2 ^ (4 * q)
  have hpow_ge2 : 2 ≤ 2 ^ (4 * q + 1) := pow2_le_pow2_of_le (Nat.succ_le_succ (Nat.zero_le _))
  have hM : 0 < M := Nat.sub_pos_of_lt (Nat.lt_of_lt_of_le (by decide) hpow_ge2)
  have h2inv : 2 * inv2 = M + 1 := by
    dsimp only [M, inv2]
    rw [Nat.mul_comm 2 (2 ^ (4 * q)), ← Nat.pow_succ,
        Nat.sub_add_cancel (Nat.le_trans (by decide) hpow_ge2)]
  have hinv_le : inv2 ≤ M := by
    have hpos : 1 ≤ inv2 := pow2_le_pow2_of_le (Nat.zero_le _)
    have h2 : inv2 + 1 ≤ inv2 + inv2 := Nat.add_le_add_left hpos inv2
    have h2i : inv2 + inv2 = M + 1 := by
      rw [← h2inv, Nat.mul_comm 2 inv2, Nat.mul_succ, Nat.mul_one]
    rw [h2i] at h2
    exact Nat.le_of_succ_le_succ h2
  have h2inv_mod : (2 * inv2) % M = 1 % M := by
    rw [h2inv, Nat.add_mod, Nat.mod_self, Nat.zero_add, Nat.mod_mod]
  let a : Nat × Nat := (inv2, M - inv2)
  let b : Nat × Nat := (inv2, inv2)
  have hab1 : gEq M (gAdd M a b) (1, 0) := by
    dsimp only [gEq, gAdd, a, b]
    refine ⟨?_, ?_⟩
    · rw [Nat.mod_mod]
      have h2 : inv2 + inv2 = 2 * inv2 := by rw [Nat.mul_comm 2 inv2, Nat.mul_succ, Nat.mul_one]
      rw [h2, h2inv_mod]
    · rw [Nat.mod_mod, Nat.sub_add_cancel hinv_le, Nat.mod_self, Nat.zero_mod]
  have h2ab : gEq M (gMul M (2, 0) (gMul M a b)) (1, 0) := by
    have hab_eq : gEq M (gMul M a b) (2 * inv2 * inv2, 0) := by
      constructor
      · apply mod_add_cancel hM _ _ ((M - inv2) * inv2)
        rw [gMul_re_spec hM a b]
        dsimp only [a, b]
        have heq : 2 * inv2 * inv2 + (M - inv2) * inv2 = M * inv2 + inv2 * inv2 := by
          rw [Nat.mul_comm 2 inv2, Nat.mul_succ inv2 1, Nat.mul_one, Nat.add_mul inv2 inv2 inv2,
              Nat.add_assoc (inv2 * inv2), Nat.add_comm (inv2 * inv2) ((M - inv2) * inv2),
              ← Nat.add_mul (M - inv2) inv2 inv2, Nat.sub_add_cancel hinv_le, Nat.add_comm]
        rw [heq, Nat.add_mod, Nat.mul_mod_right, Nat.zero_add, Nat.mod_mod]
      · dsimp only [gMul, a, b]
        rw [Nat.mod_mod, Nat.mul_comm inv2 inv2, ← Nat.add_mul inv2 (M - inv2) inv2,
            Nat.add_comm inv2 (M - inv2), Nat.sub_add_cancel hinv_le, Nat.mul_mod_right, Nat.zero_mod]
    have h2prod : gEq M (gMul M (2, 0) (2 * inv2 * inv2, 0)) (1, 0) := by
      constructor
      · apply mod_add_cancel hM _ _ (0 * 0)
        rw [gMul_re_spec hM (2, 0) (2 * inv2 * inv2, 0), Nat.mul_zero, Nat.add_zero]
        have heq : 2 * (2 * inv2 * inv2) = (2 * inv2) * (2 * inv2) := by
          rw [Nat.mul_left_comm 2 (2 * inv2) inv2]
        rw [heq, Nat.mul_mod, h2inv_mod, ← Nat.mul_mod 1 1 M, Nat.one_mul]
      · dsimp only [gMul]; rw [Nat.mul_zero, Nat.zero_mul, Nat.add_zero, Nat.mod_mod]
    exact gEq_trans (gMul_congr hM (gEq_refl M (2, 0)) hab_eq) h2prod
  -- Compute `b^2 ≡ (0, inv2)`, `b^4 ≡ (M - inv2^2, 0)`, `b^8 ≡ (inv2^4, 0)`
  have hb2 : gEq M (gMul M b b) (0, inv2) := by
    constructor
    · apply mod_add_cancel hM _ _ (inv2 * inv2)
      rw [gMul_re_spec hM b b, Nat.zero_add]
    · dsimp only [gMul, b]
      have heq : inv2 * inv2 + inv2 * inv2 = (2 * inv2) * inv2 := by
        rw [← Nat.add_mul inv2 inv2 inv2, Nat.mul_comm 2 inv2, Nat.mul_succ, Nat.mul_one]
      rw [Nat.mod_mod, heq, Nat.mul_mod, h2inv_mod, ← Nat.mul_mod 1 inv2 M, Nat.one_mul]
  have hb4 : gEq M (gMul M (0, inv2) (0, inv2)) (M - (inv2 * inv2) % M, 0) := by
    dsimp only [gEq, gMul]
    exact ⟨by rw [Nat.zero_mul, Nat.zero_add, Nat.mod_mod],
           by rw [Nat.mul_zero, Nat.zero_mul, Nat.add_zero, Nat.mod_mod]⟩
  have hb8_scalar : gEq M (gMul M (M - (inv2 * inv2) % M, 0) (M - (inv2 * inv2) % M, 0)) (inv2 ^ 4, 0) := by
    constructor
    · apply mod_add_cancel hM _ _ (0 * 0)
      rw [gMul_re_spec hM, Nat.mul_zero, Nat.add_zero]
      let t := (inv2 * inv2) % M
      have ht_lt : t < M := Nat.mod_lt _ hM
      have hsq : ((M - t) * (M - t)) % M = (t * t) % M := by
        apply mod_add_cancel hM _ _ (M * t + t * (M - t))
        have hL : (M - t) * (M - t) + (M * t + t * (M - t)) = M * M := by
          rw [Nat.add_comm (M * t) (t * (M - t)), ← Nat.add_assoc,
              ← Nat.add_mul (M - t) t (M - t), Nat.sub_add_cancel (Nat.le_of_lt ht_lt),
              ← Nat.mul_add M (M - t) t, Nat.sub_add_cancel (Nat.le_of_lt ht_lt)]
        have hR : t * t + (M * t + t * (M - t)) = M * t + t * M := by
          rw [Nat.add_left_comm (t * t) (M * t) (t * (M - t)),
              ← Nat.mul_add t t (M - t), Nat.add_comm t (M - t),
              Nat.sub_add_cancel (Nat.le_of_lt ht_lt)]
        rw [hL, hR, Nat.mul_mod_right, Nat.add_mod, Nat.mul_mod_right, Nat.mul_mod_left,
            Nat.add_zero, Nat.zero_mod]
      have hpow4 : inv2 ^ 4 = (inv2 * inv2) * (inv2 * inv2) := by
        rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_succ, Nat.pow_succ, Nat.pow_zero, Nat.one_mul,
            Nat.mul_assoc]
      rw [hsq, hpow4, Nat.mul_mod (inv2 * inv2) (inv2 * inv2) M]
    · dsimp only [gMul]; rw [Nat.mul_zero, Nat.zero_mul, Nat.add_zero, Nat.mod_mod]
  have h1mod : gEq M (1 % M, 0) (1, 0) := ⟨Nat.mod_mod 1 M, rfl⟩
  have hpow_add : ∀ r s, gEq M (gPow M b (r + s)) (gMul M (gPow M b r) (gPow M b s)) := by
    intro r s
    induction s with
    | zero =>
      rw [Nat.add_zero]
      exact gEq_symm (gEq_trans (gMul_comm hM _ _)
        (gEq_trans (gMul_congr hM h1mod (gEq_refl M _)) (gMul_one_left hM _)))
    | succ k ih =>
      rw [Nat.add_succ]
      exact gEq_trans (gMul_congr hM ih (gEq_refl M b)) (gMul_assoc hM (gPow M b r) (gPow M b k) b)
  have hb8 : gEq M (gPow M b 8) (inv2 ^ 4, 0) := by
    have hpow2 : gEq M (gPow M b 2) (0, inv2) :=
      gEq_trans (gMul_congr hM (gEq_trans (gMul_congr hM h1mod (gEq_refl M b))
        (gMul_one_left hM b)) (gEq_refl M b)) hb2
    have hpow4 : gEq M (gPow M b 4) (M - (inv2 * inv2) % M, 0) :=
      gEq_trans (hpow_add 2 2) (gEq_trans (gMul_congr hM hpow2 hpow2) hb4)
    exact gEq_trans (hpow_add 4 4) (gEq_trans (gMul_congr hM hpow4 hpow4) hb8_scalar)
  have hb8q : ∀ k : Nat, gEq M (gPow M b (8 * k)) (inv2 ^ (4 * k), 0) := by
    intro k
    induction k with
    | zero => exact h1mod
    | succ r ih =>
      rw [Nat.mul_succ 8 r, Nat.mul_succ 4 r, Nat.pow_add]
      have hmul_re : gEq M (gMul M (inv2 ^ (4 * r), 0) (inv2 ^ 4, 0)) (inv2 ^ (4 * r) * inv2 ^ 4, 0) := by
        constructor
        · apply mod_add_cancel hM _ _ (0 * 0)
          rw [gMul_re_spec hM, Nat.mul_zero, Nat.add_zero]
        · dsimp only [gMul]; rw [Nat.mul_zero, Nat.zero_mul, Nat.add_zero, Nat.mod_mod]
      exact gEq_trans (hpow_add (8 * r) 8) (gEq_trans (gMul_congr hM ih hb8) hmul_re)
  have hinv_pow : (inv2 ^ (4 * q)) % M = 2 % M := by
    have h2_4q1 : (2 ^ (4 * q + 1)) % M = 1 % M := by
      have heq : 2 ^ (4 * q + 1) = M + 1 := (Nat.sub_add_cancel (Nat.le_trans (by decide) hpow_ge2)).symm
      rw [heq, Nat.add_mod, Nat.mod_self, Nat.zero_add, Nat.mod_mod]
    have hprod1 : ((2 ^ (4 * q)) * (inv2 ^ (4 * q))) % M = 1 % M := by
      rw [← Nat.mul_pow, pow_mod_eq M (2 * inv2) 1 (4 * q) h2inv_mod, Nat.one_pow]
    calc (inv2 ^ (4 * q)) % M
        = (1 * inv2 ^ (4 * q)) % M := by rw [Nat.one_mul]
      _ = (((2 ^ (4 * q + 1)) % M) * ((inv2 ^ (4 * q)) % M)) % M := by rw [Nat.mul_mod, ← h2_4q1]
      _ = (2 ^ (4 * q + 1) * inv2 ^ (4 * q)) % M := (Nat.mul_mod _ _ M).symm
      _ = (2 * (2 ^ (4 * q) * inv2 ^ (4 * q))) % M := by
            rw [Nat.pow_succ, Nat.mul_comm (2 ^ (4 * q)) 2, Nat.mul_assoc]
      _ = ((2 % M) * (((2 ^ (4 * q)) * (inv2 ^ (4 * q))) % M)) % M := Nat.mul_mod _ _ M
      _ = (2 * 1) % M := by rw [hprod1, ← Nat.mul_mod]
      _ = 2 % M := by rw [Nat.mul_one]
  have hb2m : gEq M (gPow M b (2 * (4 * q))) (2, 0) := by
    have h8 : 2 * (4 * q) = 8 * q := by rw [← Nat.mul_assoc]
    rw [h8]
    exact gEq_trans (hb8q q) ⟨hinv_pow, rfl⟩
  have _ := hq
  exact gauss_ring_affine_E2m hM a b hab1 h2ab hb2m

/-! ### General Infinite-Tower Exact Spectrum & Categoricity Theorems (`[propext]` only) -/

/-- **General Fermat-Prime Tower Exact Finite Spectrum (`[propext]` only, ZERO Mathlib):**
    For **EVERY** odd `m = 2r + 1` such that `p := 2^(2m+2) + 1` is prime (covering all Fermat
    primes `F_n = 2^(2^n) + 1` at `m = 2^(n-1) - 1`), a non-empty finite carrier `Fin n` (`n ≥ 1`)
    admits a model of `E_{2m}` **if and only if** `n = p ^ k` for some `k : Nat`. -/
theorem E_odd_prime_exact_finite_spectrum (r : Nat)
    (hp : IsPrimeSpec (fermatMod (2 * r + 1))) {n : Nat} (hn : 1 ≤ n) :
    (∃ op : Fin n → Fin n → Fin n, SatisfiesE2m (2 * r + 1) op) ↔
    (∃ k : Nat, n = (fermatMod (2 * r + 1)) ^ k) := by
  let m := 2 * r + 1
  let p := fermatMod m
  constructor
  · rintro ⟨op, ax⟩
    let e0 : Fin n := ⟨0, hn⟩
    have ⟨hadd_e0, he0_add, hcomm, hassoc, hneg, _, _, _, _, _, _, _, _, _⟩ :=
      E2m_abelian_and_gaussian (Fin n) m op e0 ax
    have ⟨hchar, _⟩ := E2m_odd_fermat_char (Fin n) r op e0 ax
    obtain ⟨bs, hn_pow, _⟩ :=
      fin_abelian_exp_prime_basis hp n n (Nat.le_refl n) hn _ e0 _ hadd_e0 he0_add hcomm hassoc hneg hchar
    exact ⟨bs.length, hn_pow⟩
  · rintro ⟨k, rfl⟩
    exact ⟨canonicalFermatOp r k,
      opPow_satisfies_E2m (Nat.zero_lt_succ _) _ (fermat_scalar_satisfies_E2m r) k⟩

/-- **General Fermat-Prime Tower Finite Categoricity (`[propext]` only, ZERO Mathlib):**
    For **EVERY** odd `m = 2r + 1` such that `p := 2^(2m+2) + 1` is prime, **EVERY** finite
    model `(Fin n, op)` of `E_{2m}` (`n ≥ 1`) has cardinality `n = p ^ k` AND is **isomorphic as
    a magma** to the canonical `k`-dimensional affine model `(Fin (p^k), canonicalFermatOp r k)`. -/
theorem E_odd_prime_categorical (r : Nat)
    (hp : IsPrimeSpec (fermatMod (2 * r + 1))) {n : Nat} (hn : 1 ≤ n)
    (op : Fin n → Fin n → Fin n) (ax : SatisfiesE2m (2 * r + 1) op) :
    ∃ k : Nat, n = (fermatMod (2 * r + 1)) ^ k ∧
      MagmaIso (canonicalFermatOp r k) op := by
  let m := 2 * r + 1
  let p := fermatMod m
  have hp_pos : 0 < p := Nat.zero_lt_succ _
  let e0 : Fin n := ⟨0, hn⟩
  let Ainv : Fin n → Fin n := fun x => iterL op e0 (2 * m + 1) x
  let Binv : Fin n → Fin n := fun x => iterL op e0 (2 * m) (op x e0)
  let add  : Fin n → Fin n → Fin n := fun x y => op (Ainv x) (Binv y)
  let neg  : Fin n → Fin n := fun x => op e0 (op e0 (Ainv (Ainv x)))
  let J    : Fin n → Fin n := fun x => add (op e0 (op e0 x)) (op e0 (op e0 x))
  have hAG :
      (∀ x, add x e0 = x) ∧ (∀ x, add e0 x = x) ∧
      (∀ x y, add x y = add y x) ∧ (∀ x y z, add (add x y) z = add x (add y z)) ∧
      (∀ x, add x (neg x) = e0) ∧ (∀ x y, op x y = add (op x e0) (op e0 y)) ∧
      (∀ x y, op (add x y) e0 = add (op x e0) (op y e0)) ∧
      (∀ x y, op e0 (add x y) = add (op e0 x) (op e0 y)) ∧
      (∀ x, op (op e0 x) e0 = op e0 (op x e0)) ∧ (∀ x, add (op x e0) (op e0 x) = x) ∧
      (∀ x y, J (add x y) = add (J x) (J y)) ∧ (∀ x, J (J x) = neg x) ∧
      (∀ x, add (J x) x = add (op e0 x) (op e0 x)) ∧
      (∀ x, addN add e0 (2 ^ (m + 1)) x = iter J m x) :=
    E2m_abelian_and_gaussian (Fin n) m op e0 ax
  obtain ⟨hadd_e0, he0_add, hcomm, hassoc, hneg, _, _, _, _, _, _, _, _, _⟩ := hAG
  have hF : (∀ x, addN add e0 p x = e0) ∧
      (∀ x y, op x y = add (addN add e0 (fermatCoeffA r) x) (addN add e0 (fermatCoeffB r) y)) :=
    E2m_odd_fermat_char (Fin n) r op e0 ax
  obtain ⟨hchar, hop_aff⟩ := hF
  obtain ⟨bs, hn_pow, hbs_inj⟩ :=
    fin_abelian_exp_prime_basis hp n n (Nat.le_refl n) hn add e0 neg hadd_e0 he0_add hcomm hassoc hneg hchar
  let k := bs.length
  let f : Fin (p ^ k) → Fin n := fun x => evalBasis p add e0 bs x.val
  have hf_hom : ∀ x y : Fin (p ^ k), f (canonicalFermatOp r k x y) = op (f x) (f y) := by
    intro x y
    dsimp only [f, canonicalFermatOp]
    rw [evalBasis_opPow hp_pos add e0 hadd_e0 he0_add hcomm hassoc hchar bs x y, ← hop_aff]
  let cast : Fin n → Fin (p ^ k) := fun y => ⟨y.val, hn_pow ▸ y.isLt⟩
  let f' : Fin (p ^ k) → Fin (p ^ k) := fun x => cast (f x)
  have hf'_inj : ∀ x y : Fin (p ^ k), f' x = f' y → x = y := fun x y h => by
    have hval : (f x).val = (f y).val := congrArg (@Fin.val (p ^ k)) h
    exact hbs_inj x y (Fin.ext hval)
  let g : Fin n → Fin (p ^ k) := fun y => finInv f' (cast y)
  have hfg : ∀ y : Fin n, f (g y) = y := fun y => by
    have h := finInv_right hf'_inj (cast y)
    have hval : (f (g y)).val = y.val := congrArg (@Fin.val (p ^ k)) h
    exact Fin.ext hval
  have hgf : ∀ x : Fin (p ^ k), g (f x) = x := fun x => finInv_left hf'_inj x
  exact ⟨k, hn_pow, f, g, hfg, hgf, hf_hom⟩

/-- **General Mersenne-Prime Tower Exact Finite Spectrum (`[propext]` only, ZERO Mathlib):**
    For **EVERY** `q ≥ 1` such that the Mersenne number `p := 2^(4q+1) - 1` is prime (e.g.
    `M_5 = 31`, `M_13 = 8191`, `M_17 = 131071`, `M_61`, `M_89`, `M_521`, ...), a non-empty
    finite carrier `Fin n` (`n ≥ 1`) admits a model of `E_{8q}` **if and only if**
    `n = (p * p) ^ k` for some `k : Nat`. -/
theorem E_mersenne_prime_exact_finite_spectrum (q : Nat) (hq : 1 ≤ q)
    (hp : IsPrimeSpec (2 ^ (4 * q + 1) - 1)) {n : Nat} (hn : 1 ≤ n) :
    (∃ op : Fin n → Fin n → Fin n, SatisfiesE2m (4 * q) op) ↔
    (∃ k : Nat, n = ((2 ^ (4 * q + 1) - 1) * (2 ^ (4 * q + 1) - 1)) ^ k) := by
  let p := 2 ^ (4 * q + 1) - 1
  have hp4 : p % 4 = 3 := by
    have h4q : 4 * q + 1 = (4 * (q - 1) + 3) + 2 := by
      have h1 : 4 * (q - 1) + 4 = 4 * q := by
        rw [← Nat.mul_succ 4 (q - 1)]
        change 4 * ((q - 1) + 1) = 4 * q
        rw [Nat.sub_add_cancel hq]
      rw [Nat.add_assoc, ← h1]
    let t := 2 ^ (4 * (q - 1) + 3)
    have ht_pos : 1 ≤ t := pow2_le_pow2_of_le (Nat.zero_le _)
    have hp_eq : p = (t - 1) * 4 + 3 := by
      dsimp only [p]
      rw [h4q, Nat.pow_add]
      have h4 : 2 ^ 2 = 4 := rfl
      rw [h4]
      have heq : (t - 1) * 4 + 3 + 1 = t * 4 := by
        rw [Nat.add_assoc ((t - 1) * 4) 3 1, ← Nat.succ_mul (t - 1) 4]
        change ((t - 1) + 1) * 4 = t * 4
        rw [Nat.sub_add_cancel ht_pos]
      rw [← heq]
      exact Nat.add_sub_cancel ((t - 1) * 4 + 3) 1
    rw [hp_eq, mul_add_mod_eq (t - 1) 3 (by decide)]
  constructor
  · rintro ⟨op, ax⟩
    let m := 4 * q
    let e0 : Fin n := ⟨0, hn⟩
    let Ainv : Fin n → Fin n := fun x => iterL op e0 (2 * m + 1) x
    let Binv : Fin n → Fin n := fun x => iterL op e0 (2 * m) (op x e0)
    let add  : Fin n → Fin n → Fin n := fun x y => op (Ainv x) (Binv y)
    let neg  : Fin n → Fin n := fun x => op e0 (op e0 (Ainv (Ainv x)))
    let J    : Fin n → Fin n := fun x => add (op e0 (op e0 x)) (op e0 (op e0 x))
    have hAG :
        (∀ x, add x e0 = x) ∧ (∀ x, add e0 x = x) ∧
        (∀ x y, add x y = add y x) ∧ (∀ x y z, add (add x y) z = add x (add y z)) ∧
        (∀ x, add x (neg x) = e0) ∧ (∀ x y, op x y = add (op x e0) (op e0 y)) ∧
        (∀ x y, op (add x y) e0 = add (op x e0) (op y e0)) ∧
        (∀ x y, op e0 (add x y) = add (op e0 x) (op e0 y)) ∧
        (∀ x, op (op e0 x) e0 = op e0 (op x e0)) ∧ (∀ x, add (op x e0) (op e0 x) = x) ∧
        (∀ x y, J (add x y) = add (J x) (J y)) ∧ (∀ x, J (J x) = neg x) ∧
        (∀ x, add (J x) x = add (op e0 x) (op e0 x)) ∧
        (∀ x, addN add e0 (2 ^ (m + 1)) x = iter J m x) :=
      E2m_abelian_and_gaussian (Fin n) m op e0 ax
    obtain ⟨hadd_e0, he0_add, hcomm, hassoc, hneg, _, _, _, _, _, hJhom, hJ2, _, _⟩ := hAG
    have hM : (∀ x, addN add e0 p x = e0) ∧ (∀ x, J (J x) = neg x) :=
      E2m_mersenne_char (Fin n) q op e0 ax
    exact fin_abelian_gaussian_prime_sq hp hp4 n n (Nat.le_refl n) hn add e0 neg J
      hadd_e0 he0_add hcomm hassoc hneg hM.1 hJhom hJ2
  · rintro ⟨k, rfl⟩
    have hp_pos : 0 < p := Nat.lt_of_lt_of_le (by decide) hp.1
    have hd_pos : 0 < p * p := Nat.mul_pos hp_pos hp_pos
    exact ⟨opPow hd_pos (opGaussFin hp_pos (2 ^ (4 * q), p - 2 ^ (4 * q)) (2 ^ (4 * q), 2 ^ (4 * q))) k,
      opPow_satisfies_E2m hd_pos _ (mersenne_gauss_satisfies_E8q q hq) k⟩

/-! ### Part III — Concrete Flagship Exact-Spectrum & Categoricity Theorems (`[propext]` only) -/

private theorem prime_17 : IsPrimeSpec 17 :=
  prime_of_trial_div 17 2 (by decide) (by decide) rfl

private theorem prime_31 : IsPrimeSpec 31 :=
  prime_of_trial_div 31 3 (by decide) (by decide) rfl

private theorem prime_257 : IsPrimeSpec 257 :=
  prime_of_trial_div 257 4 (by decide) (by decide) rfl

private theorem prime_8191 : IsPrimeSpec 8191 :=
  prime_of_trial_div 8191 7 (by decide) (by decide) rfl

private theorem prime_65537 : IsPrimeSpec 65537 :=
  prime_of_trial_div 65537 8 (by decide) (by decide) rfl

private theorem prime_131071 : IsPrimeSpec 131071 :=
  prime_of_trial_div 131071 9 (by decide) (by decide) rfl

/-- **Exact Finite Spectrum of `E_2` (`gap17_1`, 5 ops, 3 vars) (`[propext]` only):**
    `op x (op y (op y (op z (op y x)))) = z` has a model on `Fin n` (`n ≥ 1`) **if and only if**
    `n = 17 ^ k` — unconditionally resolving the Cycle-2 open problem without assuming mediality. -/
theorem E2_exact_finite_spectrum {n : Nat} (hn : 1 ≤ n) :
    (∃ op : Fin n → Fin n → Fin n,
      ∀ x y z : Fin n, op x (op y (op y (op z (op y x)))) = z) ↔
    (∃ k : Nat, n = 17 ^ k) :=
  E_odd_prime_exact_finite_spectrum 0 prime_17 hn

/-- **Exact Finite Categoricity of `E_2` (`gap17_1`, 5 ops, 3 vars) (`[propext]` only):**
    Every finite model of `op x (op y (op y (op z (op y x)))) = z` (`n ≥ 1`) has order `17 ^ k`
    and is unique up to magma isomorphism (`7x + 11y mod 17` lifted to `𝔽₁₇^k`). -/
theorem E2_categorical {n : Nat} (hn : 1 ≤ n) (op : Fin n → Fin n → Fin n)
    (ax : ∀ x y z : Fin n, op x (op y (op y (op z (op y x)))) = z) :
    ∃ k : Nat, n = 17 ^ k ∧ MagmaIso (canonicalFermatOp 0 k) op :=
  E_odd_prime_categorical 0 prime_17 hn op ax

/-- **Exact Finite Spectrum of `E_4` (7 ops, 3 vars) (`[propext]` only):**
    `op x (op y (op y (op y (op y (op z (op y x)))))) = z` has a model on `Fin n` (`n ≥ 1`)
    **if and only if** `n = 9 ^ k`. -/
theorem E4_exact_finite_spectrum {n : Nat} (hn : 1 ≤ n) :
    (∃ op : Fin n → Fin n → Fin n,
      ∀ x y z : Fin n, op x (op y (op y (op y (op y (op z (op y x)))))) = z) ↔
    (∃ k : Nat, n = 9 ^ k) := by
  constructor
  · rintro ⟨op, ax⟩
    let e0 : Fin n := ⟨0, hn⟩
    let Ainv : Fin n → Fin n := fun x => iterL op e0 5 x
    let Binv : Fin n → Fin n := fun x => iterL op e0 4 (op x e0)
    let add  : Fin n → Fin n → Fin n := fun x y => op (Ainv x) (Binv y)
    let neg  : Fin n → Fin n := fun x => op e0 (op e0 (Ainv (Ainv x)))
    let J    : Fin n → Fin n := fun x => add (op e0 (op e0 x)) (op e0 (op e0 x))
    have hAG :
        (∀ x, add x e0 = x) ∧ (∀ x, add e0 x = x) ∧
        (∀ x y, add x y = add y x) ∧ (∀ x y z, add (add x y) z = add x (add y z)) ∧
        (∀ x, add x (neg x) = e0) ∧ (∀ x y, op x y = add (op x e0) (op e0 y)) ∧
        (∀ x y, op (add x y) e0 = add (op x e0) (op y e0)) ∧
        (∀ x y, op e0 (add x y) = add (op e0 x) (op e0 y)) ∧
        (∀ x, op (op e0 x) e0 = op e0 (op x e0)) ∧ (∀ x, add (op x e0) (op e0 x) = x) ∧
        (∀ x y, J (add x y) = add (J x) (J y)) ∧ (∀ x, J (J x) = neg x) ∧
        (∀ x, add (J x) x = add (op e0 x) (op e0 x)) ∧
        (∀ x, addN add e0 8 x = iter J 2 x) :=
      E2m_abelian_and_gaussian (Fin n) 2 op e0 ax
    obtain ⟨hadd_e0, he0_add, hcomm, hassoc, hneg, _, _, _, _, _, hJhom, hJ2, _, _⟩ := hAG
    have h9 : (∀ x, addN add e0 9 x = e0) ∧ (∀ x, J (J x) = neg x) :=
      E2m_4q2_char (Fin n) 0 op e0 ax
    exact fin_abelian_gaussian_9_pow n n (Nat.le_refl n) hn add e0 neg J
      hadd_e0 he0_add hcomm hassoc hneg h9.1 hJhom hJ2
  · rintro ⟨k, rfl⟩
    have hbase : SatisfiesE2m 2 (opGaussFin (by decide : 0 < 3) (2, 1) (2, 2)) :=
      gauss_ring_affine_E2m (by decide : 0 < 3) (2, 1) (2, 2) ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
    exact ⟨opPow (by decide : 0 < 9) (opGaussFin (by decide : 0 < 3) (2, 1) (2, 2)) k,
      opPow_satisfies_E2m (by decide : 0 < 9) _ hbase k⟩

/-- **Exact Finite Spectrum of `E_6` (9 ops, 3 vars, Fermat prime `F_3 = 257`) (`[propext]` only):**
    `Fin n` (`n ≥ 1`) admits a model of `E_6` **if and only if** `n = 257 ^ k`. -/
theorem E6_exact_finite_spectrum {n : Nat} (hn : 1 ≤ n) :
    (∃ op : Fin n → Fin n → Fin n, SatisfiesE2m 3 op) ↔
    (∃ k : Nat, n = 257 ^ k) :=
  E_odd_prime_exact_finite_spectrum 1 prime_257 hn

/-- **Exact Finite Categoricity of `E_6` (9 ops, 3 vars) (`[propext]` only):**
    Every finite model of `E_6` (`n ≥ 1`) has order `257 ^ k` and is isomorphic to
    `canonicalFermatOp 1 k` (`137x + 121y mod 257` lifted to `𝔽₂₅₇^k`). -/
theorem E6_categorical {n : Nat} (hn : 1 ≤ n) (op : Fin n → Fin n → Fin n)
    (ax : SatisfiesE2m 3 op) :
    ∃ k : Nat, n = 257 ^ k ∧ MagmaIso (canonicalFermatOp 1 k) op :=
  E_odd_prime_categorical 1 prime_257 hn op ax

/-- **Exact Finite Spectrum of `E_8` (11 ops, 3 vars, Mersenne prime `M_5 = 31`) (`[propext]` only):**
    `Fin n` (`n ≥ 1`) admits a model of `E_8` **if and only if** `n = 961 ^ k` (`31² = 961`). -/
theorem E8_exact_finite_spectrum {n : Nat} (hn : 1 ≤ n) :
    (∃ op : Fin n → Fin n → Fin n, SatisfiesE2m 4 op) ↔
    (∃ k : Nat, n = 961 ^ k) :=
  E_mersenne_prime_exact_finite_spectrum 1 (by decide) prime_31 hn

/-- **Exact Finite Spectrum of `E_14` (17 ops, 3 vars, Fermat prime `F_4 = 65537`) (`[propext]` only):**
    `Fin n` (`n ≥ 1`) admits a model of `E_14` **if and only if** `n = 65537 ^ k`. -/
theorem E14_exact_finite_spectrum {n : Nat} (hn : 1 ≤ n) :
    (∃ op : Fin n → Fin n → Fin n, SatisfiesE2m 7 op) ↔
    (∃ k : Nat, n = 65537 ^ k) :=
  E_odd_prime_exact_finite_spectrum 3 prime_65537 hn

/-- **Exact Finite Categoricity of `E_14` (17 ops, 3 vars) (`[propext]` only):**
    Every finite model of `E_14` (`n ≥ 1`) has order `65537 ^ k` and is isomorphic to
    `canonicalFermatOp 3 k` (`32897x + 32641y mod 65537` lifted to `𝔽₆₅₅₃₇^k`). -/
theorem E14_categorical {n : Nat} (hn : 1 ≤ n) (op : Fin n → Fin n → Fin n)
    (ax : SatisfiesE2m 7 op) :
    ∃ k : Nat, n = 65537 ^ k ∧ MagmaIso (canonicalFermatOp 3 k) op :=
  E_odd_prime_categorical 3 prime_65537 hn op ax

/-- **Exact Finite Spectrum of `E_24` (27 ops, 3 vars, Mersenne prime `M_13 = 8191`) (`[propext]` only):**
    `Fin n` (`n ≥ 1`) admits a model of `E_24` **if and only if** `n = 67092481 ^ k` (`8191²`). -/
theorem E24_exact_finite_spectrum {n : Nat} (hn : 1 ≤ n) :
    (∃ op : Fin n → Fin n → Fin n, SatisfiesE2m 12 op) ↔
    (∃ k : Nat, n = 67092481 ^ k) :=
  E_mersenne_prime_exact_finite_spectrum 3 (by decide) prime_8191 hn

/-- **Exact Finite Spectrum of `E_32` (35 ops, 3 vars, Mersenne prime `M_17 = 131071`) (`[propext]` only):**
    `Fin n` (`n ≥ 1`) admits a model of `E_32` **if and only if** `n = 17179607041 ^ k` (`131071²`). -/
theorem E32_exact_finite_spectrum {n : Nat} (hn : 1 ≤ n) :
    (∃ op : Fin n → Fin n → Fin n, SatisfiesE2m 16 op) ↔
    (∃ k : Nat, n = 17179607041 ^ k) :=
  E_mersenne_prime_exact_finite_spectrum 4 (by decide) prime_131071 hn

/-! ### Part IV — Axiom-Hygiene Guards (100% coverage of all 26 public theorems) -/

/-- info: 'TabulaRasa.Discovered.FermatMersenneSpectrum.E2m_idem' does not depend on any axioms -/
#guard_msgs in #print axioms E2m_idem

/-- info: 'TabulaRasa.Discovered.FermatMersenneSpectrum.E2m_lkr' does not depend on any axioms -/
#guard_msgs in #print axioms E2m_lkr

/-- info: 'TabulaRasa.Discovered.FermatMersenneSpectrum.E2m_swap_cancel' does not depend on any axioms -/
#guard_msgs in #print axioms E2m_swap_cancel

/-- info: 'TabulaRasa.Discovered.FermatMersenneSpectrum.E2m_flex1' does not depend on any axioms -/
#guard_msgs in #print axioms E2m_flex1

/-- info: 'TabulaRasa.Discovered.FermatMersenneSpectrum.E2m_flex2' does not depend on any axioms -/
#guard_msgs in #print axioms E2m_flex2

/-- info: 'TabulaRasa.Discovered.FermatMersenneSpectrum.E2m_quasigroup' does not depend on any axioms -/
#guard_msgs in #print axioms E2m_quasigroup

/-- info: 'TabulaRasa.Discovered.FermatMersenneSpectrum.E2m_vanishX' does not depend on any axioms -/
#guard_msgs in #print axioms E2m_vanishX

/-- info: 'TabulaRasa.Discovered.FermatMersenneSpectrum.E2m_abelian_and_gaussian' does not depend on any axioms -/
#guard_msgs in #print axioms E2m_abelian_and_gaussian

/-- info: 'TabulaRasa.Discovered.FermatMersenneSpectrum.E2m_medial_and_distributive' does not depend on any axioms -/
#guard_msgs in #print axioms E2m_medial_and_distributive

/-- info: 'TabulaRasa.Discovered.FermatMersenneSpectrum.E0_trivial' does not depend on any axioms -/
#guard_msgs in #print axioms E0_trivial

/-- info: 'TabulaRasa.Discovered.FermatMersenneSpectrum.E2m_odd_fermat_char' does not depend on any axioms -/
#guard_msgs in #print axioms E2m_odd_fermat_char

/-- info: 'TabulaRasa.Discovered.FermatMersenneSpectrum.E2m_4q2_char' does not depend on any axioms -/
#guard_msgs in #print axioms E2m_4q2_char

/-- info: 'TabulaRasa.Discovered.FermatMersenneSpectrum.E2m_mersenne_char' does not depend on any axioms -/
#guard_msgs in #print axioms E2m_mersenne_char

/-- info: 'TabulaRasa.Discovered.FermatMersenneSpectrum.E_odd_prime_exact_finite_spectrum' depends on axioms: [propext] -/
#guard_msgs in #print axioms E_odd_prime_exact_finite_spectrum

/-- info: 'TabulaRasa.Discovered.FermatMersenneSpectrum.E_odd_prime_categorical' depends on axioms: [propext] -/
#guard_msgs in #print axioms E_odd_prime_categorical

/-- info: 'TabulaRasa.Discovered.FermatMersenneSpectrum.E_mersenne_prime_exact_finite_spectrum' depends on axioms: [propext] -/
#guard_msgs in #print axioms E_mersenne_prime_exact_finite_spectrum

/-- info: 'TabulaRasa.Discovered.FermatMersenneSpectrum.E2_exact_finite_spectrum' depends on axioms: [propext] -/
#guard_msgs in #print axioms E2_exact_finite_spectrum

/-- info: 'TabulaRasa.Discovered.FermatMersenneSpectrum.E2_categorical' depends on axioms: [propext] -/
#guard_msgs in #print axioms E2_categorical

/-- info: 'TabulaRasa.Discovered.FermatMersenneSpectrum.E4_exact_finite_spectrum' depends on axioms: [propext] -/
#guard_msgs in #print axioms E4_exact_finite_spectrum

/-- info: 'TabulaRasa.Discovered.FermatMersenneSpectrum.E6_exact_finite_spectrum' depends on axioms: [propext] -/
#guard_msgs in #print axioms E6_exact_finite_spectrum

/-- info: 'TabulaRasa.Discovered.FermatMersenneSpectrum.E6_categorical' depends on axioms: [propext] -/
#guard_msgs in #print axioms E6_categorical

/-- info: 'TabulaRasa.Discovered.FermatMersenneSpectrum.E8_exact_finite_spectrum' depends on axioms: [propext] -/
#guard_msgs in #print axioms E8_exact_finite_spectrum

/-- info: 'TabulaRasa.Discovered.FermatMersenneSpectrum.E14_exact_finite_spectrum' depends on axioms: [propext] -/
#guard_msgs in #print axioms E14_exact_finite_spectrum

/-- info: 'TabulaRasa.Discovered.FermatMersenneSpectrum.E14_categorical' depends on axioms: [propext] -/
#guard_msgs in #print axioms E14_categorical

/-- info: 'TabulaRasa.Discovered.FermatMersenneSpectrum.E24_exact_finite_spectrum' depends on axioms: [propext] -/
#guard_msgs in #print axioms E24_exact_finite_spectrum

/-- info: 'TabulaRasa.Discovered.FermatMersenneSpectrum.E32_exact_finite_spectrum' depends on axioms: [propext] -/
#guard_msgs in #print axioms E32_exact_finite_spectrum

end TabulaRasa.Discovered.FermatMersenneSpectrum

import TabulaRasa.Explorer

/-!
# TabulaRasa Finite-Model & Counterexample Engine (`Models.lean`)

Pure, zero-`sorry`, zero-`unsafe` finite-model finder, essential-arity checker,
symbolic affine evaluator, and unit-propagating backtracking counterexample solver
for binary (`α → α → α`) and ternary (`α → α → α → α`) algebraic theories.

What is implemented here (and verified natively):
1. **Essential-Arity Checking**:
   - `hasAllEssentialArgsBin` / `hasAllEssentialArgsTer` verify genuine dependence on
     every argument coordinate, rejecting projections, constants, unary operations, and
     disguised binary operations from `essentialModels`.
   - **Projection-Aware Implication Refutation**: `findBinCounterexample` / `findTerCounterexample`
     always test ALL supplied finite models of the premise (including projections and unary models!),
     returning both the countermodel and an explicit falsifying variable assignment.
2. **Fast `O(|T|)` Symbolic Affine Linear Filtering**:
   - Evaluates `a*x + b*y + c (mod p)` (`p ∈ {3, 5, 7, 11}`, `c ∈ {0, 1}`) and
     `a*x + b*y + c*z + d (mod p)` (`p ∈ {2, 3, 5, 7}`, `d ∈ {0, 1}`) symbolically by
     linear coefficients without enumerating `p^k` assignments.
3. **Exhaustive Small Catalogs + Non-Abelian / Lattice Algebras**:
   - All 16 order-2 binary magmas + curated non-affine order-3/4/5/6/8 binary magmas
     (`S₃` operations, `D₄` multiplication/division, Knuth's order-4 central groupoid).
   - All 256 order-2 Boolean ternary algebras + `S₃` Mal'cev heap `x*y⁻¹*z`, twisted `x*z⁻¹*y`,
     order-3 lattice median, and order-3 Pixley/discriminator `if x = y then z else x`.
4. **Native Unit-Propagating Backtracking Model & Counterexample Solver**:
   - `findBinModelBacktrack` (orders 3 & 4) and `findTerModelBacktrack` (order 3) search
     arbitrary non-affine Cayley tables with forward constraint propagation.
-/

namespace TabulaRasa.Models

open TabulaRasa

/-- Optional symbolic affine metadata `(p, a, b, c)` for `O(|T|)` binary evaluation. -/
structure BinAffineSpec where
  p : Nat
  a : Nat
  b : Nat
  c : Nat
  deriving Repr, Inhabited

/-- Optional symbolic affine metadata `(p, a, b, c, d)` for `O(|T|)` ternary evaluation. -/
structure TerAffineSpec where
  p : Nat
  a : Nat
  b : Nat
  c : Nat
  d : Nat
  deriving Repr, Inhabited

/-- A finite magma model of order `n` for a binary operation `op : Fin n → Fin n → Fin n`. -/
structure BinModel where
  name          : String
  order         : Nat
  table         : Array Nat  -- flattened `n * n` Cayley table: `table[x * n + y]`
  isProjection  : Bool := false -- true if `x*y = x`, `x*y = y`, or constant
  isEssential   : Bool := true  -- true iff genuinely depends on BOTH arguments
  affine?       : Option BinAffineSpec := none
  deriving Repr, Inhabited

/-- A finite algebra model of order `n` for a ternary operation `t : Fin n → Fin n → Fin n → Fin n`. -/
structure TerModel where
  name         : String
  order        : Nat
  table        : Array Nat  -- flattened `n * n * n`: `table[(x * n + y) * n + z]`
  isProjection : Bool := false
  isEssential  : Bool := true  -- true iff genuinely depends on ALL THREE arguments
  affine?      : Option TerAffineSpec := none
  deriving Repr, Inhabited

/-- Summary of a finite-model spectrum check for an axiom. -/
structure ModelSpectrum where
  totalModels       : Nat -- ALL catalog models satisfying the axiom (including projections/unary)
  nonTrivialModels  : Nat -- models with `order ≥ 2` and `isEssential = true`
  sampleNames       : Array String
  deriving Repr, Inhabited

/-! ### Table Validity, Essential-Arity & Triviality Checks -/

/-- Validate that a flattened binary Cayley table has `n ≥ 1`, exact length `n * n`,
    and every entry closed within `0 .. n - 1`. -/
def isValidBinTable (n : Nat) (tbl : Array Nat) : Bool :=
  n >= 1 && tbl.size == n * n && tbl.all (· < n)

/-- Validate that a flattened ternary Cayley table has `n ≥ 1`, exact length `n * n * n`,
    and every entry closed within `0 .. n - 1`. -/
def isValidTerTable (n : Nat) (tbl : Array Nat) : Bool :=
  n >= 1 && tbl.size == n * n * n && tbl.all (· < n)

/-- True iff `tbl` is left projection (`x`), right projection (`y`), or constant (`c`). -/
def isProjectionBinTable (n : Nat) (tbl : Array Nat) : Bool := Id.run do
  if !isValidBinTable n tbl then return true
  let mut isLeft := true
  let mut isRight := true
  let c0 := tbl[0]!
  let mut isConst := true
  for x in [:n] do
    for y in [:n] do
      let v := tbl[x * n + y]!
      if v != x then isLeft := false
      if v != y then isRight := false
      if v != c0 then isConst := false
  return isLeft || isRight || isConst

/-- True iff binary operation `tbl` genuinely depends on BOTH coordinates (rejects
    projections, constants, AND unary operations like `0x + 2y + 1`). -/
def hasAllEssentialArgsBin (n : Nat) (tbl : Array Nat) : Bool := Id.run do
  if n < 2 || !isValidBinTable n tbl then return false
  let mut dep0 := false
  let mut dep1 := false
  for y in [:n] do
    let v0 := tbl[0 * n + y]!
    for x in [1 : n] do
      if tbl[x * n + y]! != v0 then
        dep0 := true
        break
    if dep0 then break
  for x in [:n] do
    let v0 := tbl[x * n + 0]!
    for y in [1 : n] do
      if tbl[x * n + y]! != v0 then
        dep1 := true
        break
    if dep1 then break
  return dep0 && dep1

/-- True iff ternary table `tbl` is a coordinate projection or constant. -/
def isProjectionTerTable (n : Nat) (tbl : Array Nat) : Bool := Id.run do
  if !isValidTerTable n tbl then return true
  let mut isP0 := true
  let mut isP1 := true
  let mut isP2 := true
  let c0 := tbl[0]!
  let mut isConst := true
  for x in [:n] do
    for y in [:n] do
      for z in [:n] do
        let v := tbl[(x * n + y) * n + z]!
        if v != x then isP0 := false
        if v != y then isP1 := false
        if v != z then isP2 := false
        if v != c0 then isConst := false
  return isP0 || isP1 || isP2 || isConst

/-- True iff ternary operation `tbl` genuinely depends on ALL THREE coordinates (rejects
    projections, constants, unary ops, and disguised binary ops like `1x + 0y + 1z`). -/
def hasAllEssentialArgsTer (n : Nat) (tbl : Array Nat) : Bool := Id.run do
  if n < 2 || !isValidTerTable n tbl then return false
  let mut dep0 := false
  let mut dep1 := false
  let mut dep2 := false
  for y in [:n] do
    for z in [:n] do
      let v0 := tbl[(0 * n + y) * n + z]!
      for x in [1 : n] do
        if tbl[(x * n + y) * n + z]! != v0 then dep0 := true; break
      if dep0 then break
    if dep0 then break
  if !dep0 then return false
  for x in [:n] do
    for z in [:n] do
      let v0 := tbl[(x * n + 0) * n + z]!
      for y in [1 : n] do
        if tbl[(x * n + y) * n + z]! != v0 then dep1 := true; break
      if dep1 then break
    if dep1 then break
  if !dep1 then return false
  for x in [:n] do
    for y in [:n] do
      let v0 := tbl[(x * n + y) * n + 0]!
      for z in [1 : n] do
        if tbl[(x * n + y) * n + z]! != v0 then dep2 := true; break
      if dep2 then break
    if dep2 then break
  return dep2

/-! ### Fast Term Evaluation & Symbolic `O(|T|)` Affine Evaluation -/

partial def evalBin (m : BinModel) (env : Array Nat) : Term → Nat
  | .var i      => env[i]!
  | .skolem _   => 0
  | .app _ args =>
    if args.size == 2 then
      let a := evalBin m env args[0]!
      let b := evalBin m env args[1]!
      m.table[a * m.order + b]!
    else 0

partial def evalTer (m : TerModel) (env : Array Nat) : Term → Nat
  | .var i      => env[i]!
  | .skolem _   => 0
  | .app _ args =>
    if args.size == 3 then
      let a := evalTer m env args[0]!
      let b := evalTer m env args[1]!
      let c := evalTer m env args[2]!
      m.table[(a * m.order + b) * m.order + c]!
    else 0

private partial def evalBinAffinePoly (sp : BinAffineSpec) (numVars : Nat) :
    Term → (Array Nat × Nat)
  | .var i =>
    let coeffs := (Array.replicate numVars 0).set! i (1 % sp.p)
    (coeffs, 0)
  | .skolem _ => (Array.replicate numVars 0, 0)
  | .app _ args =>
    if args.size == 2 then
      let (cL, kL) := evalBinAffinePoly sp numVars args[0]!
      let (cR, kR) := evalBinAffinePoly sp numVars args[1]!
      let coeffs := (Array.range numVars).map fun i => (sp.a * cL[i]! + sp.b * cR[i]!) % sp.p
      let constK := (sp.a * kL + sp.b * kR + sp.c) % sp.p
      (coeffs, constK)
    else (Array.replicate numVars 0, 0)

private partial def evalTerAffinePoly (sp : TerAffineSpec) (numVars : Nat) :
    Term → (Array Nat × Nat)
  | .var i =>
    let coeffs := (Array.replicate numVars 0).set! i (1 % sp.p)
    (coeffs, 0)
  | .skolem _ => (Array.replicate numVars 0, 0)
  | .app _ args =>
    if args.size == 3 then
      let (c0, k0) := evalTerAffinePoly sp numVars args[0]!
      let (c1, k1) := evalTerAffinePoly sp numVars args[1]!
      let (c2, k2) := evalTerAffinePoly sp numVars args[2]!
      let coeffs := (Array.range numVars).map fun i =>
        (sp.a * c0[i]! + sp.b * c1[i]! + sp.c * c2[i]!) % sp.p
      let constK := (sp.a * k0 + sp.b * k1 + sp.c * k2 + sp.d) % sp.p
      (coeffs, constK)
    else (Array.replicate numVars 0, 0)

/-- Find an explicit falsifying variable assignment `env` for `lhs = rhs` in `BinModel m`,
    or `none` if `lhs = rhs` holds identically in `m` (or if `m` has an invalid table). -/
def findBinWitness (m : BinModel) (lhs rhs : Term) (numVars : Nat) : Option (Array Nat) :=
  if !isValidBinTable m.order m.table then none
  else
  -- Fast `O(|T|)` affine pre-check when `m` is affine over `ℤ/p`
  match m.affine? with
  | some sp =>
    let (cL, kL) := evalBinAffinePoly sp numVars lhs
    let (cR, kR) := evalBinAffinePoly sp numVars rhs
    if cL == cR && kL == kR then none
    else if kL != kR then some (Array.replicate numVars 0)
    else Id.run do
      for i in [:numVars] do
        if cL[i]! != cR[i]! then
          return some ((Array.replicate numVars 0).set! i 1)
      return go 0 (Array.replicate numVars 0)
  | none =>
    go 0 (Array.replicate numVars 0)
where
  go (idx : Nat) (env : Array Nat) : Option (Array Nat) :=
    if idx >= numVars then
      if evalBin m env lhs == evalBin m env rhs then none else some env
    else Id.run do
      for v in [:m.order] do
        if let some w := go (idx + 1) (env.set! idx v) then
          return some w
      return none

/-- Check whether `lhs = rhs` holds for ALL assignments in valid `BinModel m`. -/
def binModelSatisfies (m : BinModel) (lhs rhs : Term) (numVars : Nat) : Bool :=
  if !isValidBinTable m.order m.table then false
  else
    match m.affine? with
    | some sp =>
      let (cL, kL) := evalBinAffinePoly sp numVars lhs
      let (cR, kR) := evalBinAffinePoly sp numVars rhs
      cL == cR && kL == kR
    | none => (findBinWitness m lhs rhs numVars).isNone

/-- Find an explicit falsifying variable assignment `env` for `lhs = rhs` in valid `TerModel m`. -/
def findTerWitness (m : TerModel) (lhs rhs : Term) (numVars : Nat) : Option (Array Nat) :=
  if !isValidTerTable m.order m.table then none
  else
  match m.affine? with
  | some sp =>
    let (cL, kL) := evalTerAffinePoly sp numVars lhs
    let (cR, kR) := evalTerAffinePoly sp numVars rhs
    if cL == cR && kL == kR then none
    else if kL != kR then some (Array.replicate numVars 0)
    else Id.run do
      for i in [:numVars] do
        if cL[i]! != cR[i]! then
          return some ((Array.replicate numVars 0).set! i 1)
      return go 0 (Array.replicate numVars 0)
  | none =>
    go 0 (Array.replicate numVars 0)
where
  go (idx : Nat) (env : Array Nat) : Option (Array Nat) :=
    if idx >= numVars then
      if evalTer m env lhs == evalTer m env rhs then none else some env
    else Id.run do
      for v in [:m.order] do
        if let some w := go (idx + 1) (env.set! idx v) then
          return some w
      return none

/-- Check whether `lhs = rhs` holds for ALL assignments in valid `TerModel m`. -/
def terModelSatisfies (m : TerModel) (lhs rhs : Term) (numVars : Nat) : Bool :=
  if !isValidTerTable m.order m.table then false
  else
    match m.affine? with
    | some sp =>
      let (cL, kL) := evalTerAffinePoly sp numVars lhs
      let (cR, kR) := evalTerAffinePoly sp numVars rhs
      cL == cR && kL == kR
    | none => (findTerWitness m lhs rhs numVars).isNone

/-! ### Built-In Binary Model Catalog (Deduplicated by Table) -/

def mkBinFromTable (name : String) (n : Nat) (tbl : Array Nat)
    (affine? : Option BinAffineSpec := none) : BinModel := {
  name
  order := n
  table := tbl
  isProjection := isProjectionBinTable n tbl
  isEssential := hasAllEssentialArgsBin n tbl
  affine?
}

private def mkBinFromFn (name : String) (n : Nat) (f : Nat → Nat → Nat)
    (affine? : Option BinAffineSpec := none) : BinModel := Id.run do
  let mut tbl : Array Nat := Array.mkEmpty (n * n)
  for x in [:n] do
    for y in [:n] do
      tbl := tbl.push (f x y % n)
  return mkBinFromTable name n tbl affine?

/-- S₃ (order 6) multiplication and inversion tables:
    0=e, 1=(12), 2=(13), 3=(23), 4=(123), 5=(132). -/
private def s3MulTable : Array Nat := #[
  0, 1, 2, 3, 4, 5,
  1, 0, 5, 4, 3, 2,
  2, 4, 0, 5, 1, 3,
  3, 5, 4, 0, 2, 1,
  4, 2, 3, 1, 5, 0,
  5, 3, 1, 2, 0, 4
]

private def s3InvTable : Array Nat := #[0, 1, 2, 3, 5, 4]
private def s3Mul (a b : Nat) : Nat := s3MulTable[a * 6 + b]!
private def s3Inv (a : Nat) : Nat := s3InvTable[a]!

/-- Dihedral group `D₄` (order 8): `0..3` rotations `r^k`, `4..7` reflections `s r^k`. -/
private def d4Mul (a b : Nat) : Nat :=
  let sa := a / 4; let ra := a % 4
  let sb := b / 4; let rb := b % 4
  if sb == 0 then
    sa * 4 + (ra + rb) % 4
  else
    ((sa + 1) % 2) * 4 + ((4 - ra) + rb) % 4

private def d4Inv (a : Nat) : Nat :=
  if a < 4 then (4 - a) % 4 else a

/-- Standard deduplicated catalog of binary magma models:
    - All 16 order-2 magmas
    - Fast symbolic affine models `a*x + b*y + c (mod p)` for `p ∈ {3, 5, 7, 11}`, `c ∈ {0, 1}`
    - Curated non-affine order-3/4/5 magmas (including Knuth's `CG4`)
    - Non-abelian `S₃` (order 6) and `D₄` (order 8) derived operations. -/
def standardBinModels : Array BinModel := Id.run do
  let mut ms : Array BinModel := #[]
  let mut seen : Std.HashSet (Nat × Array Nat) := {}
  let add (m : BinModel) (ms : Array BinModel) (seen : Std.HashSet (Nat × Array Nat)) :=
    let k := (m.order, m.table)
    if seen.contains k then (ms, seen)
    else (ms.push m, seen.insert k)
  -- 1. All 16 order-2 magmas
  for bits in [:16] do
    let tbl := #[bits % 2, (bits / 2) % 2, (bits / 4) % 2, (bits / 8) % 2]
    let (ms', s') := add (mkBinFromTable s!"M2_{bits}" 2 tbl) ms seen
    ms := ms'; seen := s'
  -- 2. Symbolic affine models over `ℤ/3`, `ℤ/5`, `ℤ/7`, `ℤ/11`
  for p in #[3, 5, 7, 11] do
    for a in [:p] do
      for b in [:p] do
        for c in [:2] do
          if !(a == 0 && b == 0) then
            let sp : BinAffineSpec := { p, a, b, c }
            let m := mkBinFromFn s!"Aff({p}:{a}x+{b}y+{c})" p
              (fun x y => (a * x + b * y + c) % p) (affine? := some sp)
            let (ms', s') := add m ms seen
            ms := ms'; seen := s'
  -- 3. Curated non-affine order-3, order-4, order-5 magmas
  let curated : Array (String × Nat × Array Nat) := #[
    ("M3_nonaff_A", 3, #[0, 1, 2,  2, 1, 0,  1, 0, 2]),
    ("M3_nonaff_AT", 3, #[0, 2, 1,  1, 1, 0,  2, 0, 2]),
    ("M3_nonaff_B", 3, #[0, 0, 2,  2, 2, 2,  0, 1, 2]),
    ("M3_nonaff_C", 3, #[0, 0, 2,  2, 0, 2,  0, 1, 2]),
    ("M3_nonaff_D", 3, #[0, 1, 2,  1, 0, 2,  2, 1, 0]),
    ("M3_TSQ",      3, #[0, 2, 1,  2, 1, 0,  1, 0, 2]),
    ("M3_rock",     3, #[0, 1, 0,  1, 1, 2,  0, 2, 2]),
    ("M5_nonmed",   5, #[0,1,2,3,4, 1,0,4,2,3, 2,3,0,4,1, 3,4,1,0,2, 4,2,3,1,0])
  ]
  for (nm, ord, tbl) in curated do
    let (ms', s') := add (mkBinFromTable nm ord tbl) ms seen
    ms := ms'; seen := s'
  -- 4. Knuth's order-4 Central Groupoid: `(a,b) * (c,d) = (b,c)`
  let (ms', s') := add (mkBinFromFn "CG4((a,b)*(c,d)=(b,c))" 4 (fun x y => (x % 2) * 2 + (y / 2))) ms seen
  ms := ms'; seen := s'
  -- 5. Non-abelian `S₃` models (order 6)
  for (nm, f) in #[
    ("S3_mul",             s3Mul),
    ("S3_div(xy⁻¹)",       fun x y => s3Mul x (s3Inv y)),
    ("S3_ldiv(x⁻¹y)",      fun x y => s3Mul (s3Inv x) y),
    ("S3_core(xy⁻¹x)",     fun x y => s3Mul (s3Mul x (s3Inv y)) x),
    ("S3_conj(xyx⁻¹)",     fun x y => s3Mul (s3Mul x y) (s3Inv x)),
    ("S3_inv_conj(x⁻¹yx)", fun x y => s3Mul (s3Mul (s3Inv x) y) x)
  ] do
    let (ms', s') := add (mkBinFromFn nm 6 f) ms seen
    ms := ms'; seen := s'
  -- 6. Non-abelian `D₄` models (order 8)
  for (nm, f) in #[
    ("D4_mul",        d4Mul),
    ("D4_div(xy⁻¹)",  fun x y => d4Mul x (d4Inv y)),
    ("D4_conj(xyx⁻¹)", fun x y => d4Mul (d4Mul x y) (d4Inv x))
  ] do
    let (ms', s') := add (mkBinFromFn nm 8 f) ms seen
    ms := ms'; seen := s'
  return ms

/-- Compute the finite-model spectrum of a binary axiom `lhs = rhs`, returning
    `(spectrum, allMatchedModels, essentialModels)`.
    Always pass `allMatchedModels` (including projections!) to refutation checks! -/
def analyzeBinSpectrum (lhs rhs : Term) (numVars : Nat) :
    (ModelSpectrum × Array BinModel × Array BinModel) := Id.run do
  let mut matched : Array BinModel := #[]
  let mut essential : Array BinModel := #[]
  for m in standardBinModels do
    if binModelSatisfies m lhs rhs numVars then
      matched := matched.push m
      if m.isEssential then
        essential := essential.push m
  let samples := (essential.extract 0 (min 4 essential.size)).map (·.name)
  let spec : ModelSpectrum := {
    totalModels      := matched.size
    nonTrivialModels := essential.size
    sampleNames      := samples
  }
  return (spec, matched, essential)

/-- Check if a candidate binary equation `lhs = rhs` holds in ALL given models. -/
def holdsInAllBinModels (models : Array BinModel) (lhs rhs : Term) (numVars : Nat) : Bool :=
  models.all fun m => binModelSatisfies m lhs rhs numVars

/-- Find a counterexample model AND explicit falsifying assignment in `models` refuting `lhs = rhs`. -/
def findBinCounterexample (models : Array BinModel) (lhs rhs : Term) (numVars : Nat) :
    Option (BinModel × Array Nat) := Id.run do
  for m in models do
    if let some w := findBinWitness m lhs rhs numVars then
      return some (m, w)
  return none

/-! ### Built-In Ternary Model Catalog (All 256 Boolean + Affine + Non-Abelian / Lattice) -/

def mkTerFromTable (name : String) (n : Nat) (tbl : Array Nat)
    (affine? : Option TerAffineSpec := none) : TerModel := {
  name
  order := n
  table := tbl
  isProjection := isProjectionTerTable n tbl
  isEssential := hasAllEssentialArgsTer n tbl
  affine?
}

private def mkTerFromFn (name : String) (n : Nat) (f : Nat → Nat → Nat → Nat)
    (affine? : Option TerAffineSpec := none) : TerModel := Id.run do
  let mut tbl : Array Nat := Array.mkEmpty (n * n * n)
  for x in [:n] do
    for y in [:n] do
      for z in [:n] do
        tbl := tbl.push (f x y z % n)
  return mkTerFromTable name n tbl affine?

/-- Standard deduplicated catalog of ternary algebra models:
    - ALL 256 order-2 Boolean ternary algebras (including `Maj2` and `Min2`)
    - Symbolic affine ternary `a*x + b*y + c*z + d (mod p)` for `p ∈ {3, 5, 7}`, `d ∈ {0, 1}`
    - Order-3 lattice median and order-3 Pixley/discriminator `if x = y then z else x`
    - Non-abelian `S₃` Mal'cev heap `x * y⁻¹ * z` and twisted `x * z⁻¹ * y`. -/
def standardTerModels : Array TerModel := Id.run do
  let mut ms : Array TerModel := #[]
  let mut seen : Std.HashSet (Nat × Array Nat) := {}
  let add (m : TerModel) (ms : Array TerModel) (seen : Std.HashSet (Nat × Array Nat)) :=
    let k := (m.order, m.table)
    if seen.contains k then (ms, seen)
    else (ms.push m, seen.insert k)
  -- Put flagship named Boolean models first so samples are human-readable
  let (ms1, s1) := add (mkTerFromFn "Maj2" 2 (fun x y z => if x + y + z >= 2 then 1 else 0)) ms seen
  ms := ms1; seen := s1
  let (ms2, s2) := add (mkTerFromFn "Min2(x+y+z)" 2 (fun x y z => (x + y + z) % 2)
    (affine? := some { p := 2, a := 1, b := 1, c := 1, d := 0 })) ms seen
  ms := ms2; seen := s2
  -- 1. ALL 256 order-2 Boolean ternary algebras (exhaustive!)
  for bits in [:256] do
    let tbl := (Array.range 8).map fun idx => (bits >>> idx) % 2
    let (ms', s') := add (mkTerFromTable s!"B3_{bits}" 2 tbl) ms seen
    ms := ms'; seen := s'
  -- 2. Non-abelian `S₃` Mal'cev heap & twisted ternary (put early for clean sample names!)
  let (ms3, s3) := add (mkTerFromFn "S3_heap(xy⁻¹z)" 6 (fun x y z => s3Mul (s3Mul x (s3Inv y)) z)) ms seen
  ms := ms3; seen := s3
  let (ms4, s4) := add (mkTerFromFn "S3_twist(xz⁻¹y)" 6 (fun x y z => s3Mul (s3Mul x (s3Inv z)) y)) ms seen
  ms := ms4; seen := s4
  -- 3. Order-3 Median and Order-3 Pixley/Discriminator
  let median3 (x y z : Nat) : Nat :=
    if (x <= y && y <= z) || (z <= y && y <= x) then y
    else if (y <= x && x <= z) || (z <= x && x <= y) then x
    else z
  let (ms5, s5) := add (mkTerFromFn "Median3" 3 median3) ms seen
  ms := ms5; seen := s5
  let (ms6, s6) := add (mkTerFromFn "Pixley3(disc)" 3 (fun x y z => if x == y then z else x)) ms seen
  ms := ms6; seen := s6
  let (ms7, s7) := add (mkTerFromFn "Minority3_disc" 3 (fun x y z => if y == z then x else if x == y then z else y)) ms seen
  ms := ms7; seen := s7
  -- 4. Symbolic affine ternary over `ℤ/3` (all `a,b,c`, `d ∈ {0,1}`) and selected `ℤ/5`, `ℤ/7`
  for a in [:3] do
    for b in [:3] do
      for c in [:3] do
        for d in [:2] do
          if !(a == 0 && b == 0 && c == 0) then
            let sp : TerAffineSpec := { p := 3, a, b, c, d }
            let m := mkTerFromFn s!"TerAff(3:{a}x+{b}y+{c}z+{d})" 3
              (fun x y z => (a * x + b * y + c * z + d) % 3) (affine? := some sp)
            let (ms', s') := add m ms seen
            ms := ms'; seen := s'
  for (p, a, b, c, d) in #[
    (5, 1, 4, 1, 0), (5, 1, 4, 1, 1), (5, 1, 1, 4, 0), (5, 4, 1, 1, 0),
    (5, 2, 2, 2, 0), (5, 1, 2, 3, 0), (5, 2, 1, 3, 0), (5, 3, 3, 3, 1),
    (7, 1, 6, 1, 0), (7, 1, 6, 1, 1), (7, 2, 4, 2, 0), (7, 3, 5, 6, 0)
  ] do
    let sp : TerAffineSpec := { p, a, b, c, d }
    let m := mkTerFromFn s!"TerAff({p}:{a}x+{b}y+{c}z+{d})" p
      (fun x y z => (a * x + b * y + c * z + d) % p) (affine? := some sp)
    let (ms', s') := add m ms seen
    ms := ms'; seen := s'
  return ms

/-- Compute the finite-model spectrum of a ternary axiom `lhs = rhs`, returning
    `(spectrum, allMatchedModels, essentialModels)`. -/
def analyzeTerSpectrum (lhs rhs : Term) (numVars : Nat) :
    (ModelSpectrum × Array TerModel × Array TerModel) := Id.run do
  let mut matched : Array TerModel := #[]
  let mut essential : Array TerModel := #[]
  for m in standardTerModels do
    if terModelSatisfies m lhs rhs numVars then
      matched := matched.push m
      if m.isEssential then
        essential := essential.push m
  let samples := (essential.extract 0 (min 4 essential.size)).map (·.name)
  let spec : ModelSpectrum := {
    totalModels      := matched.size
    nonTrivialModels := essential.size
    sampleNames      := samples
  }
  return (spec, matched, essential)

def findTerCounterexample (models : Array TerModel) (lhs rhs : Term) (numVars : Nat) :
    Option (TerModel × Array Nat) := Id.run do
  for m in models do
    if let some w := findTerWitness m lhs rhs numVars then
      return some (m, w)
  return none

/-! ### Native Unit-Propagating Backtracking Finite-Model Solver (Orders 3 & 4) -/

/-- Honest three-valued outcome from bounded backtracking finite-model search:
    distinguishes an explicit witness (`.found`), complete exhaustion of the order-`n`
    search space (`.exhausted`), and unsupported input or node-budget truncation
    (`.limitExceeded`). -/
inductive BacktrackResult (α : Type) where
  | found (model : α) (witness? : Option (Array Nat))
  | exhausted
  | limitExceeded (reason : String)
  deriving Repr, Inhabited

def BacktrackResult.isFound {α : Type} : BacktrackResult α → Bool
  | .found _ _ => true
  | _          => false

private def allAssignments (order numVars : Nat) : Array (Array Nat) := Id.run do
  let mut out : Array (Array Nat) := #[#[]]
  for _ in [:numVars] do
    let mut next : Array (Array Nat) := Array.mkEmpty (out.size * order)
    for row in out do
      for v in [:order] do
        next := next.push (row.push v)
    out := next
  return out

private partial def partialEvalBin (order : Nat) (tbl : Array (Option Nat)) (env : Array Nat) :
    Term → Option Nat
  | .var i => some env[i]!
  | .skolem _ => none
  | .app _ args =>
    if args.size == 2 then do
      let a ← partialEvalBin order tbl env args[0]!
      let b ← partialEvalBin order tbl env args[1]!
      tbl[a * order + b]!
    else none

private def propagateBin (order : Nat) (axEnvs : Array (Term × Term × Array (Array Nat)))
    (refEnvs? : Option (Term × Term × Array (Array Nat)))
    (initTbl : Array (Option Nat)) : Option (Array (Option Nat)) := Id.run do
  let mut tbl := initTbl
  let mut changed := true
  while changed do
    changed := false
    for (lhs, rhs, envs) in axEnvs do
      for env in envs do
        let vL? := partialEvalBin order tbl env lhs
        let vR? := partialEvalBin order tbl env rhs
        match vL?, vR? with
        | some vL, some vR =>
          if vL != vR then return none
        | some val, none =>
          match rhs with
          | .app _ args =>
            if args.size == 2 then
              if let (some a, some b) := (partialEvalBin order tbl env args[0]!, partialEvalBin order tbl env args[1]!) then
                let idx := a * order + b
                match tbl[idx]! with
                | none =>
                  tbl := tbl.set! idx (some val)
                  changed := true
                | some prev =>
                  if prev != val then return none
          | _ => pure ()
        | none, some val =>
          match lhs with
          | .app _ args =>
            if args.size == 2 then
              if let (some a, some b) := (partialEvalBin order tbl env args[0]!, partialEvalBin order tbl env args[1]!) then
                let idx := a * order + b
                match tbl[idx]! with
                | none =>
                  tbl := tbl.set! idx (some val)
                  changed := true
                | some prev =>
                  if prev != val then return none
          | _ => pure ()
        | none, none => pure ()
    if let some (rL, rR, rEnvs) := refEnvs? then
      let mut allKnownEqual := true
      for env in rEnvs do
        match partialEvalBin order tbl env rL, partialEvalBin order tbl env rR with
        | some a, some b =>
          if a != b then
            allKnownEqual := false
            break
        | _, _ =>
          allKnownEqual := false
          break
      if allKnownEqual then return none
  return some tbl

/-- Native unit-propagating backtracking binary magma finder for order `order` (e.g. 3 or 4).
    Can search for either a general/essential model of `axioms`, or a counterexample model
    satisfying `axioms` while refuting `refute?`. Returns `BacktrackResult` so callers
    never conflate search exhaustion with node-budget or input-arity limits. -/
def findBinModelBacktrack (order : Nat) (axioms : Array (Term × Term × Nat))
    (refute? : Option (Term × Term × Nat) := none)
    (requireEssential : Bool := false) (maxNodes : Nat := 120000) :
    BacktrackResult BinModel := Id.run do
  if order < 2 || order > 5 then return .limitExceeded s!"unsupported order {order}"
  -- Guard against combinatorial explosion on high variable counts
  for (_, _, nv) in axioms do
    if nv > 4 then return .limitExceeded s!"axiom variable count {nv} > 4"
  if let some (_, _, rnv) := refute? then
    if rnv > 4 then return .limitExceeded s!"refutation variable count {rnv} > 4"
  let axEnvs := axioms.map fun (l, r, nv) => (l, r, allAssignments order nv)
  let refEnvs? := refute?.map fun (l, r, nv) => (l, r, allAssignments order nv)
  let initTbl : Array (Option Nat) := Array.replicate (order * order) none
  let some startTbl := propagateBin order axEnvs refEnvs? initTbl | return .exhausted
  let mut stack : Array (Array (Option Nat)) := #[startTbl]
  let mut visited : Nat := 0
  while !stack.isEmpty && visited < maxNodes do
    let cur := stack.back!
    stack := stack.pop
    visited := visited + 1
    -- Pick first unassigned cell
    let mut pick? : Option Nat := none
    for i in [:cur.size] do
      if cur[i]!.isNone then
        pick? := some i
        break
    match pick? with
    | none =>
      let tbl := cur.map (·.getD 0)
      let m := mkBinFromTable s!"BT_Bin_{order}" order tbl
      if requireEssential && !m.isEssential then continue
      let axOk := axioms.all fun (l, r, nv) => binModelSatisfies m l r nv
      if !axOk then continue
      match refute? with
      | none => return .found m none
      | some (rL, rR, rNv) =>
        if let some w := findBinWitness m rL rR rNv then
          return .found m (some w)
    | some idx =>
      -- Isomorphism symmetry breaking on cell `(0, 0)`: up to relabeling, `0*0 ∈ {0, 1}`!
      let maxVal := if idx == 0 then min order 2 else order
      for rev in [:maxVal] do
        let v := maxVal - 1 - rev
        let next0 := cur.set! idx (some v)
        if let some propTbl := propagateBin order axEnvs refEnvs? next0 then
          stack := stack.push propTbl
  if stack.isEmpty then return .exhausted
  else return .limitExceeded s!"maxNodes={maxNodes} reached"

private partial def partialEvalTer (order : Nat) (tbl : Array (Option Nat)) (env : Array Nat) :
    Term → Option Nat
  | .var i => some env[i]!
  | .skolem _ => none
  | .app _ args =>
    if args.size == 3 then do
      let a ← partialEvalTer order tbl env args[0]!
      let b ← partialEvalTer order tbl env args[1]!
      let c ← partialEvalTer order tbl env args[2]!
      tbl[(a * order + b) * order + c]!
    else none

private def propagateTer (order : Nat) (axEnvs : Array (Term × Term × Array (Array Nat)))
    (refEnvs? : Option (Term × Term × Array (Array Nat)))
    (initTbl : Array (Option Nat)) : Option (Array (Option Nat)) := Id.run do
  let mut tbl := initTbl
  let mut changed := true
  while changed do
    changed := false
    for (lhs, rhs, envs) in axEnvs do
      for env in envs do
        let vL? := partialEvalTer order tbl env lhs
        let vR? := partialEvalTer order tbl env rhs
        match vL?, vR? with
        | some vL, some vR =>
          if vL != vR then return none
        | some val, none =>
          match rhs with
          | .app _ args =>
            if args.size == 3 then
              if let (some a, some b, some c) :=
                (partialEvalTer order tbl env args[0]!, partialEvalTer order tbl env args[1]!, partialEvalTer order tbl env args[2]!) then
                let idx := (a * order + b) * order + c
                match tbl[idx]! with
                | none =>
                  tbl := tbl.set! idx (some val)
                  changed := true
                | some prev =>
                  if prev != val then return none
          | _ => pure ()
        | none, some val =>
          match lhs with
          | .app _ args =>
            if args.size == 3 then
              if let (some a, some b, some c) :=
                (partialEvalTer order tbl env args[0]!, partialEvalTer order tbl env args[1]!, partialEvalTer order tbl env args[2]!) then
                let idx := (a * order + b) * order + c
                match tbl[idx]! with
                | none =>
                  tbl := tbl.set! idx (some val)
                  changed := true
                | some prev =>
                  if prev != val then return none
          | _ => pure ()
        | none, none => pure ()
    if let some (rL, rR, rEnvs) := refEnvs? then
      let mut allKnownEqual := true
      for env in rEnvs do
        match partialEvalTer order tbl env rL, partialEvalTer order tbl env rR with
        | some a, some b =>
          if a != b then allKnownEqual := false; break
        | _, _ => allKnownEqual := false; break
      if allKnownEqual then return none
  return some tbl

/-- Native unit-propagating backtracking ternary algebra finder for order `order` (e.g. 3). -/
def findTerModelBacktrack (order : Nat) (axioms : Array (Term × Term × Nat))
    (refute? : Option (Term × Term × Nat) := none)
    (requireEssential : Bool := false) (maxNodes : Nat := 80000) :
    BacktrackResult TerModel := Id.run do
  if order < 2 || order > 3 then return .limitExceeded s!"unsupported ternary order {order}"
  for (_, _, nv) in axioms do
    if nv > 3 then return .limitExceeded s!"axiom variable count {nv} > 3"
  if let some (_, _, rnv) := refute? then
    if rnv > 3 then return .limitExceeded s!"refutation variable count {rnv} > 3"
  let axEnvs := axioms.map fun (l, r, nv) => (l, r, allAssignments order nv)
  let refEnvs? := refute?.map fun (l, r, nv) => (l, r, allAssignments order nv)
  let initTbl : Array (Option Nat) := Array.replicate (order * order * order) none
  let some startTbl := propagateTer order axEnvs refEnvs? initTbl | return .exhausted
  let mut stack : Array (Array (Option Nat)) := #[startTbl]
  let mut visited : Nat := 0
  while !stack.isEmpty && visited < maxNodes do
    let cur := stack.back!
    stack := stack.pop
    visited := visited + 1
    let mut pick? : Option Nat := none
    for i in [:cur.size] do
      if cur[i]!.isNone then
        pick? := some i
        break
    match pick? with
    | none =>
      let tbl := cur.map (·.getD 0)
      let m := mkTerFromTable s!"BT_Ter_{order}" order tbl
      if requireEssential && !m.isEssential then continue
      let axOk := axioms.all fun (l, r, nv) => terModelSatisfies m l r nv
      if !axOk then continue
      match refute? with
      | none => return .found m none
      | some (rL, rR, rNv) =>
        if let some w := findTerWitness m rL rR rNv then
          return .found m (some w)
    | some idx =>
      let maxVal := if idx == 0 then min order 2 else order
      for rev in [:maxVal] do
        let v := maxVal - 1 - rev
        let next0 := cur.set! idx (some v)
        if let some propTbl := propagateTer order axEnvs refEnvs? next0 then
          stack := stack.push propTbl
  if stack.isEmpty then return .exhausted
  else return .limitExceeded s!"maxNodes={maxNodes} reached"

/-- Format a witness assignment array like `(x=0, y=1, z=2)`. -/
def formatWitness (w : Array Nat) : String :=
  let pairs := (List.range w.size).map fun i => s!"{(varBinderName i).toString}={w[i]!}"
  "(" ++ ", ".intercalate pairs ++ ")"

end TabulaRasa.Models

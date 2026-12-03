import Lean
import TabulaRasa.Explorer
import TabulaRasa.Models
import TabulaRasa.Sat

/-!
# TabulaRasa v3 Frontier Explorer (`Atlas.lean`)

Evidence-backed, symmetry-quotiented frontier discovery engine across binary magmas,
ternary algebras, and base-variety specializations:

- **Symmetry Quotienting**:
  - Binary laws quotiented modulo alpha-renaming, side-swap, and opposite-magma mirror ($\mathbb{Z}_2$).
  - Ternary laws quotiented modulo alpha-renaming, side-swap, and all 6 argument permutations ($S_3$).
- **Full-Scale Frontier Generators**:
  - Exact order-4 and order-5 binary magma enumerators (tens of thousands of distinct non-mirror
    order-5 laws beyond ETP's settled $\le 4$-op universe).
  - 100% exhaustive 2-op ternary enumerator (covering ALL finite-vs-infinite, collapse,
    arity-reducing, and non-trivial 2-op ternary algebras) + 3-op ternary single-axiom enumerator
    targeting Mal'cev, non-abelian heaps, Pixley, median, and minority varieties.
- **Strictly Evidence-Backed Verdicts**:
  - Positive proofs require `chainEndpointsValid` + `isDefEq` expected-type kernel verification.
  - Refutations require an explicit finite model (including projections!) + falsifying witness.
  - Free-algebra disproof (`CONVERGED_UNPROVABLE`) requires `certifiedConfluent = true` AND
    `decideFromCompletion == .notJoined`. Everything else is honestly labeled `BOUNDED` / `UNKNOWN`.
- **Multi-Core Parallelism & JSONL Checkpointing**:
  - Shards sweeps across `IO.asTask` worker pools and streams per-law JSONL records to disk.
-/

namespace TabulaRasa.Atlas

open Lean Meta TabulaRasa TabulaRasa.Models TabulaRasa.Sat

/-! ### Symmetry Quotienting ($\mathbb{Z}_2$ Mirror for Binary, $S_3$ Permutations for Ternary) -/

/-- Opposite-magma mirror of a binary term: swaps `(a, b) ↦ (b, a)` at every binary node. -/
partial def mirrorBinTerm : Term → Term
  | .var i    => .var i
  | .skolem i => .skolem i
  | .app f args =>
    if args.size == 2 then
      .app f #[mirrorBinTerm args[1]!, mirrorBinTerm args[0]!]
    else
      .app f (args.map mirrorBinTerm)

/-- Canonicalize a binary equation modulo alpha-renaming, side-swap, AND left-right mirror ($\mathbb{Z}_2$). -/
def canonicalizeBinModMirror (lhs rhs : Term) : CanonEq :=
  let c1 := (canonicalizeEq lhs rhs).1
  let c2 := (canonicalizeEq (mirrorBinTerm lhs) (mirrorBinTerm rhs)).1
  if CanonEq.cmp c2 c1 == .lt then c2 else c1

private def s3Perms : Array (Nat × Nat × Nat) := #[
  (0, 1, 2), (0, 2, 1), (1, 0, 2), (1, 2, 0), (2, 0, 1), (2, 1, 0)
]

/-- Apply an $S_3$ argument permutation `(p0, p1, p2)` at every ternary node. -/
partial def permuteTerTerm (p : Nat × Nat × Nat) : Term → Term
  | .var i    => .var i
  | .skolem i => .skolem i
  | .app f args =>
    if args.size == 3 then
      .app f #[
        permuteTerTerm p args[p.1]!,
        permuteTerTerm p args[p.2.1]!,
        permuteTerTerm p args[p.2.2]!
      ]
    else
      .app f (args.map (permuteTerTerm p))

/-- Canonicalize a ternary equation modulo alpha-renaming, side-swap, AND all 6 $S_3$ argument permutations. -/
def canonicalizeTerModS3 (lhs rhs : Term) : CanonEq := Id.run do
  let mut best := (canonicalizeEq lhs rhs).1
  for p in s3Perms do
    let cand := (canonicalizeEq (permuteTerTerm p lhs) (permuteTerTerm p rhs)).1
    if CanonEq.cmp cand best == .lt then
      best := cand
  return best

/-! ### Fast Incremental Alpha-Canonical Term & Equation Generators -/

/-- Generate all binary tree shapes with exact operator count `ops` (using `.var 0` placeholder leaves). -/
private partial def genBinShapes (opName : Name) : Nat → Array Term
  | 0 => #[.var 0]
  | k + 1 => Id.run do
    let mut out : Array Term := #[]
    for lOps in [:k + 1] do
      let rOps := k - lOps
      for l in genBinShapes opName lOps do
        for r in genBinShapes opName rOps do
          out := out.push (.app opName #[l, r])
    return out

/-- Count leaves of a term shape. -/
private partial def leafCount : Term → Nat
  | .var _      => 1
  | .skolem _   => 1
  | .app _ args => args.foldl (fun acc a => acc + leafCount a) 0

/-- Fill leaves of a shape in left-to-right order from `vals` starting at `pos`. -/
private partial def fillLeavesAux (vals : Array Nat) (pos : Nat) : Term → (Term × Nat)
  | .var _    => (.var vals[pos]!, pos + 1)
  | .skolem i => (.skolem i, pos)
  | .app f args => Id.run do
    let mut p := pos
    let mut out : Array Term := Array.mkEmpty args.size
    for a in args do
      let (a', p') := fillLeavesAux vals p a
      out := out.push a'
      p := p'
    return (.app f out, p)

/-- Generate all restricted growth strings (set partitions / canonical variable assignments)
    of length `len` using at most `maxVars` distinct variables. -/
private partial def genRgs (len maxVars : Nat) : Array (Array Nat) :=
  go 0 0 (Array.mkEmpty len)
where
  go (idx nextVar : Nat) (cur : Array Nat) : Array (Array Nat) :=
    if idx >= len then #[cur]
    else Id.run do
      let mut out : Array (Array Nat) := #[]
      let limit := min (nextVar + 1) maxVars
      for v in [:limit] do
        let nv := if v == nextVar then nextVar + 1 else nextVar
        out := out ++ go (idx + 1) nv (cur.push v)
      return out

/-- Generate mirror-quotiented binary magma equations of exact operator count `ops` (e.g. `4` or `5`)
    and at most `maxVars` variables, slicing `[offset, offset + limit)`.
    For `ops = 5, maxVars = 3`, this yields tens of thousands of distinct order-5 laws beyond ETP! -/
def generateBinaryOrderAxioms (opName : Name) (ops : Nat := 5) (maxVars : Nat := 3)
    (limit : Nat := 1000) (offset : Nat := 0) : Array CanonEq := Id.run do
  let mut seen : Std.HashSet CanonEq := {}
  let mut out : Array CanonEq := #[]
  let mut skipped : Nat := 0
  let totalLeaves := ops + 2
  let rgsList := genRgs totalLeaves maxVars
  for lOps in [:ops / 2 + 1] do
    let rOps := ops - lOps
    let lShapes := genBinShapes opName lOps
    let rShapes := genBinShapes opName rOps
    for lSh in lShapes do
      let lLeaves := leafCount lSh
      for rSh in rShapes do
        for vals in rgsList do
          if out.size >= limit then return out
          let (lhs, _) := fillLeavesAux vals 0 lSh
          let (rhs, _) := fillLeavesAux vals lLeaves rSh
          if lhs == rhs then continue
          -- Require at least 2 distinct variables for interesting magma varieties
          let nVars := (vals.foldl (fun m v => max m v) 0) + 1
          if nVars < 2 then continue
          -- Exclude degenerate `x = T` where `x` does not occur in `T` (pure constant collapse)
          -- unless specifically scanning collapse; keep all non-trivial equations!
          let canon := canonicalizeBinModMirror lhs rhs
          if !seen.contains canon then
            seen := seen.insert canon
            if skipped < offset then
              skipped := skipped + 1
            else
              out := out.push canon
  return out

/-- Exhaustively generate ALL $S_3$-quotiented 2-op ternary single-axiom equations
    (both `t (t a b c) d e = r` and `t a b c = t d e f`, over ALL possible variable counts `1..6`).
    Because the 6-leaf Bell number is `203`, this covers **100% of all 2-op ternary laws**! -/
def generateExhaustiveTernary2Op (opName : Name) (includeBalanced : Bool := true) :
    Array CanonEq := Id.run do
  let mut seen : Std.HashSet CanonEq := {}
  let mut out : Array CanonEq := #[]
  let t (a b c : Term) := Term.app opName #[a, b, c]
  let rgs6 := genRgs 6 6
  -- 1. All `t (t a b c) d e = r` (up to S₃, inner-at-0 covers inner-at-1 and inner-at-2!)
  for vals in rgs6 do
    let lhs := t (t (.var vals[0]!) (.var vals[1]!) (.var vals[2]!)) (.var vals[3]!) (.var vals[4]!)
    let rhs := .var vals[5]!
    let canon := canonicalizeTerModS3 lhs rhs
    if !seen.contains canon then
      seen := seen.insert canon
      out := out.push canon
  -- 2. All balanced `t a b c = t d e f`
  if includeBalanced then
    for vals in rgs6 do
      let lhs := t (.var vals[0]!) (.var vals[1]!) (.var vals[2]!)
      let rhs := t (.var vals[3]!) (.var vals[4]!) (.var vals[5]!)
      if lhs == rhs then continue
      let canon := canonicalizeTerModS3 lhs rhs
      if !seen.contains canon then
        seen := seen.insert canon
        out := out.push canon
  return out

/-- Generate $S_3$-quotiented 3-op ternary single-axiom candidates over `≤ maxVars` variables,
    covering ALL 3-op tree shapes:
    - Shape A: `t (t (t a b c) d e) f g = r` (depth-3 nested, 8 leaves)
    - Shape B: `t (t a b c) (t d e f) g = r` (branched 3-op = var, 8 leaves)
    - Shape C: `t (t a b c) d e = t f g h` (2-op = 1-op balanced, 8 leaves)
    These are the exact spaces containing single axioms for Mal'cev, heaps, Pixley, median, and minority! -/
def generateTernary3OpAxioms (opName : Name) (maxVars : Nat := 3)
    (limit : Nat := 3000) (offset : Nat := 0) : Array CanonEq := Id.run do
  let mut seen : Std.HashSet CanonEq := {}
  let mut out : Array CanonEq := #[]
  let mut skipped : Nat := 0
  let t (a b c : Term) := Term.app opName #[a, b, c]
  let rgs8 := genRgs 8 maxVars
  let addCand (lhs rhs : Term) (seen : Std.HashSet CanonEq) (out : Array CanonEq) (skipped : Nat) :
      (Std.HashSet CanonEq × Array CanonEq × Nat) :=
    if lhs == rhs then (seen, out, skipped)
    else
      let canon := canonicalizeTerModS3 lhs rhs
      if seen.contains canon then (seen, out, skipped)
      else
        let seen' := seen.insert canon
        if skipped < offset then (seen', out, skipped + 1)
        else (seen', out.push canon, skipped)
  -- Shape B first (branched `t (t a b c) (t d e f) g = r`, prime Mal'cev/heap/median territory!)
  for vals in rgs8 do
    if out.size >= limit then return out
    let nVars := (vals.foldl max 0) + 1
    if nVars < 2 then continue
    let lhs := t (t (.var vals[0]!) (.var vals[1]!) (.var vals[2]!))
                 (t (.var vals[3]!) (.var vals[4]!) (.var vals[5]!))
                 (.var vals[6]!)
    let rhs := .var vals[7]!
    let (s', o', sk') := addCand lhs rhs seen out skipped
    seen := s'; out := o'; skipped := sk'
  -- Shape A1 (`t (t (t a b c) d e) f g = r`) AND Shape A2 (`t (t d (t a b c) e) f g = r` — distinct under S₃!)
  for vals in rgs8 do
    if out.size >= limit then return out
    let nVars := (vals.foldl max 0) + 1
    if nVars < 2 then continue
    let inner := t (.var vals[0]!) (.var vals[1]!) (.var vals[2]!)
    let lhs1 := t (t inner (.var vals[3]!) (.var vals[4]!)) (.var vals[5]!) (.var vals[6]!)
    let lhs2 := t (t (.var vals[3]!) inner (.var vals[4]!)) (.var vals[5]!) (.var vals[6]!)
    let rhs := .var vals[7]!
    let (s1, o1, sk1) := addCand lhs1 rhs seen out skipped
    seen := s1; out := o1; skipped := sk1
    if out.size >= limit then return out
    let (s2, o2, sk2) := addCand lhs2 rhs seen out skipped
    seen := s2; out := o2; skipped := sk2
  -- Shape C (`t (t a b c) d e = t f g h`)
  for vals in rgs8 do
    if out.size >= limit then return out
    let nVars := (vals.foldl max 0) + 1
    if nVars < 2 then continue
    let lhs := t (t (.var vals[0]!) (.var vals[1]!) (.var vals[2]!)) (.var vals[3]!) (.var vals[4]!)
    let rhs := t (.var vals[5]!) (.var vals[6]!) (.var vals[7]!)
    let (s', o', sk') := addCand lhs rhs seen out skipped
    seen := s'; out := o'; skipped := sk'
  return out

/-- Build an in-memory `SandboxSig` for a single binary or ternary axiom. -/
def mkSingleOpSig (opName : Name) (arity : Nat) (axName : Name) (eq : CanonEq) : SandboxSig := {
  carrier := `α
  ops := #[(opName, arity)]
  baseAxioms := #[{
    name := axName
    numBinders := eq.numVars
    lhs := eq.lhs
    rhs := eq.rhs
  }]
  unaryZero? := none
  const0? := none
}

/-! ### Landmark Probes & Evidence-Backed Classification -/

/-- Standard binary probe conjectures for landmark recognition and implication auditing. -/
def binProbeLaws (opName : Name) : Array (String × CanonEq) :=
  let v0 := Term.var 0
  let v1 := Term.var 1
  let v2 := Term.var 2
  let v3 := Term.var 3
  let op (a b : Term) := Term.app opName #[a, b]
  let mk (tag : String) (l r : Term) := (tag, (canonicalizeEq l r).1)
  #[
    mk "SINGLETON_COLLAPSE"    v0 v1,
    mk "HIDDEN_CONSTANT"       (op v0 v0) (op v1 v1),
    mk "HIDDEN_IDEMPOTENT_ALL" (op v0 v0) v0,
    mk "HIDDEN_COMMUTATIVE"    (op v0 v1) (op v1 v0),
    mk "HIDDEN_INVOLUTIVE"     (op v0 (op v0 v1)) v1,
    mk "HIDDEN_RIGHT_INVOL"    (op (op v0 v1) v1) v0,
    mk "HIDDEN_FLEXIBLE"       (op (op v0 v1) v0) (op v0 (op v1 v0)),
    mk "HIDDEN_ASSOCIATIVE"    (op (op v0 v1) v2) (op v0 (op v1 v2)),
    mk "HIDDEN_LEFT_DISTRIB"   (op v0 (op v1 v2)) (op (op v0 v1) (op v0 v2)),
    mk "HIDDEN_MEDIAL"         (op (op v0 v1) (op v2 v3)) (op (op v0 v2) (op v1 v3)),
    mk "HIDDEN_LEFT_SQUARE"    (op (op v0 v0) v1) (op v0 v1),
    mk "ORBIT_STAB_3"          (op v0 (op v0 (op v0 v0))) (op v0 (op v0 v0)),
    mk "POWER_ASSOC_3"         (op (op v0 v0) v0) (op v0 (op v0 v0)),
    mk "IDEMPOTENT_SQUARE"     (op (op v0 v0) (op v0 v0)) (op v0 v0)
  ]

/-- Landmark ternary universal-algebra probe laws (individual & composite packages!). -/
def terProbeLaws (opName : Name) : Array (String × CanonEq) :=
  let v0 := Term.var 0
  let v1 := Term.var 1
  let v2 := Term.var 2
  let v3 := Term.var 3
  let v4 := Term.var 4
  let t (a b c : Term) := Term.app opName #[a, b, c]
  let mk (tag : String) (l r : Term) := (tag, (canonicalizeEq l r).1)
  #[
    mk "SINGLETON_COLLAPSE" v0 v1,
    mk "MALCEV_LEFT"        (t v0 v1 v1) v0,
    mk "MALCEV_RIGHT"       (t v0 v0 v1) v1,
    mk "MINORITY_MID"       (t v0 v1 v0) v1,
    mk "PIXLEY_MID"         (t v0 v1 v0) v0,
    mk "MAJORITY_1"         (t v0 v0 v1) v0,
    mk "MAJORITY_2"         (t v0 v1 v0) v0,
    mk "MAJORITY_3"         (t v1 v0 v0) v0,
    mk "PARA_ASSOC"         (t (t v0 v1 v2) v3 v4) (t v0 v1 (t v2 v3 v4)),
    mk "TERNARY_IDEM"       (t v0 v0 v0) v0,
    mk "TERNARY_SYMM_OUT"   (t v0 v1 v2) (t v2 v1 v0),
    mk "TERNARY_CONST"      (t v0 v0 v0) (t v1 v1 v1),
    mk "ARITY_DROP_0"       (t v0 v1 v2) (t v3 v1 v2),
    mk "ARITY_DROP_1"       (t v0 v1 v2) (t v0 v3 v2),
    mk "ARITY_DROP_2"       (t v0 v1 v2) (t v0 v1 v3)
  ]

/-- A classified discovery from the Magma Atlas or Ternary Hunter. -/
structure FrontierDiscovery where
  tag                : String
  opName             : Name
  opArity            : Nat
  axName             : Name
  axiomEq            : CanonEq
  thmCanon           : CanonEq
  thmChain           : ProofChain
  needsDummy         : Bool
  certifiedConfluent : Bool
  activeRules        : Nat
  spectrum           : ModelSpectrum
  certifiedSeps      : Array String := #[] -- ONLY populated when certifiedConfluent AND unrefuted!
  notes              : String := ""
  priorityScore      : Float
  deriving Inhabited

/-- Per-law JSONL record for resumable, auditable large-scale sweeps. -/
structure LawRecord where
  index              : Nat
  axiomStmt          : String
  totalCatalogModels : Nat
  essentialModels    : Nat
  btModelOrder?      : Option Nat := none
  certifiedConfluent : Bool
  activeRules        : Nat
  steps              : Nat
  collapsed          : Bool
  classification     : String
  provedProbes       : Array String
  bestTag            : String := ""
  bestThm            : String := ""
  bestSteps          : Nat := 0
  deriving Inhabited

private def jsonEscape (s : String) : String :=
  s.replace "\\" "\\\\" |>.replace "\"" "\\\"" |>.replace "\n" "\\n"

def LawRecord.toJsonLine (r : LawRecord) : String :=
  let probesJson := "[" ++ ", ".intercalate (r.provedProbes.toList.map fun p => s!"\"{jsonEscape p}\"") ++ "]"
  let btStr := match r.btModelOrder? with | some n => s!"{n}" | none => "null"
  "{" ++
  s!"\"idx\":{r.index}," ++
  s!"\"axiom\":\"{jsonEscape r.axiomStmt}\"," ++
  s!"\"catalog_models\":{r.totalCatalogModels}," ++
  s!"\"essential_models\":{r.essentialModels}," ++
  s!"\"bt_model_order\":{btStr}," ++
  s!"\"certified_confluent\":{r.certifiedConfluent}," ++
  s!"\"active_rules\":{r.activeRules}," ++
  s!"\"steps\":{r.steps}," ++
  s!"\"collapsed\":{r.collapsed}," ++
  s!"\"class\":\"{jsonEscape r.classification}\"," ++
  s!"\"proved_probes\":{probesJson}," ++
  s!"\"best_tag\":\"{jsonEscape r.bestTag}\"," ++
  s!"\"best_thm\":\"{jsonEscape r.bestThm}\"," ++
  s!"\"best_steps\":{r.bestSteps}" ++
  "}"

/-- Summary report of an Atlas or Ternary Hunt sweep. -/
structure SweepReport where
  kind                  : String
  scannedCount          : Nat
  essentialCount        : Nat
  certifiedConfluentCnt : Nat
  collapseCount         : Nat
  finiteOnlyCandidates  : Nat
  certifiedSepCount     : Nat
  discoveries           : Array FrontierDiscovery
  records               : Array LawRecord := #[]

private def isHiddenIdempotentEq (opName : Name) (l r : Term) : Bool :=
  match l with
  | .app f args =>
    f == opName && args.size == 2 && !r.isVar && args[0]! == r && args[1]! == r
  | _ => false

private def isOrbitStabilizationEq (opName : Name) (eq : CanonEq) : Bool :=
  if eq.numVars != 1 then false
  else
    match eq.lhs with
    | .app f args =>
      f == opName && args.size == 2 && !eq.rhs.isVar &&
      ((args[0]! == .var 0 && args[1]! == eq.rhs) ||
       (args[1]! == .var 0 && args[0]! == eq.rhs))
    | _ => false

private def renderEqPlain (eq : CanonEq) : String :=
  s!"{renderTerm .anonymous eq.lhs} = {renderTerm .anonymous eq.rhs}"

/-! ### Track 1 + Track 2: Hardened Binary Magma Atlas (Order 4 & Order 5, Multi-Core) -/

/-- Evaluate a single binary axiom candidate cleanly (pure, thread-safe for `IO.asTask`). -/
private def evaluateBinaryCandidate (idx : Nat) (opName axName : Name) (axEq : CanonEq)
    (probes : Array (String × CanonEq)) (maxSteps : Nat) :
    (LawRecord × Option FrontierDiscovery × Bool × Bool × Bool × Bool) := Id.run do
  let (spec, allMatched, essentialModels) := analyzeBinSpectrum axEq.lhs axEq.rhs axEq.numVars
  let mut hasEssential : Bool := spec.nonTrivialModels != 0
  let mut btOrder? : Option Nat := none
  let mut allModels := allMatched
  let mut ess3Res? : Option (BacktrackResult BinModel) := none
  -- If catalog found no essential model (even if projections/unary models matched!),
  -- try native backtracking at order 3; keep exact three-valued status and NEVER skip completion
  -- (laws with no essential order-≤3 model can still have essential order-≥4 models, e.g. rectangular bands!).
  if !hasEssential then
    let r3 := findBinModelBacktrack 3 #[(axEq.lhs, axEq.rhs, axEq.numVars)] none true 6000
    ess3Res? := some r3
    match r3 with
    | .found m3 _ =>
      hasEssential := true
      btOrder? := some 3
      allModels := allModels.push m3
    | _ =>
      if spec.totalModels == 0 then
        match findBinModelBacktrack 3 #[(axEq.lhs, axEq.rhs, axEq.numVars)] none false 6000 with
        | .found m3any _ =>
          btOrder? := some 3
          allModels := allModels.push m3any
        | _ => pure ()
  let specEff : ModelSpectrum :=
    if btOrder?.isSome && spec.nonTrivialModels == 0 && hasEssential then
      { totalModels := spec.totalModels + 1, nonTrivialModels := 1, sampleNames := #["BT_Bin_3"] }
    else spec
  let sig := mkSingleOpSig opName 2 axName axEq
  let cfg : ExploreConfig := {
    maxSteps        := maxSteps
    maxPoolSize     := 300
    maxPassiveSize  := 240
    maxSideAstSize  := 11
    maxTotalAstSize := 18
    maxVars         := 4
    maxProofSteps   := 36
  }
  let comp := runTermCompletion sig cfg
  let mut provedProbes : Array String := #[]
  let mut bestHit? : Option FrontierDiscovery := none
  let mut collapsed := false
  let mut isFiniteOnlyCand := false
  let mut certifiedSeps : Array String := #[]
  -- 1. Check SINGLETON_COLLAPSE (`x = y`) via upgraded `decideFromCompletion`!
  match decideFromCompletion sig comp (.var 0) (.var 1) with
  | .proved collapseChain =>
    if chainEndpointsValid (.var 0) (.var 1) collapseChain && collapseChain.size >= 2 then
      collapsed := true
      provedProbes := provedProbes.push "SINGLETON_COLLAPSE"
      let (cEq, fl, _) := canonicalizeEq (.var 0) (.var 1)
      let cChain := if fl then invertChain collapseChain else collapseChain
      if chainEndpointsValid cEq.lhs cEq.rhs cChain then
        bestHit? := some {
          tag := "SINGLETON_COLLAPSE"
          opName, opArity := 2, axName, axiomEq := axEq
          thmCanon := cEq, thmChain := cChain, needsDummy := false
          certifiedConfluent := comp.certifiedConfluent
          activeRules := comp.active.size, spectrum := specEff
          -- Rank non-trivial collapses by compactness (prefer genuine nontrivial chains, NOT bloat!)
          priorityScore := 10.0 + (if cChain.size >= 4 then 1.0 else 0.0)
        }
  | _ => pure ()
  -- Flag zero-finite-model (orders 2 & 3) non-collapsed laws as Austin / finite-vs-infinite candidates!
  if !collapsed && allModels.isEmpty then
    isFiniteOnlyCand := true
  -- 2. For essential-model magmas, check landmark probes and certified separations!
  if !collapsed && hasEssential then
    let allIdemInEss := holdsInAllBinModels essentialModels (.app opName #[.var 0, .var 0]) (.var 0) 1
    for (pTag, pEq) in probes do
      if pTag == "SINGLETON_COLLAPSE" then continue
      if pEq == axEq || subsumes axEq pEq then continue
      match decideFromCompletion sig comp pEq.lhs pEq.rhs with
      | .proved ch =>
        if ch.size >= 2 && chainEndpointsValid pEq.lhs pEq.rhs ch then
          provedProbes := provedProbes.push pTag
          let bonus : Float :=
            if pTag == "HIDDEN_ASSOCIATIVE" || pTag == "HIDDEN_COMMUTATIVE" then 9.2
            else if pTag == "HIDDEN_CONSTANT" then 8.8
            else if pTag == "HIDDEN_MEDIAL" || pTag == "HIDDEN_LEFT_DISTRIB" then 8.6
            else if pTag == "HIDDEN_INVOLUTIVE" || pTag == "HIDDEN_RIGHT_INVOL" then 8.0
            else if pTag == "IDEMPOTENT_SQUARE" || pTag == "ORBIT_STAB_3" then
              if !allIdemInEss then 8.2 else 4.0
            else 6.5
          -- Rank by structural significance + statement compactness (NEVER raw proof bloat!)
          let sc := bonus + 1.0 / pEq.astSize.toFloat
          let replace := match bestHit? with
            | none => true
            | some prev => sc > prev.priorityScore || (sc == prev.priorityScore && ch.size < prev.thmChain.size)
          if replace then
            bestHit? := some {
              tag := pTag, opName, opArity := 2, axName, axiomEq := axEq
              thmCanon := pEq, thmChain := ch, needsDummy := false
              certifiedConfluent := comp.certifiedConfluent
              activeRules := comp.active.size, spectrum := specEff
              priorityScore := sc
            }
      | .notJoined =>
        -- ONLY check certified separation when completion is CERTIFIED CONFLUENT AND
        -- ALL matched models (INCLUDING projections!) satisfy `pEq` AND backtracking order 3-4 finds NO refutation!
        if comp.certifiedConfluent && holdsInAllBinModels allModels pEq.lhs pEq.rhs pEq.numVars then
          let ref3 := findBinModelBacktrack 3 #[(axEq.lhs, axEq.rhs, axEq.numVars)]
            (some (pEq.lhs, pEq.rhs, pEq.numVars)) false 4000
          if !ref3.isFound then
            let ref4 := findBinModelBacktrack 4 #[(axEq.lhs, axEq.rhs, axEq.numVars)]
              (some (pEq.lhs, pEq.rhs, pEq.numVars)) false 1000
            if !ref4.isFound then
              let boundNote :=
                match ref3, ref4 with
                | .exhausted, .exhausted => "exhausted ≤4"
                | .exhausted, _          => "exhausted ≤3, bounded 4"
                | _, _                   => "bounded ≤4"
              certifiedSeps := certifiedSeps.push s!"{pTag} ({renderEqPlain pEq}; {boundNote})"
      | .fuelExhausted => pure ()
    -- Also inspect discovered structural anomalies (hidden constants, hidden idempotents, certified complete)
    for (dCanon, dChain, dDummy, dIsBase, _) in comp.discovered do
      if dIsBase || dChain.size < 2 || dCanon == axEq || subsumes axEq dCanon then continue
      if !chainEndpointsValid dCanon.lhs dCanon.rhs dChain then continue
      let (tag, bonus) :=
        if isPureWildcardConstEq dCanon.lhs dCanon.rhs then ("HIDDEN_CONSTANT", 8.6)
        else if !allIdemInEss && isHiddenIdempotentEq opName dCanon.lhs dCanon.rhs then ("HIDDEN_IDEMPOTENT", 8.2)
        else if !allIdemInEss && isOrbitStabilizationEq opName dCanon then ("ORBIT_STABILIZATION", 8.0)
        else if comp.certifiedConfluent && dChain.size >= 3 then ("CERTIFIED_COMPLETE", 6.0)
        else ("", 0.0)
      if bonus > 0.0 then
        let sc := bonus + 1.0 / dCanon.astSize.toFloat
        let replace := match bestHit? with
          | none => true
          | some prev => sc > prev.priorityScore || (sc == prev.priorityScore && dChain.size < prev.thmChain.size)
        if replace then
          bestHit? := some {
            tag, opName, opArity := 2, axName, axiomEq := axEq
            thmCanon := dCanon, thmChain := dChain, needsDummy := dDummy
            certifiedConfluent := comp.certifiedConfluent
            activeRules := comp.active.size, spectrum := specEff
            certifiedSeps := certifiedSeps
            priorityScore := sc
          }
  -- Attach certified separations to winning hit if any
  let finalHit? := bestHit?.map fun h => { h with certifiedSeps := certifiedSeps }
  let cls :=
    if collapsed then "SINGLETON_COLLAPSE"
    else if isFiniteOnlyCand then "NO_MODEL_LEQ_3_CANDIDATE"
    else if !certifiedSeps.isEmpty then "CERTIFIED_CONFLUENT_SEP"
    else if comp.certifiedConfluent then "CERTIFIED_CONFLUENT"
    else if hasEssential then "ESSENTIAL_BOUNDED"
    else
      match ess3Res? with
      | some .exhausted         => "NO_ESSENTIAL_MODEL_LE3"
      | some (.limitExceeded _) => "NO_ESSENTIAL_MODEL_LE3_BOUNDED"
      | _                       => "BOUNDED"
  let lawRec : LawRecord := {
    index := idx, axiomStmt := renderEqPlain axEq
    totalCatalogModels := specEff.totalModels, essentialModels := specEff.nonTrivialModels
    btModelOrder? := btOrder?, certifiedConfluent := comp.certifiedConfluent
    activeRules := comp.active.size, steps := comp.steps, collapsed := collapsed
    classification := cls, provedProbes := provedProbes
    bestTag := (finalHit?.map (·.tag)).getD ""
    bestThm := (finalHit?.map (fun h => renderEqPlain h.thmCanon)).getD ""
    bestSteps := (finalHit?.map (·.thmChain.size)).getD 0
  }
  return (lawRec, finalHit?, hasEssential, comp.certifiedConfluent, collapsed, isFiniteOnlyCand)

/-- Multi-core parallel Magma Atlas sweep over exact `ops` (e.g. 4 or 5) modulo mirror duality. -/
def runMagmaAtlasParallel (ops : Nat := 5) (maxVars : Nat := 3) (limit : Nat := 500)
    (offset : Nat := 0) (maxSteps : Nat := 80) (topK : Nat := 15) (numThreads : Nat := 4) :
    IO SweepReport := do
  if ops == 0 then
    throw (IO.userError "Unsupported --ops 0 for atlas (must be >= 1)")
  if maxVars < 2 then
    throw (IO.userError s!"Unsupported --max-vars {maxVars} for atlas (must be >= 2)")
  let opName := `op
  let axName := `ax
  let candidates := generateBinaryOrderAxioms opName ops maxVars limit offset
  let probes := binProbeLaws opName
  let nWorkers := max 1 (min numThreads candidates.size)
  let chunkSize := (candidates.size + nWorkers - 1) / nWorkers
  let mut tasks : Array (Task (Array (LawRecord × Option FrontierDiscovery × Bool × Bool × Bool × Bool))) := #[]
  for w in [:nWorkers] do
    let startIdx := w * chunkSize
    let endIdx := min candidates.size (startIdx + chunkSize)
    if startIdx < endIdx then
      let slice := candidates.extract startIdx endIdx
      let task := Task.spawn fun _ => Id.run do
        let mut res := Array.mkEmpty slice.size
        for j in [:slice.size] do
          res := res.push (evaluateBinaryCandidate (offset + startIdx + j) opName axName slice[j]! probes maxSteps)
        return res
      tasks := tasks.push task
  let mut essentialCount : Nat := 0
  let mut confluentCount : Nat := 0
  let mut collapseCount : Nat := 0
  let mut finiteOnlyCount : Nat := 0
  let mut certSepCount : Nat := 0
  let mut hits : Array FrontierDiscovery := #[]
  let mut records : Array LawRecord := Array.mkEmpty candidates.size
  for t in tasks do
    for (rec, hit?, isEss, isConf, isColl, isFinOnly) in t.get do
      records := records.push rec
      if isEss then essentialCount := essentialCount + 1
      if isConf then confluentCount := confluentCount + 1
      if isColl then collapseCount := collapseCount + 1
      if isFinOnly then finiteOnlyCount := finiteOnlyCount + 1
      if let some h := hit? then
        if !h.certifiedSeps.isEmpty then certSepCount := certSepCount + 1
        hits := hits.push h
  let sorted := hits.qsort fun a b =>
    if a.priorityScore != b.priorityScore then a.priorityScore > b.priorityScore
    else if a.thmCanon.astSize != b.thmCanon.astSize then a.thmCanon.astSize < b.thmCanon.astSize
    else if a.thmChain.size != b.thmChain.size then a.thmChain.size < b.thmChain.size
    else CanonEq.cmp a.axiomEq b.axiomEq == .lt
  let mut selected : Array FrontierDiscovery := #[]
  let mut tagCounts : Std.HashMap String Nat := {}
  for h in sorted do
    if selected.size >= topK then break
    let cnt := (tagCounts[h.tag]?).getD 0
    if cnt < 4 then
      selected := selected.push h
      tagCounts := tagCounts.insert h.tag (cnt + 1)
  if selected.size < topK then
    for h in sorted do
      if selected.size >= topK then break
      if !selected.any (fun s => s.axiomEq == h.axiomEq) then
        selected := selected.push h
  return {
    kind                  := s!"Order-{ops} Mirror-Quotiented Magma Atlas (≤{maxVars} vars)"
    scannedCount          := candidates.size
    essentialCount        := essentialCount
    certifiedConfluentCnt := confluentCount
    collapseCount         := collapseCount
    finiteOnlyCandidates  := finiteOnlyCount
    certifiedSepCount     := certSepCount
    discoveries           := selected
    records               := records
  }

/-! ### Track 3: Exhaustive 2-Op & Deep 3-Op Ternary Single-Axiom Hunter (Modulo $S_3$) -/

private def evaluateTernaryCandidate (idx : Nat) (opName axName : Name) (axEq : CanonEq)
    (probes : Array (String × CanonEq)) (maxSteps : Nat) (includeZeroModel : Bool) :
    (LawRecord × Option FrontierDiscovery × Bool × Bool × Bool × Bool) := Id.run do
  let (spec, allMatched, _essentialModels) := analyzeTerSpectrum axEq.lhs axEq.rhs axEq.numVars
  let hasEssential : Bool := spec.nonTrivialModels != 0
  let hasAnyNonTriv2 := allMatched.any (!·.isProjection)
  -- Check if we should run completion: either genuinely essential ternary models OR zero-finite-model candidates!
  if !hasEssential && (!includeZeroModel || allMatched.size > 0) then
    let lawRec : LawRecord := {
      index := idx, axiomStmt := renderEqPlain axEq
      totalCatalogModels := spec.totalModels, essentialModels := 0
      certifiedConfluent := false, activeRules := 0, steps := 0, collapsed := false
      classification := if hasAnyNonTriv2 then "ARITY_REDUCED_MODELS" else "PROJECTION_ONLY"
      provedProbes := #[]
    }
    return (lawRec, none, false, false, false, false)
  let sig := mkSingleOpSig opName 3 axName axEq
  let cfg : ExploreConfig := {
    maxSteps        := maxSteps
    maxPoolSize     := 260
    maxPassiveSize  := 200
    maxSideAstSize  := 14
    maxTotalAstSize := 22
    maxVars         := 5
    maxProofSteps   := 36
  }
  let comp := runTermCompletion sig cfg
  let mut provedProbes : Array String := #[]
  let mut provedMap : Std.HashMap String (CanonEq × ProofChain) := {}
  for (pTag, pEq) in probes do
    if pEq == axEq || subsumes axEq pEq then continue
    match decideFromCompletion sig comp pEq.lhs pEq.rhs with
    | .proved ch =>
      if ch.size >= 1 && chainEndpointsValid pEq.lhs pEq.rhs ch then
        provedProbes := provedProbes.push pTag
        provedMap := provedMap.insert pTag (pEq, ch)
    | _ => pure ()
  let collapsed := provedMap.contains "SINGLETON_COLLAPSE"
  let isFiniteOnlyCand := !collapsed && allMatched.isEmpty
  let mut bestHit? : Option FrontierDiscovery := none
  -- Check composite universal-algebra packages first!
  let hasMalcev := provedMap.contains "MALCEV_LEFT" && provedMap.contains "MALCEV_RIGHT"
  let hasMinority := hasMalcev && provedMap.contains "MINORITY_MID"
  let hasPixley := hasMalcev && provedMap.contains "PIXLEY_MID"
  let hasMajority := provedMap.contains "MAJORITY_1" && provedMap.contains "MAJORITY_2" && provedMap.contains "MAJORITY_3"
  let hasHeap := hasMalcev && provedMap.contains "PARA_ASSOC"
  let hasAbelianHeap := hasHeap && provedMap.contains "TERNARY_SYMM_OUT"
  let pkgNote :=
    if hasAbelianHeap then "FULL_ABELIAN_HEAP_PACKAGE (MalcevL+MalcevR+ParaAssoc+SymmOut)"
    else if hasHeap then "FULL_HEAP_PACKAGE (MalcevL+MalcevR+ParaAssoc)"
    else if hasMinority then "FULL_MINORITY_PACKAGE (MalcevL+MalcevR+MinorityMid)"
    else if hasPixley then "FULL_PIXLEY_PACKAGE (MalcevL+MalcevR+PixleyMid)"
    else if hasMajority then "FULL_MAJORITY_PACKAGE (Maj1+Maj2+Maj3)"
    else if hasMalcev then "FULL_MALCEV_PACKAGE (MalcevL+MalcevR)"
    else ""
  if collapsed then
    if let some (cEq, cCh) := provedMap["SINGLETON_COLLAPSE"]? then
      if cCh.size >= 2 then
        bestHit? := some {
          tag := "TERNARY_SINGLETON_COLLAPSE"
          opName, opArity := 3, axName, axiomEq := axEq
          thmCanon := cEq, thmChain := cCh, needsDummy := false
          certifiedConfluent := comp.certifiedConfluent
          activeRules := comp.active.size, spectrum := spec
          priorityScore := 9.8 + (if cCh.size >= 3 then 0.5 else 0.0)
        }
  else if hasEssential then
    for (pTag, pEq) in probes do
      if pTag == "SINGLETON_COLLAPSE" || pTag.startsWith "ARITY_DROP" then continue
      if let some (_, ch) := provedMap[pTag]? then
        if ch.size >= 2 then
          let bonus : Float :=
            if hasHeap && (pTag == "PARA_ASSOC" || pTag == "MALCEV_LEFT") then 12.0
            else if hasMinority && pTag == "MINORITY_MID" then 11.5
            else if hasPixley && pTag == "PIXLEY_MID" then 11.5
            else if hasMajority && pTag == "MAJORITY_1" then 11.2
            else if hasMalcev && (pTag == "MALCEV_LEFT" || pTag == "MALCEV_RIGHT") then 10.8
            else if pTag == "MALCEV_LEFT" || pTag == "MALCEV_RIGHT" then 9.0
            else if pTag == "MINORITY_MID" || pTag == "PIXLEY_MID" then 8.8
            else if pTag == "TERNARY_SYMM_OUT" || pTag == "PARA_ASSOC" then 8.5
            else if pTag == "TERNARY_CONST" then 8.2
            else if pTag == "TERNARY_IDEM" then 7.2
            else 6.5
          let sc := bonus + 1.0 / pEq.astSize.toFloat
          let replace := match bestHit? with
            | none => true
            | some prev => sc > prev.priorityScore || (sc == prev.priorityScore && ch.size < prev.thmChain.size)
          if replace then
            let tagOut :=
              if hasAbelianHeap then "FULL_ABELIAN_HEAP"
              else if hasHeap then "FULL_HEAP"
              else if hasMinority then "FULL_MINORITY"
              else if hasPixley then "FULL_PIXLEY"
              else if hasMajority then "FULL_MAJORITY"
              else if hasMalcev then "FULL_MALCEV"
              else pTag
            bestHit? := some {
              tag := tagOut, opName, opArity := 3, axName, axiomEq := axEq
              thmCanon := pEq, thmChain := ch, needsDummy := false
              certifiedConfluent := comp.certifiedConfluent
              activeRules := comp.active.size, spectrum := spec
              notes := pkgNote
              priorityScore := sc
            }
    if bestHit?.isNone && comp.certifiedConfluent then
      for (dCanon, dChain, dDummy, dIsBase, _) in comp.discovered do
        if dIsBase || dChain.size < 2 || dCanon == axEq || subsumes axEq dCanon then continue
        if !chainEndpointsValid dCanon.lhs dCanon.rhs dChain then continue
        let sc := 5.8 + 1.0 / dCanon.astSize.toFloat
        let replace := match bestHit? with
          | none => true
          | some prev => sc > prev.priorityScore
        if replace then
          bestHit? := some {
            tag := "CERTIFIED_COMPLETE_TERNARY"
            opName, opArity := 3, axName, axiomEq := axEq
            thmCanon := dCanon, thmChain := dChain, needsDummy := dDummy
            certifiedConfluent := comp.certifiedConfluent
            activeRules := comp.active.size, spectrum := spec
            priorityScore := sc
          }
  let cls :=
    if collapsed then "TERNARY_SINGLETON_COLLAPSE"
    else if isFiniteOnlyCand then "NO_FIN2_MODEL_CANDIDATE"
    else if !pkgNote.isEmpty then pkgNote
    else if hasEssential then
      if comp.certifiedConfluent then "ESSENTIAL_CERTIFIED_CONFLUENT" else "ESSENTIAL_BOUNDED"
    else "OTHER"
  let lawRec : LawRecord := {
    index := idx, axiomStmt := renderEqPlain axEq
    totalCatalogModels := spec.totalModels, essentialModels := spec.nonTrivialModels
    certifiedConfluent := comp.certifiedConfluent
    activeRules := comp.active.size, steps := comp.steps, collapsed := collapsed
    classification := cls, provedProbes := provedProbes
    bestTag := (bestHit?.map (·.tag)).getD ""
    bestThm := (bestHit?.map (fun h => renderEqPlain h.thmCanon)).getD ""
    bestSteps := (bestHit?.map (·.thmChain.size)).getD 0
  }
  return (lawRec, bestHit?, hasEssential, comp.certifiedConfluent, collapsed, isFiniteOnlyCand)

/-- Multi-core parallel Ternary Hunter (`terOps = 2` exhaustive OR `terOps = 3` Mal'cev/heap/Pixley/median). -/
def runTernaryHuntParallel (terOps : Nat := 3) (maxVars : Nat := 3) (limit : Nat := 2500)
    (offset : Nat := 0) (maxSteps : Nat := 80) (topK : Nat := 15) (numThreads : Nat := 4) :
    IO SweepReport := do
  if terOps != 2 && terOps != 3 then
    throw (IO.userError s!"Unsupported --ops {terOps} for hunt-ternary (supported: 2 or 3)")
  if maxVars < 1 then
    throw (IO.userError s!"Unsupported --max-vars {maxVars} for hunt-ternary (must be >= 1)")
  let opName := `t
  let axName := `ax
  let candidates :=
    if terOps == 2 then
      let all2 := (generateExhaustiveTernary2Op opName true).filter (fun eq => eq.numVars <= maxVars)
      all2.extract offset (min all2.size (offset + limit))
    else
      generateTernary3OpAxioms opName maxVars limit offset
  let probes := terProbeLaws opName
  let includeZero := true
  let nWorkers := max 1 (min numThreads candidates.size)
  let chunkSize := (candidates.size + nWorkers - 1) / nWorkers
  let mut tasks : Array (Task (Array (LawRecord × Option FrontierDiscovery × Bool × Bool × Bool × Bool))) := #[]
  for w in [:nWorkers] do
    let startIdx := w * chunkSize
    let endIdx := min candidates.size (startIdx + chunkSize)
    if startIdx < endIdx then
      let slice := candidates.extract startIdx endIdx
      let task := Task.spawn fun _ => Id.run do
        let mut res := Array.mkEmpty slice.size
        for j in [:slice.size] do
          res := res.push (evaluateTernaryCandidate (offset + startIdx + j) opName axName slice[j]! probes maxSteps includeZero)
        return res
      tasks := tasks.push task
  let mut essentialCount : Nat := 0
  let mut confluentCount : Nat := 0
  let mut collapseCount : Nat := 0
  let mut finiteOnlyCount : Nat := 0
  let mut hits : Array FrontierDiscovery := #[]
  let mut records : Array LawRecord := Array.mkEmpty candidates.size
  for t in tasks do
    for (rec, hit?, isEss, isConf, isColl, isFinOnly) in t.get do
      records := records.push rec
      if isEss then essentialCount := essentialCount + 1
      if isConf then confluentCount := confluentCount + 1
      if isColl then collapseCount := collapseCount + 1
      if isFinOnly then finiteOnlyCount := finiteOnlyCount + 1
      if let some h := hit? then
        hits := hits.push h
  let sorted := hits.qsort fun a b =>
    if a.priorityScore != b.priorityScore then a.priorityScore > b.priorityScore
    else if a.thmCanon.astSize != b.thmCanon.astSize then a.thmCanon.astSize < b.thmCanon.astSize
    else if a.thmChain.size != b.thmChain.size then a.thmChain.size < b.thmChain.size
    else CanonEq.cmp a.axiomEq b.axiomEq == .lt
  let mut selected : Array FrontierDiscovery := #[]
  let mut tagCounts : Std.HashMap String Nat := {}
  for h in sorted do
    if selected.size >= topK then break
    let cnt := (tagCounts[h.tag]?).getD 0
    if cnt < 4 then
      selected := selected.push h
      tagCounts := tagCounts.insert h.tag (cnt + 1)
  if selected.size < topK then
    for h in sorted do
      if selected.size >= topK then break
      if !selected.any (fun s => s.axiomEq == h.axiomEq) then
        selected := selected.push h
  return {
    kind                  := if terOps <= 2 then "Exhaustive 2-Op Ternary Classification (mod S₃)" else s!"3-Op Ternary Single-Axiom Hunt (≤{maxVars} vars, mod S₃)"
    scannedCount          := candidates.size
    essentialCount        := essentialCount
    certifiedConfluentCnt := confluentCount
    collapseCount         := collapseCount
    finiteOnlyCandidates  := finiteOnlyCount
    certifiedSepCount     := 0
    discoveries           := selected
    records               := records
  }

/-! ### Zero-Axiom Parametric Lean 4 File Emitter for Sweep Reports -/

def emitSweepModule (report : SweepReport) (outNs : Name) (prefixName : String) : MetaM String := do
  let header :=
    "/-!\n" ++
    s!"# TabulaRasa v3 — {report.kind}\n\n" ++
    "Every theorem below is a 100% standalone, **zero-axiom** parametric Lean 4 theorem\n" ++
    "(zero Mathlib, zero `sorry`, zero `native_decide`, zero sandbox axioms), verified\n" ++
    "against its independently constructed expected type with `Elab.async := false` and\n" ++
    "enforced at compile time via `#guard_msgs in #print axioms`.\n\n" ++
    s!"- Symmetry-quotiented laws scanned   : {report.scannedCount}\n" ++
    s!"- Essential finite-model algebras    : {report.essentialCount}\n" ++
    s!"- Certified confluent theories       : {report.certifiedConfluentCnt}\n" ++
    s!"- Proven singleton collapses         : {report.collapseCount}\n" ++
    s!"- Zero-small-model candidates        : {report.finiteOnlyCandidates}\n" ++
    s!"- Certified confluent separations    : {report.certifiedSepCount}\n" ++
    s!"- Emitted verified discoveries       : {report.discoveries.size}\n" ++
    "-/\n\n" ++
    s!"namespace {outNs}\n\n"
  let mut body := ""
  let mut checks := "/-! ### Compile-Time Zero-Axiom Verification (`#guard_msgs in #print axioms`) -/\n\n"
  for i in [:report.discoveries.size] do
    let rank := i + 1
    let idxStr := if rank < 10 then s!"0{rank}" else s!"{rank}"
    let thmName := s!"{prefixName}_{idxStr}"
    let d := report.discoveries[i]!
    let rendered ← verifyAndRenderParametricTheorem
      thmName d.opName d.opArity d.axName d.axiomEq.lhs d.axiomEq.rhs d.axiomEq.numVars
      d.thmCanon d.thmChain d.needsDummy
    let modelsStr :=
      if d.spectrum.sampleNames.isEmpty then "none in catalog"
      else ", ".intercalate d.spectrum.sampleNames.toList
    let sepNote :=
      if d.certifiedSeps.isEmpty then ""
      else s!" | certified confluent separation: {d.certifiedSeps[0]!}"
    let extraNote :=
      if d.notes.isEmpty then ""
      else s!" | {d.notes}"
    let convStr :=
      if d.certifiedConfluent then s!"certified confluent ({d.activeRules} rules)"
      else s!"bounded ({d.activeRules} rules)"
    let doc :=
      s!"/-- Discovery #{rank} [{d.tag}] | proof_steps = {d.thmChain.size}, ast = {d.thmCanon.astSize} | " ++
      s!"{convStr} | essential models ({d.spectrum.nonTrivialModels}): {modelsStr}{extraNote}{sepNote} -/\n"
    body := body ++ doc ++ rendered ++ "\n"
    let fullName := s!"{outNs}.{thmName}"
    checks := checks ++
      s!"/-- info: '{fullName}' does not depend on any axioms -/\n" ++
      s!"#guard_msgs in\n" ++
      s!"#print axioms {thmName}\n\n"
  return header ++ body ++ checks ++ s!"end {outNs}\n"

/-! ### Track 2 Interactive Model-Spectrum & Evidence-Backed Inspector -/

/-- Inspect a single-binary-op sandbox:
    - Finds ALL matching models (including projections!) + essential models + order 3/4 backtracking.
    - Classifies every landmark probe with strict evidence:
      `[PROVED]`, `[REFUTED by <model> at <witness>]`, `[CONVERGED_UNPROVABLE]` (only when
      `certifiedConfluent = true`!), `[FUEL_EXHAUSTED]`, or `[OPEN (bounded)]`. -/
def inspectSandboxModels (sandboxNs : Name) (maxSteps : Nat := 250) (useZ3 : Bool := false) :
    MetaM String := do
  let sig ← discoverSandbox sandboxNs
  if sig.ops.size != 1 || sig.ops[0]!.2 != 2 then
    throwError "`models` currently inspects single-binary-op sandboxes (found {sig.ops})"
  let opName := sig.ops[0]!.1
  let axList := sig.baseAxioms.map fun a => (a.lhs, a.rhs, a.numBinders)
  let mut matched := standardBinModels
  for ax in sig.baseAxioms do
    matched := matched.filter fun m => binModelSatisfies m ax.lhs ax.rhs ax.numBinders
  let essential := matched.filter (·.isEssential)
  let comp := runTermCompletion sig { maxSteps }
  let probes := binProbeLaws opName
  let statusStr :=
    if comp.certifiedConfluent then "CERTIFIED CONFLUENT"
    else if comp.pruned then "BOUNDED (pruned)"
    else if comp.exhaustedSteps then "BOUNDED (step cap)"
    else "UNORIENTED / NOT CERTIFIED CONFLUENT"
  let mut lines : Array String := #[
    s!"=== Model Spectrum & Evidence-Backed Audit: {sandboxNs} ===",
    s!"- Matched finite models      : {matched.size} total ({essential.size} genuinely binary/essential)",
    s!"- Sample essential models    : {", ".intercalate ((essential.extract 0 (min 8 essential.size)).map (·.name)).toList}",
    s!"- Completion status          : {statusStr} ({comp.steps} steps, {comp.active.size} active rules)"
  ]
  lines := lines.push "- Probe law classification (projection-aware refutation + certified completion):"
  for (pTag, pEq) in probes do
    let stmt := renderTerm sandboxNs pEq.lhs ++ " = " ++ renderTerm sandboxNs pEq.rhs
    let decStatus := decideFromCompletion sig comp pEq.lhs pEq.rhs
    -- Independently kernel-verify every claimed positive proof before printing `[PROVED]`!
    let verifiedProved? : Option Nat ←
      match decStatus with
      | .proved ch =>
        let (pCanon, cleanCh, needsDummy) := canonicalizeWithChain sig pEq.lhs pEq.rhs ch
        if !chainEndpointsValid pCanon.lhs pCanon.rhs cleanCh then
          pure none
        else
          try
            let (pf, ty) ← reconstructProof sig pCanon cleanCh needsDummy
            let _ ← verifyAndAssertAxioms sig 0 ty pf
            pure (some cleanCh.size)
          catch _ =>
            pure none
      | _ => pure none
    match verifiedProved? with
    | some nSteps =>
      lines := lines.push s!"  [PROVED steps={nSteps} (kernel-verified)] {pTag}: {stmt}"
    | none =>
      -- 1. Check ALL matched catalog models (INCLUDING projections & unary models!)
      if let some (cex, wit) := findBinCounterexample matched pEq.lhs pEq.rhs pEq.numVars then
        lines := lines.push s!"  [REFUTED by {cex.name} (n={cex.order}) at {formatWitness wit}] {pTag}: {stmt}"
      -- 2. Try native unit-propagating backtracking at orders 3 and 4
      else match findBinModelBacktrack 3 axList (some (pEq.lhs, pEq.rhs, pEq.numVars)) false 40000 with
      | .found m3 (some w3) =>
        lines := lines.push s!"  [REFUTED by {m3.name} tbl={m3.table} at {formatWitness w3}] {pTag}: {stmt}"
      | bt3 =>
        match findBinModelBacktrack 4 axList (some (pEq.lhs, pEq.rhs, pEq.numVars)) false 25000 with
        | .found m4 (some w4) =>
          lines := lines.push s!"  [REFUTED by {m4.name} tbl={m4.table} at {formatWitness w4}] {pTag}: {stmt}"
        | bt4 =>
          -- 3. Optionally query Z3 up to order 6
          let mut z3Refuted : Option String := none
          if useZ3 then
            for ord in #[4, 5, 6] do
              if z3Refuted.isNone then
                match ← findBinModelZ3 ord axList (some (pEq.lhs, pEq.rhs, pEq.numVars)) false 3 with
                | .sat m (some w) =>
                  z3Refuted := some s!"  [REFUTED by {m.name} (Z3+Lean-verified) tbl={m.table} at {formatWitness w}] {pTag}: {stmt}"
                | _ => pure ()
          match z3Refuted with
          | some msg => lines := lines.push msg
          | none =>
            let finScope :=
              match bt3, bt4 with
              | .exhausted, .exhausted => "no finite countermodel ≤4 (exhausted)"
              | .exhausted, _          => "no finite countermodel ≤3 (exhausted; order 4 bounded)"
              | _, _                   => "no finite countermodel found (bounded)"
            match decStatus with
            | .fuelExhausted =>
              lines := lines.push s!"  [UNKNOWN (rewrite fuel exhausted)] {pTag}: {stmt}"
            | .notJoined =>
              if comp.certifiedConfluent then
                lines := lines.push s!"  [CONVERGED_UNPROVABLE (certified confluent; {finScope})] {pTag}: {stmt}"
              else
                lines := lines.push s!"  [OPEN (bounded completion; {finScope})] {pTag}: {stmt}"
            | .proved _ =>
              lines := lines.push s!"  [UNKNOWN (proof chain failed kernel replay)] {pTag}: {stmt}"
  return "\n".intercalate lines.toList

/-- Run compiled-native deep completion probes on curated open/frontier targets:
    non-abelian heaps, 3-var Pixley candidates, cyclic 3-op ternary Austin candidates,
    and ETP open Higman-Neumann candidate `48217520`. -/
def runDeepFrontierProbes (maxSteps : Nat := 500) : IO String := do
  let v0 := Term.var 0; let v1 := Term.var 1; let v2 := Term.var 2
  let v3 := Term.var 3; let v4 := Term.var 4
  let t (a b c : Term) := Term.app `t #[a, b, c]
  let op (a b : Term) := Term.app `op #[a, b]
  let mut lines : Array String := #["=== TabulaRasa v3 Compiled Native Deep Frontier Probes ==="]
  -- 1. Ternary frontier probes (Austin candidates + Non-Abelian Heaps + 3-var Pixley)
  let terTargets : Array (String × Term × Term) := #[
    ("T1054 (cyclic 3-op Austin?)",       t v0 v1 (t v1 v2 (t v2 v0 v1)), v2),
    ("T796  (cyclic 3-op Austin?)",       t v0 v1 (t v1 v2 (t v2 v0 v0)), v2),
    ("T546  (branched 3-op Austin?)",     t v0 (t v1 v0 v2) (t v2 v0 v1), v2),
    ("T559  (branched 3-op Austin?)",     t v0 (t v1 v2 v0) (t v1 v0 v2), v1),
    ("T233  (branched 3-op Austin?)",     t v0 (t v1 v0 v2) (t v2 v1 v1), v2),
    ("T33   (branched 3-op Austin?)",     t v0 (t v0 v0 v0) (t v1 v0 v2), v1),
    ("NonAbHeap_A: t(t w y z)(t x y z)x=w", t (t v3 v1 v2) (t v0 v1 v2) v0, v3),
    ("NonAbHeap_B: t x(t z y x)(t z y w)=w", t v0 (t v2 v1 v0) (t v2 v1 v3), v3),
    ("AbHeap_1255: t x(t x y z)(t w y z)=w", t v0 (t v0 v1 v2) (t v3 v1 v2), v3),
    ("AbHeap_1279: t x(t y z x)(t w z y)=w", t v0 (t v1 v2 v0) (t v3 v2 v1), v3),
    ("Pixley_3var_A: t x(t x y x)(t z y y)=z", t v0 (t v0 v1 v0) (t v2 v1 v1), v2),
    ("Pixley_3var_B: t x(t x y x)(t z x x)=z", t v0 (t v0 v1 v0) (t v2 v0 v0), v2),
    ("Minority_3var_A: t x(t y x y)(t z y y)=z", t v0 (t v1 v0 v1) (t v2 v1 v1), v2),
    ("Minority_3var_B: t x x(t y z(t y x x))=z", t v0 v0 (t v1 v2 (t v1 v0 v0)), v2),
    ("Pixley_3var_C: t x x(t y z(t y x x))=y", t v0 v0 (t v1 v2 (t v1 v0 v0)), v1),
    ("Malcev_3var_104: t x(t x x x)(t y z z)=y", t v0 (t v0 v0 v0) (t v1 v2 v2), v1),
    ("Maj4_A1 (4op,4v): t(t(t y x x)z x)(t x y x)w=x", t (t (t v1 v0 v0) v2 v0) (t v0 v1 v0) v3, v0),
    ("Maj4_A2 (4op,4v): t(t(t y x x)z x)(t x z x)w=x", t (t (t v1 v0 v0) v2 v0) (t v0 v2 v0) v3, v0),
    ("Maj4_C1 (4op,4v): t(t z(t y x x)x)(t x y x)w=x", t (t v2 (t v1 v0 v0) v0) (t v0 v1 v0) v3, v0),
    ("Maj4_C3 (4op,4v): t(t z(t y x x)x)(t x w x)y=x", t (t v2 (t v1 v0 v0) v0) (t v0 v3 v0) v1, v0),
    ("Maj4_5v (4op,5v): t(t(t y x x)z x)(t x w x)u=x", t (t (t v1 v0 v0) v2 v0) (t v0 v3 v0) v4, v0),
    ("NH5_A_4v (5op,4v): t(t y z u)(t(t z x y)z u)(t z u u)=x", t (t v1 v2 v3) (t (t v2 v0 v1) v2 v3) (t v2 v3 v3), v0),
    ("NH5_E_4v (5op,4v): t(t y z u)(t(t z x y)z(t u y y))z=x", t (t v1 v2 v3) (t (t v2 v0 v1) v2 (t v3 v1 v1)) v2, v0),
    ("NH5_F_4v (5op,4v): t(t y z u)(t z(t z y x)(t u y y))z=x", t (t v1 v2 v3) (t v2 (t v2 v1 v0) (t v3 v1 v1)) v2, v0),
    ("NH5_A_5v (5op,5v): t(t y z u)(t(t v x y)z u)(t v u u)=x", t (t v1 v2 v3) (t (t v4 v0 v1) v2 v3) (t v4 v3 v3), v0)
  ]
  for (label, axL, axR) in terTargets do
    let axEq := (canonicalizeEq axL axR).1
    let sig := mkSingleOpSig `t 3 `ax axEq
    let isBig := axEq.astSize >= 15
    let comp := runTermCompletion sig {
      maxSteps := maxSteps, maxPoolSize := 2500, maxPassiveSize := 2000,
      maxSideAstSize := if isBig then 48 else 22,
      maxTotalAstSize := if isBig then 84 else 36,
      maxVars := 6, maxProofSteps := 120
    }
    let coll := (tryProveFromCompletion sig comp v0 v1).map (·.size)
    let ml := (tryProveFromCompletion sig comp (t v0 v1 v1) v0).map (·.size)
    let mr := (tryProveFromCompletion sig comp (t v0 v0 v1) v1).map (·.size)
    let minM := (tryProveFromCompletion sig comp (t v0 v1 v0) v1).map (·.size)
    let pixM := (tryProveFromCompletion sig comp (t v0 v1 v0) v0).map (·.size)
    let maj1 := (tryProveFromCompletion sig comp (t v0 v0 v1) v0).map (·.size)
    let maj3 := (tryProveFromCompletion sig comp (t v1 v0 v0) v0).map (·.size)
    let pa := (tryProveFromCompletion sig comp (t (t v0 v1 v2) v3 v4) (t v0 v1 (t v2 v3 v4))).map (·.size)
    let paSkew := (tryProveFromCompletion sig comp (t (t v0 v1 v2) v3 v4) (t v0 (t v3 v2 v1) v4)).map (·.size)
    let sym := (tryProveFromCompletion sig comp (t v0 v1 v2) (t v2 v1 v0)).map (·.size)
    lines := lines.push s!"  [{label}] steps={comp.steps} act={comp.active.size} conf={comp.certifiedConfluent} | coll={coll} MalL={ml} MalR={mr} Min={minM} Pix={pixM} Maj1={maj1} Maj3={maj3} ParaA={pa} SkewA={paSkew} Sym={sym}"
  -- 2. ETP Open Higman-Neumann Candidate 48217520:
  -- x = y * ((((x * x) * x) * ((y * z) * y)) * (z * y))
  let e48L := op v1 (op (op (op (op v0 v0) v0) (op (op v1 v2) v1)) (op v2 v1))
  let e48Eq := (canonicalizeEq e48L v0).1
  let e48Sig := mkSingleOpSig `op 2 `ax e48Eq
  let e48Comp := runTermCompletion e48Sig {
    maxSteps := maxSteps, maxPoolSize := 2000, maxPassiveSize := 1500,
    maxSideAstSize := 19, maxTotalAstSize := 30, maxVars := 5, maxProofSteps := 80
  }
  let sqConst := (tryProveFromCompletion e48Sig e48Comp (op v0 v0) (op v1 v1)).map (·.size)
  let wardRight := (tryProveFromCompletion e48Sig e48Comp (op (op v0 v2) (op v1 v2)) (op v0 v1)).map (·.size)
  let rightId := (tryProveFromCompletion e48Sig e48Comp (op v0 (op v1 v1)) v0).map (·.size)
  lines := lines.push s!"  [ETP_48217520] steps={e48Comp.steps} act={e48Comp.active.size} pooled={e48Comp.discovered.size} | x*x=y*y:{sqConst} Ward:{wardRight} x*(yy)=x:{rightId}"
  return "\n".intercalate lines.toList

/-- Auto-synthesize all 20 zero-axiom forward helper theorems for our optimal 3-op
    ternary single-axiom characterizations (Mal'cev M1/M2/M3, Pixley, Minority, and
    Abelian Heaps 1255 & 1279), compiled natively in C and verified with `Elab.async := false`. -/
def emitTernarySingleAxiomHelpers : MetaM String := do
  let v0 := Term.var 0; let v1 := Term.var 1; let v2 := Term.var 2
  let v3 := Term.var 3; let v4 := Term.var 4
  let t (a b c : Term) := Term.app `t #[a, b, c]
  let malL := (t v0 v1 v1, v0)
  let malR := (t v0 v0 v1, v1)
  let pixM := (t v0 v1 v0, v0)
  let minM := (t v0 v1 v0, v1)
  let maj1 := (t v0 v0 v1, v0)
  let maj2 := (t v0 v1 v0, v0)
  let maj3 := (t v1 v0 v0, v0)
  let paraA := (t (t v0 v1 v2) v3 v4, t v0 v1 (t v2 v3 v4))
  let symO := (t v0 v1 v2, t v2 v1 v0)
  let specs : Array (String × Term × Term × Nat × Array (String × Term × Term)) := #[
    ("m1", t v1 (t v1 v1 v1) (t v0 v2 v2), v0, 120, #[("malL", malL.1, malL.2), ("malR", malR.1, malR.2)]),
    ("m2", t v1 v1 (t v0 (t v2 v2 v2) v2), v0, 120, #[("malL", malL.1, malL.2), ("malR", malR.1, malR.2)]),
    ("m3", t v1 v1 (t v0 (t v0 v0 v2) v2), v0, 120, #[("malL", malL.1, malL.2), ("malR", malR.1, malR.2)]),
    ("pix", t v0 (t v0 v1 v0) (t v2 v3 v3), v2, 120, #[("malL", malL.1, malL.2), ("malR", malR.1, malR.2), ("mid", pixM.1, pixM.2)]),
    ("min", t v0 (t v1 v0 v1) (t v2 v3 v3), v2, 120, #[("malL", malL.1, malL.2), ("malR", malR.1, malR.2), ("mid", minM.1, minM.2)]),
    ("maj4", t (t (t v1 v0 v0) v2 v0) (t v0 v2 v0) v3, v0, 120, #[("maj1", maj1.1, maj1.2), ("maj2", maj2.1, maj2.2), ("maj3", maj3.1, maj3.2)]),
    ("abheap1", t v0 (t v0 v1 v2) (t v3 v1 v2), v3, 400, #[("malL", malL.1, malL.2), ("malR", malR.1, malR.2), ("paraA", paraA.1, paraA.2), ("symO", symO.1, symO.2)]),
    ("abheap2", t v0 (t v1 v2 v0) (t v3 v2 v1), v3, 400, #[("malL", malL.1, malL.2), ("malR", malR.1, malR.2), ("paraA", paraA.1, paraA.2), ("symO", symO.1, symO.2)])
  ]
  let mut out := ""
  for (pfx, axL, axR, maxSt, targets) in specs do
    let axEq := (canonicalizeEq axL axR).1
    let sig := mkSingleOpSig `t 3 `ax axEq
    let comp := runTermCompletion sig {
      maxSteps := maxSt, maxPoolSize := 2000, maxPassiveSize := 1500,
      maxSideAstSize := 22, maxTotalAstSize := 36, maxVars := 5, maxProofSteps := 100
    }
    for (suf, tgtL, tgtR) in targets do
      let thmName := s!"{pfx}_{suf}"
      match tryProveFromCompletion sig comp tgtL tgtR with
      | none => throwError "Failed to prove `{thmName}`"
      | some ch =>
        let (tgtCanon, cleanCh, dummy) := canonicalizeWithChain sig tgtL tgtR ch
        let rendered ← verifyAndRenderParametricTheorem thmName `t 3 `ax axEq.lhs axEq.rhs axEq.numVars tgtCanon cleanCh dummy
        out := out ++ rendered ++ "\n"
  return out

end TabulaRasa.Atlas

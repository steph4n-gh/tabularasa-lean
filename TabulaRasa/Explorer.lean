import Lean

/-!
# TabulaRasa v3 — Certified Term-Level Unfailing Completion & `MetaM` Proof Synthesis Engine

A zero-Mathlib, zero-`sorry`, zero-`native_decide`, zero-`unsafe` equational discovery engine:

1. **Certified Term-Level Given-Clause Unfailing Completion (KBO)**:
   - Runs fair (`4:1` weight/FIFO) given-clause unfailing completion on first-order `Term`s
     oriented by an admissible, terminating Knuth-Bendix Order (KBO).
   - Tracks every single completion-queue, critical-pair, active-rule, or fuel-exhaustion
     pruning event in `pruned : Bool` (archive compaction in `discovered` does not drop
     active/passive work). Sets `certifiedConfluent := true` (and `converged := true`) ONLY
     when `!pruned && !exhaustedSteps && passive.isEmpty && allActiveStrictlyKboOriented` AND
     an independent unbounded re-check confirms every critical pair of `active` joins without
     hitting fuel (Newman's Lemma).
2. **Ground-Skolemized Unfailing Decision Procedure (`decideFromCompletion`)**:
   - Handles singleton collapses (`x = y`), direct pool/active subsumption matches (including
     KBO-unorientable rules like commutativity or mediality), ground-Skolemized ordered
     rewriting (total KBO on ground Skolem terms), and congruence decomposition, while
     explicitly surfacing `.fuelExhausted` instead of silently returning `notJoined`.
3. **Alpha-Invariant Parameterized Independence Rules**:
   - Generalizes wildcard-constant rules (`op x x = op y y`) to arbitrary parameterized
     independence rules `P(x⃗; y⃗) = P(z⃗; y⃗)` using a fresh variable/Skolem anchor (never
     hardcoded `.var 0`), running strict KBO rules to normal form before any wildcard collapse.
4. **Flat Cycle-Cut Proof Chains + Independent Type-Checked Kernel Audit**:
   - `cycleCut` eliminates all detours and loops in `O(n)`.
   - Both `reconstructProof` and `verifyAndRenderParametricTheorem` independently build the
     expected target `∀ ..., canon.lhs = canon.rhs` and assert `isDefEq inferred expected`
     before synchronous `Lean.addDecl` + `Lean.collectAxioms` (`Elab.async := false`).
   - Emits flat, linear-size `let h := ...; let h := h.trans (...)` proof scripts and
     compile-time `#guard_msgs in #print axioms` guards.
-/

namespace TabulaRasa

open Lean Meta

/-- Ranking mode for surviving independent theorems. -/
inductive ScoreMode where
  | utility
  | depth
  deriving BEq, Repr, Inhabited

/-- Configurable search, completion, and filtering budget. -/
structure ExploreConfig where
  sandboxNamespace : Name      := `TabulaRasa.Sandbox
  maxSteps         : Nat       := 600
  maxPoolSize      : Nat       := 4000
  maxPassiveSize   : Nat       := 2500
  maxSideAstSize   : Nat       := 13
  maxTotalAstSize  : Nat       := 22
  maxVars          : Nat       := 5
  maxProofSteps    : Nat       := 40
  topK             : Nat       := 15
  simpMaxSteps     : Nat       := 128
  scoreMode        : ScoreMode := .utility
  verbose          : Bool      := false
  deriving Repr, Inhabited

/-- Lightweight first-order term AST supporting variables, temporary ground Skolem
    constants (structurally disjoint from all user symbols), and 0-ary through n-ary ops. -/
inductive Term where
  | var (idx : Nat)
  | skolem (idx : Nat)
  | app (fn : Name) (args : Array Term)
  deriving BEq, Hashable, Repr, Inhabited

namespace Term

/-- Total structural comparison on `Lean.Name` (tie-breaks identical `toString` representations
    via `Name.quickCmp`, guaranteeing strict antisymmetry and ground-totality). -/
def cmpNameTotal (f g : Name) : Ordering :=
  match compare f.toString g.toString with
  | .eq   => Name.quickCmp f g
  | other => other

def isVar : Term → Bool
  | .var _ => true
  | _      => false

/-- Total AST node count (each operator/constant/Skolem node and each variable leaf = 1). -/
partial def size : Term → Nat
  | .var _      => 1
  | .skolem _   => 1
  | .app _ args => args.foldl (fun acc t => acc + t.size) 1

/-- Collect distinct variable indices in left-to-right order of first appearance. -/
partial def vars : Term → Array Nat
  | .var i      => #[i]
  | .skolem _   => #[]
  | .app _ args =>
    args.foldl (fun acc t =>
      t.vars.foldl (fun a v => if a.contains v then a else a.push v) acc) #[]

/-- Count occurrences of variable `v` in `t`. -/
partial def countVar (v : Nat) : Term → Nat
  | .var i      => if i == v then 1 else 0
  | .skolem _   => 0
  | .app _ args => args.foldl (fun acc a => acc + a.countVar v) 0

/-- Maximum variable index occurring in `t`, or `0` if ground. -/
partial def maxVar : Term → Nat
  | .var i      => i
  | .skolem _   => 0
  | .app _ args => args.foldl (fun acc a => max acc a.maxVar) 0

/-- Shift all variable indices by `delta`. -/
partial def shiftVars (delta : Nat) : Term → Term
  | .var i      => .var (i + delta)
  | .skolem i   => .skolem i
  | .app f args => .app f (args.map (·.shiftVars delta))

/-- Apply a total substitution function `f : Nat → Term`. -/
partial def substFn (f : Nat → Term) : Term → Term
  | .var i      => f i
  | .skolem i   => .skolem i
  | .app g args => .app g (args.map (·.substFn f))

/-- Apply a partial substitution array (`none` acts as identity). -/
def substArr (env : Array (Option Term)) (t : Term) : Term :=
  t.substFn fun i =>
    if h : i < env.size then
      match env[i] with
      | some v => v
      | none   => .var i
    else
      .var i

/-- Check whether variable `v` occurs anywhere in `t`. -/
partial def occursIn (v : Nat) : Term → Bool
  | .var i      => i == v
  | .skolem _   => false
  | .app _ args => args.any (·.occursIn v)

/-- Replace the subterm at `path` inside `t` with `replacement`. -/
partial def replaceAt (t : Term) (path : List Nat) (replacement : Term) : Term :=
  match path, t with
  | [], _ => replacement
  | idx :: rest, .app f args =>
    if h : idx < args.size then
      .app f (args.set idx (replaceAt args[idx] rest replacement))
    else
      t
  | _ :: _, .var _ => t
  | _ :: _, .skolem _ => t

/-- Strict structural total order on terms for deterministic canonicalization. -/
partial def cmp : Term → Term → Ordering
  | .var i, .var j => compare i j
  | .var _, .skolem _ => .lt
  | .var _, .app _ _ => .lt
  | .skolem _, .var _ => .gt
  | .skolem i, .skolem j => compare i j
  | .skolem _, .app _ _ => .lt
  | .app _ _, .var _ => .gt
  | .app _ _, .skolem _ => .gt
  | .app f xs, .app g ys =>
    match cmpNameTotal f g with
    | .eq =>
      match compare xs.size ys.size with
      | .eq =>
        Id.run do
          for i in [:xs.size] do
            let c := cmp xs[i]! ys[i]!
            if c != .eq then return c
          return .eq
      | other => other
    | other => other

end Term

/-- Declared base equational axiom captured verbatim from the sandbox. -/
structure BaseAxiomInfo where
  name       : Name
  numBinders : Nat
  lhs        : Term
  rhs        : Term
  deriving Repr, Inhabited

/-- Algebraic signature auto-discovered from the sandbox namespace. -/
structure SandboxSig where
  carrier    : Name
  ops        : Array (Name × Nat)
  baseAxioms : Array BaseAxiomInfo
  unaryZero? : Option Name -- unique unary op eligible for KBO weight 0 & top precedence
  const0?    : Option Name -- first 0-ary constant if any (used to ground ghost vars)
  deriving Repr, Inhabited

/-- Alpha- and symmetry-canonicalized equational statement `lhs = rhs`. -/
structure CanonEq where
  lhs     : Term
  rhs     : Term
  numVars : Nat
  deriving BEq, Hashable, Repr, Inhabited

namespace CanonEq

def astSize (eq : CanonEq) : Nat :=
  eq.lhs.size + eq.rhs.size

def cmp (a b : CanonEq) : Ordering :=
  match Term.cmp a.lhs b.lhs with
  | .eq => Term.cmp a.rhs b.rhs
  | other => other

end CanonEq

/-- One elementary base-axiom rewrite step `before = after`. -/
structure ProofStep where
  axiomIdx : Nat
  inv      : Bool
  path     : List Nat
  args     : Array Term
  before   : Term
  after    : Term
  deriving Repr, Inhabited

/-- A flat, cycle-cut chain of elementary base-axiom steps. -/
abbrev ProofChain := Array ProofStep

/-- An equational theorem in the term-level completion engine. -/
structure TermEq where
  lhs           : Term
  rhs           : Term
  chain         : ProofChain
  oriented      : Bool
  isBase        : Bool := false
  baseIdx?      : Option Nat := none
  age           : Nat := 0
  utility       : Nat := 0
  needsDummyVar : Bool := false
  deriving Inhabited

/-- A reconstructed, kernel-checked, axiom-audited theorem ready for emission. -/
structure RankedThm where
  canon          : CanonEq
  proof          : Expr
  type           : Expr
  proofSteps     : Nat
  utility        : Nat
  score          : Float
  needsDummyVar  : Bool
  verifiedAxioms : Array Name
  deriving Inhabited

/-- Summary statistics from a TabulaRasa discovery run. -/
structure ExploreReport where
  sig                : SandboxSig
  completionSteps    : Nat
  superpositions     : Nat
  certifiedConfluent : Bool
  totalPooled        : Nat
  shortestUpdates    : Nat
  activeRuleCount    : Nat
  rejectedSubsumed   : Nat
  rejectedRewrite    : Nat
  rejectedSimp       : Nat
  rewriteTierCount   : Nat
  novelCount         : Nat
  topTheorems        : Array RankedThm

/-! ### Knuth-Bendix Order (KBO) — Admissible, Ground-Total, Terminating -/

/-- KBO symbol weight: 0 for the unique unary max-precedence symbol (when present),
    1 for all other symbols, constants, Skolem constants, and variables. -/
private def kboSymWeight (sig : SandboxSig) (fn : Name) : Nat :=
  if sig.unaryZero? == some fn then 0 else 1

/-- KBO term weight. -/
private partial def kboWeight (sig : SandboxSig) : Term → Nat
  | .var _      => 1
  | .skolem _   => 1
  | .app f args =>
    args.foldl (fun acc a => acc + kboWeight sig a) (kboSymWeight sig f)

/-- KBO symbol precedence: unique weight-0 unary symbol highest, then signature ops by
    higher arity then total structural name comparison (`Term.cmpNameTotal`). -/
private def kboPrecCmp (sig : SandboxSig) (f g : Name) (fArity gArity : Nat) : Ordering :=
  if f == g then .eq
  else if sig.unaryZero? == some f then .gt
  else if sig.unaryZero? == some g then .lt
  else
    match compare fArity gArity with
    | .eq   => Term.cmpNameTotal f g
    | other => other

/-- Check the KBO variable balance condition: `∀ v, countVar v s ≥ countVar v t`. -/
private def kboVarDominates (s t : Term) : Bool :=
  t.vars.all fun v => s.countVar v >= t.countVar v

/-- Strict Knuth-Bendix Order `s >_KBO t`.
    Guaranteed well-founded, stable under substitution, monotonic under contexts, and
    strictly total on ground terms (including ground `.skolem` terms and distinct `Lean.Name`s
    with identical printed representations). -/
partial def kboGt (sig : SandboxSig) (s t : Term) : Bool :=
  if s == t then false
  else if !kboVarDominates s t then false
  else
    let ws := kboWeight sig s
    let wt := kboWeight sig t
    if ws > wt then true
    else if ws < wt then false
    else
      match s, t with
      | .app f xs, .var v =>
        xs.size == 1 && sig.unaryZero? == some f && s.occursIn v
      | .var _, _ => false
      | .skolem _, .var _ => false
      | .skolem _, .app _ _ => false
      | .app _ _, .skolem _ => true
      | .skolem i, .skolem j => i > j
      | .app f xs, .app g ys =>
        match kboPrecCmp sig f g xs.size ys.size with
        | .gt => true
        | .lt => false
        | .eq =>
          Id.run do
            for i in [:min xs.size ys.size] do
              if xs[i]! != ys[i]! then
                return kboGt sig xs[i]! ys[i]!
            return false

/-! ### Flat Proof-Chain Operations & Exact `O(n)` Cycle Cutting -/

/-- Eliminate ALL cycles (including `p · symm p`, `congrArg`-wrapped cancellations,
    and arbitrary multi-step loops `A → B → ... → A`) from a flat proof chain. -/
def cycleCut (chain : ProofChain) : ProofChain := Id.run do
  if chain.isEmpty then return #[]
  let mut out : Array ProofStep := Array.mkEmpty chain.size
  let mut termPos : Std.HashMap Term Nat := {}
  let mut termHist : Array Term := Array.mkEmpty (chain.size + 1)
  let startTerm := chain[0]!.before
  termPos := termPos.insert startTerm 0
  termHist := termHist.push startTerm
  for step in chain do
    if step.before == step.after then
      continue
    match termPos[step.after]? with
    | some prevIdx =>
      while out.size > prevIdx do
        let poppedTerm := termHist.back!
        termHist := termHist.pop
        termPos := termPos.erase poppedTerm
        out := out.pop
    | none =>
      out := out.push step
      termPos := termPos.insert step.after out.size
      termHist := termHist.push step.after
  return out

/-- Invert a proof chain proving `s = t` into one proving `t = s`. -/
def invertChain (chain : ProofChain) : ProofChain := Id.run do
  let mut out : Array ProofStep := Array.mkEmpty chain.size
  for i in [:chain.size] do
    let s := chain[chain.size - 1 - i]!
    out := out.push { s with inv := !s.inv, before := s.after, after := s.before }
  return out

/-- Apply a substitution function `f : Nat → Term` across a proof chain and cycle-cut. -/
def substChainFn (f : Nat → Term) (chain : ProofChain) : ProofChain :=
  let mapped := chain.map fun s => {
    s with
    args   := s.args.map (·.substFn f)
    before := s.before.substFn f
    after  := s.after.substFn f
  }
  cycleCut mapped

/-- Apply a partial substitution array across a proof chain and cycle-cut. -/
def substChainArr (env : Array (Option Term)) (chain : ProofChain) : ProofChain :=
  substChainFn (fun i =>
    if h : i < env.size then (env[i]).getD (.var i) else .var i) chain

/-- Lift a proof chain proving `sub = sub'` into `rootTerm` at `path`. -/
def liftChain (rootTerm : Term) (path : List Nat) (chain : ProofChain) : ProofChain :=
  if path.isEmpty then chain
  else
    chain.map fun s => {
      s with
      path   := path ++ s.path
      before := rootTerm.replaceAt path s.before
      after  := rootTerm.replaceAt path s.after
    }

/-- Concatenate two proof chains and eliminate all cycles immediately. -/
def concatChains (c1 c2 : ProofChain) : ProofChain :=
  if c1.isEmpty then cycleCut c2
  else if c2.isEmpty then cycleCut c1
  else cycleCut (c1 ++ c2)

/-- Verify internal chaining invariant of a proof chain (`lhs → ... → rhs`). -/
def chainEndpointsValid (lhs rhs : Term) (chain : ProofChain) : Bool :=
  if chain.isEmpty then lhs == rhs
  else Id.run do
    if chain[0]!.before != lhs then return false
    if chain.back!.after != rhs then return false
    for i in [:chain.size - 1] do
      if chain[i]!.after != chain[i + 1]!.before then return false
    return true

/-! ### Alpha/Symmetry Canonicalization & Chain Normalization -/

/-- Alpha-canonicalize a `(lhs, rhs)` pair, renaming variables `0, 1, ...` in
    left-to-right order of first appearance. -/
private def alphaCanonPair (lhs rhs : Term) : (Term × Term × Array Nat) :=
  let (lhs', map1) := go lhs #[]
  let (rhs', map2) := go rhs map1
  (lhs', rhs', map2)
where
  go (t : Term) (seen : Array Nat) : Term × Array Nat :=
    match t with
    | .var oldIdx =>
      match seen.idxOf? oldIdx with
      | some newIdx => (.var newIdx, seen)
      | none        => (.var seen.size, seen.push oldIdx)
    | .skolem idx => (.skolem idx, seen)
    | .app f args =>
      Id.run do
        let mut s := seen
        let mut out : Array Term := #[]
        for a in args do
          let (a', s') := go a s
          out := out.push a'
          s := s'
        return (.app f out, s)

/-- Canonicalize `(lhs, rhs)` up to alpha-equivalence and symmetry.
    Deterministically orients sides by `(AST_size, lex_order)` with the larger
    side on the left, returning `(canonEq, flipped, oldVarOrder)`. -/
def canonicalizeEq (lhs rhs : Term) : (CanonEq × Bool × Array Nat) :=
  let (fL, fR, fOrder) := alphaCanonPair lhs rhs
  let (rL, rR, rOrder) := alphaCanonPair rhs lhs
  let fwd : CanonEq := { lhs := fL, rhs := fR, numVars := fOrder.size }
  let rev : CanonEq := { lhs := rL, rhs := rR, numVars := rOrder.size }
  let pickRev :=
    if rev.lhs.size != fwd.lhs.size then
      rev.lhs.size > fwd.lhs.size
    else
      CanonEq.cmp rev fwd == .gt
  if pickRev then
    (rev, true, rOrder)
  else
    (fwd, false, fOrder)

/-- Check if any proof step references a variable index not present in `allowedVars`. -/
private def chainHasGhostVars (allowedVars : Array Nat) (chain : ProofChain) : Bool :=
  chain.any fun s =>
    s.before.vars.any (!allowedVars.contains ·) ||
    s.after.vars.any (!allowedVars.contains ·) ||
    s.args.any (fun a => a.vars.any (!allowedVars.contains ·))

/-- Canonicalize an equation `(lhs, rhs)` together with its `ProofChain`, mapping
    all statement variables cleanly to `0..numVars-1` and grounding any proof-only
    ghost variables to a 0-ary constant (if available) or `var 0`. -/
def canonicalizeWithChain (sig : SandboxSig) (lhs rhs : Term) (chain : ProofChain) :
    (CanonEq × ProofChain × Bool) :=
  let (canon, flipped, oldOrder) := canonicalizeEq lhs rhs
  let orientedChain := if flipped then invertChain chain else chain
  let hasGhost := chainHasGhostVars oldOrder orientedChain
  let ghostFallback : Term :=
    match sig.const0? with
    | some c => .app c #[]
    | none   => .var 0
  let needsDummy := canon.numVars == 0 && hasGhost && sig.const0?.isNone
  let renameMap : Std.HashMap Nat Term := Id.run do
    let mut m : Std.HashMap Nat Term := {}
    for i in [:oldOrder.size] do
      m := m.insert oldOrder[i]! (.var i)
    return m
  let cleanChain := substChainFn (fun v => (renameMap[v]?).getD ghostFallback) orientedChain
  (canon, cleanChain, needsDummy)

/-! ### First-Order Pattern Matching, Unification, Subsumption & Congruence -/

/-- One-way pattern matching `pat` against `tgt`. -/
private partial def matchTerm (pat tgt : Term) (env : Array (Option Term)) :
    Option (Array (Option Term)) :=
  match pat with
  | .var i =>
    if h : i < env.size then
      match env[i] with
      | none      => some (env.set i (some tgt))
      | some prev => if prev == tgt then some env else none
    else
      none
  | .skolem i =>
    match tgt with
    | .skolem j => if i == j then some env else none
    | _         => none
  | .app f pArgs =>
    match tgt with
    | .app g tArgs =>
      if f == g && pArgs.size == tArgs.size then
        Id.run do
          let mut cur := env
          for i in [:pArgs.size] do
            match matchTerm pArgs[i]! tArgs[i]! cur with
            | some next => cur := next
            | none      => return none
          return some cur
      else
        none
    | _ => none

/-- Match equation `(eL, eR)` against `(tL, tR)` in either orientation, returning `(env, flipped)`. -/
private def matchEqPair (eL eR tL tR : Term) (numVars : Nat) :
    Option (Array (Option Term) × Bool) :=
  let init : Array (Option Term) := Array.replicate numVars none
  match matchTerm eL tL init >>= matchTerm eR tR with
  | some env => some (env, false)
  | none =>
    match matchTerm eL tR init >>= matchTerm eR tL with
    | some env => some (env, true)
    | none     => none

/-- Check whether `general` matches `(tL, tR)` in either orientation under some substitution `σ`. -/
def matchesPair (general : CanonEq) (tL tR : Term) : Bool :=
  (matchEqPair general.lhs general.rhs tL tR general.numVars).isSome

/-- True iff `specific` is a substitution instance of `general` (either orientation). -/
def subsumes (general specific : CanonEq) : Bool :=
  matchesPair general specific.lhs specific.rhs

/-- Multi-argument congruence decomposition:
    True iff `l = r` follows purely from `accepted` by matching heads and
    decomposing across ANY number of differing arguments. -/
partial def isCongruenceDecomposable (accepted : Array CanonEq) (l r : Term) : Bool :=
  if l == r then true
  else if accepted.any (fun a => matchesPair a l r) then true
  else
    match l, r with
    | .app f lArgs, .app g rArgs =>
      if f == g && lArgs.size == rArgs.size then
        Id.run do
          for i in [:lArgs.size] do
            if !isCongruenceDecomposable accepted lArgs[i]! rArgs[i]! then
              return false
          return true
      else
        false
    | _, _ => false

/-- Dereference a term under a Robinson unification substitution array. -/
private partial def derefTerm (env : Array (Option Term)) (t : Term) : Term :=
  match t with
  | .var i =>
    if h : i < env.size then
      match env[i] with
      | some next => derefTerm env next
      | none      => .var i
    else
      .var i
  | .skolem i => .skolem i
  | .app f args => .app f (args.map (derefTerm env))

/-- First-order Robinson unification with occurs check. -/
private partial def unifyAux (s t : Term) (env : Array (Option Term)) :
    Option (Array (Option Term)) :=
  let s' := derefTerm env s
  let t' := derefTerm env t
  if s' == t' then some env
  else
    match s', t' with
    | .var i, rhs =>
      if rhs.occursIn i then none
      else if h : i < env.size then some (env.set i (some rhs))
      else none
    | lhs, .var j =>
      if lhs.occursIn j then none
      else if h : j < env.size then some (env.set j (some lhs))
      else none
    | .skolem i, .skolem j =>
      if i == j then some env else none
    | .skolem _, .app _ _ => none
    | .app _ _, .skolem _ => none
    | .app f xs, .app g ys =>
      if f == g && xs.size == ys.size then
        Id.run do
          let mut cur := env
          for i in [:xs.size] do
            match unifyAux xs[i]! ys[i]! cur with
            | some next => cur := next
            | none      => return none
          return some cur
      else
        none

/-- Unify `s` and `t` over variable indices `0 .. totalVars - 1`, returning a fully
    resolved substitution array. -/
private def unifyTerms (s t : Term) (totalVars : Nat) : Option (Array (Option Term)) := do
  let env ← unifyAux s t (Array.replicate totalVars none)
  return (Array.range totalVars).map fun i => some (derefTerm env (.var i))

/-- Enumerate all non-variable subterms of `t`, returning `(path, subterm)`. -/
private partial def collectNonVarSubterms (t : Term) (path : List Nat := []) :
    Array (List Nat × Term) :=
  match t with
  | .var _ => #[]
  | .skolem _ => #[]
  | .app _ args => Id.run do
    let mut out : Array (List Nat × Term) := #[(path, t)]
    for i in [:args.size] do
      out := out ++ collectNonVarSubterms args[i]! (path ++ [i])
    return out

/-! ### Alpha-Invariant Parameterized Independence Rules & Proof-Carrying Normalization -/

/-- A proof-carrying rewrite rule `pat → repl` (either strict KBO or parameterized independence). -/
private structure ActiveRule where
  id            : Nat
  pat           : Term
  repl          : Term
  numVars       : Nat
  chain         : ProofChain
  isWildcard    : Bool := false -- true for `P(x⃗; y⃗) = P(z⃗; y⃗)` parameterized independence laws
  rightOnlyVars : Array Nat := #[]
  deriving Inhabited

/-- Detect whether `lhs = rhs` is a parameterized independence rule `P(x⃗; y⃗) = P(z⃗; y⃗)`
    (generalizing constant-pattern laws `op x x = op y y` to shared-parameter laws such as
    Tarski's `op x (op (op x y) z) = op w (op (op w y) z)` or argument-dropping laws
    `t x y z = t x w z`). Returns `some rightOnlyVars` if valid. -/
def parameterizedIndepRightVars? (lhs rhs : Term) : Option (Array Nat) :=
  if lhs.isVar || rhs.isVar then none
  else
    let lv := lhs.vars
    let rv := rhs.vars
    let leftOnly := lv.filter (!rv.contains ·)
    let rightOnly := rv.filter (!lv.contains ·)
    if leftOnly.isEmpty || leftOnly.size != rightOnly.size then none
    else
      -- Check that replacing `leftOnly[k] ↦ rightOnly[k]` turns `lhs` into `rhs` identically
      let mappedLhs := lhs.substFn fun v =>
        match leftOnly.idxOf? v with
        | some k => .var rightOnly[k]!
        | none   => .var v
      if mappedLhs == rhs then some rightOnly else none

/-- True iff `lhs = rhs` is a pure constant-pattern law (no shared vars, e.g. `op x x = op y y`). -/
def isPureWildcardConstEq (lhs rhs : Term) : Bool :=
  if lhs.isVar || rhs.isVar then false
  else
    let lv := lhs.vars
    let rv := rhs.vars
    if lv.isEmpty || lv.size != rv.size || lv.any (rv.contains ·) then false
    else (parameterizedIndepRightVars? lhs rhs).isSome

/-- Build an `ActiveRule` from an equation if it is strict KBO-oriented OR a
    parameterized independence rule. -/
private def mkActiveRule? (sig : SandboxSig) (id : Nat) (eq : TermEq) : Option ActiveRule :=
  let lVars := eq.lhs.vars
  let rVars := eq.rhs.vars
  if kboGt sig eq.lhs eq.rhs && !eq.lhs.isVar && rVars.all (lVars.contains ·) then
    let numV := max eq.lhs.maxVar eq.rhs.maxVar + 1
    some { id, pat := eq.lhs, repl := eq.rhs, numVars := numV, chain := eq.chain }
  else if kboGt sig eq.rhs eq.lhs && !eq.rhs.isVar && lVars.all (rVars.contains ·) then
    let numV := max eq.lhs.maxVar eq.rhs.maxVar + 1
    some { id, pat := eq.rhs, repl := eq.lhs, numVars := numV, chain := invertChain eq.chain }
  else if let some rOnly := parameterizedIndepRightVars? eq.lhs eq.rhs then
    let numV := max eq.lhs.maxVar eq.rhs.maxVar + 1
    some {
      id, pat := eq.lhs, repl := eq.rhs, numVars := numV, chain := eq.chain
      isWildcard := true, rightOnlyVars := rOnly
    }
  else
    none

/-- Try applying one `ActiveRule` at the root of `t` with fresh anchor `anchor` (for wildcard rules). -/
private def applyActiveRuleRoot (rule : ActiveRule) (anchor : Term) (t : Term) :
    Option (Term × ProofChain) :=
  let init : Array (Option Term) := Array.replicate rule.numVars none
  match matchTerm rule.pat t init with
  | some env =>
    if !rule.isWildcard then
      let t' := rule.repl.substArr env
      if t' == t then none
      else some (t', substChainArr env rule.chain)
    else Id.run do
      let mut fullEnv := env
      for rv in rule.rightOnlyVars do
        if h : rv < fullEnv.size then
          fullEnv := fullEnv.set rv (some anchor)
      let t' := rule.repl.substArr fullEnv
      if t' == t then return none
      else return some (t', substChainArr fullEnv rule.chain)
  | none => none

/-- Bottom-up single normalization step using `rules`. -/
private partial def reduceOnceWithProof (rules : Array ActiveRule) (anchor : Term)
    (t : Term) : Option (Term × ProofChain × Nat) := Id.run do
  match t with
  | .var _ => pure ()
  | .skolem _ => pure ()
  | .app f args =>
    for i in [:args.size] do
      if let some (a', c', rid) := reduceOnceWithProof rules anchor args[i]! then
        let t' := .app f (args.set! i a')
        return some (t', liftChain t [i] c', rid)
  for r in rules do
    if let some (t', c') := applyActiveRuleRoot r anchor t then
      return some (t', c', r.id)
  return none

/-- Proof-carrying normalization of `t` under `(kboRules, wildRules)`:
    Always exhausts strict KBO rules BEFORE firing any parameterized-independence rule,
    preventing premature wildcard collapses from disrupting non-linear KBO matches and
    preserving alpha-invariance. Returns `(nf, proofChain, firedRuleIds, fuelExhausted)`. -/
private def normalizeSplitWithProof (kboRules wildRules : Array ActiveRule) (anchor : Term)
    (t : Term) (fuel : Nat := 128) : (Term × ProofChain × Array Nat × Bool) :=
  go fuel t #[] #[]
where
  go (f : Nat) (cur : Term) (accChain : ProofChain) (fired : Array Nat) :
      (Term × ProofChain × Array Nat × Bool) :=
    match f with
    | 0 => (cur, accChain, fired, true)
    | f' + 1 =>
      match reduceOnceWithProof kboRules anchor cur with
      | some (next, stepC, rid) =>
        let fired' := if fired.contains rid then fired else fired.push rid
        go f' next (concatChains accChain stepC) fired'
      | none =>
        if wildRules.isEmpty then (cur, accChain, fired, false)
        else
          match reduceOnceWithProof wildRules anchor cur with
          | some (next, stepC, rid) =>
            let fired' := if fired.contains rid then fired else fired.push rid
            go f' next (concatChains accChain stepC) fired'
          | none => (cur, accChain, fired, false)

/-- Pick an alpha-invariant fresh anchor for normalizing `(lhs, rhs)`:
    either a 0-ary constant in `sig` or a fresh variable index strictly larger than
    every variable occurring in `lhs` and `rhs`. -/
private def freshAnchorForPair (sig : SandboxSig) (lhs rhs : Term) : Term :=
  match sig.const0? with
  | some c => .app c #[]
  | none   => .var (max lhs.maxVar rhs.maxVar + 1)

/-- Normalize BOTH sides of `(lhs, rhs)` with `(kboRules, wildRules)`, returning
    `(nfL, nfR, fullChain, firedIds, fuelExhausted)`. -/
private def normalizeEqWithProof (sig : SandboxSig) (kboRules wildRules : Array ActiveRule)
    (lhs rhs : Term) (chain : ProofChain) (fuel : Nat := 128) :
    (Term × Term × ProofChain × Array Nat × Bool) :=
  let anchor := freshAnchorForPair sig lhs rhs
  let (nfL, cL, firedL, exhL) := normalizeSplitWithProof kboRules wildRules anchor lhs fuel
  let (nfR, cR, firedR, exhR) := normalizeSplitWithProof kboRules wildRules anchor rhs fuel
  let fullChain := concatChains (invertChain cL) (concatChains chain cR)
  let fired := firedR.foldl (fun acc id => if acc.contains id then acc else acc.push id) firedL
  (nfL, nfR, fullChain, fired, exhL || exhR)

/-! ### Ground-Skolemized Ordered Rewriting (Unfailing Completion Decision Procedure) -/

/-- A non-KBO-oriented active equation usable dynamically in whichever direction
    strictly decreases KBO on a ground Skolemized instance. -/
private structure OrderedEqRule where
  lhs     : Term
  rhs     : Term
  numVars : Nat
  chain   : ProofChain
  deriving Inhabited

private partial def skolemizeTerm : Term → Term
  | .var i      => .skolem i
  | .skolem i   => .skolem i
  | .app f args => .app f (args.map skolemizeTerm)

private partial def unskolemizeTerm (anchorFallback : Term) (anchorSkolemId : Nat) : Term → Term
  | .var i      => .var i
  | .skolem idx => if idx == anchorSkolemId then anchorFallback else .var idx
  | .app f args => .app f (args.map (unskolemizeTerm anchorFallback anchorSkolemId))

private def unskolemizeChain (anchorFallback : Term) (anchorSkolemId : Nat) (chain : ProofChain) :
    ProofChain :=
  let mapped := chain.map fun s => {
    s with
    args   := s.args.map (unskolemizeTerm anchorFallback anchorSkolemId)
    before := unskolemizeTerm anchorFallback anchorSkolemId s.before
    after  := unskolemizeTerm anchorFallback anchorSkolemId s.after
  }
  cycleCut mapped

private def applyOrderedEqRoot (sig : SandboxSig) (r : OrderedEqRule) (t : Term) :
    Option (Term × ProofChain) :=
  let init : Array (Option Term) := Array.replicate r.numVars none
  -- Try `lhs → rhs` if ground-decreasing in KBO
  let tryDir (pat repl : Term) (ch : ProofChain) : Option (Term × ProofChain) :=
    if pat.isVar then none
    else
      let pVars := pat.vars
      if !repl.vars.all (pVars.contains ·) then none
      else
        match matchTerm pat t init with
        | some env =>
          let t' := repl.substArr env
          if kboGt sig t t' then some (t', substChainArr env ch) else none
        | none => none
  match tryDir r.lhs r.rhs r.chain with
  | some res => some res
  | none     => tryDir r.rhs r.lhs (invertChain r.chain)

private partial def reduceOnceGroundOrdered (sig : SandboxSig) (kboRules : Array ActiveRule)
    (ordRules : Array OrderedEqRule) (anchor : Term) (t : Term) : Option (Term × ProofChain) := Id.run do
  match t with
  | .var _ => pure ()
  | .skolem _ => pure ()
  | .app f args =>
    for i in [:args.size] do
      if let some (a', c') := reduceOnceGroundOrdered sig kboRules ordRules anchor args[i]! then
        return some (.app f (args.set! i a'), liftChain t [i] c')
  for r in kboRules do
    if let some (t', c') := applyActiveRuleRoot r anchor t then
      return some (t', c')
  for o in ordRules do
    if let some (t', c') := applyOrderedEqRoot sig o t then
      return some (t', c')
  return none

private def normalizeGroundOrdered (sig : SandboxSig) (kboRules wildRules : Array ActiveRule)
    (ordRules : Array OrderedEqRule) (anchor : Term) (t : Term) (fuel : Nat := 256) :
    (Term × ProofChain × Bool) :=
  go fuel t #[]
where
  go (f : Nat) (cur : Term) (accChain : ProofChain) : (Term × ProofChain × Bool) :=
    match f with
    | 0 => (cur, accChain, true)
    | f' + 1 =>
      match reduceOnceGroundOrdered sig kboRules ordRules anchor cur with
      | some (next, stepC) => go f' next (concatChains accChain stepC)
      | none =>
        if wildRules.isEmpty then (cur, accChain, false)
        else
          match reduceOnceWithProof wildRules anchor cur with
          | some (next, stepC, _) => go f' next (concatChains accChain stepC)
          | none => (cur, accChain, false)

/-! ### Exact Bounded ≤ 2-Step Bidirectional Rewrite Check -/

private structure SimpleRule where
  pat           : Term
  repl          : Term
  numVars       : Nat
  isWildcard    : Bool := false
  rightOnlyVars : Array Nat := #[]
  deriving Inhabited

private def simpleRulesFromEq (eq : CanonEq) : Array SimpleRule := Id.run do
  let mut out : Array SimpleRule := #[]
  if let some rOnly := parameterizedIndepRightVars? eq.lhs eq.rhs then
    out := out.push {
      pat := eq.lhs, repl := eq.rhs, numVars := eq.numVars
      isWildcard := true, rightOnlyVars := rOnly
    }
    return out
  let lVars := eq.lhs.vars
  let rVars := eq.rhs.vars
  if !eq.lhs.isVar && rVars.all (lVars.contains ·) then
    out := out.push { pat := eq.lhs, repl := eq.rhs, numVars := eq.numVars }
  if !eq.rhs.isVar && lVars.all (rVars.contains ·) then
    out := out.push { pat := eq.rhs, repl := eq.lhs, numVars := eq.numVars }
  return out

private def applySimpleRuleRoot (r : SimpleRule) (anchor : Term) (t : Term) : Option Term :=
  let init : Array (Option Term) := Array.replicate r.numVars none
  match matchTerm r.pat t init with
  | some env =>
    if !r.isWildcard then
      let t' := r.repl.substArr env
      if t' == t then none else some t'
    else Id.run do
      let mut fullEnv := env
      for rv in r.rightOnlyVars do
        if h : rv < fullEnv.size then
          fullEnv := fullEnv.set rv (some anchor)
      let t' := r.repl.substArr fullEnv
      if t' == t then return none else return some t'
  | none => none

private partial def reduceOnceSimple (redRules : Array SimpleRule) (anchor : Term) (t : Term) :
    Option Term := Id.run do
  match t with
  | .var _ => pure ()
  | .skolem _ => pure ()
  | .app f args =>
    for i in [:args.size] do
      if let some a' := reduceOnceSimple redRules anchor args[i]! then
        return some (.app f (args.set! i a'))
  for r in redRules do
    if let some t' := applySimpleRuleRoot r anchor t then
      return some t'
  return none

private def normalizeSimpleSplit (kboRules wildRules : Array SimpleRule) (anchor : Term)
    (t : Term) (fuel : Nat := 64) : Term :=
  match fuel with
  | 0 => t
  | f' + 1 =>
    match reduceOnceSimple kboRules anchor t with
    | some t' => normalizeSimpleSplit kboRules wildRules anchor t' f'
    | none =>
      if wildRules.isEmpty then t
      else
        match reduceOnceSimple wildRules anchor t with
        | some t' => normalizeSimpleSplit kboRules wildRules anchor t' f'
        | none    => t

private partial def oneStepSimple (rules : Array SimpleRule) (anchor : Term) (t : Term) :
    Array Term := Id.run do
  let mut out : Array Term := #[]
  for r in rules do
    if let some t' := applySimpleRuleRoot r anchor t then
      out := out.push t'
  match t with
  | .var _ => pure ()
  | .skolem _ => pure ()
  | .app f args =>
    for i in [:args.size] do
      for c' in oneStepSimple rules anchor args[i]! do
        out := out.push (.app f (args.set! i c'))
  return out

private def derivableInBoundedSteps (allRules kboRules wildRules : Array SimpleRule)
    (anchor : Term) (l r : Term) : Bool := Id.run do
  if l == r then return true
  let nfL := normalizeSimpleSplit kboRules wildRules anchor l
  let nfR := normalizeSimpleSplit kboRules wildRules anchor r
  if nfL == nfR then return true
  let s1L := oneStepSimple allRules anchor l
  let mut setL : Std.HashSet Term := {}
  for t in s1L do
    if t == r then return true
    setL := setL.insert t
  let s1R := oneStepSimple allRules anchor r
  let mut setR : Std.HashSet Term := {}
  for t in s1R do
    if t == l || setL.contains t then return true
    setR := setR.insert t
  for m in setL do
    for t2 in oneStepSimple allRules anchor m do
      if t2 == r then return true
  for m in setR do
    for t2 in oneStepSimple allRules anchor m do
      if t2 == l then return true
  let s1NfL := oneStepSimple allRules anchor nfL
  let mut setNfL : Std.HashSet Term := {}
  for t in s1NfL do
    let nt := normalizeSimpleSplit kboRules wildRules anchor t
    if nt == nfR then return true
    setNfL := setNfL.insert nt
  let s1NfR := oneStepSimple allRules anchor nfR
  for t in s1NfR do
    let nt := normalizeSimpleSplit kboRules wildRules anchor t
    if nt == nfL || setNfL.contains nt then return true
  return false

/-! ### Sandbox Auto-Discovery & `MetaM` Proof Reconstruction -/

private def opArity? (carrier : Name) (ty : Expr) : Option Nat :=
  go ty 0
where
  go (e : Expr) (acc : Nat) : Option Nat :=
    match e with
    | .const n _ => if n == carrier then some acc else none
    | .forallE _ dom body _ =>
      if dom.isConstOf carrier && !body.hasLooseBVars then
        go body (acc + 1)
      else
        none
    | _ => none

private partial def exprToTermFVars (opNames : Array Name) (fvars : Array Expr) (e : Expr) :
    Option Term :=
  match fvars.idxOf? e with
  | some idx => some (.var idx)
  | none =>
    let fn := e.getAppFn
    let args := e.getAppArgs
    match fn with
    | .const n _ =>
      if opNames.contains n then
        Id.run do
          let mut tArgs : Array Term := Array.mkEmpty args.size
          for a in args do
            match exprToTermFVars opNames fvars a with
            | some ta => tArgs := tArgs.push ta
            | none    => return none
          return some (.app n tArgs)
      else
        none
    | _ => none

/-- Strictly discover the carrier, all operations/constants, and all equational base
    axioms inside `sandboxNamespace`. Throws an error on multiple carriers or any
    unrecognized axiom declaration (never silently skips). -/
def discoverSandbox (sandboxNamespace : Name) : MetaM SandboxSig := do
  let env ← getEnv
  let mut carrier? : Option Name := none
  let mut otherAxioms : Array (Name × Expr) := #[]
  for (name, cinfo) in env.constants.map₁ do
    if sandboxNamespace.isPrefixOf name then
      match cinfo with
      | .axiomInfo info =>
        if info.type == .sort (.succ .zero) then
          if let some prev := carrier? then
            if prev != name then
              throwError "Multiple carrier types (`{prev}` and `{name}`) found in `{sandboxNamespace}`"
          carrier? := some name
        else
          otherAxioms := otherAxioms.push (name, info.type)
      | _ => pure ()
  for (name, cinfo) in env.constants.map₂ do
    if sandboxNamespace.isPrefixOf name then
      match cinfo with
      | .axiomInfo info =>
        if info.type == .sort (.succ .zero) then
          if let some prev := carrier? then
            if prev != name then
              throwError "Multiple carrier types (`{prev}` and `{name}`) found in `{sandboxNamespace}`"
          carrier? := some name
        else
          otherAxioms := otherAxioms.push (name, info.type)
      | _ => pure ()
  let some carrier := carrier?
    | throwError "No carrier `axiom α : Type` found in namespace `{sandboxNamespace}`"
  let mut byName : Std.HashMap Name Expr := {}
  for (n, ty) in otherAxioms do
    byName := byName.insert n ty
  let sortedNames := byName.toArray.qsort (fun a b => Term.cmpNameTotal a.1 b.1 == .lt)
  let mut ops : Array (Name × Nat) := #[]
  let mut eqDecls : Array (Name × Expr) := #[]
  for (name, ty) in sortedNames do
    if let some arity := opArity? carrier ty then
      ops := ops.push (name, arity)
    else
      eqDecls := eqDecls.push (name, ty)
  let opNames := ops.map (·.1)
  let mut baseAxioms : Array BaseAxiomInfo := #[]
  for (name, ty) in eqDecls do
    let parsed? ← forallTelescope ty fun fvars body => do
      for fv in fvars do
        let fvTy ← inferType fv
        if !fvTy.isConstOf carrier then return none
      let some (eqTy, lhsE, rhsE) := body.eq? | return none
      if !eqTy.isConstOf carrier then return none
      let some lhsT := exprToTermFVars opNames fvars lhsE | return none
      let some rhsT := exprToTermFVars opNames fvars rhsE | return none
      return some { name, numBinders := fvars.size, lhs := lhsT, rhs := rhsT }
    match parsed? with
    | some axInfo => baseAxioms := baseAxioms.push axInfo
    | none =>
      throwError "Unrecognized axiom `{name}` in `{sandboxNamespace}` (expected carrier, `α → ... → α` op, or `∀ x : α, lhs = rhs`)"
  if baseAxioms.isEmpty then
    throwError "No equational axioms found in namespace `{sandboxNamespace}`"
  let unaryOps := ops.filter (·.2 == 1)
  let unaryZero? := if unaryOps.size == 1 then some unaryOps[0]!.1 else none
  let const0? := (ops.find? (·.2 == 0)).map (·.1)
  return { carrier, ops, baseAxioms, unaryZero?, const0? }

private def leafNameStr : Name → String
  | .str _ s => s
  | n        => n.toString

/-- Pretty binder names for universally quantified carrier variables, skipping any
    name in `avoid` (such as an operation or constant named `x`) to prevent binder capture. -/
def varBinderNameAvoiding (avoid : Array String) (i : Nat) : Name := Id.run do
  let pool := #["x", "y", "z", "w", "u", "v", "a", "b", "c", "d"]
  let mut count := 0
  let mut idx := 0
  while true do
    let cand := if h : idx < pool.size then pool[idx] else s!"x{idx}"
    if !avoid.contains cand then
      if count == i then return Name.mkSimple cand
      count := count + 1
    idx := idx + 1
  return Name.mkSimple s!"x{i}"

/-- Pretty binder names for universally quantified carrier variables. -/
def varBinderName (i : Nat) : Name :=
  varBinderNameAvoiding #[] i

private def sigAvoidNames (sig : SandboxSig) : Array String := Id.run do
  let mut out : Array String := #[sig.carrier.toString, leafNameStr sig.carrier]
  for (n, _) in sig.ops do
    out := out.push n.toString |>.push (leafNameStr n)
  for a in sig.baseAxioms do
    out := out.push a.name.toString |>.push (leafNameStr a.name)
  return out

private partial def termToExpr (fvars : Array Expr) : Term → MetaM Expr
  | .var i =>
    if h : i < fvars.size then pure fvars[i]
    else throwError "Variable index {i} out of bounds (binders = {fvars.size})"
  | .skolem i =>
    throwError "Unexpected residual Skolem constant #{i} during proof reconstruction"
  | .app f args => do
    let argExprs ← args.mapM (termToExpr fvars)
    return mkAppN (mkConst f) argExprs

private partial def liftProofAlongPath (root : Expr) (path : List Nat) (pf : Expr) : MetaM Expr := do
  match path with
  | [] => return pf
  | idx :: rest =>
    let fn := root.getAppFn
    let args := root.getAppArgs
    if h : idx < args.size then
      let innerPf ← liftProofAlongPath args[idx] rest pf
      let prefixFn := mkAppN fn (args.extract 0 idx)
      let mut lifted ← mkAppM ``congrArg #[prefixFn, innerPf]
      for j in [idx + 1 : args.size] do
        lifted ← mkAppM ``congrFun #[lifted, args[j]!]
      return lifted
    else
      throwError "Invalid subterm path index {idx}"

/-- Reconstruct a closed, kernel-checked Lean 4 `Expr` proof term from a flat `ProofChain`
    AND verify `isDefEq` against the independently constructed expected statement
    `∀ ..., canon.lhs = canon.rhs`! -/
def reconstructProof (sig : SandboxSig) (canon : CanonEq) (chain : ProofChain)
    (needsDummyVar : Bool) : MetaM (Expr × Expr) := do
  let numBinders := if needsDummyVar && canon.numVars == 0 then 1 else canon.numVars
  let carrierExpr := mkConst sig.carrier
  let avoid := sigAvoidNames sig
  let declInfos : Array (Name × (Array Expr → MetaM Expr)) :=
    (Array.range numBinders).map fun i => (varBinderNameAvoiding avoid i, fun _ => pure carrierExpr)
  withLocalDeclsD declInfos fun fvars => do
    let expectedBody ← mkEq (← termToExpr fvars canon.lhs) (← termToExpr fvars canon.rhs)
    let expectedType ← mkForallFVars fvars expectedBody
    let bodyProof ←
      if chain.isEmpty then
        mkAppM ``Eq.refl #[← termToExpr fvars canon.lhs]
      else
        let mut acc? : Option Expr := none
        for step in chain do
          if h : step.axiomIdx < sig.baseAxioms.size then
            let axInfo := sig.baseAxioms[step.axiomIdx]
            let argExprs ← step.args.mapM (termToExpr fvars)
            let mut stepPf := mkAppN (mkConst axInfo.name) argExprs
            if step.inv then
              stepPf ← mkAppM ``Eq.symm #[stepPf]
            let beforeExpr ← termToExpr fvars step.before
            let lifted ← liftProofAlongPath beforeExpr step.path stepPf
            acc? ← match acc? with
              | none      => pure (some lifted)
              | some prev => pure (some (← mkAppM ``Eq.trans #[prev, lifted]))
          else
            throwError "Invalid base axiom index {step.axiomIdx}"
        match acc? with
        | some p => pure p
        | none   => mkAppM ``Eq.refl #[← termToExpr fvars canon.lhs]
    let closedProof ← mkLambdaFVars fvars bodyProof
    let closedType ← inferType closedProof
    if !(← isDefEq closedType expectedType) then
      throwError "SOUNDNESS ERROR: reconstructed proof type `{closedType}` does not match expected target `{expectedType}`"
    Meta.check closedProof
    return (closedProof, expectedType)

/-! ### Hard Soundness: Synchronous Kernel & Axiom Audit (`Elab.async := false`) -/

private def standardLeanAxioms : Array Name :=
  #[``propext, ``Classical.choice, ``Quot.sound]

private def forbiddenAxioms : Array Name :=
  #[``sorryAx, `Lean.ofReduceBool, `Lean.ofReduceNat, `Lean.trustCompiler]

/-- Synchronously kernel-check `proof : ty` via `Lean.addDecl` with `Elab.async := false`
    and assert via `Lean.collectAxioms` that ONLY sandbox axioms (plus optional standard
    Lean axioms) are referenced. -/
def verifyAndAssertAxioms (sig : SandboxSig) (rank : Nat) (ty proof : Expr) :
    MetaM (Array Name) := do
  let allowed : Array Name :=
    #[sig.carrier] ++ sig.ops.map (·.1) ++ sig.baseAxioms.map (·.name) ++ standardLeanAxioms
  let tmpName := Name.mkSimple s!"_TabulaRasa_Verify_{rank}"
  withOptions (fun opts => Elab.async.set opts false) do
    withoutModifyingEnv do
      addDecl (.thmDecl {
        name := tmpName
        levelParams := []
        type := ty
        value := proof
      })
      let usedAxioms ← Lean.collectAxioms tmpName
      for ax in usedAxioms do
        if forbiddenAxioms.contains ax then
          throwError "SOUNDNESS VIOLATION in rank #{rank}: forbidden axiom `{ax}` detected!"
        if !allowed.contains ax then
          throwError "AXIOM HYGIENE VIOLATION in rank #{rank}: unexpected axiom `{ax}` outside sandbox!"
      return usedAxioms.qsort (fun a b => a.toString < b.toString)

/-! ### Terminating Incremental `Meta.simp` (Both KBO Orientations Supported!) -/

/-- Add a strictly KBO-oriented theorem (either `lhs → rhs` or `rhs → lhs` with `inv := true`)
    to `SimpTheorems`. -/
private def addKboRuleToSimp (sig : SandboxSig) (simpThms : SimpTheorems)
    (canon : CanonEq) (chain : ProofChain) (needsDummyVar : Bool) (idx : Nat) :
    MetaM SimpTheorems := do
  let lVars := canon.lhs.vars
  let rVars := canon.rhs.vars
  let fwdOk := kboGt sig canon.lhs canon.rhs && !canon.lhs.isVar && rVars.all (lVars.contains ·)
  let revOk := !fwdOk && kboGt sig canon.rhs canon.lhs && !canon.rhs.isVar && lVars.all (rVars.contains ·)
  if !fwdOk && !revOk then return simpThms
  try
    let (proof, _) ← reconstructProof sig canon chain needsDummyVar
    let inv := revOk
    let patSz := if inv then canon.rhs.size else canon.lhs.size
    let replSz := if inv then canon.lhs.size else canon.rhs.size
    let prio := if patSz > replSz then 10000 else 1000
    let orig := Origin.other (Name.mkSimple s!"kbo_{idx}")
    simpThms.add orig #[] proof (inv := inv) (post := true) (prio := prio)
  catch _ =>
    return simpThms

private def closedByKboSimp (sig : SandboxSig) (simpThms : SimpTheorems) (cfg : ExploreConfig)
    (canon : CanonEq) : MetaM Bool := do
  try
    let simpCfg : Simp.Config := {
      maxSteps := cfg.simpMaxSteps
      decide := false
      dsimp := true
    }
    let ctx ← Simp.mkContext (config := simpCfg) (simpTheorems := #[simpThms])
    let carrierExpr := mkConst sig.carrier
    let declInfos : Array (Name × (Array Expr → MetaM Expr)) :=
      (Array.range canon.numVars).map fun i => (varBinderName i, fun _ => pure carrierExpr)
    withLocalDeclsD declInfos fun fvars => do
      let lhsE ← termToExpr fvars canon.lhs
      let rhsE ← termToExpr fvars canon.rhs
      if ← isDefEq lhsE rhsE then return true
      let eqExpr ← mkEq lhsE rhsE
      let (res, _) ← Meta.simp eqExpr ctx
      return res.expr.isConstOf ``True
  catch _ =>
    return false

/-! ### Pretty-Printing Helpers -/

private def shortConstName (ns : Name) (n : Name) : String :=
  if ns.isPrefixOf n then
    (n.replacePrefix ns .anonymous).toString
  else
    n.toString

/-- Render a first-order `Term` into valid Lean 4 syntax, avoiding identifier capture. -/
partial def renderTermAvoiding (ns : Name) (avoid : Array String) (t : Term)
    (paren : Bool := false) : String :=
  match t with
  | .var idx    => (varBinderNameAvoiding avoid idx).toString
  | .skolem idx => s!"_skolem_{idx}"
  | .app f args =>
    let fname := shortConstName ns f
    if args.isEmpty then
      fname
    else
      let renderedArgs := args.toList.map (renderTermAvoiding ns avoid · (paren := true))
      let s := s!"{fname} {" ".intercalate renderedArgs}"
      if paren then s!"({s})" else s

/-- Render a first-order `Term` into valid Lean 4 syntax. -/
partial def renderTerm (ns : Name) (t : Term) (paren : Bool := false) : String :=
  renderTermAvoiding ns #[] t paren

/-- Render a canonical equation as `∀ x y : α, lhs = rhs` (honoring `needsDummyVar` and
    avoiding binder capture against operation/constant/axiom names in `sig`). -/
def renderStatement (sig : SandboxSig) (ns : Name) (eq : CanonEq)
    (needsDummyVar : Bool := false) : String :=
  let avoid := sigAvoidNames sig
  let carrierStr := shortConstName ns sig.carrier
  let lhsStr := renderTermAvoiding ns avoid eq.lhs (paren := false)
  let rhsStr := renderTermAvoiding ns avoid eq.rhs (paren := false)
  let numBinders := if needsDummyVar && eq.numVars == 0 then 1 else eq.numVars
  if numBinders == 0 then
    s!"{lhsStr} = {rhsStr}"
  else
    let vars := (List.range numBinders).map (fun i => (varBinderNameAvoiding avoid i).toString)
    s!"∀ {" ".intercalate vars} : {carrierStr}, {lhsStr} = {rhsStr}"

/-- Format a floating-point score to 3 decimal places. -/
def formatScore (x : Float) : String :=
  let scaled := (x * 1000.0 + 0.5).toUInt64.toNat
  let whole := scaled / 1000
  let frac := scaled % 1000
  let fracStr :=
    if frac < 10 then s!"00{frac}"
    else if frac < 100 then s!"0{frac}"
    else s!"{frac}"
  s!"{whole}.{fracStr}"

/-! ### Certified Term-Level Given-Clause Unfailing Completion Engine -/

private structure PoolEntry where
  canon         : CanonEq
  chain         : ProofChain
  needsDummyVar : Bool
  isBase        : Bool
  firingCount   : Nat := 0
  deriving Inhabited

private def keyLt (a b : Nat × Nat × Nat × Nat) : Bool :=
  if a.1 != b.1 then a.1 < b.1
  else if a.2.1 != b.2.1 then a.2.1 < b.2.1
  else if a.2.2.1 != b.2.2.1 then a.2.2.1 < b.2.2.1
  else a.2.2.2 < b.2.2.2

private def eqWeightKey (e : TermEq) : (Nat × Nat × Nat × Nat) :=
  let totalSz := e.lhs.size + e.rhs.size
  let maxSide := max e.lhs.size e.rhs.size
  let nVars := (e.lhs.vars.foldl (fun a v => if a.contains v then a else a.push v) e.rhs.vars).size
  (totalSz, maxSide, 100 - min nVars 100, e.chain.size)

private def passiveBetter (a b : TermEq) : Bool :=
  keyLt (eqWeightKey a) (eqWeightKey b)

/-- Superpose equation `src` (oriented as `srcL = srcR`) into all non-variable
    subterms of `tgtL` (from `tgt : tgtL = tgtR`).
    Returns `(criticalPairs, attempts, anyDropped)`. -/
private def superposeInto (cfg : ExploreConfig) (srcL srcR : Term) (srcChain : ProofChain)
    (tgtL tgtR : Term) (tgtChain : ProofChain) :
    (Array (Term × Term × ProofChain) × Nat × Bool) := Id.run do
  if srcL.isVar then return (#[], 0, false)
  let nTgt := max tgtL.maxVar tgtR.maxVar + 1
  let srcL' := srcL.shiftVars nTgt
  let srcR' := srcR.shiftVars nTgt
  let srcChain' := substChainFn (fun v => .var (v + nTgt)) srcChain
  let nSrc := max srcL.maxVar srcR.maxVar + 1
  let totalVars := nTgt + nSrc
  let subterms := collectNonVarSubterms tgtL
  let mut out : Array (Term × Term × ProofChain) := #[]
  let mut attempts : Nat := 0
  let mut dropped : Bool := false
  for (path, sub) in subterms do
    attempts := attempts + 1
    if let some σ := unifyTerms sub srcL' totalVars then
      let lhsInst := tgtR.substArr σ
      let rootInst := tgtL.substArr σ
      let rhsInst := rootInst.replaceAt path (srcR'.substArr σ)
      if lhsInst == rhsInst then continue
      if lhsInst.size > cfg.maxSideAstSize + 4 || rhsInst.size > cfg.maxSideAstSize + 4 then
        dropped := true
        continue
      let cTgtInv := invertChain (substChainArr σ tgtChain)
      let cSrcLift := liftChain rootInst path (substChainArr σ srcChain')
      let cpChain := concatChains cTgtInv cSrcLift
      if cpChain.size <= cfg.maxProofSteps then
        out := out.push (lhsInst, rhsInst, cpChain)
      else
        dropped := true
  return (out, attempts, dropped)

/-- Unbounded overlap enumeration for independent Newman's Lemma confluence certification. -/
private def unboundedCriticalPairs (srcL srcR tgtL tgtR : Term) (sameRule : Bool) :
    Array (Term × Term) := Id.run do
  if srcL.isVar then return #[]
  let nTgt := max tgtL.maxVar tgtR.maxVar + 1
  let srcL' := srcL.shiftVars nTgt
  let srcR' := srcR.shiftVars nTgt
  let nSrc := max srcL.maxVar srcR.maxVar + 1
  let totalVars := nTgt + nSrc
  let subterms := collectNonVarSubterms tgtL
  let mut out : Array (Term × Term) := #[]
  for (path, sub) in subterms do
    if sameRule && path.isEmpty then continue
    if let some σ := unifyTerms sub srcL' totalVars then
      let lhsInst := tgtR.substArr σ
      let rootInst := tgtL.substArr σ
      let rhsInst := rootInst.replaceAt path (srcR'.substArr σ)
      if lhsInst != rhsInst then
        out := out.push (lhsInst, rhsInst)
  return out

private def entryKey (k : CanonEq) (v : PoolEntry) : (Nat × Nat × Nat × Nat) :=
  (k.astSize, max k.lhs.size k.rhs.size, 100 - min k.numVars 100, v.chain.size)

/-- Insert or shorten an equation in `discovered`, compacting in batches every 64 overflows
    instead of scanning the entire map on every critical pair. -/
private def recordDiscovered (cfg : ExploreConfig) (discovered : Std.HashMap CanonEq PoolEntry)
    (canon : CanonEq) (chain : ProofChain) (needsDummyVar : Bool) (isBase : Bool) :
    (Std.HashMap CanonEq PoolEntry × Bool) :=
  match discovered[canon]? with
  | some prev =>
    if chain.size < prev.chain.size then
      (discovered.insert canon { prev with chain, needsDummyVar }, true)
    else
      (discovered, false)
  | none =>
    let d1 := discovered.insert canon { canon, chain, needsDummyVar, isBase }
    if d1.size < cfg.maxPoolSize + 64 then
      (d1, false)
    else Id.run do
      let mut baseArr : Array (CanonEq × PoolEntry) := #[]
      let mut nonBaseArr : Array (CanonEq × PoolEntry) := #[]
      for kv in d1 do
        if kv.2.isBase then baseArr := baseArr.push kv
        else nonBaseArr := nonBaseArr.push kv
      nonBaseArr := nonBaseArr.qsort fun a b => keyLt (entryKey a.1 a.2) (entryKey b.1 b.2)
      let keepBudget := if cfg.maxPoolSize > baseArr.size then cfg.maxPoolSize - baseArr.size else 0
      let mut d2 : Std.HashMap CanonEq PoolEntry := {}
      for (k, v) in baseArr do
        d2 := d2.insert k v
      for kv in nonBaseArr.extract 0 (min keepBudget nonBaseArr.size) do
        d2 := d2.insert kv.1 kv.2
      return (d2, false)

/-- Push into bounded passive queue with amortized batch-trimming; reports `evicted : Bool`. -/
private def pushPassive (cfg : ExploreConfig) (passive : Array TermEq) (eq : TermEq) :
    (Array TermEq × Bool) :=
  let p1 := passive.push eq
  if p1.size < cfg.maxPassiveSize + 64 then
    (p1, false)
  else
    let sorted := p1.qsort fun a b =>
      if a.isBase != b.isBase then a.isBase
      else passiveBetter a b
    (sorted.extract 0 cfg.maxPassiveSize, true)

/-- Split active equations into `(kboRules, wildRules)` sorted by reduction strength. -/
private def buildSplitActiveRules (sig : SandboxSig) (active : Array TermEq) :
    (Array ActiveRule × Array ActiveRule) := Id.run do
  let mut kbo : Array ActiveRule := #[]
  let mut wild : Array ActiveRule := #[]
  for i in [:active.size] do
    if let some r := mkActiveRule? sig i active[i]! then
      if r.isWildcard then wild := wild.push r
      else kbo := kbo.push r
  let sortFn (a b : ActiveRule) : Bool :=
    if a.repl.size != b.repl.size then a.repl.size < b.repl.size
    else a.pat.size < b.pat.size
  return (kbo.qsort sortFn, wild.qsort sortFn)

/-- Independently verify Newman's Lemma local confluence for a strictly KBO-oriented
    `active` system: re-compute ALL unbounded critical pairs and verify every one joins
    under strict KBO normalization without hitting fuel. -/
private def verifyStrictKboConfluence (sig : SandboxSig) (active : Array TermEq)
    (kboRules : Array ActiveRule) : Bool := Id.run do
  -- Every active rule must be strictly KBO-oriented and non-variable on LHS
  for a in active do
    if !a.oriented || a.lhs.isVar || !kboGt sig a.lhs a.rhs then
      return false
    if !a.rhs.vars.all (a.lhs.vars.contains ·) then
      return false
  let dummyAnchor := Term.var 999999
  for i in [:active.size] do
    let a := active[i]!
    for j in [:active.size] do
      let b := active[j]!
      let cps := unboundedCriticalPairs a.lhs a.rhs b.lhs b.rhs (i == j)
      for (cpL, cpR) in cps do
        let (nfL, _, _, exhL) := normalizeSplitWithProof kboRules #[] dummyAnchor cpL 512
        let (nfR, _, _, exhR) := normalizeSplitWithProof kboRules #[] dummyAnchor cpR 512
        if exhL || exhR || nfL != nfR then
          return false
  return true

/-- Compute utility score or depth/size score for a surviving novel theorem.
    In `utility` mode, rewards simplification utility & compactness (NOT raw proof bloat!). -/
def computeScore (mode : ScoreMode) (utility proofSteps astSize : Nat) : Float :=
  match mode with
  | .depth => proofSteps.toFloat / astSize.toFloat
  | .utility =>
    (1.0 + 3.0 * Float.log (1.0 + utility.toFloat)) / astSize.toFloat

/-- Output of pure term-level KBO unfailing completion. -/
structure CompletionResult where
  steps              : Nat
  superpositions     : Nat
  pruned             : Bool
  exhaustedSteps     : Bool
  allOriented        : Bool
  certifiedConfluent : Bool
  converged          : Bool -- strictly equal to `certifiedConfluent`!
  active             : Array TermEq
  discovered         : Array (CanonEq × ProofChain × Bool × Bool × Nat)
  shortestCount      : Nat
  deriving Inhabited

/-- Pure term-level fair (`4:1` weight/FIFO) given-clause KBO unfailing completion. -/
def runTermCompletion (sig : SandboxSig) (cfg : ExploreConfig) : CompletionResult := Id.run do
  let mut discovered : Std.HashMap CanonEq PoolEntry := {}
  let mut passive : Array TermEq := #[]
  let mut active : Array TermEq := #[]
  let mut kboRules : Array ActiveRule := #[]
  let mut wildRules : Array ActiveRule := #[]
  let mut nextAge : Nat := 0
  let mut shortestUpdates : Nat := 0
  let mut totalSuperpositions : Nat := 0
  let mut stepCount : Nat := 0
  let mut pruned : Bool := false
  for i in [:sig.baseAxioms.size] do
    let ax := sig.baseAxioms[i]!
    let initStep : ProofStep := {
      axiomIdx := i
      inv      := false
      path     := []
      args     := (Array.range ax.numBinders).map Term.var
      before   := ax.lhs
      after    := ax.rhs
    }
    let initChain : ProofChain := #[initStep]
    let (canon, cleanChain, needsDummy) := canonicalizeWithChain sig ax.lhs ax.rhs initChain
    let (d', _) := recordDiscovered cfg discovered canon cleanChain needsDummy true
    discovered := d'
    let oriented := kboGt sig canon.lhs canon.rhs || kboGt sig canon.rhs canon.lhs
    let (eqL, eqR, eqC) :=
      if kboGt sig canon.rhs canon.lhs then (canon.rhs, canon.lhs, invertChain cleanChain)
      else (canon.lhs, canon.rhs, cleanChain)
    passive := passive.push {
      lhs := eqL, rhs := eqR, chain := eqC, oriented
      isBase := true, baseIdx? := some i, age := nextAge, needsDummyVar := needsDummy
    }
    nextAge := nextAge + 1
  for step in [:cfg.maxSteps] do
    if passive.isEmpty then break
    stepCount := step + 1
    let pickByAge := (step % 5 == 4)
    let mut bestIdx : Nat := 0
    for i in [1 : passive.size] do
      let cur := passive[i]!
      let best := passive[bestIdx]!
      let isBetter :=
        if cur.isBase != best.isBase then cur.isBase
        else if pickByAge then cur.age < best.age
        else passiveBetter cur best
      if isBetter then bestIdx := i
    let given := passive[bestIdx]!
    passive := passive.swapIfInBounds bestIdx (passive.size - 1)
    passive := passive.pop
    let (nfL, nfR, nfChain, firedIds, exh) :=
      if given.isBase then (given.lhs, given.rhs, given.chain, #[], false)
      else normalizeEqWithProof sig kboRules wildRules given.lhs given.rhs given.chain
    if exh then pruned := true
    for rid in firedIds do
      if h : rid < active.size then
        active := active.set rid { active[rid] with utility := active[rid].utility + 1 }
    if nfL == nfR then continue
    if !given.isBase then
      if nfL.size > cfg.maxSideAstSize || nfR.size > cfg.maxSideAstSize then
        pruned := true; continue
      if nfL.size + nfR.size > cfg.maxTotalAstSize then
        pruned := true; continue
      if nfChain.size > cfg.maxProofSteps then
        pruned := true; continue
    let (canon, cleanChain, needsDummy) := canonicalizeWithChain sig nfL nfR nfChain
    if !given.isBase && canon.numVars > cfg.maxVars then
      pruned := true; continue
    let (d', shortened) := recordDiscovered cfg discovered canon cleanChain needsDummy given.isBase
    discovered := d'
    if shortened then shortestUpdates := shortestUpdates + 1
    let activeCanons := active.map fun a => (canonicalizeEq a.lhs a.rhs).1
    if !given.isBase && isCongruenceDecomposable activeCanons canon.lhs canon.rhs then
      continue
    let (gL, gR, gChain, gOriented) :=
      if kboGt sig canon.lhs canon.rhs then
        (canon.lhs, canon.rhs, cleanChain, true)
      else if kboGt sig canon.rhs canon.lhs then
        (canon.rhs, canon.lhs, invertChain cleanChain, true)
      else
        (canon.lhs, canon.rhs, cleanChain, false)
    let newActive : TermEq := {
      lhs := gL, rhs := gR, chain := gChain, oriented := gOriented
      isBase := given.isBase, baseIdx? := given.baseIdx?, age := given.age
      needsDummyVar := needsDummy
    }
    let newRule? := mkActiveRule? sig 0 newActive
    let mut keptActive : Array TermEq := #[]
    for old in active do
      let oldCanon := (canonicalizeEq old.lhs old.rhs).1
      if !old.isBase && oldCanon != canon && subsumes canon oldCanon then
        continue
      let mut simplified := false
      if let some nr := newRule? then
        if !old.isBase then
          let (nrKbo, nrWild) := if nr.isWildcard then (#[], #[nr]) else (#[nr], #[])
          let (ol', or', oc', fired, oExh) :=
            normalizeEqWithProof sig nrKbo nrWild old.lhs old.rhs old.chain
          if oExh then pruned := true
          if !fired.isEmpty then
            if ol' == or' then
              simplified := true
            else if oc'.size <= cfg.maxProofSteps then
              simplified := true
              let (p', ev) := pushPassive cfg passive {
                old with lhs := ol', rhs := or', chain := oc', age := nextAge
              }
              passive := p'
              if ev then pruned := true
              nextAge := nextAge + 1
            else
              -- Never delete `old` if its simplified chain exceeds `maxProofSteps`!
              pruned := true
      if !simplified then
        keptActive := keptActive.push old
    active := keptActive.push newActive
    let (kr, wr) := buildSplitActiveRules sig active
    kboRules := kr
    wildRules := wr
    let mut seenThisStep : Std.HashSet CanonEq := {}
    let newDirs : Array (Term × Term × ProofChain) :=
      if newActive.oriented then
        #[(newActive.lhs, newActive.rhs, newActive.chain)]
      else
        #[(newActive.lhs, newActive.rhs, newActive.chain),
          (newActive.rhs, newActive.lhs, invertChain newActive.chain)]
    for partner in active do
      let partnerDirs : Array (Term × Term × ProofChain) :=
        if partner.oriented then
          #[(partner.lhs, partner.rhs, partner.chain)]
        else
          #[(partner.lhs, partner.rhs, partner.chain),
            (partner.rhs, partner.lhs, invertChain partner.chain)]
      for (nL, nR, nC) in newDirs do
        for (pL, pR, pC) in partnerDirs do
          let (cps1, att1, drop1) := superposeInto cfg nL nR nC pL pR pC
          let (cps2, att2, drop2) := superposeInto cfg pL pR pC nL nR nC
          if drop1 || drop2 then pruned := true
          totalSuperpositions := totalSuperpositions + att1 + att2
          for (cpL, cpR, cpC) in cps1 ++ cps2 do
            let (rL, rR, rC, fired, rExh) := normalizeEqWithProof sig kboRules wildRules cpL cpR cpC
            if rExh then pruned := true
            for rid in fired do
              if h : rid < active.size then
                active := active.set rid { active[rid] with utility := active[rid].utility + 1 }
            if rL == rR then continue
            if rL.size > cfg.maxSideAstSize || rR.size > cfg.maxSideAstSize then
              pruned := true; continue
            if rL.size + rR.size > cfg.maxTotalAstSize then
              pruned := true; continue
            if rC.size > cfg.maxProofSteps then
              pruned := true; continue
            let (cpCanon, cpClean, cpDummy) := canonicalizeWithChain sig rL rR rC
            if cpCanon.numVars > cfg.maxVars then
              pruned := true; continue
            let (d'', sh) := recordDiscovered cfg discovered cpCanon cpClean cpDummy false
            discovered := d''
            if sh then shortestUpdates := shortestUpdates + 1
            if seenThisStep.contains cpCanon && !sh then continue
            seenThisStep := seenThisStep.insert cpCanon
            let (p', ev) := pushPassive cfg passive {
              lhs := cpCanon.lhs, rhs := cpCanon.rhs, chain := cpClean
              oriented := kboGt sig cpCanon.lhs cpCanon.rhs || kboGt sig cpCanon.rhs cpCanon.lhs
              isBase := false, age := nextAge, needsDummyVar := cpDummy
            }
            passive := p'
            if ev then pruned := true
            nextAge := nextAge + 1
  for a in active do
    let aCanon := (canonicalizeEq a.lhs a.rhs).1
    if let some entry := discovered[aCanon]? then
      discovered := discovered.insert aCanon { entry with firingCount := entry.firingCount + a.utility }
  let exhaustedSteps := !passive.isEmpty
  let allOriented := active.all fun a =>
    a.oriented && !a.lhs.isVar && kboGt sig a.lhs a.rhs && a.rhs.vars.all (a.lhs.vars.contains ·)
  let certifiedConfluent :=
    !pruned && !exhaustedSteps && passive.isEmpty && allOriented &&
    verifyStrictKboConfluence sig active kboRules
  let discArr := discovered.toArray.map fun (c, e) => (c, e.chain, e.needsDummyVar, e.isBase, e.firingCount)
  return {
    steps              := stepCount
    superpositions     := totalSuperpositions
    pruned             := pruned
    exhaustedSteps     := exhaustedSteps
    allOriented        := allOriented
    certifiedConfluent := certifiedConfluent
    converged          := certifiedConfluent
    active             := active
    discovered         := discArr
    shortestCount      := shortestUpdates
  }

/-! ### Complete Decision Procedure Over `CompletionResult` -/

/-- Honest status returned by `decideFromCompletion`. -/
inductive DecideStatus where
  | proved (chain : ProofChain)
  | fuelExhausted
  | notJoined
  deriving Inhabited

/-- Instantiate a matching equation's chain `(eL, eR, eChain)` to prove `(tL, tR)`. -/
private def instantiateDirectMatch (sig : SandboxSig) (eL eR : Term) (eChain : ProofChain)
    (tL tR : Term) : Option ProofChain :=
  let numV := max eL.maxVar eR.maxVar + 1
  match matchEqPair eL eR tL tR numV with
  | none => none
  | some (env, flipped) =>
    let baseChain := if flipped then invertChain eChain else eChain
    let ghostFallback : Term :=
      match sig.const0? with
      | some c => .app c #[]
      | none   => tL
    let inst := substChainFn (fun i =>
      if h : i < env.size then
        match env[i] with
        | some v => v
        | none   => ghostFallback
      else ghostFallback) baseChain
    if chainEndpointsValid tL tR inst then some inst else none

/-- Find the shortest direct match in `res.active` or `res.discovered` proving `tL = tR`. -/
private def findDirectMatchProof (sig : SandboxSig) (res : CompletionResult) (tL tR : Term) :
    Option ProofChain := Id.run do
  let mut best? : Option ProofChain := none
  let consider (ch : ProofChain) (cur : Option ProofChain) : Option ProofChain :=
    match cur with
    | none   => some ch
    | some p => if ch.size < p.size then some ch else some p
  for a in res.active do
    if let some ch := instantiateDirectMatch sig a.lhs a.rhs a.chain tL tR then
      best? := consider ch best?
  for (c, ch, _, _, _) in res.discovered do
    if let some inst := instantiateDirectMatch sig c.lhs c.rhs ch tL tR then
      best? := consider inst best?
  return best?

/-- Try joining `(tL, tR)` by congruence decomposition over direct matches in `res`. -/
private partial def tryCongruenceProof (sig : SandboxSig) (res : CompletionResult)
    (tL tR : Term) : Option ProofChain :=
  if tL == tR then some #[]
  else if let some direct := findDirectMatchProof sig res tL tR then
    some direct
  else
    match tL, tR with
    | .app f lArgs, .app g rArgs =>
      if f == g && lArgs.size == rArgs.size then Id.run do
        let mut curTerm := tL
        let mut acc : ProofChain := #[]
        for i in [:lArgs.size] do
          if lArgs[i]! != rArgs[i]! then
            match tryCongruenceProof sig res lArgs[i]! rArgs[i]! with
            | some subCh =>
              acc := concatChains acc (liftChain curTerm [i] subCh)
              curTerm := curTerm.replaceAt [i] rArgs[i]!
            | none => return none
        if chainEndpointsValid tL tR acc then return some acc
        else return none
      else none
    | _, _ => none

/-- Decide whether `lhs = rhs` is provable from `res` using:
    1. Singleton-collapse detection (`x = y` in `active` or `discovered`).
    2. Direct subsumption match in `active` or `discovered` (covers all unoriented rules!).
    3. Ground-Skolemized ordered rewriting (Bachmair-Dershowitz-Plaisted unfailing completion).
    4. Congruence lifting over remaining normal forms.
    Every `.proved` result passes `chainEndpointsValid lhs rhs chain`. -/
def decideFromCompletion (sig : SandboxSig) (res : CompletionResult) (lhs rhs : Term)
    (fuel : Nat := 256) : DecideStatus := Id.run do
  if lhs == rhs then return .proved #[]
  -- 1. Check for singleton collapse (`var i = var j` with `i ≠ j`)
  let mut collapseBest? : Option ProofChain := none
  let tryCollapse (eL eR : Term) (ch : ProofChain) (cur : Option ProofChain) : Option ProofChain :=
    match eL, eR with
    | .var i, .var j =>
      if i != j then
        let inst := substChainFn (fun v => if v == i then lhs else if v == j then rhs else lhs) ch
        if chainEndpointsValid lhs rhs inst then
          match cur with
          | none   => some inst
          | some p => if inst.size < p.size then some inst else some p
        else cur
      else cur
    | _, _ => cur
  for a in res.active do
    collapseBest? := tryCollapse a.lhs a.rhs a.chain collapseBest?
  for (c, ch, _, _, _) in res.discovered do
    collapseBest? := tryCollapse c.lhs c.rhs ch collapseBest?
  if let some cProof := collapseBest? then
    return .proved cProof
  -- 2. Direct subsumption lookup in `active` and `discovered`
  if let some direct := findDirectMatchProof sig res lhs rhs then
    return .proved direct
  -- 3. Ground-Skolemized ordered rewriting
  let (kboRules, wildRules) := buildSplitActiveRules sig res.active
  let mut ordRules : Array OrderedEqRule := #[]
  for a in res.active do
    if (mkActiveRule? sig 0 a).isNone then
      let numV := max a.lhs.maxVar a.rhs.maxVar + 1
      ordRules := ordRules.push { lhs := a.lhs, rhs := a.rhs, numVars := numV, chain := a.chain }
  let numGoalVars := max lhs.maxVar rhs.maxVar + 1
  let anchorSkolemId := numGoalVars + 100
  let anchorG : Term :=
    match sig.const0? with
    | some c => .app c #[]
    | none   => .skolem anchorSkolemId
  let anchorFallback : Term :=
    match sig.const0? with
    | some c => .app c #[]
    | none   => .var 0
  let lhsG := skolemizeTerm lhs
  let rhsG := skolemizeTerm rhs
  let (nfL, cL, exhL) := normalizeGroundOrdered sig kboRules wildRules ordRules anchorG lhsG fuel
  let (nfR, cR, exhR) := normalizeGroundOrdered sig kboRules wildRules ordRules anchorG rhsG fuel
  if nfL == nfR then
    let joined := unskolemizeChain anchorFallback anchorSkolemId (concatChains cL (invertChain cR))
    if chainEndpointsValid lhs rhs joined then
      return .proved joined
  -- 4. Un-skolemize normal forms and try congruence decomposition / direct match
  let nfLu := unskolemizeTerm anchorFallback anchorSkolemId nfL
  let nfRu := unskolemizeTerm anchorFallback anchorSkolemId nfR
  if let some midCh := tryCongruenceProof sig res nfLu nfRu then
    let cLu := unskolemizeChain anchorFallback anchorSkolemId cL
    let cRu := unskolemizeChain anchorFallback anchorSkolemId cR
    let joined := concatChains cLu (concatChains midCh (invertChain cRu))
    if chainEndpointsValid lhs rhs joined then
      return .proved joined
  if exhL || exhR then .fuelExhausted else .notJoined

/-- Convenience wrapper returning `some chain` iff `decideFromCompletion` proves `lhs = rhs`. -/
def tryProveFromCompletion (sig : SandboxSig) (res : CompletionResult) (lhs rhs : Term) :
    Option ProofChain :=
  match decideFromCompletion sig res lhs rhs with
  | .proved ch => some ch
  | _          => none

/-! ### Zero-Axiom Parametric Lean 4 Verifier & Linear-Size Emitter -/

private partial def termToExprParam (opName : Name) (opFVar : Expr) (varFVars : Array Expr) :
    Term → MetaM Expr
  | .var i =>
    if h : i < varFVars.size then pure varFVars[i]
    else throwError "Parametric var index {i} out of bounds"
  | .skolem i =>
    throwError "Unexpected residual Skolem constant #{i} in parametric proof"
  | .app f args => do
    if f != opName then
      throwError "Unexpected op `{f}` (expected `{opName}`)"
    let argExprs ← args.mapM (termToExprParam opName opFVar varFVars)
    return mkAppN opFVar argExprs

private partial def renderStepLiftParam (avoid : Array String) (root : Term) (path : List Nat)
    (pfStr : String) : String :=
  match path, root with
  | [], _ => pfStr
  | idx :: rest, .app f args =>
    if h : idx < args.size then Id.run do
      let inner := renderStepLiftParam avoid args[idx] rest pfStr
      let prefixArgs := (args.extract 0 idx).toList.map (renderTermAvoiding .anonymous avoid · (paren := true))
      let prefixFn :=
        if prefixArgs.isEmpty then f.toString
        else s!"({f.toString} {" ".intercalate prefixArgs})"
      let mut s := s!"congrArg {prefixFn} ({inner})"
      for j in [idx + 1 : args.size] do
        let aStr := renderTermAvoiding .anonymous avoid args[j]! (paren := true)
        s := s!"congrFun ({s}) {aStr}"
      return s
    else pfStr
  | _ :: _, .var _ => pfStr
  | _ :: _, .skolem _ => pfStr

/-- Build a 100% AXIOM-FREE parametric Lean 4 proof term for a single-op, single-axiom
    discovery, verify `isDefEq` against the independently built expected statement,
    synchronously kernel-audit with `Elab.async := false` + `Lean.collectAxioms`, and
    render a clean, flat, linear-size `let h := ...` proof script! -/
def verifyAndRenderParametricTheorem (thmName : String) (opName : Name) (opArity : Nat)
    (axName : Name) (axLhs axRhs : Term) (axNumVars : Nat)
    (canon : CanonEq) (chain : ProofChain) (needsDummyVar : Bool) : MetaM String := do
  let avoid := #["α", opName.toString, leafNameStr opName, axName.toString, leafNameStr axName]
  if !chainEndpointsValid canon.lhs canon.rhs chain then
    throwError "SOUNDNESS ERROR in `{thmName}`: proof chain endpoints do not match stated theorem `{renderTermAvoiding .anonymous avoid canon.lhs} = {renderTermAvoiding .anonymous avoid canon.rhs}`"
  let rec mkOpType (carrier : Expr) : Nat → Expr
    | 0     => carrier
    | n + 1 => .forallE `_ carrier (mkOpType carrier n) .default
  let mkAxType (carrier opFVar : Expr) : MetaM Expr := do
    let decls : Array (Name × (Array Expr → MetaM Expr)) :=
      (Array.range axNumVars).map fun i => (varBinderNameAvoiding avoid i, fun _ => pure carrier)
    withLocalDeclsD decls fun axVars => do
      let lE ← termToExprParam opName opFVar axVars axLhs
      let rE ← termToExprParam opName opFVar axVars axRhs
      mkForallFVars axVars (← mkEq lE rE)
  let (closedProof, expectedType) ←
    withLocalDeclD `α (.sort (.succ .zero)) fun αFVar => do
      let opTy := mkOpType αFVar opArity
      withLocalDeclD opName opTy fun opFVar => do
        let axTy ← mkAxType αFVar opFVar
        withLocalDeclD axName axTy fun axFVar => do
          let numBinders := if needsDummyVar && canon.numVars == 0 then 1 else canon.numVars
          let varDecls : Array (Name × (Array Expr → MetaM Expr)) :=
            (Array.range numBinders).map fun i => (varBinderNameAvoiding avoid i, fun _ => pure αFVar)
          withLocalDeclsD varDecls fun fvars => do
            let allFVars := #[αFVar, opFVar, axFVar] ++ fvars
            let expectedBody ← mkEq
              (← termToExprParam opName opFVar fvars canon.lhs)
              (← termToExprParam opName opFVar fvars canon.rhs)
            let expType ← mkForallFVars allFVars expectedBody
            let bodyProof ←
              if chain.isEmpty then
                mkAppM ``Eq.refl #[← termToExprParam opName opFVar fvars canon.lhs]
              else
                let mut acc? : Option Expr := none
                for step in chain do
                  let argExprs ← step.args.mapM (termToExprParam opName opFVar fvars)
                  let mut stepPf := mkAppN axFVar argExprs
                  if step.inv then
                    stepPf ← mkAppM ``Eq.symm #[stepPf]
                  let beforeExpr ← termToExprParam opName opFVar fvars step.before
                  let lifted ← liftProofAlongPath beforeExpr step.path stepPf
                  acc? ← match acc? with
                    | none      => pure (some lifted)
                    | some prev => pure (some (← mkAppM ``Eq.trans #[prev, lifted]))
                match acc? with
                | some p => pure p
                | none   => mkAppM ``Eq.refl #[← termToExprParam opName opFVar fvars canon.lhs]
            let p ← mkLambdaFVars allFVars bodyProof
            let t ← inferType p
            if !(← isDefEq t expType) then
              throwError "SOUNDNESS ERROR in `{thmName}`: reconstructed proof type `{t}` does not match expected target `{expType}`"
            Meta.check p
            return (p, expType)
  let tmpName := Name.mkSimple s!"_TabulaRasa_ParamVerify_{thmName}"
  withOptions (fun opts => Elab.async.set opts false) do
    withoutModifyingEnv do
      addDecl (.thmDecl {
        name := tmpName
        levelParams := []
        type := expectedType
        value := closedProof
      })
      let usedAxioms ← Lean.collectAxioms tmpName
      if !usedAxioms.isEmpty then
        throwError "Parametric theorem `{thmName}` unexpectedly depends on axioms: {usedAxioms}"
  let rec renderOpSig : Nat → String
    | 0     => "α"
    | n + 1 => s!"α → {renderOpSig n}"
  let opNameStr := opName.toString
  let axNameStr := axName.toString
  let axVars := (List.range axNumVars).map (fun i => (varBinderNameAvoiding avoid i).toString)
  let axStmt :=
    if axVars.isEmpty then s!"{renderTermAvoiding .anonymous avoid axLhs} = {renderTermAvoiding .anonymous avoid axRhs}"
    else s!"∀ {" ".intercalate axVars} : α, {renderTermAvoiding .anonymous avoid axLhs} = {renderTermAvoiding .anonymous avoid axRhs}"
  let numBinders := if needsDummyVar && canon.numVars == 0 then 1 else canon.numVars
  let thmVars := (List.range numBinders).map (fun i => (varBinderNameAvoiding avoid i).toString)
  let thmStmt :=
    if thmVars.isEmpty then s!"{renderTermAvoiding .anonymous avoid canon.lhs} = {renderTermAvoiding .anonymous avoid canon.rhs}"
    else s!"∀ {" ".intercalate thmVars} : α, {renderTermAvoiding .anonymous avoid canon.lhs} = {renderTermAvoiding .anonymous avoid canon.rhs}"
  let renderStep (st : ProofStep) : String :=
    let argStrs := st.args.toList.map (renderTermAvoiding .anonymous avoid · (paren := true))
    let raw := if argStrs.isEmpty then axNameStr else s!"{axNameStr} {" ".intercalate argStrs}"
    let base := if st.inv then s!"Eq.symm ({raw})" else raw
    renderStepLiftParam avoid st.before st.path base
  let pad := if thmVars.isEmpty then "  " else "    "
  let proofBody :=
    if chain.isEmpty then
      s!"Eq.refl ({renderTermAvoiding .anonymous avoid canon.lhs})"
    else if chain.size == 1 then
      renderStep chain[0]!
    else Id.run do
      let mut lines : Array String := #[s!"let h := {renderStep chain[0]!}"]
      for i in [1 : chain.size] do
        lines := lines.push s!"let h := h.trans ({renderStep chain[i]!})"
      lines := lines.push "h"
      return s!"\n{pad}".intercalate lines.toList
  let proofLambda :=
    if thmVars.isEmpty then s!"  {proofBody}"
    else s!"  fun {" ".intercalate thmVars} =>\n    {proofBody}"
  return s!"theorem {thmName} (α : Type) ({opNameStr} : {renderOpSig opArity})\n" ++
    s!"    ({axNameStr} : {axStmt}) :\n" ++
    s!"    {thmStmt} :=\n" ++
    s!"{proofLambda}\n"

/-- Run the complete TabulaRasa v3 discovery pipeline (delegating Phase 1 directly to
    `runTermCompletion` with zero loop duplication). -/
def explore (cfg : ExploreConfig := {}) : MetaM ExploreReport := do
  let sig ← discoverSandbox cfg.sandboxNamespace
  -- Phase 1: Certified Given-Clause Unfailing Completion (single source of truth!)
  let comp := runTermCompletion sig cfg
  if cfg.verbose then
    let statusStr := if comp.certifiedConfluent then "CERTIFIED CONFLUENT" else "BOUNDED"
    IO.eprintln s!"[TabulaRasa] Completion finished in {comp.steps} steps [{statusStr}] ({comp.discovered.size} pooled, {comp.active.size} active, {comp.superpositions} superpositions, {comp.shortestCount} shortened). Running two-tier incremental filter..."
  -- Phase 2: Two-Tier Incremental Library Filter (Most-General-First!)
  let mut rewriteTierCanons : Array CanonEq := #[]
  let mut rewriteKboRules : Array ActiveRule := #[]
  let mut rewriteWildRules : Array ActiveRule := #[]
  let mut allSimpleRules : Array SimpleRule := #[]
  let mut kboSimpleRules : Array SimpleRule := #[]
  let mut wildSimpleRules : Array SimpleRule := #[]
  let mut simpThms : SimpTheorems := {}
  simpThms ← simpThms.addConst ``eq_self
  let mut candidates : Array PoolEntry := #[]
  let mut allPoolCanons : Array CanonEq := #[]
  for (canon, chain, needsDummyVar, isBase, firingCount) in comp.discovered do
    allPoolCanons := allPoolCanons.push canon
    if isBase then
      rewriteTierCanons := rewriteTierCanons.push canon
      let teq : TermEq := { lhs := canon.lhs, rhs := canon.rhs, chain, oriented := true, isBase := true }
      if let some ar := mkActiveRule? sig (rewriteKboRules.size + rewriteWildRules.size) teq then
        if ar.isWildcard then rewriteWildRules := rewriteWildRules.push ar
        else rewriteKboRules := rewriteKboRules.push ar
      for sr in simpleRulesFromEq canon do
        allSimpleRules := allSimpleRules.push sr
        if sr.isWildcard then wildSimpleRules := wildSimpleRules.push sr
        else if kboGt sig sr.pat sr.repl then kboSimpleRules := kboSimpleRules.push sr
      simpThms ← addKboRuleToSimp sig simpThms canon chain needsDummyVar rewriteTierCanons.size
    else
      candidates := candidates.push { canon, chain, needsDummyVar, isBase, firingCount }
  candidates := candidates.qsort fun a b =>
    if a.canon.astSize != b.canon.astSize then a.canon.astSize < b.canon.astSize
    else if a.canon.numVars != b.canon.numVars then a.canon.numVars > b.canon.numVars
    else if a.chain.size != b.chain.size then a.chain.size < b.chain.size
    else
      let maxA := max a.canon.lhs.size a.canon.rhs.size
      let maxB := max b.canon.lhs.size b.canon.rhs.size
      if maxA != maxB then maxA < maxB
      else CanonEq.cmp a.canon b.canon == .lt
  let mut rejectedSubsumed : Nat := 0
  let mut rejectedRewrite : Nat := 0
  let mut rejectedSimp : Nat := 0
  let mut novelEntries : Array PoolEntry := #[]
  let mut rewriteSeen : Std.HashSet CanonEq := {}
  for c in rewriteTierCanons do
    rewriteSeen := rewriteSeen.insert c
  for cand in candidates do
    let (nfL, nfR, nfChain, _, _) :=
      normalizeEqWithProof sig rewriteKboRules rewriteWildRules cand.canon.lhs cand.canon.rhs cand.chain
    if nfL == nfR then
      rejectedRewrite := rejectedRewrite + 1
      continue
    -- If normalization blew past `maxProofSteps`, keep the un-normalized candidate instead of losing it!
    let (resCanon, resChain, resDummy) :=
      if nfChain.size <= cfg.maxProofSteps then
        canonicalizeWithChain sig nfL nfR nfChain
      else
        (cand.canon, cand.chain, cand.needsDummyVar)
    if !chainEndpointsValid resCanon.lhs resCanon.rhs resChain then
      rejectedRewrite := rejectedRewrite + 1
      continue
    if rewriteSeen.contains resCanon then
      rejectedSubsumed := rejectedSubsumed + 1
      continue
    if isCongruenceDecomposable rewriteTierCanons resCanon.lhs resCanon.rhs then
      rejectedSubsumed := rejectedSubsumed + 1
      continue
    let anchor := freshAnchorForPair sig resCanon.lhs resCanon.rhs
    let isDerivable2 :=
      derivableInBoundedSteps allSimpleRules kboSimpleRules wildSimpleRules anchor resCanon.lhs resCanon.rhs
    let isSimpClosed ←
      if isDerivable2 then pure false
      else closedByKboSimp sig simpThms cfg resCanon
    rewriteSeen := rewriteSeen.insert resCanon
    rewriteTierCanons := rewriteTierCanons.push resCanon
    let teq : TermEq := { lhs := resCanon.lhs, rhs := resCanon.rhs, chain := resChain, oriented := true }
    if let some ar := mkActiveRule? sig (rewriteKboRules.size + rewriteWildRules.size) teq then
      if ar.isWildcard then rewriteWildRules := rewriteWildRules.push ar
      else rewriteKboRules := rewriteKboRules.push ar
    for sr in simpleRulesFromEq resCanon do
      allSimpleRules := allSimpleRules.push sr
      if sr.isWildcard then wildSimpleRules := wildSimpleRules.push sr
      else if kboGt sig sr.pat sr.repl then kboSimpleRules := kboSimpleRules.push sr
    simpThms ← addKboRuleToSimp sig simpThms resCanon resChain resDummy rewriteTierCanons.size
    if isDerivable2 then
      rejectedRewrite := rejectedRewrite + 1
      continue
    if isSimpClosed then
      rejectedSimp := rejectedSimp + 1
      continue
    let resEntry : PoolEntry := {
      canon := resCanon
      chain := resChain
      needsDummyVar := resDummy
      isBase := false
      firingCount := cand.firingCount
    }
    let mut keptNovel : Array PoolEntry := #[]
    for prev in novelEntries do
      if prev.canon != resCanon && subsumes resCanon prev.canon then
        rejectedSubsumed := rejectedSubsumed + 1
      else
        keptNovel := keptNovel.push prev
    novelEntries := keptNovel.push resEntry
    if cfg.verbose then
      let stmt := renderStatement sig cfg.sandboxNamespace resCanon resDummy
      IO.eprintln s!"[TabulaRasa]   + accepted #{novelEntries.size} (steps={resChain.size}, ast={resCanon.astSize}): {stmt}"
  -- Phase 3: Utility-Based Scoring (Decoupled from raw proof bloat!)
  let mut scoredNovel : Array (PoolEntry × Nat × Float) := #[]
  for entry in novelEntries do
    let teq : TermEq := { lhs := entry.canon.lhs, rhs := entry.canon.rhs, chain := entry.chain, oriented := true }
    let ruleArr := match mkActiveRule? sig 0 teq with | some r => #[r] | none => #[]
    let mut poolHits : Nat := 0
    for pc in allPoolCanons do
      if pc != entry.canon then
        if subsumes entry.canon pc then
          poolHits := poolHits + 1
        else if !ruleArr.isEmpty then
          let a := freshAnchorForPair sig pc.lhs pc.rhs
          if (reduceOnceWithProof ruleArr a pc.lhs).isSome ||
             (reduceOnceWithProof ruleArr a pc.rhs).isSome then
            poolHits := poolHits + 1
    let totalUtility := entry.firingCount + poolHits
    let score := computeScore cfg.scoreMode totalUtility entry.chain.size entry.canon.astSize
    scoredNovel := scoredNovel.push (entry, totalUtility, score)
  scoredNovel := scoredNovel.qsort fun a b =>
    if a.2.2 != b.2.2 then a.2.2 > b.2.2
    else if a.2.1 != b.2.1 then a.2.1 > b.2.1
    else if a.1.canon.astSize != b.1.canon.astSize then a.1.canon.astSize < b.1.canon.astSize
    else if a.1.chain.size != b.1.chain.size then a.1.chain.size < b.1.chain.size
    else CanonEq.cmp a.1.canon b.1.canon == .lt
  let topSlice := scoredNovel.extract 0 (min cfg.topK scoredNovel.size)
  -- Phase 4: Lazy `MetaM` Proof Reconstruction + Expected-Type & Axiom Audit
  let mut topTheorems : Array RankedThm := #[]
  for i in [:topSlice.size] do
    let (entry, util, sc) := topSlice[i]!
    let (proof, ty) ← reconstructProof sig entry.canon entry.chain entry.needsDummyVar
    let axioms ← verifyAndAssertAxioms sig (i + 1) ty proof
    topTheorems := topTheorems.push {
      canon          := entry.canon
      proof          := proof
      type           := ty
      proofSteps     := entry.chain.size
      utility        := util
      score          := sc
      needsDummyVar  := entry.needsDummyVar
      verifiedAxioms := axioms
    }
  return {
    sig                := sig
    completionSteps    := comp.steps
    superpositions     := comp.superpositions
    certifiedConfluent := comp.certifiedConfluent
    totalPooled        := comp.discovered.size
    shortestUpdates    := comp.shortestCount
    activeRuleCount    := comp.active.size
    rejectedSubsumed   := rejectedSubsumed
    rejectedRewrite    := rejectedRewrite
    rejectedSimp       := rejectedSimp
    rewriteTierCount   := rewriteTierCanons.size
    novelCount         := novelEntries.size
    topTheorems        := topTheorems
  }

/-! ### Standalone Lean 4 Proof Renderer & Emitter -/

private partial def renderValExpr (ns : Name) (binderNames : Array String) (e : Expr)
    (paren : Bool := false) : Except String String := do
  match e with
  | .bvar deBruijn =>
    let idx := binderNames.size - 1 - deBruijn
    if h : idx < binderNames.size then return binderNames[idx]
    else throw s!"Unbound de Bruijn index #{deBruijn} in value expression"
  | .const n _ => return shortConstName ns n
  | _ =>
    let fn := e.getAppFn
    let args := e.getAppArgs
    match fn with
    | .const n _ =>
      let fname := shortConstName ns n
      if args.isEmpty then return fname
      else
        let rendered ← args.toList.mapM (renderValExpr ns binderNames · (paren := true))
        let s := s!"{fname} {" ".intercalate rendered}"
        return if paren then s!"({s})" else s
    | _ =>
      throw s!"Unexpected value expression node during emission: {e.dbgToString}"

private partial def collectTransSpine (e : Expr) : Array Expr :=
  let fn := e.getAppFn
  let args := e.getAppArgs
  if fn.isConstOf ``Eq.trans && args.size >= 6 then
    collectTransSpine args[4]! ++ collectTransSpine args[5]!
  else
    #[e]

private partial def renderProofExpr (ns : Name) (binderNames : Array String) (e : Expr)
    (paren : Bool := false) : Except String String := do
  let fn := e.getAppFn
  let args := e.getAppArgs
  let wrap (s : String) := if paren then s!"({s})" else s
  if fn.isConstOf ``Eq.trans && args.size >= 6 then
    let p1 ← renderProofExpr ns binderNames args[4]! (paren := true)
    let p2 ← renderProofExpr ns binderNames args[5]! (paren := true)
    return wrap s!"Eq.trans {p1} {p2}"
  else if fn.isConstOf ``Eq.symm && args.size >= 4 then
    let p ← renderProofExpr ns binderNames args[3]! (paren := true)
    return wrap s!"Eq.symm {p}"
  else if fn.isConstOf ``congrArg && args.size >= 6 then
    let fStr ← renderValExpr ns binderNames args[4]! (paren := true)
    let pStr ← renderProofExpr ns binderNames args[5]! (paren := true)
    return wrap s!"congrArg {fStr} {pStr}"
  else if fn.isConstOf ``congrFun && args.size >= 6 then
    let pStr ← renderProofExpr ns binderNames args[4]! (paren := true)
    let aStr ← renderValExpr ns binderNames args[5]! (paren := true)
    return wrap s!"congrFun {pStr} {aStr}"
  else if fn.isConstOf ``Eq.refl && args.size >= 2 then
    let aStr ← renderValExpr ns binderNames args[1]! (paren := true)
    return wrap s!"Eq.refl {aStr}"
  else
    match fn with
    | .const n _ =>
      let fname := shortConstName ns n
      if args.isEmpty then return wrap fname
      else
        let rendered ← args.toList.mapM (renderValExpr ns binderNames · (paren := true))
        return wrap s!"{fname} {" ".intercalate rendered}"
    | _ =>
      throw s!"Unexpected proof expression node during emission: {e.dbgToString}"

private def peelProofLambdas (e : Expr) : (Array String × Expr) :=
  go e #[]
where
  go (cur : Expr) (acc : Array String) : (Array String × Expr) :=
    match cur with
    | .lam name _ body _ => go body (acc.push name.toString)
    | other => (acc, other)

/-- Render a single ranked theorem as a standalone Lean 4 `theorem` declaration
    using a flat, linear-size `let h := ...` chain. -/
def renderTheoremDecl (sig : SandboxSig) (ns : Name) (rank : Nat) (r : RankedThm) :
    Except String String := do
  let idxStr := if rank < 10 then s!"0{rank}" else s!"{rank}"
  let thmName := s!"discovered_{idxStr}"
  let stmt := renderStatement sig ns r.canon r.needsDummyVar
  let (binders, body) := peelProofLambdas r.proof
  let spine := collectTransSpine body
  let pad := if binders.isEmpty then "  " else "    "
  let proofBody ←
    if spine.size <= 1 then
      renderProofExpr ns binders body (paren := false)
    else do
      let first ← renderProofExpr ns binders spine[0]! (paren := false)
      let mut lines : Array String := #[s!"let h := {first}"]
      for i in [1 : spine.size] do
        let st ← renderProofExpr ns binders spine[i]! (paren := false)
        lines := lines.push s!"let h := h.trans ({st})"
      lines := lines.push "h"
      pure (s!"\n{pad}".intercalate lines.toList)
  let proofTerm :=
    if binders.isEmpty then
      s!"  {proofBody}"
    else
      s!"  fun {" ".intercalate binders.toList} =>\n    {proofBody}"
  let axList := ", ".intercalate (r.verifiedAxioms.toList.map (shortConstName ns))
  let doc :=
    s!"/-- Rank #{rank} | score = {formatScore r.score} " ++
    s!"(utility = {r.utility}, proof_steps = {r.proofSteps}, ast_size = {r.canon.astSize}, " ++
    s!"axioms = [{axList}]) -/"
  return s!"{doc}\ntheorem {thmName} : {stmt} :=\n{proofTerm}\n"

/-- Derive a distinct output namespace per sandbox. -/
def defaultOutputNamespace (sandboxNs : Name) : Name :=
  match sandboxNs with
  | .str _ leaf => Name.mkStr (`TabulaRasa.Discovered) leaf
  | _           => `TabulaRasa.Discovered.Default

/-- Render a complete, standalone Lean 4 module with `#guard_msgs in #print axioms`
    compile-time axiom assertions for every emitted theorem. -/
def emitStandaloneModule (report : ExploreReport) (ns : Name := `TabulaRasa.Sandbox)
    (importMod : Name := `TabulaRasa.Axioms)
    (outNs : Name := defaultOutputNamespace ns) : Except String String := do
  let confStatus := if report.certifiedConfluent then "certified confluent" else "bounded"
  let header :=
    s!"import {importMod}\n\n" ++
    s!"open {ns}\n\n" ++
    "/-!\n" ++
    s!"# TabulaRasa — Discovered Equational Theorems (`{ns}`)\n\n" ++
    s!"Auto-synthesized via KBO unfailing completion + two-tier incremental filter.\n" ++
    s!"- Completion status               : {confStatus}\n" ++
    s!"- Completion steps                : {report.completionSteps}\n" ++
    s!"- Superposition attempts          : {report.superpositions}\n" ++
    s!"- Canonical theorems pooled       : {report.totalPooled}\n" ++
    s!"- Shortest-proof overwrites       : {report.shortestUpdates}\n" ++
    s!"- Active inter-reduced rules      : {report.activeRuleCount}\n" ++
    s!"- Rewrite-tier lemmas             : {report.rewriteTierCount}\n" ++
    s!"- Rejected (subsumed / congr)     : {report.rejectedSubsumed}\n" ++
    s!"- Rejected (≤2-step / NF)         : {report.rejectedRewrite}\n" ++
    s!"- Rejected (KBO simp)             : {report.rejectedSimp}\n" ++
    s!"- Independent novel theorems      : {report.novelCount}\n" ++
    s!"- Emitted top theorems            : {report.topTheorems.size}\n" ++
    "-/\n\n" ++
    s!"namespace {outNs}\n\n"
  let mut body := ""
  for i in [:report.topTheorems.size] do
    let decl ← renderTheoremDecl report.sig ns (i + 1) report.topTheorems[i]!
    body := body ++ decl ++ "\n"
  let mut axiomChecks := "/-! ### Compile-Time Axiom Hygiene Verification (`#guard_msgs in #print axioms`) -/\n\n"
  for i in [:report.topTheorems.size] do
    let rank := i + 1
    let idxStr := if rank < 10 then s!"0{rank}" else s!"{rank}"
    let r := report.topTheorems[i]!
    let axNames := (r.verifiedAxioms.toList.map (shortConstName ns)).mergeSort (· < ·)
    let axList := ", ".intercalate axNames
    let fullThmName := s!"{outNs}.discovered_{idxStr}"
    axiomChecks := axiomChecks ++
      s!"/-- info: '{fullThmName}' depends on axioms: [{axList}] -/\n" ++
      s!"#guard_msgs in\n" ++
      s!"#print axioms discovered_{idxStr}\n\n"
  return header ++ body ++ axiomChecks ++ s!"end {outNs}\n"

/-- Convenience `#eval` entry point for running TabulaRasa directly inside Lean. -/
def runAndPrint (cfg : ExploreConfig := {}) (importMod : Name := `TabulaRasa.Axioms) :
    MetaM Unit := do
  let report ← explore cfg
  match emitStandaloneModule report cfg.sandboxNamespace importMod with
  | .ok code   => IO.println code
  | .error err => throwError "Emission failed: {err}"

end TabulaRasa

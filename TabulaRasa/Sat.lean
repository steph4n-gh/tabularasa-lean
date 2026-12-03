import TabulaRasa.Explorer
import TabulaRasa.Models

/-!
# TabulaRasa Z3 SMT-LIB2 Finite-Model Oracle (`Sat.lean`)

Untrusted external finite-model oracle invoking `z3` over stdin/stdout (zero FFI,
zero `unsafe`, zero `sorry`) to search finite binary and ternary algebras up to
arbitrary order `n` (e.g., orders `4..10`), **always re-verifying every returned
Cayley table 100% natively in pure Lean** via `binModelSatisfies` / `terModelSatisfies`.

Also renders standalone, **zero-axiom, zero-`native_decide`** Lean 4 finite countermodel
theorems on `Fin n` (verified purely by structural `match`, `rfl`, and `Nat.noConfusion` —
zero `decide`, zero `propext`).
-/

namespace TabulaRasa.Sat

open TabulaRasa TabulaRasa.Models

/-- Verdict from a Z3 finite-model query at a fixed order `n`. -/
inductive SatVerdict (α : Type) where
  | sat (model : α) (witness? : Option (Array Nat))
  | unsat
  | unknown (reason : String)
  deriving Repr, Inhabited

private partial def renderSmtTerm (opSmt : String) (varPrefix : String) : Term → String
  | .var i      => s!"{varPrefix}{i}"
  | .skolem i   => s!"_sk{i}"
  | .app _ args =>
    let argStrs := args.toList.map (renderSmtTerm opSmt varPrefix)
    s!"({opSmt} {" ".intercalate argStrs})"

private def buildEnumDecl (n : Nat) : String :=
  let ctors := (List.range n).map fun i => s!"(e{i})"
  s!"(declare-datatypes ((E 0)) (({" ".intercalate ctors})))"

private def buildBinSmtQuery (order : Nat) (axioms : Array (Term × Term × Nat))
    (refute? : Option (Term × Term × Nat)) (requireEssential : Bool) : String := Id.run do
  let mut lines : Array String := #[
    buildEnumDecl order,
    "(declare-fun op (E E) E)"
  ]
  -- Symmetry break on `e0 * e0 ∈ {e0, e1}`
  if order >= 2 then
    lines := lines.push "(assert (or (= (op e0 e0) e0) (= (op e0 e0) e1)))"
  for (lhs, rhs, nv) in axioms do
    if nv == 0 then
      lines := lines.push s!"(assert (= {renderSmtTerm "op" "v" lhs} {renderSmtTerm "op" "v" rhs}))"
    else
      let binders := (List.range nv).map fun i => s!"(v{i} E)"
      lines := lines.push s!"(assert (forall ({" ".intercalate binders}) (= {renderSmtTerm "op" "v" lhs} {renderSmtTerm "op" "v" rhs})))"
  if requireEssential then
    lines := lines.push "(declare-const ea0 E) (declare-const ea1 E) (declare-const eb E)"
    lines := lines.push "(assert (not (= (op ea0 eb) (op ea1 eb))))"
    lines := lines.push "(declare-const ec E) (declare-const ed0 E) (declare-const ed1 E)"
    lines := lines.push "(assert (not (= (op ec ed0) (op ec ed1))))"
  if let some (rL, rR, rNv) := refute? then
    for i in [:rNv] do
      lines := lines.push s!"(declare-const w{i} E)"
    lines := lines.push s!"(assert (not (= {renderSmtTerm "op" "w" rL} {renderSmtTerm "op" "w" rR})))"
  lines := lines.push "(check-sat)"
  let mut queries : Array String := #[]
  for x in [:order] do
    for y in [:order] do
      queries := queries.push s!"(op e{x} e{y})"
  lines := lines.push s!"(get-value ({" ".intercalate queries.toList}))"
  return "\n".intercalate lines.toList ++ "\n"

private def buildTerSmtQuery (order : Nat) (axioms : Array (Term × Term × Nat))
    (refute? : Option (Term × Term × Nat)) (requireEssential : Bool) : String := Id.run do
  let mut lines : Array String := #[
    buildEnumDecl order,
    "(declare-fun t (E E E) E)"
  ]
  if order >= 2 then
    lines := lines.push "(assert (or (= (t e0 e0 e0) e0) (= (t e0 e0 e0) e1)))"
  for (lhs, rhs, nv) in axioms do
    if nv == 0 then
      lines := lines.push s!"(assert (= {renderSmtTerm "t" "v" lhs} {renderSmtTerm "t" "v" rhs}))"
    else
      let binders := (List.range nv).map fun i => s!"(v{i} E)"
      lines := lines.push s!"(assert (forall ({" ".intercalate binders}) (= {renderSmtTerm "t" "v" lhs} {renderSmtTerm "t" "v" rhs})))"
  if requireEssential then
    lines := lines.push "(declare-const ea0 E) (declare-const ea1 E) (declare-const eb0 E) (declare-const ec0 E)"
    lines := lines.push "(assert (not (= (t ea0 eb0 ec0) (t ea1 eb0 ec0))))"
    lines := lines.push "(declare-const ed0 E) (declare-const ee0 E) (declare-const ee1 E) (declare-const ef0 E)"
    lines := lines.push "(assert (not (= (t ed0 ee0 ef0) (t ed0 ee1 ef0))))"
    lines := lines.push "(declare-const eg0 E) (declare-const eh0 E) (declare-const ei0 E) (declare-const ei1 E)"
    lines := lines.push "(assert (not (= (t eg0 eh0 ei0) (t eg0 eh0 ei1))))"
  if let some (rL, rR, rNv) := refute? then
    for i in [:rNv] do
      lines := lines.push s!"(declare-const w{i} E)"
    lines := lines.push s!"(assert (not (= {renderSmtTerm "t" "w" rL} {renderSmtTerm "t" "w" rR})))"
  lines := lines.push "(check-sat)"
  let mut queries : Array String := #[]
  for x in [:order] do
    for y in [:order] do
      for z in [:order] do
        queries := queries.push s!"(t e{x} e{y} e{z})"
  lines := lines.push s!"(get-value ({" ".intercalate queries.toList}))"
  return "\n".intercalate lines.toList ++ "\n"

/-- Parse `(get-value ...)` output for `e0..e_{n-1}` values in exact query order. -/
private def parseGetValueTable (stdout : String) (expectedLen : Nat) : Option (Array Nat) := Id.run do
  -- Extract every token of the form `e<digits>` that immediately precedes a `)` after a space:
  -- e.g. `((op e0 e0) e1)` → we look at each line/pair `((...) e<k>)`!
  let mut out : Array Nat := Array.mkEmpty expectedLen
  let parts := stdout.splitOn ")"
  -- In Z3 `get-value` output: `(((op e0 e0) e1)\n ((op e0 e1) e2) ...)`
  -- After splitting on `)`, the segment right after `(op eX eY` is ` eK`!
  for seg in parts do
    let trimmed := seg.trimAscii.toString
    if trimmed.startsWith "e" then
      let digits := (trimmed.drop 1).toString
      if !digits.isEmpty && digits.all Char.isDigit then
        if let some v := digits.toNat? then
          out := out.push v
  if out.size == expectedLen then some out else none

private def runZ3Raw (smt : String) (timeoutSec : Nat := 5) : IO (Except String String) := do
  try
    let child ← IO.Process.spawn {
      cmd := "z3"
      args := #["-in", s!"-T:{timeoutSec}"]
      stdin := .piped
      stdout := .piped
      stderr := .piped
    }
    let (stdin, child) ← child.takeStdin
    stdin.putStr smt
    stdin.flush
    drop stdin
    let stdout ← child.stdout.readToEnd
    let stderr ← child.stderr.readToEnd
    let _ ← child.wait
    if stdout.isEmpty && !stderr.isEmpty then
      return .error stderr
    return .ok stdout
  catch e =>
    return .error e.toString
where
  drop (_ : IO.FS.Handle) : IO Unit := pure ()

/-- Query Z3 for a finite binary magma of exact order `order` satisfying `axioms`
    (and optionally refuting `refute?` or requiring essential binary dependence).
    Every returned model is **validated for carrier closure (`entry < order`) and
    re-verified 100% natively in pure Lean** before acceptance.
    Note: `axioms` and `refute?` must only mention the single binary `op` symbol. -/
def findBinModelZ3 (order : Nat) (axioms : Array (Term × Term × Nat))
    (refute? : Option (Term × Term × Nat) := none)
    (requireEssential : Bool := false) (timeoutSec : Nat := 5) :
    IO (SatVerdict BinModel) := do
  if order == 0 then
    return .unknown "Invalid finite-model order 0"
  let smt := buildBinSmtQuery order axioms refute? requireEssential
  match ← runZ3Raw smt timeoutSec with
  | .error err => return .unknown err
  | .ok stdout =>
    let firstLine := (stdout.splitOn "\n").headD "" |>.trimAscii.toString
    if firstLine == "unsat" then
      return .unsat
    else if firstLine == "sat" then
      match parseGetValueTable stdout (order * order) with
      | none => return .unknown s!"Could not parse Z3 table of size {order * order}"
      | some tbl =>
        if !isValidBinTable order tbl then
          return .unknown s!"Z3 returned out-of-range binary table entry for order {order}"
        let m := mkBinFromTable s!"Z3_Bin_{order}" order tbl
        -- Independent native Lean verification!
        if requireEssential && !m.isEssential then
          return .unknown "Z3 model failed native essential-arity check"
        if !axioms.all (fun (l, r, nv) => binModelSatisfies m l r nv) then
          return .unknown "Z3 model failed native axiom verification"
        match refute? with
        | none => return .sat m none
        | some (rL, rR, rNv) =>
          match findBinWitness m rL rR rNv with
          | some w => return .sat m (some w)
          | none   => return .unknown "Z3 model failed native refutation witness check"
    else
      return .unknown firstLine

/-- Query Z3 for a finite ternary algebra of exact order `order`.
    Every returned model is **validated for carrier closure (`entry < order`) and
    re-verified 100% natively in pure Lean**.
    Note: `axioms` and `refute?` must only mention the single ternary `t` symbol. -/
def findTerModelZ3 (order : Nat) (axioms : Array (Term × Term × Nat))
    (refute? : Option (Term × Term × Nat) := none)
    (requireEssential : Bool := false) (timeoutSec : Nat := 5) :
    IO (SatVerdict TerModel) := do
  if order == 0 then
    return .unknown "Invalid finite-model order 0"
  let smt := buildTerSmtQuery order axioms refute? requireEssential
  match ← runZ3Raw smt timeoutSec with
  | .error err => return .unknown err
  | .ok stdout =>
    let firstLine := (stdout.splitOn "\n").headD "" |>.trimAscii.toString
    if firstLine == "unsat" then
      return .unsat
    else if firstLine == "sat" then
      match parseGetValueTable stdout (order * order * order) with
      | none => return .unknown s!"Could not parse Z3 ternary table of size {order * order * order}"
      | some tbl =>
        if !isValidTerTable order tbl then
          return .unknown s!"Z3 returned out-of-range ternary table entry for order {order}"
        let m := mkTerFromTable s!"Z3_Ter_{order}" order tbl
        if requireEssential && !m.isEssential then
          return .unknown "Z3 ternary model failed native essential-arity check"
        if !axioms.all (fun (l, r, nv) => terModelSatisfies m l r nv) then
          return .unknown "Z3 ternary model failed native axiom verification"
        match refute? with
        | none => return .sat m none
        | some (rL, rR, rNv) =>
          match findTerWitness m rL rR rNv with
          | some w => return .sat m (some w)
          | none   => return .unknown "Z3 ternary model failed native refutation witness check"
    else
      return .unknown firstLine

private def renderFinLtProof : Nat → Nat → String
  | 0, n     => s!"Nat.zero_lt_succ {n - 1}"
  | k + 1, n => s!"Nat.succ_lt_succ ({renderFinLtProof k (n - 1)})"

private def renderFinLit (k n : Nat) : String :=
  s!"⟨{k}, {renderFinLtProof k n}⟩"

private def renderUnwrapLt (n : Nat) (kVar hkVar : String) : String := Id.run do
  let mut cur := hkVar
  for _ in [:n] do
    cur := s!"Nat.lt_of_succ_lt_succ ({cur})"
  return s!"False.elim (Nat.not_lt_zero {kVar} ({cur}))"

private def renderNatNeqElim (a b : Nat) (hEq : String) : String := Id.run do
  let mut cur := s!"congrArg Fin.val {hEq}"
  for _ in [:min a b] do
    cur := s!"Nat.succ.inj ({cur})"
  return s!"Nat.noConfusion ({cur})"

private def renderFinMatchRfl : List String → Nat → String → String
  | [], _, _ => "rfl"
  | v :: rest, n, indent =>
    let innerIndent := indent ++ "  "
    let arms := (List.range n).map fun k =>
      let body := renderFinMatchRfl rest n innerIndent
      s!"{indent}| ⟨{k}, _⟩ => {body}"
    let oob := s!"{indent}| ⟨k + {n}, hk⟩ => {renderUnwrapLt n "k" "hk"}"
    s!"match {v} with\n" ++ "\n".intercalate (arms ++ [oob])

private def termHasApp : Term → Bool
  | .app _ _ => true
  | _        => false

/-- Render a standalone, **genuinely zero-axiom** (zero `propext`, zero `decide`,
    zero `native_decide`), `-DwarningAsError=true`-clean Lean 4 finite countermodel
    theorem proving `¬ (∀ (α : Type) (op : α → α → α), Premise → Conclusion)` on `Fin n`. -/
def renderBinRefutationLean (thmName : String) (axEq concEq : CanonEq)
    (m : BinModel) (witness : Array Nat) : String :=
  let n := m.order
  let renderFinTerm (t : Term) : String := renderTerm .anonymous t (paren := false)
  let opUsed := termHasApp axEq.lhs || termHasApp axEq.rhs || termHasApp concEq.lhs || termHasApp concEq.rhs
  let opBinder := if opUsed then "(op : α → α → α)" else "(_ : α → α → α)"
  let axUsed := axEq.lhs.vars ++ axEq.rhs.vars
  let concUsed := concEq.lhs.vars ++ concEq.rhs.vars
  let axBinders := (List.range axEq.numVars).map fun i =>
    if axUsed.contains i then (varBinderName i).toString else "_"
  let axUsedNames := (List.range axEq.numVars).filterMap fun i =>
    if axUsed.contains i then some (varBinderName i).toString else none
  let concBinders := (List.range concEq.numVars).map fun i =>
    if concUsed.contains i then (varBinderName i).toString else "_"
  let axStmt :=
    if axBinders.isEmpty then s!"{renderFinTerm axEq.lhs} = {renderFinTerm axEq.rhs}"
    else s!"∀ {" ".intercalate axBinders} : α, {renderFinTerm axEq.lhs} = {renderFinTerm axEq.rhs}"
  let concStmt :=
    if concBinders.isEmpty then s!"{renderFinTerm concEq.lhs} = {renderFinTerm concEq.rhs}"
    else s!"∀ {" ".intercalate concBinders} : α, {renderFinTerm concEq.lhs} = {renderFinTerm concEq.rhs}"
  let opDecl :=
    if !opUsed then ""
    else
      let rows := (List.range n).map fun x =>
        let yArms := (List.range n).map fun y =>
          s!"      | ⟨{y}, _⟩ => {renderFinLit m.table[x * n + y]! n}"
        let yOob := s!"      | ⟨k + {n}, hk⟩ => {renderUnwrapLt n "k" "hk"}"
        s!"    | ⟨{x}, _⟩ => match y with\n" ++ "\n".intercalate (yArms ++ [yOob])
      let xOob := s!"    | ⟨k + {n}, hk⟩ => {renderUnwrapLt n "k" "hk"}"
      s!"  let op : Fin {n} → Fin {n} → Fin {n} := fun x y => match x with\n" ++
      "\n".intercalate (rows ++ [xOob]) ++ "\n"
  let opArg := if opUsed then "op" else s!"(fun _ _ => {renderFinLit 0 n})"
  let hAxType :=
    if axBinders.isEmpty then s!"{renderFinTerm axEq.lhs} = {renderFinTerm axEq.rhs}"
    else s!"∀ {" ".intercalate axBinders} : Fin {n}, {renderFinTerm axEq.lhs} = {renderFinTerm axEq.rhs}"
  let hAxLam :=
    if axBinders.isEmpty then renderFinMatchRfl axUsedNames n "    "
    else s!"fun {" ".intercalate axBinders} =>\n    {renderFinMatchRfl axUsedNames n "    "}"
  let witArgs := (List.range concEq.numVars).map fun i =>
    renderFinLit (if h : i < witness.size then witness[i] else 0) n
  let hConcCall :=
    if witArgs.isEmpty then s!"h (Fin {n}) {opArg} hAx"
    else s!"h (Fin {n}) {opArg} hAx {" ".intercalate witArgs}"
  let valL := evalBin m witness concEq.lhs
  let valR := evalBin m witness concEq.rhs
  s!"theorem {thmName} : ¬ (∀ (α : Type) {opBinder}, ({axStmt}) → ({concStmt})) :=\n" ++
  s!"  fun h =>\n" ++
  opDecl ++
  s!"  let hAx : {hAxType} :=\n" ++
  s!"    {hAxLam}\n" ++
  s!"  let hConc := {hConcCall}\n" ++
  s!"  {renderNatNeqElim valL valR "hConc"}\n"

end TabulaRasa.Sat

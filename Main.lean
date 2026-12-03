import Lean
import TabulaRasa.Explorer
import TabulaRasa.Atlas
import TabulaRasa.Tests

/-!
# TabulaRasa v3 CLI (`Main.lean`)

Subcommands:
1. Default (single-sandbox discovery):
   `lake exe tabularasa [--module Mod] [--ns Ns] [--steps N] [--top K] [--score utility|depth] [--out path]`
2. `atlas` (Mirror-quotiented Order-4 / Order-5 Magma Atlas, multi-core + JSONL):
   `lake exe tabularasa atlas [--ops 5] [--max-vars 3] [--limit N] [--offset O] [--steps N] [--top K] [--threads T] [--jsonl path] [--out path]`
3. `hunt-ternary` (S₃-quotiented Exhaustive 2-Op or 3-Op Ternary Single-Axiom Hunter):
   `lake exe tabularasa hunt-ternary [--ops 3] [--max-vars 3] [--limit N] [--offset O] [--steps N] [--top K] [--threads T] [--jsonl path] [--out path]`
4. `models` (Evidence-backed finite-model spectrum & refutation inspector):
   `lake exe tabularasa models --module <Mod> [--ns <Ns>] [--steps N] [--z3]`
5. `test` (Soundness & P0 regression test suite):
   `lake exe tabularasa test`
-/

open Lean Meta TabulaRasa TabulaRasa.Atlas TabulaRasa.Tests

private def parseStrFlag (flag : String) (args : List String) : IO (Option String) := do
  let rec go : List String → IO (Option String)
    | f :: v :: rest =>
      if f == flag then return some v else go (v :: rest)
    | [f] =>
      if f == flag then throw (IO.userError s!"Flag `{flag}` requires a value")
      else return none
    | [] => return none
  go args

private def parseNatFlag (flag : String) (args : List String) (defaultVal : Nat) : IO Nat := do
  match ← parseStrFlag flag args with
  | none => return defaultVal
  | some s =>
    match s.toNat? with
    | some n => return n
    | none   => throw (IO.userError s!"Invalid integer for `{flag}`: `{s}`")

private def parseName (s : String) : Name :=
  s.splitOn "." |>.foldl Name.mkStr .anonymous

private def parseScoreMode (args : List String) : IO ScoreMode := do
  match ← parseStrFlag "--score" args with
  | none           => return .utility
  | some "utility" => return .utility
  | some "depth"   => return .depth
  | some other     => throw (IO.userError s!"Invalid `--score` value `{other}` (expected `utility` or `depth`)")

private def writeFileCreatingParents (path : String) (content : String) : IO Unit := do
  let fp : System.FilePath := ⟨path⟩
  if let some parent := fp.parent then
    IO.FS.createDirAll parent
  IO.FS.writeFile fp content

private def writeIfRequested (args : List String) (content : String) (count : Nat) : IO Unit := do
  if let some outPath ← parseStrFlag "--out" args then
    writeFileCreatingParents outPath content
    IO.eprintln s!"[TabulaRasa] Wrote {count} kernel-verified, axiom-audited theorems to {outPath}"

private def writeJsonlIfRequested (args : List String) (records : Array LawRecord) : IO Unit := do
  if let some jsonlPath ← parseStrFlag "--jsonl" args then
    let lines := records.toList.map LawRecord.toJsonLine
    writeFileCreatingParents jsonlPath ("\n".intercalate lines ++ "\n")
    IO.eprintln s!"[TabulaRasa] Streamed {records.size} per-law JSONL records to {jsonlPath}"

def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  match args with
  | "test" :: _ =>
    let env ← importModules #[{ module := `Init }] {} (trustLevel := 1024)
    let ctx : Core.Context := { fileName := "<tests>", fileMap := default, maxHeartbeats := 0 }
    let (_, _) ← (runSoundnessTests.run' {} {}).toIO ctx { env }
  | "frontier-probes" :: rest =>
    let steps := ← parseNatFlag "--steps" rest 500
    let out ← runDeepFrontierProbes steps
    IO.println out
  | "emit-single-axioms" :: rest =>
    let env ← importModules #[{ module := `Init }] {} (trustLevel := 1024)
    let ctx : Core.Context := { fileName := "<single-axioms>", fileMap := default, maxHeartbeats := 0 }
    let (code, _) ← (emitTernarySingleAxiomHelpers.run' {} {}).toIO ctx { env }
    if let some outPath ← parseStrFlag "--out" rest then
      writeFileCreatingParents outPath code
      IO.eprintln s!"[TabulaRasa] Wrote synthesized single-axiom helper proofs to {outPath}"
    else
      IO.println code
  | "atlas" :: rest =>
    let ops     := ← parseNatFlag "--ops" rest 5
    let maxVars := ← parseNatFlag "--max-vars" rest 3
    let limit   := ← parseNatFlag "--limit" rest 500
    let offset  := ← parseNatFlag "--offset" rest 0
    let steps   := ← parseNatFlag "--steps" rest 80
    let topK    := ← parseNatFlag "--top" rest 15
    let threads := ← parseNatFlag "--threads" rest 8
    let outNs := match ← parseStrFlag "--out-ns" rest with
      | some s => parseName s
      | none   => `TabulaRasa.Discovered.Atlas
    let prefixName := (← parseStrFlag "--prefix" rest).getD "atlas"
    let report ← runMagmaAtlasParallel ops maxVars limit offset steps topK threads
    IO.eprintln s!"[TabulaRasa Atlas] Scanned {report.scannedCount} order-{ops} magmas (mod mirror): {report.essentialCount} essential, {report.certifiedConfluentCnt} certified confluent, {report.collapseCount} collapses, {report.finiteOnlyCandidates} no-model-≤3, {report.certifiedSepCount} certified seps, emitting top {report.discoveries.size}."
    writeJsonlIfRequested rest report.records
    let env ← importModules #[{ module := `Init }] {} (trustLevel := 1024)
    let ctx : Core.Context := { fileName := "<atlas>", fileMap := default, maxHeartbeats := 0 }
    let (output, _) ← ((emitSweepModule report outNs prefixName).run' {} {}).toIO ctx { env }
    if !rest.contains "--quiet" then
      IO.println output
    writeIfRequested rest output report.discoveries.size
  | "hunt-ternary" :: rest =>
    let ops     := ← parseNatFlag "--ops" rest 3
    let maxVars := ← parseNatFlag "--max-vars" rest 3
    let limit   := ← parseNatFlag "--limit" rest 2500
    let offset  := ← parseNatFlag "--offset" rest 0
    let steps   := ← parseNatFlag "--steps" rest 80
    let topK    := ← parseNatFlag "--top" rest 15
    let threads := ← parseNatFlag "--threads" rest 8
    let outNs := match ← parseStrFlag "--out-ns" rest with
      | some s => parseName s
      | none   => `TabulaRasa.Discovered.TernaryHunt
    let prefixName := (← parseStrFlag "--prefix" rest).getD "ternary"
    let report ← runTernaryHuntParallel ops maxVars limit offset steps topK threads
    IO.eprintln s!"[TabulaRasa Ternary] Scanned {report.scannedCount} {ops}-op ternary laws (mod S₃): {report.essentialCount} essential, {report.certifiedConfluentCnt} certified confluent, {report.collapseCount} collapses, {report.finiteOnlyCandidates} no-Fin2-model, emitting top {report.discoveries.size}."
    writeJsonlIfRequested rest report.records
    let env ← importModules #[{ module := `Init }] {} (trustLevel := 1024)
    let ctx : Core.Context := { fileName := "<ternary>", fileMap := default, maxHeartbeats := 0 }
    let (output, _) ← ((emitSweepModule report outNs prefixName).run' {} {}).toIO ctx { env }
    if !rest.contains "--quiet" then
      IO.println output
    writeIfRequested rest output report.discoveries.size
  | "models" :: rest =>
    let modFlag? ← parseStrFlag "--module" rest
    let nsFlag?  ← parseStrFlag "--ns" rest
    let modName := match modFlag? with | some s => parseName s | none => `TabulaRasa.Axioms
    let nsName := match nsFlag?, modFlag? with
      | some s, _      => parseName s
      | none,   some m => parseName m
      | none,   none   => `TabulaRasa.Sandbox
    let steps := ← parseNatFlag "--steps" rest 250
    let useZ3 := rest.contains "--z3"
    let env ← importModules #[{ module := modName }] {} (trustLevel := 1024)
    let ctx : Core.Context := { fileName := "<models>", fileMap := default, maxHeartbeats := 0 }
    let (text, _) ← ((inspectSandboxModels nsName steps useZ3).run' {} {}).toIO ctx { env }
    IO.println text
  | _ =>
    let modFlag? ← parseStrFlag "--module" args
    let nsFlag?  ← parseStrFlag "--ns" args
    let modName := match modFlag? with
      | some s => parseName s
      | none   => `TabulaRasa.Axioms
    let nsName := match nsFlag?, modFlag? with
      | some s, _      => parseName s
      | none,   some m => parseName m
      | none,   none   => `TabulaRasa.Sandbox
    let outNs := match ← parseStrFlag "--out-ns" args with
      | some s => parseName s
      | none   => defaultOutputNamespace nsName
    let env ← importModules #[{ module := modName }] {} (trustLevel := 1024)
    let cfg : ExploreConfig := {
      sandboxNamespace := nsName
      maxSteps         := ← parseNatFlag "--steps" args 600
      maxPoolSize      := ← parseNatFlag "--pool" args 4000
      maxPassiveSize   := ← parseNatFlag "--passive" args 2500
      maxSideAstSize   := ← parseNatFlag "--max-side" args 13
      maxTotalAstSize  := ← parseNatFlag "--max-ast" args 22
      maxVars          := ← parseNatFlag "--max-vars" args 5
      maxProofSteps    := ← parseNatFlag "--max-proof" args 40
      topK             := ← parseNatFlag "--top" args 15
      scoreMode        := ← parseScoreMode args
      verbose          := args.contains "--verbose"
    }
    let ctx : Core.Context := {
      fileName := "<tabularasa>"
      fileMap := default
      maxHeartbeats := 0
    }
    let state : Core.State := { env }
    let (report, _) ← ((explore cfg).run' {} {}).toIO ctx state
    let output ←
      match emitStandaloneModule report cfg.sandboxNamespace modName outNs with
      | .ok code   => pure code
      | .error err => throw (IO.userError s!"Emission error: {err}")
    if !args.contains "--quiet" then
      IO.println output
    writeIfRequested args output report.topTheorems.size

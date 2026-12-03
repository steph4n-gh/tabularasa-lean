import Lean
import TabulaRasa.Explorer
import TabulaRasa.Models
import TabulaRasa.Sat
import TabulaRasa.Atlas

/-!
# TabulaRasa v3 Soundness Regression Test Suite (`Tests.lean`)

Explicitly reproduces every P0 soundness bug discovered during the 3-model adversarial
consensus review (Astra 6.2, Gemini 4 Carbon, Claude Fable 5.2) and asserts that every
single one is eliminated:

1. Unorientable axiom (`op x y = op y x`): MUST NOT claim `certifiedConfluent`, and
   `decideFromCompletion` MUST prove both `op x y = op y x` and `op (op x y) z = op z (op y x)`.
2. Atlas #3 (ETP #684, `op x (op y (op (op x z) z)) = y`): `decideFromCompletion` MUST prove
   commutativity `op x y = op y x` and pass zero-axiom `verifyAndRenderParametricTheorem`.
3. `SINGLETON_COLLAPSE` detection: `op x (op y y) = z` MUST be detected by `decideFromCompletion`
   on `(.var 0, .var 1)` with valid endpoints and pass zero-axiom kernel audit.
4. Pruned completion vs genuine confluence: `TwistedMagma` under tight caps MUST have
   `certifiedConfluent = false`, while `CentralGroupoid` (`(xy)(yz) = y`) MUST have
   `certifiedConfluent = true`.
5. Independent expected-type kernel audit: passing a mismatched proof (`Eq.refl x` for
   `∀ x y, x = y`) to `verifyAndRenderParametricTheorem` MUST fail.
6. Alpha-invariance of parameterized wildcard rules: `{op x x = op y y, op (op x x) x = x}`
   MUST prove `op x (op (op y y) y) = op x y` AND `op y (op (op x x) x) = op y x` identically.
7. Essential-arity & native order-3 backtracking refuter: unary `Aff(3:0x+1y+1)` MUST have
   `isEssential = false`, and `findBinModelBacktrack 3` MUST find a non-affine order-3
   countermodel refuting `atlas_01`'s old false `HIDDEN_LEFT_DISTRIB` flag.
8. Mirror ($\mathbb{Z}_2$) and $S_3$ symmetry quotienting: opposite binary laws and $S_3$-permuted
   ternary laws MUST collapse to identical canonical keys.
9. Z3 oracle + native Lean re-verification: `findBinModelZ3 3` MUST find and natively verify
   an order-3 countermodel for `atlas_01 ⊬ HIDDEN_LEFT_DISTRIB`.
-/

namespace TabulaRasa.Tests

open Lean Meta TabulaRasa TabulaRasa.Models TabulaRasa.Sat TabulaRasa.Atlas

private def assertTrue (name : String) (cond : Bool) (detail : String := "") : MetaM Unit := do
  if !cond then
    throwError "TEST FAILED [{name}]: {detail}"
  IO.eprintln s!"  [PASS] {name}"

def runSoundnessTests : MetaM Unit := do
  IO.eprintln "=== TabulaRasa v3 Soundness & Regression Test Suite ==="
  let v0 := Term.var 0
  let v1 := Term.var 1
  let v2 := Term.var 2
  let op (a b : Term) := Term.app `op #[a, b]
  let t (a b c : Term) := Term.app `t #[a, b, c]

  -- Test 1: Commutativity sole axiom (unorientable)
  let commEq := (canonicalizeEq (op v0 v1) (op v1 v0)).1
  let commSig := mkSingleOpSig `op 2 `ax commEq
  let commComp := runTermCompletion commSig { maxSteps := 40 }
  assertTrue "1a. Commutativity is NOT certified confluent" (!commComp.certifiedConfluent)
    "Unoriented `op x y = op y x` falsely marked certifiedConfluent!"
  let commSelf := tryProveFromCompletion commSig commComp (op v0 v1) (op v1 v0)
  assertTrue "1b. Commutativity proves itself" commSelf.isSome
    "decideFromCompletion failed to prove `op x y = op y x` from itself!"
  let commComp2 := tryProveFromCompletion commSig commComp (op (op v0 v1) v2) (op v2 (op v1 v0))
  assertTrue "1c. Ground-Skolemized ordered rewriting proves `(xy)z = z(yx)` from comm" commComp2.isSome
    "Ground-Skolemized ordered rewriting failed on `(xy)z = z(yx)`!"

  -- Test 2: Atlas #3 (ETP #684) proves commutativity (fixes published false negative!)
  let e684 := (canonicalizeEq (op v0 (op v1 (op (op v0 v2) v2))) v1).1
  let e684Sig := mkSingleOpSig `op 2 `ax e684
  let e684Comp := runTermCompletion e684Sig { maxSteps := 120, maxPoolSize := 300, maxPassiveSize := 240, maxSideAstSize := 11, maxTotalAstSize := 18, maxVars := 4, maxProofSteps := 36 }
  match tryProveFromCompletion e684Sig e684Comp (op v0 v1) (op v1 v0) with
  | none => throwError "TEST FAILED [2. ETP #684 proves commutativity]: could not derive `op x y = op y x`"
  | some ch =>
    let commCanon := (canonicalizeEq (op v0 v1) (op v1 v0)).1
    let (_, fl, _) := canonicalizeEq (op v0 v1) (op v1 v0)
    let cleanCh := if fl then invertChain ch else ch
    let _ ← verifyAndRenderParametricTheorem "test_e684_comm" `op 2 `ax e684.lhs e684.rhs e684.numVars commCanon cleanCh false
    assertTrue s!"2. ETP #684 proves commutativity (steps={cleanCh.size}, 0 axioms)" true

  -- Test 3: SINGLETON_COLLAPSE detector works and passes 0-axiom audit
  let collEq := (canonicalizeEq (op v0 (op v1 v1)) v2).1
  let collSig := mkSingleOpSig `op 2 `ax collEq
  let collComp := runTermCompletion collSig { maxSteps := 40 }
  match tryProveFromCompletion collSig collComp v0 v1 with
  | none => throwError "TEST FAILED [3. SINGLETON_COLLAPSE]: failed to detect `x = y`"
  | some ch =>
    let xyCanon := (canonicalizeEq v0 v1).1
    let (_, fl, _) := canonicalizeEq v0 v1
    let cleanCh := if fl then invertChain ch else ch
    let _ ← verifyAndRenderParametricTheorem "test_collapse" `op 2 `ax collEq.lhs collEq.rhs collEq.numVars xyCanon cleanCh false
    assertTrue s!"3. SINGLETON_COLLAPSE detected & verified (steps={cleanCh.size})" true

  -- Test 4: Pruned TwistedMagma NOT certifiedConfluent vs CentralGroupoid IS certifiedConfluent
  let tmEq := (canonicalizeEq (op v0 (op (op v1 v0) v2)) (op v1 (op v2 v0))).1
  let tmComp := runTermCompletion (mkSingleOpSig `op 2 `ax tmEq)
    { maxSteps := 60, maxSideAstSize := 11, maxTotalAstSize := 18, maxVars := 4, maxProofSteps := 32 }
  assertTrue "4a. Pruned TwistedMagma is NOT certifiedConfluent" (!tmComp.certifiedConfluent && tmComp.pruned)
    s!"pruned={tmComp.pruned}, certifiedConfluent={tmComp.certifiedConfluent}, steps={tmComp.steps}"
  let cgEq := (canonicalizeEq (op (op v0 v1) (op v1 v2)) v1).1
  let cgComp := runTermCompletion (mkSingleOpSig `op 2 `ax cgEq)
    { maxSteps := 120, maxSideAstSize := 13, maxTotalAstSize := 22, maxVars := 5, maxProofSteps := 40 }
  assertTrue "4b. CentralGroupoid IS certifiedConfluent" cgComp.certifiedConfluent
    s!"pruned={cgComp.pruned}, active={cgComp.active.size}, steps={cgComp.steps}"

  -- Test 5: Expected-type audit rejects mismatched proof
  let badRejected ←
    try
      let _ ← verifyAndRenderParametricTheorem "test_bad" `op 2 `ax commEq.lhs commEq.rhs commEq.numVars
        (canonicalizeEq v0 v1).1 #[] false
      pure false
    catch _ =>
      pure true
  assertTrue "5. Kernel auditor rejects mismatched proof (`Eq.refl` for `x = y`)" badRejected
    "verifyAndRenderParametricTheorem silently accepted mismatched proof!"

  -- Test 6: Alpha-invariance of wildcard-constant rules (Carbon's counterexample!)
  let wcSig : SandboxSig := {
    carrier := `α, ops := #[(`op, 2)]
    baseAxioms := #[
      { name := `ax1, numBinders := 2, lhs := op v0 v0, rhs := op v1 v1 },
      { name := `ax2, numBinders := 1, lhs := op (op v0 v0) v0, rhs := v0 }
    ]
    unaryZero? := none, const0? := none
  }
  let wcComp := runTermCompletion wcSig { maxSteps := 30 }
  let pA := tryProveFromCompletion wcSig wcComp (op v0 (op (op v1 v1) v1)) (op v0 v1)
  let pB := tryProveFromCompletion wcSig wcComp (op v1 (op (op v0 v0) v0)) (op v1 v0)
  assertTrue "6. Wildcard rules preserve alpha-invariance on Carbon's counterexample" (pA.isSome && pB.isSome)
    s!"pA={pA.isSome}, pB={pB.isSome}"

  -- Test 7: Essential-arity & native order-3 backtracking refuter
  let unaryM := mkBinFromTable "unary" 3 #[1, 2, 0,  1, 2, 0,  1, 2, 0]
  assertTrue "7a. Unary `0x+1y+1 (mod 3)` has isEssential = false" (!unaryM.isEssential)
    "Unary model misclassified as essential!"
  -- Law `op x (op x (op y x)) = y` vs `HIDDEN_LEFT_DISTRIB`
  let a1Eq := (canonicalizeEq (op v0 (op v0 (op v1 v0))) v1).1
  let ldist := (canonicalizeEq (op v0 (op v1 v2)) (op (op v0 v1) (op v0 v2))).1
  let btRef := findBinModelBacktrack 3 #[(a1Eq.lhs, a1Eq.rhs, a1Eq.numVars)]
    (some (ldist.lhs, ldist.rhs, ldist.numVars)) false 40000
  assertTrue "7b. Native backtracking finds order-3 refutation of `op x (op x (op y x)) = y ⊢ LEFT_DISTRIB`" btRef.isFound
    "Backtracking order-3 solver missed known countermodel!"

  -- Test 8: Symmetry quotienting (mirror binary & S₃ ternary)
  let mL := canonicalizeBinModMirror (op v0 (op v0 (op v1 v0))) v1
  let mR := canonicalizeBinModMirror (op (op (op v0 v1) v0) v0) v1
  assertTrue "8a. Binary mirror laws collapse to identical canonical key" (mL == mR)
    s!"{renderTerm .anonymous mL.lhs} vs {renderTerm .anonymous mR.lhs}"
  let tA := canonicalizeTerModS3 (t (t v0 v0 v1) v0 v2) v1
  let tB := canonicalizeTerModS3 (t v2 v0 (t v1 v0 v0)) v1
  assertTrue "8b. Ternary S₃-permuted laws collapse to identical canonical key" (tA == tB)
    s!"{renderTerm .anonymous tA.lhs} vs {renderTerm .anonymous tB.lhs}"

  -- Test 9: Z3 oracle + native Lean re-verification
  match ← findBinModelZ3 3 #[(a1Eq.lhs, a1Eq.rhs, a1Eq.numVars)]
      (some (ldist.lhs, ldist.rhs, ldist.numVars)) false 5 with
  | .sat m (some w) =>
    assertTrue s!"9. Z3 found & natively verified order-3 refutation (tbl={m.table}, wit={formatWitness w})" true
  | other =>
    throwError "TEST FAILED [9. Z3 oracle]: expected verified sat countermodel, got {repr other}"

  -- Test 10: Round-2 Astra P0-1 — Skolem name collision immunity (disjoint `.skolem` AST node)
  let evilOpName := Name.mkStr `_TabulaRasa_Skolem "s000000"
  let evilOp (a b : Term) := Term.app evilOpName #[a, b]
  let lpEq := (canonicalizeEq (evilOp v0 v1) v0).1
  let lpSig := mkSingleOpSig evilOpName 2 `ax lpEq
  let lpComp := runTermCompletion lpSig { maxSteps := 40 }
  let assocRes := tryProveFromCompletion lpSig lpComp (evilOp (evilOp v0 v1) v2) (evilOp v0 (evilOp v1 v2))
  assertTrue "10a. Operation named `_TabulaRasa_Skolem.s000000` still proves associativity" assocRes.isSome
    "Skolem name collision broke `op x y = x ⊢ associativity`!"
  let fConstSig : SandboxSig := {
    carrier := `α, ops := #[(`f, 1), (evilOpName, 0)]
    baseAxioms := #[{ name := `ax, numBinders := 0, lhs := .app `f #[.app evilOpName #[]], rhs := .app evilOpName #[] }]
    unaryZero? := some `f, const0? := some evilOpName
  }
  let fConstComp := runTermCompletion fConstSig { maxSteps := 40 }
  let bogusRes := tryProveFromCompletion fConstSig fConstComp (.app `f #[.app `f #[v0]]) v0
  assertTrue "10b. Constant named `_TabulaRasa_Skolem.s000000` does NOT falsely prove `f(f(x)) = x`" bogusRes.isNone
    "Skolem aliasing produced bogus proof of `f(f(x)) = x` from `f(c) = c`!"

  -- Test 11: Round-2 Astra P0-2 — Out-of-range table rejection & zero-axiom countermodel emitter
  assertTrue "11a. Out-of-range order-1 table `#[9]` rejected" (!isValidBinTable 1 #[9])
  assertTrue "11b. Out-of-range order-2 binary table `#[9,0,0,0]` rejected" (!isValidBinTable 2 #[9, 0, 0, 0])
  assertTrue "11c. Out-of-range order-2 ternary table `#[9,..]` rejected" (!isValidTerTable 2 (Array.replicate 8 9))
  let badM := mkBinFromTable "bad" 1 #[9]
  assertTrue "11d. `findBinWitness` returns `none` on out-of-range table"
    (findBinWitness badM (op v0 v0) v0 1).isNone
  let refSrc := renderBinRefutationLean "test_ref_zero_ax" a1Eq ldist
    (mkBinFromTable "m3" 3 #[1, 2, 0, 2, 0, 1, 0, 1, 2]) #[0, 0, 0]
  assertTrue "11e. `renderBinRefutationLean` emits zero-`decide` proof" ((refSrc.splitOn "decide").length == 1)

  -- Test 12: Round-2 Astra/Carbon P1 — KBO ground-totality on identically-printing distinct `Name`s
  let nFlat := Name.mkStr .anonymous "a.b"
  let nNested := Name.mkStr (Name.mkStr .anonymous "a") "b"
  let kboTestSig : SandboxSig := {
    carrier := `α, ops := #[(nFlat, 0), (nNested, 0)], baseAxioms := #[], unaryZero? := none, const0? := none
  }
  let tFlat := Term.app nFlat #[]
  let tNested := Term.app nNested #[]
  assertTrue "12. KBO compares identically-printing distinct `Lean.Name`s strictly"
    (kboGt kboTestSig tFlat tNested != kboGt kboTestSig tNested tFlat)
    "Identically-printing distinct names compared incomparable!"

  -- Test 13: Round-2 Astra P1 — Ternary sharding boundaries & binder-capture avoidance
  let sh0 := generateTernary3OpAxioms `t 2 1 70
  let sh1 := generateTernary3OpAxioms `t 2 1 71
  let sh2 := generateTernary3OpAxioms `t 2 1 72
  assertTrue "13a. Ternary 3-op `--limit 1` shards have exact size 1 and zero overlap"
    (sh0.size == 1 && sh1.size == 1 && sh2.size == 1 && sh0[0]! != sh1[0]! && sh1[0]! != sh2[0]!)
    s!"sizes=({sh0.size},{sh1.size},{sh2.size})"
  let rep2 ← runTernaryHuntParallel 2 6 1 9 20 5 1
  assertTrue "13b. Ternary 2-op shard `--offset 9 --limit 1` scans exactly 1 candidate"
    (rep2.scannedCount == 1) s!"scanned={rep2.scannedCount}"
  let xOp := Term.app `x #[v0, v0]
  let xEq := (canonicalizeEq xOp v0).1
  let renderedX ← verifyAndRenderParametricTheorem "test_op_named_x" `x 2 `ax xEq.lhs xEq.rhs xEq.numVars xEq
    #[{ axiomIdx := 0, inv := false, path := [], args := #[v0], before := xOp, after := v0 }] false
  assertTrue "13c. Operation named `x` avoids binder capture (`∀ y : α, x y y = y`)"
    ((renderedX.splitOn "∀ y : α, x y y = y").length > 1) renderedX

  -- Test 14: Round-3 Astra #1, #2, #4 — No premature TRIVIAL_MODELS_ONLY skip, CLI validation, pure-var refutation
  let repRow636 ← runMagmaAtlasParallel 4 3 1 636 40 5 1
  let rec636 := repRow636.records[0]!
  assertTrue "14a. Binary 4-op law `(x*y)*(z*(x*x)) = x` is NOT skipped as TRIVIAL_MODELS_ONLY and runs completion"
    (rec636.classification == "NO_ESSENTIAL_MODEL_LE3" && rec636.steps > 0)
    s!"cls={rec636.classification}, steps={rec636.steps}, ax={rec636.axiomStmt}"
  let mut rejectedOps4 := false
  try
    let _ ← runTernaryHuntParallel 4 3 1 0 10 1 1
  catch _ =>
    rejectedOps4 := true
  assertTrue "14b. `runTernaryHuntParallel` rejects unsupported `--ops 4` instead of silently running 3-op"
    rejectedOps4 "runTernaryHuntParallel 4 did not throw!"
  let repTer2v2 ← runTernaryHuntParallel 2 2 10 0 20 5 1
  let allLe2 := repTer2v2.records.all fun r => (r.axiomStmt.splitOn "z").length == 1
  assertTrue "14c. `runTernaryHuntParallel --ops 2 --max-vars 2` respects `maxVars = 2`"
    (repTer2v2.scannedCount > 0 && allLe2) s!"scanned={repTer2v2.scannedCount}"
  let pureVarAx := (canonicalizeEq v0 v0).1
  let pureVarConc := (canonicalizeEq v0 v1).1
  let pureRefSrc := renderBinRefutationLean "test_pure_var_ref" pureVarAx pureVarConc
    (mkBinFromTable "m2" 2 #[0, 0, 0, 0]) #[0, 1]
  assertTrue "14d. `renderBinRefutationLean` omits unused `op` binder on pure-variable equations"
    ((pureRefSrc.splitOn "(_ : α → α → α)").length > 1 && (pureRefSrc.splitOn "let op :").length == 1)
    pureRefSrc

  IO.eprintln "=== ALL 14 SOUNDNESS & REGRESSION TEST GROUPS PASSED ==="

end TabulaRasa.Tests

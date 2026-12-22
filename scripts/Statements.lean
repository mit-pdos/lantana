/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lean
open Lean Meta

/-!
The closed statements of Lantana. Usage, from the repository root, on a built tree:
`lake env lean --run scripts/Statements.lean OUTDIR`. `scripts/check-statements.sh` runs it and
compares its output with the base `scripts/statements/`.

It imports `Lantana` and selects the closed theorems, those an example or the toy machine ends
with, by their module (`isClosedModule`) and their name (`isClosedName`). For each it writes
`OUTDIR/<name>.txt`, the statement as Lean prints it, and `OUTDIR/reaches/<name>.txt`, its module
and the constants of Lantana that the statement reaches through types and the bodies of
definitions (not through proofs). `OUTDIR/reaches/defs.txt` holds the type, and the body of a
definition, of every constant reached. A constant whose type or body mentions the logic (the BI,
the algebra, the proof mode and the base logic of Iris-Lean, or the package NoStepIndex) is shown
and not followed: a statement that reaches it is a statement about the logic. It prints the
number of theorems and of constants reached.
-/

/-- The last components of the names of closed theorems: a suffix of `closedSuffixes`, or one of
`closedNames` (the two halves of the callback's theorem and the toy machine's theorems). -/
def closedSuffixes : List String := ["adequacy", "liveness_safety", "safety_of", "flag_stays"]

@[inherit_doc closedSuffixes]
def closedNames : List String :=
  ["safety", "liveness", "toy_theorem", "toy_theorem_of_strongFair", "toy_corollary",
   "toy_adequacy_of_strongFair"]

/-- The name of a closed theorem, by its last component. -/
def isClosedName : Name → Bool
  | .str _ s => closedNames.contains s || closedSuffixes.any (s.endsWith ·)
  | _ => false

/-- The modules of closed theorems: the examples (a component `Examples`, the budgeted ones
included) and the system of the toy machine (`….ToyMach.System.…`). -/
def isClosedModule (m : Name) : Bool :=
  let cs := m.components
  m.getRoot == `Lantana && (cs.contains `Examples || (cs.zip cs.tail).contains (`ToyMach, `System))

/-- The modules whose constants are the logic. -/
def isLogicModule (m : Name) : Bool :=
  m.getRoot == `NoStepIndex ||
    [`Iris.BI, `Iris.Algebra, `Iris.ProofMode, `Iris.Instances, `Iris.BaseLogic].any
      (·.isPrefixOf m)

/-- The module of the constant `n`. -/
def moduleOf (env : Environment) (n : Name) : Option Name := do
  let idx ← env.getModuleIdxFor? n
  env.header.moduleNames[idx.toNat]?

/-- The constants that the type and the body of `ci` mention, its constructors' types for an
inductive type. -/
def mentions (env : Environment) (ci : ConstantInfo) : Array Name :=
  match ci with
  | .defnInfo d => ci.type.getUsedConstants ++ d.value.getUsedConstants
  | .inductInfo i => i.ctors.foldl (init := ci.type.getUsedConstants) fun acc k =>
      match env.find? k with
      | some kc => acc ++ kc.type.getUsedConstants
      | none => acc
  | _ => ci.type.getUsedConstants

/-- A constant of the logic: its type or body mentions a constant of a module of the logic. -/
def isLogicConst (env : Environment) (ci : ConstantInfo) : Bool :=
  (mentions env ci).any fun c => (moduleOf env c).any isLogicModule

/-- The kind of a constant, as `defs.txt` writes it. -/
def kindOf : ConstantInfo → String
  | .defnInfo _ => "def"
  | .inductInfo _ => "inductive"
  | .ctorInfo _ => "ctor"
  | .thmInfo _ => "theorem"
  | .opaqueInfo _ => "opaque"
  | .axiomInfo _ => "axiom"
  | .recInfo _ => "rec"
  | .quotInfo _ => "quot"

/-- The constants to follow from a constant of Lantana that is not of the logic. -/
def successors (env : Environment) (ci : ConstantInfo) : Array Name :=
  match ci with
  | .defnInfo _ | .inductInfo _ | .opaqueInfo _ | .axiomInfo _ => mentions env ci
  | .ctorInfo k => #[k.induct]
  | _ => #[]

unsafe def main (args : List String) : IO UInt32 := do
  let [outDir] := args
    | IO.eprintln "usage: lake env lean --run scripts/Statements.lean OUTDIR"; return 1
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let env ← importModules #[{ module := `Lantana }] {} (loadExts := true)
  let opts : Options := ({} : Options)
    |>.insert `pp.maxSteps (DataValue.ofNat 100000000)
    |>.insert `pp.deepTerms (DataValue.ofBool true)
    |>.insert `pp.proofs (DataValue.ofBool false)
    |>.insert `format.width (DataValue.ofNat 110)
  let ctx : Core.Context := { fileName := "<statements>", fileMap := default, options := opts }
  let pp (e : Expr) : IO String := do
    let (f, _) ← ((ppExpr e).run' {} {}).toIO ctx { env := env }
    pure (f.pretty 110)
  -- the text of a reached constant
  let describe (n : Name) (ci : ConstantInfo) (logic : Bool) : IO String := do
    let head := s!"{if logic then "logic " else ""}{kindOf ci} {n} : {← pp ci.type}"
    match ci with
    | .defnInfo d => return s!"{head} :=\n{← pp d.value}"
    | .inductInfo i =>
      let mut s := head
      for c in i.ctors do
        if let some cc := env.find? c then s := s ++ s!"\n  | {c} : {← pp cc.type}"
      return s
    | _ => return head
  IO.FS.createDirAll (outDir ++ "/reaches")
  let mut described : Std.HashMap Name String := {}
  let mut count := 0
  for (n, ci) in env.constants.toList do
    let .thmInfo _ := ci | continue
    let some m := moduleOf env n | continue
    unless isClosedModule m && isClosedName n && !n.isInternalDetail do continue
    let mut seen : Std.HashSet Name := {}
    let mut todo : Array Name := ci.type.getUsedConstants
    let mut reached : Array String := #[]
    let mut logicReached : Array String := #[]
    while !todo.isEmpty do
      let c := todo.back!
      todo := todo.pop
      if seen.contains c then continue
      seen := seen.insert c
      unless (moduleOf env c).any (·.getRoot == `Lantana) do continue
      let some cci := env.find? c | continue
      let logic := isLogicConst env cci
      reached := reached.push c.toString
      if logic then logicReached := logicReached.push c.toString
      unless described.contains c do
        described := described.insert c (← describe c cci logic)
      unless logic do todo := todo ++ successors env cci
    IO.FS.writeFile s!"{outDir}/{n}.txt" s!"theorem {n} :\n{← pp ci.type}\n"
    let lines (a : Array String) := "\n".intercalate (a.qsort (· < ·)).toList
    IO.FS.writeFile s!"{outDir}/reaches/{n}.txt"
      s!"module: {m}\n\n== reaches\n{lines reached}\n\n== logic-level\n{lines logicReached}\n"
    count := count + 1
  let defs := (described.toArray.qsort (·.1.toString < ·.1.toString)).map (·.2 ++ "\n\n")
  IO.FS.writeFile s!"{outDir}/reaches/defs.txt" (String.join defs.toList)
  IO.println s!"{count} theorems, {described.size} constants"
  return 0

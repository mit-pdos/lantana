import NoStepIndex
open Lean

/-! Review check: the definitions of the package that the statement of an adequacy theorem unfolds to,
by directory, for the interface's closing theorem and for the theorems below it. Same notion of
"unfolds to" as `scripts/StatementBase.lean`. -/

def roots : List Name :=
  [``NoStepIndex.Sig.triple_adequacy, ``NoStepIndex.Sig.wp_adequacy, ``NoStepIndex.pwp_adequacy_heap,
   ``NoStepIndex.pwp_adequacy, ``NoStepIndex.twp_total_heap, ``NoStepIndex.fupd_soundness_of_holds]

def pkgModule? (env : Environment) (n : Name) : Option Name := do
  let m := env.header.moduleNames[(← env.getModuleIdxFor? n).toNat]!
  if m.getRoot == `NoStepIndex then some m else none

def unfoldsTo (env : Environment) (root : Name) : NameSet := Id.run do
  let mut seen : NameSet := {}
  let mut todo := [root]
  while !todo.isEmpty do
    let n := todo.head!
    todo := todo.tail!
    if seen.contains n then continue
    seen := seen.insert n
    let some ci := env.find? n | continue
    let mut used := ci.type.getUsedConstants
    match ci with
    | .defnInfo d => if n != root then used := used ++ d.value.getUsedConstants
    | .opaqueInfo d => used := used ++ d.value.getUsedConstants
    | .inductInfo d => used := used ++ d.ctors.toArray
    | _ => pure ()
    for c in used do
      if (pkgModule? env c).isSome && !seen.contains c then todo := c :: todo
  return seen.erase root

def isDefinition (env : Environment) (n : Name) : Bool :=
  !n.isInternalDetail && !isAuxRecursor env n && !isNoConfusion env n &&
    match env.find? n with
    | some (.defnInfo _) | some (.inductInfo _) | some (.opaqueInfo _) => true
    | _ => false

def dirOf (m : Name) : String :=
  let cs := (m.replacePrefix `NoStepIndex .anonymous).components.map (·.toString)
  match cs with
  | [a] => a
  | a :: b :: _ => if a == "Model" || a == "ProgramLogic" || a == "HeapLang" || a == "Lib" then a ++ "/" ++ b else a
  | [] => "?"

run_cmd do
  let env ← getEnv
  for root in roots do
    unless env.contains root do
      IO.println s!"{root}: not a constant"; continue
    let mut byDir : Std.HashMap String Nat := {}
    let mut total := 0
    let mut files : NameSet := {}
    for n in (unfoldsTo env root).toList do
      if isDefinition env n then
        if let some m := pkgModule? env n then
          byDir := byDir.insert (dirOf m) (byDir.getD (dirOf m) 0 + 1)
          total := total + 1
          files := files.insert m
    let parts := (byDir.toArray.qsort (fun a b => a.1 < b.1)).toList.map fun (d, k) => s!"{d} {k}"
    IO.println s!"{root.replacePrefix `NoStepIndex .anonymous}: {total} definitions in {files.size} files: {", ".intercalate parts}"

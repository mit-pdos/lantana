/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NoStepIndex
open Lean

/-!
What the closing theorems say: the definitions of the package that their statements unfold to.
Usage, from the package directory, on a built tree: `lake env lean scripts/StatementBase.lean`.

The statement of a theorem unfolds to a constant when the constant occurs in it, in the type of
a constant it unfolds to, or in the value of a definition it unfolds to; the proof of a theorem
is not followed. For each theorem of `closing`, the file prints the modules of the package that
declare such a definition, with their number of definitions, and fails (an error, so a nonzero
exit status) when one of them is neither on the critical path (`Model/`, `ProgramLogic/`,
`IProp.lean`) nor in `beside`: the signature, the heap and HeapLang's state. So a reader of the
critical path and of those four files has read every definition of the package that the closing
theorems are stated with. For the first theorem of `closing` it prints the definitions of each
module by name, on lines that start with four spaces.
-/

/-- The closing theorems of the interface. -/
def closing : List Name :=
  [``NoStepIndex.Sig.triple_adequacy, ``NoStepIndex.Sig.wp_adequacy, ``NoStepIndex.Sig.twp_total,
    ``NoStepIndex.Sig.total_triple_adequacy]

/-- The modules off the critical path that a closing theorem is stated with. -/
def beside : List Name :=
  [`NoStepIndex.HeapLang.Sig.Basic, `NoStepIndex.Lib.Heap.Heap, `NoStepIndex.HeapLang.Basic,
    `NoStepIndex.HeapLang.Adequacy]

/-- The module `m` is on the critical path. -/
def onPath (m : Name) : Bool :=
  m == `NoStepIndex.IProp || (`NoStepIndex.Model).isPrefixOf m
    || (`NoStepIndex.ProgramLogic).isPrefixOf m

/-- The module of the package that declares `n`, if one does. -/
def pkgModule? (env : Environment) (n : Name) : Option Name := do
  let m := env.header.moduleNames[(← env.getModuleIdxFor? n).toNat]!
  if m.getRoot == `NoStepIndex then some m else none

/-- The constants of the package that the statement of `root` unfolds to. -/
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

/-- The constant is a definition that a reader meets: not a theorem, a constructor, a recursor or
a declaration that Lean generates. -/
def isDefinition (env : Environment) (n : Name) : Bool :=
  !n.isInternalDetail && !isAuxRecursor env n && !isNoConfusion env n &&
    match env.find? n with
    | some (.defnInfo _) | some (.inductInfo _) | some (.opaqueInfo _) => true
    | _ => false

run_cmd do
  let env ← getEnv
  let mut bad := false
  for root in closing do
    unless env.contains root do
      throwError "{root} is not a constant"
    let mut byMod : Std.HashMap Name (Array Name) := {}
    for n in (unfoldsTo env root).toList do
      if isDefinition env n then
        if let some m := pkgModule? env n then
          byMod := byMod.insert m ((byMod.getD m #[]).push n)
    let mods := byMod.toArray.qsort (fun a b => a.1.toString < b.1.toString)
    let onP := mods.filter (onPath ·.1)
    let off := mods.filter (!onPath ·.1)
    let count (ms : Array (Name × Array Name)) := ms.foldl (· + ·.2.size) 0
    IO.println s!"{root}: stated with {count mods} definitions of the package, {count onP} in \
      {onP.size} files of the critical path and {count off} in {off.size} files beside it"
    for (m, ds) in mods do
      if !onPath m then
        IO.println s!"  {if beside.contains m then "beside the path" else "NOT ALLOWED"}: {m} \
          ({ds.size})"
      if !onPath m && !beside.contains m then
        bad := true
    if root == closing.head! then
      for (m, ds) in mods do
        let sorted := (ds.qsort (·.toString < ·.toString)).toList.map
          fun n => (n.replacePrefix `NoStepIndex .anonymous).toString
        IO.println s!"    {m.replacePrefix `NoStepIndex .anonymous} ({ds.size}): \
          {" ".intercalate sorted}"
  if bad then
    throwError "a closing theorem is stated with a definition off the critical path that is not \
      of the signature, the heap or HeapLang's state (NOT ALLOWED above)"
  IO.println "statement base: ok"

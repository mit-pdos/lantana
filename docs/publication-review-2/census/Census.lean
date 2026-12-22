import NoStepIndex
import Lean
open Lean Meta Elab Command

/-!
Reference census of the package `NoStepIndex` (review tool; not part of the package).

For every user-written declaration `D` of the package (one that has a declaration range of its
own), list the user-written declarations of the package that mention `D` in their type or value
(through their auxiliary declarations too), by the part of the package that mentions it.
Usage, from a built copy of `no-step-index/`: `CENSUS_OUT=<directory> lake env lean <this file>`; writes
`census.tsv` (one row per declaration; a `private` one has its internal name and the kind
`private …`) and `edges.tsv` (used, user, module of the user) there. Run on a
copy whose `example`s are named (`name-examples.py`), so that what only an `example` uses is counted.
-/

def partOf (m : Name) : String :=
  let s := m.toString
  let pre (p : String) := s.startsWith p
  if pre "NoStepIndex.Tests." then "tests"
  else if pre "NoStepIndex.Examples." then "examples"
  else if pre "NoStepIndex.Limits." then "limits"
  else if pre "NoStepIndex.Extensions." then "ext"
  else if pre "NoStepIndex.ProofMode." then "pm"
  else if pre "NoStepIndex.HeapLang.Lib." then "hllib"
  else if pre "NoStepIndex.HeapLang.Sig." then "sig"
  else if pre "NoStepIndex.HeapLang." then "hl"
  else if pre "NoStepIndex.Lib." then "lib"
  else if pre "NoStepIndex.Prelude." then "prelude"
  else if pre "NoStepIndex.Model." || pre "NoStepIndex.ProgramLogic." || s == "NoStepIndex.IProp"
    then "path"
  else "root"

def parts : Array String :=
  #["path", "prelude", "pm", "ext", "lib", "hl", "sig", "hllib", "examples", "tests", "limits", "root"]

def pkgModule? (env : Environment) (n : Name) : Option Name := do
  let i ← env.getModuleIdxFor? n
  let m := env.header.moduleNames[i.toNat]!
  if m.getRoot == `NoStepIndex then some m else none

/-- Is the name an auxiliary one (`_proof_1`, `match_1`, `eq_1`, …)? A private name
(`_private.<module>.0.<name>`) is judged by its user-facing part: a `private` declaration is a
declaration like any other. -/
def isDetail (n : Name) : Bool := (privateToUserName n).isInternalDetail

/-- The owner of a constant: the inductive type of a constructor or projection, and otherwise the
longest prefix of its name that is a user-written declaration (has a declaration range). -/
partial def ownerOf (env : Environment) (hasRange : Name → Bool) (n : Name) : Name := Id.run do
  if let some (.ctorInfo c) := env.find? n then
    return c.induct
  if let some p := env.getProjectionFnInfo? n then
    if let some (.ctorInfo c) := env.find? p.ctorName then
      return c.induct
  let rec go (k : Name) : Name :=
    if hasRange k && !isDetail k then k
    else match k with
      | .str p _ => if p.isAnonymous then n else go p
      | .num p _ => if p.isAnonymous then n else go p
      | .anonymous => n
  return go n

def kindOf (env : Environment) (n : Name) (ci : ConstantInfo) : MetaM String := do
  if isClass env n then return "class"
  if isStructure env n then return "structure"
  if ← isInstance n then return "instance"
  match ci with
  | .inductInfo _ => return "inductive"
  | .thmInfo _ => return "theorem"
  | .axiomInfo _ => return "axiom"
  | .opaqueInfo _ => return "opaque"
  | .defnInfo _ =>
    match ← getReducibilityStatus n with
    | .reducible => return "abbrev"
    | _ => return "def"
  | _ => return "other"

run_cmd liftTermElabM do
  let env ← getEnv
  let outDir := (← IO.getEnv "CENSUS_OUT").getD "."
  -- all constants of the package
  let mut pkg : Array (Name × Name × ConstantInfo) := #[]
  for (n, ci) in env.constants.toList do
    if let some m := pkgModule? env n then
      pkg := pkg.push (n, m, ci)
  -- which have a declaration range of their own
  let mut ranged : NameSet := {}
  let mut lineOf : NameMap Nat := {}
  for (n, _, _) in pkg do
    if let some r ← findDeclarationRangesCore? n then
      ranged := ranged.insert n
      lineOf := lineOf.insert n r.range.pos.line
  let hasRange := fun n => ranged.contains n
  let owner := fun n => ownerOf env hasRange n
  -- the primary declarations
  let mut prim : NameMap (Name × ConstantInfo) := {}
  for (n, m, ci) in pkg do
    if owner n == n && hasRange n && !isDetail n then
      prim := prim.insert n (m, ci)
  -- edges: user -> used
  let mut users : NameMap NameSet := {}
  for (n, _, ci) in pkg do
    let o := owner n
    for u in ci.getUsedConstantsAsSet.toList do
      if (pkgModule? env u).isSome then
        let ou := owner u
        if ou != o then
          users := users.insert ou ((users.getD ou {}).insert o)
  -- the full edge list: used, user, module of the user
  let mut edges : Array String := #[]
  for (used, us) in users.toList do
    for u in us.toList do
      let um := (pkgModule? env u).map (·.toString) |>.getD "?"
      edges := edges.push s!"{used}\t{u}\t{um}"
  IO.FS.writeFile (outDir ++ "/edges.tsv")
    ("\n".intercalate edges.toList ++ "\n")
  let simps ← getSimpTheorems
  let mut out : Array String := #[]
  let header := "name\tmodule\tline\tkind\tsimp\tusers\tsame_module\t" ++
    "\t".intercalate parts.toList ++ "\tsample_users"
  out := out.push header
  let mut rows : Array (String × Nat × String) := #[]
  for (n, (m, ci)) in prim.toList do
    let k ← kindOf env n ci
    let k := if isPrivateName n then "private " ++ k else k
    let us := (users.getD n {}).toList
    let mut same := 0
    let mut counts : Std.HashMap String Nat := {}
    for u in us do
      match pkgModule? env u with
      | some um =>
        if um == m then same := same + 1
        counts := counts.insert (partOf um) (counts.getD (partOf um) 0 + 1)
      | none => pure ()
    let isSimp := simps.isLemma (.decl n)
    let sample := ", ".intercalate ((us.take 8).map (·.toString))
    let line := lineOf.getD n 0
    let row := s!"{n}\t{m}\t{line}\t{k}\t{if isSimp then "simp" else ""}\t{us.length}\t{same}\t" ++
      "\t".intercalate (parts.toList.map fun p => toString (counts.getD p 0)) ++ s!"\t{sample}"
    rows := rows.push (m.toString, line, row)
  let sorted := rows.qsort fun a b => a.1 < b.1 || (a.1 == b.1 && a.2.1 < b.2.1)
  for r in sorted do out := out.push r.2.2
  IO.FS.writeFile (outDir ++ "/census.tsv")
    ("\n".intercalate out.toList ++ "\n")
  logInfo m!"primary declarations: {prim.size}; constants of the package: {pkg.size}"

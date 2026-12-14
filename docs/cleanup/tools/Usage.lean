import Lean

/-!
Survey of uses in the package NoStepIndex, for the cleanup (`docs/cleanup/`).
`lake env lean --run <this file>`, from `no-step-index/` on a built tree, prints one TSV row per
user-written declaration of the package:

  name, kind, module, line, endLine, users in the theory, users in the examples,
  users in its own module, simp, private, the other modules that use it

It reads the compiled environment, so it does not see: anonymous `example` blocks, `rfl` lemmas
that `simp` uses, instances reached only by instance search, macros and notations.  A row with
no user is a candidate, not a verdict: search the name in the sources, then let the build decide.

A user of `d` is another user-written declaration whose type or value mentions `d` or one of the
constants generated from it (a constructor, a projection, an auxiliary definition, a recursor).
-/
open Lean

def kindOf (env : Environment) (n : Name) (ci : ConstantInfo) : String :=
  if Lean.Meta.isInstanceCore env n then "instance" else
  match ci with
  | .thmInfo _ => "theorem"
  | .axiomInfo _ => "axiom"
  | .opaqueInfo _ => "opaque"
  | .quotInfo _ => "quot"
  | .recInfo _ => "rec"
  | .ctorInfo _ => "ctor"
  | .inductInfo _ =>
    if isClass env n then "class" else if isStructure env n then "structure" else "inductive"
  | .defnInfo _ =>
    if (env.getProjectionFnInfo? n).isSome then "field"
    else match getReducibilityStatusCore env n with
      | .reducible => "abbrev"
      | _ => "def"

/-- The user-written declaration that a constant belongs to. -/
partial def owner (env : Environment) (n : Name) : Name :=
  if env.find? n |>.isNone then n else
  -- constructors and projections belong to their type
  match env.find? n with
  | some (.ctorInfo c) => owner env c.induct
  | some (.recInfo r) => match r.all with | a :: _ => owner env a | [] => n
  | _ =>
    match env.getProjectionFnInfo? n with
    | some p => match env.find? p.ctorName with
      | some (.ctorInfo c) => owner env c.induct
      | _ => n
    | none =>
      let u := (privateToUserName? n).getD n
      if u.isInternalDetail || isAuxRecursor env n || isNoConfusion env n then
        match n with
        | .str p _ => if p.isAnonymous then n else owner env p
        | .num p _ => if p.isAnonymous then n else owner env p
        | .anonymous => n
      else
        let s := u.toString
        if s.endsWith ".inj" || s.endsWith ".injEq" || s.endsWith ".sizeOf_spec" ||
            s.endsWith ".ctorIdx" || s.endsWith ".below" || s.endsWith ".brecOn" ||
            s.endsWith ".casesOn" || s.endsWith ".recOn" || s.endsWith ".eq_def" ||
            s.endsWith ".induct" || s.endsWith ".eq_1" || s.endsWith ".eq_2" ||
            s.endsWith ".eq_3" || s.endsWith ".eq_4" || s.endsWith ".eq_5" ||
            s.endsWith ".induct_unfolding" || s.endsWith ".fun_cases" ||
            s.endsWith ".toCtorIdx" || s.endsWith ".ofNat" || s.endsWith ".ext_iff" then
          match n with
          | .str p _ => owner env p
          | _ => n
        else n

unsafe def main : IO Unit := do
  enableInitializersExecution
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := `NoStepIndex }] {} (loadExts := true)
  let mods := env.header.moduleNames
  let inPkg (n : Name) : Option Name := do
    let idx ← env.getModuleIdxFor? n
    let m := mods[idx.toNat]!
    if m.getRoot == `NoStepIndex then some m else none
  -- uses: owner of user → owners used
  let mut users : Std.HashMap Name (Std.HashSet Name) := {}
  let mut decls : Std.HashSet Name := {}
  for (n, ci) in env.constants.toList do
    let some _ := inPkg n | continue
    let o := owner env n
    decls := decls.insert o
    let mut cs := ci.type.getUsedConstants
    if let some v := ci.value? (allowOpaque := true) then cs := cs ++ v.getUsedConstants
    match ci with
    | .inductInfo i =>
      for c in i.ctors do
        if let some cc := env.find? c then cs := cs ++ cc.type.getUsedConstants
    | _ => pure ()
    for c in cs do
      let some _ := inPkg c | continue
      let oc := owner env c
      if oc != o then
        users := users.insert oc ((users.getD oc {}).insert o)
  let simpExt := Lean.Meta.simpExtension
  let simps := simpExt.getState env
  for o in decls.toList do
    let some ci := env.find? o | continue
    let some m := inPkg o | continue
    let k := kindOf env o ci
    if k == "rec" || k == "ctor" || k == "field" then continue
    let us := (users.getD o {}).toList
    let mut th := 0
    let mut ex := 0
    let mut own := 0
    for u in us do
      match inPkg u with
      | some um =>
        if um == m then own := own + 1
        else if (um.toString.splitOn ".Examples.").length > 1 then ex := ex + 1
        else th := th + 1
      | none => pure ()
    let (l1, l2) := match declRangeExt.find? (level := .exported) env o with
      | some r => (toString r.range.pos.line, toString r.range.endPos.line)
      | none => ("?", "?")
    let isSimp := simps.lemmaNames.contains (.decl o)
    let mut ums : Std.HashSet Name := {}
    for u in us do
      if let some um := inPkg u then
        if um != m then ums := ums.insert um
    let umsS := ",".intercalate (ums.toList.map fun x => (x.replacePrefix `NoStepIndex .anonymous).toString)
    let priv := if isPrivateName o then "private" else ""
    let u := (privateToUserName? o).getD o
    IO.println s!"{u}\t{k}\t{m}\t{l1}\t{l2}\t{th}\t{ex}\t{own}\t{if isSimp then "simp" else ""}\t{priv}\t{umsS}"

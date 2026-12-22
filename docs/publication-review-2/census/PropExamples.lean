import NoStepIndex
import Lean
open Lean Meta Elab Command

/-!
Two lists for the reference census (review tool; not part of the package). Run on a built copy
of the package whose `example`s are named (`name-examples.py`):
`CENSUS_OUT=<directory> lake env lean <this file>`.

* `prop-examples.txt` (module, name): the named examples whose statement is a proposition. The
  second pass of `name-examples.py` makes them theorems.
* `shared-aux.tsv` (auxiliary proof, its owner, the other declaration, module, kind, constant,
  head symbol of the statement proved):
  every mention of an auxiliary proof `X._proof_n` by a declaration other than `X`. For a
  definition (kind `def`) such a mention is, as a rule, a hit of Lean's cache of auxiliary
  theorems (`Lean.Meta.mkAuxTheorem`, `cache := true`): a second proof of the same statement in
  the same file was written, checked and not stored, so what it uses leaves no trace in the
  environment. For a theorem it is the unfolding of `X` in a proof, and harmless.
-/

def pkgModule? (env : Environment) (n : Name) : Option Name := do
  let i ← env.getModuleIdxFor? n
  let m := env.header.moduleNames[i.toNat]!
  if m.getRoot == `NoStepIndex then some m else none

def isProofAux (n : Name) : Bool :=
  match n with
  | .str _ s => s.startsWith "_proof_"
  | _ => false

/-- Strip auxiliary suffixes: the longest prefix that is not an internal detail. -/
partial def userOf (n : Name) : Name :=
  if (privateToUserName n).isInternalDetail then
    match n with
    | .str p _ => if p.isAnonymous then n else userOf p
    | .num p _ => if p.isAnonymous then n else userOf p
    | .anonymous => n
  else n

run_cmd liftTermElabM do
  let env ← getEnv
  let outDir := (← IO.getEnv "CENSUS_OUT").getD "."
  let mut shared : Array String := #[]
  let mut props : Array String := #[]
  for (n, ci) in env.constants.toList do
    if let some m := pkgModule? env n then
      if let .str _ s := n then
        if s.startsWith "ex_" then
          if ← isProp ci.type then props := props.push s!"{m}\t{s}"
      let o := userOf n
      for u in ci.getUsedConstantsAsSet.toList do
        if isProofAux u && (pkgModule? env u).isSome then
          let ou := userOf u.getPrefix
          if ou != o then
            let k := match ci with
              | .defnInfo _ => "def" | .thmInfo _ => "thm" | .opaqueInfo _ => "opaque" | _ => "other"
            let head := match (env.find? u).map (·.type.getForallBody.getAppFn) with
              | some (.const c _) => c.toString | _ => "(other)"
            shared := shared.push s!"{u}\t{ou}\t{o}\t{m}\t{k}\t{n}\t{head}"
  IO.FS.writeFile (outDir ++ "/shared-aux.tsv") ("\n".intercalate shared.qsort.toList ++ "\n")
  IO.FS.writeFile (outDir ++ "/prop-examples.txt") ("\n".intercalate props.qsort.toList ++ "\n")
  logInfo m!"mentions of an auxiliary proof outside its owner: {shared.size}; named examples that are propositions: {props.size}"

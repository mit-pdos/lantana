import Lantana.HeapLang.Examples.HandoffClient
import Lantana.HeapLang.Examples.FlagStable
import Lantana.HeapLang.Examples.Nondet
import Lantana.HeapLang.Examples.ExtendedInt

open Lean Meta Elab Command

/-- `seal_spec T as N`: from `T : ∀ xs, ∃ μ, B μ` define `N : ∀ xs, Measure → Prop` with
`N xs μ := B μ` (irreducible), `N.ex : ∀ xs, ∃ μ, N xs μ`, `N.out : N xs μ → B μ`. -/
elab "seal_spec " id:ident " as " nm:ident : command => do
  let c ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
  let info ← getConstInfo c
  let n := nm.getId
  let lvls := info.levelParams
  let us := lvls.map mkLevelParam
  let (defVal, defTy) ← liftTermElabM <| forallTelescope info.type fun xs body => do
    let some (_, p) := body.app2? ``Exists | throwError "not an existential: {body}"
    let v ← mkLambdaFVars xs p
    let t ← mkForallFVars xs (← inferType p)
    return (← instantiateMVars v, ← instantiateMVars t)
  liftCoreM <| addDecl <| .defnDecl
    { name := n, levelParams := lvls, type := defTy, value := defVal,
      hints := .abbrev, safety := .safe }
  let thmTy ← liftTermElabM <| forallTelescope info.type fun xs _ => do
    let nconst := mkAppN (mkConst n us) xs
    let t ← mkForallFVars xs (← mkAppM ``Exists #[nconst])
    instantiateMVars t
  liftCoreM <| addDecl <| .thmDecl
    { name := n ++ `ex, levelParams := lvls, type := thmTy, value := mkConst c us }
  let (outTy, outVal) ← liftTermElabM <| forallTelescope info.type fun xs body => do
    let some (_, p) := body.app2? ``Exists | throwError "not an existential: {body}"
    let nconst := mkAppN (mkConst n us) xs
    withLocalDeclD `μ (← whnf (← inferType p)).bindingDomain! fun μ => do
      let pb := (mkApp p μ).headBeta
      withLocalDeclD `h (mkApp nconst μ) fun h => do
        let t ← mkForallFVars (xs ++ #[μ, h]) pb
        let v ← mkLambdaFVars (xs ++ #[μ, h]) h
        return (← instantiateMVars t, ← instantiateMVars v)
  liftCoreM <| addDecl <| .thmDecl
    { name := n ++ `out, levelParams := lvls, type := outTy, value := outVal }
  liftCoreM <| setReducibilityStatus n .irreducible

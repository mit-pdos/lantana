import Seal
open Lantana Lantana.HeapLang.Examples

seal_spec Flag.init_spec as FLAG_INIT
seal_spec Flag.set_spec as FLAG_SET
seal_spec Flag.wait_spec as FLAG_WAIT
seal_spec Flag.init_thread_spec as FLAG_INIT_THREAD
seal_spec Flag.set_thread_spec as FLAG_SET_THREAD
seal_spec Handoff.send_spec as HANDOFF_SEND
seal_spec Handoff.receive_spec as HANDOFF_RECEIVE
seal_spec FlagStable.init_spec as FLAGST_INIT
seal_spec FlagStable.set_spec as FLAGST_SET
seal_spec FlagStable.wait_spec as FLAGST_WAIT
seal_spec FlagStable.init_thread_spec as FLAGST_INIT_THREAD
seal_spec FlagStable.set_thread_spec as FLAGST_SET_THREAD
seal_spec Nondet.nest_spec as NONDET_NEST
seal_spec Nondet.nondet_spec as NONDET_NONDET
seal_spec ExtendedInt.lwp_lt as EXTINT_LT

open Lean Meta Elab Command in
/-- `skolem_spec T as N`: `N.fuel := Classical.choose T`, `N.spec := Classical.choose_spec T`. -/
elab "skolem_spec " id:ident " as " nm:ident : command => do
  let c ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
  let info ← getConstInfo c
  let n := nm.getId
  let lvls := info.levelParams
  let us := lvls.map mkLevelParam
  let (fv, ft, sv, st) ← liftTermElabM <| forallTelescope info.type fun xs _ => do
    let pf := mkAppN (mkConst c us) xs
    let f ← mkAppM ``Classical.choose #[pf]
    let fv ← mkLambdaFVars xs f
    let ft ← mkForallFVars xs (← inferType f)
    return (← instantiateMVars fv, ← instantiateMVars ft, pf, xs.size)
  liftCoreM <| addDecl <| .defnDecl
    { name := n ++ `fuel, levelParams := lvls, type := ft, value := fv,
      hints := .opaque, safety := .safe }
  liftCoreM <| setReducibilityStatus (n ++ `fuel) .irreducible
  let _ := sv; let _ := st
  let (tv, tt) ← liftTermElabM <| forallTelescope info.type fun xs body => do
    let some (_, p) := body.app2? ``Exists | throwError "not an existential: {body}"
    let pf := mkAppN (mkConst c us) xs
    let sp ← mkAppM ``Classical.choose_spec #[pf]
    let fuel := mkAppN (mkConst (n ++ `fuel) us) xs
    let ty := (mkApp p fuel).headBeta
    return (← instantiateMVars (← mkLambdaFVars xs sp), ← instantiateMVars (← mkForallFVars xs ty))
  liftCoreM <| addDecl <| .thmDecl
    { name := n ++ `spec, levelParams := lvls, type := tt, value := tv }

skolem_spec Flag.init_spec as FlagInit
skolem_spec Flag.set_spec as FlagSet
skolem_spec Flag.wait_spec as FlagWait
skolem_spec Handoff.send_spec as HandoffSend
skolem_spec Handoff.receive_spec as HandoffReceive

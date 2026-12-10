/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.Trace.RegistryCut
public import Lantana.ProgramLogic.CutLift

/-! # The weakest precondition over a cut that registers

`lwpCutReg b s i E e Φ` is `lWP e @ s; i; E {{ Φ }}` over the domain cut at `b`, with the registry
over the cut (`regStateCut b`) as temporal layer: it opens invariants and registers formulas only
below `b`, so it has a rank (`lwpCutReg_hasRank`) and can be stored in an invariant. The tactic
`lwp_cut_reg` enters it; `lwp_lift_cut_reg` runs it over a domain that contains the cut, at the
full temporal layer; `lwpCut_lwpCutReg` makes a judgment that registers nothing one that does.
-/

@[expose] public noncomputable section

namespace Lantana

open Iris Iris.BI NoStepIndex
open Iris.ProgramLogic (Language EvContext)

variable {Expr State Event Val Ectx : Type} {GF : WorldSig}
variable [Language Expr State Event Val] [EvContext Expr Ectx] {Idx : Type}
  [Fairness.Assumptions Idx Expr State] [Crash Expr State Event Val]

/-- `lWP e @ s; i; E {{ Φ }}` over the domain cut at `b`, registering below `b`. -/
def lwpCutReg [InvGS GF] [ModelGS Idx GF] [LantanaGS Expr State Event Val GF] (b : GF.I)
    (s : Stuckness) (i : ThreadId) (E : CoPset) (e : Expr) (Φ : Val → IProp GF) : IProp GF :=
  letI : InvDomain GF := InvDomain.cut b
  letI := regTemporalInterpCut (Expr := Expr) (State := State) (Event := Event) (GF := GF) b
  lWP e @ s; i; E {{ Φ }}

section Rules

variable [InvGS GF] [ModelGS Idx GF] [LantanaGS Expr State Event Val GF] {b : GF.I}
  {s : Stuckness} {i : ThreadId} {E : CoPset} {e : Expr} {Φ Ψ : Val → IProp GF}

/-- `lwpCutReg` is `lWP` at the cut domain and the registry over the cut. -/
theorem lwpCutReg_eq : lwpCutReg b s i E e Φ =
    (letI : InvDomain GF := InvDomain.cut b
     letI := regTemporalInterpCut (Expr := Expr) (State := State) (Event := Event) (GF := GF) b
     lWP e @ s; i; E {{ Φ }}) :=
  rfl

/-- One unfolding of `lwpCutReg`: `lwp.pre` over the cut, its recursive occurrences over the
same cut. -/
theorem lwpCutReg_unfold : lwpCutReg b s i E e Φ ⊣⊢
    (letI : InvDomain GF := InvDomain.cut b
     letI := regTemporalInterpCut (Expr := Expr) (State := State) (Event := Event) (GF := GF) b
     lwp.pre s (fun i E e Φ => lwpCutReg b s i E e Φ) i E e Φ) :=
  letI : InvDomain GF := InvDomain.cut b
  letI := regTemporalInterpCut (Expr := Expr) (State := State) (Event := Event) (GF := GF) b
  lwp_unfold

theorem lwpCutReg_wand :
    lwpCutReg b s i E e Φ ⊢ (∀ v, Φ v -∗ Ψ v) -∗ lwpCutReg b s i E e Ψ :=
  letI : InvDomain GF := InvDomain.cut b
  letI := regTemporalInterpCut (Expr := Expr) (State := State) (Event := Event) (GF := GF) b
  lwp_wand

theorem lwpCutReg_mono (h : ∀ v, Φ v ⊢ Ψ v) : lwpCutReg b s i E e Φ ⊢ lwpCutReg b s i E e Ψ :=
  letI : InvDomain GF := InvDomain.cut b
  letI := regTemporalInterpCut (Expr := Expr) (State := State) (Event := Event) (GF := GF) b
  lwp_mono h

end Rules

section Tactic

open Lean Elab Tactic Meta

/-- `lwp_cut_reg` enters the cut of the judgment `lwpCutReg b s i E e Φ` in the conclusion of the
goal: it unfolds every judgment over the same cut (in the hypotheses too) to `lWP` and makes the
cut domain `InvDomain.cut b`, the registry over the cut `regTemporalInterpCut b` and its
registration (`TemporalRegister`) local instances, so that the rules and tactics of `lWP` and the
registering rules apply. -/
syntax (name := lwpCutRegTac) "lwp_cut_reg" : tactic

elab_rules : tactic
  | `(tactic| lwp_cut_reg) => withMainContext do
    let goal ← getMainGoal
    let tgt ← instantiateMVars (← goal.getType)
    let isCut (x : Lean.Expr) : Bool := x.isAppOf ``lwpCutReg && !x.hasLooseBVars
    let some j := (if tgt.isApp then tgt.appArg!.find? isCut else none) <|> tgt.find? isCut
      | throwError "lwp_cut_reg: the goal has no judgment `lwpCutReg`"
    let some body ← unfoldDefinition? j
      | throwError "lwp_cut_reg: cannot unfold{indentExpr j}"
    let some m := body.find? (·.isAppOfArity ``InvDomain.cut 2)
      | throwError "lwp_cut_reg: no cut in{indentExpr body}"
    let some te := body.find? (fun x => x.isAppOf ``regTemporalInterpCut && !x.hasLooseBVars)
      | throwError "lwp_cut_reg: no temporal layer in{indentExpr body}"
    let tty ← instantiateMVars (← inferType te)
    let #[ex, st, ev, gf] := tty.getAppArgs.extract 0 4
      | throwError "lwp_cut_reg: unexpected temporal layer{indentExpr tty}"
    let info ← getConstInfoDefn ``lwpCutReg
    let unfold (x : Lean.Expr) : Lean.Expr :=
      (info.value.instantiateLevelParams info.levelParams x.getAppFn.constLevels!).beta
        x.getAppArgs
    let step (x : Lean.Expr) : Option Lean.Expr :=
      if x.isAppOfArity ``lwpCutReg j.getAppNumArgs then
        let y := unfold x
        if y.find? (·.isAppOfArity ``InvDomain.cut 2) == some m then some y else none
      else none
    let mut tgt' := tgt
    for _ in [0:64] do
      let t := tgt'.replace step
      if t == tgt' then break
      tgt' := t
    replaceMainGoal [← goal.replaceTargetDefEq tgt']
    let b ← Term.exprToSyntax m.appArg!
    let m ← Term.exprToSyntax m
    let te ← Term.exprToSyntax te
    let ex ← Term.exprToSyntax ex
    let st ← Term.exprToSyntax st
    let ev ← Term.exprToSyntax ev
    let gf ← Term.exprToSyntax gf
    evalTactic (← `(tactic| letI := $m))
    evalTactic (← `(tactic| letI := $te))
    evalTactic (← `(tactic|
      haveI : TemporalRegister $ex $st $ev $gf := regTemporalInterpCut_register $b))

end Tactic

/-! ## The rank -/

section Rank

variable [InvGS GF] [ModelGS Idx GF] [L : LantanaGS Expr State Event Val GF]
  [StateInterpRank Expr State Event GF] [ForkPostRank Expr State Event Val GF] {t : GF.I}

/-- A judgment over the cut at `b` that registers fits at every rank `t ≥ b` at which its
postcondition fits. -/
theorem fits_lwpCutReg {b : GF.I} (hb : b ≤ t) {s : Stuckness} {i : ThreadId} {E : CoPset}
    {e : Expr} {Φ : Val → IProp GF} (hΦ : ∀ v, Fits t (Φ v)) :
    Fits t (lwpCutReg b s i E e Φ) :=
  letI : InvDomain GF := InvDomain.cut b
  letI := regTemporalInterpCut (Expr := Expr) (State := State) (Event := Event) (GF := GF) b
  fits_lwp_of (fun _ _ _ hP => Model.fits_fupd_cut hb hP)
    (fun _ _ hP => fits_mupdBase_cut hb _ hP)
    (fun _ _ _ _ _ _ hP => fits_mprog_cut hb _ _ _ _ _ hP)
    (fun _ _ _ _ _ _ _ hP => fits_mphys_cut hb _ _ _ _ _ _ hP)
    (HasRank.fits_of_le (P := regStateCut (Expr := Expr) (State := State) b) hb) hΦ

instance lwpCutReg_hasRank {b r : GF.I} {s : Stuckness} {i : ThreadId} {E : CoPset} {e : Expr}
    {Φ : Val → IProp GF} [∀ v, HasRank (Φ v) r] [hr : RankEq (Rank.max b r) t] :
    HasRank (lwpCutReg b s i E e Φ) t :=
  ⟨fits_lwpCutReg (hr.eq ▸ Rank.le_max_left b r) fun _ =>
    HasRank.fits_of_le (hr.eq ▸ Rank.le_max_right b r)⟩

end Rank

/-! ## The lift -/

section Lift

variable [InvGS GF] [D : InvDomain GF] [ModelGS Idx GF] [LantanaGS Expr State Event Val GF]
  {b : GF.I} {s : Stuckness} {i : ThreadId} {E : CoPset} {e : Expr}

/-- A judgment over the cut that registers is `lWP` over every domain that contains the cut, at
the full temporal layer. -/
theorem lwp_lift_cut_reg (hb : NSet.Subset (NoStepIndex.cut b) D.dom) {Φ : Val → IProp GF} :
    lwpCutReg b s i E e Φ ⊢ lWP e @ s; i; E {{ Φ }} :=
  lwp_lift_cut_layer hb (regStateCut (Expr := Expr) (State := State) b)
    (regCutFrame (Expr := Expr) (State := State)) (regStateFull_open b) (regStateFull_close b)

/-- A judgment over the cut that registers, run with the postcondition of its receiver, at any
coinduction hypotheses. -/
theorem lwp_lift_cut_reg_wand (hb : NSet.Subset (NoStepIndex.cut b) D.dom)
    {Q Φ : Val → IProp GF} {r g : lwp.Hyp Expr Val GF} :
    lwpCutReg b s i E e Q ⊢ (∀ v, Q v -∗ Φ v) -∗ lWP⟨r, g⟩ e @ s; i; E {{ Φ }} :=
  (lwp_lift_cut_reg hb).trans <| lwp_plain.trans lwp_wand

theorem lwp_lift_cut_reg_full [FullDomain GF] {Φ : Val → IProp GF} :
    lwpCutReg b s i E e Φ ⊢ lWP e @ s; i; E {{ Φ }} :=
  lwp_lift_cut_reg (FullDomain.cut_subset_dom b)

omit D in
/-- A judgment over the cut at `c` that registers nothing is one over every larger cut that
registers. -/
theorem lwpCut_lwpCutReg {c : GF.I} (hcb : c ≤ b) {Φ : Val → IProp GF} :
    lwpCut c s i E e Φ ⊢ lwpCutReg b s i E e Φ :=
  lwp_lift_cut (D := InvDomain.cut b)
    (TI := regTemporalInterpCut (Expr := Expr) (State := State) (Event := Event) (GF := GF) b)
    (NoStepIndex.cut_mono hcb)

end Lift

end Lantana

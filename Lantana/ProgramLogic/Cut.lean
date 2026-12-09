/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.ProgramLogic.WeakestPre
public import Lantana.BaseLogic.Model.Cut

/-! # The weakest precondition over a cut

`lwpCut b s i E e Φ` is the plain `lWP e @ s; i; E {{ Φ }}` over the domain cut at the rank
`b` (`InvDomain.cut b`), with a temporal layer that registers nothing (`TemporalInterp.empty`):
it opens only invariants below `b`, so it has a rank and can be stored in an invariant, and it
is run over a domain that contains the cut after lifting. It takes no domain: it is the same
proposition whatever the domain around it. Here: its equations and
rules, the tactic `lwp_cut` that enters the cut in a proof, and its rank (`fits_lwpCut`,
`lwpCut_hasRank`) when the state interpretation and the forked postcondition have rank zero.
-/

@[expose] public noncomputable section

namespace Lantana

open Iris Iris.BI NoStepIndex
open Iris.ProgramLogic (Language EvContext)
open Fairness.FairnessAssumption (CounterMove)
open scoped NoStepIndex.Lattice

variable {Expr State Event Val Ectx : Type} {GF : WorldSig}
variable [Language Expr State Event Val] [EvContext Expr Ectx] {Idx : Type}
  [Fairness.Assumptions Idx Expr State] [Crash Expr State Event Val]

/-- The temporal layer that holds nothing: the layer of a judgment over a cut. -/
@[reducible] def TemporalInterp.empty [ModelGS Idx GF] [TemporalGS Expr State Event GF]
    [StateInterp Expr State Event GF] : TemporalInterp Expr State Event GF :=
  ⟨iprop(emp)⟩

/-- `lWP e @ s; i; E {{ Φ }}` over the domain cut at `b`, registering nothing. -/
def lwpCut [InvGS GF] [ModelGS Idx GF] [LantanaGS Expr State Event Val GF] (b : GF.I)
    (s : Stuckness) (i : ThreadId) (E : CoPset) (e : Expr) (Φ : Val → IProp GF) : IProp GF :=
  letI : InvDomain GF := InvDomain.cut b
  letI := TemporalInterp.empty (Expr := Expr) (State := State) (Event := Event) (GF := GF)
  lWP e @ s; i; E {{ Φ }}

section Rules

variable [InvGS GF] [ModelGS Idx GF] [LantanaGS Expr State Event Val GF] {b : GF.I}
  {s : Stuckness} {i : ThreadId} {E : CoPset} {e : Expr} {Φ Ψ : Val → IProp GF}

/-- `lwpCut` is `lWP` at the cut domain and the empty temporal layer. -/
theorem lwpCut_eq : lwpCut b s i E e Φ =
    (letI : InvDomain GF := InvDomain.cut b
     letI := TemporalInterp.empty (Expr := Expr) (State := State) (Event := Event) (GF := GF)
     lWP e @ s; i; E {{ Φ }}) :=
  rfl

/-- One unfolding of `lwpCut`: `lwp.pre` over the cut, its recursive occurrences over the
same cut. -/
theorem lwpCut_unfold : lwpCut b s i E e Φ ⊣⊢
    (letI : InvDomain GF := InvDomain.cut b
     letI := TemporalInterp.empty (Expr := Expr) (State := State) (Event := Event) (GF := GF)
     lwp.pre s (fun i E e Φ => lwpCut b s i E e Φ) i E e Φ) :=
  letI : InvDomain GF := InvDomain.cut b
  letI := TemporalInterp.empty (Expr := Expr) (State := State) (Event := Event) (GF := GF)
  lwp_unfold

theorem lwpCut_wand :
    lwpCut b s i E e Φ ⊢ (∀ v, Φ v -∗ Ψ v) -∗ lwpCut b s i E e Ψ :=
  letI : InvDomain GF := InvDomain.cut b
  letI := TemporalInterp.empty (Expr := Expr) (State := State) (Event := Event) (GF := GF)
  lwp_wand

theorem lwpCut_mono (h : ∀ v, Φ v ⊢ Ψ v) : lwpCut b s i E e Φ ⊢ lwpCut b s i E e Ψ :=
  letI : InvDomain GF := InvDomain.cut b
  letI := TemporalInterp.empty (Expr := Expr) (State := State) (Event := Event) (GF := GF)
  lwp_mono h

end Rules

section Tactic

open Lean Elab Tactic Meta

/-- `lwp_cut` enters the cut of the judgment `lwpCut b s i E e Φ` in the conclusion of the goal:
it unfolds every judgment over the same cut (in the hypotheses too) to `lWP` and makes the cut
domain `InvDomain.cut b` and the temporal layer `TemporalInterp.empty` the local instances, so
that the rules and tactics of `lWP` apply. -/
syntax (name := lwpCutTac) "lwp_cut" : tactic

elab_rules : tactic
  | `(tactic| lwp_cut) => withMainContext do
    let goal ← getMainGoal
    let tgt ← instantiateMVars (← goal.getType)
    let isCut (x : Lean.Expr) : Bool := x.isAppOf ``lwpCut && !x.hasLooseBVars
    let some j := (if tgt.isApp then tgt.appArg!.find? isCut else none) <|> tgt.find? isCut
      | throwError "lwp_cut: the goal has no judgment `lwpCut`"
    let some body ← unfoldDefinition? j
      | throwError "lwp_cut: cannot unfold{indentExpr j}"
    let some m := body.find? (·.isAppOfArity ``InvDomain.cut 2)
      | throwError "lwp_cut: no cut in{indentExpr body}"
    let some te := body.find? (·.isAppOf ``TemporalInterp.empty)
      | throwError "lwp_cut: no temporal layer in{indentExpr body}"
    let tty ← instantiateMVars (← inferType te)
    let #[ex, st, ev, gf] := tty.getAppArgs.extract 0 4
      | throwError "lwp_cut: unexpected temporal layer{indentExpr tty}"
    let info ← getConstInfoDefn ``lwpCut
    let unfold (x : Lean.Expr) : Lean.Expr :=
      (info.value.instantiateLevelParams info.levelParams x.getAppFn.constLevels!).beta
        x.getAppArgs
    let step (x : Lean.Expr) : Option Lean.Expr :=
      if x.isAppOfArity ``lwpCut j.getAppNumArgs then
        let y := unfold x
        if y.find? (·.isAppOfArity ``InvDomain.cut 2) == some m then some y else none
      else none
    let mut tgt' := tgt
    for _ in [0:64] do
      let t := tgt'.replace step
      if t == tgt' then break
      tgt' := t
    replaceMainGoal [← goal.replaceTargetDefEq tgt']
    let m ← Term.exprToSyntax m
    let ex ← Term.exprToSyntax ex
    let st ← Term.exprToSyntax st
    let ev ← Term.exprToSyntax ev
    let gf ← Term.exprToSyntax gf
    evalTactic (← `(tactic| letI := $m))
    evalTactic (← `(tactic|
      letI := TemporalInterp.empty (Expr := $ex) (State := $st) (Event := $ev) (GF := $gf)))

end Tactic

/-! ## The rank -/

/-- The postcondition of forked threads has rank zero. -/
class ForkPostRank (Expr State Event Val : Type) (GF : WorldSig) [Language Expr State Event Val]
    [Crash Expr State Event Val] [L : LantanaGS Expr State Event Val GF] : Prop where
  rank : ∀ (j : ThreadId) (v : Val), HasRank (L.forkPost j v) Rank.zero

attribute [instance] ForkPostRank.rank

section Rank

variable [L : LantanaGS Expr State Event Val GF] [StateInterpRank Expr State Event GF]
  [ForkPostRank Expr State Event Val GF] {t : GF.I}

open lwp.Internal in
/-- `lWP` fits at `t` at a postcondition that fits there, if the fancy update, the base update,
the rounds and the temporal layer preserve fitting at `t`. -/
theorem fits_lwp_of [InvGS GF] [InvDomain GF] [ModelGS Idx GF]
    [TemporalInterp Expr State Event GF]
    (hfupd : ∀ (E₁ E₂ : CoPset) (P : IProp GF), Fits t P → Fits t iprop(|={E₁,E₂}=> P))
    (hbase : ∀ (n : Nat) (P : IProp GF), Fits t P → Fits t (mupdBase n P))
    (hprog : ∀ (n tc : Nat) (crashed : ThreadId → Prop) (mv : Idx → CounterMove) (i : ThreadId)
      (P : IProp GF), Fits t P → Fits t (mprog n tc crashed mv i P))
    (hphys : ∀ (n₁ n₂ tc₁ tc₂ : Nat) (crashed₁ crashed₂ : ThreadId → Prop) (P : IProp GF),
      Fits t P → Fits t (mphys n₁ n₂ tc₁ tc₂ crashed₁ crashed₂ P))
    (hT : Fits t (temporalInterp Expr State Event)) {s : Stuckness} {i : ThreadId} {E : CoPset}
    {e : Expr} {Φ : Val → IProp GF} (hΦ : ∀ v, Fits t (Φ v)) :
    Fits t (lWP e @ s; i; E {{ Φ }}) := by
  have hF := pre'_mono (Expr := Expr) (Val := Val) (GF := GF) s
  have hmono : Mono (pre' (Expr := Expr) (Val := Val) (GF := GF) s) := fun _ _ h =>
    Lattice.pi_le_iff_entails.1 (hF (Lattice.pi_le_iff_entails.2 h))
  have hgfp : gfp (pre' s) (i, E, e, Φ) = Lattice.gfp (pre' s) (i, E, e, Φ) :=
    Lattice.le_antisymm
      (Lattice.pi_le_iff_entails.1 (Lattice.gfp_coind fun a => gfp_unfold_1 hmono a) _)
      (gfp_coind (Lattice.pi_le_iff_entails.1 (Lattice.gfp_unfold_le hF)) _)
  have hH : ∀ h n σ tp, Fits t (historyTInterp (Expr := Expr) h n σ tp) := fun _ _ _ _ =>
    (HasRank.fits_of_le (Rank.zero_le t)).sep hT
  have hmupd : ∀ (E₁ E₂ : CoPset) (P : IProp GF), Fits t P →
      Fits t (mupd (Expr := Expr) (State := State) E₁ E₂ P) := fun _ _ _ hP =>
    Fits.forall fun _ => Fits.forall fun _ => Fits.forall fun _ => Fits.forall fun _ =>
      (hH _ _ _ _).wand <| hfupd _ _ _ <| hbase _ _ <| hfupd _ _ _ <| (hH _ _ _ _).sep hP
  have hfork : ∀ j v, Fits t (lwp.liftTerm (GF := GF) j L.forkPost v) := fun _ _ => by
    unfold lwp.liftTerm; exact HasRank.fits_of_le (Rank.zero_le t)
  change Fits t (Lattice.gpaco (pre' s) lwp.clo ⊥ ⊥ (i, E, e, Φ))
  rw [Lattice.gpaco_bot hF (lwp.clo_wcompatible s), ← hgfp]
  refine fits_gfp_of (fun a => ∀ v, Fits t (a.2.2.2 v)) hmono ?_ hΦ
  rintro X hX ⟨i, E, e, Φ⟩ hΦ
  change Fits t (lwp.pre s (fun i E e Φ => X (i, E, e, Φ)) i E e Φ)
  unfold lwp.pre
  split
  · exact hmupd _ _ _ (hΦ _)
  have hν : ∀ e₂ len efs, Fits t iprop(X (i, E, e₂, Φ) ∗
      [∗list] j ↦ ef ∈ efs, X (len + j, ⊤, ef, lwp.liftTerm (len + j) L.forkPost)) :=
    fun e₂ _ _ => (hX (i, E, e₂, Φ) hΦ).sep <| Fits.bigSepL fun _ _ => hX _ fun _ => hfork _ _
  unfold lwp.step
  exact Fits.forall fun _ => Fits.forall fun _ => Fits.forall fun _ => Fits.forall fun _ =>
    Fits.forall fun _ => (fits_pure _ _).imp <| (fits_pure _ _).imp <| (hH _ _ _ _).wand <|
    hfupd _ _ _ <| hbase _ _ <| (fits_pure _ _).sep <| Fits.forall fun _ => Fits.forall fun _ =>
    Fits.forall fun _ => Fits.forall fun _ => (fits_pure _ _).wand <| hprog _ _ _ _ _ _ <|
    hphys _ _ _ _ _ _ _ <| hbase _ _ <| hfupd _ _ _ <| (hH _ _ _ _).sep <| hν _ _ _

variable [InvGS GF] [ModelGS Idx GF]

/-- A judgment over the cut at `b` fits at every rank `t ≥ b` at which its postcondition
fits. -/
theorem fits_lwpCut {b : GF.I} (hb : b ≤ t) {s : Stuckness} {i : ThreadId} {E : CoPset}
    {e : Expr} {Φ : Val → IProp GF} (hΦ : ∀ v, Fits t (Φ v)) :
    Fits t (lwpCut b s i E e Φ) :=
  letI : InvDomain GF := InvDomain.cut b
  letI := TemporalInterp.empty (Expr := Expr) (State := State) (Event := Event) (GF := GF)
  fits_lwp_of (fun _ _ _ hP => Model.fits_fupd_cut hb hP)
    (fun _ _ hP => fits_mupdBase_cut hb _ hP)
    (fun _ _ _ _ _ _ hP => fits_mprog_cut hb _ _ _ _ _ hP)
    (fun _ _ _ _ _ _ _ hP => fits_mphys_cut hb _ _ _ _ _ _ hP) (fits_emp t) hΦ

instance lwpCut_hasRank {b r : GF.I} {s : Stuckness} {i : ThreadId} {E : CoPset} {e : Expr}
    {Φ : Val → IProp GF} [∀ v, HasRank (Φ v) r] [hr : RankEq (Rank.max b r) t] :
    HasRank (lwpCut b s i E e Φ) t :=
  ⟨fits_lwpCut (hr.eq ▸ Rank.le_max_left b r) fun _ =>
    HasRank.fits_of_le (hr.eq ▸ Rank.le_max_right b r)⟩

end Rank

end Lantana

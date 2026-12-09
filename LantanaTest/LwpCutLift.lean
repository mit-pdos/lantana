/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.ProgramLogic.CutLift
public import Lantana.BaseLogic.Invariants

/-! Tests for lifting the weakest precondition over a cut (`Lantana/ProgramLogic/CutLift.lean`):
the bracket with a trivial middle; a judgment over the cut proved at the cut's instances; one
stored in an invariant with an exclusive token beside it, taken out once and run over the whole
domain; a persistent stored specification run twice with the receiver's postcondition; a
judgment over the cut at `c` run inside one over the cut at `b`, then lifted; the axioms of the
lift. The rank of `lwpCut` is a hypothesis here. -/

namespace LantanaTest.LwpCutLift

open Iris Iris.BI Iris.ProofMode Lantana NoStepIndex
open Iris.ProgramLogic (Language EvContext)

variable {Expr State Event Val Ectx : Type} {GF : WorldSig}
variable [Language Expr State Event Val] [EvContext Expr Ectx] [Crash Expr State Event Val]
variable {Idx : Type} [InvGS GF] [D : InvDomain GF] [ModelGS Idx GF]
  [LantanaGS Expr State Event Val GF] [TemporalInterp Expr State Event GF]
  [Fairness.Assumptions Idx Expr State]
variable {N : Namespace} {s : Stuckness} {i : ThreadId} {e : Expr} {Φ Q : Val → IProp GF}

/-! ## The bracket -/

/-- An opening and a closing over the cut, with nothing between them. -/
example {b : GF.I} (hb : NSet.Subset (cut b) D.dom) {E₁ E₂ : CoPset} (hE : E₂ ⊆ E₁)
    (P : IProp GF) :
    (letI := InvDomain.cut b; iprop(|={E₁,∅}=> |={∅,E₂}=> P)) ⊢ |={E₁,∅}=> |={∅,E₂}=> P :=
  fupd_lift_cut_bracket hb hE (A := Unit) (fun Q => Q ()) (fun Q => Q ())
    (fun _ => .rfl) (fun _ _ => forall_elim ()) (Φ := fun _ => P)

/-- The model update at one mask. -/
example {b : GF.I} (hb : NSet.Subset (cut b) D.dom) {E : CoPset} (P : IProp GF) :
    (letI := InvDomain.cut b
     letI := TemporalInterp.empty (Expr := Expr) (State := State) (Event := Event) (GF := GF)
     iprop(|={E}=>m P)) ⊢ |={E}=>m P :=
  mupd_lift_cut_temporal hb Std.LawfulSet.subset_refl P

/-- A judgment over the cut proved by a rule at the instances of the cut, then lifted. -/
example [FullDomain GF] {b : GF.I} {E : CoPset} {v : Val} :
    Φ v ⊢ lWP (v : Expr) @ s; i; E {{ Φ }} :=
  (show Φ v ⊢ lwpCut b s i E (v : Expr) Φ from letI : InvDomain GF := InvDomain.cut b
    letI := TemporalInterp.empty (Expr := Expr) (State := State) (Event := Event) (GF := GF)
    lwp_value').trans lwp_lift_cut_full

/-! ## Storing a judgment and running it -/

/-- A judgment over the cut at `b`, stored with an exclusive token `T` beside it, is taken out
once and run over the whole domain; the invariant is closed with the token. -/
example [FullDomain GF] {b r : GF.I} {T : IProp GF} [HasRank (lwpCut b s i ⊤ e Φ) r]
    [HasRank T Rank.zero] (hT : T ∗ T ⊢ False) :
    inv N iprop(lwpCut b s i ⊤ e Φ ∨ T) ∗ T ⊢ lWP e @ s; i; ⊤ {{ Φ }} := by
  iintro ⟨#Hinv, HT⟩
  iapply fupd_lwp
  iinv Hinv with (H | HT') Hclose
  · imod Hclose $$ [HT]
    · iright
      iexact HT
    imodintro
    iapply lwp_lift_cut_full
    iexact H
  · iexfalso
    iapply hT
    iframe

/-- A persistent stored specification without postcondition, run twice, each time with the
receiver's postcondition and at coinduction hypotheses. -/
example [FullDomain GF] {b r : GF.I} {P : IProp GF} {g g' : lwp.Hyp Expr Val GF}
    [HasRank iprop(P -∗ lwpCut b s i ⊤ e Q) r] :
    inv N iprop(□ (P -∗ lwpCut b s i ⊤ e Q)) ∗ P ∗ P ∗ □ (∀ v, Q v -∗ Φ v) ⊢
      |={⊤}=> lWP⟨g, g⟩ e @ s; i; ⊤ {{ Φ }} ∗ lWP⟨g', g'⟩ e @ s; i; ⊤ {{ Φ }} := by
  iintro ⟨#Hinv, HP₁, HP₂, #HQ⟩
  iinv Hinv with #Hspec Hclose
  imod Hclose $$ Hspec
  imodintro
  isplitl [HP₁]
  · iapply lwp_lift_cut_wand (FullDomain.cut_subset_dom b) $$ (Hspec $$ HP₁) HQ
  · iapply lwp_lift_cut_wand (FullDomain.cut_subset_dom b) $$ (Hspec $$ HP₂) HQ

omit D [TemporalInterp Expr State Event GF] in
/-- A judgment over the cut at `b` takes a judgment over the cut at `c ≤ b` out of an invariant
of a rank below `b` and runs it. -/
theorem run_stored_in_cut {b c r : GF.I} {T : IProp GF} [HasRank (lwpCut c s i ⊤ e Φ) r]
    [HasRank T Rank.zero] (hcb : c ≤ b) (hrb : r < b) (hT : T ∗ T ⊢ False) :
    inv N iprop(lwpCut c s i ⊤ e Φ ∨ T) ∗ T ⊢ lwpCut b s i ⊤ e Φ := by
  refine Entails.trans ?_ (show (letI : InvDomain GF := InvDomain.cut b
      iprop(|={⊤}=> lwpCut b s i ⊤ e Φ)) ⊢ _
    from letI : InvDomain GF := InvDomain.cut b
      letI := TemporalInterp.empty (Expr := Expr) (State := State) (Event := Event) (GF := GF)
      fupd_lwp)
  letI : InvDomain GF := InvDomain.cut b
  haveI : InDomain GF r := InDomain.cut_of_lt hrb
  iintro ⟨#Hinv, HT⟩
  iinv Hinv with (H | HT') Hclose
  · imod Hclose $$ [HT]
    · iright
      iexact HT
    imodintro
    iapply lwpCut_lift_cut hcb
    iexact H
  · iexfalso
    iapply hT
    iframe

/-- The run inside the cut at `b`, lifted to the whole domain. -/
example [FullDomain GF] {b c r : GF.I} {T : IProp GF} [HasRank (lwpCut c s i ⊤ e Φ) r]
    [HasRank T Rank.zero] (hcb : c ≤ b) (hrb : r < b) (hT : T ∗ T ⊢ False) :
    inv N iprop(lwpCut c s i ⊤ e Φ ∨ T) ∗ T ⊢ lWP e @ s; i; ⊤ {{ Φ }} :=
  (run_stored_in_cut hcb hrb hT).trans lwp_lift_cut_full

/-! ## Axioms -/

/-- info: 'Lantana.lwp_lift_cut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lantana.lwp_lift_cut

/-- info: 'Lantana.lwpCut_lift_cut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lantana.lwpCut_lift_cut

end LantanaTest.LwpCutLift

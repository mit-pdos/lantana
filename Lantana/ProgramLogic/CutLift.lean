/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.ProgramLogic.Cut

/-! # Lifting the weakest precondition over a cut

The model update over the cut lifts as one bracket of masks (`fupd_lift_cut_bracket`) with the
temporal layer framed (`mupdFancy_lift_cut`, `mupd_lift_cut_temporal`).
-/

@[expose] public noncomputable section

namespace Lantana

open Iris Iris.BI Iris.ProofMode NoStepIndex
open Iris.ProgramLogic (toVal Language PrimStep EvContext)
open Iris.ProgramLogic.PrimStep (primStep)
open Iris.ProgramLogic.EvContext (fill)

section MUpd

variable {Expr State Event : Type} {GF : WorldSig} {Idx : Type} [M : ModelGS Idx GF]
  [TemporalGS Expr State Event GF] [StateInterp Expr State Event GF]
  [TemporalInterp Expr State Event GF] {b : GF.I}
  (hb : NSet.Subset (NoStepIndex.cut b) M.toInvGS.dom)
include hb

/-- The fancy model update over the cut lifts to the domain if its final mask is in its first. -/
theorem mupdFancy_lift_cut {E₁ E₂ : CoPset} (hE : E₂ ⊆ E₁) (n : Nat) (P : IProp GF) :
    (letI := M.cut b; mupdFancy E₁ E₂ n P) ⊢ mupdFancy E₁ E₂ n P := by
  unfold mupdFancy
  exact fupd_lift_cut_bracket M.toInvGS hb hE (A := Unit)
    (fun Q => letI := M.cut b; mupdBase n (Q ())) (fun Q => mupdBase n (Q ()))
    (fun Q => mupdBase_lift_cut hb n (Q ())) (fun _ _ => (forall_elim ()).trans mupdBase_wand)
    (Φ := fun _ => P)

/-- The model update over the cut, with the temporal layer that holds nothing, is the model
update over the domain at every temporal layer, if its final mask is in its first. -/
theorem mupd_lift_cut_temporal {E₁ E₂ : CoPset} (hE : E₂ ⊆ E₁) (P : IProp GF) :
    (letI := M.cut b
     letI := TemporalInterp.empty (Expr := Expr) (State := State) (Event := Event) (GF := GF)
     iprop(|={E₁,E₂}=>m P)) ⊢ |={E₁,E₂}=>m P := by
  unfold mupd historyTInterp
  iintro H %h %n %σ %tp ⟨Hh, HT⟩
  ihave H := H $$ %h %n %σ %tp [Hh]
  · isplitl [Hh]
    · iexact Hh
    · iempintro
  ihave H := mupdFancy_lift_cut hb hE n _ $$ H
  unfold mupdFancy
  imod H
  imodintro
  iapply mupdBase_wand $$ [HT] H
  iintro H
  imod H with ⟨⟨Hh, -⟩, HP⟩
  imodintro
  iframe

end MUpd

end Lantana

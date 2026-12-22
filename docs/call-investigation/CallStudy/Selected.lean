import CallStudy.Frame
import CallStudy.Roles

/-! Resumption can be inhabited even in the boxed example with no exact
solution. Choose the scheduler evidence and verify its elimination. -/
noncomputable section
namespace NoStepIndex.CallStudy.Selected
open Iris BI Iris.ProofMode Iris.Std.LawfulSet
open Iris.ProgramLogic Iris.ProgramLogic.Language
open Ordinals
open Machine (free bound post rank)
open Opaque Opaque.Action Probe
open NoStepIndex.Tests.ProgramLogic.Knowledge.StoredTask
  (CellU Base CellGF WProp cellInv cellInv_acc)
open Roles Switch

abbrev chainS := jobs saveS
abbrev V := chainS.valid bound ∅
abbrev E := Frame.evidence chainS bound
abbrev chosen := table iprop(True) permit

theorem no_exact : ¬ ∃ X, X = V X := right_impossible

theorem consistent : chainS.Consistent bound ∅ chosen := by
  refine Exact.licence.postfixed.mpr ?_
  rintro ⟨b, ⟨⟩, ⟨⟩⟩
  change chosen (q b) ⊢ (jobs saveS).plain bound ∅ chosen (q b)
  cases b
  · rw [process]
    exact wand_intro (sep_elim_right.trans (authorize _))
  · rw [scheduler]
    exact authorize _

theorem cut : Lattice.knownAt chosen V = chosen :=
  Lattice.knownAt_self (V := V) consistent

theorem fits : FitsAll rank chosen := by
  rintro ⟨b, ⟨⟩, ⟨⟩⟩
  cases b
  · exact fits_true _
  · exact fits_pointsTo _ _ _

abbrev label := Probe.read iprop(slot ∗ □ permit)
abbrev handle := cellInv ⊤ Rank.zero ⟨0⟩

theorem initialized :
    ∃ b : Base, ✓ b ∧ ((ownBase b : WProp) ⊢
      |==> fupd bound (saveS chosen) ⊤ ⊤ handle) := by
  obtain ⟨b, hb, h⟩ := real_packet
  refine ⟨b, hb, h.trans (bupd_mono ?_)⟩
  refine Entails.trans ?_ (invAt_alloc (D := label) (r := Rank.zero) (CellU.cell ⟨0⟩) ⊤)
  iintro ⟨Hs, #Hp⟩
  isplitl [Hs]
  · iexact Hs
  · imodintro
    iexact Hp

theorem resume : handle ⊢ test (saveS chosen) := by
  iintro #I
  iapply fupd_gwp
  imod cellInv_acc (D := label) subset_refl $$ I with ⟨⟨Hs, #Hp⟩, Hclose⟩
  imod Hclose $$ [Hs]
  · isplitl [Hs]
    · iexact Hs
    · iexact Hp
  imodintro
  have caller : ⊢ chosen (q false) := true_intro
  have peer : permit ⊢ input S (record S chosen) (q false) := Opaque.live (G := chosen)
  ihave H := peer $$ Hp
  iapply Claims.Consistent.plain (A := chainS) consistent (q false) $$ [] H
  iapply caller

theorem rejects_free : ¬ (slot ⊢ proc E) := by
  intro h
  have k : E ≤ V ⊤ := Std.le_trans
    (Lattice.generated_top (V := Retain.step V)).known_le_apply Lattice.inf_le_right
  have first := k (q false)
  unfold V at first
  rw [Claims.valid_eq, empty_step] at first
  have give : ⊢ input Opaque.S (record Opaque.S ⊤) (q false) := by
    refine Entails.trans ?_ (Opaque.live (G := ⊤))
    rw [Lattice.pi_top_eq]
    exact true_intro
  exact impossible _ (h.trans (first.trans
    (sep_emp.2.trans ((sep_mono_right give).trans wand_elim_left))))

theorem misses : ¬ (chosen ≤ E) :=
  fun h => rejects_free (true_intro.trans (h (q false)))

theorem final_wand : ⊢ chainS.plain bound ∅ E (q false) := by
  unfold chainS
  rw [process]
  have boundS := Claims.Consistent.plain (A := jobs saveS) (G := E) (β := bound) (J := ∅)
    (Retain.sound (V := V)) (q true)
  rw [scheduler] at boundS
  exact wand_intro (sep_elim_right.trans boundS)

theorem no_conversion : ¬ (chainS.plain bound ∅ E (q false) ⊢ proc E) :=
  fun h => rejects_free (affine.trans (final_wand.trans h))

end NoStepIndex.CallStudy.Selected

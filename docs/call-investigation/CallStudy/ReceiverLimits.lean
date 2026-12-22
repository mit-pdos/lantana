import CallStudy.Cover
import CallStudy.Probe

/-! The three tests for accepting an input at a continuation really differ. -/
noncomputable section
namespace NoStepIndex.CallStudy.ReceiverLimits
open Iris BI Iris.ProofMode Iris.Std.LawfulSet
open Iris.ProgramLogic Iris.ProgramLogic.Language
open Ordinals HeapLangNotation
open Machine (free bound post rank)
open Opaque Opaque.Action Switch Probe
open NoStepIndex.Tests.ProgramLogic.Knowledge.StoredTask (CellU Base CellGF WProp cellInv cellInv_acc)
open Receiver

theorem updated (d : Decoder) : free ⊢ fupd bound d ⊤ ⊤ permit :=
  freeze.trans bupd_fupd

theorem direct_fails : ¬ (free ⊢ permit) := by
  intro h
  have no : free ⊢ False :=
    (and_intro h .rfl).trans (persistent_and_sep_mp.trans excludes)
  obtain ⟨b, hb, init⟩ := resources
  exact fupd_soundness (β := bound) (d := Opaque.D) (φ := False) hb
    (init.trans (sep_elim_right.trans (no.trans (false_elim.trans fupd_intro))))

theorem single (d : Decoder) : Pass free iprop(free ∗ slot) (test d) :=
  sep_elim_right.trans (checked (Machine.exclusive ⟨0⟩) d)

theorem update_fails (d : Decoder) : ¬ (free ⊢ fupd bound d ⊤ ⊤ iprop(free ∗ slot)) := by
  intro h
  obtain ⟨b, hb, init⟩ := resources
  refine fupd_soundness (φ := False) hb (init.trans ((sep_mono_right h).trans
    (fupd_frame_left.trans (fupd_mono ?_))))
  exact (sep_mono_right sep_elim_right).trans ((Machine.exclusive ⟨1⟩).trans false_elim)


abbrev tagged (G : Ix → WProp) := Sites.crossing S G true () false

theorem open_offer : ⊢ tagged Opaque.P := by
  istart
  isplitl []
  · iapply park_caller S S (m := ()) trivial
    isplitr
    · itrivial
    isplitr
    · itrivial
    isplitr
    · itrivial
    iapply relay
  · ipureintro
    exact ⟨rfl, .inl rfl⟩

theorem no_tagged_update : ¬ (tagged Opaque.P ⊢ fupd bound D ⊤ ⊤ (tagged Opaque.K)) := by
  intro h
  have take : tagged Opaque.K ⊢ Opaque.K (q false) := by
    simp only [tagged, Sites.crossing, offer, ↓reduceIte]
    iintro ⟨⟨-, %m, -, -, -, Hk⟩, -⟩
    cases m
    iapply Hk $$ %() %trivial
  have first := (Lattice.generated_true (V := A.valid bound ∅)).known_le_apply (q false)
  rw [Claims.valid_eq, empty_step] at first
  have give : ⊢ input S (record S (fun _ => iprop(True))) (q false) :=
    true_intro.trans (Opaque.live (G := fun _ => iprop(True)))
  have step := sep_emp.2.trans ((sep_mono first give).trans wand_elim_left)
  exact impossible D (affine.trans (open_offer.trans (h.trans
    ((fupd_mono (take.trans step)).trans fupd_wpPre))))

/-- The existential input can forget a tag. Here the raw arm supplies the
whole scheduler input. This does not preserve the caller's live tag. -/
theorem untagged :
    ticket S Opaque.K true () ∗ tagged Opaque.P ⊢ checkWP := by
  refine receive S bound (fun _ => D) (fun _ => check) (a := ()) trivial ?_
  exact (all_iff.mpr (affine.trans (Opaque.raw _))) _


/-- All final tickets run on the new inputs, despite no_tagged_update. -/
theorem all_run :
    Cover.runs S bound (fun _ => D) (fun _ => check) Opaque.K Opaque.P := by
  intro i m a _
  cases m
  cases a
  cases i
  · iintro ⟨-, -, -, %j, %b, Ho, %hp⟩
    change j = true ∧ (b = true ∨ false = true) at hp
    obtain ⟨rfl, rfl | h⟩ := hp
    · simp only [offer, ↓reduceIte]
      icases Ho with ⟨-, %m, -, -, -, Ht⟩
      cases m
      iapply Ht $$ %() %trivial
      iapply Opaque.raw _
    · contradiction
  · iintro ⟨Ht, -⟩
    iapply Ht $$ %() %trivial
    iapply Opaque.raw _

theorem exact_cover :
    ∃ X, X = A.valid bound ∅ X ∧
      Cover.same S bound (fun _ => D) Opaque.K X ∧ ticket S Opaque.P ≤ ticket S X :=
  (Cover.exists_iff S bound (fun _ => D) (fun _ => check)
    (G := Opaque.K) (Lattice.known_consistent (V := A.valid bound ∅))).mpr ⟨fun _ _ => .rfl, all_run⟩

end NoStepIndex.CallStudy.ReceiverLimits

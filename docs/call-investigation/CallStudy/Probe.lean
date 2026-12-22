import CallStudy.Exposure
import CallStudy.Opaque

/-! A state-sensitive WP testing the decoder. A disjoint linear footprint and
a permission are simultaneously available. Only the latter licenses check. -/
noncomputable section
namespace NoStepIndex.CallStudy.Probe
open Iris BI Iris.ProofMode Iris.Std.LawfulSet
open Iris.ProgramLogic Iris.ProgramLogic.Language
open Ordinals HeapLangNotation
open Machine (free bound post rank)
open Opaque Opaque.Action
open NoStepIndex.Tests.ProgramLogic.Knowledge.StoredTask (CellU Base CellGF WProp cellInv cellInv_acc)

abbrev Decoder := Label Ordinal.{0} Base CellGF CellU → WProp
abbrev read (P : WProp) : (s : Ordinal.{0}) → LabelAt Base CellGF CellU s → WProp
  | _, .cell _ => P
abbrev view (P : WProp) : Decoder := dec (read P)
abbrev test (d : Decoder) := pwp bound d ∅ ⊥ ⊤ check post
abbrev slot := Machine.cells .proc
abbrev permit : WProp := iprop((⟨0⟩ : Iris.HeapLang.Loc) ↦□ hl_val(#()))

theorem resources : ∃ b : Base, ✓ b ∧ ((ownBase b : WProp) ⊢ slot ∗ free) := by
  obtain ⟨b, hb, h⟩ := Boot.inhabited false false
  refine ⟨b, hb, h.trans ?_⟩
  iintro ⟨-, -, Hu, ⟨Hs, -⟩, -⟩
  isplitl [Hs]
  · iexact Hs
  · iexact Hu

theorem freeze : free ⊢ |==> permit := pointsTo_persist

theorem excludes : permit ∗ free ⊢ False := by
  refine sep_comm.1.trans (pointsTo_ne.trans ?_)
  iintro %h
  exact (h rfl).elim

theorem checked {R : WProp} (no : R ∗ free ⊢ False) (d : Decoder) : R ⊢ test d := by
  refine Entails.trans ?_ wpPre_gwp
  rw [wpPre_of_toVal_none (e := check) rfl]
  iintro H %σ Hσ
  cases σ
  · iapply false_elim
    rw [bad_state]
    iapply no $$ [$H $Hσ]
  · imod fupd_mask_subset (β := bound) (d := d) empty_subset with Hclose
    imodintro
    isplitr
    · ipureintro
      exact ⟨_, _, _, _, Step.ok⟩
    iintro %obs %e %σ' %efs %s
    cases s
    imod Hclose
    imodintro
    isplitl [Hσ]
    · iexact Hσ
    isplitr
    · iapply gwp_of_pure_step_self forever
    · iempintro

theorem impossible (d : Decoder) {W : Conf Base CellGF Action Empty → WProp} :
    ¬ (slot ⊢ wpPre bound d W (⊤, check, post)) := by
  intro h
  rw [wpPre_of_toVal_none (e := check) rfl] at h
  have bad : slot ∗ free ⊢ fupd bound d ⊤ ∅ iprop(⌜False⌝) := by
    rw [← bad_state]
    iintro ⟨Hs, He⟩
    imod h $$ Hs %false He with ⟨%hr, -⟩
    obtain ⟨_, _, _, _, s⟩ := hr
    cases s
  obtain ⟨b, hb, init⟩ := resources
  exact fupd_soundness_mask hb (init.trans bad)

theorem insufficient (d : Decoder) : ¬ (slot ⊢ test d) := by
  intro h
  have w := h.trans pwp_unfold.1
  rw [empty_step] at w
  exact impossible d w

theorem program : ProgramRank Base CellGF Bool Empty rank where
  fits_stateInterp σ := by
    cases σ
    · rw [bad_state]
      exact fits_pointsTo _ _ _
    · exact fits_true _
  fits_forkPost w := nomatch w

theorem fits_view {P : WProp} (h : Fits rank P) : DecBelow (view P) rank :=
  DecBelow.dec_of_fits fun _ c _ => by cases c; exact h

theorem fits_test {P : WProp} (h : Fits rank P) : Fits rank (test (view P)) := by
  haveI := fits_view h
  exact fits_pwp (Std.le_refl _) (Rank.lt_succ _) program inferInstance (fun v => nomatch v)

/-- Every frozen decoder has a unique answer to the constant equation,
but one visible body can make the simultaneous equation impossible. -/
theorem no_boxed (X : WProp) : X ≠ test (view iprop(slot ∗ □ X)) := by
  intro eq
  apply insufficient (view iprop(slot ∗ □ X))
  have h : slot ⊢ True -∗ test (view iprop(slot ∗ □ X)) := by
    refine Exposure.framed (D := read iprop(slot ∗ □ X)) (r := Rank.zero)
      (CellU.cell ⟨0⟩) (X := X) rfl ?_
    apply Std.le_antisymm
    · exact wand_intro (sep_elim_left.trans (Std.le_of_eq eq))
    · exact (sep_true_mpr.trans wand_elim_left).trans (Std.le_of_eq eq.symm)
  exact h.trans (sep_true_mpr.trans wand_elim_left)


/-- A permission can be duplicated. The linear slot itself cannot.
Requiring both makes the same recursive equation uniquely solvable
whenever its persistent component alone already passes the check. -/
abbrev packet : WProp := iprop(slot ∗ permit)

theorem authorize (d : Decoder) : permit ⊢ test d := checked excludes d

theorem erase (X : WProp) (h : permit ⊢ X) : iprop(packet ∗ □ X) = packet := by
  apply Std.le_antisymm sep_elim_left
  iintro ⟨Hs, #Hp⟩
  isplitl [Hs]
  · isplitl [Hs]
    · iexact Hs
    · iexact Hp
  · imodintro
    iapply h $$ Hp

theorem guarded_iff (X : WProp) :
    X = test (view iprop(packet ∗ □ X)) ↔ X = test (view packet) := by
  constructor
  · intro e
    have h := (authorize _).trans (Std.le_of_eq e.symm)
    rwa [erase _ h] at e
  · intro e
    rw [erase _ ((authorize _).trans (Std.le_of_eq e.symm))]
    exact e

theorem persistent_iff {R : WProp} [Persistent R] :
    (∃ X, X = test (view iprop(R ∗ □ X))) ↔ R ⊢ test (view R) := by
  have h (X : WProp) := Exposure.classify (R := R) (β := bound) (r := Rank.zero)
    read test (CellU.cell ⟨0⟩) (fun _ => rfl) (fun _ => fupd_gwp) X
  constructor
  · rintro ⟨X, e⟩
    obtain ⟨rfl, ok⟩ := (h X).mp e
    exact ok
  · intro ok
    exact ⟨_, (h _).mpr ⟨rfl, ok⟩⟩

theorem real_packet :
    ∃ b : Base, ✓ b ∧ ((ownBase b : WProp) ⊢ |==> packet) := by
  obtain ⟨b, hb, h⟩ := resources
  refine ⟨b, hb, h.trans ?_⟩
  iintro ⟨Hs, Hf⟩
  imod freeze $$ Hf with #Hp
  imodintro
  isplitl [Hs]
  · iexact Hs
  · iexact Hp

end NoStepIndex.CallStudy.Probe

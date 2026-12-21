import CallStudy.Tail
import NoStepIndex.Limits.ProgramLogic.PlainNotKnownTask

/-! Exact cost of uniform replacement at a proposition occurring in both signs.
The negative examples use the package's full-mask HeapLang model. -/

noncomputable section
namespace NoStepIndex.CallStudy.Boundary
open Iris BI Iris.ProofMode

variable {PROP : Type _} [BI PROP] {X Y : PROP}

def pair (X Z : PROP) : PROP := iprop((X -∗ Z) ∗ (Z -∗ X))

theorem identity_pair (X : PROP) : ⊢ pair X X :=
  emp_sep.2.trans (sep_mono (wand_intro emp_sep.1) (wand_intro emp_sep.1))

theorem replace_iff [BIAffine PROP] :
    (∀ Z, pair X Z ⊢ pair Y Z) ↔ (X ⊣⊢ Y) := by
  constructor
  · intro h
    have p := (identity_pair X).trans (h X)
    exact ⟨emp_sep.2.trans (sep_mono_left (p.trans sep_elim_right)) |>.trans wand_elim_left,
      emp_sep.2.trans (sep_mono_left (p.trans sep_elim_left)) |>.trans wand_elim_left⟩
  · intro h Z
    exact sep_mono (wand_mono_left h.2) (wand_mono_right h.1)

open NoStepIndex.Tests.ProgramLogic.Formula
open NoStepIndex.Limits.ProgramLogic.PlainNotKnownTask
open Iris.HeapLang (Loc)

theorem cannot_withdraw (l : Loc) :
    ¬ (pair (World.known (readTask l)) (World.known (readTask l)) ⊢
      pair (World.plain (readTask l)) (World.known (readTask l))) := by
  intro h
  apply not_known_of_plain l
  have p := (identity_pair _).trans h
  exact emp_sep.2.trans (sep_mono_left (p.trans sep_elim_left)) |>.trans wand_elim_left

theorem cannot_deposit (l : Loc) :
    ¬ (pair (World.plain (readTask l)) (World.plain (readTask l)) ⊢
      pair (World.known (readTask l)) (World.plain (readTask l))) := by
  intro h
  apply not_known_of_plain l
  have p := (identity_pair _).trans h
  exact emp_sep.2.trans (sep_mono_left (p.trans sep_elim_right)) |>.trans wand_elim_left

end NoStepIndex.CallStudy.Boundary

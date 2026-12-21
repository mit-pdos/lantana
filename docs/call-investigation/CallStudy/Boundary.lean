import CallStudy.Mixed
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

/-- The same test for the exact persistent two-wand shape in Mixed.body.
Choosing both endpoints equal to X recovers the linear diagonal test. -/
theorem contract_iff [BIAffine PROP] :
    (∀ U V, Mixed.contract U X V ⊢ Mixed.contract U Y V) ↔ (X ⊣⊢ Y) := by
  constructor
  · intro h
    have ids : ⊢ Mixed.contract X X X := by
      istart
      isplit
      · imodintro
        iintro H
        iexact H
      · imodintro
        iintro H
        iexact H
    have p : ⊢ pair Y X := (ids.trans (h X X)).trans
      (sep_comm.1.trans (sep_mono intuitionistically_elim intuitionistically_elim))
    exact ⟨emp_sep.2.trans (sep_mono_left (p.trans sep_elim_right)) |>.trans wand_elim_left,
      emp_sep.2.trans (sep_mono_left (p.trans sep_elim_left)) |>.trans wand_elim_left⟩
  · intro h U V
    exact sep_mono (intuitionistically_mono (wand_mono_right h.1))
      (intuitionistically_mono (wand_mono_left h.2))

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

theorem no_uniform_contract (l : Loc) :
    let X := World.known (readTask l)
    let Y := World.plain (readTask l)
    (¬ ∀ U V, Mixed.contract U X V ⊢ Mixed.contract U Y V) ∧
    (¬ ∀ U V, Mixed.contract U Y V ⊢ Mixed.contract U X V) :=
  ⟨fun h => not_known_of_plain l (contract_iff.mp h).2,
   fun h => not_known_of_plain l (contract_iff.mp h).1⟩

end NoStepIndex.CallStudy.Boundary

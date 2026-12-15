-- Audit extension for Lantana-Lean bbf81d8. New tests and adapted proofs, see NOTICE and LICENSE.
import NoStepIndex.Examples.ProgramLogic.Modules.Queue
import NoStepIndex.Examples.ProgramLogic.Formula.PlainNotKnown

/-! A real function applied to unit, with the exact World.task postcondition.
The invariant handle used as a precondition can be allocated at K from a real cell.
The final no-exactness result needs consistency only at the candidate being tested. -/
noncomputable section
namespace NoStepIndex.Formula.AuditCallback
open Formula.World Formula.PlainNotKnown
open Iris Iris.BI Iris.ProofMode ORA Registry
open Iris.ProgramLogic Iris.ProgramLogic.Language Language.Notation PrimStep
open Iris.HeapLang (Loc Exp Val State)
open HeapLangNotation Ordinals

abbrev box (c : C) : Encoded level :=
  (Encoded.call c).box.stated fun G => iprop(□ G c)
abbrev H (c : C) := (box c).handle NSet.univ
abbrev W (G : Know) (c : C) := claims.plain domain ∅ G c
abbrev V (G : Know) (c : C) := claims.valid domain ∅ G c

section
variable {G : Know} {c : C} (fullMask : claims.mask c = domain)
include fullMask

/-- Borrow the persistent stored token, return it, then use the forward entailment. -/
theorem read (use : G c ⊢ W G c) : H c ⊢ W G c := by
  unfold W Claims.plain at *
  rw [fullMask] at use ⊢
  iintro #Hi
  iapply fupd_gwp
  imod (box c).inv_acc G (sub _) $$ Hi with ⟨#HK, Hclose⟩
  imod Hclose $$ [] with _
  · iexact HK
  imodintro
  iapply use
  iexact HK

/-- Any rule putting the token back from this handle makes the WP free. -/
theorem collapse (use : G c ⊢ W G c) (back : H c ⊢ G c) : ⊢ W G c := by
  have r := read fullMask use
  unfold W Claims.plain at r ⊢
  rw [fullMask] at r ⊢
  iapply fupd_gwp
  imod (box c).inv_alloc_self G NSet.infinite_univ $$ [] with Hnew
  · iintro #Hi
    imodintro
    iapply back
    iexact Hi
  imodintro
  iapply r
  iexact Hnew
/-- Characterization for every full-mask claim, without any restriction on its post. -/
theorem criterion (use : G c ⊢ W G c) : (W G c ⊢ G c) ↔ (⊢ G c) :=
  ⟨fun back => (collapse fullMask use ((read fullMask use).trans back)).trans back,
   fun free => affine.trans free⟩
end

theorem task_iff (g a : Val) :
    (plain (task g a) ⊢ World.known (task g a)) ↔ (⊢ World.known (task g a)) :=
  criterion rfl (level.run (task g a))

/-- With a same-mask update, the handle DOES give the token. This particular
witness cannot rule out a weaker update-based bridge. -/
theorem via_update (g a : Val) :
    H (task g a) ⊢ fupd domain (claims.dec World.known) domain domain (World.known (task g a)) := by
  iintro #Hi
  imod (box (task g a)).inv_acc World.known (sub _) $$ Hi with ⟨#HK, Hclose⟩
  imod Hclose $$ [] with _
  · iexact HK
  imodintro
  iexact HK

variable (x : Loc)
abbrev f : Val := hl_val(λ _, !#x)
abbrev c : C := task (f x) hl_val(#())
abbrev app : Exp := hl(v(&(f x)) #())
theorem beta : app x -ᵖ-> hl(!#x) :=
  PureExec.one_step (hp := HeapLang.instPureExecBeta) trivial

theorem step : ([app x], (default : State)) -·->ₜₚ* ([hl(!#x)], (default : State)) := by
  obtain ⟨e, σ, es, s⟩ := (beta x).safe default
  obtain ⟨_, hσ, he, hes⟩ := (beta x).deterministic s
  subst σ e es
  exact .single ⟨[], Language.Step.atomic s [] []⟩

theorem not_free (G : Know) : ¬ (⊢ W G (c x)) := by
  intro h
  have hs := (pwp_adequacy_heap (S := domain) (d := claims.dec G) (φ := fun _ => True)
    (e := app x) h _ _ (step x)).1 _ List.mem_cons_self
  rcases hs with hv | hr
  · cases hv
  · exact load_stuck x hr

theorem no_plain_equation (G : Know) (use : G (c x) ⊢ W G (c x)) :
    ¬ (W G (c x) ⊢ G (c x)) :=
  fun back => not_free x G (collapse rfl use ((read rfl use).trans back))

theorem no_valid_equation (G : Know) (ok : claims.Consistent domain ∅ G) :
    ¬ (V G (c x) ⊢ G (c x)) :=
  fun h => no_plain_equation x G (ok.pwp _) ((Claims.valid_of_plain
    (A := claims) (S := domain) (J := ∅) (G := G) (c := c x)).trans h)

include x in
theorem no_exact (G : Know) : G ≠ V G := by
  intro h
  have e : ∀ y, G y = V G y := congrFun h
  exact no_valid_equation x G (fun y => Lattice.le_of_eq (e y)) (Lattice.le_of_eq (e _).symm)

theorem plain_of_handle : H (c x) ⊢ plain (c x) :=
  read rfl (level.run (c x))

theorem not_known_of_handle : ¬ (H (c x) ⊢ World.known (c x)) :=
  fun h => not_free x _ (collapse rfl (level.run (c x)) h)

theorem not_known_of_plain : ¬ (plain (c x) ⊢ World.known (c x)) :=
  fun h => not_known_of_handle x ((plain_of_handle x).trans h)


abbrev nativeCell : Encoded level := (pt x hl_val(#0)).stated fun _ => iprop(x ↦ hl_val(#0))

/-- A native points-to invariant gives the task uniformly. -/
theorem from_cell : (nativeCell x).handle NSet.univ ⊢ World.known (c x) := by
  refine claims.known_of_plain fun G _ => ?_
  change _ ⊢ pwp domain (claims.dec G) ∅ ⊥ domain (app x) (fun _ => iprop(⌜True⌝))
  refine Entails.trans ?_ (gwp_pure_step (beta x))
  iintro #Hi
  imod (nativeCell x).inv_acc G (sub _) $$ Hi with ⟨Hx, Hclose⟩
  iapply gwp_load $$ Hx
  iintro Hx
  imod Hclose $$ Hx
  imodintro
  ipureintro
  trivial

/-- This very handle can be allocated from one cell at the closed decoder. -/
theorem allocate : x ↦ hl_val(#0) ⊢
    fupd domain (claims.dec World.known) domain domain (H (c x)) := by
  iintro Hx
  imod (nativeCell x).inv_alloc World.known NSet.infinite_univ $$ Hx with #Hi
  iapply (box (c x)).inv_alloc World.known NSet.infinite_univ
  imodintro
  iapply from_cell
  iexact Hi

theorem inhabited : ∃ b : Base, ✓ b ∧
    ((ownBase b : Logic) ⊢ stateInterp (cellState x hl_val(#0)) ∗
      fupd domain (claims.dec World.known) domain domain (H (c x))) := by
  obtain ⟨b, hb, h⟩ := exists_heap_init_one (I := Ordinal.{0}) (GF := GF) (G := Unit)
    (heapOf_cellState_self x hl_val(#0))
  exact ⟨b, hb, h.trans (sep_mono_right (allocate x))⟩

/-- Direct restatement for the concrete queue API. -/
theorem no_queue_conversion :
    ¬ (Modules.Queue.closedWp (app x) (fun _ => iprop(True)) ⊢
        Modules.Queue.isTask World.known (f x) hl_val(#())) :=
  not_known_of_plain x

include x in
theorem no_plain_fixed (G : Know) : G ≠ W G := by
  intro h
  have e := congrFun h (c x)
  exact no_plain_equation x G (Lattice.le_of_eq e) (Lattice.le_of_eq e.symm)

/-- The negative occurrence fails precisely at the continuation asking for the token. -/
theorem no_general_negative :
    ¬ ∀ P : Logic, (World.known (c x) -∗ P) ⊢ (plain (c x) -∗ P) := by
  intro h
  apply not_known_of_plain x
  exact emp_sep.2.trans (wand_elim (show ⊢ plain (c x) -∗ World.known (c x) from
    (wand_intro emp_sep.1).trans (h _)))

#print axioms no_queue_conversion
#print axioms no_plain_fixed
#print axioms no_general_negative
#print axioms task_iff
#print axioms via_update
#print axioms not_known_of_plain
#print axioms no_exact
#print axioms inhabited
end NoStepIndex.Formula.AuditCallback
end

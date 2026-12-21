module

public import NoStepIndex.Limits.ProgramLogic.PlainNotKnown

/-! # The plain weakest precondition gives a claim only when the claim is free

For a full-mask call claim `a` and a knowledge `G` whose claim at `a` runs, the plain weakest
precondition at `G` of `a` gives `G a` exactly when `⊢ G a` (`plain_entails_iff`): the handle of
the invariant of `□ G a` gives the plain weakest precondition, so with the converse the invariant
is allocated from nothing with its own handle. The task `(λ _, !#l) #()` steps on every heap but
its plain weakest precondition is free at no knowledge; so it does not give the known claim
(`not_known_of_plain`), and no knowledge equals its validity (`ne_valid`). -/

@[expose] public noncomputable section

namespace NoStepIndex
namespace Limits.ProgramLogic.PlainNotKnownTask
open NoStepIndex.Formula
open Iris Iris.BI Iris.ProofMode ORA
open Iris.ProgramLogic Iris.ProgramLogic.Language Language.Notation PrimStep

/-! ## The criterion at any theory with the calls -/

section General
open Ordinals (Ordinal)
variable {Expr Val : Type} {S A : Signature.{1}} {B : Type} [UCMRA B] {GF : Type 1 → Type 1}
  [∀ X, UCMRA (GF X)] [InvIn GF (Form S A)] {r : Ordinal.{0}}
  {State Obs : Type _} [Language Expr State Obs Val] [ProgramG B GF State Val]
  {J : CallSpec B GF Expr Val}

variable {L : Level S A B GF r} [FragmentIn (calls Expr Val) A]
  (T : Theory L) [Calls T J] {G : L.Know} {a : L.Local (calls Expr Val)} {x : L.Fm}
  (hx : L.eval G x = iprop(□ G a)) (hE : callMask a = ⊤)
  (use : G a ⊢ T.plainAt G a)
include hx hE use

theorem plain_of_inv : invAt ⊤ r x ⊢ T.plainAt G a := by
  dsimp only [Theory.plainAt, Theory.wpAt] at use ⊢
  rw [hE] at use ⊢
  iintro #Hi Hpre
  iapply fupd_gwp
  imod L.inv_acc x G (NSet.subset_univ _) $$ Hi with ⟨HK, Hclose⟩
  rw [hx]
  icases HK with #HK
  imod Hclose $$ HK with -
  imodintro
  iapply use $$ HK Hpre

theorem free_of_inv (back : invAt ⊤ r x ⊢ G a) : ⊢ T.plainAt G a := by
  have h := plain_of_inv T hx hE use
  dsimp only [Theory.plainAt, Theory.wpAt] at h ⊢
  rw [hE] at h ⊢
  iintro Hpre
  iapply fupd_gwp
  imod L.inv_alloc_self x G ⊤ $$ [] with Hi
  · iintro #Hi
    rw [hx]
    imodintro
    iapply back $$ Hi
  imodintro
  iapply h $$ Hi Hpre

theorem plain_entails_iff : (T.plainAt G a ⊢ G a) ↔ (⊢ G a) :=
  ⟨fun back => (free_of_inv T hx hE use ((plain_of_inv T hx hE use).trans back)).trans back,
   fun free => affine.trans free⟩

end General

/-! ## The tasks of the formula world -/

open Tests.ProgramLogic.Formula
open Tests.ProgramLogic.Formula.World
open PlainNotKnown (load_stuck cellState get?_cellState)
open Iris.HeapLang (Loc Exp Val State)
open HeapLangNotation Ordinals

/-- The code of `□ G a`. -/
abbrev boxCode (a : CallClaim) : Code level :=
  (Code.call a).box

/-- The handle of the invariant of `□ G a`. -/
abbrev boxInv (a : CallClaim) : WProp := (boxCode a).handle ⊤

theorem task_entails_iff (g a : Val) :
    (plain (task g a) ⊢ World.known (task g a)) ↔
      (⊢ World.known (task g a)) :=
  plain_entails_iff theory ((boxCode (task g a)).read _) rfl (theory.known_plain _)

theorem known_of_boxInv_fupd (a : CallClaim) :
    boxInv a ⊢
      level.fupdAt World.known ⊤ ⊤ (World.known a) := by
  iintro #Hi
  imod (boxCode a).handle_acc World.known (NSet.subset_univ _) $$ Hi with ⟨#HK, Hclose⟩
  imod Hclose $$ HK with -
  imodintro
  iexact HK

/-! ## A task that steps on every heap -/

variable (l : Loc)

/-- The function `λ _, !#l`. -/
abbrev reader : Val := hl_val(λ _, !#l)

/-- The task `(λ _, !#l) #()`. -/
abbrev readTask : CallClaim := task (reader l) hl_val(#())

/-- Its expression. -/
abbrev readCall : Exp := hl(&(reader l) #())

theorem readCall_pure_step : readCall l -ᵖ-> hl(!#l) :=
  purePrimStep_beta

/-- From the empty heap the call steps to a load that is stuck. -/
theorem not_plain_of_emp (G : Know) :
    ¬(⊢ theory.plainAt G (readTask l)) := by
  intro h
  rw [Theory.plainAt_callClaim] at h
  obtain ⟨e, σ, es, s⟩ := (readCall_pure_step l).safe default
  obtain ⟨_, rfl, rfl, rfl⟩ := (readCall_pure_step l).deterministic s
  rcases (pwp_adequacy_heap (φ := fun _ => True) h).not_stuck
    (.single ⟨[], Language.Step.atomic s [] []⟩) _ List.mem_cons_self with hv | hr
  · cases hv
  · exact load_stuck l hr

theorem not_plain_entails (G : Know)
    (use : G (readTask l) ⊢ theory.plainAt G (readTask l)) :
    ¬(theory.plainAt G (readTask l) ⊢ G (readTask l)) := fun back =>
  not_plain_of_emp l G (((plain_entails_iff theory ((boxCode _).read _) rfl use).1 back).trans use)

theorem plain_of_boxInv : boxInv (readTask l) ⊢ plain (readTask l) := by
  rw [boxInv, Code.handle_eq]
  exact plain_of_inv theory ((boxCode _).read _) rfl (theory.known_plain _)

theorem not_known_of_boxInv : ¬(boxInv (readTask l) ⊢ World.known (readTask l)) :=
  fun h => not_plain_of_emp l _
    (free_of_inv theory ((boxCode _).read _) rfl (theory.known_plain _)
      ((boxCode (readTask l)).handle_eq ⊤ ▸ h))

theorem not_known_of_plain : ¬(plain (readTask l) ⊢ World.known (readTask l)) :=
  not_plain_entails l _ (theory.known_plain _)

theorem not_negative_elim_plain :
    ¬∀ P : WProp,
      (World.known (readTask l) -∗ P) ⊢ (plain (readTask l) -∗ P) := fun h =>
  not_known_of_plain l <| emp_sep.2.trans <| wand_elim <| (wand_intro emp_sep.1).trans (h _)

/-! ## The handle is allocated from one cell -/

/-- The code of the cell `l ↦ #0`. -/
abbrev cellCode : Code level := pt l hl_val(#0)

theorem readTask_known :
    (cellCode l).handle ⊤ ⊢ World.known (readTask l) := by
  refine theory.known_of_wp (p := fun _ => Code.pure True) fun G _ => ?_
  refine Entails.trans ?_ (gwp_pure_step (readCall_pure_step l))
  iintro #Hi
  imod (cellCode l).handle_acc G (NSet.subset_univ _) $$ Hi with ⟨Hx, Hclose⟩
  iapply gwp_load $$ Hx
  iintro Hx
  imod Hclose $$ Hx
  imodintro
  ipureintro
  trivial

theorem boxInv_alloc : l ↦ hl_val(#0) ⊢
    level.fupdAt World.known ⊤ ⊤ (boxInv (readTask l)) := by
  iintro Hx
  imod (cellCode l).handle_alloc World.known ⊤ $$ Hx with #Hi
  iapply (boxCode (readTask l)).handle_alloc World.known ⊤
  imodintro
  iapply readTask_known $$ Hi

/-- The handle is inhabited: a valid initial resource owns the cell `l` and, after an update, it. -/
theorem boxInv_inhabited : ∃ b : Base, ✓ b ∧
    ((ownBase b : WProp) ⊢ stateInterp (cellState l hl_val(#0)) ∗
      level.fupdAt World.known ⊤ ⊤ (boxInv (readTask l))) := by
  obtain ⟨b, hb, h⟩ := exists_heap_init_one (GF := GF) (B' := Unit)
    (get?_cellState l hl_val(#0))
  exact ⟨b, hb, h.trans (sep_mono_right (boxInv_alloc l))⟩

/-! ## No knowledge is a fixed point -/

theorem ne_plain (G : Know) :
    (restrictLocal G : CallClaim → WProp) ≠ theory.plainAt G := fun h =>
  have e := congrFun h (readTask ⟨0⟩)
  not_plain_entails ⟨0⟩ G (Std.le_of_eq e) (Std.le_of_eq e.symm)

/-- Such a knowledge would be consistent, so its claims run, and the plain weakest precondition is
valid. -/
theorem ne_valid (G : Know) : G ≠ theory.valid G := fun h =>
  have hG : (callsClaims level G).Consistent level.bound ∅ (restrictLocal G) := fun a =>
    Std.le_of_eq ((congrFun h _).trans (theory.valid_call G a))
  not_plain_entails ⟨0⟩ G (hG.plain _) <|
    (Std.le_of_eq (theory.plainAt_callClaim G _ _ _)).trans <|
      (theory.valid_of_wp (p := fun _ => Code.pure True)).trans
        (Std.le_of_eq (congrFun h _).symm)

end Limits.ProgramLogic.PlainNotKnownTask
end NoStepIndex

end

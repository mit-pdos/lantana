module

public import NoStepIndex.Examples.ProgramLogic.Modules.Queue
public import NoStepIndex.Examples.ProgramLogic.Formula.PlainNotKnown

/-! # The plain weakest precondition gives a claim only when the claim is free

At every theory with the calls of `ProgramLogic/Formula/Calls.lean` installed, for a call claim
`a` at the full mask and a knowledge `G` whose claim at `a` runs, the plain weakest precondition
at `G` of `a` (`Theory.plainAt`) gives `G a` exactly when `⊢ G a`, where `G a` is `G` at the claim
of `a` (`plain_entails_iff`). The handle of the invariant of `□ G a` gives the plain weakest
precondition: open, copy, close, run (`plain_of_inv`). With the reverse entailment it gives
`□ G a`, so the invariant is allocated from nothing with its own handle and read again
(`free_of_inv`). In the formula world the task `(λ _, !#l) #()` takes a step on every heap, but its
plain weakest precondition is free at no knowledge (`not_plain_of_emp`); the handle of its
invariant is allocated from a cell (`boxInv_inhabited`). So no rule turns the plain weakest
precondition of a task into its known claim, no knowledge equals at the call claims its plain
weakest preconditions, and none equals its validity. A limit of `docs/two-foundations.md` §5.

Main statements: `plain_entails_iff`, `not_known_of_plain`, `not_isTask_of_wp`, `ne_valid`. -/

@[expose] public noncomputable section

namespace NoStepIndex
namespace Formula.PlainNotKnownTask
open Iris Iris.BI Iris.ProofMode ORA Registry
open Iris.ProgramLogic Iris.ProgramLogic.Language Language.Notation PrimStep

/-! ## The criterion at any theory with the calls -/

section General
universe u v l
variable {I : Type u} [Rank I] {M : Type (max u v)} {Expr Val : Type l}
  {S A : Signature.{max u v l}} {B : Type (max v l)} [UCMRA B]
  {GF : Type (max u v l) → Type (max u v l)} [∀ X, UCMRA (GF X)] [InvIn GF (Form S A)] {r : I}
  {State Obs : Type _} [Language Expr State Obs Val] [ProgramG (IProp I B GF) State Val]
  {J : CallSpec (IProp I B GF) (IName I) Expr Val}
open Formula.Notation

variable {L : Level S A B GF r} {masks : MaskMap r M} [FragmentIn (calls M Expr Val) A]
  (T : Theory L) [Calls T masks J] {G : Know} {a : Local (calls M Expr Val)} {x : Fm}
  (hx : L.eval G x = iprop(□ G a)) (full : masks.read (callMask a) = L.domain)
  (use : G a ⊢ T.plainAt G a)
include hx full use

/-- The handle of an invariant whose formula reads as `□ G a` gives the plain weakest precondition
of `a`. -/
theorem plain_of_inv : invAt NSet.univ r x ⊢ T.plainAt G a := by
  dsimp only [Theory.plainAt, Theory.wpAt] at use ⊢
  rw [full] at use ⊢
  iintro #Hi
  iapply fupd_gwp
  imod L.inv_acc x G (L.nspace_subset_domain _) $$ Hi with ⟨HK, Hclose⟩
  rw [hx]
  icases HK with #HK
  imod Hclose $$ [] with -
  · iexact HK
  imodintro
  iapply use
  iexact HK

/-- If that handle gives `G a`, the plain weakest precondition of `a` holds from nothing: the
invariant is allocated with its own handle. -/
theorem free_of_inv (back : invAt NSet.univ r x ⊢ G a) : ⊢ T.plainAt G a := by
  have h := plain_of_inv T hx full use
  dsimp only [Theory.plainAt, Theory.wpAt] at h ⊢
  rw [full] at h ⊢
  iapply fupd_gwp
  imod L.inv_alloc_self (N := NSet.univ) x G PredInfinite.true $$ [] with Hi
  · iintro #Hi
    rw [hx]
    imodintro
    iapply back
    iexact Hi
  imodintro
  iapply h
  iexact Hi

/-- The criterion: the plain weakest precondition of a full-mask claim gives the claim
exactly when the claim holds from nothing. -/
theorem plain_entails_iff : (T.plainAt G a ⊢ G a) ↔ (⊢ G a) :=
  ⟨fun back => (free_of_inv T hx full use ((plain_of_inv T hx full use).trans back)).trans back,
   fun free => affine.trans free⟩

end General

/-! ## The tasks of the formula world -/

open Formula.World
open Formula.PlainNotKnown (load_stuck cellState heapOf_cellState_self)
open Iris.HeapLang (Loc Exp Val State)
open HeapLangNotation Ordinals

/-- The code of `□ G a`. -/
abbrev boxCode (a : CallClaim) : Code level :=
  (Code.call a).box

/-- The handle of the invariant of `□ G a`. -/
abbrev boxInv (a : CallClaim) : WProp := (boxCode a).handle NSet.univ

/-- The criterion for the tasks: the plain weakest precondition of a task gives its known
claim exactly when the known claim holds from nothing. -/
theorem task_entails_iff (g a : Val) :
    (plain (task g a) ⊢ World.known (task g a)) ↔
      (⊢ World.known (task g a)) :=
  plain_entails_iff theory ((boxCode (task g a)).read _) rfl (theory.known_plain _)

/-- At what is known, the handle gives the known claim under an update. -/
theorem known_of_boxInv_fupd (a : CallClaim) :
    boxInv a ⊢
      fupd domain (level.dec World.known) domain domain (World.known a) := by
  iintro #Hi
  imod (boxCode a).handle_acc World.known (level.nspace_subset_domain _) $$ Hi with ⟨#HK, Hclose⟩
  imod Hclose $$ [] with -
  · iexact HK
  imodintro
  iexact HK

/-! ## A task that steps on every heap -/

variable (l : Loc)

/-- The function `λ _, !#l`. -/
abbrev reader : Val := hl_val(λ _, !#l)

/-- The task `(λ _, !#l) #()`. -/
abbrev readTask : CallClaim := task (reader l) hl_val(#())

/-- Its expression. -/
abbrev readCall : Exp := hl(v(&(reader l)) #())

theorem readCall_pure_step : readCall l -ᵖ-> hl(!#l) :=
  purePrimStep_beta

/-- The plain weakest precondition of the task is free at no knowledge: from the empty heap
the call steps to a load that is stuck. -/
theorem not_plain_of_emp (G : Know) :
    ¬(⊢ theory.plainAt G (readTask l)) := by
  intro h
  obtain ⟨e, σ, es, s⟩ := (readCall_pure_step l).safe default
  obtain ⟨_, rfl, rfl, rfl⟩ := (readCall_pure_step l).deterministic s
  rcases (pwp_adequacy_heap (S := domain) (φ := fun _ => True) h).not_stuck
    (.single ⟨[], Language.Step.atomic s [] []⟩) _ List.mem_cons_self with hv | hr
  · cases hv
  · exact load_stuck l hr

/-- At a knowledge whose claim of the task runs, the plain weakest precondition of the task does
not give the claim. -/
theorem not_plain_entails (G : Know)
    (use : G (readTask l) ⊢ theory.plainAt G (readTask l)) :
    ¬(theory.plainAt G (readTask l) ⊢ G (readTask l)) := fun back =>
  not_plain_of_emp l G (((plain_entails_iff theory ((boxCode _).read _) rfl use).1 back).trans use)

/-- The handle gives the plain weakest precondition of the task at what is known. -/
theorem plain_of_boxInv : boxInv (readTask l) ⊢ plain (readTask l) :=
  plain_of_inv theory ((boxCode _).read _) rfl (theory.known_plain _)

/-- The handle does not give the known task. -/
theorem not_known_of_boxInv : ¬(boxInv (readTask l) ⊢ World.known (readTask l)) :=
  fun h => not_plain_of_emp l _
    (free_of_inv theory ((boxCode _).read _) rfl (theory.known_plain _) h)

/-- The plain weakest precondition of the task does not give its known claim. -/
theorem not_known_of_plain : ¬(plain (readTask l) ⊢ World.known (readTask l)) :=
  not_plain_entails l _ (theory.known_plain _)

/-- The weakest precondition of the call at what is known does not give the queue's task. -/
theorem not_isTask_of_wp :
    ¬(theory.wp full (readCall l) (fun _ => iprop(True)) ⊢
      Modules.Queue.isTask level World.known (reader l) hl_val(#())) :=
  not_known_of_plain l

/-- No negative elimination by the plain weakest precondition of the task. -/
theorem not_negative_elim_plain :
    ¬∀ P : WProp,
      (World.known (readTask l) -∗ P) ⊢ (plain (readTask l) -∗ P) := fun h =>
  not_known_of_plain l <| emp_sep.2.trans <| wand_elim <| (wand_intro emp_sep.1).trans (h _)

/-! ## The handle is allocated from one cell -/

/-- The code of the cell `l ↦ #0`. -/
abbrev cellCode : Code level := pt l hl_val(#0)

/-- The invariant of the cell gives the known task: the call takes its β-step, then the load
opens the invariant. -/
theorem readTask_known :
    (cellCode l).handle NSet.univ ⊢ World.known (readTask l) := by
  refine theory.known_of_plain (p := fun _ => Code.pure True) fun G _ => ?_
  refine Entails.trans ?_ (gwp_pure_step (readCall_pure_step l))
  iintro #Hi
  imod (cellCode l).handle_acc G (level.nspace_subset_domain _) $$ Hi with ⟨Hx, Hclose⟩
  iapply gwp_load $$ Hx
  iintro Hx
  imod Hclose $$ Hx
  imodintro
  ipureintro
  trivial

/-- The handle is allocated at what is known from the cell. -/
theorem boxInv_alloc : l ↦ hl_val(#0) ⊢
    fupd domain (level.dec World.known) domain domain (boxInv (readTask l)) := by
  iintro Hx
  imod (cellCode l).handle_alloc (N := NSet.univ) World.known PredInfinite.true $$ Hx with #Hi
  iapply (boxCode (readTask l)).handle_alloc (N := NSet.univ) World.known PredInfinite.true
  imodintro
  iapply readTask_known
  iexact Hi

/-- The handle is inhabited: a valid initial resource owns a heap with the cell `l` and,
after an update, the handle. -/
theorem boxInv_inhabited : ∃ b : Base, ✓ b ∧
    ((ownBase b : WProp) ⊢ stateInterp (cellState l hl_val(#0)) ∗
      fupd domain (level.dec World.known) domain domain (boxInv (readTask l))) := by
  obtain ⟨b, hb, h⟩ := exists_heap_init_one (I := Ordinal.{0}) (GF := GF) (B' := Unit)
    (heapOf_cellState_self l hl_val(#0))
  exact ⟨b, hb, h.trans (sep_mono_right (boxInv_alloc l))⟩

/-! ## No knowledge is a fixed point -/

/-- No knowledge is equal at the call claims to its plain weakest preconditions. -/
theorem ne_plain (G : Know) :
    (restrictLocal G : CallClaim → WProp) ≠ theory.plainAt G := fun h =>
  have e := congrFun h (readTask ⟨0⟩)
  not_plain_entails ⟨0⟩ G (Std.le_of_eq e) (Std.le_of_eq e.symm)

/-- No knowledge is equal to its validity: it would be consistent, so its claims run, and the
plain weakest precondition is valid. -/
theorem ne_valid (G : Know) : G ≠ theory.valid G := fun h =>
  have hG : (callsClaims level masks G).Consistent domain ∅ (restrictLocal G) := fun a =>
    Std.le_of_eq ((congrFun h _).trans (theory.valid_call G a))
  not_plain_entails ⟨0⟩ G (hG.plain _) <|
    (theory.valid_of_plain (p := fun _ => Code.pure True)).trans
      (Std.le_of_eq (congrFun h _).symm)

end Formula.PlainNotKnownTask
end NoStepIndex

end

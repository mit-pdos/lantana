module

public import NoStepIndex.Examples.ProgramLogic.Modules.Queue
public import NoStepIndex.Examples.ProgramLogic.Formula.PlainNotKnown

/-! # The plain weakest precondition gives a claim only when the claim is free

For a claim `c` at the full mask of a level and a knowledge `G` whose claims run, the plain weakest
precondition of `c` gives `G c` exactly when `⊢ G c` (`plain_entails_iff`). The handle of the
invariant of `□ G c` gives the plain weakest precondition: open, copy, close, run
(`plain_of_inv`). With the reverse entailment it gives `□ G c`, so the invariant is allocated from
nothing with its own handle and read again (`free_of_inv`). In the formula world the task
`(λ _, !#x) #()` takes a step on every heap, but its plain weakest precondition is free at no
knowledge (`not_plain_of_emp`); its handle is allocated from a cell (`handle_inhabited`). So no
rule turns the plain weakest precondition of a task into its known claim, and no knowledge equals
its plain weakest preconditions or its validity. A limit of `docs/two-foundations.md` §5.

Main statements: `plain_entails_iff`, `not_known_of_plain`, `not_isTask_of_closedWp`, `ne_valid` -/

@[expose] public noncomputable section

noncomputable section

namespace NoStepIndex
namespace Formula.PlainNotKnownTask
open Iris Iris.BI Iris.ProofMode ORA Registry
open Iris.ProgramLogic Iris.ProgramLogic.Language Language.Notation PrimStep

/-! ## The criterion at any level -/

section General
universe u v l
variable {I : Type u} [Rank I] {Mask : Type u} {Expr Val : Type l} {S : Signature.{max u v l}}
  {B : Type (max v l)} [UCMRA B] {GF : Type (max u v l) → Type (max u v l)}
  [∀ X, UCMRA (GF X)] [InvIn GF (Form Mask Expr Val S)] {r : I} {State Obs : Type _}
  [Language Expr State Obs Val] [ProgramG (IProp I B GF) State Val]
  {J : CallSpec (IProp I B GF) (IName I) Expr Val}
open Formula.Notation

variable (L : Level Mask Expr Val S B GF r) {G : Know} {c : Cl} {p : Fm}
  (hp : L.eval G p = iprop(□ G c)) (full : L.claims.mask c = L.domain)
  (use : G c ⊢ L.claims.plain L.domain J G c)
include hp full use

/-- The handle of an invariant whose formula reads as `□ G c` gives the plain weakest precondition
of `c`. -/
theorem plain_of_inv : invAt NSet.univ r p ⊢ L.claims.plain L.domain J G c := by
  unfold Claims.plain at *
  rw [full] at use ⊢
  iintro #Hi
  iapply fupd_gwp
  imod L.inv_acc p G (nspace_subset_below (Rank.lt_succ r)) $$ Hi with ⟨HK, Hclose⟩
  rw [hp]
  icases HK with #HK
  imod Hclose $$ [] with -
  · iexact HK
  imodintro
  iapply use
  iexact HK

/-- If that handle gives `G c`, the plain weakest precondition of `c` holds from nothing: the
invariant is allocated with its own handle. -/
theorem free_of_inv (back : invAt NSet.univ r p ⊢ G c) : ⊢ L.claims.plain L.domain J G c := by
  have h := plain_of_inv L hp full use
  unfold Claims.plain at h ⊢
  rw [full] at h ⊢
  iapply fupd_gwp
  imod L.inv_alloc_self p G NSet.infinite_univ $$ [] with Hi
  · iintro #Hi
    rw [hp]
    imodintro
    iapply back
    iexact Hi
  imodintro
  iapply h
  iexact Hi

/-- The criterion: the plain weakest precondition of a full-mask claim gives the claim
exactly when the claim holds from nothing. -/
theorem plain_entails_iff : (L.claims.plain L.domain J G c ⊢ G c) ↔ (⊢ G c) :=
  ⟨fun back => (free_of_inv L hp full use ((plain_of_inv L hp full use).trans back)).trans back,
   fun free => affine.trans free⟩

end General

/-! ## The tasks of the formula world -/

open Formula.World
open Formula.PlainNotKnown (load_stuck cellState heapOf_cellState_self)
open Iris.HeapLang (Loc Exp Val State)
open HeapLangNotation Ordinals

/-- The code of `□ G c`. -/
abbrev box (c : C) : Encoded level := (Encoded.call c).box.stated fun G => iprop(□ G c)

/-- The handle of the invariant of `□ G c`. -/
abbrev handle (c : C) : Logic := (box c).handle NSet.univ

/-- The criterion for the tasks: the plain weakest precondition of a task gives its known
claim exactly when the known claim holds from nothing. -/
theorem task_entails_iff (g a : Val) :
    (plain (task g a) ⊢ World.known (task g a)) ↔ (⊢ World.known (task g a)) :=
  plain_entails_iff (J := ∅) (c := task g a) level ((box _).read _) rfl (level.run _)

/-- At what is known, the handle gives the known claim under an update. -/
theorem known_of_handle_fupd (c : C) :
    handle c ⊢ fupd domain (claims.dec World.known) domain domain (World.known c) := by
  iintro #Hi
  imod (box c).inv_acc World.known (sub _) $$ Hi with ⟨#HK, Hclose⟩
  imod Hclose $$ [] with -
  · iexact HK
  imodintro
  iexact HK

/-! ## A task that steps on every heap -/

variable (x : Loc)

/-- The function `λ _, !#x`. -/
abbrev reader : Val := hl_val(λ _, !#x)

/-- The task `(λ _, !#x) #()`. -/
abbrev readTask : C := task (reader x) hl_val(#())

/-- Its expression. -/
abbrev readCall : Exp := hl(v(&(reader x)) #())

theorem readCall_pure_step : readCall x -ᵖ-> hl(!#x) :=
  PureExec.one_step (hp := HeapLang.instPureExecBeta) trivial

/-- The plain weakest precondition of the task is free at no knowledge: from the empty heap
the call steps to a load that is stuck. -/
theorem not_plain_of_emp (G : Know) : ¬(⊢ claims.plain domain ∅ G (readTask x)) := by
  intro h
  obtain ⟨e, σ, es, s⟩ := (readCall_pure_step x).safe default
  obtain ⟨_, rfl, rfl, rfl⟩ := (readCall_pure_step x).deterministic s
  rcases (pwp_adequacy_heap (S := domain) (d := claims.dec G) (φ := fun _ => True) h _ _
    (.single ⟨[], Language.Step.atomic s [] []⟩)).1 _ List.mem_cons_self with hv | hr
  · cases hv
  · exact load_stuck x hr

/-- At a knowledge whose claim of the task runs, the plain weakest precondition of the task does
not give the claim. -/
theorem not_plain_entails (G : Know)
    (use : G (readTask x) ⊢ claims.plain domain ∅ G (readTask x)) :
    ¬(claims.plain domain ∅ G (readTask x) ⊢ G (readTask x)) := fun back =>
  not_plain_of_emp x G (((plain_entails_iff level ((box _).read _) rfl use).1 back).trans use)

/-- The handle gives the plain weakest precondition of the task at what is known. -/
theorem plain_of_handle : handle (readTask x) ⊢ plain (readTask x) :=
  plain_of_inv level ((box _).read _) rfl (level.run _)

/-- The handle does not give the known task. -/
theorem not_known_of_handle : ¬(handle (readTask x) ⊢ World.known (readTask x)) :=
  fun h => not_plain_of_emp x _ (free_of_inv level ((box _).read _) rfl (level.run _) h)

/-- The plain weakest precondition of the task does not give its known claim. -/
theorem not_known_of_plain : ¬(plain (readTask x) ⊢ World.known (readTask x)) :=
  not_plain_entails x _ (level.run _)

/-- The queue's closed judgment of the call does not give the queue's task. -/
theorem not_isTask_of_closedWp :
    ¬(Modules.Queue.closedWp (readCall x) (fun _ => iprop(True)) ⊢
      Modules.Queue.isTask World.known (reader x) hl_val(#())) :=
  not_known_of_plain x

/-- No negative elimination by the plain weakest precondition of the task. -/
theorem not_negative_elim_plain :
    ¬∀ P : Logic, (World.known (readTask x) -∗ P) ⊢ (plain (readTask x) -∗ P) := fun h =>
  not_known_of_plain x <| emp_sep.2.trans <| wand_elim <| (wand_intro emp_sep.1).trans (h _)

/-! ## The handle is allocated from one cell -/

/-- The code of the cell `x ↦ #0`. -/
abbrev cellCode : Encoded level := (pt x hl_val(#0)).stated fun _ => iprop(x ↦ hl_val(#0))

/-- The invariant of the cell gives the known task: the call takes its β-step, then the load
opens the invariant. -/
theorem known_of_cellInv : (cellCode x).handle NSet.univ ⊢ World.known (readTask x) := by
  refine claims.known_of_plain fun G _ => ?_
  change _ ⊢ pwp domain (claims.dec G) ∅ ⊥ domain (readCall x) (fun _ => iprop(⌜True⌝))
  refine Entails.trans ?_ (gwp_pure_step (readCall_pure_step x))
  iintro #Hi
  imod (cellCode x).inv_acc G (sub _) $$ Hi with ⟨Hx, Hclose⟩
  iapply gwp_load $$ Hx
  iintro Hx
  imod Hclose $$ Hx
  imodintro
  ipureintro
  trivial

/-- The handle is allocated at what is known from the cell. -/
theorem handle_alloc : x ↦ hl_val(#0) ⊢
    fupd domain (claims.dec World.known) domain domain (handle (readTask x)) := by
  iintro Hx
  imod (cellCode x).inv_alloc World.known NSet.infinite_univ $$ Hx with #Hi
  iapply (box (readTask x)).inv_alloc World.known NSet.infinite_univ
  imodintro
  iapply known_of_cellInv
  iexact Hi

/-- The handle is inhabited: a valid initial resource owns a heap with the cell `x` and,
after an update, the handle. -/
theorem handle_inhabited : ∃ b : Base, ✓ b ∧
    ((ownBase b : Logic) ⊢ stateInterp (cellState x hl_val(#0)) ∗
      fupd domain (claims.dec World.known) domain domain (handle (readTask x))) := by
  obtain ⟨b, hb, h⟩ := exists_heap_init_one (I := Ordinal.{0}) (GF := GF) (G := Unit)
    (heapOf_cellState_self x hl_val(#0))
  exact ⟨b, hb, h.trans (sep_mono_right (handle_alloc x))⟩

/-! ## No knowledge is a fixed point -/

/-- No knowledge is equal to its plain weakest preconditions. -/
theorem ne_plain (G : Know) : G ≠ claims.plain domain ∅ G := fun h =>
  have e := congrFun h (readTask ⟨0⟩)
  not_plain_entails ⟨0⟩ G (Lattice.le_of_eq e) (Lattice.le_of_eq e.symm)

/-- No knowledge is equal to its validity: it would be consistent, so its claims run, and the
plain weakest precondition is valid. -/
theorem ne_valid (G : Know) : G ≠ claims.valid domain ∅ G := fun h =>
  have hG : claims.Consistent domain ∅ G := fun y => Lattice.le_of_eq (congrFun h y)
  not_plain_entails ⟨0⟩ G (hG.pwp _)
    (Claims.valid_of_plain.trans (Lattice.le_of_eq (congrFun h _).symm))

end Formula.PlainNotKnownTask
end NoStepIndex

end

end

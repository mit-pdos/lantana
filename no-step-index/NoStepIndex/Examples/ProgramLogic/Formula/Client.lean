module

public import NoStepIndex.ProgramLogic.Formula.Calls
public import NoStepIndex.Model.Formula.Invariants
public import NoStepIndex.Model.Formula.Binders
public import NoStepIndex.Examples.ProgramLogic.Foundations.Callback
public import NoStepIndex.HeapLang.Adequacy

/-! # The callback that stores itself, proved once at abstract signatures

The callback `exchange` of `Examples/ProgramLogic/Foundations/Callback.lean`, on the codes of the
formula language (`docs/two-foundations.md` §5), proved once at every level of the rank `0` of a
HeapLang world at the ordinals whose node signature has the connectives installed, and at every
theory of it with the calls installed (`Calls`) against the empty ambient call specification, for
any type codes, any base with a heap and any ghost state with invariants whose labels are
formulas. The proof never unfolds the table of the level or the theory: codes read as their
meanings, and the handle of the cell is a proposition next to the formulas, so the fragment of the
handles need not be installed. The claims are at the full mask `NSet.univ`, and the cell is opened
there by `NSet.subset_univ`; the theory's weakest precondition at the full mask is the one that
adequacy takes. `exchange l` is a known task from the handle of its cell, by coinduction for one
claim (`exchange_known`), and the program `demo` is safe from the empty heap at every such theory
(`exchange_safe`), so at the two worlds of `Examples/ProgramLogic/Formula/Link.lean`.

Main statements: `exchange_known`, `exchange_safe`. -/

@[expose] public noncomputable section

namespace NoStepIndex
namespace Formula.Client
open Iris Iris.BI Iris.ProofMode ORA Iris.Std.LawfulSet
open Iris.ProgramLogic Iris.ProgramLogic.Language Language.Notation PrimStep
open Iris.HeapLang (Loc Exp Val State)
open HeapLangNotation
open Ordinals
open Foundations.Callback (exchange skip demo)

section Level
variable {S A : Signature.{1}} {Ops : TyOps.{0}} {B : Type} [UCMRA B]
  [HeapIn Loc (Option Val) B] {GF : Type 1 → Type 1} [∀ X, UCMRA (GF X)] [InvIn GF (Form S A)]
  (L : Level S A B GF (0 : Ordinal.{0})) [Connectives L (Ty.El (Ops := Ops))]

set_option hygiene false in
/-- The local call claims of the rank `0`. -/
local notation "CallClaim" =>
  Args (calls Exp Val) (Carrier B GF (0 : Ordinal.{0}))
    (Form S A (Carrier B GF (0 : Ordinal.{0})))

/-- The code of a points-to `l ↦ v`: a native leaf. -/
abbrev pt (l : Loc) (v : Val) : Code L :=
  Code.native iprop(l ↦ v) (fits_pointsTo 0 l (some v))

/-- The claim of a task: the call `f #()` at the full mask, with the postcondition `True`. -/
abbrev unitClaim (f : Val) (_ : Unit) : CallClaim :=
  Code.callClaim (L := L) NSet.univ hl(v(&f) #()) (fun _ => Code.pure True)

/-- The code of a cell of tasks: the cell `l` holds a value `f` with the persistent claim of a
task about it. -/
abbrev taskCell [FragmentIn (calls Exp Val) A] (l : Loc) : Code L :=
  Code.existsData fun f : Val =>
    (pt L l f).sep (Code.forallData fun a : Unit => Code.call (unitClaim L f a)).box

variable (T : Theory L) [FragmentIn (calls Exp Val) A] [Calls (Expr := Exp) T ∅]

/-- `exchange l` is a known task, from the handle of its cell, by coinduction for one claim: the
cell is closed with the claim being proved, and the previous occupant runs through the licence. -/
theorem exchange_known (l : Loc) :
    (taskCell L l).handle NSet.univ ⊢
      T.known (unitClaim L (exchange l) ()) := by
  refine T.known_cofix_pure_step (e' := hl(xchg(#l, v(&(exchange l))) #()))
    purePrimStep_beta fun G _ hself => ?_
  iintro #H
  hl_bind
  imod (taskCell L l).handle_acc G (NSet.subset_univ _) $$ H
    with ⟨⟨%v, Hl, #Hv⟩, Hclose⟩
  iapply gwp_xchg $$ Hl
  iintro Hl
  imod Hclose $$ [Hl]
  · iexists exchange l
    isplitl [Hl]
    · iexact Hl
    · imodintro
      iintro %a
      iapply hself $$ H
  imodintro
  iapply gwp_run_post (G := G) CallSpec.le_union_left subset_refl rfl
  iapply Hv $$ %()

theorem exchange_run (l : Loc) :
    (taskCell L l).handle NSet.univ ⊢
      T.wp NSet.univ hl(v(&(exchange l)) #()) (fun _ => iprop(True)) :=
  (exchange_known L T l).trans (T.known_wp _ _ _)

/-- `λ _, #()` is a known task: its postcondition is a fact. -/
theorem skip_known : ⊢ T.known (unitClaim L skip ()) :=
  T.known_intro_pure_step (e' := hl(#()))
    purePrimStep_beta fun _ _ =>
      true_intro.trans (gwp_value (v := hl_val(#())) (Φ := fun _ => iprop(True)))

theorem run_cell (l : Loc) :
    (taskCell L l).handle NSet.univ ⊢
      T.wp NSet.univ hl((!#l) #()) (fun _ => iprop(True)) := by
  iintro #H
  hl_bind
  imod (taskCell L l).handle_acc T.known (NSet.subset_univ _) $$ H
    with ⟨⟨%v, Hl, #Hv⟩, Hclose⟩
  iapply gwp_load $$ Hl
  iintro Hl
  imod Hclose $$ [Hl]
  · iexists v
    isplitl [Hl]
    · iexact Hl
    · iexact Hv
  imodintro
  iapply T.known_wp NSet.univ _ fun _ => Code.pure True
  iapply Hv $$ %()

include Ops in
theorem demo_closed : ⊢ T.wp NSet.univ demo (fun _ => iprop(True)) := by
  unfold demo
  hl_bind
  iapply gwp_alloc
  iintro %l Hl
  hl_pure
  hl_pure
  imod (taskCell L l).handle_alloc T.known NSet.predInfinite_univ $$ [Hl] with #H
  · iexists skip
    isplitl [Hl]
    · iexact Hl
    · imodintro
      iintro %a
      iapply skip_known L T
  iapply pwp_seq
  hl_pure
  rw [show hl_val(rec self _ := xchg(#l, self) #()) = exchange l from rfl]
  iapply gwp_wand
  isplitl []
  · iapply exchange_run L T l $$ H
  iintro %v -
  iapply run_cell L T l $$ H

end Level

/-- The program is safe from the empty heap at every theory with the calls installed against the
empty ambient call specification, at a level of the rank `0` of a HeapLang world at the ordinals
whose node signature has the connectives (`demo_closed`, `pwp_adequacy_heap`). -/
theorem exchange_safe {S A : Signature.{1}} {Ops : TyOps.{0}} {B : Type} [UCMRA B]
    {GF : Type 1 → Type 1} [∀ X, UCMRA (GF X)] [InvIn GF (Form S A)]
    (L : Level S A (HeapBase B) GF (0 : Ordinal.{0})) [Connectives L (Ty.El (Ops := Ops))]
    (T : Theory L) [FragmentIn (calls Exp Val) A] [Calls (Expr := Exp) T ∅] :
    Adequate demo default fun _ => True :=
  pwp_adequacy_heap (demo_closed L T)

end Formula.Client
end NoStepIndex

end

import NoStepIndex.ProgramLogic.Formula.Calls
import NoStepIndex.Model.Formula.Invariants
import NoStepIndex.Model.Formula.Binders
import NoStepIndex.Examples.ProgramLogic.Foundations.Callback
import NoStepIndex.HeapLang.Adequacy

/-! # The callback that stores itself, proved once at abstract signatures

The callback `exchange` of `Examples/ProgramLogic/Foundations/Callback.lean`, on the codes of the
formula language (`docs/two-foundations.md` §5), proved once at every level of the rank `0` of a
HeapLang world at the ordinals whose node signature has the connectives installed, and at every
theory of it with the calls installed (`Calls`) against the empty ambient call specification, for
any binder codes, any mask codes, any base with a heap and any ghost state with invariants whose
labels are formulas. The proof never unfolds the table of the level or the theory: codes read as
their meanings, and the handle of the cell is a proposition next to the formulas, so the fragment
of the handles need not be installed. `exchange l` is a known task from the handle of its cell, by
coinduction for one claim (`exchange_known`), and the program `demo` is safe from the empty heap
at every such theory (`exchange_safe`), so at the two assemblies of
`Examples/ProgramLogic/Formula/Link.lean`.

Main statements: `exchange_known`, `exchange_safe`. -/

noncomputable section

namespace NoStepIndex
namespace Formula.Client
open Iris Iris.BI Iris.ProofMode ORA
open Iris.ProgramLogic Iris.ProgramLogic.Language Language.Notation PrimStep
open Iris.HeapLang (Loc Exp Val State)
open HeapLangNotation
open Ordinals
open Foundations.Callback (exchange skipV demo)

/-- From the empty heap, no thread of a reachable configuration of `demo` is stuck: a statement
that mentions no syntax, knowledge or world. -/
def Safe : Prop :=
  ∀ (es : List Exp) (σ : State),
    ([demo], (default : State)) -·->ₜₚ* (es, σ) → ∀ e ∈ es, NotStuck (e, σ)

section Level
variable {S A : Signature.{1}} {Ops : TyOps.{0}} {M : Type 1} {B : Type} [UCMRA B]
  [HeapIn Loc (Option Val) B] {GF : Type 1 → Type 1} [∀ X, UCMRA (GF X)] [InvIn GF (Form S A)]
  (L : Level S A B GF (0 : Ordinal.{0})) [Connectives L (Ty.El (T := Ops))]
  (full : M)

set_option hygiene false in
/-- The call claims of the rank `0`. -/
local notation "Cl" =>
  Args (calls M Exp Val) (Carrier B GF (0 : Ordinal.{0}))
    (Form S A (Carrier B GF (0 : Ordinal.{0})))

/-- The code of a points-to `x ↦ v`: a native leaf. -/
def pt (x : Loc) (v : Val) : Encoded L :=
  Encoded.native iprop(x ↦ v) (fits_pointsTo 0 x (some v))

/-- The claim of a task: the call `f #()` at the mask code `full`, with the postcondition `True`. -/
abbrev unitCall (f : Val) (_ : Unit) : Cl :=
  Encoded.claim (L := L) full hl(v(&f) #()) (fun _ => Encoded.fact True)

/-- The code of a cell of tasks: the cell `l` holds a value `f` with the persistent claim of a
task about it. The meaning is stated. -/
abbrev taskCell [FragmentIn (calls M Exp Val) A] (l : Loc) : Encoded L :=
  (Encoded.existsData fun f : Val =>
    (pt L l f).sep
      (Encoded.forallData fun a : Unit => Encoded.call (unitCall L full f a)).box).stated
    fun G => iprop(∃ f : Val, l ↦ f ∗
      □ (∀ a : Unit, G (Claim.inject (unitCall L full f a))))

variable (T : Theory L) (masks : MaskMap (0 : Ordinal.{0}) M)
  [Calls (Expr := Exp) (Val := Val) T masks ∅]

omit [HeapIn Loc (Option Val) B] [InvIn GF (Form S A)] in
theorem sub_full (hfull : masks.read full = L.domain) (N : Name → Prop) :
    NSet.Subset (nspace 0 N) (masks.read full) :=
  hfull ▸ nspace_subset_below (Rank.lt_succ 0)

variable (hfull : masks.read full = L.domain)
include hfull

/-- `exchange l` is a known task, from the handle of its cell, by coinduction for one claim: the
cell is closed with the claim being proved, and the previous occupant runs through the licence. -/
theorem exchange_known (l : Loc) :
    (taskCell L full l).handle NSet.univ ⊢
      T.known (Claim.inject (unitCall L full (exchange l) ())) := by
  refine T.known_fix_pure_step masks ∅ (e' := hl(xchg(#l, v(&(exchange l))) #()))
    (PureExec.one_step (hp := HeapLang.instPureExecBeta) trivial) fun G _ hself => ?_
  iintro #H
  hl_bind
  imod (taskCell L full l).handle_acc G (sub_full L full masks hfull _) $$ H
    with ⟨⟨%v, Hl, #Hv⟩, Hclose⟩
  iapply gwp_xchg $$ Hl
  iintro Hl
  imod Hclose $$ [Hl]
  · iexists exchange l
    isplitl [Hl]
    · iexact Hl
    · imodintro
      iintro %a
      iapply hself
      iexact H
  imodintro
  iapply gwp_run_post masks (G := G) CallSpec.le_union_left (NSet.Subset.refl _) rfl
  iapply Hv $$ %()

theorem exchange_run (l : Loc) :
    (taskCell L full l).handle NSet.univ ⊢
      T.wp masks ∅ full hl(v(&(exchange l)) #()) (fun _ => iprop(True)) :=
  (exchange_known L full T masks hfull l).trans (Encoded.execute _ _ _)

omit hfull in
/-- `λ _, #()` is a known task: its postcondition is a fact. -/
theorem skip_known : ⊢ T.known (Claim.inject (unitCall L full skipV ())) :=
  T.known_intro_pure_step masks ∅ (e' := hl(#()))
    (PureExec.one_step (hp := HeapLang.instPureExecBeta) trivial) fun _ _ =>
      true_intro.trans (gwp_value (v := hl_val(#())) (Φ := fun _ => iprop(True)))

theorem run_cell (l : Loc) :
    (taskCell L full l).handle NSet.univ ⊢
      T.wp masks ∅ full hl((!#l) #()) (fun _ => iprop(True)) := by
  iintro #H
  hl_bind
  imod (taskCell L full l).handle_acc T.known (sub_full L full masks hfull _) $$ H
    with ⟨⟨%v, Hl, #Hv⟩, Hclose⟩
  iapply gwp_load $$ Hl
  iintro Hl
  imod Hclose $$ [Hl]
  · iexists v
    isplitl [Hl]
    · iexact Hl
    · iexact Hv
  imodintro
  have call : T.known (Claim.inject (unitCall L full v ())) ⊢
      T.wp masks ∅ full hl(v(&v) #()) (fun _ => iprop(True)) :=
    Encoded.execute _ _ _
  iapply call
  iapply Hv $$ %()

include Ops in
theorem demo_closed : ⊢ T.wp masks ∅ full demo (fun _ => iprop(True)) := by
  unfold demo
  hl_bind
  iapply gwp_alloc
  iintro %l Hl
  hl_pure
  hl_pure
  imod (taskCell L full l).handle_alloc T.known NSet.infinite_univ $$ [Hl] with #H
  · iexists skipV
    isplitl [Hl]
    · iexact Hl
    · imodintro
      iintro %a
      iapply skip_known L full T masks
  iapply pwp_seq
  hl_pure
  rw [show hl_val(rec self _ := xchg(#l, self) #()) = exchange l from rfl]
  iapply gwp_wand
  isplitl []
  · iapply exchange_run L full T masks hfull l
    iexact H
  iintro %v -
  iapply run_cell L full T masks hfull l
  iexact H

end Level

/-- The program is safe from the empty heap at every theory with the calls installed against the
empty ambient call specification, at a level of the rank `0` of a HeapLang world at the ordinals
whose node signature has the connectives, with a mask code `full` read as the domain
(`demo_closed`, `pwp_adequacy_heap`). -/
theorem exchange_safe {S A : Signature.{1}} {Ops : TyOps.{0}} {M : Type 1} {B : Type} [UCMRA B]
    {GF : Type 1 → Type 1} [∀ X, UCMRA (GF X)] [InvIn GF (Form S A)]
    (L : Level S A (HeapBase B) GF (0 : Ordinal.{0})) [Connectives L (Ty.El (T := Ops))]
    (full : M) (T : Theory L) (masks : MaskMap (0 : Ordinal.{0}) M)
    [Calls (Expr := Exp) (Val := Val) T masks ∅] (hfull : masks.read full = L.domain) :
    Safe := fun es σ hsteps => by
  have h := demo_closed L full T masks hfull
  rw [Theory.wp_eq, hfull] at h
  exact (pwp_adequacy_heap (S := L.domain) (φ := fun _ => True) h es σ hsteps).1

end Formula.Client
end NoStepIndex

end

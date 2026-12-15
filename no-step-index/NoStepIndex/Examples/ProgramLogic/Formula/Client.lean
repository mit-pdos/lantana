module

public import NoStepIndex.ProgramLogic.Formula.Invariants
public import NoStepIndex.ProgramLogic.Formula.Binders
public import NoStepIndex.Examples.ProgramLogic.Foundations.Callback
public import NoStepIndex.HeapLang.Adequacy

/-! # The callback that stores itself, proved once at an abstract signature

The callback `exchange` of `Examples/ProgramLogic/Foundations/Callback.lean`, on the codes of the
formula language (`docs/two-foundations.md` §5), proved once at every level of the rank `0` of a
HeapLang world at the ordinals whose signature has the connectives installed, for any binder
codes, any base with a heap and any ghost state with invariants whose labels are formulas. The
proof never unfolds the table of the level: codes read as their meanings by the local reduction
law (`Level.reduce`), and the handle of the cell is a proposition next to the formulas, so the
fragment of the handles need not be installed. `exchange l` is a known task from the handle of its
cell, by coinduction for one claim (`exchange_known`), and the program `demo` is safe from the
empty heap at every such level (`exchange_safe`), so at the two assemblies of
`Examples/ProgramLogic/Formula/Link.lean`.

Main statements: `exchange_known`, `exchange_safe`. -/

@[expose] public noncomputable section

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
variable {S : Signature.{1}} {T : TyOps.{0}} {Mask : Type 1} {B : Type} [UCMRA B]
  [HeapIn Loc (Option Val) B] {GF : Type 1 → Type 1} [∀ X, UCMRA (GF X)]
  [InvIn GF (Form Mask Exp Val S)]
  (L : Level Mask Exp Val S B GF (0 : Ordinal.{0})) [Connectives L (Ty.El (T := T))]
  (full : Mask)

set_option hygiene false in
/-- The claims of the rank `0`. -/
local notation "Cl" => Claim Mask Exp Val S (Carrier B GF (0 : Ordinal.{0}))

/-- The code of a points-to `x ↦ v`: a native leaf. -/
def pt (x : Loc) (v : Val) : Encoded L :=
  Encoded.native iprop(x ↦ v) (fits_pointsTo 0 x (some v))

/-- The claim of a task: the call `f #()` at the mask `full`, with the postcondition `True`. -/
abbrev unitCall (f : Val) (_ : Unit) : Cl :=
  Encoded.claim (L := L) full hl(v(&f) #()) (fun _ => Encoded.fact True)

/-- The code of a cell of tasks: the cell `l` holds a value `f` with the persistent claim of a
task about it. The meaning is stated. -/
abbrev taskCell (l : Loc) : Encoded L :=
  (Encoded.existsData fun f : Val =>
    (pt L l f).sep
      (Encoded.forallData fun a : Unit => Encoded.call (unitCall L full f a)).box).stated
    fun G => iprop(∃ f : Val, l ↦ f ∗ □ (∀ a : Unit, G (unitCall L full f a)))

variable (hfull : L.mask full = L.domain)
include hfull

omit [HeapIn Loc (Option Val) B] [InvIn GF (Form Mask Exp Val S)] in
theorem sub_full (N : Name → Prop) : NSet.Subset (nspace 0 N) (L.mask full) :=
  hfull ▸ nspace_subset_below (Rank.lt_succ 0)

/-- `exchange l` is a known task, from the handle of its cell, by coinduction for one claim: the
cell is closed with the claim being proved, and the previous occupant runs through the licence. -/
theorem exchange_known (l : Loc) :
    (taskCell L full l).handle NSet.univ ⊢ L.known ∅ (unitCall L full (exchange l) ()) := by
  refine L.claims.known_fix_pure_step (S := L.domain)
    (c := unitCall L full (exchange l) ()) (e' := hl(xchg(#l, v(&(exchange l))) #()))
    (PureExec.one_step (hp := HeapLang.instPureExecBeta) trivial) fun G _ hself => ?_
  iintro #H
  hl_bind
  imod (taskCell L full l).inv_acc G (sub_full L full hfull _) $$ H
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
  iapply L.claims.gwp_run_post (G := G) (c := unitCall L full v ()) CallSpec.le_union_left
    (NSet.Subset.refl _) rfl
  iapply Hv $$ %()

theorem exchange_run (l : Loc) :
    (taskCell L full l).handle NSet.univ ⊢
      L.wp ∅ full hl(v(&(exchange l)) #()) (fun _ => iprop(True)) :=
  (exchange_known L full hfull l).trans (Encoded.execute _ _ _)

omit hfull in
/-- `λ _, #()` is a known task: the postcondition of the claim reads as its meaning at the global
knowledge (`Encoded.read`). -/
theorem skip_known : ⊢ L.known ∅ (unitCall L full skipV ()) :=
  L.claims.known_intro_pure_step (S := L.domain) (c := unitCall L full skipV ())
    (e' := hl(#())) (PureExec.one_step (hp := HeapLang.instPureExecBeta) trivial)
    fun G _ => by
      have hpost : (fun _ : Val => L.eval G (Encoded.fact (L := L) True).form) =
          fun _ => iprop(True) :=
        funext fun _ => (Encoded.fact True).read G
      change ⊢ pwp L.domain (L.claims.dec G) (L.claims.iface ∅ G) ⊥ (L.mask full) hl(#())
        (fun _ => L.eval G (Encoded.fact (L := L) True).form)
      rw [hpost]
      exact true_intro.trans (gwp_value (v := hl_val(#())) (Φ := fun _ => iprop(True)))

theorem run_cell (l : Loc) :
    (taskCell L full l).handle NSet.univ ⊢
      L.wp ∅ full hl((!#l) #()) (fun _ => iprop(True)) := by
  iintro #H
  hl_bind
  imod (taskCell L full l).inv_acc (L.known ∅) (sub_full L full hfull _) $$ H
    with ⟨⟨%v, Hl, #Hv⟩, Hclose⟩
  iapply gwp_load $$ Hl
  iintro Hl
  imod Hclose $$ [Hl]
  · iexists v
    isplitl [Hl]
    · iexact Hl
    · iexact Hv
  imodintro
  have call : L.known ∅ (unitCall L full v ()) ⊢
      L.wp ∅ full hl(v(&v) #()) (fun _ => iprop(True)) :=
    Encoded.execute _ _ _
  iapply call
  iapply Hv $$ %()

include T in
theorem demo_closed : ⊢ L.wp ∅ full demo (fun _ => iprop(True)) := by
  unfold demo
  hl_bind
  iapply gwp_alloc
  iintro %l Hl
  hl_pure
  hl_pure
  imod (taskCell L full l).inv_alloc (L.known ∅) NSet.infinite_univ $$ [Hl] with #H
  · iexists skipV
    isplitl [Hl]
    · iexact Hl
    · imodintro
      iintro %a
      iapply skip_known L full
  iapply pwp_seq
  hl_pure
  rw [show hl_val(rec self _ := xchg(#l, self) #()) = exchange l from rfl]
  iapply gwp_wand
  isplitl []
  · iapply exchange_run L full hfull l
    iexact H
  iintro %v -
  iapply run_cell L full hfull l
  iexact H

end Level

/-- The program is safe from the empty heap at every level of the rank `0` of a HeapLang world at
the ordinals whose signature has the connectives, with a code `full` of the mask of its domain
(`demo_closed`, `pwp_adequacy_heap`). -/
theorem exchange_safe {S : Signature.{1}} {T : TyOps.{0}} {Mask : Type 1} {B : Type} [UCMRA B]
    {GF : Type 1 → Type 1} [∀ X, UCMRA (GF X)] [InvIn GF (Form Mask Exp Val S)]
    (L : Level Mask Exp Val S (HeapBase B) GF (0 : Ordinal.{0}))
    [Connectives L (Ty.El (T := T))] (full : Mask) (hfull : L.mask full = L.domain) :
    Safe := fun es σ hsteps => by
  have h := demo_closed L full hfull
  rw [Level.wp_eq, hfull] at h
  exact (pwp_adequacy_heap (S := L.domain) (d := L.claims.dec (L.known ∅)) (φ := fun _ => True) h
    es σ hsteps).1

end Formula.Client
end NoStepIndex

end

end

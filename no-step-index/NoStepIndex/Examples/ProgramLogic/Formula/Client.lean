import NoStepIndex.ProgramLogic.Formula.Invariants
import NoStepIndex.ProgramLogic.Formula.Binders
import NoStepIndex.Examples.ProgramLogic.Foundations.Callback
import NoStepIndex.HeapLang.Adequacy

/-! # The callback that stores itself, proved once at an abstract signature

The callback that stores itself in a cell and runs the previous occupant (`exchange`,
`Examples/ProgramLogic/Foundations/Callback.lean`), on the codes of the formula language
(`ProgramLogic/Formula/`, `docs/two-foundations.md` §5), proved once for every signature. It is
the callback of `Callback.lean` proved again on codes: there the proof is against a layout that
each foundation realizes, here the contract of the cell is a code, read by every level whose
signature has the connectives, so that the proof is linked by instantiation.

The proof is at every level `L` of the rank `0` of a HeapLang world at the ordinal ranks, over any
signature `S` in which the connectives over the binder codes `Ty T` are installed
(`Connectives L Ty.El`), for any type constructors `T` (`ProgramLogic/Formula/Binders.lean`), any
base with a heap (for the closed theorem, the heap next to any other component) and any ghost
state with invariants whose names are the formulas. It never unfolds the table of the level: the
codes read as their meanings by the local reduction law (`Level.reduce`, through the constructors
of codes), and the user of a code works with its meaning. The handle of the cell is a proposition
next to the formulas (`Encoded.handle`), so the fragment of the handles need not be installed.
The level has a code `full` of the mask of its domain (`L.mask full = L.domain`).

**The contracts.** The claim of a task `unitCall L full f` is about the call `f #()` at the mask
`full`, with the postcondition `True`, a code of a fact (`Encoded.fact`). The code of a cell of
tasks `taskCell L full l` holds a value `f`, a native points-to (`pt`), next to the persistent
claim of a task about `f`; its meaning is stated (`Encoded.stated`), so that the proof mode sees
it where the cell is opened. The invariant of a cell is the handle of its code in the namespace of
all the local names.

**The proofs.** `exchange l` is a known task from the handle of its cell, by coinduction for one
claim (`exchange_known`); it runs (`exchange_run`); the occupant of the cell runs (`run_cell`);
and the program `demo`, which allocates a cell, exchanges once and runs the occupant, is a
weakest precondition at what is known (`demo_closed`). The postcondition of a claim of a global
knowledge is read by its code (`Encoded.read`, in `skip_known`).

**The closed theorem.** `Safe` says that, from the empty heap, no thread of a reachable
configuration of `demo` is stuck: it mentions no syntax, knowledge or world. It holds at every
such level (`exchange_safe`), so at the world of the examples (`Formula.Factorial.exchange_safe`,
`Examples/ProgramLogic/Formula/Factorial.lean`) and at a second assembly with a fragment and a
type constructor of a third party (`Formula.Link.safety`, `Examples/ProgramLogic/Formula/Link.lean`).

| Statement | Here |
|---|---|
| the program is safe from the empty heap | `Safe` |
| the code of a points-to | `pt` |
| the claim of a task, the code of a cell of tasks | `unitCall`, `taskCell` |
| a namespace of the rank `0` is in the mask `full` | `sub_full` |
| `exchange l` is a known task, from the handle of its cell | `exchange_known` |
| the same, as a weakest precondition at what is known | `exchange_run` |
| `λ _, #()` is a known task | `skip_known` |
| run the occupant of the cell | `run_cell` |
| allocate a cell, exchange once, run the occupant | `demo_closed` |
| the program is safe, at every level of every signature with the connectives | `exchange_safe` | -/

noncomputable section

namespace NoStepIndex
namespace Formula.Client
open Iris Iris.BI Iris.ProofMode ORA
open Iris.ProgramLogic Iris.ProgramLogic.Language Language.Notation PrimStep
open Iris.HeapLang (Loc Exp Val State)
open HeapLangNotation
open Ordinals
open Foundations.Callback (exchange skipV demo)

/-- **The program is safe** from the empty heap: no thread of a reachable configuration of `demo`
is stuck. -/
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

/-- **The code of a points-to** `x ↦ v`: a native leaf. -/
def pt (x : Loc) (v : Val) : Encoded L :=
  Encoded.native iprop(x ↦ v) (fits_pointsTo 0 x (some v))

/-- **The claim of a task**: the call `f #()` at the mask `full`, with the postcondition
`True`. -/
abbrev unitCall (f : Val) (_ : Unit) : Cl :=
  Encoded.claim (L := L) full hl(v(&f) #()) (fun _ => Encoded.fact True)

/-- **The code of a cell of tasks**: the cell `l` holds a value `f` with the persistent claim of a
task about it. The meaning is stated. -/
abbrev taskCell (l : Loc) : Encoded L :=
  (Encoded.existsData fun f : Val =>
    (pt L l f).sep
      (Encoded.forallData fun a : Unit => Encoded.call (unitCall L full f a)).box).stated
    fun G => iprop(∃ f : Val, l ↦ f ∗ □ (∀ a : Unit, G (unitCall L full f a)))

variable (hfull : L.mask full = L.domain)
include hfull

omit [HeapIn Loc (Option Val) B] [InvIn GF (Form Mask Exp Val S)] in
/-- A namespace of the rank `0` is in the mask `full`. -/
theorem sub_full (N : Name → Prop) : NSet.Subset (nspace 0 N) (L.mask full) :=
  hfull ▸ nspace_subset_below (Rank.lt_succ 0)

/-- **`exchange l` is a known task**, from the handle of its cell, by coinduction for one claim:
open the cell at the global knowledge, exchange, close it with the claim being proved, and run
the previous occupant through the licence. -/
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

/-- `exchange l` runs, as a weakest precondition at what is known. -/
theorem exchange_run (l : Loc) :
    (taskCell L full l).handle NSet.univ ⊢
      L.wp ∅ full hl(v(&(exchange l)) #()) (fun _ => iprop(True)) :=
  (exchange_known L full hfull l).trans (Encoded.execute _ _ _)

omit hfull in
/-- `λ _, #()` is a known task: after the β-step it returns `#()`, and the postcondition of the
claim reads as its meaning at the global knowledge (`Encoded.read`). -/
theorem skip_known : ⊢ L.known ∅ (unitCall L full skipV ()) :=
  L.claims.known_intro_pure_step (S := L.domain) (c := unitCall L full skipV ())
    (e' := hl(#())) (PureExec.one_step (hp := HeapLang.instPureExecBeta) trivial)
    fun G _ => by
      have hpost : (fun _ : Val => L.eval G (Encoded.fact (L := L) True).form) =
          fun _ => iprop(True) :=
        funext fun _ => (Encoded.fact True).read G
      show ⊢ pwp L.domain (L.claims.dec G) (L.claims.iface ∅ G) ⊥ (L.mask full) hl(#())
        (fun _ => L.eval G (Encoded.fact (L := L) True).form)
      rw [hpost]
      exact true_intro.trans (gwp_value (v := hl_val(#())) (Φ := fun _ => iprop(True)))

/-- **Run the occupant of the cell of tasks**, as a weakest precondition at what is known. -/
theorem run_cell (l : Loc) :
    (taskCell L full l).handle NSet.univ ⊢
      L.wp ∅ full hl((!#l) #()) (fun _ => iprop(True)) := by
  show _ ⊢ pwp L.domain (L.claims.dec (L.known ∅)) ∅ ⊥ (L.mask full) _ _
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
/-- **Allocate a cell, exchange once, run the occupant**, as a weakest precondition at what is
known. -/
theorem demo_closed : ⊢ L.wp ∅ full demo (fun _ => iprop(True)) := by
  show ⊢ pwp L.domain (L.claims.dec (L.known ∅)) ∅ ⊥ (L.mask full) demo _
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

/-- **The program is safe** from the empty heap, at every level `L` of the rank `0` of a HeapLang
world at the ordinal ranks, over every signature in which the connectives over the binder codes
`Ty T` are installed, with a code `full` of the mask of its domain: `demo_closed` and the
adequacy of HeapLang (`pwp_adequacy_heap`). -/
theorem exchange_safe {S : Signature.{1}} {T : TyOps.{0}} {Mask : Type 1} {B : Type} [UCMRA B]
    {GF : Type 1 → Type 1} [∀ X, UCMRA (GF X)] [InvIn GF (Form Mask Exp Val S)]
    (L : Level Mask Exp Val S (HeapCam Loc (Option Val) × B) GF (0 : Ordinal.{0}))
    [Connectives L (Ty.El (T := T))] (full : Mask) (hfull : L.mask full = L.domain) :
    Safe := fun es σ hsteps => by
  have h := demo_closed L full hfull
  change ⊢ pwp L.domain (L.claims.dec (L.known ∅)) ∅ ⊥ (L.mask full) demo _ at h
  rw [hfull] at h
  exact (pwp_adequacy_heap (S := L.domain) (d := L.claims.dec (L.known ∅)) (φ := fun _ => True) h
    es σ hsteps).1

end Formula.Client
end NoStepIndex

end

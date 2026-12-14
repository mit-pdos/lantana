import NoStepIndex.Examples.ProgramLogic.Formula.PlainNotKnown

/-! # The plain weakest precondition at what is known is not a known claim: an application

The second witness of `Examples/ProgramLogic/Formula/PlainNotKnown.lean`, at an application of
a value (`docs/two-foundations.md` §5, "The limits"). The witness there is a load, which is stuck
on the empty heap; an application `(λ _, #()) #()` takes a pure step on every heap, so a first
step cannot be refused. The postcondition is what refuses it here: the claim of the call
(`callClaim x`) is about `(λ _, #()) #()` at the full mask, with the native postcondition
`x ↦ #0`. A known claim of it is the cell (`callClaim_known`).

* **The ticket.** The invariant of the code `ticket x y` holds the claim of the cell `x`
  (`PlainNotKnown.cellClaim x`) at the knowledge, or the cell `y`. Its handle next to the cell
  `y` (`voucher x y`) is allocated at what is known from the two cells (`voucher_alloc`), and it
  gives the cell `x` once at what is known (`voucher_cash`): in the invariant, the second branch
  would be a second `y ↦ #0`, so it holds the known claim of the cell `x`, which runs to the
  cell; the invariant is closed with `y ↦ #0`. So the voucher gives the plain weakest
  precondition of the call (`plain_of_voucher`).
* **At the top knowledge** the invariant is free, by its first branch (`ticket_alloc_top`). A
  known claim of the call is valid at `top` (`PlainNotKnown.global_top`): after the pure step,
  the value has the postcondition, so the claim pays the cell `x` at `top` (`known_pays_top`).
  From a heap with the cell `y` alone, the invariant at `top` and `y ↦ #0` would give the cell
  `x`, which is not in the heap. So the voucher does not give the known claim
  (`not_known_of_voucher`, for `x ≠ y`), and the plain weakest precondition at what is known does
  not give it either (`not_known_of_plain_call`).

As in the first witness, the global knowledge that separates the two is `top`, and the fact is
the one of `docs/two-foundations.md`: what is known is below its validity, and a fixed point only
in the regimes (`Examples/Model/Foundations/TwoClaims.lean` at the level of lattices).

**What stays open.** The load has the postcondition `True` and is not a value; this application
is a value applied to a value and has a native postcondition. Whether the plain weakest
precondition at what is known gives a known claim for every application of a value with the
postcondition `True` is not settled by either witness.

In the table, "the plain one" is the plain weakest precondition.

| Statement | Here |
|---|---|
| the claim of the call, known from the cell | `callClaim`, `callClaim_post`, `callClaim_known` |
| the ticket and the voucher | `ticket`, `voucher` |
| at what is known: allocate the voucher, cash it | `voucher_alloc`, `voucher_cash` |
| at what is known, the voucher gives the plain one of the call | `plain_of_voucher` |
| at `top`: the ticket is free, a known claim pays the cell | `ticket_alloc_top`, `known_pays_top` |
| the voucher does not give the known claim of the call | `not_known_of_voucher` |
| **the plain one at what is known does not give the known claim** | `not_known_of_plain_call` |
| the known claim of the call is inhabited | `known_call_inhabited` | -/

noncomputable section

namespace NoStepIndex
namespace Formula.PlainNotKnownCall
open Formula.World Formula.PlainNotKnown
open Iris Iris.BI Iris.ProofMode ORA Registry
open Iris.ProgramLogic Iris.ProgramLogic.Language Language.Notation PrimStep
open Iris.HeapLang (Loc Exp Val State)
open ToVal (ofVal)
open HeapLangNotation
open Ordinals

/-- **The claim of the call**: `(λ _, #()) #()`, at the full mask, with the native postcondition
`x ↦ #0`. -/
abbrev callClaim (x : Loc) : C :=
  Encoded.claim (L := level) full hl(v(λ _, #()) #()) fun _ => pt x hl_val(#0)

/-- **The ticket**: the claim of the cell `x` at the knowledge, or the cell `y`. The meaning is
stated. -/
abbrev ticket (x y : Loc) : Encoded level :=
  ((Encoded.call (cellClaim x)).disj (pt y hl_val(#0))).stated
    fun G => iprop(G (cellClaim x) ∨ y ↦ hl_val(#0))

/-- **The voucher**: the handle of the invariant of the ticket, next to the cell `y`. -/
abbrev voucher (x y : Loc) : Logic := iprop((ticket x y).handle NSet.univ ∗ y ↦ hl_val(#0))

variable (x y : Loc)

/-- The postcondition of the claim of the call is the cell, at every knowledge. -/
theorem callClaim_post (G : Know) (v : Val) :
    claims.post G (callClaim x) v = iprop(x ↦ hl_val(#0)) :=
  cellClaim_post x G v

/-- The pure step of the call. -/
theorem call_step : hl(v(λ _, #()) #()) -ᵖ-> hl(#()) :=
  PureExec.one_step (hp := HeapLang.instPureExecBeta) trivial

/-- **The cell gives the known claim of the call**: after the pure step, the value has the
cell (`Claims.known_of_plain`). -/
theorem callClaim_known : x ↦ hl_val(#0) ⊢ World.known (callClaim x) := by
  refine claims.known_of_plain fun G _ => ?_
  change x ↦ hl_val(#0) ⊢ pwp domain (claims.dec G) ∅ ⊥ domain
    hl(v(λ _, #()) #()) (claims.post G (callClaim x))
  refine Entails.trans ?_ (gwp_pure_step (call_step))
  refine Entails.trans ?_ (gwp_value (v := hl_val(#())))
  rw [callClaim_post]

/-- **Allocate the voucher at what is known**, from the two cells. -/
theorem voucher_alloc :
    x ↦ hl_val(#0) ∗ y ↦ hl_val(#0) ⊢
      fupd domain (claims.dec World.known) domain domain (voucher x y) := by
  iintro ⟨Hx, Hy⟩
  imod (ticket x y).inv_alloc level.global_known NSet.infinite_univ $$ [Hx] with #H
  · ileft
    iapply cellClaim_known x
    iexact Hx
  imodintro
  isplitr
  · iexact H
  · iexact Hy

/-- **Cash the voucher at what is known**: the invariant holds the known claim of the cell `x`
(its second branch would be a second cell `y`), which runs to the cell; close it with the cell
`y`. -/
theorem voucher_cash :
    voucher x y ⊢ fupd domain (claims.dec World.known) domain domain iprop(x ↦ hl_val(#0)) := by
  iintro ⟨#H, Hy⟩
  imod (ticket x y).inv_acc level.global_known (sub _) $$ H with ⟨(HC | Hy'), Hclose⟩
  · imod cellClaim_run x $$ HC with Hx
    imod Hclose $$ [Hy]
    · iright
      iexact Hy
    imodintro
    iexact Hx
  · ihave %hne := HeapG.pointsTo_ne $$ [Hy Hy']
    · isplitl [Hy]
      · iexact Hy
      · iexact Hy'
    exact (hne rfl).elim

/-- **At what is known the voucher gives the plain weakest precondition of the call**: cash it,
and the cell gives the known claim of the call, which runs. -/
theorem plain_of_voucher : voucher x y ⊢ plain (callClaim x) :=
  (voucher_cash x y).trans ((fupd_mono ((callClaim_known x).trans (level.run _))).trans fupd_gwp)

/-- **At the top knowledge the ticket is free**, by its first branch. -/
theorem ticket_alloc_top :
    ⊢ fupd domain (claims.dec top) domain domain ((ticket x y).handle NSet.univ) := by
  refine Entails.trans ?_ ((ticket x y).inv_alloc global_top NSet.infinite_univ)
  iintro -
  ileft
  itrivial

/-- The first move of the call at `top`, with the postcondition `P`. -/
abbrev firstMove (P : Logic) : Logic :=
  wpPre domain (claims.dec top)
    (fun a => pwp domain (claims.dec top) (claims.iface ∅ top) ⊥ a.1 a.2.1 a.2.2)
    (domain, hl(v(λ _, #()) #()), fun _ => P)

/-- **At `top`, a known claim of the call pays the cell `x`**: it is valid at `top`, and after the
pure step the value has the postcondition. -/
theorem known_pays_top : World.known (callClaim x) ⊢
    ∀ σ : State, stateInterp σ -∗ fupd domain (claims.dec top) domain domain
      iprop(stateInterp σ ∗ x ↦ hl_val(#0)) := by
  have hp : claims.post top (callClaim x) = fun _ => iprop(x ↦ hl_val(#0)) :=
    funext (callClaim_post x top)
  have hv : World.known (callClaim x) ⊢ firstMove iprop(x ↦ hl_val(#0)) := by
    refine (Claims.Global.known_valid (A := claims) global_top (callClaim x)).trans ?_
    unfold Claims.valid
    rw [hp]
    exact fupd_wpPre
  refine hv.trans ?_
  iintro H %σ HSI
  imod wpPre_pure_step_elim (call_step) $$ H HSI with ⟨HSI, H⟩
  imod pwp_value_inv (v := hl_val(#())) $$ H with Hx
  imodintro
  isplitl [HSI]
  · iexact HSI
  · iexact Hx

/-- **The voucher does not give the known claim of the call**, for two different cells: at `top`,
from a heap with the cell `y` alone, the ticket is free and the known claim would pay the
missing cell `x`. -/
theorem not_known_of_voucher (hne : x ≠ y) : ¬(voucher x y ⊢ World.known (callClaim x)) := by
  intro h
  obtain ⟨b, hb, hb'⟩ := exists_heap_init_one (I := Ordinal.{0}) (GF := GF) (G := Unit)
    (heapOf_cellState_self y hl_val(#0))
  have hlk :
      stateInterp (cellState y hl_val(#0)) ∗ x ↦ hl_val(#0) ⊢ (iprop(⌜False⌝) : Logic) := by
    refine HeapG.pointsTo_lookup.trans (pure_mono fun heq => ?_)
    unfold cellState at heq
    rw [heapOf_initHeap_one] at heq
    simp only [Heap.set, hne, ite_false] at heq
    cases heq
  refine fupd_soundness_mask (S := domain) (E := domain) (d := claims.dec top)
    (φ := False) hb (hb'.trans ?_)
  iintro ⟨HSI, Hy⟩
  imod ticket_alloc_top x y with #H
  ihave Hcall := h $$ [Hy]
  · isplitr
    · iexact H
    · iexact Hy
  imod known_pays_top x $$ Hcall HSI with H
  imodintro
  iapply hlk
  iexact H

/-- **The plain weakest precondition at what is known does not give the known claim** of the
call, an application of a value with a native postcondition. -/
theorem not_known_of_plain_call : ¬(plain (callClaim x) ⊢ World.known (callClaim x)) := fun h =>
  not_known_of_voucher x ⟨x.n + 1⟩ (fun e => by have hn := congrArg Loc.n e; simp at hn; omega)
    ((plain_of_voucher x ⟨x.n + 1⟩).trans h)

/-- **The known claim of the call is inhabited**: a valid initial resource owns a heap with the
cell `x` and the known claim. -/
theorem known_call_inhabited : ∃ b : Base, ✓ b ∧
    ((ownBase b : Logic) ⊢ stateInterp (cellState x hl_val(#0)) ∗ World.known (callClaim x)) := by
  obtain ⟨b, hb, h⟩ := exists_heap_init_one (I := Ordinal.{0}) (GF := GF) (G := Unit)
    (heapOf_cellState_self x hl_val(#0))
  exact ⟨b, hb, h.trans (sep_mono_right (callClaim_known x))⟩

end Formula.PlainNotKnownCall
end NoStepIndex

end

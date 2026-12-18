module

public import NoStepIndex.Examples.ProgramLogic.QueueLibrary.Lock

/-! # The queue on a lock, over any element predicate

The programs `put` and `take` of `Examples/ProgramLogic/QueueLibrary/Programs.lean` never
look at an element, so they are proved once, for an arbitrary element predicate `T`, from an
accessor of the lock of `Examples/ProgramLogic/QueueLibrary/Lock.lean` whose resource is the
content of the queue:

    content T c   :=  ∃ ts, c ↦ listVal ts ∗ [∗list] t ∈ ts, T t

`gwp_put` and `gwp_take` hold under the bound of the accessor, against every call specification,
at every mask that contains the namespace of the lock, and at all hypotheses. Safety only (partial
`pwp`). -/

@[expose] public noncomputable section

namespace NoStepIndex
namespace QueueLibrary.LockedQueue
open Iris Iris.BI
open Iris.HeapLang (Loc Exp Val)
open HeapLangNotation
open QueueLibrary.Programs (put take listVal listVal_nil listVal_cons)
open QueueLibrary.Lock (gwp_acquire gwp_release)
open Ordinals (Ordinal)

variable {B : Type} [UCMRA B] [HeapIn Loc (Option Val) B]
  {GF : Type 1 → Type 1} [∀ X, UCMRA (GF X)] {U : Type 1 → Type 1} [InvIn GF U]

/-! ## The content -/

/-- The content of a queue whose elements satisfy `T`, while its lock is free: the resource of the
queue's lock. -/
abbrev content (T : Val → iProp B GF) (c : Loc) : iProp B GF :=
  iprop(∃ ts : List Val, c ↦ listVal ts ∗ [∗list] t ∈ ts, T t)

/-- The postcondition of `take`: the queue was empty, or an element `t` comes out with `T t`. -/
abbrev takePost (T : Val → iProp B GF) (v : Val) : iProp B GF :=
  iprop(⌜v = hl_val(injl(#()))⌝ ∨ ∃ t : Val, ⌜v = hl_val(injr(&t))⌝ ∗ T t)

/-! ## The operations, from an accessor of the lock -/

section Ops

variable {β : Bound Ordinal.{0}} {E N : NSet Name} {d : Label Ordinal.{0} B GF U → iProp B GF}
  {J : CallSpec B GF Exp Val} {R : iProp B GF} [Persistent R]
  {T : Val → iProp B GF} {l c : Loc} {r g : Conf B GF Exp Val → iProp B GF}
  {Φ : Val → iProp B GF}

/-- `put` from an accessor of the lock: acquire, push the element `t` with `T t` onto the list in
the cell, release. -/
theorem gwp_put (h : Lock.Access β d N l (content T c) R) (hNE : N ⊆ E) {t : Val} :
    iprop(R ∗ T t ∗ Φ hl_val(#())) ⊢
      gwp β d J r g E hl(v(&put) v(&hl_val((#l, #c))) v(&t)) Φ := by
  iintro ⟨#HR, Ht, HΦ⟩
  hl_rec
  hl_pures
  iapply gwp_seq
  iapply gwp_acquire h hNE
  iframe HR
  iintro ⟨%ts, Hc, Hts⟩
  hl_pures
  hl_bind
  iapply gwp_load $$ Hc
  iintro Hc
  hl_pures
  hl_bind
  iapply gwp_store $$ Hc
  iintro Hc
  hl_pures
  iapply gwp_release h hNE
  iframe HR HΦ
  iexists t :: ts
  rw [listVal_cons]
  iframe Hc Ht Hts

/-- `take` from an accessor of the lock: acquire, pop the first element with its `T` if there is
one, release. -/
theorem gwp_take (h : Lock.Access β d N l (content T c) R) (hNE : N ⊆ E) :
    iprop(R ∗ ∀ v, takePost T v -∗ Φ v) ⊢
      gwp β d J r g E hl(v(&take) v(&hl_val((#l, #c)))) Φ := by
  iintro ⟨#HR, HΦ⟩
  hl_rec
  hl_pures
  iapply gwp_seq
  iapply gwp_acquire h hNE
  iframe HR
  iintro ⟨%ts, Hc, Hts⟩
  hl_pures
  hl_bind
  iapply gwp_load $$ Hc
  iintro Hc
  rcases ts with _ | ⟨t, ts⟩
  · rw [listVal_nil]
    hl_pures
    iapply gwp_seq
    iapply gwp_release h hNE
    iframe HR
    isplitl [Hc Hts]
    · iexists []
      rw [listVal_nil]
      iframe Hc Hts
    hl_pures
    hl_value
    iapply HΦ
    ileft
    ipureintro; rfl
  · rw [listVal_cons]
    icases Hts with ⟨Ht, Hts⟩
    hl_pures
    hl_bind
    iapply gwp_store $$ Hc
    iintro Hc
    hl_pures
    iapply gwp_seq
    iapply gwp_release h hNE
    iframe HR
    isplitl [Hc Hts]
    · iexists ts
      iframe Hc Hts
    hl_pures
    hl_value
    iapply HΦ
    iright
    iexists t
    iframe Ht
    ipureintro; rfl

end Ops

end QueueLibrary.LockedQueue
end NoStepIndex

end

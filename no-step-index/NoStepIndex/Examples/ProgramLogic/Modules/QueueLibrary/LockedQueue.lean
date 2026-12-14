import NoStepIndex.Examples.ProgramLogic.Modules.QueueLibrary.Lock

/-! # The queue on a lock, over any element predicate

The programs `put` and `take` of `Examples/ProgramLogic/Modules/QueueLibrary/Code.lean` (`putV`,
`takeV`, on a queue `q = (lock, cell)` whose cell holds a functional list) never look at an
element, so they are proved once, for an arbitrary element predicate `T : Val → QProp I B GF`.
The content of the queue, while its lock is free, is the resource of the lock of
`Examples/ProgramLogic/Modules/QueueLibrary/Lock.lean`:

    content T c   :=  ∃ ts, c ↦ listVal ts ∗ [∗list] t ∈ ts, T t

From an accessor of that lock (`Lock.Access`), `gwp_put` (acquire, push the element, release) and
`gwp_take` (acquire, pop the first element if there is one, release; the postcondition
`takePost T`) hold over its domain and at its decoder, against every interface, at every mask
that contains its names, and at all hypotheses. -/

noncomputable section

namespace NoStepIndex
namespace QueueLibrary.LockedQueue
open Iris Iris.BI Iris.ProofMode ORA
open Iris.ProgramLogic Iris.ProgramLogic.Language Language.Notation PrimStep
open Iris.HeapLang (Loc Exp Val State BaseLit)
open ToVal (ofVal)
open HeapLangNotation
open QueueLibrary.Code (QProp Cfg QIface putV takeV listVal listVal_nil listVal_cons)
open QueueLibrary.Lock (gwp_acquire gwp_release)

universe u

variable {I : Type u} [Rank I] {B : Type} [UCMRA B] [HeapIn Loc (Option Val) B]
  {GF : Type u → Type u} [∀ X, UCMRA (GF X)] {U : Type u → Type u} [InvIn GF U]

/-! ## The content -/

/-- The content of a queue whose elements satisfy `T`, while its lock is free: the cell `c` holds
the list value of a list of elements, each with `T`. It is the resource of the queue's lock. -/
abbrev content (T : Val → QProp I B GF) (c : Loc) : QProp I B GF :=
  iprop(∃ ts : List Val, c ↦ listVal ts ∗ [∗list] t ∈ ts, T t)

/-- The postcondition of `take`: the queue was empty, or an element `t` comes out with `T t`. -/
abbrev takePost (T : Val → QProp I B GF) (v : Val) : QProp I B GF :=
  iprop(⌜v = hl_val(injl(#()))⌝ ∨ ∃ t : Val, ⌜v = hl_val(injr(&t))⌝ ∗ T t)

/-! ## The operations, from an accessor of the lock -/

section Ops

variable {S E M : NSet (IName I)} {d : Label I B GF U → QProp I B GF} {J : QIface I B GF}
  {R : QProp I B GF} [Persistent R] {T : Val → QProp I B GF} {l c : Loc}
  {X Y : Cfg I B GF → QProp I B GF} {Φ : Val → QProp I B GF}

/-- **`put`** from an accessor of the lock `#l`, over its domain and at its decoder, against
every interface, at every mask that contains its names `M` and at all hypotheses: from the lock's
handle `R`, acquire (`Lock.gwp_acquire`), push the element `t` with `T t` onto the list in the
cell, release (`Lock.gwp_release`). -/
theorem gwp_put (hL : Lock.Access S d M l (content T c) R) (hE : NSet.Subset M E) {t : Val} :
    iprop(R ∗ T t ∗ Φ hl_val(#())) ⊢
      gwp S d J X Y E hl(v(&putV) v(&hl_val((#l, #c))) v(&t)) Φ := by
  iintro ⟨#HR, Ht, HΦ⟩
  hl_rec
  hl_pures
  iapply gwp_seq
  iapply gwp_acquire hL hE
  isplitl []
  · iexact HR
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
  iapply gwp_release hL hE
  isplitl []
  · iexact HR
  isplitr [HΦ]
  · iexists t :: ts
    isplitl [Hc]
    · rw [listVal_cons]
      iexact Hc
    isplitl [Ht]
    · iexact Ht
    · iexact Hts
  · iexact HΦ

/-- **`take`** from an accessor of the lock `#l`, over its domain and at its decoder, against
every interface, at every mask that contains its names `M` and at all hypotheses: from the lock's
handle `R`, acquire, pop the first element with its `T` if there is one, release; the
continuation receives `takePost T`. -/
theorem gwp_take (hL : Lock.Access S d M l (content T c) R) (hE : NSet.Subset M E) :
    iprop(R ∗ ∀ v, takePost T v -∗ Φ v) ⊢
      gwp S d J X Y E hl(v(&takeV) v(&hl_val((#l, #c)))) Φ := by
  iintro ⟨#HR, HΦ⟩
  hl_rec
  hl_pures
  iapply gwp_seq
  iapply gwp_acquire hL hE
  isplitl []
  · iexact HR
  iintro ⟨%ts, Hc, Hts⟩
  hl_pures
  hl_bind
  iapply gwp_load $$ Hc
  iintro Hc
  rcases ts with _ | ⟨t, ts⟩
  · rw [listVal_nil]
    hl_pures
    iapply gwp_seq
    iapply gwp_release hL hE
    isplitl []
    · iexact HR
    isplitl [Hc Hts]
    · iexists []
      isplitl [Hc]
      · rw [listVal_nil]
        iexact Hc
      · iexact Hts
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
    iapply gwp_release hL hE
    isplitl []
    · iexact HR
    isplitl [Hc Hts]
    · iexists ts
      isplitl [Hc]
      · iexact Hc
      · iexact Hts
    hl_pures
    hl_value
    iapply HΦ
    iright
    iexists t
    isplitr
    · ipureintro; rfl
    · iexact Ht

end Ops

end QueueLibrary.LockedQueue
end NoStepIndex

end

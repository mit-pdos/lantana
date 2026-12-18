module

public import NoStepIndex.Examples.ProgramLogic.QueueLibrary.Lock

/-! # The queue on a lock, over any element predicate

The programs `put` and `take` of `Examples/ProgramLogic/QueueLibrary/Programs.lean` never
look at an element, so they are proved once, for an arbitrary element predicate `T`, from an
accessor of the lock of `Examples/ProgramLogic/QueueLibrary/Lock.lean` whose resource is the
content of the queue:

    content T c   :=  ∃ ts, c ↦ listVal ts ∗ [∗list] t ∈ ts, T t

`gwp_put` and `gwp_take` hold against every call specification, at every mask that contains the
names of the lock, and at all hypotheses. Safety only (partial `pwp`). -/

@[expose] public noncomputable section

namespace NoStepIndex
namespace QueueLibrary.LockedQueue
open Iris Iris.BI Iris.ProofMode ORA
open Iris.ProgramLogic Iris.ProgramLogic.Language Language.Notation PrimStep
open Iris.HeapLang (Loc Exp Val State BaseLit)
open ToVal (ofVal)
open HeapLangNotation
open QueueLibrary.Programs (put take listVal listVal_nil listVal_cons)
open QueueLibrary.Lock (gwp_acquire gwp_release)

universe u

variable {I : Type u} [Rank I] {B : Type} [UCMRA B] [HeapIn Loc (Option Val) B]
  {GF : Type u → Type u} [∀ X, UCMRA (GF X)] {U : Type u → Type u} [InvIn GF U]

/-! ## The content -/

/-- The content of a queue whose elements satisfy `T`, while its lock is free: the resource of the
queue's lock. -/
abbrev content (T : Val → IProp I B GF) (c : Loc) : IProp I B GF :=
  iprop(∃ ts : List Val, c ↦ listVal ts ∗ [∗list] t ∈ ts, T t)

/-- The postcondition of `take`: the queue was empty, or an element `t` comes out with `T t`. -/
abbrev takePost (T : Val → IProp I B GF) (v : Val) : IProp I B GF :=
  iprop(⌜v = hl_val(injl(#()))⌝ ∨ ∃ t : Val, ⌜v = hl_val(injr(&t))⌝ ∗ T t)

/-! ## The operations, from an accessor of the lock -/

section Ops

variable {S E E' : NSet (IName I)} {d : Label I B GF U → IProp I B GF}
  {J : CallSpec (IProp I B GF) (IName I) Exp Val} {R : IProp I B GF} [Persistent R]
  {T : Val → IProp I B GF} {l c : Loc} {r g : Conf (IProp I B GF) (IName I) Exp Val → IProp I B GF}
  {Φ : Val → IProp I B GF}

/-- `put` from an accessor of the lock: acquire, push the element `t` with `T t` onto the list in
the cell, release. -/
theorem gwp_put (h : Lock.Access S d E' l (content T c) R) (hE : NSet.Subset E' E) {t : Val} :
    iprop(R ∗ T t ∗ Φ hl_val(#())) ⊢
      gwp S d J r g E hl(v(&put) v(&hl_val((#l, #c))) v(&t)) Φ := by
  iintro ⟨#HR, Ht, HΦ⟩
  hl_rec
  hl_pures
  iapply gwp_seq
  iapply gwp_acquire h hE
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
  iapply gwp_release h hE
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

/-- `take` from an accessor of the lock: acquire, pop the first element with its `T` if there is
one, release. -/
theorem gwp_take (h : Lock.Access S d E' l (content T c) R) (hE : NSet.Subset E' E) :
    iprop(R ∗ ∀ v, takePost T v -∗ Φ v) ⊢
      gwp S d J r g E hl(v(&take) v(&hl_val((#l, #c)))) Φ := by
  iintro ⟨#HR, HΦ⟩
  hl_rec
  hl_pures
  iapply gwp_seq
  iapply gwp_acquire h hE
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
    iapply gwp_release h hE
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
    iapply gwp_release h hE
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

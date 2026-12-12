module

public import NoStepIndex.Examples.ProgramLogic.Kernel.Store

/-! # The switch as a routine

A second implementation of the switch of the context store of
`Examples/ProgramLogic/Kernel/Store.lean`. Instead of the atomic instruction `swtch`
(`mem[a0] := ra; ra := mem[t0]; pc := mem[t0]`), the switch is the routine

    asw:      store ra a0 0     ; mem[a0] := ra
    asw + 1:  load  ra t0 0     ; ra := mem[t0]
    asw + 2:  ret               ; pc := ra

(`routineCode asw`), with the same net effect. Its switch points are the entries of the routine
(`RoutineAt P`; a program that contains `routineCode asw` has one at `asw`,
`RoutineAt.of_contains`): the interface is `storeIface` at `Sw := RoutineAt P`, and every client
lemma of the store, which takes the switch points as a parameter (`Sched.lean`, `Coop.lean`,
...), holds for it as it is.

**Linking** (`routine_linked`): the switch is implemented over `cut b ∪ nspace b N` by the three
real steps of the routine, at the pair `(linked ∨ pwp, pwp)` of the machine rules (`pwp_hstep`):
the `store`, with the caller's own save cell; the `load`, with the store opened around it, where
the logical exchange of the records and tokens happens (`slots_exchange`); and the `ret`, after
which the target's continuation is resumed at the caller's mask and lands in the linked family
(`linked_intro`).

The exchange cannot happen before the `store`: the record of `old` says that its save cell holds
the return address, which is true only after the `store`. It cannot happen after the `load`,
which reads the target's save cell, held by the target's record in the store. So it is at the
`store`, after its write, or at the `load`, before its read. Here it is at the `load`, whose rule
`step_load_fupd_exists` chooses the content of the target's save cell once the store is open.

`store_wp_routine` is `store_wp` for the routine. As in `Store.lean`, everything is over any base
`B` with a heap of machine cells (`HeapIn MCell Nat B`) and any ghost state `GF` with invariants
over a signature `U`. -/

@[expose] public noncomputable section

noncomputable section

namespace NoStepIndex.Kernel
open Iris BI Iris.ProofMode Registry BigSepL
open Iris.ProgramLogic Iris.ProgramLogic.Language Language.Notation PrimStep

/-! ## The routine -/

/-- The switch routine at the address `asw`: save `ra` in `mem[a0]`, load `ra` from `mem[t0]`,
return to it. -/
def routineCode (asw : Nat) : List (Nat × Instr) :=
  [(asw, .store .ra .a0 0), (asw + 1, .load .ra .t0 0), (asw + 2, .ret)]

/-- `asw` is the entry of the switch routine in `P`: the instructions of `routineCode asw` are at
their addresses. These are the switch points of a program whose switch is the routine. -/
structure RoutineAt (P : Program) (asw : Nat) : Prop where
  /-- `store ra a0 0` at the entry. -/
  store : P.instr asw = some (.store .ra .a0 0)
  /-- `load ra t0 0` next. -/
  load : P.instr (asw + 1) = some (.load .ra .t0 0)
  /-- `ret` last. -/
  ret : P.instr (asw + 2) = some .ret

/-- A program that contains the routine at `asw` has the entry of the routine at `asw`. -/
theorem RoutineAt.of_contains {P : Program} {asw : Nat} (h : Contains P (routineCode asw)) :
    RoutineAt P asw :=
  ⟨h.get (by simp [routineCode]), h.get (by simp [routineCode]), h.get (by simp [routineCode])⟩

/-! ## Linking -/

variable {I : Type} [Rank I] {B : Type} [UCMRA B] [HeapIn MCell Nat B] {GF : Type → Type}
  [∀ X, UCMRA (GF X)] {U : Type → Type} [InvIn GF U] {b : I}
  {D : (r : I) → U (Carrier B GF r) → KProp I B GF} {P : Program} {cs : List Nat}
  {Pay : Nat → Nat → KProp I B GF} {N : Name → Prop}

/-- **The switch is implemented by the routine.** At the entry of the routine, its three steps at
the pair `(linked ∨ pwp, pwp)`: the `store` saves the return address in the caller's save cell;
the `load`, with the store opened around it, reads the target's save cell, and the records and
tokens are exchanged (`slots_exchange`: the target's record and `tokB new` come out for
`tokA new`, the caller's continuation, whose save cell holds its return address since the
`store`, goes in as the record of `old` with `tokB old` for `tokA old`); after the `ret` the
target's payload is built and its continuation, at `cut b`, is resumed at the caller's mask `E`
(`gwp_mask_mono`), which lands in the linked family. -/
theorem routine_linked [Stratified D] [PayFits b Pay] {E : NSet (IName I)} {e : MExpr P}
    {Φ : Empty → KProp I B GF} (hE : NSet.Subset (nspace b N) E) :
    invP N (store b D P (RoutineAt P) cs Pay) ∗
      swtchSpec b P (RoutineAt P) cs Pay
        (fun a => kwp b D P (RoutineAt P) cs Pay a.1 a.2.1 a.2.2) (E, e, Φ) ⊢
        pwp (NSet.union (cut b) (nspace b N)) (dec D) ∅
          (storeLinked b D P (RoutineAt P) cs Pay N) E e Φ := by
  unfold swtchSpec
  iintro ⟨#HR, %h, %asw, %old, %new, %aret, %hp, Hpc, Hie, Ha0, Ht0, Hra, ⟨%v, Hold⟩, HB, HA,
    Hpay, Hk⟩
  obtain ⟨he, hbE, hr, hold, hnew⟩ := hp
  obtain rfl : e = .run h := he
  obtain rfl : Φ = post0 := post_eq Φ
  have hret : P.instr (asw + 1 + 1) = some .ret := hr.ret
  -- `store ra a0 0`: the return address into the caller's own save cell
  iapply step_store pwp_hstep (rs := .ra) (rb := .a0) (off := 0) (v := aret) (x := old) (m := v)
    hr.store
  iframe Hpc Hie Hra Ha0 Hold
  iintro ⟨Hpc, Hie, Hra, Ha0, Hold⟩
  iright
  -- `load ra t0 0`, with the store opened: the logical switch
  iapply step_load_fupd_exists pwp_hstep (rd := .ra) (rb := .t0) (off := 0) (v := aret) (x := new)
    (E' := NSet.diff E (nspace b N)) hr.load
  imod store_acc (NSet.subset_union_right _ _) hE $$ HR with ⟨Hst, Hclose⟩
  icases slots_exchange hold hnew $$ [Hst HB HA] with ⟨HAo, HBn, ⟨%m, Hmn, Hresn⟩, Hback⟩
  · iframe Hst HB HA
  imodintro
  iexists m
  iframe Hpc Hie Hra Ht0 Hmn
  iintro ⟨Hpc, Hie, Hra, Ht0, Hmn⟩
  imod Hclose $$ [Hback Hold Hk] with -
  · iapply Hback
    iexists aret
    iframe Hold Hk
  imodintro
  iright
  -- `ret`: into the target
  iapply step_ret pwp_hstep (r := m) hret
  iframe Hpc Hie Hra
  iintro ⟨Hpc, Hie, Hra⟩
  ileft
  iapply linked_intro hE
  isplitr
  · iexact HR
  iapply gwp_mask_mono hbE
  iapply Hresn $$ %h Hpc Hra Hmn HBn [Hpay Hie Ha0 Ht0 HAo]
  iapply Hpay $$ Hie Ha0 Ht0 HAo

/-- **Linking** with the switch as the routine: `store_wp` at `RoutineAt P`, with the
implementation `routine_linked`. -/
theorem store_wp_routine [Stratified D] [PayFits b Pay] {e : MExpr P}
    {Φ : Empty → KProp I B GF} :
    invP N (store b D P (RoutineAt P) cs Pay) ∗ kwp b D P (RoutineAt P) cs Pay (cut b) e Φ ⊢
      pwp (NSet.union (cut b) (nspace b N)) (dec D) ∅ ⊥ (NSet.union (cut b) (nspace b N)) e Φ :=
  store_wp routine_linked

end NoStepIndex.Kernel

end

end

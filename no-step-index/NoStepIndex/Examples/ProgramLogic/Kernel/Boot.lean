module

public import NoStepIndex.Examples.ProgramLogic.Kernel.Sched
public import NoStepIndex.ProgramLogic.Level.Adequacy

/-! # The assembly of the kernels: contexts, boot, closed world

What the kernels on the context store of `Examples/ProgramLogic/Kernel/Store.lean` and the
scheduler of `Examples/ProgramLogic/Kernel/Sched.lean` (`Coop.lean`, `Preempt.lean`, `Fork.lean`,
and with the scheduler of `LockSched.lean`, `LockKernel.lean`) share besides the scheduler.
Everything but the closed world is over any base `B` with a heap of machine cells
(`HeapIn MCell Nat B`) and any ghost state `GF` with invariants over a signature `U`.

**The contexts** (`coopCs`): the schedulers' of the two harts and the two processes'. With the
payloads `procPay` and `schedPay` of `Sched.lean` at them (`coopPay`), they are the scheduler's
(`kernelCtx_coop`), and the payloads fit at the rank `1` of the store (`payFits_coopPay`). The
counter `[cntAddr p] = [40 + p]` is a private cell of process `p` in the kernels whose processes
have one.

**The boot** (`boot_spec`): with the scheduler's resources of both harts and the two state
invariants, `boot` is safe against the store's interface, as both harts run the scheduler
(`sched_spec`). The state invariants are in the namespace `stateN` (rank `0`), the store in
`storeN` (rank `1`), and the domain of a kernel is `coopDom = cut 1 ∪ nspace 1 storeN`, over
which `store_wp` gives the weakest precondition against the empty interface.

**The initialisation** (`boot_wp`), once for all the kernels on this scheduler. An initial state
`σ` holds the cells of the schedulers of the two harts (`schedCells`) at their initial contents
(`schedVal`: `tp` at the scheduler's save cell, every other cell `0`). From these cells, the bodies
of the two state invariants and the slots of the processes' contexts, given as a wand from the
state invariants, the state invariants are allocated (rank `0`), then the store (rank `1`, the
schedulers' slots holding `tokA`), and `boot` is safe against the interface (`boot_spec`), hence
has a weakest precondition against the empty interface at the empty hypothesis over `coopDom`
(`store_wp`). A kernel gives only what differs: the bodies and the process slots, built from its
own cells. `boot_wp_of` is the part after the invariants of rank `0`, for any boot specification
(the lock kernel's, with its lock invariants, in `LockKernel.lean`).

**The closed world**: the base `KBase` (the heap of machine cells and nothing else), no names,
and the decoder with none to interpret (the library's `NoLabels` and `noLabelDec`, stratified by
its instance `stratified_pEmpty`, `Model/Ghost/Labels.lean`). `safe_of_wp` is the step from an
initialisation to safety, at the base `KBase`: if the points-to assertions of the distinct cells
of an initial state give `boot` a weakest precondition against the empty interface at the empty
hypothesis, over any domain and at any decoder, then no thread of any configuration reachable
from `boot` in that state is stuck (`exists_heap_init`, `pwp_adequacy`). -/

@[expose] public noncomputable section

noncomputable section

namespace NoStepIndex.Kernel
open Iris BI Iris.ProofMode Registry BigSepL ORA
open Iris.ProgramLogic Iris.ProgramLogic.Language Language.Notation PrimStep

/-- The counter of process `p`, a private cell of its code. -/
abbrev cntAddr (p : Nat) : Nat := p + 40

variable {B : Type} [UCMRA B] [HeapIn MCell Nat B] {GF : Type → Type} [∀ X, UCMRA (GF X)]
  {U : Type → Type} [InvIn GF U] {D : (r : Nat) → U (Carrier B GF r) → KProp Nat B GF}
  {P : Program} {Sw : Nat → Prop} {sw : Nat} {cs : List Nat} {Pay : Nat → Nat → KProp Nat B GF}

/-! ## The contexts and payloads -/

/-- The contexts of the kernels: the schedulers' of the two harts and the two processes'. -/
abbrev coopCs : List Nat := [sctxAddr 0, sctxAddr 1, ctxAddr 0, ctxAddr 1]

/-- The payloads of the kernels on the scheduler of `Sched.lean`: `procPay` at the processes'
contexts and `schedPay` at the schedulers'. -/
def coopPay (c h : Nat) : KProp Nat B GF :=
  if c = ctxAddr 0 then procPay 0 h else if c = ctxAddr 1 then procPay 1 h
  else if c = sctxAddr 0 then schedPay 0 h else schedPay 1 h

/-- The payloads `coopPay` fit at `1`. -/
instance payFits_coopPay : PayFits 1 (coopPay (B := B) (GF := GF)) where
  fits c h := by
    unfold coopPay
    repeat' first | exact fits_procPay _ _ _ | exact fits_schedPay _ _ _ | split

/-- The contexts `coopCs` and payloads `coopPay` are those of the scheduler. -/
theorem kernelCtx_coop : KernelCtx (B := B) (GF := GF) coopCs coopPay where
  pay_proc p h hp := by
    obtain rfl | rfl : p = 0 ∨ p = 1 := by omega
    · rfl
    · rfl
  pay_sched h' h hh := by
    obtain rfl | rfl : h' = 0 ∨ h' = 1 := by omega
    · rfl
    · rfl
  mem_proc p hp := by
    obtain rfl | rfl : p = 0 ∨ p = 1 := by omega
    · decide
    · decide
  mem_sched h hh := by
    obtain rfl | rfl : h = 0 ∨ h = 1 := by omega
    · decide
    · decide

/-! ## The boot -/

/-- **The boot.** With the scheduler's resources of both harts and the two state invariants,
`boot` is safe against the store's interface: both harts run the scheduler (`sched_spec`). -/
theorem boot_spec (hP : Contains P (schedCode sw)) (hSw : Sw sw) (hK : KernelCtx cs Pay)
    {Nst : Name → Prop} {Φ : Empty → KProp Nat B GF} :
    iprop(MCell.pc 0 ↦ₘ aSched ∗ schedRes 0 ∗ MCell.pc 1 ↦ₘ aSched ∗ schedRes 1 ∗
      stInv Nst 0 ∗ stInv Nst 1) ⊢ kwp 1 D P Sw cs Pay (cut 1) .boot Φ := by
  iintro ⟨Hpc0, Hres0, Hpc1, Hres1, #H0, #H1⟩
  iapply step_boot pwp_bot_hstep
  isplitl [Hpc0 Hres0]
  · iapply sched_spec hP hSw hK (Nst := Nst) Nat.zero_lt_two
    iframe Hpc0 Hres0 H0 H1
  · iapply sched_spec hP hSw hK (Nst := Nst) Nat.one_lt_two
    iframe Hpc1 Hres1 H0 H1

/-- The namespace of the state invariants (of rank `0`). -/
abbrev stateN : Name → Prop := fun _ => True

/-- The namespace of the store (of rank `1`). -/
abbrev storeN : Name → Prop := fun _ => True

/-- The domain of the kernels: the names below `1` and those of the store. -/
abbrev coopDom : NSet (IName Nat) := NSet.union (cut 1) (nspace 1 storeN)

/-- The cells of the schedulers that an initialisation uses, in its order: for each hart, its
scheduler's resources and the two tokens of its scheduler's context. -/
abbrev schedCells : List MCell :=
  [.pc 0, .ie 0, .epc 0, .reg 0 .a0, .reg 0 .t0, .reg 0 .k0, .reg 0 .ra, .reg 0 .tp,
    .mem (curAddr 0), .mem (sctxAddr 0), .ghost (2 * sctxAddr 0 + 1), .ghost (2 * sctxAddr 0),
    .pc 1, .ie 1, .epc 1, .reg 1 .a0, .reg 1 .t0, .reg 1 .k0, .reg 1 .ra, .reg 1 .tp,
    .mem (curAddr 1), .mem (sctxAddr 1), .ghost (2 * sctxAddr 1 + 1), .ghost (2 * sctxAddr 1)]

/-- The initial contents of the cells of the schedulers: `tp` of hart `h` at its scheduler's save
cell, every other cell `0` (the hart at the scheduler's loop `aSched`, interrupts off, the ghost
tokens present). -/
def schedVal : MCell → Nat
  | .reg h .tp => sctxAddr h
  | _ => 0

/-- **The initialisation**, for any boot specification `hboot` at the resources `R`, given an
implementation of the switch (`hlink`): from the cells of the schedulers, at their initial
contents in `σ` (`hσ`), and, under a masked update, `R` and the slots of the two processes'
contexts, the store is allocated (rank `1`, the schedulers' slots holding `tokA`, `store_alloc`);
`boot` is then safe against the interface (`hboot`, from the schedulers' resources,
`schedRes_intro`), hence a weakest precondition against the empty interface at the empty
hypothesis over `coopDom` (`store_wp`). -/
theorem boot_wp_of [Stratified D] [PayFits 1 Pay] (hlink : SwtchLinked 1 D P Sw coopCs Pay storeN)
    {σ : MState} (hσ : ∀ l ∈ schedCells, σ l = some (schedVal l)) {R : KProp Nat B GF}
    {Φ : Empty → KProp Nat B GF}
    (hboot : iprop(MCell.pc 0 ↦ₘ aSched ∗ schedRes 0 ∗ MCell.pc 1 ↦ₘ aSched ∗ schedRes 1 ∗ R) ⊢
      kwp 1 D P Sw coopCs Pay (cut 1) .boot Φ) :
    iprop(([∗list] l ∈ schedCells, ∃ v, ⌜σ l = some v⌝ ∗ l ↦ₘ v) ∗
      fupd coopDom (dec D) coopDom coopDom iprop(R ∗ slot 1 D P Sw coopCs Pay (ctxAddr 0) ∗
        slot 1 D P Sw coopCs Pay (ctxAddr 1))) ⊢
      fupd coopDom (dec D) coopDom coopDom
        (pwp coopDom (dec D) ∅ ⊥ coopDom (.boot : MExpr P) Φ) := by
  have hv : ∀ {l : MCell} {v : Nat}, l ∈ schedCells → σ l = some v → v = schedVal l :=
    fun hl h => Option.some.inj (h.symm.trans (hσ _ hl))
  iintro ⟨⟨⟨%v1, %e1, Hpc0⟩, ⟨%v2, %e2, Hie0⟩, ⟨%ve, -, Hepc0⟩, ⟨%v3, -, Ha00⟩,
    ⟨%v4, -, Ht00⟩, ⟨%v5, -, Hk00⟩, ⟨%v6, -, Hra0⟩, ⟨%v7, %e7, Htp0⟩, ⟨%v8, -, Hcur0⟩,
    ⟨%v9, -, Hsv0⟩, ⟨%v10, %e10, HB0⟩, ⟨%v11, %e11, HA0⟩,
    ⟨%w1, %f1, Hpc1⟩, ⟨%w2, %f2, Hie1⟩, ⟨%we, -, Hepc1⟩, ⟨%w3, -, Ha01⟩, ⟨%w4, -, Ht01⟩,
    ⟨%w5, -, Hk01⟩, ⟨%w6, -, Hra1⟩, ⟨%w7, %f7, Htp1⟩, ⟨%w8, -, Hcur1⟩, ⟨%w9, -, Hsv1⟩,
    ⟨%w10, %f10, HB1⟩, ⟨%w11, %f11, HA1⟩, -⟩, HR⟩
  obtain rfl : v1 = aSched := hv (by decide) e1
  obtain rfl : v2 = 0 := hv (by decide) e2
  obtain rfl : v7 = sctxAddr 0 := hv (by decide) e7
  obtain rfl : v10 = 0 := hv (by decide) e10
  obtain rfl : v11 = 0 := hv (by decide) e11
  obtain rfl : w1 = aSched := hv (by decide) f1
  obtain rfl : w2 = 0 := hv (by decide) f2
  obtain rfl : w7 = sctxAddr 1 := hv (by decide) f7
  obtain rfl : w10 = 0 := hv (by decide) f10
  obtain rfl : w11 = 0 := hv (by decide) f11
  have hstore : NSet.Subset (nspace (1 : Nat) storeN) coopDom :=
    NSet.subset_union_right _ _
  imod HR with ⟨HR, Hs0, Hs1⟩
  -- the store: the schedulers' slots hold `tokA`, the processes' are given
  imod store_alloc (D := D) (P := P) (Sw := Sw) (cs := coopCs) (Pay := Pay) (E := coopDom)
    (N := storeN) NSet.infinite_univ hstore $$ [HA0 HA1 Hs0 Hs1] with #HS
  · isplitl [HA0]
    · iright; iexact HA0
    isplitl [HA1]
    · iright; iexact HA1
    iframe Hs0 Hs1
    iempintro
  imodintro
  iapply store_wp hlink
  isplitr
  · iexact HS
  iapply hboot
  iframe Hpc0 Hpc1 HR
  isplitl [Hie0 Hepc0 Ha00 Ht00 Hk00 Hra0 Htp0 Hcur0 Hsv0 HB0]
  · iapply schedRes_intro
    iframe Hie0 Hepc0 Ha00 Ht00 Hk00 Hra0 Htp0 Hcur0 Hsv0 HB0
  · iapply schedRes_intro
    iframe Hie1 Hepc1 Ha01 Ht01 Hk01 Hra1 Htp1 Hcur1 Hsv1 HB1

/-- **The initialisation** of a kernel on the scheduler of `Sched.lean`, given an implementation
of the switch (`hlink`): from the cells of the schedulers, at their initial contents in `σ`
(`hσ`), the bodies of the two state invariants, and the slots of the two processes' contexts as
a wand from the state invariants, the state invariants are allocated (rank `0`, `stInv_alloc`),
then the store (`boot_wp_of`, with `boot_spec`). What differs between the kernels is the bodies
and the process slots, built from the kernel's own cells: the initial records of the processes,
which may hold a state invariant (`Fork.lean`), or `tokA` of a context that is not yet in use. -/
theorem boot_wp [Stratified D] [PayFits 1 Pay] (hP : Contains P (schedCode sw)) (hSw : Sw sw)
    (hK : KernelCtx coopCs Pay) (hlink : SwtchLinked 1 D P Sw coopCs Pay storeN) {σ : MState}
    (hσ : ∀ l ∈ schedCells, σ l = some (schedVal l)) {Φ : Empty → KProp Nat B GF} :
    iprop(([∗list] l ∈ schedCells, ∃ v, ⌜σ l = some v⌝ ∗ l ↦ₘ v) ∗ stBody 0 ∗ stBody 1 ∗
      (stInv stateN 0 -∗ stInv stateN 1 -∗
        slot 1 D P Sw coopCs Pay (ctxAddr 0) ∗ slot 1 D P Sw coopCs Pay (ctxAddr 1))) ⊢
      fupd coopDom (dec D) coopDom coopDom
        (pwp coopDom (dec D) ∅ ⊥ coopDom (.boot : MExpr P) Φ) := by
  have hst : NSet.Subset (nspace (0 : Nat) stateN) coopDom := fun k hk =>
    NSet.subset_union_left _ _ k (nspace_subset_cut Nat.zero_lt_one k hk)
  iintro ⟨Hcells, Hb0, Hb1, Hslots⟩
  iapply boot_wp_of hlink hσ (R := iprop(stInv stateN 0 ∗ stInv stateN 1))
    (boot_spec hP hSw hK (Nst := stateN))
  iframe Hcells
  imod stInv_alloc (D := D) (E := coopDom) (Nst := stateN) NSet.infinite_univ hst 0 $$ Hb0
    with #HI0
  imod stInv_alloc (D := D) (E := coopDom) (Nst := stateN) NSet.infinite_univ hst 1 $$ Hb1
    with #HI1
  imodintro
  iframe HI0 HI1
  iapply Hslots $$ HI0 HI1

/-! ## The closed world -/

/-- **Adequacy in the closed world**, for a kernel booted from the state `σ`, at the base
`KBase`, over any domain `S` and at any decoder `d`: if the points-to assertions of the distinct
cells `ls`, all present in `σ`, give `boot` a weakest precondition against the empty interface at
the empty hypothesis over `S`, then however the two harts interleave, no thread of any
configuration reachable from `([.boot], σ)` is stuck (`exists_heap_init`, `pwp_adequacy`). -/
theorem safe_of_wp {I : Type} [Rank I] {GF : Type → Type}
  [∀ X, UCMRA (GF X)] {U : Type → Type} [InvIn GF U] {S : NSet (IName I)}
    {d : Label I KBase GF U → KProp I KBase GF} {σ : MState} {ls : List MCell} (hnd : ls.Nodup)
    (hls : ∀ l ∈ ls, σ l ≠ none)
    (hwp : iprop([∗list] l ∈ ls, ∃ v, ⌜σ l = some v⌝ ∗ l ↦ₘ v) ⊢
      fupd S d S S (pwp S d ∅ ⊥ S (.boot : MExpr P) fun _ => iprop(⌜True⌝)))
    (es' : List (MExpr P)) (σ' : MState) (hsteps : ([.boot], σ) -·->ₜₚ* (es', σ')) :
    ∀ e' ∈ es', NotStuck (e', σ') := by
  obtain ⟨b, hb, hinit⟩ := exists_heap_init (I := I) (G := Unit) (GF := GF) σ hnd hls unit_valid
  refine (pwp_adequacy (S := S) (d := d) (φ := fun _ => True) hb ?_ es' σ' hsteps).1
  refine hinit.trans ?_
  iintro ⟨HSI, Hls, -⟩
  imod hwp $$ Hls with Hwp
  imodintro
  isplitl [HSI]
  · iexact HSI
  · iexact Hwp

end NoStepIndex.Kernel

end

end

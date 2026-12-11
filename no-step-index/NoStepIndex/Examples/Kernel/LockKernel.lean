import NoStepIndex.Examples.Kernel.LockSched
import NoStepIndex.Examples.Kernel.Boot
import NoStepIndex.Examples.Kernel.SwtchRoutine

/-! # A kernel with `p->lock` held across the switch, on two harts

Two harts and two processes on the scheduler of `Examples/Kernel/LockSched.lean`, with interrupts
off. Both processes run the same body: increment the counter `[cntAddr p]`, call `yield`, for ever.
A process's first run starts at `forkret` (`47`), which releases the lock that the scheduler took
before switching to it (xv6's `forkret`), then jumps to the body (`51`).

**The processes.** `body_spec`: the body as an arbitrary process `p < 2`, by `pwp_pcoind` with its
loop head, using `yield_spec` at that hypothesis and nothing about the scheduler, the other process
or the code of the switch. `forkret_resume`: the initial continuation of process `p` (its record
in the store), from its lock invariant, its return cell and its counter; it uses `release_spec` at
the empty hypothesis. Both hold for every program that contains their code, `acquire` and `yield`,
and all switch points `Sw` such that `yield` calls the switch at one of them. A running process
holds half of the cell `curAddr h` naming it (`lockProcRun`), the scheduler of its hart the other;
`forkret` and the body read it from that half (`step_load_frac`).

**The kernel.** A program of the kernel (`LockCode P sw`) holds the scheduler and `yield`, both
calling the switch at `sw`, `acquire`, `forkret` and the body. The contexts are `coopCs` of
`Boot.lean`, with the payloads `lockPay` (`lockProcPay` at the processes' contexts, `lockSchedPay`
at the schedulers'). `boot_spec`: both harts run the scheduler.

**The initialisation** (`LockCode.wp`). The initial state `lockInit` has every cell `0` except
`tp` of hart `h` (`sctxAddr h`) and the save cells of the processes (`forkret`). From its cells,
the two lock invariants are allocated (rank `0`, both locks free, both processes runnable with
their tokens), then the store (rank `1`): the schedulers' slots hold `tokA`, the processes' their
initial records at `forkret` with `tokB`. `boot_spec` gives `kwp` for `boot`, and `store_wp`, with
an implementation of the switch, a weakest precondition against the empty interface at the empty
hypothesis over `coopDom`. This holds for every program of the kernel whose switch points have an
implementation (`SwtchLinked`).

**Safety** (`LockCode.safe`): in the closed world (`coopDec`), however the two harts interleave, no
thread of any configuration reachable from `([.boot], lockInit)` is stuck (`safe_of_wp` of
`Boot.lean`). Its instances: `lock_safe`, with the `swtch` instruction at `33` (`lockProg`,
`swtch_linked`), and `lockRoutine_safe`, with the switch as the routine of
`Examples/Kernel/SwtchRoutine.lean` at `57` (`lockRoutineProg`, `routine_linked`). Nothing about
the kernel is proved again for the routine. -/

noncomputable section

namespace NoStepIndex.Kernel
namespace LockSched
open Iris BI Iris.ProofMode Registry BigSepL ORA
open Iris.ProgramLogic Iris.ProgramLogic.Language Language.Notation PrimStep

/-! ## The processes -/

/-- The address of `forkret`, where a process runs first. -/
abbrev aForkret : Nat := 47

/-- The address of the body of a process. -/
abbrev aBody : Nat := 51

/-- `forkret`: release the lock of the process named by `curAddr h`, then run the body. -/
def forkretCode : List (Nat × Instr) :=
  [(47, .load .k0 .tp 1)] ++ releaseCode 48 ++ [(50, .j aBody)]

/-- The body: increment the counter of the running process, yield, for ever. -/
def bodyCode : List (Nat × Instr) :=
  [(51, .load .k0 .tp 1), (52, .load .a0 .k0 40), (53, .addi .a0 .a0 1),
    (54, .store .a0 .k0 40), (55, .jal aYield), (56, .j aBody)]

variable {U : Type → Type} {D : (r : Nat) → U (Carrier KBase U r) → KProp Nat U}
  {P : Program} {Sw : Nat → Prop} {sw : Nat} {cs : List Nat} {Pay : Nat → Nat → KProp Nat U}
  {Nlk : Name → Prop}

/-- The loop head of the body as process `p`: on some hart `h`, at the body, with any return
address, the resources of `p` running on `h` (`lockProcRun`, with its half of `curAddr h`), its
return cell, its counter and its lock invariant. -/
abbrev bodyHyp (Nlk : Name → Prop) (p : Nat) : KCfg Nat U P → KProp Nat U := fun a =>
  iprop(∃ h, ⌜a.1 = cut 1 ∧ a.2.1 = .run h⌝ ∗ Cell.pc h ↦ₘ aBody ∗
    (∃ r, Cell.reg h .ra ↦ₘ r) ∗ lockProcRun p h ∗ (∃ v, Cell.mem (retAddr p) ↦ₘ v) ∗
    (∃ v, Cell.mem (cntAddr p) ↦ₘ v) ∗ lockInv Nlk p)

/-- One round of the body: the loop head comes back after `yield`, possibly on another hart. The
first step is at `(⊥, bodyHyp)`, the others at `(bodyHyp, bodyHyp)` (`gwp_hstep`, `yield_spec`),
and the last concludes with the loop head (`gwp_base`). -/
theorem bodyHyp_pwp (hP : Contains P bodyCode) (hy : Contains P (yieldCode sw))
    (hacq : Contains P acquireCode) (hSw : Sw sw) (hK : LockCtx cs Pay) {p : Nat} (hp : p < 2)
    (a : KCfg Nat U P) :
    bodyHyp Nlk p a ⊢
      pwp (cut 1) (dec D) (storeIface 1 D P Sw cs Pay) (bodyHyp Nlk p) a.1 a.2.1 a.2.2 := by
  obtain ⟨E, e, Φ⟩ := a
  have i51 : P.instr 51 = some (.load .k0 .tp 1) := hP.get (by simp [bodyCode])
  have i52 : P.instr 52 = some (.load .a0 .k0 40) := hP.get (by simp [bodyCode])
  have i53 : P.instr 53 = some (.addi .a0 .a0 1) := hP.get (by simp [bodyCode])
  have i54 : P.instr 54 = some (.store .a0 .k0 40) := hP.get (by simp [bodyCode])
  have i55 : P.instr 55 = some (.jal aYield) := hP.get (by simp [bodyCode])
  have i56 : P.instr 56 = some (.j aBody) := hP.get (by simp [bodyCode])
  iintro ⟨%h, %ha, Hpc, ⟨%r, Hra⟩,
    ⟨⟨%hh, Hie, Hepc, ⟨%va, Ha0⟩, Ht0, ⟨%vk, Hk0⟩, Htp, Hcur, HAs⟩, Hctx, HB⟩, Hret,
    ⟨%v, Hc⟩, #HL⟩
  obtain ⟨rfl, rfl⟩ := ha
  iapply step_load_frac gwp_hstep (v := vk) (x := sctxAddr h) (off := 1) (m := p)
    (q := (1 : Qp).half) i51
  iframe Hpc Hie Hk0 Htp Hcur
  iintro ⟨Hpc, Hie, Hk0, Htp, Hcur⟩
  iapply step_load gwp_hstep (v := va) (x := p) (off := 40) (m := v) i52
  iframe Hpc Hie Ha0 Hk0 Hc
  iintro ⟨Hpc, Hie, Ha0, Hk0, Hc⟩
  iapply step_addi_self gwp_hstep (x := v) i53
  iframe Hpc Hie Ha0
  iintro ⟨Hpc, Hie, Ha0⟩
  iapply step_store gwp_hstep (v := v + 1) (x := p) (m := v) i54
  iframe Hpc Hie Ha0 Hk0 Hc
  iintro ⟨Hpc, Hie, Ha0, Hk0, Hc⟩
  iapply step_jal gwp_hstep (r := r) i55
  iframe Hpc Hie Hra
  iintro ⟨Hpc, Hie, Hra⟩
  iapply yield_spec hy hacq hSw hK hp (ret := 55 + 1)
  iframe Hpc Hra Hret HL
  isplitl [Hie Hepc Ha0 Hk0 Htp Hcur Ht0 HAs Hctx HB]
  · iapply lockProcRun_intro (va := v + 1) (vk := p) hh
    iframe Hie Hepc Ha0 Hk0 Htp Hcur Ht0 HAs Hctx HB
  iintro %h' Hpc Hra Hrun Hret
  icases lockProcRun_ie $$ Hrun with ⟨Hie, Hrun⟩
  iapply step_j gwp_hstep i56
  iframe Hpc Hie
  iintro ⟨Hpc, Hie⟩
  iapply gwp_base
  iexists h'
  isplitr
  · ipureintro; exact ⟨rfl, rfl⟩
  iframe Hpc Hret HL
  isplitl [Hra]
  · iexists _; iexact Hra
  isplitl [Hie Hrun]
  · iapply Hrun $$ Hie
  · iexists _; iexact Hc

/-- **The body** as process `p`: from the body on hart `h`, with any return address, the
resources of `p` running on `h` (`lockProcRun`, with its half of `curAddr h`), its return cell, its
counter and its lock invariant, the thread is safe against the store's interface. Only
`yield_spec` is used: nothing about the scheduler or the other process. -/
theorem body_spec (hP : Contains P bodyCode) (hy : Contains P (yieldCode sw))
    (hacq : Contains P acquireCode) (hSw : Sw sw) (hK : LockCtx cs Pay) {p h r : Nat} (hp : p < 2)
    {Φ : Empty → KProp Nat U} :
    iprop(Cell.pc h ↦ₘ aBody ∗ Cell.reg h .ra ↦ₘ r ∗ lockProcRun p h ∗
      (∃ v, Cell.mem (retAddr p) ↦ₘ v) ∗ (∃ v, Cell.mem (cntAddr p) ↦ₘ v) ∗ lockInv Nlk p) ⊢
      kwp 1 D P Sw cs Pay (cut 1) (.run h) Φ := by
  iintro ⟨Hpc, Hra, Hrun, Hret, Hc, #HL⟩
  iapply pwp_pcoind (bodyHyp_pwp (D := D) (Nlk := Nlk) hP hy hacq hSw hK hp)
  iexists h
  isplitr
  · ipureintro; exact ⟨rfl, rfl⟩
  iframe Hpc Hrun Hret Hc HL
  iexists r
  iexact Hra

/-- **`forkret`**: the initial continuation of process `p`. Resumed at `forkret` on any hart with
its payload, which holds half of `curAddr h` naming `p` and the lock's resource (the scheduler
holds the lock), it reads `curAddr h` from the half, releases the lock (`release_spec` at the
empty hypothesis) and runs the body (`body_spec`). -/
theorem forkret_resume (hF : Contains P forkretCode) (hB : Contains P bodyCode)
    (hy : Contains P (yieldCode sw)) (hacq : Contains P acquireCode) (hSw : Sw sw)
    (hK : LockCtx cs Pay) {p : Nat} (hp : p < 2) :
    iprop(lockInv Nlk p ∗ (∃ v, Cell.mem (retAddr p) ↦ₘ v) ∗ (∃ v, Cell.mem (cntAddr p) ↦ₘ v)) ⊢
      resume 1 P Pay (fun a => kwp 1 D P Sw cs Pay a.1 a.2.1 a.2.2) (ctxAddr p) aForkret := by
  have i47 : P.instr 47 = some (.load .k0 .tp 1) := hF.get (by simp [forkretCode])
  have i50 : P.instr 50 = some (.j aBody) := hF.get (by simp [forkretCode])
  have hrel : Contains P (releaseCode 48) := fun x hx => hF x (by simp [forkretCode, hx])
  iintro ⟨#HL, Hret, Hc⟩ %h Hpc Hra Hctx HB Hpay
  rw [hK.pay_proc p h hp]
  icases Hpay with ⟨⟨%hh, Hie, Hepc, ⟨%va, Ha0⟩, Ht0, ⟨%vk, Hk0⟩, Htp, Hcur, HAs⟩, Hres⟩
  iapply step_load_frac kwp_hstep (v := vk) (x := sctxAddr h) (off := 1) (m := p)
    (q := (1 : Qp).half) i47
  iframe Hpc Hie Hk0 Htp Hcur
  iintro ⟨Hpc, Hie, Hk0, Htp, Hcur⟩
  iapply release_spec hrel (p := p)
  iframe Hpc Hie Hk0 Hres HL
  isplitl [Ha0]
  · iexists _; iexact Ha0
  iintro Hpc Hie Ha0 Hk0
  iapply step_j kwp_hstep i50
  iframe Hpc Hie
  iintro ⟨Hpc, Hie⟩
  iapply body_spec hB hy hacq hSw hK hp (r := aForkret)
  iframe Hpc Hra Hret Hc HL
  iapply lockProcRun_intro (va := 0) (vk := p) hh
  iframe Hie Hepc Ha0 Hk0 Htp Hcur Ht0 HAs HB
  iexists _; iexact Hctx

/-! ## The boot -/

/-- **The boot.** With the scheduler's resources of both harts and the two lock invariants,
`boot` is safe against the store's interface: both harts run the scheduler (`sched_spec`). -/
theorem boot_spec (hP : Contains P (schedCode sw)) (hacq : Contains P acquireCode) (hSw : Sw sw)
    (hK : LockCtx cs Pay) {Φ : Empty → KProp Nat U} :
    iprop(Cell.pc 0 ↦ₘ aSched ∗ schedRes 0 ∗ Cell.pc 1 ↦ₘ aSched ∗ schedRes 1 ∗
      lockInv Nlk 0 ∗ lockInv Nlk 1) ⊢ kwp 1 D P Sw cs Pay (cut 1) .boot Φ := by
  iintro ⟨Hpc0, Hres0, Hpc1, Hres1, #H0, #H1⟩
  iapply step_boot kwp_hstep
  isplitl [Hpc0 Hres0]
  · iapply sched_spec hP hacq hSw hK (Nlk := Nlk) Nat.zero_lt_two
    iframe Hpc0 Hres0 H0 H1
  · iapply sched_spec hP hacq hSw hK (Nlk := Nlk) Nat.one_lt_two
    iframe Hpc1 Hres1 H0 H1

/-! ## The program and its contexts -/

/-- A program of the kernel with the switch at `sw`: it contains the scheduler and `yield`, both
calling the switch at `sw`, `acquire`, `forkret` and the body. What is at `sw` is not said. -/
structure LockCode (P : Program) (sw : Nat) : Prop where
  /-- The scheduler. -/
  sched : Contains P (schedCode sw)
  /-- `acquire`. -/
  acquire : Contains P acquireCode
  /-- `yield`. -/
  yield : Contains P (yieldCode sw)
  /-- `forkret`. -/
  forkret : Contains P forkretCode
  /-- The body. -/
  body : Contains P bodyCode

/-- The payloads of the kernel: `lockProcPay` at the processes' contexts and `lockSchedPay` at the
schedulers'. -/
def lockPay (c h : Nat) : KProp Nat U :=
  if c = ctxAddr 0 then lockProcPay 0 h else if c = ctxAddr 1 then lockProcPay 1 h
  else if c = sctxAddr 0 then lockSchedPay 0 h else lockSchedPay 1 h

/-- The payloads of the kernel fit at `1`. -/
instance payFits_lockPay : PayFits 1 (lockPay (U := U)) where
  fits c h := by
    unfold lockPay
    repeat' first | exact fits_lockProcPay _ _ _ | exact fits_lockSchedPay _ _ _ | split

/-- The contexts and payloads of the kernel are those of the scheduler. -/
theorem lockCtx_lock : LockCtx (U := U) coopCs lockPay where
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

/-! ## The initialisation -/

/-- The initial contents of the cells: `tp` of each hart at its scheduler's save cell, the save
cells of the processes at `forkret`, every other cell `0` (both harts at the scheduler, interrupts
off, both locks free, both processes runnable, the ghost tokens present). -/
def lockVal : Cell → Nat
  | .reg h .tp => sctxAddr h
  | .mem 30 => aForkret
  | .mem 31 => aForkret
  | _ => 0

/-- The initial state of the kernel: every cell is present, with `lockVal`. -/
def lockInit : MState := fun c => some (lockVal c)

/-- The content of a cell of the initial state. -/
theorem lockInit_eq {l : Cell} {v : Nat} (h : lockInit l = some v) : v = lockVal l :=
  (Option.some.inj h).symm

/-- The cells the initialisation uses, in its order: for each hart, its scheduler's resources and
the two tokens of its scheduler's context; for each process, its lock cell, its state cell and
`tokA` of its context (its lock invariant), its save cell and `tokB` (its slot in the store), its
counter and its return cell. -/
abbrev lockCells : List Cell :=
  [.pc 0, .ie 0, .epc 0, .reg 0 .a0, .reg 0 .t0, .reg 0 .k0, .reg 0 .ra, .reg 0 .tp,
    .mem (curAddr 0), .mem (sctxAddr 0), .ghost (2 * sctxAddr 0 + 1), .ghost (2 * sctxAddr 0),
    .pc 1, .ie 1, .epc 1, .reg 1 .a0, .reg 1 .t0, .reg 1 .k0, .reg 1 .ra, .reg 1 .tp,
    .mem (curAddr 1), .mem (sctxAddr 1), .ghost (2 * sctxAddr 1 + 1), .ghost (2 * sctxAddr 1),
    .mem (lockAddr 0), .mem (stateAddr 0), .ghost (2 * ctxAddr 0),
    .mem (lockAddr 1), .mem (stateAddr 1), .ghost (2 * ctxAddr 1),
    .mem (ctxAddr 0), .ghost (2 * ctxAddr 0 + 1), .mem (ctxAddr 1), .ghost (2 * ctxAddr 1 + 1),
    .mem (cntAddr 0), .mem (retAddr 0), .mem (cntAddr 1), .mem (retAddr 1)]

/-- The namespace of the lock invariants (of rank `0`). -/
abbrev lockN : Name → Prop := fun _ => True

/-- **The initialisation**, for every program of the kernel (`LockCode P sw`) whose switch at `sw`
is a switch point of `Sw` with an implementation (`hlink`). From the initial cells, allocate the
two lock invariants (rank `0`, free, both processes runnable with their tokens) and the store
(rank `1`: the processes' slots hold their initial records at `forkret`, from `forkret_resume`; the
schedulers' slots hold `tokA`); `boot` is then safe against the interface (`boot_spec`), hence a
weakest precondition against the empty interface at the empty hypothesis over `coopDom`
(`store_wp`). Nothing here depends on the code at the switch points. -/
theorem LockCode.wp [Stratified D] (hP : LockCode P sw) (hSw : Sw sw)
    (hlink : SwtchLinked 1 D P Sw coopCs lockPay storeN) {Φ : Empty → KProp Nat U} :
    iprop([∗list] l ∈ lockCells, ∃ v, ⌜lockInit l = some v⌝ ∗ l ↦ₘ v) ⊢
      fupd coopDom (dec D) coopDom coopDom
        (pwp coopDom (dec D) ∅ ⊥ coopDom (.boot : MExpr P) Φ) := by
  iintro ⟨⟨%v1, %e1, Hpc0⟩, ⟨%v2, %e2, Hie0⟩, ⟨%ve, -, Hepc0⟩, ⟨%v3, -, Ha00⟩, ⟨%v4, -, Ht00⟩,
    ⟨%v5, -, Hk00⟩, ⟨%v6, -, Hra0⟩, ⟨%v7, %e7, Htp0⟩, ⟨%v8, -, Hcur0⟩, ⟨%v9, -, Hsv0⟩,
    ⟨%v10, %e10, HB0⟩, ⟨%v11, %e11, HA0⟩,
    ⟨%w1, %f1, Hpc1⟩, ⟨%w2, %f2, Hie1⟩, ⟨%we, -, Hepc1⟩, ⟨%w3, -, Ha01⟩, ⟨%w4, -, Ht01⟩,
    ⟨%w5, -, Hk01⟩, ⟨%w6, -, Hra1⟩, ⟨%w7, %f7, Htp1⟩, ⟨%w8, -, Hcur1⟩, ⟨%w9, -, Hsv1⟩,
    ⟨%w10, %f10, HB1⟩, ⟨%w11, %f11, HA1⟩,
    ⟨%l0, %m0, Hl0⟩, ⟨%s0, %g0, Hst0⟩, ⟨%t0, %k0, HAp0⟩,
    ⟨%l1, %m1, Hl1⟩, ⟨%s1, %g1, Hst1⟩, ⟨%t1, %k1, HAp1⟩,
    ⟨%c0, %d0, Hctx0⟩, ⟨%u0, %j0, HBp0⟩, ⟨%c1, %d1, Hctx1⟩, ⟨%u1, %j1, HBp1⟩,
    ⟨%n0, -, Hc0⟩, ⟨%r0, -, Hr0⟩, ⟨%n1, -, Hc1⟩, ⟨%r1, -, Hr1⟩, -⟩
  obtain rfl : v1 = aSched := lockInit_eq e1
  obtain rfl : v2 = 0 := lockInit_eq e2
  obtain rfl : v7 = sctxAddr 0 := lockInit_eq e7
  obtain rfl : v10 = 0 := lockInit_eq e10
  obtain rfl : v11 = 0 := lockInit_eq e11
  obtain rfl : w1 = aSched := lockInit_eq f1
  obtain rfl : w2 = 0 := lockInit_eq f2
  obtain rfl : w7 = sctxAddr 1 := lockInit_eq f7
  obtain rfl : w10 = 0 := lockInit_eq f10
  obtain rfl : w11 = 0 := lockInit_eq f11
  obtain rfl : l0 = 0 := lockInit_eq m0
  obtain rfl : s0 = 0 := lockInit_eq g0
  obtain rfl : t0 = 0 := lockInit_eq k0
  obtain rfl : l1 = 0 := lockInit_eq m1
  obtain rfl : s1 = 0 := lockInit_eq g1
  obtain rfl : t1 = 0 := lockInit_eq k1
  obtain rfl : c0 = aForkret := lockInit_eq d0
  obtain rfl : u0 = 0 := lockInit_eq j0
  obtain rfl : c1 = aForkret := lockInit_eq d1
  obtain rfl : u1 = 0 := lockInit_eq j1
  have hlk : NSet.Subset (nspace (0 : Nat) lockN) coopDom := fun k hk =>
    Or.inl (nspace_subset_cut Nat.zero_lt_one k hk)
  have hstore : NSet.Subset (nspace (1 : Nat) storeN) coopDom := fun _ hk => Or.inr hk
  -- the lock invariants: free, both processes runnable
  imod lockInv_alloc (D := D) (E := coopDom) (fun l => exists_not_mem l) hlk 0
    $$ [Hl0 Hst0 HAp0] with #HL0
  · iexists 0
    iframe Hl0
    ileft
    isplitr
    · ipureintro; rfl
    iapply stBody_runnable
    iframe Hst0 HAp0
  imod lockInv_alloc (D := D) (E := coopDom) (fun l => exists_not_mem l) hlk 1
    $$ [Hl1 Hst1 HAp1] with #HL1
  · iexists 0
    iframe Hl1
    ileft
    isplitr
    · ipureintro; rfl
    iapply stBody_runnable
    iframe Hst1 HAp1
  -- the store: the schedulers' slots hold `tokA`, the processes' their records at `forkret`
  imod store_alloc (D := D) (P := P) (Sw := Sw) (cs := coopCs) (Pay := lockPay) (E := coopDom)
    (fun l => exists_not_mem l) hstore $$ [HA0 HA1 Hctx0 HBp0 Hctx1 HBp1 Hc0 Hc1 Hr0 Hr1]
    with #HS
  · isplitl [HA0]
    · iright; iexact HA0
    isplitl [HA1]
    · iright; iexact HA1
    isplitl [Hctx0 HBp0 Hc0 Hr0]
    · ileft
      iframe HBp0
      iexists aForkret
      iframe Hctx0
      iapply forkret_resume (Nlk := lockN) hP.forkret hP.body hP.yield hP.acquire hSw lockCtx_lock
        Nat.zero_lt_two
      iframe HL0
      isplitl [Hr0]
      · iexists _; iexact Hr0
      · iexists _; iexact Hc0
    isplitl [Hctx1 HBp1 Hc1 Hr1]
    · ileft
      iframe HBp1
      iexists aForkret
      iframe Hctx1
      iapply forkret_resume (Nlk := lockN) hP.forkret hP.body hP.yield hP.acquire hSw lockCtx_lock
        Nat.one_lt_two
      iframe HL1
      isplitl [Hr1]
      · iexists _; iexact Hr1
      · iexists _; iexact Hc1
    iempintro
  imodintro
  iapply store_wp hlink
  isplitr
  · iexact HS
  iapply boot_spec hP.sched hP.acquire hSw lockCtx_lock (Nlk := lockN)
  iframe Hpc0 Hpc1 HL0 HL1
  isplitl [Hie0 Hepc0 Ha00 Ht00 Hk00 Hra0 Htp0 Hcur0 Hsv0 HB0]
  · iapply schedRes_intro
    iframe Hie0 Hepc0 Ha00 Ht00 Hk00 Hra0 Htp0 Hcur0 Hsv0 HB0
  · iapply schedRes_intro
    iframe Hie1 Hepc1 Ha01 Ht01 Hk01 Hra1 Htp1 Hcur1 Hsv1 HB1

/-! ## The closed world -/

/-- **Safety** of every program of the kernel (`LockCode P sw`) whose switch at `sw` is a switch
point of `Sw` with an implementation (`hlink`): from `lockInit`, however the two harts interleave,
no thread of any reachable configuration is stuck (`LockCode.wp`, `safe_of_wp`). -/
theorem LockCode.safe (hP : LockCode P sw) (hSw : Sw sw)
    (hlink : SwtchLinked 1 coopDec P Sw coopCs lockPay storeN)
    (es' : List (MExpr P)) (σ' : MState) (hsteps : ([.boot], lockInit) -·->ₜₚ* (es', σ')) :
    ∀ e' ∈ es', NotStuck (e', σ') :=
  safe_of_wp (by decide) (fun _ _ => Option.some_ne_none _) (hP.wp hSw hlink) es' σ' hsteps

/-! ## The switch as the `swtch` instruction -/

/-- The address of the `swtch` instruction, between `acquire` and `yield`. -/
abbrev aLockSwtch : Nat := 33

/-- The code of the kernel with the switch as the `swtch` instruction: the scheduler, `acquire`,
`swtch`, `yield`, `forkret`, the body. -/
def lockCode : List (Nat × Instr) :=
  schedCode aLockSwtch ++ acquireCode ++ [(aLockSwtch, .swtch)] ++ yieldCode aLockSwtch ++
    forkretCode ++ bodyCode

/-- The program of the kernel. Interrupts stay off, so the trap handler is never used. -/
def lockProg : Program where
  instr a := List.lookup a lockCode
  tvec := 0

/-- The program is one of the kernel, with the switch at `aLockSwtch`. -/
theorem lockProg_code : LockCode lockProg aLockSwtch where
  sched := by unfold Contains; decide
  acquire := by unfold Contains; decide
  yield := by unfold Contains; decide
  forkret := by unfold Contains; decide
  body := by unfold Contains; decide

/-- The switch of the program is the `swtch` instruction at `aLockSwtch`. -/
theorem lockProg_swtch : IsSwtch lockProg aLockSwtch := by decide

/-- **The kernel is safe.** From `lockInit`, however the two harts interleave, no thread of any
reachable configuration is stuck. -/
theorem lock_safe (es' : List (MExpr lockProg)) (σ' : MState)
    (hsteps : ([.boot], lockInit) -·->ₜₚ* (es', σ')) : ∀ e' ∈ es', NotStuck (e', σ') :=
  lockProg_code.safe lockProg_swtch swtch_linked es' σ' hsteps

/-! ## The switch as a routine -/

/-- The address of the switch routine: after the body. -/
abbrev aLockRoutine : Nat := 57

/-- The code of the kernel with the switch as the routine at `aLockRoutine`. -/
def lockRoutineCode : List (Nat × Instr) :=
  schedCode aLockRoutine ++ acquireCode ++ yieldCode aLockRoutine ++ forkretCode ++ bodyCode ++
    routineCode aLockRoutine

/-- The program of the kernel with the switch as a routine. Interrupts stay off. -/
def lockRoutineProg : Program where
  instr a := List.lookup a lockRoutineCode
  tvec := 0

/-- The program is one of the kernel, with the switch at `aLockRoutine`. -/
theorem lockRoutineProg_code : LockCode lockRoutineProg aLockRoutine where
  sched := by unfold Contains; decide
  acquire := by unfold Contains; decide
  yield := by unfold Contains; decide
  forkret := by unfold Contains; decide
  body := by unfold Contains; decide

/-- The entry of the routine is at `aLockRoutine`. -/
theorem lockRoutineProg_routine : RoutineAt lockRoutineProg aLockRoutine :=
  RoutineAt.of_contains (by unfold Contains; decide)

/-- **The kernel with the switch as a routine is safe.** From `lockInit`, however the two harts
interleave, no thread of any reachable configuration of `lockRoutineProg` is stuck. -/
theorem lockRoutine_safe (es' : List (MExpr lockRoutineProg)) (σ' : MState)
    (hsteps : ([.boot], lockInit) -·->ₜₚ* (es', σ')) : ∀ e' ∈ es', NotStuck (e', σ') :=
  lockRoutineProg_code.safe lockRoutineProg_routine routine_linked es' σ' hsteps

end LockSched
end NoStepIndex.Kernel

end

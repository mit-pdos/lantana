import NoStepIndex.Examples.Kernel.Sched

/-! # xv6's `p->lock`, held across the context switch

On the layout of `Examples/Kernel/Sched.lean`, with payloads built from its own, at the ranks
`I := Nat` with the context store of `Examples/Kernel/Store.lean` unchanged at rank `b := 1`;
every other invariant has rank `0`, and interrupts stay off. As there, every specification holds
for every program `P` that contains its code (`Contains P code`), all switch points `Sw` with the
address `sw` of the switch that the code calls (`Sw sw`), all contexts and payloads that agree
with the lock's (`LockCtx cs Pay`), and all labels `U` and decoders `D`. Nothing names the code at
`sw`.

The lock of a process is acquired on one side of a switch and released on the other, as in xv6:

* `yield` acquires the lock of the running process, marks it runnable, and switches to the
  scheduler of its hart; resumed (by a scheduler that holds the lock), it releases the lock and
  returns.
* the scheduler, for each process, acquires its lock; if the process is runnable, it marks it
  running, names it in `curAddr h` and switches to it; resumed (by that process, which holds its
  own lock), it releases that process's lock. Otherwise it releases the lock.
* a process's first run starts at `forkret` (`Examples/Kernel/LockKernel.lean`), which releases the
  lock that the scheduler took before switching to it.

**The layout** is that of `Sched.lean` (`sctxAddr`, `curAddr`, `stateAddr`, `ctxAddr`), with the
lock cell `lockAddr p = 60 + p` (`0` free, `1` held) and the cell `retAddr p = 70 + p` where
`yield` keeps its caller's return address across the switch (which saves `ra` only).

**The code**, calling the switch at `sw`. `acquire` (`acquireCode`, at `30`) is one subroutine:
the process in `k0`, a spin loop on `casi a0 k0 60 0 1`, then `ret`; `yield` and the scheduler
call it with `jal`. The release is the segment `li a0 0; store a0 k0 60` (`releaseCode a`), at
three places. `yield` (`yieldCode sw`, at `34`) keeps `ra` in `retAddr p`, calls `acquire`, marks
the process runnable, and calls the switch from the process's context to the scheduler's; resumed,
it releases the lock and returns. The scheduler (`schedCode sw`) is `tryCode 0 0 15 sw` and
`tryCode 1 15 0 sw`, for ever. `yield`, `forkret` and the body find the running process by loading
`curAddr h` (as xv6's `myproc()` reads `c->proc`), and the scheduler, resumed, loads it back into
`k0` (which the switch does not keep) before the release.

**The protocol.** The lock invariant of `p` (`lockInv`, rank `0`):
`∃ v, [lockAddr p] ↦ v ∗ (⌜v = 0⌝ ∗ stBody p ∨ ⌜v = 1⌝)`. A free lock holds the body of the state
invariant of `Sched.lean`, `stBody p`: the state cell of `p`, and the token `tokA (ctxAddr p)` (the
right to resume `p`) while `p` is runnable. It holds the token of `p`'s context, not its record,
which is in the store. Whoever holds the lock holds `stBody p`, and so the held lock crosses the
switch in the payloads:

* `lockProcPay p h`, the payload of process `p` resumed on hart `h` (by a scheduler): the cells and
  tokens of `procPay p h` with only half of the cell `curAddr h` naming `p` (`curHalf h p`, in
  `lockProcBase p h`), and `stBody p`, which the scheduler builds from the state set to running.
  While it runs, `p` holds `lockProcRun p h` (the same, with its save cell and `tokB`, as
  `procRun`, without the lock's resource); a half is enough to read `curAddr h`
  (`step_load_frac` of `Rules.lean`).
* `lockSchedPay h' h`, the payload of the scheduler of `h'` resumed on `h` (by a yielding process):
  as `schedPay`, but a process `p` comes with its half of `curAddr h` and `stBody p` instead of
  the whole cell and the token alone. The yielding process builds it in the payload wand of
  `swtchSpec`, from its half, the state set to runnable and the token `tokA (ctxAddr p)` that the
  switch hands back.

`LockCtx cs Pay` is `KernelCtx cs Pay lockProcPay lockSchedPay`.

**Why the released lock is the dispatched process's.** A payload `Pay c h` depends on the resumed
context and the hart, not on who resumes it, so the scheduler's payload cannot name the process
`p₀` that the scheduler dispatched; the resumer chooses the `p` of `lockSchedPay`. The cell
`curAddr h` ties the two: before the switch to `p₀`, the scheduler writes `p₀` to it and splits it
in two halves (`HeapG.pointsTo_split`), one in `p₀`'s payload and one in the frame of its own
parked continuation, which the switch keeps whatever the resumer is. Resumed with `∃ p, curHalf h p
∗ stBody p`, the scheduler combines the half it kept with the half it receives
(`HeapG.pointsTo_combine`): their values agree, so `p = p₀`, and the two halves make the whole
cell again. It releases the lock of `p₀` with the resource of `p₀`: which process that is comes
from what the scheduler kept across the switch, not from a value the resumer chose, and no
resumer can give a half of `curAddr h` that names another process.

**The specifications** are stated at the pair `(gwp g g, gwp r g)` of the client rules
(`gwp_hstep`, `gwp_hsw`), for all hypotheses `r` (usable at once) and `g` (usable after a step):
from its resources and a continuation in `gwp … g g`, the code is in `gwp … r g`. The spin loop of
`acquire` is closed by coinduction (`gwp_cofix`) whatever `r` and `g` are, so one specification
serves every caller: a process at its loop head (`g` its loop head, under `pwp_pcoind`), the
scheduler at its loop head, and code with no hypothesis (`r = g = ⊥`, which is `kwp`). A pair
`(V, W)` as in `Sched.lean` cannot hold the loop, as an arbitrary pair has no coinduction
principle; both pairs used there are covered by this one (`Rules.lean`).

* `acquire_spec` and `release_spec`, against any interface;
* `yield_spec`, in continuation-passing style: at `yield` on hart `h` with the return address in
  `ra`, the resources of process `p` running on `h` (`lockProcRun p h`), its return cell and its
  lock invariant, and a continuation that resumes at the return address with the same resources
  on any hart `h'`;
* `try_spec` and `sched_spec`, the scheduler. -/

noncomputable section

namespace NoStepIndex.Kernel
namespace LockSched
open Iris BI Iris.ProofMode Registry BigSepL
open Iris.ProgramLogic Iris.ProgramLogic.Language Language.Notation PrimStep

/-! ## The layout and the code -/

/-- The lock cell of process `p`: `0` free, `1` held. -/
abbrev lockAddr (p : Nat) : Nat := p + 60

/-- The cell where `yield` keeps the return address of its caller, process `p`. -/
abbrev retAddr (p : Nat) : Nat := p + 70

/-- The address of `acquire`. -/
abbrev aAcquire : Nat := 30

/-- The address of `yield`. -/
abbrev aYield : Nat := 34

/-- `acquire`: the lock of the process in `k0`, by a spin loop on `casi`; returns to `ra`. -/
def acquireCode : List (Nat × Instr) :=
  [(30, .casi .a0 .k0 60 0 1), (31, .beqz .a0 aAcquire), (32, .ret)]

/-- The release of the lock of the process in `k0`, at the address `a`. -/
def releaseCode (a : Nat) : List (Nat × Instr) := [(a, .li .a0 0), (a + 1, .store .a0 .k0 60)]

/-- `yield`, calling the switch at `sw`: keep the return address, acquire the lock of the running
process, mark it runnable, switch to the hart's scheduler; resumed at `42`, release the lock and
return. -/
def yieldCode (sw : Nat) : List (Nat × Instr) :=
  [(34, .load .k0 .tp 1), (35, .store .ra .k0 70), (36, .jal aAcquire), (37, .li .a0 0),
    (38, .store .a0 .k0 20), (39, .addi .a0 .k0 30), (40, .addi .t0 .tp 0), (41, .jal sw),
    (42, .load .k0 .tp 1)] ++ releaseCode 43 ++ [(45, .load .ra .k0 70), (46, .ret)]

/-- One attempt of the scheduler at process `p`, at the address `base`, calling the switch at
`sw`: acquire the lock of `p`; if `p` is runnable, mark it running, name it in `curAddr h`, switch
to it, and when resumed load the process named by `curAddr h`; release the lock of the process in
`k0`; go on at `next`. -/
def tryCode (p base next sw : Nat) : List (Nat × Instr) :=
  [(base, .li .k0 p), (base + 1, .jal aAcquire), (base + 2, .load .a0 .k0 20),
    (base + 3, .beqz .a0 (base + 5)), (base + 4, .j (base + 12)), (base + 5, .li .a0 1),
    (base + 6, .store .a0 .k0 20), (base + 7, .store .k0 .tp 1), (base + 8, .addi .t0 .k0 30),
    (base + 9, .addi .a0 .tp 0), (base + 10, .jal sw), (base + 11, .load .k0 .tp 1)] ++
    releaseCode (base + 12) ++ [(base + 14, .j next)]

/-- The scheduler, calling the switch at `sw`: process `0` (at `0`), then process `1` (at `15`),
for ever. -/
def schedCode (sw : Nat) : List (Nat × Instr) := tryCode 0 aSched 15 sw ++ tryCode 1 15 aSched sw

variable {U : Type → Type} {D : (r : Nat) → U (Carrier KBase U r) → KProp Nat U}
  {P : Program} {Sw : Nat → Prop} {sw : Nat} {cs : List Nat} {Pay : Nat → Nat → KProp Nat U}

/-! ## The lock invariants -/

/-- The state invariant's body of a running process. -/
theorem stBody_running {p : Nat} : Cell.mem (stateAddr p) ↦ₘ 1 ⊢ stBody (U := U) p := by
  unfold stBody
  iintro Hs
  iexists 1
  iframe Hs
  iright
  ipureintro; rfl

/-- The state invariant's body of a runnable process, with the right to resume it. -/
theorem stBody_runnable {p : Nat} :
    iprop(Cell.mem (stateAddr p) ↦ₘ 0 ∗ tokA (ctxAddr p)) ⊢ stBody (U := U) p := by
  unfold stBody
  iintro ⟨Hs, HA⟩
  iexists 0
  iframe Hs
  ileft
  iframe HA
  ipureintro; rfl

/-- The state invariant's body, unfolded. -/
theorem stBody_elim {p : Nat} :
    stBody (U := U) p ⊢
      iprop(∃ s, Cell.mem (stateAddr p) ↦ₘ s ∗ (⌜s = 0⌝ ∗ tokA (ctxAddr p) ∨ ⌜s = 1⌝)) :=
  .rfl

/-- The state invariant's body is exclusive: it owns the state cell. -/
theorem stBody_exclusive (p : Nat) : stBody (U := U) p ∗ stBody p ⊢ False := by
  iintro ⟨H, H'⟩
  icases stBody_elim $$ H with ⟨%s, Hs, -⟩
  icases stBody_elim $$ H' with ⟨%s', Hs', -⟩
  iapply HeapG.pointsTo_exclusive (l := Cell.mem (stateAddr p))
  isplitl [Hs]
  · iexact Hs
  · iexact Hs'

/-- The body of the lock invariant of process `p`: its lock cell, free with the body of `p`'s
state invariant, or held. -/
def lockBody (p : Nat) : KProp Nat U :=
  iprop(∃ v, Cell.mem (lockAddr p) ↦ₘ v ∗ (⌜v = 0⌝ ∗ stBody p ∨ ⌜v = 1⌝))

/-- The body of a lock invariant has rank `0`. -/
instance hasRank_lockBody (p : Nat) : HasRank (lockBody (U := U) p) 0 :=
  ⟨Fits.exists fun _ => (fits_pointsTo 0 _ _).sep
    (((fits_pure 0 _).sep (hasRank_stBody p).fits).or (fits_pure 0 _))⟩

/-- The lock invariant of process `p`, at rank `0`, in the namespace `Nlk`. -/
abbrev lockInv (Nlk : Name → Prop) (p : Nat) : KProp Nat U := invP Nlk (lockBody (U := U) p)

/-- Allocation of a lock invariant over a domain that contains its names. -/
theorem lockInv_alloc {Nlk : Name → Prop} (hN : ∀ l : List Name, ∃ i, i ∉ l ∧ Nlk i)
    {S E : NSet (IName Nat)} (hS : NSet.Subset (nspace (0 : Nat) Nlk) S) (p : Nat) :
    iprop(∃ v, Cell.mem (lockAddr p) ↦ₘ v ∗ (⌜v = 0⌝ ∗ stBody p ∨ ⌜v = 1⌝)) ⊢
      fupd S (dec D) E E (lockInv (U := U) Nlk p) :=
  invP_alloc (D := D) (P := lockBody p) hN hS

/-- The accessor of a lock invariant inside thread code, at the mask `cut 1`. -/
theorem lockInv_acc {Nlk : Name → Prop} {p : Nat} :
    lockInv (U := U) Nlk p ⊢ fupd (cut 1) (dec D) (cut 1) (NSet.diff (cut 1) (nspace 0 Nlk))
      iprop((∃ v, Cell.mem (lockAddr p) ↦ₘ v ∗ (⌜v = 0⌝ ∗ stBody p ∨ ⌜v = 1⌝)) ∗
        ((∃ v, Cell.mem (lockAddr p) ↦ₘ v ∗ (⌜v = 0⌝ ∗ stBody p ∨ ⌜v = 1⌝)) -∗
          fupd (cut 1) (dec D) (NSet.diff (cut 1) (nspace 0 Nlk)) (cut 1) emp)) :=
  invP_acc (D := D) (P := lockBody p) (nspace_zero_subset_cut_one Nlk)
    (nspace_zero_subset_cut_one Nlk)

/-! ## `acquire` and the release -/

variable {Nlk : Name → Prop} {J : Iface (KProp Nat U) (IName Nat) (MExpr P) Empty}
  {r g : KCfg Nat U P → KProp Nat U}

variable (D J Nlk g) in
/-- The loop head of `acquire` on hart `h`, for the process `p` in `k0`, the return address `ret`
in `ra` and the caller's continuation at the guarded hypothesis `g`, which gets the lock's
resource. -/
abbrev acquireHead (p h ret : Nat) (Φ : Empty → KProp Nat U) : KCfg Nat U P → KProp Nat U :=
  fun a => iprop(⌜a = (cut 1, .run h, Φ)⌝ ∗ Cell.pc h ↦ₘ aAcquire ∗ Cell.ie h ↦ₘ 0 ∗
    (∃ v, Cell.reg h .a0 ↦ₘ v) ∗ Cell.reg h .k0 ↦ₘ p ∗ Cell.reg h .ra ↦ₘ ret ∗ lockInv Nlk p ∗
    (Cell.pc h ↦ₘ ret -∗ Cell.ie h ↦ₘ 0 -∗ Cell.reg h .a0 ↦ₘ 1 -∗ Cell.reg h .k0 ↦ₘ p -∗
      Cell.reg h .ra ↦ₘ ret -∗ stBody p -∗ gwp (cut 1) (dec D) J g g (cut 1) (.run h) Φ))

/-- **`acquire`**, against any interface, at all hypotheses `r` and `g`: hart `h` at `acquire`
with the process `p` in `k0`, the return address `ret` in `ra` and the lock invariant of `p`; the
continuation, at `g`, resumes at `ret` with `a0 = 1` and the lock's resource `stBody p`. By
coinduction on the loop head (`gwp_cofix`): the `casi` takes the lock (then `acquire` returns to
the continuation, at `g`, which the coinduction hypothesis contains) or finds it held (then the loop
head comes back, which the coinduction hypothesis contains too). -/
theorem acquire_spec (hP : Contains P acquireCode) {p h ret : Nat} {Φ : Empty → KProp Nat U} :
    iprop(Cell.pc h ↦ₘ aAcquire ∗ Cell.ie h ↦ₘ 0 ∗ (∃ v, Cell.reg h .a0 ↦ₘ v) ∗
      Cell.reg h .k0 ↦ₘ p ∗ Cell.reg h .ra ↦ₘ ret ∗ lockInv Nlk p ∗
      (Cell.pc h ↦ₘ ret -∗ Cell.ie h ↦ₘ 0 -∗ Cell.reg h .a0 ↦ₘ 1 -∗ Cell.reg h .k0 ↦ₘ p -∗
        Cell.reg h .ra ↦ₘ ret -∗ stBody p -∗ gwp (cut 1) (dec D) J g g (cut 1) (.run h) Φ)) ⊢
      gwp (cut 1) (dec D) J r g (cut 1) (.run h) Φ := by
  have i30 : P.instr 30 = some (.casi .a0 .k0 60 0 1) := hP.get (by simp [acquireCode])
  have i31 : P.instr 31 = some (.beqz .a0 aAcquire) := hP.get (by simp [acquireCode])
  have i32 : P.instr 32 = some .ret := hP.get (by simp [acquireCode])
  refine Entails.trans ?_
    (gwp_cofix (l := acquireHead D Nlk J g p h ret Φ) fun g' hg hl a => ?_)
  · iintro H
    isplitr
    · ipureintro; rfl
    iexact H
  iintro ⟨%ha, Hpc, Hie, ⟨%va, Ha0⟩, Hk0, Hra, #HL, HK⟩
  subst ha
  iapply step_casi_fupd_ex gwp_hstep (v := va) (x := p) (E' := NSet.diff (cut 1) (nspace 0 Nlk))
    i30
  imod lockInv_acc $$ HL with ⟨⟨%m, Hl, Hor⟩, Hclose⟩
  imodintro
  icases Hor with (⟨%hm, Hres⟩ | %hm)
  · -- free: taken
    subst hm
    iexists 0
    iframe Hpc Hie Ha0 Hk0 Hl
    simp only [↓reduceIte]
    iintro ⟨Hpc, Hie, Ha0, Hk0, Hl⟩
    imod Hclose $$ [Hl] with -
    · iexists 1
      iframe Hl
      iright
      ipureintro; rfl
    imodintro
    iapply step_beqz gwp_hstep (v := 1) i31
    iframe Hpc Hie Ha0
    simp only [Nat.one_ne_zero, ↓reduceIte]
    iintro ⟨Hpc, Hie, Ha0⟩
    iapply step_ret gwp_hstep (r := ret) i32
    iframe Hpc Hie Hra
    iintro ⟨Hpc, Hie, Hra⟩
    iapply gwp_hyp_mono hg hg
    iapply HK $$ Hpc Hie Ha0 Hk0 Hra Hres
  · -- held: spin
    subst hm
    iexists 1
    iframe Hpc Hie Ha0 Hk0 Hl
    simp only [Nat.one_ne_zero, ↓reduceIte]
    iintro ⟨Hpc, Hie, Ha0, Hk0, Hl⟩
    imod Hclose $$ [Hl] with -
    · iexists 1
      iframe Hl
      iright
      ipureintro; rfl
    imodintro
    iapply step_beqz gwp_hstep (v := 0) i31
    iframe Hpc Hie Ha0
    simp only [↓reduceIte]
    iintro ⟨Hpc, Hie, Ha0⟩
    iapply gwp_base
    iapply hl
    isplitr
    · ipureintro; rfl
    iframe Hpc Hie Hk0 Hra HL HK
    iexists 0
    iexact Ha0

/-- **The release** of the lock of the process `p` in `k0`, at the address `a`, against any
interface, at all hypotheses `r` and `g`: with the lock's resource `stBody p`, the lock invariant
is opened around the `store`, which finds the lock held (the resource is exclusive,
`stBody_exclusive`) and puts the resource back. -/
theorem release_spec {a : Nat} (hP : Contains P (releaseCode a)) {p h : Nat}
    {Φ : Empty → KProp Nat U} :
    iprop(Cell.pc h ↦ₘ a ∗ Cell.ie h ↦ₘ 0 ∗ (∃ v, Cell.reg h .a0 ↦ₘ v) ∗ Cell.reg h .k0 ↦ₘ p ∗
      stBody p ∗ lockInv Nlk p ∗
      (Cell.pc h ↦ₘ a + 2 -∗ Cell.ie h ↦ₘ 0 -∗ Cell.reg h .a0 ↦ₘ 0 -∗ Cell.reg h .k0 ↦ₘ p -∗
        gwp (cut 1) (dec D) J g g (cut 1) (.run h) Φ)) ⊢
      gwp (cut 1) (dec D) J r g (cut 1) (.run h) Φ := by
  have i0 : P.instr a = some (.li .a0 0) := hP.get (by simp [releaseCode])
  have i1 : P.instr (a + 1) = some (.store .a0 .k0 60) := hP.get (by simp [releaseCode])
  iintro ⟨Hpc, Hie, ⟨%va, Ha0⟩, Hk0, Hres, #HL, HK⟩
  iapply step_li gwp_hstep (v := va) i0
  iframe Hpc Hie Ha0
  iintro ⟨Hpc, Hie, Ha0⟩
  iapply step_store_fupd_ex gwp_hstep (v := 0) (x := p) (E' := NSet.diff (cut 1) (nspace 0 Nlk))
    i1
  imod lockInv_acc $$ HL with ⟨⟨%m, Hl, Hor⟩, Hclose⟩
  icases Hor with (⟨%hm, Hres'⟩ | %hm)
  · iexfalso
    iapply stBody_exclusive p
    isplitl [Hres]
    · iexact Hres
    · iexact Hres'
  imodintro
  iexists m
  iframe Hpc Hie Ha0 Hk0 Hl
  iintro ⟨Hpc, Hie, Ha0, Hk0, Hl⟩
  imod Hclose $$ [Hl Hres] with -
  · iexists 0
    iframe Hl
    ileft
    iframe Hres
    ipureintro; rfl
  imodintro
  iapply HK $$ Hpc Hie Ha0 Hk0

/-! ## The payloads -/

/-- Half of the cell `curAddr h`, naming the process `p`: the scheduler of hart `h` keeps one half
in the frame of its parked continuation while `p` runs on `h`, and `p` holds the other. -/
abbrev curHalf (h p : Nat) : KProp Nat U := Cell.mem (curAddr h) ↦ₘ{(1 : Qp).half} p

/-- The cells and tokens of process `p` on hart `h`: as `procPay` of `Sched.lean` (the hart's
interrupt flag, `epc`, scratch registers, `tp`, and the right to switch back to the hart's
scheduler), with half of the cell `curAddr h` naming `p` (`curHalf h p`) instead of the whole. -/
abbrev lockProcBase (p h : Nat) : KProp Nat U :=
  iprop(⌜h < 2⌝ ∗ Cell.ie h ↦ₘ 0 ∗ (∃ e, Cell.epc h ↦ₘ e) ∗ (∃ v, Cell.reg h .a0 ↦ₘ v) ∗
    (∃ v, Cell.reg h .t0 ↦ₘ v) ∗ (∃ v, Cell.reg h .k0 ↦ₘ v) ∗ Cell.reg h .tp ↦ₘ sctxAddr h ∗
    curHalf h p ∗ tokA (sctxAddr h))

/-- The payload of process `p` resumed on hart `h`, by the scheduler that dispatched it and holds
its lock: its cells and tokens with half of `curAddr h` (`lockProcBase`), and the lock's
resource. -/
abbrev lockProcPay (p h : Nat) : KProp Nat U := iprop(lockProcBase p h ∗ stBody p)

/-- The resources of process `p` running on hart `h`: its cells and tokens with half of
`curAddr h` (`lockProcBase`), its save cell, and `tokB` (as `procRun` of `Sched.lean`, with the
half). -/
abbrev lockProcRun (p h : Nat) : KProp Nat U :=
  iprop(lockProcBase p h ∗ (∃ v, Cell.mem (ctxAddr p) ↦ₘ v) ∗ tokB (ctxAddr p))

/-- The payload of the scheduler of hart `h'` resumed on hart `h`, by a process that holds its own
lock: `h = h'`, the hart's interrupt flag, `epc`, scratch registers and `tp`, and a process `p`
with its half of `curAddr h` and the lock's resource (which holds the right to resume it). The
scheduler kept the other half of `curAddr h`, which names the process it dispatched: by agreement,
`p` is that process. -/
abbrev lockSchedPay (h' h : Nat) : KProp Nat U :=
  iprop(⌜h = h'⌝ ∗ Cell.ie h ↦ₘ 0 ∗ (∃ e, Cell.epc h ↦ₘ e) ∗ (∃ v, Cell.reg h .a0 ↦ₘ v) ∗
    (∃ v, Cell.reg h .t0 ↦ₘ v) ∗ (∃ v, Cell.reg h .k0 ↦ₘ v) ∗ Cell.reg h .tp ↦ₘ sctxAddr h ∗
    ∃ p, curHalf h p ∗ stBody p)

/-- The interrupt flag of a running process: taken out of its resources and put back. -/
theorem lockProcRun_ie {p h : Nat} :
    lockProcRun (U := U) p h ⊢ iprop(Cell.ie h ↦ₘ 0 ∗ (Cell.ie h ↦ₘ 0 -∗ lockProcRun p h)) := by
  iintro ⟨⟨%hh, Hie, Hrest⟩, Hctx, HB⟩
  iframe Hie
  iintro Hie
  isplitl [Hie Hrest]
  · isplitr
    · ipureintro; exact hh
    isplitl [Hie]
    · iexact Hie
    · iexact Hrest
  isplitl [Hctx]
  · iexact Hctx
  · iexact HB

/-- The resources of a running process, from its cells, its half of `curAddr h` and its
tokens. -/
theorem lockProcRun_intro {p h va vk : Nat} (hh : h < 2) :
    iprop(Cell.ie h ↦ₘ 0 ∗ (∃ e, Cell.epc h ↦ₘ e) ∗ Cell.reg h .a0 ↦ₘ va ∗
      Cell.reg h .k0 ↦ₘ vk ∗ Cell.reg h .tp ↦ₘ sctxAddr h ∗ curHalf h p ∗
      (∃ v, Cell.reg h .t0 ↦ₘ v) ∗ tokA (sctxAddr h) ∗ (∃ v, Cell.mem (ctxAddr p) ↦ₘ v) ∗
      tokB (ctxAddr p)) ⊢ lockProcRun (U := U) p h := by
  iintro ⟨Hie, Hepc, Ha0, Hk0, Htp, Hcur, Ht0, HAs, Hctx, HB⟩
  isplitl [Hie Hepc Ha0 Hk0 Htp Hcur Ht0 HAs]
  · isplitr
    · ipureintro; exact hh
    isplitl [Hie]
    · iexact Hie
    isplitl [Hepc]
    · iexact Hepc
    isplitl [Ha0]
    · iexists va; iexact Ha0
    isplitl [Ht0]
    · iexact Ht0
    isplitl [Hk0]
    · iexists vk; iexact Hk0
    isplitl [Htp]
    · iexact Htp
    isplitl [Hcur]
    · iexact Hcur
    · iexact HAs
  isplitl [Hctx]
  · iexact Hctx
  · iexact HB

/-- The state invariant's body fits at every rank. -/
theorem fits_stBody (r p : Nat) : Fits r (stBody (U := U) p) :=
  (hasRank_stBody p).fits.mono (Nat.zero_le r)

/-- The state invariant's body is an atom of `fits_tac`: it fits by `fits_stBody`. -/
local macro_rules | `(tactic| fits_atom) => `(tactic| exact fits_stBody _ _)

/-- The payload of a process fits at every rank. -/
theorem fits_lockProcPay (r p h : Nat) : Fits r (lockProcPay (U := U) p h) := by fits_tac

/-- The payload of a scheduler fits at every rank. -/
theorem fits_lockSchedPay (r h' h : Nat) : Fits r (lockSchedPay (U := U) h' h) := by fits_tac

/-- The contexts and payloads of a kernel with this scheduler: those of `Sched.lean`
(`KernelCtx`), with the payloads `lockProcPay` and `lockSchedPay`. -/
abbrev LockCtx (cs : List Nat) (Pay : Nat → Nat → KProp Nat U) : Prop :=
  KernelCtx cs Pay lockProcPay lockSchedPay

/-! ## `yield` -/

/-- **`yield`**, in continuation-passing style, at all hypotheses `r` and `g`: at `yield` on hart
`h` with the return address `ret` in `ra`, the resources of process `p` running on `h` (with its
half of `curAddr h`), its return cell and its lock invariant, and a continuation at `g` that
resumes at `ret` on any hart `h'` with the same resources, the configuration is in `gwp … r g`.
In between: `curAddr h` read from the half (`step_load_frac`), `acquire`, the state set to
runnable, the switch to the scheduler of `h` with the half of `curAddr h` and the lock's resource
(the state and the token that the switch hands back) in its payload; resumed with a half of the
new hart's `curAddr` and the lock's resource in its own payload, the release. Of the switch, only
that `yield` calls a switch point (`hSw`) is used. -/
theorem yield_spec (hP : Contains P (yieldCode sw)) (hacq : Contains P acquireCode) (hSw : Sw sw)
    (hK : LockCtx cs Pay) {p h ret : Nat} (hp : p < 2) {Φ : Empty → KProp Nat U} :
    iprop(Cell.pc h ↦ₘ aYield ∗ Cell.reg h .ra ↦ₘ ret ∗ lockProcRun p h ∗
      (∃ v, Cell.mem (retAddr p) ↦ₘ v) ∗ lockInv Nlk p ∗
      ∀ h', Cell.pc h' ↦ₘ ret -∗ Cell.reg h' .ra ↦ₘ ret -∗ lockProcRun p h' -∗
        (∃ v, Cell.mem (retAddr p) ↦ₘ v) -∗
        gwp (cut 1) (dec D) (storeIface 1 D P Sw cs Pay) g g (cut 1) (.run h') Φ) ⊢
      gwp (cut 1) (dec D) (storeIface 1 D P Sw cs Pay) r g (cut 1) (.run h) Φ := by
  have i34 : P.instr 34 = some (.load .k0 .tp 1) := hP.get (by simp [yieldCode])
  have i35 : P.instr 35 = some (.store .ra .k0 70) := hP.get (by simp [yieldCode])
  have i36 : P.instr 36 = some (.jal aAcquire) := hP.get (by simp [yieldCode])
  have i37 : P.instr 37 = some (.li .a0 0) := hP.get (by simp [yieldCode])
  have i38 : P.instr 38 = some (.store .a0 .k0 20) := hP.get (by simp [yieldCode])
  have i39 : P.instr 39 = some (.addi .a0 .k0 30) := hP.get (by simp [yieldCode])
  have i40 : P.instr 40 = some (.addi .t0 .tp 0) := hP.get (by simp [yieldCode])
  have i41 : P.instr 41 = some (.jal sw) := hP.get (by simp [yieldCode])
  have i42 : P.instr 42 = some (.load .k0 .tp 1) := hP.get (by simp [yieldCode])
  have i45 : P.instr 45 = some (.load .ra .k0 70) := hP.get (by simp [yieldCode])
  have i46 : P.instr 46 = some .ret := hP.get (by simp [yieldCode])
  have hrel : Contains P (releaseCode 43) := fun x hx => hP x (by simp [yieldCode, hx])
  iintro ⟨Hpc, Hra,
    ⟨⟨%hh, Hie, Hepc, ⟨%va, Ha0⟩, ⟨%vt, Ht0⟩, ⟨%vk, Hk0⟩, Htp, Hcur, HAs⟩, Hctx, HB⟩,
    ⟨%w, Hret⟩, #HL, HK⟩
  -- `load k0 tp 1`: the running process, from its half of `curAddr h`
  iapply step_load_frac gwp_hstep (v := vk) (x := sctxAddr h) (off := 1) (m := p)
    (q := (1 : Qp).half) i34
  iframe Hpc Hie Hk0 Htp Hcur
  iintro ⟨Hpc, Hie, Hk0, Htp, Hcur⟩
  -- `store ra k0 70`: keep the return address
  iapply step_store gwp_hstep (v := ret) (x := p) (off := 70) (m := w) i35
  iframe Hpc Hie Hra Hk0 Hret
  iintro ⟨Hpc, Hie, Hra, Hk0, Hret⟩
  -- `jal acquire`
  iapply step_jal gwp_hstep (r := ret) i36
  iframe Hpc Hie Hra
  iintro ⟨Hpc, Hie, Hra⟩
  iapply acquire_spec hacq (ret := 36 + 1)
  iframe Hpc Hie Hk0 Hra HL
  isplitl [Ha0]
  · iexists _; iexact Ha0
  iintro Hpc Hie Ha0 Hk0 Hra Hres
  icases stBody_elim $$ Hres with ⟨%s, Hs, -⟩
  -- `li a0 0; store a0 k0 20`: runnable
  iapply step_li gwp_hstep (v := 1) i37
  iframe Hpc Hie Ha0
  iintro ⟨Hpc, Hie, Ha0⟩
  iapply step_store gwp_hstep (v := 0) (x := p) (off := 20) (m := s) i38
  iframe Hpc Hie Ha0 Hk0 Hs
  iintro ⟨Hpc, Hie, Ha0, Hk0, Hs⟩
  -- `addi a0 k0 30; addi t0 tp 0`: from `p`'s context to the scheduler's
  iapply step_addi gwp_hstep (v := 0) (x := p) i39
  iframe Hpc Hie Ha0 Hk0
  iintro ⟨Hpc, Hie, Ha0, Hk0⟩
  iapply step_addi gwp_hstep (v := vt) (x := sctxAddr h) i40
  iframe Hpc Hie Ht0 Htp
  iintro ⟨Hpc, Hie, Ht0, Htp⟩
  -- `jal sw`
  iapply step_jal gwp_hstep (r := 36 + 1) i41
  iframe Hpc Hie Hra
  iintro ⟨Hpc, Hie, Hra⟩
  -- the switch, with the held lock in the scheduler's payload
  iapply step_swtch_iface gwp_hsw hSw (hK.mem_proc p hp) (hK.mem_sched h hh)
  iframe Hpc Hie Ha0 Ht0 Hra Hctx HB HAs
  isplitl [Hepc Hk0 Htp Hcur Hs]
  · iintro Hie Ha0 Ht0 HAp
    rw [hK.pay_sched h h hh]
    isplitr
    · ipureintro; rfl
    iframe Hie Hepc Htp
    isplitl [Ha0]
    · iexists _; iexact Ha0
    isplitl [Ht0]
    · iexists _; iexact Ht0
    isplitl [Hk0]
    · iexists _; iexact Hk0
    iexists p
    iframe Hcur
    iapply stBody_runnable
    iframe Hs HAp
  -- resumed on hart `h'`, with a half of `curAddr h'` and the held lock in the process's payload
  iintro %h' Hpc Hra Hctx HB Hpay
  rw [hK.pay_proc p h' hp]
  icases Hpay with ⟨⟨%hh', Hie, Hepc, ⟨%va, Ha0⟩, Ht0, ⟨%vk, Hk0⟩, Htp, Hcur, HAs⟩, Hres⟩
  iapply step_load_frac gwp_hstep (v := vk) (x := sctxAddr h') (off := 1) (m := p)
    (q := (1 : Qp).half) i42
  iframe Hpc Hie Hk0 Htp Hcur
  iintro ⟨Hpc, Hie, Hk0, Htp, Hcur⟩
  iapply release_spec hrel (p := p)
  iframe Hpc Hie Hk0 Hres HL
  isplitl [Ha0]
  · iexists _; iexact Ha0
  iintro Hpc Hie Ha0 Hk0
  -- `load ra k0 70; ret`
  iapply step_load gwp_hstep (v := 41 + 1) (x := p) (off := 70) (m := ret) i45
  iframe Hpc Hie Hra Hk0 Hret
  iintro ⟨Hpc, Hie, Hra, Hk0, Hret⟩
  iapply step_ret gwp_hstep (r := ret) i46
  iframe Hpc Hie Hra
  iintro ⟨Hpc, Hie, Hra⟩
  iapply HK $$ %h' Hpc Hra [Hie Hepc Ha0 Hk0 Htp Hcur Ht0 HAs Hctx HB] [Hret]
  · iapply lockProcRun_intro (va := 0) (vk := p) hh'
    iframe Hie Hepc Ha0 Hk0 Htp Hcur Ht0 HAs HB
    iexists _; iexact Hctx
  · iexists _; iexact Hret

/-! ## The scheduler -/

/-- **One attempt of the scheduler** of hart `h` at process `p` (at the address `base`), at all
hypotheses `r` and `g`: `acquire`; if `p` is runnable, the state set to running, `p` named in
`curAddr h`, the switch to `p` with half of `curAddr h` and the lock's resource in its payload,
the other half kept in the frame of the continuation; resumed (on `h`) with a half of
`curAddr h` naming some `q` and the lock's resource of `q`, the two halves agree (`q = p`,
`HeapG.pointsTo_combine`) and make the whole cell, and `p`'s lock is released with `p`'s
resource; if `p` is running, the release of its lock. Both paths go on at `next` with the
scheduler's resources. -/
theorem try_spec {p base next : Nat} (hP : Contains P (tryCode p base next sw))
    (hacq : Contains P acquireCode) (hSw : Sw sw) (hK : LockCtx cs Pay) {h : Nat} (hp : p < 2)
    (hh : h < 2) {Φ : Empty → KProp Nat U} :
    iprop(Cell.pc h ↦ₘ base ∗ schedRes h ∗ lockInv Nlk 0 ∗ lockInv Nlk 1 ∗
      (Cell.pc h ↦ₘ next -∗ schedRes h -∗
        gwp (cut 1) (dec D) (storeIface 1 D P Sw cs Pay) g g (cut 1) (.run h) Φ)) ⊢
      gwp (cut 1) (dec D) (storeIface 1 D P Sw cs Pay) r g (cut 1) (.run h) Φ := by
  have i0 : P.instr base = some (.li .k0 p) := hP.get (by simp [tryCode])
  have i1 : P.instr (base + 1) = some (.jal aAcquire) := hP.get (by simp [tryCode])
  have i2 : P.instr (base + 2) = some (.load .a0 .k0 20) := hP.get (by simp [tryCode])
  have i3 : P.instr (base + 3) = some (.beqz .a0 (base + 5)) := hP.get (by simp [tryCode])
  have i4 : P.instr (base + 4) = some (.j (base + 12)) := hP.get (by simp [tryCode])
  have i5 : P.instr (base + 5) = some (.li .a0 1) := hP.get (by simp [tryCode])
  have i6 : P.instr (base + 6) = some (.store .a0 .k0 20) := hP.get (by simp [tryCode])
  have i7 : P.instr (base + 7) = some (.store .k0 .tp 1) := hP.get (by simp [tryCode])
  have i8 : P.instr (base + 8) = some (.addi .t0 .k0 30) := hP.get (by simp [tryCode])
  have i9 : P.instr (base + 9) = some (.addi .a0 .tp 0) := hP.get (by simp [tryCode])
  have i10 : P.instr (base + 10) = some (.jal sw) := hP.get (by simp [tryCode])
  have i11 : P.instr (base + 11) = some (.load .k0 .tp 1) := hP.get (by simp [tryCode])
  have i14 : P.instr (base + 14) = some (.j next) := hP.get (by simp [tryCode])
  have hrel : Contains P (releaseCode (base + 12)) := fun x hx => hP x (by simp [tryCode, hx])
  iintro ⟨Hpc, ⟨Hie, ⟨%ve, Hepc⟩, ⟨%va, Ha0⟩, ⟨%vt, Ht0⟩, ⟨%vk, Hk0⟩, ⟨%vr, Hra⟩, Htp,
    ⟨%c, Hcur⟩, ⟨%vs, Hsave⟩, HB⟩, #H0, #H1, HK⟩
  ihave #HL : lockInv (U := U) Nlk p $$ []
  · obtain rfl | rfl : p = 0 ∨ p = 1 := by omega
    · iexact H0
    · iexact H1
  -- `li k0 p; jal acquire`
  iapply step_li gwp_hstep (v := vk) i0
  iframe Hpc Hie Hk0
  iintro ⟨Hpc, Hie, Hk0⟩
  iapply step_jal gwp_hstep (r := vr) i1
  iframe Hpc Hie Hra
  iintro ⟨Hpc, Hie, Hra⟩
  iapply acquire_spec hacq (ret := base + 1 + 1)
  iframe Hpc Hie Hk0 Hra HL
  isplitl [Ha0]
  · iexists _; iexact Ha0
  iintro Hpc Hie Ha0 Hk0 Hra Hres
  icases stBody_elim $$ Hres with ⟨%s, Hs, Hor⟩
  -- `load a0 k0 20`: the state
  iapply step_load gwp_hstep (v := 1) (x := p) (off := 20) (m := s) i2
  iframe Hpc Hie Ha0 Hk0 Hs
  iintro ⟨Hpc, Hie, Ha0, Hk0, Hs⟩
  icases Hor with (⟨%hs, HAp⟩ | %hs)
  · -- runnable: run it
    subst hs
    iapply step_beqz gwp_hstep (v := 0) i3
    iframe Hpc Hie Ha0
    simp only [↓reduceIte]
    iintro ⟨Hpc, Hie, Ha0⟩
    iapply step_li gwp_hstep (v := 0) i5
    iframe Hpc Hie Ha0
    iintro ⟨Hpc, Hie, Ha0⟩
    iapply step_store gwp_hstep (v := 1) (x := p) (off := 20) (m := 0) i6
    iframe Hpc Hie Ha0 Hk0 Hs
    iintro ⟨Hpc, Hie, Ha0, Hk0, Hs⟩
    iapply step_store gwp_hstep (v := p) (x := sctxAddr h) (off := 1) (m := c) i7
    iframe Hpc Hie Hk0 Htp Hcur
    iintro ⟨Hpc, Hie, Hk0, Htp, Hcur⟩
    -- `curAddr h` names `p`: one half for `p`, the other kept across the switch
    icases HeapG.pointsTo_split.1 $$ Hcur with ⟨Hcur, Hkeep⟩
    iapply step_addi gwp_hstep (v := vt) (x := p) i8
    iframe Hpc Hie Ht0 Hk0
    iintro ⟨Hpc, Hie, Ht0, Hk0⟩
    iapply step_addi gwp_hstep (v := 1) (x := sctxAddr h) i9
    iframe Hpc Hie Ha0 Htp
    iintro ⟨Hpc, Hie, Ha0, Htp⟩
    iapply step_jal gwp_hstep (r := base + 1 + 1) i10
    iframe Hpc Hie Hra
    iintro ⟨Hpc, Hie, Hra⟩
    -- the switch, from the scheduler's context to `p`'s, with the held lock in the payload
    iapply step_swtch_iface gwp_hsw hSw (hK.mem_sched h hh) (hK.mem_proc p hp)
      (r := base + 10 + 1)
    iframe Hpc Hie Ha0 Ht0 Hra HB HAp
    isplitl [Hsave]
    · iexists _; iexact Hsave
    isplitl [Hepc Hk0 Htp Hcur Hs]
    · iintro Hie Ha0 Ht0 HAs
      rw [hK.pay_proc p h hp]
      isplitr [Hs]
      · isplitr
        · ipureintro; exact hh
        iframe Hie Htp Hcur HAs
        isplitl [Hepc]
        · iexists _; iexact Hepc
        isplitl [Ha0]
        · iexists _; iexact Ha0
        isplitl [Ht0]
        · iexists _; iexact Ht0
        · iexists _; iexact Hk0
      · iapply stBody_running
        iexact Hs
    -- resumed on `h`, with a half of `curAddr h` and the lock's resource of a process `q`
    iintro %h' Hpc Hra Hsave HB Hpay
    rw [hK.pay_sched h h' hh]
    icases Hpay with ⟨%e, Hie, ⟨%ve, Hepc⟩, ⟨%va, Ha0⟩, ⟨%vt, Ht0⟩, ⟨%vk, Hk0⟩, Htp,
      ⟨%q, Hcurq, Hresq⟩⟩
    subst e
    -- the kept half names `p`: by agreement `q = p`, and the halves make the whole cell
    icases HeapG.pointsTo_combine (Iris.Qp.half_add_half 1) $$ [Hkeep Hcurq] with ⟨Hcur, %hq⟩
    · isplitl [Hkeep]
      · iexact Hkeep
      · iexact Hcurq
    subst hq
    iapply step_load gwp_hstep (v := vk) (x := sctxAddr h') (off := 1) (m := p) i11
    iframe Hpc Hie Hk0 Htp Hcur
    iintro ⟨Hpc, Hie, Hk0, Htp, Hcur⟩
    iapply release_spec hrel (p := p)
    iframe Hpc Hie Hk0 Hresq HL
    isplitl [Ha0]
    · iexists _; iexact Ha0
    iintro Hpc Hie Ha0 Hk0
    iapply step_j gwp_hstep i14
    iframe Hpc Hie
    iintro ⟨Hpc, Hie⟩
    iapply HK $$ Hpc
    iapply schedRes_intro
    iframe Hie Hepc Ha0 Ht0 Hk0 Hra Htp Hcur Hsave HB
  · -- running: release
    subst hs
    iapply step_beqz gwp_hstep (v := 1) i3
    iframe Hpc Hie Ha0
    simp only [Nat.one_ne_zero, ↓reduceIte]
    iintro ⟨Hpc, Hie, Ha0⟩
    iapply step_j gwp_hstep i4
    iframe Hpc Hie
    iintro ⟨Hpc, Hie⟩
    iapply release_spec hrel (p := p)
    iframe Hpc Hie Hk0 HL
    isplitl [Ha0]
    · iexists _; iexact Ha0
    isplitl [Hs]
    · iapply stBody_running
      iexact Hs
    iintro Hpc Hie Ha0 Hk0
    iapply step_j gwp_hstep i14
    iframe Hpc Hie
    iintro ⟨Hpc, Hie⟩
    iapply HK $$ Hpc
    iapply schedRes_intro
    iframe Hie Hepc Ha0 Ht0 Hk0 Hra Htp Hcur Hsave HB

/-- The loop head of the scheduler: hart `h` (one of the two) at the loop, with the scheduler's
resources and the two lock invariants. -/
abbrev schedHyp (Nlk : Name → Prop) : KCfg Nat U P → KProp Nat U := fun a =>
  iprop(∃ h, ⌜a.1 = cut 1 ∧ a.2.1 = .run h ∧ h < 2⌝ ∗ Cell.pc h ↦ₘ aSched ∗ schedRes h ∗
    lockInv Nlk 0 ∗ lockInv Nlk 1)

/-- One round of the scheduler: process `0`, then process `1`, back to the loop head
(`try_spec` at `(⊥, schedHyp)`, then at `(schedHyp, schedHyp)`). -/
theorem schedHyp_pwp (hP : Contains P (schedCode sw)) (hacq : Contains P acquireCode)
    (hSw : Sw sw) (hK : LockCtx cs Pay) (a : KCfg Nat U P) :
    schedHyp Nlk a ⊢
      pwp (cut 1) (dec D) (storeIface 1 D P Sw cs Pay) (schedHyp Nlk) a.1 a.2.1 a.2.2 := by
  obtain ⟨E, e, Φ⟩ := a
  have h0 : Contains P (tryCode 0 aSched 15 sw) := fun x hx => hP x (by simp [schedCode, hx])
  have h1 : Contains P (tryCode 1 15 aSched sw) := fun x hx => hP x (by simp [schedCode, hx])
  iintro ⟨%h, %ha, Hpc, Hres, #H0, #H1⟩
  obtain ⟨rfl, rfl, hh⟩ := ha
  iapply try_spec h0 hacq hSw hK Nat.zero_lt_two hh
  iframe Hpc Hres H0 H1
  iintro Hpc Hres
  iapply try_spec h1 hacq hSw hK Nat.one_lt_two hh
  iframe Hpc Hres H0 H1
  iintro Hpc Hres
  iapply gwp_base
  iexists h
  iframe Hpc Hres H0 H1
  ipureintro; exact ⟨rfl, rfl, hh⟩

/-- **The scheduler.** On hart `h` (one of the two) at the loop, from the scheduler's resources
and the two lock invariants, the thread is safe against the store's interface, for every program
whose scheduler calls the switch at a switch point (`hSw`). -/
theorem sched_spec (hP : Contains P (schedCode sw)) (hacq : Contains P acquireCode) (hSw : Sw sw)
    (hK : LockCtx cs Pay) {h : Nat} (hh : h < 2) {Φ : Empty → KProp Nat U} :
    iprop(Cell.pc h ↦ₘ aSched ∗ schedRes h ∗ lockInv Nlk 0 ∗ lockInv Nlk 1) ⊢
      kwp 1 D P Sw cs Pay (cut 1) (.run h) Φ := by
  iintro ⟨Hpc, Hres, #H0, #H1⟩
  iapply pwp_pcoind (schedHyp_pwp (Nlk := Nlk) hP hacq hSw hK)
  iexists h
  iframe Hpc Hres H0 H1
  ipureintro; exact ⟨rfl, rfl, hh⟩

end LockSched
end NoStepIndex.Kernel

end

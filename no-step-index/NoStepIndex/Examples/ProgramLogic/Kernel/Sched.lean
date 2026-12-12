module

public import NoStepIndex.Examples.ProgramLogic.Kernel.Store

/-! # A scheduler for two harts and two processes, against the context store

The shared part of the kernels built on the context store of
`Examples/ProgramLogic/Kernel/Store.lean`, at the ranks `I := Nat` with the store at rank
`b := 1`; every other invariant has a first-order body and rank `0`. Interrupts stay off
(`ie = 0`). Every specification is stated for an arbitrary program `P` that contains the code
fragment it is about (`Contains P code`), arbitrary switch points `Sw` of the store's interface
with the address `sw` of the switch that the code calls (`Sw sw`), arbitrary contexts `cs` and
payloads `Pay` that agree with the scheduler's (`KernelCtx cs Pay`), any base `B` with a heap of
machine cells (`HeapIn MCell Nat B`), and arbitrary ghost state `GF` with invariants over a
signature `U` and an arbitrary decoder `D`, so that other kernels on other programs, with the
switch as an instruction or as a routine and with further first-order ghost state in the base,
reuse it unchanged.

**The layout.** Hart `h` has the scheduler's save cell `sctxAddr h = 10 + 2h`, held in its `tp`,
and the cell `curAddr h = tp + 1` naming the process it runs. Process `p` has the state cell
`stateAddr p = 20 + p` (`0` runnable, `1` running) and the save cell `ctxAddr p = 30 + p`.

**The code** (`schedCode sw`, `yieldCode sw`), calling the switch at `sw`. The scheduler (`0`)
tries process `0` (`tryCode 0 0 9 sw`), then process `1` (`tryCode 1 9 0 sw`), for ever: an
attempt takes `p` by a `casi` of its state cell from `0` to `1`, writes `p` to `curAddr h`, and
runs `jal sw` from its own context to `p`'s; resumed at the next instruction, it jumps to the
release (`18`), which sets the state cell of the process named by `curAddr h` back to `0`.
`yield` (`23`) loads `curAddr h`, points `a0` at the process's save cell and `t0` at the
scheduler's, and jumps to `sw` (a tail call: the switch saves the caller's `ra`). The code at `sw`
is not part of these fragments: the proofs use only that `sw` is a switch point (`Sw sw`), at
which the store's interface offers the switch (`step_swtch_iface`). In the kernels with the
`swtch` instruction, the switch is `swtchCode`, at `aSwtch = 22`.

**The protocol.**

* The state invariant of `p` (`stInv`, rank `0`), with the body `stBody p`: `∃ s, [stateAddr p]
  ↦ s ∗ (⌜s = 0⌝ ∗ tokA (ctxAddr p) ∨ ⌜s = 1⌝)` (introduced by `stBody_running` and
  `stBody_runnable`, allocated by `stInv_alloc`). The `casi` that takes `p` takes the right
  `tokA (ctxAddr p)` to resume it; the `store` of the release gives it back (the scheduler holds
  that token, so the state was `1`).
* `procPay p h`, the payload of a process resumed on hart `h`: `⌜h < 2⌝`, the hart's `ie` and
  `epc`, the scratch registers `a0 t0 k0`, `tp ↦ sctxAddr h`, `[curAddr h] ↦ p`, and
  `tokA (sctxAddr h)`, the right to switch back to the hart's scheduler.
* `schedPay h' h`, the payload of the scheduler of hart `h'` resumed on hart `h`: `⌜h = h'⌝`, the
  hart's `ie`, `epc`, scratch registers and `tp`, and `∃ p < 2, [curAddr h] ↦ p ∗ tokA (ctxAddr
  p)`: the process that yielded, with the right to resume it.

The `epc` of a hart travels with it in both directions: unused here, it is what a process run with
interrupts on needs to own (a trap writes it).

**The specifications**, all against the store's interface, at the pair `(V, W)` of the client
rules (`hstep`, `hsw`) where there is no loop, and by `pwp_pcoind` where there is one:

* `yield_spec`, in continuation-passing style: at `yield` on hart `h` with the return address
  `r` in `ra` and `procRun p h` (the process's payload, its save cell and `tokB (ctxAddr p)`),
  and a continuation that resumes at `r` with `procRun p h'` on any hart `h'`. The caller's other
  resources stay in its continuation.
* `resume_of_kwp`: the record a process starts from, its continuation resumed at an address `a`,
  from a specification of the code at `a` with `procRun p h` on every hart `h`.
* `release_spec` and `try_spec`, the segments of the scheduler, at a pair `(V, W)`.
* `sched_spec`: from the scheduler's loop on hart `h`, with `schedRes h` (the hart's `ie`, `epc`,
  registers, `tp`, `curAddr h`, the scheduler's save cell and `tokB (sctxAddr h)`) and the two
  state invariants, `kwp` over `cut 1`.

A multi-instruction segment at a pair `(V, W)` needs `hWV : ∀ a, W a ⊢ V a` to chain its steps
(it holds for both common pairs, `(kwp, kwp)` and `(X ∨ pwp X, pwp X)`). This is the general
style of specification; the pair `(gwp g g, gwp r g)` of `LockSched.lean` is its instance, which
chains its steps at `r = g` instead (`Rules.lean`). -/

@[expose] public noncomputable section

noncomputable section

namespace NoStepIndex.Kernel
open Iris BI Iris.ProofMode Registry BigSepL
open Iris.ProgramLogic Iris.ProgramLogic.Language Language.Notation PrimStep

/-! ## The layout -/

/-- The save cell of the context of hart `h`'s scheduler. -/
abbrev sctxAddr (h : Nat) : Nat := 10 + 2 * h

/-- The cell holding the process running on hart `h`. -/
abbrev curAddr (h : Nat) : Nat := sctxAddr h + 1

/-- The state cell of process `p`: `0` runnable, `1` running. -/
abbrev stateAddr (p : Nat) : Nat := p + 20

/-- The save cell of the context of process `p`. -/
abbrev ctxAddr (p : Nat) : Nat := p + 30

/-- The address of the scheduler's loop. -/
abbrev aSched : Nat := 0

/-- The address of the scheduler's release of the process that yielded. -/
abbrev aRelease : Nat := 18

/-- The address of the `swtch` instruction, in the kernels whose switch is the instruction. -/
abbrev aSwtch : Nat := 22

/-- The address of `yield`. -/
abbrev aYield : Nat := 23

/-! ## The code -/

/-- The switch as the `swtch` instruction, at `aSwtch`. -/
def swtchCode : List (Nat × Instr) := [(aSwtch, .swtch)]

/-- `yield`: switch from the running process's context to the scheduler's of its hart, a tail
call of the switch at `sw`. -/
def yieldCode (sw : Nat) : List (Nat × Instr) :=
  [(23, .load .k0 .tp 1), (24, .addi .a0 .k0 30), (25, .addi .t0 .tp 0), (26, .j sw)]

/-- One attempt of the scheduler, at the address `base`: take process `p` if it is runnable
(`casi` on its state cell), name it in `curAddr h`, switch to it (a call of the switch at `sw`),
and release it when it yields; otherwise go on at `next`. -/
def tryCode (p base next sw : Nat) : List (Nat × Instr) :=
  [(base, .li .k0 p), (base + 1, .casi .a0 .k0 20 0 1), (base + 2, .beqz .a0 next),
    (base + 3, .li .a0 p), (base + 4, .store .a0 .tp 1), (base + 5, .li .t0 (ctxAddr p)),
    (base + 6, .addi .a0 .tp 0), (base + 7, .jal sw), (base + 8, .j aRelease)]

/-- The release of the process that yielded: its state cell back to runnable. -/
def releaseCode : List (Nat × Instr) :=
  [(18, .load .k0 .tp 1), (19, .li .a0 0), (20, .store .a0 .k0 20), (21, .j aSched)]

/-- The scheduler, calling the switch at `sw`: try process `0` (at `0`), then process `1` (at
`9`), for ever; the release (at `18`). -/
def schedCode (sw : Nat) : List (Nat × Instr) :=
  tryCode 0 aSched 9 sw ++ tryCode 1 9 aSched sw ++ releaseCode

variable {B : Type} [UCMRA B] [HeapIn MCell Nat B] {GF : Type → Type} [∀ X, UCMRA (GF X)]
  {U : Type → Type} [InvIn GF U] {D : (r : Nat) → U (Carrier B GF r) → KProp Nat B GF}
  {P : Program} {Sw : Nat → Prop} {sw : Nat} {cs : List Nat} {Pay : Nat → Nat → KProp Nat B GF}

/-! ## The payloads -/

/-- The payload of a process `p` resumed on hart `h`: the hart's interrupt flag (off), its `epc`,
its scratch registers, `tp` at the scheduler's save cell, the cell `curAddr h` naming `p`, and the
right to switch back to the hart's scheduler. -/
abbrev procPay (p h : Nat) : KProp Nat B GF :=
  iprop(⌜h < 2⌝ ∗ MCell.ie h ↦ₘ 0 ∗ (∃ e, MCell.epc h ↦ₘ e) ∗ (∃ v, MCell.reg h .a0 ↦ₘ v) ∗
    (∃ v, MCell.reg h .t0 ↦ₘ v) ∗ (∃ v, MCell.reg h .k0 ↦ₘ v) ∗ MCell.reg h .tp ↦ₘ sctxAddr h ∗
    MCell.mem (curAddr h) ↦ₘ p ∗ tokA (sctxAddr h))

/-- The resources of process `p` running on hart `h`: its payload, its save cell, and
`tokB`. -/
abbrev procRun (p h : Nat) : KProp Nat B GF :=
  iprop(procPay p h ∗ (∃ v, MCell.mem (ctxAddr p) ↦ₘ v) ∗ tokB (ctxAddr p))

/-- The interrupt flag of a running process: taken out of its resources and put back. -/
theorem procRun_ie {p h : Nat} :
    procRun (B := B) (GF := GF) p h ⊢
      iprop(MCell.ie h ↦ₘ 0 ∗ (MCell.ie h ↦ₘ 0 -∗ procRun p h)) := by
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

/-- The resources of a running process, from its cells. -/
theorem procRun_intro {p h va vk : Nat} (hh : h < 2) :
    iprop(MCell.ie h ↦ₘ 0 ∗ (∃ e, MCell.epc h ↦ₘ e) ∗ MCell.reg h .a0 ↦ₘ va ∗
      MCell.reg h .k0 ↦ₘ vk ∗ MCell.reg h .tp ↦ₘ sctxAddr h ∗ MCell.mem (curAddr h) ↦ₘ p ∗
      (∃ v, MCell.reg h .t0 ↦ₘ v) ∗ tokA (sctxAddr h) ∗ (∃ v, MCell.mem (ctxAddr p) ↦ₘ v) ∗
      tokB (ctxAddr p)) ⊢ procRun (B := B) (GF := GF) p h := by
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

/-- The payload of the scheduler of hart `h'` resumed on hart `h`: `h = h'`, the hart's
interrupt flag, `epc`, scratch registers and `tp`, and the process that yielded, named by
`curAddr h`, with the right to resume it. -/
abbrev schedPay (h' h : Nat) : KProp Nat B GF :=
  iprop(⌜h = h'⌝ ∗ MCell.ie h ↦ₘ 0 ∗ (∃ e, MCell.epc h ↦ₘ e) ∗ (∃ v, MCell.reg h .a0 ↦ₘ v) ∗
    (∃ v, MCell.reg h .t0 ↦ₘ v) ∗ (∃ v, MCell.reg h .k0 ↦ₘ v) ∗ MCell.reg h .tp ↦ₘ sctxAddr h ∗
    ∃ p, ⌜p < 2⌝ ∗ MCell.mem (curAddr h) ↦ₘ p ∗ tokA (ctxAddr p))

/-- The payload of a process fits at every rank. -/
theorem fits_procPay (r p h : Nat) : Fits r (procPay (B := B) (GF := GF) p h) :=
  HasRank.fits_of_le (Rank.zero_le r)

/-- The payload of a scheduler fits at every rank. -/
theorem fits_schedPay (r h' h : Nat) : Fits r (schedPay (B := B) (GF := GF) h' h) :=
  HasRank.fits_of_le (Rank.zero_le r)

/-- The contexts and payloads of a kernel with this scheduler: the payload is `procP` at the
processes' contexts and `schedP` at the schedulers', and these four contexts are in `cs`. The
payloads are `procPay` and `schedPay` unless given: a kernel whose payloads carry other resources
(the lock's resource and half of `curAddr h`, in `Examples/ProgramLogic/Kernel/LockSched.lean`)
gives its own. -/
structure KernelCtx (cs : List Nat) (Pay : Nat → Nat → KProp Nat B GF)
    (procP : Nat → Nat → KProp Nat B GF := procPay)
    (schedP : Nat → Nat → KProp Nat B GF := schedPay) :
    Prop where
  /-- The payload of a process's context. -/
  pay_proc : ∀ p h, p < 2 → Pay (ctxAddr p) h = procP p h
  /-- The payload of a scheduler's context. -/
  pay_sched : ∀ h' h, h' < 2 → Pay (sctxAddr h') h = schedP h' h
  /-- The processes' contexts are contexts. -/
  mem_proc : ∀ p, p < 2 → ctxAddr p ∈ cs
  /-- The schedulers' contexts are contexts. -/
  mem_sched : ∀ h, h < 2 → sctxAddr h ∈ cs

/-- **Resuming from a specification**: the continuation of the context of process `p` resumed at
`a`, the record that a process starts from, is given by `R` if on every hart `h` the code at `a`
with `a` in `ra`, the resources of `p` running on `h` (from its payload, its save cell and
`tokB`) and `R` is safe against the store's interface. -/
theorem resume_of_kwp (hK : KernelCtx cs Pay) {p a : Nat} (hp : p < 2) {R : KProp Nat B GF}
    (hspec : ∀ h, iprop(MCell.pc h ↦ₘ a ∗ MCell.reg h .ra ↦ₘ a ∗ procRun p h ∗ R) ⊢
      kwp 1 D P Sw cs Pay (cut 1) (.run h) post0) :
    R ⊢ resume 1 P Pay (fun c => kwp 1 D P Sw cs Pay c.1 c.2.1 c.2.2) (ctxAddr p) a := by
  iintro HR %h Hpc Hra Hctx HB Hpay
  rw [hK.pay_proc p h hp]
  iapply hspec h
  iframe Hpc Hra HR
  isplitl [Hpay]
  · iexact Hpay
  isplitl [Hctx]
  · iexists _; iexact Hctx
  · iexact HB

/-! ## `yield` -/

variable {V W : KCfg Nat B GF P → KProp Nat B GF}

/-- `yield`, in continuation-passing style, for any pair `(V, W)`: at `yield` on hart `h` with
the return address `r` in `ra` and the resources of process `p` running on `h`, and a
continuation in `V` that resumes at `r` with the resources of `p` running on any hart `h'`, the
configuration is in `W`. The caller's other resources stay in its continuation. Of the switch,
only that `yield` jumps to a switch point (`hSw`) is used: the switch is the store's operation
(`step_swtch_iface`), whatever code implements it. -/
theorem yield_spec (hP : Contains P (yieldCode sw)) (hSw : Sw sw) (hK : KernelCtx cs Pay)
    (hstep : ∀ a, wpPre (cut 1) (dec D) V a ⊢ W a)
    (hsw : ∀ a, swtchSpec 1 P Sw cs Pay V a ⊢ W a) (hWV : ∀ a, W a ⊢ V a)
    {p h r : Nat} (hp : p < 2) {Φ : Empty → KProp Nat B GF} :
    iprop(MCell.pc h ↦ₘ aYield ∗ MCell.reg h .ra ↦ₘ r ∗ procRun p h ∗
      ∀ h', MCell.pc h' ↦ₘ r -∗ MCell.reg h' .ra ↦ₘ r -∗ procRun p h' -∗
        V (cut 1, .run h', Φ)) ⊢ W (cut 1, .run h, Φ) := by
  have h23 : P.instr 23 = some (.load .k0 .tp 1) := hP.get (by simp [yieldCode])
  have h24 : P.instr 24 = some (.addi .a0 .k0 30) := hP.get (by simp [yieldCode])
  have h25 : P.instr 25 = some (.addi .t0 .tp 0) := hP.get (by simp [yieldCode])
  have h26 : P.instr 26 = some (.j sw) := hP.get (by simp [yieldCode])
  iintro ⟨Hpc, Hra,
    ⟨⟨%hh, Hie, Hepc, ⟨%va, Ha0⟩, ⟨%vt, Ht0⟩, ⟨%vk, Hk0⟩, Htp, Hcur, HAs⟩, Hctx, HB⟩, HK⟩
  iapply step_load hstep (v := vk) (x := sctxAddr h) (off := 1) (m := p) h23
  iframe Hpc Hie Hk0 Htp Hcur
  iintro ⟨Hpc, Hie, Hk0, Htp, Hcur⟩
  iapply hWV
  iapply step_addi hstep (v := va) (x := p) h24
  iframe Hpc Hie Ha0 Hk0
  iintro ⟨Hpc, Hie, Ha0, Hk0⟩
  iapply hWV
  iapply step_addi hstep (v := vt) (x := sctxAddr h) h25
  iframe Hpc Hie Ht0 Htp
  iintro ⟨Hpc, Hie, Ht0, Htp⟩
  iapply hWV
  iapply step_j hstep h26
  iframe Hpc Hie
  iintro ⟨Hpc, Hie⟩
  iapply hWV
  iapply step_swtch_iface hsw hSw (hK.mem_proc p hp) (hK.mem_sched h hh)
  iframe Hpc Hie Ha0 Ht0 Hra Hctx HB HAs
  isplitl [Hepc Hk0 Htp Hcur]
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
    isplitr
    · ipureintro; exact hp
    iframe Hcur HAp
  · iintro %h' Hpc Hra Hctx HB Hpay
    rw [hK.pay_proc p h' hp]
    iapply HK $$ Hpc Hra
    isplitl [Hpay]
    · iexact Hpay
    isplitl [Hctx]
    · iexists r
      iexact Hctx
    · iexact HB

/-! ## The state invariants -/

/-- The body of the state invariant of process `p`: its state cell holds `0` (runnable), with the
right to resume `p`, or `1` (running). -/
def stBody (p : Nat) : KProp Nat B GF :=
  iprop(∃ s, MCell.mem (stateAddr p) ↦ₘ s ∗ (⌜s = 0⌝ ∗ tokA (ctxAddr p) ∨ ⌜s = 1⌝))

/-- The body of a state invariant has rank `0`. -/
instance hasRank_stBody (p : Nat) : HasRank (stBody (B := B) (GF := GF) p) 0 :=
  ⟨Fits.exists fun _ => (fits_pointsTo 0 _ _).sep
    (((fits_pure 0 _).sep (fits_pointsTo 0 _ _)).or (fits_pure 0 _))⟩

/-- The state invariant's body of a running process. -/
theorem stBody_running {p : Nat} : MCell.mem (stateAddr p) ↦ₘ 1 ⊢ stBody (B := B) (GF := GF) p := by
  unfold stBody
  iintro Hs
  iexists 1
  iframe Hs
  iright
  ipureintro; rfl

/-- The state invariant's body of a runnable process, with the right to resume it. -/
theorem stBody_runnable {p : Nat} :
    iprop(MCell.mem (stateAddr p) ↦ₘ 0 ∗ tokA (ctxAddr p)) ⊢ stBody (B := B) (GF := GF) p := by
  unfold stBody
  iintro ⟨Hs, HA⟩
  iexists 0
  iframe Hs
  ileft
  iframe HA
  ipureintro; rfl

/-- The state invariant's body, unfolded. -/
theorem stBody_elim {p : Nat} :
    stBody (B := B) (GF := GF) p ⊢
      iprop(∃ s, MCell.mem (stateAddr p) ↦ₘ s ∗ (⌜s = 0⌝ ∗ tokA (ctxAddr p) ∨ ⌜s = 1⌝)) :=
  .rfl

/-- The state invariant's body is exclusive: it owns the state cell. -/
theorem stBody_exclusive (p : Nat) : stBody (B := B) (GF := GF) p ∗ stBody p ⊢ False := by
  iintro ⟨H, H'⟩
  icases stBody_elim $$ H with ⟨%s, Hs, -⟩
  icases stBody_elim $$ H' with ⟨%s', Hs', -⟩
  iapply HeapG.pointsTo_exclusive (l := MCell.mem (stateAddr p))
  isplitl [Hs]
  · iexact Hs
  · iexact Hs'

/-- The state invariant of process `p`, at rank `0`, in the namespace `Nst`. -/
abbrev stInv (Nst : Name → Prop) (p : Nat) : KProp Nat B GF :=
  invP Nst (stBody (B := B) (GF := GF) p)

/-- The names of rank `0` are in the cut at `1`. -/
theorem nspace_zero_subset_cut_one (Nst : Name → Prop) :
    NSet.Subset (nspace (0 : Nat) Nst) (cut 1) :=
  nspace_subset_cut Nat.zero_lt_one

/-- Allocation of a state invariant from its body, over a domain that contains its names. -/
theorem stInv_alloc {Nst : Name → Prop} (hN : NSet.Infinite Nst)
    {S E : NSet (IName Nat)} (hS : NSet.Subset (nspace (0 : Nat) Nst) S) (p : Nat) :
    stBody (B := B) (GF := GF) p ⊢ fupd S (dec D) E E (stInv (B := B) (GF := GF) Nst p) :=
  invP_alloc (D := D) (P := stBody p) hN hS

/-- The accessor of a state invariant inside thread code, at the mask `cut 1`. -/
theorem stInv_acc {Nst : Name → Prop} {p : Nat} :
    stInv (B := B) (GF := GF) Nst p ⊢
      fupd (cut 1) (dec D) (cut 1) (NSet.diff (cut 1) (nspace 0 Nst))
      iprop((∃ s, MCell.mem (stateAddr p) ↦ₘ s ∗ (⌜s = 0⌝ ∗ tokA (ctxAddr p) ∨ ⌜s = 1⌝)) ∗
        ((∃ s, MCell.mem (stateAddr p) ↦ₘ s ∗ (⌜s = 0⌝ ∗ tokA (ctxAddr p) ∨ ⌜s = 1⌝)) -∗
          fupd (cut 1) (dec D) (NSet.diff (cut 1) (nspace 0 Nst)) (cut 1) emp)) :=
  invP_acc (D := D) (P := stBody p) (nspace_zero_subset_cut_one Nst)
    (nspace_zero_subset_cut_one Nst)

/-! ## The scheduler -/

/-- The resources of the scheduler of hart `h` between two attempts: the hart's interrupt flag
(off), its `epc`, its registers (`tp` at the scheduler's save cell), the cell `curAddr h`, the
scheduler's save cell, and `tokB` of its context. -/
abbrev schedRes (h : Nat) : KProp Nat B GF :=
  iprop(MCell.ie h ↦ₘ 0 ∗ (∃ e, MCell.epc h ↦ₘ e) ∗ (∃ v, MCell.reg h .a0 ↦ₘ v) ∗
    (∃ v, MCell.reg h .t0 ↦ₘ v) ∗ (∃ v, MCell.reg h .k0 ↦ₘ v) ∗ (∃ v, MCell.reg h .ra ↦ₘ v) ∗
    MCell.reg h .tp ↦ₘ sctxAddr h ∗ (∃ p, MCell.mem (curAddr h) ↦ₘ p) ∗
    (∃ v, MCell.mem (sctxAddr h) ↦ₘ v) ∗ tokB (sctxAddr h))

/-- The resources of the scheduler of hart `h`, from its cells. -/
theorem schedRes_intro {h ve va vt vk vr vc vs : Nat} :
    iprop(MCell.ie h ↦ₘ 0 ∗ MCell.epc h ↦ₘ ve ∗ MCell.reg h .a0 ↦ₘ va ∗ MCell.reg h .t0 ↦ₘ vt ∗
      MCell.reg h .k0 ↦ₘ vk ∗ MCell.reg h .ra ↦ₘ vr ∗ MCell.reg h .tp ↦ₘ sctxAddr h ∗
      MCell.mem (curAddr h) ↦ₘ vc ∗ MCell.mem (sctxAddr h) ↦ₘ vs ∗ tokB (sctxAddr h)) ⊢
      schedRes (B := B) (GF := GF) h := by
  iintro ⟨Hie, Hepc, Ha0, Ht0, Hk0, Hra, Htp, Hcur, Hsv, HB⟩
  isplitl [Hie]
  · iexact Hie
  isplitl [Hepc]
  · iexists _; iexact Hepc
  isplitl [Ha0]
  · iexists _; iexact Ha0
  isplitl [Ht0]
  · iexists _; iexact Ht0
  isplitl [Hk0]
  · iexists _; iexact Hk0
  isplitl [Hra]
  · iexists _; iexact Hra
  isplitl [Htp]
  · iexact Htp
  isplitl [Hcur]
  · iexists _; iexact Hcur
  isplitl [Hsv]
  · iexists _; iexact Hsv
  · iexact HB

variable {Nst : Name → Prop}

/-- The state invariant of a process `p < 2`, from those of the two processes. -/
theorem stInv_of_lt_two {p : Nat} (hp : p < 2) :
    ⊢ stInv (B := B) (GF := GF) Nst 0 -∗ stInv Nst 1 -∗ stInv Nst p := by
  iintro H0 H1
  obtain rfl | rfl : p = 0 ∨ p = 1 := by omega
  · iexact H0
  · iexact H1

/-- The release, for any pair `(V, W)`: the scheduler of hart `h`, back from the process `p`
named by `curAddr h`, with the right to resume `p`, sets `p`'s state cell to runnable (opening
its state invariant, which then takes the right back) and jumps to the loop. -/
theorem release_spec (hP : Contains P releaseCode)
    (hstep : ∀ a, wpPre (cut 1) (dec D) V a ⊢ W a) (hWV : ∀ a, W a ⊢ V a)
    {p h : Nat} {Φ : Empty → KProp Nat B GF} :
    iprop(MCell.pc h ↦ₘ aRelease ∗ MCell.ie h ↦ₘ 0 ∗ (∃ v, MCell.reg h .a0 ↦ₘ v) ∗
      (∃ v, MCell.reg h .k0 ↦ₘ v) ∗ MCell.reg h .tp ↦ₘ sctxAddr h ∗ MCell.mem (curAddr h) ↦ₘ p ∗
      tokA (ctxAddr p) ∗ stInv Nst p ∗
      (MCell.pc h ↦ₘ aSched -∗ MCell.ie h ↦ₘ 0 -∗ MCell.reg h .a0 ↦ₘ 0 -∗ MCell.reg h .k0 ↦ₘ p -∗
        MCell.reg h .tp ↦ₘ sctxAddr h -∗ MCell.mem (curAddr h) ↦ₘ p -∗ V (cut 1, .run h, Φ))) ⊢
      W (cut 1, .run h, Φ) := by
  have i18 : P.instr 18 = some (.load .k0 .tp 1) := hP.get (by simp [releaseCode])
  have i19 : P.instr 19 = some (.li .a0 0) := hP.get (by simp [releaseCode])
  have i20 : P.instr 20 = some (.store .a0 .k0 20) := hP.get (by simp [releaseCode])
  have i21 : P.instr 21 = some (.j aSched) := hP.get (by simp [releaseCode])
  iintro ⟨Hpc, Hie, ⟨%va, Ha0⟩, ⟨%vk, Hk0⟩, Htp, Hcur, HAp, Hst, HK⟩
  iapply step_load hstep (v := vk) (x := sctxAddr h) (off := 1) (m := p) i18
  iframe Hpc Hie Hk0 Htp Hcur
  iintro ⟨Hpc, Hie, Hk0, Htp, Hcur⟩
  iapply hWV
  iapply step_li hstep (v := va) i19
  iframe Hpc Hie Ha0
  iintro ⟨Hpc, Hie, Ha0⟩
  iapply hWV
  iapply step_store_fupd_exists hstep (v := 0) (x := p) (E' := NSet.diff (cut 1) (nspace 0 Nst)) i20
  imod stInv_acc $$ Hst with ⟨⟨%s, Hs, Hor⟩, Hclose⟩
  icases Hor with (⟨%hs, HAp'⟩ | %hs)
  · iexfalso
    iapply tokA_exclusive (ctxAddr p)
    isplitl [HAp]
    · iexact HAp
    · iexact HAp'
  imodintro
  iexists s
  iframe Hpc Hie Ha0 Hk0 Hs
  iintro ⟨Hpc, Hie, Ha0, Hk0, Hs⟩
  imod Hclose $$ [Hs HAp] with -
  · iexists 0
    iframe Hs
    ileft
    iframe HAp
    ipureintro; rfl
  imodintro
  iapply hWV
  iapply step_j hstep i21
  iframe Hpc Hie
  iintro ⟨Hpc, Hie⟩
  iapply HK $$ Hpc Hie Ha0 Hk0 Htp Hcur

/-- One attempt of the scheduler of hart `h`, at process `p` and the address `base`, for any pair
`(V, W)`. If `p` is runnable, the scheduler takes it (its state invariant gives the right to
resume it), names it in `curAddr h`, and switches to it by a call of the switch at a switch point
(`hSw`), parking its own continuation at `base + 8`; resumed there (on its own hart, by its
payload), it releases the process that yielded (`release_spec`) and continues at the loop.
Otherwise it goes on at `next`. Both continuations get the scheduler's resources back. -/
theorem try_spec {p base next : Nat} (hP : Contains P (tryCode p base next sw))
    (hrel : Contains P releaseCode) (hSw : Sw sw) (hK : KernelCtx cs Pay)
    (hstep : ∀ a, wpPre (cut 1) (dec D) V a ⊢ W a)
    (hsw : ∀ a, swtchSpec 1 P Sw cs Pay V a ⊢ W a) (hWV : ∀ a, W a ⊢ V a)
    {h : Nat} (hp : p < 2) (hh : h < 2) {Φ : Empty → KProp Nat B GF} :
    iprop(MCell.pc h ↦ₘ base ∗ schedRes h ∗ stInv Nst 0 ∗ stInv Nst 1 ∗
      ((MCell.pc h ↦ₘ next -∗ schedRes h -∗ V (cut 1, .run h, Φ)) ∧
        (MCell.pc h ↦ₘ aSched -∗ schedRes h -∗ V (cut 1, .run h, Φ)))) ⊢
      W (cut 1, .run h, Φ) := by
  have i0 : P.instr base = some (.li .k0 p) := hP.get (by simp [tryCode])
  have i1 : P.instr (base + 1) = some (.casi .a0 .k0 20 0 1) := hP.get (by simp [tryCode])
  have i2 : P.instr (base + 2) = some (.beqz .a0 next) := hP.get (by simp [tryCode])
  have i3 : P.instr (base + 3) = some (.li .a0 p) := hP.get (by simp [tryCode])
  have i4 : P.instr (base + 4) = some (.store .a0 .tp 1) := hP.get (by simp [tryCode])
  have i5 : P.instr (base + 5) = some (.li .t0 (ctxAddr p)) := hP.get (by simp [tryCode])
  have i6 : P.instr (base + 6) = some (.addi .a0 .tp 0) := hP.get (by simp [tryCode])
  have i7 : P.instr (base + 7) = some (.jal sw) := hP.get (by simp [tryCode])
  have i8 : P.instr (base + 8) = some (.j aRelease) := hP.get (by simp [tryCode])
  iintro ⟨Hpc, ⟨Hie, Hepc, ⟨%va, Ha0⟩, ⟨%vt, Ht0⟩, ⟨%vk, Hk0⟩, ⟨%vr, Hra⟩, Htp, ⟨%c, Hcur⟩,
    Hsave, HB⟩, #H0, #H1, HK⟩
  ihave #Hst := stInv_of_lt_two (B := B) (GF := GF) (Nst := Nst) hp $$ H0 H1
  -- `li k0 p`
  iapply step_li hstep (v := vk) i0
  iframe Hpc Hie Hk0
  iintro ⟨Hpc, Hie, Hk0⟩
  iapply hWV
  -- `casi a0 k0 20 0 1`, with the state invariant of `p` opened
  iapply step_casi_fupd_exists hstep (v := va) (x := p) (E' := NSet.diff (cut 1) (nspace 0 Nst)) i1
  imod stInv_acc $$ Hst with ⟨⟨%s, Hs, Hor⟩, Hclose⟩
  imodintro
  icases Hor with (⟨%hs, HAp⟩ | %hs)
  · -- runnable: taken
    subst hs
    iexists 0
    iframe Hpc Hie Ha0 Hk0 Hs
    simp only [↓reduceIte]
    iintro ⟨Hpc, Hie, Ha0, Hk0, Hs⟩
    imod Hclose $$ [Hs] with -
    · iexists 1
      iframe Hs
      iright
      ipureintro; rfl
    imodintro
    iapply hWV
    -- `beqz a0 next`, not taken
    iapply step_beqz hstep (v := 1) i2
    iframe Hpc Hie Ha0
    simp only [Nat.one_ne_zero, ↓reduceIte]
    iintro ⟨Hpc, Hie, Ha0⟩
    iapply hWV
    -- `li a0 p`
    iapply step_li hstep (v := 1) i3
    iframe Hpc Hie Ha0
    iintro ⟨Hpc, Hie, Ha0⟩
    iapply hWV
    -- `store a0 tp 1`: `curAddr h := p`
    iapply step_store hstep (x := sctxAddr h) (m := c) i4
    iframe Hpc Hie Ha0 Htp Hcur
    iintro ⟨Hpc, Hie, Ha0, Htp, Hcur⟩
    iapply hWV
    -- `li t0 (ctxAddr p)`
    iapply step_li hstep (v := vt) i5
    iframe Hpc Hie Ht0
    iintro ⟨Hpc, Hie, Ht0⟩
    iapply hWV
    -- `addi a0 tp 0`
    iapply step_addi hstep (v := p) (x := sctxAddr h) i6
    iframe Hpc Hie Ha0 Htp
    iintro ⟨Hpc, Hie, Ha0, Htp⟩
    iapply hWV
    -- `jal sw`
    iapply step_jal hstep (r := vr) i7
    iframe Hpc Hie Hra
    iintro ⟨Hpc, Hie, Hra⟩
    iapply hWV
    -- the switch, from the scheduler's context to `p`'s
    iapply step_swtch_iface hsw hSw (hK.mem_sched h hh) (hK.mem_proc p hp) (r := base + 7 + 1)
    iframe Hpc Hie Ha0 Ht0 Hra Hsave HB HAp
    isplitl [Hepc Hk0 Htp Hcur]
    · iintro Hie Ha0 Ht0 HAs
      rw [hK.pay_proc p h hp]
      isplitr
      · ipureintro; exact hh
      iframe Hie Hepc Htp Hcur HAs
      isplitl [Ha0]
      · iexists _; iexact Ha0
      isplitl [Ht0]
      · iexists _; iexact Ht0
      · iexists _; iexact Hk0
    -- resumed: back on hart `h`, with the process that yielded
    iintro %h' Hpc Hra Hsave HB Hpay
    rw [hK.pay_sched h h' hh]
    icases Hpay with ⟨%e, Hie, Hepc, Ha0, Ht0, Hk0, Htp, ⟨%q, %hq, Hcur, HAq⟩⟩
    subst e
    iapply hWV
    iapply step_j hstep i8
    iframe Hpc Hie
    iintro ⟨Hpc, Hie⟩
    iapply hWV
    iapply release_spec hrel hstep hWV
    iframe Hpc Hie Ha0 Hk0 Htp Hcur HAq
    isplitl []
    · iapply stInv_of_lt_two hq $$ H0 H1
    iintro Hpc Hie Ha0 Hk0 Htp Hcur
    icases HK with ⟨-, HK⟩
    iapply HK $$ Hpc
    isplitl [Hie]
    · iexact Hie
    isplitl [Hepc]
    · iexact Hepc
    isplitl [Ha0]
    · iexists _; iexact Ha0
    isplitl [Ht0]
    · iexact Ht0
    isplitl [Hk0]
    · iexists _; iexact Hk0
    isplitl [Hra]
    · iexists _; iexact Hra
    isplitl [Htp]
    · iexact Htp
    isplitl [Hcur]
    · iexists _; iexact Hcur
    isplitl [Hsave]
    · iexists _; iexact Hsave
    · iexact HB
  · -- running: not taken
    subst hs
    iexists 1
    iframe Hpc Hie Ha0 Hk0 Hs
    simp only [Nat.one_ne_zero, ↓reduceIte]
    iintro ⟨Hpc, Hie, Ha0, Hk0, Hs⟩
    imod Hclose $$ [Hs] with -
    · iexists 1
      iframe Hs
      iright
      ipureintro; rfl
    imodintro
    iapply hWV
    -- `beqz a0 next`, taken
    iapply step_beqz hstep (v := 0) i2
    iframe Hpc Hie Ha0
    simp only [↓reduceIte]
    iintro ⟨Hpc, Hie, Ha0⟩
    icases HK with ⟨HK, -⟩
    iapply HK $$ Hpc
    isplitl [Hie]
    · iexact Hie
    isplitl [Hepc]
    · iexact Hepc
    isplitl [Ha0]
    · iexists _; iexact Ha0
    isplitl [Ht0]
    · iexists _; iexact Ht0
    isplitl [Hk0]
    · iexists _; iexact Hk0
    isplitl [Hra]
    · iexists _; iexact Hra
    isplitl [Htp]
    · iexact Htp
    isplitl [Hcur]
    · iexists _; iexact Hcur
    isplitl [Hsave]
    · iexact Hsave
    · iexact HB

/-- The loop head of the scheduler: hart `h` (one of the two) at the loop, with the scheduler's
resources and the two state invariants. -/
abbrev schedHyp (Nst : Name → Prop) : KCfg Nat B GF P → KProp Nat B GF := fun a =>
  iprop(∃ h, ⌜a.1 = cut 1 ∧ a.2.1 = .run h ∧ h < 2⌝ ∗ MCell.pc h ↦ₘ aSched ∗ schedRes h ∗
    stInv Nst 0 ∗ stInv Nst 1)

/-- One round of the scheduler: try process `0`, then process `1`; each attempt comes back to the
loop. -/
theorem schedHyp_pwp (hP : Contains P (schedCode sw)) (hSw : Sw sw) (hK : KernelCtx cs Pay)
    (a : KCfg Nat B GF P) :
    schedHyp Nst a ⊢
      pwp (cut 1) (dec D) (storeIface 1 D P Sw cs Pay) (schedHyp Nst) a.1 a.2.1 a.2.2 := by
  obtain ⟨E, e, Φ⟩ := a
  have h0 : Contains P (tryCode 0 aSched 9 sw) := fun x hx => hP x (by simp [schedCode, hx])
  have h1 : Contains P (tryCode 1 9 aSched sw) := fun x hx => hP x (by simp [schedCode, hx])
  have hr : Contains P releaseCode := fun x hx => hP x (by simp [schedCode, hx])
  iintro ⟨%h, %ha, Hpc, Hres, #H0, #H1⟩
  obtain ⟨rfl, rfl, hh⟩ := ha
  iapply try_spec h0 hr hSw hK pwp_hstep pwp_hsw (fun _ => or_intro_r) Nat.zero_lt_two hh
  iframe Hpc Hres H0 H1
  isplit
  · iintro Hpc Hres
    iright
    iapply try_spec h1 hr hSw hK pwp_hstep pwp_hsw (fun _ => or_intro_r) Nat.one_lt_two hh
    iframe Hpc Hres H0 H1
    isplit
    · iintro Hpc Hres
      ileft
      iexists h
      iframe Hpc Hres H0 H1
      ipureintro; exact ⟨rfl, rfl, hh⟩
    · iintro Hpc Hres
      ileft
      iexists h
      iframe Hpc Hres H0 H1
      ipureintro; exact ⟨rfl, rfl, hh⟩
  · iintro Hpc Hres
    ileft
    iexists h
    iframe Hpc Hres H0 H1
    ipureintro; exact ⟨rfl, rfl, hh⟩

/-- **The scheduler.** On hart `h` (one of the two) at the loop, from the scheduler's resources
and the two state invariants, the thread is safe against the store's interface, for every
program whose scheduler calls the switch at a switch point (`hSw`). -/
theorem sched_spec (hP : Contains P (schedCode sw)) (hSw : Sw sw) (hK : KernelCtx cs Pay)
    {h : Nat} (hh : h < 2) {Φ : Empty → KProp Nat B GF} :
    iprop(MCell.pc h ↦ₘ aSched ∗ schedRes h ∗ stInv Nst 0 ∗ stInv Nst 1) ⊢
      kwp 1 D P Sw cs Pay (cut 1) (.run h) Φ := by
  iintro ⟨Hpc, Hres, #H0, #H1⟩
  iapply pwp_pcoind (schedHyp_pwp (Nst := Nst) hP hSw hK)
  iexists h
  iframe Hpc Hres H0 H1
  ipureintro; exact ⟨rfl, rfl, hh⟩

end NoStepIndex.Kernel

end

end

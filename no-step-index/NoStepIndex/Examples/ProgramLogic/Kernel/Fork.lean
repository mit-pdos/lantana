module

public import NoStepIndex.Examples.ProgramLogic.Kernel.Coop

/-! # A kernel that creates a process at run time (xv6's `fork`)

The third kernel on the context store of `Examples/ProgramLogic/Kernel/Store.lean` and the
scheduler of `Examples/ProgramLogic/Kernel/Sched.lean` (both unchanged), with the contexts and
payloads of `Examples/ProgramLogic/Kernel/Boot.lean` (`coopCs`, `coopPay`) and the processes of
`Examples/ProgramLogic/Kernel/Coop.lean`. In the cooperative kernel every process has a record in
the store from the start. Here process `1` does not exist at boot: its state cell says "running"
(so no scheduler takes it), nobody runs it, and its slot in the store holds `tokA` of its
context. Process `0` owns what is needed to create it, its *birth resources* (`childBirth`):
`tokB` of its context, its save cell and its private cells.

**The program** (`forkProg`): the scheduler, the switch as the `swtch` instruction, `yield` and
the two processes of `Coop.lean` (`procA` at `27`, `procB` at `33`), and the parent's prologue
`PARENT` (`44`):

    44  li    k0, 1
    45  li    a0, CHILD             ; CHILD = procB (33)
    46  store a0, k0, 30            ; [ctxAddr 1] := CHILD, the child's first resume address
    47  li    a0, 0
    48  store a0, k0, 20            ; [stateAddr 1] := 0, runnable (the deposit is just before)
    49  j     PLOOP                 ; PLOOP = procA (27), as process 0

so the parent, once it has created the child, is `procA` as process `0`, and the child is `procB`
as process `1`: each process's code is verified once, against the interface, whether its record
is in the store from the start or deposited at run time. As in `Coop.lean`, everything up to the
program holds for all switch points `Sw` at which `yield` calls the switch.

**The fork** (`fork_spec`, in continuation-passing style at a pair `(V, W)` of the client rules).
The parent writes the child's entry address into the child's save cell; then, just before the
`store` to the child's state cell, it uses the store's *deposit* operation (`step_deposit_iface`):
it gives up the save cell, `tokB` of the child's context and the child's continuation, a wand into
the family `V` built from `child_spec` (`child_resume`, weakened from `kwp` into `V` by `hkV`), and
gets back `tokA` of the child's context; the ordinary step that follows is the `store`, which
opens the state invariant of process `1`, writes `0` (runnable) and leaves the token there. From
then on either scheduler may take the child, exactly as in the cooperative kernel. In xv6's proof
this capability to create a parked record is a second guarded recursive predicate (`parkToken`, of
mixed variance); here it is an operation of the interface, whose continuation for the new context
is a wand into the family of continuations.

**The parent** (`parent_spec`) is proved by `pwp_pcoind`, with the hypothesis `parentHyp`: the
parent's entry, or the loop head of `procA` as process `0`. The entry is `fork_spec` at the pair
`(X ∨ pwp X, pwp X)` (the deposit through `pwp_hdep`, the child's `kwp` into `pwp X` by
`pwp_of_bot`), which ends at the loop head; the loop head is `procAHyp_pwp` of `Coop.lean`.

**The initialisation** (`fork_wp`) and **safety** (`fork_safe`), as in `Coop.lean`: from the
initial state `forkInit` (process `1`'s state cell `1`, process `0`'s save cell at `PARENT`), the
state invariants are allocated (process `0` runnable with `tokA` of its context, process `1`
running), then the store: the schedulers' slots and the child's hold `tokA`, the parent's holds
its initial record (`parent_resume`, which keeps the child's birth resources and the state
invariant of process `1`) with `tokB`. In the closed world (the base `KBase`, `noLabelDec`) no
thread of any configuration reachable from `([.boot], forkInit)` is stuck (`pwp_adequacy`,
unchanged). Everything but `fork_safe` is over any base `B` with a heap of machine cells
(`HeapIn MCell Nat B`) and any ghost state `GF` with invariants over a signature `U`. -/

@[expose] public noncomputable section

noncomputable section

namespace NoStepIndex.Kernel
open Iris BI Iris.ProofMode Registry BigSepL ORA
open Iris.ProgramLogic Iris.ProgramLogic.Language Language.Notation PrimStep

/-! ## The code -/

/-- The address of the parent's prologue, where process `0` starts. -/
abbrev aParent : Nat := 44

/-- The address of the child's code: `procB` of `Coop.lean`. -/
abbrev aChild : Nat := aProcB

/-- The parent's prologue: write the child's entry address into the child's save cell, mark the
child runnable (the record is deposited just before), and go on with `procA`. -/
def parentCode : List (Nat × Instr) :=
  [(44, .li .k0 1), (45, .li .a0 aChild), (46, .store .a0 .k0 30), (47, .li .a0 0),
    (48, .store .a0 .k0 20), (49, .j aProcA)]

variable {B : Type} [UCMRA B] [HeapIn MCell Nat B] {GF : Type → Type} [∀ X, UCMRA (GF X)]
  {U : Type → Type} [InvIn GF U] {D : (r : Nat) → U (Carrier B GF r) → KProp Nat B GF}
  {P : Program} {Sw : Nat → Prop} {sw : Nat} {cs : List Nat} {Pay : Nat → Nat → KProp Nat B GF}

/-! ## The child -/

/-- The child's private cells: the two cells of process `1` that `procB` uses. -/
abbrev childCells : KProp Nat B GF :=
  iprop((∃ v, MCell.mem (cntAddr 1) ↦ₘ v) ∗ ∃ v, MCell.mem (auxAddr 1) ↦ₘ v)

/-- The child's birth resources, owned by the parent until the fork: the child's save cell,
`tokB` of its context, and its private cells. -/
abbrev childBirth : KProp Nat B GF :=
  iprop((∃ v, MCell.mem (ctxAddr 1) ↦ₘ v) ∗ tokB (ctxAddr 1) ∗ childCells (B := B) (GF := GF))

/-- **The child**: from its code on hart `h`, with any return address, the resources of process
`1` running on `h` and its private cells, the thread is safe against the store's interface
(`procB_spec` as process `1`). -/
theorem child_spec (hB : Contains P procBCode) (hy : Contains P (yieldCode sw)) (hSw : Sw sw)
    (hK : KernelCtx cs Pay) {h r : Nat} {Φ : Empty → KProp Nat B GF} :
    iprop(MCell.pc h ↦ₘ aChild ∗ MCell.reg h .ra ↦ₘ r ∗ procRun 1 h ∗ childCells) ⊢
      kwp 1 D P Sw cs Pay (cut 1) (.run h) Φ := by
  iintro ⟨Hpc, Hra, Hrun, Hc, Hx⟩
  iapply procB_spec hB hy hSw hK Nat.one_lt_two
  iframe Hpc Hra Hrun Hc Hx

/-- The continuation of the child's context resumed at its entry, built from `child_spec`
(`resume_of_kwp`): on any hart, with its payload, from its private cells. It is the record the
parent deposits. -/
theorem child_resume (hB : Contains P procBCode) (hy : Contains P (yieldCode sw)) (hSw : Sw sw)
    (hK : KernelCtx cs Pay) :
    childCells (B := B) (GF := GF) ⊢
      resume 1 P Pay (fun a => kwp 1 D P Sw cs Pay a.1 a.2.1 a.2.2) (ctxAddr 1) aChild :=
  resume_of_kwp hK Nat.one_lt_two fun _ => child_spec hB hy hSw hK

/-! ## The fork -/

variable {V W : KCfg Nat B GF P → KProp Nat B GF} {Nst : Name → Prop}

/-- **The fork**, in continuation-passing style, for any pair `(V, W)` of the client rules (with
the deposit, `hdep`) into which `kwp` weakens (`hkV`): at the parent's prologue on hart `h`, with
the resources of process `0` running on `h`, the child's birth resources and the state invariant
of process `1`, and a continuation in `V` at `procA` with the resources of process `0`, the
configuration is in `W`. The child's record is deposited just before the `store` that marks it
runnable, and that `store` puts the token returned by the deposit into the child's state
invariant. -/
theorem fork_spec (hP : Contains P parentCode) (hB : Contains P procBCode)
    (hy : Contains P (yieldCode sw)) (hSw : Sw sw) (hK : KernelCtx cs Pay)
    (hstep : ∀ a, wpPre (cut 1) (dec D) V a ⊢ W a)
    (hdep : ∀ a, depositSpec 1 D P cs Pay V a ⊢ W a) (hWV : ∀ a, W a ⊢ V a)
    (hkV : ∀ a, kwp 1 D P Sw cs Pay a.1 a.2.1 a.2.2 ⊢ V a) {h : Nat} {Φ : Empty → KProp Nat B GF} :
    iprop(MCell.pc h ↦ₘ aParent ∗ procRun 0 h ∗ childBirth ∗ stInv Nst 1 ∗
      (MCell.pc h ↦ₘ aProcA -∗ procRun 0 h -∗ V (cut 1, .run h, Φ))) ⊢
      W (cut 1, .run h, Φ) := by
  have i44 : P.instr 44 = some (.li .k0 1) := hP.get (by simp [parentCode])
  have i45 : P.instr 45 = some (.li .a0 aChild) := hP.get (by simp [parentCode])
  have i46 : P.instr 46 = some (.store .a0 .k0 30) := hP.get (by simp [parentCode])
  have i47 : P.instr 47 = some (.li .a0 0) := hP.get (by simp [parentCode])
  have i48 : P.instr 48 = some (.store .a0 .k0 20) := hP.get (by simp [parentCode])
  have i49 : P.instr 49 = some (.j aProcA) := hP.get (by simp [parentCode])
  iintro ⟨Hpc, ⟨⟨%hh, Hie, Hepc, ⟨%va, Ha0⟩, Ht0, ⟨%vk, Hk0⟩, Htp, Hcur, HAs⟩, Hctx, HB⟩,
    ⟨⟨%m, Hsv⟩, HB1, Hcells⟩, #Hst, HK⟩
  -- `li k0 1`
  iapply step_li hstep (v := vk) i44
  iframe Hpc Hie Hk0
  iintro ⟨Hpc, Hie, Hk0⟩
  iapply hWV
  -- `li a0 CHILD`
  iapply step_li hstep (v := va) i45
  iframe Hpc Hie Ha0
  iintro ⟨Hpc, Hie, Ha0⟩
  iapply hWV
  -- `store a0 k0 30`: the child's entry address into its save cell
  iapply step_store hstep (v := aChild) (x := 1) (m := m) i46
  iframe Hpc Hie Ha0 Hk0 Hsv
  iintro ⟨Hpc, Hie, Ha0, Hk0, Hsv⟩
  iapply hWV
  -- `li a0 0`
  iapply step_li hstep (v := aChild) i47
  iframe Hpc Hie Ha0
  iintro ⟨Hpc, Hie, Ha0⟩
  iapply hWV
  -- the deposit: the child's record, built from `child_spec`, for `tokA` of its context
  iapply step_deposit_iface hdep (hK.mem_proc 1 Nat.one_lt_two) (ad := aChild)
  iframe Hsv HB1
  isplitl [Hcells]
  · iapply resume_mono hkV
    iapply child_resume hB hy hSw hK
    iexact Hcells
  iintro HA1
  -- `store a0 k0 20`, the ordinary step after the deposit: the child is runnable, and its state
  -- invariant holds the token
  iapply step_store_fupd_exists (V := V) (W := wpPre (cut 1) (dec D) V) (fun _ => .rfl) (v := 0)
    (x := 1) (E' := NSet.diff (cut 1) (nspace 0 Nst)) i48
  imod stInv_acc $$ Hst with ⟨⟨%s, Hs, -⟩, Hclose⟩
  imodintro
  iexists s
  iframe Hpc Hie Ha0 Hk0 Hs
  iintro ⟨Hpc, Hie, Ha0, Hk0, Hs⟩
  imod Hclose $$ [Hs HA1] with -
  · iexists 0
    iframe Hs
    ileft
    iframe HA1
    ipureintro; rfl
  imodintro
  iapply hWV
  -- `j PLOOP`
  iapply step_j hstep i49
  iframe Hpc Hie
  iintro ⟨Hpc, Hie⟩
  iapply HK $$ Hpc
  iapply procRun_intro (va := 0) (vk := 1) hh
  iframe Hie Hepc Ha0 Hk0 Htp Hcur Ht0 HAs Hctx HB

/-! ## The parent -/

/-- The entry of the parent: on some hart `h`, at the prologue, with any return address, the
resources of process `0` running on `h`, its counter, the child's birth resources and the state
invariant of process `1`. -/
abbrev parentEntry (Nst : Name → Prop) : KCfg Nat B GF P → KProp Nat B GF := fun a =>
  iprop(∃ h, ⌜a.1 = cut 1 ∧ a.2.1 = .run h⌝ ∗ MCell.pc h ↦ₘ aParent ∗
    (∃ r, MCell.reg h .ra ↦ₘ r) ∗ procRun 0 h ∗ (∃ v, MCell.mem (cntAddr 0) ↦ₘ v) ∗
    childBirth ∗ stInv Nst 1)

/-- The coinduction hypothesis of the parent: its entry, or the loop head of `procA` as process
`0`. -/
abbrev parentHyp (Nst : Name → Prop) : KCfg Nat B GF P → KProp Nat B GF := fun a =>
  iprop(parentEntry Nst a ∨ procAHyp 0 a)

/-- The parent's configurations continue into the hypothesis: the entry by the fork
(`fork_spec` at the pair `(X ∨ pwp X, pwp X)`, with the deposit inside), ending at the loop
head; the loop head by one round of `procA`. -/
theorem parentHyp_pwp (hP : Contains P parentCode) (hA : Contains P procACode)
    (hB : Contains P procBCode) (hy : Contains P (yieldCode sw)) (hSw : Sw sw)
    (hK : KernelCtx cs Pay) (a : KCfg Nat B GF P) :
    parentHyp Nst a ⊢
      pwp (cut 1) (dec D) (storeIface 1 D P Sw cs Pay) (parentHyp Nst) a.1 a.2.1 a.2.2 := by
  obtain ⟨E, e, Φ⟩ := a
  refine or_elim ?_ ((procAHyp_pwp (D := D) hA hy hSw hK Nat.zero_lt_two _).trans
    (pwp_mono_hyp fun _ => or_intro_r))
  iintro ⟨%h, %ha, Hpc, Hra, Hrun, Hc, Hbirth, #Hst⟩
  obtain ⟨rfl, rfl⟩ := ha
  iapply fork_spec hP hB hy hSw hK pwp_hstep pwp_hdep (fun _ => or_intro_r)
    (fun _ => pwp_of_bot.trans or_intro_r)
  iframe Hpc Hrun Hbirth Hst
  iintro Hpc Hrun
  ileft
  iright
  iexists h
  isplitr
  · ipureintro; exact ⟨rfl, rfl⟩
  iframe Hpc Hra Hrun Hc

/-- **The parent**: from its prologue on hart `h`, with any return address, the resources of
process `0` running on `h`, its counter, the child's birth resources and the state invariant of
process `1`, the thread is safe against the store's interface. It creates the child (`fork_spec`)
and then runs `procA` as process `0` for ever. -/
theorem parent_spec (hP : Contains P parentCode) (hA : Contains P procACode)
    (hB : Contains P procBCode) (hy : Contains P (yieldCode sw)) (hSw : Sw sw)
    (hK : KernelCtx cs Pay) {h r : Nat} {Φ : Empty → KProp Nat B GF} :
    iprop(MCell.pc h ↦ₘ aParent ∗ MCell.reg h .ra ↦ₘ r ∗ procRun 0 h ∗
      (∃ v, MCell.mem (cntAddr 0) ↦ₘ v) ∗ childBirth ∗ stInv Nst 1) ⊢
      kwp 1 D P Sw cs Pay (cut 1) (.run h) Φ := by
  iintro ⟨Hpc, Hra, Hrun, Hc, Hbirth, #Hst⟩
  iapply pwp_pcoind (parentHyp_pwp (D := D) (Nst := Nst) hP hA hB hy hSw hK)
  ileft
  iexists h
  isplitr
  · ipureintro; exact ⟨rfl, rfl⟩
  iframe Hpc Hrun Hc Hbirth Hst
  iexists r
  iexact Hra

/-- The initial continuation of process `0`: resumed at the prologue on any hart with its
payload, from its counter, the child's birth resources and the state invariant of process `1`
(`parent_spec`, by `resume_of_kwp`). -/
theorem parent_resume (hP : Contains P parentCode) (hA : Contains P procACode)
    (hB : Contains P procBCode) (hy : Contains P (yieldCode sw)) (hSw : Sw sw)
    (hK : KernelCtx cs Pay) :
    iprop((∃ v, MCell.mem (cntAddr 0) ↦ₘ v) ∗ childBirth ∗ stInv Nst 1) ⊢
      resume 1 P Pay (fun a => kwp 1 D P Sw cs Pay a.1 a.2.1 a.2.2) (ctxAddr 0) aParent :=
  resume_of_kwp hK Nat.zero_lt_two fun _ => parent_spec hP hA hB hy hSw hK

/-! ## The program -/

/-- The code of the fork kernel: the scheduler, the switch as the `swtch` instruction (at
`aSwtch`), `yield`, `procA`, `procB` and the parent's prologue. -/
def forkCode : List (Nat × Instr) :=
  schedCode aSwtch ++ swtchCode ++ yieldCode aSwtch ++ procACode ++ procBCode ++ parentCode

/-- The program of the fork kernel. Interrupts stay off, so the trap handler is never used. -/
def forkProg : Program where
  instr a := List.lookup a forkCode
  tvec := 0

/-- The program contains the scheduler. -/
theorem forkProg_sched : Contains forkProg (schedCode aSwtch) := by unfold Contains; decide

/-- The switch of the program is the `swtch` instruction at `aSwtch`. -/
theorem forkProg_swtch : IsSwtch forkProg aSwtch := by decide

/-- The program contains `yield`. -/
theorem forkProg_yield : Contains forkProg (yieldCode aSwtch) := by unfold Contains; decide

/-- The program contains `procA`. -/
theorem forkProg_procA : Contains forkProg procACode := by unfold Contains; decide

/-- The program contains `procB`. -/
theorem forkProg_procB : Contains forkProg procBCode := by unfold Contains; decide

/-- The program contains the parent's prologue. -/
theorem forkProg_parent : Contains forkProg parentCode := by unfold Contains; decide

/-! ## The initialisation -/

/-- The initial contents of the cells: `tp` of each hart at its scheduler's save cell, process
`1`'s state cell at `1` (running: not runnable, and nobody runs it), process `0`'s save cell at the
parent's prologue, every other cell `0` (both harts at the scheduler, interrupts off, process `0`
runnable, the ghost tokens present). -/
def forkVal : MCell → Nat
  | .reg h .tp => sctxAddr h
  | .mem 21 => 1
  | .mem 30 => aParent
  | _ => 0

/-- The initial state of the fork kernel: every cell is present, with `forkVal`. -/
def forkInit : MState := fun c => some (forkVal c)

/-- The content of a cell of the initial state. -/
theorem forkInit_eq {l : MCell} {v : Nat} (h : forkInit l = some v) : v = forkVal l :=
  (Option.some.inj h).symm

/-- **The initialisation**, from the initial cells (those of the cooperative kernel,
`coopCells`): `boot_wp`, with process `0` runnable with `tokA` of its context and process `1`
running; the slot of process `0` holds its initial record, from `parent_resume`, which keeps the
child's birth resources and the state invariant of process `1`, and the child's holds `tokA` of
its context. -/
theorem fork_wp [Stratified D] {Φ : Empty → KProp Nat B GF} :
    iprop([∗list] l ∈ coopCells, ∃ v, ⌜forkInit l = some v⌝ ∗ l ↦ₘ v) ⊢
      fupd coopDom (dec D) coopDom coopDom
        (pwp coopDom (dec D) ∅ ⊥ coopDom (.boot : MExpr forkProg) Φ) := by
  refine bigSepL_append.1.trans ?_
  iintro ⟨Hsched, ⟨%s0, %g0, Hst0⟩, ⟨%t0, %k0, HAp0⟩, ⟨%s1, %g1, Hst1⟩, ⟨%t1, %k1, HAp1⟩,
    ⟨%c0, %d0, Hctx0⟩, ⟨%u0, %j0, HBp0⟩, ⟨%c1, -, Hctx1⟩, ⟨%u1, %j1, HBp1⟩,
    ⟨%n0, -, Hc0⟩, ⟨%n1, -, Hc1⟩, ⟨%x1, -, Hx1⟩, -⟩
  obtain rfl : s0 = 0 := forkInit_eq g0
  obtain rfl : t0 = 0 := forkInit_eq k0
  obtain rfl : s1 = 1 := forkInit_eq g1
  obtain rfl : t1 = 0 := forkInit_eq k1
  obtain rfl : c0 = aParent := forkInit_eq d0
  obtain rfl : u0 = 0 := forkInit_eq j0
  obtain rfl : u1 = 0 := forkInit_eq j1
  iapply boot_wp (σ := forkInit) forkProg_sched forkProg_swtch kernelCtx_coop swtch_linked
    (by decide)
  iframe Hsched
  isplitl [Hst0 HAp0]
  · iapply stBody_runnable; iframe Hst0 HAp0
  isplitl [Hst1]
  · iapply stBody_running; iexact Hst1
  iintro - #HI1
  isplitl [Hctx0 HBp0 Hc0 Hctx1 HBp1 Hc1 Hx1]
  · ileft
    iframe HBp0
    iexists aParent
    iframe Hctx0
    iapply parent_resume forkProg_parent forkProg_procA forkProg_procB forkProg_yield
      forkProg_swtch kernelCtx_coop
    isplitl [Hc0]
    · iexists _; iexact Hc0
    isplitl [Hctx1 HBp1 Hc1 Hx1]
    · isplitl [Hctx1]
      · iexists _; iexact Hctx1
      iframe HBp1
      isplitl [Hc1]
      · iexists _; iexact Hc1
      · iexists _; iexact Hx1
    · iexact HI1
  · iright; iexact HAp1

/-! ## The closed world -/

/-- **The fork kernel is safe.** In the closed world (the base `KBase`, `noLabelDec`), from
`forkInit`, however the two harts interleave, before and after the child is created, no thread of
any reachable configuration is stuck. -/
theorem fork_safe (es' : List (MExpr forkProg)) (σ' : MState)
    (hsteps : ([.boot], forkInit) -·->ₜₚ* (es', σ')) : ∀ e' ∈ es', NotStuck (e', σ') :=
  safe_of_wp (ls := coopCells) (by decide) (fun _ _ => Option.some_ne_none _)
    (fork_wp (D := noLabelDec (B := KBase) (GF := Over NoLabels RegF))) es' σ' hsteps

end NoStepIndex.Kernel

end

end

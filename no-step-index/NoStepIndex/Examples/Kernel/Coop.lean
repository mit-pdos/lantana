import NoStepIndex.Examples.Kernel.Sched

/-! # A cooperative kernel (header to be written) -/

noncomputable section

namespace NoStepIndex.Kernel
open Iris BI Iris.ProofMode Registry BigSepL
open Iris.ProgramLogic Iris.ProgramLogic.Language Language.Notation PrimStep

/-! ## The processes -/

/-- The counter of process `p`, its first private cell. -/
abbrev cntAddr (p : Nat) : Nat := p + 40

/-- The second private cell of process `p` (used by `procB`). -/
abbrev auxAddr (p : Nat) : Nat := p + 50

/-- The address of `procA`. -/
abbrev aProcA : Nat := 27

/-- The address of `procB`. -/
abbrev aProcB : Nat := 33

/-- `procA`: increment the counter of the running process, yield, for ever. -/
def procACode : List (Nat × Instr) :=
  [(27, .load .k0 .tp 1), (28, .load .a0 .k0 40), (29, .addi .a0 .a0 1),
    (30, .store .a0 .k0 40), (31, .jal aYield), (32, .j aProcA)]

/-- `procB`: add `2` to the second private cell, yield, increment the counter, yield, for ever (two
call sites of `yield`; the running process is read again after each, as the hart may differ). -/
def procBCode : List (Nat × Instr) :=
  [(33, .load .k0 .tp 1), (34, .load .a0 .k0 50), (35, .addi .a0 .a0 2),
    (36, .store .a0 .k0 50), (37, .jal aYield), (38, .load .k0 .tp 1), (39, .load .a0 .k0 40),
    (40, .addi .a0 .a0 1), (41, .store .a0 .k0 40), (42, .jal aYield), (43, .j aProcB)]

variable {U : Type → Type} {D : (r : Nat) → U (Carrier KBase U r) → KProp Nat U}
  {P : Program} {cs : List Nat} {Pay : Nat → Nat → KProp Nat U}

/-- The interrupt flag of a running process: taken out of its resources and put back. -/
theorem procRun_ie {p h : Nat} :
    procRun (U := U) p h ⊢ iprop(Cell.ie h ↦ₘ 0 ∗ (Cell.ie h ↦ₘ 0 -∗ procRun p h)) := by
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
    iprop(Cell.ie h ↦ₘ 0 ∗ Cell.reg h .a0 ↦ₘ va ∗ Cell.reg h .k0 ↦ₘ vk ∗
      Cell.reg h .tp ↦ₘ sctxAddr h ∗ Cell.mem (curAddr h) ↦ₘ p ∗ (∃ v, Cell.reg h .t0 ↦ₘ v) ∗
      tokA (sctxAddr h) ∗ (∃ v, Cell.mem (ctxAddr p) ↦ₘ v) ∗ tokB (ctxAddr p)) ⊢
      procRun (U := U) p h := by
  iintro ⟨Hie, Ha0, Hk0, Htp, Hcur, Ht0, HAs, Hctx, HB⟩
  isplitl [Hie Ha0 Hk0 Htp Hcur Ht0 HAs]
  · isplitr
    · ipureintro; exact hh
    isplitl [Hie]
    · iexact Hie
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

/-- The loop head of `procA` as process `p`: on some hart `h`, at `procA`, with any return
address, the resources of `p` running on `h`, and the counter of `p`. -/
abbrev procAHyp (p : Nat) : KCfg Nat U P → KProp Nat U := fun a =>
  iprop(∃ h, ⌜a.1 = cut 1 ∧ a.2.1 = .run h⌝ ∗ Cell.pc h ↦ₘ aProcA ∗
    (∃ r, Cell.reg h .ra ↦ₘ r) ∗ procRun p h ∗ ∃ v, Cell.mem (cntAddr p) ↦ₘ v)

/-- One round of `procA`: the loop head comes back after `yield`, possibly on another hart. -/
theorem procAHyp_ipwp (hP : Contains P procACode) (hy : Contains P yieldCode)
    (hK : KernelCtx cs Pay) {p : Nat} (hp : p < 2) (a : KCfg Nat U P) :
    procAHyp p a ⊢
      ipwp (cut 1) (dec D) (storeIface 1 D P cs Pay) (procAHyp p) a.1 a.2.1 a.2.2 := by
  obtain ⟨E, e, Φ⟩ := a
  have i27 : P.instr 27 = some (.load .k0 .tp 1) := hP.get (by simp [procACode])
  have i28 : P.instr 28 = some (.load .a0 .k0 40) := hP.get (by simp [procACode])
  have i29 : P.instr 29 = some (.addi .a0 .a0 1) := hP.get (by simp [procACode])
  have i30 : P.instr 30 = some (.store .a0 .k0 40) := hP.get (by simp [procACode])
  have i31 : P.instr 31 = some (.jal aYield) := hP.get (by simp [procACode])
  have i32 : P.instr 32 = some (.j aProcA) := hP.get (by simp [procACode])
  iintro ⟨%h, %ha, Hpc, ⟨%r, Hra⟩,
    ⟨⟨%hh, Hie, ⟨%va, Ha0⟩, Ht0, ⟨%vk, Hk0⟩, Htp, Hcur, HAs⟩, Hctx, HB⟩, ⟨%v, Hc⟩⟩
  obtain ⟨rfl, rfl⟩ := ha
  iapply step_load ipwp_hstep (v := vk) (x := sctxAddr h) (off := 1) (m := p) i27
  iframe Hpc Hie Hk0 Htp Hcur
  iintro ⟨Hpc, Hie, Hk0, Htp, Hcur⟩
  iright
  iapply step_load ipwp_hstep (v := va) (x := p) (off := 40) (m := v) i28
  iframe Hpc Hie Ha0 Hk0 Hc
  iintro ⟨Hpc, Hie, Ha0, Hk0, Hc⟩
  iright
  iapply step_addi_self ipwp_hstep (x := v) i29
  iframe Hpc Hie Ha0
  iintro ⟨Hpc, Hie, Ha0⟩
  iright
  iapply step_store ipwp_hstep (v := v + 1) (x := p) (m := v) i30
  iframe Hpc Hie Ha0 Hk0 Hc
  iintro ⟨Hpc, Hie, Ha0, Hk0, Hc⟩
  iright
  iapply step_jal ipwp_hstep (r := r) i31
  iframe Hpc Hie Hra
  iintro ⟨Hpc, Hie, Hra⟩
  iright
  iapply yield_spec hy hK ipwp_hstep ipwp_hsw (fun _ => or_intro_r) hp (r := 31 + 1)
  iframe Hpc Hra
  isplitl [Hie Ha0 Hk0 Htp Hcur Ht0 HAs Hctx HB]
  · iapply procRun_intro (va := v + 1) (vk := p) hh
    iframe Hie Ha0 Hk0 Htp Hcur Ht0 HAs Hctx HB
  iintro %h' Hpc Hra Hrun
  icases procRun_ie $$ Hrun with ⟨Hie, Hrun⟩
  iright
  iapply step_j ipwp_hstep i32
  iframe Hpc Hie
  iintro ⟨Hpc, Hie⟩
  ileft
  iexists h'
  isplitr
  · ipureintro; exact ⟨rfl, rfl⟩
  iframe Hpc
  isplitl [Hra]
  · iexists _; iexact Hra
  isplitl [Hie Hrun]
  · iapply Hrun $$ Hie
  · iexists _; iexact Hc

/-- **`procA`** as process `p`: from `procA` on hart `h`, with any return address, the resources
of `p` running on `h` and its counter, the thread is safe against the store's interface. Only
`yield_spec` is used: nothing about the scheduler or the other process. -/
theorem procA_spec (hP : Contains P procACode) (hy : Contains P yieldCode)
    (hK : KernelCtx cs Pay) {p h r : Nat} (hp : p < 2) {Φ : Empty → KProp Nat U} :
    iprop(Cell.pc h ↦ₘ aProcA ∗ Cell.reg h .ra ↦ₘ r ∗ procRun p h ∗
      (∃ v, Cell.mem (cntAddr p) ↦ₘ v)) ⊢ kwp 1 D P cs Pay (cut 1) (.run h) Φ := by
  iintro ⟨Hpc, Hra, Hrun, Hc⟩
  iapply iwp_pcoind storeIface_mono (procAHyp_ipwp (D := D) hP hy hK hp)
  iexists h
  isplitr
  · ipureintro; exact ⟨rfl, rfl⟩
  iframe Hpc Hrun Hc
  iexists r
  iexact Hra

/-- The loop head of `procB` as process `p`: on some hart `h`, at `procB`, with any return
address, the resources of `p` running on `h`, and the two private cells of `p`. -/
abbrev procBHyp (p : Nat) : KCfg Nat U P → KProp Nat U := fun a =>
  iprop(∃ h, ⌜a.1 = cut 1 ∧ a.2.1 = .run h⌝ ∗ Cell.pc h ↦ₘ aProcB ∗
    (∃ r, Cell.reg h .ra ↦ₘ r) ∗ procRun p h ∗ (∃ v, Cell.mem (cntAddr p) ↦ₘ v) ∗
    ∃ v, Cell.mem (auxAddr p) ↦ₘ v)

/-- One round of `procB`: two calls of `yield`, each resumed possibly on another hart; the loop
head comes back after the second. -/
theorem procBHyp_ipwp (hP : Contains P procBCode) (hy : Contains P yieldCode)
    (hK : KernelCtx cs Pay) {p : Nat} (hp : p < 2) (a : KCfg Nat U P) :
    procBHyp p a ⊢
      ipwp (cut 1) (dec D) (storeIface 1 D P cs Pay) (procBHyp p) a.1 a.2.1 a.2.2 := by
  obtain ⟨E, e, Φ⟩ := a
  have i33 : P.instr 33 = some (.load .k0 .tp 1) := hP.get (by simp [procBCode])
  have i34 : P.instr 34 = some (.load .a0 .k0 50) := hP.get (by simp [procBCode])
  have i35 : P.instr 35 = some (.addi .a0 .a0 2) := hP.get (by simp [procBCode])
  have i36 : P.instr 36 = some (.store .a0 .k0 50) := hP.get (by simp [procBCode])
  have i37 : P.instr 37 = some (.jal aYield) := hP.get (by simp [procBCode])
  have i38 : P.instr 38 = some (.load .k0 .tp 1) := hP.get (by simp [procBCode])
  have i39 : P.instr 39 = some (.load .a0 .k0 40) := hP.get (by simp [procBCode])
  have i40 : P.instr 40 = some (.addi .a0 .a0 1) := hP.get (by simp [procBCode])
  have i41 : P.instr 41 = some (.store .a0 .k0 40) := hP.get (by simp [procBCode])
  have i42 : P.instr 42 = some (.jal aYield) := hP.get (by simp [procBCode])
  have i43 : P.instr 43 = some (.j aProcB) := hP.get (by simp [procBCode])
  iintro ⟨%h, %ha, Hpc, ⟨%r, Hra⟩,
    ⟨⟨%hh, Hie, ⟨%va, Ha0⟩, Ht0, ⟨%vk, Hk0⟩, Htp, Hcur, HAs⟩, Hctx, HB⟩, Hc, ⟨%w, Hx⟩⟩
  obtain ⟨rfl, rfl⟩ := ha
  -- the first half: the second private cell
  iapply step_load ipwp_hstep (v := vk) (x := sctxAddr h) (off := 1) (m := p) i33
  iframe Hpc Hie Hk0 Htp Hcur
  iintro ⟨Hpc, Hie, Hk0, Htp, Hcur⟩
  iright
  iapply step_load ipwp_hstep (v := va) (x := p) (off := 50) (m := w) i34
  iframe Hpc Hie Ha0 Hk0 Hx
  iintro ⟨Hpc, Hie, Ha0, Hk0, Hx⟩
  iright
  iapply step_addi_self ipwp_hstep (x := w) i35
  iframe Hpc Hie Ha0
  iintro ⟨Hpc, Hie, Ha0⟩
  iright
  iapply step_store ipwp_hstep (v := w + 2) (x := p) (m := w) i36
  iframe Hpc Hie Ha0 Hk0 Hx
  iintro ⟨Hpc, Hie, Ha0, Hk0, Hx⟩
  iright
  iapply step_jal ipwp_hstep (r := r) i37
  iframe Hpc Hie Hra
  iintro ⟨Hpc, Hie, Hra⟩
  iright
  iapply yield_spec hy hK ipwp_hstep ipwp_hsw (fun _ => or_intro_r) hp (r := 37 + 1)
  iframe Hpc Hra
  isplitl [Hie Ha0 Hk0 Htp Hcur Ht0 HAs Hctx HB]
  · iapply procRun_intro (va := w + 2) (vk := p) hh
    iframe Hie Ha0 Hk0 Htp Hcur Ht0 HAs Hctx HB
  -- the second half, on hart `h'`: the counter
  iintro %h' Hpc Hra
    ⟨⟨%hh', Hie, ⟨%va, Ha0⟩, Ht0, ⟨%vk, Hk0⟩, Htp, Hcur, HAs⟩, Hctx, HB⟩
  icases Hc with ⟨%v, Hc⟩
  iright
  iapply step_load ipwp_hstep (v := vk) (x := sctxAddr h') (off := 1) (m := p) i38
  iframe Hpc Hie Hk0 Htp Hcur
  iintro ⟨Hpc, Hie, Hk0, Htp, Hcur⟩
  iright
  iapply step_load ipwp_hstep (v := va) (x := p) (off := 40) (m := v) i39
  iframe Hpc Hie Ha0 Hk0 Hc
  iintro ⟨Hpc, Hie, Ha0, Hk0, Hc⟩
  iright
  iapply step_addi_self ipwp_hstep (x := v) i40
  iframe Hpc Hie Ha0
  iintro ⟨Hpc, Hie, Ha0⟩
  iright
  iapply step_store ipwp_hstep (v := v + 1) (x := p) (m := v) i41
  iframe Hpc Hie Ha0 Hk0 Hc
  iintro ⟨Hpc, Hie, Ha0, Hk0, Hc⟩
  iright
  iapply step_jal ipwp_hstep (r := 37 + 1) i42
  iframe Hpc Hie Hra
  iintro ⟨Hpc, Hie, Hra⟩
  iright
  iapply yield_spec hy hK ipwp_hstep ipwp_hsw (fun _ => or_intro_r) hp (r := 42 + 1)
  iframe Hpc Hra
  isplitl [Hie Ha0 Hk0 Htp Hcur Ht0 HAs Hctx HB]
  · iapply procRun_intro (va := v + 1) (vk := p) hh'
    iframe Hie Ha0 Hk0 Htp Hcur Ht0 HAs Hctx HB
  -- back to the loop head, on hart `h''`
  iintro %h'' Hpc Hra Hrun
  icases procRun_ie $$ Hrun with ⟨Hie, Hrun⟩
  iright
  iapply step_j ipwp_hstep i43
  iframe Hpc Hie
  iintro ⟨Hpc, Hie⟩
  ileft
  iexists h''
  isplitr
  · ipureintro; exact ⟨rfl, rfl⟩
  iframe Hpc
  isplitl [Hra]
  · iexists _; iexact Hra
  isplitl [Hie Hrun]
  · iapply Hrun $$ Hie
  isplitl [Hc]
  · iexists _; iexact Hc
  · iexists _; iexact Hx

/-- **`procB`** as process `p`: from `procB` on hart `h`, with any return address, the resources
of `p` running on `h` and its two private cells, the thread is safe against the store's
interface. Only `yield_spec` is used, at two call sites. -/
theorem procB_spec (hP : Contains P procBCode) (hy : Contains P yieldCode)
    (hK : KernelCtx cs Pay) {p h r : Nat} (hp : p < 2) {Φ : Empty → KProp Nat U} :
    iprop(Cell.pc h ↦ₘ aProcB ∗ Cell.reg h .ra ↦ₘ r ∗ procRun p h ∗
      (∃ v, Cell.mem (cntAddr p) ↦ₘ v) ∗ (∃ v, Cell.mem (auxAddr p) ↦ₘ v)) ⊢
      kwp 1 D P cs Pay (cut 1) (.run h) Φ := by
  iintro ⟨Hpc, Hra, Hrun, Hc, Hx⟩
  iapply iwp_pcoind storeIface_mono (procBHyp_ipwp (D := D) hP hy hK hp)
  iexists h
  isplitr
  · ipureintro; exact ⟨rfl, rfl⟩
  iframe Hpc Hrun Hc Hx
  iexists r
  iexact Hra

end NoStepIndex.Kernel

end

import NoStepIndex.Examples.Kernel.Rules
import NoStepIndex.Tower.Heap
import NoStepIndex.Tower.Adequacy
import NoStepIndex.Tower.Decoder

/-! # Smoke tests of the machine

Two programs, each verified by parameterized coinduction (`pwp_pcoind`) with the rules of
`Examples/Kernel/Rules.lean` at the pair `(X ∨ pwp S d ∅ X, pwp S d ∅ X)` (`pwp_hstep`) for the
loop and at `(pwp S d ∅ ⊥, pwp S d ∅ ⊥)` (`pwp_bot_hstep`) for the code before it, and each safe
in the closed world (`pwp_adequacy`, from an explicit initial state, at the ranks `Nat` with no
application labels):
in every reachable configuration, no thread is stuck. This checks the instance of `Language`,
the state interpretation and the initialisation of the heap (`exists_heap_init`).

* `countProg`, `0: li a0 5; 1: addi a0 a0 1; 2: j 1`, both harts from `pc = 0`, `ie = 0`: the
  loop head is `countHyp` (`pc = 1`, any `a0`); `count_wp`, `count_safe`.
* `trapProg`, `0: ei; 1: j 1` with the handler `2: iret` (`tvec = 2`), both harts from `pc = 0`,
  `ie = 0`: once interrupts are on, every step of `j 1` may be a timer trap into the handler,
  which returns at once. The loop head is `trapHyp` (`pc = 1`, `ie = 1`, any `epc`); the trap
  continuation of `step_j_trap` runs `iret` (`step_iret`) back to it; `trap_wp`, `trap_safe`. -/

noncomputable section

namespace NoStepIndex.Kernel.Smoke
open Iris BI Iris.ProofMode Registry ORA
open Iris.ProgramLogic Iris.ProgramLogic.Language Language.Notation PrimStep

/-! ## The programs -/

/-- The counter: `0: li a0 5; 1: addi a0 a0 1; 2: j 1`. -/
def countProg : Program where
  instr
    | 0 => some (.li .a0 5)
    | 1 => some (.addi .a0 .a0 1)
    | 2 => some (.j 1)
    | _ => none
  tvec := 0

/-- A loop with interrupts on and a handler that returns at once: `0: ei; 1: j 1; 2: iret`,
with the trap vector at `2`. -/
def trapProg : Program where
  instr
    | 0 => some .ei
    | 1 => some (.j 1)
    | 2 => some .iret
    | _ => none
  tvec := 2

/-! ## The weakest preconditions -/

section generic

variable {PROP : Type _} [BI PROP] [BIAffine PROP] [BIUpdate PROP] {Nm K : Type _}
  [Registry PROP Nm K] [HeapG PROP MCell Nat] {S : NSet Nm} {d : K → PROP}

/-- The loop head of the counter: hart `h` at `1`, interrupts off, any value in `a0`. -/
abbrev countHyp : NSet Nm × MExpr countProg × (Empty → PROP) → PROP := fun a =>
  iprop(∃ h, ⌜a.2.1 = .run h⌝ ∗ MCell.pc h ↦ₘ 1 ∗ MCell.ie h ↦ₘ 0 ∗ ∃ v, MCell.reg h .a0 ↦ₘ v)

/-- One round of the counter's loop, `addi a0 a0 1` and `j 1`, back to the loop head. -/
theorem countHyp_pwp (a : NSet Nm × MExpr countProg × (Empty → PROP)) :
    countHyp a ⊢ pwp S d ∅ countHyp a.1 a.2.1 a.2.2 := by
  obtain ⟨E, e, Φ⟩ := a
  iintro ⟨%h, %he, Hpc, Hie, %v, Ha0⟩
  obtain rfl : e = .run h := he
  iapply step_addi_self pwp_hstep (a := 1) (x := v) rfl
  isplitl [Hpc]
  · iexact Hpc
  isplitl [Hie]
  · iexact Hie
  isplitl [Ha0]
  · iexact Ha0
  iintro ⟨Hpc, Hie, Ha0⟩
  iright
  iapply step_j pwp_hstep (a := 1 + 1) rfl
  isplitl [Hpc]
  · iexact Hpc
  isplitl [Hie]
  · iexact Hie
  iintro ⟨Hpc, Hie⟩
  ileft
  iexists h
  isplitr
  · ipureintro
    rfl
  isplitl [Hpc]
  · iexact Hpc
  isplitl [Hie]
  · iexact Hie
  iexists v + 1
  iexact Ha0

/-- Hart `h` of the counter, from `pc = 0` and `ie = 0`: `li a0 5`, then the loop for ever. -/
theorem count_run (h v : Nat) {E : NSet Nm} {Φ : Empty → PROP} :
    iprop(MCell.pc h ↦ₘ 0 ∗ MCell.ie h ↦ₘ 0 ∗ MCell.reg h .a0 ↦ₘ v) ⊢
      pwp S d ∅ ⊥ E (.run h : MExpr countProg) Φ := by
  iintro ⟨Hpc, Hie, Ha0⟩
  iapply step_li pwp_bot_hstep (a := 0) (v := v) rfl
  isplitl [Hpc]
  · iexact Hpc
  isplitl [Hie]
  · iexact Hie
  isplitl [Ha0]
  · iexact Ha0
  iintro ⟨Hpc, Hie, Ha0⟩
  iapply pwp_pcoind countHyp_pwp
  iexists h
  isplitr
  · ipureintro
    rfl
  isplitl [Hpc]
  · iexact Hpc
  isplitl [Hie]
  · iexact Hie
  iexists 5
  iexact Ha0

/-- The counter, from `boot`: both harts run it from `pc = 0`, `ie = 0`. -/
theorem count_wp {E : NSet Nm} {Φ : Empty → PROP} :
    iprop(MCell.pc 0 ↦ₘ 0 ∗ MCell.ie 0 ↦ₘ 0 ∗ MCell.reg 0 .a0 ↦ₘ 0 ∗
      MCell.pc 1 ↦ₘ 0 ∗ MCell.ie 1 ↦ₘ 0 ∗ MCell.reg 1 .a0 ↦ₘ 0) ⊢
        pwp S d ∅ ⊥ E (.boot : MExpr countProg) Φ := by
  iintro ⟨Hpc0, Hie0, Ha0, Hpc1, Hie1, Ha1⟩
  iapply step_boot pwp_bot_hstep
  isplitl [Hpc0 Hie0 Ha0]
  · iapply count_run 0 0
    isplitl [Hpc0]
    · iexact Hpc0
    isplitl [Hie0]
    · iexact Hie0
    · iexact Ha0
  · iapply count_run 1 0
    isplitl [Hpc1]
    · iexact Hpc1
    isplitl [Hie1]
    · iexact Hie1
    · iexact Ha1

/-- The loop head of the trap program: hart `h` at `1`, interrupts on, any value in `epc`. -/
abbrev trapHyp : NSet Nm × MExpr trapProg × (Empty → PROP) → PROP := fun a =>
  iprop(∃ h, ⌜a.2.1 = .run h⌝ ∗ MCell.pc h ↦ₘ 1 ∗ MCell.ie h ↦ₘ 1 ∗ ∃ e, MCell.epc h ↦ₘ e)

/-- One round of the trap program's loop: `j 1` back to the loop head, or a timer trap into the
handler, whose `iret` returns to the loop head. -/
theorem trapHyp_pwp (a : NSet Nm × MExpr trapProg × (Empty → PROP)) :
    trapHyp a ⊢ pwp S d ∅ trapHyp a.1 a.2.1 a.2.2 := by
  obtain ⟨E, e, Φ⟩ := a
  iintro ⟨%h, %he, Hpc, Hie, Hepc⟩
  obtain rfl : e = .run h := he
  iapply step_j_trap pwp_hstep (a := 1) rfl
  isplitl [Hpc]
  · iexact Hpc
  isplitl [Hie]
  · iexact Hie
  isplitl [Hepc]
  · iexact Hepc
  isplit
  · iintro ⟨Hpc, Hie, Hepc⟩
    ileft
    iexists h
    isplitr
    · ipureintro
      rfl
    isplitl [Hpc]
    · iexact Hpc
    isplitl [Hie]
    · iexact Hie
    · iexact Hepc
  · iintro ⟨Hpc, Hie, Hepc⟩
    iright
    iapply step_iret pwp_hstep (a := trapProg.tvec) rfl
    isplitl [Hpc]
    · iexact Hpc
    isplitl [Hie]
    · iexact Hie
    isplitl [Hepc]
    · iexact Hepc
    iintro ⟨Hpc, Hie, Hepc⟩
    ileft
    iexists h
    isplitr
    · ipureintro
      rfl
    isplitl [Hpc]
    · iexact Hpc
    isplitl [Hie]
    · iexact Hie
    iexists 1
    iexact Hepc

/-- Hart `h` of the trap program, from `pc = 0` and `ie = 0`: `ei`, then the loop for ever. -/
theorem trap_run (h e : Nat) {E : NSet Nm} {Φ : Empty → PROP} :
    iprop(MCell.pc h ↦ₘ 0 ∗ MCell.ie h ↦ₘ 0 ∗ MCell.epc h ↦ₘ e) ⊢
      pwp S d ∅ ⊥ E (.run h : MExpr trapProg) Φ := by
  iintro ⟨Hpc, Hie, Hepc⟩
  iapply step_ei pwp_bot_hstep (a := 0) rfl
  isplitl [Hpc]
  · iexact Hpc
  isplitl [Hie]
  · iexact Hie
  iintro ⟨Hpc, Hie⟩
  iapply pwp_pcoind trapHyp_pwp
  iexists h
  isplitr
  · ipureintro
    rfl
  isplitl [Hpc]
  · iexact Hpc
  isplitl [Hie]
  · iexact Hie
  iexists e
  iexact Hepc

/-- The trap program, from `boot`: both harts run it from `pc = 0`, `ie = 0`. -/
theorem trap_wp {E : NSet Nm} {Φ : Empty → PROP} :
    iprop(MCell.pc 0 ↦ₘ 0 ∗ MCell.ie 0 ↦ₘ 0 ∗ MCell.epc 0 ↦ₘ 0 ∗
      MCell.pc 1 ↦ₘ 0 ∗ MCell.ie 1 ↦ₘ 0 ∗ MCell.epc 1 ↦ₘ 0) ⊢
        pwp S d ∅ ⊥ E (.boot : MExpr trapProg) Φ := by
  iintro ⟨Hpc0, Hie0, He0, Hpc1, Hie1, He1⟩
  iapply step_boot pwp_bot_hstep
  isplitl [Hpc0 Hie0 He0]
  · iapply trap_run 0 0
    isplitl [Hpc0]
    · iexact Hpc0
    isplitl [Hie0]
    · iexact Hie0
    · iexact He0
  · iapply trap_run 1 0
    isplitl [Hpc1]
    · iexact Hpc1
    isplitl [Hie1]
    · iexact Hie1
    · iexact He1

end generic

/-! ## The closed world -/

/-- No application labels: the closed instance has native invariants only (and uses none). -/
abbrev NoLabels : Type → Type := fun _ => PEmpty

/-- The base of the closed instance: the heap of cells, and no further ghost state. -/
abbrev MBase : Type := HeapCam MCell Nat × Unit

/-- The propositions of the closed instance, at the ranks `Nat`. -/
abbrev MProp : Type := IProp Nat MBase NoLabels

/-- The decoder of the closed instance: there is no application label to interpret. -/
def noLabelDec : (r : Nat) → NoLabels (Carrier MBase NoLabels r) → MProp :=
  fun _ u => nomatch u

/-- The initial state of the counter: every program counter, interrupt flag and `a0` is `0`, and
no other cell is present. -/
def countInit : MState
  | .pc _ => some 0
  | .ie _ => some 0
  | .reg _ .a0 => some 0
  | _ => none

/-- The initial state of the trap program: every program counter, interrupt flag and `epc` is
`0`, and no other cell is present. -/
def trapInit : MState
  | .pc _ => some 0
  | .ie _ => some 0
  | .epc _ => some 0
  | _ => none

/-- The counter is safe: from `countInit`, however the two harts interleave, no thread of any
reachable configuration is stuck. -/
theorem count_safe (es' : List (MExpr countProg)) (σ' : MState)
    (hsteps : ([.boot], countInit) -·->ₜₚ* (es', σ')) : ∀ e' ∈ es', NotStuck (e', σ') := by
  obtain ⟨b, hb, hinit⟩ := exists_heap_init (I := Nat) (G := Unit) (U := NoLabels) countInit
    (ls := [.pc 0, .ie 0, .reg 0 .a0, .pc 1, .ie 1, .reg 1 .a0]) (by decide) (by decide)
    unit_valid
  refine (pwp_adequacy (S := NSet.univ) (d := dec noLabelDec) (φ := fun _ => True) hb ?_ es' σ'
    hsteps).1
  refine hinit.trans ?_
  iintro ⟨HSI, Hls, -⟩
  icases BigSepL.bigSepL_cons.1 $$ Hls with ⟨⟨%v₁, %h₁, H₁⟩, Hls⟩
  icases BigSepL.bigSepL_cons.1 $$ Hls with ⟨⟨%v₂, %h₂, H₂⟩, Hls⟩
  icases BigSepL.bigSepL_cons.1 $$ Hls with ⟨⟨%v₃, %h₃, H₃⟩, Hls⟩
  icases BigSepL.bigSepL_cons.1 $$ Hls with ⟨⟨%v₄, %h₄, H₄⟩, Hls⟩
  icases BigSepL.bigSepL_cons.1 $$ Hls with ⟨⟨%v₅, %h₅, H₅⟩, Hls⟩
  icases BigSepL.bigSepL_cons.1 $$ Hls with ⟨⟨%v₆, %h₆, H₆⟩, -⟩
  cases h₁; cases h₂; cases h₃; cases h₄; cases h₅; cases h₆
  imodintro
  isplitl [HSI]
  · iexact HSI
  iapply count_wp
  isplitl [H₁]
  · iexact H₁
  isplitl [H₂]
  · iexact H₂
  isplitl [H₃]
  · iexact H₃
  isplitl [H₄]
  · iexact H₄
  isplitl [H₅]
  · iexact H₅
  · iexact H₆

/-- The trap program is safe: from `trapInit`, however the two harts interleave and wherever the
timer traps are taken, no thread of any reachable configuration is stuck. -/
theorem trap_safe (es' : List (MExpr trapProg)) (σ' : MState)
    (hsteps : ([.boot], trapInit) -·->ₜₚ* (es', σ')) : ∀ e' ∈ es', NotStuck (e', σ') := by
  obtain ⟨b, hb, hinit⟩ := exists_heap_init (I := Nat) (G := Unit) (U := NoLabels) trapInit
    (ls := [.pc 0, .ie 0, .epc 0, .pc 1, .ie 1, .epc 1]) (by decide) (by decide) unit_valid
  refine (pwp_adequacy (S := NSet.univ) (d := dec noLabelDec) (φ := fun _ => True) hb ?_ es' σ'
    hsteps).1
  refine hinit.trans ?_
  iintro ⟨HSI, Hls, -⟩
  icases BigSepL.bigSepL_cons.1 $$ Hls with ⟨⟨%v₁, %h₁, H₁⟩, Hls⟩
  icases BigSepL.bigSepL_cons.1 $$ Hls with ⟨⟨%v₂, %h₂, H₂⟩, Hls⟩
  icases BigSepL.bigSepL_cons.1 $$ Hls with ⟨⟨%v₃, %h₃, H₃⟩, Hls⟩
  icases BigSepL.bigSepL_cons.1 $$ Hls with ⟨⟨%v₄, %h₄, H₄⟩, Hls⟩
  icases BigSepL.bigSepL_cons.1 $$ Hls with ⟨⟨%v₅, %h₅, H₅⟩, Hls⟩
  icases BigSepL.bigSepL_cons.1 $$ Hls with ⟨⟨%v₆, %h₆, H₆⟩, -⟩
  cases h₁; cases h₂; cases h₃; cases h₄; cases h₅; cases h₆
  imodintro
  isplitl [HSI]
  · iexact HSI
  iapply trap_wp
  isplitl [H₁]
  · iexact H₁
  isplitl [H₂]
  · iexact H₂
  isplitl [H₃]
  · iexact H₃
  isplitl [H₄]
  · iexact H₄
  isplitl [H₅]
  · iexact H₅
  · iexact H₆

end NoStepIndex.Kernel.Smoke

end

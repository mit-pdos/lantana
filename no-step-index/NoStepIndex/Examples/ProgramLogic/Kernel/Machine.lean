module

public import NoStepIndex.ProgramLogic.Judgment.WeakestPre
public import NoStepIndex.Model.Heap.Heap

/-! # A small machine: harts, registers, memory, a timer interrupt, a context switch

The substrate of a proof of concept about xv6's context switch: a second instance of Iris-Lean's
`Language` (after HeapLang, `HeapLang/HeapLang.lean`), with the heap interface of
`Model/Heap/Heap.lean` as its state interpretation.

**State.** A state is a heap of cells holding natural numbers, `MState := Heap MCell Nat`. The
cells are the registers of each hart (`MCell.reg h r`, for the registers `Reg`), its program
counter (`MCell.pc h`), its interrupt-enable flag (`MCell.ie h`, `1` for enabled), its exception
program counter (`MCell.epc h`), the memory (`MCell.mem a`), and ghost cells that no instruction
touches (`MCell.ghost a`). A missing cell (`none`) makes every instruction that reads or writes it
stuck.

**Instructions** (`Instr`), at address `a` of hart `h`; unless stated, `pc := a + 1`:

| instruction | effect |
|---|---|
| `li rd n` | `rd := n` |
| `addi rd rs n` | `rd := rs + n` |
| `load rd rb off` | `rd := mem[rb + off]` |
| `store rs rb off` | `mem[rb + off] := rs` |
| `casi rd rb off exp new` | compare and set `mem[rb + off]` (below) |
| `beqz r t` | `pc := t` if `r = 0`, else `pc := a + 1` |
| `j t` | `pc := t` |
| `jal t` | `ra := a + 1; pc := t` |
| `ret` | `pc := ra` |
| `swtch` | `mem[a0] := ra; ra := mem[t0]; pc := mem[t0]` |
| `rdepc rd`, `wrepc rs` | `rd := epc`, `epc := rs` |
| `iret` | `pc := epc; ie := 1` |
| `di`, `ei` | `ie := 0`, `ie := 1` |

`casi rd rb off exp new`: if `mem[rb + off] = exp`, then `mem[rb + off] := new` and `rd := 1`,
else `rd := 0` (and `mem[rb + off]` is written with its own value).

`Instr.exec h a σ i` is the list of the cells that `i` writes, with their new values (the program
counter first), computed from the values in `σ` of the cells it reads; it is `none` if a cell
that `i` reads or writes is missing. All reads are from the state before the instruction (for
`swtch`: the old `ra` is stored, the new `ra` and `pc` are the old `mem[t0]`). A `Program` is an
instruction memory and the address `tvec` of the trap handler; it contains a code fragment, a
list of addresses and instructions, if each instruction is at its address (`Contains`).

**Steps of a hart** (`HartStep P h σ σ'`): either the instruction at `σ (pc h)` is executed
(`σ' = writeAll σ ws`, with `ws` given by `Instr.exec`), or, when `σ (ie h) = some 1`, a timer
trap is taken, nondeterministically: `epc := pc; pc := tvec; ie := 0` (`trapWrites`, which needs
`pc h`, `ie h` and `epc h` present). Given the instruction and its cells, the successor is
computed (`hartStep_iff`): it is the instruction's, or the trap's.

**The language** (`MExpr P`): `boot` steps, in any state, to `run 0` and forks `run 1`; `run h`
steps to `run h` by a step of hart `h`. There are no values (`Val := Empty`) and no observations
(`Obs := Empty`). The program interface (`machineProgramG`), for any `PROP` with the heap
interface `HeapG PROP MCell Nat`: the state interpretation is the heap interpretation of the state,
the postcondition of forked threads is `True`. (HeapLang's `heapLangProgramG` asks for
`HeapG PROP Loc (Option Val)`; the two instances do not overlap, since the types of locations
and values of `HeapG` are determined by `PROP`.)

**Notation** (scoped in `NoStepIndex.Kernel`): `c ↦ₘ v` is `HeapG.pointsTo c v`, as in
`MCell.pc h ↦ₘ a` or `MCell.reg h .a0 ↦ₘ 5`; `c ↦ₘ{q} v` is the fraction `q` of it,
`HeapG.pointsToFrac c q v` (`c ↦ₘ v` is `c ↦ₘ{1} v`). -/

@[expose] public noncomputable section

noncomputable section

namespace NoStepIndex.Kernel
open Iris BI
open Iris.ProgramLogic Iris.ProgramLogic.Language Language.Notation PrimStep

/-! ## The state -/

/-- The registers of a hart. -/
inductive Reg
  /-- The return address. -/
  | ra
  /-- The first argument. -/
  | a0
  /-- A temporary. -/
  | t0
  /-- A register reserved for the kernel. -/
  | k0
  /-- The thread pointer. -/
  | tp
  deriving DecidableEq, Repr

/-- The cells of the machine state. -/
inductive MCell
  /-- The register `r` of hart `h`. -/
  | reg (h : Nat) (r : Reg)
  /-- The program counter of hart `h`. -/
  | pc (h : Nat)
  /-- The interrupt-enable flag of hart `h` (`1` for enabled). -/
  | ie (h : Nat)
  /-- The exception program counter of hart `h`: where a trap was taken. -/
  | epc (h : Nat)
  /-- The memory cell at address `a`. -/
  | mem (a : Nat)
  /-- A ghost cell: no instruction touches it. -/
  | ghost (a : Nat)
  deriving DecidableEq, Repr

/-- A machine state: a heap of cells holding natural numbers; a missing cell is `none`. -/
abbrev MState := Heap MCell Nat

/-- The instructions. -/
inductive Instr
  /-- `rd := n`. -/
  | li (rd : Reg) (n : Nat)
  /-- `rd := rs + n`. -/
  | addi (rd rs : Reg) (n : Nat)
  /-- `rd := mem[rb + off]`. -/
  | load (rd rb : Reg) (off : Nat)
  /-- `mem[rb + off] := rs`. -/
  | store (rs rb : Reg) (off : Nat)
  /-- If `mem[rb + off] = exp`, then `mem[rb + off] := new` and `rd := 1`; else `rd := 0`. -/
  | casi (rd rb : Reg) (off exp new : Nat)
  /-- `pc := target` if `r = 0`, else `pc := pc + 1`. -/
  | beqz (r : Reg) (target : Nat)
  /-- `pc := target`. -/
  | j (target : Nat)
  /-- `ra := pc + 1; pc := target`. -/
  | jal (target : Nat)
  /-- `pc := ra`. -/
  | ret
  /-- The context switch: `mem[a0] := ra; ra := mem[t0]; pc := mem[t0]` (the old `ra` is
  stored). -/
  | swtch
  /-- `rd := epc`. -/
  | rdepc (rd : Reg)
  /-- `epc := rs`. -/
  | wrepc (rs : Reg)
  /-- Return from a trap: `pc := epc; ie := 1`. -/
  | iret
  /-- Disable interrupts: `ie := 0`. -/
  | di
  /-- Enable interrupts: `ie := 1`. -/
  | ei
  deriving DecidableEq, Repr

/-- A program: the instruction memory and the address of the trap handler. -/
structure Program where
  /-- The instruction at each address, if any. -/
  instr : Nat → Option Instr
  /-- The address of the trap handler. -/
  tvec : Nat

/-- The program `P` contains the code fragment `code`: the instruction of each pair is at its
address. -/
def Contains (P : Program) (code : List (Nat × Instr)) : Prop :=
  ∀ x ∈ code, P.instr x.1 = some x.2

/-- An instruction of a code fragment contained in `P` is the instruction of `P` at its
address. -/
theorem Contains.get {P : Program} {code : List (Nat × Instr)} (hP : Contains P code) {a : Nat}
    {i : Instr} (h : (a, i) ∈ code) : P.instr a = some i :=
  hP (a, i) h

/-- Write a list of cells into a state, in order. -/
def writeAll (σ : MState) (ws : List (MCell × Nat)) : MState :=
  ws.foldl (fun σ w => σ.set w.1 (some w.2)) σ

/-- Writing no cell. -/
@[simp] theorem writeAll_nil (σ : MState) : writeAll σ [] = σ := rfl

/-- Writing a list of cells: the first cell, then the rest. -/
theorem writeAll_cons (σ : MState) (w : MCell × Nat) (ws : List (MCell × Nat)) :
    writeAll σ (w :: ws) = writeAll (σ.set w.1 (some w.2)) ws := rfl

/-! ## Instructions -/

namespace Instr

/-- The cells written by the instruction `i` of hart `h` at address `a` in the state `σ`, with
their new values, the program counter first; `none` if a cell it reads or writes is missing (the
program counter itself is read by the step of the hart). All reads are from `σ`. -/
def exec (h a : Nat) (σ : MState) : Instr → Option (List (MCell × Nat))
  | li rd n => do
    let _ ← σ (.reg h rd)
    return [(.pc h, a + 1), (.reg h rd, n)]
  | addi rd rs n => do
    let x ← σ (.reg h rs)
    let _ ← σ (.reg h rd)
    return [(.pc h, a + 1), (.reg h rd, x + n)]
  | load rd rb off => do
    let x ← σ (.reg h rb)
    let _ ← σ (.reg h rd)
    let m ← σ (.mem (x + off))
    return [(.pc h, a + 1), (.reg h rd, m)]
  | store rs rb off => do
    let x ← σ (.reg h rb)
    let v ← σ (.reg h rs)
    let _ ← σ (.mem (x + off))
    return [(.pc h, a + 1), (.mem (x + off), v)]
  | casi rd rb off exp new => do
    let x ← σ (.reg h rb)
    let _ ← σ (.reg h rd)
    let m ← σ (.mem (x + off))
    return [(.pc h, a + 1), (.reg h rd, if m = exp then 1 else 0),
      (.mem (x + off), if m = exp then new else m)]
  | beqz r target => do
    let v ← σ (.reg h r)
    return [(.pc h, if v = 0 then target else a + 1)]
  | j target => return [(.pc h, target)]
  | jal target => do
    let _ ← σ (.reg h .ra)
    return [(.pc h, target), (.reg h .ra, a + 1)]
  | ret => do
    let r ← σ (.reg h .ra)
    return [(.pc h, r)]
  | swtch => do
    let r ← σ (.reg h .ra)
    let x ← σ (.reg h .a0)
    let y ← σ (.reg h .t0)
    let _ ← σ (.mem x)
    let m ← σ (.mem y)
    return [(.pc h, m), (.reg h .ra, m), (.mem x, r)]
  | rdepc rd => do
    let _ ← σ (.reg h rd)
    let e ← σ (.epc h)
    return [(.pc h, a + 1), (.reg h rd, e)]
  | wrepc rs => do
    let v ← σ (.reg h rs)
    let _ ← σ (.epc h)
    return [(.pc h, a + 1), (.epc h, v)]
  | iret => do
    let _ ← σ (.ie h)
    let e ← σ (.epc h)
    return [(.pc h, e), (.ie h, 1)]
  | di => do
    let _ ← σ (.ie h)
    return [(.pc h, a + 1), (.ie h, 0)]
  | ei => do
    let _ ← σ (.ie h)
    return [(.pc h, a + 1), (.ie h, 1)]

end Instr

/-! ## Steps of a hart -/

/-- The cells written by a timer trap of hart `h` at address `a`:
`pc := tvec; ie := 0; epc := a`. -/
def trapWrites (P : Program) (h a : Nat) : List (MCell × Nat) :=
  [(.pc h, P.tvec), (.ie h, 0), (.epc h, a)]

/-- A step of hart `h` of the program `P`: the instruction at the program counter, or a timer
trap when interrupts are enabled. -/
inductive HartStep (P : Program) (h : Nat) : MState → MState → Prop
  /-- Execute the instruction `i` at the address `a` held by the program counter. -/
  | exec {σ : MState} {a : Nat} {i : Instr} {ws : List (MCell × Nat)} :
      σ (.pc h) = some a → P.instr a = some i → i.exec h a σ = some ws →
      HartStep P h σ (writeAll σ ws)
  /-- Take a timer trap: save the program counter in `epc`, jump to `tvec`, disable
  interrupts. -/
  | trap {σ : MState} {a e : Nat} :
      σ (.pc h) = some a → σ (.ie h) = some 1 → σ (.epc h) = some e →
      HartStep P h σ (writeAll σ (trapWrites P h a))

/-- Given the instruction at the program counter and its writes, the steps of a hart are its
execution and, if interrupts are enabled and `epc` is present, the timer trap. -/
theorem hartStep_iff {P : Program} {h a : Nat} {σ σ' : MState} {i : Instr}
    {ws : List (MCell × Nat)} (hpc : σ (.pc h) = some a) (hi : P.instr a = some i)
    (hex : i.exec h a σ = some ws) :
    HartStep P h σ σ' ↔ σ' = writeAll σ ws ∨
      (σ (.ie h) = some 1 ∧ (∃ e, σ (.epc h) = some e) ∧ σ' = writeAll σ (trapWrites P h a)) := by
  constructor
  · intro hs
    cases hs with
    | exec hpc' hi' hex' =>
      rw [hpc] at hpc'
      cases hpc'
      rw [hi] at hi'
      cases hi'
      rw [hex] at hex'
      cases hex'
      exact .inl rfl
    | trap hpc' hie hepc =>
      rw [hpc] at hpc'
      cases hpc'
      exact .inr ⟨hie, ⟨_, hepc⟩, rfl⟩
  · rintro (rfl | ⟨hie, ⟨e, hepc⟩, rfl⟩)
    · exact .exec hpc hi hex
    · exact .trap hpc hie hepc

/-! ## The language -/

/-- The threads of the machine: `boot`, which starts the two harts, and hart `h` running. -/
inductive MExpr (P : Program)
  /-- The boot thread: it becomes hart `0` and forks hart `1`. -/
  | boot
  /-- Hart `h`, running. -/
  | run (h : Nat)

/-- The steps of the threads of the machine. -/
inductive MStep (P : Program) :
    MExpr P × MState → List Empty → MExpr P × MState × List (MExpr P) → Prop
  /-- `boot` becomes hart `0` and forks hart `1`, in any state. -/
  | boot (σ : MState) : MStep P (.boot, σ) [] (.run 0, σ, [.run 1])
  /-- Hart `h` takes a step. -/
  | run {h : Nat} {σ σ' : MState} : HartStep P h σ σ' → MStep P (.run h, σ) [] (.run h, σ', [])

/-- The machine as a language: no values, no observations. -/
instance instLanguage (P : Program) : Language (MExpr P) MState Empty Empty where
  primStep := MStep P
  toVal _ := none
  ofVal v := v.elim
  coe_of_toVal_eq_some h := nomatch h
  toVal_coe v := v.elim
  val_stuck _ := rfl

variable {P : Program}

/-- No thread of the machine is a value. -/
@[simp] theorem toVal_mExpr (e : MExpr P) : toVal e = none := rfl

/-- The steps of hart `h` as a thread are its hart steps. -/
theorem primStep_run_iff {h : Nat} {σ σ₂ : MState} {obs : List Empty} {e₂ : MExpr P}
    {efs : List (MExpr P)} :
    ((MExpr.run h : MExpr P), σ) -<obs>-> (e₂, σ₂, efs) ↔
      obs = [] ∧ e₂ = .run h ∧ efs = [] ∧ HartStep P h σ σ₂ := by
  constructor
  · intro hst
    change MStep P _ _ _ at hst
    cases hst with
    | run hs => exact ⟨rfl, rfl, rfl, hs⟩
  · rintro ⟨rfl, rfl, rfl, hs⟩
    exact MStep.run hs

/-- The step of `boot`: it becomes hart `0` and forks hart `1`. -/
theorem primStep_boot_iff {σ σ₂ : MState} {obs : List Empty} {e₂ : MExpr P}
    {efs : List (MExpr P)} :
    ((MExpr.boot : MExpr P), σ) -<obs>-> (e₂, σ₂, efs) ↔
      obs = [] ∧ e₂ = .run 0 ∧ σ₂ = σ ∧ efs = [.run 1] := by
  constructor
  · intro hst
    change MStep P _ _ _ at hst
    cases hst with
    | boot => exact ⟨rfl, rfl, rfl, rfl⟩
  · rintro ⟨rfl, rfl, rfl, rfl⟩
    exact MStep.boot _

/-- Every evaluation context of the machine is the identity. The step of `boot` forks a thread,
which no step of a hart does, so a context maps `boot` to `boot`; a timer trap of hart `h`, in a
state with the cells of hart `h` only, is a step without forks of `run h` and of no other hart,
so a context maps `run h` to `run h`. -/
theorem context_eq (ctx : MExpr P → MExpr P) [Context ctx] (e : MExpr P) : ctx e = e := by
  cases e with
  | boot =>
    have hst := Context.primStep_fill (K := ctx)
      ((primStep_boot_iff (P := P) (σ := fun _ => none) (obs := []) (e₂ := .run 0)
        (σ₂ := fun _ => none) (efs := [.run 1])).2 ⟨rfl, rfl, rfl, rfl⟩)
    cases hc : ctx .boot with
    | boot => rfl
    | run h =>
      rw [hc] at hst
      exact absurd (primStep_run_iff.1 hst).2.2.1 (by simp)
  | run h =>
    let σ : MState := fun c => if c = .pc h ∨ c = .ie h ∨ c = .epc h then some 1 else none
    have hst := Context.primStep_fill (K := ctx)
      ((primStep_run_iff (P := P) (h := h) (σ := σ) (obs := []) (e₂ := .run h) (efs := [])
        (σ₂ := writeAll σ (trapWrites P h 1))).2
        ⟨rfl, rfl, rfl, .trap (e := 1) (by simp [σ]) (by simp [σ]) (by simp [σ])⟩)
    cases hc : ctx (.run h) with
    | boot =>
      rw [hc] at hst
      exact absurd (primStep_boot_iff.1 hst).2.2.2 (by simp)
    | run h' =>
      rw [hc] at hst
      obtain ⟨-, -, -, hs⟩ := primStep_run_iff.1 hst
      by_cases hh : h' = h
      · rw [hh]
      · have hpc : σ (.pc h') = none := by simp [σ, hh]
        generalize writeAll σ (trapWrites P h 1) = σ' at hs
        cases hs with
        | exec hp _ _ => rw [hpc] at hp; cases hp
        | trap hp _ _ => rw [hpc] at hp; cases hp

/-! ## The program interface -/

section programG

variable {PROP : Type _} [BI PROP] [BIUpdate PROP] [HeapG PROP MCell Nat]

/-- The machine's program interface: the state interpretation is the heap interpretation of the
state, and forked threads have the postcondition `True`. -/
instance machineProgramG : ProgramG PROP MState Empty where
  stateInterp σ := HeapG.heapInterp σ
  forkPost _ := iprop(True)

/-- The state interpretation, unfolded. -/
theorem stateInterp_eq (σ : MState) : stateInterp (PROP := PROP) σ = HeapG.heapInterp σ := rfl

/-- The postcondition of forked threads, unfolded. -/
theorem forkPost_eq : forkPost (PROP := PROP) (State := MState) = fun _ => iprop(True) := rfl

end programG

/-- `c ↦ₘ v`: the cell `c` holds `v`. -/
scoped notation:50 c:50 " ↦ₘ " v:50 => HeapG.pointsTo c v
/-- `c ↦ₘ{q} v`: the fraction `q` of the cell `c`, which holds `v`. -/
scoped notation:50 c:50 " ↦ₘ{" q "} " v:50 => HeapG.pointsToFrac c q v

end NoStepIndex.Kernel

end

end

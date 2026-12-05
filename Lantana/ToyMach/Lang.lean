/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.ProgramLogic.Language

/-! # ToyMach: the language

A toy machine with a power thread and, in each era, two harts and one device.  An era is the
time between a power-on and the next cut; its threads share a generation number.  The machine
of an era is one memory cell with the stores to it in order and a view per hart, a reservation,
and the device's queue of bytes.

A hart runs the rest of its program, one instruction per step (`Prog`).  The code has one
instruction at each label, followed by the `jump` to the next label (`code`).  The device is at
its loop head or at its pop arm (`DevProg`).  A thread of a
generation is live while the power is on and the generation is current; a thread that is not
live loops in place.  The power thread cuts the power, which advances the generation, or
restores it, which resets the machine and forks the threads of the generation.  A step emits
events: the power coming on or going off, a byte from the device.

No expression is a value.  The evaluation contexts are the trivial ones.  A hart or a device is
crashed when its generation is not live, and the power thread always, so that fair scheduling
asks nothing of it.
-/

@[expose] public section

namespace Lantana.ToyMach

open Iris.ProgramLogic (toVal Language PrimStep EvContext)

/-! ## Programs -/

/-- The two harts of an era. -/
inductive HartId where
  | primary
  | secondary
  deriving DecidableEq, Repr

/-- The labels of the harts' code: each names one instruction. -/
inductive Label where
  /-- The primary's first byte. -/
  | send1
  /-- The primary's second byte. -/
  | send2
  /-- The primary's store of the flag. -/
  | storeFlag
  /-- The halt of both harts. -/
  | stop
  /-- The head of the secondary's loop, which takes the reservation. -/
  | spin
  /-- The load of the secondary's loop. -/
  | spinLoad
  /-- The secondary's way out of its loop, once it has read `1`. -/
  | spinExit
  /-- The secondary's way back to the head of its loop. -/
  | spinAgain
  deriving DecidableEq, Repr

/-- The rest of a hart's program: one instruction per step. -/
inductive Prog where
  /-- Stop: the hart loops in place. -/
  | halt
  /-- Put a byte in the device's queue. -/
  | send (b : Nat) (k : Prog)
  /-- Store a value to the cell; blocked while the other hart holds the reservation. -/
  | store (v : Nat) (k : Prog)
  /-- Load the cell: any store at or after the hart's view. -/
  | load (k : Nat → Prog)
  /-- Take the reservation. -/
  | reserve (k : Prog)
  /-- Give the reservation back. -/
  | release (k : Prog)
  /-- Continue with the code at a label. -/
  | jump (l : Label)

/-- The code at a label: one instruction, then the jump to the next label.  The primary sends two
bytes to the device, stores the flag and stops.  The secondary takes the reservation, loads the
cell and gives the reservation back; it stops once it has read `1`. -/
def code : Label → Prog
  | .send1 => .send 1 (.jump .send2)
  | .send2 => .send 2 (.jump .storeFlag)
  | .storeFlag => .store 1 (.jump .stop)
  | .stop => .halt
  | .spin => .reserve (.jump .spinLoad)
  | .spinLoad => .load fun v => .jump (if v = 1 then .spinExit else .spinAgain)
  | .spinExit => .release (.jump .stop)
  | .spinAgain => .release (.jump .spin)

/-- The primary's program: it starts at its first byte. -/
def primaryProg : Prog := .jump .send1

/-- The secondary's program: it starts at the head of its loop. -/
def secondaryProg : Prog := .jump .spin

/-- The rest of the device's program. -/
inductive DevProg where
  /-- The loop head: the device chooses an arm. -/
  | top
  /-- The arm that pops a byte from the queue and emits it. -/
  | pop

/-! ## Expressions, events and the state -/

/-- A thread: the power thread, a hart of a generation with the rest of its program, or the
device of a generation with the rest of its program. -/
inductive Expr where
  | power
  | hart (gen : Nat) (h : HartId) (m : Prog)
  | dev (gen : Nat) (m : DevProg)

/-- No expression is a value: the machine runs forever. -/
abbrev Val := Empty

/-- The events: the power comes on, the power goes off, the device emits a byte. -/
inductive Event where
  | powerOn
  | powerOff
  | byteOut (b : Nat)
  deriving DecidableEq, Repr

/-- The machine of an era: the stores to the cell in order, each hart's view (the index of the
oldest store it may still read), the reservation, and the device's queue. -/
structure MState where
  stores : List Nat
  view : HartId → Nat
  resv : Option HartId
  queue : List Nat

/-- The machine after a reset: the cell holds `0`, nobody holds the reservation, the queue is
empty. -/
def MState.reset : MState := ⟨[0], fun _ => 0, none, []⟩

/-- The state: the machine, the current generation and the power bit. -/
structure State where
  m : MState
  gen : Nat
  pow : Bool

/-- A thread of generation `gen` is live when the power is on and `gen` is the current
generation. -/
def State.Live (σ : State) (gen : Nat) : Prop := σ.pow = true ∧ σ.gen = gen

/-- The threads that a power-on forks: the two harts and the device of the generation. -/
def powerFork (gen : Nat) : List Expr :=
  [.hart gen .primary primaryProg, .hart gen .secondary secondaryProg, .dev gen .top]

/-! ## Steps -/

/-- The store of hart `h` is blocked: the other hart holds the reservation. -/
def MState.Blocked (m : MState) (h : HartId) : Prop := ∃ h', m.resv = some h' ∧ h' ≠ h

/-- One instruction of a live hart `h`: the rest of the program and the machine after it. -/
inductive HartStep (h : HartId) : Prog → MState → Prog → MState → Prop where
  | halt (m : MState) : HartStep h .halt m .halt m
  | send (b : Nat) (k : Prog) (m : MState) :
      HartStep h (.send b k) m k { m with queue := m.queue ++ [b] }
  | store (v : Nat) (k : Prog) (m : MState) : ¬ m.Blocked h →
      HartStep h (.store v k) m k
        { m with stores := m.stores ++ [v],
                 view := fun h' => if h' = h then m.stores.length else m.view h' }
  | storeBlocked (v : Nat) (k : Prog) (m : MState) : m.Blocked h →
      HartStep h (.store v k) m (.store v k) m
  | load (k : Nat → Prog) (m : MState) (t v : Nat) : m.view h ≤ t → m.stores[t]? = some v →
      HartStep h (.load k) m (k v) { m with view := fun h' => if h' = h then t else m.view h' }
  | reserve (k : Prog) (m : MState) : HartStep h (.reserve k) m k { m with resv := some h }
  | release (k : Prog) (m : MState) : HartStep h (.release k) m k { m with resv := none }
  | jump (l : Label) (m : MState) : HartStep h (.jump l) m (code l) m

/-- One step of the live device: at the loop head it chooses an arm; the pop arm emits the head
of the queue, if there is one, and returns to the loop head. -/
inductive DevStep : DevProg → MState → List Event → DevProg → MState → Prop where
  | idle (m : MState) : DevStep .top m [] .top m
  | choose (m : MState) : DevStep .top m [] .pop m
  | pop (b : Nat) (q : List Nat) (m : MState) : m.queue = b :: q →
      DevStep .pop m [.byteOut b] .top { m with queue := q }
  | popEmpty (m : MState) : m.queue = [] → DevStep .pop m [] .top m

/-- The step of a thread, with the events it emits and the threads it forks.  A live hart or
device takes one step of its program; a thread that is not live loops in place.  The power
thread cuts the power, which advances the generation, or restores it, which resets the machine
and forks the threads of the generation. -/
def Step : Expr × State → List Event → Expr × State × List Expr → Prop
  | (.hart gen h m, σ), es, (e', σ', efs) =>
    es = [] ∧ efs = [] ∧
    ((σ.Live gen ∧ ∃ m' μ', HartStep h m σ.m m' μ' ∧ e' = .hart gen h m' ∧
        σ' = { σ with m := μ' }) ∨
     (¬ σ.Live gen ∧ e' = .hart gen h m ∧ σ' = σ))
  | (.dev gen m, σ), es, (e', σ', efs) =>
    efs = [] ∧
    ((σ.Live gen ∧ ∃ m' μ', DevStep m σ.m es m' μ' ∧ e' = .dev gen m' ∧
        σ' = { σ with m := μ' }) ∨
     (¬ σ.Live gen ∧ es = [] ∧ e' = .dev gen m ∧ σ' = σ))
  | (.power, σ), es, (e', σ', efs) =>
    e' = .power ∧
    ((σ.pow = true ∧ es = [.powerOff] ∧ efs = [] ∧
        σ' = { σ with gen := σ.gen + 1, pow := false }) ∨
     (σ.pow = false ∧ es = [.powerOn] ∧ efs = powerFork σ.gen ∧
        σ' = { σ with m := MState.reset, pow := true }))

instance instLanguage : Language Expr State Event Val where
  primStep := Step
  toVal _ := none
  ofVal v := nomatch v
  coe_of_toVal_eq_some h := nomatch h
  toVal_coe v := nomatch v
  val_stuck _ := rfl

/-- The trivial evaluation contexts: a thread's expression is its whole program. -/
instance instEvContext : EvContext Expr Unit where
  empty := ()
  comp _ _ := ()
  fill _ e := e
  fill_empty _ := rfl
  fill_comp _ _ _ := rfl
  fill_inj h := h

/-- A hart or a device is crashed when its generation is not live; the power thread is crashed
always, so fair scheduling asks nothing of it. -/
instance instCrash : Crash Expr State Event Val where
  crashed e σ := match e with
    | .power => True
    | .hart gen _ _ => ¬ σ.Live gen
    | .dev gen _ => ¬ σ.Live gen
  crashed_not_val _ := rfl

end Lantana.ToyMach

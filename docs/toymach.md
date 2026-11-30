# ToyMach: a toy machine

ToyMach is a small machine whose threads crash together when the power is cut and are forked
anew when it returns.  It exists to check Lantana's rules together on a language that is not
HeapLang: events, crashed threads, fairness assumptions owned by threads, and a state
interpretation that holds part of every thread's obligation state.  Everything is in
`Lantana/ToyMach/`, with tests in `LantanaTest/ToyMach/`.  ToyMach and HeapLang do not import
each other.

## 1. The machine

| part | what it is | Lean |
|---|---|---|
| threads | the power thread; a hart (primary or secondary) of a generation, with the rest of its program; the device of a generation, at one of its two program points | `Expr` |
| values | none: every thread runs for ever | `Val := Empty` |
| state | the machine, the current generation, the power bit | `State` |
| the machine | the stores to one memory cell, in order; each hart's view, the index of the oldest store it may still read; a reservation, free or held by a hart; the device's queue of bytes | `MState` |
| events | the power comes on, the power goes off, the device emits a byte | `Event` |

An *era* is the time from a power-on to the next cut; its number is the generation.  A hart or
a device of generation `g` is *live* when the power is on and the current generation is `g`
(`State.Live`).  A thread that is not live loops in place, and it is crashed in Lantana's sense
(`instCrash`, `docs/activity.md`).  The power thread is crashed always, so fair scheduling asks
nothing of it and a cut may come at any step.

A hart runs one instruction per step (`Prog`, `HartStep`):

| instruction | step |
|---|---|
| `halt` | loops in place |
| `send b` | appends the byte `b` to the device's queue |
| `store v` | appends `v` to the stores and moves the hart's view to it; while the other hart holds the reservation the store is blocked, and a blocked store retries in place |
| `load` | reads any store at or after the hart's view and moves the view there |
| `reserve`, `release` | takes the reservation; frees it |
| `jump l` | continues with the code at the label `l` |

The device is at its loop head or at its pop arm (`DevProg`, `DevStep`).  At the head it stays
or takes the arm.  The arm emits the head of the queue, if there is one, and returns to the
head.

The power thread cuts the power when it is on: the generation advances and the event is
`powerOff`.  When the power is off it restores it: the machine is reset, the two harts and the
device of the generation are forked, and the event is `powerOn` (`Step`, `powerFork`).

The programs (`primaryProg`, `secondaryProg`, `code`).  The primary sends the bytes 1 and 2,
stores 1 to the cell, and halts.  The secondary loops: it takes the reservation, loads the
cell, frees the reservation, and halts once it has read 1.

The pool has a fixed shape: the power thread, then three threads per power-on, in order
(`Shape`, `ToyMach/Shape.lean`).  The pure facts about steps are in `ToyMach/Step.lean`
(`primStep_hart_iff_of_live`, the reducibility of every thread) and `ToyMach/Crash.lean` (which
steps keep the crash statuses, and which threads a cut and a power-on crash and recover).

## 2. The declared fairness assumptions

Each assumption is owned by a thread, named by its position in the pool (`Idx`, `Idx.owner`,
`instOwnedActions`; `docs/fairness.md` describes the declaration).

| family | index | enabled | granted |
|---|---|---|---|
| stores become visible | `visible i t` | the thread at `i` is a live hart at a load, and store `t` exists | the step of `i` that loads, after which its view is at or past `t` |
| harts progress | `progress i` | the thread at `i` is a live hart at a store | the step of `i` at which the store is not blocked |
| device arms recur | `arm i` | the thread at `i` is the live device at its loop head | the step of `i` that takes the pop arm |

The first family is infinite, and one load is an attempt of every index: granted up to the
store it reads, refused above it (`loadMoves_move`).  The moves of a store and of the device's
loop head are `storeMoves_move` and `topMoves_move`; every other step grants nothing
(`ungranted_hart`, `ungranted_dev_pop`, `ungranted_power`, `ungranted_of_crashed`).  Where
every action is strongly fair, the declared assumptions hold (`hold_of_strongFair`).

## 3. The program logic

### 3.1 The ghost state and the state interpretation

The state interpretation holds one half of each *mirror*, a ghost variable that follows a part
of the state; a proof or an invariant holds the other half (`ToyMach/Resources.lean`).

| mirror | follows | Lean |
|---|---|---|
| the power variable | the generation and the power bit | `powerVar g p` |
| the generation's lower bound | "era `g` is over", persistent | `eraOver g` |
| the events | the events so far | `eventsVar es` |
| the stores of an era | a monotone list, with persistent snapshots | `storesHalf γs l`, `storesSnap γs l` |
| the reservation and the queue of an era | | `resvVar γs r`, `queueVar γs q` |
| the bytes emitted in an era | the bytes since the last power event (`openBytes es`) | `outVar γs bs` |

A power-on resets the machine while the other halves of the old era's mirrors are out of reach,
in dead threads and invariants.  So every era has ghost names of its own (`EraNames`), recorded
in a persistent list indexed by the generation (`eraName g γs`).  The state interpretation
holds the mirrors of the current era only, and only while the power is on (`curMirror`).

The state interpretation `stateInterp σ es tp` is the conjunction of:

- pure facts (`StateOk`): the shape of the pool, every view is an index of the stores, and the
  events so far parse as eras, the last one open exactly when the power is on (`Eras`);
- the mirrors at `σ` and `es` (`stateMirrors`);
- the *ledger* (`ledger`): for every thread of the pool its bill `thCarriers j ∅` and the
  counts of the assumptions it owns, and the counts of the threads not yet forked.

The nodes of an era's three threads (`thActive j ∗ thKids j ∅`) sit in one invariant per era,
which holds them or the fact that the era is over (`eraInv`).  The certificate of an era is its
names and its invariant (`isEra g γs`), persistent.

### 3.2 The weakest preconditions and the base lemmas

No thread ends, so the weakest preconditions have no postcondition.  A hart's and the device's
are uniform in the thread id and take the era's certificate (`ToyMach/BaseLemmas.lean`):

```lean
def wpHart (γs : EraNames) (g : Nat) (h : HartId) (m : Prog) : IProp GF :=
  iprop(∀ i : ThreadId, isEra g γs -∗
    lWP (Expr.hart g h m) @ i; ⊤ {{ fun v : Empty => nomatch v }})
```

`wpDev γs g d` is the same for the device, and `wpPower i` is the `lWP` of the power thread.

| base lemma | what it says | lifting lemma |
|---|---|---|
| `wpHart_of_eraOver`, `wpDev_of_eraOver` | once its era is over a thread loops for ever at no cost: `eraOver g` proves any weakest precondition of era `g` | Löb induction over the lemma below |
| `wpHart_lift`, `wpDev_lift` | the caller is handed the era's mirrors (the device also the events and the era's bytes, with the fact that the events parse to its live era); after a later, for every step, it gets `£ 1` and gives back the mirrors after the step and the weakest precondition of the rest | `lwp_lift_step_or_crashed_later_owned` |
| `wpPower_cut` | the caller is handed the events; after the step it returns them with `powerOff` and gets the power variable at the next generation, off, and `eraOver g` | `lwp_lift_step_gen_later_owned` |
| `wpPower_on` | the caller is handed the events and returns them with `powerOn` at the empty mask; it then receives the new era's certificate and the other halves of its mirrors, and owes the weakest preconditions of the three forked threads and its own under a model update that restores the mask | `lwp_lift_step_gen_si_late_owned` |

Inside, the lemma for a live thread decides whether the thread is still live.  If not, it
steps for free and drops the caller's premise.  If so, it takes the thread's entry out of the
ledger, steps, and puts it back.  The cut opens the era's invariant, hands in the nodes of the
era's threads, and closes it with `eraOver g`.  The power-on allocates the era's names and
mirrors, gives the ledger the forked threads' bills and their share of the counts, and fills
the era's invariant with their nodes.

The general forms `wpHart_lift_gen` and `wpDev_lift_gen` also let the caller name obligation
witnesses and fairness witnesses for the step, and return their credits and outcomes.

The power-on ends in a model update because a proof may have to allocate a temporal formula
for the new era and store its record in an invariant that it opened before the step
(`docs/program-logic.md`, §3, on `lwp_lift_step_gen_si_late`).

### 3.3 The rules for single instructions

One rule per instruction, each derived from one base lemma (`ToyMach/Rules.lean`).  None names
a bill, a piece of a thread's node or a count.

A rule comes in two forms.  The owned form takes the half of the mirror that the step changes
and a continuation:

```lean
theorem wpHart_send {b : Nat} {k : Prog} {q : List Nat} :
    queueVar γs q ⊢ ▷ (£ 1 -∗ queueVar γs (q ++ [b]) -∗ wpHart γs g h k) -∗
      wpHart γs g h (.send b k)
```

The machine has no values, so there is no atomicity rule to open an invariant around an `lWP`.
The `_acc` form does it instead: the caller supplies the half under an update that opens its
invariants, and gives the continuation under the update that closes them.  The half and its
existential sit under the later, so an invariant whose content is not timeless can supply it
without a credit.

```lean
theorem wpHart_send_acc :
    (|={⊤,∅}=> ▷ ∃ q, queueVar γs q ∗
      (£ 1 -∗ queueVar γs (q ++ [b]) ={∅,⊤}=∗ wpHart γs g h k))
    ⊢ wpHart γs g h (.send b k)
```

| instruction | rules | fragment |
|---|---|---|
| `send b` | `wpHart_send`, `wpHart_send_acc` | the queue |
| `store v` | `wpHart_store`, `wpHart_store_acc` | the stores; the owned form retries a blocked store inside the rule, by Löb induction; the `_acc` form has a second continuation for the blocked case |
| `load` | `wpHart_load`, `wpHart_load_acc` | none; the continuation gets a snapshot of the stores and the value read |
| `reserve`, `release` | `wpHart_reserve`, `wpHart_release`, and the `_acc` forms | the reservation |
| `jump l`, `halt` | `wpHart_jump`, `wpHart_halt` | none |
| the device's loop head | `wpDev_top`, `wpDev_top_acc` | none |
| the device's pop arm | `wpDev_pop`, `wpDev_pop_acc` | the queue, the era's bytes and the events |

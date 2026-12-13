# ToyMach: a toy machine

ToyMach is a small machine whose threads crash together when the power is cut and are forked
anew when it returns.  It exists to check Lantana's rules together on a language that is not
HeapLang: events, crashed threads, fairness assumptions owned by threads, a state
interpretation that holds part of every thread's obligation state, and the crash registry.
One pair of programs is verified end to end: a theorem with three safety items and two
liveness items in the form "whenever triggered, eventually the goal or the power is off"
(§4).  Everything is in `Lantana/ToyMach/`, with tests in `LantanaTest/ToyMach/`.  ToyMach
and HeapLang do not import each other.

The machine, its program logic and the proofs of its threads are stated over the common
interface of the logic (`docs/port-redesign.md`, §3): propositions `PROP`, levels `Lv`, and a
label of the registry of invariants for every content that is stored, given with its `Stored`
instance.  The tower appears in `Lantana/ToyMach/Ranks/`: the ranks of the toy's assertions,
the labels of the tower, the closed world `ToyGF`, adequacy at it and the theorem (§4).

How to read this document.  §1 and §2 are the machine and its assumptions; §4 is the
theorem, which needs only those.  §3 is the program logic of the machine.  §5 to §9 are the
proofs' ingredients in the order they were needed: a wait on a fairness witness, bills and
fuel, the era as a group of the crash registry with the power-on and the cut, the harts'
promises, the device's standing promise.  §10 is how the liveness items follow on traces.
§11 lists the files.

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

The code has one instruction at each label, and after each instruction a `jump` to the next
label.  That jump is the *boundary* of the instruction: it is where the proof pays for the next
one (§6).  Both programs start with a jump, so every instruction starts at a boundary.

    def code : Label → Prog
      | .send1 => .send 1 (.jump .send2)
      | .send2 => .send 2 (.jump .storeFlag)
      | .storeFlag => .store 1 (.jump .stop)
      | .stop => .halt
      | .spin => .reserve (.jump .spinLoad)
      | .spinLoad => .load fun v => .jump (if v = 1 then .spinExit else .spinAgain)
      | .spinExit => .release (.jump .stop)
      | .spinAgain => .release (.jump .spin)

    def primaryProg : Prog := .jump .send1
    def secondaryProg : Prog := .jump .spin

A load branches on the value it read, because the machine has no register to keep it in.

The pool has a fixed shape: the power thread, then three threads per power-on, in order
(`Shape`, `Lantana/ToyMach/Shape.lean`).  The pure facts about steps are in
`Lantana/ToyMach/Step.lean` (`primStep_hart_iff_of_live`, the reducibility of every thread) and
`Lantana/ToyMach/Crash.lean` (which steps keep the crash statuses, and which threads a cut and a
power-on crash and recover).

`Lantana/ToyMach/Step.lean` states the step of each kind of thread as an `iff`, for a live
thread and for one that is not (`primStep_hart_iff_of_not_live`,
`primStep_dev_iff_of_not_live`), and for the power thread while the power is on and while it is
off (`primStep_power_iff_of_pow_eq_false`).
`primStep_hart_inv` and `primStep_dev_inv` say what a step emits and forks.

No thread is stuck where every hart's view is an index of the stores (`MState.ViewOk`).  That
holds after a reset, and every step keeps it (`MState.viewOk_reset`, `viewOk_of_primStep`).
So a hart can step (`reducible_hart`), the device and the power thread always can, and hence
every thread of the pool (`reducible_of_viewOk`).  The evaluation contexts are the trivial
ones (`instEvContext`): a thread is one expression that steps as a whole.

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

The assumptions that a thread attempts at its next step are those that it owns and that are
enabled (`Attempts`, `attempts_iff`).  A step grants only those (`grantsOnly_attempts_move`),
so a thread that attempts nothing grants nothing (`ungranted_of_not_attempts`).

## 3. The program logic

### 3.1 The ghost state and the state interpretation

The state interpretation holds one half of each *mirror*, a ghost variable that follows a part
of the state; a proof or an invariant holds the other half (`Lantana/ToyMach/Resources.lean`).

| mirror | follows | Lean |
|---|---|---|
| the power variable | the generation and the power bit | `powerVar g p` |
| the generation's lower bound | "era `g` is over", persistent | `eraOver g` |
| the events | the events so far | `eventsVar es` |
| the stores of an era | a monotone list, with persistent snapshots | `storesHalf γs l`, `storesSnap γs l` |
| the reservation and the queue of an era | | `resvVar γs r`, `queueVar γs q` |
| the bytes emitted in an era | the bytes since the last power event (`openBytes es`): a monotone list, with persistent snapshots and shares of any fraction for a third holder | `outVar γs bs`, `outSnap γs bs`, `outShare γs q bs` |

A power-on resets the machine while the other halves of the old era's mirrors are out of reach,
in dead threads and invariants.  So every era has ghost names of its own (`EraNames`), recorded
in a persistent list indexed by the generation (`eraName g γs`).  The state interpretation
holds the mirrors of the current era only, and only while the power is on (`curMirror`).

The state interpretation `stateInterp σ es tp` is the conjunction of:

- pure facts (`StateOk`): the shape of the pool, every view is an index of the stores, and the
  events so far parse as eras, the last one open exactly when the power is on (`Eras`);
- the mirrors at `σ` and `es` (`stateMirrors`);
- the *ledger* (`ledger`): for every thread of the pool its bill `thCarriers j B`, with half
  of a ghost record of `B` and, for a hart or the device, fuel for the bill, and for a hart
  the count of its progress assumption `progress j` (§6); and the counts of the assumptions of
  the threads not yet forked.  A fork takes the new threads' counts from it, at zero, and gets
  a record at the empty bill for each (`ledger_append`).  The other counts of a forked thread
  and the other half of its record are held by its weakest precondition (§3.2);
- the record of the harts that have halted (`haltedMirror`): every recorded hart is at `halt`
  in the pool.  `hartHalted j g h` is the persistent record of one hart; a hart at `halt`
  obtains it (`wpHartAt_halted`), and it guarantees the state fact on the pool at any level
  (`guarAt_hartHalted`).

Behind these: the generation's lower bound is a monotone authority (`genAuth`); the eras'
names are a persistent map from generations (`erasAuth`); the bills are a ghost map from
thread ids (`billsAuth`), whose entry `billIs j B` is in halves; and the halted harts are a
monotone list of triples of a thread id, a generation and a hart id (`haltedAuth`).  Every
triple of that list holds in the pool (`HaltedIn`).  A halted hart steps to itself and a dead
hart does not move, so every step keeps the records (`HaltedIn.step`).  A hart at `halt` adds
its own (`haltedMirror_record`), and a record is read back against the state interpretation
(`hartHalted_lookup`).

The certificate of an era is its names (`isEra g γs`), persistent.  The nodes of an era's
three threads (`thActive j ∗ thKids j K`) must be within the power thread's reach at the cut.
They are in the era's crash registry, with the promises below them (§7).

### 3.2 The weakest preconditions and the base lemmas

No thread ends, so the weakest preconditions have no postcondition.  A hart's takes the era's
certificate, the counts of the assumptions the thread owns but its progress assumption, whose
count is in the ledger (§6), and the thread's half of the record of its bill
(`ThOwns` in `Lantana/ToyMach/Resources.lean`, the rest in `Lantana/ToyMach/BaseLemmas.lean`):

    abbrev ThOwns (i : ThreadId) : Idx → Prop := fun f => f.owner = i ∧ f ≠ .progress i

    def wpHartAt (γs : EraNames) (g : Nat) (h : HartId) (i : ThreadId) (c : Idx → Nat) (B : OblIds)
        (m : Prog) (rh : lwp.Hyp Expr Val PROP := ⊥)
        (gh : lwp.Hyp Expr Val PROP := ⊥) : PROP :=
      iprop(isEra g γs -∗ Fair.countsOn (ThOwns i) c -∗ billIs i B -∗
        lWP⟨rh, gh⟩ (Expr.hart g h m) @ i; ⊤ {{ fun v : Empty => nomatch v }})

    def wpHart (γs : EraNames) (g : Nat) (h : HartId) (m : Prog) (rh : lwp.Hyp Expr Val PROP := ⊥)
        (gh : lwp.Hyp Expr Val PROP := ⊥) : PROP :=
      iprop(∀ i c, wpHartAt γs g h i c ∅ m rh gh)

`wpHartAt` is the form at one thread id, exact counts and a bill `B`, for a proof that waits
on a fairness assumption (§5) or owes obligations (§6).  `wpHart` is uniform in the thread and
the counts, at the empty bill, and it is the form of the instruction rules, which name no
count and no bill.  `wpDevAt` and `wpDev γs g d` are the same for the device, and `wpPower i`
is the `lWP` of the power thread.  The device's weakest precondition holds all the counts of
the assumptions it owns.

**The coinduction hypotheses.**  Each weakest precondition ends with two hypotheses
`rh gh : lwp.Hyp Expr Val PROP`, families of propositions on the arguments of `lWP`, which
default to `⊥`.  `lWP⟨rh, gh⟩` is the judgment of parameterized coinduction
(`Lantana/ProgramLogic/WeakestPre.lean`): `rh` may be used at once, `gh` only after a step, and
at `⊥` it is the plain `lWP`.  Every base lemma and rule below concludes at `⟨rh, gh⟩` and asks
for the weakest precondition after the step at `⟨gh, gh⟩`.  `wpHartAt_hyp_mono` and the same
lemma for each other form change the hypotheses.

**Loops by coinduction.**  A loop is proved by coinduction on a family of weakest
preconditions, the states `x` that satisfy `I x` (on `lwp_coind_gen_le`,
`Lantana/ProgramLogic/Coind.lean`):

    theorem wpHart_coind {A : Type _} {I : A → PROP} {γs : EraNames} {g : Nat} {h : HartId}
        {m : A → Prog} :
        □ (∀ gh' : lwp.Hyp Expr Val PROP, ⌜gh ≤ gh'⌝ -∗
            □ (∀ x, I x -∗ wpHart γs g h (m x) gh' gh') -∗ ∀ x, I x -∗ wpHart γs g h (m x) rh gh') ⊢
          ∀ x, I x -∗ wpHart γs g h (m x) rh gh

The body proves the family at `⟨rh, gh'⟩` with the family at `⟨gh', gh'⟩` as a hypothesis, so
it may use the family only after a step.  `gh ≤ gh'` lets it raise the hypotheses of what it
holds to `gh'`.  `wpDev_coind` is the same for the device; `wpHartAt_coind` and
`wpDevAt_coind` are at one thread, with counts `c x` and a bill `B x` that vary along the
family; `wpPower_coind` is the power thread's.  A dead thread (`wpHartAt_of_eraOver`), a
blocked store's retry (`wpHart_store`), the primary's store (§8), the device's rounds (§9) and
the power thread (§4.2) are proved by coinduction.

The weakest preconditions and the lemmas are stated over the common interface, at the
decoder of the development and with the toy's ghost state at a ghost signature `GS`:

    variable {Lv : Type _} {PROP : Type _} {GS : GSig} {Nm K : Type _} [LogicG PROP GS Nm K]
      [DecGS PROP K] [ModelGS Idx GS]
      [TemporalGS Expr State Event Lv GS] [ToyGS GS]
      [TemporalInterp Expr State Event PROP] {rh gh : lwp.Hyp Expr Val PROP}

An update may open every invariant whose name is in its mask.  At a world `GF` of the tower,
the toy's classes have forms at the world (`ToyGpreS GF`, `ToyGS GF`, `EraLabels GF`,
`Lantana/ToyMach/Ranks/AtWorld.lean`), so the tests write `[ToyGS GF]` beside
`[InvGS GF] [ModelGS Idx GF] [TemporalGS Expr State Event GF]`.

| base lemma | what it says | lifting lemma |
|---|---|---|
| `wpHart_of_eraOver`, `wpDev_of_eraOver` | once its era is over a thread loops for ever at no cost: `eraOver g` proves any weakest precondition of era `g` | coinduction (`lwp_coind`) over the lemma below |
| `wpHart_lift`, `wpDev_lift` | the caller is handed the era's mirrors (the device also the events and the era's bytes, with the fact that the events parse to its live era); for every step, it gives back the mirrors after the step and the weakest precondition of the rest | `lwp_lift_step_or_crashed_fupd_owned_mupd` |
| `wpPower_cut_era` (§7) | the caller is handed the events; after the step it returns them with `powerOff` and gets the power variable at the next generation, off, and `eraOver g`; the era's promises are discharged and its threads' nodes handed in through the registry | `lwp_lift_step_gen_si_late_owned` |
| `wpPower_on_era` (§7) | the caller is handed the events and returns them with `powerOn` at the empty mask; it then receives the new era's certificate, the other halves of its mirrors, its registry and each forked thread's promise, and owes the weakest preconditions of the three forked threads and its own under a model update that restores the mask | `lwp_lift_step_gen_si_late_owned` |

Inside, the lemma for a live thread decides whether the thread is still live.  If not, it
steps for free and drops the caller's premise.  If so, it takes the thread's bill out of the
ledger, for a hart refreshes the fairness part of its entry with a base model update in front
of the step (§6), hands in the thread's counts, steps, and puts the bill back.  The power-on
allocates the era's names and mirrors, gives the ledger the forked threads' bills, and takes
their counts out of it; a forked hart's entry keeps the count of its progress assumption.

The general forms `wpHartAt_lift_gen` and `wpDevAt_lift_gen` are stated at exact counts and a
bill.  The caller also names obligation witnesses and fairness witnesses for the step, and
pays the step where the ledger does not (§6).  It gets the witnesses' credits, the outcomes of
the step's move `mv`, and the counts after the step, `fun f => c f + (mv f).grants`, and owes
the weakest precondition at those counts.  A hart's caller names no fairness witness at a step
that keeps the program: the credit of a blocked store goes to the ledger's witness.

The base lemmas stand on one lemma for a step that forks nothing and keeps the crash statuses,
over the toy's state interpretation: `lwp_step_gen_mupd`, with a base model update in front of
the step, and its corollary `lwp_step_gen`.  `wpHart_lift_gen` and `wpDev_lift_gen` are the
general forms at the empty bill.  The power thread's lemmas share two facts from
`Lantana/ToyMach/BaseLemmas.lean`: the power thread owns no assumption that is enabled
(`power_not_enabled`), and the pieces of the threads that a step forks (`forks_split`).

The power-on ends in a model update because the proof allocates temporal formulas for the new
era (its registry, the reservation's formula) and keeps them in the global formula, which it
opened before the step (`docs/program-logic.md`, §3, on `lwp_lift_step_gen_si_late`).

### 3.3 The rules for single instructions

One rule per instruction, each derived from one base lemma (`Lantana/ToyMach/Rules.lean`).  None
names a bill, a piece of a thread's node or a count.

A rule comes in two forms.  The owned form takes the half of the mirror that the step changes
and a continuation:

    theorem wpHart_send {b : Nat} {k : Prog} {q : List Nat} :
        queueVar γs q ⊢@{PROP} (queueVar γs (q ++ [b]) -∗ wpHart γs g h k gh gh) -∗
          wpHart γs g h (.send b k) rh gh

The machine has no values, so there is no atomicity rule to open an invariant around an `lWP`.
The `_acc` form does it instead: the caller supplies the half under an update that opens its
invariants, and gives the continuation under the update that closes them.

    theorem wpHart_send_acc {b : Nat} {k : Prog} :
        (|={⊤,∅}=> ∃ q, queueVar γs q ∗
          (queueVar γs (q ++ [b]) ={∅,⊤}=∗ wpHart γs g h k gh gh))
          ⊢@{PROP} wpHart γs g h (.send b k) rh gh

| instruction | rules | fragment |
|---|---|---|
| `send b` | `wpHart_send`, `wpHart_send_acc` | the queue |
| `store v` | `wpHart_store`, `wpHart_store_acc` | the stores; the owned form retries a blocked store inside the rule, by coinduction (`wpHart_coind`); the `_acc` form has a second continuation for the blocked case |
| `load` | `wpHart_load`, `wpHart_load_acc` | none; the continuation gets a snapshot of the stores and the value read |
| `reserve`, `release` | `wpHart_reserve`, `wpHart_release`, and the `_acc` forms | the reservation |
| `jump l`, `halt` | `wpHart_jump`, `wpHart_halt` | none |
| the device's loop head | `wpDev_top`, `wpDev_top_acc` | none |
| the device's pop arm | `wpDev_pop`, `wpDev_pop_acc` | the queue, the era's bytes and the events |

## 4. The theorem

On every run from the powered-off state with the power thread alone (`initState`, `initPool`)
that is a behavior, is fairly scheduled and on which the declared assumptions hold
(`toy_theorem`, `Lantana/ToyMach/Ranks/Liveness.lean`; `toy_theorem_of_strongFair` asks for
strong fairness of the three families instead):

    theorem toy_theorem (τ : Trace (EventCfg Expr State Event)) (hbeh : isBehavior τ)
        (hfair : fairScheduling τ)
        (hhold : Fairness.Assumptions.hold (Idx := Idx) (τ.map EventCfg.cfg)) (hpos : τ.pos = 0)
        (hinit : (τ.seq 0).cfg = (initPool, initState)) :
        noStuck τ ∧ eventsWellFormed τ ∧ resvSafe τ ∧ secHaltsLive τ ∧ bytesLive τ

| item | property | statement | Lean |
|---|---|---|---|
| 1 | no thread is ever stuck | always, every thread of the pool can step | `noStuck` |
| 2 | the events are well formed | always, the events so far are closed eras `powerOn`, bytes, `powerOff`, followed by at most one open era, and the bytes of every era are a prefix of `1, 2` | `eventsWellFormed`, `EventsWellFormed`, `EraBytes`, `eventsWellFormed_iff` |
| 3 | the reservation is safe | always, while the power is on, the primary does not hold the reservation | `resvSafe` |
| 4 | the secondary halts | for every `g`: whenever era `g` is live, eventually its secondary has halted or the power is off | `secHaltsLive`, `SecHalted` |
| 5 | every byte is emitted | for every `g` and `n`: whenever era `g` is live and has sent more than `n` bytes (emitted or queued), eventually it has emitted more than `n` bytes or the power is off | `bytesLive`, `openBytes` |

Era `g` is live when the power is on and the generation is `g` (`State.Live`).  The statements
are in `Lantana/ToyMach/Spec.lean`, `Lantana/ToyMach/SpecNoStuck.lean` and
`Lantana/ToyMach/SpecBytes.lean`, over the language and the trace definitions; the first and the
third import no ghost state.

The corollary (`toy_corollary`): on a run where the power eventually stays on, there is a
position from which items 4 and 5 hold in the plain form, without "or the power is off".

The five items come from one application of adequacy at the closed world `ToyGF`
(`toy_adequacy_at`, `Lantana/ToyMach/Ranks/World.lean`, which allocates the toy's ghost state
and builds the state interpretation of the initial configuration from the bill and the counts
that `lwp_adequacy_temporal_notStuck_si_late_at` hands over) to one proof of the four threads
(`toy_start`, `Lantana/ToyMach/Programs.lean`).  Adequacy's premise asks, for any names of the
ghost state in `ToyGF`, for a resource that guarantees a trace property `G` at some level, and
for the power thread's weakest precondition from that resource:

        (hwp : ∀ [ModelGS Idx ToyGF.G] [TemporalGS Expr State Event ToyGF.I ToyGF.G]
            [ToyGS ToyGF.G],
          ⊢ powerVar 0 false -∗ eventsVar [] -∗
            |={⊤}=>m ∃ (s : ToyGF.I) (P : IProp ToyGF), (P ⊨ₜ[s] G) ∗ P ∗
              (P -∗ |={⊤}=>m wpPower 0))

`toy_adequacy` takes the resource with its rank instead (`P : IPropAt ToyGF s` with
`P.1 ⊨ₜ G`, the guarantee at the rank of `P`), and is a corollary of `toy_adequacy_at`.
Adequacy concludes `R` for any `R` with `G ⊆ R`, and `noStuck`.  The proof of the threads
gives one formula, `toyAlways`, that guarantees `□ₜ toySpec`, and each item follows from the
reading of `□ₜ toySpec` on traces (§4.1, §10).

The closed world `ToyGF` (`WorldSig.closed toyG`) has 31 slots.  Slots 0 to 11 are the ghost
state of the obligation model with the toy's assumptions, with the records of the fairness
witnesses and the counts of the assumptions in slots 10 and 11.  Slots 12 and 13 are the
registry and the history of the temporal layer, and slots 14 to 18 are unused.  Slots 19 to 30
are the toy's cameras (`ToyGpreS`); the last three are those of the eras' crash registries.  The
closed world has no application labels, and `InvGS ToyGF` is the empty interpretation of them
(`WorldSig.closed.invGS`).  `toy_start` is stated over the common interface with labels for
the stored contents (§4.1); at `ToyGF` the labels are the native ones, found by instance
(`Stored.native` for a content with a rank, `eraLabels` for the promises of the eras, §7).

The initial resources are in `Lantana/ToyMach/Init.lean`, over the common interface:
`toyGS_alloc` allocates the toy's ghost state from nothing, and `stateInterp_init` makes the
state interpretation of the initial configuration.  The events of `EraBytes` parse as the eras
of the state interpretation (`eras_of_eraBytes`).

### 4.1 The invariants

The proofs keep the other halves of the mirrors as follows (`Lantana/ToyMach/Invariants.lean`,
`Lantana/ToyMach/Harts.lean`).

| half | where | why there |
|---|---|---|
| the events so far | a global "always" formula `toyAlways`, with the fact `EraBytes es g o` | the property speaks of every era, so its resource must outlive the eras |
| the queue, a quarter of the era's emitted bytes, what the primary has sent | one invariant per era, `sendInv g γs γ`: the emitted bytes followed by the queue are what was sent, a prefix of `1, 2` | the primary's sends and the device's pops both change it |
| the other quarter of the era's emitted bytes | the link of the era's registry (§9) | the link says which promise of the device is registered |
| the other half of what the primary has sent | the primary | it must know what it sent to send the next byte |
| the stores | one invariant per era, `storeInv` (§8), with a quarter held by the primary | the secondary learns from it that the flag is stored |
| the reservation | one "always" formula per era, `resvAlways g γs`, with "not the primary's" | the secondary's reserve and release change it |
| the power variable | the power thread | |

Each content is stored under a label, given with its `Stored` instance: `sendInv g γs γ`,
`storeInv`, `resvAlways g γs` and `toyAlways` take a label `{c : K}` and `[Stored P c]` for their
content `P`.  A statement that holds the formulas of every era takes a family of labels, one
per era: `cr g γs` for the reservation's content, `ce g γr` for the content of an era's
registry, `cs γs γ` for the content on what was sent, `cf g γs γr k` for the content on the
flag, and `ct` for the global content (the variables of `Lantana/ToyMach/Programs.lean`).

A guarantee is stated at a level (`P ⊨ₜ[s] G`; `docs/trace-without-step-indexing.md`, §8),
and a record at a level reads the records registered below it.  The reservation's formula is
an "always" formula at the least level, `Level.zero`, and an era's registry is one at the level
above its group's, `Level.succ Level.zero` (§7).  The global content `toyContent` holds both,
so it guarantees its reading at the second level above the least, where it reads their
records, and `toyAlways` is at that level:

    def toyAlways {c : K} [Stored (toyContent (PROP := PROP)) c] : PROP :=
      alwaysIGuarAt (Level.succ (Level.succ Level.zero) : Lv) eventsN toyContent toySpec

In the tower (`Lantana/ToyMach/Ranks/Invariants.lean`, `Lantana/ToyMach/Ranks/Harts.lean`)
each of these formulas has a rank, found by instance search (`HasRank`), and its content is
stored under its native label.  The contents made of ghost state, `sendContent`, `resvContent`
and `storeContent`, are at `Rank.zero`, so `sendInv` and `resvAlways` are at
`Rank.succ Rank.zero` (`sendInv_hasRank`, `resvAlways_hasRank`).  `toyContent` holds
`resvAlways` and an era's registry, which is two ranks above its group (§7), so it is at
`Rank.succ (Rank.succ Rank.zero)`, and `toyAlways` is one rank above that (`toyContent_hasRank`,
`toyAlways_hasRank`).

The reservation's fact is read from the invariant's content and the state interpretation:

    theorem resvContent_fact (g : Nat) (γs : EraNames) (σ : State) (es : List Event)
        (tp : ThreadPool Expr) :
        stateInterp σ es tp ∗ resvContent g γs ⊢@{PROP}
          ⌜σ.Live g → σ.m.resv ≠ some .primary⌝

Its guarantee is the rule for a state fact, at any level (`guarAt_resvContent`, by
`guarAt_state`; `docs/adequacy.md`, §2.1); `guar_resvContent` is its form in the tower, at the
rank of the content.

The reservation's formula and the registry are per era, so that a thread opens those of its
era without knowing whether its era is still the current one.  They sit in the global formula
while the era is open (`toyContent`), and the global guarantee reads their records
(`guarAt_toyContent`, at `Level.succ (Level.succ Level.zero)`; `guar_toyContent` in the tower):

    def toySpec : TrProp (EventCfg Expr State Event) :=
      TrProp.stateEvents (fun _ es _ => EventsWellFormed es) ∧ₜ
        (TrProp.state (fun σ _ => σ.pow = false) ∨ₜ
          ∃ₜ g : Nat, TrProp.state (fun σ _ => σ.gen = g) ∧ₜ □ₜ resvSpec g ∧ₜ
            □ₜ (eraReadings g).spec)

At every position the events so far are well formed, and the power is off or, at the current
generation `g`, the reservation's fact of era `g` and the reading of era `g`'s group hold from
here on.  `toySpec` is a property of traces (`TrProp`), with no world: it mentions the era's
readings `eraReadings g`, which are free of ghost state, and not the era's group, because
adequacy asks for the formula before any ghost state exists (`docs/crash-registry.md`, §1).
Items 2 and 3 follow on traces (`always_toySpec_external_subset_eventsWellFormed`,
`always_toySpec_external_subset_resvSafe`, each of the form `(□ₜ toySpec) ⊆ X`), items 4 and 5
in §10.

The global formula's events are those of the state interpretation, so its case and its
generation are the power bit and the generation of the state (`EraBytes.eras_eq`).  A thread
that is handed the events with the fact that they parse to its live era matches the case with
`EraBytes.of_eras_true` or `EraBytes.of_eras_false`.  The bytes of the open era are the bytes
emitted since the last power event (`EraBytes.openBytes_eq`), and a pop keeps the events well
formed (`EraBytes.pop`).

### 4.2 The proofs of the threads

| thread | lemma | from | how |
|---|---|---|---|
| the primary | `primary_spec` (§8) | the era's registry, `storeInv`, `sendInv g γs γ`, its half of what it sent, its quarter of the stores, its promise `flagStored` | the sends through `sendInv`; the store on a witness of `progress i`; the discharge after the store |
| the secondary | `secondary_spec` (§8) | the era's registry, `storeInv`, `resvAlways g γs`, its promise `secHalts` | the wait on the primary's promise, then on visibility; the discharge at the halt |
| the device | `dev_spec_era` (§9) | the era's registry, `sendInv g γs γ`, `toyAlways`, its promise `devPops 0` | coinduction over rounds (`wpDevAt_coind`); the promise discharged and made anew at every pop |
| the power thread | `power_spec` | `toyAlways`, `powerVar g false` | coinduction over power-on and cut (`wpPower_coind`): `wpPower_on_era`, `wpPower_cut_era` (§7) |

The power-on opens the global formula before the step.  After it, at the empty mask, the
power thread has the era's registry with the three promises made (§7).  It allocates the
era's ghost variable for what was sent, `sendInv` from its quarter of the emitted bytes,
`storeInv` from the stores' half and the primary's records, and the reservation's formula
(`alwaysIGuarAt_alloc`, a model update).  It closes the global formula in the open case with
the reservation's formula and the registry, and gives the three forked threads their
resources.  At the cut it takes the events out of the global formula at the mask
`⊤ \ ↑eventsN`, which keeps the registry's namespace, and closes it in the closed case.

The start (`toy_start`) is the premise of `toy_adequacy_at` for `G := □ₜ toySpec` (§4).  It
allocates the global formula in the model update that adequacy offers, and gives it as the
resource, with the power thread's weakest precondition:

    theorem toy_start :
        ⊢@{PROP} powerVar 0 false -∗ eventsVar [] -∗
          |={⊤}=>m ∃ (s : Lv) (P : PROP), (P ⊨ₜ[s] □ₜ toySpec) ∗ P ∗
            (P -∗ |={⊤}=>m wpPower 0)

The resource is `toyAlways`, at the level `Level.succ (Level.succ Level.zero)` (§4.1).  An
"always" formula guarantees its reading always at any level above its own
(`guarAt_alwaysIGuarAt`), so `toyAlways` guarantees `□ₜ toySpec` at
`Level.succ (Level.succ (Level.succ Level.zero))`.  `toy_start` takes the labels of all the
stored contents, and the theorem applies it at `ToyGF` with the native labels (§4).

## 5. A thread's counts and a wait on a fairness witness

A fairness witness `Fair.wit k f e` was allocated when `f` had been granted `e` times.  A
refused attempt of `f` gives its holder `Fair.cred k 1 ∨ Fair.granted f (e + 1)`
(`docs/fairness.md`), and only the exact count of `f` excludes the second case
(`Fair.countsOn_outcome_drop`).  So a thread that waits must know its count exactly.  The toy
keeps a forked thread's counts in its weakest precondition for that reason: a proof on
`wpHartAt` knows them from the fork on, where they are zero, and the instruction rules on
`wpHart` never see them.  The lifting lemmas for a thread that owns its assumptions take the
counts of any part that covers the owned and enabled ones, so the counts need not be in the
state interpretation (`docs/program-logic.md`, §3).

The rules at exact counts are in `Lantana/ToyMach/RulesAt.lean`; each also carries the thread's
bill
(§6).  A witness is allocated at the count the thread holds (`wpHartAt_wit_alloc`,
`wpDevAt_wit_alloc`), but for a hart's progress assumption, whose count is in the ledger.  An
update may precede the weakest precondition (`wpHartAt_fupd`, `wpHartAt_mupd`, `wpDevAt_fupd`,
`wpDevAt_mupd`), and a proof may use the era's certificate (`wpHartAt_isEra`, `wpDevAt_isEra`).
The steps that attempt no assumption keep the counts (`wpHartAt_lift`, `wpHartAt_send_acc`,
`wpHartAt_reserve_acc`, `wpHartAt_release_acc`, `wpHartAt_jump`).  A store attempts only
`progress i`, so it keeps the counts too, and the ledger's witness takes its credit (§6).  The
other two attempting steps take a witness:

| step | rule | with a witness of | the continuation gets |
|---|---|---|---|
| a load | `wpHartAt_load_wit_acc` | `visible i t`, where store `t` exists | the store `t'` read, and `t ≤ t'` or `t' < t` with `Fair.cred k 1`; the counts are `loadCounts i t' c`, which leave `visible i t` unchanged after a stale load (`loadCounts_visible_of_lt`) |
| a store | `wpHartAt_store_acc` | none: the ledger holds the witness of `progress i` | the store done, or the store blocked, at the same program; both at the same counts |
| the device's loop head | `wpDevAt_top_wit_acc` | `arm i` | the pop arm at the counts `addGrant (.arm i) c`, or the loop head again with `Fair.cred k 1` |

The counts after a step are computed once from its move (`LoadMoves.counts_eq`,
`StoreMoves.counts_eq_addGrant_of_not`, `TopMoves.counts_eq_addGrant_of`,
`counts_eq_of_grantsOnly_false`; `Lantana/ToyMach/Fairness.lean`).

The wait (`Lantana/ToyMach/Wait.lean`).  With the stores of the era frozen at `[0, 1]` in an
invariant, whose content is stored under a label (`[Stored (storesHalf γs [0, 1]) ch]`), and the
reservation in the era's formula, the secondary's loop is proved with a witness of `visible i 1`:

    theorem spin_wait (N : Namespace) (α : Fuel) (F : OblMap (Layer × Measure)) {kw : FairWitId}
        {e : Nat} (he : c (.visible i 1) = e) :
        inv N (storesHalf γs [0, 1]) ⊢@{PROP} resvAlways g γs -∗ Fair.wit kw (.visible i 1) e -∗
          Fair.fuels kw α F -∗ wpHartAt γs g .secondary i c ∅ (code .spin) rh gh

The proof is an induction on the witness's budget `α`, not a coinduction.  A stale load
returns the credit, which lowers the budget (`Fair.fuels_decr`); a fresh load reads 1 and the
program leaves its loop and halts.  `spin_wait_alloc` allocates the witness at the thread's
count, with an empty package.  §6 gives the form for a thread that owes an obligation.

## 6. A thread's bill and its fuel

A step of a live thread pays one unit of fuel for each obligation of its bill
(`docs/program-logic.md`, §3).  A toy thread's bill is in the ledger, so the base layer decides
where the fuel comes from.

**The record of the bill.**  A thread must know its bill to pay for it.  The ledger and the
thread each hold half of a ghost record of the bill, `billIs j B`, where `B` is the set of the
bill's obligations.  The record has no layers: fuel is stated with `Obl.fuels B μ`, one
`Obl.fuel k ℓ μ` for each obligation of `B` at some layer.

**The entry.**  The ledger's entry of thread `j` at the bill `B` (`ledgerEntry`) depends on
what `j` runs:

| thread | entry |
|---|---|
| a hart at the program `m` | `thCarriers j B`, `Obl.fuels B (hartUnit * ⟪Prog.wellFounded_below, m⟫)`: fuel at the rank of `m` in the order `Prog.Below`, where `m'` is below `m` when it is what is left of `m` after one instruction that moves on, scaled by `hartUnit`; and the fairness part `hartFair j B` |
| the device at the program `d` | `thCarriers j B` and `Obl.fuels B ⟪DevProg.wellFounded_below, d⟫`: fuel at the rank of `d` in the order `DevProg.Below`, where the pop arm is below the loop head |
| the power thread | `thCarriers j ∅` and both halves of its record: it owes nothing, and nobody else can hold a record of its bill |

**Who pays a step.**

| step | payment |
|---|---|
| a hart's instruction that moves on (the next program is below) | the entry: the rank drops, which yields a `hartUnit` of each obligation, one unit to pay the step and the fuel of the next package (`hartRank_below`) |
| a hart's blocked store (the program stays) | the entry's reserve; the step is a refused attempt of `progress j`, so the ledger's witness gets a credit, and its package refills the reserve (`hartPackage_refill`) |
| a hart's jump or halt | the caller gives a large unit of each obligation, `Obl.fuels B hartLarge`: a `hartUnit` pays the step and the fuel of the next package, and the rest sets the entry to the rank of the next program (`hartRank_large`) |
| the device's step from its loop head to its pop arm (the pop arm is below) | the entry: the rank drops (`Obl.fuels_embed`) |
| the device's idle step at its loop head, and its pop | the caller gives a large unit of each obligation, `Obl.fuels B ℵ`: one unit pays the step and the rest sets the entry to the rank of the next program (`Obl.fuels_large`) |
| a step of a dead thread, of the power thread, of a thread with an empty bill | nothing |

The large unit of a hart has a name, so that the rules do not depend on its measure.  It is
the rank of any program, scaled by `hartUnit`, and a `hartUnit`.

    abbrev hartUnit : Measure := 1 + 1 * ▽
    abbrev hartLarge : Measure := hartUnit * ℵ + hartUnit

**The fairness part of a hart's entry.**  A blocked store keeps the program, so the rank pays
nothing for it.  It is an attempt of `progress j` that the machine refuses, so a fairness
witness of `progress j` at its count gets a credit for it.  The entry holds that witness, with
the count it needs (`Lantana/ToyMach/Resources.lean`):

    def hartFair (j : ThreadId) (B : OblIds) : PROP :=
      iprop(∃ e : Nat, Fair.count (.progress j) e ∗ Obl.fuels B 1 ∗
        (hartWit j e B ∨ Obl.fuels B (1 * ▽)))

The count `e` of `progress j`, a reserve of one unit of each obligation, which pays a blocked
store before its credit arrives, and either a witness of `progress j` at `e` whose package
releases one unit of each obligation per credit (`hartWit`) or the fuel of the next package.  A
store that is not blocked grants `progress j`: the count goes up, the witness is left behind,
and the step lands below, so the rank frees the fuel of the next package.  In front of each step
the base lemma refreshes the part with a base model update (`hartFair_refresh`): it allocates a
witness at the count and fills its package with that fuel.  An obligation that joins the bill
gives its `hartLarge`, of which a `hartUnit` joins the fairness part (`hartFair_insert`).

**The caller pays every instruction.**  The code has a jump after each instruction (§1), and a
jump does not land below.  So the entry pays the step of the instruction itself, and the caller
pays one large unit of each obligation at the boundary in front of it.  A proof at a bill
therefore counts the instructions that it runs.  The threads are proved a second time with
budgets, where a statement names a depth in place of a reserve and the gas of a block counts in
place of the proof (`docs/budget.md`, §10; `Lantana/Budget/ToyMach/`).

So the rules for instructions that move on ask no fuel and do not mention it, among them the
load, whose continuation depends on the value read, and the store, which the ledger pays
whether it moves on or is blocked (`wpHartAt_store_acc`).  `wpHartAt_jump` and the device's
rules `wpDevAt_top_wit_acc`, `wpDevAt_pop_acc` and `wpDevAt_pop_acc_mupd` take the large units
as a premise.  The loop head's step to the pop arm lands below, so the ledger pays it and its
continuation gets the large units back.
`wpHartAt_halt` holds at the empty bill only: a hart discharges what it owes before it halts.
A dead thread's bill is emptied (`wpHartAt_of_eraOver` holds at any bill).

The payment is a premise of the rule outside its accessor, taken from the fuel that the proof
holds.  The base lemma asks for it once the step is known (`wpHartAt_lift_gen`,
`wpDevAt_lift_gen`).

**The fuel of a lap.**  A *lap* is one pass of a loop, and its fuel is one large unit of each
obligation for each of its instructions (`Lantana/ToyMach/RulesAt.lean`).

    def lapFuels (B : OblIds) : Nat → PROP
      | 0 => iprop(emp)
      | n + 1 => iprop(Obl.fuels B hartLarge ∗ lapFuels B n)
    def lapMeasure : Nat → Measure
      | 0 => 0
      | n + 1 => lapMeasure n + hartLarge
    def lapPackage (B : OblIds) (ℓ : Layer) (n : Nat) : OblMap (Layer × Measure) :=
      FiniteMap.ofSet (ℓ, lapMeasure n) B

`lapFuels B n` is what a proof holds for `n` instructions, and `lapMeasure n` is its measure.
`lapPackage B ℓ n` is the package of a witness that pays a lap of `n` instructions at each
credit.

| rule | what it says |
|---|---|
| `lapFuels_of_set`, `lapFuels_singleton` | fuel of the measure `lapMeasure n` is `lapFuels B n` |
| `lapPackage_fill`, `lapPackage_fair_fill` | fuel of the measure `lapMeasure n * ▽` fills the package of an obligation witness at a lower layer, or of a fairness witness |
| `lapPackage_refill`, `lapPackage_fair_refill` | a credit of the witness pays out `lapFuels B n` and lowers the witness's budget |

**The reserve.**  A boundary is paid before the credit of its instruction arrives.  A proof
therefore holds a reserve, and a witness refills it at each credit.  The wait of a secondary
that owes one obligation `k`:

    theorem spin_wait_obl (N : Namespace) (α : Fuel) {kw : FairWitId} {e : Nat} {k : OblId}
        {ℓ : Layer} (he : c (.visible i 1) = e) :
        inv N (storesHalf γs [0, 1]) ⊢@{PROP} resvAlways g γs -∗ Fair.wit kw (.visible i 1) e -∗
          Fair.fuels kw α (lapPackage {k} ℓ 3) -∗ Obl.fuels {k} hartLarge -∗
          (∀ c', wpHartAt γs g .secondary i c' {k} (.jump .spinExit) gh gh) -∗
          wpHartAt γs g .secondary i c {k} (code .spin) rh gh

A lap of the secondary has three instructions: the reserve, the load and the release.  The wait
holds the large unit of the boundary in front of its load.  A stale load's credit pays the three
boundaries of the next lap: the two after the load and the one in front of the next load.

The wait ends at the exit of the loop, `.jump .spinExit`, and not at the halt.  The caller pays
the two boundaries from the exit to the halt (`spin_exit`).

**Changing a bill.**  The ledger's operations are model updates for whoever holds the
thread's half of the record, at any mask:

    theorem bill_obl_new {j : ThreadId} {B K : OblIds} {E : CoPset} (ℓ : Layer) (μ : Measure) :
        billIs j B ⊢@{PROP} thKids j K -∗ |={E}=>m ∃ k, ⌜k ∉ K⌝ ∗ billIs j (B.insert k) ∗
          thKids j (K.insert k) ∗ oblKids k ∅ ∗ Obl.assigned k 1 ∗ Wit.layer k ℓ ∗ Obl.fuel k ℓ μ
    theorem bill_erase_discharged {j : ThreadId} {B : OblIds} {k : OblId} {E : CoPset} :
        billIs j B ⊢@{PROP} Obl.discharged k -∗ |={E}=>m billIs j (B.erase k)
    theorem wpHartAt_bill {γs : EraNames} {g : Nat} {h : HartId} {i : ThreadId} {c : Idx → Nat}
        {B : OblIds} {m : Prog} :
        (billIs i B -∗ |={⊤}=>m ∃ B', billIs i B' ∗ wpHartAt γs g h i c B' m rh gh) ⊢@{PROP}
          wpHartAt γs g h i c B m rh gh

`bill_obl_new` makes an obligation under thread `j`: it joins the bill, the entry receives its
fuel, and the caller gets a reserve `μ` of its choice.  A model update has custody of the state
interpretation, at a state and a pool it does not know (`mupd_of_stateInterp`).  The record
shows that `j` is a thread of the pool and is not the power thread (`ledger_lookup`), and the
entry is put back by cases on what `j` runs; for a hart or the device, the large unit gives the
rank of any program.  So a thread can make an obligation under another thread's bill.  The
power thread does so for the threads it forks, in the model update after its step.  A thread
changes its own bill in front of its weakest precondition with `wpHartAt_bill`.

## 7. An era as a group of the crash registry

Each era is a group of the crash registry (`docs/crash-registry.md`): its three threads are
the members and the power thread is the killer (`Lantana/ToyMach/EraRegistry.lean`,
`Lantana/ToyMach/EraCut.lean`).  The group is `eraSpec g`.

| part of the group | in the toy |
|---|---|
| tags | `Promise`: `flagStored`, made under the primary; `secHalts`, made under the secondary; `devPops m`, made under the device when the era had emitted `m` bytes (§9) |
| goals | `flagStored`: era `g` is live and its stores begin with `[0, 1]` (`FlagStored g σ`), or generation `g` is over.  `secHalts`: thread `3 * g + 2` runs the secondary of `g` at `halt` (`SecHalted g tp`), or generation `g` is over.  `devPops m`: era `g` is live and has emitted more than `m` bytes or its queue is empty (`DevPopped g m σ es`), or generation `g` is over |
| left sides | `True` |
| layers | `flagStored` at 0, `secHalts` at 1: the secondary waits on the first while it owes the second.  `devPops m` at 0 |
| the link | two clauses.  `secLink`: a promise `secHalts` is registered, or the secondary has halted (`hartHalted (3 * g + 2) g .secondary`).  `devLink`: a quarter of the mirror of the era's emitted bytes at `bs`, with the era's names, and a registered promise `devPops bs.length`.  Its reading: the secondary has halted or a `secHalts` is registered; and while era `g` is live, a promise `devPops n` is registered with `n` the number of bytes emitted |
| the dead state | `eraOver g`, read as `g < σ.gen` |

The group is a function of `g` alone: the link's second clause quantifies the era's names and
pins them with the persistent `eraName g γs`.  The readings are `eraReadings g`, free of
ghost state, and `eraSpec g` is built on them.

The group is at the least level:

    def eraSpec (g : Nat) : CrashRegistry.Spec Expr State Event PROP Promise (Level.zero : Lv)

The formulas of its promises (`True` and `eraOver g`) guarantee their readings at that level,
and so do its link and its dead state.  The content of the promise `k` of era `g` with tag `t`
is `eraPromiseContent g t k`, `True` until the goal of `t` at the least level or the discharge
of `k`.  The labels of the group, and the label under which each such
content is stored, are those of the development's instance of `EraLabels PROP`:

    class EraLabels (PROP : Type _) {Lv : outParam (Type _)} [Level Lv] {GS : outParam GSig}
        {Nm K : outParam (Type _)} [LogicG PROP GS Nm K] [DecGS PROP K] [ModelGS Idx GS]
        [TemporalGS Expr State Event Lv GS] where
      labels : K → Prop
      label : Nat → Promise → OblId → K
      stored : ∀ g t k, Stored (eraPromiseContent (PROP := PROP) g t k) (label g t k)
      label_mem : ∀ g t k, labels (label g t k)

The registry of era `g` is an "always" formula at `Level.succ Level.zero`, its content stored
under a label `ce γr` that the caller gives with its `Stored` instance.  In the tower
(`Lantana/ToyMach/Ranks/EraRegistry.lean`) the instance `eraLabels` takes the labels of rank
zero, and the native label of each promise's content; the link's two clauses and the dead state
are ghost state with no invariant inside, at `Rank.zero`, so the group is ranked
(`eraSpec_ranked`).  The registry is then at `Rank.succ (Rank.succ Rank.zero)`, and the global
formula's content can hold it (§4.1).

**Why the goals say "generation `g` is over" and not "the power is off".**  A member
discharges its promise with a resource that outlives the era: the primary with the era's
names and a snapshot of its stores (`guarAt_storesSnap_flagStored`), the secondary with the
record that it has halted (`guarAt_hartHalted_secHalts`), the device with a snapshot of the
emitted bytes or with the queue's mirror at `[]` (§9).  Each guarantee holds at any level; its
form in the tower, at the rank of the resource, is named `guar_…` (`guar_storesSnap_flagStored`,
`guar_hartHalted_secHalts`, `guar_eraOver_goal`, `Lantana/ToyMach/Ranks/EraRegistry.lean`).

A guarantee must hold at every state where its resource is owned.  A persistent resource is
still owned in later eras, with the power on, and there "a fact of the live era `g`, or the
power is off" is false.  "Or generation `g` is over" holds there.  The cut discharges with the
same persistent fact (`guarAt_eraOver_goal`).

What a hart holds of its promise is `eraPromise γr g j k t μ`: the registry's records of the
promise and of the hart's node, the persistent part of the promise's until, its layer, and a
reserve of fuel `μ`.

**The power-on** (`wpPower_on_era`).  The step forks the era's three threads (§3.2), and in
the model update after the step the lemma starts the era's registry (`eraRegistry_start`):
`CrashRegistry.alloc` with the nodes of the three forked threads, which are at the thread ids
`3 * g + 1`, `3 * g + 2` and `3 * g + 3` by the pool's shape; a promise under each thread
(`flagStored`, `secHalts`, `devPops 0`), made by `CrashRegistry.promise_create_true_at` with
the label `EraLabels.label g t` around `bill_obl_new` on the thread's bill (§6);
`CrashRegistry.register`, whose link holds because `secHalts` and `devPops 0` are registered
and no byte is emitted yet.  The link takes a quarter of the mirror of the era's emitted
bytes; the caller gets the other quarter in place of the half.  The caller also receives the
registry's persistent record, the outer half of the record of its members and each thread's
`eraPromise`, with reserves `μ₁`, `μ₂`, `μ₃` of its choice, and owes the forked threads'
weakest preconditions at their thread ids and bills `{k₁}`, `{k₂}`, `{k₃}`, at the plain
hypotheses `⊥`, and its own at `⟨gh, gh⟩`.  `eraRegistry_start` and `wpPower_on_era` take the
labels of the registries' contents, `{ce : CrashRegistry.Names → K}` with
`[∀ γr, Stored (CrashRegistry.content (eraSpec g) γr) (ce γr)]`.

The promises are made by the power thread at the power-on, not by each hart at its first
step.  The link says that `secHalts` is registered while the secondary has not halted, and it
must hold from the moment the registry is registered.

**The cut** (`wpPower_cut_era`).

    theorem wpPower_cut_era (i : ThreadId) (g : Nat) (γr : CrashRegistry.Names) (E : CoPset)
        (hE : ↑(eraSpec (PROP := PROP) g).N ⊆ E) {ce : K}
        [Stored (CrashRegistry.content (eraSpec (PROP := PROP) g) γr) ce] :
        CrashRegistry.registry (eraSpec g) γr ⊢@{PROP}
          CrashRegistry.members γr [3 * g + 1, 3 * g + 2, 3 * g + 3] -∗ powerVar g true -∗
          (∀ es, ⌜Eras es g true⌝ -∗ eventsVar es ={⊤, E}=∗
            |={E, ⊤}=> eventsVar (es ++ [.powerOff]) ∗
              (powerVar (g + 1) false -∗ eraOver g -∗ wpPower i gh gh)) -∗
          wpPower i rh gh

What the power thread does, in order:

1. Before the step it reads the state interpretation: its half of the power mirror shows that
   the generation is `g` and the power is on.
2. The caller's update runs, from `⊤` to a mask `E` that still contains the registry's
   namespace.  It hands the events' mirror, for instance out of the global formula.
3. `crash_open` opens the era's registry and takes what the crash needs: the three threads'
   nodes, the registry's half of each promise's assignment with the promise's children, and
   the persistent parts of the promises.  The mask goes down to empty.  The registry cannot be
   dead already: that would say the generation is past `g`.
4. The step: the power goes off and the generation becomes `g + 1`.
5. After the step, `crash_close_si_at` on the whole tail.  The generation's lower bound
   advances, which gives the persistent `eraOver g`.  The registry is closed with it as the
   dead state.  The caller's closing runs and returns the events with `powerOff`, from which
   the state interpretation is rebuilt.  One model update discharges the era's promises with
   `eraOver g`, which guarantees every goal at the group's level (`guarAt_eraOver_goal`).  The
   three threads' emptied nodes are handed in as the nodes of the threads the cut crashes.
6. The caller receives `powerVar (g + 1) false` and `eraOver g`, and owes the power thread's
   next weakest precondition.

The left sides of the promises are `True`, so nothing is lost when the crash drops them.

The registry's namespace `eraRegN.@g` is disjoint from those of the toy's invariants
(`eraRegN_subset_diff_eventsN`, `…_sendN`, `…_resvN`), so the caller may take the events'
mirror out of the global formula at the mask `⊤ \ ↑eventsN`.

The model updates of the power-on, of the cut and of the device's pop are at the registry's
interpretation of the temporal layer, `regTemporalInterp`, as the registry's operations are.

## 8. The two harts with their promises

Each hart starts with a bill of one obligation, its promise, and is proved at that bill
(`Lantana/ToyMach/Harts.lean`): it pays its steps, discharges the promise, and halts at the
empty bill.

    theorem primary_spec (g : Nat) (γs : EraNames) (γ : GName) (γr : CrashRegistry.Names)
        (k : OblId) {ce : K} [Stored (CrashRegistry.content (eraSpec (PROP := PROP) g) γr) ce]
        {cf : K}
        [Stored (storeContent (PROP := PROP) g γs γr k) cf] {cs : K}
        [Stored (sendContent (PROP := PROP) γs γ) cs] :
        CrashRegistry.registry (eraSpec g) γr ⊢@{PROP} storeInv g γs γr k -∗ sendInv g γs γ -∗
          sentVar γ [] -∗ storesQuarter γs [0] -∗ primaryPromise γr g k primaryReserve -∗
          wpHartAt γs g .primary (3 * g + 1) (fun _ => 0) {k} primaryProg rh gh
    theorem secondary_spec (g : Nat) (γs : EraNames) (γr : CrashRegistry.Names) (k₁ k₂ : OblId)
        {ce : K} [Stored (CrashRegistry.content (eraSpec (PROP := PROP) g) γr) ce] {cf : K}
        [Stored (storeContent (PROP := PROP) g γs γr k₁) cf] {cr : K}
        [Stored (resvContent (PROP := PROP) g γs) cr] :
        CrashRegistry.registry (eraSpec g) γr ⊢@{PROP} storeInv g γs γr k₁ -∗
          resvAlways g γs -∗ eraPromise γr g (3 * g + 2) k₂ .secHalts secondaryReserve -∗
          wpHartAt γs g .secondary (3 * g + 2) (fun _ => 0) {k₂} secondaryProg rh gh

Each takes the labels of the contents it holds, with their `Stored` instances: the content of
the era's registry, of the invariant on the flag, and of the invariant on what was sent or of
the reservation's formula.

**The invariant the two share.**  The secondary must learn that the flag is stored once the
primary's promise is discharged.  `storeInv g γs γr k₁` is an invariant with two states.
Before the store it holds a quarter of the stores' authority at `[0]` and the primary's
record `own γr k₁ .flagStored …` of its promise.  After the store it holds the stores' half
frozen at `[0, 1]`.  The primary holds the other quarter, and takes its record out at its
store.  Each state is ruled out by a resource of the other side: the primary's quarter at
`[0]` disagrees with the half at `[0, 1]`; a snapshot of the stores at `[0, 1]` disagrees
with the quarter at `[0]`; and a recorded promise is not discharged
(`CrashRegistry.own_discharged_false`), so `Obl.discharged k₁` rules out the first state
(`storesSnap_of_discharged`).

**The primary** (`send 1; send 2; store 1; halt`).  Each of the three instructions starts at a
boundary, which the reserve pays; the ledger pays the instruction itself.  The store may be
blocked by the secondary's reservation.  The ledger pays a blocked store too, and the store
names no fuel and no witness: a blocked store puts the stores and the promise's record back in
the invariant on the flag and is the same goal again, by coinduction (`primary_store`, on
`wpHartAt_coind`).  After the store the primary discharges `flagStored` with the era's names and
the snapshot of the stores.  Its last jump and its halt are at the empty bill, and cost
nothing.

**The secondary** (`reserve; load v; release` in a loop, until `v = 1`), in three phases:

1. While the flag is not stored, each lap is paid by an obligation witness on the primary's
   promise, which is at a lower layer (`spin_wait_flagStored`).  The witness is observed at the
   lap's load (`wpHartAt_load_obl_acc`, a load that names obligation witnesses).  A boundary is
   paid before the credit of its instruction, so the credit of a load pays the three boundaries
   that follow it.
2. When the witness reports the promise discharged, the stores hold the flag.  That lap gets no
   credit, so the secondary pays its three boundaries from its reserve.  It then waits for the
   flag to become visible with a fairness witness of `visible i 1` (`spin_wait_inv`, §5).
3. It leaves its loop (`spin_exit`).  At the halt it records that it has halted
   (`wpHartAt_halted`), discharges `secHalts` with that record, which also keeps the registry's
   link, and halts.

**A discharge in front of an instruction** is packaged once for both harts:

    theorem wpHartAt_discharge {γs : EraNames} {g : Nat} {h : HartId} {i : ThreadId}
        {c : Idx → Nat} {γr : CrashRegistry.Names} {ce : K}
        [Stored (CrashRegistry.content (eraSpec (PROP := PROP) g) γr) ce] {k : OblId} {t : Promise}
        {R : PROP} {m : Prog} (hR : ⊢ R ⊨ₜ[Level.zero] (eraSpec (PROP := PROP) g).goal t)
        (hlink : ∀ tags : OblMap Promise, get? tags k = some t →
          R ⊢ (eraSpec g).link tags -∗ (eraSpec g).link (delete tags k)) :
        CrashRegistry.registry (eraSpec g) γr ⊢@{PROP} R -∗
          CrashRegistry.kids γr (.thread i) {k} -∗ CrashRegistry.own γr k t (.thread i) -∗
          CrashRegistry.kids γr (.obl k) ∅ -∗
          (∃ P Q, CrashRegistry.promisePers (eraSpec g) k t P Q) -∗
          wpHartAt γs g h i c ∅ m rh gh -∗ wpHartAt γs g h i c {k} m rh gh

The resource `R` guarantees the goal at the least level, the level of the group (§7).  The
lemma opens the registry, discharges with `CrashRegistry.promise_discharge_drop_at`, closes the
registry with the link at the remaining tags, drops the promise from the bill
(`bill_erase_discharged`), and goes on at the empty bill.  If the registry is dead, the era is
over and the hart loops for ever (`wpHartAt_of_eraOver`).  `wpHartAt_halt_discharge` is the case of a hart at its halt.

The primary discharges as soon as its goal holds, in front of its last jump.  The secondary's
goal is that it is at its halt, so it pays the two boundaries of its exit first.

**The reserves.**  Each reserve counts instructions.

    def primaryReserve : Measure := lapMeasure 3
    def secondaryReserve : Measure :=
      lapMeasure 2 + lapMeasure 3 * ▽ + (lapMeasure 3 + lapMeasure 3 * ▽) + lapMeasure 2

| part | what it pays |
|---|---|
| `lapMeasure 3` of the primary | the boundaries of its three instructions |
| `lapMeasure 2` of the secondary | the boundary of its entry and the one in front of its first load |
| `lapMeasure 3 * ▽` | the package of the obligation witness, a lap for each credit |
| `lapMeasure 3 + lapMeasure 3 * ▽` | the lap that learns the promise discharged, and the package of the witness of `visible i 1` |
| the last `lapMeasure 2` | the two boundaries of the exit |

The power thread chooses these reserves when it makes the promises (§7).

## 9. The device's standing promise

Item 5 says that every byte sent is eventually emitted or the power is off.  The logic's
share of it is "one more pop": while an era is live with a non-empty queue, eventually it has
emitted one more byte, or its queue is empty, or the generation is over.  The device owes
that as one promise at all times of its era, `devPops m`, where `m` is the number of bytes
the era had emitted when the promise was made (`Lantana/ToyMach/Device.lean`).

No thread makes an obligation under another thread during the run.  The alternative, one
obligation per queued byte made by the sender under the device, would need the device's bill
record between the device's steps, which the device's weakest precondition holds.

    theorem dev_spec_era (g : Nat) (γs : EraNames) (γ : GName) (γr : CrashRegistry.Names)
        (k : OblId) {cs : K} [Stored (sendContent (PROP := PROP) γs γ) cs] :
        CrashRegistry.registry (eraSpec g) γr ⊢@{PROP} sendInv g γs γ -∗ toyAlways -∗
          eraPromise γr g (3 * g + 3) k (.devPops 0) deviceReserve -∗
          wpDevAt γs g (3 * g + 3) (fun _ => 0) {k} .top rh gh

Beside the label of the content on what was sent, it takes those of the global formula: the
label `ct` of `toyContent` and the families `cr`, `ce` of the contents of every era's
reservation formula and registry (variables of `Lantana/ToyMach/Device.lean`).

**A round.**  At the loop head the device attempts its arm with a fairness witness of
`arm i` whose package holds a large unit of the promise's fuel, and pays the attempt with a
large unit before the step.  A refused attempt spends it and pays a credit, which buys a large
unit back from the package.  The step to the pop arm lands below the loop head, so the ledger
pays it and the large unit comes back, for the pop (`dev_top_wit`, an induction on the
witness's budget):

    theorem dev_top_wit {kw : FairWitId} {e : Nat} {k : OblId} (α : Fuel) :
        ∀ c : Idx → Nat, c (.arm i) = e →
          (∀ c', Obl.fuels {k} ℵ -∗ wpDevAt γs g i c' {k} .pop gh gh) ⊢@{PROP}
            Fair.wit kw (.arm i) e -∗
            Fair.fuels kw α ((∅ : OblMap (Layer × Measure)).insert k (0, ℵ)) -∗ Obl.fuels {k} ℵ -∗
            wpDevAt γs g i c {k} .top rh gh

At the pop arm, with the invariant on what was sent, the registry and the global formula open
around the step:

| the queue | the device discharges `devPops m` with | and makes |
|---|---|---|
| holds a byte, which the step emits | a snapshot of the emitted bytes, now longer than `m` (`guarAt_outSnap_devPops`) | `devPops` at the new count |
| is empty | the queue's mirror at `[]`, borrowed from the invariant on what was sent for the discharge, which gives it back (`guarAt_queueVar_devPops`) | `devPops m` again |

Then it updates the link's quarter of the emitted bytes and closes the registry at the new
tags.  The creation's fact that the new promise was not registered keeps the link's other
clause.  The proof is a coinduction over rounds (`dev_loop`, on `wpDevAt_coind`), whose family
is indexed by the counts, the promise `k` and the bytes emitted, so the bill `{k}` changes from
round to round; each round ends with a new promise, so with new fuel, and with a new witness.

**The pop's rule.**  The link names the exact number of bytes emitted, so the registry's tags
change in the pop's step itself.  The rule for it hands the bill record and a model update
after the step (`wpDevAt_pop_acc_mupd`, on the late lifting lemma).  Its premise may answer
`eraOver g` instead of the mirrors, for a caller whose registry turns out dead; the rule
refutes that case inside the step, where the era is known to be live.

**The reserve.**  `deviceReserve = ℵ + ℵ * ▽`: a large unit, which pays the first attempt at
the loop head and then the pop, and the package of the round's witness, a large unit for each
credit.  The pop's large unit sets the entry at the rank of the loop head.  Then the discharged
promise leaves the bill, and the new one joins it with a large unit of its own beside its
reserve (`bill_obl_new`), which gives the entry the new promise's fuel at the rank of the loop
head.

## 10. The liveness items on traces

Both liveness items follow the same three steps (`Lantana/ToyMach/Liveness.lean`,
`Lantana/ToyMach/BytesLive.lean`, `Lantana/ToyMach/Runs.lean`).

**1. The logic's side, from the global formula.**  The registry's reading gives each item
with "generation `g` is over" in place of "the power is off":

| item | the logic's side | proved by |
|---|---|---|
| 4 | `secHaltsOrOver`: whenever era `g` is live, eventually its secondary has halted or `g < gen` | `always_toySpec_external_subset_secHaltsOrOver` |
| 5 | `devPopsLive`: whenever era `g` is live with `e` bytes emitted and a non-empty queue, eventually it is live with more than `e` emitted or an empty queue, or `g < gen` | `always_toySpec_external_subset_devPopsLive` |

Each is `leadsTo_of_groups` and `eventually_of_spec` (`docs/crash-registry.md`, §8) on the
era's readings: the escape is "the power is off", the current group is the generation, and
where the trigger holds the link's reading names a registered promise whose goal is the
target.  For item 4 the case "the secondary has already halted" is immediate.

**2. Facts of the machine's runs.**  They need no logic (`Lantana/ToyMach/Runs.lean`).

- A generation ends only by a cut.  So from a position where era `g` is live, "eventually
  `g < gen`" gives "eventually the power is off"
  (`leadsTo_or_powerOff_of_leadsTo_or_gen_lt`).  This turns "or generation `g` is over" into
  "or the power is off", and gives item 4 (`secHaltsLive_of_secHaltsOrOver`).
- In a live era the queue shrinks only by a pop that emits, and what was sent (emitted, then
  queued) only grows (`live_or_gen_lt_of_isBehavior` and the two facts stated from it,
  `always_lt_length_openBytes_of_queue_ne_nil` and
  `always_le_length_openBytes_add_length_queue`).

Both rest on the steps: no step lowers the generation (`gen_le_of_primStep`,
`gen_le_of_traceStep`), and a step from a live era is the cut or keeps the era live, and then
it appends to the queue and emits nothing, or pops the queue's head and emits it
(`exists_queue_eq_append_of_hartStep`, `primStep_cases_of_live`, `traceStep_cases_of_live`).

**3. Item 5, by induction.**  From `devPopsLive` and the facts: where era `g` is live with
`e` bytes emitted and byte `n ≥ e` sent, eventually more than `e` are emitted or the power
is off (`leadsTo_pop_of_devPopsLive`); while byte `n` is not emitted the queue is not empty,
so the step repeats, by induction on `n - e` with `leadsTo_or_trans`
(`bytesLive_of_devPopsLive`).

**The corollary.**  Where the power eventually stays on, the exception stops, and the plain
forms hold from one position on for every `g` and `n`
(`TrProp.eventually_forall_leadsTo_of_forall_leadsTo_or`, `toy_corollary`).  Item 4 alone is
`eventually_forall_leadsTo_of_secHaltsLive`, and `eventually_plain_of_live` is the step that
both items share.

**Why the goals read "or generation `g` is over".**  §7 gives the reason on the logic's
side.  The price is step 2's first fact, one lemma of the machine.

## 11. The files

The files of `Lantana/ToyMach/`, from the language up to the theorem.  The modules outside
`Lantana/ToyMach/Ranks/` are common: they reach neither the tower nor knowledge
(`scripts/check-foundations.py`).

| file | what it holds | section |
|---|---|---|
| `Lantana/ToyMach/Lang.lean` | the expressions, the state, the steps and their events, the `Crash` instance | §1 |
| `Lantana/ToyMach/Prog.lean` | the order on programs that ranks a hart's and the device's fuel | §1, §6 |
| `Lantana/ToyMach/Step.lean` | the step of each kind of thread as an `iff`; no thread is stuck | §1 |
| `Lantana/ToyMach/Shape.lean` | the shape of the pool | §1 |
| `Lantana/ToyMach/Crash.lean` | the crashed threads; which steps keep the statuses | §1 |
| `Lantana/ToyMach/Fairness.lean` | the declared assumptions, the moves of each step and the counts after it | §2 |
| `Lantana/ToyMach/Spec.lean`, `Lantana/ToyMach/SpecNoStuck.lean`, `Lantana/ToyMach/SpecBytes.lean` | the five items as trace properties | §4 |
| `Lantana/ToyMach/Runs.lean` | facts of the runs that need no logic | §10 |
| `Lantana/ToyMach/BytesLive.lean` | item 5 from the device's promises, on traces | §10 |
| `Lantana/ToyMach/Resources.lean` | the ghost state, the ledger and the state interpretation | §3.1, §6 |
| `Lantana/ToyMach/BaseLemmas.lean` | the weakest preconditions, the base lemmas and the coinduction lemmas | §3.2, §6 |
| `Lantana/ToyMach/Rules.lean` | the rules for single instructions | §3.3 |
| `Lantana/ToyMach/RulesAt.lean` | the rules at exact counts and a bill; the fuel of a lap | §5, §6 |
| `Lantana/ToyMach/Init.lean` | the allocation of the toy's ghost state and the initial state interpretation | §4 |
| `Lantana/ToyMach/EraRegistry.lean` | an era as a group of the crash registry, its labels (`EraLabels`); the power-on | §7 |
| `Lantana/ToyMach/Invariants.lean` | the invariants of the safety items and the global formula | §4.1 |
| `Lantana/ToyMach/EraCut.lean` | the power cut on the registry | §7 |
| `Lantana/ToyMach/Wait.lean` | the secondary's wait for the flag | §5, §8 |
| `Lantana/ToyMach/Harts.lean` | the two harts with their promises | §8 |
| `Lantana/ToyMach/Device.lean` | the device's loop with its standing promise | §9 |
| `Lantana/ToyMach/Programs.lean` | the power thread and the start | §4.2 |
| `Lantana/ToyMach/Safety.lean` | items 2 and 3 from the global formula's reading | §4.1 |
| `Lantana/ToyMach/Liveness.lean` | items 4 and 5 from the global formula's reading, on traces | §10 |
| `Lantana/ToyMach/Ranks/Resources.lean` | the ranks of the ghost state, the ledger and the certificate of an era; `guar_hartHalted` | §3.1 |
| `Lantana/ToyMach/Ranks/EraRegistry.lean` | the ranks of the link, the labels `eraLabels`, `eraSpec_ranked`; the guarantees of the goals at the ranks of their resources | §7 |
| `Lantana/ToyMach/Ranks/Invariants.lean`, `Lantana/ToyMach/Ranks/Harts.lean` | the ranks of the contents and of the formulas; `guar_resvContent`, `guar_toyContent` | §4.1 |
| `Lantana/ToyMach/Ranks/World.lean` | the closed world `ToyGF` and adequacy at it | §4 |
| `Lantana/ToyMach/Ranks/Liveness.lean` | the theorem and its corollary | §4, §10 |
| `Lantana/ToyMach/Ranks/AtWorld.lean` | `ToyGpreS`, `ToyGS`, `EraLabels` at a world | §3.2 |

`Lantana/ToyMach.lean` imports every module, the rank side through
`Lantana/ToyMach/Ranks.lean`.  The tests in `LantanaTest/ToyMach/` have one file for each part,
and `LantanaTest/ToyMach/Budget.lean` tests the same theorem with units (`docs/budget.md`,
§10).

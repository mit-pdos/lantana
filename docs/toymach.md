# ToyMach: a toy machine

ToyMach is a small machine whose threads crash together when the power is cut and are forked
anew when it returns.  It is a probe for a machine logic: it tries Lantana's rules together on a
language that is not HeapLang, with events, crashed threads, fairness assumptions owned by
threads, a state interpretation that holds part of every thread's obligation state, and the
crash registry.  One pair of programs is verified end to end: a theorem with three safety items
and two liveness items in the form "whenever triggered, eventually the goal or the power is off"
(§4).  What it shows is that these parts fit together for this machine and these programs; it
models no real machine.  Everything is in `Lantana/ToyMach/`, with tests in
`LantanaTest/ToyMach/` and the budgeted twin in `Lantana/Budget/ToyMach/` (`docs/budget.md`,
§10).  ToyMach and HeapLang do not import each other.

ToyMach has two parts.  The machine, its program logic (the weakest preconditions, the base
lemmas and the rules) and the readings of the system's formulas on traces are stated at every
base `B` that holds the toy's ghost state and the cells of the model and of the trace layer
(`ToyIn B`, `Model.ModelIn Idx B`, `TraceIn Expr State Event B`), and at every bound `β`,
decoder `d` and call specification `J` of the judgment `glwp` (`docs/program-logic.md`, §2).

The verified system, in `Lantana/ToyMach/System/` behind `Lantana/ToyMach/System.lean`, is
stated at a signature `S : ToyMach.Sig` and a knowledge `G : S.Know` (`Lantana/ToyMach/Sig.lean`).
A signature is the standard core of `Lantana/ProgramLogic/Formula/Standard.lean` at ToyMach, as
HeapLang's is at HeapLang (`docs/interface.md`, §1).  Its base is
`S.Base := Standard.BaseOf Core S.ExtRes`: the toy's core `ToyMach.Core` (the toy's ghost state,
the cells of the model at the toy's fair choices `Idx` and those of the trace layer) beside the
user's first-order resources.  Its level and its theory are `Standard.levelOf` and
`Standard.theoryOf` at the rank `S.rank`, which is at least `ω`.  The words `S.iProp`, `S.Code`,
`S.Know`, `S.fupdAt`, `S.mupdAt` and `S.guarAt` are the level's.  The toy's judgments at a
knowledge, `S.wpHartAt G`, `S.wpHart G`, `S.wpDevAt G`, `S.wpDev G` and `S.wpPower G`, are the
toy's at the bound `S.bound`, the decoder `S.level.dec G` and the calls `S.callsAt G`, so every
rule of the toy applies to them as it is.  `toySig` makes a signature from the user's parts, by
default none.  The system asks of `S` only the cells it uses: the four cells of the eras' crash
registries, and a map of ghost variables of lists of numbers for what was sent, which the toy's
core holds already.  Every content the system stores is a code at the level of the signature
(`docs/interface.md`, §3).  The theorem is at the closed signature `systemSig` (§4).

How to read this document.  §1 and §2 are the machine and its assumptions; §4 is the
theorem, which needs only those.  §3 is the program logic of the machine.  §5 to §9 are the
proofs' ingredients in the order the proofs use them: a wait on a fairness witness, bills and
fuel, the era as a group of the crash registry with the power-on and the cut, the harts'
promises, the device's standing promise.  §10 is how the liveness items follow on traces.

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
The ledger, the records of the bills and of the halted harts and the state interpretation are in
`Lantana/ToyMach/Ledger.lean`.  The toy's ghost state is one algebra, `ToyR`, which a base holds
when `ToyIn B`.  Every mirror, the ledger and the records are propositions of the base, of rank
zero (`docs/program-logic.md`, §2.2), so the state interpretation lives in the base and the
toy's program parameters fit at the least rank (`toyLProgramRank`).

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
in a persistent list indexed by the generation (`eraName g γs`).  The mirrors of an era are
named ghost state of the libraries of `Lantana/Lib/`, whose maps of names are cells of `ToyR`;
the other mirrors are cells of `ToyR` with no name.  The state interpretation
holds the mirrors of the current era only, and only while the power is on (`curMirror`).

The state interpretation `stateInterp σ es tp` is the conjunction of:

- pure facts (`StateOk`): the shape of the pool, every view is an index of the stores, and the
  events so far parse as eras, the last one open exactly when the power is on (`Eras`);
- the mirrors at `σ` and `es` (`stateMirrors`);
- the *ledger* (`ledger`): for every thread of the pool its bill `thCarriers j D`, with half
  of a ghost record of `D` and, for a hart or the device, fuel for the bill, and for a hart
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
thread ids (`billsAuth`), whose entry `billIs j D` is in halves; and the halted harts are a
monotone list of triples of a thread id, a generation and a hart id (`haltedAuth`).  Every
triple of that list holds in the pool (`HaltedIn`).  A halted hart steps to itself and a dead
hart does not move, so every step keeps the records (`HaltedIn.step`).  A hart at `halt` adds
its own (`haltedMirror_record`), and a record is read back against the state interpretation
(`hartHalted_lookup`).

The certificate of an era is the persistent record of its names, `eraName g γs`.  The nodes of
an era's three threads (`thActive j ∗ thKids j K`) must be within the power thread's reach at
the cut.  They are in the era's crash registry, with the promises below them (§7).

### 3.2 The weakest preconditions and the base lemmas

No thread ends, so the weakest preconditions have no postcondition.  The weakest precondition
of a thread at a thread id takes the era's certificate, the counts of some of the assumptions
the thread owns, and the thread's half of the record of its bill; `wpThread` holds it at every
thread id and counts, at the empty bill (`Lantana/ToyMach/BaseLemmas.lean`):

```lean
def wpThreadAt (β : Bound Ordinal.{2}) (d : NoStepIndex.Label Ordinal.{2} B GF U → iProp B GF)
    (J : LCallSpec B GF Expr Val) (γs : EraNames) (g : Nat) (own : Idx → Prop) (i : ThreadId)
    (c : Idx → Nat) (D : OblIds) (e : Expr) (rh : LConf B GF Expr Val → iProp B GF := noHyp)
    (gh : LConf B GF Expr Val → iProp B GF := noHyp) : iProp B GF :=
  iprop(eraName g γs -∗ Fair.countsOn own c -∗ billIs i D -∗ glwp β d J rh gh i ⊤ e Empty.elim)

def wpThread (β : Bound Ordinal.{2}) (d : NoStepIndex.Label Ordinal.{2} B GF U → iProp B GF)
    (J : LCallSpec B GF Expr Val) (γs : EraNames) (g : Nat) (own : ThreadId → Idx → Prop)
    (e : Expr) (rh : LConf B GF Expr Val → iProp B GF := noHyp)
    (gh : LConf B GF Expr Val → iProp B GF := noHyp) : iProp B GF :=
  iprop(∀ i c, wpThreadAt β d J γs g (own i) i c ∅ e rh gh)
```

A hart's and the device's are abbreviations.  A hart holds the counts of the assumptions it owns
but its progress assumption, whose count is in the ledger (§6); the device holds all the counts
of the assumptions it owns.

```lean
abbrev ThOwns (i : ThreadId) : Idx → Prop := fun f => f.owner = i ∧ f ≠ .progress i

abbrev wpHartAt (β : Bound Ordinal.{2}) (d : NoStepIndex.Label Ordinal.{2} B GF U → iProp B GF)
    (J : LCallSpec B GF Expr Val) (γs : EraNames) (g : Nat) (h : HartId) (i : ThreadId)
    (c : Idx → Nat) (D : OblIds) (m : Prog) (rh : LConf B GF Expr Val → iProp B GF := noHyp)
    (gh : LConf B GF Expr Val → iProp B GF := noHyp) : iProp B GF :=
  wpThreadAt β d J γs g (ThOwns i) i c D (.hart g h m) rh gh
```

`wpHart β d J γs g h m` is `wpThread β d J γs g ThOwns (.hart g h m)`, and `wpDevAt` and
`wpDev` are the same for the device, with `fun f => f.owner = i`.  `wpHartAt` is the form at one
thread id, exact counts and a bill `D`, for a proof that waits on a fairness assumption (§5) or
owes obligations (§6).  `wpHart` is uniform in the thread and the counts, at the empty bill, and
it is the form of the instruction rules, which name no count and no bill.  A lemma about every
thread is stated once, on `wpThreadAt` or `wpThread`.  `wpPower β d J i` is the judgment
`glwp β d J rh gh i ⊤ Expr.power Empty.elim` of the power thread.

At a signature the system writes these at a knowledge (`Lantana/ToyMach/Sig.lean`):

```lean
abbrev wpHartAt (G : S.Know) (γs : EraNames) (g : Nat) (h : HartId) (i : ThreadId)
    (c : Idx → Nat) (D : OblIds) (m : Prog) (rh : LConf S.Base S.GF Expr Val → S.iProp := noHyp)
    (gh : LConf S.Base S.GF Expr Val → S.iProp := noHyp) : S.iProp :=
  ToyMach.wpHartAt S.bound (S.level.dec G) (S.callsAt G) γs g h i c D m rh gh
```

The coinduction hypotheses.  Each weakest precondition ends with two hypotheses
`rh gh : LConf B GF Expr Val → iProp B GF`, families of propositions on the configurations of
the judgment, which default to the empty hypothesis `noHyp`.  `rh` may be used at once, `gh`
only after a step, and at `noHyp` the judgment is the plain one (`docs/program-logic.md`, §2).
Every base lemma and rule below concludes at `rh gh` and asks for the weakest precondition after
the step at `gh gh`.  `wpThreadAt_hyp_mono` and `wpThread_hyp_mono` change the hypotheses.

Loops by coinduction.  A loop is proved by coinduction on a family of weakest
preconditions, the states `x` that satisfy `I x` (each proved by the tactic `lwp_cofix`,
`Lantana/ProofMode/Cofix.lean`):

```lean
theorem wpHart_coind {A : Type _} {I : A → iProp B GF} {γs : EraNames} {g : Nat} {h : HartId}
    {m : A → Prog} :
    □ (∀ gh' : LConf B GF Expr Val → iProp B GF, ⌜∀ a, gh a ⊢ gh' a⌝ -∗
        □ (∀ x, I x -∗ wpHart β d J γs g h (m x) gh' gh') -∗
        ∀ x, I x -∗ wpHart β d J γs g h (m x) rh gh') ⊢
      ∀ x, I x -∗ wpHart β d J γs g h (m x) rh gh
```

The body proves the family at `rh gh'` with the family at `gh' gh'` as a hypothesis, so it may
use the family only after a step.  `∀ a, gh a ⊢ gh' a` lets it raise the hypotheses of what it
holds to `gh'`.  `wpDev_coind` is the same for the device, and both are `wpThread_coind`;
`wpHartAt_coind` and `wpDevAt_coind` are at one thread, with counts `c x` and a bill `D x` that
vary along the family, and both are `wpThreadAt_coind`; `wpPower_coind` is the power thread's.
A dead thread (`wpHartAt_of_eraOver`), a blocked store's retry (`wpHart_store`), the primary's
store (§8), the device's rounds (§9) and the power thread (§4.2) are proved by coinduction.

| base lemma | what it says | lifting lemma |
|---|---|---|
| `wpHart_of_eraOver`, `wpDev_of_eraOver` | once its era is over a thread loops for ever at no cost: `eraOver g` proves any weakest precondition of era `g` | coinduction (`lwp_cofix`) over `glwp_ledger_step_mupd` |
| `wpHart_lift`, `wpDev_lift` | the caller is handed the era's mirrors (the device also the events and the era's bytes, with the fact that the events parse to its live era); for every step, it gives back the mirrors after the step and the weakest precondition of the rest | `glwp_lift_step_or_crashed_fupd_mupd_owned`, through `glwp_ledger_step_mupd` |
| `wpPower_cut_era` (§7) | the caller is handed the events; after the step it returns them with `powerOff` and gets the power variable at the next generation, off, and `eraOver g`; the era's promises are discharged and its threads' nodes handed in through the registry | `glwp_lift_step_nodes_si_late_owned` |
| `wpPower_on_era` (§7) | the caller is handed the events and returns them with `powerOn` at the empty mask; it then receives the new era's certificate, the other halves of its mirrors, its registry and each forked thread's promise, and owes the weakest preconditions of the three forked threads and its own under a model update that restores the mask | `glwp_lift_step_nodes_si_late_owned` |

Inside, the lemma for a live thread decides whether the thread is still live.  If not, it
steps for free and drops the caller's premise.  If so, it takes the thread's bill out of the
ledger, for a hart refreshes the fairness part of its entry with a base model update in front
of the step (§6), hands in the thread's counts, steps, and puts the bill back.  The power-on
allocates the era's names and mirrors, gives the ledger the forked threads' bills, and takes
their counts out of it; a forked hart's entry keeps the count of its progress assumption.

The forms with the moves of the step, `wpHartAt_lift_moves` and `wpDevAt_lift_moves`, are
stated at exact counts and a bill.  The caller also names obligation witnesses and fairness
witnesses for the step, and pays the step where the ledger does not (§6).  It gets the
witnesses' credits, the outcomes of the step's move `mv`, and the counts after the step,
`fun f => c f + (mv f).grants`, and owes the weakest precondition at those counts.  A hart's
caller names no fairness witness at a step that keeps the program: the credit of a blocked store
goes to the ledger's witness.

The base lemmas stand on one lemma for a step that forks nothing and keeps the crash statuses,
over the toy's state interpretation: `glwp_ledger_step_mupd`, with a base model update in front
of the step, and its corollary `glwp_ledger_step`.  `wpHart_lift_moves` and `wpDev_lift_moves`
are the forms with the moves at the empty bill.  The power thread's lemmas share two facts from
`Lantana/ToyMach/BaseLemmas.lean`: the power thread owns no assumption that is enabled
(`power_not_enabled`), and the pieces of the threads that a step forks (`forks_split`).

The power-on ends in a model update because the proof allocates temporal formulas for the new
era (its registry, the reservation's formula) and keeps them in the global formula, which it
opened before the step (`docs/program-logic.md`, §3, on `glwp_lift_step_nodes_si_late`).

### 3.3 The rules for single instructions

One rule per instruction (`Lantana/ToyMach/Rules.lean`), each derived from the rule at exact
counts at the empty bill (§5) or from a base lemma.  None names a bill, a piece of a thread's
node or a count.  The rules are stated at every bound, decoder and call specification, as the
weakest preconditions are.

A rule comes in two forms.  The owned form takes the half of the mirror that the step changes
and a continuation:

```lean
theorem wpHart_send {b : Nat} {k : Prog} {q : List Nat} :
    queueVar γs q ⊢ (queueVar γs (q ++ [b]) -∗ wpHart β d J γs g h k gh gh) -∗
      wpHart β d J γs g h (.send b k) rh gh
```

The machine has no values, so there is no atomicity rule to open an invariant around the
judgment.  The `_acc` form does it instead: the caller supplies the half under a masked update
that may open invariants, and gives the continuation under the update that closes them.

```lean
theorem wpHart_send_acc {b : Nat} {k : Prog} :
    fupd β d ⊤ ∅ iprop(∃ q, queueVar γs q ∗
      (queueVar γs (q ++ [b]) -∗ fupd β d ∅ ⊤ (wpHart β d J γs g h k gh gh)))
      ⊢ wpHart β d J γs g h (.send b k) rh gh
```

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
(`toy_theorem`, `Lantana/ToyMach/System/Liveness.lean`; `toy_theorem_of_strongFair` asks for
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
are in `Lantana/ToyMach/Spec.lean`, over the language and the trace definitions only.

The corollary (`toy_corollary`): on a run where the power eventually stays on, there is a
position from which items 4 and 5 hold in the plain form, without "or the power is off".

The five items come from one application of adequacy (`toy_adequacy`,
`Lantana/ToyMach/System/World.lean`) to one proof of the four threads (`toy_start`,
`Lantana/ToyMach/System/Programs.lean`); `toy_theorem_of_start` states the theorem at any
signature from any start, and `toy_theorem` is it at the closed signature `systemSig` and at
`toy_start`.  Adequacy holds at every signature `S`.  Its premise asks for the start
`toyStart S.known T` from the halves of the power mirror and of the events: a model update to a
resource `P` that guarantees the trace property `T` at some level, and, from `P`, a model update
to the power thread's weakest precondition.

```lean
def toyStart {S : Sig} (G : S.Know) (T : TrProp (EventCfg Expr State Event)) : S.iProp :=
  S.mupdAt G ⊤ ⊤ iprop(∃ (s : Ordinal.{0}) (P : S.iProp), S.guarAt G s P T ∗ P ∗
    (P -∗ S.mupdAt G ⊤ ⊤ (S.wpPower G 0)))

theorem toy_adequacy (S : Sig) (T : TrProp (EventCfg Expr State Event))
    (τ : Trace (EventCfg Expr State Event)) (hbeh : isBehavior τ) (hfair : fairScheduling τ)
    (hhold : Fairness.Assumptions.hold (Idx := Idx) (τ.map EventCfg.cfg)) (hpos : τ.pos = 0)
    (hinit : (τ.seq 0).cfg = (initPool, initState))
    (hwp : ⊢@{S.iProp} powerVar 0 false -∗ eventsVar [] -∗ toyStart S.known T) :
    T τ ∧ noStuck τ
```

`toy_adequacy` is the adequacy theorem of the signature's theory,
`Theory.plwp_adequacy_temporal_notStuck` (`docs/adequacy.md`, §5.1), at the toy's program
parameters.  `toy_adequacy_of_strongFair` asks for strong fairness of the three families in
place of `hhold`.  The proof of the threads gives one formula, `toyAlways`, that guarantees
`□ₜ toySpec`, and each item follows from the reading of `□ₜ toySpec` on traces (§4.1, §10).

The toy's ghost state is in the base, so it is not allocated (`Lantana/ToyMach/Init.lean`).  Its
initial element `toyInit`, beside those of the model and of the trace layer, is the initial
resource of the run.  Its ownership gives both halves of the power mirror and of the events and
the authorities behind the generation, the eras' names and the records (`ownBaseIn_toyInit`).
`stateInterp_init` makes the state interpretation of the initial configuration from these, the
power thread's empty bill and the counts of all assumptions.  The events of `EraBytes` parse as
the eras of the state interpretation (`eras_of_eraBytes`, in `Lantana/ToyMach/Resources.lean`).

The closed signature is `systemSig`, the standard signature `toySig (ExtRes := SystemR)`.  Its
first-order resources `SystemR` are the four cells of the eras' crash registries: the record of
the members, the children's records, the promises' records and the log of the registered
promises.  `toy_start` is stated at any signature that has these cells and at any knowledge, and
the theorem applies it at `systemSig` and at what that signature knows.

### 4.1 The invariants

The proofs keep the other halves of the mirrors as follows
(`Lantana/ToyMach/System/Invariants.lean`, `Lantana/ToyMach/System/Harts.lean`).

| half | where | why there |
|---|---|---|
| the events so far | a global "always" formula `toyAlways`, with the fact `EraBytes es g o` | the property speaks of every era, so its resource must outlive the eras |
| the queue, a quarter of the era's emitted bytes, what the primary has sent | one invariant per era, `sendInv g γs γ`: the emitted bytes followed by the queue are what was sent, a prefix of `1, 2` | the primary's sends and the device's pops both change it |
| the other quarter of the era's emitted bytes | the link of the era's registry (§9) | the link says which promise of the device is registered |
| the other half of what the primary has sent | the primary | it must know what it sent to send the next byte |
| the stores | one invariant per era, `storeInv` (§8), with a quarter held by the primary | the secondary learns from it that the flag is stored |
| the reservation | one "always" formula per era, `resvAlways g γs`, with "not the primary's" | the secondary's reserve and release change it |
| the power variable | the power thread | |

Each formula is over a code at the level of the signature, written `code(…)`
(`docs/interface.md`, §3).  `sendInv g γs γ` is the invariant of the code `sendContent γs γ`, and
`storeInv` is the invariant of `storeContent` with the layer of the primary's promise.  The
temporal formulas have a level of their own (`docs/interface.md`, §7): a formula of the level `s`
guarantees at the levels above `s` what its content guarantees at `s`.  The contents made of
ghost state, `sendContent`, `resvContent` and `storeContent`, guarantee their readings at every
level.  `resvAlways` is an always of the level 0, and an era's registry is an always of the level
1, above its group, whose promises are at 0 (§7).  `toyContent` holds both, so it guarantees
`toySpec` at the level 2 (`guar_toyContent`), and `toyAlways` is an always of the level 2
(`Lantana/ToyMach/System/Invariants.lean`):

```lean
def resvAlways (g : Nat) (γs : EraNames) : S.iProp :=
  S.level.alwaysIAs 0 (resvN.@g) (resvContent g γs) (resvSpec g)

def toyAlways : S.iProp := S.level.alwaysIAs 2 eventsN toyContent toySpec
```

Each formula is persistent and has a code, so a content may hold it (`resvAlways_hasCode`,
`toyAlways_hasCode`).  A proof opens a formula with `iinv`, takes the content apart with
`icases`, and closes it by a lemma (`sendContent_join`, `resvContent_join`, `toyContent_off`,
`toyContent_on`, `storeContent_before`, `storeContent_after`).

The reservation's fact is read from the content and the state interpretation:

```lean
theorem resvContent_fact (g : Nat) (γs : EraNames) (σ : State) (es : List Event)
    (tp : ThreadPool Expr) :
    stateInterp σ es tp ∗ (resvContent g γs).pred G ⊢@{S.iProp}
      ⌜σ.Live g → σ.m.resv ≠ some .primary⌝
```

Its guarantee, at every level, is the rule for a state fact (`guar_resvContent`, by
`guarAt_state`; `docs/adequacy.md`, §2.1).

The reservation's formula and the registry are per era, so that a thread opens those of its
era without knowing whether its era is still the current one.  They sit in the global formula
while the era is open (`toyContent`), and the global guarantee, at the level 2, reads their
records (`guar_toyContent`).  The reading is a trace property of
`Lantana/ToyMach/Readings.lean`:

```lean
def toySpec : TrProp (EventCfg Expr State Event) :=
  TrProp.stateEvents (fun _ es _ => EventsWellFormed es) ∧ₜ
    (powerOff ∨ₜ
      ∃ₜ g : Nat, TrProp.state (fun σ _ => σ.gen = g) ∧ₜ □ₜ resvSpec g ∧ₜ
        □ₜ (eraReadings g).spec)
```

At every position the events so far are well formed, and the power is off or, at the current
generation `g`, the reservation's fact of era `g` and the reading of era `g`'s group hold from
here on.  `toySpec` is a property of traces (`TrProp`), with no resource: it mentions the era's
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
| the primary | `primary_spec` (§8) | the era's registry, `storeInv`, `sendInv g γs γ`, its half of what it sent, its quarter of the stores, its promise `flagStored` | the sends through `sendInv`; the store, which the ledger pays, by coinduction over blocked attempts (`primary_store`); the discharge after the store |
| the secondary | `secondary_spec` (§8) | the era's registry, `storeInv`, `resvAlways g γs`, its promise `secHalts` | the wait on the primary's promise, then on visibility; the discharge at the halt |
| the device | `dev_spec_era` (§9) | the era's registry, `sendInv g γs γ`, `toyAlways`, its promise `devPops 0` | the loop for any round (`dev_loop_of_round`, a coinduction over rounds) at the round `dev_round`; the promise discharged and made anew at every pop |
| the power thread | `power_spec` | `toyAlways`, `powerVar g false` | `power_spec_of_threads` at the three lemmas above: coinduction over power-on and cut (`wpPower_coind`), `wpPower_on_era`, `wpPower_cut_era` (§7) |

The loops of the device and of the power thread are proved for any round and for any
specifications of the three threads at any reserves (`dev_loop_of_round`;
`power_spec_of_threads`, from `PrimarySpec`, `SecondarySpec` and `DeviceSpec`), so that the
proofs with units instantiate them (`docs/budget.md`, §10).

The power-on opens the global formula before the step.  After it, at the empty mask, the
power thread has the era's registry with the three promises made (§7).  In the model update
after the step it allocates the era's ghost variable for what was sent (`sentVar_alloc`),
`sendInv` from its quarter of the emitted bytes, `storeInv` from the stores' half and the
primary's records (`storeInv_alloc`), and the reservation's formula (`Level.alwaysIAs_alloc`).
It closes the global formula in the open case with the reservation's formula and the registry,
and gives the three forked threads their resources.  At the cut it takes the events out of the
global formula at the mask `⊤ \ ↑eventsN`, which keeps the registry's namespace, and closes it
in the closed case.

The start (`toy_start`) is the premise of `toy_adequacy` for `T := □ₜ toySpec` (§4), and it is
`toy_start_of_power` at `power_spec`.  It allocates the global formula in the model update that
adequacy offers, and gives it as the resource, with its level, and the power thread's weakest
precondition:

```lean
theorem toy_start : ⊢ powerVar 0 false -∗ eventsVar [] -∗ toyStart G (□ₜ toySpec)
```

The resource is `toyAlways`, an always of the level 2, which guarantees `□ₜ toySpec` at the
level 3 (`Level.guar_alwaysIAs`).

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
bill (§6).  A witness is allocated at the count the thread holds (`wpThreadAt_wit_alloc`, with
the forms `wpHartAt_wit_alloc` and `wpDevAt_wit_alloc`), but for a hart's progress assumption,
whose count is in the ledger.  An update may precede the weakest precondition
(`wpThreadAt_fupd`, `wpThreadAt_mupd`), and a proof may use the era's certificate
(`wpThreadAt_eraName`).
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
`StoreMoves.counts_eq_addGrant_of_not_blocked`, `TopMoves.counts_eq_addGrant_of_pop`,
`counts_eq_of_grantsOnly_false`; `Lantana/ToyMach/Fairness.lean`).

The wait (`Lantana/ToyMach/System/Wait.lean`).  With the stores of the era frozen at `[0, 1]` in
an invariant and the reservation in the era's formula, the secondary's loop is proved with a
witness of `visible i 1`:

```lean
theorem spin_wait (N : Namespace) (α : Fuel) (F : OblMap (Layer × Measure)) {kw : FairWitId}
    {e : Nat} (he : c (.visible i 1) = e) :
    (code(storesHalf γs [0, 1]) : S.Code).handle ↑N ⊢ resvAlways g γs -∗
      Fair.wit kw (.visible i 1) e -∗ Fair.fuels kw α F -∗
      S.wpHartAt G γs g .secondary i c ∅ (code .spin) rh gh
```

The proof is an induction on the witness's budget `α`, not a coinduction (`spin_wait_inv`, which
takes any code whose meaning bounds every snapshot of the stores by `[0, 1]`).  A stale load
returns the credit, which lowers the budget (`Fair.fuels_decr`); a fresh load reads 1 and the
program leaves its loop and halts.  `spin_wait_alloc` allocates the witness at the thread's
count, with an empty package.  §6 gives the form for a thread that owes an obligation.

## 6. A thread's bill and its fuel

A step of a live thread pays one unit of fuel for each obligation of its bill
(`docs/program-logic.md`, §3).  A toy thread's bill is in the ledger, so the base layer decides
where the fuel comes from.

The record of the bill.  A thread must know its bill to pay for it.  The ledger and the
thread each hold half of a ghost record of the bill, `billIs j D`, where `D` is the set of the
bill's obligations.  The record has no layers: fuel is stated with `Obl.fuels D μ`, one
`Obl.fuel k ℓ μ` for each obligation of `D` at some layer.

The entry.  The ledger's entry of thread `j` at the bill `D` (`ledgerEntry`) depends on
what `j` runs:

| thread | entry |
|---|---|
| a hart at the program `m` | `thCarriers j D`, `Obl.fuels D (hartUnit * ⟪Prog.wellFounded_below, m⟫)`: fuel at the rank of `m` in the order `Prog.Below`, where `m'` is below `m` when it is what is left of `m` after one instruction that moves on, scaled by `hartUnit`; and the fairness part `hartFair j D` |
| the device at the program `m` | `thCarriers j D` and `Obl.fuels D ⟪DevProg.wellFounded_below, m⟫`: fuel at the rank of `m` in the order `DevProg.Below`, where the pop arm is below the loop head |
| the power thread | `thCarriers j ∅` and both halves of its record: it owes nothing, and nobody else can hold a record of its bill |

Who pays a step.

| step | payment |
|---|---|
| a hart's instruction that moves on (the next program is below) | the entry: the rank drops, which yields a `hartUnit` of each obligation, one unit to pay the step and the fuel of the next package (`fuels_hartUnit_mul_of_below`) |
| a hart's blocked store (the program stays) | the entry's reserve; the step is a refused attempt of `progress j`, so the ledger's witness gets a credit, and its package refills the reserve (`hartPackage_refill`) |
| a hart's jump or halt | the caller gives a large unit of each obligation, `Obl.fuels D hartLarge`: a `hartUnit` pays the step and the fuel of the next package, and the rest sets the entry to the rank of the next program (`fuels_hartUnit_mul_of_hartLarge`) |
| the device's step from its loop head to its pop arm (the pop arm is below) | the entry: the rank drops (`Obl.fuels_embed`) |
| the device's idle step at its loop head, and its pop | the caller gives a large unit of each obligation, `Obl.fuels D ℵ`: one unit pays the step and the rest sets the entry to the rank of the next program (`Obl.fuels_large`) |
| a step of a dead thread, of the power thread, of a thread with an empty bill | nothing |

The large unit of a hart has a name, so that the rules do not depend on its measure.  It is
the rank of any program, scaled by `hartUnit`, and a `hartUnit`.

```lean
abbrev hartUnit : Measure := 1 + 1 * ▽
abbrev hartLarge : Measure := hartUnit * ℵ + hartUnit
```

The fairness part of a hart's entry.  A blocked store keeps the program, so the rank pays
nothing for it.  It is an attempt of `progress j` that the machine refuses, so a fairness
witness of `progress j` at its count gets a credit for it.  The entry holds that witness, with
the count it needs (`Lantana/ToyMach/Ledger.lean`):

```lean
def hartFair (j : ThreadId) (D : OblIds) : iProp B GF :=
  iprop(∃ n : Nat, Fair.count (.progress j) n ∗ Obl.fuels D 1 ∗
    (hartWit j n D ∨ Obl.fuels D (1 * ▽)))
```

The count `n` of `progress j`, a reserve of one unit of each obligation, which pays a blocked
store before its credit arrives, and either a witness of `progress j` at `n` whose package
releases one unit of each obligation per credit (`hartWit`) or the fuel of the next package.  A
store that is not blocked grants `progress j`: the count goes up, the witness is left behind,
and the step lands below, so the rank frees the fuel of the next package.  In front of each step
the base lemma refreshes the part with a base model update (`hartFair_refresh`): it allocates a
witness at the count and fills its package with that fuel.  An obligation that joins the bill
gives its `hartLarge`, of which a `hartUnit` joins the fairness part (`hartFair_insert`).

The caller pays every instruction.  The code has a jump after each instruction (§1), and a
jump does not land below.  So the entry pays the step of the instruction itself, and the caller
pays one large unit of each obligation at the boundary in front of it.  A proof at a bill
therefore counts the instructions that it runs.  The budgeted twin proves the harts and the
device again with units, where no specification of a thread names a measure
(`docs/budget.md`, §10; `Lantana/Budget/ToyMach/`).

So the rules for instructions that move on ask no fuel and do not mention it, among them the
load, whose continuation depends on the value read, and the store, which the ledger pays
whether it moves on or is blocked (`wpHartAt_store_acc`).  `wpHartAt_jump` and the device's
rules `wpDevAt_top_wit_acc`, `wpDevAt_pop_acc` and `wpDevAt_pop_acc_mupd` take the large units
as a premise.  The loop head's step to the pop arm lands below, so the ledger pays it and its
continuation gets the large units back.
`wpHartAt_halt` holds at the empty bill only: a hart discharges what it owes before it halts.
A dead thread's bill is emptied (`wpHartAt_of_eraOver` holds at any bill).

The payment is a premise of the rule outside its accessor, taken from the fuel that the proof
holds.  The base lemma asks for it once the step is known (`wpHartAt_lift_moves`,
`wpDevAt_lift_moves`).

The fuel of a lap.  A *lap* is one pass of a loop, and its fuel is one large unit of each
obligation for each of its instructions (`Lantana/ToyMach/RulesAt.lean`).

```lean
def lapFuels (D : OblIds) : Nat → iProp B GF
  | 0 => iprop(emp)
  | n + 1 => iprop(Obl.fuels D hartLarge ∗ lapFuels D n)

def lapMeasure : Nat → Measure
  | 0 => 0
  | n + 1 => lapMeasure n + hartLarge

def lapPackage (D : OblIds) (ℓ : Layer) (n : Nat) : OblMap (Layer × Measure) :=
  FiniteMap.ofSet (ℓ, lapMeasure n) D
```

`lapFuels D n` is what a proof holds for `n` instructions, and `lapMeasure n` is its measure.
`lapPackage D ℓ n` is the package of a witness that pays a lap of `n` instructions at each
credit.

| rule | what it says |
|---|---|
| `lapFuels_of_set`, `lapFuels_singleton` | fuel of the measure `lapMeasure n` is `lapFuels D n` |
| `lapPackage_fill`, `lapPackage_fair_fill` | fuel of the measure `lapMeasure n * ▽` fills the package of an obligation witness at a lower layer, or of a fairness witness |
| `lapPackage_refill`, `lapPackage_fair_refill` | a credit of the witness pays out `lapFuels D n` and lowers the witness's budget |

The reserve.  A boundary is paid before the credit of its instruction arrives.  A proof
therefore holds a reserve, and a witness refills it at each credit.  The wait of a secondary
that owes one obligation `k`:

```lean
theorem spin_wait_obl (N : Namespace) (α : Fuel) {kw : FairWitId} {e : Nat} {k : OblId}
    {ℓ : Layer} (he : c (.visible i 1) = e) :
    (code(storesHalf γs [0, 1]) : S.Code).handle ↑N ⊢ resvAlways g γs -∗
      Fair.wit kw (.visible i 1) e -∗ Fair.fuels kw α (lapPackage {k} ℓ 3) -∗
      Obl.fuels {k} hartLarge -∗
      (∀ c', S.wpHartAt G γs g .secondary i c' {k} (.jump .spinExit) gh gh) -∗
      S.wpHartAt G γs g .secondary i c {k} (code .spin) rh gh
```

A lap of the secondary has three instructions: the reserve, the load and the release.  The wait
holds the large unit of the boundary in front of its load.  A stale load's credit pays the three
boundaries of the next lap: the two after the load and the one in front of the next load.

The wait ends at the exit of the loop, `.jump .spinExit`, and not at the halt.  The caller pays
the two boundaries from the exit to the halt (`spin_exit`).

Changing a bill.  The ledger's operations are model updates for whoever holds the
thread's half of the record, at any mask:

```lean
theorem billIs_insert_new {j : ThreadId} {D K : OblIds} {E : NSet Name} (ℓ : Layer)
    (μ : Measure) :
    billIs j D ⊢ thKids j K -∗ mupd β d E E iprop(∃ k, ⌜k ∉ K⌝ ∗ billIs j (D.insert k) ∗
      thKids j (K.insert k) ∗ oblKids k ∅ ∗ Obl.assigned k 1 ∗ Wit.layer k ℓ ∗
      Obl.fuel k ℓ μ)

theorem billIs_erase_discharged {j : ThreadId} {D : OblIds} {k : OblId} {E : NSet Name} :
    billIs j D ⊢ Obl.discharged k -∗ mupd β d E E (billIs j (D.erase k))

theorem wpThreadAt_bill {γs : EraNames} {g : Nat} {own : Idx → Prop} {i : ThreadId}
    {c : Idx → Nat} {D : OblIds} {e : Expr} :
    (billIs i D -∗ mupd β d ⊤ ⊤ iprop(∃ D', billIs i D' ∗
      wpThreadAt β d J γs g own i c D' e rh gh)) ⊢
      wpThreadAt β d J γs g own i c D e rh gh
```

`billIs_insert_new` makes an obligation under thread `j`: it joins the bill, the entry receives its
fuel, and the caller gets a reserve `μ` of its choice.  A model update has custody of the state
interpretation, at a state and a pool it does not know (`mupd_of_stateInterp`).  The record
shows that `j` is a thread of the pool and is not the power thread (`ledger_lookup`), and the
entry is put back by cases on what `j` runs; for a hart or the device, the large unit gives the
rank of any program.  So a thread can make an obligation under another thread's bill.  The
power thread does so for the threads it forks, in the model update after its step.  A thread
changes its own bill in front of its weakest precondition with `wpThreadAt_bill`.

## 7. An era as a group of the crash registry

Each era is a group of the crash registry (`docs/crash-registry.md`): its three threads are
the members and the power thread is the killer (`Lantana/ToyMach/System/EraRegistry.lean`,
`Lantana/ToyMach/System/EraCut.lean`).  The group is `eraSpec g`.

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
ghost state (`Lantana/ToyMach/Readings.lean`), and `eraSpec g` is built on them.

The group's promises are at the level 0:

```lean
def eraSpec (g : Nat) : CrashRegistry.Spec S.level Promise 0 where
```

Its link, `code(secLink g tags ∗ devLink g tags)`, and its dead state, `code(eraOver g)`, are the
native codes of propositions of the base (`docs/crash-registry.md`, §1), which guarantee their
readings at every level (`guar_eraLink`, `guar_eraOver_dead`).  The registry of era `g` is an
always of the level 1 and guarantees `□ₜ (eraReadings g).spec` at every level above 1
(`guar_eraRegistry`), so the global formula's content can hold it (§4.1).

Why the goals say "generation `g` is over" and not "the power is off".  A member
discharges its promise with a resource that outlives the era: the primary with the era's
names and a snapshot of its stores (`guar_storesSnap_flagStored`), the secondary with the
record that it has halted (`guar_hartHalted_secHalts`), the device with a snapshot of the
emitted bytes or with the queue's mirror at `[]` (§9).  Each resource is a proposition of the
base, and its guarantee holds at every level.

A guarantee must hold at every state where its resource is owned.  A persistent resource is
still owned in later eras, with the power on, and there "a fact of the live era `g`, or the
power is off" is false.  "Or generation `g` is over" holds there.  The cut discharges with the
same persistent fact (`guar_eraOver_goal`).

What a thread holds of its promise is `eraPromise γr g j k t μ`: the registry's records of the
promise and of the children of the thread and of the promise, the persistent part of the
promise, its layer, and a reserve of fuel `μ`.

The power-on (`wpPower_on_era`).  The step forks the era's three threads (§3.2), and in
the model update after the step the lemma starts the era's registry (`eraRegistry_start`):
`CrashRegistry.alloc` with the nodes of the three forked threads, which are at the thread ids
`3 * g + 1`, `3 * g + 2` and `3 * g + 3` by the pool's shape; a promise under each thread
(`flagStored`, `secHalts`, `devPops 0`), made by `CrashRegistry.promise_create_true`, whose
left side is `True`, around `billIs_insert_new` on the thread's bill (`eraPromise_create`, §6);
`CrashRegistry.register`, whose link holds because `secHalts` and `devPops 0` are registered
and no byte is emitted yet.  The link takes a quarter of the mirror of the era's emitted
bytes; the caller gets the other quarter in place of the half.  The caller also receives the
registry's persistent record, the outer half of the record of its members and each thread's
`eraPromise`, with reserves `μ₁`, `μ₂`, `μ₃` of its choice, and owes the forked threads'
weakest preconditions at their thread ids and bills `{k₁}`, `{k₂}`, `{k₃}`, at the default
hypotheses `noHyp`, and its own at `gh gh`.

The promises are made by the power thread at the power-on, not by each hart at its first
step.  The link says that `secHalts` is registered while the secondary has not halted, and it
must hold from the moment the registry is registered.

The cut (`wpPower_cut_era`).

```lean
theorem wpPower_cut_era (i : ThreadId) (g : Nat) (γr : CrashRegistry.Names) (E : NSet Name)
    (hE : ↑(eraSpec S g).N ⊆ E) :
    CrashRegistry.registry (eraSpec S g) γr ⊢
      CrashRegistry.members γr [3 * g + 1, 3 * g + 2, 3 * g + 3] -∗ powerVar g true -∗
      (∀ es, ⌜Eras es g true⌝ -∗ eventsVar es -∗ S.fupdAt G ⊤ E (S.fupdAt G E ⊤
        iprop(eventsVar (es ++ [.powerOff]) ∗
          (powerVar (g + 1) false -∗ eraOver g -∗ S.wpPower G i gh gh)))) -∗
      S.wpPower G i rh gh
```

What the power thread does, in order:

1. Before the step it reads the state interpretation: its half of the power mirror shows that
   the generation is `g` and the power is on.
2. The caller's update runs, from `⊤` to a mask `E` that still contains the registry's
   namespace.  It hands the events' mirror, for instance out of the global formula.
3. `CrashRegistry.crash_open` opens the era's registry and takes what the crash needs: the three threads'
   nodes, the registry's half of each promise's assignment with the promise's children, and
   the persistent parts of the promises.  The mask goes down to empty.  The registry cannot be
   dead already: that would say the generation is past `g`.
4. The step: the power goes off and the generation becomes `g + 1`.
5. After the step, `CrashRegistry.crash_close_si` on the whole tail.  The generation's lower bound
   advances, which gives the persistent `eraOver g`.  The registry is closed with it as the
   dead state.  The caller's closing runs and returns the events with `powerOff`, from which
   the state interpretation is rebuilt.  One model update discharges the era's promises with
   `eraOver g`, which guarantees every goal at every level (`guar_eraOver_goal`).  The
   three threads' emptied nodes are handed in as the nodes of the threads the cut crashes.
6. The caller receives `powerVar (g + 1) false` and `eraOver g`, and owes the power thread's
   next weakest precondition.

The left sides of the promises are `True`, so nothing is lost when the crash drops them.

The registry's namespace `eraRegN.@g` is disjoint from those of the toy's invariants
(`eraRegN_subset_diff_eventsN`, `…_sendN`, `…_resvN`), so the caller may take the events'
mirror out of the global formula at the mask `⊤ \ ↑eventsN`.

## 8. The two harts with their promises

Each hart starts with a bill of one obligation, its promise, and is proved at that bill
(`Lantana/ToyMach/System/Harts.lean`): it pays its steps, discharges the promise, and halts at
the empty bill.

```lean
theorem primary_spec (g : Nat) (γs : EraNames) (γ : GName) (γr : CrashRegistry.Names)
    (k : OblId) :
    CrashRegistry.registry (eraSpec S g) γr ⊢ storeInv g γs γr k -∗ sendInv g γs γ -∗
      sentVar γ [] -∗ storesQuarter γs [0] -∗ primaryPromise γr g k primaryReserve -∗
      S.wpHartAt G γs g .primary (3 * g + 1) (fun _ => 0) {k} primaryProg rh gh

theorem secondary_spec (g : Nat) (γs : EraNames) (γr : CrashRegistry.Names) (k₁ k₂ : OblId) :
    CrashRegistry.registry (eraSpec S g) γr ⊢ storeInv g γs γr k₁ -∗
      resvAlways g γs -∗ eraPromise γr g (3 * g + 2) k₂ .secHalts secondaryReserve -∗
      S.wpHartAt G γs g .secondary (3 * g + 2) (fun _ => 0) {k₂} secondaryProg rh gh
```

The invariant the two share.  The secondary must learn that the flag is stored once the
primary's promise is discharged.  `storeInv g γs γr k₁` is the invariant of a code with two
states, with the layer of the promise `k₁`.  Before the store it holds a quarter of the stores'
authority at `[0]` and the primary's record
`CrashRegistry.own γr k₁ .flagStored (.thread (3 * g + 1))` of its promise.  After the store it
holds the stores' half frozen at `[0, 1]`.  The primary holds the other quarter, and takes its record out at its
store.  Each state is ruled out by a resource of the other side: the primary's quarter at
`[0]` disagrees with the half at `[0, 1]`; a snapshot of the stores at `[0, 1]` disagrees
with the quarter at `[0]`; and a recorded promise is not discharged
(`CrashRegistry.own_discharged_false`), so `Obl.discharged k₁` rules out the first state
(`storesSnap_of_discharged`).

The primary (`send 1; send 2; store 1; halt`).  Each of the three instructions starts at a
boundary, which the reserve pays; the ledger pays the instruction itself.  The store may be
blocked by the secondary's reservation.  The ledger pays a blocked store too, and the store
names no fuel and no witness: a blocked store puts the stores and the promise's record back in
the invariant on the flag and is the same goal again, by coinduction (`primary_store`, on
`wpHartAt_coind`).  After the store the primary discharges `flagStored` with the era's names and
the snapshot of the stores.  Its last jump and its halt are at the empty bill, and cost
nothing.

The secondary (`reserve; load v; release` in a loop, until `v = 1`), in three phases:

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

A discharge in front of an instruction is packaged once for both harts:

```lean
theorem wpHartAt_discharge {γs : EraNames} {g : Nat} {h : HartId} {i : ThreadId}
    {c : Idx → Nat} {γr : CrashRegistry.Names} {k : OblId} {t : Promise} {R : S.iProp}
    {m : Prog} (hR : ⊢ S.guarAt G 0 R ((eraSpec S g).goal t))
    (hlink : ∀ tags : OblMap Promise, get? tags k = some t →
      R ⊢ ((eraSpec S g).link tags).pred G -∗ ((eraSpec S g).link (delete tags k)).pred G) :
    CrashRegistry.registry (eraSpec S g) γr ⊢ R -∗
      CrashRegistry.kids γr (.thread i) {k} -∗ CrashRegistry.own γr k t (.thread i) -∗
      CrashRegistry.kids γr (.obl k) ∅ -∗
      (∃ P, CrashRegistry.promisePers (eraSpec S g) k t P) -∗
      S.wpHartAt G γs g h i c ∅ m rh gh -∗ S.wpHartAt G γs g h i c {k} m rh gh
```

The resource `R` guarantees the goal at the level 0, that of the group's promises (§7).  The
lemma opens the registry, discharges with `CrashRegistry.promise_discharge_drop`, closes the
registry with the link at the remaining tags, drops the promise from the bill
(`billIs_erase_discharged`), and goes on at the empty bill.  If the registry is dead, the era is
over and the hart loops for ever (`wpHartAt_of_eraOver`).  `wpHartAt_halt_discharge` is the
case of a hart at its halt.

The primary discharges as soon as its goal holds, in front of its last jump.  The secondary's
goal is that it is at its halt, so it pays the two boundaries of its exit first.

The reserves.  Each reserve counts instructions.

```lean
def primaryReserve : Measure := lapMeasure 3

def secondaryReserve : Measure :=
  lapMeasure 2 + lapMeasure 3 * ▽ + (lapMeasure 3 + lapMeasure 3 * ▽) + lapMeasure 2
```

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
the era had emitted when the promise was made (`Lantana/ToyMach/System/Device.lean`).

No thread makes an obligation under another thread during the run.  The alternative, one
obligation per queued byte made by the sender under the device, would need the device's bill
record between the device's steps, which the device's weakest precondition holds.

```lean
theorem dev_spec_era (g : Nat) (γs : EraNames) (γ : GName) (γr : CrashRegistry.Names)
    (k : OblId) :
    CrashRegistry.registry (eraSpec S g) γr ⊢ sendInv g γs γ -∗ toyAlways -∗
      eraPromise γr g (3 * g + 3) k (.devPops 0) deviceReserve -∗
      S.wpDevAt G γs g (3 * g + 3) (fun _ => 0) {k} .top rh gh
```

A round.  At the loop head the device attempts its arm with a fairness witness of
`arm i` whose package holds a large unit of the promise's fuel, and pays the attempt with a
large unit before the step.  A refused attempt spends it and pays a credit, which buys a large
unit back from the package.  The step to the pop arm lands below the loop head, so the ledger
pays it and the large unit comes back, for the pop (`dev_top_wit`, an induction on the
witness's budget):

```lean
theorem dev_top_wit {kw : FairWitId} {e : Nat} {k : OblId} (α : Fuel) :
    ∀ c : Idx → Nat, c (.arm i) = e →
      (∀ c', Obl.fuels {k} ℵ -∗ S.wpDevAt G γs g i c' {k} .pop gh gh) ⊢
        Fair.wit kw (.arm i) e -∗
        Fair.fuels kw α ((∅ : OblMap (Layer × Measure)).insert k (0, ℵ)) -∗ Obl.fuels {k} ℵ -∗
        S.wpDevAt G γs g i c {k} .top rh gh
```

At the pop arm, with the invariant on what was sent, the registry and the global formula open
around the step:

| the queue | the device discharges `devPops m` with | and makes |
|---|---|---|
| holds a byte, which the step emits | a snapshot of the emitted bytes, longer than `m` after the step (`guar_outSnap_devPops`) | `devPops` at the new count |
| is empty | the queue's mirror at `[]`, borrowed from the invariant on what was sent for the discharge, which gives it back (`guar_queueVar_devPops`) | `devPops m` again |

Then it updates the link's quarter of the emitted bytes and closes the registry at the new
tags.  The creation's fact that the new promise was not registered keeps the link's other
clause.  The loop is a coinduction over rounds (`dev_loop_of_round`, on `wpDevAt_coind`), whose
family is indexed by the counts, the promise `k` and the bytes emitted, so the bill `{k}` changes
from round to round; each round ends with a new promise, so with new fuel.  It is proved for any
round that takes the device from the fuel of its promise to its pop arm with a large unit;
`dev_loop` is the loop at `dev_round`, which allocates a new witness of `arm i` for each round
and runs `dev_top_wit`.

The pop's rule.  The link names the exact number of bytes emitted, so the registry's tags
change in the pop's step itself.  The rule for it hands the bill record and a model update
after the step (`wpDevAt_pop_acc_mupd`, on the late lifting lemma).  Its premise may answer
`eraOver g` instead of the mirrors, for a caller whose registry turns out dead; the rule
refutes that case inside the step, where the era is known to be live.

The reserve.  `deviceReserve = ℵ + ℵ * ▽`: a large unit, which pays the first attempt at
the loop head and then the pop, and the package of the round's witness, a large unit for each
credit.  The pop's large unit sets the entry at the rank of the loop head.  Then the discharged
promise leaves the bill, and the new one joins it with a large unit of its own beside its
reserve (`billIs_insert_new`), which gives the entry the new promise's fuel at the rank of the loop
head.

## 10. The liveness items on traces

Both liveness items follow the same three steps (`Lantana/ToyMach/Liveness.lean`,
`Lantana/ToyMach/BytesLive.lean`, `Lantana/ToyMach/Runs.lean`).

1. The logic's side, from the global formula.  The registry's reading gives each item
with "generation `g` is over" in place of "the power is off":

| item | the logic's side | proved by |
|---|---|---|
| 4 | `secHaltsOrOver`: whenever era `g` is live, eventually its secondary has halted or `g < gen` | `always_toySpec_external_subset_secHaltsOrOver` |
| 5 | `devPopsOrOver`: whenever era `g` is live with `e` bytes emitted and a non-empty queue, eventually it is live with more than `e` emitted or an empty queue, or `g < gen` | `always_toySpec_external_subset_devPopsOrOver` |

Each is `leadsTo_of_groups` and `eventually_of_spec` (`docs/crash-registry.md`, §8) on the
era's readings: the escape is "the power is off", the current group is the generation, and
where the trigger holds the link's reading names a registered promise whose goal is the
target.  For item 4 the case "the secondary has already halted" is immediate.

2. Facts of the machine's runs.  They need no logic (`Lantana/ToyMach/Runs.lean`).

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

3. Item 5, by induction.  From `devPopsOrOver` and the facts: where era `g` is live with
`e` bytes emitted and byte `n ≥ e` sent, eventually more than `e` are emitted or the power
is off (`leadsTo_pop_of_devPopsOrOver`); while byte `n` is not emitted the queue is not empty,
so the step repeats, by induction on `n - e` with `leadsTo_or_trans`
(`bytesLive_of_devPopsOrOver`).

The corollary.  Where the power eventually stays on, the exception stops, and the plain
forms hold from one position on for every `g` and `n`
(`TrProp.eventually_forall_leadsTo_of_forall_leadsTo_or`, `toy_corollary`).  Item 4 alone is
`eventually_forall_leadsTo_of_secHaltsLive`, and `eventually_plain_of_live` is the step that
both items share.

Why the goals read "or generation `g` is over".  §7 gives the reason on the logic's
side.  The price is step 2's first fact, one lemma of the machine.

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
  of a ghost record of `B` and, for a hart, fuel for the bill (§6); and the counts of the
  assumptions of the threads not yet forked.  A fork takes the new threads' counts from it, at
  zero, and gets a record at the empty bill for each (`ledger_append`).  The counts of a
  forked thread and the other half of its record are held by its weakest precondition (§3.2);
- the record of the harts that have halted (`haltedMirror`): every recorded hart is at `halt`
  in the pool.  `hartHalted j g h` is the persistent record of one hart; a hart at `halt`
  obtains it (`wpHartAt_halted`), and it guarantees the state fact on the pool
  (`guar_hartHalted`).

The certificate of an era is its names (`isEra g γs`), persistent.  The nodes of an era's
three threads (`thActive j ∗ thKids j ∅`) must be within the power thread's reach at the cut.
The power lemmas of §3.2 keep them in one invariant per era, which holds them or the fact
that the era is over (`eraInv`); those lemmas hand it out and take it beside the certificate.
The power lemmas of §7 keep the nodes in the era's crash registry, with the promises below
them.

### 3.2 The weakest preconditions and the base lemmas

No thread ends, so the weakest preconditions have no postcondition.  A hart's takes the era's
certificate, the counts of the assumptions the thread owns, and the thread's half of the
record of its bill (`ToyMach/BaseLemmas.lean`):

```lean
def wpHartAt (γs : EraNames) (g : Nat) (h : HartId) (i : ThreadId) (c : Idx → Nat) (B : OblIds)
    (m : Prog) : IProp GF :=
  iprop(isEra g γs -∗ Fair.countsOn (fun f : Idx => f.owner = i) c -∗ billIs i B -∗
    lWP (Expr.hart g h m) @ i; ⊤ {{ fun v : Empty => nomatch v }})

def wpHart (γs : EraNames) (g : Nat) (h : HartId) (m : Prog) : IProp GF :=
  iprop(∀ i c, wpHartAt γs g h i c ∅ m)
```

`wpHartAt` is the form at one thread id, exact counts and a bill `B`, for a proof that waits
on a fairness assumption (§5) or owes obligations (§6).  `wpHart` is uniform in the thread and
the counts, at the empty bill, and it is the form of the instruction rules, which name no
count and no bill.  `wpDevAt` and `wpDev γs g d` are the same for the device, and `wpPower i`
is the `lWP` of the power thread.

| base lemma | what it says | lifting lemma |
|---|---|---|
| `wpHart_of_eraOver`, `wpDev_of_eraOver` | once its era is over a thread loops for ever at no cost: `eraOver g` proves any weakest precondition of era `g` | Löb induction over the lemma below |
| `wpHart_lift`, `wpDev_lift` | the caller is handed the era's mirrors (the device also the events and the era's bytes, with the fact that the events parse to its live era); after a later, for every step, it gets `£ 1` and gives back the mirrors after the step and the weakest precondition of the rest | `lwp_lift_step_or_crashed_later_owned` |
| `wpPower_cut` | the caller is handed the events; after the step it returns them with `powerOff` and gets the power variable at the next generation, off, and `eraOver g` | `lwp_lift_step_gen_later_owned` |
| `wpPower_on` | the caller is handed the events and returns them with `powerOn` at the empty mask; it then receives the new era's certificate and the other halves of its mirrors, and owes the weakest preconditions of the three forked threads and its own under a model update that restores the mask | `lwp_lift_step_gen_si_late_owned` |

Inside, the lemma for a live thread decides whether the thread is still live.  If not, it
steps for free and drops the caller's premise.  If so, it takes the thread's bill out of the
ledger, hands in the thread's counts, steps, and puts the bill back.  The cut opens the era's
invariant, hands in the nodes of the era's threads, and closes it with `eraOver g`.  The
power-on allocates the era's names and mirrors, gives the ledger the forked threads' bills,
takes their counts out of it, and fills the era's invariant with their nodes.

The general forms `wpHartAt_lift_gen` and `wpDevAt_lift_gen` are stated at exact counts and a
bill.  The caller also names obligation witnesses and fairness witnesses for the step, and
pays the step where the ledger does not (§6).  It gets the witnesses' credits, the outcomes of
the step's move `mv`, and the counts after the step, `fun f => c f + (mv f).grants`, and owes
the weakest precondition at those counts.  `wpPower_on_at` asks for the forked threads'
weakest preconditions at any thread id, the counts zero and the empty bill; `wpPower_on` is
its corollary.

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

## 4. The safety half of the theorem

On every run from the powered-off state with the power thread alone (`initState`, `initPool`)
that is a behaviour, is fairly scheduled and on which the declared assumptions hold
(`toy_safety`, `ToyMach/Safety.lean`; `toy_safety_of_strongFair` asks for strong fairness of
the three families instead):

| property | statement | Lean |
|---|---|---|
| no thread is ever stuck | always, every thread of the pool can step | `noStuck` |
| the events are well formed | always, the events so far are closed eras `powerOn`, bytes, `powerOff`, followed by at most one open era, and the bytes of every era are a prefix of `1, 2` | `eventsWellFormed`, `EventsWellFormed`, `EraBytes`, `eventsWellFormed_iff` |
| the reservation is safe | always, while the power is on, the primary does not hold the reservation | `resvSafe` |

The three come from one application of adequacy (`toy_adequacy`, `ToyMach/World.lean`, which
allocates the toy's ghost state and builds the state interpretation of the initial
configuration from the bill and the counts that `lwp_adequacy_temporal_notStuck_si_late` hands
over) to one proof of the four threads (`ToyMach/Programs.lean`).

### 4.1 The invariants

The proofs keep the other halves of the mirrors as follows (`ToyMach/Invariants.lean`).

| half | where | why there |
|---|---|---|
| the events so far | a global "always" formula `toyAlways`, with the fact `EraBytes es g o` | the property speaks of every era, so its resource must outlive the eras |
| the queue, the era's emitted bytes, what the primary has sent | one invariant per era, `sendInv g γs γ`: the emitted bytes followed by the queue are what was sent, a prefix of `1, 2` | the primary's sends and the device's pops both change it |
| the other half of what the primary has sent, and the stores | the primary | it must know what it sent to send the next byte; only it stores |
| the reservation | one "always" formula per era, `resvAlways g γs`, with "not the primary's" | the secondary's reserve and release change it |
| the power variable | the power thread | |

The reservation's fact is stated the way a machine's existing proofs have such facts, read
from the invariant's content under a later and so under `◇`:

```lean
theorem resvContent_fact (g : Nat) (γs : EraNames) (σ : State) (es : List Event)
    (tp : ThreadPool Expr) :
    stateInterp σ es tp ∗ ▷ resvContent g γs ⊢ ◇ ⌜σ.Live g → σ.m.resv ≠ some .primary⌝
```

Its guarantee is the rule for a state fact under `◇` (`guar_resvContent`, by
`guar_state_except0`; `docs/adequacy.md`, §2.1).

The reservation's formula is per era, so that the secondary opens the one of its era without
knowing whether its era is still the current one.  Its record sits in the global formula while
the era is open (`toyContent`), and the global guarantee reads it (`guar_toyContent`): at every
position the events so far are well formed, and the power is off or, at the current generation
`g`, the reservation's fact of era `g` holds from here on (`toySpec`).  Both properties follow
on traces (`always_toySpec_external_subset_eventsWellFormed`,
`always_toySpec_external_subset_resvSafe`).

The global formula's events are those of the state interpretation, so its case and its
generation are the power bit and the generation of the state (`EraBytes.eras_eq`).  A thread
that is handed the events with the fact that they parse to its live era matches the case with
`EraBytes.of_eras_true` or `EraBytes.of_eras_false`.

### 4.2 The proofs of the threads

| thread | lemma | from | rules |
|---|---|---|---|
| the primary | `primaryProg_spec` | `sendInv g γs γ`, its half of what it sent, its half of the stores | `wpHart_send_acc` twice, `wpHart_store`, `wpHart_halt` |
| the secondary | `secondaryProg_spec` | `resvAlways g γs` | Löb induction over its loop: `wpHart_jump`, `wpHart_reserve_acc`, `wpHart_load`, `wpHart_release_acc`, `wpHart_halt` |
| the device | `dev_spec` | `sendInv g γs γ`, `toyAlways` | Löb induction: `wpDev_top`, `wpDev_pop_acc` |
| the power thread | `power_spec` | `toyAlways`, `powerVar g false` | Löb induction over power-on and cut: `wpPower_on`, `wpPower_cut` |

The power-on opens the global formula before the step.  After it, at the empty mask, it
allocates the era's ghost variable for what was sent, the era's invariant, and the
reservation's formula (`alwaysIGuar_alloc`, a model update); it closes the global formula in
the open case with the record, and gives the three forked threads their resources.  The cut
closes it in the closed case.  No proof spends a later credit: the `_acc` rules and the
power-on take what an invariant supplies under the step's later.

The start (`toy_start`) allocates the global formula in the model update that adequacy offers
and gives the power thread's weakest precondition.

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

The rules at exact counts are in `ToyMach/RulesAt.lean`; each also carries the thread's bill
(§6).  A witness is allocated at the count the thread holds (`wpHartAt_wit_alloc`,
`wpDevAt_wit_alloc`).  The steps that attempt no assumption keep the counts (`wpHartAt_lift`,
`wpHartAt_send_acc`, `wpHartAt_reserve_acc`, `wpHartAt_release_acc`, `wpHartAt_jump`).  The
three attempting steps take a witness:

| step | rule | with a witness of | the continuation gets |
|---|---|---|---|
| a load | `wpHartAt_load_wit_acc` | `visible i t`, where store `t` exists | the store `t'` read, and `t ≤ t'` or `t' < t` with `Fair.cred k 1`; the counts are `loadCounts i t' c`, which leave `visible i t` unchanged after a stale load (`loadCounts_visible_of_lt`) |
| a store | `wpHartAt_store_wit_acc` | `progress i` | the store done at the counts `addGrant (.progress i) c`, or the store blocked, at the same counts and program, with `Fair.cred k 1` |
| the device's loop head | `wpDevAt_top_wit_acc` | `arm i` | the pop arm at the counts `addGrant (.arm i) c`, or the loop head again with `Fair.cred k 1` |

The counts after a step are computed once from its move (`LoadMoves.counts_eq`,
`StoreMoves.counts_eq_of_not`, `TopMoves.counts_eq_of`, `counts_eq_of_grantsOnly_false`;
`ToyMach/Fairness.lean`).

The wait (`ToyMach/Wait.lean`).  With the stores of the era frozen at `[0, 1]` in an invariant
and the reservation in the era's formula, the secondary's loop is proved with a witness of
`visible i 1`:

```lean
theorem spin_wait (N : Namespace) (α : Fuel) (F : OblMap (Layer × Measure)) {kw : FairWitId}
    {e : Nat} (he : c (.visible i 1) = e) :
    inv N (storesHalf γs [0, 1]) ⊢ resvAlways g γs -∗ Fair.wit kw (.visible i 1) e -∗
      Fair.fuels kw α F -∗ wpHartAt γs g .secondary i c ∅ (code .spin)
```

The proof is an induction on the witness's budget `α`, with no Löb induction.  A stale load
returns the credit, which lowers the budget (`Fair.fuels_decr`); a fresh load reads 1 and the
program halts.  `spin_wait_alloc` allocates the witness at the thread's count, with an empty
package.  §6 gives the form for a thread that owes an obligation.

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
| a hart at the program `m` | `thCarriers j B` and `Obl.fuels B ⟪Prog.wellFounded_below, m⟫`: fuel at the rank of `m` in the order `Prog.Below`, where `m'` is below `m` when it is what is left of `m` after one instruction that moves on |
| the device | `thCarriers j B` |
| the power thread | `thCarriers j ∅` and both halves of its record: it owes nothing, and nobody else can hold a record of its bill |

**Who pays a step.**

| step | payment |
|---|---|
| a hart's instruction that moves on (the next program is below) | the entry: the rank drops, which yields one unit for each obligation (`Obl.fuels_embed`) |
| a hart's jump, blocked store or halt | the caller gives a large unit of each obligation, `Obl.fuels B ℵ`: one unit pays the step and the rest sets the entry to the rank of the next program (`Obl.fuels_large`) |
| a step of the device | the caller gives `Obl.fuels B 1` |
| a step of a dead thread, of the power thread, of a thread with an empty bill | nothing |

So the rules for instructions that move on ask no fuel and do not mention it, among them the
load, whose continuation depends on the value read.  `wpHartAt_jump`, the blocked case of
`wpHartAt_store_wit_acc` and the device's rules `wpDevAt_top_wit_acc` and `wpDevAt_pop_acc` take
the payment as a premise.  `wpHartAt_halt` holds at the empty bill only: a hart discharges what
it owes before it halts.  A dead thread's bill is emptied (`wpHartAt_of_eraOver` holds at any
bill).

The payment is a premise outside the rule's accessor.  The lifting lemma wants it once the
step is known and before the step's later, so it cannot come out of an invariant's content.

**The reserve.**  A step that does not land below is paid before its credit arrives.  A proof
therefore holds a reserve, and a fairness witness refills it: the witness's package holds the
obligations' fuel (`Fair.fuels_add`), and each credit of a refused attempt pays the package
out (`Fair.fuels_decr`).  The wait of a secondary that owes one obligation `k`:

```lean
theorem spin_wait_obl (N : Namespace) (α : Fuel) {kw : FairWitId} {e : Nat} {k : OblId}
    {ℓ : Layer} (he : c (.visible i 1) = e) :
    inv N (storesHalf γs [0, 1]) ⊢ resvAlways g γs -∗ Fair.wit kw (.visible i 1) e -∗
      Fair.fuels kw α ((∅ : OblMap (Layer × Measure)).insert k (ℓ, ℵ)) -∗
      (∀ c', wpHartAt γs g .secondary i c' {k} .halt) -∗
      wpHartAt γs g .secondary i c {k} (code .spin)
```

Here a stale load's credit arrives before the lap's jump, so no reserve is held between laps.

**Changing a bill.**  The ledger's operations are model updates for whoever holds the
thread's half of the record, at any mask:

```lean
theorem bill_obl_new (ℓ : Layer) (μ : Measure) :
    billIs j B ⊢ thKids j K -∗ |={E}=>m ∃ k, ⌜k ∉ K⌝ ∗ billIs j (B.insert k) ∗
      thKids j (K.insert k) ∗ oblKids k ∅ ∗ Obl.assigned k 1 ∗ Wit.layer k ℓ ∗ Obl.fuel k ℓ μ
theorem bill_erase_discharged :
    billIs j B ⊢ Obl.discharged k -∗ |={E}=>m billIs j (B.erase k)
theorem wpHartAt_bill :
    (billIs i B -∗ |={⊤}=>m ∃ B', billIs i B' ∗ wpHartAt γs g h i c B' m) ⊢
      wpHartAt γs g h i c B m
```

`bill_obl_new` makes an obligation under thread `j`: it joins the bill, the entry receives its
fuel, and the caller gets a reserve `μ` of its choice.  A model update has custody of the state
interpretation, at a state and a pool it does not know (`mupd_of_stateInterp`).  The record
shows that `j` is a thread of the pool and is not the power thread (`ledger_lookup`), and the
entry is put back by cases on what `j` runs; for a hart, the large unit gives the rank of any
program.  So a thread can make an obligation under another thread's bill.  The power thread
does so for the threads it forks, in the model update after its step.  A thread changes its
own bill in front of its weakest precondition with `wpHartAt_bill`.

## 7. An era as a group of the crash registry

Each era is a group of the crash registry (`docs/crash-registry.md`): its three threads are
the members and the power thread is the killer (`ToyMach/EraRegistry.lean`,
`ToyMach/EraCut.lean`).  The group is `eraSpec g`.

| part of the group | in the toy |
|---|---|
| tags | `Promise`: `flagStored`, made under the primary, and `secHalts`, made under the secondary |
| goals | `flagStored`: era `g` is live and its stores begin with `[0, 1]` (`FlagStored g σ`), or generation `g` is over.  `secHalts`: thread `3 * g + 2` runs the secondary of `g` at `halt` (`SecHalted g tp`), or generation `g` is over |
| left sides | `True` |
| layers | `flagStored` at 0, `secHalts` at 1: the secondary waits on the first while it owes the second |
| the link | a promise `secHalts` is registered, or the secondary has halted (`hartHalted (3 * g + 2) g .secondary`); its reading: the secondary has halted or a `secHalts` is registered |
| the dead state | `eraOver g`, read as `g < σ.gen` |

**Why the goals say "generation `g` is over" and not "the power is off".**  A member
discharges its promise with a persistent resource: the primary with the era's names and a
snapshot of its stores (`guar_storesSnap_flagStored`), the secondary with the record that it
has halted (`guar_hartHalted_secHalts`).  A guarantee must hold at every state where its
resource is owned.  A persistent resource is still owned in later eras, with the power on,
and there "a fact of the live era `g`, or the power is off" is false.  "Or generation `g` is
over" holds there.  The cut discharges with the same persistent fact (`guar_eraOver_goal`).

What a hart holds of its promise is `eraPromise γr g j k t μ`: the registry's records of the
promise and of the hart's node, the persistent part of the promise's until, its layer, and a
reserve of fuel `μ`.

**The power-on** (`wpPower_on_era`).  As `wpPower_on_at` (§3.2), and in the model update after
the step it starts the era's registry (`eraRegistry_start`): `CrashRegistry.alloc` with the
nodes of the three forked threads, which are at the thread ids `3 * g + 1`, `3 * g + 2` and
`3 * g + 3` by the pool's shape; a promise under each hart, made around `bill_obl_new` on the
hart's bill (§6); `CrashRegistry.register`, whose link holds because `secHalts` is
registered.  The caller receives the registry's persistent record, the outer half of the
record of its members, each hart's `eraPromise` and the device's children's record, and owes
the forked threads' weakest preconditions at their thread ids and bills: `{k₁}` for the
primary, `{k₂}` for the secondary, `∅` for the device.

The promises are made by the power thread at the power-on, not by each hart at its first
step.  The link says that `secHalts` is registered while the secondary has not halted, and it
must hold from the moment the registry is registered.

**The cut** (`wpPower_cut_era`).

```lean
theorem wpPower_cut_era (i : ThreadId) (g : Nat) (γr : CrashRegistry.Names) (E : CoPset)
    (hE : ↑(eraSpec (GF := GF) g).N ⊆ E) :
    CrashRegistry.registry (eraSpec g) γr ⊢
      CrashRegistry.members γr [3 * g + 1, 3 * g + 2, 3 * g + 3] -∗ powerVar g true -∗
      (∀ es, ⌜Eras es g true⌝ -∗ eventsVar es ={⊤, E}=∗
        ▷ (£ 1 ={E, ⊤}=∗ eventsVar (es ++ [.powerOff]) ∗
          (powerVar (g + 1) false -∗ eraOver g -∗ wpPower i))) -∗
      wpPower i
```

What the power thread does, in order:

1. Before the step it reads the state interpretation: its half of the power mirror shows that
   the generation is `g` and the power is on.
2. The caller's update runs, from `⊤` to a mask `E` that still contains the registry's
   namespace.  It hands the events' mirror, for instance out of the global formula.
3. `crash_open` opens the era's registry and takes what the crash needs: the three threads'
   nodes, the registry's half of each promise's assignment with the promise's children, and
   the persistent parts of the promises, these under the step's later.  The mask goes down to
   empty.  The registry cannot be dead already: that would say the generation is past `g`.
4. The step: the power goes off and the generation becomes `g + 1`.
5. After the step's later, `crash_close_si` on the whole tail.  The generation's lower bound
   advances, which gives the persistent `eraOver g`.  The registry is closed with it as the
   dead state.  The caller's closing runs and returns the events with `powerOff`, from which
   the state interpretation is rebuilt.  One model update discharges the era's promises with
   `eraOver g`, which meets every goal.  The three threads' emptied nodes are handed in as the
   nodes of the threads the cut crashes.
6. The caller receives `powerVar (g + 1) false` and `eraOver g`, and owes the power thread's
   next weakest precondition.

No later credit is spent on the crash.  The left sides of the promises are `True`, so nothing
is lost when the crash drops them.

The registry's namespace `eraRegN.@g` is disjoint from those of the toy's invariants
(`eraRegN_subset_diff_eventsN`, `…_sendN`, `…_resvN`), so the caller may take the events'
mirror out of the global formula at the mask `⊤ \ ↑eventsN`.

## 8. The two harts with their promises

Each hart starts with a bill of one obligation, its promise, and is proved at that bill
(`ToyMach/Harts.lean`): it pays its steps, discharges the promise, and halts at the empty
bill.

```lean
theorem primary_spec (g) (γs) (γ) (γr) (k) :
    CrashRegistry.registry (eraSpec g) γr ⊢ storeInv g γs γr k -∗ sendInv g γs γ -∗
      sentVar γ [] -∗ storesQuarter γs [0] -∗ primaryPromise γr g k primaryReserve -∗
      wpHartAt γs g .primary (3 * g + 1) (fun _ => 0) {k} primaryProg
theorem secondary_spec (g) (γs) (γr) (k₁ k₂) :
    CrashRegistry.registry (eraSpec g) γr ⊢ storeInv g γs γr k₁ -∗ resvAlways g γs -∗
      eraPromise γr g (3 * g + 2) k₂ .secHalts secondaryReserve -∗
      wpHartAt γs g .secondary (3 * g + 2) (fun _ => 0) {k₂} secondaryProg
```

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

**The primary** (`send 1; send 2; store 1; halt`).  The sends move on, so the ledger pays
them.  The store may be blocked by the secondary's reservation.  A blocked store costs a
large unit of the promise's fuel, and a fairness witness of `progress i` refills it: the
proof is an induction on the witness's budget (`primary_store`).  After the store the primary
discharges `flagStored` with the era's names and the snapshot of the stores, and halts.

**The secondary** (`jump spin`, with `spin = reserve; load v; release; if v = 1 then halt
else jump spin`), in three phases:

1. While the flag is not stored, each lap's jump is paid by an obligation witness on the
   primary's promise, which is at a lower layer (`spin_wait_flagStored`).  The witness is
   observed at the lap's load (`wpHartAt_load_obl_acc`, a load that names obligation
   witnesses): a step's payment is due before its own credit, so the credit of the load pays
   the jump that follows.
2. When the witness reports the promise discharged, the stores hold the flag.  The secondary
   waits for the flag to become visible with a fairness witness of `visible i 1`
   (`spin_wait_inv`, §5).
3. At the halt it records that it has halted (`wpHartAt_halted`), discharges `secHalts` with
   that record, which also keeps the registry's link, and halts.

**A discharge at the halt** is packaged once for both harts:

```lean
theorem wpHartAt_halt_discharge (hR : ⊢ R ⊨ₜ (eraSpec g).goal t)
    (hlink : ∀ tags, get? tags k = some t →
      R ⊢ (eraSpec g).link tags -∗ (eraSpec g).link (delete tags k)) :
    CrashRegistry.registry (eraSpec g) γr ⊢ R -∗
      CrashRegistry.kids γr (.thread i) {k} -∗ CrashRegistry.own γr k t (.thread i) -∗
      CrashRegistry.kids γr (.obl k) ∅ -∗ (∃ P Q, CrashRegistry.promisePers (eraSpec g) k t P Q) -∗
      wpHartAt γs g h i c {k} .halt
```

It opens the registry, discharges with `promise_discharge_drop`, closes the registry with
the link at the remaining tags, drops the promise from the bill (`bill_erase_discharged`),
and halts.  If the registry is dead, the era is over and the hart loops for ever
(`wpHartAt_of_eraOver`).

**The reserves.**  `primaryReserve = ℵ + ℵ * ▽`: one large unit for the first attempt of the
store, and the package of the witness of `progress i`, which pays one large unit at each
credit.  `secondaryReserve` is twice that: the first jump and the package of the obligation
witness; the jump of the lap that learns the promise discharged, which gets no credit, and
the package of the witness of `visible i 1`.  The power thread chooses these reserves when it
makes the promises (§7).

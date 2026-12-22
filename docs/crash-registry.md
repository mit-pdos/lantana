# The crash registry

The crash registry is a library for threads that one step can crash together, such as the
harts and devices of a machine at a power cut.  It keeps, in one place, what the crashing step
needs to discharge every pending obligation of the group, and it gives each member thread the
rules to make and discharge its own obligations through that place.  Its guarantee yields the
response properties of the group in the form "whenever triggered, eventually the goal or the
crash".  The library is `Lantana/Extensions/CrashRegistry/`, stated at a level `L` of the formula
layer and at any knowledge (`docs/program-logic.md`, §2.5).  The tests are
`LantanaTest/Extensions/CrashRegistry/`, and the clients are ToyMach's eras (§9) and the example
`Lantana/Examples/CrashGroup/` (`docs/adequacy.md`, §6.1).

Why a library.  A step that crashes a thread must hand in the thread's node, with no child
left (`docs/activity.md`, §3).  So the crashing thread must discharge, in its own step, the
obligations of the threads it kills, and for that it needs their nodes, their obligations'
assignments and the invariants of their untils (`docs/adequacy.md`, §4.2).  The registry holds
exactly these, in an always that every member can open.

Terms used below.  A *group* is the set of threads that crash together.  A *member* is a
thread of the group whose node the registry holds.  A *promise* is an obligation with an until
"`P` until the goal of its tag" made through the registry.  A *node* is a member thread or a
promise; promises hang below nodes, as obligations do in the forest (`docs/model.md`, §2).  The
*killer* is the thread whose step crashes the group.

## 1. What a group fixes

A group is described in two parts.  The type `Tag` names the kinds of promise the group's
members make.

Its *readings*, `Readings Expr State Event Tag`, are trace properties and mention no resource:

| field | what it is |
|---|---|
| `left t`, `goal t` | the readings of the two sides of a promise with tag `t` |
| `linkSpec tags` | the reading of the link at the registered tags |
| `deadSpec` | the reading of the dead state |

Its `Spec L Tag s` extends the readings with the resources, for promises at the level `s`:

| field | what it is |
|---|---|
| `N` | the namespace of the group: the registry's invariant is at `Y.regN = Y.N.@"reg"`, the invariant of promise `k` at `Y.oblN.@k`, with `Y.oblN = Y.N.@"obl"` |
| `layer t` | the layer of a promise with tag `t` |
| `link tags`, `guar_link` | the code of a resource that ties the registered tags to the state, and the proof that its meaning guarantees `linkSpec tags` at the level `s` at every knowledge |
| `dead`, `guar_dead` | the code of what is left once the group has crashed, persistent at every knowledge (`dead_persistent`), and the proof that its meaning guarantees `deadSpec` at the level `s` at every knowledge |

The link and the dead state are codes because the registry is an always over a code, which holds
them (§3).  ToyMach's eras are groups at the level `0` (`eraSpec`,
`Lantana/ToyMach/System/EraRegistry.lean`), whose link and dead state are the native codes of
propositions of the base.

The readings are separate because they are needed where no ghost state exists: the adequacy
theorem asks for the formula a run satisfies, and for what follows from it on traces, before
any resource is allocated.  A client defines its readings first, free of its ghost state
(`eraReadings g` in ToyMach, `Lantana/ToyMach/Readings.lean`), and builds its `Spec` on them.

The left side `P` of a promise is chosen by the member that makes it and is hidden in the
registry.  The tag fixes how it is read: the maker proves `L.guarAt G s P (Y.left t)`, at the level
of the group's promises.  The right side is not stored.  A promise is an until registered with the
readings of its tag (`Level.untilIPersAs`), whose invariant holds no right formula
(`docs/adequacy.md`, §4.4), and a discharge records `Y.goal t` from a resource of the discharger's
choice (§6).  The readings are what the group's response properties are stated with.

The link is how a property of the form "whenever `T` holds, a promise is pending" enters the
guarantee.  A typical link says: either a promise with tag `t` is registered, or a persistent
fact holds that makes the trigger false.  The link at the current tags is handed out with the
opened registry and is taken back, at the new tags, when the registry is closed.

## 2. The records

The registry tracks the forest below its members with ghost records.  Their owners are the
members, and the killer for the last one.

| record | says | held by |
|---|---|---|
| `own γ k t p` | promise `k` has tag `t` and parent `p` | the member that may discharge or move `k` |
| `kids γ p K` | the children of node `p` are `K` | for a thread node, the member thread; for a promise, the member that may make promises below it or discharge it |
| `promisePers Y k t P` | the persistent part of the until of `k` (`docs/adequacy.md`, §4.4), with the left side `P` and the readings of `t` | the member that made `k`; it is persistent |
| `members γ js` | half of the record of the members: the threads with a node are exactly those of `js` | whoever may change the membership or crash the group |

The record `kids γ p K` is not the model's predicate `Par.kids p K`.  The registry holds the
model's predicate, which cannot be split.  The record says what it is, and is the right to
change it.

The record of the members is exact, and the registry holds its other half.  Adding a member
and ending one both take the outer half.  Its holder therefore knows which threads have a
node, which the crash needs (§5).  A group with fixed members leaves the half with the killer.
A group whose members come and go keeps it in an invariant of its own.

The records are named cells of the base, and a registry has four ghost names (`Names`).  A
development adds to its base the algebras of four memberships beside its own: a ghost variable
over lists of `Member`, the ghost maps of the children's records and of the promises' records,
and a monotone log of the registered promises.  The record of the members is over a type `Member`
of its own, so that it is a ghost variable of its own algebra and cannot clash with a client's
ghost variable over lists of numbers.

## 3. What the registry holds, and opening it

```lean
def promisePers (Y : Spec L Tag s) (k : OblId) (t : Tag) (P : iProp B GF) : iProp B GF :=
  iprop(⌜Fits r P⌝ ∗ L.untilIPersAs s (Y.oblN.@k) k (leftCode L P) (Y.left t) (Y.goal t))

def live (Y : Spec L Tag s) (γ : Names) (tags : OblMap Tag) : iProp B GF :=
  iprop(∃ l, logAuth γ l ∗ core Y γ tags l ∗
    [∗list] x ∈ l, ∃ y : Carrier B GF r, promisePers Y x.1 x.2 (lift r y))

def content (Y : Spec L Tag s) (γ : Names) : L.PredK := fun G =>
  iprop((∃ tags, live Y γ tags ∗ (Y.link tags).pred G) ∨ Y.dead.pred G)

def contentCode (Y : Spec L Tag s) (γ : Names) : Code L :=
  code((∃ tags : OblMap Tag, ↑(live Y γ tags) ∗ Y.link tags) ∨ Y.dead)

def registry (Y : Spec L Tag s) (γ : Names) : iProp B GF :=
  L.alwaysIAs (Ordinal.succ s) Y.regN (contentCode Y γ) (spec Y)
```

While the group is live, `live Y γ tags` holds, for the registered tags `tags`:

- half of the record of the members, and the authorities of the records;
- for each node, the model's children predicate, and for a member thread its running handle
  `thActive j`;
- for each registered promise, half of its assignment (the share of its until) and its layer;
- the persistent parts of the untils of every promise ever registered, indexed by a monotone
  log of them (`logAuth`).

After the crash it holds the meaning of `Y.dead`.  The first three items are `core`.

The left side of a promise is a proposition that fits at the rank `r` of the level, read through
its native code (`leftCode L P`).  The live registry binds the left sides by a quantifier over the
carrier of that rank (`Carrier B GF r`), so that it has a code whatever the left sides
(`live_hasCode`).  `core` has the rank zero (`core_hasRank`), and the persistent part of a promise
and the live registry have the rank of a handle, `Rank.succ r` (`promisePers_hasRank`,
`live_hasRank`), outside the bound; so the content is stored as a code, `contentCode Y γ`, which
means `content Y γ` (`contentCode_means`).  The registry is the always of that code at the level
`Ordinal.succ s`, above the promises', registered with the group's reading `spec Y`
(`Level.alwaysIAs`), so that its guarantee is that reading (§5), on which the lemmas of §8 apply.

The registry opens to its content:

```lean
theorem registry_acc (hN : ↑Y.regN ⊆ E) :
    registry Y γ ⊢ L.fupdAt G E (E \ ↑Y.regN)
      iprop(((∃ tags, live Y γ tags ∗ (Y.link tags).pred G) ∨ Y.dead.pred G) ∗
        (((∃ tags, live Y γ tags ∗ (Y.link tags).pred G) ∨ Y.dead.pred G) -∗
          L.fupdAt G (E \ ↑Y.regN) E emp))
```

It opens at any knowledge `G`, which reads the link and the dead state.  A member that needs the
persistent part of its own promise holds it itself.

A member that finds the dead state has learnt that its group has crashed.  What follows is the
machine's business: in ToyMach its thread is dead for ever, and its proof ends by the rule for
a dead thread.

## 4. Starting a group

```lean
theorem alloc (js : List ThreadId) :
    ([∗list] j ∈ js, thActive j ∗ thKids j ∅) ⊢@{iProp B GF} |==> ∃ γ, live Y γ ∅ ∗
      members γ js ∗ [∗list] j ∈ js, kids γ (.thread j) ∅

theorem register {tags : OblMap Tag} :
    live Y γ tags ⊢ (Y.link tags).pred G -∗ L.mupdAt G E E (registry Y γ)
```

`alloc` takes the nodes of the first members and hands out a live registry without promises,
the outer half of the record of the members, and each member's children's record.
`register` stores it as an always, with the guarantee of its content (`guarAt_content`, §5).
The thread that starts the group makes the group's first promises between the two.  This order
matters when the link says that a promise is pending: the link must hold at `register`, and
nothing is registered right after `alloc`.

A group that starts at a step gets its registry in the model update after the step
(`glwp_lift_step_nodes_si_late`, `docs/program-logic.md`, §3).

## 5. The guarantee

```lean
def Readings.spec (G : Readings Expr State Event Tag) : TrProp (EventCfg Expr State Event) :=
  (∃ₜ tags : OblMap Tag, G.linkSpec tags ∧ₜ
     ∀ₜ (k : OblId) (t : Tag), ⌜get? tags k = some t⌝ₜ →ₜ (G.left t Uₜ G.goal t)) ∨ₜ G.deadSpec

def spec (Y : Spec L Tag s) : TrProp (EventCfg Expr State Event) :=
  Y.toReadings.spec

theorem guarAt_content : ⊢ L.guarAt G (Ordinal.succ s) (content Y γ G) (spec Y)

theorem guar_registry {t : Ordinal.{0}} (hst : Ordinal.succ s < t) :
    ⊢ L.guarAt G t (registry Y γ) (□ₜ spec Y)
```

At every position of the run, either the group is dead, or there are tags such that the link's
reading holds and every registered promise's until holds with the readings of its tag.  The
content guarantees it one level above the promises: the link's and the dead state's guarantees
are raised a level, and each registered promise gives its whole until (`live_untils`), whose
guarantee holds above its level (`Level.guar_untilIAs`), its left side taken as ghost.  The
registry guarantees `□ₜ spec Y` at every level above its own (`guar_registry`, by
`Level.guar_alwaysIAs`).

## 6. The members' operations

Each operation is a lemma on `live Y γ tags`, used between `registry_acc` and its closing
(`Lantana/Extensions/CrashRegistry/Operations.lean`; the last two rows are in `Basic.lean`).  The
creation and the discharges take their guarantees at the level `s` of the promises.  The left side
of a creation is a proposition with a rank in the bound of the level (`[HasRank P r']`,
`[RankIn r' L.bound]`), found by instance search; `promise_create_true` makes a promise with the
left side `True`, for a tag whose left reading `True` guarantees.

| operation | takes | gives |
|---|---|---|
| `promise_create t P` | `kids γ p K` | the model's `Par.kids p K`; then, for the new obligation `k`: from the changed children of `p`, `oblKids k ∅`, the whole assignment of `k`, its layer `Y.layer t`, the guarantee `L.guarAt G s P (Y.left t)` and `P`, a model update to `live` at `insert tags k t` with the fact `get? tags k = none`, `kids γ p (K.insert k)`, `own γ k t p`, `kids γ (.obl k) ∅` and `promisePers Y k t P` |
| `promise_discharge_drop hN` | `own γ k t p`, `kids γ (.obl k) ∅`, `kids γ p K`, `promisePers Y k t P`, a resource `R` with `L.guarAt G s R (Y.goal t)` | in one model update: `live` at `delete tags k`, `kids γ p (K.erase k)`, `R`, `Obl.discharged k`.  The left side `P` is dropped |
| `promise_discharge hN` | the same, with `R` given after the opening | `P` at the opening of the promise's invariant, and then, from `R`, a model update at any mask to the same as above, then the closing.  `promise_discharge_mupd` is the form whose closing is one model update from `E \ ↑(Y.oblN.@k)` to `E`, which `imod` eliminates |
| `promise_acc hN` | `own γ k t p`, `promisePers Y k t P` | `live` and the record at once, with `P` and its closing |
| `promise_move` | `own γ k t p₁`, `kids γ p₁ K₁`, `kids γ p₂ K₂` | `k ∈ K₁` and the model's children of both nodes; from the changed ones, `own γ k t p₂` and the two changed records |
| `member_add` | `members γ js`, `thActive j`, `thKids j ∅` | `members γ (js ++ [j])`, `kids γ (.thread j) ∅` |
| `member_end` | `members γ js`, `kids γ (.thread j) ∅` | `members γ (js.filter (· ≠ j))` and the node `thActive j ∗ thKids j ∅`, for `Th.terminate` |
| `layer_lookup` | `get? tags k = some t` | `Wit.layer k (Y.layer t)`: a thread that waits on another member's promise needs the layer for its obligation witness |
| `kids_lend` | `kids γ p K` | the model's `Par.kids p K` and the wand that takes it back unchanged: a machine that keeps bills in its state interpretation resynchronises a thread's bill with its children (`Th.carriers_resync`) |

Facts that follow from a record and `live`: `own γ k t p` shows `get? tags k = some t`
(`get?_of_own`); `kids γ (.thread j) K` with `members γ js` shows `j ∈ js`
(`mem_of_kids_thread`); `own γ k t p` with `kids γ p K` shows `k ∈ K` (`mem_kids_of_own`);
`own γ k t p` contradicts `Obl.discharged k` (`own_discharged_false`): a recorded promise is
pending.

The fact `get? tags k = none` at a creation is what lets a link that names other promises be
re-established at `insert tags k t`: the new promise takes no other promise's place.

Accessors.  Creation and the move hand out the model's children predicates and take them
back changed.  The caller runs `Obl.new` or `Obl.move` between the two halves, with the
parent's bill, wherever the machine keeps it.  The second half of a creation allocates the
until, so the registry never holds an obligation without its until.  Both halves run in one
update in front of one step, so no crash can fall between them.

The left side.  A promise's invariant holds `P` together with half of the assignment
(`docs/adequacy.md`, §4.4).  `promise_discharge_drop` is one model update and drops `P`.
`promise_discharge` and `promise_acc` open the promise's invariant and return `P` there.

The discharging resource.  A discharge records the goal's reading from any resource `R`
that guarantees it at the level `s`, and hands `R` back.

How a member uses them.

- Open with `registry_acc (Y.regN_subset hN)`, for `hN : ↑Y.N ⊆ E`, and take the cases live or
  dead.  In the live case work at the mask `E \ ↑Y.regN`; `Y.oblN_ndot_subset_diff hN k` gives
  the mask hypothesis of the discharges and of the read there.  Close with the link at the new
  tags: `insert tags k t` after a creation, `delete tags k` after a discharge.
- Around a step: call `promise_discharge` or `promise_acc` before the step, which opens the
  promise's namespace; after the step apply the rest, close the promise's namespace, then
  close the registry.
- After a discharge or a move away, the parent's bill keeps a stale entry, which the thread
  pays for until it is cleaned: `Th.carriers_erase_discharged` with the `Obl.discharged k`
  that the discharge returns, or `Th.carriers_resync` with `kids_lend`.
- A member that finds the registry dead can make no promise; its machine says what a dead
  thread does.

## 7. The crash

The killer holds `registry Y γ` and `members γ js`.  Its crashing step empties the registry
(`Lantana/Extensions/CrashRegistry/Crash.lean`).  The killer's fact `X` guarantees every goal at
the level `s` of the promises, `hX : ∀ t, ⊢ L.guarAt G s X (Y.goal t)`.  Three lemmas say what
happens:

| lemma | what it does |
|---|---|
| `crash_acc` | from `live Y γ tags` and `members γ js`: the nodes of the members with their children, the registry's halves of the promises' assignments with the promises' children, and the persistent parts of the promises |
| `crash` | in one model update: the whole forest is discharged with the killer's fact `X`, given back; the members' nodes end without children |
| `crash_nodes` | the members' emptied nodes are the nodes `Th.nodes tc φ` that the lifting lemma asks for, given `hφ : ∀ j, j < tc → φ j → j ∈ js`: every thread the step crashes is a member |

The killer's fact `X` serves as the discharging resource of every promise.  In ToyMach it is
"generation `g` is over".  The machine proves `hφ` from its state interpretation; the record
of the members being exact (§2), the members are the threads whose nodes the registry holds.

The left sides are dropped.  The crash discharges every promise at once, so it cannot
return a left side `P` (§6).  A resource that must survive a crash does not belong in the
left side of a promise of the group.  It belongs in an invariant that outlives the group.

On a step.  The step is lifted with `glwp_lift_step_nodes_si_late_owned`
(`docs/program-logic.md`, §3), whose tail, after the step, is

    fupd β d ∅ ∅ (stateInterp σ₂ … ∗
      mupd β d ∅ ∅ (Th.nodes tc φ ∗ (Th.nodes tc φ' -∗ mupd β d ∅ E (glwp … ∗ forks))))

Two lemmas handle the masks, so that the machine opens nothing by hand:

```lean
theorem crash_open (hN : ↑Y.N ⊆ E) :
    registry Y γ ⊢ members γ js -∗ L.fupdAt G E ∅
      iprop((Y.dead.pred G ∗ L.fupdAt G ∅ E emp) ∨
        ∃ tags, (Y.link tags).pred G ∗ crashing Y G E js tags)

theorem crash_close_si {X P W Q : iProp B GF} {E₁ E' : NSet Name} {tc : Nat}
    {φ : ThreadId → Prop} (hE₁ : ↑Y.oblN ⊆ E₁) (hX : ∀ t, ⊢ L.guarAt G s X (Y.goal t))
    (hφ : ∀ j, j < tc → φ j → j ∈ js) :
    crashing Y G E js tags ⊢ X -∗ Y.dead.pred G -∗
      L.fupdAt G E E₁ iprop(P ∗
        (X -∗ ([∗map] k ↦ _t ∈ tags, Obl.discharged k) -∗ W -∗ L.mupdAt G E₁ E' Q)) -∗
      L.fupdAt G ∅ ∅ iprop(P ∗ L.mupdAt G ∅ ∅ iprop(Th.nodes tc φ ∗ (W -∗ L.mupdAt G ∅ E' Q)))
```

`crash_open` opens the registry, takes what the crash needs, and brings the mask down to
empty.  It hands out `crashing Y G E js tags`, which the closing lemmas take after the step.  The
dead case is left to the caller, who refutes it with its own state: a group is not crashed
twice.

`crash_open` commits to the crash: after it, the registry can only be closed dead.  A killer
whose step always crashes the group applies it before the step (ToyMach's power cut).  A
killer whose step may also do something else applies it once the step is known, in the update
that follows the step's choice (the killer of `Lantana/Examples/CrashGroup/Killer.lean`, which may
give up).

The crash consumes the outer half `members γ js`.  A client that keeps this half in an
invariant gives the invariant a branch for the dead group, to close it after the crash.

`crash_close_si` applies to the whole tail.  `P` stands for the state interpretation and `W`
for the nodes the lifting lemma hands back.  The machine's own closing runs inside the
premise, from `E` to a mask `E₁` that still contains the promises' namespaces, and returns the
state interpretation.  The machine supplies `X` and the persistent dead state, both obtained by
its ghost updates at the step.  It gets back `X` and the discharged promises in the
continuation.  A machine that builds its state interpretation without its closings applies
`crash_close` to the tail's model update instead.

## 8. Response properties

The guarantee of §5 gives the response properties of a group by two lemmas on traces
(`Lantana/Extensions/CrashRegistry/Traces.lean`).  A trigger `T` and a goal `Q` are trace
properties, in practice predicates on the state, the events so far and the pool at a position.

```lean
theorem eventually_of_spec {G : Readings Expr State Event Tag}
    {T Q : TrProp (EventCfg Expr State Event)} (R : Tag → Prop)
    (hlink : ∀ tags, (G.linkSpec tags ∧ₜ T) ⊆ ⌜∃ k t, get? tags k = some t ∧ R t⌝ₜ)
    (hgoal : ∀ t, R t → G.goal t ⊆ Q)
    (hdead : (G.deadSpec ∧ₜ T) ⊆ ◇ₜ Q) :
    (G.spec ∧ₜ T) ⊆ ◇ₜ Q

theorem leadsTo_of_groups {ι : Type} (G : ι → Readings Expr State Event Tag)
    {T Q D : TrProp (EventCfg Expr State Event)} (C : ι → TrProp (EventCfg Expr State Event))
    (hD : (D ∧ₜ T) ⊆ ◇ₜ Q)
    (hC : ∀ i, ((G i).spec ∧ₜ C i ∧ₜ T) ⊆ ◇ₜ Q) :
    (□ₜ (D ∨ₜ ∃ₜ i, C i ∧ₜ (G i).spec)) ⊆ (T ⇝ₜ Q)
```

Both are stated on readings, so they apply where the adequacy theorem needs them, outside any
ghost state.  For a `Spec`, `spec Y` is `Y.toReadings.spec`.

`eventually_of_spec` is for one group at one position.  The client shows three things.  Where
the trigger holds, the link's reading registers a promise whose tag satisfies `R`.  The goal
of such a tag gives `Q`.  If the group is dead and the trigger holds, `Q` holds eventually;
often the goal `Q` includes the crash, and this case is immediate.

`leadsTo_of_groups` assembles the groups of a run, one at a time.  The premise is a formula
that holds always and gives, at each position, an escape `D` or the reading of the current
group `i`, with a condition `C i` that says which group is current.  The conclusion is
"`T` leads to `Q`".  For a machine with eras, `D` is "the power is off" and `C g` is "the
generation is `g`".

This is the pattern for "whenever triggered, eventually the goal or the crash" with
unboundedly many triggers: no obligation is created per trigger.  A promise is pending
whenever the trigger can hold, the link says so, and the until of that promise gives the goal.

## 9. Notes for a client

- The proof mode does not see through the fields of a concrete `Spec`: the meaning of
  `(eraSpec S g).dead` is not matched against `eraOver g`, nor that of `(eraSpec S g).link tags`
  against its conjunction.  A client states one `rfl` lemma for each field it uses
  (`eraSpec_dead`, `eraSpec_link_eq` and `eraSpec_layer_devPops` in ToyMach, `groupS_link` and
  `groupS_dead` in `Lantana/Examples/CrashGroup/Group.lean`) or small lemmas that produce the
  field (`eraSpec_link_insert_devPops`).
- In a `Spec` built on named readings, proving `guar_link` or `guar_dead` with `guarAt_state` or
  `guarAt_stateEvents` (which apply to `S.guarAt` as they stand, `docs/adequacy.md`, §2) against
  the projection `(eraReadings g).linkSpec tags` exhausts the elaborator's budget.  Unfold the
  readings first (`dsimp only [eraReadings]`, as in `guar_eraLink`) or give the rule its
  predicate explicitly.
- `alloc` takes the `Spec` before the registry's names exist.  So a link cannot mention the
  registry's own records; it can mention the client's ghost state.
- A discharging resource must guarantee the goal wherever it is owned.  A persistent
  resource is owned for ever, so a goal that speaks of the live group needs a disjunct that
  holds after the crash (in ToyMach, "or generation `g` is over").
- Two clients to read: ToyMach's eras, at a signature (`Lantana/ToyMach/System/EraRegistry.lean`,
  `Lantana/ToyMach/System/EraCut.lean`), with fixed members and the killer holding their record;
  and `Lantana/Examples/CrashGroup/`, with members that leave and their record in a shared
  invariant (`memInv`).

## 10. The bookkeeping

`Wf js R C l` relates the members `js`, the map `R` of the promises' records, the map `C` of
the nodes' children's records and the log `l`: the children recorded below a node are
registered promises whose recorded parent is that node, and conversely; a promise has a node
exactly when it is registered; a thread has a node exactly when it is a member; every
registered promise is in the log.  It gives the three side conditions of the forest rule
`Obl.discharge_forest_threads` (`Wf.thread_kids_subset`, `Wf.obl_kids_subset`, `Wf.covered`),
and each operation preserves it (`Wf.insert_promise`, `Wf.delete_promise`, `Wf.move`,
`Wf.insert_thread`, `Wf.delete_thread`).  A client does not see `Wf`.

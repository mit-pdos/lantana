# Temporal formulas and adequacy

Temporal formulas are propositions whose truth shows on the trace: an invariant that always
holds, an obligation that holds `P` until `Q`.  This note describes how they are registered, what
a guarantee `P ⊨ₜ[s] G` is, the atoms that read the state and the events of a run, how the
adequacy proof reads the formulas off a run, the rules that discharge untils, the structure of
the adequacy proof, and the crash test.  Configurations, the step of `lWP` and the lifting lemmas
are described in `docs/program-logic.md`; the obligation model, the nodes of crashed threads and
the rounds of a step in `docs/model.md`; traces, schedules and fairness counters in
`docs/temporal.md`.

The trace layer is stated over the interface of the logic (`docs/program-logic.md`, §2.2), at a
level order `Lv` (`Level`, `Lantana/Prelude/Level.lean`): a well-founded linear order with a
least element and successors.  Levels order the evidence of the trace layer and restrict no
resource.  In the tower the levels are the ranks of the world, the ordinals (`Level.ofRank`,
`Lantana/BaseLogic/Ranks/Level.lean`), and the forms at the rank of a content are in the modules
of the same names under `Lantana/Trace/Ranks/`.

| module | contents |
|---|---|
| `Lantana/Trace/TemporalFormula.lean` | the registry state, the temporal formulas at a level, `mupd_read` (§1) |
| `Lantana/Trace/Guarantee.lean` | guarantees, records, bundles, the one-step property (§2) |
| `Lantana/Trace/GuaranteeRules.lean`, `Lantana/Trace/StateAtom.lean` | the rules of guarantees, the state atoms (§2, §2.1) |
| `Lantana/Trace/GuaranteeRec.lean` | the guarantees of fixpoints of trace properties (§1) |
| `Lantana/Trace/TemporalFormulaRun.lean` | the check `reg_check`, the loops, the guarantees of the formulas (§3) |
| `Lantana/Trace/GuaranteeInfer.lean` | the inference of guarantees at a level (§3) |
| `Lantana/Trace/TemporalFormulaRules.lean` | the rules of the formulas (§4) |
| `Lantana/Trace/Adequacy/Temporal.lean`, `Lantana/Trace/Adequacy/Safety.lean` | the adequacy theorems (§5.1, §5.5) |
| `Lantana/Trace/Adequacy/Alloc.lean` | the ghost state that adequacy allocates (§5.2) |
| `Lantana/Trace/Adequacy/RunStep.lean` | one step of the run, `run_step` (§5.3) |
| `Lantana/Trace/Adequacy/Step.lean` | the witnesses of a step, the measures, active owners (§5.4) |
| `Lantana/Trace/Knowledge/Record.lean` | the records as a stratified knowledge (§2) |
| `Lantana/Trace/Ranks/*.lean` | in the tower: the guarantee at the rank of a proposition, the short forms of the formulas and their ranks, their rules and inference, guarantees stored by name, adequacy for a resource of a rank |
| `LantanaTest/Events/` | a language whose steps emit events, verified end to end (§2.1) |
| `LantanaTest/Crash/` | a language whose threads crash, verified end to end (§6) |
| `LantanaTest/CrashGroup/` | the same on the crash registry (§6.1) |

## 1. The registry and the temporal formulas

The registry (`Lantana/ProgramLogic/TemporalRegistry.lean`) is an append-only list of entries,
each tagged with a position of the history: a marker for each check of the adequacy proof
(`RegEntry.mark`), a registered always (`.always s N G`), a registered until
(`.until s N k G₁ G₂`), or a record (`.record s G`).  An entry is first-order: it holds a level
`s`, a namespace, an obligation and trace properties, so that every use of the entry agrees on
them.  `regIdx j p e` says that `e` is the entry `j` of the registry, registered at the position
`p`.  The temporal layer is interpreted by the registry state with the base of the registry
(`regTemporalInterp`, `regStateFull`); the registry state `regState` interprets each entry by
`regEntryInterp` (`Lantana/Trace/TemporalFormula.lean`):

    def regEntryInterp : Nat → RegEntry Lv (EventCfg Expr State Event) → PROP
      | _, .mark => iprop(True)
      | _, .always s N G => iprop(∃ c : K, invL N c ∗ (DecGS.dec c ⊨ₜ[s] G))
      | _, .until s N k G₁ G₂ => iprop(∃ (P : PROP) (c : K)
          (_ : Stored (Obl.content k P (untilDischarged s k G₂)) c),
          Obl.inv N k P (untilDischarged s k G₂) ∗ (P ⊨ₜ[s] G₁))
      | p, .record s G => record s G p

An always entry holds the invariant of a label and the guarantee at `s` of what the decoder reads
the label as; an until entry holds the obligation invariant of a content stored under a label and
the guarantee at `s` of its left side; a record entry holds the record itself (§2).  The program
logic threads this state, so registering an entry is a ghost update (`reg_register`; the class
`TemporalRegister_gen`, at a world `TemporalRegister`, is a temporal layer that registers).
The registry state is never the body of an invariant, so nothing it holds needs a rank
(`docs/history/lantana/port-redesign.md`, R4).

The formulas are stated at an explicit level `s`, over a content stored under a label:

- `alwaysIGuarAt s N P G`, for `[Stored P c]`, is the invariant `inv N P` with the handles of two
  entries registered at one position `p`: `.always s N G`, whose interpretation holds the
  guarantee of the content, and `.record s G`, the record of `G` at `p`.
- `untilIGuar s N k q P Q G₁ G₂`, "`P` until `Q` on `k`", is the fraction `q` of the user's half
  of the assignment of `k`, the validity of the guarantee `⊢ Q ⊨ₜ[s] G₂`, and the persistent part
  `untilIGuarPers s N k P G₁ G₂`: the handles of `.until s N k G₁ G₂` and of `.record s G₁` at the
  registration position, the obligation invariant `Obl.inv N k P (untilDischarged s k G₂)`, and
  the state of `k` at the registration.  The invariant holds `P` and half of the assignment of `k`
  while `k` is live and, once `k` is discharged, `untilDischarged s k G₂`: the event of the
  discharge and the handle of the record of `G₂` registered at the discharge.
- `untilIDoneGuar s k Q G₂` is a fulfilled until: `Q`, the discharge of `k` and the validity of
  `⊢ Q ⊨ₜ[s] G₂`.  Nothing is registered.

The formulas are irreducible, with unfolding lemmas (`alwaysIGuarAt_unfold`,
`untilIGuar_unfold`, …).

**The short forms in the tower** (`Lantana/Trace/Ranks/TemporalFormula.lean`).  A content of rank
`s` is stored under its own representative, the level of a formula is the rank of its content,
and the short forms read their contents by the canonical property `TrProp.canon` (§2).  A formula
has the rank of the handle of its invariant (`docs/program-logic.md`, §2.2).

- `alwaysIGuar N P G` is `alwaysIGuarAt s N P G` for `[HasRank P s]`, `alwaysIAs N P V` reads `P`
  as `TrProp.canon V`, and `alwaysI N P` is `alwaysIAs N P P`.  They have rank `Rank.succ s`
  (`alwaysI_hasRank`).
- `untilI N k q P Q`, for `P` of rank `r` and `Q` of rank `r'`, is
  `untilIGuar (Rank.max r r') N k q P Q (TrProp.canon P) (TrProp.canon Q)`, of rank
  `Rank.succ (Rank.max r r')` (`untilI_hasRank`).  `untilDischarged s k G₂` has rank zero.
- `finallyI N k q Q` is `untilI N k q True Q`, of rank `Rank.succ r'`.
- `untilIDone k Q` is `untilIDoneGuar r' k Q (TrProp.canon Q)`, of rank `r'`.

A reading that is a fixpoint of trace properties, `TrProp.gfp` or `TrProp.lfp`, is guaranteed
through its body (`Lantana/Trace/GuaranteeRec.lean`): `guarAt_gfp_coind` and `guarAt_gfp_canon` by
coinduction, `guarAt_lfp_rank` by a ranking indexed by `Fuel`, and `guarAt_lfp_fold` by one
unfolding; in the tower `guar_gfp_coind`, `guar_gfp_canon`, `guar_lfp_rank` and `guar_lfp_fold`.

Where the world has saved propositions in its ghost state at the ranks
(`[GhostIn (GNamed (Over GF.U SavedF)) GF.F]`), a formula can be stored by name with its
guarantee (`Lantana/Trace/Ranks/GuaranteeSaved.lean`): `savedGuar γ P G` is the saved proposition
`P` at the name `γ` with the validity of `P ⊨ₜ G`, one rank above `P`; `savedGuar_alloc`
allocates it by a fancy update, and two at one name agree on `P` (`savedGuar_agree`).
`requestMapInv s γm G` is a ghost map of such names, one per request, for formulas of rank `s`
chosen at run time (`guar_requestMap`, `requestMap_alloc`).  The closed worlds of the examples
hold no saved propositions, so the test is at a world of its own (`savedSig`,
`LantanaTest/GuaranteeSaved.lean`).

Allocation records the content at the current position, so it reads the history and the model:
`mupd_read` is a model update that reads both, at any view, and updates the registry state
(`mupd_read_fupd` has fancy updates around the reading).

## 2. Guarantees and records

A guarantee `P ⊨ₜ[s] G` (`guarAt s P G`, `Lantana/Trace/Guarantee.lean`) says that whenever `P`
holds, the rest of the execution satisfies the trace property `G`, recorded at the level `s`;
adequacy concludes `G`.  (A trace property, `TrProp (EventCfg Expr State Event)`, is a predicate
on traces; `docs/temporal.md`.)  It is persistent: at a position `n`, `P` with the history and the
model gives the record of `G` at `n` at the level `s`:

    def guarAt (s : Lv) (P : PROP) (G : TrProp (EventCfg Expr State Event)) : PROP :=
      iprop(□ ∀ (h : List (HistEntry Expr State Event)) (n : Nat) (σ : State) (tp : ThreadPool Expr)
          (m : List MEvent) (i : Nat) (Ω : Obligations) (W : Witnesses)
          (FW : FairWitMap (Idx × FairWitness)) (tc : Nat) (crashed : ThreadId → Prop),
        historyInterp h n σ tp ∗ modelInterp m i Ω W FW n tc crashed ∗ P -∗ record s G n)

It takes the model at any view, since guarantees are used inside model updates, which see the
model at any view; between steps the adequacy proof keeps the model at the view of the
configuration, its thread count and its crashed threads.  In the tower, `P ⊨ₜ G` (`guar P G`,
`Lantana/Trace/Ranks/Guarantee.lean`) is the guarantee at the rank `s` found for `P`
(`HasRank P s`), by definition (`guar_eq_guarAt`).

A record `record s G n` says: for any running system `Sys : SysT` (a resource indexed by the
position and the configuration) with the one-step property at the level `s`, `sysStep s Sys`,
that gives the records registered below `s`, given the bundle of the check at `n`, the facts
about the step from `n` and the system at `n + 1`, a fancy update gives `G ⟨n, τf⟩`.  A record is
eliminated after the step from `n`, not before, because it may be written during step `n`, in
the model update before the step (when an until is discharged, for example), too late for the
check at `n` to certify it.  With the system at `n`, a record is eliminated by stepping first
(`record_elim_step`).

The check at `n` at the level `s` (§3) gives the bundle `bundle s l n τf`: a prefix `l` of the
registry that ends with the marker of `n`, with the certificate of each entry (`cert`).  The
certificate of an always or an until of level below `s` is a fact about the run at `n`: the
reading of the always; for the until, its left or right reading or, if its obligation was
discharged at a position `n' < n`, the event of that discharge.  Entries of level `s` or more,
markers and records are not certified.  A registered formula is so certified at every position
after its registration, while its content stays in its invariant.

The one-step property `sysStep s Sys` says: from the system at `n`, with the history and the
model at the view of the configuration, a fancy update gives the bundle of the check at `n` at
the level `s` and, after the step, the system at `n + 1` with the facts about the step.  The
physical step `physStep Sys` is the same without the bundle.  The facts are pure facts about the
run `τf : Nat → EventCfg Expr State Event`, a sequence of positions, each a configuration with the
events of the step into it (`docs/program-logic.md`, §1), which the adequacy proof threads along
it (`FairRunAt`):

- `schedule sched ⟨0, τf⟩` and `schedCounters sched γ ⟨0, τf⟩`: the schedule and the fairness
  counters that the proof chooses (`docs/temporal.md`, §3.6).  They are trace properties of the
  run from position `0`, read at `n` through `schedule_iff` and `schedCounters_iff`.
- `OWitInvLb (fairMeasure (γ n)) Ω W`: the witnesses are bounded below by the fair-scheduler
  measures of the current counters.
- `Fairness.Assumptions.counters δ` of the run's configurations, `Trace.map EventCfg.cfg ⟨0, τf⟩`,
  and `FairInvLb (fun f => δ f n) FW`: counters of the declared fairness assumptions along the
  run, and the fairness witnesses bounded below by them (`docs/fairness.md`, §5).
- `HistTrace h τf`: the ghost history is a prefix of the run, entry by entry: each entry has
  the configuration and the events of the position with its index.  So a history that reaches
  position `n` has the events so far of the run at `n` (`HistTrace.histEvents_eq`).
- Across a step, `OblStep γ n Ω Ω'`: the obligations go down in the order of adequacy
  (`Obligations.le`: no fuel goes up, and a discharged obligation stays discharged), and the
  measure of every assigned obligation drops (`ObligationsDrop`, §5.4).

The record is defined by well-founded recursion on the level (`recordBody`, `record_eq`,
`record_unfold`):

    def record : Lv → TrProp (EventCfg Expr State Event) → Nat → PROP :=
      WellFounded.fix (C := fun _ => TrProp (EventCfg Expr State Event) → Nat → PROP)
        Level.lt_wf recordBody

The body at `s` asks that the system give the records registered below `s` (`readsWith s R Sys`,
which `reads s Sys` is at `R` the records themselves).  The certificate of an entry of level
`s' < s` comes from a record of level `s'` registered with it, which the system gives, so the
one-step property is proved at every level by a well-founded induction on levels
(`sysStep_sysOf`, §3).  The records are the stratified knowledge of their body
(`record_eq_knownStrat`, `Lantana/Trace/Knowledge/Record.lean`).  The updates of the one-step
property and of the records may open every invariant, at the decoder of the development
(`[DecGS PROP K]`; in the tower `[InvGS GF]`, `docs/program-logic.md`, §2.2).

`TrProp.canonAt s Q` is the canonical property guaranteed by `Q` at the level `s`, the strongest:
the meet of all the trace properties that `Q` validly guarantees at `s` (`guarAt_canon`,
`TrProp.canonAt_le`).  In the tower `TrProp.canon Q` is it at the rank found for `Q`
(`guar_canon`, `TrProp.canon_le`).

The rules of guarantees come at one level (`guarAt_sep`, `guarAt_or`, `guarAt_mono`, …), with no
side condition (`Lantana/Trace/GuaranteeRules.lean`), and a guarantee moves up a level by
`guarAt_mono_rank`.  Their forms at the rank found (`guar_sep`, `guar_or`, `guar_mono`, …,
`Lantana/Trace/Ranks/GuaranteeRules.lean`) are corollaries, where the ranks of the parts must be
compared.

### 2.1 The atoms: the state and the events so far

Two atoms read a run (`Lantana/Trace/StateAtom.lean`).  `TrProp.stateEvents φ` holds at a
position when `φ` holds of the state, the events so far (`Trace.events`) and the pool.
`TrProp.state φ` is the case of a `φ` that ignores the events.  A property about what a run has
emitted is so a property of a prefix of the run, and no cumulative list is kept in the state.

A resource guarantees an atom when, with the state interpretation, it determines the predicate
(`Lantana/Trace/GuaranteeRules.lean`):

    theorem guarAt_stateEvents {s : Lv} (φ : State → List Event → ThreadPool Expr → Prop)
        (P : PROP) (hφ : ∀ σ es tp, stateInterp σ es tp ∗ P ⊢ ⌜φ σ es tp⌝) :
        ⊢@{PROP} P ⊨ₜ[s] TrProp.stateEvents φ

`guarAt_state` is the same rule for a predicate without the events, and `guar_stateEvents` and
`guar_state` are their forms at the rank found.  The classes `StateEventsFact P φ` and
`StateFact P φ` state the hypothesis for instance search (`guarAt_stateEventsFact`,
`guarAt_stateFact`), and they are defined with the guarantees so that a language can give its
instances without the rules.  The state interpretation receives the events so far from the ghost
history (`docs/program-logic.md`, §2), which is how `P` and it can say anything about them.

**An implication under a state atom.**  The implication `→ₜ` (`TrProp.imp`) reads its
antecedent on the trace, and a guarantee weakens to any antecedent (`guarAt_imp_weaken`).
`guarAt_imp_state` and `guarAt_imp_stateEvents` serve an antecedent that is a state atom: the
state at the position decides it, and where it holds the resource must guarantee the consequent.

    theorem guarAt_imp_state {s : Lv} (φ : State → ThreadPool Expr → Prop)
        {G : TrProp (EventCfg Expr State Event)} (P Q : PROP)
        (hφ : ∀ σ es tp, φ σ tp → stateInterp σ es tp ∗ P ⊢ stateInterp σ es tp ∗ Q) :
        (Q ⊨ₜ[s] G) ⊢ P ⊨ₜ[s] (TrProp.state φ →ₜ G)

In the tower, `guar_imp_state` asks that the rank of `Q` be at most that of `P`
(`hrs : r ≤ s`), since the guarantee of `Q` is raised to the rank of the guarantee of `P`
(`guarAt_mono_rank`).  With an `alwaysI` this states "always, if triggered then eventually the
goal", for a content that holds the promise only where a ghost fact says triggered.

The proof reads the predicate now, from the history interpretation, and pins the whole history
by the snapshot of a prefix (`histLb`).  After the step the snapshot is a prefix of the new
history, which matches the run (`HistTrace`), so the pinned history has the configuration of
the position and the events so far of the run there.

`LantanaTest/Events/` verifies end to end a language whose steps emit events: the language with
its state interpretation, the step rule on a counter, and a property of the events so far, read
with `TrProp.stateEvents`.

## 3. Certification, and reading the formulas off a run

At every position `n`, the one-step property at the level `s` runs the check `reg_check`: it
certifies every entry (`certify_entries`) and appends the marker of `n` to the registry
(`regAuth_append`).  `cert_of_entry` certifies an always or an until of level `s' < s`: it opens
the invariant of the entry, applies the guarantee held with the entry to the content, keeping the
resources, closes the invariant, and eliminates the record of level `s'` with the system at `n`
by the one-step property at `s'`.  For a discharged until, the certificate is the event of the
discharge or, for a discharge at `n`, the record of the right reading registered at the
discharge, which the system gives (`regIdx_record_elim_sysOf`).  The check gives the bundle for
`n` and the registry state back.  The running system `sysOf Rest` is the registry state and a
resource `Rest`; it gives the registered records (`reads_sysOf`), and `sysStep_sysOf` proves its
one-step property at every level from its physical step, by well-founded induction on the level:
the check at `s` uses the one-step property at the levels below `s`.

A registered formula is read off a run for any system with the one-step property at a level `t`
above the level `s` of its entry, so that the bundles certify its entry.  The loops take the
certificate of the entry from the bundle of the position (`bundle_always_cert`,
`bundle_until_cert`); at the position of the registration, after the check, the record registered
with the entry serves instead.  After the step, a record is eliminated against the system at
`n + 1`.

- `always_run`: by induction on the number `k` of steps, from any position `m` after the
  registration, the system reaches `m + k`, where the check certifies the entry.
  `always_record` gives the record of `□ₜ G` at every position from the registration on.
- `until_run`: by well-founded induction on the measure of the obligation `k`, assigned at a
  position `m` after the registration, the strong until of the readings at `m`.  The
  certificate tells which formula holds at `m`.  If the step from `m` discharges `k`, the
  record of the right formula registered at the discharge, at `m` or at `m + 1`, ends the until
  (`until_run_discharged`).  Otherwise the loop goes on at `m + 1` with a lower measure, since
  the measure of every assigned obligation drops across a step (`OblStep`).  `until_record`
  gives the record of `G₁ Uₜ G₂` at a position at which `k` is assigned.

The guarantees of the formulas, in `Lantana/Trace/TemporalFormulaRun.lean`, start these loops.
They hold at any level `t` above the level of the formula, which is what lets the one-step
property at that level certify the formula's own entry, and they are valid: the guarantee of the
content is in the registry.

- `guarAt_alwaysIGuarAt`, `⊢ alwaysIGuarAt s N P G ⊨ₜ[t] □ₜ G` for `s < t`: the entry and the
  record of the registration give the record at `n` (`always_record`).
- `guarAt_untilIGuar`, `⊢ untilIGuar s N k q P Q G₁ G₂ ⊨ₜ[t] (G₁ Uₜ G₂)` for `s < t`: the user's
  share shows that `k` is assigned at `n`, and `until_record` gives the record from the entry,
  the invariant, the record of the registration and the state of `k` at `n`.
- `guarAt_untilIDoneGuar`, for `s ≤ t`: a done until guarantees the until of any left reading, by
  its right formula, without a run.

Their forms in the tower (`Lantana/Trace/Ranks/TemporalFormulaRun.lean`) are at the rank of the
content: `guarAt_alwaysI`, the forms from a valid guarantee of the contents
(`guarAt_alwaysI_valid`, `guarAt_untilI_valid`, …), and each also at the rank found for the
formula (`guar_alwaysIGuar`, `guar_alwaysI_valid`, …).  The classes `GuarOfAt s P G` and
`IntoGuarAt s P G` (`Lantana/Trace/GuaranteeInfer.lean`) infer the guarantee at the level `s`
from the shape of `P`; the instances of the formulas, in
`Lantana/Trace/Ranks/GuaranteeInfer.lean`, take the rank comparisons as `RankLe` side conditions
(`docs/history/lantana/port-without-step-indexing.md`, §4).  A formula has the rank one above
its content, so `Rank.lt_succ _` discharges the rank premise:
`guar_alwaysI_valid (Rank.lt_succ _)`.

## 4. The rules of the formulas, and discharging untils

The rules are those of the paper (`docs/paper-correspondence.md`, §4), stated at a level for given
readings (`Lantana/Trace/TemporalFormulaRules.lean`, `alwaysIGuarAt_…` and `untilIGuar_…`) and,
in the tower, for the short forms (`Lantana/Trace/Ranks/TemporalFormulaRules.lean`).  Access:
`alwaysI_acc` and `untilI_acc`, with instances so that `iinv` opens an `alwaysI` like an
invariant.  Allocation: `alwaysI_alloc`; `alwaysI_register` for an existing invariant;
`untilI_init` on an obligation held in full; `untilI_alloc`, which creates the obligation below a
parent, adds it to the parent's bill and lets the formulas be chosen once `k` is known;
`untilIDone_init` for an until fulfilled at once.  Discharge: `untilI_discharge` and
`untilI_discharge_done`, which open the invariant, give the left formula `P`, and discharge `k`
in a model update before the invariant is closed; `untilIGuar_discharge_mupd`, which discharges
in one model update and gives `P` back with `Q`; and `finallyI_discharge`, whose left formula is
`True`.  Then `untilI_discharged_false` and the fractions, `untilI_frac_split` and
`untilI_frac_add`.

### 4.1 Discharging an until with its invariant open

The rules above discharge an until inside its own invariant.  A thread whose step crashes
another must discharge the other's obligations in the model update inside the physical round,
which runs at the empty mask against the new configuration (`docs/program-logic.md`, §3;
`docs/activity.md`, §3).  The invariants are then opened before the step and closed after it:

- `untilIGuar_acc_assigned` opens the invariant of an until held in full (`q = 1`).  It gives the
  content with the whole assignment of `k`, the validity of the guarantee of the right formula,
  and a closing that takes the content back, discharged or not, after which the half of the
  assignment kept rebuilds the until.
- `untilIGuar_record_discharged` registers the record of the right formula of a discharged
  obligation at the current position, from `Q ⊨ₜ[s] G₂` and `Q`, which is given back: the rule
  takes from `Q` only the record, which is persistent.  The record is at the level `s` of the
  until.  A caller that holds a stronger resource `X`, still needed afterwards, weakens the
  guarantee to `X ⊨ₜ[s] G₂` first (`guarAt_mono`) and applies the rule at `X`, which gives `X`
  back.
- `untilIGuar_discharge_opened` discharges `k`, a childless child of a parent `p`, at any mask,
  with `Q`, given back, and gives the content that closes the invariant.

### 4.2 Sets and forests of untils

The number of obligations to discharge need not be known.

- `untilIGuar_acc_assigned_set` opens the invariants of a finite set `S` of untils held in full,
  whose namespaces may depend on the obligation, are pairwise disjoint and avoid a mask `E'`, to
  which it opens.  One closing takes all the contents back.
  `untilIGuar_acc_assigned_set_ndot` is the case of the namespaces `N₀.@k`, opened to
  `E \ ↑N₀`.
- `untilIGuar_record_discharged_set` registers the records of a set of discharged obligations
  from one resource `X`, given back, and a wand `X -∗ Q k` for each obligation `k`.  The wands are
  in the big separating conjunction with the rest of the data of each obligation, so every
  obligation may have its own reason why `X` gives its right formula.  At a crash, `X` is the
  fact that the thread is crashed.  When a lemma gives every right formula from `X`,
  `OblIds.bigSepS_wand_intro` builds the wands.  The rules of one obligation take `Q` itself;
  these take `X` and the wands, because one resource serves every obligation and a reason may
  own a resource, which a weakening of the guarantees would not allow (`guarAt_mono` asks for a
  persistent implication).
- `untilIGuar_discharge_opened_forest` discharges a forest in one model update: every obligation
  of `S`, with its whole assignment, where `S` is closed under children (`kids`) and hangs below
  the roots `ps`.  It rests on `Obl.discharge_forest` (`docs/model.md`, §6) and leaves each
  root with its children outside `S`.  It takes `X` and the wands as
  `untilIGuar_record_discharged_set` does.  `…_all` is the case where the roots end without
  children, and `…_threads` the case of thread roots, which end at `thKids j ∅`.

The `untilI` and `finallyI` forms of these rules take no guarantee, since a formula guarantees
its canonical reading (`guar_canon`); their forms for one obligation therefore serve `Q` itself,
and a caller with a stronger resource uses the `untilIGuar` form.  The `untilIGuar` forms get
the guarantee `Q ⊨ₜ[s] G₂` from the opening.  The left formulas of `finallyI`s are `True`, so
`finallyI_acc_assigned_set` gives the assignments alone.

### 4.3 Ranks in the rules

The rules at a level compare no levels.  In the tower, a rule on an until names the ranks of its
sides, `P` of rank `r` and `Q` of rank `r'`, and the rank `m` of its content, found by instance
search (`[RankEq (Rank.max r r') m]`).  A rule that registers the record of a right formula asks
the rank of that formula to be at most the level of the record (`hs : r' ≤ s` in
`untilI_record_discharged`, `untilI_record_discharged_set` and the forest forms), since a
guarantee is raised to a higher level and never lowered.

### 4.4 The share and the persistent part

An until `untilIGuar s N k q P Q G₁ G₂` is a share `Obl.assigned k q.half` of the obligation's
assignment, the validity of the guarantee of `Q`, and a persistent part,
`untilIGuarPers s N k P G₁ G₂`, which holds the obligation's invariant and the registered
entries.  The rules above are stated on the whole.  A library that keeps the share in one place
and the persistent part in another, as the crash registry does (`docs/crash-registry.md`), uses
the rules on the two pieces:

| rule | what it does |
|---|---|
| `untilIGuar_split`, `untilIGuar_join` | take the until apart and put it together |
| `untilIGuarPers_acc_assigned` | opens the invariant from the persistent part and any share, which rules out the discharged state: the invariant's half of the assignment and `P`, with the share given back |
| `untilIGuarPers_acc` | reads `P`: the share is given back, with `P` and the closing |
| `untilIGuarPers_discharge_drop` | discharges `k` in one model update from the persistent part, the user's half and the children; `P` is dropped |
| `untilIGuarPers_discharge` | opens the invariant, which gives `P`, and discharges `k` in a model update before the invariant is closed |
| `untilIGuarPers_acc_assigned_set_ndot` | opens the invariants of a set of untils with the namespaces `N₀.@k`; the left formulas are dropped |
| `untilIGuarPers_discharge_forest_threads` | discharges a forest below threads in one model update, from one resource `X` that guarantees every right reading |

The two discharges differ in their shape.  `untilIGuarPers_discharge_drop` is a single model
update and drops `P`.  `untilIGuarPers_discharge` returns `P` when it opens the invariant, and
the discharge comes after, in a model update inside the opening.

In every discharge the right formula is recorded from a resource `R` of the caller's choice
with `R ⊨ₜ[s] G₂` at the level `s` of the until, not from `Q` itself.  At a crash, `R` is the
killer's fact.

## 5. The adequacy proof

### 5.1 The theorems

`lwp_adequacy_temporal_at` (`Lantana/Trace/Adequacy/Temporal.lean`), Theorem 1, holds at any
model of the interface whose fancy updates are sound (`[SoundG PROP]`) and at any level order
`Lv`: let `G` and `R` be trace properties with `G ⊆ R`.  Suppose that, for every allocation of
the temporal ghost state, the user can give, from the pieces of the initial threads and the
counts of all declared fairness assumptions at `0` (`Fair.counts fun _ => some 0`), under a model
update, a level `s` and a resource `P` with `P ⊨ₜ[s] G` and, from `P`, the `lWP`s of the initial
threads:

    |={⊤}=>m ∃ (s : Lv) (P : PROP), (P ⊨ₜ[s] G) ∗ P ∗
      (P -∗ |={⊤}=>m [∗list] j ↦ e ∈ tp, lWP e @ j; ⊤ {{ lwp.liftTerm j Ψ }})

Then every run `τ` whose position `0` has the initial configuration (`(τ.seq 0).cfg = (tp, σ)`),
which is a behavior on which the threads are fairly scheduled (`fairScheduling`) and whose
configurations satisfy the declared assumptions (`Fairness.Assumptions.hold (τ.map EventCfg.cfg)`),
satisfies `R`.  The run is a run with events: `isBehavior` and `fairScheduling` are those of the
thread system of runs, in which a thread's step emits exactly the events recorded at the next
position.  The events that the run records at position `0` are not constrained and are never
read.

`lwp_adequacy_temporal` (`Lantana/Trace/Ranks/Adequacy/Temporal.lean`) is the form in the tower:
the user gives a resource of some rank, `∃ (s : GF.I) (P : IPropAt GF s), (P.1 ⊨ₜ G) ∗ P.1 ∗ …`,
and its premise is a case of the premise of `lwp_adequacy_temporal_at` (`premise_of_premiseAt`).
The rank is part of the premise because the guarantee `P ⊨ₜ G` is at the rank of `P`.

The ghost state is allocated inside the proof, so the premise quantifies over its instances,
`∀ [ModelGS_gen Idx GS] [TemporalGS_gen Expr State Event Lv GS], …` (in the tower
`∀ [ModelGS_gen Idx GF.G] [TemporalGS_gen Expr State Event GF.I GF.G], …`), and a proof of it
starts with `intro _ _`.  The user then chooses the state interpretation (after allocating the
language's ghost state) and proves it at no events, `stateInterp σ [] tp`, the postcondition of
the forked threads and the postconditions of the initial threads.  The pieces of an initial
thread `j` are its empty bill `thCarriers j ∅` and, if it is not crashed, its running handle and
empty children `thActive j ∗ thKids j ∅`; the model holds the node of a crashed one
(`docs/model.md`, §4).  `init_threads_of_not_crashed` gives the plain list when no initial
thread is crashed.

`lwp_adequacy_safety_gen` (`Lantana/Trace/Adequacy/Safety.lean`) assumes the same without the
guarantee, with a postcondition of an initial thread `j` that implies `Φ j`, and concludes
Iris-style safety on the same behaviors: no thread of the pool is ever stuck, and `j`, once a
value `v`, satisfies `Φ j v`.

One premise serves both.  `lwp_adequacy_temporal_safety_at` takes the premise of the temporal
theorem with the pure consequence of the postcondition of `j`, and concludes
`R τ ∧ safetyIris j Φ τ`.  `lwp_adequacy_temporal_notStuck_at` takes exactly the temporal premise
and a nonempty pool, and concludes `R τ` and that no thread is ever stuck: the form for a
language without values.  Their forms in the tower are `lwp_adequacy_temporal_safety` and
`lwp_adequacy_temporal_notStuck` (`Lantana/Trace/Ranks/Adequacy/Safety.lean`).

Each has a form that asks for the state interpretation late, with `_si_late` in its name
(`lwp_adequacy_temporal_si_late_at`, `lwp_adequacy_safety_si_late_gen`,
`lwp_adequacy_temporal_si_late`, …).  The others ask for `stateInterp σ [] tp` first and hand the
pieces and the counts after it.  A state interpretation that holds them, such as a ledger with
every thread's bill, cannot be given in that order.  The late forms hand the two first: the
premise is

    pieces -∗ Fair.counts (fun _ => some 0) ={⊤}=∗ ∃ SI …, stateInterp σ [] tp ∗ |={⊤}=>m …

The others are their corollaries.  ToyMach's `toy_adequacy_at`
(`Lantana/ToyMach/Ranks/World.lean`, `docs/toymach.md`) applies
`lwp_adequacy_temporal_notStuck_si_late_at`.

The tower's theorems take the world `GF` and the instances at its first-order ghost signature
(`[TemporalGpreS_gen Idx Expr State Event GF.I GF.G]`, a premise over
`∀ [ModelGS_gen Idx GF.G] [TemporalGS_gen Expr State Event GF.I GF.G]`); the classes at a world
(`TemporalGpreS Idx Expr State Event GF`, `ModelGS Idx GF`, `TemporalGS Expr State Event GF`,
`docs/history/lantana/port-redesign.md`, §7.1) are abbreviations of these, so a user's
instances apply.  The safety theorems of the common part, which take `PROP`, are named with the
suffix `_gen` (`lwp_adequacy_safety_gen`, `lwp_adequacy_safety_si_late_gen`,
`lwp_adequacy_safety_dec_late_gen`); their forms at a world have the plain names
(`Lantana/Trace/Ranks/AtWorld.lean`): `lwp_adequacy_safety` and `lwp_adequacy_safety_si_late`
with `{GF : WorldSig} [InvGS GF]`, `[TemporalGpreS Idx Expr State Event GF]` and a premise over
`∀ [ModelGS Idx GF] [TemporalGS Expr State Event GF]`, and `lwp_adequacy_safety_dec_late`
without `[InvGS GF]`, whose premise chooses the invariant state of the world after basic updates
(`⊢ |==> ∃ I : InvGS GF, …`, below).  The conclusion does not mention the world, so a call
names it, as the examples do with `lwp_adequacy_safety (GF := ExGF)`.  Soundness at a world is
`fupd_soundness_emp GF` (`Lantana/BaseLogic/Ranks/AtWorld.lean`), with the general form
`fupd_soundness_emp_gen`.

Each of the theorems of `Lantana/Trace/Adequacy/`, and the tower's
`lwp_adequacy_temporal(_si_late)`, has a form that chooses the decoder late, with `_dec_late` in
its name (`lwp_adequacy_temporal_at_dec_late`, `lwp_adequacy_safety_dec_late_gen`, …).  It takes no
decoder; after the ghost names of the model and of the temporal layer, its premise makes basic
updates (the language's ghost names, for instance), then chooses the decoder, and continues with
the fancy update at it:

    ⊢ |==> ∃ D : DecGS PROP K, (letI := D; |={⊤}=> ∃ SI …, …)

(in the tower `∃ I : InvGS GF`).  Nothing in the models forces the decoder first: a basic update
does not touch the registry of invariants, and the initial world satisfies world satisfaction at
every decoder, so soundness holds with the decoder chosen after a basic update
(`SoundG.fupd_soundness_dec_late`, `fupd_soundness_emp_dec_late`).  The forms at an ambient
decoder are their corollaries.  A development whose decoder is defined from what is known about
its code (the claims of `Lantana/ProgramLogic/Knowledge/Claims.lean`), which mentions the ghost
names, chooses the decoder there.  The closed theorems of the reentrant callback do so, at
both models: they allocate the heap's ghost names, and then choose the decoder at what is known
(at the tower, the invariant state of the claims of the world, `docs/program-logic.md`, §2.5).

| theorem | `LantanaTest/Foundations/CallbackFlat.lean` | `LantanaTest/Foundations/CallbackTower.lean` |
|---|---|---|
| `safety`: no thread is stuck, the main thread returns `()` if it returns | `lwp_adequacy_safety_dec_late_gen (PROP := FProp)` | `lwp_adequacy_safety_dec_late (GF := cbW)` |
| `liveness`: the main thread returns `()` (`returnsUnit 0 τ`) | `lwp_adequacy_temporal_at_dec_late (PROP := FProp)` | `lwp_adequacy_temporal_dec_late (GF := cbW)` |
| `liveness_safety` | the two above | the two above |

Liveness takes an obligation of the main thread: its commitment to return, `returnRes`
(`LantanaTest/Foundations/Callback.lean`), is an until at the least level, `True` until the
thread has returned `()`, whose content is stored under a label; it guarantees the return at
every level above the least (`guarAt_returnRes`), and the closing gives it at
`Level.succ Level.zero`.  At the flat model the decoder reads the label of an obligation as that
content (`flatDec`, whose labels are `Loc ⊕ OblId`); on the tower the content is stored
natively.

The proof of Theorem 1:

1. The behavior carries no thread label.  The proof chooses a schedule of it and fairness
   counters under that schedule (`exists_fair_schedule_schedCounters`), and counters of the
   declared assumptions (`Fairness.Assumptions.exists_counters`).
2. It allocates the ghost state (§5.2), with the model at the view of the initial configuration.
3. `lWP` is a running system with the one-step property: `sysLwp` is the registry state, the
   whole of its base and the running threads of the pool, its physical step `physStep_lwp` is
   one step of the run (`run_step`, §5.3), and `sysStep_lwp` gives the one-step property at
   every level from it (`sysStep_sysOf`, §3).
4. `lwp_adequacy_internal_at` runs the program logic from a position `n`: the user's model update
   gives `P`, its guarantee at a level `s` and the `lWP`s; `P` gives the record of `G` at `n` at
   the level `s`, which is eliminated after the first step, against the bundle of the check at
   `n`, `sysStep_lwp s` and the registered records that the system gives.
5. The derivation ends in a fancy update of the pure fact `G ⟨0, τf⟩` at the decoder that the
   premise chose, which soundness (`fupd_soundness_emp_dec_late`, from `SoundG PROP`) turns into
   the fact; `G ⊆ R` gives `R`.

### 5.2 Allocation

`adequacy_alloc_names` allocates, before the user's resources: the model at step `0`, with no
obligation and no witness, at the view of the initial configuration; the pieces of the initial
threads and the counts of all fairness assumptions at `0` (§5.1); the history with its first
entry, which has the events that the run records at position `0`, for any state
interpretation, which is chosen after the allocation; and the empty registry.  The existential
is over the ghost *names* (`ModelNames × TemporalNames`), and the instances are rebuilt from the
names and the cameras of the ghost signature (`ModelGS_gen.ofNames`, `TemporalGS_gen.ofNames`)
inside the derivation.

### 5.3 One step of the run

The threads are a pool `tp` with a postcondition function `Ψ`.  In `threadsRun tp Ψ`, each thread
`j` has its postcondition `lwp.liftTerm j Ψ v` if it is a value `v`, and its
`lWP e @ j; ⊤ {{ lwp.liftTerm j Ψ }}` otherwise (`threadRun`).  After a step, the forked threads
`tp.length + k` get the postcondition `forkPost` (`postFork Ψ forkPost tp.length`).

`run_step` simulates the step of the run at position `n` by the `lWP`s of the threads.  From the
history and temporal interpretation, the model at the view of `τf n` and the running threads, it
gives, under one fancy update, the same at `n + 1` with the facts about the step
(`runStepPost`).  It is generic in the interpretation of the temporal layer.  First, no
thread of the pool is stuck at `n`: the `lWP` of a stuck thread, at `NotStuck`, proves that it
can step (`run_step_stuck`), whichever thread it is.  Then the proof inverts the trace step of
the thread that the schedule names at `n`:

- It steps, crashed or not (a crashed thread is not a value), and its `lWP` takes the step at
  the events that the run records at the next position (`run_step_step`), so that the new
  entry of the history matches the run: the model update before the step, the progress round
  with the witnesses of `mprog_exists_step` (§5.4) and the fairness witnesses moved by the
  counters of the assumptions (`move_rel`), the physical round, and the model update after the
  step.  The forked threads start running, and the threads that became
  values run the model updates of their postconditions.
- It is a value: the configuration stutters and no event is emitted (`run_step_done`), the
  history gains an entry with no events, the model moves to the next step index
  (`modelInterp_step_idx`), and the measures drop through the counters (§5.4).  A stutter
  grants nothing (`stutter_ungranted`, a law of the declaration), so the counters of the
  assumptions do not go up and the fairness witnesses keep their bound (`FairInvLb.anti`).
- It is stuck: impossible, as above.

The physical round moves the model to the view of the new configuration, and a stutter keeps it.
Besides the facts of the one-step property, `runStepPost` gives those that safety needs: no
thread of the pool is stuck at `n`, the pool only grows, and the old threads keep their
postconditions.

### 5.4 The measures, and why the owners of obligations are active

The witness of an assigned obligation with fuel `a` and owner `o` is its fair-scheduler measure
at the next position, `fairMeasure (γ (n + 1)) o a`.  After the progress round of the thread
`i` that the schedule names, these witnesses decrease strictly and keep the witness invariant
and its lower bound (`mprog_exists_step`).  The measure drops from `n` to `n + 1`
(`fairMeasure_next_lt`) for an obligation of `i`, whose fuel dropped in the progress round, and
for an obligation of another active owner, whose counter dropped: by `schedCounters`, an active
thread that the schedule does not name has a smaller counter at the next position.  So every
measure drops across a step of `i` (`obligationsDrop_step`, through the model updates and the
progress round) and across a stutter, where the thread the schedule names is inactive
(`obligationsDrop_inactive`, `owitInvLb_step_inactive_turn`).

Both need every owner of an obligation to be active (`ObligationsThreadActive`).
`modelInterp_obligationsThreadActive` proves it at a configuration whose crashed threads the model
sees, from the `Th.done` tokens of the finished threads (`doneTokens`, which `threadsRun`
provides through `lwp.liftTerm`).  An owner is a thread of the pool (`modelInterp_owner_lt`).
It is not a value, whose `Th.done` token contradicts the ownership
(`Th.done_modelInterp_not_owner`).  It is not crashed, since the model holds the node of a
crashed thread, which therefore owns nothing
(`Th.crashed_modelInterp_not_owner`).  `run_step` uses it before and after the progress round
(`obligationsThreadActive_keep`).

### 5.5 Safety

Safety is derived from `run_step` rather than proved by a second simulation.  `safeNow j Φ` is
the pure safety facts at the current position (no thread of the pool is stuck, and a terminated
`j` satisfies `Φ j`), and the trace property `safetyIris j Φ` is `□ₜ` of them.
`threadsRun_safety` proves `safeNow j Φ` at every position `n + k`, each under a fancy update,
by induction on `k`, each step being one `run_step`: the step gives that no thread is stuck at
`n`; the postcondition of `j` gives `Φ j v` whenever `j` is a value `v`
(`threadsRun_ifTermVal`), and it does not change across steps.  The facts are pure, so the
updates of all positions combine into one (`fupd_pure_forall`), and soundness gives
`safetyIris j Φ`.  `lwp_adequacy_safety_gen` allocates and starts the run as Theorem 1 does, with
the registry state as the interpretation of the temporal layer, initialized from the empty
registry of the allocation (`regStateWith_init`).

## 6. The crash test

`LantanaTest/Crash/` verifies end to end a small language whose threads crash (the idea is in
`docs/activity.md`, §3).

- `Lang.lean`: the language, a worker `work n`, a killer and a reviver over a boolean state,
  "the worker is alive"; the worker is crashed while the state is `false` (`instCrash`), and
  its evaluation contexts are the trivial ones (`instEvContext`; `docs/program-logic.md`, §2.1).
  The closed world `CrashGF` (`WorldSig.closed crashG`) holds the obligation model and the
  temporal layer (slots 0 to 13) and a ghost variable of the state and of "the worker has
  finished" (slot 14); the state interpretation `crashInterp` holds half of it, and
  `doneOrCrashed`, a fraction of it, has the state fact `σ = false ∨ fin tp`.
- `Step.lean`: the step rule `lwp_step`, which is `lwp_lift_step_gen_si` for this language, and
  which threads a step crashes or recovers.
- `Kill.lean`: the worker's forest of obligations (`HangsBelow {k} S kids`), each a `finallyI`
  of `doneOrCrashed` in the namespace `oblN.@j` of its obligation `j`; the shared invariant
  `crashInv`, which holds, by the state, the worker's node with its obligations (or, after a
  revival, its empty node), the discharges once it is crashed, and nothing once it has finished;
  and `killer_spec`.  The killer's step that crashes the worker opens the invariants of the
  whole forest before the step (`finallyI_acc_assigned_set_ndot`), discharges the forest with the
  crash disjunct inside the physical round (`finallyI_discharge_opened_forest_threads`), hands
  the emptied node in, and closes the invariants after the round.
- `Worker.lean`: `worker_spec`, by coinduction (`lwp_coind`; `docs/program-logic.md`, §2).
  Alive, the worker pays its bill; at `work 0` it discharges the forest in the same way, with
  the first disjunct, and ends its thread; crashed, it steps for free and gets its bill back
  empty.
- `Reviver.lean`: `reviver_spec`.  Reviving a crashed worker receives its node from the physical
  round and puts it back in the shared invariant; the worker goes on with no obligation.
- `Adequacy.lean`: the worker's obligations, `k` with a chain of any length below it
  (`worker_obligations_alloc`, `chain_alloc`), and `Crash.adequacy` and `Crash.revive_adequacy`: on
  every fairly scheduled behavior of `[work N, kill]` and of `[work N, kill, revive]`, started
  alive, eventually the worker has finished or is crashed.  The killer may give up, so the
  worker's obligation is needed; with the reviver, a crashed worker may recover and finish later.

### 6.1 The same on the crash registry

`LantanaTest/CrashGroup/` verifies a killer and two workers that one step crashes together, on
the crash registry (`docs/crash-registry.md`) and with no invariant that holds an obligation.

- `Lang.lean`, `Step.lean`: the language (`work n`, `kill`, the value `ret`; one boolean, "the
  workers are alive"), its closed world, and a state interpretation with two persistent
  records that the group's readings need: "the state is `false`" and "thread `j` has
  returned".
- `Group.lean`: the group.  Its readings `groupReadings` are stated without ghost state; its
  `Spec`, `groupS`, has the tags `done i` and `mid i`, the goal "thread `i` has returned or
  the state is `false`", the link "worker `i` has returned or a promise `done i` is
  registered", and the dead state "the state is `false`".  `memInv` is the invariant on the
  membership: it holds the outer half of the record of the members, tied to the pool (a
  worker is a member or has returned), and has a branch for the dead group.
- `Worker.lean`: `worker_spec`.  A worker makes a nested promise `mid i` below its promise
  `done i`, with a left side of its own (`True` for one worker, a unit of its fuel for the
  other), reads it at a step, and discharges it with the left side returned.  When it returns
  it discharges `done i`, ends its membership through `memInv` (`member_end`), and terminates
  its thread.  Crashed, it loops.  The proof is a coinduction (`lwp_coind`).
- `Killer.lean`: `killer_spec`.  The killer's step may kill or give up.  Once the step is
  known to kill, `crash_open` opens the registry; in the step's update, `crash_close`
  discharges the forest with "the state is `false`" and hands the workers' nodes in.  That
  every killed thread is a member comes from `memInv` and the state interpretation.
- `Adequacy.lean`: the start allocates the registry, makes `done 1` and `done 2` and
  registers; `CrashGroup.adequacy`: on every fairly scheduled behavior of
  `[kill, work a, work b]`, started alive, each worker eventually has returned or the state is
  `false`.  It follows from the registry's reading by `eventually_of_spec`.

Against §6: the invariant written by hand with its lemmas (about 195 lines) and the forest
discharge inlined in two steps (about 100 lines) are the library's; the killer's proof is half
as long.  The test still writes its group and the two persistent records.

## 7. Whenever triggered, eventually the goal or the crash

A response property with unboundedly many triggers, "whenever `T` holds, eventually `B`
holds or the group has crashed", is proved without an obligation per trigger.  The pattern,
with the crash registry:

1. A thread of the group owes a promise whose goal is `B` (or implies it), for as long as `T`
   can hold.  It makes the promise before the first trigger, typically at the group's start,
   and discharges it with a resource that guarantees the goal.  A promise that must hold
   again and again is discharged and made anew in one update.
2. The group's link says, as a resource with a guarantee: where `T` holds, a promise with
   that goal is registered.  The thread that discharges re-establishes the link with a
   persistent fact that makes `T` false from then on, or with the new promise.
3. The registry is an "always" formula: it guarantees `□ₜ spec S`
   (`docs/crash-registry.md`, §5), and the proof puts it in the resource that guarantees the
   top-level formula.  Its reading says, at every position: the group is dead, or the link's
   reading holds and every registered promise's until holds.
4. On traces, `eventually_of_spec` turns that into "where `T` holds, eventually `B`" for one
   group at one position, and `leadsTo_of_groups` into "`T` leads to `B`" along a run on
   which groups succeed one another.
5. The goal that a persistent resource can guarantee says "… or the group is over", not "…
   or the crash is happening now".  A fact of the machine's runs, "a group ends only by its
   crash", turns the first into the second (`leadsTo_or_powerOff_of_leadsTo_or_gen_lt` in
   ToyMach), and where crashes stop, the plain form follows
   (`eventually_leadsTo_of_leadsTo_or`).

`LantanaTest/CrashGroup/` is the smallest instance (§6.1).  ToyMach's two liveness items are
instances across eras (`docs/toymach.md`, §8 to §10): the secondary's promise that it halts,
made once per era at the power-on; and the device's standing promise of one more pop,
discharged and made anew at every pop, from which "every byte sent is eventually emitted or
the power is off" follows by an induction on traces.

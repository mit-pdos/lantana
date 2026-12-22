# Temporal formulas and adequacy

Temporal formulas are propositions whose truth shows on the trace: an invariant that always
holds, an obligation that holds `P` until `Q`.  This note describes how they are registered, what
a guarantee is, the atoms that read the state and the events of a run, how the adequacy proof
reads the formulas off a run and how guarantees are inferred, the rules that discharge untils,
the adequacy theorems and their proof, and the examples whose threads crash.  The judgment, the
lifting lemmas and the formula layer are described in `docs/program-logic.md`; the obligation
model, the nodes of crashed threads and the rounds of a step in `docs/model.md`; traces,
schedules and fairness counters in `docs/temporal.md`; what a client writes at a signature in
`docs/interface.md`, §7 and §9.

The trace layer is in `Lantana/ProgramLogic/`: the cells (`TraceCells.lean`), the history
(`History.lean`), the registry (`Registry.lean`), records and guarantees (`Record.lean`,
`RecordFits.lean`, `GuaranteeRules.lean`, `StateAtom.lean`), the tokens and their rules
(`Temporal.lean`, `TemporalRules.lean`, `TemporalRulesSet.lean`) and the run
(`TemporalRun.lean`).  It holds under any bound `β` at any decoder `d` (`docs/program-logic.md`,
§2.2).  The formulas over codes are in `Lantana/ProgramLogic/Formula/Temporal.lean` and
`Lantana/ProgramLogic/Formula/TemporalRules.lean`, the inference of guarantees in
`Lantana/ProofMode/Guarantee.lean`, and the adequacy proof in `Lantana/ProgramLogic/Adequacy/`,
with its forms at a theory (`Lantana/ProgramLogic/Formula/Adequacy.lean`) and at a signature of
HeapLang (`Lantana/HeapLang/Sig/Adequacy.lean`).  The examples of §2.1 and §6 are
`Lantana/Examples/Events/`, `Lantana/Examples/CrashWorker/` and `Lantana/Examples/CrashGroup/`;
the closed example of §5.1 is `Lantana/HeapLang/Examples/FlagFork.lean`.

The level of a registered formula is an ordinal `s : Ordinal.{0}`, an index of its own, unrelated
to the ranks `Ordinal.{2}` of the propositions.  Evidence registered at a level is certified with
the evidence below it (§2), and a content that holds formulas of unboundedly many levels still
has a level.  Levels restrict no resource.

## 1. The registry and the temporal formulas

The cells of the trace layer are a component `TraceR Expr State Event` of the base (`TraceIn`),
with no ghost name: the history of configurations (`docs/program-logic.md`, §2), the registry
and the base of the registry, three append-only lists.  The registry
(`Lantana/ProgramLogic/Registry.lean`) holds entries, each tagged with a position of the history:
a marker for each check of the adequacy proof (`RegEntry.mark`), a registered always
(`.always s N G`), a registered until (`.until s N k G₁ G₂`), or a record (`.record s G`).  An
entry is first-order: it holds a level `s`, a namespace, an obligation and trace properties, so
that every use of the entry agrees on them.  `regIdx j p e` says that `e` is the entry `j` of the
registry, registered at the position `p`.  Positions do not decrease (`RegWf`), so a record about
the position `n` can tell whether an entry was registered before the check at `n` or during step
`n` (`regIdx_lb_pos`).  The interpretation of the temporal layer is the registry state with the
whole of its base (`regStateFull β d`); the registry state `regState β d` interprets each entry by
`regEntryInterp β d` (`Lantana/ProgramLogic/Temporal.lean`):

```lean
def regEntryInterp (β : Bound Ordinal.{2}) (d : Label Ordinal.{2} B GF U → iProp B GF) :
    Nat → RegEntry (EventCfg Expr State Event) → iProp B GF
  | _, .mark => iprop(True)
  | _, .always s N G => iprop(∃ c : Label Ordinal.{2} B GF U, ⌜RankIn c.1 β⌝ ∗
      invAt ↑N c.1 c.2 ∗ guarAt β d s (d c) G)
  | _, .until s N k G₁ G₂ => iprop(∃ c c₁ : Label Ordinal.{2} B GF U,
      ⌜RankIn c.1 β ∧ RankIn c₁.1 β ∧ d c = Obl.content k (d c₁) (untilDischarged s k G₂)⌝ ∗
      invAt ↑N c.1 c.2 ∗ guarAt β d s (d c₁) G₁)
  | p, .record s G => record β d s G p
```

An always entry holds the invariant at a label under the bound and the guarantee at `s` of what
the decoder reads the label as.  An until entry holds the invariant at a label that the decoder
reads as the content of the obligation `k`, with the left formula at a second label, and the
guarantee at `s` of the left formula.  A record entry holds the record itself (§2).  The program
logic threads this state with the history (`historyTInterp β d`), so registering an entry is a
ghost update (`regStateWith_register`).  The registry state is the body of no invariant; it fits
at the rank of the bound (`fits_regStateFull`, `Lantana/ProgramLogic/RecordFits.lean`), since the
running system that holds it must fit (§2).

The tokens are the handles of registered entries.  They hold the label `c` of their content and
no decoder, so that a token means the same at every decoder; a rule that reads the content takes
the equation of the decoder at `c` (§4.3).

- `alwaysIGuarAt s N c G` is the invariant at `c` with the handles of two entries registered at
  one position `p`: `.always s N G`, whose interpretation holds the guarantee of the content, and
  `.record s G`, the record of `G` at `p`.
- `untilIGuar s N k q c G₁ G₂`, "`G₁` until `G₂` on `k`", is the fraction `q` of the user's half
  of the assignment of `k` (`Obl.assigned k q.half`) and the persistent part
  `untilIGuarPers s N k c G₁ G₂`: the handles of `.until s N k G₁ G₂` and of `.record s G₁` at
  the registration position, the existence of `k`, the invariant at `c`, and the state of `k` at
  the registration.  The decoder reads `c` as `Obl.content k P (untilDischarged s k G₂)`: `P`
  with a quarter of the assignment of `k` while `k` is assigned and, once `k` is discharged,
  `untilDischarged s k G₂`, the event of the discharge and the handle of the record of `G₂`
  registered at the discharge.  The invariant does not keep the right formula: the discharge
  records `G₂` from a resource that guarantees it (§4).
- `untilIDone k Q` is a fulfilled until: `Q` and the discharge of `k`.  Nothing is registered.

The tokens are irreducible, with unfolding lemmas (`alwaysIGuarAt_unfold`, `untilIGuar_unfold`,
`untilIDone_unfold`).

The formulas over codes (`Lantana/ProgramLogic/Formula/Temporal.lean`).  At a level `L` of the
formula layer (`docs/program-logic.md`, §2.5), a formula is a token at the label of the formula of
a code `p : Code L`, of the rank `r` of the level, and reads its content through the meaning of
the code (`[p.Means P]`, the proposition `P G` at the knowledge `G`).  Its trace properties are the
same at every knowledge, so the formula means the same at every knowledge: it has a code
(`HasCode`) and stands inside the code of another.  Its rank is that of a handle, `Rank.succ r`.

- `L.alwaysIAs s N p T` is `alwaysIGuarAt s N ⟨r, p.form⟩ T`, an always registered with a chosen
  trace property `T`; `L.alwaysI s N p` is `L.alwaysIAs s N p (L.canon s p)`.
- `L.untilIAs s N k q p T₁ T₂` is an until registered with `T₁` and `T₂`, whose invariant is at
  the label of the content code `L.untilContentAs s k p T₂` (`Obl.contentCode`), with its
  persistent part `L.untilIPersAs s N k p T₁ T₂`; `L.untilI s N k q p p'` is
  `L.untilIAs s N k q p (L.canon s p) (L.canon s p')`, with its persistent part `L.untilIPers`.
- `L.finallyI s N k q p'` is `L.untilI s N k q (Code.pure True) p'`.
- `L.oblInv N k p p'` is the invariant over the state of `k`: `p` while `k` is assigned, `p'`
  once it is discharged.  It registers nothing.

`L.canon s p` is the canonical property of the code (§2).  The words of a signature
(`S.alwaysI`, `S.untilI`, `S.finallyI`, …) abbreviate these (`Lantana/HeapLang/Sig/Temporal.lean`,
`docs/interface.md`, §7).  The guarantee of a formula of the level `s` holds at the levels above
`s` (§3), so a formula whose content holds another has a level above the other's.

Allocation records the content at the current position, so it reads the history and the model:
`mupd_read` (`Lantana/ProgramLogic/ModelUpdate/Laws.lean`) is a model update that reads both, at
any view, and updates the interpretation of the temporal layer (`mupd_read_fupd` has masked
updates before and after the reading).

Where the base holds saved propositions (`[GhostIn (GNamed (Over (Form S A) SavedF)) GF]`), a
proposition can be stored by name with its guarantee (`Lantana/Extensions/GuaranteeSaved.lean`):
`L.savedGuar r' s γ P T` is the saved proposition `P` of the rank `r'` at the name `γ` with the
validity of `P`'s guarantee of `T` at `s` at every knowledge; `Level.savedGuar_alloc` allocates
it by a basic update, and two at one name agree on `P` (`Level.savedGuar_agree`).
`L.requestMapInv r' s γm T` is a ghost map of such names, one per request, for propositions of
the rank `r'` chosen at run time (`Level.guar_requestMap`, `Level.requestMap_alloc`).

## 2. Guarantees and records

A guarantee `guarAt β d s P G` (`Lantana/ProgramLogic/Record.lean`) says that whenever `P`
holds, the rest of the execution satisfies the trace property `G`, recorded at the level `s`;
adequacy concludes `G`.  (A trace property, `TrProp (EventCfg Expr State Event)`, is a predicate
on traces; `docs/temporal.md`.)  It is persistent: at a position `n`, `P` with the history and the
model gives the record of `G` at `n` at the level `s`:

```lean
def guarAt (β : Bound Ordinal.{2}) (d : Label Ordinal.{2} B GF U → iProp B GF)
    (s : Ordinal.{0}) (P : iProp B GF) (G : TrProp (EventCfg Expr State Event)) : iProp B GF :=
  iprop(□ ∀ (h : List (HistEntry Expr State Event)) (n : Nat) (σ : State) (tp : ThreadPool Expr)
      (g : List MEvent) (v : Nat) (Ω : Obligations) (W : Witnesses)
      (FW : FairWitMap (Idx × FairWitness)) (tc : Nat) (crashed : ThreadId → Prop),
    historyInterp h n σ tp ∗ modelInterp g v Ω W FW n tc crashed ∗ P -∗ record β d s G n)
```

It takes the model at any view, since guarantees are used inside model updates, which see the
model at any view; between steps the adequacy proof keeps the model at the view of the
configuration, its thread count and its crashed threads.  At a level `L` and a knowledge `G` the
guarantee is `L.guarAt G s P T`, under `L.bound` at `L.dec G`; at a signature, `P ⊨ₜ[s] T` is it
at what is known and `P ⊨ₜ[s][G] T` at the knowledge `G` (`docs/interface.md`, §2).  Both are
reducible, so every rule `guarAt_…` applies to them as it stands.

A record `record β d s G n` says: for any running system `Sys` (a resource indexed by the
position and the configuration, `SysT`) whose states fit under `β` (`FitSys β`), with the
one-step property at the level `s`, `sysStep β d s Sys`, that gives the records registered below
`s`, given the facts about the step from `n`, the bundle of the check at `n` and the system at
`n + 1`, a masked update gives `G ⟨n, τf⟩`.  A record is eliminated after the step from `n`, not
before, because it may be written during step `n`, in the model update before the step (when an
until is discharged, for example), too late for the check at `n` to certify it.  With the system
at `n`, a record is eliminated by stepping first (`record_elim_step`).

A record ranges over the systems that fit because a system stands on the left of a wand in its
body: so a record fits at the rank of the bound at every level (`fits_record`), and with it every
entry of the registry and the registry state (`Lantana/ProgramLogic/RecordFits.lean`).  The
running system of the adequacy proof fits under `.rank b` at a decoder that fits below `b`
(`fitsUnder_sysLwp`, §5.1).

The check at `n` at the level `s` (§3) gives the bundle `bundle s l n τf`: a prefix `l` of the
registry that ends with the marker of `n`, with the certificate of each entry (`cert`).  The
certificate of an always or an until of level below `s` is a fact about the run at `n`: the
reading of the always; for the until, its left or right reading or, if its obligation was
discharged at a position `n' < n`, the event of that discharge.  Entries of level `s` or more,
markers and records are not certified.  A registered formula is so certified at every position
after its registration, while its content stays in its invariant.

The one-step property `sysStep β d s Sys` says: from the system at `n`, with the history and the
model at the view of the configuration, a masked update gives the bundle of the check at `n` at
the level `s` and, after the step, the system at `n + 1` with the facts about the step.  The
physical step `physStep β d Sys` is the same without the bundle.  The facts are pure facts about
the run `τf : Nat → EventCfg Expr State Event`, a sequence of positions, each a configuration with
the events of the step into it (`docs/program-logic.md`, §1), which the adequacy proof threads
along it (`FairRunAt`):

- `schedule sched ⟨0, τf⟩` and `schedCounters sched γ ⟨0, τf⟩`: the schedule and the fairness
  counters that the proof chooses (`docs/temporal.md`, §3.6).  They are trace properties of the
  run from position `0`, read at `n` through `schedule_iff` and `schedCounters_iff`.
- `Fairness.Assumptions.counters δ (Trace.map EventCfg.cfg ⟨0, τf⟩)`: counters of the declared
  fairness assumptions along the run (`docs/fairness.md`, §5).
- `OWitInvLb (fairMeasure (γ n)) Ω W`: the witnesses are bounded below by the fair-scheduler
  measures of the current counters; `FairInvLb (fun f => δ f n) FW`: the fairness witnesses are
  bounded below by the counters of the assumptions.
- `HistTrace h τf`: the ghost history is a prefix of the run, entry by entry: each entry has
  the configuration and the events of the position with its index.  So a history that reaches
  position `n` has the events so far of the run at `n` (`HistTrace.histEvents_eq`).
- Across a step, `OblStep γ n Ω Ω'`: the obligations go down in the order of adequacy
  (`Obligations.le`: no fuel goes up, and a discharged obligation stays discharged), and the
  measure of every assigned obligation drops (`ObligationsDrop`, §5.4).

The record is defined by well-founded recursion on the level (`recordBody`, `record_eq`,
`record_unfold`):

```lean
def record (β : Bound Ordinal.{2}) (d : Label Ordinal.{2} B GF U → iProp B GF) :
    Ordinal.{0} → TrProp (EventCfg Expr State Event) → Nat → iProp B GF :=
  WellFounded.fix (C := fun _ => TrProp (EventCfg Expr State Event) → Nat → iProp B GF)
    Ordinal.lt_wf (recordBody β d)
```

The body at `s` asks that the system give the records registered below `s` (`readsWith s R Sys`,
which `reads β d s Sys` is at `R` the records themselves).  The certificate of an entry of level
`s' < s` comes from a record of level `s'` registered with it, which the system gives, so the
one-step property is proved at every level by a well-founded induction on levels
(`sysStep_sysOf`, §3).  Every masked update of the trace layer is `fupd β d ⊤ ⊤`, so the one-step
property and the records may open every invariant that the bound admits.

`TrProp.canonAt β d s Q` is the canonical property guaranteed by `Q` at the level `s`, the
strongest: the meet of all the trace properties that `Q` validly guarantees at `s`
(`guarAt_canon`, `TrProp.canonAt_le`, `guarAt_canon_complete`).  At a level, the canonical property
of a code, `L.canon s p`, is the meet of what the meaning of `p` guarantees at `s` at every
knowledge (`Level.guarAt_canon`, `Level.canon_le`, `Level.guarAt_canon_complete`): it does not
depend on the knowledge, as the decoder does, so a token read with it means the same at every
knowledge.

The rules of guarantees come at one level (`guarAt_sep`, `guarAt_or`, `guarAt_mono`, …), with no
side condition (`Lantana/ProgramLogic/GuaranteeRules.lean`), and a guarantee moves up a level by
`guarAt_mono_level`.  `guarAt_mono` asks for a persistent implication, `□ (Q -∗ P)`, since a
guarantee is persistent.

A reading that is a fixpoint of trace properties, `TrProp.gfp` or `TrProp.lfp`, is guaranteed
through its body (`Lantana/Extensions/GuaranteeRec.lean`): `guarAt_gfp_coind` and
`guarAt_gfp_canon` by coinduction, `guarAt_lfp_rank` by a ranking indexed by `Fuel`, and
`guarAt_lfp_fold` by one unfolding.

### 2.1 The atoms: the state and the events so far

Two atoms read a run (`Lantana/ProgramLogic/StateAtom.lean`).  `TrProp.stateEvents φ` holds at a
position when `φ` holds of the state, the events so far (`Trace.events`) and the pool.
`TrProp.state φ` is the case of a `φ` that ignores the events.  A property about what a run has
emitted is so a property of a prefix of the run, and no cumulative list is kept in the state.

A resource guarantees an atom when, with the state interpretation, it determines the predicate
(`Lantana/ProgramLogic/GuaranteeRules.lean`):

```lean
theorem guarAt_stateEvents {s : Ordinal.{0}} (φ : State → List Event → ThreadPool Expr → Prop)
    (P : iProp B GF) (hφ : ∀ σ es tp, stateInterp σ es tp ∗ P ⊢ ⌜φ σ es tp⌝) :
    ⊢ guarAt β d s P (TrProp.stateEvents φ)
```

`guarAt_state` is the same rule for a predicate without the events.  The classes
`StateEventsFact P φ` and `StateFact P φ` state the hypothesis for instance search
(`guarAt_stateEventsFact`, `guarAt_stateFact`), so that a language gives its instances without
the rules.  HeapLang's heap assertions are state facts (`Lantana/HeapLang/TemporalLaws.lean`):
`l ↦{dq} v` says `PointsToSat l dq v`, `threadExpr i C e` says `ThreadExprSat i C e`, and a freed
location says `FreedSat l`.  The state interpretation receives the events so far from the ghost
history (`docs/program-logic.md`, §2), which is how `P` and it can say anything about them.

An implication under a state atom.  The implication `→ₜ` (`TrProp.imp`) reads its antecedent on
the trace, and a guarantee weakens to any antecedent (`guarAt_imp_weaken`).  `guarAt_imp_state`
and `guarAt_imp_stateEvents` serve an antecedent that is a state atom: the state at the position
decides it, and where it holds the resource must guarantee the consequent.

```lean
theorem guarAt_imp_state {s : Ordinal.{0}} (φ : State → ThreadPool Expr → Prop)
    {G : TrProp (EventCfg Expr State Event)} (P Q : iProp B GF)
    (hφ : ∀ σ es tp, φ σ tp → stateInterp σ es tp ∗ P ⊢ stateInterp σ es tp ∗ Q) :
    guarAt β d s Q G ⊢ guarAt β d s P (TrProp.state φ →ₜ G)
```

With an always this states "always, if triggered then eventually the goal", for a content that
holds the promise only where a ghost fact says triggered.

The proof reads the predicate at the current position, from the history interpretation, and
pins the whole history by the snapshot of a prefix (`histLb_record`).  After the step the snapshot
is a prefix of the new history, which matches the run (`HistTrace`), so the pinned history has
the configuration of the position and the events so far of the run there.

`Lantana/Examples/Events/` verifies end to end a language whose steps emit events: the language
with its state interpretation, the step rule on a counter, and a property of the events so far,
read with `TrProp.stateEvents`, guaranteed by an always of `True` (`guar_alwaysI_events`) or
inferred through `StateEventsFact` (`guar_alwaysI_events_inferred`).

## 3. Certification, and reading the formulas off a run

At every position `n`, the one-step property at the level `s` runs the check `reg_check`: it
certifies every entry (`certify_entries`) and appends the marker of `n` to the registry
(`regAuth_append`).  `cert_of_entry` certifies an always or an until of level `s' < s`: it opens
the invariant of the entry, applies the guarantee held with the entry to the content, keeping the
resources, closes the invariant, and eliminates the record of level `s'` with the system at `n`
by the one-step property at `s'`.  For a discharged until, the certificate is the event of the
discharge or, for a discharge at `n`, the record of the right reading registered at the
discharge, which the system gives (`regIdx_record_elim_sysOf`).  The check gives the bundle for
`n` and the registry state back.  The running system `sysOf β d Rest` is the registry state and a
resource `Rest`; it gives the registered records (`reads_sysOf`), and `sysStep_sysOf` proves its
one-step property at every level from its physical step, by well-founded induction on the level:
the check at `s` uses the one-step property at the levels below `s`.  The induction eliminates
records against the system, so it takes that the system fits under the bound (`hSys`); under
`.rank b` it fits when `Rest` does (`fitsUnder_sysOf`).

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

The guarantees of the tokens, in `Lantana/ProgramLogic/TemporalRun.lean`, start these loops.
They hold at any level `t` above the level of the token, which is what lets the one-step property
at that level certify the token's own entry, and they are valid: the guarantee of the content is
in the registry.

- `guarAt_alwaysIGuarAt`, `⊢ guarAt β d t (alwaysIGuarAt s N c G) (□ₜ G)` for `s < t`: the entry
  and the record of the registration give the record at `n` (`always_record`).
- `guarAt_untilIGuar`, `⊢ guarAt β d t (untilIGuar s N k q c G₁ G₂) (G₁ Uₜ G₂)` for `s < t`, given
  the equation of the decoder at `c`: the user's share shows that `k` is assigned at `n`, and
  `until_record` gives the record from the entry, the invariant, the record of the registration
  and the state of `k` at `n`.
- `guarAt_untilIDone`, for `s ≤ t`: from `guarAt β d s Q G₂`, a done until guarantees the until of
  any left reading, by its right formula, without a run.

The guarantees of the formulas over codes (`Lantana/ProgramLogic/Formula/TemporalRules.lean`)
are these at the label of the code, at every level above that of the formula:
`Level.guar_alwaysIAs` gives `□ₜ T`, `Level.guar_alwaysI` gives `□ₜ L.canon s p`, and
`Level.guar_untilI`, `Level.guar_finallyI`, `Level.guar_untilIDone` likewise.  Their forms
`Level.guar_alwaysI_valid`, `Level.guar_untilI_valid` and `Level.guar_finallyI_valid` take a
property that the meaning of the code guarantees at every knowledge, which the canonical property
implies (`Level.canon_le`).

### 3.1 Inferring guarantees

`GuarOfAt β d s P G` infers, from the shape of `P`, a property `G` that `P` guarantees at the
level `s`, `G` an output; `IntoGuarAt β d s P G` checks `P` against a given `G`
(`Lantana/ProofMode/Guarantee.lean`).  The instances of the connectives pass the level to the
parts unchanged: a separating conjunction guarantees the conjunction of its parts' properties, a
disjunction their disjunction, a pure fact itself, a state fact its atom, a big separating
conjunction the guarded family of its elements' properties.  An existential is ghost, when the
body's property does not depend on the witness, or trace-visible (`SimplExistsAt`).  Inference is
total: a part that no instance reads is inferred as the true property named after it,
`TrProp.unread X`, so that an inferred property shows the parts that were not read.

A token registered at the level `s` is read at a level `t` above it, which instance search
compares (`RankLe (Rank.succ s) t`, the comparison of the package's ranks, at `Ordinal.{0}`:
numerals, successors, maxima).  A done until is inferred as the finally of what its right formula
guarantees.  An until over a label has no instance, since its guarantee needs the equation of the
decoder at its label; at a level, its formula over codes has one.

At a level `L`, under `L.bound` at `L.dec G`, a formula reads the meanings of its codes at every
knowledge, at its own level, and is read at a level above it (`guarOfAt_alwaysI`,
`guarOfAt_untilI`, `guarOfAt_finallyI`); an always registered with a chosen property reads that
property (`guarOfAt_alwaysIAs`).  Inference reads the meaning at every knowledge `G'` as a
function `F G'` and asks that `F` not depend on it (`IsConst`): a formula reads its content once.
The meaning of a code with no syntax to read, a stored code `p.pred G` for example, guarantees
the canonical property of the code (`guarOfAt_pred`), so a content that mixes formulas,
propositions and stored codes is inferred.

Checking follows the shape of the target and falls back on inference.  It accepts `⌜True⌝ₜ` at
once, without reading the resource (`intoGuarAt_true`): a library that holds its client's
resource states `⌜True⌝ₜ` for it.  Against a target that leaves out parts of a separating
conjunction, it drops them, after the fallback on inference (`intoGuarAt_sep_drop_left`,
`intoGuarAt_sep_drop_right`).  A points-to is checked at any fraction against the property at the
default one (`pointsToTr l v`), since `PointsToSat` is reducible and ignores the fraction
(`Lantana/HeapLang/Semantics.lean`).

The tactic `guar_check` proves a guarantee by a check.  When the check fails, it reports the
property inferred for the resource, with the parts that no instance read as `TrProp.unread X`,
beside the stated one: "the check fails: the resource guarantees … not the stated property …".
As a term, a check is `IntoGuarAt.into_guar`, and `guarAt_inferred` gives the inferred property.

A library states the guarantee of its handle as an instance at every knowledge and every level
above the handle's (`Flag.guarOfAt_isFlag`; `docs/interface.md`, §7), so that a formula that holds
the handle infers it.  Instance search drops an answer built from more than
`synthInstance.maxSize` instances, and then falls back, for that part, on `TrProp.unread X`, or a
check fails.  Since a formula reads its content once, a formula whose content holds another stays
within the limit; past it, a library names in a content the parts that have an instance of their
own, declared before the handle's (`FlagStable.flagInv` names `flagTk l k`, whose instance
`FlagStable.guarOfAt_flagTk` precedes `FlagStable.guarOfAt_isFlag`), or takes the outer
existentials by the rules (`guarAt_exists`, `guarAt_exists_ghost`) and checks the body
(`TicketLock.guar_lockInvAlive`).

## 4. The rules of the formulas, and discharging untils

The rules are those of the paper (`docs/paper-correspondence.md`, §4), stated for the tokens at
any bound and decoder (`Lantana/ProgramLogic/TemporalRules.lean`, `alwaysIGuarAt_…`,
`untilIGuar_…`) and for the formulas over codes at a level
(`Lantana/ProgramLogic/Formula/TemporalRules.lean`, `Level.…`), which a client uses.  Access:
`Level.alwaysI_acc` and `Level.untilI_acc`, with instances so that `iinv` opens an always and the
invariant of an obligation like an invariant (`Lantana/ProofMode/Temporal.lean`).  Allocation:
`Level.alwaysI_alloc`; `Level.alwaysI_register` for an existing invariant; `Level.untilI_init` on
an obligation held in full; `Level.untilI_alloc`, which creates the obligation below a parent,
adds it to the parent's bill and lets the codes, their level and the namespace be chosen once `k`
is known; `Level.finallyI_alloc`, the same for a finally.  Discharge: `Level.untilI_discharge` and
`Level.untilI_discharge_done`, which open the invariant, give the left meaning, and discharge `k`
in a model update before the invariant is closed; `Level.untilI_discharge_mupd`, which discharges
in one model update and gives the left meaning back with the right one; and, for a finally, whose
left code is `True`, `Level.finallyI_discharge` and `Level.finallyI_discharge_mupd` in the same two
shapes.  Then `Level.untilI_discharged_false` and the fractions, `Level.untilI_frac_split` and
`Level.untilI_frac_add`.

At the tokens, an allocation registers the record of the guarantee of the content, which it takes
as a premise (`alwaysIGuarAt_alloc`, `untilIGuar_alloc`), and a discharge records the right
formula from a resource `Q` with `guarAt β d s Q G₂` (`untilIGuar_record_discharged`,
`untilIGuar_discharge`).  At codes, the rules take no guarantee: a formula is registered with the
canonical properties of its codes, which the meanings guarantee (`Level.guarAt_canon`), so the
right meaning itself is recorded.  An until registered with chosen properties
(`Level.untilIPersAs_init`, `Level.untilIPersAs_discharge`) takes the guarantees of its left
meaning and of the resource that discharges it.

### 4.1 Discharging an until with its invariant open

The rules above discharge an until inside its own invariant.  A thread whose step crashes
another must discharge the other's obligations in the model update inside the physical round,
which runs at the empty mask against the new configuration (`docs/program-logic.md`, §3;
`docs/activity.md`, §3).  The invariants are then opened before the step and closed after it:

- `Level.untilI_acc_assigned` opens the invariant of an until held in full (`q = 1`).  It gives
  the left meaning with the whole assignment of `k`, and a closing that takes the content back,
  discharged or not, after which the half of the assignment kept rebuilds the until.
- `Level.untilI_record_discharged` registers the record of the right code of a discharged
  obligation at the current position, from its meaning, which is given back: the rule takes from
  it only the record, which is persistent.  The record is at the level `s` of the until.  At the
  tokens, `untilIGuar_record_discharged` takes any resource `Q` with `guarAt β d s Q G₂`; a
  caller that holds a stronger resource `X`, still needed afterwards, weakens the guarantee to
  `X` first (`guarAt_mono`) and applies the rule at `X`, which gives `X` back.
- `Level.untilI_discharge_opened` discharges `k`, a childless child of a parent, at any mask,
  with the right meaning, given back, and gives the content that closes the invariant.

### 4.2 Sets and forests of untils

The number of obligations to discharge need not be known.

- `Level.untilI_acc_assigned_set` opens the invariants of a finite set of untils held in full,
  whose namespaces may depend on the obligation, are pairwise disjoint and avoid a mask `E'`, to
  which it opens.  One closing takes all the contents back.
  `Level.untilI_acc_assigned_set_ndot` is the case of the namespaces `N₀.@k`, opened to
  `E \ ↑N₀`.
- `Level.untilI_record_discharged_set` registers the records of a set of discharged obligations
  from one resource `X`, given back, and a wand `X -∗ Qs k G` for each obligation `k`.  The wands
  are in the big separating conjunction with the rest of the data of each obligation, so every
  obligation may have its own reason why `X` gives its right meaning.  At a crash, `X` is the
  fact that the thread is crashed.  When a lemma gives every right meaning from `X`,
  `OblIds.bigSepS_wand_intro` builds the wands.  The rules of one obligation take the right
  meaning itself; these take `X` and the wands, because one resource serves every obligation and
  a reason may own a resource, which a weakening of the guarantees would not allow
  (`guarAt_mono` asks for a persistent implication).
- `Level.untilI_discharge_opened_forest` discharges a forest in one model update: every
  obligation of the set, with its whole assignment, where the set is closed under children
  (`kids`) and hangs below the parents `pars`.  It rests on `Obl.discharge_forest`
  (`docs/model.md`, §6) and leaves each parent with its children outside the set.  It takes `X`
  and the wands as `Level.untilI_record_discharged_set` does.  `…_all` is the case where the
  parents end without children, and `…_threads` the case of thread parents, which end at
  `thKids j ∅`.

The rules of a finally are those of an until, since a finally is an until of `Code.pure True`;
`Level.finallyI_acc_assigned` gives the assignment alone.  The token forms of these rules are
`untilIGuar_acc_assigned_set`, `untilIGuar_record_discharged_set` and
`untilIGuar_discharge_opened_forest`, … (`Lantana/ProgramLogic/TemporalRulesSet.lean`); their
contents share one level.

### 4.3 The side conditions of the rules

A rule on a token reads the content at its label `c` through the equation of the decoder at `c`
(`d c = P`, or for an until `d c = Obl.content k P (untilDischarged s k G₂)`), and asks the rank
of `c` to be in the bound (`RankIn c.1 β`).  A rule on a formula over codes asks no equation: it
reads the meaning of a code (`[p.Means P]`, found by instance search) and applies the token rule
at the equation of the decoder at the label of the code (`Code.dec_means`,
`Level.untilContent_dec`).  A rule that opens an invariant takes `↑N ⊆ E`, by `solve_ndisj` by
default.  Levels are compared only by the guarantees: `s < t` for an always or an until, `s ≤ t`
for a done until, and a guarantee is raised to a higher level and never lowered
(`guarAt_mono_level`).

### 4.4 The share and the persistent part

An until is a share `Obl.assigned k q.half` of the obligation's assignment and a persistent part,
which holds the obligation's invariant and the registered entries (`Level.untilI_split`,
`Level.untilI_join`; `untilIGuar_split`, `untilIGuar_join` at the tokens).  The rules above are
stated on the whole.  A library that keeps the share in one place and the persistent part in
another, as the crash registry does (`docs/crash-registry.md`), uses the rules on the two pieces:

| rule | what it does |
|---|---|
| `Level.untilIPers_acc_assigned` | opens the invariant from the persistent part and any share, which rules out the discharged state: the invariant's half of the assignment and the left meaning, with the share given back |
| `Level.untilIPers_acc` | reads the left meaning: the share is given back, with the closing |
| `Level.untilIPers_discharge_drop` | discharges `k` in one model update from the persistent part, the user's half and the children; the left meaning is dropped |
| `Level.untilIPers_discharge` | opens the invariant, which gives the left meaning, and discharges `k` in a model update before the invariant is closed |
| `Level.untilIPers_acc_assigned_set_ndot` | opens the invariants of a set of untils with the namespaces `N₀.@k`; the left meanings are dropped |
| `Level.untilIPers_discharge_forest_threads` | discharges a forest below threads in one model update, from one resource `X` that entails every right meaning |

The two discharges differ in their shape.  `Level.untilIPers_discharge_drop` is a single model
update and drops the left meaning.  `Level.untilIPers_discharge` returns the left meaning when it
opens the invariant, and the discharge comes after, in a model update inside the opening.

The until registered with chosen properties has the same pieces: `Level.untilIPersAs_init`,
`Level.untilIPersAs_acc`, `Level.untilIPersAs_discharge_drop` and `Level.untilIPersAs_discharge`.
In its discharges, and in every discharge at the tokens (`untilIGuarPers_discharge_drop`,
`untilIGuarPers_discharge_forest_threads`), the right formula is recorded from a resource `R` of
the caller's choice with its guarantee of the right property at the level `s` of the until, not
from a right meaning.  At a crash, `R` is the killer's fact.

## 5. The adequacy proof

### 5.1 The theorems

The general theorem (`Lantana/ProgramLogic/Adequacy/Temporal.lean`) holds under the bound
`.rank b` for any `b` above zero at which the program parameters fit (`hP`):

```lean
theorem plwp_adequacy_temporal {b : Ordinal.{2}} (hb : Rank.zero < b)
    (hP : LProgramRank B GF Expr State Event Val b) {Q : iProp B GF} {σ : State}
    {tp : ThreadPool Expr} {G : TrProp (EventCfg Expr State Event)}
    (hQ : ∀ es : List Event, Initial (.rank b)
      iprop(ownBaseIn (modelInit Idx 0) ∗ ownBaseIn (traceInit (σ, tp, es)) ∗ Q))
    (h : Q ⊢ initPieces σ tp -∗ Fair.counts (fun _ : Idx => some 0) -∗
      |==> ∃ (d : Label Ordinal.{2} B GF U → iProp B GF) (Ψ : ThreadId → Val → iProp B GF),
        ⌜DecBelow d b ∧ ∀ j v, Fits b (Ψ j v)⌝ ∗
        fupd (.rank b) d ⊤ ⊤ iprop(stateInterp σ [] tp ∗
          mupd (.rank b) d ⊤ ⊤ iprop(∃ (s : Ordinal.{0}) (P : iProp B GF),
            guarAt (.rank b) d s P G ∗ P ∗
            (P -∗ mupd (.rank b) d ⊤ ⊤
              iprop([∗list] j ↦ e ∈ tp, plwp (.rank b) d ∅ ⊥ j ⊤ e (lwp.liftTerm j Ψ))))))
    {τ : Trace (EventCfg Expr State Event)} (hτ : FairFrom Idx σ tp τ) : G τ
```

The runs are the fair runs from the initial configuration, `FairFrom Idx σ tp τ`: a behavior
(`isBehavior`), fairly scheduled (`fairScheduling`), on which the declared fairness assumptions
hold (`Fairness.Assumptions.hold (τ.map EventCfg.cfg)`), whose current position is the first and
has the configuration `(tp, σ)`.  The run is a run with events: `isBehavior` and `fairScheduling`
are those of the thread system of runs, in which a thread's step emits exactly the events
recorded at the next position.  The events that the run records at position `0` are not
constrained and are never read.

The premise `hQ` says that the initial element of the cells of the model and of the trace layer,
beside the user's resource `Q`, holds in a world with no cell under the bound registered and every
name enabled (`Initial`, the package's).  From `Q`, the pieces of the initial threads and the
counts of all declared fairness assumptions at `0`, a basic update chooses a decoder `d` that fits
below `b` and postconditions `Ψ` that fit at `b`; then, at `d`, a masked update gives the state
interpretation at no events and, under a model update, a level `s`, a resource `P` that guarantees
`G` at `s` and, from `P`, the judgments of the initial threads against no call.

The pieces of an initial thread `j` are its empty bill `thCarriers j ∅` and, if it is not crashed,
its running handle and empty children `thActive j ∗ thKids j ∅`; the model holds the node of a
crashed one (`docs/model.md`, §4).  Their list over the pool is `initPieces σ tp`, a reducible
definition; `initPieces_of_not_crashed` gives the plain list when no initial thread is crashed.
The premise gives the state interpretation after the pieces and the counts, so that a state
interpretation may hold them (a ledger with every thread's bill, for instance), and chooses the
decoder after a basic update, so that the decoder may read ghost names allocated in it: the
package's soundness of masked updates takes the decoder after a basic update
(`fupd_soundness_of_holds`).  The postconditions must fit at `b` because the running system holds
the running threads, and a record ranges over the systems that fit (§2).

Beside it (`Lantana/ProgramLogic/Adequacy/Safety.lean`):

- `plwp_adequacy_safety`: for postconditions `⌜Φ i v⌝`, Iris-style safety, `safetyIris j Φ τ`: no
  thread of the pool is ever stuck, and `j`, once a value `v`, satisfies `Φ j v`.  It asks
  nothing of fitting, and holds under any bound.
- `plwp_adequacy_temporal_safety`: the premise of temporal adequacy with the postconditions
  `⌜Φ i v⌝` gives `G τ ∧ safetyIris j Φ τ`.
- `plwp_adequacy_temporal_notStuck`: for a nonempty pool, the premise of temporal adequacy gives
  `G τ` and that no thread is ever stuck: the form for a language without values.

At a theory (`Lantana/ProgramLogic/Formula/Adequacy.lean`), `Theory.plwp_adequacy_temporal`,
`Theory.plwp_adequacy_safety`, `Theory.plwp_adequacy_temporal_safety` and
`Theory.plwp_adequacy_temporal_notStuck` choose no decoder: the bound is that of the level, the
decoder that of what is known, `L.dec T.known`, and the premise is stated with `L.fupdAt`,
`L.mupdAt` and `L.guarAt` at `T.known`.  The temporal forms ask the theory to preserve fitting
(`T.PreservesFits`), and the postconditions to fit at `Rank.succ r`, which a default argument
proves for a postcondition with a rank; the safety form asks neither.

At a signature of HeapLang (`Lantana/HeapLang/Sig/Adequacy.lean`), `Sig.plwp_adequacy_temporal`,
`Sig.plwp_adequacy_safety`, `Sig.plwp_adequacy_temporal_safety` and
`Sig.plwp_adequacy_temporal_notStuck` prove `hQ` themselves (§5.2), and their premise starts from
the initial resources of the run, `S.initRes σ tp`: for each thread its token, its running
handle, its empty children and its empty bill, the counts of the fair choices at zero, and the
heap of `σ` as points-to (`S.heapPointsTo σ`):

```lean
theorem plwp_adequacy_temporal {T : TrProp (EventCfg Exp State Empty)}
    {Ψ : ThreadId → Val → S.iProp}
    (h : S.initRes σ tp ⊢ S.mupd ⊤ ⊤ iprop(∃ (s : Ordinal.{0}) (P : S.iProp),
      S.guar s P T ∗ P ∗ (P -∗ S.mupd ⊤ ⊤ ([∗list] j ↦ e ∈ tp, S.lwp j ⊤ e (lwp.liftTerm j Ψ)))))
    {τ : Trace (EventCfg Exp State Empty)} (hτ : FairFrom S.Idx σ tp τ)
    (hΨ : ∀ j v, Fits (Rank.succ S.rank) (Ψ j v) :=
      by exact fun _ _ => HasRank.fits_of_le RankLe.le) :
    T τ
```

Each is the theorem at the theory of the signature, since what is known closes the calls of the
judgments of the threads (`Theory.plwp_close`, `docs/program-logic.md`, §2.5).  The forms `_main`
(`Sig.plwp_adequacy_temporal_main`, …) take the premise of one main thread: from its token
`threadExpr 0 [] e`, its running handle, its empty children, its empty bill, the counts and the
heap.

What a closed example proves is the premise of one of these, once, at a variable signature `S`,
since an instance stated at `{S : Sig}` is not found at a closed signature
(`docs/interface.md`, §1); the closed theorem is one application at the closing signature.
`Lantana/HeapLang/Examples/FlagFork.lean`: the main thread makes a flag, forks a thread that sets
it, waits for it and returns `42`.

1. The specification of the main thread is a triple at every context.  It holds the bill of two
   obligations of its thread at layer `1`, `kr`, the commitment to return `42`, and `kc`, the
   commitment to make a flag, stored as a finally, which it discharges:

   ```lean
   theorem main_spec : ∃ μ : Measure, ∀ (i : ThreadId) (kr kc : OblId),
       l{{ thCarriers i {kr, kc} ∗ ([∗set] g ∈ ({kr, kc} : OblIds), Obl.fuel g 1 μ) ∗
           thKids i {kr, kc} ∗ ⌜kr ≠ kc⌝ ∗ oblKids kc ∅ ∗ finallyI 2 flagN kc 1 someFlag }}
         hl(v(&main) #()) @ i
       l{{ RET v42; thCarriers i {kr} ∗ thKids i {kr} }}
   ```

2. The resource of the closed theorem, `mainRes i μ`, binds the two obligations by an existential
   and holds the two finallys with the bill, the fuel and the children:

   ```lean
   def mainRes (i : ThreadId) (μ : Measure) : S.iProp :=
     iprop(∃ kr kc : OblId, finallyI 0 returnN kr 1 (exits v42 @ i) ∗
       finallyI 2 flagN kc 1 someFlag ∗
       (thCarriers i {kr, kc} ∗ ([∗set] g ∈ ({kr, kc} : OblIds), Obl.fuel g 1 μ) ∗
         thKids i {kr, kc} ∗ ⌜kr ≠ kc⌝ ∗ oblKids kr ∅ ∗ oblKids kc ∅))
   ```

3. Its guarantee is checked: `guar_mainRes`, `⊢ mainRes i μ ⊨ₜ[3] gMain i`, by `guar_check`.  The
   finally of `kr` is at level `0`, its content the token of the thread, a state fact.  The
   finally of `kc` is at level `2`: its content holds a flag, whose always is at level `1`, and
   the flag's guarantee holds from level `2` on (`Flag.guarOfAt_isFlag`).  The resource is read
   one level above the finallys, at `3`.  The check takes the existentials over the obligations
   as ghost, and accepts at once the `⌜True⌝ₜ` that `gMain i` states for the bill and the rest;
   the property of the runs, `rMain i`, follows from `gMain i` (`gMain_external_subset`).
4. `main_pre` is the premise of `Sig.plwp_adequacy_temporal_main` at the initial state:

   ```lean
   theorem main_pre :
       threadExpr 0 [] hl(v(&main) #()) ⊢ thActive 0 -∗ thKids 0 ∅ -∗ thCarriers 0 ∅ -∗
         Fair.counts (fun _ : S.Idx => some 0) -∗ S.heapPointsTo σ0 -∗
         |={⊤}=>m ∃ (s : Ordinal.{0}) (P : S.iProp), (P ⊨ₜ[s] rMain 0) ∗ P ∗
           (P -∗ |={⊤}=>m LWP hl(v(&main) #()) @ 0
             {{ lwp.liftTerm 0 fun _ v => iprop(⌜v = v42⌝) }})
   ```

   It allocates the two obligations below thread `0` as finallys (`Level.finallyI_alloc`), gives
   `mainRes 0 μ` at level `3` with its guarantee weakened to `rMain 0` (`guarAt_weaken`), and,
   from it, applies `main_spec` at the empty context under `Sig.glwp_mupd`; at the end it
   discharges `kr` and terminates the thread (`Sig.terminate_finally`, by
   `Level.finallyI_discharge_mupd` and `Th.terminate`).
5. The closed theorems are applications at `heapSig`, with the fair run given by its parts:

   ```lean
   theorem main_adequacy (τ : Trace (EventCfg Exp State Empty)) (hbeh : isBehavior τ)
       (hfair : fairScheduling τ) (hpos : τ.pos = 0) (hinit : (τ.seq 0).cfg = (tp0, σ0)) :
       rMain 0 τ :=
     Sig.plwp_adequacy_temporal_main (S := heapSig) main_pre
       ⟨hbeh, hfair, Fairness.Assumptions.hold_empty _, hpos, hinit⟩
   ```

   `main_safety_adequacy` is the second component of `Sig.plwp_adequacy_temporal_safety_main`,
   and `main_liveness_safety` the pair.

The proof of `plwp_adequacy_temporal`:

1. The behavior carries no thread label.  The proof chooses a schedule of it and fairness
   counters under that schedule (`exists_fair_schedule_schedCounters`), and counters of the
   declared assumptions (`Fairness.Assumptions.exists_counters`); with the history of the first
   position they are a fair run at position `0` (`FairFrom.exists_fairRunAt`).
2. It starts from the initial elements (§5.2) and the user's premise, which chooses the decoder.
3. The judgment is a running system with the one-step property: `sysLwp β d` is the registry
   state, the whole of its base and the running threads of the pool for some postconditions that
   fit, its physical step `physStep_lwp` is one step of the run (`run_step`, §5.3), and
   `sysStep_lwp` gives the one-step property at every level from it (`sysStep_sysOf`, §3), since
   the system fits (`fitsUnder_sysLwp`).
4. `plwp_adequacy_from` runs the program logic from a position `n`: the user's model update
   gives `P`, its guarantee at a level `s` and the judgments; `P` gives the record of `G` at `n`
   at the level `s`, which is eliminated after the first step, against the bundle of the check at
   `n`, `sysStep_lwp` at `s` and the registered records that the system gives.
5. The derivation ends in a masked update of the pure fact `G ⟨0, τf⟩` at the decoder that the
   premise chose, which soundness (`fupd_soundness_of_holds`, from `hQ`) turns into the fact.

### 5.2 Allocation

The cells of the model and of the trace layer are components of the base with no ghost name, so
nothing is allocated by name.  Their initial elements, `modelInit Idx 0` and `traceInit (σ, tp,
es)`, which `hQ` holds, give under a basic update (`ownBaseIn_init`): the model at step `0`, with
no obligation and no witness, at the view of the initial configuration; the pieces of the initial
threads and the counts of all fairness assumptions at `0` (§5.1); the history with its first
entry, which has the events that the run records at position `0`; and the empty registry with the
whole of its base.  The history interpretation is built after the user's premise gives the state
interpretation (`historyTInterp_init`).  At a signature, the initial element of the whole core,
with the authorities of the empty heap and of the thread map, is initial under the bound of the
signature, and the heap of `σ` is allocated from it by an update, before the premise.

### 5.3 One step of the run

The threads are a pool `tp` with a postcondition function `Ψ`.  In `threadsRun β d tp Ψ`, each
thread `j` has its postcondition `lwp.liftTerm j Ψ v` if it is a value `v`, and its judgment
`plwp β d ∅ ⊥ j ⊤ e (lwp.liftTerm j Ψ)` otherwise (`threadRun`).  After a step, the forked threads
`tp.length + k` get the postcondition `forkPost` (`postFork Ψ L.forkPost tp.length`).

`run_step` simulates the step of the run at position `n` by the judgments of the threads.  From
the history and temporal interpretation, the model at the view of `τf n` and the running threads,
it gives, under one masked update, the same at `n + 1` with the facts about the step
(`runStepPost`).  First, no thread of the pool is stuck at `n`: the judgment of a stuck thread
proves that it can step (`run_step_stuck`), whichever thread it is.  Then the proof inverts the
trace step of the thread that the schedule names at `n`:

- It steps, crashed or not (a crashed thread is not a value), and its judgment takes the step at
  the events that the run records at the next position (`run_step_step`), so that the new entry
  of the history matches the run: the model update before the step, the progress round with the
  witnesses of `mprog_exists_step` (§5.4) and the fairness witnesses moved by the counters of the
  assumptions (`Fairness.Assumptions.move_rel`), the physical round, and the model update after
  the step.  The forked threads start running, and the threads that became values run the model
  updates of their postconditions.
- It is a value: the configuration stutters and no event is emitted (`run_step_done`), the
  history gains an entry with no events, the model moves to the next step index
  (`modelInterp_step_pos`), and the measures drop through the counters (§5.4).  A stutter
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
crashed thread, which therefore owns nothing (`modelInterp_not_owner_of_crashed`).  `run_step`
uses it before and after the progress round (`obligationsThreadActive_keep`).

### 5.5 Safety

Safety is derived from `run_step` rather than proved by a second simulation.  `safeNow j Φ` is
the pure safety facts at the current position (no thread of the pool is stuck, and a terminated
`j` satisfies `Φ j`), and the trace property `safetyIris j Φ` is `□ₜ` of them.
`threadsRun_safety` proves `safeNow j Φ` at every position `n + k`, each under a masked update,
by induction on `k`, each step being one `run_step`: the step gives that no thread is stuck at
`n`; the postcondition of `j` gives `Φ j v` whenever `j` is a value `v`
(`threadsRun_ifTermVal`), and it does not change across steps.  The facts are pure, so the
updates of all positions combine into one (`fupd_pure_forall`), and soundness gives
`safetyIris j Φ`.  `plwp_adequacy_safety` starts the run as temporal adequacy does, with the
registry state as the interpretation of the temporal layer, initialized from the empty registry
(`historyTInterp_init`); it reads no record, so it holds under every bound and nothing needs to
fit.
`plwp_adequacy_temporal_safety` uses the resource that guarantees `G` only for the judgments it
gives.

## 6. A worker that crashes

`Lantana/Examples/CrashWorker/` verifies end to end a small language whose threads crash (the idea
is in `docs/activity.md`, §3).

- `Lang.lean`: the language, a worker `work n`, a killer and a reviver over a boolean state,
  "the worker is alive"; the worker is crashed while the state is `false` (`instCrash`), and
  its evaluation contexts are the trivial ones (`instEvContext`; `docs/program-logic.md`, §2.1).
  The ghost state of the language is one ghost variable of the state and of "the worker has
  finished" (`StVarR`), in any base that holds it (`StVarIn`); the state interpretation
  `crashInterp` holds half of it, and `doneOrCrashed`, a fraction of it, has the state fact
  `σ = false ∨ fin tp` (`stateFact_doneOrCrashed`).
- `Step.lean`: the step rule `glwp_step`, which is `glwp_lift_step_nodes_si` for this language,
  and which threads a step crashes or recovers.
- `Kill.lean`: the worker's forest of obligations (`HangsBelow`), each a finally of
  `doneOrCrashed` in the namespace `oblN.@j` of its obligation `j`, at a level `L`; the shared
  invariant `crashInv`, which holds, by the state, the worker's node with its obligations (or,
  after a revival, its empty node), the discharges once it is crashed, and nothing once it has
  finished; and `killer_spec`.  The killer's step that crashes the worker opens the invariants of
  the whole forest before the step (`Level.untilI_acc_assigned_set_ndot`), discharges the forest
  with the crash disjunct inside the physical round
  (`Level.untilI_discharge_opened_forest_threads`), hands the emptied node in, and closes the
  invariants after the round.
- `Worker.lean`: `worker_spec`, by coinduction (`lwp_cofix`; `docs/program-logic.md`, §2).
  Alive, the worker pays its bill; at `work 0` it discharges the forest in the same way, with
  the first disjunct, and ends its thread; crashed, it steps for free and gets its bill back
  empty.
- `Reviver.lean`: `reviver_spec`.  Reviving a crashed worker receives its node from the physical
  round and puts it back in the shared invariant; the worker goes on with no obligation.
- `Adequacy.lean`: the worker's obligations, `k` with a chain of any length below it
  (`worker_obligations_alloc`, `chain_alloc`), finallys whose guarantee is inferred
  (`guar_finallyI_doneOrCrashed`), and `CrashWorker.adequacy` and `CrashWorker.revive_adequacy`:
  on every fairly scheduled behavior of `[work N, kill]` and of `[work N, kill, revive]`, started
  alive, eventually the worker has finished or is crashed.  The killer may give up, so the
  worker's obligation is needed; with the reviver, a crashed worker may recover and finish later.
  The closed world is the standard core over the ghost variable and the cells of the model and of
  the trace layer (`Core`, `level`, `theory`), and each theorem applies
  `Theory.plwp_adequacy_temporal` at `theory`.

### 6.1 The same on the crash registry

`Lantana/Examples/CrashGroup/` verifies a killer and two workers that one step crashes together,
on the crash registry (`docs/crash-registry.md`) and with no invariant that holds an obligation.

- `Lang.lean`, `Step.lean`: the language (`work n`, `kill`, the value `ret`; one boolean, "the
  workers are alive"), and a state interpretation `groupInterp` over a list of recorded facts
  (`FactsR`) with two persistent records that the group's readings need: "the state is `false`"
  and "thread `j` has returned".
- `Group.lean`: the group.  Its readings `groupReadings` are stated without ghost state: the
  goal of a tag, "thread `i` has returned or the state is `false`", the link "each worker has
  returned or a promise `done i` is registered", and the dead state "the state is `false`".  The
  registry `groupS` at a level has the tags `done i` and `mid i`.  `memInv` is the invariant on
  the membership: it holds the outer half of the record of the members, tied to the pool (a
  worker is a member or has returned), and has a branch for the dead group.
- `Worker.lean`: `worker_spec`.  A worker makes a nested promise `mid i` below its promise
  `done i`, whose left side is a resource of its own (`True` for one worker, a unit of its fuel
  for the other), reads it at a step, and discharges it.  When it returns it discharges `done i`,
  ends its membership through `memInv` (`member_end`), and terminates its thread.  Crashed, it
  loops.  The proof is a coinduction (`lwp_cofix`).
- `Killer.lean`: `killer_spec`.  The killer's step may kill or give up.  Once the step is
  known to kill, the killer opens the membership invariant and the registry (`crash_open`); in
  the step's update, `crash_close` discharges every promise of the group with "the state is
  `false`" and hands the members' nodes in.  That every killed thread is a member comes from
  `memInv` and the state interpretation.
- `Adequacy.lean`: the start allocates the registry, makes `done 1` and `done 2` and
  registers; `CrashGroup.adequacy`: on every fairly scheduled behavior of
  `[kill, work a, work b]`, started alive, each worker eventually has returned or the state is
  `false`.  It follows from the registry's guarantee by `eventually_of_spec`
  (`eventuallyReturnedOrDead_of_spec`).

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
3. The registry is an always: it guarantees `□ₜ spec Y` (`docs/crash-registry.md`, §5), and the
   proof puts it in the resource that guarantees the top-level formula.  Its reading says, at
   every position: the group is dead, or the link's reading holds and every registered promise's
   until holds.
4. On traces, `eventually_of_spec` turns that into "where `T` holds, eventually `B`" for one
   group at one position, and `leadsTo_of_groups` into "`T` leads to `B`" along a run on
   which groups succeed one another.
5. The goal that a persistent resource can guarantee says "… or the group is over", not "…
   or the crash happens at this position".  A fact of the machine's runs, "a group ends only by
   its crash", turns the first into the second (`leadsTo_or_powerOff_of_leadsTo_or_gen_lt` in
   ToyMach), and where crashes stop, the plain form follows
   (`eventually_leadsTo_of_leadsTo_or`).

`Lantana/Examples/CrashGroup/` is the smallest instance (§6.1).  ToyMach's two liveness items are
instances across eras (`docs/toymach.md`, §8 to §10): the secondary's promise that it halts,
made once per era at the power-on; and the device's standing promise of one more pop,
discharged and made anew at every pop, from which "every byte sent is eventually emitted or
the power is off" follows by an induction on traces.

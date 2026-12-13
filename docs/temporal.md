# The temporal layer: traces, thread systems, and fairness

`Lantana/Temporal` is the part of Lantana that knows nothing about Lantana's language or about
Iris: traces of an arbitrary configuration type, trace properties with the operators of linear
temporal logic, thread systems, and the attempt–grant theory of fairness.  Lantana's language is
an instance (`Lantana/ProgramLogic/Configuration.lean`): its runs are traces of positions,
`Trace (EventCfg Expr State Event)`, each a configuration with the events of the step into it,
and its language-specific atoms read the state and the events so far
(`Lantana/Trace/StateAtom.lean`).  The layering is
`Init < Prelude < Temporal < Algebra < BaseLogic < ProgramLogic < Trace`, above the package
`NoStepIndex` (`scripts/check-imports.sh`).

| module | what it defines |
|---|---|
| `Lantana/Temporal/Trace.lean` | `Trace C`, `AProp C`, `TrProp C`, the atoms, the connectives and their notations, entailment `⊆`, the fixpoints |
| `Lantana/Temporal/TracePropRules.lean` | the rules of entailment, duality, infinitely often, `Absolute` |
| `Lantana/Temporal/LeadsTo.lean` | leads-to `⇝ₜ`, its rules, the form with an exception |
| `Lantana/Temporal/ThreadSystem.lean` | the class `ThreadSystem C`, behaviors, schedules |
| `Lantana/Temporal/Fairness/MissHit.lean` | the engine: counters on positions (not an interface) |
| `Lantana/Temporal/Fairness/AttemptGrant.lean` | the core: attempt–grant fairness over trace properties and its counter |
| `Lantana/Temporal/Fairness/FairnessAssumption.lean` | `FairnessAssumption`, the step-local pair a language instance declares, and its counter's moves |
| `Lantana/Temporal/Fairness/Action.lean` | `Action`, strong and weak fairness, the recipes `strong` and `weak` |
| `Lantana/Temporal/Fairness/OwnView.lean` | the recipe `own`: a thread's view of an action, its soundness and completeness |
| `Lantana/Temporal/Fairness/Scheduling.lean` | fair scheduling as an action; `fairScheduling`; the counters under a schedule |
| `Lantana/Temporal/Fairness/FairLabel.lean` | fair labelling: a fair behavior has a fair schedule, with counters |

## 1. Traces and trace properties

A trace `τ : Trace C` is a position `τ.pos` in an infinite sequence `τ.seq : Nat → C` of
configurations; `τ.now` is the current configuration and `τ.next` the trace one position later.
`τ.map f` is the trace of the images of the configurations under `f : C → D`, at the same
position (`Trace.map`).
There is no coinduction: a trace property `TrProp C := Trace C → Prop` is a predicate on traces
read at the current position, so temporal reasoning is ordinary classical reasoning about
positions.  `AProp C := C → Prop` are the atomic propositions, predicates on one configuration.

Three atoms read the trace: `TrProp.atomic P` (the atomic proposition `P` at the current
configuration), `TrProp.step R` (the relation `R` between the current configuration and the next
one), and `TrProp.atPos f` (a fact about the current position).  The connectives are `⌜p⌝ₜ`, `∧ₜ`,
`∨ₜ`, `→ₜ`, `¬ₜ`, `∀ₜ`, `∃ₜ`, `□ₜ` (always), `◇ₜ` (eventually), `○ₜ` (next) and `Uₜ` (strong until),
scoped in `Lantana.TrProp`.  The subscript keeps them apart from Iris's `□` (persistently), which
Lantana's propositions use, and from Lean's own connectives.  Entailment `R ⊆ S` is validity of
`R →ₜ S`.

`Lantana.Temporal.TracePropRules` has the rules of entailment for every connective, coinduction
for `□ₜ` and induction for `Uₜ`, the classical dualities, the position-level readings
(`always_eventually_iff`, `eventually_always_iff`) and the *absolute* properties, those the same
at every position of a run (`TrProp.Absolute`): every `□ₜ ◇ₜ`, `◇ₜ □ₜ` and implication between
such is absolute, and so is every fairness property below.  `TrProp.Along P τ` reads a trace
property along the run of `τ` as a predicate on positions; it is how the fairness theory talks to
its engine.

`P ⇝ₜ Q` (leads to, `TrProp.leadsTo`) is `□ₜ (P →ₜ ◇ₜ Q)`: wherever the trigger `P` holds from
the current position on, the goal `Q` holds then or later.  `Lantana/Temporal/LeadsTo.lean` has its
reading at positions (`leadsTo_iff`) and its rules: reflexivity, transitivity, weakening on both
sides, a disjunction of triggers, and what it gives with `◇ₜ P` and with `□ₜ ◇ₜ P`.  It is
absolute when its trigger is.  The form with an exception is leads-to at a disjunction,
`P ⇝ₜ (Q ∨ₜ X)`: the goal or the exception `X`, a crash for example.  Its transitivity keeps the
exception (`leadsTo_or_trans`), and on a run where the exception eventually stops the plain form
holds from some position on (`eventually_leadsTo_of_leadsTo_or`).

## 2. Thread systems

A thread system is a type of configurations with, for each thread id, the *trace step* of the
thread (its step, or its stutter) and its *activity*:

```lean
class ThreadSystem (C : Type) where
  step   : ThreadId → C → C → Prop
  active : ThreadId → C → Prop
```

The class has no laws; whatever a proof needs of an instance is a hypothesis.  Over it:
`stepOf i` (the thread at `i` takes a trace step at the current position), `active i`,
`inactive i`, and `isBehavior := □ₜ ∃ₜ i, stepOf i` (some thread steps at every position from
the current one on).  `stepOfInfOften i := □ₜ ◇ₜ stepOf i`.

Traces carry no thread label.  A *schedule* `sched : Nat → ThreadId` names a thread at each
position; `scheduled sched i` says the schedule names `i` at the current position, and
`schedule sched := □ₜ ∃ₜ i, scheduled sched i ∧ₜ stepOf i` says the named thread steps at
every position.  Schedules are proof instruments: no behavior and no assumption mentions one,
and the adequacy proof chooses one (section 3.6).

Lantana has two instances (`docs/program-logic.md`, §1).  On runs, whose positions are
configurations with the events of the step into them, the step of a thread is its trace step,
its primitive step or its stutter as a value or when stuck, that emits exactly the events of
the next position.  On configurations it is the trace step with some events.  In both a thread
is active when it is in the pool, not a value, and not crashed (`Cfg.Crashed`, the threads the
language declares crashed).  Behaviors and fair scheduling are those of runs; the declared
fairness assumptions are over configurations and read a run through `Trace.map`.

## 3. Fairness

### 3.1 The idea

Fairness is about two kinds of positions of a run, the *attempts* and the *grants*.  A *hit* is a
granted attempt and a *miss* a refused one.  Attempt–grant fairness says that infinitely many
misses force infinitely many hits, `□ₜ ◇ₜ miss →ₜ □ₜ ◇ₜ hit`, equivalently that infinitely many
attempts force infinitely many hits.  It is the same as the existence of a *counter*
`δ : Nat → Nat`, the budget of refusals before the next grant: zero at a hit, one more at a miss
than at the next position, unchanged where there is no attempt.  Everything else in the theory
is an instance of this one equivalence, and the counter is what the program logic turns into
fairness credits.

### 3.2 The engine and the core

`MissHit` (`Lantana/Temporal/Fairness/MissHit.lean`) proves the equivalence by arithmetic on
positions, for two position predicates: the counter is the number of misses before the next hit
(`MissHit.fair_iff_counter`).  It is not part of the theory's interface.

`AttemptGrant` (`Lantana/Temporal/Fairness/AttemptGrant.lean`) is the core, over two trace
properties `attempt` and `grant`: `hit`, `miss`, `fair attempt grant`, `isCounter attempt grant δ`,
and `certain attempt grant` (every attempt is granted).  Its theorems are stated once, for every
instance below: the meaning (`fair_iff_attempt`), the counter (`fair_iff_counter`) and its three
rules (`counter_reset`, `counter_drop`, `counter_stay`), what the counter bounds
(`counter_bounds_misses`), restriction to fewer attempts (`fair_mono`, `fair_mono_of_subset`) and a
certain grant (`fair_of_certain`, `counter_zero_of_certain`).

### 3.3 The declared notion: `FairnessAssumption`

A language instance declares its fairness assumptions as values of

```lean
structure FairnessAssumption (C : Type) where
  attempt : C → C → Prop
  grant   : C → C → Prop
```

an attempt–grant pair whose attempts and grants are decided by the transition at each position.
`a.attempted := step a.attempt`, `a.granted := step a.grant`, and `a.holds` is the core's
fairness of that pair.  Because the pair is step-local, what a transition does to the counter is
a function of the transition alone, `a.counterMove c c' : CounterMove` (`reset` at a granted
attempt, `drop` at a refused one, `stay` where there is no attempt), and the counter's rules
read by the move (`counter_reset`, `counter_drop`, `counter_stay`,
`isCounter_iff_counterMove`, `isCounter.counterMove_rel`).  This is the interface the program
logic consumes: one counter per declared assumption, followed at every step by the move of that
step (`docs/fairness.md`).

### 3.4 Actions, and the recipes for assumptions

An action is the usual state form of a fairness assumption, an enabling condition on the
configuration and a grant relation on the step:

```lean
structure Action (C : Type) where
  enabled : C → Prop
  grant   : C → C → Prop
```

Its strong fairness is the textbook `a.strongFair := □ₜ ◇ₜ a.enabledNow →ₜ □ₜ ◇ₜ (a.enabledNow
∧ₜ a.granted)` and its weak fairness `a.weakFair` has `◇ₜ □ₜ a.enabledNow` as premise.  Both
are assumptions by a recipe: `a.strong := ⟨fun c _ => a.enabled c, a.grant⟩` with
`a.strong.holds ↔ a.strongFair`, and
`a.weak := ⟨fun _ _ => True, fun c c' => ¬ a.enabled c ∨ a.grant c c'⟩` with
`a.weak.holds ↔ a.weakFair`.  Where the enabling condition is *convex* along the run (true in
between any two positions where it is true, `a.convex`) the two coincide
(`strongFair_iff_weakFair_of_convex`).

The third recipe is a thread's *own view* of an action,
`a.own i := ⟨fun c c' => step i c c' ∧ a.enabled c, a.grant⟩`: the attempts are the thread's own
steps from a configuration where the action is enabled (`Lantana/Temporal/Fairness/OwnView.lean`).
Its counter moves only at the thread's own steps (`own_counterMove_stay_of_other`), which makes it
the cheap path for the program logic.  The view is sound when every grant is one of the thread's
transitions (`a.OwnGrant i`; `own_holds_of_strongFair : a.strongFair ⊆ (a.own i).holds`), and it
loses nothing when the thread is scheduled infinitely often and the enabling condition persists
(`a.persists i`, which follows from stability under the other threads' steps, `a.Stable i`;
`strongFair_of_own_holds`, `strongFair_iff_own_holds`).

### 3.5 Fair scheduling

Fair scheduling is one more action: `Sched.action i := ⟨ThreadSystem.active i,
ThreadSystem.step i⟩`, enabled where the thread is active and granted at its trace step.
`Sched.strongFair i` is its strong fairness, `Sched.assumption i := (Sched.action i).strong` the
assumption, and `fairScheduling := ∀ₜ i, Sched.strongFair i` is the hypothesis of Lantana's adequacy
theorems: a thread active infinitely often steps infinitely often.  It names no scheduled
thread.  For a thread system whose activity is convex, this is the usual weak fairness.  Lantana's
is convex for a thread that, once crashed, stays crashed (`Cfg.StaysCrashed`, always so in a
language that never crashes, such as HeapLang): the thread is active from its fork until it
becomes a value or crashes (`Cfg.sched_strongFair_iff_weakFair`).  A crashed thread may recover
in general.

A thread's own view of its scheduling is trivial: its attempts are its own steps, so every
attempt is a grant and the counter is zero.  The scheduling counter that adequacy uses is the
one of the strong form, read under a schedule.

### 3.6 The schedule and the counters adequacy uses

Adequacy needs one owner per step and a decreasing measure for every waiting thread.  Fair labelling
(`Lantana/Temporal/Fairness/FairLabel.lean`, `exists_fair_schedule`) shows that a behavior on which
every thread is fairly scheduled has a schedule that names every thread active infinitely often
infinitely often while active, by a diagonal construction.  Under such a schedule the *fairness
counters* exist: `schedCounters sched γ` says that at every position each thread is inactive, or
active and either named by the schedule or with a strictly decreasing counter `γ n i`, and
`exists_fair_schedule_schedCounters` produces both the schedule and the counters from `isBehavior τ`
and `fairScheduling τ`.  The adequacy proofs thread `schedule sched ⟨0, τf⟩` and
`schedCounters sched γ ⟨0, τf⟩` along the run and bound the fair-scheduler witnesses by
`fairMeasure (γ n)`.

## 4. Naming

Namespaces follow the structure: `Lantana.TrProp` for trace properties, `Lantana` for thread
systems, behaviors and fair scheduling, `Lantana.Fairness` for the theory with the namespaces
`MissHit`, `AttemptGrant`, `FairnessAssumption`, `Action` and `Sched`.  The case of a name
follows its type (`docs/naming.md`).  A trace property is lowerCamelCase, whether it speaks of
the whole run (`fair`, `isCounter`, `certain`, `strongFair`, `weakFair`, `convex`, `persists`,
`isBehavior`) or of one position (`hit`, `miss`, `attempted`, `granted`, `enabledNow`, `stepOf`,
`active`), and so are the fields of structures.  A proposition is UpperCamelCase: a property
of an action or of a relation (`OwnGrant`, `Stable`), and the engine's propositions about
positions (`MissHit.Fair`, `MissHit.IsCounter`), of which `AttemptGrant.fair` and `isCounter`
are the trace properties.  A theorem over an action or an assumption takes it as its argument
`a`.  Theorems read `conclusion_of_hypothesis` (`own_holds_of_strongFair`) or
`subject_property` (`counter_reset`), equivalences `x_iff_y`
(`strongFair_iff_weakFair_of_convex`).  A statement whose hypotheses and conclusion are trace
properties is an entailment `⊆`, named `subset` (`fair_mono_of_subset`); one with a pure
hypothesis is stated at a trace `τ`.

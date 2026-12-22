# The program logic

The program logic of Lantana is a weakest precondition for one thread of a language with a
thread pool, in which every step pays for the obligations of the thread.  This document describes
the configurations, their steps and the runs with their events (§1), the judgment `glwp` and one
of its steps, its call specification, its coinduction hypotheses and its rules (§2), its
evaluation contexts (§2.1), the propositions it is stated over and the rank at which it fits
(§2.2), stored code (§2.3), libraries given by call specifications and their closing (§2.4),
claims and knowledge (§2.5), the lifting lemmas (§3), HeapLang's laws (§4) and the tactics that
take HeapLang's steps (§5).  What a step does to the obligation model (the rounds, the nodes of
crashed threads) is in `docs/model.md`, §4 and §5; the words in which a library of HeapLang states
the judgment at a signature (`S.lwp`, the triple, the claims) are in `docs/interface.md`.

The judgment is defined in `Lantana/ProgramLogic/WeakestPre/`: `Program.lean` (what it takes from
the program), `Core.lean` (an update of a thread and one step of the program), `Step.lean` (one
step against a call specification and the up-to closure), `WeakestPre.lean` (the judgment, its
coinduction and its rules), `Fits.lean` (the rank at which it fits), `CallSpec.lean`, `Call.lean`
and `Simulation.lean` (call specifications), and the lifting lemmas (§3).  A step pays through
the interface of the obligation model, `Lantana/ProgramLogic/Obligations/Defs.lean`
(`docs/model.md`, §7).  Claims are in `Lantana/ProgramLogic/Knowledge/` and their form at the
formula layer in `Lantana/ProgramLogic/Formula/`.

## 1. Configurations, thread steps, runs and activity

Languages are Iris-Lean's (`Language`, `EctxLanguage`, `EctxItemLanguage`), used as they are.
The program logic needs a `Language` and the evaluation contexts that it declares, an Iris-Lean
`EvContext` (§2.1); it does not need an `EctxLanguage`.  `Lantana/ProgramLogic/Language.lean`
adds three things to Iris-Lean's classes.  A language declares its crashed threads by the class
`Crash`: whether the thread running an expression is crashed in a state, which is never the case
for a value.  Iris-Lean has only the identity as a `Language.Context`; Lantana adds the
composition of two contexts (`Language.Context.comp`) and, for an `EvContext`, the empty and the
composed contexts (`fillEmpty`, `fillComp`), which the bind rule and the calls need.  Last,
`EctxItemLanguage.fill_ctx_step_inj`: an expression that can step determines the context around
it, which HeapLang uses to recover the context of a thread (§4).

A configuration `Cfg Expr State` is a thread pool, `List Expr`, and a state; a thread id is a
position in the pool.  A step emits a list of *events*, what is visible of it from outside: a
byte on a wire, a power cut.  Most steps emit none.  Iris-Lean calls them observations, and
they are the argument `obs` of its `primStep`; Lantana's names say event.

A step of thread `i` that emits the events `es` (`ThreadStep i ρ₁ es ρ₂`) is Iris-Lean's
`primStep` of its expression: it replaces the expression and appends the forked threads, which
so get fresh ids.  Entries are never removed (`Cfg.isSome_mono`) and a value is never rewritten
(`TraceStep.get?_of_val`).  A trace step `TraceStep i ρ₁ es ρ₂` is a step, or a stutter when
the thread is a value (`ThreadDone`) or stuck (`ThreadStuck`); a stutter emits no event.  Stuck
executions are behaviors too, and safety adequacy shows that no thread of a verified program is
ever stuck (`Cfg.NotStuck`, `docs/adequacy.md`).

Runs.  A run is a trace of positions `EventCfg Expr State Event`, each a configuration
(`c.cfg`) with the events of the step that led to it (`c.events`).  Position `0` holds the
initial configuration, and what it records as events is never read.  The events so far,
`Trace.events τ`, are those of the steps into positions `1` to `τ.pos`, in order
(`Trace.events_next`); nothing cumulative is stored in a configuration or in a run.  Runs form
a thread system (`ThreadSystem`, `docs/temporal.md`): thread `i` steps from one position to the
next when its trace step leads from the one configuration to the other and emits exactly the
events recorded at the next position, and its activity is that of the configuration
(`Cfg.Active i`, below).  Traces carry no thread label, and the adequacy proof chooses the
schedule.

The crashed threads, activity and the declared fairness assumptions read configurations only.
They read a run through its configurations, `τ.map EventCfg.cfg` (`Trace.map`).  The
configurations form a thread system too, whose step is a trace step with some events
(`Cfg.step_def`); a step of a run is a step of its configurations (`EventCfg.step_cfg`), and
the configurations of a behavior form a behavior (`EventCfg.isBehavior_map`).

Thread `i` is crashed at `ρ` (`Cfg.Crashed ρ i`) when it is in the pool and the language declares
its expression crashed in the state of `ρ`.  The configuration comes first so that
`Cfg.Crashed ρ : ThreadId → Prop` is the set of crashed threads that the obligation model keeps
as its view of the pool (`docs/model.md`, §4).  A step *keeps the statuses* when
`Cfg.Crashed ρ₂ = Cfg.Crashed ρ₁`, which `Cfg.crashed_eq_of_iff` proves pointwise; in a language
that never crashes every step does (`Cfg.crashed_eq_of_never`).

Thread `i` is active (`Cfg.Active i ρ`) when it is in the pool, not a value and not crashed, and
inactive (`Cfg.Inactive`) otherwise.

A crashed thread may recover, so activity is not convex in general.  It is convex along a run on
which thread `i`, once crashed, stays crashed (`Cfg.StaysCrashed`, which holds in a language that
never crashes): the thread is active from its fork until it becomes a value or crashes, and
never again (`Cfg.active_convex`).  The proof rests on an inactive thread of the pool staying
inactive, since a value is never rewritten and a crashed thread stays crashed
(`Cfg.inactive_of_step_of_isSome`); the thread must be in the pool, because a fork may fill a
missing entry.  On behaviors this is `Cfg.convex_of_isBehavior`, and there fair scheduling
(`fairScheduling`, the strong fairness of each thread's scheduling action) is weak fairness
(`Cfg.sched_strongFair_iff_weakFair`).

## 2. The judgment and the phases of a step

What the judgment takes from the program besides its code is `LProgramG B GF Expr State Event
Val` (`Lantana/ProgramLogic/WeakestPre/Program.lean`): the interpretation `stateInterp σ es tp`
of the state `σ` after the events `es` of the run so far with the pool `tp`, and the
postcondition `forkPost i v` of a forked thread (`True` for HeapLang).  The program logic keeps
a ghost history with one entry per position, the state, the pool and the events of the step into
it: a cell of the trace layer (`TraceIn`, `Lantana/ProgramLogic/TraceCells.lean`), with no ghost
name.  The history interpretation `historyInterp h n σ tp` (`Lantana/ProgramLogic/History.lean`)
holds the authority over the history `h` of `n + 1` entries, the last at `(σ, tp)`, and the state
interpretation after the events of the history, so a proof learns the events so far from it and
never keeps a list of its own.  With the registry state of the temporal layer, `regStateFull β d`,
it is what the judgment threads between steps, `historyTInterp β d h n σ tp`
(`Lantana/ProgramLogic/Temporal.lean`; the registry is in `docs/adequacy.md`, §1).

The judgment `glwp β d J r g i E e Φ` (`Lantana/ProgramLogic/WeakestPre/WeakestPre.lean`) is the
weakest precondition of the expression `e` run by thread `i` at the mask `E` with the
postcondition `Φ`, under the bound `β` and at the decoder `d` of its masked updates (§2.2),
against the call specification `J` (§2.4), with two coinduction hypotheses `r` and `g` (below).
`plwp β d J g` is `glwp` at `r = ⊥`.  It has no step index and no later.  Its step functional is
`lwpPre β d W` (`Core.lean`): at a value `v`, the model update into the postcondition,
`mupd β d E E (Φ v)`; otherwise one step `lwp.step`, after which the thread continues in `W` at the
same mask and each forked thread `len + j` in `W` at the full mask with the postcondition
`lwp.liftTerm (len + j) forkPost`, that is `Th.done (len + j) ∗ forkPost (len + j) v`: a forked
thread closes its node before it ends.  A greatest fixed point lets a thread run for ever, as a
server loop does; liveness comes from the obligations, whose fuel every step pays (§3;
`docs/adequacy.md`).

`lwp.step β d i E e₁ ν` quantifies over every evaluation context `K` (with
`Language.Context (fill K)`, §2.1) and every pool `tp` in which thread `i` runs `fill K e₁`,
which lets HeapLang recover the context from the thread's token (§4).  For a history `h`, a
position `n` and a state `σ₁`, it is handed `historyTInterp β d h n σ₁ tp` and runs in phases:

1. the masked update to the empty mask, `fupd β d E ∅`;
2. the model's update at position `n`, `mupdBase β d n`, which may discharge an until and which
   proves `Reducible (e₁, σ₁)`;
3. for every step of `e₁` to `e₂` that forks the threads `efs` and emits the events `es`, the
   progress round `mprog` at the view of the old configuration (its thread count and its crashed
   threads `Cfg.Crashed (tp, σ₁)`), where the thread pays its bill, or nothing if it is crashed,
   and the fairness witnesses follow the move of the step under the declared fairness
   assumptions (`Fairness.Assumptions.move`);
4. the physical round `mphys` from that view to the view of the new configuration: the model
   moves to position `n + 1`, the forked threads' pieces come out, a model update runs, and the
   crashed threads change;
5. the model's update at position `n + 1`;
6. the masked update back to `E`, giving back the history interpretation extended by the new
   configuration and the events `es`, so that the state interpretation is at the events so far
   with `es` appended, and `ν e₂ tp.length efs`: the forked threads have the ids `tp.length`,
   `tp.length + 1`, ….

What the rounds do to the model is in `docs/model.md`, §5.  Compared with Iris-Lean's weakest
precondition, this one has a thread id, sees the history, quantifies over the context of the
thread, runs the rounds of the obligation model between model updates, and records the events of
each step where Iris-Lean's weakest precondition is given the events to come.

The call specification and the coinduction hypotheses.  One step against `J`, `lwpStep β d J W`
(`Step.lean`), is at a value the model update into the postcondition and otherwise an update of
the thread, `lwp.mupdAt β d i E e` (a model update that is handed the history interpretation of a
pool in which thread `i` runs `e`, and gives it back), in front of a step of the program
(`lwpPre β d W`) or a call of `J` whose continuation is in `W` (`LCallSpec.call`, §2.4).  At
`J = ∅` it is a step of the program (`lwpStep_empty`).  `glwp` is the generalized parameterized
coinduction (`Lattice.gpaco`) of `lwpStep β d J` up to the closure `lwpClo β d`: bind under an
evaluation context at a smaller mask, weakening by a masked model update, a masked model update,
and custody of the state interpretation (`lwp.bindClo`, `lwp.weakenClo`, `lwp.mupdClo`,
`lwp.stateInterpClo`).  In custody, the state interpretation at the current state, events and
pool is handed to a model update in front of the thread's next step, with the fact that the
thread runs its expression in that pool, and is given back at a mask `E'`, with the judgment under
a model update from `E'` back to `E` (`glwp_stateInterp_mupd_mask`, §3).  The closure does not
depend on `J` and is weakly compatible with the step (`lwpClo_wcompatible`), so every rule of the
closure holds at every `J`.

The coinduction hypotheses `r g : LConf B GF Expr Val → iProp B GF` are families of propositions
on the configurations `(i, E, e, Φ)` of the judgment (`LConf`).  `r` is usable at once
(`glwp_base : r (i, E, e, Φ) ⊢ glwp β d J r g i E e Φ`), `g` only after a step (`glwp_step`: one
`lwpStep` whose continuations are at `g g` proves the judgment at `r g`; `lwpPre_glwp` and
`call_glwp` are its two cases).  The plain judgment holds at any hypotheses (`glwp_of_plwp`),
`glwp_hyp_mono` raises them, a judgment against `J` is one against every larger specification
(`glwp_mono_callSpec`), and one at `∅` is one against every `J` (`glwp_of_empty`).  `⊥` is the
empty hypothesis (`noHyp`), an abbreviation, so that the proof mode sees `False`.

Coinduction.  A loop is proved by coinduction on a family of configurations along which the
thread, the mask, the expression and the postcondition may vary:

```lean
theorem glwp_cofix {l : LConf B GF Expr Val → iProp B GF}
    (h : ∀ g' : LConf B GF Expr Val → iProp B GF, (∀ a, g a ⊢ g' a) → (∀ a, l a ⊢ g' a) →
      ∀ a, l a ⊢ glwpConf β d J r g' a) :
    l (i, E, e, Φ) ⊢ glwp β d J r g i E e Φ
```

The body proves the family at `r g'` for a fresh `g'` above `g` that holds of the family itself,
so the family may be used only after a step, when the goal has come to `g' g'`: a loop cannot
prove itself without running.  This step takes the place of Iris's later.  `glwp_cofix_map` is the
form for a family indexed by data, `glwp_acc` the accumulating one, and `plwp_pcoind` the
coinduction of the greatest fixed point at the empty hypothesis: at `r = ⊥` the judgment is the
greatest fixed point of its step (`plwp_eq_gfp`), and `plwp_unfold` unfolds it.  The tactic
`lwp_cofix as IH generalizing H₁ …` (`Lantana/ProofMode/Cofix.lean`) applies `glwp_cofix` to a
goal that is a telescope of universal quantifiers and wands ending in the judgment, at any `J`:
the spatial context and the generalized hypotheses are reverted and form the family; afterwards
`IH` is intuitionistic and applies after a step, as Iris's `▷ Q` does in Löb induction; `with g
hg` names the new hypothesis and the fact that it contains the old one.  Every rule that a loop
uses is therefore stated at any `J` and any `r g`, and a rule that takes a step asks for what
follows the step at `g g`: the lifting lemmas (§3), HeapLang's laws and the step tactics (§4,
§5).  `LantanaTest/HeapLang/Loops.lean` checks that a step takes a goal at `r g` to `g g` and a
plain goal to a plain one, and `LantanaTest/HeapLang/SpecRules.lean` that it keeps `J`.

The rules are those of a weakest precondition, at any call specification and any hypotheses: the
updates around the judgment (`fupd_glwp`, `mupd_glwp`, `glwp_fupd`, `glwp_mupd`), monotonicity
(`glwp_mono`, `glwp_wand`, `glwp_weaken`), bind (`glwp_bind`, §2.1, and `glwp_bind_guarded`,
whose continuation is at `g g` after the step of an expression that is not a value), the atomic
rules `glwp_atomic` and `glwp_atomic_mupd`, whose inner judgment is plain against `∅` (a
configuration of `g` at the inner mask is not one at the outer mask), custody of the state
interpretation (`glwp_stateInterp_mupd`, §3), and framing.  The proof-mode instances, after
Iris-Lean's weakest precondition, frame into the postcondition, eliminate masked, basic and model
updates in front of the judgment (mask-changing ones in front of an atomic expression, with an
error for a wrong mask), open accessors (`elimAcc_glwp_atomic`), and apply a plain judgment or a
judgment against `J` to a goal at hypotheses (`fromAssumption_glwp_plain`,
`fromAssumption_glwp_spec`, `intoWand_glwp_plain`, `intoWand_glwp_spec`).

### 2.1 Evaluation contexts

The evaluation contexts of the judgment are those that the language declares, by an instance of
Iris-Lean's `EvContext Expr Ectx`: a type `Ectx` of contexts with `fill : Ectx → Expr → Expr`, the
empty context and composition.  `lwp.step` quantifies over the contexts `K : Ectx` for which
`fill K` is a context of the language, Iris-Lean's `Language.Context (fill K)`: `fill K e` is not
a value when `e` is not, a step of `e` is a step of `fill K e`, and every step of `fill K e`, for
`e` not a value, is a step of `e`.  `glwp_bind` binds at such a context:

```lean
theorem glwp_bind (K : Ectx) [Language.Context (fill (Expr := Expr) K)] :
    glwp β d J r g i E e (fun v => glwp β d J r g i E (fill K (ofVal v)) Φ) ⊢
      glwp β d J r g i E (fill K e) Φ
```

Iris-Lean's weakest preconditions do not mention contexts in their definition, because their
state interpretation does not see the expressions of the threads.  Lantana's does: the history
holds the pools, and a language may hold the pool in its state interpretation.  So a step says
where the expression is in the pool: `lwp.step` takes a pool with `tp[i]? = some (fill K e₁)`,
and the pool after the step holds `fill K e₂`.  Bind composes the context of the step with `K`
(`Language.Context.fillComp`), and adequacy takes the step at the empty context
(`threadRun_step`, `Language.Context.fillEmpty`).  The type of contexts is declared beside the
`Language`, with Iris-Lean's class.

Every language has contexts to declare.  The program logic needs a `Language` and an
`EvContext`, not an `EctxLanguage`.

- An `EctxLanguage` declares its own evaluation contexts, and each of them is a context
  (`EctxLanguage.instContextFill`).  HeapLang's are the lists of context items (§4).
- A language without evaluation contexts declares the trivial ones: `Ectx := Unit` with
  `fill _ e := e`, a few lines (the language of the crashing worker,
  `Lantana.CrashWorker.instEvContext`).  A step then sees the expression of the thread itself,
  `tp[i]? = some e₁`.  This is also the choice for a language that sequences inside its
  expressions and has no values, such as a machine whose threads run a monadic program: its bind
  rule is a rule of that program, not `glwp_bind`.
- Between the two, a language may declare any type of injective functions that has the identity
  and is closed under composition.  Injectivity (`fill_inj`) is the one law of `EvContext` that
  the judgment does not use.

What a law knows about the context.  A law that follows the expression of a thread in the
pool (HeapLang's token of the thread's expression, §4; the crashed threads of a language whose
threads crash, which `Cfg.Crashed` reads from the pool) must know `fill K e₂` from what it knows
of `fill K e₁`.  With declared contexts this is a fact about their type.  For the lists of
items of an `EctxItemLanguage`, an expression that can step determines the context around it
(`EctxItemLanguage.fill_ctx_step_inj`), so the context of the step is the one that the law
holds; with the trivial contexts there is nothing to relate.

Why not every function.  Iris-Lean's `wp_bind` binds at any function `K : Expr → Expr` with
`Language.Context K`, and `lwp.step` could quantify over these functions, with no `EvContext`.
It does not.  Iris-Lean uses that class only where a context is given, as a hypothesis of
`wp_bind`, where a larger class makes the rule more general; in `lwp.step` it would be under a
quantifier that every law of a language discharges, where a larger class makes each law harder.
A law would be proved for functions that no program binds at, and the laws of
`Language.Context` relate two contexts that agree on an expression only up to the results of
its step with the same events, state and forked threads.  A law that follows the thread
across a step that these do not determine, such as HeapLang's `chooseNat` or the choices in the
cycle of a machine, would then need an argument about the whole language (for `chooseNat`, that
another expression reads the heap), and a language need not have one.  With declared contexts,
a law is about its own step, and a language chooses the contexts it binds at.

### 2.2 Propositions, invariants and ranks

The judgment is stated over Lantana's propositions `iProp B GF` (`Lantana/IProp.lean`): the
package's propositions with the base `B : Type 2` and the ghost state `GF`, at the ranks
`Ordinal.{2}` (`docs/interface.md`, §1, on the universes).  They form an affine separation logic
with a basic update and Iris-Lean's proof mode.  There are no step indices, and there is no later.

The masked update `fupd β d E₁ E₂ P` is the package's (`NoStepIndex/Model/Inv/FUpd.lean`): it
opens the invariants whose names are in its mask among the cells that the bound `β` admits,
reading the label of each by the decoder `d`.  A bound is `.rank b`, the cells of rank below `b`,
or `⊤`, every cell.  The model update `mupd β d E₁ E₂ P`
(`Lantana/ProgramLogic/ModelUpdate/Defs.lean`) is a masked update that may also change the model
(`docs/model.md`, §5), and the judgment takes both at its `β` and `d`.  At a signature both are
fixed: the bound is `S.bound`, `.rank (Rank.succ S.rank)`, and the decoder at the knowledge `G`
reads the formulas at `G` (`docs/interface.md`, §2).

A proposition *fits* at a rank `b` when it observes only the part of the ghost state below `b`
(`Fits b P`), and `HasRank P r` gives a rank at which `P` fits, found by instance search.  The
judgment under `.rank b`, at a decoder that reads a label of a rank below `b` as a proposition
that fits at `b` (`DecBelow d b`), fits at `b` where its program parameters
(`LProgramRank`), its call specification (`LCallSpec.PreservesFits`) and its postcondition
(`PostFits`) do (`Lantana/ProgramLogic/WeakestPre/Fits.lean`):

```lean
theorem fits_plwp [DecBelow d b] (hb : Rank.zero < b)
    (hP : LProgramRank B GF Expr State Event Val b) (hJ : J.PreservesFits b)
    {Φ : Val → iProp B GF} (hΦ : PostFits b (i, E, e, Φ)) :
    Fits b (plwp (Ectx := Ectx) (.rank b) d J ⊥ i E e Φ)
```

At the empty hypothesis the judgment is the greatest fixed point of a step that preserves
fitting; at another hypothesis its closure quantifies over intermediate postconditions, which
need not fit.  Each part of the step fits: the masked model update, the update of a thread, a step
of the thread with its rounds, the postcondition of a forked thread and a call.  Rank inference
finds the rank of a judgment (`plwp_hasRank`).  HeapLang's program parameters live in the base and
have the rank zero (`heapLangLProgramRank`), and adequacy asks the postconditions of the threads
to fit at the rank of the bound (§2.5).

No rule relates two bounds (`Lantana/ProgramLogic/WeakestPre/Simulation.lean`): every judgment
of a signature is under the one bound of the signature, and its updates with it.

### 2.3 Stored code

Code stored in an invariant, such as a task that one thread leaves for another, is stored as a
code (`docs/interface.md`, §3), whose native leaves have a rank in the bound.  The judgment of a
signature fits at the rank of the bound, `Rank.succ S.rank` (§2.2), and at no smaller rank in
general, since it opens the invariants of rank `S.rank`: so it is not a native leaf of a code.
Stored code is therefore a claim (§2.5): a datum that a code holds, whose meaning at a knowledge
is the triple of the code's runs.  The stored tasks of HeapLang
(`Lantana/HeapLang/Lib/Task.lean`) are the triple claims of their runs at a knowledge, known from
the first step of the task or, for a task that stores itself or another task of its family, by
coinduction (`Task.knownRuns_intro`, `Task.knownRuns_cofix`); the hand-off and the task queue
store them (`Lantana/HeapLang/Lib/Handoff.lean`, `Lantana/HeapLang/Lib/TaskQueue.lean`).

### 2.4 A library as a call specification

A call specification `J : LCallSpec B GF Expr Val` (`Lantana/ProgramLogic/WeakestPre/CallSpec.lean`)
gives the operations that a thread calls without running them.  `J.spec W i E e Q` says that
thread `i` calls `e` at the mask `E`, that the precondition of the call holds, and that the thread
continues at the returned values with `Q`; the family `W` gives the weakest preconditions that the
call mentions, its callbacks.  Four laws make the step compatible with its closure at every `J`
(§2): `mono` in `W`, `wand` on the continuation, `not_value` (a call is not a value) and
`mask_mono`.  `J' ≤ J` says that every call of `J'` is one of `J`, with the specification of no
call `∅` and the union `∪`.  Two constructions build them:

- `triples P e E Φ` has one triple for each index `a`: thread `i` calls `e a` at a mask that
  contains `E a`, from the precondition `P a i`, and continues at the values that satisfy
  `Φ a i`;
- `family tok J` is a call of `J a` for an instance `a` whose token `tok a` is given: the form of
  the licence of a knowledge (§2.5).

A call of `J` is one step of the judgment against `J`: the configuration is a call in an
evaluation context (`LCallSpec.call`, `call_bind`), and the thread continues at the guarded
hypothesis.  The rules that callers use are in `Lantana/ProgramLogic/WeakestPre/Call.lean`, for a
specification given by triples

```lean
theorem glwp_call_triples {α : Type _} {P : α → ThreadId → iProp B GF} {op : α → Expr}
    {M : α → NSet Name} {Q : α → ThreadId → Val → iProp B GF} (h : triples P op M Q ≤ J)
    (a : α) (hE : M a ⊆ E) (hv : toVal (op a) = none) :
    P a i ∗ (∀ v, Q a i v -∗ Φ v) ⊢ glwp β d J r g i E (op a) Φ
```

and for any `J' ≤ J`, `LCallSpec.glwp_call_le`, whose call reads the judgment at the guarded
hypothesis, `glwpConf β d J g g`: a callback is proved after the step, so a loop may call an
operation with itself as the callback.  A client is proved with the rules and tactics of the
judgment against `J`, and its loops by `glwp_cofix`.

Closing.  The judgment against `J' ∪ J` is one against `J` when each call of `J'` takes one step
against `J` into the judgment against `J' ∪ J` (`LCallSpec.plwp_close`); that step, a step of the
program or a call of `J`, is the guard, so a specification derived from another specification of
the same operation closes over it.  Parts that call each other are closed together
(`LCallSpec.plwp_close_union`, `LCallSpec.plwp_close_family`).  Linking
(`Lantana/Extensions/ProgramLogic/WeakestPre/Link.lean`) is closing under a frame: a client
verified against `J' ∪ J`, which sees neither the persistent handles `R` of the library that
implements `J'` nor the names `T` of its invariants, is a judgment against `J` at its mask
enlarged by `T` (`LCallSpec.plwp_link`), where the calls of `J` keep `R` above `T`
(`LCallSpec.Frames`).  A specification given by triples is closed by implementations that are
judgments against `J` (`LCallSpec.plwp_close_triples`, `LCallSpec.plwp_close_triples_frame`);
`LantanaTest/HeapLang/SpecRules.lean` closes a client of a load given by triples.  The proofs are
simulations of the judgment along an adjunction that maps its closure into a closure
(`glwp_sim`, `Lantana/ProgramLogic/WeakestPre/Simulation.lean`); under a persistent proposition
the call specification may change (`glwp_mono_callSpec_persistent`).

The libraries of HeapLang at a signature are not stated as call specifications: a library states
triples at every knowledge (`docs/interface.md`, §5), and a stored function is a claim (§2.5),
whose runs are calls of the licence of a knowledge.

### 2.5 Claims and knowledge

A judgment kept in an invariant that it opens mentions the decoder on both sides of every masked
update, an equation of mixed variance.  Consistent knowledge answers it
(`Lantana/ProgramLogic/Knowledge/Claims.lean`, after the claims of the package).  A family of
claims `A : LClaims B GF U Expr Val C` gives, for each claim `c : C`, its mask `A.mask c` and its
expression `A.expr c`, and, at a *knowledge* `G : C → iProp B GF`, the decoder `A.dec G`, the
precondition `A.pre G c i` and the postcondition `A.post G c i v` of the claim run by thread `i`.
Running a claim is a call of the *licence* of `G`, `A.licence G`, the family over the tokens `G c`
of the runs of single claims (§2.4); `A.relative J G` is the licence of `G` joined with the
ambient call specification `J`.

```lean
def valid (β : Bound Ordinal.{2}) (J : LCallSpec B GF Expr Val) (G : C → iProp B GF) (c : C) :
    iProp B GF :=
  iprop(∀ i, A.pre G c i -∗ lwpStep β (A.dec G) J (plwpConf β (A.dec G) (A.relative J G) ⊥)
    (i, A.mask c, A.expr c, A.post G c i))
```

A claim is valid at `G` when, at every thread, its precondition gives the guard: the
postcondition at a value, otherwise a step of the program or an ambient call, into the judgment
relative to `G`.  Only the continuation may run the claims of `G`; without the guard every
knowledge would be consistent.  A knowledge is consistent when each of its claims is valid at it
(`A.Consistent β J G`), a post-fixed point of validity, and a consistent knowledge closes its
licence
(`LClaims.Consistent.plwp_close`, by `LCallSpec.plwp_close`), so a claim of it, under its
precondition, is a judgment against `J` alone (`LClaims.Consistent.plain`).

What is known, `A.known β J`, is the greatest knowledge whose claims are valid at every
*generated* knowledge above it (`A.Generated β J G`, a knowledge that validity generates).  A
claim is made known by its validity at every
generated knowledge (`LClaims.known_intro`), by coinduction, where validity may assume the claim
or a family of claims (`LClaims.known_cofix`, `LClaims.known_cofix_map`), and from a first step
that is a pure step, paid as every step is with the thread's token of the pure step, one unit of
fuel of its bill and its witness layers (`LClaims.known_intro_pure_step`,
`LClaims.known_cofix_pure_step`).  `LClaims.known_consequence` weakens a known claim to another
about the same expression, and a known claim is its plain judgment at what is known
(`LClaims.known_plain`).  `Lantana/ProgramLogic/Knowledge/Positions.lean` states the rules of a
known claim by where it occurs (alone, on the left of a wand, on both sides); they go through the
plain judgment, and the converse, from the plain judgment to the claim, fails in general.

Claims at a rank (`Lantana/ProgramLogic/Knowledge/AtRank.lean`).  A family is at the rank `b`
(`LClaims.AtRank`) when the program parameters fit at `b` and, at every knowledge that fits at `b`,
its decoder fits below `b` and its pre- and postconditions fit at `b`.  Then validity under
`.rank b`, against a call specification that preserves fitting at `b`, fits at `b`
(`LClaims.AtRank.fits_valid`), and so does what is known (`LClaims.AtRank.fits_known`).  A judgment
under `.rank (Rank.succ r)` opens the invariants of rank `r`, so a claim is stored at the rank that
it opens.

The formula layer (`Lantana/ProgramLogic/Formula/`).  At a level `L` of the package's formula
layer, the judgment at a knowledge `G` is `L.glwpAt G J X Y` (`Formula/WeakestPre.lean`), under the
bound of the level at its decoder at `G`, and a family of claims frozen at `G`, whose pre- and
postconditions are formulas read at `G`, is `L.lclaimsAt G mask expr pre post`, at the rank
`Rank.succ r` at a knowledge that fits there (`Level.lclaimsAt_atRank`).  The claims about
programs are one fragment of the asks, `liveCalls Expr Val` (`Formula/Calls.lean`), so that a
stored contract may mention them: a live call claim `tripleClaim E e P Q` is a mask, an expression
and, at each thread that runs it, a precondition and a postcondition (of codes,
`Code.tripleClaim`).  Their validity against an ambient `J` (`callsValidity J`) freezes them at
`G` (`callsClaims L G`) and asks validity there; a theory that installs it (`LiveCalls T J`) has
the judgments `Theory.lwpAt T G` and `Theory.lwp T`, against `J` alone.  What is known is
consistent for the family frozen at it (`Theory.callsClaims_consistent`), so the judgment relative
to what is known closes (`Theory.plwp_close`), a known claim runs as a plain judgment
(`Theory.known_plain`, `Theory.known_lwp_triple`), and no second knowledge is constructed.  The
introduction rules are those of the family (`Theory.known_intro_pure_step_triple`,
`Theory.known_cofix_pure_step_triple`, `Theory.known_consequence_triple`), and a claim whose
calls are runs of the claims known in the theory, from its first step on, is known
(`Theory.known_of_knownRuns_triple`): the libraries of one theory are linked.  A library written
over a family of claims runs on the live calls alone (`callsTheory`, `callsView_known`,
`Formula/CallsAlone.lean`).

At a signature (`Lantana/HeapLang/Sig/Basic.lean`), HeapLang's live calls are installed against
`∅` (`Standard.theoryOf_liveCalls`), and the judgment at `G` is against the licence of `G`,
`S.callsAt G := callsRelative S.level ∅ G`: the claims of `G` run, and the judgment is relative to
`G`.  At a knowledge that is only generated it does not close; at `S.known` it does, through
`Theory.plwp_close`.  The words and rules a library uses (`S.knownTriple`,
`Sig.known_intro_pure_step_triple`, `S.Generated`) are in `docs/interface.md`, §6.

Adequacy.  The adequacy theorems take the judgments of the threads against `∅` at the empty
hypothesis, under `.rank b` at a decoder that fits below `b`, with postconditions that fit at `b`
(`plwp_adequacy_temporal`, `Lantana/ProgramLogic/Adequacy/Temporal.lean`; `docs/adequacy.md`,
§5.1).  At a theory the decoder is that of what is known
(`Theory.plwp_adequacy_temporal`, `Lantana/ProgramLogic/Formula/Adequacy.lean`), and at a
signature the judgment of a thread, `S.lwp`, is closed by `Theory.plwp_close`
(`docs/interface.md`, §9).

## 3. The lifting lemmas

The lifting lemmas turn the steps of the language into rules of the judgment, after Iris-Lean's
`Lifting` and `EctxLifting`, and each step carries the obligation interface.  Each concludes
`glwp β d J r g` and asks for the judgments of the thread and of the forked threads after the
step at `g g`, so that a loop's coinduction hypothesis is usable there (§2).  A step of thread `i`
takes its bill `thCarriers i D` with one unit of fuel of each obligation of the bill,
`Obl.fuels D 1`, and the layers `Wit.layers R` of a set `R` of witnesses.  It gives back the bill,
a credit to each witness (`Wit.creds R`), and to each forked thread `j` its running handle
`thActive j`, no children `thKids j ∅` and an empty bill `thCarriers j ∅`.

A step also answers for the declared fairness assumptions.  The lemmas named `_nodes` or
`_or_crashed` take the counts `Fair.counts c` of some assumptions and fairness witnesses `Rf`; for
each step, after its update, the prover shows that every assumption the step grants has its count
in `c`, and gets back the counts, the granted ones incremented, with the outcome of each witness.
The other lemmas of a step (`glwp_lift_step`, `glwp_lift_step_si`, `glwp_lift_step_fupd`,
`glwp_lift_atomic_step` and the base-step forms) ask there that the step grant nothing
(`Fairness.Assumptions.Ungranted`), and the pure ones take `NeverGranted` up front
(`docs/fairness.md`, §4).  Under a declaration of actions owned by threads, the lemmas of
`Lantana/ProgramLogic/WeakestPre/OwnedActions.lean` take the thread's counts and ask no fact about
the grants of a step: `glwp_lift_step_nodes_si_owned`, `glwp_lift_step_or_crashed_si_owned`,
`glwp_lift_step_nodes_si_late_owned` and `glwp_lift_step_or_crashed_fupd_mupd_owned`.  The last is
the one a thread of a machine applies at every step: the step keeps the crash statuses, a model
update runs in front of it, the thread learns at the step whether it is crashed and pays its bill
or steps for free, and the update after the step has the shape of Iris-Lean's.

The lemmas come at two levels (`Lantana/ProgramLogic/WeakestPre/Lifting.lean`), all from one root
over the history interpretation that runs the rounds of the step for any family of configurations
(`lwpPre_lift_step_nodes`).  `glwp_lift_step_nodes`, `glwp_lift_step_or_crashed` and
`glwp_lift_step` see the history and the position, `historyTInterp β d h n σ₁ tp`, and take a
model update before and after the step.  The others see only the state interpretation: they give
it at the state and any events so far, `stateInterp σ₁ es tp`, and ask it back with the events
`es'` of the step appended, `stateInterp σ₂ (es ++ es') tp'`.  They take no model update in front
of the step, except the forms with the suffix `_mupd` (below).  The lemmas of a step whose names
have no `_nodes`, the pure forms included, take the hypothesis `KeepsCrashed i e₁`: every step of
`i` from `e₁`, in any context and any pool, keeps the statuses.  It holds in a language that never
crashes (`KeepsCrashed.of_never`; `HeapLang.keepsCrashed`).

Which lemma to use:

- A step of a running thread that keeps the statuses and grants nothing: `glwp_lift_step_si`, or
  `glwp_lift_step` for a proof that needs the history or a model update around the step;
  `glwp_lift_atomic_step` for a step to a value.
- A step of a thread that may be crashed, in the current configuration or because another thread
  may crash it: `glwp_lift_step_or_crashed`.  Having seen the configuration, the thread pays its
  bill (`Obl.fuels D 1`) or, crashed (`Cfg.Crashed (tp, σ₁) i`), pays nothing and gets the bill
  back empty.
- A step that crashes or recovers threads: `glwp_lift_step_nodes_si`, or `glwp_lift_step_nodes`.
  After the step, the thread hands in the nodes (`Th.nodes`) of the threads the step crashes and
  receives those of the threads it recovers, in a model update at the empty mask inside the
  physical round, run against the history of the new configuration, where a thread can discharge
  obligations whose formulas hold only after the step, with their invariants opened before it
  (`docs/activity.md`, §3).
- A step whose bill depends on its result, or a state interpretation that holds the bill:
  `glwp_lift_step_nodes_si_late`.  The bill, its fuel, the witnesses and the counts are chosen per
  step, after the step and its update, and the state interpretation is asked back once they and
  the forked threads' pieces have come back, before the model update inside the physical round.
  So a state interpretation may hold a ledger with every thread's bill and counts: the caller
  takes the stepping thread's entry out and puts it back, with the entries of the forked threads.
  The judgments of the thread and of the forked threads then come under a model update that
  restores the mask, so an invariant that was opened before the step can stay open across a model
  update after it (`mupd_fupd_acc`).  `glwp_lift_step_nodes_si`, whose judgments come under a
  masked update to `E` and then a model update at `E`, is a corollary (`mupd_fupd_left`).
- A proof written for Iris-Lean's `wp_lift_step`: `glwp_lift_step_nodes_fupd`,
  `glwp_lift_step_or_crashed_fupd` for a step that keeps the statuses, and `glwp_lift_step_fupd`
  for a step that keeps the statuses and grants nothing.  After the bill has come back, they ask
  a masked update from the empty mask back to `E` that returns the state interpretation and the
  judgments (in `glwp_lift_step_nodes_fupd`, also the nodes of the threads the step crashes,
  against those of the threads it recovers).
- A step with a model update in front of it, at the same opening of the state interpretation,
  such as the allocation of a fairness witness that the step then pays from: the forms with the
  suffix `_mupd`, whose premises take the step's position `n` and have the model's update
  `mupdBase β d n` after the opening (`glwp_lift_step_nodes_si_late_mupd`,
  `glwp_lift_step_nodes_fupd_mupd`, `glwp_lift_step_or_crashed_fupd_mupd`).  The form without the
  suffix follows, with the update introduced.
- Between steps, a proof that needs what the state interpretation holds, such as its bill in a
  ledger: `glwp_stateInterp_mupd`.  In front of the judgment of an expression that is not a
  value, it hands the state interpretation at the current state, events and pool, with the fact
  that the thread runs the expression in that pool, to the model's update `mupdBase β d n`
  between two masked updates, and takes it back at the same state, events and pool;
  `glwp_stateInterp_mupd_mask` takes it back at another mask `E'` and returns to `E` by a model
  update.  The operations of the forest have forms to run there, named `…_mupdBase`
  (`Obl.new_mupdBase`, `Th.carriers_resync_mupdBase`, …,
  `Lantana/ProgramLogic/Obligations/Forest.lean`).  `mupd_of_stateInterp` is the same for a model
  update alone, without the thread's fact.  An operation that reads the history or the temporal
  registry, such as the discharge of an until, does not run there: it runs in a model update in
  front of the judgment.
- Pure steps: `glwp_lift_pure_step_no_fork`, `glwp_lift_pure_det_step_no_fork`, `glwp_pure_step`,
  `glwp_pure_step_simple` (below; `Lantana/ProgramLogic/WeakestPre/PureSteps.lean`).

There is no rule for a stuck thread: a step proves the reducibility of the thread.  For a language
with evaluation contexts, `Lantana/ProgramLogic/WeakestPre/EctxLifting.lean` states these lemmas
with base steps and base reducibility (`glwp_lift_base_step`, `glwp_lift_atomic_base_step`,
`glwp_lift_atomic_base_step_no_fork`, `glwp_lift_pure_det_base_step_no_fork`), and `glwp_bind`
binds at an evaluation context, whose context instance the language gives.

A pure step changes the expression of the thread, which the state interpretation may know:
HeapLang's holds the pool, and the thread holds a token of its own expression.  The class
`PureExecSI ς i` says that a pure step of thread `i` updates the token `ς i e` and the state
interpretation together.  `glwp_lift_pure_step_no_fork` and `glwp_lift_pure_det_step_no_fork`
take one step, `glwp_pure_step` takes `n` steps paid one by one, and `glwp_pure_step_simple` pays
for `n > 0` steps at once with `n` units of fuel of each obligation of the bill, and gives back to
each witness `n` credits or the discharge of its obligation (`Wit.cred r n ∨ Obl.discharged r`):
the paper's STEP-PURE and STEP-PURE-WIT in one rule.  Its proof splits off the fuel of one step
(`Obl.fuels_add`) and adds up the credits (`Wit.creds_succ`).

## 4. HeapLang's laws

HeapLang is an Iris-Lean `EctxItemLanguage` (`instEctxItemLanguageExp`,
`Lantana/HeapLang/Instances.lean`), from which Iris-Lean derives its evaluation contexts
`EvContext Exp (List ECtxItem)` (lists of items, innermost first), the `EctxLanguage` and the
`Language`.  Its semantics (`Lantana/HeapLang/Semantics.lean`) is Iris-Lean's with the context
item `label t` and the base steps of `label` and `chooseNat`, without prophecies.  HeapLang emits
no events (`Event := Empty`): its base step has no argument for them, a step's list of events can
only be `[]` (`events_eq_nil`), and its state interpretation ignores the events so far.  No thread
of HeapLang is ever crashed (`instCrash`, `HeapLang.not_crashed`), so its steps keep the statuses
(`HeapLang.keepsCrashed`) and crashing is permanent (`HeapLang.staysCrashed`).

The class instances are adapted from Iris-Lean's: `Atomic` for each operation on values whose
step ends in a value (by a local tactic `solve_atomic`), and `PureExec` for each pure base step
(by `mk_pure_prim_step`), with `instPureExecEqOp` tried before the generic `instPureExecBinOp`.
`base_step_to_val_atomic` is a theorem, not an instance, since `BaseStep` is not a class.

The state (`Lantana/HeapLang/State.lean`) lives in two components of the base with no ghost name:
the heap, from locations to optional values (`HeapLangIn B`, the heap of
`Lantana/Lib/Heap/Heap.lean`), and the thread map, a ghost map from thread ids to expressions
(`ThreadMapIn B`).  The state interpretation is the heap interpretation of the state's heap with
the authority of the thread map at the pool, `threadMapAuth tp`, so the map is the pool; forked
threads have the postcondition `True` (`heapLangLProgramG`).  Points-to is `l ↦{dq} v` at
`some v`, and a freed location is `pointsTo l (DFrac.own 1) none`.

The token `threadExpr i C e` is exact ownership of the expression `fill C e` of thread `i`, split
into the caller's context `C` and the current subexpression `e`; `threadExpr_fill` moves a
context between the two, and `exits v @ i` is `threadExpr i [] (ofVal v)`.  Since `lwp.step`
quantifies over the contexts `K` that put the thread's expression in the pool, a law relates `K`
to the token's `C` (§2.1): when `e` can step, the token and the pool give `K = C`
(`threadExpr_ctx`, by `fill_ctx_step_inj`).  So the pool after the step is
`tp.set i (fill C e')`, and the token and the map change together (`threadMapAuth_update`, and
`threadExpr_pureExecSI` for pure steps).

Every step law takes the token and `stepPre i D R` (the bill, one unit of fuel of each of its
obligations, the witness layers) and gives back the token and `stepPost i D R` (the bill, the
witnesses' credits): the paper's STEP rules.  The laws (`Lantana/HeapLang/PrimitiveLaws.lean`)
hold at every bound, decoder, call specification and hypotheses, in the form
`P -∗ (Q -∗ Φ w) -∗ glwp β d J r g i E e Φ`:

```lean
theorem glwp_load (l : Loc) (dq : DFrac) (v : Val) :
    ⊢ threadExpr i C hl(!#l) ∗ stepPre i D R ∗ l ↦{dq} v -∗
      (threadExpr i C (Exp.ofVal v) ∗ stepPost i D R ∗ l ↦{dq} v -∗ Φ v) -∗
      glwp β d J r g i E hl(!#l) Φ
```

At a signature they apply to `S.glwpAt` as they stand, since its words are reducible.
`glwp_heap_step_of_ungranted` is the common part of the laws of a step that forks no thread, ends
in a value and grants nothing, which supply only the effect on the heap (`HeapStep`).  The laws
are stated under the fair choices that a program of HeapLang declares, `FairChoices`, whose grants
are `chooseNat` steps (`docs/fairness.md`, §1).  There the base step of another redex grants
nothing: `glwp_heap_step`, for a redex other than `chooseNat`, gives `glwp_alloc`, `glwp_free`,
`glwp_load`, `glwp_store`, `glwp_xchg`, `glwp_cmpXchg_fail`, `glwp_cmpXchg_suc` and `glwp_faa`.
`glwp_chooseNat` is for a thread with no fair choice; `glwp_chooseNat_fair`,
`glwp_chooseNat_count` and `glwp_chooseNat_counts` take the counts of the thread's fair choices
(`docs/fairness.md`, §4).  `HeapLang.glwp_pure_step` is `glwp_pure_step_simple` for the token,
with one credit to each witness whatever the number `n` of steps (`Wit.creds_of_nat`), the shape
that the step tactics hand to their continuation; a caller that wants the `n` credits of each
witness uses `glwp_pure_step_simple`.  In `glwp_fork`, the children `K ⊆ D` of the parent move to
the new thread with one unit of fuel each and become its children and its bill; the parent keeps
`D \ K` as both, and the new thread starts with its token, its running handle, and the
postcondition `lwp.liftTerm j fun _ _ => True`; its judgment is asked at `g g`, after the step.

## 5. The step tactics

The tactics of `Lantana/HeapLang/Tactics.lean` and `Lantana/HeapLang/TacticsHeap.lean` take
HeapLang's steps in the proof mode, at a goal `glwp β d J r g i E e Φ` (or `plwp`, or a word of a
signature that abbreviates it), recognized by the head `glwp` at its full arity.  A step of
thread `i` takes the token `threadExpr i C e`, the bill `thCarriers i D` and one unit of fuel
`Obl.fuels D (m + 1)`; the tactics find the three in the spatial context by their shapes, give
them back under their names (the fuel with `m` units, the token at the reduct), and strip the
model update.  A step ends at the hypotheses `g g`, so the guarded hypothesis is usable after it
and a plain goal stays plain.

They rest on lemmas of `Lantana/HeapLang/TacticLemmas.lean` and
`Lantana/HeapLang/TacticLemmasHeap.lean`: `tac_lwp_pure` takes the `n` pure steps of the redex of
`e`, paid with `n` of the `n + m` units of fuel of the bill, for witnesses that get their credits;
`tac_lwp_step` takes one pure step that observes no witness; `tac_lwp_bind` focuses on a
subexpression and moves its context into the token, and `tac_lwp_bind_guarded`, at `r = ⊥` and an
expression that is not a value, ends its continuation at `g g`; `tac_lwp_atomic` and
`tac_lwp_atomic_wit` take an atomic step at a subexpression in evaluation position, without and
with a witness; `tac_lwp_alloc` and `tac_lwp_fork` take allocation and fork; `tac_lwp_step_at`
takes a pure step given by its own instance of `PureExec`, as the β-step of a function whose name
stays folded.

The redex is found by instance search.  `PureExecCtx φ n e e'` says that `e` reaches `e'` by `n`
pure steps of its redex, under `φ`.  Its instances go down the context items of `e` in HeapLang's
right-to-left evaluation order (into a left operand only once the right one is a value), and the
redex itself comes from the `PureExec` instances of `Lantana/HeapLang/Instances.lean`
(`PureExecCtx.ofPureExec`).  `InCtx e' e K` finds the context `K` with `e = fill K e'` in the same
way, for a bind.  The result of `PureExec` is an output of the search, so the generic
`instPureExecUnOp` and `instPureExecBinOp`, which leave the result `v'` to their pure condition
`op.eval v = some v'`, cannot serve; `instPureExecUnOpEval` and `instPureExecBinOpEval` give the
result computed, with the pure condition that it exists.

- `lwp_pure` takes one pure step of the redex, its hypotheses found; `lwp_pure H HG HF` names the
  token, the bill and the fuel; `lwp_pure (e)` steps only at a redex that unifies with the
  pattern `e`.  The pure condition is tried with `trivial` and `decide`, else left as a goal.
- `lwp_pures` repeats `lwp_pure` until the expression is a value, has no one-step pure redex, has
  one whose pure condition `trivial` and `decide` do not prove, or has no fuel left for it; it
  fails if it takes no step.  `lwp_pures [h₁, …, hₙ]` decides the comparisons it meets with the
  facts `h₁, …, hₙ` (`decideByFacts`).  Under `lwp_cofix` it stops where the coinduction
  hypothesis applies to the goal (`atCofixHyp`), so that a loop applies it at its recursive call.
- When no fuel of the bill has a unit left, `lwp_pure` names the fuel and the expression, and
  `lwp_pures`, the heap tactics, `lwp_apply` and `lwp_value` give that message where a pure step
  is left for want of fuel (`fuelRunOut?`).
- `lwp_bind e` focuses on the subexpression `e` in evaluation position, the first from the outside
  that unifies with `e` if `e` has holes; the token follows it into the context,
  `threadExpr i (K ++ C) e`, and leaves it again when the bound expression returns
  (`threadExpr_append_ofVal`).
- `lwp_expr_simp` computes the substitutions, the contexts, the negations, the comparisons of
  closed values and of a value with itself, the decided propositions, the results of the
  operations of HeapLang on literals and the arithmetic of integer literals, in the goal and in
  the context.
- The heap tactics `lwp_load`, `lwp_store`, `lwp_xchg`, `lwp_faa`, `lwp_free`, `lwp_cmpxchg_fail`
  and `lwp_cmpxchg_suc` take the step of the redex in evaluation position, after the pure steps
  before it, with the points-to found in the context; each observes the witness `k` of the layer
  `W : Wit.layer k ℓ` when written `… $$ W with pat`, and `pat` introduces its credit
  `Wit.cred k 1 ∨ Obl.discharged k`.  `lwp_alloc l with H` names the fresh location and its
  points-to, and `lwp_fork K $$ [H₁ …]` moves the children `K` and their fuel to the forked thread,
  whose judgment is a goal.
- `lwp_choose law $$ spats with %n pat` takes `chooseNat()` by one of its laws, the precondition
  of the step made from one unit of fuel and framed with the token.
- `lwp_apply t $$ spats with pats` applies the specification `t` at the subexpression, from the
  outside, at which its conclusion unifies with the goal, bound first so that the token is at the
  context of the bind; at the precondition of a triple the token is framed.  `lwp_smart_apply`
  takes pure steps until `t` applies.
- `lwp_value` proves the postcondition at a value, under a model update; `lwp_finish` computes the
  expression first.  The named pure steps (`lwp_rec`, `lwp_lam`, `lwp_let`, `lwp_seq`, `lwp_if`,
  …) are `lwp_pure` at a pattern; `lwp_rec` keeps the function of the call folded in its body.

A call of a `rec` value is a pure step, a recursive call included: to stop before a recursive
call, a proof uses `lwp_cofix`, at which `lwp_pures` stops, or leaves the bill only the fuel of
the steps before it.

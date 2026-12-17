# The program logic

The program logic of Lantana is a weakest precondition `lWP` for one thread of a language with a
thread pool, in which every step pays for the obligations of the thread.  This note describes
the configurations, their steps and the runs with their events, one step of `lWP`, its call
specification, its coinduction hypotheses and its evaluation contexts, the propositions and
invariants it is stated over and their ranks in the tower, code stored in invariants,
libraries given by call specifications and their closing, claims for code that holds the
handle of its store, the lifting lemmas, HeapLang's laws, and the tactics that take HeapLang's
steps.  What a step does to the
obligation model (the rounds, the nodes of crashed threads) is described in `docs/model.md`,
§4–§5.

The judgment is defined in three files of `Lantana/ProgramLogic/`: `WeakestPreStep.lean` (its
ghost state, the update of a thread and one step of the program), `WeakestPre.lean` (the judgment,
its coinduction and its calls) and `WeakestPreRules.lean` (its rules and the proof-mode
instances).  A step pays through the sealed interface of the obligation model,
`Lantana/ProgramLogic/OblForest.lean`, whose derived rules are in `ModelUpdate.lean` (the model
updates), `OblPredicates.lean` (fuel, credits and the predicates that need no update),
`OblWitness.lean` (witness induction and fairness witnesses) and `OblForestRules.lean` (the model
updates in the shapes a proof uses) of the same directory; the model itself is
`Lantana/BaseLogic/Obligations/` (`docs/model.md`).  `docs/review-guide.md` lists every file.

## 1. Configurations, thread steps, runs and activity

Languages are Iris-Lean's (`Language`, `EctxLanguage`, `EctxItemLanguage`), used as they are.
The program logic needs a `Language` and the evaluation contexts that it declares, an Iris-Lean
`EvContext` (§2.1); it does not need an `EctxLanguage`.
`Lantana/ProgramLogic/Language.lean` adds four things to Iris-Lean's classes.  A
language declares its crashed threads by the class `Crash`: whether the thread running an
expression is crashed in a state, which is never the case for a value.
`Stuckness.MaybeReducible s (e, σ)` is the reducibility that the stuckness `s` requires: a step for
`NotStuck`, nothing for `MaybeStuck`.  Iris-Lean has only the identity as a `Language.Context`;
Lantana adds the composition of two contexts (`Language.Context.comp`) and, for an `EvContext`,
the empty and the composed contexts (`fillEmpty`, `fillComp`), which `lwp_bind` needs.  Last,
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
executions are behaviors too, and adequacy shows that a verified program never takes a stuck
step.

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

## 2. `lWP` and the phases of a step

The ghost state of the program logic, `LantanaGS_gen Expr State Event Val Lv PROP`, is the temporal
layer (`TemporalGS_gen Expr State Event Lv G`: the history and the registry, whose entries are
indexed by the levels `Lv`), a state interpretation `stateInterp σ es tp` of the state, the events
so far and the pool (`StateInterp_gen`), and the postcondition `forkPost` of forked threads (`True`
for HeapLang).  These are the general classes, over the interface (§2.2); at a world `GF` the same
names without the suffix are their forms (`LantanaGS Expr State Event Val GF`, `TemporalGS Expr
State Event GF`, `lwp.Hyp Expr Val GF`, …, `Lantana/ProgramLogic/Ranks.lean`; `docs/interface.md`,
§2), whose levels are the ranks of the world and whose propositions are `IProp GF`.  The
interpretation of the temporal layer is a parameter, `TemporalInterp_gen`, that the program logic
threads without reading it; the trace layer fixes it to the registry state (`docs/adequacy.md`, §1),
which depends on the decoder.  The claims take it at every decoder (`TemporalInterpDec`, §2.5), so
that a claim is checked at the interpretation of the decoder of its knowledge.  The program logic
keeps a ghost history with one entry per position, the state, the pool and the events of the step
into it; the state interpretation receives the events of the history (`histEvents`), so a proof
learns the events so far from it and never keeps a list of its own.  `lWP e @ s; i; E {{ Φ }}` is the
weakest precondition of the expression `e` run by thread `i`. It is the greatest fixed point of
`lwp.pre` (over the uncurried arguments of `lwp.Internal.pre'`), and it is not sealed: `lwp_unfold`
unfolds it.  `lwp.pre` gives the postcondition of a value under a model update, `|={E}=>m Φ v`;
otherwise one step `lwp.step`, after which the thread continues with `lWP` and each forked thread
`len + j` runs with the postcondition `lwp.liftTerm (len + j) forkPost`, that is `Th.done (len + j)
∗ forkPost (len + j) v`: a forked thread closes its node before it ends.  A greatest fixed point
lets a thread run for ever, as a server loop does; liveness comes from the obligations, whose fuel
every step pays (§3; `docs/adequacy.md`, §5.4).

`lwp.step s i E e₁ ν` quantifies over every evaluation context `K` (with
`Language.Context (fill K)`, §2.1) and every pool `tp` in which thread `i` runs `fill K e₁`,
which lets HeapLang recover the context from the thread's token (§4).  For a history `h`, a
position `n` and a state `σ₁`, the step runs in phases:

1. the invariants are opened, `historyTInterp h n σ₁ tp ={E,∅}=∗`;
2. a model update at position `n`, `|=[n]=>m`, which may discharge an until and which proves
   `s.MaybeReducible (e₁, σ₁)`;
3. for every step of `e₁` to `e₂` that forks the threads `efs` and emits the events `es`, the
   progress round `mprog` at the view of the old configuration (its thread count and its crashed
   threads `Cfg.Crashed (tp, σ₁)`), where the thread pays its bill, or nothing if it is crashed,
   and the fairness witnesses follow the move of the step under the declared fairness
   assumptions (`Fairness.Assumptions.move`);
4. the physical round `mphys` from that view to the view of the new configuration: the model
   moves to position `n + 1`, the forked threads' pieces come out, a model update runs, and the
   crashed threads change;
5. a model update at position `n + 1`;
6. the invariants are closed with the history extended by the new configuration and the events
   `es`, so that the state interpretation is given back at the events so far with `es`
   appended, and `ν e₂ tp.length efs` holds: the forked threads have the ids `tp.length`,
   `tp.length + 1`, ….

What the rounds do to the model is in `docs/model.md`, §5.  Compared with Iris-Lean's
weakest preconditions, `lWP` thus has a thread id, sees the history, quantifies over the context
of the thread, runs the rounds of the obligation model between model updates, and records the
events of each step where Iris-Lean's weakest precondition is given the events to come.

The call specification and the coinduction hypotheses.  `lWP[J]⟨r, g⟩ e @ s; i; E {{ Φ }}`
is `lWP` against a *call specification* `J : lwp.CallSpec_gen Expr Val PROP`, the operations
that the thread may call without running them (§2.4), with two *coinduction hypotheses*
`r g : lwp.Hyp_gen Expr Val PROP`, families of propositions on the arguments `(i, E, e, Φ)` of
`lWP` (`lwp.gen`).  It is generalized parameterized coinduction (`gpaco`,
`NoStepIndex/ProgramLogic/Coinduction/GPaco.lean`) over the step `lwp.stepAt s J`, up to the
closure `lwp.clo` under which `lWP` is closed: bind, weakening of the mask and the
postcondition, model updates, and custody of the state interpretation (`lwp.bindClo`,
`lwp.weakenClo`, `lwp.mupdClo`, `lwp.stateInterpClo`).  In custody, the state interpretation at
the current state, events and pool is handed over to a base model update in front of the
thread's next step, with the fact that the thread runs its expression in that pool, and is
returned at a mask `E'`, with the judgment under a model update from `E'` back to `E`
(`lwp_stateInterp_mupd_mask`, §3).  At a value the step is that of
`lwp.pre`; otherwise it is an update of the thread, `lwp.mupdAt i E e`, a model update that is
handed the history and temporal interpretation of a pool in which thread `i` runs `e` and returns
it, in front of a step of the program (`lwp.pre`) or a call of `J` (`lwp.CallSpec_gen.call`).
The update is in front of the choice so that the closure is weakly compatible with the step at
every `J` (`lwp.clo_wcompatible`), and every rule below holds at every `J`.  At `J = ∅` the
step is one of `lwp.pre` (`lwp.stepAt_empty`).  The notation leaves out what is empty:
`lWP[J] e …` is the judgment at the hypotheses `⊥` (`Lwp.noHyp`), `lWP⟨r, g⟩ e …` the one at
the specification `∅` (`Lwp.noSpec`), and `lWP e …` both.
`r` may be used at once (`lwp_base : r (i, E, e, Φ) ⊢ lWP[J]⟨r, g⟩ e …`), `g` only after a step
(`lwp_step_intro`: one `lwp.pre` whose continuations are at `⟨g, g⟩` proves `lWP[J]⟨r, g⟩`;
`lwp_call`: so does a call of `J` whose continuation is at `⟨g, g⟩`).  The plain judgment holds
at any hypotheses (`lwp_plain`), `lwp_hyp_mono` raises them, a judgment against `J` is one
against every larger specification (`lwp_mono_iface`), and one at `∅` is one against every `J`
(`lwp_of_empty`).

A loop is proved by coinduction on a family of judgments, the instances `x` of a resource
`I x`, along which the thread, the mask, the expression and the postcondition may vary:

    theorem lwp_coind {A : Type _} {I : A → PROP} {i : A → ThreadId} {E : A → CoPset}
        {e : A → Expr} {Φ : A → Val → PROP} :
        □ (∀ g' : lwp.Hyp_gen Expr Val PROP, ⌜g ≤ g'⌝ -∗
            □ (∀ x, I x -∗ g' (i x, E x, e x, Φ x)) -∗
            ∀ x, I x -∗ lWP[J]⟨r, g'⟩ (e x) @ s; (i x); (E x) {{ Φ x }}) ⊢
          ∀ x, I x -∗ lWP[J]⟨r, g⟩ (e x) @ s; (i x); (E x) {{ Φ x }}

The body proves the family at `⟨r, g'⟩` for a fresh `g'` above `g` that holds of the family
itself, so the family may be used only after a step, when the goal has come to `⟨g', g'⟩`: a
loop cannot prove itself without running.  The fact `g ≤ g'` is pure, so that `lwp_hyp_mono`
restates the judgments of the context at `g'` in a nested loop.
`lwp_coind_plain` is the coinduction of the greatest fixed point for the plain `lWP[J]`: a family
that steps into itself or into `lWP[J]` is below `lWP[J]`.  These rules are proved from two at
the Lean level, whose hypothesis on `g'` is an entailment: `lwp_cofix`, for a family `l` of
arguments, and `lwp_cofix_indexed`, for the configurations `(i x, E x, e x, Φ x)` under `I x`:

    theorem lwp_cofix_indexed {A : Type _} {I : A → PROP} {i : A → ThreadId} {E : A → CoPset}
        {e : A → Expr} {Φ : A → Val → PROP}
        (h : ∀ g' : lwp.Hyp_gen Expr Val PROP, g ≤ g' → (∀ x, I x ⊢ g' (i x, E x, e x, Φ x)) →
          ∀ x, I x ⊢ lWP[J]⟨r, g'⟩ (e x) @ s; (i x); (E x) {{ Φ x }})
        (x : A) : I x ⊢ lWP[J]⟨r, g⟩ (e x) @ s; (i x); (E x) {{ Φ x }}

The tactic `lwp_coind as IH generalizing %x` (`Lantana/ProgramLogic/Coind.lean`) applies
`lwp_coind` to a goal `lWP[J]⟨r, g₀⟩ e …`, at any `J`: the spatial context and the generalized
variables are reverted and form the family, at the goal's thread and mask; afterwards the goal
is `lWP[J]⟨r, g⟩ e …` for a fresh `g` and `IH : ∀ x, H₁ -∗ … -∗ lWP[J]⟨g, g⟩ e …` is
intuitionistic.  After a step the goal is at `⟨g, g⟩`, and `iapply IH $$ %x' H₁ …` closes it.
`with g hg` names the hypothesis and keeps `hg : g₀ ≤ g`.  Every rule that a loop uses is
therefore stated at any `J` and any `⟨r, g⟩`, and a rule that takes a step asks for what follows
the step at `⟨g, g⟩`: the
lifting lemmas (§3), HeapLang's pure steps, its fork and the step tactics (§4, §5);
`LantanaTest/HeapLang/Loops.lean` checks that a step takes a goal at `⟨r, g⟩` to `⟨g, g⟩` and a
plain goal to a plain one, and `LantanaTest/HeapLang/SpecRules.lean` that it keeps `J`.

The rules are those of a weakest precondition, at any call specification and any coinduction
hypotheses: the updates around `lWP` (`fupd_lwp`, `mupd_lwp`, `lwp_fupd`, `lwp_mupd`),
monotonicity (`lwp_strong_mono_mupd`, from which the other forms follow), `lwp_bind` (§2.1), the
atomic rule `lwp_atomic_mupd`, whose premise is plain, custody of the state interpretation
(`lwp_stateInterp_mupd`, §3), framing and the wands.  The proof-mode instances, after Iris-Lean's
`WeakestPre`, frame into the postcondition, eliminate fancy, basic and model updates in front of
`lWP` (mask-changing ones in front of an atomic expression, with error messages for a wrong
mask), open accessors (`ElimAcc`), and apply a plain judgment or a plain specification to a
goal at hypotheses: one at `∅` to a goal against any `J` (`fromAssumptionLwpPlain`,
`intoWandLwpPlain`), one against `J` to a goal against `J` (`fromAssumptionLwpSpec`,
`intoWandLwpSpec`).

### 2.1 Evaluation contexts

The evaluation contexts of `lWP` are those that the language declares, by an instance of
Iris-Lean's `EvContext Expr Ectx`: a type `Ectx` of contexts with `fill : Ectx → Expr → Expr`, the
empty context and composition.  `lwp.step` quantifies over the contexts `K : Ectx` for which
`fill K` is a context of the language, Iris-Lean's `Language.Context (fill K)`: `fill K e` is not
a value when `e` is not, a step of `e` is a step of `fill K e`, and every step of `fill K e`, for
`e` not a value, is a step of `e`.  `lwp_bind` binds at such a context:

    theorem lwp_bind (K : Ectx) [Language.Context (fill (Expr := Expr) K)] :
        lWP[J]⟨r, g⟩ e @ s; i; E {{ v, lWP[J]⟨r, g⟩ (fill K ((v : Val) : Expr)) @ s; i; E {{ Φ }} }} ⊢
          lWP[J]⟨r, g⟩ (fill K e) @ s; i; E {{ Φ }}

Iris-Lean's weakest preconditions do not mention contexts in their definition, because their
state interpretation does not see the expressions of the threads.  Lantana's does: the history
holds the pools, and a language may hold the pool in its state interpretation.  So a step says
where the expression is in the pool: `lwp.step` takes a pool with
`tp[i]? = some (fill K e₁)`, and the pool after the step holds `fill K e₂`.  `lwp_bind K`
composes the context of the step with `K` (`Language.Context.fillComp`), and adequacy takes the
step at the empty context (`threadRun_step`, `Language.Context.fillEmpty`).  The type of
contexts is declared beside the `Language`, with Iris-Lean's class.

Every language has contexts to declare.  The program logic needs a `Language` and an
`EvContext`, not an `EctxLanguage`.

- An `EctxLanguage` declares its own evaluation contexts, and each of them is a context
  (`EctxLanguage.instContextFill`).  HeapLang's are the lists of context items (§4).
- A language without evaluation contexts declares the trivial ones: `Ectx := Unit` with
  `fill _ e := e`, six lines (the language of the crashing worker,
  `Lantana.CrashWorker.instEvContext`).
  A step then sees the expression of the thread itself, `tp[i]? = some e₁`.  This is also the
  choice for a language that sequences inside its expressions and has no values, such as a
  machine whose threads run a monadic program: its bind rule is a rule of that program, not
  `lwp_bind`.
- Between the two, a language may declare any type of injective functions that has the identity
  and is closed under composition.  Injectivity (`fill_inj`) is the one law of `EvContext` that
  `lWP` does not use.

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

The program logic is stated over the interface of the logic (`Lantana/BaseLogic/Logic.lean`;
`docs/interface.md`, §1): a type `PROP` of propositions with `[LogicG PROP G Nm K]`, an affine
separation logic with a basic update, ownership of the ghost state of the cameras `G`, and a
registry of invariants whose names are `Nm` and whose contents are labels `K`.  A development
fixes a decoder `[DecGS PROP K]`, which reads a label as a proposition, and the fancy update
`|={E₁,E₂}=> P` opens the invariants whose names are in its mask at that decoder
(`Lantana/BaseLogic/FUpd.lean`).  There are no step-indices, and the later is not used.

An invariant `inv N P` holds a proposition stored under a label (`[Stored P c]`: the decoder
reads `c` as `P`).  Opening it gives its body: for `↑N ⊆ E`, `inv_acc` proves

    ⊢ inv N P ={E, E \ ↑N}=∗ P ∗ (P ={E \ ↑N, E}=∗ True)

(`Lantana/BaseLogic/Invariants.lean`).  A statement takes `[DecGS PROP K]` where it states a
fancy update, `lWP` or a triple, or where its propositions contain invariants, records or
temporal formulas (`docs/adequacy.md`), and nothing for forest predicates and points-to.

The tower.  The examples are proved in the tower of the package (`no-step-index/README.md`):
the propositions `IProp GF` at a world signature `GF : WorldSig`
(`Lantana/BaseLogic/Ranks/World.lean`), with the cameras of the ghost state `GF.G`, the ghost
state at each rank `GF.F` and the labels `GF.U`.  A proposition is a predicate on a
tower of resource worlds indexed by ranks.  The ranks of every world are the ordinals: `GF.I`
abbreviates `Ordinals.Ordinal`, so numerals, `+`, `max` and the tactic `rank_decide` work at a
world given as a variable.

A proposition *fits* at a rank `r` when it observes only the part of the world below `r`
(`Fits r P`).  `HasRank P r` gives a rank at which `P` fits, found by instance search: for the
connectives and modalities, for binders whose body has a rank that does not depend on the bound
variable, for ghost ownership (rank zero), for invariants, and for the definitions that have an
instance of their own (search does not unfold a `def`).  `RankLe a b` and `RankEq a b` compare
two ranks by instance search (`NoStepIndex/Model/Tower/HasRank.lean`).  `IPropAt GF r` is the
type of the propositions that fit at `r`, `{P : IProp GF // Fits r P}`: a ranked statement
quantifies over these, not over `IProp GF`.

The labels of the tower are those of the family `GF.U`, which has a native label for the
representative of every proposition of each rank.  `InvGS GF`
(`Lantana/BaseLogic/Ranks/Logic.lean`) interprets the labels, a native label as its lift, and
gives the decoder (`InvGS.toDecGS`).  A proposition of rank `r` is stored under the native label
of its own representative (`Stored.native`, `Lantana/BaseLogic/Ranks/Invariants.lean`),
so in the tower `inv N P` asks for `[HasRank P r]`, and its handle is one rank above, at
`Rank.succ r` (`HasRank.inv`).  No invariant can hold itself: the handle does not fit at `r`
(`not_fits_inv`).  The registry of invariants is a field of the world signature
(`WorldSig.invIn`), so the handle depends on no interpretation, and `inv N P` is the same
proposition at every decoder.  A statement in the tower takes `[InvGS GF]` where a statement over
the interface takes `[DecGS PROP K]`.

A guarantee asks nothing of the rank of the state interpretation: it is stored neither in an
invariant nor in a handle, and the records it gives are read by level (`docs/adequacy.md`).

### 2.3 Stored code in the tower

In the tower, code stored in an invariant, such as a task that one thread leaves for another,
must fit at the rank of the invariant's body.  The judgment `lWP` fits at no rank: its fancy
updates run over every name (`DecGS.fupd` is the package's `fupd` at all names), and its step
holds the interpretation of the temporal layer, which the trace layer fixes to the registry
(`regStateFull`, `docs/adequacy.md`, §1), whose entries range over every rank.  So a proposition
that mentions `lWP` is never the body of an invariant as it stands.  The
package's judgment over the names below a rank does fit (`fits_pwp_of`); Lantana's judgment has
no such domain.

The floor of the package bridges the gap.  `floor s P` (`NoStepIndex/Model/Tower/Floor.lean`) is
the greatest proposition below `P` that fits at `s`; it has rank `s` (`floor_hasRank`,
`Lantana/BaseLogic/Ranks/Floor.lean`), `floor_elim : floor s P ⊢ P`, and a context that fits at
`s` and entails `P` entails its floor:

    theorem floor_intro (hΓ : Fits s Γ) (h : Γ ⊢ P) : Γ ⊢ floor s P

The floor of an invariant's handle at the rank of its body is `False` (`floor_inv`).  Stored code
takes one of two forms.

A claim known at the world's decoder (the normal form).  The runs of a task are claims
(§2.5): `Task.claims` (`Lantana/HeapLang/Examples/TaskClaims.lean`) is the family of the runs of
`f a` with the precondition and the postcondition of the task's judgment `taskAt lwpFamily ℓt μ f
a K` (`Lantana/HeapLang/Examples/Task.lean`), at the world's own decoder (`dec _ :=
inferInstance`) and at the mask `⊤`.  A task is stored as its runs known at the task rank `r`:

    def isKnownTask (r : GF.I) (ℓ : Layer) (f a : Val) (K : OblIds) : IProp GF :=
      iprop(∃ ℓt : Layer, ⌜ℓt < ℓ⌝ ∗ ∃ μ : Measure, knownRuns r ℓt μ f a K)

where `knownRuns r ℓt μ f a K` says that every run of the task is a claim of `Task.claims`
known at `r` (`lwp.Claims.knownAt`, §2.5).  It fits at `r` because the floor is inside the
claims at a rank.  The sender makes it known from a capture `P` that fits at `r` and
entails the task (`Task.knownRuns_intro`, `Task.isKnownTask_intro`); the receiver gets the task's
judgment back by the consistency of what is known (`Task.knownRuns_taskAt`).  The handoff cell
(`Lantana/HeapLang/Examples/Handoff.lean`) stores `Task.isKnownTask rt ℓ f a K`, and the
client's sender proves it from the flag's token, the obligation's node and the flag
(`HandoffClient.isKnownTask_set`, at the rank `taskRank F` above the flag's token).  A
specification needs no special form to be captured: the task of `HandoffClient` is proved from
`Flag.set_spec`, and that of `HandoffFlagStableClient` from `FlagStable.set_spec`, which
registers a temporal formula.  A task cannot hold the handle of the invariant that stores it:
the handle has rank `Rank.succ rt` and does not fit at `rt` (`not_fits_inv`).  A judgment that
holds the handle of its store is a claim whose decoder reads its knowledge (§2.5).

Why the world's decoder.  A claim whose decoder reads the knowledge
(`Formula.worldClaims`, `Formula.known_liveClaim_of_lwp`) has its body proved at the decoder of
every global knowledge.  A temporal invariant is tied to the decoder in scope: `alwaysI N P` and
`untilI …` name the canonical trace property `TrProp.canon P`, the meet of the properties that
`P` guarantees (`TrProp.canonAt`), whose definition goes through `guarAt` to `record`, which
ends in a fancy update, and a fancy update reads the decoder.  So a
flag's token `Flag.flagTk` or the flag `Flag.isFlag`, built at the world's decoder from such
invariants, is not the proposition of the same name at the decoder of a knowledge, and a capture
held by the sender does not prove the body there; unlike `inv N P` (§2.2), the two are not equal
by `rfl` (that they differ is not proved).  Claims at a decoder that reads the knowledge
therefore serve stored code whose captures do not read the decoder: ghost state, points-to,
plain invariants, obligations and fuel (`Lantana/Examples/Foundations/FormulaCallback.lean`).
The stored tasks of the HeapLang examples capture a flag or a lock, and their claims, where they
have claims (the hand-off, `Lantana/HeapLang/Examples/QueueClaims.lean`), are at the world's
decoder.

A floored task in a family (the task queue).  The task queue stores a task as the floor at
`r` of its judgment in a family `X` (`Task.isTask r X ℓ f a K`,
`Lantana/HeapLang/Examples/Task.lean`), and its tasks are client code against the call
specification of its own `putTask` (§2.4).  A task that puts its successor into the queue it is
taken from cannot hold the queue's handle, and the family `X` replaces it.  In the proof mode
`floor s` is a modality (`modalityFloor`, `Lantana/BaseLogic/Ranks/Floor.lean`): `imodintro` on
a goal `floor s P` leaves `P` when every hypothesis fits below `s` (`FitsBelow s P`, from
`HasRank P r` and `RankLe r s`), and `imod H` turns a hypothesis `floor s P` into `P`.

### 2.4 A library as a call specification

A call specification `J : lwp.CallSpec_gen Expr Val PROP` (`Lantana/ProgramLogic/CallSpec.lean`;
at a world `lwp.CallSpec Expr Val GF`) gives the operations that a thread calls without running
them.  `J.spec W i E e Q` says that thread `i` calls `e` at the mask `E`, that the precondition
of the call holds, and that the thread continues at the returned values with `Q`; the family `W`
gives the weakest preconditions that the call mentions, its callbacks.  Four laws make the step
of `lWP` compatible with its closure at every `J` (§2): `mono` in `W`, `wand` on the
continuation, `not_value` (a call is not a value) and `mask_mono`.  `C ≤ J` says that every call
of `C` is one of `J`, with the specification of no call `∅` and the union `∪`; the class
`lwp.CallSpec_gen.Sub C J` gives `C ≤ J` by instance search in a tree of unions.  Two
constructions build them:

- `triples pre call M post` has one triple for each index `a`: thread `i` calls `call a` at a
  mask that contains `M a`, from the precondition `pre W a i`, which may read the family `W`, and
  continues at the values that satisfy `post a i`;
- `family tok C` is a call of `C h` for an instance `h` whose token `tok h` is given.

A call of `J` is one step of `lWP[J]` (`lwp_call`): the configuration is a call in an evaluation
context (`lwp.CallSpec_gen.call`, `call_bind`), and the thread continues at the guarded
hypothesis.  The rules that callers use are in `Lantana/ProgramLogic/Call.lean`, for a
specification given by triples

    theorem lwp_call_triples … (h : triples pre call M post hpre ≤ J) (a : A) (hE : M a ⊆ E)
        (hv : toVal (call a) = none) :
        pre (lwp.judgment s J g g) a i ∗ (∀ v, post a i v -∗ Φ v) ⊢
          lWP[J]⟨r, g⟩ (call a) @ s; i; E {{ Φ }}

and for any `C ≤ J`, `lwp_call_le`, or `lwp_call_of_sub` with `C ≤ J` by instance search.  The
precondition reads the weakest preconditions at the guarded hypothesis, `lwp.judgment s J g g`
(`lWP[J]⟨g, g⟩` as a family): a callback is proved after the step, so a loop may call an
operation with itself as the callback.  `lwp.client s J`, the plain `lWP[J]` as a family, is
*client code* against `J`.  A client is proved with the rules and tactics of `lWP` at `lWP[J]`,
and its loops by `lwp_coind` and `lwp_cofix_indexed`.  At every `J`, `lwp_unfold_at` unfolds one
step `lwp.stepAt`; the unfolding to `lwp.pre` (`lwp_unfold`) and adequacy are at `∅`.

Closing (`Lantana/ProgramLogic/Closing.lean`).  Client code against `C ∪ J` is client code
against `J` when each call of `C` takes one step against `J` into client code against `C ∪ J`
(`lwp.CallSpec_gen.lwp_close`); that step may be a call of `J`.  A library states that it
implements its specification `C` by `C.Implemented s`:

    def Implemented (s : Stuckness) (C : CallSpec_gen Expr Val PROP) : Prop :=
      ∀ (J : CallSpec_gen Expr Val PROP) (i : ThreadId) (E : CoPset) (e : Expr) (Φ : Val → PROP),
        lWP[C ∪ J] e @ s; i; E {{ Φ }} ⊢ lWP[J] e @ s; i; E {{ Φ }}

It is built from specifications given by triples, each implemented by a plain triple at every
family of weakest preconditions (`Implemented.triples`), and from unions (`Implemented.union`,
`Implemented.empty`); it is used through a `Sub` instance: `Implemented.close` makes client code
against any `J'` contained in `C ∪ J` client code against `J`, and `Implemented.close_empty`
makes client code against a part of `C` a plain `lWP`.  An implementation that holds a persistent
handle `R X` of its state, at a family `X` that contains the client code (the code that it
stores), states `C.ImplementedBy s R`: with the handle, client code against `C ∪ J` is client
code against `J` for every `J` whose calls keep the handle (`lwp.CallSpec_gen.Frames`), and
`ImplementedBy.triples`, `ImplementedBy.union`, `ImplementedBy.close` and
`ImplementedBy.close_empty` are its rules.  Beneath them are the closing theorems for an
implementation that runs client code against `C ∪ J` itself, a callback or a call of `C`:
`lwp_close_guarded`, whose implementation of a call is a judgment against `J` with client code
against `C ∪ J` as its guarded hypothesis; `lwp_close_frame`, with a persistent `R` that the calls
of `J` keep; `lwp_close_union`, for two specifications that call each other; `lwp_close_family`,
for a family over tokens; and, for triples implemented by plain triples, `lwp_close_triples` and
`lwp_close_triples_frame`.

The ticket lock is a library of three operations
(`Lantana/HeapLang/Examples/TicketLock2Iface.lean`): `initSpec`, `acquireSpec` and `releaseSpec`
are specifications by triples with the pre- and postconditions of the lock's specifications, and
`lockSpec μi μa μr` is their union.  A client calls them by their triples at any `J` that
contains them (`init_specX`, `acquire_specX`, `release_specX`), and `lockSpec_implemented` states
that the lock implements `lockSpec μi μa μr` at some measures of the three calls.  The client
and the contended client (`Lantana/HeapLang/Examples/TicketLock2IfaceClient.lean`,
`Lantana/HeapLang/Examples/TicketLock2IfaceContended.lean`) are proved against
`lockSpec μi μa μr ∪ J` and closed at `J = ∅`.

The task queue (`Lantana/HeapLang/Examples/TaskQueue.lean`) has specifications for every family
`X` of tasks (`isTaskQueueOf r X ql γ ℓ`).  `putSpec r ql ℓ` is `putTask` as a specification by
triples, whose precondition holds the task in the family of the caller and not the queue's
handle.  The queue's tasks are client code against it, `taskQ r ql ℓ`, and `putSpec_implementedBy`
states that the queue implements `putSpec` with its handle at the family of its tasks, so that
client code against `putSpec` with the handle `isTaskQueue r ql γ ℓ` is a plain `lWP`
(`putSpec_close`).  A task that puts its successor calls `putTask` by its triple
(`putSpec_call`), and the reentrant task of `TaskQueueClient` is client code at every argument
against every `J` that contains `putSpec`, by `lwp_cofix_indexed` (`decrReentrant_putSpec`).

### 2.5 Claims: code that holds the handle of its store

A judgment kept in an invariant that it may open mentions the decoder on both sides of every
masked update, and no floor holds it (§2.3).  Such code is a *claim*
(`Lantana/ProgramLogic/Knowledge/Claims.lean`, after the claims of the package,
`docs/consistent-knowledge.md`).  A family of claims `A : lwp.Claims Expr Val PROP K C` gives, for
each claim `c : C`, its expression `A.expr c` (not a value) and its mask `A.mask c`, and, at a
*knowledge* `G : C → PROP`, the family of what the holders of the claims hold, the decoder
`A.dec G : DecGS PROP K`, the precondition `A.pre G c i` that the runner gives and the
postcondition `A.post G c i`.

    def valid (s : Stuckness) (J : lwp.CallSpec_gen Expr Val PROP) (G : C → PROP) (c : C) : PROP :=
      letI := A.dec G
      iprop(∀ i, A.pre G c i -∗
        lWP[J]⟨⊥, lwp.client s (A.iface J G)⟩ (A.expr c) @ s; i; (A.mask c) {{ A.post G c i }})

A claim is valid at `G` when, from its precondition, its expression takes a step against the
ambient call specification `J` (the hypothesis `⊥` before the step is the guard) into client
code against `A.iface J G`: `J` joined with the runs of the claims held at `G`, `A.runSpec G`, a
family over the tokens `G c` of the specifications `A.runOne G c` (§2.4), each of which runs the
expression of `c` from its precondition.  A run is a call (`lwp_run`), so code that holds a
claim runs it without proving it again; without the guard every knowledge would be consistent
(`lwp_of_claim`).  A knowledge is consistent when each of its claims is valid at it
(`A.Consistent s J G := ∀ c, G c ⊢ A.valid s J G c`).  A consistent knowledge closes its runs
by `lwp_close_guarded` (`Consistent.lwp_close : lWP[A.iface J G] e … ⊢ lWP[J] e …`), so a claim
runs as client code against `J` alone (`Consistent.client`, `Consistent.lwp_run`).

What is known, `A.known s J := Lattice.known (A.valid s J)`, is consistent
(`known_consistent`), and a claim that is known runs at the decoder at what is known:

    theorem known_lwp (c : C) (i : ThreadId) :
        letI := A.dec (A.known s J)
        A.known s J c ∗ A.pre (A.known s J) c i ⊢
          lwp.client s J (i, A.mask c, A.expr c, A.post (A.known s J) c i)

A claim is made known by `known_intro`, `known_coind`, `known_coind_map` or `known_fix`: its
validity is proved at every global knowledge (`A.Global s J G`, a knowledge that validity
generates), each of which contains what is known; `known_consequence` weakens a known claim to
another about the same expression.  A family over `C'` read along a key `C' → C`
(`lwp.Claims.Along`, `Lantana/ProgramLogic/Knowledge/Along.lean`) has its runs and its valid
claims in the family over `C` (`Along.runSpec_le`, `Along.valid`), and a knowledge consistent
for the larger family is consistent for it (`Along.consistent`).

The interpretation of the temporal layer reads the decoder (§2).  The claims modules take it at
every decoder, `[TemporalInterpDec Expr State Event PROP K]`
(`Lantana/ProgramLogic/TemporalClass.lean`), whose instance at the decoder in scope is
`TemporalInterpDec.toTemporalInterp`; so the validity at `G` runs the judgment at `A.dec G` with
the interpretation there.  The registry's is `regTemporalInterpDec`
(`Lantana/Trace/TemporalFormula.lean`).

This part uses no rank.  The decoder of a program that uses claims is defined from what is
known, which mentions the program's ghost names, so adequacy chooses it after their allocation
(the forms `_dec_late`, `docs/adequacy.md`, §5.1).  At the flat model this gives closed
theorems with no rank (`Lantana/Examples/Foundations/CallbackFlat.lean`): the main thread of a
reentrant callback returns (`liveness`), and the program is safe (`safety`).

On the tower (`Lantana/ProgramLogic/Combined/Claims.lean`).  The validity of a claim fits at
no rank, since `lWP` may open the invariants of every rank.  The claims at a rank `b` are kept
as a floor:

    def validAt (b : GF.I) (s : Stuckness) (J : lwp.CallSpec_gen Expr Val (IProp GF))
        (G : C → IProp GF) (c : C) : IProp GF :=
      floor b (A.valid s J G c)
    def knownAt (b : GF.I) (s : Stuckness) (J : lwp.CallSpec_gen Expr Val (IProp GF)) :
        C → IProp GF :=
      Lattice.known (A.validAt b s J)

Validation at `b` preserves the support of the claims (`fits_validAt`), so what is known at `b`
fits at `b` (`fits_knownAt`), and it is consistent for the validity itself
(`knownAt_consistent`), so the rules above run it.  A claim is made known at `b` by
`knownAt_intro`, `knownAt_coind` or `knownAt_coind_map`, from a proposition or a family that fits
at `b`.  The
decoder that reads a name of rank `r` as the floor at `Rank.succ r` of its body (`floorInterp`,
the invariant state `floorInvGS body G`) is stratified at every knowledge, and the body of a
name of rank `r` may hold the handle of an invariant of rank `r`.  A family whose decoder is
this one and whose bodies fit at `b` at a knowledge that fits at `b` (`A.FloorsAt b`) reads a
name of rank `r` with `b ≤ Rank.succ r` by its body: the floors disappear at what is known at
`b` (`FloorsAt.dec_knownAt`) and at every knowledge that fits at `b` (`FloorsAt.dec_of_fits`).

The claims of a world (`Lantana/ProgramLogic/Combined/WorldClaims.lean`).  A development on
the tower declares once the claims that its world `GF` stores, at a rank `b`:

    structure lwp.WorldClaims (Expr Val : Type) [ToVal Expr Val] (GF : WorldSig.{u}) (C : Type _)
        (b : GF.I) where
      body : (C → IProp GF) → (r : GF.I) → GF.LabelAt r → IProp GF
      [readsNative : ∀ G, ReadsNative (body G)]
      claims : ((C → IProp GF) → DecGS (IProp GF) GF.Labels) →
        lwp.Claims Expr Val (IProp GF) GF.Labels C
      fits_body : ∀ G, FitsAll b G → ∀ r u, b ≤ Rank.succ r → Fits (Rank.succ r) (body G r u)

The fields are the body of a label of rank `r` at a knowledge, which reads a native label as its
lift, the claims at every decoder of a knowledge, and the fit of the bodies at a knowledge that
fits at `b`: the body of a label of rank `r` with `b ≤ Rank.succ r` fits at `Rank.succ r` (a
native label of a rank above `b` does not fit at `b`).  `GF.LabelAt r`, `GF.Labels` and
`GF.label r u` are the labels of rank `r`, the labels and the label `u` of rank `r` of the world
(`Lantana/BaseLogic/Ranks/World.lean`).  From them the library derives, each by the claims at a
rank above:

- the decoder at a knowledge, `dec G` (the bodies floored at `Rank.succ r`, by `floorInvGS`),
  which reads a label by definition (`dec_label`);
- the family `family` and the proof `floorsAt` that its decoder floors the bodies above `b`;
- what is known at `b`, `known s J`, which fits at `b` (`fits_known`) and is consistent
  (`known_consistent`);
- the invariant state at what is known, `invGS s J : InvGS GF`;
- the global knowledges `Global s J G`, which fit at `b` (`Global.fits`);
- the content of a label of rank `r` with `b ≤ Rank.succ r`, its body, at a global knowledge
  (`Global.dec_label`) and at what is known (`dec_label_known`), and the instance `body_stored`
  that the body is stored under the label there (given `RankLe b (Rank.succ r)`);
- the run rules (`known_lwp`, `known_lwp_run`).

A claim of the world is made known by the rules of the family at `b` (`lwp.Claims.knownAt_intro`,
`lwp.Claims.knownAt_coind_map`), since `known s J` is what is known of `family` at `b`
(`lwp.Claims.knownAt`).

Its binders are the classes at a world (`[LantanaGS Expr State Event Val GF]`), so the levels
are the ranks of the world.  Claims at a rank are a floor of the validity, which runs over every
name of the world: the decoder of the world is the one at what is known, and a development takes
it as the invariant state of its world, at a closed world by one instance and for a world given
as a variable by `letI := W.invGS s ∅`.  `Lantana/Examples/Foundations/ClaimsTower.lean` states
the claims of the loop as the claims of a world (`loopWorld`).
`Lantana/Examples/Foundations/CallbackTower.lean` closes the same program, with the same
theorems, as the flat example on the tower, at the closed world whose names are the cells
(`WorldSig.closedWith (exG Empty) Loc`), with the cells under the least rank and the calls at its
successor (`cbClaims`); `docs/interface.md`, §4, on a development at one world, quotes it.

Formulas (`Lantana/ProgramLogic/Combined/Formula.lean`).  The labels of a world may be the
formulas of the package's syntax (`no-step-index/NoStepIndex/ProgramLogic/Formula/`):
`WorldSig.formulas GS Expr Val S` is the world of the cameras `GS` whose labels are the formulas
of the signature `S`, with Lantana's masks, the expressions that are not values and a thread
with an optional value as the arguments of the formulas.  A level `L` of the rank `r`
(`Formula.ground`, `Formula.logicLevel` for the connectives alone) gives the claims of the world
at `Rank.succ r` (`Formula.worldClaims`), whose body of a label is its reading by `L`; a claim
with codes for its pre- and postcondition is `Formula.liveClaim`.  At a knowledge that fits, the
decoder reads the label of a code as the code's meaning (`Formula.dec_code_of_fits`), and at what
is known the meaning is stored there (`Formula.stored_code`).  What is known
(`Formula.known`) is made by the rules of the claims at a rank, also by coinduction along a key
(`lwp.Claims.knownAt_coind_map`), or, for live claims, from a plain judgment proved at every
global knowledge (`Formula.known_liveClaim_of_lwp`), and it runs (`Formula.known_lwp_run`,
`Formula.known_lwp`).
`Lantana/Examples/Foundations/FormulaCallback.lean` closes the callback, with the theorems of the
flat example, at a world whose labels are the formulas of the connectives.

### 2.6 Stored code that submits its successor: three routes

The reentrant task of the task queue puts its successor into the queue that stores it.  It is
verified three times, each time up to the joint theorem of liveness and safety, and the three
theorems have the same statement (`LantanaTest/HeapLang/Examples/Queue.lean` checks it by `rfl`
against `TaskQueueClient.liveness_safety`).

*By a call specification* (§2.4; the library, `Lantana/HeapLang/Examples/TaskQueueClient.lean`).
The tasks of the queue are client code against `putSpec`.  The task is client code by
coinduction on the judgment (`decrReentrant_putSpec`), and `putSpec_implementedBy` closes it.
Any client of `putSpec` may put tasks after the queue is created; a task that calls another
library's specification is not in the family.

*By its capture* (`Lantana/HeapLang/Examples/QueueEnvelope.lean`,
`Lantana/HeapLang/Examples/QueueClient.lean`, `Lantana/HeapLang/Examples/QueueProviders.lean`).  The
family of the queue is the plain judgment or the envelope of the claims held at a predicate `G` of
keys (`taskFamily G q ℓ`), a key naming the task, the run of the worker and the result.  A task that
only submits its successor does not need that the successor runs: its body is a plain `lWP` at every
`G` that holds its capture (`decrReentrant_lwp`, `decrClaim_lwp`), the successor is submitted as the
floor of the capture (`isTask_taskFamily`, `isTask_decrReentrant`), and the family runs because
every body does (`runs_of_lwp`).  There is no coinduction, no knowledge and no call specification,
and these files use the ranks alone (so `scripts/check-foundations.py` classifies them).  `G` is
chosen when the queue is created: the client takes `G` to be its capture `decrClaim`, and two
providers that know each other only by an entailment take the sum of their captures (`runs_or`,
`runs_linkedClaim`; the second provider, `submitDecr`, puts a task of the first).  After that, only
tasks of `G` and ordinary floored tasks (`isTask_lwpFamily`) are put.

*By known claims* (§2.5; `Lantana/HeapLang/Examples/QueueClaims.lean`,
`Lantana/HeapLang/Examples/QueueClaimsClient.lean`).  `G` is what is known of the claims of tasks
(`QueueClaims.known r`).  The claim of the task is valid at every knowledge that holds it, from
the plain body (`lwp.Claims.valid_of_lwp`, `decrClaim_valid`), so it is known by one coinduction
(`decrClaim_known`), and what is known runs by consistency (`known_lwp`, `runs_known`).  A
provider may make its claims known after the queue is created, and a task may run a claim of
another; the price is the claims of both foundations.

`QueueClient.lean` proves the client once, from the body to the trace theorems, for every `K`
that holds `decrClaim` and whose claims run; the second and third routes are its instances at
`decrClaim` (`QueueProviders.lean`) and at `known` (`QueueClaimsClient.lean`).  For this client
the three proofs have about the same length, so the library keeps the first route, whose
generic part is the library's own; the second is the one to take when
tasks should need no coinduction, the third when tasks run each other's claims or join late.

## 3. The lifting lemmas

The lifting lemmas turn the steps of the language into rules of `lWP`, after Iris-Lean's
`Lifting` and `EctxLifting`, and each step carries the obligation interface.  Each concludes
`lWP[J]⟨r, g⟩` and asks for the weakest preconditions of the thread and of the forked threads
after the step at `lWP[J]⟨g, g⟩`, so that a loop's coinduction hypothesis is usable there (§2).
A step of thread `i` takes its bill `thCarriers i G` with one unit of fuel of each obligation of
the bill, `Obl.fuels G 1`, and the layers `Wit.layers R` of a set `R` of witnesses.  It gives
back the bill, a credit to each witness (`Wit.creds R`), and to each forked thread `j` its
running handle `thActive j`, no children `thKids j ∅` and an empty bill `thCarriers j ∅`.

A step also answers for the declared fairness assumptions.  The lemmas named `_nodes` or
`_or_crashed` take the counts `Fair.counts c` of some assumptions and fairness witnesses `Rf`; for
each step, after its update, the prover shows that every assumption the step grants has its count
in `c`, and gets back the counts, the granted ones incremented, with the outcome of each witness.
The other lemmas of a step (`lwp_lift_step`, `lwp_lift_step_si`, `lwp_lift_step_fupd`,
`lwp_lift_atomic_step` and the base-step forms) ask there that the step grant nothing
(`Fairness.Assumptions.Ungranted`), and the pure ones take `NeverGranted` up front
(`docs/fairness.md`, §4).

Under a declaration of actions owned by threads, the lemmas of
`Lantana/ProgramLogic/OwnedActions.lean` take the thread's counts and ask no fact about the
grants of a step (`docs/fairness.md`, §4): `lwp_lift_step_nodes_si_owned`,
`lwp_lift_step_or_crashed_si_owned`, `lwp_lift_step_nodes_si_late_owned` and
`lwp_lift_step_or_crashed_fupd_mupd_owned`, each with the suffix `_owned`.  The last is
the one a thread of a machine applies at every step: the step keeps the crash statuses, a base
model update runs in front of it, the thread learns at the step whether it is crashed and pays
its bill or steps for free, and the update after the step has the shape of Iris-Lean's
(`lwp_lift_step_or_crashed_fupd_mupd` with the counts of a part of the assumptions).

The lemmas come at two levels (`Lantana/ProgramLogic/Lifting.lean`).  `lwp_lift_step_nodes`,
`lwp_lift_step_or_crashed` and `lwp_lift_step` see the history and the position,
`historyTInterp h n σ₁ tp`, and take a model update before and after the step.  The others see
only the state interpretation: they give it at the state and any events so far,
`stateInterp σ₁ es tp`, and ask it back with the events `es'` of the step appended,
`stateInterp σ₂ (es ++ es') tp'`.  They take no model update in front of the step, except the
forms with the suffix `_mupd` (below).  The lemmas of a step whose names have no `_nodes`, other
than the stuck and the pure forms, take the hypothesis `KeepsCrashed i e₁`: every step of `i`
from `e₁`, in any context and any pool, keeps the statuses.  It holds in a language that never
crashes (`KeepsCrashed.of_never`; `HeapLang.keepsCrashed`).

Which lemma to use:

- A step of a running thread that keeps the statuses and grants nothing: `lwp_lift_step_si`, or
  `lwp_lift_step` for a proof that needs the history or a model update around the step;
  `lwp_lift_atomic_step` for a step to a value.
- A step of a thread that may be crashed, in the current configuration or because another thread
  may crash it: `lwp_lift_step_or_crashed`.  Having seen the configuration, the thread pays its
  bill (`Obl.fuels G 1`) or, crashed (`Cfg.Crashed (tp, σ₁) i`), pays nothing and gets the bill
  back empty.
- A step that crashes or recovers threads: `lwp_lift_step_nodes_si`, or `lwp_lift_step_nodes`.
  After the step, the thread hands in the nodes (`Th.nodes`) of the threads the step crashes and
  receives those of the threads it recovers.  In `lwp_lift_step_nodes_si` this happens in a model
  update at the empty mask inside the physical round, run against the history of the new
  configuration, where a thread can discharge obligations whose formulas hold only after the
  step, with their invariants opened before it (`docs/activity.md`, §3).
- A step whose bill depends on its result, or a state interpretation that holds the bill:
  `lwp_lift_step_nodes_si_late`.  The bill, its fuel, the witnesses and the counts are chosen per
  step, after the step and its update, and the state interpretation is asked back once they
  and the forked threads' pieces have come back, before the model update inside the physical
  round.  So a state interpretation may hold a ledger with every thread's bill and counts: the
  caller takes the stepping thread's entry out and puts it back, with the entries of the forked
  threads.  The weakest preconditions of the thread and of the forked threads then come under
  a model update that restores the mask, `|={∅,E}=>m`.  So an invariant that was opened before
  the step can stay open across a model update after it: a proof allocates a temporal formula
  from what the step produced (`alwaysIGuar_alloc`), stores its record in that invariant and
  closes it (`mupd_fupd_acc`).  `lwp_lift_step_nodes_si`, whose weakest preconditions come under
  a fancy update to `E` and then a model update at `E`, is a corollary (`mupd_fupd_left`).
- A proof written for Iris-Lean's `wp_lift_step`: `lwp_lift_step_nodes_fupd`,
  `lwp_lift_step_or_crashed_fupd` for a step that keeps the statuses, and `lwp_lift_step_fupd`
  for a step that keeps the statuses and grants nothing.  After the bill has come back, they ask
  a fancy update from the empty mask back to `E` that returns the state interpretation and the
  weakest preconditions (in `lwp_lift_step_nodes_fupd`, also the nodes of the threads the step
  crashes, against those of the threads it recovers).  The bill is presented per step, after
  the step's update: the progress round of that step uses it.
- A step with a model update in front of it, at the same opening of the state interpretation,
  such as the allocation of a fairness witness that the step then pays from: the forms with the
  suffix `_mupd`, whose callbacks take the step's position `n` and have a base model update
  `|=[n]=>m` after the opening.  The form without the suffix follows, with the update introduced.
  - `lwp_lift_step_nodes_si_late_mupd`, for `lwp_lift_step_nodes_si_late`.
  - `lwp_lift_step_nodes_fupd_mupd`, for `lwp_lift_step_nodes_fupd`.
  - `lwp_lift_step_or_crashed_fupd_mupd`, for `lwp_lift_step_or_crashed_fupd`.
- Between steps, a proof that needs what the state interpretation holds, such as its bill in a
  ledger: `lwp_stateInterp_mupd` (`Lantana/ProgramLogic/WeakestPreRules.lean`).  In front of the
  `lWP` of an expression that is not a value, it hands the state interpretation at the current
  state, events and pool, with the fact that the thread runs the expression in that pool, to a
  base model update `|=[n]=>m` between two fancy updates, and takes it back at the same state,
  events and pool; `lwp_stateInterp_mupd_mask` takes it back at another mask `E'` and returns to
  `E` by a model update.  The forest operations have base forms to run there, named `…_mupdBase`
  (`Obl.new_mupdBase`, `Th.carriers_resync_mupdBase`, …; `Lantana/ProgramLogic/OblForest.lean`).
  `mupd_of_stateInterp` is the same for a model update alone, without the thread's fact.  An
  operation that reads the history or the temporal registry, such as the discharge of an until,
  does not run there: it runs in a model update in front of the `lWP`.
- A stuck thread, for `MaybeStuck`: `lwp_lift_stuck`, `lwp_lift_pure_stuck`.
- Pure steps: `lwp_lift_pure_step_no_fork`, `lwp_lift_pure_det_step_no_fork`, `lwp_pure_step`,
  `lwp_pure_step_simple` (below; `Lantana/ProgramLogic/PureSteps.lean`).

For a language with evaluation contexts, `Lantana/ProgramLogic/EctxLifting.lean` states these lemmas
with base steps and base reducibility (`lwp_lift_base_step`, `lwp_lift_atomic_base_step`,
`lwp_lift_atomic_base_step_no_fork`, `lwp_lift_pure_det_base_step_no_fork`, the stuck forms), and
`lwp_bind_fill` binds at an evaluation context.  Every evaluation context is a context of an
`EctxLanguage` (`EctxLanguage.instContextFill`), so these lemmas quantify over `K` without the
hypothesis `Language.Context (fill K)`.

A pure step changes the expression of the thread, which the state interpretation may know:
HeapLang's holds the pool, and the thread holds a token of its own expression.  The class
`PureExecSI ς i` says that a pure step of thread `i` updates the token `ς i e` and the state
interpretation together.  The pure lemmas take the safety condition `Stuckness.PureSafe`:
reducible for `NotStuck`, not a value for `MaybeStuck`.
`lwp_lift_pure_step_no_fork` and `lwp_lift_pure_det_step_no_fork` take one step, `lwp_pure_step`
takes `n` steps paid one by one, and `lwp_pure_step_simple` pays for `n > 0` steps at once with
`n` units of fuel of each obligation of the bill, and gives back to each witness `n` credits or
the discharge of its obligation (`Wit.cred r n ∨ Obl.discharged r`): the paper's STEP-PURE and
STEP-PURE-WIT in one rule.  Its proof splits off the fuel of one step (`Obl.fuels_add`) and adds
up the credits (`Wit.creds_succ`).

## 4. HeapLang's laws

HeapLang is an Iris-Lean `EctxItemLanguage` (`instEctxItemLanguageExp`), from which Iris-Lean
derives its evaluation contexts `EvContext Exp (List ECtxItem)` (lists of items, innermost
first), the `EctxLanguage` and the `Language`.  HeapLang emits no events (`Event := Empty`):
its base step ignores the argument, which can only be `[]` (`events_eq_nil`), and its state
interpretation ignores the events so far.  No
thread of HeapLang is ever crashed (`instCrash`, `HeapLang.not_crashed`), so its steps keep the
statuses (`HeapLang.keepsCrashed`) and crashing is permanent (`HeapLang.staysCrashed`).

The class instances are adapted from Iris-Lean's, for the labels and `chooseNat` of Lantana's
HeapLang and without prophecies: `Atomic` for each operation on values (by
`atomic_of_subredexes`), and `PureExec` for each pure base step (by `pureStep_of_baseStep`), with
`instPureExecEqOp` tried before the generic `instPureExecBinOp`.  `atomic_of_baseStep_ofVal` is a
theorem, not an instance, since `BaseStep` is not a class.

The ghost state `HeapGS_gen Lv G` is the temporal layer `TemporalGS_gen Exp State Empty Lv G`
and `HeapStateGS_gen G` (at a world, `HeapGS GF`, `Lantana/HeapLang/Ranks.lean`): the
heap, Iris-Lean's `genHeap`
from locations to `Option Val`, and the thread-expression map, a ghost map from thread ids to
expressions.  The state interpretation `stateInterp σ tp` holds the heap of `σ` and the map of
the pool `tp`, so the map is the pool.  Points-to is `l ↦{dq} v` at `Option Val`: `l ↦ some v`
holds a value, and a freed location is `l ↦{q} none`.  A new location comes
with its meta token `metaToken l ⊤`, Iris-Lean's, from which ghost names can be attached to the
location: `lwp_alloc` gives it with the points-to, and `HeapLang.Examples.heapState_init` gives
those of the initial heap.

The token `threadExpr i C e` is exact ownership of the expression `fill C e` of thread `i`, split
into the caller's context `C` and the current subexpression `e`; `threadExpr_fill` moves a
context between the two, and `exits v @ i` is `threadExpr i [] (.val v)`.  Since `lwp.step`
quantifies over the contexts `K` that put the thread's expression in the pool, a law relates `K`
to the token's `C` (§2.1): when `e` can step, the token and the pool give `K = C`
(`threadExpr_ctx`, by `fill_ctx_step_inj`).  So the pool after the step is
`tp.set i (fill C e')`, and the token and the map change together (`threadMapAuth_update`, and
`threadExpr_pureExecSI` for pure steps).

Every step law takes the token and `stepPre i G R` (the bill, one unit of fuel of each of its
obligations, the witness layers) and gives back the token and `stepPost i G R` (the bill, the
witnesses' credits): the paper's STEP rules.  The laws are Texan triples at any call
specification and any coinduction hypotheses,
`l⟦J⟧⟨r, g⟩{{{ P }}} e @ s; i; E l{{{ x, RET v; Q }}}`, that is
`∀ Φ, P -∗ (∀ x, Q -∗ Φ v) -∗ lWP[J]⟨r, g⟩ e @ s; i; E {{ Φ }}`, under `□` inside `iprop`
(`Lantana/ProgramLogic/Notation.lean`); the plain triple `l{{{ P }}} e … l{{{ … }}}` is the same at
`∅` and no hypotheses, and `l⟨r, g⟩{{{ P }}}` and `l⟦J⟧{{{ P }}}` leave out one of the two.
`stepPre_nil` and `stepPre_wit` (in `Lantana/HeapLang/ProofMode.lean`) build
`stepPre` for no witness or one, and `Wit.creds_singleton` reads back the credit of one witness.

`lwp_heap_step_of_ungranted` is the common part of the laws of a step that forks no thread,
ends in a value and grants nothing, which supply only the effect on the heap.  The laws are
stated under the fair choices that a program of HeapLang declares, `FairChoices`, whose grants
are `chooseNat` steps (`docs/fairness.md`, §1).  There the base step of another redex grants
nothing: `lwp_heap_step`, for a redex other than `chooseNat`, gives `lwp_alloc`, `lwp_free`,
`lwp_load`, `lwp_store`, `lwp_xchg`, `lwp_cmpXchg_fail`, `lwp_cmpXchg_suc` and `lwp_faa`.
`lwp_chooseNat` is for a thread with no fair choice; `lwp_chooseNat_fair`,
`lwp_chooseNat_count` and `lwp_chooseNat_counts` take the counts of the thread's fair choices
(`docs/fairness.md`, §4).
`HeapLang.lwp_pure_step` is `lwp_pure_step_simple` for the token, with the credits of one
step whatever the number `n` of steps: one credit to each witness (`Wit.creds_of_nat`), the
shape that the step tactics hand to their continuation.  A caller that wants the
`n` credits of each witness uses `lwp_pure_step_simple`.  In `lwp_fork`, the children
`K ⊆ G` of the parent move to the new thread with one unit of fuel each and become its children
and its bill; the parent keeps `G \ K` as both (`Th.carriers_resync`), and the new thread starts
with its token, its running handle, and the postcondition `lwp.liftTerm j (fun _ _ => True)`;
its triple is asked at `⟨g, g⟩`, after the step.

## 5. The step tactics

The tactics of `Lantana/HeapLang/ProofMode.lean` take HeapLang's pure steps and binds in the proof
mode. They rest on three lemmas: `tac_lwp_pure` takes the `n` pure steps of the redex of `e`, paid
with `n` of the `n + m` units of fuel of the bill; `tac_lwp_step` takes one pure step that observes
no witness; `tac_lwp_bind` focuses on a subexpression and moves its context into the token.

The redex is found by instance search.  `PureExecCtx φ n e e'` says that `e` reaches `e'` by `n`
pure steps of its redex, under `φ`.  Its instances go down the context items of `e` in HeapLang's
right-to-left evaluation order (into a left operand only once the right one is a value), and the
redex itself comes from the `PureExec` instances of `Lantana/HeapLang/Instances.lean`
(`PureExecCtx.ofPureExec`). `InCtx e' e K` finds the context `K` with `e = fill K e'` in the same
way, for `tac_lwp_bind`.  The result of `PureExec` is an output of the search, so the generic
`instPureExecUnOp` and `instPureExecBinOp`, which leave the result `v'` to their pure condition
`op.eval v = some v'`, cannot serve; instances for `~#b`, and for `+`, `-`, `≤` and `<` on integers,
give the result directly.

The tactics that take the hypotheses by name:

- `lwp_pure H` applies `tac_lwp_pure` with the token `H`, proves `0 < n`,
  tries the pure condition with `trivial` and `decide`, and leaves the premise of `tac_lwp_pure`,
  `∃ G m R, (thCarriers i G ∗ Obl.fuels G (n + m) ∗ Wit.layers R) ∗ (thCarriers i G -∗
  Obl.fuels G m -∗ Wit.creds R -∗ threadExpr i C e' -∗ |={E}=>m lWP[J]⟨g, g⟩ e' …)` for a goal
  `lWP[J]⟨r, g⟩ e …`.
- `lwp_step H HG HF` applies `tac_lwp_step` with the token, the bill and its fuel, and
  introduces them again under their names; the goal is then at `⟨g, g⟩`.
- `lwp_bind e' H` applies `tac_lwp_bind`.
- `lwp_expr_simp` computes the substitutions, the contexts and the
  negations of the goal, as needed after `lwp_pure` of a `rec` application or of `~#b`, or after
  `lwp_bind`.  It then writes the values back as `ToVal.ofVal v` (`val_to_ofVal`), the form that
  the instances of `PureExecCtx`, `InCtx` and `Atomic` expect, so that the step tactics and the
  opening of invariants around atomic expressions apply afterwards.
- `lwp_expr_eval` also computes the comparisons `v₁ == v₂` of closed values (`reduceValBEq`, for
  the result of `instPureExecEqOp`), `decide` of decided propositions (the results of `≤` and
  `<`) and the arithmetic of integer literals.

`lwp_step`, `lwp_pure` and `lwp_bind e'` without names find their hypotheses in the context of
the goal `lWP[J]⟨r, g⟩ e @ s; i; E {{ Φ }}` by their shape: the token is the spatial hypothesis
`threadExpr i C e` with the goal's thread and expression, the bill the spatial
hypothesis `thCarriers i G` (also written `Par.bill (.thread i) G`), and the fuel the spatial
hypothesis `Obl.fuels G n` with the same `G`.  The most recent such hypothesis is taken, and terms
are compared up to reducible unfolding without assigning metavariables.

Before a step, `lwp_step` checks that the expression is not a value and finds the redex
`PureExecCtx φ 1 e e'` itself, after `lwp_expr_eval` if there is none and the expression has
something to compute.  It must: the named tactic, applied to a value or to an unsimplified
`Exp.subst`, fails its instance search with an error that elaboration recovers from, and then
`trivial`, searching a proof of the unknown pure condition, exceeds the maximum recursion depth,
an exception that `try` and `repeat` do not catch.  The errors name what is missing (the token,
the bill, its fuel, a redex), and a failing step asks whether fuel is left in `HF`.

`lwp_pures` repeats `lwp_step`, computing the expression with `lwp_expr_eval` between steps,
until the expression is a value, has no one-step pure redex, has one whose pure condition
`trivial` and `decide` do not prove, or, after the first step, has one that `lwp_step` fails to
take, as when no fuel is left.  It fails if it takes no step, and a missing hypothesis is an
error.  A call of a `rec` value is a pure step, a recursive call included: to stop before a
recursive call, a proof leaves the bill only the fuel of the steps before it.  The `lWP` of a
value is left to the caller (`lwp_value'`).

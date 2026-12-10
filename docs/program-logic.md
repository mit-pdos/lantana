# The program logic

The program logic of Lantana is a weakest precondition `lWP` for one thread of a language with a
thread pool, in which every step pays for the obligations of the thread.  This note describes
the configurations, their steps and the runs with their events, one step of `lWP`, its
coinduction hypotheses and its evaluation contexts, the ranks of propositions and the domain of
the invariants that an update may open, the judgment over a cut of that domain for
specifications stored in invariants, the lifting lemmas, HeapLang's laws, and the tactics that
take HeapLang's steps.  What a step does to the
obligation model (the rounds, the nodes of crashed threads) is described in `docs/model.md`,
§4–§5.

| module | contents |
|---|---|
| `ProgramLogic/Language.lean` | `Crash`; additions to Iris-Lean's language interface (§1) |
| `ProgramLogic/Configuration.lean` | configurations, thread steps, runs and their events, activity (§1) |
| `ProgramLogic/HistoryInterp.lean` | the ghost history, the state interpretation (§2) |
| `ProgramLogic/WeakestPre.lean` | `lWP`, its step `lwp.step`, coinduction, its rules (§2) |
| `ProgramLogic/Coind.lean` | the tactic `lwp_coind` (§2) |
| `BaseLogic/IProp.lean`, `BaseLogic/FUpd.lean`, `BaseLogic/Invariants.lean` | propositions and their ranks, the interpretation and the domain of the invariants, invariants (§2.2) |
| `ProgramLogic/Cut.lean`, `CutLift.lean` | the judgment over a cut, its rank, its lifting (§2.3) |
| `Trace/CutReg.lean`, `Trace/RegistryCut.lean` | the judgment over a cut that registers, the registry over a cut (§2.3) |
| `ProgramLogic/Lifting.lean`, `EctxLifting.lean`, `OwnedActions.lean` | the lifting lemmas (§3) |
| `HeapLang/Instances.lean` | HeapLang as a language, its class instances (§4) |
| `HeapLang/PrimitiveLaws.lean` | HeapLang's ghost state, the token, the primitive laws (§4) |
| `HeapLang/ProofMode.lean` | the step tactics (§5) |

## 1. Configurations, thread steps, runs and activity

Languages are Iris-Lean's (`Language`, `EctxLanguage`, `EctxItemLanguage`), used as they are.
The program logic needs a `Language` and the evaluation contexts that it declares, an Iris-Lean
`EvContext` (§2.1); it does not need an `EctxLanguage`.
`Language.lean` adds four things to Iris-Lean's classes.  A
language declares its crashed threads by the class `Crash`: whether the thread running an
expression is crashed in a state, which is never the case for a value.
`Stuckness.MaybeReducible s (e, σ)` is the reducibility that the stuckness `s` requires: a step for
`NotStuck`, nothing for `MaybeStuck`.  Iris-Lean has only the identity as a `Language.Context`;
Lantana adds the composition of two contexts (`Language.Context.comp`) and, for an `EvContext`,
the empty and the composed contexts (`fillEmpty`, `fillComp`), which `lwp_bind` needs; they are
proposed for Iris-Lean in `docs/iris-lean-proposal.md`, §7.  Last,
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

**Runs.**  A run is a trace of positions `EventCfg Expr State Event`, each a configuration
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

The ghost state of the program logic, `LantanaGS`, is the temporal layer, a state interpretation
`stateInterp σ es tp` of the state, the events so far and the pool, and the postcondition
`forkPost` of forked threads (`True` for HeapLang).  The program logic keeps a ghost history
with one entry per position, the state, the pool and the events of the step into it; the state
interpretation receives the events of the history (`histEvents`), so a proof learns the events
so far from it and never keeps a list of its own.
`lWP e @ s; i; E {{ Φ }}` is the weakest precondition of the expression `e` run by thread `i`.
It is the greatest fixed point of `lwp.pre` (over the uncurried arguments of
`lwp.Internal.pre'`), and it is not sealed: `lwp_unfold` unfolds it.  `lwp.pre` gives the
postcondition of a value under a model update, `|={E}=>m Φ v`; otherwise one step `lwp.step`,
after which the thread continues with `lWP` and each forked thread `len + j` runs with the
postcondition `lwp.liftTerm (len + j) forkPost`, that is `Th.done (len + j) ∗ forkPost (len + j)
v`: a forked thread closes its node before it ends.  A greatest fixed point lets a thread run
for ever, as a server loop does; liveness comes from the obligations, whose fuel every step
pays (§3; `docs/adequacy.md`, §5.4).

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

**The coinduction hypotheses.**  `lWP⟨r, g⟩ e @ s; i; E {{ Φ }}` is `lWP` with two
*coinduction hypotheses* `r g : lwp.Hyp Expr Val GF`, families of propositions on the arguments
`(i, E, e, Φ)` of `lWP` (`lwp.gen`).  It is generalized parameterized coinduction (`gpaco`,
`no-step-index/NoStepIndex/Fixpoint/GPaco.lean`) over `lwp.pre`, up to the closure `lwp.clo`
under which `lWP` is closed: bind, weakening of the mask and the postcondition, model updates,
and custody of the state interpretation (`lwp.bindClo`, `lwp.weakenClo`, `lwp.mupdClo`,
`lwp.stateInterpClo`).
`r` may be used at once (`lwp_base : r (i, E, e, Φ) ⊢ lWP⟨r, g⟩ e …`), `g` only after a step
(`lwp_step_intro`: one `lwp.pre` whose continuations are at `⟨g, g⟩` proves `lWP⟨r, g⟩`).  The
plain `lWP e …` is the judgment at `⊥` (`Lwp.noHyp`), it holds at any hypotheses
(`lwp_plain`), and `lwp_hyp_mono` raises them.

A loop is proved by coinduction on a family of judgments, the instances `x` of a resource
`I x`:

```lean
theorem lwp_coind {A : Type _} {I : A → IProp GF} {e : A → Expr} {Φ : A → Val → IProp GF} :
    □ (∀ g' : lwp.Hyp Expr Val GF, □ (∀ a, g a -∗ g' a) -∗
        □ (∀ x, I x -∗ g' (i, E, e x, Φ x)) -∗
        ∀ x, I x -∗ lWP⟨r, g'⟩ (e x) @ s; i; E {{ Φ x }}) ⊢
      ∀ x, I x -∗ lWP⟨r, g⟩ (e x) @ s; i; E {{ Φ x }}
```

The body proves the family at `⟨r, g'⟩` for a fresh `g'` above `g` that holds of the family
itself, so the family may be used only after a step, when the goal has come to `⟨g', g'⟩`: a
loop cannot prove itself without running.  `lwp_coind_le` states `g ≤ g'` as a pure fact, with
which `lwp_hyp_mono` restates the judgments of the context at `g'` in a nested loop;
`lwp_coind_gen` and `lwp_coind_gen_le` let the thread and the mask vary along the family.
`lwp_coind_plain` is the coinduction of the greatest fixed point for the plain `lWP`: a family
that steps into itself or into `lWP` is below `lWP`.

The tactic `lwp_coind as IH generalizing %x` (`ProgramLogic/Coind.lean`) applies
`lwp_coind_le` to a goal `lWP⟨r, g₀⟩ e …`: the spatial context and the generalized variables
are reverted and form the family, at the goal's thread and mask; afterwards the goal is
`lWP⟨r, g⟩ e …` for a fresh `g` and `IH : ∀ x, H₁ -∗ … -∗ lWP⟨g, g⟩ e …` is intuitionistic.
After a step the goal is at `⟨g, g⟩`, and `iapply IH $$ %x' H₁ …` closes it.  `with g hg` names
the hypothesis and keeps `hg : g₀ ≤ g`.  Every rule that a loop uses is therefore stated at
any `⟨r, g⟩`, and a rule that takes a step asks for what follows the step at `⟨g, g⟩`: the
lifting lemmas (§3), HeapLang's pure steps, its fork and the step tactics (§4, §5);
`LantanaTest/HeapLang/Loops.lean` checks that a step takes a goal at `⟨r, g⟩` to `⟨g, g⟩` and a
plain goal to a plain one.

The rules are those of a weakest precondition, at any coinduction hypotheses: the updates around
`lWP` (`fupd_lwp`, `mupd_lwp`, `lwp_fupd`, `lwp_mupd`), monotonicity (`lwp_strong_mono_mupd`,
from which the other forms follow), `lwp_bind` (§2.1), the atomic rule `lwp_atomic_mupd`, whose
premise is plain, custody of the state interpretation (`lwp_stateInterp_mupd`, §3), framing and
the wands.  The proof-mode instances, after Iris-Lean's `WeakestPre`, frame into
the postcondition, eliminate fancy, basic and model updates in front of `lWP` (mask-changing ones
in front of an atomic expression, with error messages for a wrong mask), open accessors
(`ElimAcc`), and apply a plain judgment or a plain specification to a goal at hypotheses
(`fromAssumptionLwpPlain`, `intoWandLwpPlain`).

### 2.1 Evaluation contexts

The evaluation contexts of `lWP` are those that the language declares, by an instance of
Iris-Lean's `EvContext Expr Ectx`: a type `Ectx` of contexts with `fill : Ectx → Expr → Expr`, the
empty context and composition.  `lwp.step` quantifies over the contexts `K : Ectx` for which
`fill K` is a context of the language, Iris-Lean's `Language.Context (fill K)`: `fill K e` is not
a value when `e` is not, a step of `e` is a step of `fill K e`, and every step of `fill K e`, for
`e` not a value, is a step of `e`.  `lwp_bind` binds at such a context:

```lean
theorem lwp_bind (K : Ectx) [Language.Context (fill K)] :
    lWP⟨r, g⟩ e @ s; i; E {{ v, lWP⟨r, g⟩ (fill K v) @ s; i; E {{ Φ }} }} ⊢
      lWP⟨r, g⟩ (fill K e) @ s; i; E {{ Φ }}
```

Iris-Lean's weakest preconditions do not mention contexts in their definition, because their
state interpretation does not see the expressions of the threads.  Lantana's does: the history
holds the pools, and a language may hold the pool in its state interpretation.  So a step says
where the expression is in the pool: `lwp.step` takes a pool with
`tp[i]? = some (fill K e₁)`, and the pool after the step holds `fill K e₂`.  `lwp_bind K`
composes the context of the step with `K` (`Language.Context.fillComp`), and adequacy takes the
step at the empty context (`threadRun_step`, `Language.Context.fillEmpty`).  The type of
contexts is declared beside the `Language`, with Iris-Lean's class.

**Every language has contexts to declare.**  The program logic needs a `Language` and an
`EvContext`, not an `EctxLanguage`.

- An `EctxLanguage` declares its own evaluation contexts, and each of them is a context
  (`EctxLanguage.instContextFill`).  HeapLang's are the lists of context items (§4).
- A language without evaluation contexts declares the trivial ones: `Ectx := Unit` with
  `fill _ e := e`, six lines (the crashing test language, `LantanaTest.Crash.instEvContext`).
  A step then sees the expression of the thread itself, `tp[i]? = some e₁`.  This is also the
  choice for a language that sequences inside its expressions and has no values, such as a
  machine whose threads run a monadic program: its bind rule is a rule of that program, not
  `lwp_bind`.
- Between the two, a language may declare any type of injective functions that has the identity
  and is closed under composition.  Injectivity (`fill_inj`) is the one law of `EvContext` that
  `lWP` does not use.

**What a law knows about the context.**  A law that follows the expression of a thread in the
pool (HeapLang's token of the thread's expression, §4; the crashed threads of a language whose
threads crash, which `Cfg.Crashed` reads from the pool) must know `fill K e₂` from what it knows
of `fill K e₁`.  With declared contexts this is a fact about their type.  For the lists of
items of an `EctxItemLanguage`, an expression that can step determines the context around it
(`EctxItemLanguage.fill_ctx_step_inj`), so the context of the step is the one that the law
holds; with the trivial contexts there is nothing to relate.

**Why not every function.**  Iris-Lean's `wp_bind` binds at any function `K : Expr → Expr` with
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

### 2.2 Ranks and the domain of the invariants

The propositions `IProp GF` are those of the model of `no-step-index/` at a world signature
`GF : WorldSig` (`BaseLogic/IProp.lean`): a rank order `GF.I`, the cameras of the ghost state
`GF.G` and the application labels `GF.U`.  A proposition is a predicate on a tower of resource
worlds indexed by ranks (`no-step-index/README.md`); there are no step-indices.

A proposition *fits* at a rank `r` when it observes only the part of the world below `r`
(`Fits r P`).  `HasRank P r` gives a rank at which `P` fits, found by instance search: for the
connectives and modalities, for binders whose body has a rank that does not depend on the bound
variable, for ghost ownership (rank zero), for invariants, and for the definitions that have an
instance of their own (search does not unfold a `def`).  `IPropAt GF r` is the type of the
propositions that fit at `r`, `{P : IProp GF // Fits r P}`: a ranked statement quantifies over
these, not over `IProp GF`.

An invariant `inv N P` holds a proposition of some rank `r` (`[HasRank P r]`), and its handle is
one rank above, at `Rank.succ r` (`HasRank.inv`), so that no invariant can hold itself.  Opening
it gives its body (`inv_acc`), and allocating and opening it need the rank `r` in the domain
(`BaseLogic/Invariants.lean` exports the library's rules, stated at an invariant state `G`, here
`InvDomain.invGS`, whose `InDomain G r` comes from `InDomain GF r` below):

```lean
theorem inv_acc {E : CoPset} {N : Namespace} {P : IProp I B U} [HasRank P r] [InDomain G r]
    (hsub : ↑N ⊆ E) : ⊢ inv N P ={E, E \ ↑N}=∗ P ∗ (P ={E \ ↑N, E}=∗ True)
```

The invariant state of a world is two classes (`BaseLogic/FUpd.lean`).  `InvGS GF` is the
interpretation of the application labels, which propositions may depend on.  `InvDomain GF` is
*the invariant domain*: the names of the invariants that world satisfaction holds, and so that a
fancy update may open; only updates and judgments take it.  `InvDomain.full` holds every name,
`InvDomain.cut b` the names of the ranks below `b`.  `FullDomain GF` says that every name is in
the domain, as for a closed program, and `InDomain GF r` that the names of rank `r` are; the
first gives the second (`FullDomain.inDomain`), and a rank below `b` is in the cut at `b`
(`InDomain.cut_of_lt`).  An update over a cut lifts to every domain that contains the cut
(`fupd_lift_cut`, and `fupd_lift_cut_bracket` for an update that opens to the empty mask, runs
a middle part and closes again).

So a statement takes `[InvGS GF]` where its propositions contain records or temporal formulas
(`docs/adequacy.md`), and nothing for forest predicates, points-to and `inv`; `[InvDomain GF]`
in addition where it states an update, `lWP` or a triple; and `[FullDomain GF]`, or
`[InDomain GF r]` for the ranks it needs, where it opens or allocates an invariant.  A
proposition is the same inside a cut and outside it (`LantanaTest/CutPredicates.lean`).
Adequacy's premise binds a domain with `[FullDomain GF]` (`docs/adequacy.md`, §5.1).

The program logic's own propositions have small ranks: the state interpretation has rank zero,
since it holds no invariant (`StateInterpRank`), hence so has the history interpretation
(`historyInterp_hasRank`), and so has the postcondition of forked threads (`ForkPostRank`).  The
judgment over a cut asks for both classes (§2.3); the temporal formulas and the guarantees ask
for the first (`docs/adequacy.md`).

### 2.3 Specifications stored in invariants: the judgment over a cut

A specification stored in an invariant, such as a task that one thread leaves for another, must
have a rank.  The plain `lWP` has none: its updates run over world satisfaction at the whole
domain, where they may open any invariant, and its temporal layer holds the registry, which
holds formulas of every rank.  The judgment over a cut has one (`ProgramLogic/Cut.lean`):

```lean
def lwpCut [InvGS GF] [ModelGS Idx GF] [LantanaGS Expr State Event Val GF] (b : GF.I)
    (s : Stuckness) (i : ThreadId) (E : CoPset) (e : Expr) (Φ : Val → IProp GF) : IProp GF :=
  letI : InvDomain GF := InvDomain.cut b
  letI := TemporalInterp.empty (Expr := Expr) (State := State) (Event := Event) (GF := GF)
  lWP e @ s; i; E {{ Φ }}
```

It is the plain `lWP` over the domain cut at `b`, which opens only invariants of ranks below
`b`, with the temporal layer that holds nothing (`TemporalInterp.empty`), so that it registers no
temporal formula.  It takes no domain: it is the same proposition whatever the domain around
it.  Where the state interpretation and the postcondition of forked threads have rank zero, it
fits at every rank `t ≥ b` at which its postcondition fits (`fits_lwpCut`), and instance search
finds its rank, the maximum of `b` and the rank of the postcondition (`lwpCut_hasRank`).  A
specification `□ (P -∗ lwpCut b s i E e Φ)` thus has the largest of `b` and the ranks of `P`
and `Φ`, and an invariant holding it is one rank above (`LantanaTest/LwpCut.lean`,
`spec_hasRank`).

`lwpCut_eq` and `lwpCut_unfold` unfold it, and `lwpCut_wand` and `lwpCut_mono` weaken its
postcondition.  The tactic `lwp_cut` enters the cut in a proof: it unfolds every judgment over
the same cut to `lWP` and makes `InvDomain.cut b` and `TemporalInterp.empty` the local
instances, so that the rules and tactics of `lWP` apply.  A specification stated at any domain
and any temporal layer, with `InDomain GF r` for the ranks it opens, is used inside the cut at
`b` for those `r < b` (`InDomain.cut_of_lt`).  `Flag.set_spec` is stated so, with ranks zero and
one, and `LantanaTest/LwpCut.lean` turns it into a task over a cut, stores the task in an
invariant, takes it out and runs it (`setTask`, `set_task`, `set_task_run`, `init_set_task`).

A judgment over the cut runs over every domain that contains the cut, at every temporal layer
(`ProgramLogic/CutLift.lean`):

```lean
theorem lwp_lift_cut (hb : NSet.Subset (NoStepIndex.cut b) D.dom) {s : Stuckness}
    {i : ThreadId} {E : CoPset} {e : Expr} {Φ : Val → IProp GF} :
    lwpCut b s i E e Φ ⊢ lWP e @ s; i; E {{ Φ }}
```

Each step is lifted as one bracket of masks (`fupd_lift_cut_bracket`, `lwp_step_lift_cut_layer`),
and so is the model update of a value (`mupd_lift_cut_layer`); the model updates over a cut have
ranks and lift as the fancy update does (`BaseLogic/Model/Cut.lean`).  The general lift,
`lwp_lift_cut_layer`, takes a judgment over the cut at a temporal layer `Tc` to the domain's
layer when that layer opens by a basic update to `Tc` and a frame and closes back from them;
`lwp_lift_cut` is its instance with the empty layer and the whole layer as the frame.
`lwp_lift_cut_full` is the lift under `[FullDomain GF]`, `lwp_lift_cut_wand` runs the judgment
with the postcondition of its receiver at any coinduction hypotheses, and `lwpCut_lift_cut`
moves it to a larger cut.  `LantanaTest/LwpCutLift.lean` takes a judgment stored beside an
exclusive token out once, and runs a persistent one twice.

**A stored task that registers.**  A task that registers temporal formulas is a judgment over
a cut with the registry over the cut as its temporal layer (`Trace/CutReg.lean`):

```lean
def lwpCutReg [InvGS GF] [ModelGS Idx GF] [LantanaGS Expr State Event Val GF] (b : GF.I)
    (s : Stuckness) (i : ThreadId) (E : CoPset) (e : Expr) (Φ : Val → IProp GF) : IProp GF :=
  letI : InvDomain GF := InvDomain.cut b
  letI := regTemporalInterpCut (Expr := Expr) (State := State) (Event := Event) (GF := GF) b
  lWP e @ s; i; E {{ Φ }}
```

The registry over the cut, `regStateCut b` (`Trace/RegistryCut.lean`), holds the registry's
list with the interpretations of its entries of rank below `b`, and half of a base: a position
of the list after which every entry has a rank below `b`.  So it has rank `b`
(`regStateCut_hasRank`), and it registers the entries below `b`.  Before a step of a lifted
judgment the full layer moves the base to the end of the list and hands out the registry over
the cut (`regStateFull_open`), keeping the other half of the base and the interpretations of the
existing entries as the frame (`regCutFrame`); after the step the two halves of the base agree,
every new entry is below `b`, and the full layer is restored (`regStateFull_close`).  Instance
search finds the rank of `lwpCutReg`, the maximum of `b` and the rank of the postcondition
(`lwpCutReg_hasRank`), as for `lwpCut`.

The class `TemporalRegister` (`Trace/TemporalFormula.lean`) says that a temporal layer registers
the entries of every rank in the domain: the full layer does at every domain
(`regTemporalInterp_register`), the registry over a cut at its cut
(`regTemporalInterpCut_register`).  A specification stated at any temporal layer with
`[TemporalRegister …]` and `InDomain GF r` for its ranks is so used inside the cut; the tactic
`lwp_cut_reg` enters `lwpCutReg` with these instances.  `FlagStable.set_spec` is stated so, and
`LantanaTest/LwpCutReg.lean` stores it as a task (`setTask`, `set_task`), runs it at the full
domain (`set_task_run`) and uses the guarantee of the invariant it registered there
(`guar_set_flag`).

```lean
theorem lwp_lift_cut_reg (hb : NSet.Subset (NoStepIndex.cut b) D.dom) {Φ : Val → IProp GF} :
    lwpCutReg b s i E e Φ ⊢ lWP e @ s; i; E {{ Φ }}

theorem lwpCut_lwpCutReg {c : GF.I} (hcb : c ≤ b) {Φ : Val → IProp GF} :
    lwpCut c s i E e Φ ⊢ lwpCutReg b s i E e Φ
```

`lwp_lift_cut_reg` is the instance of `lwp_lift_cut_layer` that opens the full layer as above,
so it runs the task at the full temporal layer; `lwp_lift_cut_reg_wand` and
`lwp_lift_cut_reg_full` are its forms as for `lwpCut`.  This is the limit of the registering
judgment: its own layer is the registry over a cut, not the full layer, so it cannot lift a
judgment that registers, only one that registers nothing (`lwpCut_lwpCutReg`, from
`lwp_lift_cut` at the registry over the cut).

**Storing a fact in place of a judgment.**  A judgment over a cut cannot open the invariant
that stores it, so a task that puts its successor into the queue it is taken from cannot be
stored this way.  The task queue stores no judgment (`HeapLang/Examples/Task.lean`,
`TaskQueue.lean`): it stores the task's resource and the pure fact that the task is in a class
of tasks, which fits at every rank.  The class is the greatest fixed point of a contract: the
resource fits at the queue's rank `r`, and the task's triple, a plain `lWP` triple at the
ambient domain and temporal layer, is valid from the permission to put tasks of the class.  The
handoff's tasks are judgments over a cut (`Handoff.taskAt rt`, an `lwpCutReg rt`); the task
queue's are of the class `queueTasks r ql ℓ`, closed tasks by `Task.taskClass_of_closed` and a
reentrant family by `Task.taskClass_coind` (`TaskQueueClient.decrReentrant_mem`).

## 3. The lifting lemmas

The lifting lemmas turn the steps of the language into rules of `lWP`, after Iris-Lean's
`Lifting` and `EctxLifting`, and each step carries the obligation interface.  Each concludes
`lWP⟨r, g⟩` and asks for the weakest preconditions of the thread and of the forked threads after
the step at `⟨g, g⟩`, so that a loop's coinduction hypothesis is usable there (§2).  A step of
thread `i` takes its bill `thCarriers i G` with one unit of fuel of each obligation of the bill,
`Obl.fuels G 1`, and the layers `Wit.layers R` of a set `R` of witnesses.  It gives back the bill,
a credit to each witness (`Wit.creds R`), and to each forked thread `j` its running handle
`thActive j`, no children `thKids j ∅` and an empty bill `thCarriers j ∅`.

A step also answers for the declared fairness assumptions.  `lwp_lift_step_gen` and
`lwp_lift_step_gen_si` take the counts `Fair.counts c` of some assumptions and fairness
witnesses `Rf`; for each step, after its update, the prover shows that every assumption the step
grants has its count in `c`, and gets back the counts, the granted ones incremented, with the
outcome of each witness.  The other lemmas with a premise per step ask there that the step grant
nothing (`Fairness.Assumptions.Ungranted`), and the pure ones take `NeverGranted` up front
(`docs/fairness.md`, §4).

Under a declaration of actions owned by threads, the lemmas of `OwnedActions.lean` take the
thread's counts and ask no fact about the grants of a step (`docs/fairness.md`, §4); each has
the name of its general form with the suffix `_owned`.  The one a thread of a machine applies
at every step is `lwp_lift_step_or_crashed_fupd_owned`: the step keeps the crash statuses, the
thread learns at the step whether it is crashed, pays its bill or steps for free, and the
update after the step has the shape of Iris-Lean's (`lwp_lift_step_or_crashed_fupd` with
general counts).

The lemmas come at two levels.  `lwp_lift_step_gen`, `lwp_lift_step_or_crashed`,
`lwp_lift_step` and `lwp_lift_step_crashed` see the history and the position,
`historyTInterp h n σ₁ tp`, and take a model update before and after the step.  The others see
only the state interpretation: they give it at the state and any events so far,
`stateInterp σ₁ es tp`, and ask it back with the events `es'` of the step appended,
`stateInterp σ₂ (es ++ es') tp'`.  They take no model update around the step, except the forms
with the suffix `_mupd` (below), which take one in front of it.  The lemmas of a step
whose names have no `_gen`, other than the stuck and the pure forms, take the hypothesis
`KeepsCrashed i e₁`: every step of `i` from `e₁`, in any context and any pool, keeps the
statuses.  It holds in a language that never crashes (`KeepsCrashed.of_never`;
`HeapLang.keepsCrashed`).

Which lemma to use:

- A step of a running thread that keeps the statuses: `lwp_lift_step_si`, or `lwp_lift_step`
  for a proof that needs the history or a model update around the step; `lwp_lift_atomic_step`
  for a step to a value.
- A step of a thread crashed in the current configuration: `lwp_lift_step_crashed`.  The thread
  takes its bill, pays nothing and gets the bill back empty.
- A step of a thread that learns only at the step whether it is crashed, because another thread
  may crash it: `lwp_lift_step_or_crashed`.  Having seen the configuration, the thread pays its
  bill or steps for free.
- A step that crashes or recovers threads: `lwp_lift_step_gen_si`, or `lwp_lift_step_gen`.
  After the step, the thread hands in the nodes (`Th.nodes`) of the threads the step crashes and
  receives those of the threads it recovers.  In `lwp_lift_step_gen_si` this happens in a model
  update at the empty mask inside the physical round, run against the history of the new
  configuration, where a thread can discharge obligations whose formulas hold only after the
  step, with their invariants opened before it (`docs/activity.md`, §3).
- A step whose bill depends on its result, or a state interpretation that holds the bill:
  `lwp_lift_step_gen_si_late`.  The bill, its fuel, the witnesses and the counts are chosen per
  step, after the step and its update, and the state interpretation is asked back once they
  and the forked threads' pieces have come back, before the model update inside the physical
  round.  So a state interpretation may hold a ledger with every thread's bill and counts: the
  caller takes the stepping thread's entry out and puts it back, with the entries of the forked
  threads.  The weakest preconditions of the thread and of the forked threads then come under
  a model update that restores the mask, `|={∅,E}=>m`.  So an invariant that was opened before
  the step can stay open across a model update after it: a proof allocates a temporal formula
  from what the step produced (`alwaysIGuar_alloc`), stores its record in that invariant and
  closes it (`mupd_fupd_acc_gen`).  The form with a fancy update and then a model update at
  `E` follows by `mupd_fupd_left`.  `lwp_lift_step_gen_si` is a corollary.
- A proof written for Iris-Lean's `wp_lift_step`: `lwp_lift_step_gen_fupd`,
  `lwp_lift_step_or_crashed_fupd` for a step that keeps the statuses, and `lwp_lift_step_fupd`
  for a step that keeps the statuses and grants nothing.  After the bill has come back, they ask
  a fancy update from the empty mask back to `E` that returns the state interpretation and the
  weakest preconditions (in `lwp_lift_step_gen_fupd`, also the nodes of the threads the step
  crashes, against those of the threads it recovers).  The bill is presented per step, after
  the step's update: the progress round of that step uses it.
- A step with a model update in front of it, at the same opening of the state interpretation,
  such as the allocation of a fairness witness that the step then pays from: the forms with the
  suffix `_mupd`, whose callbacks take the step's position `n` and have a base model update
  `|=[n]=>m` after the opening.  The form without the suffix follows, with the update introduced.
  - `lwp_lift_step_gen_si_late_mupd`, for `lwp_lift_step_gen_si_late`.
  - `lwp_lift_step_gen_fupd_mupd`, for `lwp_lift_step_gen_fupd`.
  - `lwp_lift_step_or_crashed_fupd_mupd`, for `lwp_lift_step_or_crashed_fupd`.
  - `lwp_lift_step_or_crashed_fupd_owned_mupd`, for `lwp_lift_step_or_crashed_fupd_owned`.
- Between steps, a proof that needs what the state interpretation holds, such as its bill in
  a ledger: `lwp_stateInterp_mupd`.  In front of the `lWP` of an expression that is not a
  value, it hands the state interpretation at the current state, events and pool, with the fact
  that the thread runs the expression in that pool, to a base model update `|=[n]=>m` between
  two fancy updates, and takes it back at the same state, events and pool.  The forest
  operations have base forms to run there, named `…_mupdBase` (`Obl.new_mupdBase`,
  `Th.carriers_resync_mupdBase`, …; `ProgramLogic/OblForest.lean`).  `mupd_of_stateInterp` is
  the same for a model update alone, without the thread's fact.  An operation that reads the
  history or the temporal registry, such as the discharge of an until, does not run there: it
  runs in a model update in front of the `lWP`.
- A stuck thread, for `MaybeStuck`: `lwp_lift_stuck`, `lwp_lift_pure_stuck`.
- Pure steps: `lwp_lift_pure_step_no_fork`, `lwp_lift_pure_det_step_no_fork`, `lwp_pure_step`,
  `lwp_pure_step_simple` (below).

For a language with evaluation contexts, `EctxLifting.lean` states these lemmas with base steps
and base reducibility (`lwp_lift_base_step`, `lwp_lift_atomic_base_step`,
`lwp_lift_atomic_base_step_no_fork`, `lwp_lift_pure_det_base_step_no_fork`, the stuck forms),
and `lwp_bind_fill` binds at an evaluation context.  Every evaluation context is a context of an
`EctxLanguage` (`EctxLanguage.instContextFill`), so these lemmas quantify over `K` without the
hypothesis `Language.Context (fill K)`.

A pure step changes the expression of the thread, which the state interpretation may know:
HeapLang's holds the pool, and the thread holds a token of its own expression.  The class
`PureExecSI ς i` says that a pure step of thread `i` updates the token `ς i e` and the state
interpretation together.  The pure lemmas take the safety condition `Stuckness.PureSafe`:
reducible for `NotStuck`, not a value for `MaybeStuck`.
`lwp_lift_pure_step_no_fork` and `lwp_lift_pure_det_step_no_fork` take one step, `lwp_pure_step`
takes `n` steps paid one by one, and `lwp_pure_step_simple` pays for `n > 0` steps at once with
`n` units of fuel of each obligation of the bill, and gives back `n` credits to each witness:
the paper's STEP-PURE and STEP-PURE-WIT in one rule.  Its proof splits the fuel one unit per
step (`Obl.fuels_succ`) and adds up the credits (`Wit.creds_succ`).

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

The ghost state `HeapGS` is the temporal layer and `HeapStateGS`: the heap, Iris-Lean's `genHeap`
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
witnesses' credits): the paper's STEP rules.  The laws are Texan triples at any coinduction
hypotheses, `l⟨r, g⟩{{{ P }}} e @ s; i; E l{{{ x, RET v; Q }}}`, that is
`∀ Φ, P -∗ (∀ x, Q -∗ Φ v) -∗ lWP⟨r, g⟩ e @ s; i; E {{ Φ }}`, under `□` inside `iprop`
(`ProgramLogic/Notation.lean`); the plain triple `l{{{ P }}} e … l{{{ … }}}` is the same at no
hypotheses.  `stepPre_nil` and `stepPre_wit` (in `ProofMode.lean`) build `stepPre` for no
witness or one, and `Wit.creds_singleton` reads back the credit of one witness.

`lwp_heap_step_of_ungranted` is the common part of the laws of a step that forks no thread,
ends in a value and grants nothing, which supply only the effect on the heap.  The laws are
stated under the fair choices that a program of HeapLang declares, `FairChoices`, whose grants
are `chooseNat` steps (`docs/fairness.md`, §1).  There the base step of another redex grants
nothing: `lwp_heap_step`, for a redex other than `chooseNat`, gives `lwp_alloc`, `lwp_free`,
`lwp_load`, `lwp_store`, `lwp_xchg`, `lwp_cmpXchg_fail`, `lwp_cmpXchg_suc` and `lwp_faa`.
`lwp_chooseNat` is for a thread with no fair choice; `lwp_chooseNat_fair`,
`lwp_chooseNat_count` and `lwp_chooseNat_gen` take the counts of the thread's fair choices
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

The tactics of `HeapLang/ProofMode.lean` take HeapLang's pure steps and binds in the proof mode.
They rest on three lemmas: `tac_lwp_pure` takes the `n` pure steps of the redex of `e`, paid with
`n` of the `n + m` units of fuel of the bill; `tac_lwp_step` takes one pure step that observes
no witness; `tac_lwp_bind` focuses on a subexpression and moves its context into the token.

The redex is found by instance search.  `PureExecCtx φ n e e'` says that `e` reaches `e'` by `n`
pure steps of its redex, under `φ`.  Its instances go down the context items of `e` in HeapLang's
right-to-left evaluation order (into a left operand only once the right one is a value), and the
redex itself comes from the `PureExec` instances of `Instances.lean` (`PureExecCtx.ofPureExec`).
`InCtx e' e K` finds the
context `K` with `e = fill K e'` in the same way, for `tac_lwp_bind`.  The result of `PureExec`
is an output of the search, so the generic `instPureExecUnOp` and `instPureExecBinOp`, which
leave the result `v'` to their pure condition `op.eval v = some v'`, cannot serve; instances for
`~#b`, and for `+`, `-`, `≤` and `<` on integers, give the result directly.

The tactics that take the hypotheses by name:

- `lwp_pure H` applies `tac_lwp_pure` with the token `H`, proves `0 < n`,
  tries the pure condition with `trivial` and `decide`, and leaves the premise of `tac_lwp_pure`,
  `∃ G m R, (thCarriers i G ∗ Obl.fuels G (n + m) ∗ Wit.layers R) ∗ (thCarriers i G -∗
  Obl.fuels G m -∗ Wit.creds R -∗ threadExpr i C e' -∗ |={E}=>m lWP⟨g, g⟩ e' …)` for a goal
  `lWP⟨r, g⟩ e …`.
- `lwp_step H HG HF` applies `tac_lwp_step` with the token, the bill and its fuel, and
  introduces them again under their names; the goal is then at `⟨g, g⟩`.
- `lwp_bind e' H` applies `tac_lwp_bind`.
- `lwp_expr_simp` computes the substitutions, the contexts and the
  negations of the goal, as needed after `lwp_pure` of a `rec` application or of `~#b`, or after
  `lwp_bind`.  It then writes the values back as `Exp.ofVal v` (`val_to_ofVal`), the form that
  the instances of `PureExecCtx`, `InCtx` and `Atomic` expect, so that the step tactics and the
  opening of invariants around atomic expressions apply afterwards.
- `lwp_expr_eval` also computes the comparisons `v₁ == v₂` of closed values (`reduceValBEq`, for
  the result of `instPureExecEqOp`), `decide` of decided propositions (the results of `≤` and
  `<`) and the arithmetic of integer literals.

`lwp_step`, `lwp_pure` and `lwp_bind e'` without names find their hypotheses in the context of
the goal `lWP⟨r, g⟩ e @ s; i; E {{ Φ }}` by their shape: the token is the spatial hypothesis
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

`lwp_pures` repeats `lwp_step` until the expression is a value, has no one-step pure redex, or
has one whose pure condition `trivial` and `decide` do not prove; it computes the expression with
`lwp_expr_eval` between steps.  It fails if it takes no step, and a missing hypothesis or a lack
of fuel is an error.  The `lWP` of a value is left to the caller (`lwp_value'`).

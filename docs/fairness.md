# Fairness assumptions and fairness witnesses

A thread sometimes waits for something that only its environment can grant: a coin that comes
up heads, a retried operation that succeeds.  Without an assumption the environment may refuse
for ever, and no proof of the thread can conclude.  A language instance therefore *declares*
fairness assumptions; adequacy assumes them of the run; and a thread consumes an assumption
through a *fairness witness*, as it consumes another thread's obligation through an obligation
witness: a hidden bound, a credit at each refusal, and an induction on the bound that refills
the fuel of the thread's own obligations.  This part of Lantana-Lean has no counterpart in the
paper or in the Rocq development.

The declared notion is `Lantana/Temporal/Fairness/FairnessAssumption.lean` (`docs/temporal.md`,
§3.3).  The declaration of a language is `Lantana/ProgramLogic/Fairness.lean`, with a
declaration of actions owned by threads in `Lantana/ProgramLogic/OwnedActions.lean`, and
HeapLang's declaration is `Lantana/HeapLang/Fairness.lean` (§1).  The model of fairness
witnesses is `Lantana/Model/Obligations/FairWitness.lean` (pure) and
`Lantana/Model/Ghost/OFair.lean` (ghost state) (§3).  The interface `Fair.*` is a set of
irreducible definitions in `Lantana/ProgramLogic/Obligations/Defs.lean`; its laws, its allocation
and the step rules are in `Forest.lean` of the same directory, the fuels, witnesses, outcomes and
counts of a part in `Witness.lean`, and the allocation at a count in `ForestRules.lean` (§2, §4).
`Lantana/HeapLang/Examples/Coin.lean` is a thread that waits for a fair coin, end to end (§6).

## 1. Declared assumptions

A fairness assumption is an attempt–grant pair on the steps of configurations
(`FairnessAssumption`): it holds of a run when infinitely many attempts force infinitely many
granted ones.  It holds exactly when it has a *counter*, a function of positions that is zero
at a granted attempt, one more at a refused attempt than at the next position, and unchanged
where there is no attempt; so at every step the counter makes a `CounterMove`: `reset`, `drop`
or `stay`.

A language instance declares a family of assumptions, indexed by a type `Idx`:

```lean
class Fairness.Assumptions (Idx : Type) (Expr State : Type) where
  /-- The assumption of an index. -/
  get : Idx → Fairness.FairnessAssumption (Cfg Expr State)
  /-- A stutter is not a granted attempt. -/
  stutter_ungranted : ∀ (f : Idx) (c : Cfg Expr State),
    ¬ ((get f).attempt c c ∧ (get f).grant c c)
```

`Fairness.Assumptions.hold` says that every declared assumption holds, `exists_counters` gives
their counters, and `move c c' : Idx → CounterMove` is the move of every assumption at the step
from `c` to `c'`.  A language that assumes nothing declares the family at `Idx := Empty`, at
which everything below is trivial (`hold_empty`, `NeverGranted.of_empty`): a program that waits
for nothing owes nothing about fairness.

The index type is a parameter of the cells of the model, `ModelR Idx`, which a base holds when
`ModelIn Idx B` (an `outParam`, so statements do not mention it), since the model records which
assumption a witness is for.

The law `stutter_ungranted` and the side condition of §4 come from one requirement, the limit
of this design (§7): a granted attempt is a step that some thread's proof takes.

A HeapLang program declares its assumptions as data, its *fair choices*:

```lean
structure FairChoice where
  thread : ThreadId
  granted : Nat → Prop

class FairChoices (Idx : Type) where
  choice : Idx → FairChoice
```

The attempts of a fair choice are the `chooseNat` steps of `thread`, granted when the result
satisfies `granted`.  Its action `FairChoice.action` is enabled where the thread is at a
`chooseNat` and granted when that step returns a granted result, and the declared assumptions
are derived by the strong recipe, `get f := (choice f).action.strong`
(`FairChoices.toAssumptions`): they hold exactly when every choice is strongly fair
(`FairChoices.hold_iff_strongFair`).  A stutter is not a granted attempt since `chooseNat` is
not a number.  `FairChoices Empty` declares no choice: it is HeapLang's declaration at `Empty`.

The declaration is data, and not an arbitrary family of assumptions, because of the rules of
the other steps.  `glwp_load`, `glwp_store`, the pure steps and `glwp_fork` must each show that
their step is a granted attempt of nothing (§4), and they are proved once, for every
declaration.  An assumption is a relation on two configurations: it has no thread and no redex
to refer to, and it could say that a load by thread `3` that reads `0` is a granted attempt.
A fair choice names the thread and the redex, so the library knows which steps can grant it.
What is given up: a grant that depends on the state, and a grant that is a step of several
threads.

Actions owned by threads.  A machine's assumptions are of another kind: each is an action
that one thread grants by its own step, such as a hart whose load reads a store or a device
that takes an arm.  Such a language declares its actions as data, each with its owner
(`Lantana/ProgramLogic/OwnedActions.lean`):

```lean
class Fairness.OwnedActions (Idx : Type) (Expr State : outParam Type) {Event Val : outParam Type}
    [Language Expr State Event Val] [Crash Expr State Event Val] where
  /-- The thread that owns the action of an index. -/
  owner : Idx → ThreadId
  /-- The action of an index. -/
  action : Idx → Fairness.Action (Cfg Expr State)
  /-- Every grant is a step of the owner. -/
  ownGrant : ∀ f, (action f).OwnGrant (owner f)
  /-- A grant from a configuration where the action is enabled changes the owner's entry. -/
  grant_changes : ∀ f (c c' : Cfg Expr State), (action f).enabled c → (action f).grant c c' →
    c.1[owner f]? ≠ c'.1[owner f]?
```

The declared assumptions are the owners' views, `get f := (action f).own (owner f)`
(`docs/temporal.md`, §3.4).  The two laws are what a machine can prove of its actions: every
grant is a step of the owner, and a grant from a configuration where the action is enabled
changes the owner's entry of the pool.  They give the stutter law, and that the assumptions
hold where every action is strongly fair (`hold_of_strongFair`; the converse,
`hold_iff_strongFair`, needs the owners to step infinitely often and the enabling conditions to
persist).  Another thread's step leaves the owner's entry in place, so:

```lean
theorem grantsOnly_move (tp : ThreadPool Expr) (σ₁ σ₂ : State) (j : ThreadId) (e₂ : Expr)
    (efs : List Expr) :
    GrantsOnly (fun f : Idx => owner f = j ∧ (action f).enabled (tp, σ₁))
      (Fairness.Assumptions.move (tp, σ₁) (tp.set j e₂ ++ efs, σ₂))
```

A step of thread `j` grants only assumptions that `j` owns and that are enabled before the
step.  This is the fact every step owes (§4), proved once for every step of every thread.

## 2. Counting the grants

An obligation is discharged once.  An assumption is granted again and again, so a fact about
"the grant" must say which one.  The logic counts the grants of each assumption:

    Fair.count f e                    -- exclusive: f has been granted exactly e times
    Fair.counts (c : FunMap Idx Nat)  -- the counts of a family: Fair.count f e for each c f = some e
    Fair.granted f e                  -- persistent: f has been granted at least e times
    Fair.wit k f e                    -- persistent: k is a witness of f, allocated after e grants
    Fair.cred k a                     -- credits of the witness k
    Fair.fuels k α F                  -- the induction package of k

A user holds single counts.  The bundle `Fair.counts c` is for the places that handle many
counts at once: the initial counts (`Fair.counts fun _ => some 0`), a step that may grant several
assumptions, and splitting.  It is a partial map in Iris-Lean's vocabulary: `FunMap Idx Nat` is
`Idx → Option Nat` under a name whose last argument is the type of values, so that Iris-Lean's
`insert` and `delete` elaborate on it (`Lantana/Prelude/FunMap.lean`).  For `c f = some e`,
`Fair.counts_delete` gives `Fair.counts c ⊣⊢ Fair.count f e ∗ Fair.counts (delete c f)`;
`Fair.counts_insert` puts a count into a bundle that does not have it, and `Fair.counts_singleton`
reads `Fair.count f e` as the bundle `insert ∅ f e`.  These three take `[DecidableEq Idx]`, the
instance of the partial map.

A lower bound needs no bundle: it is persistent, so `Fair.granted f e` is read off a count or
a bundle that one keeps (`count_granted`, `counts_granted`).  A count is exclusive, so the
three operations above take and return many counts in one update.

`Fair.countsOn S c` is the bundle of the assumptions in a part `S`, at the counts `c`.  It
splits along a partition (`Fair.countsOn_union`), which is how the initial bundle is divided
among threads: `Fair.countsOn_le_owner` splits the counts of the threads from `n` on into those
of thread `n` and those from `n + 1` on, so a thread that keeps the counts of threads not yet
forked hands each new thread its share.  `Fair.countsOn_take` and `Fair.countsOn_insert` take
one count out for a wait and put it back, and `Fair.countsOn_granted` reads a lower bound.  A
part may be infinite: a thread may own an assumption for every natural number.

A thread that holds the counts of a part exactly need not take one out to wait.  It allocates a
witness at the count the part has (`Fair.wit_alloc_of_countsOn`), and a refused attempt gives
that witness a credit while the part stays whole (`Fair.countsOn_outcome_drop`).  The counts of
the empty part come from nothing (`Fair.countsOn_false`), for a thread that owns no enabled
assumption.  ToyMach's threads wait this way (`docs/toymach.md`, §5).

Nobody maintains the bundle.  `Idx` is the set of declared assumptions, fixed by the language,
and `Fair.counts fun _ => some 0` is their counts, received once at the start like the pieces
of the initial threads; the user takes out the counts its program needs and may drop the rest.
The initial counts cannot be left out and created on demand: a step that grants `f` hands in
the count of `f`, so that count exists from the start and belongs to somebody, and creating it
later would need an exclusive resource for "not created yet", which is the bundle again.

The bundle is indexed by a function, in the model and in the interface, and not by a finite
map.  In the model the counts are one ghost cell, a function from `Idx` to the monotone
counter, updated pointwise, with no requirement on `Idx`.  A finite map would need an order on
`Idx` in every declaration and every statement about counts, could not hold the initial counts
of an infinite family (a coin for every thread, an assumption for every address), and would
not shorten a proof that uses the rules for one count.

The time between two grants of `f` is a *round*.  In a round the counter of `f` only drops, so
it bounds the refusals that remain; a witness allocated in the round has a hidden natural bound
above the counter and credits above the bound.  A round plays the part of an obligation:

| obligation | fairness |
|---|---|
| obligation `k` | round `e` of the assumption `f` |
| `Obl.assigned k q`, the right to discharge | `Fair.count f e`, held by whoever takes the granting steps |
| `Obl.discharged k` | `Fair.granted f (e + 1)` |
| `Wit.cred k 1 ∨ Obl.discharged k` at a step | `Fair.cred k 1 ∨ Fair.granted f (e + 1)` at a refused attempt |
| `untilI s N k q p p'` | an invariant of the user around `Fair.count f e` |
| the owner pays fuel | the fairness hypothesis pays, in adequacy |

The laws: `Fair.count f e ⊢ Fair.granted f e` and
`Fair.count f e ∗ Fair.granted f e' ⊢ ⌜e' ≤ e⌝`, hence
`Fair.count f e ∗ Fair.granted f e' ⊢ False` for `e < e'` (`count_granted_false`); the same for
a bundle at `c f = some e` (`counts_granted`, `counts_granted_le`, `counts_granted_false`);
`Fair.counts` splits along families with disjoint domains (`counts_union`);
`Fair.wit k f e ⊢ Fair.granted f e`.

Allocation is a model update, for everybody:

```lean
theorem Fair.wit_alloc (E : NSet Name) (f : Idx) (e' : Nat) :
    Fair.granted f e' ⊢@{iProp B GF} mupd β d E E iprop(∃ k e, ⌜e' ≤ e⌝ ∗ Fair.wit k f e)
```

A thread that holds `Fair.count f e'` gets a witness at exactly `e'`
(`Fair.wit_alloc_of_count`, by `wit_count_le`; `Fair.wit_alloc_of_counts` for a bundle).
`Fair.wit k f e` is the persistent handle of the witness, as `Wit.layer` is of an obligation
witness.  Allocation returns the handle and not the package: the handle is what threads share,
it holds the bound, which stays hidden, and
`Fair.fuels_init : Fair.wit k f e ⊢ ∃ α, Fair.fuels k α ∅` makes the empty package from it, as
often as needed.  The package is the one of obligation witnesses (`docs/model.md`):
`Fair.fuels_add` deposits the fuel of an obligation (`Fair.fuels_add_map` a set of them), at any
layer since the bound is a natural number, and `Fair.fuels_decr` spends a credit for a strictly
smaller `α` and one copy of every deposited fuel; `Fair.fuels_ind` is the induction on `α`.

## 3. The model

A fairness witness (`FairWitness`) is `waiting b`, with a bound `b` above the counter of its
assumption, or `granted`.  The model interpretation carries the map `FW` of the witnesses with
their assumptions.  `FairWitnesses.Extends new FW₁ FW₂` adds waiting witnesses at fresh ids;
`FairWitnesses.Move mv FW₁ FW₂` moves every witness by the move of its assumption: the bound
drops at a `drop`, does not grow at a `stay`, and the witness becomes `granted` at a `reset`.
`FairInvLb δ FW`, every waiting witness is above the counter, is what adequacy keeps
(`FairInvLb.exists_extends`, `FairInvLb.exists_move`).

The ids of fairness witnesses are `FairWitId`s, with sets `FairWitIds` and maps `FairWitMap`
(`Lantana/Prelude/Ids.lean`).  They are not obligation ids, though both are natural numbers: the
sets and maps of ids of every kind are the generic `NatSet` and `NatMap`
(`Lantana/Prelude/NatMap.lean`), which carry the pointwise relations and the fresh key that the
model of obligations and the model of fairness witnesses share.  One map of the interface is keyed
by obligations: the `F` of `Fair.fuels k α F`, the fuel collected for each obligation.

The counts are ghost state only: a function from `Idx` to the monotone counter, half in the
invariant `ofair FW` and half with the user as `Fair.counts`.  In the invariant a waiting
witness is at the current count of its assumption and a granted one below it.  `ofair_extends`
allocates, and `ofair_move` takes the user's half for every assumption the step grants, adds
the grants of the step to those counts, pays a credit to every waiting witness at a `drop`, and
gives every witness that is or becomes granted the lower bound `Fair.granted f (e + 1)`.  The
counts are the cell `ModelIn.counts`; a witness records the count at its allocation in the map
`ModelIn.record`, with its bound, and its credits are those of `OWit` at a second copy of the
cells of the witnesses, `ModelIn.fairWit`.  Nothing above the model sees that.

The rounds (`docs/model.md`, §5): in a round of the model update the prover may name fresh
ids for new witnesses, and the environment chooses their bounds; the progress round
`mprog β d n tc crashed mv i P` is told the moves `mv` of the step and the environment chooses the
moved witnesses.

## 4. Steps

`lwp.step` passes the move of the actual step, `Fairness.Assumptions.move c c'`, to the
progress round, so the judgment depends on the declaration.  The step rule of the interface:

```lean
theorem step_progress (n tc : Nat) (crashed : ThreadId → Prop) (mv : Idx → CounterMove)
    (i : ThreadId) (D R : OblIds) (Rf : FairWitIds) (c : FunMap Idx Nat) (P : iProp B GF)
    (hc : GrantsOnly (fun f => (c f).isSome) mv) :
    thCarriers i D ⊢ Obl.fuels D 1 -∗ Wit.layers R -∗ Fair.counts c -∗ Fair.witnesses Rf -∗
      (thCarriers i D -∗ Wit.creds R -∗
        Fair.counts (fun f => (c f).map (· + (mv f).grants)) -∗ Fair.outcomes mv Rf -∗
        fupd β d ∅ ∅ P) -∗
      mprog β d n tc crashed mv i P
```

The thread hands in the counts of the assumptions its step may grant: `GrantsOnly S mv` says
that every assumption the moves `mv` grant is in `S`.  It names fairness witnesses with
`Fair.witnesses Rf` (`[∗set] k ∈ Rf, ∃ f e, Fair.wit k f e`) and gets their outcomes as
`Fair.outcomes mv Rf`, as it names obligation witnesses with `Wit.layers R` and gets
`Wit.creds R`.  The counts come back with the grants of the step added, `CounterMove.grants`
being one at a `reset` and none otherwise.  The outcome of a named witness is
`Fair.cred k 1 ∨ Fair.granted f (e + 1)` at a `drop`, `Fair.granted f (e + 1)` at a `reset`,
nothing at a `stay`.  A step that grants nothing,
`GrantsOnly (fun _ => False) mv`, hands in nothing (`step_progress_ungranted`).
`Fair.outcomes_delete` takes the outcome of one named witness out of the set
(`Fair.outcomes_singleton` for a set of one), and with the count held the outcome of a `drop` is
a credit (`Fair.count_outcome_drop`).  A single count handed in as the bundle `insert ∅ f e`
asks `GrantsOnly (· = f) mv` (`Fair.grantsOnly_singleton_iff`) and comes back as
`Fair.count f (e + (mv f).grants)` (`Fair.counts_singleton_grants`).

The premise speaks of `reset` alone because it is the one move at which a count changes:

| move of `f` at the step | count of `f` | waiting witnesses of `f` | the count is handed in |
|---|---|---|---|
| `reset`, a granted attempt | one more | granted | yes |
| `drop`, a refused attempt | unchanged | a credit each | no |
| `stay`, no attempt | unchanged | unchanged | no |

That a granted attempt hands in the count is what makes a held count exact.  A `drop` cannot
ask for it: any thread's step may be a refused attempt of an assumption whose count somebody
else holds.  `c` may hold more counts than the step grants; they come back unchanged.

The step rules come in four forms, by whether the step may grant and whether the thread is
crashed (a crashed thread pays no fuel and its bill comes back empty): `step_progress`,
`step_progress_ungranted`, `step_progress_crashed`, `step_progress_crashed_ungranted`.  The
rounds absorb a masked update at the empty mask in front of them (`fupd_mprog`, `fupd_mphys`, in
`Lantana/Model/Update.lean`), the shape in which a proof that has opened invariants meets them;
the physical round is played by `step_physical`, or by `step_fork` for a step that keeps the crash
map (both in `Lantana/ProgramLogic/Obligations/Forest.lean`).

Hence the duty of every proof of a step: say that the step grants nothing, or hand in the
counts.

- The lifting lemmas named `_nodes` or `_or_crashed` (`glwp_lift_step_nodes`,
  `glwp_lift_step_nodes_si`, `glwp_lift_step_or_crashed`, …) take the counts and the witnesses, and
  for each step the fact `GrantsOnly (fun f => (c f).isSome)` of its moves.
- The other lifting lemmas with a premise per step ask, per step,
  `Fairness.Assumptions.Ungranted c c'`, which is `GrantsOnly (fun _ => False)` of the moves
  of the step: the step is a granted attempt of no assumption.  It is asked inside, where the
  step is known, and not as a hypothesis on the redex: a base-step lemma knows only there that
  its step is a base step.
- The lemmas for pure steps take `NeverGranted i e₁` (no step of the redex is a granted
  attempt), the twin of `KeepsCrashed`.

Under a declaration of owned actions (§1) the fact is not owed at all.  The lemmas with the suffix
`_owned` (`glwp_lift_step_nodes_si_owned`, `glwp_lift_step_or_crashed_si_owned`, …) take the counts
`Fair.countsOn S c` of a part `S` that contains every assumption the thread owns that is
enabled at the configuration, prove `GrantsOnly` by `grantsOnly_move`, and return the counts
with the grants of the step added.  A thread that keeps one count out of its bundle for a wait
can still step through them wherever that action is not enabled.

In HeapLang a base step of a redex other than `chooseNat` grants nothing
(`move_ne_reset_of_baseStep`), nor does a pure step (`neverGranted_of_purePrimStep`), so the
primitive laws keep their statements.  The moves of a `chooseNat` step of thread `i` that returns
`n` satisfy `FairChoices.MovesAt i n` (`FairChoices.movesAt_move`): a fair choice of `i` is
reset if `n` grants it and drops otherwise, and no fair choice of another thread is granted
(`MovesAt.grantsOnly`).  The rules of `chooseNat`:

- `glwp_chooseNat`, by a thread with no fair choice (`∀ f, (choice f).thread ≠ i`);
- `glwp_chooseNat_fair`, by the thread of the fair choice `f`, its only one, with `Fair.count f e`
  and a witness `Fair.wit k f e`: the result grants `f` and the count becomes `e + 1`, or it does
  not and the witness gets `Fair.cred k 1`;
- `glwp_chooseNat_count`, the same with the count alone;
- `glwp_chooseNat_counts`, by a thread with any number of fair choices, with their counts `c` and
  witnesses `Rf`: it gives back `∃ mv, ⌜FairChoices.MovesAt i n mv⌝` with the counts and the
  outcomes of the step rule.

The first three are derived from the last.  None has a parameter that the user must invent:
the moves of the step are a function of the thread and the result.  In a proof, the step tactic
`lwp_choose law $$ spats with %n pat` takes the step by one of the first three
(`docs/program-logic.md`, §5): it makes the precondition of the step from one unit of the fuel of
the thread's bill, frames the law's other premises as `spats` says, and names the number `n` and
what the law gives, as in `lwp_choose glwp_chooseNat_fair (k := k) hi hf $$ [$Hc $Hw] with %n
(⟨%hn, Hc⟩ | ⟨%hn, Hc, Hcr⟩)`.  A language without such a structure states its granting rules
from `glwp_lift_step_nodes_si`, which asks the fact about the moves per step, under the state
interpretation, so that it may rest on what the resources say about the state.  The proof of
`glwp_chooseNat_fair` is the pattern for one count and one witness (`Fair.counts_singleton`,
`Fair.counts_singleton_grants`, `Fair.witnesses_singleton`, `Fair.outcomes_singleton`,
`Fair.count_outcome_drop`).

## 5. Adequacy

The adequacy theorems (`plwp_adequacy_temporal`, `plwp_adequacy_safety` and their forms at a
theory and at a signature, `docs/adequacy.md`, §5.1) hold of the fair runs, `FairFrom Idx σ tp τ`,
on which, beside fair scheduling, the declared assumptions hold of the run's configurations
(`FairFrom.hold : Fairness.Assumptions.hold (τ.map EventCfg.cfg)`).  A run records the events of
each step (`docs/program-logic.md`, §1); the assumptions are relations on configurations and do
not read them.  The proof takes their counters `δ` and carries `FairInvLb (fun f => δ f n) FW`
beside the lower bound of the obligation witnesses (`FairRunAt`): a user round allocates at the
current counters, a step moves the witnesses by the moves that relate the counters (`move_rel`),
and at a stutter, where no step rule runs, the counters do not go up because a stutter grants
nothing (`ungranted_stutter`).  The counts of all assumptions start at `0` and are handed to the
user with the pieces of the initial threads: `Fair.counts fun _ => some 0` in the premise of the
general forms and of those at a theory, and in the initial resources `S.initRes σ tp` at a
signature.  A program that declares nothing gives the assumptions by
`Fairness.Assumptions.hold_empty`.  The trace theory is the one of `docs/temporal.md`; the counts
do not appear in it.

Guarantees and records run steps of the system in their definition, so they, the registry and
the model update depend on the declaration as the judgment does.

## 6. Using it

A grant that is the thread's own step.  The thread holds the count.  It allocates a
witness at the count, and at each attempt hands in the count and names the witness.  A granted
attempt returns the count incremented; a refused one returns it unchanged with
`Fair.cred k 1 ∨ Fair.granted f (e + 1)`, whose second branch contradicts the count.  The
credit pays the next lap through `Fair.fuels_decr`.  After the grant the next wait starts with
a new witness at the new count.

`Lantana/HeapLang/Examples/Coin.lean` is this case.  `waitZero` flips `chooseNat` until `0`.  Its
specification holds at any signature, by a thread `i` whose coin is `f` (`IsCoin f i`: the
thread's only fair choice, granted exactly at `0`).  A flip is `glwp_chooseNat_fair`, taken by
`lwp_choose`: with `Fair.count f e` and a witness at `e`, the result is `0` and the count is
`e + 1`, or the count is `e` and the witness has a credit.  `waitZero_spec` takes the count `e`
and returns `e + 1`, by `Fair.fuels_ind` with four units of fuel per lap for each obligation of
the thread's bill.  The writer of the flag's client (`Lantana/HeapLang/Examples/FlagClient.lean`)
waits twice before it sets the flag.  The closing signature `coinSig` declares one fair choice
(`coinChoices`), thread `0`'s `chooseNat`, granted when it returns `0`; `coin` is its action, and
`Coin.adequacy` concludes the client's property on every behavior that is fairly scheduled and on
which the coin is strongly fair (`coin.strongFair`, which gives the declared assumption by
`FairChoices.hold_iff_strongFair`).

A grant that is another thread's step.  The count sits in an ordinary invariant of the user,
`inv N code(∃ e, Fair.count f e ∗ R e)`, as the assignment of an obligation sits in an until.  The
count has the rank zero, so it is a leaf of the code, and `R e` is a code for each `e`
(`docs/interface.md`, §3).  A thread that takes a possibly granting step opens it, hands in the count, and restores `R`
at the count that comes back; a waiter that learns `Fair.granted f (e + 1)` opens it and reads `R`
at a count above `e`.  `R` is the user's: persistent knowledge (`R e := ⌜e = 0⌝ ∨ Q` for "once
granted, `Q` for ever") or resources handed over at a grant. The library does not fix a form.

## 7. Limits

- A granted attempt is a step that some thread's proof takes, and that proof hands in the
  count.  This suits assumptions whose grant is a recognisable step (a thread's own view of an
  action, `Action.own`; `Action.strong` with such a grant).  It does not suit an assumption
  whose granted attempts are a condition on the state: with the recipe `Action.weak` every step
  from a configuration where the action is disabled is a granted attempt, so every step of
  every thread would hand in the count.  The logic is sound for such a declaration and not
  practical.  Weak fairness of an action that stays enabled until it is granted coincides with
  its strong fairness (`strongFair_iff_weakFair_of_convex`); a wait that another thread can
  take away is a wait on that thread's obligation.
- A thread gets a credit only at its own steps.  At a refused attempt that is another
  thread's step the bound of a witness drops and nobody gets the credit.
- Fair scheduling is not a declared assumption.  It is built into the model: its grant is
  the thread's own step, at which the thread pays fuel, so the reset of its counter is paid for
  in the measure of the obligations (`docs/adequacy.md`, §5.4), and an inactive thread owns
  nothing.  A declared assumption has neither property, which is why its rounds are counted.

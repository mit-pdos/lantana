# Simplifying the port without step-indexing

This document proposes simplifications of the port of Lantana to the model without
step-indexing (branch `agent/no-step-index-port`, head `fd52916`, described there in
`docs/port-without-step-indexing.md`).  It is written for whoever maintains the port.  The
proposals come from a redesign of the prototype (`no-step-index/`, written on
`agent/no-step-index-proto` and continued on `agent/no-step-index-theory`), from a reading of the port's sources, and from five trials on
a copy of the port.

How to read it.  §1 is the list of proposals with what each removes.  §2 states the four
mathematical facts the proposals rest on; each is a theorem of the prototype.  §3 to §8 are
the proposals, most valuable first, each with: what the port has now, what changes, the
evidence, what leaves the port, and what is not established.  §9 lists findings in the port's
sources that are independent of the proposals (duplicates, dead code, places where a document
and the sources disagree).  §10 collects what is not established.  §11 suggests an order of
work.  §12 is a map of the prototype and of the trial branch.  How to study the prototype
itself (setup, an order of reading, the correspondence of its notions with the port's) is in
`docs/studying-the-prototype.md`.

Every claim carries one of four marks.

- **[P]** proved in the prototype; the file and the theorem are named.  Paths are relative to
  `no-step-index/NoStepIndex/` on `agent/no-step-index-theory`, where the package is divided
  into the model (`Model/`), the program logic (`ProgramLogic/`), their instance `HeapLang/`,
  and `Examples/`.
- **[S]** read from the port's sources at `fd52916`; the file is named.  Counts are of text
  occurrences in `Lantana/` and `LantanaTest/`.
- **[T]** compiled on a copy of the port: the branch `agent/no-step-index-port-trials`
  (`126dce0`, twenty-one commits on top of `fd52916`).  The branch holds five trials: the
  floor (§3; its first two commits, which change `Handoff.lean` and its two clients), the
  guarantee at an explicit rank (§6.2; new files only), the interface (§4; new files only),
  the task queue against an interface (§4; new files only) and liveness through an interface,
  in the measure tree and in the budget tree (§4; new files only).  The modules of the
  trials build with no warning and no `sorry`, and were rebuilt by the author of this
  document.  They are trials, not finished changes: each section says where it stops.
- **[A]** argued here and not checked in Lean.

The port's branch and worktree were not touched.

## 1. The proposals

| # | Proposal | What leaves the port | Evidence | Cost, risk |
|---|---|---|---|---|
| 1 | **Store code as a floor**, at the one ambient domain (§3) | the cut judgments `lwpCut`, `lwpCutReg` and their lifts (5 files, 1054 lines, and 886 lines of tests); the classes `InvDomain`, `FullDomain`, `InDomain` (283, 161 and 103 occurrences; 123 `omit` lines; 158 `letI`/`haveI` lines); the `InDomain` forms of the specifications of `Flag` and `FlagStable`; question 25 | **[P]** `Model/Tower/Floor.lean`, `Examples/ProgramLogic/Stored/TaskQueueFloor.lean`, `Examples/ProgramLogic/Stored/StoredCodeFloor.lean`; **[T]** `Handoff` and its two clients (plain tree) | the first step is done on the trial branch; the budget copy and the deletions remain; low risk |
| 2 | **An interface for `lWP`**, as a second judgment `lwpI` with a linking theorem (§4) | the class of tasks (`Task.lean`, 165 lines), `putPerm` and its lemmas, the contract and membership proofs of reentrant tasks, the fitting lemmas of stored tasks; two queues whose tasks put into each other link (creating both at run time takes code tokens, §4) | **[P]** `ProgramLogic/Judgment/WeakestPre.lean`, `ProgramLogic/Coinduction/Simulation.lean`, `Examples/ProgramLogic/Stored/TaskQueueFloor.lean`; **[T]** `ProgramLogic/Interface.lean`, a client of `Flag.set`, the handoff with `send` and `receive` as operations, the task queue with its reentrant client up to `adequacy` and `liveness_safety`; the ticket lock (also contended, and with its guarantee exported) and the handoff client through interfaces, with measures and with budgets, up to the port's closed theorems | new files only (578 lines for the judgment); the redone queue is as long as the port's and its client longer (559 lines against 492); a reentrant task's specification names the measure of `putTask`; in the budget tree the lock and the handoff are done, a library whose stored tasks are client code is not; medium risk |
| 3 | **One closure and one coinduction lemma** (§5) | `Program/GWeakestPre.lean` of the library (559 lines, not used by Lantana); two of the three proofs of coinduction | **[P]** `ProgramLogic/Coinduction/GPaco.lean`, `ProgramLogic/Judgment/WeakestPre.lean` | low |
| 4 | **Ranks in statements** (§6): a guarantee at one explicit rank; floors instead of subtypes and instance binders | the rank hypotheses of the structural guarantee rules and of the inference instances (94 `HasRank` and 43 `RankLe` arguments in `GuaranteeInfer.lean`); `IPropAt` in the adequacy premise; the subtype literals `⟨X, HasRank.fits…⟩` (90); the instance binders inside propositions behind 240 `%inferInstance` | **[T]** `Trace/GuaranteeAt.lean`, `Trace/GuaranteeAtInfer.lean`, `Trace/Adequacy/TemporalAt.lean`; **[P]** `Model/Tower/Floor.lean`, `Model/Tower/RankLe.lean` | the guarantee: new files exist, the old rules are corollaries; floors for subtypes are **[A]**; medium |
| 5 | **Instances known in a scope** (§7): an index of the logic, not of the judgment | nothing; it adds what the port cannot state today (a handle for an instance whose resource has the rank of its users) | **[P]** `Model/Scoped/Instance.lean`, `ProgramLogic/Scoped/Instance.lean`, `Examples/ProgramLogic/Scoped/LockScoped.lean` | a direction: it needs a program logic that is generic in its logic, which the port's is not |
| 6 | **Ranks in their own universe** (§8) | `ULift.{2} Nat` ranks and their arithmetic | **[P]** `Model/Tower/World.lean`, `Examples/ProgramLogic/Basics/OrdinalHeap.lean`; not tried on the port | low value, mechanical |

Proposals 1 and 2 are independent.  Proposal 1 alone removes the cut judgments and the
domain classes.  Proposal 2 alone removes the class of tasks.  Together they leave one notion
of stored code: *the floor, at the rank of the storing invariant, of client code against the
interface of the library that stores it* (§4, `HandoffIface.lean` and `TaskQueueIface.lean`
on the trial branch).

## 2. Four facts

### 2.1 Storing is taking the floor

The tower stratifies propositions by rank: `Fits r P` says that the truth of `P` depends only
on the part of the world below rank `r`, and an invariant of rank `r` stores propositions
that fit at `r`.  The port already has the operation

    floor s P := lift s (repr s P)

(`Tower/Floor.lean` in the port's library, added for the records of the trace layer) and
uses it in one place, `recordAt s G n := floor s (record s G n)` (**[S]**
`Lantana/Trace/Guarantee.lean`).  The prototype now shows that it is the general storage
operation.

- **[P]** `floor_holds_sect`: `floor s P` holds at a valid world `w` exactly when `P` holds at
  the truncation of `w` below `s` (the base and the registries of rank below `s`, unit from
  `s` on).  It is an interior operator: `floor_elim : floor s P ⊢ P`, `floor_mono`,
  `floor_idem`, and it is the identity on what fits (`floor_of_fits`).
- **[P]** `floor_intro (hΓ : Fits s Γ) (h : Γ ⊢ P) : Γ ⊢ floor s P`.  Read as a rule for a
  modality: *the floor is introduced on a context that fits at `s`, and eliminated for free.*
  This is the shape of the rule for `□` (introduced on a persistent context), with "fits at
  `s`" in place of "persistent".
- **[P]** `floor_iff_exists : floor s Q ⊣⊢ ∃ P, ⌜Fits s P ∧ (P ⊢ Q)⌝ ∗ P`.  The floor of `Q` is
  "a resource that fits at `s`, with a closed entailment to `Q`".  That is the form of the
  port's `isTaskOf` (a resource `P` with the pure fact that `P` is in the class), so the
  class of tasks is a floor written out by hand.
- **[P]** The floor commutes with `∧`, `∨`, `∀`, `∃`, `∗`, `<pers>`, `□` (equivalences:
  `floor_and`, …, `floor_sep`, `floor_intuitionistically`), and with `-∗` in one direction
  (`floor_wand`; the converse is false, `floor_wand_converse_fails`).
- **[P]** In the proof mode `floor s` is a modality (`modalityFloor`): `imodintro` on a goal
  `floor s Q` leaves the goal `Q` when every hypothesis has a rank `≤ s`, found by instance
  search (`FitsBelow s P`, from `HasRank P r` and `RankLe r s`, `Model/Tower/RankLe.lean`), and
  fails otherwise; the user clears the hypotheses of higher rank first.  A hypothesis
  `floor s P` is used as `P` by `imod`, `iexact`, `iapply`, `icases`.

In a step-indexed logic one stores `▷ Q` and pays a step, or a later credit, to use it.  Here
one stores `floor r Q`; using it costs nothing, and the price is paid at the introduction:
the proof of the stored proposition may assume only what fits at `r`.  In particular it may
not assume the handle of the invariant that stores it, whose rank is `Rank.succ r`
(**[P]** `not_fits_isQueueF`, `floor_isQueueF : floor r (handle) ⊢ False`,
`Examples/ProgramLogic/Stored/TaskQueueFloor.lean`).  That is the whole restriction that keeps storage
well-founded.  Stored code that calls the library that stores it does so through an
interface (§2.2, §4), which needs no handle.

A judgment over a cut is one way to obtain a floor, not the only one: **[P]** `pwpAt_floor`
(`ProgramLogic/Stored/Judgment.lean`): the judgment over the cut at `r` entails the floor at `r` of the
judgment at every larger world.  The converse does not hold: code stored as a floor of a
judgment at the ambient domain may allocate and open invariants of rank `r` and above during
its run (**[P]** `oneShot_spec`), which a judgment over the cut at `r` cannot.

### 2.2 A judgment is a greatest fixed point up to a closure, of steps and operations

The port's `lWP⟨r, g⟩` is `Lattice.gpaco (pre' s) clo r g`: the greatest fixed point of the
step functional up to the closure `clo` (bind, consequence, update, access to the state
interpretation), with a hypothesis `r` usable now and a hypothesis `g` usable after a step.
The prototype's judgment is now built in the same way (it took `Fixpoint/GPaco.lean` from the
port), with one more parameter, an *interface* `J`: a monotone operator on families of
configurations, the specification of the operations the program calls and does not
implement.  The generator is the join of the step functional and the interface.  **[P]**
`ProgramLogic/Judgment/Closure.lean` and `ProgramLogic/Judgment/Judgment.lean`:

    gwp S d J r g E e Φ := Lattice.gpaco (wpStep S d J) (wpClo S d) r g (E, e, Φ)
    wpStep S d J W (E, e, Φ) = fupd S d E E (wpPre S d W (E, e, Φ) ∨ J W (E, e, Φ))
    wpClo S d W = bindClo W ∨ weakenClo S d W ∨ fupdClo S d W
    pwp S d J X E e Φ := gwp S d J ⊥ X E e Φ          -- an abbreviation

Three facts about this construction matter for the port.

- **The rules need no law on the interface.**  Bind, consequence, framing, masks and updates
  are in the closure, so they hold at any hypotheses and against any monotone `J`
  (`gwp_bind`, `gwp_bind_wand`, `gwp_strong_mono`, `gwp_wand`, `gwp_frame_left`,
  `gwp_mask_mono`, `fupd_gwp`, `gwp_value`, `gwp_lift_step`, `gwp_pure_step`), from the
  `gpaco` lemmas that ask monotonicity only.  A call of an operation counts as a step: its
  continuation is at the released hypothesis (`iface_gwp : J (gwp S d J g g) a ⊢
  gwp S d J r g a`), like a step of the program (`wpPre_gwp`).
- **Hypotheses and interfaces are one mechanism.**  `gwp_iff_pwp_const : gwp S d J r g E e Φ ⊣⊢
  pwp S d (J ∪ Iface.const r) g E e Φ`: a hypothesis usable now is the interface that is
  constant, and an interface is a hypothesis that may mention the continuation.
- **What a law on the interface buys.**  The closure is weakly compatible with the generator
  when the interface is *composable* (`Iface.Composable`: operations
  usable under an evaluation context with a frame, mask-monotone families preserved;
  `wpClo_wcompatible`).  Then, and as far as is known only then, the judgment at the empty
  hypotheses is the plain greatest fixed point of the generator (`pwp_eq_gfp`), so it unfolds
  (`pwp_unfold`), fits over a cut (`fits_pwp_bot`, `ProgramLogic/Level/WeakestPre.lean`), and has
  the bind whose continuation is in the guarded hypothesis (`gwp_bind_guarded`); the inversion
  at a value (`pwp_value_inv`) asks in addition for no operation at a value (`Iface.NotValue`).  The empty
  interface, unions, and the interface of every specification of calls are composable.  The
  port has the same fact for its plain step (**[S]** `lwp.clo_wcompatible`, from which
  `lwp_unfold`); the trial of §4 keeps the unfolding rules at the empty interface and asks
  no law of an interface.

### 2.3 Linking is a simulation from the fixed point

Let `ρ` map the families of one judgment to those of another, with a right adjoint
(`ρ x ≤ y ↔ x ≤ ρ' y`), and send the closure of the first into the closure of the second
(`ρ (clo₁ x) ≤ clo₂ (ρ x)`).  **[P]** `ProgramLogic/Coinduction/Simulation.lean` has two theorems about such a
`ρ`, and they are not the same theorem.

    theorem gpaco_sim …
        (hstep : ∀ x, ρ (F₁ x) ≤ gpaco F₂ clo₂ r₂ (ρ x))
        (hr : ρ r₁ ≤ gpaco F₂ clo₂ r₂ g₂) (hg : ρ g₁ ≤ g₂) :
        ρ (gpaco F₁ clo₁ r₁ g₁) ≤ gpaco F₂ clo₂ r₂ g₂

    theorem gpaco_bot_sim …
        (h : ∀ g', g₂ ≤ g' → ρ (gpaco F₁ clo₁ ⊥ ⊥) ≤ g' →
          ρ (F₁ (gpaco F₁ clo₁ ⊥ ⊥)) ≤ gpaco F₂ clo₂ r₂ g') :
        ρ (gpaco F₁ clo₁ ⊥ ⊥) ≤ gpaco F₂ clo₂ r₂ g₂

- `gpaco_sim` simulates a step *from every family* `x`.  It applies at any hypotheses of the
  source.  Its instances are the changes that are uniform in the continuation: growing the
  domain, the mask, the interface and the hypotheses at once (`gwp_mono_world`,
  `pwp_mono_world`, `pwp_mono_domain`), and changing the interface under a persistent
  proposition (`gwp_mono_iface_pers`).  None of them asks anything of the interface.  The
  port's lifting of a judgment over a cut to the full domain (`lwp_lift_cut`) is a change of
  this kind.
- `gpaco_bot_sim` simulates a step *from the source judgment itself*, `P = gpaco F₁ clo₁ ⊥ ⊥`,
  and gives the image of `P` as a guarded hypothesis of the target.  It uses no compatibility
  of the closure with the step: `P ≤ rclo clo₁ (F₁ P)` holds for every closure
  (`gpaco_bot_le_rclo_step`), so the source need not be the plain greatest fixed point of
  `F₁` and is never unfolded.

Linking is an instance of the second and not of the first.  The obligation of an
implementation is "an operation whose continuations are *client judgments* is implemented";
for continuations in an arbitrary family there is nothing to run.  **[P]**
`ProgramLogic/Judgment/Link.lean`:

    theorem pwp_link_frame [Persistent R]
        (hlink : ∀ E e Φ, R ∗ J (fun a => pwp S d J ⊥ a.1 a.2.1 a.2.2) (E, e, Φ) ⊢
          pwp (S ∪ T) d J' (fun a => R ∗ pwp S d J ⊥ a.1 a.2.1 a.2.2) E e Φ) :
        R ∗ pwp S d J ⊥ E e Φ ⊢ pwp (S ∪ T) d J' ⊥ E e Φ

It is `gpaco_bot_sim` with `ρ x a := R ∗ x a`, whose right adjoint is `y ↦ fun a => R -∗ y a`.
`ρ` sends the closure into the closure because `R` is persistent (it is framed into both
halves of a bind) and the domain only grows; a step of the client with `R` framed is a step
over the larger domain whose continuation and forked threads carry `R`; an operation is
`hlink`.  **No law is asked of `J`**, and nothing relates `S`, `T` and the mask.

One refinement is worth knowing, because the port's library specifications are stated at
masks that contain a namespace.  If the implementation is asked only at the masks that
contain the library's names `T` (`pwp_link`), linking against an arbitrary interface is
false: the interface `J W (E, e, Φ) := ⌜E = ∅⌝` gives a client judgment for every expression
and an empty obligation.  It holds for interfaces that are monotone in the mask
(`Iface.MaskMono`: an operation at a mask is one at any larger mask, for continuations that
are monotone in the mask), with the map `linkMap T R x a := ⌜T ⊆ a.1⌝ ∗ R ∗ ∃ E' ⊆ a.1,
x (E', a.2.1, a.2.2)`, which is closed upward in the mask.  Composability of the interface
(§2.2) is not used by either form.

The interpretation of the logic of scopes (§2.4) in the base logic has the same shape, a
coinduction over "the lifted client judgment at a scope whose instances are real"; in the
prototype it is proved directly (`pwp_scoped_link`, `Examples/ProgramLogic/Scoped/LockScoped.lean`, about 290
lines) and was not derived from the theorem.  The obvious map, "the lifted judgment at a real
scope, at the embedding of the postcondition", does not send the closure into the closure:
the inner postcondition of a bind is arbitrary and may mention `knows`, so it is not an
embedding, and the map does not read the family there.  A map that works has to carry a
weakening of the postcondition over the larger real scopes (and be closed upward in the
mask, as `linkMap` is); it was judged longer than the direct proof and was not written.

### 2.4 What a thread knows is an index of the logic

A handle "`l` is a lock that protects `P`" for a `P` of the rank of the code that uses the
lock is not a proposition of the tower: it would have to fit below its own content.  It can
be a proposition of the logic of *monotone predicates over scopes* (`MonPred` of Iris-Lean),
where a scope is the list of the instances known so far and `knows l P` holds at the scopes
that contain `(l, P)`.  The judgment is generic in its logic, so nothing is added to it: the
same `pwp`, instantiated at monotone predicates, has the rules `{P} newLock () {l. knows l P}`
and `{knows l P} acquire l {P}` for arbitrary `P` of the lock's rank, with bind, frame, fork
and coinduction as usual (§7).

## 3. Proposal 1: store code as a floor, at one domain

### What the port has

Two mechanisms for stored code (the port's question 27), **[S]**:

| | class (`TaskQueue`) | cut (`Handoff`) |
|---|---|---|
| stored | `⌜J ℓt P f a K⌝ ∗ P`: a resource and membership in a class of the meta level (`Task.lean`, 165 lines) | `P.1 ∗ ∃ μ, taskAt rt ℓt μ P.1 f a K`, with `P : IPropAt GF rt` and `taskAt` a `□ (… -∗ lwpCutReg rt …)` |
| the user proves | a closed entailment `⊢ Perm μp J -∗ taskAt …` and membership (by `taskClass_coind` if reentrant) | a judgment over the cut at `rt`, in the Iris context |
| persistent context | must be moved into `P` | stays in the context |
| what the task may do | anything, at the ambient domain | open invariants of rank below `rt`; register entries of rank below `rt`; not nest (question 25) |
| callee specifications | the ordinary ones | restated in the `InDomain` form (`Flag.lean`, section `Use`; `FlagStable.lean`) |
| client boilerplate | none | `letI := InvDomain.cut …; letI := regTemporalInterpCut …; haveI := InDomain.cut_of_lt …` (`HandoffClient.lean`, `isTask_set`) |
| infrastructure | `Task.lean` | `ProgramLogic/Cut.lean` 216, `ProgramLogic/CutLift.lean` 262, `Trace/CutReg.lean` 192, `Trace/RegistryCut.lean` 215, `BaseLogic/Model/Cut.lean` 169, part of `OblForest.lean`; tests `LwpCut` 328, `LwpCutLift` 127, `LwpCutReg` 211, `MUpdCut` 119, `CutPredicates` 101 |

The cut judgments have one user among the examples: `lwpCutReg` is used by `Handoff.lean`
(plain and budget); `lwpCut` by tests and by `CutReg.lean` only.  The domain classes exist
for the cut: every rule is stated for an arbitrary `[InvDomain GF]`, the rules that open an
invariant ask `[InDomain GF r]`, the rules of the trace layer ask `[FullDomain GF]`.

### What changes

Store the floor of the task's judgment *at the ambient domain*.  The code below is that of
the trial branch (**[T]**); it compiles.

    -- Handoff at fd52916
    def taskAt (ℓt : Layer) (μ : Measure) (P : IProp GF) (f a : Val) (K : OblIds) : IProp GF :=
      iprop(□ ∀ (i : ThreadId) (G : OblIds) (p : Parent) (K' : OblIds) (C : List ECtxItem),
        threadExpr i C hl(v(&f) v(&a)) ∗ thKids i G ∗ thCarriers i G ∗
            ([∗set] g ∈ G, Obl.fuel g ℓt μ) ∗ Par.kids p K' ∗ ⌜K ⊆ K'⌝ ∗ P -∗
          lwpCutReg rt .NotStuck i ⊤ hl(v(&f) v(&a)) fun (rv : Val) => iprop(threadExpr i C hl(&rv) ∗
            thKids i G ∗ thCarriers i G ∗ Par.kids p (K' \ K)))
    def isTask (ℓ : Layer) (f a : Val) (K : OblIds) : IProp GF :=
      iprop(∃ (ℓt : Layer) (P : IPropAt GF rt), ⌜ℓt < ℓ⌝ ∧
        (P.1 ∗ ∃ μ : Measure, taskAt rt ℓt μ P.1 f a K))

    -- on the trial branch
    def taskAt (ℓt : Layer) (μ : Measure) (f a : Val) (K : OblIds) : IProp GF :=
      iprop(∀ (i : ThreadId) (G : OblIds) (p : Parent) (K' : OblIds) (C : List ECtxItem),
        threadExpr i C hl(v(&f) v(&a)) ∗ thKids i G ∗ thCarriers i G ∗
            ([∗set] g ∈ G, Obl.fuel g ℓt μ) ∗ Par.kids p K' ∗ ⌜K ⊆ K'⌝ -∗
          lWP hl(v(&f) v(&a)) @ i; ⊤ {{ rv, threadExpr i C hl(v(&rv)) ∗ thKids i G ∗
            thCarriers i G ∗ Par.kids p (K' \ K) }})
    def isTask (ℓ : Layer) (f a : Val) (K : OblIds) : IProp GF :=
      iprop(∃ ℓt : Layer, ⌜ℓt < ℓ⌝ ∧ ∃ μ : Measure, floor rt (taskAt ℓt μ f a K))
    def handoffTask (g : OblId) (ℓ : Layer) (f a : Val) (K : OblIds) : IProp GF :=
      iprop(∃ (c : OblId) (ℓt : Layer) (μ : Measure),
        oblKids g {c} ∗ oblKids c K ∗ Obl.assigned c 1 ∗ Obl.fuel c ℓt (μ + 10) ∗ ⌜ℓt < ℓ⌝ ∗
          floor rt (taskAt ℓt μ f a K))

The task's judgment is the ordinary `lWP`.  It is no longer persistent and no longer takes a
resource: the private resource `P` and the subtype `IPropAt GF rt` disappear from the
definitions, because the resource is in the context when the floor is introduced.
`taskAt_hasRank` and `taskAt_persistent` are deleted.  The ranks of `isTask`, `handoffTask`,
`handoffInv` (`rt`) and `isHandoff` (`Rank.succ rt`) are unchanged and are still found by
`unfold …; infer_instance`, through `HasRank.floor`.

The receiver runs the task by eliminating the floor (`receive_spec`):

    -- at fd52916
    iunfold taskAt at Task
    iapply lwp_lift_cut_reg_wand (FullDomain.cut_subset_dom rt) $$ [HT HK HG Fμ Kc HP]
    · iapply Task $$ %i %({c} : OblIds) %(Parent.obl c) %K %C
      iframe HT HK HG Kc HP
    -- on the trial branch
    imod Task
    iunfold taskAt at Task
    iapply (lwp_plain.trans lwp_wand) $$ [HT HK HG Fμ Kc Task]
    · iapply Task $$ %i %({c} : OblIds) %(Parent.obl c) %K %C
      iframe HT HK HG Kc

The client introduces the floor (`HandoffClient.lean`, `isTask_set`):

    -- at fd52916
    obtain ⟨μfs, hfs⟩ := (letI := InvDomain.cut (taskRank GF)
      letI := regTemporalInterpCut (Expr := Exp) (State := State) (Event := Empty) (taskRank GF)
      haveI := InDomain.cut_of_lt (b := taskRank GF) (Rank.lt_succ_iff.mpr (Rank.zero_le _))
      haveI := InDomain.cut_of_lt (b := taskRank GF) (Rank.lt_succ (Rank.succ Rank.zero))
      Flag.set_spec (GF := GF))
    iintro Htk Hkk #Hflag
    unfold isTask
    iexists 0, ⟨iprop(flagTk x k ∗ oblKids k ∅), HasRank.fits_of_le (Rank.le_succ _)⟩
    isplit
    · ipureintro
      exact h
    dsimp only
    iframe Htk Hkk
    iexists μfs
    unfold taskAt
    iintro !> %i' %G' %p' %K'' %C' ⟨HT', HKi', HG', HF', HK', %hK', Htk', Hkk'⟩
    lwp_cut_reg
    iapply hfs i' x G' p' K'' k ℓf C' $$ [HT' HG' HF' HK' Hkk' Htk']
    -- on the trial branch
    obtain ⟨μfs, hfs⟩ := Flag.set_spec (GF := GF)
    iintro Htk Hkk #Hflag
    unfold isTask
    iexists 0
    isplit
    · ipureintro
      exact h
    iexists μfs
    imodintro
    unfold taskAt
    iintro %i' %G' %p' %K'' %C' ⟨HT', HKi', HG', HF', HK', %hK'⟩
    iapply hfs i' x G' p' K'' k ℓf C' $$ [HT' HG' HF' HK' Hkk Htk]

The rest of both proofs is unchanged.  At `imodintro` the context holds the flag's token
(`flagTk x k`, rank 1; rank 2 with the stable flag), the obligation's node (`oblKids k ∅`,
rank 0) and the persistent handle `isFlag x k ℓf` (rank `taskRank`, in the intuitionistic
context, where it stays).  The rank instances existed already; nothing was added and nothing
was cleared.  The resources of the thread (`threadExpr`, the fuel, `thKids`, `Par.kids`) are
premises of the wand under the floor, introduced after `imodintro`, so they need no rank.

What the user must know is one rule: *to store code, introduce the floor; what is in the
context must have a rank at most the rank of the store*.  A hypothesis of higher rank makes
`imodintro` fail, and is cleared first.  Lean-level facts (the specifications obtained by
`obtain`, a coinduction hypothesis stated as an entailment) are not in the Iris context and
are unaffected.

For `TaskQueue`, `isTaskOf J ℓ f a K := ∃ ℓt P, ⌜ℓt < ℓ⌝ ∗ ⌜J ℓt P f a K⌝ ∗ P` is already a
floor in the form of `floor_iff_exists`.  Without proposal 2 the class stays (it is what
makes a stored task reentrant), and `isTaskOf` can be restated as
`∃ ℓt, ⌜ℓt < ℓ⌝ ∗ floor r (taskOf J ℓt f a K)` so that both examples use one notion.  With
proposal 2 the class goes (§4).

### What leaves the port

- **The cut judgments**: `ProgramLogic/Cut.lean`, `ProgramLogic/CutLift.lean`,
  `Trace/CutReg.lean`, `Trace/RegistryCut.lean`, `BaseLogic/Model/Cut.lean`, the cut part of
  `ProgramLogic/OblForest.lean`, the classes `ForkPostRank` and (if nothing else needs it)
  the cut instance of `TemporalRegister`, and the five test files.  With them go question 25
  (a registering judgment cannot lift a registering judgment: a task now registers in the
  ambient registry), question 13 and question 14.
- **The domain classes.**  With no cut, the domain is always the full one.  `[InvDomain GF]`
  (283 occurrences), `[FullDomain GF]` (161), `InDomain GF r` (103), the `omit` lines that
  name the domain (123 of 206 name `InvGS` or `InvDomain`), and the 158 `letI`/`haveI` lines
  that set a domain or a temporal interpretation all go.
  The fancy update is again a function of the masks alone.
- **The restated specifications**: section `Use` of `Flag.lean` and section `RegisterAt` of
  `FlagStable.lean` return to their ordinary form.
- **Part of the `%inferInstance` noise**: the binders `(_ : InDomain GF m)` inside
  propositions (`untilI_alloc` and the rules like it).

What stays: the ranks.  The task rank is 2 with the plain flag and 3 with the stable flag
under both mechanisms (**[S]**), because the handle of the flag must fit below it either
way; that does not change.

### Evidence

- **[T]** The first two commits of the trial branch change `Handoff.lean`,
  `HandoffClient.lean` and `HandoffFlagStableClient.lean` as shown above (86 lines removed, 75 added in the three
  files), and adds two files to the library, `Tower/RankLe.lean` and
  `Tower/FloorModality.lean` (the laws of the floor and the proof-mode instances, ported from
  the prototype as Lean modules; the port's `Tower/Floor.lean` is not edited).  What it shows:
  - The statements of `send_spec`, `receive_spec`, `main_spec`, `main_pre`, `adequacy` and
    `liveness_safety` are textually unchanged.  `HandoffClient.liveness_safety` and
    `HandoffFlagStableClient.handoffClient_liveness_safety` depend on `propext`,
    `Classical.choice` and `Quot.sound`, as before.
  - `Handoff.lean` no longer imports `Lantana.Trace.CutReg`, and the three files mention no
    `lwpCutReg`, `InvDomain.cut`, `regTemporalInterpCut`, `IPropAt` or `lwp_cut_reg`.
  - `isTask_set` asks `[InDomain GF Rank.zero] [InDomain GF (Rank.succ Rank.zero)]` (one more
    for the stable flag), which `Flag.set_spec` asks today; once the domain classes go these
    disappear.
  - The modules `Handoff`, `HandoffClient`, `HandoffFlagStableClient`,
    `LantanaTest.HeapLang.Examples` and `LantanaTest.Budget` build with no warning and no
    `sorry`.  The `Budget/` tree was not changed (it has its own `taskAt` and `isTask`).
  - Two details met on the way.  The comparison class of the library is named `RankLeq` on
    the trial branch, because `Handoff.lean` opens both `NoStepIndex` and `Lantana`, and
    Lantana has a `RankLe` of its own (§6.3).  In the binder form of the postcondition the
    returned value is written `hl(v(&rv))`; `hl(&rv)` elaborates the result at the wrong type.
  - While the domain classes exist, `taskAt` mentions the ambient `[InvDomain GF]`, so
    `isTask`, `handoffInv`, `isHandoff` and the guarantees about them take that instance.  No
    `omit` and no `%inferInstance` was needed.
- **[P]** `Examples/ProgramLogic/Stored/TaskQueueFloor.lean`: the prototype's task queue with the stored task
  `storedTask r b E₀ J f a := floor r (pwpAt b J ⊥ E₀ (f a) True)`.  Client and
  implementation share one domain (`queue_linkF`, linking at one level).  No fitting lemma
  and no condition on the interface is needed: the rank of the invariant's body is found by
  instance search.  The clients store by `imodintro`: a reentrant task from a context with a
  points-to and a handle of rank 1 (`decr_specF`); a task whose proof keeps a persistent
  handle in the context (`incr_spec`); a task that allocates an invariant of the queue's own
  rank and opens it (`oneShot_spec`).  Closed safety: `main_safeF`.  The file is 949 lines
  against 1380 for the two files it replaces (`Examples/ProgramLogic/Library/TaskQueue.lean`,
  `Examples/ProgramLogic/Library/TaskQueueClient.lean`), with three more programs.
- **[P]** `Examples/ProgramLogic/Stored/StoredCodeFloor.lean`, part B: a one-shot handoff with the shape of the
  port's `Handoff`.  `isTask r b J f a Post := floor r (pwpAt b J ⊥ (cut b) (f a) Post)` is not
  persistent and is run once (`isTask_run`); the slot's invariant has rank `r` by instance
  search; `send_spec` takes the task, `recv_spec` returns with its postcondition.  The
  client's task owns a private points-to and uses a persistent invariant handle that stays in
  the context; its proof is an ordinary lemma at the ambient level (`task_spec`), applied
  under the floor as it is.  In `mainB_spec` the handle of the slot (rank `Rank.succ r`) is in
  the context: `imodintro` fails until it is cleared.  Closed safety: `mainB_safe`.
- **[P]** The same file, part A: function specifications as propositions (nested triples),
  `isFun r b J f Pre Post := floor r (□ ∀ a, Pre a -∗ pwpAt b J ⊥ (cut b) (f a) (Post a))`, for
  arbitrary `Pre` and `Post`, with introduction (`isFun_intro`, and `isFun_intro_coind` for a
  recursive function, tail recursive or not: `repeat_spec`, `sumTo_spec`), call, consequence,
  and closures stored in cells (`mainA_safe`).
- **[P]** `Model/Tower/Cut.lean` (`floor_of_entails_exists_tag`), `Model/Tower/Invariants.lean`
  (`floor_invP`, `not_fits_invP`):
  the floor at `r` of the handle of an invariant of rank `r` is `False`.
- **[P]** `ProgramLogic/Stored/Judgment.lean`, `pwpAt_floor`: everything proved as a judgment over a cut is a
  floor, so nothing proved with the cut judgments is lost.

### Not established

- The trial stops at the first step.  The budget copy of `Handoff` and its clients, the
  deletion of the cut judgments and their tests, and the removal of the domain classes were
  not tried.  After the trial the names `lwpCutReg`, `lwpCut`, `InvDomain.cut`,
  `regTemporalInterpCut` and `InDomain.cut_of_lt` occur, outside `Budget/` and the tests, in
  `BaseLogic/FUpd.lean`, `BaseLogic/Model/Cut.lean`, `ProgramLogic/Cut.lean`,
  `ProgramLogic/CutLift.lean`, `ProgramLogic/OblForest.lean`, `Trace/CutReg.lean`,
  `Trace/RegistryCut.lean`, and in a docstring of `Trace/TemporalFormula.lean` and a comment
  of `FlagStable.lean`: the cut's own files and no example.
- **[A]** That nothing else in the port needs a proposition of the form "an update over a
  cut" to have a rank.  The list above supports it.
- The floor and the model update `mupd`: no law relating them is known or needed here.
- If a cut judgment is wanted later for a reason of its own, it is a definition on top of the
  full domain plus `pwpAt_floor`; the proposal is to stop making every rule parametric in the
  domain for its sake.

## 4. Proposal 2: an interface for `lWP`

### What the port has

`lWP⟨r, g⟩` has two hypothesis slots.  **[S]** In the whole port the first slot is never
anything but `⊥`, a variable passed through, or `g` (183 occurrences of `lWP⟨r, g⟩`, 73 of
`lWP⟨g, g⟩`, the rest renamings of these).  A reentrant stored task needs to assume the
specification of the operation it calls (`putTask`), and `lWP` has no place for that, so the
port assumes it as an Iris hypothesis (`putPerm ql ℓ μp J`, the triple of `putTask` with the
handle removed) and closes the circle at the meta level:

    TaskContract r Perm J ℓt P f a K : Prop := Fits r P ∧ ∀ μp, ∃ μ, ⊢ Perm μp J -∗ taskAt ℓt μ P f a K
    queueTasks ql ℓ := TaskClass (TaskContract r (putPerm ql ℓ))        -- a greatest fixed point of classes

A client proves, per reentrant task, a specification against the permission, the contract,
and membership by `taskClass_coind` (**[S]** `TaskQueueClient.lean`:
`decrReentrant_spec_putPerm`, `decrReentrant_taskAt`, `decrReentrant_mem` and
`decrReentrant_spec`, 87 + 15 + 16 + 30 lines, copied in `TaskQueueFlagStableClient.lean`,
and twice more in the budget tree).  Two queues whose tasks put into each other are not
expressible by handles (the ranks would have to satisfy `r₁ ≥ r₂ + 2` and `r₂ ≥ r₁ + 2`).

### What changes

A second judgment next to `lWP`, with the interface as a summand of the generator (§2.2).
**[T]** `Lantana/ProgramLogic/Interface.lean` on the trial branch (578 lines, a new file; no
existing file is changed):

    structure LIface (Expr Val : Type) (GF : WorldSig) where
      op : lwp.Hyp Expr Val GF → lwp.Hyp Expr Val GF
      mono : Lattice.Monotone op
    def preI (s) (J : LIface Expr Val GF) (X) := pre' s X ⊔ J.op X
    def lwpI (s) (J : LIface Expr Val GF) (r g) := Lattice.gpaco (preI s J) lwp.clo r g

    theorem lwpI_empty : lwpI s ∅ r g = Lattice.gpaco (pre' s) lwp.clo r g      -- the port's lWP⟨r, g⟩
    theorem lwp_lwpI   : lWP⟨r, g⟩ e @ s; i; E {{ Φ }} ⊢ lwpI s J r g (i, E, e, Φ)

- **Rules.**  Base, step, closure and coinduction are the `gpaco` lemmas (`lwpI_base`,
  `lwpI_step`, `lwpI_clo`, `lwpI_cofix`), and one rule is new, the operation:

      theorem lwpI_op : J.op (lwpI s J g g) ≤ lwpI s J r g

  The trial proved for `lwpI` the rules it needed, with the port's proofs unchanged:
  `mupd_lwpI`, `fupd_lwpI`, `lwpI_bind`, `lwpI_bind_wand`, `lwpI_strong_mono_mupd`,
  `lwpI_wand`, `lwpI_mupd`, `lwpI_mask_mono`, `lwpI_stateInterp_mupd_gen`, `lwpI_value'`,
  `lwpI_coind_le`.  The frame rules have the same proof shape and were not written out.  The
  rules that unfold the plain judgment (`lwp_unfold`, the value inversions `lwp_value_mupd*`,
  `lwp_atomic_mupd`, `lwp_coind_plain`, and their users in `Cut`, `CutLift`, `CutReg`,
  `Adequacy/RunStep`) are for the empty interface, where they are used.
- **A client needs none of these.**  The port's judgment with the interface judgment as its
  two hypotheses is below the interface judgment:

      theorem lwp_lwpI_self_apply :
          lWP⟨lwpI s J r g, lwpI s J r g⟩ e @ s; i; E {{ Φ }} ⊢ lwpI s J r g (i, E, e, Φ)

  (`gpaco_gupaco` and `pre' ≤ preI`).  So client code against `J` is proved with the port's
  rules and tactics as they are, at `lWP⟨X, X⟩` with `X = lwpI s J ⊥ ⊥`, and an operation is
  called by `lwp_base` followed by `lwpI_op`.  No tactic and no notation changes.  (A client
  that stores code which calls the interface again needs the coinduction of `lwpI` itself,
  `lwpI_cofix` with `lwp_lwpI_gen_apply`: the task queue below.)
- **Linking** discharges the interface, with no law on it:

      theorem lwpI_link {J J' : LIface Expr Val GF} [Persistent R]
          (hlink : ∀ a, R ∗ J.op (lwpI s J ⊥ ⊥) a ⊢
            lwpI s J' ⊥ (fun a => iprop(R ∗ lwpI s J ⊥ ⊥ a)) a) :
          ∀ a, R ∗ lwpI s J ⊥ ⊥ a ⊢ lwpI s J' ⊥ ⊥ a
      theorem lwpI_link_closed … : R ∗ lwpI s J ⊥ ⊥ (i, E, e, Φ) ⊢ lWP e @ s; i; E {{ Φ }}

  It is an entailment, so it applies in the middle of a proof, after the library's instance
  has been created.  The proof is `gpaco_bot_sim` (§2.3) with `ρ = R ∗ ·`, in ten lines once
  the map is known to commute with the closures.  Each of the port's four does:
  `bindClo` because `R` is persistent (it goes to the inner expression and to the
  continuation); `weakenClo` and `mupdClo` by framing; and `stateInterpClo`, the one that
  was in doubt, because `R` goes under its quantifiers and wand and is framed through the
  three updates.  The step needs one lemma about `lwp.pre` (`lwp.pre_sep_persistent`: `R` is
  copied into the continuation and into every forked thread).  No compatibility of the
  closures with the generator is used, so nothing is asked of the interface.
- **An existing specification implements a first-order operation**:

      theorem lwpI_of_lwp_guarded (he : toVal e = none) :
          lWP e @ s; i; E {{ Q }} ∗ (∀ w, Q w -∗ g (i, E, (w : Expr), Φ)) ⊢ lwpI s J r g (i, E, e, Φ)

  One step of the plain judgment, after which the caller's continuation is available from
  the guarded hypothesis.  With it the obligation of `lwpI_link` for an operation is the
  port's present specification of the function.

### Evidence

- **[T]** A first-order operation with the port's bookkeeping,
  `HeapLang/Examples/InterfaceTrial.lean` (179 lines).  The interface of `Flag.set` has one
  operation, the call at `⊤` with the precondition of `Flag.set_spec` (thread expression,
  carriers, fuel, parent's children, the flag's token and handle) and a continuation from its
  postcondition:

      def setOp (μ : Measure) (X : lwp.Hyp Exp Val GF) : lwp.Hyp Exp Val GF
        | (i, E, e, Φ) => iprop(∃ l G p K k ℓ C,
            ⌜e = hl(v(&Flag.set) #l) ∧ E = ⊤⌝ ∗ setPre μ i l G p K k ℓ C ∗
              (setPost i G p K k C -∗ X (i, E, ((hl_val(#()) : Val) : Exp), Φ)))

  A client `λ x, let v := set x; v` is verified against it with `lwp_step`, `lwp_bind` and
  the other tactics of the port (`client_iface`), linked with `Flag.set_spec` (`link_set`,
  20 lines through `lwpI_of_lwp_guarded`), and gets the plain triple the port would state
  (`client_spec`).  The measure that the port's specifications quantify existentially is a
  parameter of the interface: the client is proved for every `μ`, and linking opens the
  `∃ μ` of `Flag.set_spec` and returns `∃ μ'` with `μ' = 4 + μ`.
- **[T]** A higher-order operation, `HeapLang/Examples/HandoffIface.lean` (461 lines) and
  `HandoffIfaceRecv.lean` (253).  The handoff of §3, with the judgment of the stored task a
  parameter:

      def taskAtX (X : lwp.Hyp Exp Val GF) ℓt μ f a K : IProp GF :=
        iprop(∀ i G p K' C, threadExpr i C hl(v(&f) v(&a)) ∗ … ∗ ⌜K ⊆ K'⌝ -∗
          X (i, ⊤, hl(v(&f) v(&a)), fun rv => …))
      def isTaskX (X) ℓ f a K := ∃ ℓt, ⌜ℓt < ℓ⌝ ∧ ∃ μ, floor rt (taskAtX X ℓt μ f a K)

  1. *The library is proved once, for every family `X`* (`send_specX`: the proof of
     `send_spec`).  Its invariant `handoffInvX X` stores `floor rt (taskAtX X …)` and has rank
     `rt` for every `X`, by instance search.
  2. *The interface carries the task, not the handle.*  `sendIface`'s operation is the call
     `send #b f a` with the precondition of `send_spec` minus `isHandoff`, the task given as
     `isTaskX X` at the family `X` of the continuations.  It is monotone because the floor is
     (`floor_mono`).  It mentions no invariant, so there is no circularity and no rank
     condition.
  3. *The knot is tied at linking*, by taking `X` to be client code:
     `taskJ := lwpI .NotStuck (sendIface rt 20 b ℓ) ⊥ ⊥`, the handle
     `R := isHandoffX rt taskJ b γ ℓ`, and

         theorem taskJ_link : isHandoffX rt (taskJ rt b ℓ) b γ ℓ ∗ taskJ rt b ℓ (i, E, e, Φ) ⊢
             lWP e @ Stuckness.NotStuck; i; E {{ Φ }}

     (`lwpI_link_closed` with `link_sendX`, which is `send_specX` at `X := taskJ`).
  4. *The receiver* either stays a plain specification that links each task it takes out on
     the spot with the handle it holds (`receive_specI`), or is itself an operation
     implemented at linking (`recvIface`, `link_recv`): there the proof of `receive_spec` runs
     at `lWP⟨lwpI ∅ ⊥ g, lwpI ∅ g' g'⟩` with `lwp_coind` unchanged, and the stored task, which
     is client code, is run from the guarded hypothesis under the receiver's context
     (`lwp_run_client_tail`).  The union `sendIface ∪ recvIface` links by `or_elim` of the two
     obligations (`taskH_link`).

  This is the whole mechanism that replaces the class of tasks: *a stored task is the floor
  of client code against the library's interface; it needs no handle, because it calls the
  library through an operation; the library is generic in what "client code" is; linking
  instantiates it.*  A task that must not assume the handle (it does not fit below the rank
  of the invariant that stores the task) never needs to.
- **[P]** The same mechanism with a reentrant library: `Examples/ProgramLogic/Stored/TaskQueueFloor.lean` (a
  queue whose stored tasks put tasks into the same queue, with no class), two queues whose
  tasks call each other (`Examples/ProgramLogic/Static/TaskQueueCompose.lean`), and the algebra of
  implementations (`ProgramLogic/Judgment/Compose.lean`).  Linking: `pwp_link_frame`, `pwp_link`.
- **[T]** A reentrant library: the port's task queue and its reentrant client, up to
  `adequacy` and `liveness_safety` with the port's statements
  (`HeapLang/Examples/TaskQueueIface.lean`, `TaskQueueIfaceClient.lean`).  It has its own
  subsection below.
- **[T]** Liveness through an interface: the ticket lock, a contended client of it, and the
  handoff client, each against an interface and closed to the port's theorems, with measures
  and with budgets.  It has its own subsection below.
- **[T]** All modules of the trial branch build together, with no warning and no `sorry`;
  `lwpI_link`, `client_spec`, `taskJ_link`, `receive_specI`, `link_recv`, `taskH_link`,
  `putTask_specX`, `worker_specX`, `taskQ_link`, `decrReentrant_specI`, `main_spec`,
  `adequacy` and `liveness_safety` of the queue's client depend on `propext`,
  `Classical.choice` and `Quot.sound`.

### The task queue, redone

**[T]** `Lantana/HeapLang/Examples/TaskQueueIface.lean` (629 lines) and
`TaskQueueIfaceClient.lean` (631) on the trial branch: the port's task queue and its
reentrant client, without `Task.lean` and without `putPerm`, up to `adequacy` and
`liveness_safety`.  Both are new files; they import the port's `TaskQueue.lean` and
`TaskQueueClient.lean` for the programs, the layers and the trace specifications only.

1. *The queue over a family.*

       def isTaskX (X) ℓ f a K := ∃ ℓt, ⌜ℓt < ℓ⌝ ∗ ∃ μ, floor r (taskAtX X ℓt μ f a K)
       def taskElemX (X) ℓ v B := ∃ f a, ⌜v = (f, a)⌝ ∗ isTaskX r X ℓ f a B
       def isTaskQueueX (X) ql γ ℓ := isQueue ql γ ℓ (taskElemX r X ℓ)

   The rank and persistence instances are `unfold …; infer_instance`; `Task.fits_isTaskOf`
   and `TaskClass.fits` have no counterpart.  The generic queue (`isQueue` and the
   specifications of `enqueue`, `dequeue`, `init`) is used as it is.
2. *The library, once for every `X`.*  `putTask_specX : ∃ μ, PutSpec r μ` is the port's
   proof, where `PutSpec μ` is the triple of `putTask` for every `X` with the handle
   `isTaskQueueX r X ql γ ℓ`.  The functions that run stored tasks take one hypothesis at the
   Lean level, that a stored judgment runs given the handle:

       def Runs (X) ql γ ℓ : Prop := ∀ i E e Φ,
         isTaskQueueX r X ql γ ℓ ∗ X (i, E, e, Φ) ⊢ lWP e @ Stuckness.NotStuck; i; E {{ Φ }}
       theorem runTask_specX : ∃ μ, ∀ X …, Runs r X ql γ ℓ →
           ⊢ l{{{ … ∗ isTaskQueueX r X ql γ ℓ }}} runTask ql @ i l{{{ … }}}

   and likewise `worker_specX` and `init_specX` (the latter for a family `X ql` that may
   depend on the queue).  Their proofs are the port's.  Where the port obtains the task's
   judgment from the class (`TaskClass.contract`, `putPerm_of_isTaskQueue`), the trial
   eliminates the floor (`imod`) and applies `Runs`: four more lines in each of the two
   branches of `runTask`.
3. *The interface and linking.*  `putIface μp ql ℓ` has one operation, the call
   `putTask ql f a` at `⊤` with the precondition of `putTask` minus the handle, the task
   given as `isTaskX r X ℓ f a B` at the family `X` of the continuations.  Client code is
   `taskQ μp ql ℓ := lwpI .NotStuck (putIface μp ql ℓ) ⊥ ⊥`, and

       theorem taskQ_link (hput : PutSpec r μp) :
           isTaskQueueX r (taskQ r μp ql ℓ) ql γ ℓ ∗ taskQ r μp ql ℓ (i, E, e, Φ) ⊢
             lWP e @ Stuckness.NotStuck; i; E {{ Φ }}
       theorem runs_taskQ (hput : PutSpec r μp) : Runs r (taskQ r μp ql ℓ) ql γ ℓ

   (`lwpI_link_closed` with `link_put`, which is `hput` at `X := taskQ` through
   `lwpI_of_lwp_guarded`; about 85 lines for the interface and its linking together.)  The
   main program stays a plain `lWP`: it calls `init_specX` at `X ql := taskQ μp ql ℓq` with
   `runs_taskQ` and holds the handle; the worker links each task it takes out.  No link of
   the whole program is made.
4. *The reentrant task is one proof*, client code against the interface:

       theorem decrReentrant_specI (μp) : ∃ μ, ∀ ql i G p K k x n C Φ,
           threadExpr i C … ∗ thKids i G ∗ thCarriers i G ∗ ([∗set] g ∈ G, Obl.fuel g 1 μ) ∗
             Par.kids p K ∗ ⌜{k} ⊆ K⌝ ∗ decrRes k x n ∗ (… -∗ Φ #()) ⊢
           taskQ (taskRank GF) μp ql ℓq (i, ⊤, hl(v(&decrReentrant) v(&(vArg ql x n))), Φ)

   It needs neither the handle of the queue nor the queue's ghost state.  The recursive
   `putTask` is the operation (`lwp_base`, then `lwpI_op_apply`), and the task at `n - 1` is
   stored by `imodintro` with nothing cleared: the context holds the obligation's fuel and
   node, the flag's token and the flag's persistent handle, all of rank at most the task
   rank.  The port's `decrReentrant_spec` follows by `taskQ_link`.

   **The coinduction is not the port's.**  An earlier version of this document proposed the
   port's `lwp_coind` at `lWP⟨X, X⟩`.  That fails where the task is stored:

       imodintro: hypothesis IH: iprop(∀ G p K k x n C Φ, … -∗ lWP⟨g, g⟩ … @ i {{ Φ }})
         does not satisfy FitsBelow (taskRank GF)

   and not for want of an instance.  The hypothesis is an Iris proposition about an abstract
   family `g`, so it has no rank; it is at the current thread, while the stored task runs in
   the worker's thread; and it concludes `lWP⟨g, g⟩`, while the operation asks for the task
   over the family of its continuations.  What works is coinduction on `lwpI` itself with the
   hypothesis at the Lean level (`lwpI_cofix`, which is `Lattice.gpaco_cofix`): the
   hypothesis `hl : decrCfgs μ ql ≤ g'` is a fact and not a resource, and it is used under
   the floor (`lwpI_base`, then `hl`).  Each configuration is then proved with the port's
   tactics at `lWP⟨lwpI s J ⊥ g', lwpI s J (g' ⊔ ⊥) (g' ⊔ ⊥)⟩` (`lwp_lwpI_gen_apply`).  This is
   §5, item 2, met in practice.
5. *The measure.*  The port's contract has `∀ μp, ∃ μ`: the task's measure depends on that of
   `putTask`.  Here `μp` is a parameter of the interface, as in `InterfaceTrial.lean`; the
   task is proved for every `μp` with `μ = 100 + (μs + μp)`; the stored task's own measure is
   the `∃ μ` inside `isTaskX`; and `main_spec` instantiates `μp` with the measure it opens
   from `putTask_specX`.
6. *The closing theorems.*  `main_spec` is the port's statement and proof with
   `flagAndQueueX` for `flagAndQueue`.  `main_pre`, `guar_mainRes`, `init`, `adequacy`,
   `safety_adequacy` and `liveness_safety` have textually the port's statements (compared by
   the author).

What would leave the port if these files replaced the present ones: `Task.lean` whole (165
lines: `TaskPred`, `TaskClass`, `taskClass_coind`, `TaskContract`, `isTaskOf`,
`fits_isTaskOf` and the rest); from `TaskQueue.lean`, `putPerm`, `putPerm_anti`,
`queueTasks`, `taskContract_putPerm_mono` and `putPerm_of_isTaskQueue`; from the client,
`decrReentrant_taskAt` and `decrReentrant_mem`.

What it costs, measured (lines of declarations with their docstrings):

- *The size is about equal, not smaller.*  Library: 550 lines against 575 for `Task.lean`
  and the corresponding declarations of `TaskQueue.lean`, the interface and linking
  included.  Client: 559 against 492.  The reentrant task: `decrCfgs` and
  `decrReentrant_specI` take 149 lines against 118 for `decrReentrant_spec_putPerm`,
  `decrReentrant_taskAt` and `decrReentrant_mem`, and `decrReentrant_spec` 35 against 30.
  About 25 of the extra lines pack and unpack the family of configurations `decrCfgs`.  An
  indexed form of the coinduction lemma, as the prototype's `gwp_cofix_indexed` (§5), takes
  the index and the precondition directly and would remove them (**[A]**; not ported).
- *Statements that changed.*  `decrReentrant_spec` takes `(μp) (hput : PutSpec … μp)`.  The
  handle is `isTaskQueueX r (taskQ r μp ql ℓ) ql γ ℓ`, which names the queue twice and
  mentions the measure of `putTask`.  `flagAndQueueX` has one more `∃ μp`, hence one more
  `guar_exists_ghost` in its guarantee.  `runTask_specX`, `worker_specX` and `init_specX`
  carry the premise `Runs`.
- *Friction.*  `dsimp only [putIface, putOp]` also unfolds the interface inside the family
  of the continuations, so a `rfl` lemma (`putIface_op`) rewrites the outer `.op` only.
  `imod` on a floor needs `NoStepIndex.Tower.FloorModality` imported; `Interface.lean` does
  not re-export it.  Twice an `unfold` is needed before `iframe` or `iexact`, where a
  program constant is compared with its unfolding.

So on this example the gain of the proposal is not in lines.  It is in what is no longer
there: the class of tasks, a greatest fixed point of predicates at the meta level with its
own monotonicity, fitting and membership lemmas, is replaced by the judgment's own
coinduction and one linking theorem; the queue's stored task and the handoff's (§3) are the
same notion; and the rank of a stored task is found by instance search.  And it is in what
becomes expressible:

- **[A]** Two queues whose tasks put into each other *link*: the union of the two interfaces,
  with no condition between their ranks beyond those of the stored resources.  **[P]**
  `Examples/ProgramLogic/Static/TaskQueueCompose.lean` (`queue_link_union`); not tried on the port.

### What an interface does not remove: the order of creation

A queue that stores judgments fixes the family of its stored tasks when its invariant is
allocated (`init_specX` takes `X ql`), and the body of an invariant never changes.  So
everything a stored task may call through an interface must be nameable when the queue is
created.  Two queues whose tasks put into each other link, but they cannot both come from
`init`: the first would be allocated at a family that names the second.  The prototype's
`Examples/ProgramLogic/Static/TaskQueueCompose.lean` says this of its own queues, and it holds for the trial's.
The same cause forbids a stored task to take the lock that protects it through that lock's
interface: the lock's resource would occur to the left of a wand in its own definition, and
no definition closes that circle (**[P]** `Examples/Model/Basics/NegativeFixpoint.lean`, `curry`,
`no_negative_fixpoint`).

The remedy keeps the judgment out of the resource.  The queue stores a *token* of a code
table with the first-order precondition of the call; the table, a static interface, holds the
judgments.  Then the queue is a first-order data structure used by its handle: it has no
interface of its own and no link, its rank is that of the preconditions whatever code the
tokens name, and a stored task may hold the handle of the queue that stores it.

- **[P]** `Examples/ProgramLogic/Tokens/TokenQueue.lean`: `put_spec` and `take_spec` hold against every
  interface; `runTask_spec`, `worker_spec` and `init_spec` ask only that the interface contain
  the table's.
- **[P]** `Examples/ProgramLogic/Tokens/TokenQueueClient.lean`, `mainT_safe`: a stored task takes the lock that
  protects its queue, and a lock created after the queue and its running worker.
- **[P]** `Examples/ProgramLogic/Tokens/TokenQueueTwo.lean`, `mainTwo_safe`: two queues from `init`, one after the
  other, whose tasks put into each other.
- **[P]** `Examples/ProgramLogic/Tokens/SavedFn.lean`, `TokenQueueSaved.lean`, `Submit.lean`: with the table of
  saved predicates each task declares its own specification where it is created
  (`isFn s γ f Φ Ψ`, a persistent triple over the floors of arbitrary predicates, of rank
  `s + 1` whatever the code), so a program writes no table of preconditions, and a library
  above the queue is generic in its client's specification (`Submit.spec`).

A task registered before the program runs holds no handle that the program creates, and the
queue's handle does not fit in a stored precondition.  So a task written as a value that
receives its queue as an argument (the port's `decr`) is not a token task with its text
unchanged: with tokens it is a closure created after the queue, whose body is proved with the
handle in the context; with an interface it stays a value.

This follows an independent evaluation of the interface technique, whose probes were
brought onto the prototype's present judgment (the evaluation's branch has been removed; what
it showed is in the prototype's files named above and in its `README.md`).  It was not tried on the port.  There the
code table would be one more interface for `lwpI`.  What speaks for it: the precondition of a
task in the port (its thread expression, fuel and obligations) is first-order already.  What
is open: the table stores bodies persistently, so a task that owns resources carries them in
its precondition, of a rank below the queue's.

**Call by handle.**  The trial's Lean-level hypotheses `PutSpec` and `Runs` say that an
operation is callable given a handle.  The prototype now has this notion once:
`CallSpec.Callable C S d J T R` is the rule of a call of `C` from a persistent handle `R` at
the masks that contain the names `T`, and an interface that contains `C` gives it as well
(`ProgramLogic/Judgment/Call.lean`: `Callable.of_sub`, `Callable.of_closed`).  A library built on another
states its operations once from it.  **[P]** `Examples/ProgramLogic/Library/LockedQueue.lean`,
`Examples/ProgramLogic/Library/TaskQueue.lean`: the queue is the lock library's client; `put` and `take` are proved
once from a callable lock, for any element predicate (`LockedQueue.gwp_put`, `gwp_take`; the
shape of the port's generic `isQueue ql γ ℓ` over an element predicate), and the storing
queue, the floor queue and the token queue are that queue at a judgment, a floor and a token
(`put_spec_of_callable`, `take_spec_of_callable` for the first).  The queue is linked with the lock in
one step by the lock's handle (`queue_implements`, `queue_link`) or in two with the lock in
the residual interface (`queue_implements_iface`, `queue_link_two`).  For the port this is a
way to state `putTask` and the functions that run tasks once, for the plain and the
interface-carrying handle alike (**[A]**; not tried).

Floors and tokens do not exclude each other.  Code that uses only what has a rank at most
that of its store is stored as a floor, with no table (§3); a token is for code that
re-enters a structure of its own rank or above.

### Liveness through an interface

**[T]** Three clients whose liveness theorem depends on what happens behind an interface,
each in the measure tree and in the budget tree, closed to the port's theorems.  Eleven new
files on the trial branch (4,616 lines), no existing file changed; every closed theorem
depends on `propext`, `Classical.choice` and `Quot.sound`.

1. *A lock.*  `HeapLang/Examples/TicketLock2Iface.lean`: `init`, `acquire` and `release` of
   the port's ticket lock are three operations whose preconditions and postconditions are
   those of the port's specifications (`initOp`, `acquireOp`, `releaseOp`,
   `lockIface μi μa μr`, `lockX μi μa μr := lwpI .NotStuck (lockIface μi μa μr) ⊥ ⊥`).
   `LockSpec μi μa μr` is the conjunction of the three triples; `link_lock` implements the
   interface from it, and `lockX_link : LockSpec μi μa μr → lockX μi μa μr (i, E, e, Φ) ⊢
   lWP e @ …`.  The port's client is proved against the interface alone (`main_specX`,
   `TicketLock2IfaceClient.lean`) and linked; `main_spec`, `main_pre`,
   `ticketLockClient_adequacy`, `ticketLockClient_safety_adequacy` and
   `ticketLockClient_liveness_safety` are the port's statements character for character
   (compared by a script and by `rfl`).
2. *A thread that waits, inside an operation, on another thread.*
   `TicketLock2IfaceContended.lean`: `main` forks a worker that acquires and releases the
   lock, and acquires and releases it itself (`worker_specX`, `main_specX`;
   `contendedClient_adequacy`, `contendedClient_safety_adequacy`,
   `contendedClient_liveness_safety`, stated as the port states its clients': `main` returns
   `42` under fair scheduling, and the lock is starvation free).  The interface of (1) is
   used unchanged.
3. *A blocking receiver and a stored task.*  `HandoffIfaceClient.lean`: the port's handoff
   client through the interface of `send` and `receive` of this section (the forked receiver
   blocks in the operation `receive`; the task `set x` is client code).  `adequacy`,
   `safety_adequacy` and `liveness_safety` are the port's statements (by `rfl`); `main_spec`
   differs from the port's in the handoff of one commitment, which is the handle over client
   tasks.

The budget versions are `Budget/HeapLang/Examples/TicketLock2Iface.lean`,
`TicketLock2IfaceClient.lean`, `TicketLock2IfaceContended.lean`, `HandoffIface.lean` and
`HandoffIfaceClient.lean`; their closed theorems are the port's budgeted statements (by
`rfl`).

What they show.

- *What crosses the interface is what the port's triple states, whether or not the caller
  waits.*  A caller of `acquire` passes its bill of obligations `G`, fuel for the bill at the
  layer `ℓ +ₕ aleph` above the lock's level, a fraction of the level and the handle; it gets
  them back with the unlock obligation `κu` and its fuel.  The obligation that a waiter waits
  on is the holder's `κu`: the lock's invariant registers it, and it appears in no client.
  The wait is `TicketLock2.acquire_spin`, inside the implementation, reached only at linking
  (`link_acquire`); in the client the contended call is the same application of
  `acquire_specX` as the uncontended one.  The worker calls `acquire` with the empty bill
  and no fuel.  In the handoff client the receiver's spin uses no fact about the sender (each
  pass discharges its inbox and opens a new one); what `main` waits for crosses `send`: the
  obligation of the task goes in with its fuel, and the postcondition says only that it has
  left the sender.
- *Measures are parameters of an interface; depths are constants.*  The port's
  specifications hide their measures behind `∃`, so a client against the interface is proved
  for all measures (`main_specX μi μa μr`, with its own fuel at `100 + μi + μa + μr`), and
  linking opens the `∃` (`lockSpec_exists`).  With budgets an operation asks a unit at a
  depth; depths are public constants (`lockSpec : LockSpec initDepth acquireDepth
  releaseDepth`, with no `∃`), an implementation at or below the depths of the interface
  links (`LockSpec.mono`, `lockX_link_le`; `HandoffSpec.mono`, `handoffX_link_le`), and the
  layer condition `ℓ + ω ≤ L` stays in the precondition.  The budget tactics (`gas_step`,
  `gas_unit`) work unchanged on a goal `lWP⟨X, X⟩`: budgets need no interface form of their
  own.
- *An interface does not carry a guarantee, and a bundle next to it does.*  The progress
  argument of each client uses the interface only.  One conjunct of each closed theorem is a
  trace property of the library (starvation freedom of the lock; "the cell holds `NONE` or a
  task" for the handoff), and it comes from the guarantee of the handle
  (`guarOf_isFairLock`, `guarOf_isHandoff`), which the interface does not mention.
  `TicketLock2IfaceExport.lean` states what a client may see of a lock, `LockPreds` (its type
  of names, `handle`, `token`, `level`, the offset `above` that stands for `aleph`, and four
  laws: the rank of the handle, its persistence, the persistence of a discarded level, and
  `level_persist`), the specifications over it, and

      def LockExport : Prop :=
        (∃ μi μa μr : Measure, LockSpec L μi μa μr) ∧
          ∀ (tl : Val) (γ : L.Name) (R : IProp GF) (r : GF.I) [HasRank R r],
            ⊢ L.handle tl γ R ⊨ₜ fairLockTrSpec tl

  The ticket lock provides it (`ticketLock_export`).  The contended client is proved from
  `SomeLockExport` alone (`TicketLock2IfaceContendedExport.lean`:
  `contendedClient_adequacy_of` and its two companions): it names the three functions of the
  lock, `fairLockTrSpec` and `fairLock_starvationFree`, and nothing of the handle, the token,
  the level or the specifications; at the ticket lock its theorems are those of (2) by
  `rfl`.  Besides specifications and guarantee the bundle needs the rank of the handle (for
  the commitment that a lock exists, and for adequacy) and persistence with the discard rule
  (for two threads to share the lock).  It is stated under the instances that adequacy
  chooses, with the lock existential inside, because the lock's predicates depend on
  `HeapGS`, which adequacy builds.
- *Cost.*  The clients' proofs are the port's with the triples of the interface in place of
  the port's: 103 lines and 15 of linking against 104 for the lock (94 and 13 against 92
  with budgets), about 125 and 45 for the contended client and its worker, about 190 and 47
  against 204 for the handoff (210 and 17 against 200 with budgets).  The library pays once:
  about 300 lines for the interface of the lock, 431 for the bundle, 310 for the budget
  interface of the handoff.
- *What the budget tree lacks.*  The budget handoff stores a task as a persistent judgment
  below a rank (`lwpCutReg rt`), and there is no judgment against an interface below a rank.
  So in the budget trial the tasks stay the port's, and the handle sits in the preconditions
  of the operations (linking with `R = emp`).  A budget library whose stored tasks are client
  code against its own interface, which is what this section does for the measure tree,
  needs a stored judgment against an interface (in the measure trial, the floor of
  `taskAtX X`) and was not built.

### Should `lWP` itself take the parameter?

The trial recommends the second judgment, and so does this document.  With `lwpI` next to
`lWP` nothing existing changes: `lWP` is `lwpI` at `∅` (`lwpI_empty`), clients use the
existing tactics, and only code that calls an operation or implements one sees the new
name.  Putting the parameter into `lWP` changes its definition, the statement of every rule,
the notation, and the goal recognizers of the two proof-mode files, and the rules that
unfold would have to be restricted to `∅` or be given a law on the interface (weak
compatibility of the closures with it, §2.2), which the trial did not examine.  The budget
tree has no generator or closure of its own (**[S]**: it is resources and tactics over the
same `lWP⟨r, g⟩`), so the construction is not repeated there.

### Not established

- The replacement in place.  The trial's queue stands next to the port's and imports it for
  the programs; `Task.lean` is still in the tree.  `TaskQueueFlagStableClient.lean`, the
  budget copies, and two queues whose tasks put into each other were not done.
- The frame rules of `lwpI` (same proofs as the port's; not written) and an indexed form of
  `lwpI_cofix`.
- The trial's operations are stated at the mask `⊤`, and their measures are fixed or
  parameters (20 for `send`, 10 for `receive`, a parameter for `set` and for `putTask`).  The form of linking in which the
  implementation is asked only at masks that contain the library's namespace (`pwp_link` of
  the prototype, with monotonicity of the interface in the mask) was not ported; an
  operation that states its mask does not need it.
- An implementation must take a step before it uses the client's continuation (the guarded
  hypothesis); a library function that returns without a step cannot be an operation.  None
  was met.
- Liveness across an interface, beyond the subsection above: a budget library whose stored
  tasks are client code (the budget task queue), which needs a stored form of `lwpI`; a
  guarantee stated in the interface itself and not in a bundle next to it; more than one
  lock, or a lock taken while another is held (the layers of two libraries in one client);
  and an operation whose progress needs an obligation of the *caller* that the caller
  discharges only after the call returns.

## 5. Proposal 3: one closure, one coinduction lemma

**[S]** The port's library has a pilot of the judgment up to a closure,
`Program/GWeakestPre.lean` (559 lines: `bindClo`, `weakenClo`, `fupdClo`, `gwp`, its rules
and proof-mode instances) with `Examples/TraverseCoind.lean`, and Lantana does not use it:
`Lantana/ProgramLogic/WeakestPre.lean` repeats the construction with its own closures.  The
HeapLang tactics of the library try the `gwp` lemmas before the `wp` lemmas because an
`IntoWand` instance from the plain judgment would otherwise apply to a `gwp` goal and drop
its hypotheses.

**[S]** Coinduction is proved three times with the same `gpaco_cofix` argument, each time as
an internal statement `□ (∀ g', … -∗ …) ⊢ ∀ x, I x -∗ lWP⟨r, g⟩ …` whose proof starts by
abstracting the persistent context: `lwp_coind_gen` (45 lines) and `lwp_coind_le` (43) in
`ProgramLogic/WeakestPre.lean`, `lwp_coind_gen_le` in `ProgramLogic/Coind.lean`.  They differ
in whether `g ≤ g'` is given as `□ (∀ a, g a -∗ g' a)` or as the pure fact `⌜g ≤ g'⌝`, and in
whether the thread and the mask vary with the index.

Proposals:

1. **One judgment in the library.**  Replace the pilot by the prototype's
   `ProgramLogic/Judgment/WeakestPre.lean`, in which the plain judgment *is* the judgment up to the closure
   (`pwp S d J X := gwp S d J ⊥ X`, an abbreviation), so there is one set of rules and no
   ordering between two.  **[P]** In the prototype the libraries of the program logic and
   the 56 examples of programs build on it.
2. **State coinduction once, as a Lean-level rule**, and derive the internal forms from it.
   **[P]** `ProgramLogic/Judgment/Judgment.lean`:

       theorem gwp_cofix {l : Config → PROP}
           (h : ∀ g', (∀ a, g a ⊢ g' a) → (∀ a, l a ⊢ g' a) → ∀ a, l a ⊢ gwp S d J r g' a.1 a.2.1 a.2.2) :
           l (E, e, Φ) ⊢ gwp S d J r g E e Φ                    -- Lattice.gpaco_cofix, 3 lines
       theorem gwp_cofix_indexed {A} {I : A → PROP} {E e Φ}
           (h : ∀ g', (∀ a, g a ⊢ g' a) → (∀ x, I x ⊢ g' (E x, e x, Φ x)) →
             ∀ x, I x ⊢ gwp S d J r g' (E x) (e x) (Φ x))
           (x : A) : I x ⊢ gwp S d J r g (E x) (e x) (Φ x)       -- from gwp_cofix, 10 lines

   The internal form (`gwp_coind`, the statement of the port's `lwp_coind_gen`) is
   `gwp_cofix_indexed` at the family `fun x => □ P ∗ I x`; the variant with `⌜g ≤ g'⌝` is the
   same derivation with `hg` used as a fact.  In the port this is one lemma of the size of
   `gwp_cofix` and three derivations.  **[T]** `Interface.lean` does it for `lwpI`:
   `lwpI_cofix` is `Lattice.gpaco_cofix` (one line), and the internal `lwpI_coind_le` is
   derived from it in 30 lines.

   The Lean-level form is the better primitive for a second reason: it survives the
   introduction of a floor (§3).  An Iris hypothesis about an abstract family `g'` has no
   rank, so `imodintro` on a floor would refuse it; a Lean hypothesis is not in the context.
   **[P]** `Examples/ProgramLogic/Stored/TaskQueueFloor.lean`, `pwp_workerF`: the worker loop is proved by
   `gwp_cofix_indexed` in 20 lines, where the earlier version needed a named hypothesis
   family and a separate lemma about it.  **[T]** The task queue of §4 met this on the port:
   under the port's internal `lwp_coind` the reentrant task cannot be stored (`imodintro`
   refuses the coinduction hypothesis), and under `lwpI_cofix` it is.
3. **Recursion under an evaluation context needs nothing more.**  Bind is in the closure, so
   it holds at any hypotheses, and after a step the guarded hypothesis is usable under any
   context (`gwp_bind` at `gwp g g`, then `gwp_base`).  **[P]**
   `Examples/ProgramLogic/Stored/StoredCodeFloor.lean`, `sumTo_spec`: the specification of
   `rec f n := if n ≤ 0 then 0 else n + f (n - 1)`, stored as a floor, in 30 lines; the
   recursive call under `n + □` is closed by the hypothesis.  The port has this already
   (`lwp_bind` at `lWP⟨r, g⟩`); it is recorded here because the prototype's earlier judgment
   did not, and the examples that worked around it are a measure of what the closure buys.
4. `lwpCut` and `lwpCutReg` duplicate rules, tactics, rank lemmas and lifts; proposal 1
   removes both.

## 6. Proposal 4: ranks in statements

The port's friction with ranks, **[S]**: 409 `HasRank` instance declarations (265 of them
`unfold X; infer_instance`), 90 literals `⟨X, HasRank.fits…⟩`, instance binders inside
propositions that cause 240 `%inferInstance` (on 108 lines), 18
`set_option synthInstance.maxSize`, and rank hypotheses on the guarantee rules (65 mentions
of `RankLe` in `Trace/`).

### 6.1 Quantify over all propositions and take the floor

A definition that quantifies over the propositions of a rank, `∃ P : IPropAt GF s, … P.1 …`
or `∀ P (_ : HasRank P s), …`, can quantify over all propositions and use `floor s P`
instead: `floor s P` fits at `s` whatever `P` is, and equals `P` when `P` fits
(**[P]** `floor_of_fits`).  The user who has a `P` that fits gives it by `iexact`
(**[P]** `fromAssumption_into_floor`: a hypothesis that fits below `s` proves its own floor,
by instance search) and no pair `⟨P, proof⟩` is written.

Where the subtype is there only to give a *guarantee* its rank, no floor is needed: the
guarantee takes the rank as an argument (§6.2), and the quantifier ranges over all
propositions.  **[T]** the adequacy premise (`lwp_adequacy_temporal_si_late_at`) and
`guarAt_packed`.

Where the subtype is there because the proposition is *stored* (`inv N P.1` asks
`[HasRank P r]`), the floor is the candidate.  **[A]**, by reading:

- `isTask` (§3): done on the trial branch, **[T]**; the subtype disappears altogether.
- `regEntryInterp (.always s N G) := ∃ P : {P // Fits s P}, inv N P.1 ∗ (P.1 ⊨ₜ G)` and
  `alwaysIGuar`: `∃ P, inv N (floor s P) ∗ (floor s P ⊨ₜ[s] G)`.  The second trial left these
  as they are.
- the rules whose statement quantifies instances inside a proposition, such as
  `untilI_alloc` with `(r r' m : GF.I) (_ : HasRank P r) (_ : HasRank Q r')
  (_ : RankEq (Rank.max r r') m) (_ : InDomain GF m)`: stated for `floor r P` and
  `floor r' Q` they need no instance argument, and proposal 1 removes the last binder.

### 6.2 A guarantee at one explicit rank

**[S]** `guar (P) {s} [HasRank P s] (G)` ends in `recordAt s G n`, with `s` the rank that
instance search found for `P`.  So the meaning of `P ⊨ₜ G` depends on which instance is
found (`HasRank` gives an upper bound, not the least rank), and every structural rule has to
relate the ranks of its parts:

    theorem guar_sep {r r' t : GF.I} [HasRank P r] [HasRank Q r'] [HasRank iprop(P ∗ Q) t]
        (h₁ : r ≤ t) (h₂ : r' ≤ t) : (P ⊨ₜ G₁) ⊢ (Q ⊨ₜ G₂) -∗ iprop(P ∗ Q) ⊨ₜ (G₁ ∧ₜ G₂)

**[T]** The guarantee can carry its rank instead (`Lantana/Trace/GuaranteeAt.lean` on the
trial branch; new files only, no existing file is changed):

    def guarAt (s : GF.I) (P : IProp GF) (G : TrProp …) : IProp GF :=
      iprop(□ ∀ h n σ tp m i Ω W FW tc crashed,
        historyInterp h n σ tp ∗ modelInterp m i Ω W FW n tc crashed ∗ P -∗ recordAt s G n)
    scoped notation:25 P:26 " ⊨ₜ[" s "] " G:26 => guarAt s P G

    theorem guar_eq_guarAt (P) {s} [HasRank P s] (G) : (P ⊨ₜ G) = (P ⊨ₜ[s] G) := rfl
    theorem guarAt_mono_rank (hst : s ≤ t) : (P ⊨ₜ[s] G) ⊢ P ⊨ₜ[t] G

The port's guarantee is this one at the rank found for `P`, by `rfl`.  What the trial
established:

- **Every structural rule holds at one rank with no side condition and no rank instance**:
  `guarAt_weaken`, `guarAt_mono`, `guarAt_of_entails`, `guarAt_true`, `guarAt_false`,
  `guarAt_pure`, `guarAt_and`, `guarAt_sep`, `guarAt_or`, `guarAt_until_now`, `guarAt_forall`,
  `guarAt_exists`, `guarAt_exists_ghost`, `guarAt_persistently`, `guarAt_or_excl`,
  `guarAt_imp_weaken`, `guarAt_imp`, the three big operators, and

      theorem guarAt_sep : (P ⊨ₜ[s] G₁) ⊢ (Q ⊨ₜ[s] G₂) -∗ iprop(P ∗ Q) ⊨ₜ[s] (G₁ ∧ₜ G₂)
      theorem guarAt_packed (s G) : ⊢ iprop(∃ P : IProp GF, P ∗ (P ⊨ₜ[s] G)) ⊨ₜ[s] G

  The second quantifies over all propositions: the port's `guar_packed` needs the subtype
  `{P // Fits s P}` and `StateInterpRank` only to state the rank of the guarantee.
- **The state rules need no condition either** (`guarAt_stateEvents`, `guarAt_stateEventsFact`,
  `guarAt_state`, `guarAt_stateFact`, `guarAt_imp_stateEvents`, `guarAt_imp_state`).  The
  earlier draft of this document expected a `FitsBelow s P` there; that was wrong.  Their
  record is introduced from the history's lower bound, which has rank zero, and `P` only
  supplies a pure fact.
- **A rank is compared only where a registry entry is read**: `guarAt_alwaysIGuar`,
  `guarAt_alwaysI_valid`, `guarAt_alwaysIAs_valid` ask that the rank of the stored content be
  below the rank of the record (`s < t`).  It is a condition on the content, not on the
  formula, so the rank of `alwaysI …` and `StateInterpRank` are not needed.
- **The port's rules are corollaries** (namespace `GuarAtCorollary`, with the port's exact
  statements): `guar_sep`, `guar_and`, `guar_or`, `guar_mono` are one term each,
  `(guarAt_mono_rank h₁).trans (guarAt_sep.trans (wand_mono (guarAt_mono_rank h₂) .rfl))`;
  `guar_mono_rank`, with its two explicit instances, is `guarAt_mono_rank hst`;
  `guar_forall`, `guar_stateEvents`, `guar_canon` are the explicit-rank rules themselves.
- **The inference classes thread one rank** (`Trace/GuaranteeAtInfer.lean`):
  `class GuarOfAt (s) (P) (G : outParam _)`, `class IntoGuarAt (s) (P) (G)`.  The structural
  instances take the instances of their parts and nothing else.  Rank arguments remain on the
  leaves: `guarOfAt_alwaysIGuar`, `guarOfAt_alwaysI` and their `IntoGuarAt` forms
  (`[HasRank P r] [RankLe (Rank.succ r) s]`), and `intoGuarAt_canon`
  (`[HasRank P r] [RankLe r s]`).  By the trial's count the port's `GuaranteeInfer.lean` has
  45 instances with 94 `HasRank`, 43 `RankLe` and 4 `RankEq` arguments; the new file has 36
  instances with 5, 5 and 0 (the until, finally and `untilIDone` leaves and the `alwaysIAs`
  instance were not ported).
- **The handoff** (`HeapLang/Examples/HandoffGuarAt.lean`).  The port proves the invariant's
  guarantee with `set_option synthInstance.maxSize 1024`.  At an explicit rank it holds at
  every rank and is found at the default size:

      theorem guarAt_handoffInv (s : GF.I) (b γd ℓ) :
          ⊢ handoffInv rt b γd ℓ ⊨ₜ[s] handoffInvTrSpec b := by
        unfold handoffInv handoffInvTrSpec
        exact IntoGuarAt.into_guar
      theorem guarAt_isHandoff {s : GF.I} [RankLe (Rank.succ rt) s] (b γ ℓ) :
          ⊢ isHandoff rt b γ ℓ ⊨ₜ[s] □ₜ handoffInvTrSpec b
      theorem guarAt_exists_isHandoff :
          ⊢ iprop(∃ b γ ℓ, isHandoff rt b γ ℓ) ⊨ₜ[Rank.succ rt] (∃ₜ b, □ₜ handoffInvTrSpec b) :=
        GuarOfAt.guar_of

  The port's three statements follow (two by `rfl`-level `example`s, and
  `exact IntoGuarAt.into_guar` also proves the port's statement of the first directly).
- **Storing a guarantee.**  `guarAt s P G` fits at `s` when `P` does
  (`guarAt_hasRank … [FitsBelow s P] : HasRank (P ⊨ₜ[s] G) s`); this is the one place where
  the rank of `P` matters.
- **Adequacy** (`Trace/Adequacy/TemporalAt.lean`).  `lwp_adequacy_internal_at` and
  `lwp_adequacy_temporal_si_late_at` are the port's theorems with the premise

      ∃ (s : GF.I) (P : IProp GF), (P ⊨ₜ[s] G) ∗ P ∗ (P -∗ |={⊤}=>m …)

  in place of `∃ (s : GF.I) (P : IPropAt GF s), (P.1 ⊨ₜ G) ∗ P.1 ∗ …`.  The proof never uses
  that `P` fits; the port's premise implies the new one (`premise_of_premiseAt`).
- **The canonical property** takes the rank as an argument (`TrProp.canonAt s Q`,
  `TrProp.canon_eq_canonAt` by `rfl`, `guarAt_canon`, `guarAt_canon_complete`), and is
  antitone in it (`TrProp.canonAt_anti`).

What stays as it is: `regEntryInterp` and `alwaysIGuar` keep `∃ P : IPropAt GF s, inv N P.1 ∗ …`,
because `inv` takes `[HasRank P r]` and a registry entry needs a rank.  The subtype is there
for the storage, not for the guarantee (§6.1 proposes the floor for the storage).

What it costs: statements name a rank (`⊨ₜ[s]`; `P ⊨ₜ G` can remain as the form at the rank
found); the rank instance of a guarantee needs a `FitsBelow` search; and `guarAt s P G` for a
`P` above `s` is well-formed but cannot be stored at `s`.

**Recommendation.**  Make `guarAt` the primitive of the trace layer and state the rules at one
rank; keep `P ⊨ₜ G` as notation for `guarAt` at the rank found; replace `GuarOf`/`IntoGuar` by
the explicit-rank classes; drop `IPropAt` from the adequacy premise.

### 6.3 Rank comparison and definitions

- **[P]** `Model/Tower/RankLe.lean` has the class `RankLe` (reflexivity, zero, successor on the
  right, successor on both sides, maximum on the left and on the right; no transitivity, so
  search terminates) and `FitsBelow`.  The port has a `RankLe` of its own in
  `Trace/GuaranteeRules.lean` (reflexivity, zero, successor on the right, the two injections
  into a maximum; it lacks the instances for a successor on both sides and for a maximum on
  the left).  **[T]** Two classes of that name
  are ambiguous in a file that opens both namespaces, so the trial branch names the
  library's class `RankLeq`.  One class in the library, exported into Lantana as `HasRank` and
  `RankEq` are, serves both uses and removes the renaming.  On `Nat`, `decide` cannot be used
  inside instance search (**[P]** the note in `RankLe.lean`); structural instances work, and
  the ranks that occur in the port's examples are closed `Rank.succ` chains over `Rank.zero`
  at an abstract `GF.I`, which the structural instances decide.
- **[A]** 265 instances are `unfold X; infer_instance`.  Where a definition is a plain
  combination of ranked parts, making it an `abbrev` (or reducible) lets instance search see
  through it, as it does for the body of the queue's invariant in
  `Examples/ProgramLogic/Stored/TaskQueueFloor.lean`.  Where it must stay opaque for the proof mode, a one-line
  macro that generates the instance would remove the repetition.

## 7. Proposal 5: instances known in a scope

This answers a question that the port has not met yet and will meet with any library whose
instances are created at run time and protect resources of the rank of their users (a lock
protecting a queue of tasks that take that lock).  In the tower a handle for such an
instance cannot be a proposition usable by that code (**[P]** `exists_not_entry`,
`Examples/Model/Tokens/NoUniversalTable.lean`: no table of propositions of a level contains all of them).
The prototype had three partial answers (a per-instance interface fixed for a whole proof, a
static table, handles indexed by propositions of a table).  The general answer adds nothing
to the judgment:

- **[P]** `Model/Scoped/Instance.lean`: the registry and the heap lift to `MonPred I PROP` by
  embedding every atom; world satisfaction and the masked update are computed pointwise
  (`wsat_liftDec`, `monPred_at_fupd_liftDec`).  `ProgramLogic/Scoped/Instance.lean`: the
  program interface lifts the same way, and a closed lifted judgment is a closed base judgment
  and conversely (`monPred_at_pwp_closed`, `pwp_embed_closed`).
- **[P]** `Examples/ProgramLogic/Scoped/LockScoped.lean`: scopes are lists of pairs `(l, P)`; `knows l P` is
  persistent; one static interface `lockScopedIface s` serves every lock:

      pwp_newLock_scoped (hP : Fits s P) : ⎡P⎤ ∗ (∀ l, knows l P -∗ Φ l) ⊢ pwp S d J X E (newLock #()) Φ
      pwp_acquire_scoped : knows l P ∗ (⎡P⎤ -∗ Φ #()) ⊢ pwp S d J X E (acquire l) Φ
      pwp_release_scoped : knows l P ∗ ⎡P⎤ ∗ Φ #() ⊢ pwp S d J X E (release l) Φ

  Clients: a function that creates a lock, called twice under bind (`twoCounters_spec`); a
  lock handed to forked threads (`mainFork_spec`); unboundedly many locks, by coinduction
  (`spawner_spec`).  The interpretation in the base logic, `pwp_scoped_link`, extends the
  scope at each `newLock` with a real lock invariant; closed safety `mainFork_safe`,
  `mainSpawn_safe`.
- **The boundary** (**[P]** `not_objective_knows`): `knows l P` is not objective.  It flows to
  the continuation and to forked threads, and it cannot be put in an invariant or in a
  stored task, which hold objective propositions.  This is the restriction of view-indexed
  logics for weak memory, for the same reason.  Knowledge that must cross storage goes
  through a static interface with tokens, as before.

For the port this is a direction, not a change.  It works in the prototype because the
judgment there is generic in its logic (any `BI` with the registry, heap and program
interfaces), so it can be instantiated at monotone predicates.  The port's `lWP` is defined
over `IProp GF` (**[S]**), with its model update, fuel and obligations; to follow, the
program logic would first have to be stated over an abstract logic with those as
interfaces.  That was not examined.  What the port can take from it today is the negative
result and its boundary: a handle for an instance whose resource has the rank of its users
is not a proposition of the tower, an interface (§4) gives the calls without the handle, and
what a scope adds is only the handle as a first-class proposition outside storage.

## 8. Proposal 6: ranks in their own universe

**[S]** The closed worlds have ranks `ULift.{2} Nat` because the tower declares ranks, base
and labels in one universe (`variable {I : Type u} … (B : Type u) (U : Type u → Type u)`)
and the fuel camera is in `Type 2`.  No definition forces `I` into the universe of `B`: the
carrier `Rank.lt_wf.fix (C := fun _ => Type u) …` puts no constraint on the universe of `I`,
and `Below` only needs the universes of `I` and `B` to be at most that of the carriers.
With `I : Type v`, `B : Type u` and carriers in `Type (max u v)`, ranks could be `Nat`.

**[P]** The prototype's tower is stated this way (`Model/Tower/World.lean`: `I : Type u`,
`B : Type v`, `U : Type (max u v) → Type (max u v)`).  The change was to the `variable` lines
of 25 files of `Tower/` (since divided among `Model/`, `ProgramLogic/` and the examples).
Elaboration with `max` levels needed three things: one explicit universe argument at a use
site whose statement leaves the universe open (`Examples/Model/Labels/Saved.lean`,
`AuthPtr.mprop_alloc`); binders in one universe on the two instances whose only argument is
the constructor of labels, because instance search does not solve `max ?u ?v =?= w`; and the
argument type of a saved predicate in `Type (max u v)`.  No statement of what is now
`ProgramLogic/Judgment/`, `Model/Inv/`, `Model/Logic/` or the logic of scopes changed.  With
it, a HeapLang program is verified at ordinal ranks (ordinals in `Type 1`, the heap in
`Type`) and closed by adequacy (`Examples/ProgramLogic/Basics/OrdinalHeap.lean`,
`counterProg_safe`), which one universe did not allow.

On the port this was not tried.  The change is to the `variable` lines of about 34 files of
the library and to `WorldSig`.  The gain is `NatRank`, its `OfNat`, `Decidable`, `Add` and
`Max` instances, `RankEq.max_ulift_nat` and `Rank.max_eq_ulift_nat_max`.  The cameras stay
lifted (`ElemG.ofEqLift`): a signature is one family in one universe.  The port's question 4
recommends keeping one universe.  The prototype shows that the change is mechanical where
the signature is not involved; the value for the port is still low, and the item is listed
for completeness.

## 9. Findings in the port's sources

Independent of the proposals.  All **[S]**.

**Duplicates.**

- `gfp_bientails_lattice_gfp` (`Program/GWeakestPre.lean`) and `lattice_gfp_eq_gfp`
  (`Tower/Descent.lean`).
- `fupd_pure_forall` (`Inv/Plain.lean`) and `fupd_forall_pure` (`Tower/Registry.lean`).  In
  the prototype only the first remains.
- `pi_le_iff_entails` and `pi_le_iff` (`Fixpoint/Lattice.lean`).
- Two `InDomain` classes (library and Lantana) with a bridge used once; two notions of "full
  domain" (`InvDomain.full`, `FullDomain`).  Proposal 1 removes all of them.
- `NoStepIndex.InvGS` with a `dom` field (`Mask/FUpd.lean`) next to Lantana's `InvGS` and
  `InvDomain`; the bundled `InvGS.full`/`InvGS.cut` are used by `Mask/Test.lean` only.
- `NatRank` arithmetic in `ClosedWorld.lean` next to the library's `RankEq.max_ulift_nat`.
- The task section of `TaskQueueClient.lean` is copied in `TaskQueueFlagStableClient.lean`
  (one line differs), and `isTask_set` in the two handoff clients; each again in the budget
  tree.

**Not referenced outside their file.**

- `lwp_step_lift_cut`, `lwp_lift_cut_reg_full`, `lwpCut_lwpCutReg`.
- `Rank.max_succ_succ`, `Mask.names_injective`, `disjoint_of_names_rank`,
  `Mask.nspace_disjoint`.
- In `Fixpoint/GPaco.lean`: `gpaco_uclo`, `gpaco_weaken`, `gpaco_final`, `gpaco_mono_clo`,
  `gupaco_compatible`.  (`gpaco_gpaco`, unused in the port, is what `gpaco_sim` and the
  trial's `lwp_lwpI_gen` use.)
- Used by tests only: `lwp_lift_cut_full`, `lwpCut_lift_cut`, `lwp_lift_cut_wand`,
  `mupd_lift_cut_temporal`, `rank_decide`.
- `Pilot/*` (seven files, about 3000 lines) is imported by nothing in Lantana, which
  reimplements it under the same names in `Lantana/Trace/`.

**Where a document and the sources disagree.**

- `docs/task-queue-without-step-indexing.md` §7 and §8 cite `not_fits_isQueue` and
  `not_taskClass_of_entails_isQueue` as proofs of what is lost.  Neither is in the port's
  tree; the first is in the prototype (`Examples/ProgramLogic/Library/TaskQueue.lean`, and
  `not_fits_isQueueF` in `Examples/ProgramLogic/Stored/TaskQueueFloor.lean`), about the prototype's queue.  For
  the port's `isTaskQueue` the boundary is argued, not proved.
- `docs/port-without-step-indexing.md`, question 15: task ranks "are numerals in clients".
  They are `Rank.succ` chains (`taskRank`); numerals appear in `LantanaTest/ClosedWorld.lean`
  only.
- The same document, D6: "every rule that concludes `lWP` holds at any `⟨r, g⟩`".
  `lwp_unfold`, the `lwp_value_mupd*` equalities, `lwp_lift_cut` and `lwp_lift_cut_layer`
  are for the plain judgment, and `lwp_atomic_mupd` takes a plain premise.
- The same document: "108 times as `%inferInstance`" counts lines; there are 240
  occurrences.
- The same document, question 14: one registry per rank "breaks the single list ordered by
  time".  The sources support this as a cost, not as an impossibility; nothing is mechanized
  either way.
- Two statements of the port's tests are documented but not tested: "without [the cut] no
  instance is found, and with the ambient domain the kernel rejects its term"
  (`CutPredicates.lean`), "without the second, a rule takes the global registry"
  (`LwpCut.lean`).  No `fail_if_success` reproduces them.

**Masks ignore ranks.**  A `CoPset` stands for its local names at every rank, so two
invariants in one namespace at different ranks cannot be open together
(`Mask/Invariants.lean`).  This is a choice, not a defect; it is not stated in the port's
document.

## 10. What is not established

1. Each trial stops short of a finished change.  Proposal 1: the plain `Handoff` with its two
   clients is done; the budget copy, the deletion of the cut judgments and the removal of the
   domain classes are not.  Proposal 2: the judgment, linking, a first-order client, the
   handoff and the task queue with a reentrant task are done, as new files next to the
   port's, and so are the lock and the handoff client through interfaces with measures and
   with budgets; the replacement of `Task.lean` in place, the frame rules of `lwpI`, an
   indexed coinduction lemma and the budget task queue against an interface are not.  Proposal 4: the
   guarantee rules, the inference classes without the until, finally and `untilIDone` leaves,
   the handoff's guarantees and adequacy are done as new files; nothing of the port was
   switched over to them.
2. No trial touched `ToyMach`, or the budget tree and the trace layer beyond the files named.
3. Floors in place of `IPropAt` where a proposition is stored in the registry (§6.1), and the
   merging of the two rank comparison classes (§6.3).
4. Universes (§8).
5. Whether `mupd` must be a least fixed point was not examined; the port's argument (a
   greatest fixed point would allow a round that never changes anything) is plausible and
   unchecked.
6. In the prototype, the older examples still store judgments over a cut
   (`Examples/ProgramLogic/Library/TaskQueue.lean` and its family, `Closures.lean`, `Kernel/Store.lean`).  They
   are instances of the floor by `pwpAt_floor`; they were not rewritten.  The interpretation
   of the logic of scopes is proved by a direct coinduction, not from the simulation theorem;
   the map that would do it is described in §2.3 and was not written.
7. The order of creation with stored judgments, and code tokens as its remedy (§4), were
   examined in the prototype only.
8. In the prototype an interface that is not composable has no unfolding, no fitting over a
   cut and no guarded bind (§2.2).  Whether a weaker law gives them was not examined; a
   specification of calls taken as an interface without its closure under evaluation contexts
   loses all three.

## 11. A suggested order

The five trials are stacked on one branch, `agent/no-step-index-port-trials`, and are
independent of each other in content, except that the fourth and the fifth use the files of
the third: all but the first add files and change none.

1. **The floor** (§3).  Take the first two commits of the trial branch (`6f93e86`,
   `9740d38`): they add `Tower/RankLe.lean` and `Tower/FloorModality.lean` to the library as
   Lean modules and change `Handoff.lean` and its two clients.  Fold `FloorModality.lean`
   into `Tower/Floor.lean`, and unify the two rank comparison classes (§6.3).  Then the same
   change on the budget copy of `Handoff` and its clients; then delete the cut judgments and
   their tests; then the domain classes.
2. **One coinduction lemma** (§5, item 2).  Small, local, and it prepares the next step.
3. **The interface** (§4).  Take `Fixpoint/Simulation.lean` (library),
   `ProgramLogic/Interface.lean`, `TaskQueueIface.lean` and `TaskQueueIfaceClient.lean` from
   the trial branch; add the frame rules and an indexed coinduction lemma.  Put the trial's
   queue and client in place of `TaskQueue.lean` and `TaskQueueClient.lean` (moving the
   programs), and redo `TaskQueueFlagStableClient.lean` the same way.  Then `Task.lean`
   goes.  The budget tree after: the lock and the handoff of the fifth trial show the form
   (operations at depths, `LockSpec.mono`); a library that is to be opaque to its clients
   exports a bundle like `LockExport` with its interface.
4. **The guarantee at an explicit rank** (§6.2).  Take `Trace/GuaranteeAt.lean`,
   `GuaranteeAtInfer.lean` and `Adequacy/TemporalAt.lean`; add the until, finally and
   `untilIDone` leaves; make `P ⊨ₜ G` notation for the guarantee at the rank found; move the
   users of `GuarOf`/`IntoGuar` over; then drop the rank arguments of the old rules.
5. §6.1 where it is local (`regEntryInterp`, `untilI_alloc` and its like).

Steps 1, 3 and 4 do not depend on each other, except that step 3 uses the two library files
of step 1 (the floor as a modality of the proof mode): the stored tasks of the interface
trials are floors.

## 12. Where to look

In the prototype (`no-step-index/NoStepIndex/` on `agent/no-step-index-theory`; its `README.md`
has the design and a table from claims to theorems):

| What | File | Statements |
|---|---|---|
| the floor | `Model/Tower/Floor.lean` | `floor_holds_sect`, `floor_intro`, `floor_elim`, `floor_iff_exists`, the laws, `modalityFloor` and the instances, the tests at the end |
| rank comparison | `Model/Tower/RankLe.lean` | `RankLe`, `FitsBelow` |
| cut judgments as floors; what a floor cannot hold | `ProgramLogic/Stored/Judgment.lean`, `Model/Tower/Invariants.lean` | `pwpAt_floor`; `floor_invP`, `not_fits_invP` |
| a queue that stores floors | `Examples/ProgramLogic/Stored/TaskQueueFloor.lean` | `queueCallsF`, `storedTask`, `isQueueF`, `queue_implementsF`, `queue_linkF`, `decr_specF`, `incr_spec`, `oneShot_spec`, `pwp_workerF`, `main_safeF`, `not_fits_isQueueF` |
| function specifications and a handoff with floors | `Examples/ProgramLogic/Stored/StoredCodeFloor.lean` | `isFun`, `isFun_intro`, `isFun_intro_coind`, `isFun_call`, `sumTo_spec`, `mainA_safe`; `isTask`, `isTask_run`, `send_spec`, `recv_spec`, `task_spec`, `mainB_safe` |
| parameterized coinduction up to a closure | `ProgramLogic/Coinduction/GPaco.lean` | from the port, with `gpaco_bot_eq_step` added |
| simulation | `ProgramLogic/Coinduction/Simulation.lean` | `gfp_sim`, `gpaco_sim`, `gpaco_bot_le_rclo_step`, `gpaco_bot_sim` |
| the judgment | `ProgramLogic/Judgment/Iface.lean`, `ProgramLogic/Judgment/Closure.lean`, `ProgramLogic/Judgment/Judgment.lean` (`ProgramLogic/Judgment/WeakestPre.lean` imports them and gives the overview) | `Iface`, `Iface.Composable`; `wpClo`, `wpClo_wcompatible`; `gwp`, `pwp`; the rules (`gwp_bind`, `gwp_strong_mono`, `iface_gwp`, …); `gwp_cofix`, `gwp_cofix_indexed`, `gwp_coind`; `pwp_eq_gfp`, `pwp_unfold`, `gwp_bind_guarded` |
| simulation and linking for the judgment | `ProgramLogic/Judgment/World.lean`, `ProgramLogic/Judgment/Link.lean` | `gwp_sim`, `pwp_bot_sim`, `gwp_mono_world`, `gwp_mono_iface_pers`, `gwp_iff_pwp_const`; `pwp_link_frame`, `Iface.MaskMono` (in `ProgramLogic/Judgment/Iface.lean`), `linkMap`, `pwp_link`, `CallSpec.pwp_link_call` |
| call specifications, implementations | `ProgramLogic/Judgment/CallSpec.lean`, `ProgramLogic/Judgment/Call.lean`, `ProgramLogic/Judgment/Implements.lean` (`ProgramLogic/Judgment/Compose.lean` imports them and gives the overview) | `CallSpec`; `CallSpec.Callable`; `CallSpec.Implements` |
| the logic of scopes | `Model/Scoped/Instance.lean`, `ProgramLogic/Scoped/Instance.lean`, `Examples/ProgramLogic/Scoped/LockScoped.lean` | §7 |
| pure facts under updates, invariants allocated open | `Model/Inv/Plain.lean`, `Model/Inv/Invariants.lean` | from the port |

On the trial branch (`agent/no-step-index-port-trials`, `126dce0`; paths from the root of the
port):

| What | File | Statements |
|---|---|---|
| the floor's laws and proof-mode instances, as Lean modules | `no-step-index/NoStepIndex/Tower/FloorModality.lean`, `Tower/RankLe.lean` | as in the prototype; the comparison class is `RankLeq` |
| the handoff with a stored floor | `Lantana/HeapLang/Examples/Handoff.lean`, `HandoffClient.lean`, `HandoffFlagStableClient.lean` | `taskAt`, `isTask`, `handoffTask`, `receive_spec`, `isTask_set` |
| the guarantee at an explicit rank | `Lantana/Trace/GuaranteeAt.lean` | `guarAt`, `guar_eq_guarAt`, `guarAt_mono_rank`, the rules, `guarAt_hasRank`, `TrProp.canonAt`, namespace `GuarAtCorollary` |
| its inference classes | `Lantana/Trace/GuaranteeAtInfer.lean` | `GuarOfAt`, `IntoGuarAt`, `guarAt_alwaysIGuar`, the instances |
| adequacy with the premise over any proposition | `Lantana/Trace/Adequacy/TemporalAt.lean` | `lwp_adequacy_internal_at`, `lwp_adequacy_temporal_si_late_at`, `premise_of_premiseAt` |
| the handoff's guarantees | `Lantana/HeapLang/Examples/HandoffGuarAt.lean` | `guarAt_handoffInv`, `guarAt_isHandoff`, `guarAt_exists_isHandoff` |
| simulation, as a Lean module | `no-step-index/NoStepIndex/Fixpoint/Simulation.lean` | as in the prototype |
| the judgment against an interface, linking | `Lantana/ProgramLogic/Interface.lean` | `LIface`, `preI`, `lwpI`, `lwpI_empty`, `lwpI_op`, `lwp_lwpI_self_apply`, `lwp_lwpI_gen_apply`, `sep_stateInterpClo`, `lwpI_link`, `lwpI_link_closed`, `lwpI_of_lwp_guarded`, `lwp_run_client` |
| a first-order operation | `Lantana/HeapLang/Examples/InterfaceTrial.lean` | `setIface`, `client_iface`, `link_set`, `client_spec` |
| a higher-order operation; `receive` as an operation | `Lantana/HeapLang/Examples/HandoffIface.lean`, `HandoffIfaceRecv.lean` | `taskAtX`, `isTaskX`, `handoffInvX`, `send_specX`, `sendIface`, `taskJ`, `link_sendX`, `taskJ_link`, `receive_specI`; `recvIface`, `hoIface`, `link_recv`, `taskH_link` |
| a reentrant library: the task queue and its client | `Lantana/HeapLang/Examples/TaskQueueIface.lean`, `TaskQueueIfaceClient.lean` | `taskAtX`, `isTaskX`, `isTaskQueueX`, `PutSpec`, `Runs`, `putTask_specX`, `runTask_specX`, `worker_specX`, `init_specX`, `putIface`, `taskQ`, `link_put`, `taskQ_link`, `runs_taskQ`; `decrCfgs`, `decrReentrant_specI`, `decrReentrant_spec`, `main_spec`, `adequacy`, `liveness_safety` |
| a lock as an interface, and the port's client of it | `Lantana/HeapLang/Examples/TicketLock2Iface.lean`, `TicketLock2IfaceClient.lean` | `initOp`, `acquireOp`, `releaseOp`, `lockIface`, `lockX`, `init_specX`, `acquire_specX`, `release_specX`, `LockSpec`, `lockSpec_exists`, `link_lock`, `lockX_link`; `main_specX`, `main_spec`, `ticketLockClient_liveness_safety` |
| a contended client: a thread waits inside `acquire` | `Lantana/HeapLang/Examples/TicketLock2IfaceContended.lean` | `worker_specX`, `main_specX`, `contendedClient_adequacy`, `contendedClient_safety_adequacy`, `contendedClient_liveness_safety` |
| the guarantee exported with the interface; the client with the lock opaque | `Lantana/HeapLang/Examples/TicketLock2IfaceExport.lean`, `TicketLock2IfaceContendedExport.lean` | `LockPreds`, `LockSpec`, `LockExport`, `ticketLock_export`; `SomeLockExport`, `contendedClient_adequacy_of` |
| the handoff client through the interface of `send` and `receive` | `Lantana/HeapLang/Examples/HandoffIfaceClient.lean` | `isHandoffX_initialize`, `guar_isHandoffX`, `send_specH`, `receive_specH`, `main_specX`, `main_spec`, `liveness_safety` |
| the same with budgets | `Lantana/Budget/HeapLang/Examples/TicketLock2Iface.lean`, `TicketLock2IfaceClient.lean`, `TicketLock2IfaceContended.lean`, `HandoffIface.lean`, `HandoffIfaceClient.lean` | `lockSpec`, `LockSpec.mono`, `lockX_link_le`; `sendOp`, `recvOp`, `handoffX`, `HandoffSpec`, `handoffSpec`, `HandoffSpec.mono`, `handoffX_link_le`; `main_specX`, `liveness_safety` |

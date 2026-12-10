# Simplifying the port without step-indexing

> **Status: unfinished draft.**  The work stopped before the final pass.  What is checked and
> what is not:
>
> - §3 (the floor) is checked: in the prototype, and on a copy of the port (**[T]**, the first
>   two commits of the trial branch, rebuilt by the author of this document).
> - §6.2 (the guarantee at an explicit rank) was tried on the same branch (its last five
>   commits, tip `a46c0a5`): four new files, `Lantana/Trace/GuaranteeAt.lean`,
>   `Trace/GuaranteeAtInfer.lean`, `Trace/Adequacy/TemporalAt.lean`,
>   `HeapLang/Examples/HandoffGuarAt.lean`.  The trial's report says: every structural rule
>   and every state rule holds at one explicit rank with no side condition; only the leaves
>   that read a registry entry compare ranks; the port's rules are corollaries of one to
>   three lines; the instance file needs 5 `HasRank` and 5 `RankLe` arguments where the
>   port's needs 94 and 43; the handoff's guarantee is found at the default
>   `synthInstance.maxSize`; the adequacy premise loses `IPropAt`, while `regEntryInterp`
>   keeps its subtype.  **This report was not re-verified by the author** (the builds were not
>   re-run), and the text of §6.2 below still describes the idea as untried.
> - §2.2, §2.3, §4 and §5 were written before the rewrite of the prototype's judgment was
>   merged, and **two of their claims are wrong as written**:
>   1. *Linking is not an instance of `gpaco_sim`.*  `gpaco_sim` simulates a step from every
>      family; the obligation of linking is at the client's own judgment only.  The theorem
>      linking should rest on is `gpaco_bot_sim` (`Fixpoint/Simulation.lean`, proved): for a
>      left adjoint `ρ` that maps the closure into the closure, the image of
>      `P = gpaco F₁ clo₁ ⊥ ⊥` is below the target if the image of one step from `P` is, with
>      **no compatibility of the closure with the step**.  The prototype's `pwp_link` is not
>      yet proved from it: it still asks `[J.Composable]` and goes through the unfolding of
>      the client's judgment (`pwp_sim`).
>   2. *"No law is asked of the interface" is false for the present `pwp_link`.*  With the
>      obligation restricted to masks that contain the library's names, linking against an
>      arbitrary interface is false (an operation offered only at the empty mask).  **[A]**
>      With `gpaco_bot_sim` and `ρ W a := R ∗ W a` linking should hold for every monotone
>      interface when each operation is implemented at every mask at which the interface
>      offers it (the mask requirement is then part of the interface); with the obligation
>      restricted to masks that contain the names, monotonicity of the interface in the mask
>      should suffice.  Neither is proved.  For the port this would mean that linking needs
>      only that framing a persistent handle commutes with the four closures and with
>      `lwp.pre`; no weak compatibility of the closures with the interface, so the question
>      about `stateInterpClo` in §4 would not arise.  Not tried on the port.
>   What does hold in the prototype after the rewrite (**[P]**, `Program/WeakestPre.lean`):
>   the judgment is `gwp S d J r g = gpaco (wpStep S d J) (wpClo S d) r g`; bind,
>   consequence, frame, mask and update rules at any hypotheses and any interface; the
>   Lean-level coinduction principles `gwp_cofix`, `gwp_cofix_indexed`; joint monotonicity
>   (`pwp_mono_world`) and the change of interface under a persistent proposition
>   (`pwp_mono_iface_pers`) with no condition on the interface, as instances of `gpaco_sim`.
>   Composability of the interface is still needed for unfolding (`pwp_unfold`,
>   `pwp_value_inv`), for fitting over a cut (`fits_pwp_bot`), for a bind whose continuation
>   is in the guarded hypothesis (`gwp_bind_guarded`), and for linking.  Making the interface
>   of a call specification the bare specification (no closure under evaluation contexts)
>   breaks unfolding and fitting.
> - The trial branch is `agent/no-step-index-port-floor-trial` at `a46c0a5` (seven commits on
>   `fd52916`); where the text says `9740d38` it means its first two commits.

This document proposes simplifications of the port of Lantana to the model without
step-indexing (branch `agent/no-step-index-port`, head `fd52916`, described there in
`docs/port-without-step-indexing.md`).  It is written for whoever maintains the port.  The
proposals come from a redesign of the prototype (`no-step-index/` on
`agent/no-step-index-proto`) and from a reading of the port's sources.

How to read it.  §1 is the list of proposals with what each removes.  §2 states the four
mathematical facts the proposals rest on; each is a theorem of the prototype.  §3 to §8 are
the proposals, most valuable first, each with: what the port has now, what changes, the
evidence, what leaves the port, and what is not established.  §9 lists findings in the port's
sources that are independent of the proposals (duplicates, dead code, places where a document
and the sources disagree).  §10 collects what is not established.  §11 suggests an order of
work.  §12 is a map of the prototype.

Every claim carries one of four marks.

- **[P]** proved in the prototype; the file and the theorem are named.  Paths are relative to
  `no-step-index/NoStepIndex/` on `agent/no-step-index-proto`.
- **[S]** read from the port's sources at `fd52916`; the file is named.  Counts are of text
  occurrences in `Lantana/` and `LantanaTest/`.
- **[T]** tried on a copy of the port: the branch `agent/no-step-index-port-floor-trial`
  (`9740d38`), two commits on top of `fd52916`.  It compiles the modules it touches and their
  tests; it is a trial, not a finished change (§3).
- **[A]** argued here and not checked in Lean.

The port's branch and worktree were not touched.  One proposal, the first, was tried on the
copy named above.  The others that touch fuel, obligations, fairness and the trace layer are
**[A]** on the port's side even where the corresponding fact about the plain judgment is
**[P]**.

## 1. The proposals

| # | Proposal | What leaves the port | Evidence | Cost, risk |
|---|---|---|---|---|
| 1 | **Store code as a floor**, at the one ambient domain (§3) | the cut judgments `lwpCut`, `lwpCutReg` and their lifts (5 files, 1054 lines, and 886 lines of tests); the classes `InvDomain`, `FullDomain`, `InDomain` (283, 161 and 103 occurrences; 123 `omit` lines; 158 `letI`/`haveI` lines); the `InDomain` forms of the specifications of `Flag` and `FlagStable`; question 25 | `Tower/Floor.lean`, `Examples/TaskQueueFloor.lean`, `Examples/StoredCodeFloor.lean`; **[T]** for `Handoff` and its two clients (plain tree) | the first step is done on the trial branch; the budget copy and the deletions remain; low risk |
| 2 | **An interface in `lWP`** (§4) | the class of tasks (`Task.lean`), `putPerm`, the membership proofs of reentrant tasks (about 150 lines per task and client); mutual use of two queues becomes expressible | `Program/WeakestPre.lean`, `Fixpoint/Simulation.lean`, `Examples/TaskQueueFloor.lean` | the generator of `lWP`; medium risk: not validated with fuel and obligations |
| 3 | **One closure and one coinduction lemma** (§5) | `Program/GWeakestPre.lean` of the library (559 lines, not used by Lantana); two of the three proofs of coinduction | `Fixpoint/GPaco.lean`, `Program/WeakestPre.lean` | low |
| 4 | **Ranks in statements** (§6): floors instead of subtypes and instance binders; a guarantee at one explicit rank | the subtype literals `⟨X, HasRank.fits…⟩` (90); the instance binders inside propositions behind 240 `%inferInstance`; the rank hypotheses of the structural guarantee rules | `Tower/Floor.lean`, `Tower/RankLe.lean` | medium; **[A]** for the trace layer |
| 5 | **Instances known in a scope** (§7): an index of the logic, not of the judgment | nothing; it adds what the port cannot state today (a handle for an instance whose resource has the rank of its users) | `Scoped/Instance.lean`, `Examples/LockScoped.lean` | optional |
| 6 | **Ranks in their own universe** (§8) | `ULift.{2} Nat` ranks and their arithmetic | none: not tried | low value, mechanical |

Proposals 1 and 2 are independent.  Proposal 1 alone removes the cut judgments and the
domain classes.  Proposal 2 alone removes the class of tasks.  Together they leave one notion
of stored code: *the floor, at the rank of the storing invariant, of a judgment at the
ambient domain against an interface*.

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
- **[P]** In the proof mode `floor s` is a modality (`modality_floor`): `imodintro` on a goal
  `floor s Q` leaves the goal `Q` when every hypothesis has a rank `≤ s`, found by instance
  search (`FitsBelow s P`, from `HasRank P r` and `RankLe r s`, `Tower/RankLe.lean`), and
  fails otherwise; the user clears the hypotheses of higher rank first.  A hypothesis
  `floor s P` is used as `P` by `imod`, `iexact`, `iapply`, `icases`.

In a step-indexed logic one stores `▷ Q` and pays a step, or a later credit, to use it.  Here
one stores `floor r Q`; using it costs nothing, and the price is paid at the introduction:
the proof of the stored proposition may assume only what fits at `r`.  In particular it may
not assume the handle of the invariant that stores it, whose rank is `Rank.succ r`
(**[P]** `not_fits_isQueueF`, `floor_isQueueF : floor r (handle) ⊢ False`,
`Examples/TaskQueueFloor.lean`).  That is the whole restriction that keeps storage
well-founded.

A judgment over a cut is one way to obtain a floor, not the only one: **[P]** `pwpAt_floor`
(`Tower/Stored.lean`): the judgment over the cut at `r` entails the floor at `r` of the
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
`Program/WeakestPre.lean`:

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
  when the interface is *composable* (`Iface.Composable`: no operation at a value, operations
  usable under an evaluation context with a frame, mask-monotone families preserved;
  `wpClo_wcompatible`).  Then, and as far as is known only then, the judgment at the empty
  hypotheses is the plain greatest fixed point of the generator (`pwp_eq_gfp`), so it unfolds
  (`pwp_unfold`, `pwp_value_inv`), fits over a cut (`fits_pwp_bot`, `Tower/Cut.lean`), and has
  the bind whose continuation is in the guarded hypothesis (`gwp_bind_guarded`).  The empty
  interface, unions, and the interface of every specification of calls are composable.  In
  the port the interface would be composable for the same reason `clo` is compatible with
  `pre'` today; nothing in the rules depends on it.

### 2.3 Linking is a simulation between two such fixed points

Let `ρ` map families of the client's logic to families of the implementation's logic, with a
right adjoint.  If `ρ` commutes with the closures, and every step and every operation of the
client is simulated by the implementation's judgment with the image of the continuation as
its guarded hypothesis, then `ρ` maps the client's judgment into the implementation's
(`gpaco_sim`, `Fixpoint/Simulation.lean`).  Instances of this one theorem:

- linking a client against `J` with an implementation (`ρ W := handles ∗ W`): `pwp_link`;
- growing the domain, the mask and the interface (`pwp_mono_world`);
- changing the interface under a persistent proposition (`pwp_mono_iface_pers`);
- lifting a judgment over a cut to a larger domain (the port's `lwp_lift_cut` is the step
  half of this theorem);
- interpreting a judgment of the logic of scopes (§2.4) in the base logic.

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

- **[T]** The trial branch changes `Handoff.lean`, `HandoffClient.lean` and
  `HandoffFlagStableClient.lean` as shown above (86 lines removed, 75 added in the three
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
- **[P]** `Examples/TaskQueueFloor.lean`: the prototype's task queue with the stored task
  `storedTask r b E₀ J f a := floor r (pwpAt b J ⊥ E₀ (f a) True)`.  Client and
  implementation share one domain (`queue_linkF`, linking at one level).  No fitting lemma
  and no condition on the interface is needed: the rank of the invariant's body is found by
  instance search.  The clients store by `imodintro`: a reentrant task from a context with a
  points-to and a handle of rank 1 (`decr_specF`); a task whose proof keeps a persistent
  handle in the context (`incr_spec`); a task that allocates an invariant of the queue's own
  rank and opens it (`oneShot_spec`).  Closed safety: `main_safeF`.  The file is 962 lines
  against 1387 for the two files it replaces, with three more programs.
- **[P]** `Examples/StoredCodeFloor.lean`, part B: a one-shot handoff with the shape of the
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
  recursive function), call, consequence, and closures stored in cells (`mainA_safe`).
- **[P]** `Tower/Stored.lean`: `floor_of_entails_exists_tag`, `floor_invP`, `not_fits_invP`:
  the floor at `r` of the handle of an invariant of rank `r` is `False`.
- **[P]** `Tower/Stored.lean`, `pwpAt_floor`: everything proved as a judgment over a cut is a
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

## 4. Proposal 2: an interface in `lWP`

### What the port has

`lWP⟨r, g⟩` has two hypothesis slots.  **[S]** In the whole port the first slot is never anything
but `⊥`, a variable passed through, or `g` (183 occurrences of `lWP⟨r, g⟩`, 73 of
`lWP⟨g, g⟩`, the rest renamings of these).  A reentrant
stored task needs to assume the specification of the operation it calls (`putTask`), and
`lWP` has no place for that, so the port assumes it as an Iris hypothesis (`putPerm ql ℓ μp J`,
the triple of `putTask` with the handle removed) and closes the circle at the meta level:

    TaskContract r Perm J ℓt P f a K : Prop := Fits r P ∧ ∀ μp, ∃ μ, ⊢ Perm μp J -∗ taskAt ℓt μ P f a K
    queueTasks ql ℓ := TaskClass (TaskContract r (putPerm ql ℓ))        -- a greatest fixed point of classes

A client proves, per reentrant task, a specification against the permission, the contract,
and membership by `taskClass_coind` (**[S]** `TaskQueueClient.lean`: `decrReentrant_spec_putPerm`, `decrReentrant_taskAt`,
`decrReentrant_mem` and `decrReentrant_spec`, 86 + 15 + 17 + 31 lines, copied in
`TaskQueueFlagStableClient.lean`, and twice more in the budget tree).  Two queues whose tasks put into each other are not expressible by handles
(the ranks would have to satisfy `r₁ ≥ r₂ + 2` and `r₂ ≥ r₁ + 2`).

### What changes

Give the generator of `lWP` an interface, as in §2.2:

    pre'' s J X := pre' s X ⊔ J X                -- J : Hyp → Hyp, monotone
    lWP⟨J; r, g⟩ := Lattice.gpaco (pre'' s J) clo r g

with `J = ∅` (the constant `⊥`) the present judgment, definitionally up to `x ⊔ ⊥ = x`.

- **Rules.**  Every rule that the port derives from the `gpaco` lemmas that need only
  monotonicity (`gpaco_base`, `gpaco_step`, `gpaco_cofix`, `clo_gpaco_le`, `gpaco_gupaco`)
  holds verbatim at any `J`: bind, consequence, update, access to the state interpretation,
  the lifting rules, coinduction.  No law is asked of `J` beyond monotonicity.  The rules
  that unfold the plain judgment (`lwp_unfold` and what depends on it) hold at `J = ∅`, where
  they are used (adequacy).  One new rule, the operation:

      J (fun a => lWP⟨J; g, g⟩ a) a ⊢ lWP⟨J; r, g⟩ a

- **The queue's interface** has one operation per library function.  For `putTask`:

      Jq ql ℓ X (i, E, e, Φ) :=
        ∃ f a B …, ⌜e = putTask ql f a⌝ ∗ (resources of the call) ∗
          (∃ ℓt, ⌜ℓt < ℓ⌝ ∗ floor r (the task's triple, with X in place of lWP)) ∗
          (∀ v, (resources returned) -∗ Φ v)

  The stored task refers to `X`, the judgment's own continuation family; the greatest fixed
  point of the judgment is the one the class took by hand.  `putPerm`, `TaskContract`,
  `TaskClass`, `taskClass_coind` and `putPerm_anti` go.  A reentrant task is one ordinary
  proof by `lwp_coind` against `Jq`, calling `putTask` by the operation rule.
- **Linking** is the theorem that discharges the interface:

      isTaskQueue r ql γ ℓ ∗ lWP⟨Jq ql ℓ; ⊥, ⊥⟩ e … ⊢ lWP⟨J'; ⊥, ⊥⟩ e …

  It is an entailment, so it applies in the middle of a proof, after the queue has been
  created.  Its proof is `gpaco_sim` (§2.3) with `ρ W a := isTaskQueue … ∗ W a`: `ρ` commutes
  with each closure because the handle is persistent; a step of the client is a step of the
  result with the handle framed into the continuation and the forked threads; and an
  operation of `Jq` is discharged by the proof the port has today for `putTask_spec`.
  `runTask` takes a stored floor out, eliminates it, and continues in the coinduction
  hypothesis of the linking, as the prototype's `queue_implementsF` does.
- **Several components** are a union of interfaces; a task of one queue that puts into
  another is a call of an operation, with no condition on ranks beyond those of the stored
  resources.

### Evidence

- **[P]** The judgment with an interface and its rules at any hypotheses:
  `Program/WeakestPre.lean`.  Linking: `pwp_link`.  The algebra of call specifications and
  implementations: `Program/Compose.lean`.
- **[P]** The queue as a client of its own interface, with reentrant tasks and no class:
  `Examples/TaskQueue.lean` (stored judgments over a cut), `Examples/TaskQueueFloor.lean`
  (stored floors).  Two queues whose tasks call each other: `Examples/TaskQueueCompose.lean`.
- **[P]** `gpaco_sim`: `Fixpoint/Simulation.lean`.  It is a lattice theorem and can be added
  to the port's library as it is.

### Not established

- **[A]** The form of an operation that carries the port's bookkeeping: thread identifiers,
  `threadExpr i C e`, fuel at layers, children of obligations, and the measure that the
  port's specifications quantify existentially (`∃ μ, ∀ …`).  The triple of `putTask` that
  `putPerm` states today is the candidate; nothing was checked.
- **[A]** That `ρ` commutes with the port's fourth closure, `stateInterpClo`.  It should: the
  closure frames.
- **[A]** The budget tree: the same construction, on the budget judgment.
- An alternative that leaves `lwp.pre` and `clo` untouched is to put the interface around the
  judgment, `gfp (fun W => lWP⟨J W, ⊥⟩)`.  It gives the same judgment at the empty
  hypothesis (**[P]** for the prototype's earlier form, `pwp_iff_gfp_bwp` at commit
  `87b7f9e`), but a call of an operation then does not release the inner hypothesis `g`, and
  the rules have to be lifted through the outer fixed point.  The summand is cleaner.

## 5. Proposal 3: one closure, one coinduction lemma

**[S]** The port's library has a pilot of the judgment up to a closure,
`Program/GWeakestPre.lean` (559 lines: `bindClo`, `weakenClo`, `fupdClo`, `gwp`, its rules
and proof-mode instances) with `Examples/TraverseCoind.lean`, and Lantana does not use it:
`Lantana/ProgramLogic/WeakestPre.lean` repeats the construction with its own closures.  The
HeapLang tactics of the library try the `gwp` lemmas before the `wp` lemmas because an
`IntoWand` instance from the plain judgment would otherwise apply to a `gwp` goal and drop
its hypotheses.

**[S]** Coinduction is proved three times with the same `gpaco_cofix` argument:
`lwp_coind_gen` (45 lines) and `lwp_coind_le` (43) in `ProgramLogic/WeakestPre.lean`,
`lwp_coind_gen_le` in `ProgramLogic/Coind.lean`.

Proposals:

1. Replace the pilot by the prototype's `Program/WeakestPre.lean`, in which the plain
   judgment *is* the judgment up to the closure (`pwp S d J X := gwp S d J ⊥ X`), so there is
   one set of rules and no ordering between two.
2. State coinduction once, in the form whose hypothesis is a Lean-level entailment, and
   derive the internal forms from it:

       theorem lwp_cofix {l : Hyp} (h : ∀ g', g ≤ g' → l ≤ g' → ∀ a, l a ⊢ lWP⟨r, g'⟩ a) :
           ∀ a, l a ⊢ lWP⟨r, g⟩ a

   The Lean-level form is also the one that survives the introduction of a floor (§3): an
   Iris hypothesis about an abstract family `g'` has no rank, a Lean hypothesis is not in the
   context.
3. `lwpCut` and `lwpCutReg` duplicate rules, tactics, rank lemmas and lifts; proposal 1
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

Candidates in the port (**[A]**, by reading):

- `isTask` (§3): the subtype disappears altogether.
- `regEntryInterp (.always s N G) := ∃ P : {P // Fits s P}, inv N P.1 ∗ (P.1 ⊨ₜ G)`.
- the adequacy premise `∃ (s : GF.I) (P : IPropAt GF s), (P.1 ⊨ₜ G) ∗ P.1 ∗ (P.1 -∗ …)`.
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

- **[P]** `Tower/RankLe.lean` has the class `RankLe` (reflexivity, zero, successor on the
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
  `Examples/TaskQueueFloor.lean`.  Where it must stay opaque for the proof mode, a one-line
  macro that generates the instance would remove the repetition.

## 7. Proposal 5: instances known in a scope

This answers a question that the port has not met yet and will meet with any library whose
instances are created at run time and protect resources of the rank of their users (a lock
protecting a queue of tasks that take that lock).  In the tower a handle for such an
instance cannot be a proposition usable by that code (**[P]** `exists_not_entry`,
`Tower/NoUniversalTable.lean`: no table of propositions of a level contains all of them).
The prototype had three partial answers (a per-instance interface fixed for a whole proof, a
static table, handles indexed by propositions of a table).  The general answer adds nothing
to the judgment:

- **[P]** `Scoped/Instance.lean`: the registry, the heap and the program interface lift to
  `MonPred I PROP` by embedding every atom; world satisfaction and the masked update are
  computed pointwise (`wsat_liftDec`, `monPred_at_fupd_liftDec`); a closed lifted judgment
  is a closed base judgment and conversely (`monPred_at_pwp_closed`, `pwp_embed_closed`).
- **[P]** `Examples/LockScoped.lean`: scopes are lists of pairs `(l, P)`; `knows l P` is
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

For the port this is optional.  If it adopts an interface (§4), the scoped logic is the same
judgment at another logic, and costs the lifted instances of its ghost-state classes.

## 8. Proposal 6: ranks in their own universe

**[S]** The closed worlds have ranks `ULift.{2} Nat` because the tower declares ranks, base
and labels in one universe (`variable {I : Type u} … (B : Type u) (U : Type u → Type u)`)
and the fuel camera is in `Type 2`.  No definition forces `I` into the universe of `B`: the
carrier `Rank.lt_wf.fix (C := fun _ => Type u) …` puts no constraint on the universe of `I`,
and `Below` only needs the universes of `I` and `B` to be at most that of the carriers.
With `I : Type v`, `B : Type u` and carriers in `Type (max u v)`, ranks could be `Nat`.

This was not tried.  The change is to the `variable` lines of about 34 files of the library
and to `WorldSig`; the risk is in elaboration with `max` levels.  The gain is `NatRank`, its
`OfNat`, `Decidable`, `Add` and `Max` instances, `RankEq.max_ulift_nat` and
`Rank.max_eq_ulift_nat_max`.  The cameras stay lifted (`ElemG.ofEqLift`): a signature is one
family in one universe.  The port's question 4 recommends keeping one universe; this
document does not disagree, and lists the item for completeness.

## 9. Findings in the port's sources

Independent of the proposals.  All **[S]**.

**Duplicates.**

- `gfp_bientails_lattice_gfp` (`Program/GWeakestPre.lean`) and `lattice_gfp_eq_gfp`
  (`Tower/Descent.lean`).
- `fupd_pure_forall` (`Inv/Plain.lean`) and `fupd_forall_pure` (`Tower/Registry.lean`).  In
  the prototype the second is now the first at `Pred M`.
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
  `gupaco_compatible`.  (`gpaco_gpaco`, unused in the port, is what `gpaco_sim` uses.)
- Used by tests only: `lwp_lift_cut_full`, `lwpCut_lift_cut`, `lwp_lift_cut_wand`,
  `mupd_lift_cut_temporal`, `rank_decide`.
- `Pilot/*` (seven files, about 3000 lines) is imported by nothing in Lantana, which
  reimplements it under the same names in `Lantana/Trace/`.

**Where a document and the sources disagree.**

- `docs/task-queue-without-step-indexing.md` §7 and §8 cite `not_fits_isQueue` and
  `not_taskClass_of_entails_isQueue` as proofs of what is lost.  Neither is in the port's
  tree; the first is in the prototype (`Examples/TaskQueue.lean`, and
  `not_fits_isQueueF` in `Examples/TaskQueueFloor.lean`), about the prototype's queue.  For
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

1. On the port only proposal 1 was tried, and only its first step (§3): the plain `Handoff`
   with its two clients.  Every other "would become" above is a sketch.
2. The rest of proposal 1: the budget copy, the deletion of the cut judgments, the removal
   of the domain classes.
3. The interface with fuel, obligations, layers, measures and thread identifiers (§4), and
   the budget judgment.
4. The guarantee at an explicit rank (§6.2), and floors in place of `IPropAt` in the trace
   layer (§6.1).
5. Universes (§8).
6. Whether `mupd` must be a least fixed point was not examined; the port's argument (a
   greatest fixed point would allow a round that never changes anything) is plausible and
   unchecked.
7. In the prototype, the older examples still store judgments over a cut
   (`Examples/TaskQueue.lean` and its family, `Closures.lean`, `Kernel/Store.lean`).  They
   are instances of the floor by `pwpAt_floor`; they were not rewritten.

## 11. A suggested order

1. Take the trial branch (`agent/no-step-index-port-floor-trial`, two commits on `fd52916`):
   merge it, or apply its diff.  It adds `Tower/RankLe.lean` and `Tower/FloorModality.lean`
   to the library as Lean modules and changes `Handoff.lean` and its two clients.  Then fold
   `FloorModality.lean` into `Tower/Floor.lean` and unify the two rank comparison classes
   (§6.3).  `Fixpoint/Simulation.lean` is independent and can be added at any time (the
   prototype's files are not Lean modules; the header forms `module`, `public import`,
   `@[expose] public section` have to be added).
2. The rest of proposal 1: the same change on the budget copy of `Handoff` and its clients;
   then delete the cut judgments and their tests; then the domain classes.
3. §6.1 where it is local (`isTask`, `regEntryInterp`), then `untilI_alloc` and its like.
4. Proposal 3, item 2 (one coinduction lemma).
5. Proposal 2, first on the plain judgment with the plain `TaskQueue`; the budget tree after.
6. §6.2 on one file of guarantee rules, to see whether the inference classes follow.

## 12. Where to look in the prototype

| What | File | Statements |
|---|---|---|
| the floor | `Tower/Floor.lean` | `floor_holds_sect`, `floor_intro`, `floor_elim`, `floor_iff_exists`, the laws, `modality_floor` and the instances, the tests at the end |
| rank comparison | `Tower/RankLe.lean` | `RankLe`, `FitsBelow` |
| cut judgments as floors; what a floor cannot hold | `Tower/Stored.lean` | `pwpAt_floor`, `floor_invP`, `not_fits_invP` |
| a queue that stores floors | `Examples/TaskQueueFloor.lean` | `queueCallsF`, `storedTask`, `isQueueF`, `queue_implementsF`, `queue_linkF`, `decr_specF`, `incr_spec`, `oneShot_spec`, `main_safeF`, `not_fits_isQueueF` |
| function specifications and a handoff with floors | `Examples/StoredCodeFloor.lean` | `isFun`, `isFun_intro`, `isFun_intro_coind`, `isFun_call`, `mainA_safe`; `isTask`, `isTask_run`, `send_spec`, `recv_spec`, `task_spec`, `mainB_safe` |
| parameterized coinduction | `Fixpoint/GPaco.lean` | from the port, unchanged |
| simulation | `Fixpoint/Simulation.lean` | `gfp_sim`, `gpaco_sim` |
| the judgment | `Program/WeakestPre.lean` | `gwp`, `pwp`, the rules, `pwp_link` |
| call specifications, implementations | `Program/Compose.lean` | `CallSpec`, `Implements` |
| the logic of scopes | `Scoped/Instance.lean`, `Examples/LockScoped.lean` | §7 |
| pure facts under updates, invariants allocated open | `Inv/Plain.lean`, `Inv/Invariants.lean` | from the port |

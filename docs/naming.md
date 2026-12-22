# Naming

Lantana follows Iris-Lean's naming conventions (`Iris/style.md` in Iris-Lean), which are
Mathlib's.  This note records them as they apply here (§1), the choices specific to Lantana (§2),
the accepted exceptions (§3), the lint that checks them (§4), and the tools for renaming
declarations (§5).

Four principles decide a name that the rules leave open.  The terminology is small and used
consistently: one term per concept, the code's own.  A new term neither duplicates nor collides
with one that exists.  A name says what the thing is, and a theorem's name what its statement
says.  One letter stands for one kind of object.

The names of the Rocq development do not constrain Lean names (`docs/rocq.md`, §3.7).

## 1. The rules

| Kind | Convention | Examples |
|---|---|---|
| Types, structures, classes; Prop- and Type-valued definitions | UpperCamelCase | `Model.Obligation`, `TrProp`, `Model.Obligation.Step`, `Cfg.Active`, `Model.ChownRel` |
| Other definitions and abbreviations | lowerCamelCase | `lwp.step`, `lwp.mupdAt`, `historyInterp`, `Obl.fuels` |
| Constructors, data fields | lowerCamelCase | `Exp.chooseNat`, `LProgramG.forkPost` |
| Theorems, Prop fields | snake_case | `glwp_mono`, `Obl.fuel_lt`, `IntoGuarAt.into_guar` |
| Instances | lowerCamelCase head, then a suffix after underscores | `elimModal_fupd_glwp_wrongMask`, `Par.kids_hasRank`; anonymous ones get Lean's names |
| Hypotheses | Lean ones lowercase (`h`, `hΩ`); Iris ones capitalised (`H`, `Hσ`) | |

Theorem names:

- Definitions keep their spelling.  A lowerCamelCase definition keeps its spelling inside a
  theorem name, and an UpperCamelCase one is written in lowerCamelCase: `lwp.step_mono`,
  `historyInterp_wf`, `Obligations.stayOrStep_trans` (about `StayOrStep`), `Cfg.active_convex`
  (about `Cfg.Active`).  A name is not split into snake_case words: `reg_state_full` would be
  wrong for `regStateFull`.  A definition's name is not abbreviated either:
  `strongFair_iff_weakFair_of_convex`, not `sf_iff_wf_of_convex`; `obligations` and `witnesses`,
  not `obls` and `wits`.
- Connecting words: `_of_` for an implication, `_iff`, `_left`/`_right` (never `_l`/`_r`),
  and `_mp`/`_mpr` for the halves of an iff.  `_2` names a two-element variant
  (`supply_spend_2`, as Iris-Lean's `ghost_map_elem_valid_2`).
- Vocabulary, as Iris-Lean's BI:

  | Use | Not |
  |---|---|
  | `exists` | `ex`, `exist` |
  | `forall` | `all` |
  | `mono` | `mon` |
  | `idem` | `idemp` |
  | `inc` (CMRA inclusion) | `included` |
  | `imp` (the connective, `BIBase.imp`) | `impl` |
  | `update` | `upd` |
  | `subset` (`⊆`) | `subseteq` |
  | `mul`, `pow` (`*`, `^`) | `mult`, `expn` |

  The vocabulary also holds for the names of instances (`intoGuarAt_exists_visible`) and of
  definitions (`TrProp.forall`).
- Relations. A name says `le` for `≤`, and `subset` for `⊆`
  (`TrProp.subset_refl`, `Th.carriers_kids_subset`).
- Operations. A lemma about a set, a map or a measure names the operation of its
  statement: `insert`, `erase`, `union`, `diff`, `add`, `mul`, `pow` (`Obl.fuels_insert`,
  `Obl.fuels_diff`, `Par.kids_erase_diff`, `Obl.fuel_mul`).  A rule of the logic is named by
  what it does (`Obl.new`, `Obl.move`, `Wit.fuels_add`, `Th.terminate`).
- Namespaces.
  - Lemmas used with dot notation live in the namespace of their type or definition
    (`Model.ChownRel.fuel_in`, `HeapLang.Loc.add_le_mono`).
  - A family of lemmas about a definition may also be flat, named after it: `Model.oforest_*`
    is about `Model.oforest`, `osat_*` about `osat`.
  - A lemma about a namespaced definition lives in that namespace, whichever module proves it:
    `Obl.fuels_add` and `Obl.fuels_subset` are in `Lantana.Obl`, next to `Obl.fuels`.  The flat
    spelling `oblFuels_add` is not used, and a namespace is not mirrored inside another
    (`HeapLang.Obl` would shadow `Obl` in `HeapLang`).  A general fact about a type goes to the
    lowest layer that has the type (`OblIds.erase_eq_diff` in `Lantana/Prelude/`).
  - One fact has one name: a lemma is not restated under another name, in another layer or with
    other implicit arguments.
  - A namespace is not repeated in its names: `HeapLang.Examples.FlagClient.adequacy`, not
    `HeapLang.Examples.FlagClient.flagClient_adequacy`.  A definition of the namespace keeps
    its spelling (`HeapLang.Examples.Nondet.nondet_spec` is about the program `nondet`), and a
    lemma beside a family of the same namespace joins it (`Obl.discharge_leaf_roots`, not
    `obl_discharge_leaf_roots`).
  - A word has one casing, and two words are written apart everywhere: `lwpCmpXchgSuc`, as the
    constructor `Exp.cmpXchg`; `OWitRel` and `OWitInv`, as the namespace `OWit`.  A word made of
    a capital prefix and a word is lowercased as a whole in lowerCamelCase, as Iris-Lean's
    `BUpd` and `FUpd` are `bupd` and `fupd`: `owit` (`owitInv_exists_witnesses`), `oforest`,
    `osat`.

Instance names follow the instance of Iris-Lean or of the package they correspond to:

- an instance of a proof-mode class, or of an inference class such as `IntoGuarAt`, is
  `class_subject`: `elimModal_mupd`, `fromModal_mupd`, `intoGuarAt_forall`, as Iris-Lean's
  `elimModal_bupd` and `frame_fupd`;
- the instances of the judgment are the package's instances of its weakest precondition with
  `glwp` for `gwp`: `elimModal_bupd_glwp`, `elimModal_fupd_glwp_atomic`,
  `elimAcc_glwp_nonatomic`, as the package's `elimModal_bupd_gwp` and `elimAcc_gwp_nonatomic`;
- an instance that states a property of a definition is `subject_class`:
  `Par.below_persistent`, `isHandoff_persistent`, `Par.kids_hasRank`, as Iris-Lean's
  `affinely_persistent`.

## 2. Lantana's choices

- Twins of the package.  A declaration of Lantana that has a twin in the package takes the
  package's name, changed only where both would be in scope:
  - The judgment and its laws carry an `l`: `glwp` and `plwp` with their laws `glwp_*` and
    `plwp_*`, the step `lwpPre` and `lwpStep` and the closure `lwpClo`, for the package's `gwp`,
    `pwp`, `wpPre`, `wpStep` and `wpClo`; at a signature `S.glwpAt`, `S.lwpAt` and `S.lwp`,
    with the notation `LWP`, for the package's `S.gwpAt`, `S.wpAt` and `S.wp` with `WP`; the
    tactics are `lwp_*` (`lwp_pure`, `lwp_load`, `lwp_cofix`), for the package's `wp_*`.
  - A type that would clash with the package's under `open NoStepIndex` takes the prefix `L`:
    `LConf`, `LCallSpec`, `LClaims`, `LProgramG`, `LProgramRank`.
  - The parts of the judgment's construction are under `lwp.`: `lwp.step`, `lwp.mupdAt`,
    `lwp.liftTerm` and the closures `lwp.bindClo`, `lwp.weakenClo`, `lwp.mupdClo` and
    `lwp.stateInterpClo`, which so do not meet the package's `bindClo` and `weakenClo`.
  - A tactic makes its name a token (`lwp_load`), so no declaration has the name of a tactic.
  - A law of the package's definitions that the package does not state is in its namespace and
    under its naming, in `Lantana/Upstream/` (`NoStepIndex.fupd_mask_intro`,
    `NoStepIndex.ownOf_pair`).
  - The definitions and rules over a level of the package's formula layer are in the package's
    namespace `Level` (`Level.alwaysI`, `Level.alwaysI_alloc`, `Level.guar_untilI`), so that a
    level `L` reads them by dot notation (`L.alwaysI`), as the package states `Code.handle` and
    its rules.
- The weakest precondition.
  - The rules of the modalities are flat, as Iris-Lean's `wp_*`, `fupd_*` and `bupd_*`:
    `glwp_mono`, `glwp_bind`, `glwp_frame_left`, `mupd_bind`.
  - A coinduction principle is named after its kind, as the package's: `subject_coind` for the
    greatest fixed point, as `gfp_coind` (`TrProp.gfp_coind`, `guarAt_gfp_coind`,
    `ToyMach.wpThread_coind`); `plwp_pcoind` for the judgment at the empty hypothesis, as
    `pwp_pcoind`; and `subject_cofix` for a hypothesis usable only after a step, as
    `gpaco_cofix` and `known_cofix` (`glwp_cofix`, `glwp_cofix_map`, `LClaims.known_cofix`,
    `Task.knownRuns_cofix`, and the tactic `lwp_cofix`).
  - Among the lifting lemmas, `_fupd` is the form with masked updates around the step, as
    Iris's `wp_lift_step_fupd` (`glwp_lift_step_fupd`), and `_mupd` the form with a model update
    in front of the step (`glwp_lift_step_nodes_fupd_mupd`); `_nodes` is the form that hands in
    and receives the nodes of the threads a step crashes or recovers, `_or_crashed` the form for
    a thread that may be crashed, `_si` the form over the state interpretation, `_late` the form
    that chooses the bill after the step, and `_owned` the form under actions owned by threads.
  - The call specification is an argument of `glwp`, so a rule at every specification keeps the
    name of the rule of the judgment (`glwp_bind`, `glwp_cofix`).  The rules about
    specifications are in the namespace `LCallSpec`: `LCallSpec.glwp_call_triples`,
    `LCallSpec.plwp_close`, `LCallSpec.plwp_link`.
- The guarantee.  A rule of the guarantee `guarAt β d s P T`, of the level `s`, is `guarAt_*`
  (`guarAt_weaken`, `guarAt_exists`, `guarAt_gfp_coind`), and an instance that infers one is
  `guarOfAt_*` (`guarOfAt_sep`, `guarOfAt_isFlag`).  The guarantee of a given resource is
  `guar_*` after the resource (`Flag.guar_isFlag`, `Level.guar_alwaysI`), and so is an
  example's guarantee of its own resource (`FlagFork.guar_mainRes`).
- Assertions and predicates.
  - An IProp-valued definition is lowerCamelCase: `guarAt`, `isFlag`, `historyInterp`,
    `regStateFull`.
  - `TrProp C = Trace C → Prop` is an assertion type, like `iProp` (or Mathlib's `Set`), so
    its definitions are lowerCamelCase: `isBehavior`, `schedule`, `stepOfInfOften`,
    `Fairness.Action.strongFair`/`weakFair`, `AttemptGrant.fair`/`isCounter`/`certain`.
  - A Prop-valued definition is UpperCamelCase: `Fairness.MissHit.Fair`, `TrProp.Along`.
  - So the case tells the type, and one notion can have both forms: the engine's
    `Fairness.MissHit.Fair` and `IsCounter` are propositions about positions, and
    `Fairness.AttemptGrant.fair` and `isCounter` are the trace properties.  A lowerCamelCase
    `isFoo` is an assertion, as Iris-Lean's `isLock`, not a `Bool`.
- Order relations.
  - A relation is a lowercase `le` or `lt` only as the implementation of `LE` or `LT`, and then
    its lemmas are `le_refl`, `le_trans`, ….  The `LE` instances are `Model.Obligation.le`,
    `Model.Obligations.le` and `Model.Witness.le`.
  - The entailment of trace properties `R ⊆ S` is `TrProp.Subset`, protected, as Mathlib's
    `Set.Subset`; its lemmas are `TrProp.subset_refl`, `subset_trans`, ….
  - The other relations are UpperCamelCase (`Model.EventLe`, `Model.Witness.NoDischargeLe`).
- The model and the logic.
  - The model's types and relations are spelled out:
    - `Model.Obligation`/`Obligations` and `Model.Witness`/`Witnesses`;
    - the rounds `Obligations.NoDischarge` (every obligation stays or makes progress) and
      `Obligations.StayOrStep` (every obligation stays or takes a step), the same for the
      witnesses;
    - the pointwise `Witness.NoDischargeLe`.
  - The assertion families of the program logic keep short namespaces: `Obl.*` (`Obl.fuels`,
    `Obl.discharge_inv`, …), `Par.*` (`Par.below`, `Par.le`), `Wit.*` (`Wit.creds`), `Th.*`
    (`Th.carriers`, `Th.alloc_threads`) and `Fair.*` (`Fair.counts`).  The model has its own
    flat definitions under `Model.OPreds` (`parBelow`, `witCred`), which the families wrap.
  - Where a name is made of several words, an obligation is `Obl` and a witness is `Wit`: the
    families above, `Fair.wit`, and the types of ids, `OblId`, `OblIds`, `OblMap` and
    `FairWitId`, `FairWitIds`, `FairWitMap`, beside `ThreadId` and `ThreadMap`.  A plural is
    not abbreviated (`Fair.witnesses`, `Wit.layers`).
- Ranks and codes.  An instance that gives the rank of a definition is `subject_hasRank`
  (`Par.kids_hasRank`, `Th.active_hasRank`), one that gives its code ends in `_hasCode`
  (`Flag.isFlag_hasCode`, `Level.alwaysI_hasCode`), and a lemma that a definition fits at a rank
  is `fits_subject` (`fits_plwp`, `Model.fits_mupdBase`, as the package's `fits_pwp`), with
  `_of_le` for every rank above (`Model.fits_mupdBase_of_le`).
- Membership.  A class or abbreviation that says that the base or the ghost constructor holds a
  part is `…In`, after the package's `GhostMapIn`, `HeapIn` and `InvIn`: `Model.ModelIn`,
  `TraceIn`, `HeapLang.HeapLangIn`, `HeapLang.ThreadMapIn`, `ToyMach.ToyIn`.  The ghost
  libraries of `Lantana/Lib/` are the package's at Lantana's universes, with the package's
  names, their rank instances included (`HasRank.ghostMapAuth`, `HasRank.pointsTo`); the forms
  at a component of the base, which take the component first, add `…At`
  (`ghostMapAuthAt c dq m` beside `ghostMapAuth γ dq m`, `monoNatAuthAt`).
- Letters, at every layer.  `S` is a signature, `G` a knowledge, `T` a trace property, `p` and
  `q` codes, `P` and `Q` propositions, `i` and `j` threads, `E` a mask and `N` a namespace; `k`
  is an obligation, `D` a bill, `K` a set of children, `R` a set of witnesses (`stepPre i D R`;
  `W` where `R` is a resource, in `Lantana/HeapLang/Sig/Claims.lean`), `ℓ` a layer and `μ` a
  measure; `s` and `t` are levels; `B` is the base, `GF` the ghost constructor, `U` the labels,
  `β` a bound and `d` a decoder.  `K` is also an evaluation context, Iris's letter (`K : Ectx`,
  `K : List ECtxItem`): the type tells it from a set of children.  The context of a thread's
  expression in a specification is `C` (`threadExpr i C e`).
- Namespace constants are `fooN`, from their label (Iris-Lean's `ticketLockN`):
  `ticketLockN := nroot.@"ticket_lock"`, `invN`, `eventuallyN`, `returnN`, `Flag.flagN`.  A
  namespace is an `abbrev`, so that `solve_ndisj` sees it.
- Specification lemmas.  In the examples, a lemma `gMain … ⊆ rMain …` from the guarantee of a
  program to the property its theorem states is `gMain_external_subset` (`gClient_external_subset`
  for `gClient`).
- Signatures.  A language's signature is `Sig` in the namespace of the language (`HeapLang.Sig`,
  `ToyMach.Sig`), and what is language-neutral, the standard core they are built from, is in
  `Lantana.Standard` (`Standard.BaseOf`, `Standard.levelOf`; `docs/interface.md`, §1).  The words
  of a signature are definitions in the namespace of its structure, read by dot notation
  (`S.lwp`, `S.fupdAt`, `S.Code`), and the rules at the words are in the same namespace
  (`Sig.glwp_mono`, `Sig.inv_alloc`).
- Libraries, examples and tests.
  - A library of HeapLang is in the namespace of the language and its name, without `Lib`
    (`Lantana.HeapLang.Flag` for `Lantana/HeapLang/Lib/Flag.lean`), and an example in the
    namespace of its file (`Lantana.HeapLang.Examples.FlagFork` for
    `Lantana/HeapLang/Examples/FlagFork.lean`).  A budgeted copy of either is in the namespace
    `Budgeted` of the original and keeps its names (`Lantana.HeapLang.Flag.Budgeted`;
    `docs/budget.md`, on the budgeted examples).
  - The case studies of `Lantana/Examples/` leave `Examples` out of their namespace
    (`Lantana.Events`, `Lantana.CrashWorker`): a namespace `Lantana.Examples` would make
    `Lantana.HeapLang.Examples` mirror it (§1).  The crash case study is `CrashWorker` because
    `Lantana.Crash` is the class of crashing languages.
  - A test sits at the path of the module it tests, under `LantanaTest/` for `Lantana/`, in the
    namespace of its path (`LantanaTest.HeapLang.Lib.Flag` in `LantanaTest/HeapLang/Lib/Flag.lean`
    tests `Lantana/HeapLang/Lib/Flag.lean`); a test of a topic with no module of its own sits in
    the directory of its layer (`LantanaTest/HeapLang/Loops.lean`).  The namespace of a test's
    path may mirror another test's (`LantanaTest.ProofMode.Temporal` beside
    `LantanaTest.Temporal`).
- General facts about the types of Lean and of Iris-Lean live in `Lantana/Prelude/`
  (`Lantana/Prelude/List.lean`), in the type's namespace (`List.getElem?_set_append`,
  `Option.Rel.inv`, `Iris.Qp.half_add`).

## 3. Accepted exceptions

The lint accepts these, each listed in `scripts/naming/lint.py` with its reason:

- Iris-Lean's names in HeapLang.  The declarations of `Lantana/HeapLang/` that restate one of
  Iris-Lean's HeapLang keep its name: `Exp.binop`, `Exp.unop`, `unexpBinop`, `unexpUnop`,
  `loc_add_n`, `loc_add_assoc`, `loc_add_zero`, `loc_add_inj`.
- The package's names.  A twin of a declaration of the package keeps its name: `iProp`,
  `HeapLang.Sig.iProp` and `ToyMach.Sig.iProp`, Iris's word for the propositions of its program
  logic (`iProp Σ`), though they are Type-valued.
- Order relations.  The implementations of `LE` and `LT` are `le` and `lt` (`Model.Obligations.le`,
  `Measure.lt`), though they are Prop-valued.
- Functors.  A term-valued definition whose name ends in `F`, `RF`, `URF`, `GF` or `OF` may be
  UpperCamelCase, as Iris-Lean's functors (`AuthURF`).
- `_all`.  In a name that ends in `_forest_all` (`Obl.discharge_forest_all`,
  `Level.untilI_discharge_opened_forest_all`), `_all` is "all the roots", not ∀.
- `wf`.  Outside `Lantana/Temporal/Fairness/`, `wf` is "well-formed" (`historyInterp_wf`,
  `Model.oforest_wf`); inside, it would abbreviate `weakFair`.
- Restatements.  A client over the stable flag states the safety of the same program as its
  base client (`HeapLang.Examples.FlagStableClient.flagClient_safety_of` and
  `HeapLang.Examples.FlagClient.safety_of`, four pairs), and a theorem in a namespace
  `Budgeted` restates the theorem of the same name outside it.
- Names from outside Lantana.  Two theorems are named in lowerCamelCase after the declaration
  that their conclusion states, which is not Lantana's and which the lint does not see:
  `Budget.IsFund.fromAssumption`, after Iris-Lean's class `FromAssumption`, and
  `List.Nodup.filterMap`, after Lean's `List.filterMap`.

Review accepts two more:

- Instances.  An instance may be named in lowerCamelCase with no suffix (`PureExecCtx.appR`).
- Example programs.  In the clients of the examples, lemma names keep the name of the
  program they are about (`HeapLang.Examples.FlagStableClient.flagClient_adequacy`, about the
  flag client run over the stable flag).

## 4. The lint

`scripts/naming/lint.sh`, step 7 of `scripts/check-all.sh`, checks the declarations of the built
library and test suite: it dumps those of `Lantana` and those of every module of
`LantanaTest` with `scripts/naming/Dump.lean` (each with its kind, its module, whether it is
private, whether its type ends in `Prop` or `Type`, and a hash of its statement), and
`scripts/naming/lint.py` flags, among them, skipping the syntax declarations and those that Lean
generates:

- a name with a double underscore;
- a definition (`def`, `abbrev`, `opaque`) with an underscore; a Prop- or Type-valued one in
  lowerCamelCase, or a term-valued one in UpperCamelCase; a definition named by a word of the
  vocabulary;
- a type that is not UpperCamelCase or has an underscore, a constructor that is UpperCamelCase or
  has an underscore, and an instance whose name starts with a capital;
- a theorem with an UpperCamelCase word other than `True` and `False`; a theorem named in
  lowerCamelCase that is neither named after another declaration, the definition its conclusion
  states (`HeapLang.Sig.lProgramRank`, after `LProgramRank`), nor a projection of a Prop class or
  structure, a field (`PureExecCtx.pureExecCtx`, `LClaims.AtRank.decBelow`) or a parent
  projection (`LClaims.AtRank.toLProgramRank`), which the dump gives as theorems and the lint
  tells apart by the line of the source;
- in the names of theorems and instances, the words of the vocabulary of §1 (with `l` and `r`
  for `left` and `right`) and the abbreviations of the names of definitions (`sf`, `ndf`,
  `obls`; the list is in `lint.py`); an abbreviation inside the camel-case name of a definition
  or a type (`workerObls`);
- a theorem or an instance named after the flat spelling of a definition `Foo.bar` of the
  library (`witLayers_persistent`, when the definition is `Wit.layers`), unless a definition of
  the library or in scope has that name (`oblInv`, beside `Obl.inv`); one named `foo_bar…`
  beside the family `Foo.bar…` in its namespace (`obl_discharge_leaf_roots`); and a theorem
  whose first word repeats its namespace (`Crash.crash_adequacy`), unless that word is a
  definition in scope or the namespace is a type;
- a definition or a type in UpperCamelCase whose name starts with a namespace or a type of the
  library cased otherwise (`OwitRel`, when the namespace is `OWit`);
- a camel-case word of a name that a namespace, a type or a constructor writes as two words
  (`unexpBinop`, when the type is `BinOp`);
- a namespace constant `N…` (write `fooN`);
- a declaration in a namespace whose last component is also a namespace under a shorter prefix
  (`HeapLang.Obl`, beside `Obl`), except a test's in the namespace of its path (§2);
- two public theorems of the library with the same statement (the hash ignores binder names
  and implicitness), but a theorem in the namespace `Budgeted` and the one it restates.

The check of the result sort is syntactic: an IProp-, `TrProp`- or Set-valued definition counts
as term-valued.  The exceptions of §3 are in `lint.py` with their reasons, and an exception that
matches no finding is a violation.  The lint reads names: it rejects the words of the
vocabulary, but that a name says what its statement says (`subset` for `⊆`, `insert` for an
insertion) and the letters of §2 are checked by review.

## 5. Renaming declarations

- `scripts/naming/rename.py RENAMES.tsv [NAMESPACES.tsv]` renames declarations everywhere
  from the build's `.ilean` reference data: the declarations, every resolved usage
  (generalized field notation included), the `namespace`/`end`/`open` commands, and the
  backticked mentions in comments and in the documents given with `--docs`.  It keeps each
  usage written relative to the namespace it was resolved through, and reports what it could
  not place; `--dry-run` reports without writing.
- `scripts/naming/captures.py` then finds, from the `.ilean` data of the tree before the
  rename, the usages that a new name would capture (a bare `exists_mono`, meant for Iris-Lean's
  BI lemma, inside the namespace that gains `TrProp.exists_mono`) and, with `--fix`, qualifies
  them.
- Identifiers inside syntax quotations are not references: the build finds them.  Two more
  places are checked by hand: the keys of delaborators (`@[delab app.…]`), of which `rename.py`
  rewrites the last components only, and the `end` of a namespace after a
  `public meta section`, which it does not track.

# Naming

Lantana follows Iris-Lean's naming conventions (`Iris/style.md` in Iris-Lean), which are
Mathlib's.  This note records them as they apply here (§1), the choices specific to Lantana (§2),
the accepted exceptions (§3), the lint that checks them (§4), and the tools for renaming
declarations (§5).

The names of the Rocq development do not constrain Lean names (`docs/rocq.md`, §3.7).

## 1. The rules

| Kind | Convention | Examples |
|---|---|---|
| Types, structures, classes; Prop- and Type-valued definitions | UpperCamelCase | `Model.Obligation`, `TrProp`, `Model.Obligation.Step`, `Cfg.Active`, `Model.ChownRel` |
| Other definitions and abbreviations | lowerCamelCase | `lwp.pre`, `lwp.stepAt`, `guar`, `historyInterp`, `Obl.fuels` |
| Constructors, data fields | lowerCamelCase | `Exp.chooseNat`, `LantanaGS_gen.forkPost` |
| Theorems, Prop fields | snake_case | `lwp_mono`, `Obl.fuel_lt`, `IntoGuarAt.into_guar` |
| Instances | lowerCamelCase head, then a suffix after underscores | `elimModalFupdLwp_wrongMask`, `isTask_hasRank`; anonymous ones get Lean's names |
| Hypotheses | Lean ones lowercase (`h`, `hΩ`); Iris ones capitalised (`H`, `Hσ`) | |

Theorem names:

- Definitions keep their spelling.  A lowerCamelCase definition keeps its spelling inside a
  theorem name, and an UpperCamelCase one is written in lowerCamelCase: `lwp.step_mono`,
  `historyInterp_wf`, `Obligations.stayOrStep_trans` (about `StayOrStep`),
  `isSome_toVal_of_baseStep`.  A name is not split into snake_case words: `reg_state_full` would
  be wrong for `regStateFull`.  A definition's name is not abbreviated either:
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
  definitions (`TrProp.forall`).  The worked examples of a module are `example_…`
  (`GuaranteeInfer.example_iprop`).
- Relations. A name says `le` for `≤`, and `subset` for `⊆`
  (`TrProp.subset_refl`, `Th.carriers_kids_subset`, `invN_subset`).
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
    lowest layer that has the type (`OblIds.erase_eq_diff` in `Lantana.Prelude`).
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

Instance names follow the instance of Iris-Lean they correspond to:

- an instance of a proof-mode class, or of an inference class such as `IntoGuarAt`, is
  `class_subject`: `elimModal_mupd`, `fromModal_mupd`, `intoGuarAt_forall`, as Iris-Lean's
  `elimModal_bupd` and `frame_fupd`;
- the instances for `lWP` are those of Iris-Lean's `WP` with `Lwp` for `Wp`:
  `elimModalBupdLwp`, `frameLwp`, `elimModalFupdLwp_wrongMask`, as `elimModalBupdWp` and
  `frameWp`;
- an instance that states a property of a definition is `subject_class`:
  `Par.below_persistent`, `isHandoff_persistent`, `Par.kids_hasRank`, as Iris-Lean's
  `affinely_persistent`.

## 2. Lantana's choices

- The weakest precondition.
  - The rules of the modalities are flat, as Iris-Lean's `wp_*`, `fupd_*` and `bupd_*`:
    `lwp_mono`, `lwp_bind`, `lwp_frame_left`, `mupd_*`.
  - A coinduction principle is `subject_coind`, as `gfp_coind` of the fixpoints: `lwp_coind`,
    `lwp_coind_plain`, `guarAt_gfp_coind`, `known_coind`, and the tactic `lwp_coind`.  One at
    the Lean level is `subject_cofix`, as the package's `gpaco_cofix`: `lwp_cofix`,
    `lwp_cofix_indexed`.
  - Among the lifting lemmas, `_fupd` is the form with fancy updates around the step, as Iris's
    `wp_lift_step_fupd` (`lwp_lift_step_fupd`), and `_mupd` the form with a model update in
    front of the step (`lwp_lift_step_nodes_fupd_mupd`); `_nodes` is the form that hands in and
    receives the nodes of the threads a step crashes or recovers, `_si` the form over the state
    interpretation and `_late` the form that pays the bill after the step.
  - The call specification is an argument of `lWP`, so a rule at every specification keeps the
    name of the rule of `lWP` (`lwp_bind`, `lwp_cofix_indexed`).  The rules about
    specifications are under `lwp.CallSpec_gen`: `lwp.CallSpec_gen.lwp_call_triples`,
    `lwp.CallSpec_gen.lwp_close_guarded`, `lwp.CallSpec_gen.Implemented.close`; the user's side
    calls them by their names in `lwp.CallSpec`, which exports them (General forms, below).
  - The construction of `lWP` lives under `lwp.`, as Iris-Lean's `wp.pre`: `lwp.step`,
    `lwp.pre`, `lwp.liftTerm`.  The uncurried construction is under `lwp.Internal`, as
    Iris-Lean's `twp.Internal`: `Args`, `pre'`, `pre'_mono`.
- The guarantee.  A rule of the guarantee `P ⊨ₜ[s] G` at a level is `guarAt_*`
  (`guarAt_weaken`, `guarAt_exists`, `guarAt_gfp_coind`).  The guarantee at the rank found for
  `P`, `P ⊨ₜ G` (`guar`), is reducible to it, so these rules apply to it as they stand.  A rule
  is `guar_*` when the ranks found are part of its statement (`guar_and`, `guar_canon`), and so
  is an example's guarantee of its own resource (`guar_clientRes`).
- Assertions and predicates.
  - An IProp-valued definition is lowerCamelCase: `guar`, `guarAt`, `taskAt`, `regStateFull`.
  - `TrProp C = Trace C → Prop` is an assertion type, like `IProp` (or Mathlib's `Set`), so
    its definitions are lowerCamelCase: `isBehavior`, `schedule`, `stepOfInfOften`,
    `Fairness.Action.strongFair`/`weakFair`, `AttemptGrant.fair`/`isCounter`/`certain`.
  - A Prop-valued definition is UpperCamelCase: `Fairness.MissHit.Fair`, `TrProp.Along`.
  - So the case tells the type, and one notion can have both forms: the engine's
    `Fairness.MissHit.Fair` and `IsCounter` are propositions about positions, and
    `Fairness.AttemptGrant.fair` and `isCounter` are the trace properties.  A lowerCamelCase
    `isFoo` is an assertion, as Iris-Lean's `isLock`, not a `Bool`.
- Order relations.
  - A relation is a lowercase `le` only as the implementation of `LE`, and then its lemmas are
    `le_refl`, `le_trans`, ….  The `LE` instances are `Model.Obligation.le`,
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
    `Obl.discharge_inv`, …), `Par.*` (`Par.below`, `Par.le`), `Wit.*` (`Wit.creds`) and `Th.*`
    (`Th.carriers`, `Th.alloc_threads`).  The model has its own flat definitions under
    `Model.OPreds` (`parBelow`, `witCred`), which the families wrap.
  - Where a name is made of several words, an obligation is `Obl` and a witness is `Wit`: the
    families above, `Fair.wit`, and the types of ids, `OblId`, `OblIds`, `OblMap` and
    `FairWitId`, `FairWitIds`, `FairWitMap`, beside `ThreadId` and `ThreadMap`.  A plural is
    not abbreviated (`Fair.witnesses`, `Wit.layers`).
- Ranks.
  - An instance that gives the rank of a definition is `subject_hasRank` (`isTask_hasRank`,
    `Par.kids_hasRank`, `flagInv_hasRank`), and a lemma that a definition fits at a rank is
    `fits_subject` (`fits_invL`, as the package's `fits_floor`).
  - A rank is `r`, `s` or `t`, and the rank of the tasks that a library stores is `rt`, a
    parameter of the library (`Handoff.isHandoff rt …`) that a client fixes
    (`HandoffClient.taskRank`).
  - The interpretation of the labels comes before the other classes:
    `[InvGS GF] [ModelGS Idx GF]`.
- Ghost-state classes: `…G` for a bundle of `inG`s (`MonoListG`, `HandoffG`), `…GS` with
  its ghost names (`InvHeapGS`), and `…GpreS` before allocation (`InvHeapGpreS`).
- General forms.  A declaration that a user reads at a world `GF` has one name per reading,
  as Iris-Lean's `InvGS_gen` and `InvGS`: `X_gen` is the general form over the interface, and
  `X`, in the same namespace, its form at a world (`ModelGS_gen Idx G` and `ModelGS Idx GF`,
  `lwp.CallSpec_gen` and `lwp.CallSpec`, `lwp_adequacy_safety_gen` and `lwp_adequacy_safety`);
  `docs/interface.md`, §2 says what the two forms are.  The members of the general form are in
  its namespace (`ModelGS_gen.ofNames`, at a world `ModelGS.ofNames`).  The user's side writes
  the forms at a world only (`scripts/check-surface.py`).
- Namespace constants are `fooN`, from their label (Iris-Lean's `ticketLockN`):
  `ticketLockN := nroot.@"ticket_lock"`, `invN`, `eventuallyN`, `returnN`.
- Specification lemmas.  In the examples, a lemma `gMain … ⊆ rMain …` from the guarantee of a
  program to the property its theorem states is `gMain_external_subset` (`gClient_external_subset`
  for `gClient`).
- Signatures.  A language's signature is `Sig` in the namespace of the language (`HeapLang.Sig`,
  `ToyMach.Sig`), and what is language-neutral, the standard core they are built from, is in
  `Lantana.Standard` (`Standard.BaseOf`, `Standard.levelOf`; `docs/interface.md`, §1).
- Examples and tests.
  - An example of a language is in the namespace of its file (`Lantana.HeapLang.Examples.Flag`
    for `Lantana/HeapLang/Examples/Flag.lean`); its budgeted copy is in the namespace `Budgeted`
    of the original (`Lantana.HeapLang.Examples.Flag.Budgeted`; `docs/budget.md`, §8).
  - The case studies of `Lantana/Examples/` leave `Examples` out of their namespace
    (`Lantana.Events`, `Lantana.CrashWorker`): a namespace `Lantana.Examples` would make
    `Lantana.HeapLang.Examples` mirror it (§1).  The crash case study is `CrashWorker` because
    `Lantana.Crash` is the class of crashing languages.
  - A test sits at the path of the module it tests, under `LantanaTest/` for `Lantana/`, in the
    namespace of its path (`LantanaTest.ProgramLogic.Coind` in
    `LantanaTest/ProgramLogic/Coind.lean` tests `Lantana/ProgramLogic/Coind.lean`); a test of a
    topic with no module of its own sits in the directory of its layer
    (`LantanaTest/HeapLang/Loops.lean`).  The namespace of a test's path may mirror another
    test's (`LantanaTest.ProofMode.Temporal` beside `LantanaTest.Temporal`).
- General facts about the types of Lean and of Iris-Lean live in `Lantana.Prelude`
  (`Lantana/Prelude/List.lean`), in the type's namespace (`List.getElem?_set_append`,
  `Option.Rel.inv`, `Iris.Qp.half_add`).

## 3. Accepted exceptions

- Functors and world signatures are UpperCamelCase (`HeapF`, `ExGF`, `ToyGF`), as
  Iris-Lean's functors and functor bundles (`AuthURF`).
- Declarations in Iris-Lean's namespace.  `Iris.Stuckness.MaybeReducible` and `PureSafe` are
  declared there, for dot notation (`s.MaybeReducible (e, σ)`).  The first is Iris-Lean's
  `Stuckness.MaybeReducible`, with the same signature; it lives in
  `Iris.ProgramLogic.WeakestPre`, which Lantana does not import.
- Iris-Lean's names in HeapLang.  The declarations of `Lantana/HeapLang/` that restate one of
  Iris-Lean's HeapLang keep its name: `Exp.binop`, `Exp.unop`, `unexpBinop`, `unexpUnop`,
  `loc_add_n`, `loc_add_assoc`, `loc_add_zero`, `loc_add_inj` (the list is in `lint.py`).
- The package's names.  A twin of a declaration of the package keeps its name: `iProp` and
  `Sig.iProp`, Iris's word for the propositions of its program logic (`iProp Σ`).
- lowerCamelCase theorem names.  A theorem may be named in lowerCamelCase in two cases:
  - it is named after its conclusion (`Model.ModelHistoryWf.isPrefix`,
    `Stuckness.PureSafe.maybeReducible`);
  - it is the field of a Prop class (`PureExecCtx.pureExecCtx`), or an instance
    (`PureExecCtx.appR`).
- `_all`.  In `Obl.discharge_forest_all` and `*_discharge_opened_forest_all`, `_all` is "all
  the roots", not ∀.
- Example programs.  In the clients of the examples, lemma names keep the name of the
  program they are about (`HeapLang.Examples.FlagStableClient.flagClient_adequacy`, about the
  flag client run over the stable flag).

## 4. The lint

`scripts/naming/lint.sh` checks §1–§3 on the built library and test suite: run it after
`lake build` and `lake test`; exit code 1 on a violation.
- It dumps every declaration with `scripts/naming/Dump.lean`: its kind, its module, whether
  its type ends in `Prop` or `Type`, and a hash of its statement.
- `scripts/naming/lint.py` then flags:
  - a name with a double underscore;
  - a Prop- or Type-valued definition in lowerCamelCase, or a term-valued one in
    UpperCamelCase;
  - a definition with an underscore;
  - a theorem with an UpperCamelCase word other than `True` and `False`, or named in
    lowerCamelCase without a definition of that name or a class it is the field of (§3);
  - the vocabulary of §1, in the names of theorems and instances and as the name of a
    definition;
  - an abbreviation of a definition's name (`sf`, `ndf`, `obls`; the list is in `lint.py`),
    also inside the camel-case name of a definition (`workerObls`);
  - a theorem or an instance named after the flat spelling of a namespaced definition of the
    library (`witLayers_persistent`, when the definition is `Wit.layers`), unless a definition
    of the library has that name (`oblInv`, beside `Obl.inv`), or named `foo_bar…` beside
    the family `Foo.bar…` of the same namespace (`obl_discharge_leaf_roots`);
  - a theorem whose first word repeats its namespace (`Crash.crash_adequacy`), unless that
    word is a definition in scope or the namespace is a class;
  - a word cased differently from the namespace or type of the library it comes from
    (`OwitRel`), and two words written as one (`lwpCmpxchgSuc`, when the constructor is
    `cmpXchg`);
  - an `N…` namespace constant;
  - types and constructors in the wrong case;
  - a declaration in a namespace that mirrors one of an enclosing namespace (`HeapLang.Obl`),
    except a test's in the namespace of its path (§2);
  - two public theorems of the library with the same statement (the hash ignores binder names
    and implicitness).  A theorem in the namespace `Budgeted` of an example may restate the
    theorem of the same name outside it (`docs/budget.md`, §8).

The check of the result sort is syntactic: an IProp-, `TrProp`- or Set-valued definition counts
as term-valued.  Its exceptions, and the restatements kept on purpose, are listed in `lint.py`
with their reasons; an exception that matches no finding is a violation.  Apart from the
statement hash, the lint reads names: it rejects the words of the vocabulary, but that a name
says what its statement says (`subset` for `⊆`, `insert` for an insertion) is checked by review.

## 5. Renaming declarations

- `scripts/naming/rename.py RENAMES.tsv [NAMESPACES.tsv]` renames declarations everywhere
  from the build's `.ilean` reference data: the declarations, every resolved usage
  (generalized field notation included), the `namespace`/`end`/`open` commands, and the
  backticked mentions in comments and in the documents given with `--docs`.  It keeps each
  usage written relative to the namespace it was resolved through, and reports what it could
  not place.
- `scripts/naming/captures.py` then finds the usages that a new name would capture (a bare
  `exists_mono`, meant for Iris-Lean's BI lemma, inside the namespace that gains
  `TrProp.exists_mono`) and qualifies them.
- Identifiers inside syntax quotations are not references: the build finds them.

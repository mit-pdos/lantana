# The port of Lantana onto the package's signature

This document is the account of one change: Lantana, which stood on an interface of its own
over an abstract logic, now stands on the package `NoStepIndex` (`no-step-index/`) through a
signature. It is written for the review of that change. It says what the port is (§1), what
each part of the old tree became (§2), which decisions were taken in the owner's place (§3),
where the new tree proves less than the old (§4), what is left open (§5), and what Lantana asks
of the package (§6).

The tree before the port is the tag `port-before-sig`, commit `b2ac82449a`; a file of it is
cited with the commit before its path (`b2ac82449a:Lantana/HeapLang/Examples/Flag.lean`), and
`git show port-before-sig:PATH` prints it. Names of the old tree appear only in table columns
headed "Before" and in quoted code. The words of the signature (`S.iProp`, `S.Code`, `S.Know`,
`S.known`, codes, claims) are defined in `docs/interface.md`; how a library, a client, a closed
example and a budgeted twin are written is `docs/usage.md`.

What the owner has answered, and nothing more: the plan of the port, with its decisions D1 to
D10, was approved as written ("Start the plan"); the pattern of a library was approved for
now, to be judged by the examples ("Looks good for now. I'll need to see how the examples
go."). Every other decision in §3 is unconfirmed.

## 1. What the port is

### 1.1 Before and after

Before the port, Lantana stated its program logic over an abstract proposition type with a
class for each part of the logic (the fancy update and its decoder, invariants, ghost state,
the model, the trace layer), each in a general form and a form at a world. Two models
instantiated it: a tower of resource worlds and a flat world. The two foundations of the
package were split by directory in every layer (ranks, knowledge, the two combined). The
judgment ranged over every invariant name, so it fit at no rank, and a program stored in an
invariant needed a floor below the judgment's rank. A library could have several
specifications, one per way of storing code (by a call specification, by the provider's
captures, by claims). The HeapLang libraries were written at one world of cameras fixed for the
whole development.

After the port:

- The package is in `no-step-index/` verbatim: the tip `c82abbd7` of the theory branch, merged
  at `eb10e816`, never edited (D1). What Lantana would change there is §6.
- Lantana's propositions are the package's at Lantana's universes, `iProp B GF`
  (`Lantana/IProp.lean`), with ranks `Ordinal.{2}`; the fancy update, invariants, ghost state
  and the heap are the package's (with the exceptions of decision 2).
- Above the package's model are Lantana's general layers, on the critical path: the obligation
  model (`Lantana/Model/`), the judgment `glwp β d J r g i E e Φ` under a bound `β` at a decoder
  `d` (`Lantana/ProgramLogic/WeakestPre/`), claims and live calls, the trace layer and adequacy
  (`Lantana/ProgramLogic/`). Every judgment of a signature is under one bound and fits at its
  rank (`fits_plwp`); a stored program is a claim; there is no floor (D4).
- Above them, one signature per language: HeapLang's `Lantana.HeapLang.Sig` (a user takes
  `heapSig`), with its words, notation, printing and tactics (`docs/interface.md` §1 to §8),
  and the toy machine's `Lantana.ToyMach.Sig`. The builders that do not depend on the language
  are in `Lantana.Standard` (`Lantana/ProgramLogic/Formula/Standard.lean`).
- A library states one specification per operation, a triple over codes at every knowledge, at
  a variable signature; a closed theorem is one application of adequacy at a closing signature.

### 1.2 One specification in both trees

The flag's `set` before the port (`b2ac82449a:Lantana/HeapLang/Examples/Flag.lean`), with the
`variable` line of its section:

```lean
variable {GF : WorldSig} {Idx : Type} [InvGS GF] [ModelGS Idx GF] [HeapGS GF]
  [FairChoices Idx]

theorem set_spec : ∃ μ : Measure, ∀ (i : ThreadId) (l : Loc) (G : OblIds)
    (p : Parent) (K : OblIds) (k : OblId) (ℓ : Layer) (C : List ECtxItem),
    ⊢@{IProp GF} l{{{ threadExpr i C hl(v(&set) #l) ∗ thCarriers i G ∗
          ([∗set] g ∈ G, Obl.fuel g 0 μ) ∗ Par.kids p K ∗ ⌜k ∈ K⌝ ∗
          oblKids k ∅ ∗ flagTk l k ∗ isFlag l k ℓ }}}
        hl(v(&set) #l) @ i
      l{{{ RET hl_val(#()); threadExpr i C hl(#()) ∗ thCarriers i G ∗
        Par.kids p (K.erase k) ∗ Obl.discharged k }}} := by
  refine ⟨10, fun i l G p K k ℓ C => ?_⟩
```

and after (`Lantana/HeapLang/Lib/Flag.lean`):

```lean
variable {S : Sig}

theorem set_spec : ∃ μ : Measure, ∀ (i : ThreadId) (D : OblIds) (l : Loc) (k : OblId) (ℓ : Layer)
    (p : Parent) (K : OblIds),
    l{{ thCarriers i D ∗ ([∗set] g ∈ D, Obl.fuel g 0 μ) ∗ Par.kids p K ∗ ⌜k ∈ K⌝ ∗ oblKids k ∅ ∗
        flagTk l k ∗ isFlag l k ℓ }}
      hl(v(&set) #l) @ i
    l{{ RET hl_val(#()); thCarriers i D ∗ Par.kids p (K.erase k) ∗ Obl.discharged k }} := by
  obtain ⟨μ, hbody⟩ := set_body_spec (S := S)
  refine ⟨1 + μ, fun i D l k ℓ p K => ?_⟩
```

What changed, line by line:

- The world of cameras and its four classes are one variable signature `S`. A library that has
  ghost state of its own asks for it by membership (`[Component A S.Base]`); the flag has none.
- The thread token `threadExpr i C e` and the evaluation context `C` are gone from the
  statement: the triple carries the token at every context (decision 22).
- The thread's bill is `D`; `G` is now the knowledge, which the triple binds with the context
  and the two coinduction hypotheses (`docs/interface.md` §5).
- The measure is `1 + μ`, with `μ = 1` from the body: 2 where the old one was 10.
- The handle `isFlag` and the token `flagTk` have no rank instance: they have `HasCode S.level`
  instances, so that a client nests them in a code. No rank appears in a library.
- The old proof was one block of 35 lines. Now the store has its own specification,
  `set_body_spec` (24 proof lines), `set_spec` is one pure step and an application of it (13
  lines), and `set_known`, the claim of `set` stored bare, is its third use (decision 35). The
  old second specification, for a flag whose obligation is a child of the calling thread, has
  no successor: `set_spec` takes any parent `p`, the thread included.

### 1.3 The checks at the end

`scripts/check-all.sh --package` (its steps: `README.md`, "Build and check") exits 0 at every
step at `34e1d61b`, the package's own checks included; the build from scratch of the three
libraries was made at `faf9dd2a`, and only this document and the two scripts of the naming lint
have changed since. The steps: the build of `Lantana`, the package and the tests with warnings
as errors (939 jobs); the audit (no `sorry`, `admit`, `axiom`, `native_decide`, and only the
options of its list); the layering (2065 imports); `lake test`; the statement base (91 closed
statements, `scripts/statements/`); the axioms (no declaration is an axiom; the 28 main
theorems and the 13 budgeted twins depend on `propext`, `Classical.choice` and `Quot.sound`
only); the naming lint (0 violations); the file map (`docs/review-guide.md`, a row for each of
the 473 Lean files); the citations of the documents and of the comments (none not found); the
package's nine checks (`no-step-index/scripts/check-all.sh`). The commits after `34e1d61b`
change this document only.

Three things the port must not touch were compared with the tree before it: `lakefile.toml`,
`lake-manifest.json` and `lean-toolchain` do not differ from `port-before-sig`; `no-step-index/`
does not differ from the merge `eb10e816` nor from the tip of the theory branch (`2d95a1e6`),
whose commits after `c82abbd7` add documents only; the files of `docs/` that the port was told
to leave alone were changed since the tag only by the owner's two commits that came in with
that merge.

## 2. Old to new

Counted on the two trees (`.lean` files, lines with comments):

| | Files before | Lines before | Files now | Lines now |
|---|--:|--:|--:|--:|
| `Lantana/` | 316 | 79,216 | 304 | 77,151 |
| `LantanaTest/` | 69 | 11,323 | 167 | 24,682 |

`old/`, where the files waited during the port, is gone.

### 2.1 By layer

The tables give the old file or notion, what it became, and a note. A row "none" says why. The
declaration-by-declaration tables of each part are not reproduced here; the names a user meets
are in the documents of each layer.

The layers without logic, `Lantana/Prelude/`, `Lantana/Algebra/`, `Lantana/Temporal/`, are kept
as they were, with four changes: the classes of levels go (levels are ordinals,
`Ordinal.{0}`); three declarations of the old generic maps are the package's; the lists of
sets move from `Algebra` to `Lantana/Prelude/ListOfSets.lean`; the big operators of the old base
logic move to `Lantana/Prelude/BigOp.lean` (they hold over any BI).

**The base logic.**

| Before | Now | Note |
|---|---|---|
| `b2ac82449a:Lantana/BaseLogic/Logic.lean`: the abstract logic and its classes | `Lantana/IProp.lean`, over the package's model | decision 1 |
| `b2ac82449a:Lantana/BaseLogic/FUpd.lean`: the fancy update of a decoder class, with notation | the package's `fupd β d E₁ E₂ P`; the laws it lacks in `Lantana/Upstream/FUpd.lean` | no notation at the general layer: `\|={E₁,E₂}=>` is the signature's |
| `b2ac82449a:Lantana/BaseLogic/Invariants.lean` and its ranked form | the package's `invP`, `invAt`, `Code.handle` and tactic `iinv`; `Lantana/Upstream/InvAt.lean` | |
| `b2ac82449a:Lantana/BaseLogic/CoPset.lean` | masks `NSet Name`, Iris-Lean's namespaces | D2 |
| `b2ac82449a:Lantana/BaseLogic/Ghost`: Res, Own (the ghost-state classes) | the package's `Component`, `GhostIn`, `ownBaseNamed`, `ownNamed` | |
| `b2ac82449a:Lantana/BaseLogic/Ghost`: GhostVar, GhostMap, MonoNat, MonoList, MonoZ; LockLevel | `Lantana/Lib/` (files of the same names, and `Lantana/Lib/Token.lean`) | the package's libraries at Lantana's universes, and Lantana's own (decision 2) |
| `b2ac82449a:Lantana/BaseLogic/Ghost/GenHeap.lean` | `Lantana/Lib/Heap/Heap.lean` | the package's heap: no ghost name, no meta tokens |
| `b2ac82449a:Lantana/BaseLogic/Ranks/Ghost.lean` | a `HasRank` instance beside each definition of `Lantana/Lib/` | |
| `b2ac82449a:Lantana/BaseLogic/Flat.lean`, `b2ac82449a:Lantana/BaseLogic/Ranks`: World, Logic, ClosedWorld, Floor, AtWorld, Obligations | none | the flat world, the worlds of the tower and the floor are gone (D2, D4) |
| `b2ac82449a:Lantana/BaseLogic/CInvariants.lean`, `b2ac82449a:Lantana/BaseLogic/InvHeap.lean` | none | no user outside their tests |
| none | `Lantana/Upstream/` | laws in the package's namespace that it does not state (decision 5, §6) |
| none | `Lantana/Lib/GhostMapAt.lean`, `Lantana/Lib/MonoListAt.lean`, `Lantana/Lib/MonoNatAt.lean`, `Lantana/Lib/GhostVarAt.lean` | the laws of a cell at a component of the base, with no ghost name (decision 6) |

**The obligation model** (`b2ac82449a:Lantana/BaseLogic/Obligations`).

| Before | Now | Note |
|---|---|---|
| Obligation, Witness, Forest, ForestMaps, ModelRel, FairWitness | `Lantana/Model/Obligations/`, the same file names | pure, unchanged |
| OSat, OSatGhost, OWit, ModelHistory, OFair, OForest, OForestGhost, OForestNodes, OForestSteps | `Lantana/Model/Ghost/`, the same file names; the fixed cells in `Lantana/Model/Ghost/Cells.lean` | the classes that held the ghost names of the fixed cells are gone (decision 6) |
| OPredsBase, OPreds | `Lantana/Model/Preds.lean`, `Lantana/Model/ForestPreds.lean` | |
| OInv | `Lantana/Model/Inv.lean` | over the package's `invP` |
| MUpd, Rounds | `Lantana/Model/Update.lean` (`mupdBase`, the least fixed point), `Lantana/Model/Rounds.lean` | laws of the base update renamed `mupdBase_*` |
| none | `Lantana/Model/Fits.lean` | the model fits at a rank (D4) |

**The program logic** (`b2ac82449a:Lantana/ProgramLogic`).

| Before | Now | Note |
|---|---|---|
| Language, Configuration, Fairness | `Lantana/ProgramLogic/`, the same file names | stuckness removed (decision 11) |
| WeakestPreStep, WeakestPre, WeakestPreRules | `Lantana/ProgramLogic/WeakestPre/Core.lean`, `Step.lean`, `WeakestPre.lean` | the judgment `glwp`, `plwp` (decision 9); no class of judgments, no notation at this layer |
| CallSpec | `Lantana/ProgramLogic/WeakestPre/CallSpec.lean` (`LCallSpec`), `Lantana/ProgramLogic/WeakestPre/Program.lean` (`LProgramG`, `LConf`) | |
| Call, Closing | `Lantana/ProgramLogic/WeakestPre/Call.lean`, `Lantana/ProgramLogic/WeakestPre/Simulation.lean`; linking in `Lantana/Extensions/ProgramLogic/WeakestPre/Link.lean` | |
| Coind | `Lantana/ProofMode/Cofix.lean`, the tactic `lwp_cofix` | after the package's `wp_cofix` |
| Lifting, EctxLifting, PureSteps, OwnedActions | `Lantana/ProgramLogic/WeakestPre/`, the same file names; the pure part of owned actions in `Lantana/ProgramLogic/OwnedActions.lean` | the stuck rules are gone |
| ModelUpdate | `Lantana/ProgramLogic/ModelUpdate/Defs.lean`, `Laws.lean`, `Fits.lean` | |
| OblForest, OblForestRules, OblPredicates, OblWitness | `Lantana/ProgramLogic/Obligations/Defs.lean`, `Forest.lean`, `ForestRules.lean`, `Predicates.lean`, `Witness.lean` | |
| HistoryInterp, TemporalRegistry, TemporalClass | `Lantana/ProgramLogic/History.lean`, `Registry.lean`, `Temporal.lean`; the cells in `Lantana/ProgramLogic/TraceCells.lean` | the temporal interpretation is a definition (decision 16) |
| Knowledge/Claims | `Lantana/ProgramLogic/Knowledge/Claims.lean`, `AtRank.lean`, `Positions.lean` (`LClaims`) | after the package's claims, with the thread |
| Combined/Formula | `Lantana/ProgramLogic/Formula/WeakestPre.lean`, `Calls.lean`, `CallsAlone.lean` | the live calls as an ask of the formula layer |
| Knowledge/Along, Combined/Claims, Combined/WorldClaims | none | the floor and the claims at a world are gone (D4); claims at a rank are `Lantana/ProgramLogic/Knowledge/AtRank.lean` |
| Notation, Ranks | none | the old notation and the forms at a world; the notation is the signature's (§4.4) |
| none | `Lantana/ProgramLogic/WeakestPre/Fits.lean`, `Lantana/ProgramLogic/ModelUpdate/Fits.lean`, `Lantana/ProgramLogic/RecordFits.lean` | the judgment, the model update and the records fit at the rank of the bound (D4) |
| none | `Lantana/ProgramLogic/Formula/Temporal.lean`, `TemporalRules.lean`, `ModelUpdate.lean`, `Standard.lean`, `Adequacy.lean` | temporal forms over codes at a level, the standard core, adequacy at a level |

**The trace layer** (`b2ac82449a:Lantana/Trace`). It is now in `Lantana/ProgramLogic/`, on the
critical path, because the judgment's step holds the temporal interpretation; what is off the
path is in `Lantana/ProofMode/` and `Lantana/Extensions/`.

| Before | Now | Note |
|---|---|---|
| Guarantee, GuaranteeRules | `Lantana/ProgramLogic/Record.lean`, `Lantana/ProgramLogic/GuaranteeRules.lean` | |
| GuaranteeInfer | `Lantana/ProofMode/Guarantee.lean` | the inference of guarantees (`docs/adequacy.md`, §3.1) |
| GuaranteeRec | `Lantana/Extensions/GuaranteeRec.lean` | |
| TemporalFormula, TemporalFormulaRules, TemporalFormulaRun | `Lantana/ProgramLogic/Temporal.lean`, `TemporalRules.lean`, `TemporalRulesSet.lean`, `TemporalRun.lean` | the rules over labels |
| Ranks/TemporalFormula, Ranks/TemporalFormulaRules, Ranks/TemporalFormulaRun | `Lantana/ProgramLogic/Formula/Temporal.lean`, `Lantana/ProgramLogic/Formula/TemporalRules.lean` | the forms over codes, at a level (decision 18) |
| StateAtom | `Lantana/ProgramLogic/StateAtom.lean` | |
| Cameras | `Lantana/ProgramLogic/TraceCells.lean` | the history and the registry as cells with no name |
| Adequacy: RunStep, Safety, Step, Temporal | `Lantana/ProgramLogic/Adequacy/`, the same file names | three theorems from one premise (decision 20) |
| Adequacy/Alloc | none | adequacy starts from the initial element of the base, with no names to allocate |
| Knowledge | none | the equation of a record with a known strategy has no successor (§4.2) |
| CrashRegistry, Ranks/CrashRegistry | `Lantana/Extensions/CrashRegistry/` | over codes; each rule and its ranked form are one rule (decision 46) |
| Ranks/GuaranteeSaved | `Lantana/Extensions/GuaranteeSaved.lean` | |
| Ranks: AtWorld, Adequacy, Guarantee, GuaranteeRules, GuaranteeInfer, GuaranteeRec | none | forms at a world; with levels an index of their own, the rule at one level is the statement |

**Off the critical path.** `Lantana/ProofMode/` is new: the binders of `code(…)` over data
(`CodeBinders.lean`), `lwp_cofix` (`Cofix.lean`), the inference of guarantees
(`Guarantee.lean`), the shared part of the printers (`Printing.lean`), the accessors of the
temporal forms (`Temporal.lean`). `Lantana/Extensions/` holds what the critical path does not
use: the crash registry, records of guarantees, saved guarantees, linking.

**HeapLang** (`b2ac82449a:Lantana/HeapLang`).

| Before | Now | Note |
|---|---|---|
| Syntax, Semantics, Notation, Instances, Fairness, TemporalLaws | `Lantana/HeapLang/`, the same file names | re-based on Iris-Lean's names (`Exp.unop`, `Exp.binop`, `loc_add_*`) |
| PrimitiveLaws | `Lantana/HeapLang/State.lean` (state interpretation, thread token, the bill of a step), `Lantana/HeapLang/PrimitiveLaws.lean` (the laws) | |
| Adequacy, Ranks | the end of `Lantana/HeapLang/State.lean`; instances beside the definitions | |
| ProofMode | `Lantana/HeapLang/TacticLemmas.lean`, `Tactics.lean`, `TacticLemmasHeap.lean`, `TacticsHeap.lean` | the package's tactic file is the model; the tactics are `lwp_*` |
| none | `Lantana/HeapLang/Sig/` | the signature, its words, invariants, claims, rules, triple, notation, printing, temporal forms and adequacy |

**HeapLang's case studies** (`b2ac82449a:Lantana/HeapLang/Examples`, 46 `.lean` files). The
libraries are in `Lantana/HeapLang/Lib/`, their clients and the closed theorems in
`Lantana/HeapLang/Examples/`.

| Before | Now | Note |
|---|---|---|
| Flag, FlagStable, FlagSpec, ExtendedInt, Task, Handoff, TicketLock, TicketLock2, TicketLockMono, Queue, TaskQueue | `Lantana/HeapLang/Lib/`, the same names | the queue's definitions file is `Lantana/HeapLang/Lib/Queue/Invariant.lean`; the two locks' shared definitions are `Lantana/HeapLang/Lib/TicketLock/Common.lean` |
| FlagFork, FlagClient, FlagStableClient, Coin, CertDischarge, Nondet, HandoffClient, HandoffFlagStableClient, TaskQueueClient, TaskQueueFlagStableClient, TicketLock2Client | `Lantana/HeapLang/Examples/`, the same names | |
| TicketLock2IfaceContended | `Lantana/HeapLang/Examples/TicketLock2Contended.lean` | renamed: it is a direct client of the lock's specifications |
| TaskClaims | `Lantana/HeapLang/Lib/Task.lean` | the stored task by claims |
| QueueClaims, QueueClaimsClient | `Lantana/HeapLang/Lib/TaskQueue.lean`, `Lantana/HeapLang/Examples/TaskQueueClient.lean` | the task queue keeps the route by claims (D8) |
| QueueClient, QueueEnvelope, QueueProviders | none | the route by the provider's captures; two providers on one queue are a test (`providers_spec`) |
| TicketLock2Iface, TicketLock2IfaceClient | none | the route by a call specification; a library closed as a call specification is a test (`flagSpec_close`) |
| Lib, Cameras, World | none | the one world of cameras; a closed example takes a closing signature (`heapSig` with its resources) |
| NonstrictMove | `LantanaTest/Limits/ProgramLogic/NonstrictMove.lean` | a limit, as a test |
| Paradox | none | no theorem assumed its rule |
| `b2ac82449a:Lantana/Examples/Foundations`: Callback, CallbackFlat, CallbackTower, FormulaCallback | `Lantana/HeapLang/Examples/Callback.lean` | one statement, three times before |
| `b2ac82449a:Lantana/Examples/Foundations`: Claims, ClaimsFlat, ClaimsTower, Storage | `LantanaTest/ProgramLogic/Knowledge/Claims.lean`; none for the rest | the flat and tower copies and the storage example are gone with the two models |

**The toy machine** (`b2ac82449a:Lantana/ToyMach`). Every file keeps its path, restated at the
general layer, except `b2ac82449a:Lantana/ToyMach/Ranks.lean` (none: the ranks of the toy's
formulas were the tower's).
`Lantana/ToyMach/Sig.lean` is new: the toy's signature, its words and `toySig`. The closed
signature of the system is `systemSig`.

**The small languages** (`b2ac82449a:Lantana/Examples`: Events, CrashWorker, CrashGroup) keep
their paths and stay at the general layer, each closed at the standard core's level with no
signature structure.

**The budget** (`b2ac82449a:Lantana/Budget`).

| Before | Now | Note |
|---|---|---|
| Core: Cost, Depth, Fund, Gas, Layer, Measure | `Lantana/Budget/Core/`, the same file names | |
| Core.lean, Core/Ranks.lean | none | the rank instances are beside their definitions |
| HeapLang/ProofMode.lean | `Lantana/Budget/HeapLang/Tactics.lean` | the gas tactics |
| HeapLang/Examples (30 `.lean` files) | `Lantana/Budget/HeapLang/Lib/`, `Lantana/Budget/HeapLang/Examples/` | the twins follow their originals' places |
| the twins of TaskClaims, TicketLock2Iface, TicketLock2IfaceClient | none | their originals have no successor; TicketLock2IfaceContended's twin is `TicketLock2Contended`'s |
| none | `Lantana/Budget/HeapLang/Claims.lean` | a claim paid by a unit |
| ToyMach | `Lantana/Budget/ToyMach/`, the same file names | |

**Tests and scripts.** The tests mirror the library (`LantanaTest/Model`, `ProgramLogic`,
`HeapLang`, `Examples`, `ToyMach`, `Budget`, `Limits`, …). `scripts/check-all.sh` is one script
for every check; `scripts/check-statements.sh` with `scripts/statements/` and
`scripts/Statements.lean` (the statement base) are new; the scripts that checked the split by
foundation and the old surface, and the package's conversion scripts, are gone (D2).

### 2.2 Notions of the old tree with no successor

Gathered from what the old documents described and the new tree does not have.

| Before | Why there is none |
|---|---|
| the abstract proposition type `PROP`, the classes `LogicG`, `DecGS`, `SoundG`, `InvGS`, every `X_gen` class and its form at a world, `WorldSig`, `IProp GF` | D2: the package's propositions at a fixed shape |
| the flat world, the tower of worlds, the split by foundation (`Ranks/`, `Knowledge/`, `Combined/`), `b2ac82449a:scripts/check-foundations.py`, `b2ac82449a:scripts/check-surface.py` | D2 |
| the floor (`floor`, `floor_intro`, `floorInterp`, `FloorsAt`, `validAt`, `knownAt`), `isKnownTask` at a rank, `WorldClaims` | D4: the judgment fits at the rank of its bound |
| stuckness: `MaybeReducible`, `PureSafe`, `lwp_lift_stuck`, `lwp_lift_pure_stuck`, the `?{{ }}` forms | decision 11 |
| the classes `LantanaGS_gen`, `TemporalInterp_gen`, `TemporalInterpDec`, `TemporalRegister_gen`, `HeapGS_gen`, `ModelGS_gen`, `CrashRegistryG_gen` | the parameters of a program are one class `LProgramG`; the temporal interpretation is a definition; the cells have no names |
| the ghost-state classes of each library (`…G`, `…GS`, `…GpreS`) | the memberships `…In` of a cell in the base (decision 3) |
| the rank of a stored task (`rt`) and the rank instances of handles | D4: a stored program is a claim, and a handle has a code, not a rank |
| the ghost names of the fixed cells and their allocation: `ModelNames`, `TemporalNames`, `ofNames`, `adequacy_alloc_names`, `temporalG`, `boundG`, `bankG`, `ElemG` | decision 6 |
| the general adequacy premise `AdequacyPremise` with `ofDec`, `ofEarlySI`, `mono`, `run`; the forms `_si_late`, `_dec_late`, `AdequacyPremiseAt` | one premise, inlined (decision 20); the basic update chooses the decoder and the masked update gives the state interpretation |
| the tower's levels and short forms (`Level`, `alwaysIGuar`, `guar`, `guar_canon`, `P ⊨ₜ G`); "the level is the rank of the content" | decision 15 |
| `lwp_coind`, `lwp_coind_plain`, `lwp_cofix_indexed`, the tactic `lwp_coind` | `lwp_cofix` |
| `Implemented`, `ImplementedBy`, `Sub`, `lwp.client`, `lwp_close_guarded` | closing is `plwp_close` and its forms |
| the Texan triples `l⟦J⟧⟨r, g⟩{{{ P }}}`, `lWP[J]`, `lWP⟨rh, gh⟩` | the notation is the signature's (§4.4) |
| `genHeap`, the heap's meta tokens, `stepPre_wit` by hand | the package's heap; a heap tactic observes a witness itself (`lwp_load $$ W with pat`, `docs/interface.md` §8) |
| the tactics `lwp_step`, `lwp_expr_eval`, `lwp_value'` | `lwp_pure`, `lwp_expr_simp`, `lwp_value` |
| `Spec_gen`, the field `labels`, `Stored`, ranked groups of the crash registry, a promise's right formula | decision 46 |
| the toy's closed world `ToyGF`, `toyGS_alloc`, `toy_adequacy_at`, `toyStartAt` | decision 49 |
| in the budget: the twin's own task model (`floors`, `taskAt`, `TaskClaims`, `putSpec`, `taskQ`), the queue's invariant paid by steps, measure `1` stored in a ticket | the twins reuse their originals' definitions (decision 51) |

### 2.3 The closed statements

Before the port, 112 end-to-end statements were dumped as the reference. The statement base of
the new tree has 91. Compared by name and by the text of the statement (not of the definitions
it reaches), the 112 fall as follows.

| Before | Count | Now | How they compare |
|---|--:|---|---|
| the statements whose name is unchanged | 78 | the same names | 46 identical; 30 identical up to the namespace of two library values (`Flag.v1`, `FlagStable.flagStaysTr`, which lived in the namespace of the examples); 2 restated on purpose, `toy_adequacy` and `toy_adequacy_of_strongFair` (decision 49) |
| `Foundations.CallbackFlat.*`, `Foundations.CallbackTower.*`, `Foundations.FormulaCallback.*` | 9 | `Callback.safety`, `Callback.liveness`, `Callback.liveness_safety` | the old nine are one statement three times; the new three are it, up to renames |
| `NonstrictMove.unsound`, `NonstrictMove.absurd` | 2 | `LantanaTest.Limits.NonstrictMove.unsound`, `LantanaTest.Limits.NonstrictMove.absurd` | the same conclusions; the rule is `OblMoveNonstrict`, a proposition about a signature |
| `QueueClaimsClient.*`, `QueueProviders.*` | 6 | `TaskQueueClient.adequacy`, `TaskQueueClient.safety_adequacy`, `TaskQueueClient.liveness_safety` | the same statements up to the theorems' names and the namespace of `Flag.v1` |
| `QueueClient.*` | 3 | the three of `TaskQueueClient` | the same conclusions; the old ones also assumed the two premises of the dropped route |
| `TicketLock2IfaceClient.*` and their twins | 6 | `TicketLock2Client.*` and their twins | the same statements |
| `TicketLock2IfaceContended.*` and their twins | 6 | `TicketLock2Contended.*` and their twins | the file is renamed |
| `toy_adequacy_at`, `toy_adequacy_of_strongFair_at` | 2 | none | decision 49 |

The 91 of the base are the 78, the three of `Callback`, the six of `TicketLock2Contended`, and
four with no reference: `Nondet.adequacy`, `Nondet.safety_adequacy` and their twins (the plan
added a closed theorem to `Nondet`). The port made the comparison at each step with the dumps,
which also list the constants each statement reaches; for this account the statement texts of
the reference were compared with `scripts/statements/` again, with the counts above.

## 3. Decisions taken in the owner's place

### 3.1 The plan

The plan's ten decisions were approved as written. The table says how the tree carries each,
and where it departs from the letter of the plan; the departures are decisions of the port
and are unconfirmed.

| | The plan | In the tree | Departure |
|---|---|---|---|
| D1 | the package is taken verbatim and never patched | `no-step-index/` has not changed since the merge `eb10e816` (`git diff eb10e816 HEAD -- no-step-index` is empty) | none; what Lantana would change is in §6 |
| D2 | the abstract interface, its general and world forms, the flat model and the split by foundation go; ranks are ordinals; masks are `NSet Name`; the ghost libraries and the heap are the package's | as planned, with the old checks of the split deleted | the ghost libraries and the heap are Lantana's twins of the package's (decision 2) |
| D3 | the judgment is Lantana's own `gpaco`, its files and rule names one to one with the package's; the abstract-step proposal is revisited at the end, both texts side by side | as planned (decision 9) | the revisit has not been done (§5) |
| D4 | every judgment of a signature is under one bound and fits at its rank; a stored program is a claim; the floor leaves | `fits_plwp`, with no definition changed; no floor | none |
| D5 | one signature per language, the toy's from the same plain definitions, no class in between | `Lantana.HeapLang.Sig`, `Lantana.ToyMach.Sig` | the two structures repeat each other's words, about 150 lines (decision 48, §5) |
| D6 | temporal formulas, obligation invariants and guarantees take codes for their contents; handles have codes | as planned | none |
| D7 | HeapLang stays Lantana's fork; it takes the package's heap, notation and tactics under `lwp_*` names | as planned | none |
| D8 | one general specification per library, a triple over codes at every knowledge; an interface is a class at a signature; the task queue keeps the route by claims; the other two routes become tests of the general layer | one specification per operation; the task queue by claims | the one interface, `FlagSpec`, is a structure (decision 38); the two routes are tests above the signature, not of the general layer (decision 45) |
| D9 | `Lantana/Budget/` stays one tree; the lakefile does not change | `lakefile.toml`, `lean-toolchain`, `lake-manifest.json` do not differ between `port-before-sig` and the tree | none |
| D10 | no compatibility aliases; the final report carries the old-to-new map | no alias, no deprecated name | §2 is the map by file and notion; the tables declaration by declaration stayed in the port's working notes, outside the tree |

### 3.2 How the decisions below are written

Each decision gives its question and what was decided, then why, what the other choice would
have cost, and where the decision shows. None of them has been confirmed, except decision 34,
the pattern of a library, which was approved for now.

### 3.3 The base and the model

**1. At which universes does Lantana take the package's propositions?** At its own:
`iProp B GF := NoStepIndex.IProp Ordinal.{2} B GF`, with the base `B : Type 2` and ranks
`Ordinal.{2}`; layers are `Ordinal.{0}`, measures `Ordinal.{1}`. Why: Lantana's resources hold
measures and maps onto measures, so the base is `Type 2`; ranks one universe above it are the
package's own shape shifted up, and then every law and tactic of the package's model and proof
mode applies as it is (an experiment checked this before the port began). Otherwise: ranks at
`Ordinal.{0}` over a `Type 2` base blocked the package's binders of codes over data. Where:
`Lantana/IProp.lean`; binders of codes over data of `Type 1` or `Type 2` write their universe
(`Lantana/ProofMode/CodeBinders.lean`).

**2. Whose are the ghost libraries and the heap?** Lantana's twins of the package's, at
Lantana's universes, beside libraries of Lantana's own: `Lantana/Lib/` (the ghost variable, the
ghost map, the monotone counter, the token, the heap; the monotone list, the monotone integer,
the lock levels). Why: the package's libraries fix `B : Type`, and D1 forbids changing them.
This departs from D2. Otherwise: a package general in the universe (§6, item 1) would delete
the twins; until then they follow the package by hand.

**3. How does a library reach its cell in a product base?** By a membership whose base is at a
universe variable (`GhostMapIn`, `HeapIn`, `ModelIn`). Why: it is the only form whose instances at a
product reach a smaller factor. Where: `Lantana/Lib/GhostMap.lean`, `Lantana/Lib/Heap/Heap.lean`,
`Lantana/Model/Ghost/Cells.lean`. A related limit: a product of eight factors written as an `abbrev`
exceeds the size of instance search, so the tests of the base state their proof-mode examples over a
generic base.

**4. Which fancy-update names does Lantana see?** The package's: fourteen laws `fupd_*` that
Iris-Lean also declares are exported into `Lantana` (`Lantana/IProp.lean`), and a test pins
the export. Why: `iapply` and `imod` were ambiguous between the two. Otherwise: every use
qualified by hand.

**5. Where do the laws go that the package lacks?** In `Lantana/Upstream/`, one file per
topic, declared in the package's namespace, each one a proposal of §6. Why: D1; and in the
package's namespace they are found where a user looks for them. Otherwise: they would be
scattered beside their first users, and the move to the package would rename them. The cost:
until the package takes them, there are two homes for its laws.

**6. Do the fixed cells of the model have ghost names?** No. The thirteen cells that exist once
per program (the model, the forest, the witnesses, the history, the registry, …) are unnamed
components of the base, reached by membership. Adequacy starts from the initial element of the
base. Why: a name for a cell that exists once only had to be allocated and passed around.
Otherwise: classes holding the names and an allocation lemma at adequacy, as before. Where:
`Lantana/Model/Ghost/Cells.lean`, `Lantana/ProgramLogic/TraceCells.lean`; the model's algebra
is a definition over five groups, each with its own algebra instance, because a flat product of
its fourteen factors has no instance at the default size.

**7. How are obligation invariants stated?** Over the package's `invP`, at a namespace
`N : NSet Name`; the closing update ends in `emp`, as the package's; the rank of an
invariant's variant is the maximum of its two bodies' ranks. Why: one rank for both bodies
fails when they differ. Where: `Lantana/Model/Inv.lean`.

**8. How do the model's own rules read?** The base model update keeps Lantana's laws, renamed
`mupdBase_*`; the lemmas that own an empty count are entailments with no update; the rules
that open or allocate an obligation's invariant are at the decoder `dec D`, every other forest
rule at any decoder. Why: owning a unit needs no update; the invariant rules need the
decoder's equation. Where: `Lantana/Model/Update.lean`, `Lantana/Model/Ghost/OFair.lean`,
`Lantana/ProgramLogic/Obligations/ForestRules.lean`.

### 3.4 The judgment and claims

**9. What are the judgment, its laws and its tactics called?** The judgment is `glwp` (and
`plwp := glwp … ⊥`), its laws `glwp_*` and `plwp_*`, its tactics `lwp_*`, its adequacy
theorems `plwp_adequacy_*`, as the package's `gwp`, `pwp`, `wp_*`. Why: a tactic and a law
of one name clashed. Where: `Lantana/ProgramLogic/WeakestPre/`.

**10. Do languages keep declared evaluation contexts?** Yes, `K : Ectx`. Why: a context given
as a function cannot be followed by a thread token across a nondeterministic step. Where:
`Lantana/ProgramLogic/Language.lean`.

**11. Does the judgment keep a stuck form?** No. The stuck variant, its rules and its premises
leave; the rule that bound a filled context leaves too, since `glwp_bind` applies at every
context. Safety is a theorem of adequacy (`Sig.plwp_adequacy_temporal_safety`). Why: the
package has none; safety follows from the judgment, so a second family of judgments buys
nothing. Where: `Lantana/ProgramLogic/WeakestPre/`.

**12. Does every step pay?** Yes: the package's rule for a pure step that pays nothing has no
twin. Why: every step of Lantana's judgment pays from the thread's bill, pure steps included.
Where: `Lantana/ProgramLogic/WeakestPre/PureSteps.lean`.

**13. Where do claims stand?** After the package's claims, with the thread in the pre- and
postconditions; their consequence rules are at the model update, which is more general than
the package's fancy update. Where: `Lantana/ProgramLogic/Knowledge/Claims.lean`.

**14. How is the rank of a program's parameters given?** Explicitly, as a hypothesis of the fit
theorems, and `Sig.lProgramRank` is a theorem, not an instance. Why: the class's rank is an
output, so an instance could not be found at a larger rank. Where:
`Lantana/ProgramLogic/WeakestPre/Fits.lean`, `Lantana/HeapLang/Sig/Basic.lean`.

### 3.5 The trace layer and adequacy

**15. What is the level of a temporal formula?** An index of its own, an ordinal
`Ordinal.{0}`, not the rank of the content. Why: with contents as codes, every handle has the
rank above the signature's at any nesting, while the guarantee of a formula needs the levels of
what it contains strictly below its own, and soundness needs them well-founded; ordinals let a
content over formulas of unboundedly many levels still have a level. Where:
`Lantana/ProgramLogic/Registry.lean`, `Lantana/ProgramLogic/Temporal.lean`.

**16. Is the temporal interpretation a class?** No, a definition: the history's interpretation
with the registry's state. Why: the old classes each had one instance, and as a definition the
registry, the records, the guarantees and the tokens are stated before the judgment's step that
uses them. Where: `Lantana/ProgramLogic/History.lean`, `Lantana/ProgramLogic/Registry.lean`.

**17. How do the temporal tokens read their content?** Each until token takes one label; the
until's left formula takes a second label `c₁`; the rules hold at any decoder, and the rules
that discharge take a guarantee. Where: `Lantana/ProgramLogic/Temporal.lean`,
`Lantana/ProgramLogic/TemporalRules.lean`.

**18. Where are the temporal forms over codes stated?** At a level `L` and a knowledge
`G : L.Know`, not at a signature. Why: the two signatures abbreviate them, and the crash
registry and the small crash languages use them with no signature. Where:
`Lantana/ProgramLogic/Formula/Temporal.lean`.

**19. Is there an always and an until read with any guarantee?** Yes, `Level.alwaysIAs` and
`Level.untilIAs`; the canonical `alwaysI` and `untilI` are their instances. Why: the ticket
lock and the crash registry store a formula whose guarantee is not the canonical one.
Otherwise: a separate token for each reading. The rules of the canonical forms are not
derived from the general forms, and the general until has no word or notation at a signature
(§5). Where: `Lantana/ProgramLogic/Formula/Temporal.lean`.

**20. How is adequacy stated?** From one premise, inlined in each theorem; the judgments run
against no call (`∅`), as the package's; safety holds under any bound. The level's theorem
`Theory.plwp_adequacy_temporal` is the one the languages apply, and HeapLang's four
`Sig.plwp_adequacy_*` are one term each from it. Why: the old general premise with its
conversions served the choices of decoder and state interpretation made late, which the basic
update and the model update now make. Where: `Lantana/ProgramLogic/Adequacy/`,
`Lantana/ProgramLogic/Formula/Adequacy.lean`, `Lantana/HeapLang/Sig/Adequacy.lean`.

**21. Are saved guarantees kept?** Yes, as an extension off the critical path. They cannot save
a proposition that holds the level's own handles: that needs a node for saved propositions
(§6). Where: `Lantana/Extensions/GuaranteeSaved.lean`.

### 3.6 The signature

**22. Where does the thread token go?** Into the triple and the claim, at every context: a
specification names neither `threadExpr i C e` nor `C`, and a stored function's claim is the
family over the context, itself a code (`S.knownTriple`, `S.knownTripleCode`). Why: the token is
bookkeeping that every old proof threaded by hand; with it absorbed, no proof rewrites a token.
Otherwise: each specification and each client carries the token and its context, as in §1.2.
Where: `Lantana/HeapLang/Sig/Triple.lean`, `Lantana/HeapLang/Sig/Claims.lean`.

**23. Is there a claim of a bare call?** No. A claim is for every thread and captures one
proposition, so without a precondition it cannot pay the first step; the first step is paid
from the precondition. The level's code of a call claim and its seventeen rules were deleted.
Where: `Lantana/ProgramLogic/Formula/Calls.lean`.

**24. At which universes does a closed example add its resources?** At three: `heapSig` takes
one algebra of resources at each of `Type`, `Type 1` and `Type 2` and lifts them through
`Standard.ResOf`, so the signature's field is `ExtRes : Type 2` and no user writes a lift. Why:
the old resources include `Type 1` data (the ticket lock's map onto layers and measures, the
lock levels). Where: `Lantana/HeapLang/Sig/Standard.lean`.

**25. At which knowledge is a closed theorem stated?** At the signature's own, `S.known`, not
at every knowledge the theory generates. Why: at the knowledge where every claim holds, every
expression that is not a value has a judgment with postcondition `False`
(`lwpAt_true_stuck`, a test). Where: `Lantana/HeapLang/Sig/Adequacy.lean`.

**26. At which signature are libraries stated?** At a variable signature `{S : Sig}` with the
memberships each declaration needs; a closing signature is an abbreviation, used by the closed
theorem only, which names it (`(S := …)`). Why: a library's instances are not found at a closed
signature, because the abbreviation unfolds before instance search. The cost: a proof written
at a closed signature meets this with no hint (§5). Where: every library; `docs/usage.md`.

**27. In which namespaces do the signatures live?** HeapLang's in `Lantana.HeapLang.Sig`, the
toy's in `Lantana.ToyMach.Sig`, the builders that do not depend on the language in
`Lantana.Standard`; the five builders the package names with `std` keep the prefix
(`Standard.stdNodes`, …); `Lantana/HeapLang/Sig/Standard.lean` keeps its name. Why: the
naming lint found a namespace that mirrored an enclosing one, and the toy's file had to open
HeapLang's namespace to reach the builders. Otherwise: an exception in the lint. Where:
`9d80a304`.

### 3.7 Guarantee inference

The guarantee of a proposition is the trace property it keeps; `docs/adequacy.md` §3.1 says
how it is inferred.

**28. What does an instance read in a code?** What the code means at every knowledge, through
the rules of validity, and not only its canonical property; a stored code still gives the
level's canonical guarantee. Levels compare by the package's `RankLe` at `Ordinal.{0}`. The
guarantee token of an until and the persistent until have no instance. Why: the flag's
guarantee is not inferred otherwise. Where: `Lantana/ProofMode/Guarantee.lean`.

**29. How is a content read only once?** By the class `IsConst`, which has one instance and serves
to match; a part that has no instance is read as the true property named after it (`TrProp.unread`).
Why: the check timed out on an existential over an obligation named inside a code, and parts with
large answers were read as true without a word. `IsConst` has one instance; the port judged it not
the kind of class the owner's rule excludes (an abstraction with one implementation) but a device of
instance search, as Iris-Lean's `IsCons`. A library states the true property for its client's
resource, not the level's canonical one, so that its own property stays closed and a client of two
libraries does not weaken either. Where: `Lantana/ProofMode/Guarantee.lean`.

**30. How does a user check a stated guarantee?** With the tactic `guar_check`, which reports
which part failed; every check in tactic mode uses it, those in term mode stay. A heap
cell's property is the abbreviation `PointsToSat`. Where: `Lantana/ProofMode/Guarantee.lean`,
`Lantana/HeapLang/Semantics.lean`.

### 3.8 Tactics

**31. How do HeapLang's tactics take facts and patterns?** Only `lwp_pures [h₁, …]` takes
facts; every closed comparison is decided by `simp +contextual`; the choice step
(`lwp_choose law $$ … with %n pat`) takes a pattern after `%n` exactly when the law gives
something beside the token and the bill, and drops its witness credits. The goal parser and `lwp_cofix` find their arguments by unification with the law's
statement, not by building terms. Why: building terms at the judgment's arity did not
elaborate in time. Where: `Lantana/HeapLang/Tactics.lean`, `Lantana/ProofMode/Cofix.lean`.

**32. How do the gas tactics find a fund?** Through the class `Budget.IsFund`, with an instance
per form of a fund; its bill and measure are unchecked inputs (`uncheckedInParam`), found from
the proposition. Why: one generic instance slowed frame synthesis by 40% on the ticket lock's
acquire; with the bill a checked input, a law at the fuel of one obligation needed its bill
written. The cost: the instances carry
`set_option synthInstance.checkSynthOrder false in`, Iris-Lean's convention for such proof-mode
instances; it relaxes a check of instance declarations, not of proofs. Where:
`Lantana/Budget/Core/Fund.lean`, `Lantana/Budget/Core/Gas.lean`.

**33. What does a signature print?** Only what its notation reads back: the printer checks
that a term is one the notation parses, and prints the rest raw; binders print their types.
Why: the package's printer printed some goals in a form that does not read back. The cost: a
goal outside the notation, such as the judgment after an invariant is opened, prints raw
(§5). Where: `Lantana/HeapLang/Sig/Printing.lean`, `Lantana/ProofMode/Printing.lean`.

### 3.9 Libraries

**34. What is the pattern of a library?** Approved for now. A library states one triple per
operation at a variable signature, at every knowledge `{G : S.Know}`; what it stores is a code
with its meaning (`Code.Means`); its handles are definitions with instances for persistence,
for nesting in a code (`HasCode`) and for their guarantee (`GuarOfAt`); its own ghost state is
asked by membership; a closed theorem is one application of adequacy. `docs/usage.md` is the
pattern as the tree has it.

**35. How does a client store a library's function bare?** By the claim of the function, which
the library proves from one specification of the function's body. Why: the triple of an
application does not give the claim of the function (the claim's rule asks for the judgment of
the reduct), so without it each client proved the body again. Now the flag's store has one
specification, `set_body_spec`, and `set_spec` and `set_known` follow from it (`80e843e3`).

**36. How do the specifications take fuel, parents and children?** Fuel at layer 0 in every
specification; a caller lowers the layer of its own fuel by one law. Operations that release
or delete an obligation take `Par.kids p K` for any parent `p`, with the bill `D` apart;
`acquire_spec` takes children and bill as one set, as before. Why: one layer for every
specification costs a caller one line, and a general parent covers the thread. Otherwise: a
second specification at the thread, as the old flag had.

**37. How are the flag and its clients written?** The two flags' allocations are proved twice,
12 lines each, rather than once from the allocation law (§5); the stable flag's content names
its token; the value a set flag returns, `Flag.v1`, is the library's; the main thread's
specification is a triple at every context.

**38. Is a library's interface a class?** No: `FlagSpec` is a structure passed explicitly, with
a `level` field. This departs from D8. Why: the two flags live at one signature and differ only
by the trace properties that index the structure, so instance search would not choose between
them; a client names its flag anyway (`F.set_spec`), and a closed theorem picks one
(`Flag.spec`, `FlagStable.spec`).

**39. How are the two ticket locks written?** The invariant's pure facts in one conjunct, equivalent
to the old three; the spin loop's specification without the unlock obligation; the finally's content
named; allocation and release in the first lock's shape. The two locks' common definitions are in
`Lantana/HeapLang/Lib/TicketLock/Common.lean`, but the second lock keeps its own allocation,
acquire, release and names, identical in text to the first's. Why: merging them would change the
constants of the second lock's statements. The contended client is a direct client of the lock's
specifications.

**40. What is a stored task?** A proposition at a knowledge paired with its code
(`isTask G` with `taskCode`, `knownRuns G` with `knownRunsCode`). The hand-off's `send_spec`
is at a named knowledge, its client's `main_spec` at `S.known`; `FlagSpec.set_known` is the
claim, not the body's triple. Where: `Lantana/HeapLang/Lib/Task.lean`,
`Lantana/HeapLang/Lib/Handoff.lean`.

**41. How is the queue written?** Over a family of codes with their meanings, chosen after
allocation, at every mask that contains the lock's invariant; its contents by recursion into
the codes; the invariant's three changes as lemmas; the measures are the least the proofs need
(`9 + μi` where the old one was `20 + μi`). Where: `Lantana/HeapLang/Lib/Queue.lean`,
`Lantana/HeapLang/Lib/Queue/Invariant.lean`.

**42. How is the task queue written?** Its handle is the queue's at the family of tasks;
`putTask_spec` is at a named knowledge, the other three at every knowledge; the premise
`1 ≤ ℓ` stands outside the triple; the closed theorems of the client are corollaries of one
lemma, because the client is over any flag. The call-specification route and the old claims of
the queue have no successor (decision 45). Where: `Lantana/HeapLang/Lib/TaskQueue.lean`,
`Lantana/HeapLang/Examples/TaskQueueClient.lean`.

**43. How is the callback written?** Its claim takes `Obl.fuels D (cost n)`, since the cost
depends on the argument, and not a stored task; `main_spec` is at `S.known`; the three old
callback examples are one example; the limit's rule holds at every knowledge, as the moves of
obligations do. Where: `Lantana/HeapLang/Examples/Callback.lean`,
`LantanaTest/Limits/ProgramLogic/NonstrictMove.lean`.

**44. How are the small examples written?** `CertDischarge.mainRes` binds its two obligations
under an existential, and `main_pre` states the main thread's resource directly; `Nondet` has
closed theorems, which the plan added; the coin's writer is stated for any flag and any coin.
Where: `Lantana/HeapLang/Examples/`.

**45. What became of the routes D8 named?** The task queue keeps the route by claims. The route
by a call specification is a test that closes the flag as a call specification
(`flagSpec_close`, `LantanaTest/HeapLang/Sig/CallSpec.lean`); the route by the provider's
captures is a test of two providers on one queue, done by claims (`providers_spec`,
`LantanaTest/HeapLang/Lib/TaskQueue.lean`). Both are above the signature, not of the general
layer. The old link of two families of claims has no successor: both tasks are at one
knowledge.

### 3.10 The crash languages and the registry

**46. How is the crash registry written?** At a level of the formula layer, over codes: a
specification gives a code for the link and one for the dead state, with their guarantees at
every knowledge, and no labels; a promise is registered with its readings, and its right
formula is dropped, since nothing used it; each rule and its ranked form are one rule. The
registry's four memberships repeat in each client's `variable` block, with no bundle (§5).
Why: one membership per cell is the package's convention and the pattern's; a bundling class
would have one instance. Where: `Lantana/Extensions/CrashRegistry/`.

**47. How do the small languages close?** At the standard core's level with no signature structure:
a definition of the core, the level and the theory as abbreviations (`Standard.levelOf`,
`Standard.theoryOf`); the ghost variable of the core has no name; an invariant's content is a
proposition with a `HasCode` instance, because `code(…)` cannot express the crash protocol's match.
The closings grew: the log counts 85 lines for Events against 31 and 10 before, 103 for CrashWorker
against 42 and 18. Where: `Lantana/Examples/`.

### 3.11 The toy machine

**48. What is the toy's signature?** `Lantana.ToyMach.Sig`, with HeapLang's fields and words at
the toy's expressions, values and core, and no field for fair choices (the toy's are fixed).
The two structures differ by the language only (§5).

**49. How is the toy's adequacy stated?** For any signature of the toy, at `S.known`, with one
form of the starting resource `toyStart`; the old forms at a rank have no successor;
`toy_adequacy` drops the larger knowledge and its inclusion, since the old form was the
inclusion applied to its first part. Where: `Lantana/ToyMach/System/World.lean`.

**50. How are the toy's contents read?** The laws of the toy's content are stated over what it
means (`[toyContent.Means P]`), so their users apply them with no unfolding; the closed
signature's resources are a definition with one instance per cell (`SystemR`). Where:
`Lantana/ToyMach/System/Invariants.lean`.

### 3.12 The budget

**51. How is a budgeted twin written?** Over its original's definitions, invariants and handles,
with none of its own; depths are global abbreviations, one per function; statements are not
under `∃`; a layer hypothesis stands where the original fixes the layer of its fuel; fuel the
original returns at a chosen measure becomes a unit of a depth the caller chooses
(`Budget.unit`); the twin of a specification structure is a `Prop` structure over the original
(`FlagSpec.Budgeted`); a claim paid by a unit has the unit in its code. Why: the old twins
restated invariants of their own (171 and 161 lines for one lock); reuse keeps one invariant.
The cost: where the original returns any measure, the twin returns a unit (§4). Where:
`Lantana/Budget/HeapLang/`, `docs/budget.md`.

**52. Which layers do the twins use?** The original's where it has them; `Nondet`'s twin keeps
its original's layers; the main threads' layers are constants of each example (`mainLayer`);
the old lock layer of the queue's twin is gone, the lock is at its original's level with
`0 < L`. The claim paid by a unit, `Budget.known_intro_pure_step_triple`, is kept as its own
law rather than derived from the family law. Where: `Lantana/Budget/HeapLang/Claims.lean`.

### 3.13 Checks and layout

**53. What does the statement base hold?** The 91 closed theorems of `Lantana`, not the limit
and not the libraries' end results; it compares statements, not the definitions they reach.
Where: `scripts/check-statements.sh`, `scripts/statements/`.

**54. Which are the main theorems?** 28, listed in `scripts/Axioms.lean` and `README.md`; the
check also compares each budgeted twin that exists with its original. The audit admits four
kinds of option only.

**55. Where are the tests?** Off the critical path, in `LantanaTest/`, mirroring the library;
a test declares in the namespace of its path.

**56. Does anything move between layers?** No. 25 declarations of the model and the program
logic are used only by the extensions; they are members of families the critical path uses.
237 are used by nothing (218 theorems, 19 definitions); they are kept by the owner's
generality criterion and listed in the port's notes for review.

**57. Which letter names a trace property, and which a bill?** `T` and `D`, at every layer.
Before, a trace property was `G`, `G₁`, `G₂` in 272 binders of the trace layer and of the
inference of guarantees, and a set of obligations was `B` in 19 binders; they are `T`, `T₁`,
`T₂`, and `D` for a bill or `K` for the obligations of a queue's element (the parent's children
are then `K'`). Why: the owner's criterion asks one letter per kind of object, `G` is a
knowledge and `B` the base, and the two readings met on the critical path:
`GuarOfAt β d s P G` took a property where an instance of it in a library binds
`G : S.Know`. Only bound variables change: no statement changes and the statement base is the
same. The naming lint's rule for a theorem named in lowerCamelCase never fired, since it
compared a name with a set that held it; it fires, and the one name it found is renamed
(`Model.ModelHistoryWf.of_isPrefix`). The letters that still name two kinds of object are
kept and listed (§5.2, item 17). Where: `c01f06ac`; `docs/naming.md` §2, "Letters".

**58. Which rules of the naming lint apply to the package?** Those the package's own list was
written against. The package's naming check runs the repository's lint
(`scripts/naming/lint.py`) on the package's declarations and compares the findings with its
list (`no-step-index/scripts/naming-lint.sh`). The port changed that lint for Lantana: its
exceptions are findings of Lantana's tree, and the rule for a theorem named in lowerCamelCase
reads the sources of the tree. Both now apply only when Lantana's wrapper asks for them
(`--tree`); without it the lint gives the package the findings of its list, and the package's
check passes. Why: D1 forbids changing the package's list, and between the change of the
lint's exceptions and this repair the package's naming check failed without anyone running it.
Otherwise: a copy of the lint for the package. The names the repaired rule finds in the
package are item 28 of §6. Where: `34e1d61b`.

## 4. What is given up or proves less

Each item says what covers it, or that nothing does.

### 4.1 Closed statements

| Before | What the new tree states | What covers it |
|---|---|---|
| `toy_adequacy_at`, `toy_adequacy_of_strongFair_at` | nothing | `toy_adequacy` and `toy_adequacy_of_strongFair`: the starting resource has one form, since the level's guarantee asks no rank of the resource (decision 49) |
| `toy_adequacy`, `toy_adequacy_of_strongFair` with a larger knowledge `R` and `G ⊆ R` | the same theorems without `R` | the old conclusion is the new one with the inclusion applied to its first part, as `toy_theorem_of_start` does |
| `QueueClient.*`: the client by the provider's captures, under that route's premises | the same three conclusions with no premise, as `TaskQueueClient.*` | `TaskQueueClient`; two providers on one queue are the test `providers_spec` |
| `TicketLock2IfaceClient.*`, its twins | `TicketLock2Client.*`, its twins | the same statements |

Safety is stated along fair runs. The form "no reachable configuration is stuck" is not
stated; it is argued to follow by extending a finite execution to a fair run, and that
argument is not checked (§5).

### 4.2 Specifications and laws

| Before | Now | What covers it |
|---|---|---|
| `lt_spec`, `waitZero_spec` with fuel at any layer | fuel at layer 0 | the caller lowers its fuel's layer by `Obl.fuel_layer_mono_set`, one line |
| `set_thread_spec`, at the thread as the parent | `set_spec` at any parent | `set_spec` at `.thread i`; the allocation at the thread, `init_thread_spec`, stays |
| `worker_spec_call`, `main_spec_call` of the contended client | the client of the lock's specifications | `TicketLock2Contended`; the route by a call specification is the test `flagSpec_close` |
| the task queue's family `X`, `Runs`, the call specifications of the tasks, `taskQ`, `QueueClaims.*`, `isDecrReentrant` | the route by claims | `TaskQueue`; the claims of the reentrant task are indexed by their argument |
| `runs_or`, `linkedClaim`: two families of claims linked | nothing | both tasks are claims at one knowledge |
| `get_implemented` | nothing | the closing laws `plwp_close` and their forms |
| `record_eq_knownStrat`: the records as the package's stratified knowledge | nothing | the records are defined by well-founded recursion on the level; no theorem used the equation |
| `fupd_mask_intro_discard`, `fupd_wand_left`, `fupd_mask_weaken`, `fupd_idem`, `fupd_mask_frame`, `fupd_trans_frame`, `bigSepM_fupd`, `bigSepS_fupd` | not ported | no user, and no kept law needs them |
| `mupd_sep_homomorphism` | not ported | the big-separation laws of the model update |
| the guarantee instances of an until's guarantee token and of the persistent until | none | a user states such a guarantee |
| the setup of the paper's counterexample to a pure step that pays nothing (`Paradox`: the rule as a class, two looping threads, a fair run of them) | nothing | nothing; the old file had no theorem that assumed the rule, so no refutation is lost, and none is written (§5.2, item 14) |
| a promise's right formula in the crash registry | dropped | nothing used it |
| the rank instances pinned by the old tests (`HasRank … (Rank.succ …)`) | the tests check `HasCode` | no rank appears at the signature; the rank of a code is the level's |

### 4.3 The budgeted twins

A twin restates its original with costs; what it proves less, as the log records each:

| Twin | Proves less | Proves more, or the same |
|---|---|---|
| the flag's twins | `init` returns a unit of a depth the caller chooses, never the measure 1 (a smaller fuel, by `Budget.fund_mono`, an update) | the funds at any layer `L` where the original fixes the layer: the same generality |
| `FlagClient`'s twin | needs a flag with budgeted specifications, `FlagSpec.Budgeted F` | |
| the first lock's twin | the unlock obligation's fuel is a unit of a depth, not any measure | |
| the second lock's twin | the returned fuel is a unit of a depth | `acquire` at any `L ≥ ℓ +ₕ ω`, where the original fixes `ℓ +ₕ ℵ` |
| the queue's twin | the containers get a unit of a depth where the original gives any measure | funds at any `L > 0`, any `L` for `init` |
| the toy's twin | the spin wait at the empty set of fuels where the original takes any; the device's pop gives no fuel back | the same as the old twin |
| `Callback` | has no twin | the old tree had none either |

### 4.4 Notation of the old tree

The old tree had forms of the judgment that the signature's notation does not offer: the
stuck forms, the judgment at a given set of hypotheses, the triple at given hypotheses, the
triple at a given specification, and a triple inside `iprop` with no named knowledge. Their
judgments are written with the general layer's terms (`glwp …`), which have no notation; the
question of a notation at the general layer is open (§5).

### 4.5 Saved guarantees

A saved guarantee cannot hold the level's own handles (decision 21). Nothing covers it: it
needs a node for saved propositions in the package (§6).

## 5. Open items

### 5.1 Questions for the owner

The port raised these and left them open.

| | Question | Where it shows |
|---|---|---|
| 1 | Safety is stated along fair runs. Should the form "no reachable configuration is stuck" be stated? It is argued to follow by extending a finite execution to a fair run; the argument is not checked. | `Lantana/ProgramLogic/Adequacy/Safety.lean` |
| 2 | The two signature structures differ by the language only. D5 asked for one signature per language with no class in between; a structure over the language's core would share them. | `Lantana/HeapLang/Sig/Basic.lean`, `Lantana/ToyMach/Sig.lean` |
| 3 | A library's instances, stated at a variable signature, are not found at a closed one: a proof written at a closed signature fails with "not persistent" and no hint. The fix (the words `Sig.iProp`, `level`, `bound` as definitions, or every instance kept out of the index of instance search) is wide. The rule "prove at a variable signature and instantiate" stands meanwhile. | decision 26 |
| 4 | Some judgments have no notation: the judgment against no call after an invariant is opened around an atomic expression, the masked updates `S.fupdAt G E₁ E₂` and `S.mupdAt`, and the old forms of §4.4. Should the general layer have a notation? | `Lantana/HeapLang/Sig/Notation.lean` |
| 5 | The crash registry's four memberships repeat in each client's `variable` block (five blocks in the registry, four in the crash group, three in tests). A bundling class would have one instance. | `Lantana/Extensions/CrashRegistry/` |
| 6 | D3's revisit of the proposal to state the judgment's step abstractly, the two texts side by side, has not been done. It is item 9 of §6. | `Lantana/ProgramLogic/Knowledge/Claims.lean`, `Lantana/ProgramLogic/Formula/Calls.lean` |
| 7 | 237 declarations of the model and the program logic are used by nothing (218 theorems, 19 definitions), and 25 only by the extensions. They are kept by the generality criterion; the list waits for review. | the port's notes |
| 8 | 22 declarations carry `set_option synthInstance.checkSynthOrder false in`, 9 of them the budget's instances (decision 32). There was the same number in the old tree. | `scripts/audit.sh` admits them |
| 9 | 25 `rocq_alias` attributes remain in `Lantana/Lib/`, and some module docstrings are long (62 lines in `Lantana/HeapLang/Sig/Notation.lean`, 42 in `Lantana/HeapLang/TacticsHeap.lean`). | `Lantana/Lib/` |
| 10 | The package's second publication review (theory branch, `2d95a1e6:docs/publication-review-2/README.md`) decides five points that bear on Lantana (a fitting class that leaves the signature, one interface of knowledge, a signature over a language package, saved propositions and stored updates as extensions, the program logic over any ranks) and makes four findings; none was checked against the port. | |

### 5.2 Work not done

| | Item | Where |
|---|---|---|
| 1 | The rules of the canonical until are not derived from those of the general until; the general until has no word or notation at a signature. | `Lantana/ProgramLogic/Formula/TemporalRules.lean` |
| 2 | No law or tactic allocates an array of cells; the package's replacement at a family of claims (`no-step-index/NoStepIndex/Extensions/ProgramLogic/Knowledge/Replacement.lean`) has no twin. | `Lantana/HeapLang/PrimitiveLaws.lean`, `Lantana/ProgramLogic/Knowledge/` |
| 3 | Two routines of `Lantana/ProofMode/Cofix.lean` are copies of Iris-Lean's, to be checked against its current revision. | `Lantana/ProofMode/Cofix.lean` |
| 4 | The language-free part of `lwp_apply` is not split from HeapLang: no tactic of the toy would use it yet. | `Lantana/HeapLang/Tactics.lean` |
| 5 | The two flags' allocations are proved twice (four tactic lines in common) rather than once from the allocation law. | `Lantana/HeapLang/Lib/Flag.lean`, `Lantana/HeapLang/Lib/FlagStable.lean` |
| 6 | The queue has no `enqueue` specification at the thread as the parent: no client needs one. | `Lantana/HeapLang/Lib/Queue.lean` |
| 7 | Whether creating an obligation can return `k ∉ D` was not settled; `acquire_spec` takes children and bill as one set meanwhile. | `Lantana/HeapLang/Lib/TicketLock/Acquire.lean` |
| 8 | Some guarantees are stated, not inferred: the locks' invariants and `guarOfAt_isFairLock` (answers of 139, 140 and 132 against the limit 128), `guarOfAt_isFairLockAlive`, the toy's facts of combined parts, the registry. | `Lantana/HeapLang/Lib/TicketLock/Guarantee.lean`, `Lantana/HeapLang/Lib/TicketLock2/Guarantee.lean`, `Lantana/HeapLang/Lib/TicketLockMono.lean` |
| 9 | Instance search has 103 of 128 of headroom for two bound obligations with a formula in a formula; a check slightly too large ends in a timeout rather than a size error. | `Lantana/ProofMode/Guarantee.lean` |
| 10 | Gas tactics: no tactic draws two gases of one bill; `gas_pures` stops at a call of a definition; after the gas stops, a heap tactic reports that it found no `Obl.fuels D _`; seven uses of `seed_pair` are left. | `Lantana/Budget/HeapLang/Tactics.lean` |
| 11 | `ghostMap_update_big` does not unify at a union of maps of naturals. | `Lantana/Lib/GhostMap.lean` |
| 12 | `Lantana/Budget/Core/` declares in three namespaces. | `Lantana/Budget/Core/` |
| 13 | `scripts/Axioms.lean` compares a twin with its original only when the twin exists, so a missing twin passes; 13 twins exist, and no file says why `Callback` has none (the old tree had none either). | `scripts/Axioms.lean` |
| 14 | The limits the design planned beside the one that exists were not written: the refutation of an unguarded validity, a plain claim that is not known, the criterion of a task, pinned refusals. | `LantanaTest/Limits/` |
| 15 | Four tests prove nothing by their update or their opening and were not revisited: `saved_write`, `pointsTo_inv`, `token_inv`, `cell_swap`. | `LantanaTest/HeapLang/Sig/Invariants.lean`, `LantanaTest/HeapLang/Sig/Basic.lean`, `LantanaTest/ProofMode/CodeBinders.lean` |
| 16 | Ten frictions of writing proofs, recorded by the port, are not confirmed against the tree: `iapply` does not compute `[] ++ l`; `grind` times out; `with %v []`; `Par.kids p (K \ {k₁} \ {k₂})`; `iframe` on a cell's ownership; a handle unfolded through another library's definition; the fuel after `lwp_let; lwp_closure`; the raw goal after `iinv`; `lwp_value` on a pair; `iframe` does not split a code's predicate. | `docs/usage.md` |
| 17 | Some letters still name two kinds of object. `K` is a set of children and an evaluation context (Iris's letter), told apart by the type. `T`, a trace property, is also a set of obligations in 21 binders of the crash-worker example and a theory in 11 binders; `G`, a knowledge, is also a set of obligations in 9 binders; `R` is a set of witnesses beside a resource. | `docs/naming.md` §2; `Lantana/Examples/CrashWorker/`, `Lantana/ProgramLogic/Formula/Calls.lean`, `Lantana/ProgramLogic/Obligations/Witness.lean` |
| 18 | The suffix `…At` has four meanings: at a component of the base, at a knowledge, at a level, at a rank. | `docs/naming.md` §2 |
| 19 | The naming lint's rule for a theorem named in lowerCamelCase accepts two theorems of one spelling, each vouching for the other (`InCtx.fillItem` and `PureExecCtx.fillItem`). | `scripts/naming/lint.py` |
| 20 | Two rows of the paper's table are not settled: that a triple inside a proposition is persistent is taken from `docs/interface.md` §5 and was not checked in the code; the row of Theorem 1 no longer says that the judgments are not stuck, since no successor was found to cite. | `docs/paper-correspondence.md` |
| 21 | Two examples and two tests import `Lantana.HeapLang.TemporalLaws` beside `Lantana.HeapLang.Sig.Printing`, which brings it; the three libraries that did no longer do. Not tried without. | `Lantana/HeapLang/Examples/CertDischarge.lean`, `Lantana/HeapLang/Examples/Callback.lean`, `LantanaTest/Limits/ProgramLogic/NonstrictMove.lean`, `LantanaTest/HeapLang/Sig/Triple.lean` |

## 6. Proposals for the package

Lantana takes the package verbatim (D1); what it would change there is proposed here. The
first eighteen were written during the port, the rest found later. Where an item would delete
or shorten a file of Lantana, the last column says which.

| | Proposal | Why | Lantana's file |
|---|---|---|---|
| 1 | a universe variable in `no-step-index/NoStepIndex/IProp.lean` and the ghost libraries | the package's libraries fix `B : Type`; Lantana's base is `Type 2` | the twins of `Lantana/Lib/`, `Lantana/IProp.lean` |
| 2 | the binders of a code over data at the universe of the base (it replaced an earlier request for any universe) | data of `Type 1` and `Type 2` need their universe written | `Lantana/ProofMode/CodeBinders.lean` |
| 3 | `ownBase_pair` at two universes | the heap's initial resources beside a rest in another universe | `ownBase_pair'` in `Lantana/Upstream/Base.lean` |
| 4 | the laws and proof-mode instances of the fancy update that Lantana uses (`fupd_mask_intro` alone 105 times), and a note of the fourteen names shared with Iris-Lean | | `Lantana/Upstream/FUpd.lean` |
| 5 | lemmas of the ghost variable and the ghost map for halves | stated in Lantana's twins | `Lantana/Lib/GhostVar.lean`, `Lantana/Lib/GhostMap.lean` |
| 6 | the standard core of a signature apart from HeapLang's calls | a second language cannot take the package's core without HeapLang's asks; Lantana did so in `Lantana.Standard` | `Lantana/ProgramLogic/Formula/Standard.lean` |
| 7 | the affine instance stated at the definitions | `Sig.instBIAffine` does not match a structure literal: 29 ms a query instead of 1.5 ms | |
| 8 | memberships of the ghost libraries from the base of a signature | the base gives `Component` for the user's resources, not `GhostMapIn` | |
| 9 | the judgment as a parameter of the package's claims and live calls, over the short list of laws they use | Lantana copies the two files with its judgment, about 1,000 lines; this is D3's abstract step | `Lantana/ProgramLogic/Knowledge/Claims.lean`, `Lantana/ProgramLogic/Formula/Calls.lean` |
| 10 | the notation and printing of a signature, generic in the signature | a second signature repeats 376 and 655 lines | |
| 11 | cells at a component, with no ghost name | a development that fixes some ghost state once | `Lantana/Lib/GhostMapAt.lean`, `Lantana/Lib/MonoListAt.lean`, `Lantana/Lib/MonoNatAt.lean`, `Lantana/Lib/GhostVarAt.lean` |
| 12 | the algebra instance of the ghost map and of the heap found in one step | 12.7 ms a query, against 15 µs for a definition with its own instance | the definitions of Lantana's groups of cells |
| 13 | the closure of namespaces below the proof mode | a file of Lantana's critical path that stores a namespace imports `no-step-index/NoStepIndex/ProofMode/Namespaces.lean` | `Lantana/ProgramLogic/Temporal.lean` |
| 14 | a note that Iris-Lean's `fupd_mask_subseteq` is the package's `fupd_mask_subset` | | |
| 15 | see item 2 | | |
| 16 | two laws of the fitting of call specifications, and a public law that rank zero fits at every rank | Lantana states them for its own class; `Model.fits_of_rank_zero` | `Lantana/ProgramLogic/WeakestPre/Fits.lean`, `Lantana/Model/Fits.lean` |
| 17 | the rules of `invAt` at any decoder, with the `dec D` forms as corollaries | every decoder is the decoder of its reading of the labels (`dec_eta`) | `Lantana/Upstream/InvAt.lean` |
| 18 | the decoder at the label of a code: `Code.dec_form`, `Code.dec_means`, `Code.invAt_form` | a library with its own tokens over labels reads a code through them | `Lantana/Upstream/CodeLabel.lean` |
| 19 | the codes of `[∗set]` and `[∗map]`, `HasCode.bigSepS` and `HasCode.bigSepM`, beside `HasCode.bigSepL` in `no-step-index/NoStepIndex/Model/Formula/Meaning.lean` | | `Lantana/Upstream/CodeBigSep.lean` |
| 20 | the codes of a quantifier over a carrier, `HasCode.existsCarrier` and `HasCode.forallCarrier` | | `Lantana/Upstream/CodeBinders.lean` |
| 21 | `RankLe.zero_ordinal` in `no-step-index/NoStepIndex/Model/Inv/Ordinals.lean` | | `Lantana/Upstream/RankZero.lean` |
| 22 | `asEmpValid_emp_entails` at any BI, for Iris-Lean rather than the package | | `Lantana/Upstream/AsEmpValid.lean` |
| 23 | a node for saved propositions | a saved guarantee cannot hold the level's own handles (decision 21) | `Lantana/Extensions/GuaranteeSaved.lean` |
| 24 | instances at a variable signature found at a closed one | the package's `Sig` has the shape of Lantana's (§5.1, item 3) | |
| 25 | an invariant's allocation at a level over what a code means | `Code.handle_alloc` gives the predicate of `ofHasCode P`, which the proof mode does not match with `P`; HeapLang's `Sig.inv_alloc` is this law at one signature | |
| 26 | the claim of a triple whose step is preceded by a basic update | Lantana states it at HeapLang's signature for the budget | `Sig.known_cofix_map_bupd_pure_step_triple` in `Lantana/HeapLang/Sig/Claims.lean` |
| 27 | the consequence rule of a known triple usable by `iapply` without its frame written out | | `Lantana/HeapLang/Sig/Claims.lean` |
| 28 | the rule of the naming lint for a theorem named in lowerCamelCase, applied to the package: it finds `Fits.intuitionisticallyIf`, `Formula.Level.Above.fupdLe` and `InfiniteNames.predInfinite` (and two generated names it would have to exempt, a `brecOn` and an instance of the tests) | the rule never fired before the port repaired it; for the package it is off (decision 58) | `scripts/naming/lint.py` |

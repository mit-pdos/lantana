# The port of Lantana onto the package's signature

This document is the account of one change: Lantana, which stood on an interface of its own
over an abstract logic, now stands on the package `NoStepIndex` (`no-step-index/`) through a
signature. It is written for the review of that change. It says what the port is (§1), what
each part of the old tree became (§2), which decisions were taken in the owner's place (§3),
where the new tree proves less than the old (§4), what is left open (§5), and what Lantana asks
of the package (§6).

The tree before the port is the tag `port-before-sig`, commit `b2ac82449a`; a file of it is
cited with the commit before its path (`b2ac82449a:Lantana/HeapLang/Examples/Flag.lean`), and
`git show port-before-sig:PATH` prints it. The words of the signature (`S.iProp`, `S.Code`, `S.Know`,
`S.known`, codes, claims) are defined in `docs/interface.md`; how a library, a client, a closed
example and a budgeted twin are written is `docs/usage.md`.

What the owner has answered, and nothing more: the plan of the port, with its decisions D1 to
D10, was approved as written ("Start the plan"); the pattern of a library was approved for
now, to be judged by how the ported examples read ("Looks good for now. I'll need to see how
the examples go."). Every other decision in §3 is unconfirmed.

## 1. What the port is

### 1.1 Before and after

Before the port, Lantana stated its program logic over an abstract proposition type with a
class for each part of the logic (the fancy update and its decoder, invariants, ghost state,
the model, the trace layer), each in a general form and a form at a world. Two models
instantiated it: a tower of resource worlds and a flat world. The two foundations of the
package were split by directory in every layer (ranks, knowledge, the two combined). The
judgment ranged over every invariant name, so it fit at no rank, and a program stored in an
invariant needed a floor below the judgment's rank. Call specifications and claims were copied
from the package with the judgment swapped, and a library had several specifications, one per
way of storing code. The HeapLang libraries were written at one world of cameras fixed for the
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
  lines), and `set_known`, the claim of `set` stored bare, is its third use (decision 33). The
  old second specification, for a flag whose obligation is a child of the calling thread, has
  no successor: `set_spec` takes any parent `p`, the thread included.

### 1.3 Sizes

Counted on the two trees (`.lean` files, lines with comments):

| | Files before | Lines before | Files now | Lines now |
|---|--:|--:|--:|--:|
| `Lantana/` | 316 | 79,216 | 304 | 77,151 |
| `LantanaTest/` | 69 | 11,323 | 167 | 24,682 |

`old/`, where the files waited during the port, is gone.

### 1.4 The checks at the end

`scripts/check-all.sh` (its steps: `README.md`, "Build and check") exited 0 at every step at
`5f5b602f`, as the port's log records: build of `Lantana`, the package and the tests with
warnings as errors (939 jobs); the audit (no `sorry`, `admit`, `axiom`, `native_decide`, and
only the options of its list); the layering (2068 imports); `lake test`; the statement base
(91 closed statements, `scripts/statements/`); the axioms (no declaration is an axiom; the 28
main theorems and the 13 budgeted twins depend on `propext`, `Classical.choice` and
`Quot.sound` only); the naming lint (0 violations). The commits after `5f5b602f` change
documents only: no `.lean` file and no script differs between `5f5b602f` and `19c93b75`.

## 2. Old to new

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
| Language, Configuration, Fairness | `Lantana/ProgramLogic/`, the same file names | stuckness removed (decision 12) |
| WeakestPreStep, WeakestPre, WeakestPreRules | `Lantana/ProgramLogic/WeakestPre/Core.lean`, `Step.lean`, `WeakestPre.lean` | the judgment `glwp`, `plwp` (decision 10); no class of judgments, no notation at this layer |
| CallSpec | `Lantana/ProgramLogic/WeakestPre/CallSpec.lean` (`LCallSpec`), `Lantana/ProgramLogic/WeakestPre/Program.lean` (`LProgramG`, `LConf`) | |
| Call, Closing | `Lantana/ProgramLogic/WeakestPre/Call.lean`, `Lantana/ProgramLogic/WeakestPre/Simulation.lean`; linking in `Lantana/Extensions/ProgramLogic/WeakestPre/Link.lean` | |
| Coind | `Lantana/ProofMode/Cofix.lean`, the tactic `lwp_cofix` | after the package's `wp_cofix` |
| Lifting, EctxLifting, PureSteps, OwnedActions | `Lantana/ProgramLogic/WeakestPre/`, the same file names; the pure part of owned actions in `Lantana/ProgramLogic/OwnedActions.lean` | the stuck rules are gone |
| ModelUpdate | `Lantana/ProgramLogic/ModelUpdate/Defs.lean`, `Laws.lean`, `Fits.lean` | |
| OblForest, OblForestRules, OblPredicates, OblWitness | `Lantana/ProgramLogic/Obligations/Defs.lean`, `Forest.lean`, `ForestRules.lean`, `Predicates.lean`, `Witness.lean` | |
| HistoryInterp, TemporalRegistry, TemporalClass | `Lantana/ProgramLogic/History.lean`, `Registry.lean`, `Temporal.lean`; the cells in `Lantana/ProgramLogic/TraceCells.lean` | the temporal interpretation is a definition (decision 14) |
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
| Ranks/TemporalFormula, Ranks/TemporalFormulaRules, Ranks/TemporalFormulaRun | `Lantana/ProgramLogic/Formula/Temporal.lean`, `Lantana/ProgramLogic/Formula/TemporalRules.lean` | the forms over codes, at a level (decision 16) |
| StateAtom | `Lantana/ProgramLogic/StateAtom.lean` | |
| Cameras | `Lantana/ProgramLogic/TraceCells.lean` | the history and the registry as cells with no name |
| Adequacy: RunStep, Safety, Step, Temporal | `Lantana/ProgramLogic/Adequacy/`, the same file names | three theorems from one premise (decision 17) |
| Adequacy/Alloc | none | adequacy starts from the initial element of the base, with no names to allocate |
| Knowledge | none | the equation of a record with a known strategy has no successor (§4.3) |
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

**HeapLang's case studies** (`b2ac82449a:Lantana/HeapLang/Examples`, 47 files). The libraries
are in `Lantana/HeapLang/Lib/`, their clients and the closed theorems in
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
| HeapLang/Examples (31 files) | `Lantana/Budget/HeapLang/Lib/`, `Lantana/Budget/HeapLang/Examples/` | the twins follow their originals' places |
| the twins of TaskClaims, TicketLock2Iface, TicketLock2IfaceClient | none | their originals have no successor; TicketLock2IfaceContended's twin is `TicketLock2Contended`'s |
| none | `Lantana/Budget/HeapLang/Claims.lean` | a claim paid by a unit |
| ToyMach | `Lantana/Budget/ToyMach/`, the same file names | |

**Tests and scripts.** The tests mirror the library (`LantanaTest/Model`, `ProgramLogic`,
`HeapLang`, `Examples`, `ToyMach`, `Budget`, `Limits`, …). `scripts/check-all.sh` is one script
for every check; `scripts/check-statements.sh` with `scripts/statements/` and
`scripts/Statements.lean` (the statement base) are new; the scripts that checked the split by
foundation and the old surface, and the package's conversion scripts, are gone (decision 59).

### 2.2 Notions of the old tree with no successor

Gathered from what the old documents described and the new tree does not have.

| Before | Why there is none |
|---|---|
| the abstract proposition type `PROP`, the classes `LogicG`, `DecGS`, `SoundG`, `InvGS`, every `X_gen` class and its form at a world, `WorldSig`, `IProp GF` | D2: the package's propositions at a fixed shape |
| the flat world, the tower of worlds, the split by foundation (`Ranks/`, `Knowledge/`, `Combined/`), `b2ac82449a:scripts/check-foundations.py`, `b2ac82449a:scripts/check-surface.py` | D2 |
| the floor (`floor`, `floor_intro`, `floorInterp`, `FloorsAt`, `validAt`, `knownAt`), `isKnownTask` at a rank, `WorldClaims` | D4: the judgment fits at the rank of its bound |
| stuckness: `MaybeReducible`, `PureSafe`, `lwp_lift_stuck`, `lwp_lift_pure_stuck`, the `?{{ }}` forms | decision 12 |
| the classes `LantanaGS_gen`, `TemporalInterp_gen`, `TemporalInterpDec`, `TemporalRegister_gen`, `HeapGS_gen`, `ModelGS_gen`, `CrashRegistryG_gen` | the parameters of a program are one class `LProgramG`; the temporal interpretation is a definition; the cells have no names |
| the ghost names of the fixed cells and their allocation: `ModelNames`, `TemporalNames`, `ofNames`, `adequacy_alloc_names`, `temporalG`, `boundG`, `bankG`, `ElemG` | decision 6 |
| the general adequacy premise `AdequacyPremise` with `ofDec`, `ofEarlySI`, `mono`, `run`; the forms `_si_late`, `_dec_late`, `AdequacyPremiseAt` | one premise, inlined (decision 17); the basic update chooses the decoder and the masked update gives the state interpretation |
| the tower's levels and short forms (`Level`, `alwaysIGuar`, `guar`, `guar_canon`, `P ⊨ₜ G`); "the level is the rank of the content" | decision 15 |
| `lwp_coind`, `lwp_coind_plain`, `lwp_cofix_indexed`, the tactic `lwp_coind` | `lwp_cofix` |
| `Implemented`, `ImplementedBy`, `Sub`, `lwp.client`, `lwp_close_guarded` | closing is `plwp_close` and its forms |
| the Texan triples `l⟦J⟧⟨r, g⟩{{{ P }}}`, `lWP[J]`, `lWP⟨rh, gh⟩` | the notation is the signature's (§4.4) |
| `genHeap`, the heap's meta tokens, `stepPre_wit` by hand | the package's heap; the heap tactics take a witness (`lwp_load $$ W`) |
| the tactics `lwp_step`, `lwp_expr_eval`, `lwp_value'` | `lwp_pure`, `lwp_expr_simp`, `lwp_value` |
| `Spec_gen`, the field `labels`, `Stored`, ranked groups of the crash registry, a promise's right formula | decision 46 |
| the toy's closed world `ToyGF`, `toyGS_alloc`, `toy_adequacy_at`, `toyStartAt` | decision 51 |
| in the budget: the twin's own task model (`floors`, `taskAt`, `TaskClaims`, `putSpec`, `taskQ`), the queue's invariant paid by steps, measure `1` stored in a ticket | the twins reuse their originals' definitions (decision 54) |

### 2.3 The closed statements

Before the port, 112 end-to-end statements were dumped as the reference. The statement base of
the new tree has 91. Compared by name and by the text of the statement (not of the definitions
it reaches), the 112 fall as follows.

| Before | Count | Now | How they compare |
|---|--:|---|---|
| the statements whose name is unchanged | 78 | the same names | 46 identical; 30 identical up to the namespace of two library values (`Flag.v1`, `FlagStable.flagStaysTr`, which lived in the namespace of the examples); 2 restated on purpose, `toy_adequacy` and `toy_adequacy_of_strongFair` (decision 51) |
| `Foundations.CallbackFlat.*`, `Foundations.CallbackTower.*`, `Foundations.FormulaCallback.*` | 9 | `Callback.safety`, `Callback.liveness`, `Callback.liveness_safety` | the old nine are one statement three times; the new three are it, up to renames |
| `NonstrictMove.unsound`, `NonstrictMove.absurd` | 2 | `LantanaTest.Limits.NonstrictMove.unsound`, `LantanaTest.Limits.NonstrictMove.absurd` | the same conclusions; the rule is `OblMoveNonstrict`, a proposition about a signature |
| `QueueClaimsClient.*`, `QueueProviders.*` | 6 | `TaskQueueClient.adequacy`, `TaskQueueClient.safety_adequacy`, `TaskQueueClient.liveness_safety` | the same statements up to the theorems' names and the namespace of `Flag.v1` |
| `QueueClient.*` | 3 | the same three | the same conclusions; the old ones had the two premises of the dropped route |
| `TicketLock2IfaceClient.*` and their twins | 6 | `TicketLock2Client.*` and their twins | the same statements |
| `TicketLock2IfaceContended.*` and their twins | 6 | `TicketLock2Contended.*` and their twins | the file is renamed |
| `toy_adequacy_at`, `toy_adequacy_of_strongFair_at` | 2 | none | decision 51 |

The 91 of the base are the 78, the three of `Callback`, the six of `TicketLock2Contended`, and
four with no reference: `Nondet.adequacy`, `Nondet.safety_adequacy` and their twins (the plan
added a closed theorem to `Nondet`). The comparison was made by the port at each step with the
dumps, which also list the constants each statement reaches; for this document I compared the
statement texts of the reference with `scripts/statements/` again and found the counts above.

## 3. Decisions taken in the owner's place

## 4. What is given up or proves less

## 5. Open items

## 6. Proposals for the package

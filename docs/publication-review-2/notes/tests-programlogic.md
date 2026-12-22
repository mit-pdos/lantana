# Reading notes: `NoStepIndex/Tests/ProgramLogic/` (26 files, 3,426 lines)

Reader: delegated reader, scope `no-step-index/NoStepIndex/Tests/ProgramLogic/` at the pinned tree
(worktree `/work/wt/lantana-publication-review-2`, commit `db320d1b`). All paths below are relative to
`no-step-index/NoStepIndex/` unless they start with `docs/` or `scripts/`.

Method. Every one of the 26 files was read line by line. To understand the statements I also read in
full: `ProgramLogic/WeakestPre/{Core,CallSpec,Step,WeakestPre,Call,Simulation,Adequacy}`,
`ProgramLogic/Knowledge/{Claims,Positions,AtRank,TotalClaims}`,
`ProgramLogic/Formula/{WeakestPre,Calls,CallsAlone,TotalCalls}`,
`Extensions/ProgramLogic/{WeakestPre/Link,Formula/Import,Formula/Replacement,Knowledge/Replacement}`,
`Extensions/Model/{Knowledge/Polarity,Formula/Above,Formula/Replacement}`,
`Model/Formula/{Syntax,Theory,Code,Connectives,Invariants,Binders,Single,Sum,Updates}`,
`HeapLang/{HeapLang,Basic,Adequacy}`, `HeapLang/Sig/Basic`, and for comparison
`Examples/{Callback,StoredTask,EvenOdd}`, `Tests/Interface/Linking`, `Tests/Model/Formula/Sums`,
`Limits/ProgramLogic/PlainNotKnownTask` (outlines only of `Examples/{Twice,LandinsKnot,Reentrant}`,
`Tests/Interface/{Extended,Total,ClaimFamily}`, `Tests/Model/Formula/{ThirdParty,SmallWorlds,UpdateWorld}`).
In the second sitting also, in full: `Tests/Model/Foundations/StoredUpdate`,
`Tests/Model/Ranks/Omega`, `Tests/Interface/{Par,Linking}`, `HeapLang/Lib/Diverge`,
`Limits/Model/UpdateLimit`, and the relevant parts of `Tests/Interface/{Total,Adequacy,Iterate}`,
`Examples/Reentrant`, `ProgramLogic/WeakestPre/Fits`, and the class `Context` of the dependency
(`.lake/packages/iris/Iris/Iris/ProgramLogic/Language.lean:272-281`).
Documents consulted, by explicit file name only: `no-step-index/README.md`,
`docs/two-foundations.md`, `docs/consistent-knowledge.md`, `docs/no-step-index-review-guide.md`,
`docs/no-step-index-interface.md`. Of `docs/publication-review-2/` only `declarations/declarations.tsv`
and `census/out/census.tsv` were opened, as a first filter, never the `verdict` column and none
of the chapters; `docs/publication-review/` and commit `69133aaa` were never read by any means.
No Lean, no lake, no git command was run; nothing in the repository was changed. Every "no use" below
was checked by a text search scoped to `no-step-index/NoStepIndex` (and `no-step-index/scripts`), with
comments stripped where it says so; the search is named at each claim.

Verdict vocabulary: keep · generalize · specialize · move · rename · merge · remove · restate ·
document · split. Severities: blocker / major / minor / nit.

## 0. The files, their sizes and imports

| File (under `Tests/ProgramLogic/`) | Lines | Imports (`NoStepIndex.` dropped) |
|---|---|---|
| `Formula/World.lean` | 140 | Extensions.ProgramLogic.Formula.Replacement, ProgramLogic.Formula.CallsAlone, Model.Formula.Invariants, Model.Formula.Binders, HeapLang.Adequacy |
| `Formula/NativeLeaves.lean` | 166 | Tests.ProgramLogic.Formula.World, Extensions.Model.Formula.Above, Model.Ghost.Saved |
| `Formula/Client.lean` | 135 | ProgramLogic.Formula.Calls, Model.Formula.Invariants, Model.Formula.Binders, Tests.ProgramLogic.Knowledge.Callback, HeapLang.Adequacy |
| `Formula/Link.lean` | 196 | Tests.ProgramLogic.Formula.Client, Tests.ProgramLogic.Formula.World |
| `Formula/MixedWorld.lean` | 124 | Tests.ProgramLogic.Formula.World, Model.Formula.Updates |
| `Formula/MixedLink.lean` | 35 | Tests.ProgramLogic.Formula.Client, Tests.ProgramLogic.Formula.MixedWorld |
| `Formula/Integration.lean` | 137 | Tests.ProgramLogic.Formula.MixedWorld, Limits.Model.UpdateLimit, HeapLang.HeapLang |
| `Formula/CellList.lean` | 59 | Tests.ProgramLogic.Formula.World, Extensions.ProgramLogic.Formula.Replacement |
| `Formula/Positions.lean` | 105 | Tests.ProgramLogic.Formula.World, HeapLang.Tactics |
| `Formula/Decorator.lean` | 189 | Tests.ProgramLogic.Formula.World, Extensions.ProgramLogic.Formula.Replacement, HeapLang.Tactics |
| `Formula/PrivateReader.lean` | 78 | HeapLang.HeapLang, HeapLang.Adequacy, Lib.Heap.Heap, Model.Inv.Invariants |
| `Formula/ImportReader.lean` | 140 | Tests.ProgramLogic.Formula.World, Tests.ProgramLogic.Formula.PrivateReader, Extensions.ProgramLogic.Formula.Import |
| `Formula/Ambient.lean` | 168 | Tests.ProgramLogic.Formula.ImportReader, Tests.ProgramLogic.Knowledge.Ambient |
| `Knowledge/StoredTask.lean` | 145 | HeapLang.HeapLang, HeapLang.Adequacy, ProgramLogic.Knowledge.AtRank, **Limits.Model.FloorHandle** |
| `Knowledge/KnotFactorial.lean` | 191 | Tests.ProgramLogic.Knowledge.StoredTask |
| `Knowledge/Callback.lean` | 185 | HeapLang.HeapLang, Model.Ghost.Saved, ProgramLogic.Knowledge.AtRank |
| `Knowledge/CallbackDecoder.lean` | 64 | Tests.ProgramLogic.Knowledge.Callback, Extensions.Model.Tower.Floor |
| `Knowledge/Mutual.lean` | 187 | ProgramLogic.Knowledge.Positions, HeapLang.HeapLang |
| `Knowledge/Ambient.lean` | 139 | ProgramLogic.Knowledge.Positions, HeapLang.HeapLang |
| `Knowledge/Linking.lean` | 101 | Tests.ProgramLogic.Knowledge.Ambient |
| `Knowledge/Replacement.lean` | 50 | Extensions.ProgramLogic.Knowledge.Replacement |
| `WeakestPre/HeapLangBasic.lean` | 247 | HeapLang.HeapLang, HeapLang.Adequacy |
| `WeakestPre/BackEdge.lean` | 49 | ProgramLogic.WeakestPre.WeakestPre |
| `WeakestPre/HiddenLibrary.lean` | 185 | Extensions.ProgramLogic.WeakestPre.Link, HeapLang.HeapLang, HeapLang.Adequacy, Model.Inv.Invariants |
| `WeakestPre/Nested.lean` | 97 | ProgramLogic.WeakestPre.Fits, ProgramLogic.WeakestPre.Simulation, Model.Inv.Invariants, Lib.Token |
| `WeakestPre/OrdinalHeap.lean` | 114 | HeapLang.Adequacy, HeapLang.HeapLang, Model.Inv.Invariants, **Tests.Model.Ranks.Omega** |

Imported from outside this directory (search: `grep -rn "Tests\.ProgramLogic" NoStepIndex scripts`):

- `Limits/ProgramLogic/PlainNotKnown.lean:3` and `Limits/ProgramLogic/NoSameRankImport.lean:3` import
  `Tests/ProgramLogic/Formula/World.lean`; `Limits/ProgramLogic/PlainNotKnownTask.lean:71-72` opens its
  namespace (through `PlainNotKnown`). What is taken: `level`, `theory`, `known`, `plain`, `Know`,
  `CallClaim`, `WProp`, `Generated`, `top`, `callClaim`, `task`, `pt` (see the section of `World.lean`).
- `Tests/Interface/Linking.lean:5` imports `Tests/ProgramLogic/Knowledge/Ambient.lean` and takes
  `twice`, `client`, `incr`, `incr_step`, `incrSpec`.
- In the other direction, two files of this directory import `Limits/`:
  `Knowledge/StoredTask.lean:6` (`Limits.Model.FloorHandle`, for `floor_invAt`) and
  `Formula/Integration.lean:4` (`Limits.Model.UpdateLimit`, for `falseCode` and
  `not_storedUpdate_elim_generated`); one imports a test of the model:
  `WeakestPre/OrdinalHeap.lean:6` (`Tests.Model.Ranks.Omega`, for `hasRank_exists`).
- `scripts/naming-allow.txt` holds four exceptions for this directory (`Formula.World.*`, `factLt`,
  `wrapper_run_plain`/`wrapper_run_known`); `scripts/check-layers.py` R4 only asks that every module
  here reaches a language, and its table row is `(None, None)`: a test may import anything.
- `#guard_msgs`: 0 occurrences in the directory (`grep -r guard_msgs Tests/ProgramLogic`).

The sections below are in the order: `Formula/World.lean`, the rest of `Formula/`, `Knowledge/`,
`WeakestPre/`; then the cross-file findings, the answers to the questions, the judgment and the
consolidated list "To verify with Lean".


---

# Part I. `Tests/ProgramLogic/Formula/` (13 files, 1,672 lines)

## 1. `Tests/ProgramLogic/Formula/World.lean` (140 lines)

**Purpose.** A fixture, not a test: the hand-assembled formula world (HeapLang, nodes = handles +
connectives, asks = the calls alone, ground level of rank 0, theory of the calls against `∅`) that
seven test files and three files of `Limits/ProgramLogic/` state their theorems in. The docstring is
accurate about the content ("The world of the formula tests and limits") but calls the layer "the
formula tier" (l.9), the only occurrence of "tier" in `NoStepIndex/` (search:
`grep -rnw tier NoStepIndex`); every other file says "formula layer".

Lines: 96 of world assembly (l.27-122), 12 of tests (three `example`s, l.124-135).

**Inventory.**

| line | kind | name | what it says | verdict | why |
|---|---|---|---|---|---|
| 28 | abbrev | `Base` | `HeapBase Unit` | keep | needed |
| 31 | abbrev | `El` | type codes with no added constructor | keep | repeated in `Tests/Model/Formula/Sums.lean:115` and `HeapLang/Sig/Basic.lean` |
| 34, 39 | def, abbrev | `nodeParts`, `nodes` | a `Bool`-indexed node signature (false = handles, true = connectives) | restate | the library's sum says it in one line (finding 1) |
| 42 | abbrev | `asks` | `callsOnly Exp Val` | keep | the reason this world is not a `Sig`: no total calls, no updates |
| 45-63 | abbrev | `U`, `GF`, `WProp`, `Raw`, `Claim`, `CallClaim`, `Know` | the derived types | keep | used 5 to 183 times each downstream |
| 65, 67 | instance | `FragmentIn handles nodes`, `FragmentIn (connectives El) nodes` | slots given by hand (`⟨false, rfl⟩`, `⟨true, rfl⟩`) | remove | found by search once `nodes` is a sum |
| 70 | def | `algebrasAt r` | the two algebras, by cases on `Bool` | restate | `stdAlgebras r` of `HeapLang/Sig/Basic.lean:135`, or `(Algebras.single handlesAlgebra).sum (.single (connectivesAlgebra El))` |
| 75 | abbrev | `level` | `Level.ground (algebrasAt 0)` | keep | |
| 77, 79 | instance | `Handles level := ⟨rfl⟩`, `Connectives level El := ⟨⟨rfl⟩⟩` | installations by hand | remove / restate | `inferInstance` / `⟨inferInstance⟩` with the sum (as `Tests/Model/Formula/Sums.lean:148-151`) |
| 82 | abbrev | `theory` | `callsTheory level ∅` | keep | |
| 85-97 | abbrev | `Generated`, `known`, `wp`, `plain`, `plainKnown` | the theory's notions at this world | keep | `Generated`: 2 users (`CellList.lean:52`, `Limits/.../PlainNotKnown.lean:30`); `plainKnown`: 2 (`CellList.lean:49`, `Decorator.lean:87`) |
| 100 | abbrev | `top` | the knowledge `fun _ => True` | move | no test uses it; only `Limits/ProgramLogic/PlainNotKnown.lean:30` and `NoSameRankImport.lean:46-72` (finding 3) |
| 103 | abbrev | `tripleClaim` | `Code.tripleClaim` at `level`, restated | remove | its only user is `callClaim` at l.109 (finding 2) |
| 108 | abbrev | `callClaim` | `Code.callClaim` at `level`, restated | remove | finding 2 |
| 112 | abbrev | `task f a` | the claim "the call `f a` runs, postcondition `True`" | keep | users: `Decorator.lean:27` (`input`), `Link.lean:148, 152`, `Limits/ProgramLogic/PlainNotKnown.lean:152`, `PlainNotKnownTask.lean:85-106` |
| 116 | abbrev | `pt l v` | the points-to as a native leaf | merge | `Formula/Client.lean:33` declares the same code at an abstract level; one of the two suffices. Users: `Positions.lean:96-99`, `Limits/ProgramLogic/PlainNotKnown.lean:38, 59`, `PlainNotKnownTask.lean:151` |
| 120 | abbrev | `makeCell l α ι` | "`l` holds some `f`, and `□ ∀ a, call (ι f a)`" | merge | same shape as `Client.taskCell` (l.41 there); `Link.lean:150` proves the two agree at `World.level`. Users: `CellList.lean:27`, `Link.lean:148`, `Formula/Ambient.lean:47` |
| 125 | example | | `theory.PreservesFits` is found by instance search | keep | would fail if the instance of `callsTheory` were lost |
| 128 | example | | `HasRank (level.fupdAt known E₁ E₂ R) (succ 0)` by search | keep | pins rank inference through `level.dec known` |
| 133 | example | | `HasRank (wp E e Φ) (succ 0)` by search | keep | the same for the weakest precondition |

**Findings.**

1. **major - the shared fixture is assembled by hand, where the library's sums write none of these
   lines.**
   `World.lean:34-39`:
   ```lean
   def nodeParts : Bool → Fragment.{1}
     | false => handles
     | true => connectives El
   abbrev nodes : Signature.{1} := ⟨Bool, nodeParts⟩
   ```
   with `instance : FragmentIn handles nodes := ⟨false, rfl⟩` (l.65),
   `def algebrasAt … | false => handlesAlgebra | true => connectivesAlgebra El` (l.70-72),
   `instance : Handles level := ⟨rfl⟩` (l.77), `instance : Connectives level El := ⟨⟨rfl⟩⟩` (l.79).
   The library now has sums of signatures and of algebras with instance search
   (`Model/Formula/Sum.lean`, `Single.lean`), and both the interface and the model's own test use
   them: `HeapLang/Sig/Basic.lean:48`
   `abbrev stdNodes : Signature.{1} := Signature.single handles ⊕ₛ Signature.single (connectives El)`,
   `:135` `stdAlgebras`; `Tests/Model/Formula/Sums.lean:148-151`
   `example : Handles level := inferInstance` / `instance : Connectives level El := ⟨inferInstance⟩`.
   The package's own theory document says of the construction by hand (shown there on
   `MixedWorld.lean`): "A world whose signatures are sums of signatures of one fragment
   (`Signature.sum` …) writes none of these lines. Instance search finds the slot of each fragment,
   each installed algebra and validity, and the fitting of the theory" (`docs/two-foundations.md`
   l.1219-1223). Why it matters: this file is what ten other files (and a reader who wants to see
   "a world below the interface") build on, and it shows the long construction: slot type by hand,
   memberships by hand, installations by `rfl`. The same text is written twice more
   (`MixedWorld.lean:24-91`, where the document quotes it as the worked case of the primitive
   construction, and `Link.lean:63-138`; see cross-file finding X2), and no file of
   `Tests/ProgramLogic/` builds a HeapLang world by the sums, which is what a user below the
   interface would do. Recommendation: `abbrev nodes := stdNodes` (or the
   sum written out), `level := Level.ground (stdAlgebras 0)` and `algebrasAt := stdAlgebras`, delete
   the two `FragmentIn` instances and `Handles`, write `Connectives` as `⟨inferInstance⟩`. This is a
   Lean check (the downstream files use `rfl` proofs that may depend on the `Bool` slots), listed
   under "To verify with Lean" V3.

2. **minor - `World.tripleClaim` and `World.callClaim` duplicate `Code.tripleClaim`/`Code.callClaim`,
   and the stated reason does not hold.** `World.lean:102-109`:
   ```lean
   /-- `Code.tripleClaim` at `level`, by its definition, so that its claims unify with the lemmas'. -/
   abbrev tripleClaim (E : NSet Name) (e : Exp) (p : Code level) (q : Val → Code level) : CallClaim :=
     Formula.tripleClaim E e p.form fun w => (q w).form
   ```
   The body is word for word that of `Code.tripleClaim` (`ProgramLogic/Formula/Calls.lean:90-92`),
   and `callClaim` that of `Code.callClaim` (`Calls.lean:96-97`). Other tests at the same level use
   the library's abbreviation directly and their claims unify with the same lemmas:
   `Formula/Ambient.lean:40` `abbrev addTwo (g : Val) (n : Int) : CallClaim := Code.callClaim ⊤ hl(&g #n) (plusTwo n)`
   (at `World.level`, then used with `theory.known_of_wp`), `Integration.lean:45-57` (three claims by
   `Code.callClaim` at `MixedWorld.level`), `Client.lean:38`. `World.tripleClaim` has no user but
   `World.callClaim` (search: `grep -rnE "\btripleClaim\b" NoStepIndex/Tests NoStepIndex/Limits`:
   besides `World.lean`, only `NativeLeaves.lean:109, 148`, which use `Formula.tripleClaim`).
   Recommendation: remove both; write `Code.callClaim` at the eight use sites (`World.lean:113`,
   `ImportReader.lean:32`, `Positions.lean:30`, `Decorator.lean:31, 35`,
   `Limits/ProgramLogic/NoSameRankImport.lean:29`, `PlainNotKnown.lean:38, 44`). Lean check V2.

3. **major (structure) - a file of `Tests/` is the foundation of three files of `Limits/`, and
   carries a declaration only they use.** `Limits/ProgramLogic/PlainNotKnown.lean:3` and
   `NoSameRankImport.lean:3` import this file; `PlainNotKnownTask.lean` opens its namespace. `top`
   (l.100) has no user in `Tests/` (search: `grep -rnE "World\.top\b|\btop\b"` over
   `Tests/ProgramLogic` and `Limits/ProgramLogic`): it is declared here for
   `PlainNotKnown.generated_top` and `NoSameRankImport`. The layering script allows it (the rows of
   `Tests` and `Limits` are `(None, None)`), but the consequence is that `Tests/ProgramLogic/` cannot
   be trimmed, moved or left out of a release without breaking the counterexamples, which are part of
   the theory. Recommendation: give the shared world a home that says what it is, for instance
   `Limits/ProgramLogic/World.lean` (the limits are the more permanent client) or a directory of
   fixtures, and import it from the tests; move `top` next to `generated_top`.

4. **nit - "formula tier"** (l.9): write "formula layer", the word of the README and of every other
   file.

5. **nit - the exception in `scripts/naming-allow.txt:6-9`** exists only because this fixture's
   namespace ends in `World` ("which mirrors `NoStepIndex.World`"). Moving or renaming the fixture
   (finding 3) removes the exception.

**To verify with Lean.** V2, V3 in the consolidated list.

**Good.** One world for all the tests of the formula layer rather than one per file; the three
closing `example`s pin exactly the instance searches that every downstream file relies on (fitting
of the theory, rank of `fupdAt` and of `wp` at what is known), so a regression of an instance fails
here first with a readable message.

## 2. `Tests/ProgramLogic/Formula/NativeLeaves.lean` (166 lines)

**Purpose.** Tests of how a level reads formulas: the labels of a formula world are its formulas
(by `rfl`), a native leaf of any rank reads as its lift, an ask or a node of a rank that the level
does not own reads as `False`, and a level built by `Theory.above` reads the ranks below as the level
below at what is known. The docstring is accurate. No program is run and no rule of
`ProgramLogic/WeakestPre/` or `ProgramLogic/Knowledge/` is applied: the file tests
`Model/Formula/Syntax.lean` (`Level.interp_native`, `Level.interp_of_ne`, `Level.interp_self`),
`Model/Formula/Invariants.lean` (`Code.handle_eq`), `Model/Ghost/Labels.lean`
(`ReadsNative.read_repr`) and `Extensions/Model/Formula/Above.lean` (`above_rest_of_lt`,
`above_rest_of_not_lt`). It is under `Tests/ProgramLogic/` only because its asks are call claims
(`tripleClaim`, `callsOnly`) and its concrete level is `World.level`.

Lines: about 18 of setup (variables, `bigSig`, `FormU`, `FormGF`, `one`, `two`, `levelTwo`), about 90
of statements. It is cited by `docs/two-foundations.md` l.813-817, 938-939, 1487-1489, 1767.

**Inventory.**

| line | kind | name | what it says | verdict | why |
|---|---|---|---|---|---|
| 29 | example | | `LabelAt B GF (Form S A) r = Form S A (Carrier B GF r)` by `rfl` | move | a fact of `Model/`; belongs with `Tests/Model/Formula/` |
| 32, 34 | example | | `Over (Form S A) RegF X = RegF (Form S A X)`, the same for `SavedF`, by `rfl` | remove | this is the definition of `Over` (`Model/Ghost/Labels.lean:25` `abbrev Over U F X := F (U X)`) at one `U`; nothing about formulas is pinned |
| 37 | example | | `invP N P = invAt N r (Form.native (repr r P))` by `rfl` | move | pins that the native label of a formula family is `Form.native`; model-level |
| 44 | abbrev | `bigSig` | the signature with no slot | remove | it is `Signature.none` (`Model/Formula/Sum.lean:45`), under a name that says the opposite |
| 47 | example | | `NativeLabel (Form bigSig (callsOnly Nat Nat))` is found, although `Nat : Type` and the carrier is in `Type 1` | keep | the only place where `calls Expr Val` is formed at types that are not HeapLang's; pins the universe polymorphism of the instance |
| 50, 53 | abbrev | `FormU`, `FormGF` | formulas over it; invariants and saved propositions over them | keep | fixture of l.55 |
| 55 | example | | `InvIn FormGF FormU` is found in a product of ghost states | keep | pins the instance through `GProd`/`GNamed` |
| 56 | example | | `NativeLabel FormU` | remove | the statement of l.47 again (`FormU` abbreviates the same type) |
| 64 | example | | l.29 at the world of the tests | remove | an instance of l.29 |
| 68 | example | | `p.handle N = invAt N 0 p.form`, by `p.handle_eq N` | keep | weak: restates the lemma; what it pins is that `Handles World.level` is installed |
| 72 | example | | `ReadsNative (level.interp G)` at every knowledge | keep | instance search through the level |
| 74 | example | | `level.dec G ⟨0, Form.native (repr 0 P)⟩ = P` | keep | reading of a native label through the decoder |
| 86 | theorem | `level_interp_native_true` | at the level's own rank, `repr 0 True` reads as `True` | merge | the three `*_interp_native_true` are one statement (finding 2) |
| 101 | theorem | `ground_interp_native_true` | at a ground level of rank 1, the native leaf `repr 0 True` reads as `True` | merge | finding 2 |
| 106 | theorem | `ground_interp_call` | at a ground level of rank 1, a call claim of rank 0 reads as `False` | keep | states a property of `Level.ground` that the documents rely on (`two-foundations.md` l.938); general in `Expr Val` |
| 113 | theorem | `ground_interp_node` | the same for any node of rank 0 | keep | as above |
| 129-134 | abbrev, theorem | `one`, `two`, `zero_lt_two` | the ranks 1 and 2 | keep | fixture |
| 137 | abbrev | `levelTwo` | `theory.above (algebrasAt two)`: a level of rank 2 above `World.level` at what is known | keep | fixture; `ImportReader.level1` is the same construction one rank lower |
| 142 | theorem | `above_interp_native_true` | at `levelTwo`, `repr 1 True` reads as `True` | merge | finding 2 |
| 146 | theorem | `above_interp_call` | at `levelTwo`, a call claim of rank 1 (neither the level's rank nor one it copies) reads as `False` | keep | the only use of `Level.above_rest_of_not_lt` outside its file |
| 152 | theorem | `above_interp_below` | at `levelTwo`, a formula of rank 0 reads as `World.level` reads it at what is known | keep | the only use of `Level.above_rest_of_lt` outside its file |
| 157 | theorem | `above_interp_below_call` | hence a call claim of rank 0 reads above as the known claim | keep | the fact that `Level.promoteCall`/`import_plain` rest on, in its smallest form |

**Findings.**

1. **minor - a test of the model placed among the tests of the program logic.** Eleven of the
   twenty statements name nothing of `ProgramLogic/` (l.29-39, 55, 64-75, 86, 101, 113, 142, 152);
   the others use a call claim only as "some ask". `Tests/Model/Formula/` (five files, 744 lines)
   has no test of `Level.interp_native`, `Level.interp_of_ne` or of a level above (search:
   `grep -rnE "interp_native|read_repr" Tests/Model` gives nothing; of the files that mention
   `.above`, only `Tests/Model/Formula/Sums.lean` is under `Tests/Model/`). Why it matters: a
   reader looking for the tests of the formula layer of the model does not find these, and a reader
   of the program-logic tests reads 166 lines with no program. Recommendation: move the sections
   "Formulas as labels" and "Native readings" to `Tests/Model/Formula/` with a generic ask in place
   of the call claim (`Tests/Model/Formula/Sums.lean` already has the fragment `facts`); keep here,
   or in the file that tests `Above` at the program logic (`ImportReader.lean`), only
   `above_interp_below_call`, which is about calls.

2. **nit - one fact proved three times.** `NativeLeaves.lean:88`, `:104`, `:144`:
   ```lean
   (level.interp_native G 0 _).trans (lift_repr (fits_true 0))
   ((Level.ground algs).interp_native G Rank.zero _).trans (lift_repr (fits_true Rank.zero))
   (levelTwo.interp_native G one _).trans (lift_repr (fits_true one))
   ```
   `Level.interp_native` (`Model/Formula/Syntax.lean:242`) is stated for every level, every
   knowledge and every rank `s`, so the three theorems are one corollary at three instances and
   cannot fail separately. Recommendation: one `example` for every level and rank (V10), with the
   sentence of the docstring ("at its own rank, below a ground level, and between a level made by
   `Level.above` and the level below") as its comment.

3. **nit - `bigSig`** (l.44, `⟨Empty, fun e => nomatch e⟩`, "A signature with no slot") repeats
   `Signature.none` (`Model/Formula/Sum.lean:45`, `⟨Empty, nofun⟩`) and is named "big". Use
   `Signature.none`.

4. **nit - repeated statements**: l.56 is l.47, l.64 is l.29 at one world, l.32 and l.34 are the
   definition of `Over`.

**To verify with Lean.** V10.

**Good.** `ground_interp_call`, `ground_interp_node` and `above_interp_call` state the negative
facts about readings precisely (an ask of a rank the level does not own is `False`, not the claim),
which is what makes the positive result `above_interp_below_call` meaningful; the ground section is
general in `Expr` and `Val` and in the signature.

## 3. `Tests/ProgramLogic/Formula/Client.lean` (135 lines)

**Purpose.** The callback that stores itself (`exchange`), proved once for every level of rank 0
with the connectives and every theory with the calls installed against `∅`; the closed program
`demo` is safe. The docstring is accurate. The file is at once a test (of the rules of
`ProgramLogic/Formula/Calls.lean` used with no concrete world) and a fixture (`Link.lean` and
`MixedLink.lean` instantiate its theorems). It is cited by `docs/two-foundations.md` l.1215, 1344-1346
as the proof that a library "proved by the local laws alone" links by instantiation.

Lines: 19 of setup (variables and three codes), 84 of statements and proofs.

**Inventory.**

| line | kind | name | what it says | verdict | why |
|---|---|---|---|---|---|
| 25 | open | `Knowledge.Callback (exchange skip demo)` | takes its three programs from another test | restate | finding 2 |
| 33 | abbrev | `pt L l v` | the points-to as a native leaf, at any level of rank 0 | merge | `World.pt` (`World.lean:116`) is this at one level |
| 37 | abbrev | `unitClaim L f ()` | "the call `f #()` runs, postcondition `True`" | merge | `World.task f #()` at one level; `Examples.Callback.runs` at the interface |
| 41 | abbrev | `taskCell L l` | the cell: `∃ f, l ↦ f ∗ □ ∀ (), call (unitClaim f ())` | merge | `World.makeCell l Unit …`; `Examples.Callback.taskCell` at the interface |
| 48 | theorem | `exchange_known` | from the handle of the cell, the claim of `exchange l` is known; by `T.known_cofix_pure_step`, the cell closed with the claim being proved | keep | pins `Theory.known_cofix_pure_step`, `Code.handle_acc`, `gwp_run_post` at an abstract theory; the interface twin is `Examples.Callback.exchange_known` |
| 70 | theorem | `exchange_run` | hence `exchange l #()` runs | keep | pins `Theory.known_wp` |
| 75 | theorem | `skip_known` | the claim of `skip` is known, by `T.known_intro_pure_step` | keep | twin: `Examples.Callback.skip_known` |
| 80 | theorem | `run_cell` | what the cell holds runs | keep | folded into `demo_spec` in the example |
| 99 | theorem | `demo_closed` | `⊢ T.wp ⊤ demo (fun _ => True)` | keep | twin: `Examples.Callback.demo_spec` |
| 125 | theorem | `exchange_safe` | `Adequate demo σ fun _ => True` for every such level and theory over `HeapBase B` | rename | it is the safety of `demo`, not of `exchange` (the example calls it `demo_adequate`) |

**Findings.**

1. **major (duplication) - the file is `Examples/Callback.lean` one layer down, and its docstring
   does not say so.** Same programs, same invariant, same four steps:

   | `Tests/ProgramLogic/Formula/Client.lean` | `Examples/Callback.lean` |
   |---|---|
   | `taskCell L l` (l.41) | `taskCell l := code(∃ f : Val, l ↦ f ∗ □ known(runs f))` (l.53) |
   | `exchange_known` (l.48-68), 17 lines of proof | `exchange_known` (l.56-69), 11 lines |
   | `skip_known` (l.75) | `skip_known` (l.71) |
   | `exchange_run`, `run_cell`, `demo_closed` (l.70-121) | `demo_spec` (l.77-99) |
   | `exchange_safe` (l.125) | `demo_adequate` (l.101) |

   What the test adds is real but narrow: the statement holds at every level of rank 0 and every
   theory in which the calls are installed, where the interface fixes the rank at or above ω and
   the standard asks (`HeapLang/Sig/Basic.lean:48-51`); so it also holds at worlds smaller than any
   `Sig` (`World`: calls only) and with other fragments beside (`Link`, `MixedWorld`). A theorem
   over `{S : Sig}` is already "proved once, linked by instantiation" for the worlds of the
   interface (`demo_adequate` instantiates at `heapSig`). Recommendation: keep one such test, say in
   the docstring that it is the case study `Examples/Callback.lean` restated below the interface and
   what that buys (rank 0, any theory with calls), and take the programs from the case study
   (finding 2). If the owner wants the tests minimal, `demo_closed`/`run_cell` can go: the claim
   "abstract proof, instantiated at two worlds" is carried by `exchange_known` alone.

2. **minor - three programs imported from a test of another directory, which declares two of them
   only for this file.** `Client.lean:25` `open Knowledge.Callback (exchange skip demo)`;
   `Tests/ProgramLogic/Knowledge/Callback.lean:26-33` declares `exchange`, `skip`, `demo`, and uses
   only `exchange` (search: `grep -nE "\b(skip|demo)\b" Tests/ProgramLogic/Knowledge/Callback.lean`
   gives the two declarations only). The import brings `Model.Ghost.Saved` and
   `ProgramLogic.Knowledge.AtRank` into a file that uses neither. The same three programs are
   declared again, with the same text, in `Examples/Callback.lean:31-39`
   (`hl(let l := ref(&skip); (rec self _ := xchg(l, self) #()) #(); (!l) #())` in both).
   Recommendation: declare them once (in the case study) and import that; delete `skip` and `demo`
   from `Knowledge/Callback.lean`.

3. **minor - a rewrite that the case study has already made unnecessary.** `Client.lean:114`:
   ```lean
   rw [show hl_val(rec self _ := xchg(#l, self) #()) = exchange l from rfl]
   ```
   `Examples/Callback.lean:29-31` declares `exchange` as an `abbrev` "so that it is the closure that
   `demo` holds once the cell is allocated", and its `demo_spec` needs no rewrite; the test keeps
   the `def` of `Knowledge/Callback.lean:26` and re-folds by hand. Taking the programs from the case
   study (finding 2) removes the line (Lean check V11).

4. **nit - `exchange_safe` is the safety of `demo`** (l.125-130: `Adequate demo σ fun _ => True`);
   the same name is reused for the instances in `Link.lean:160`. Rename `demo_safe` (or
   `demo_adequate`, as the case study).

5. **nit - the file name.** `Client` names nothing in the file (no declaration, no word of the
   docstring); the documents call it "the client of the formula language". A name that says what is
   inside (`AbstractCallback`, or `Callback` once the knowledge-level file is renamed) would help a
   reader of the directory listing.

**To verify with Lean.** V11.

**Good.** The hypotheses are exactly the fragments used (`Connectives L`, `FragmentIn (calls Exp Val) A`,
`Calls T ∅`), and the closed theorem quantifies over the level and the theory and concludes a
statement that mentions neither: this is the right shape for "linking is instantiation", and
`Link.lean`/`MixedLink.lean` do instantiate it at worlds with different slot types.

## 4. `Tests/ProgramLogic/Formula/Link.lean` (196 lines)

**Purpose.** Three things in one file: (i) a third party's node fragment, the conjunction, with its
code `Formula.Code.and` declared in the library's namespace; (ii) a second hand-assembled world
whose nodes are the connectives over a type-code signature with `Option`, the handles and the
conjunction; (iii) the instances of the abstract callback of `Client.lean` at the world of the
tests and at this second world, plus three `rfl` readings of quantifier codes and one reading of a
code under the conjunction. The docstring lists these accurately; the title ("Linking the client at
a second world", "Linking by instantiation") uses "linking" for the instantiation of a theorem at a
world, where no linking rule is applied (cross-file finding X6).

Lines: 40 for the fragment (l.20-61), 76 for the second world (l.63-138), 24 for the instances
(l.140-163), 27 for the readings (l.165-191). Setup is three fifths of the file.

**Inventory.**

| line | kind | name | what it says | verdict | why |
|---|---|---|---|---|---|
| 26 | abbrev | `conjunction` | a fragment with one operation and two children | keep | the third party's fragment |
| 33 | def | `conjunctionAlgebra` | its meaning: `vs .left ∧ vs .right`, fitting by `Fits.and` | keep | |
| 38 | abbrev | `Conjunction L` | `AlgebraIn L conjunctionAlgebra` | keep | installation class, as `Handles` |
| 53 | abbrev | `Formula.Code.and` | the code of a conjunction | move | declared in the library namespace from a test (finding 2) |
| 56 | theorem | `Formula.Code.read_and` | `L.eval G (p.and q).form = (L.eval G p.form ∧ L.eval G q.form)` | move | same; no user (census and `grep -rn read_and NoStepIndex`: this line only) |
| 69, 75, 78 | def, abbrev | `optionOps`, `option`, `El` | a type-code signature with one constructor, `Option` | keep | exercises `TyOps` other than `TyOps.none`; the only such in `Tests/ProgramLogic/` |
| 81-96 | inductive, def, abbrev | `NodeSlot`, `nodeParts`, `nodes` | a three-slot node signature by hand | restate | `Signature.single (connectives El) ⊕ₛ Signature.single handles ⊕ₛ Signature.single conjunction` (X2) |
| 99-114 | abbrev | `asks`, `Base`, `GF`, `Raw`, `CallClaim`, `Know` | derived types | keep | `asks`, `Base` repeat `World.asks`, `World.Base` |
| 116-120 | instance | three `FragmentIn … nodes` | slots by hand | remove | found by search with the sum |
| 123 | def | `algebras` | by cases on the slot | restate | `Algebras.single … .sum …` |
| 129 | abbrev | `level` | `Level.ground algebras` | keep | |
| 131-135 | instance | `Connectives level El := ⟨⟨rfl⟩⟩`, `Handles level := ⟨rfl⟩`, `Conjunction level := ⟨rfl⟩` | installations by hand | remove | `inferInstance` with the sum |
| 138 | abbrev | `theory` | `callsTheory level ∅` | keep | |
| 147 | abbrev | `taskCell l` | the cell of tasks written with `World.makeCell` and `World.task` | keep | fixture of l.150 |
| 150 | theorem | `exchange_known` | `Client.exchange_known` at `World`, stated with the world's own codes | keep | pins that `Client.taskCell World.level l` and `World.makeCell …` are the same code (the term is accepted with no conversion) |
| 156 | example | | `Adequate demo σ fun _ => True`, by `Client.exchange_safe World.level World.theory σ` | keep | tests that the instances are found at `World` |
| 160 | theorem | `exchange_safe` | the same proposition, by `Client.exchange_safe level theory σ` | keep (as `example`) | finding 3 |
| 168 | example | | `Code.exists (Ty.list (option .carrier)) p` reads as `∃ xs : List (Option Raw), …` by `rfl` | move | a test of `Model/Formula/Binders.lean` and `Ty.El`; no program-logic content |
| 174 | example | | `Code.forall (option (.arr .carrier .carrier)) p` reads as `∀ f : Option (Raw → Raw), …` | move | as above |
| 180 | example | | `Code.exists Ty.types p` reads as `∃ V : Type, …` | move | as above |
| 185 | def | `handleAndClaim` | `(p.inv N).and ((Code.call a).sep (Code.pure φ))` | keep | the one code that uses the third party's node with the library's |
| 188 | theorem | `read_handleAndClaim` | it reads as `p.handle N ∧ (G a ∗ ⌜φ⌝)` | keep | pins `Code.read` through a third party's node, the handles, the asks and the connectives together |

**Findings.**

1. **major - 76 lines to assemble by hand a world that the library's sums give in about ten, and
   the third copy of that text.** `Link.lean:81-96`, `:116-135`: a slot inductive, a function from slots to
   fragments, three `FragmentIn` instances `⟨.connectives, rfl⟩` …, the algebras by cases, three
   installation instances by `rfl`. `Tests/Model/Formula/Sums.lean:119-151` builds a world with
   three node fragments, one of them a third party's (`guard`), in the present idiom:
   ```lean
   abbrev nodes : Signature.{1} :=
     Signature.single handles ⊕ₛ Signature.single (connectives El) ⊕ₛ Signature.single guard
   abbrev algebras (r : Ordinal.{0}) : Algebras nodes asks Unit GF r nodes :=
     (Algebras.single handlesAlgebra).sum
       ((Algebras.single (connectivesAlgebra El)).sum (.single guardAlgebra))
   example : Handles level := inferInstance
   instance : Connectives level El := ⟨inferInstance⟩
   ```
   Why it matters: the point of this file, a client linked at "a world its author did not know",
   is stronger when that world is built the way a user would build it; as written it tests the
   client against worlds assembled by hand only (`World`, this one, `MixedWorld`). Recommendation: rewrite the second world with the
   sums (V3); it then also tests that the abstract client's `FragmentIn`/`Calls` hypotheses are
   discharged by the instances of `Sum.lean`, which no test of this directory currently does.

2. **minor - a test declares into `NoStepIndex.Formula.Code`.** `Link.lean:45-59`
   (`namespace Formula.Code … abbrev and … theorem read_and`). The README lists it as one of two
   exceptions to "a test declares in `NoStepIndex.Tests.<Directory>.<File>`" (`README.md:508-509`:
   "as the pattern of a third party's fragment, `Formula.Code.and`"). Dot notation on `Code L`
   needs the declaration to be in the namespace of `Code`, so the exception is technically needed
   for `p.and q`; but then `import NoStepIndex.Tests.ProgramLogic.Formula.Link` changes what
   `Code.and` means for every importer, from a file under `Tests/`. If the pattern is meant to be
   shown to users, it is documentation: a worked example under `Examples/` (or the usage document)
   is its place, and `Tests/Model/Formula/Sums.lean` already has a third party's node (`guard`)
   declared in its own namespace. Recommendation: either move the conjunction to an example cited
   by the README as the pattern, or declare `and` in the test's namespace and write
   `Link.and p q` (the test loses nothing).

3. **minor - four declarations prove one proposition.** `Client.exchange_safe` (general),
   `Link.lean:156` (example), `Link.exchange_safe` (l.160) and `MixedLink.lean:29` (example) all
   conclude `Adequate demo σ fun _ => True`, which mentions no world. That is the intended point
   ("its safety names no syntax, knowledge or world"), and as tests of elaboration they are fine,
   but `Link.exchange_safe` should then be an `example` like its neighbours (the documents cite it,
   `two-foundations.md` l.1348; they can cite the file), and `MixedLink.lean` (35 lines) can be the
   third `example` of this section (see the next file).

4. **nit - the readings at l.168-182 test the type codes of the model**, not linking and not the
   program logic; with `Tests/Model/Formula/` they would sit beside the other tests of
   `Binders.lean`. `optionOps` is the only concrete `TyOps` other than
   `TyOps.none` in `Tests/`, `Examples/`, `Limits/` and `HeapLang/` (search:
   `grep -rnE TyOps Tests Examples Limits HeapLang | grep -v TyOps.none`: besides `Link.lean:69`
   only the generic variables of `Client.lean:28, 125` and `Tests/Model/Formula/SmallWorlds.lean:167`),
   so these three examples are the only evidence that an added type constructor works and should
   stay somewhere.

**To verify with Lean.** V3 (the second world by sums; `exchange_known`, `exchange_safe` and the
`rfl` readings must still elaborate).

**Good.** `read_handleAndClaim` is the best single statement in the file: one code through a third
party's node, a handle, an ask and two connectives, read in one step. The world differs from
`World` in the order of the slots and in the type codes, so the instantiation is not a copy.

## 5. `Tests/ProgramLogic/Formula/MixedWorld.lean` (124 lines)

**Purpose.** A fixture with four closing tests: the HeapLang world whose asks are the calls and
the stored updates, at two slots, with one theory; imported by `MixedLink.lean` and
`Integration.lean`. The docstring is accurate. `docs/two-foundations.md` l.1171-1217 quotes the file
("abridged") as the worked case of "what a world writes" when it is assembled by hand, and then
says that a world of sums writes none of these lines; so this file is deliberately the long
construction.

Lines: 74 of world assembly (l.24-97), 21 of tests (four `example`s, l.99-119).

**Inventory.**

| line | kind | name | what it says | verdict | why |
|---|---|---|---|---|---|
| 25-37 | inductive, def, abbrev | `AskSlot`, `askParts`, `asks` | a two-slot ask signature | keep | the documented worked case of the construction by hand |
| 39, 41 | instance | `FragmentIn (calls Exp Val) asks`, `FragmentIn updates asks` | the slots, `⟨.calls, rfl⟩`, `⟨.updates, rfl⟩` | keep | as above |
| 44-62 | abbrev | `U`, `GF`, `WProp`, `Raw`, `Claim`, `CallClaim`, `Know` | the derived types | keep | the text of `World.lean:45-63` with this `asks` |
| 65 | def | `algebras` | handles and connectives at rank 0, by cases on `Bool` | restate | `World.algebrasAt 0` cannot be reused because the algebras are indexed by the ask signature; `stdAlgebras 0` (`HeapLang/Sig/Basic.lean:135`) is generic in it |
| 70-74 | abbrev, instance | `level`, `Handles level`, `Connectives level El` | the level and the node installations by `rfl` | keep / restate | follows `algebras` |
| 77, 82 | def | `validity`, `theory` | the validities at the two slots; the theory | keep | the worked case |
| 84, 86 | instance | `Calls theory ∅ := ⟨⟨rfl⟩⟩`, `Updates theory := ⟨rfl⟩` | the installations, by hand | keep | the worked case; see finding 2 for the guide's sentence |
| 88 | instance | `theory.PreservesFits` | by cases on the slot | keep | the worked case |
| 94, 97 | abbrev | `known`, `wp` | | keep | |
| 100 | example | | at a call claim the validity of the theory is the validity of the calls' family, by `rfl` | keep | pins the dispatch through the hand-written theory; the library's lemma is `Theory.valid_call` |
| 106 | example | | at a stored update it is `level.fupdAt G E₁ E₂ (level.eval G x)`, by `rfl` | keep | the library's lemma is `Theory.valid_storedUpdate` |
| 112, 117 | example | | rank inference for `fupdAt` and `wp` at what is known | keep | the two examples of `World.lean:128-135` at this theory; they pass through the `PreservesFits` instance written at l.88 |

**Findings.**

1. **minor - the "template" is the long way, and the short way has no HeapLang test below the
   interface.** The file is the right place to show the primitive construction once (the document
   quotes it). But two more files repeat it (`World.lean`, `Link.lean`), and the construction that
   the document recommends, sums of single-fragment signatures with `Level.declared`,
   `Theory.declared` or `Validities.single … .sum … .theory`, is tested only without a language
   (`Tests/Model/Formula/Sums.lean`) and inside the interface. Recommendation: keep this file as
   the one hand-assembled world, and say in its docstring that it is assembled by hand on purpose
   and that `Sums.lean` shows the same by instance search; build `World` and the second world of
   `Link.lean` by the sums (V3).

2. **nit - the review guide's sentence about this file can be read as false.**
   `docs/no-step-index-review-guide.md` (table of `Tests/ProgramLogic/Formula/`): "`MixedWorld.lean`
   … The template of a world with two libraries of claims … Instance search finds the
   installations." In the file the installations are written out (`MixedWorld.lean:84-91`):
   ```lean
   instance : Calls (Expr := Exp) theory ∅ := ⟨⟨rfl⟩⟩
   instance : Updates theory := ⟨rfl⟩
   instance : theory.PreservesFits where
     validity_preservesFits
       | .calls => callsValidity_preservesFits level ∅ _
       | .updates => updatesValidity_preservesFits level _
   ```
   What instance search finds is these declared instances, later, in the clients. The sentence
   belongs to `Tests/Model/Formula/Sums.lean`; here it should read "the installations are declared
   by hand, one line each".

3. **nit - `algebras` (l.65) and the two node instances (l.72-74) repeat `World.lean:70-79`** because
   an algebra is indexed by both signatures. With `stdAlgebras` (generic in the signatures) the
   node side of every test world is one line.

**To verify with Lean.** None specific (V3 covers the node side).

**Good.** The two dispatch examples by `rfl` are precise and would fail if the theory's validity
stopped reducing at a slot; the file is short for what it shows, and it is the one world of the
tests in which two libraries of claims meet, which `Integration.lean` then uses with real programs.

## 6. `Tests/ProgramLogic/Formula/MixedLink.lean` (35 lines)

**Purpose.** Two `example`s: the abstract callback of `Client.lean` instantiated at the world of
`MixedWorld.lean`. The docstring is accurate ("by proof terms that never mention them").

**Inventory.**

| line | kind | name | what it says | verdict | why |
|---|---|---|---|---|---|
| 23 | example | | `Client.exchange_known MixedWorld.level MixedWorld.theory l` | merge | third instance of the same theorem; the first two are in `Link.lean:150-161` |
| 29 | example | | `Adequate demo σ fun _ => True` by `Client.exchange_safe MixedWorld.level MixedWorld.theory σ` | merge | the proposition of `Link.lean:156` and `:160` (it names no world) |

**Findings.**

1. **nit - a file of its own for two instantiations.** 35 lines, of which 9 are statements, with
   the module header, the namespaces and two `open`s around them. It exists as a separate file only
   because `Link.lean` does not import `MixedWorld.lean`. What it pins is worth keeping: the
   hypotheses `[FragmentIn (calls Exp Val) A] [Calls T ∅]` of the abstract client are met at a
   theory with a second library, by the hand-written instances of `MixedWorld.lean:39, 84`.
   Recommendation: move the two `example`s to the section "The client at the world of the tests and
   at this world" of `Link.lean` (or to the end of `MixedWorld.lean`, importing `Client`), and
   delete the file.

**Good.** The statement at l.23-25 is written with the client's own codes
(`Client.taskCell MixedWorld.level l`), so nothing of the world is restated.

## 7. `Tests/ProgramLogic/Formula/Integration.lean` (137 lines)

**Purpose.** The calls and the stored updates in one proof with real resources: four claims about
the program `let x := ref #0 in (λ _, !x) #()` that mention each other across the two libraries, a
weakest precondition at what is known, and a closed theorem (`client_safe`: safe from every state,
result `#0`). The docstring describes this accurately but does not mention the last section, "The
limit" (l.118-133), which is the reason for the import of `Limits.Model.UpdateLimit`.

Lines: 30 of programs, codes and claims (l.28-58), 57 of proofs of the claims and the program, 16
of limits. No world is assembled here (it is `MixedWorld`).

**Inventory.**

| line | kind | name | what it says | verdict | why |
|---|---|---|---|---|---|
| 31 | def | `reader l` | `λ _, !#l` | merge | third declaration of this program: `PrivateReader.lean:34` (same text), `Limits/ProgramLogic/PlainNotKnownTask.lean:103` |
| 34 | def | `client` | `let x := ref(#0); (λ _, !x) #()` | keep | |
| 37, 41 | abbrev | `cellCode l`, `isZero v` | the cell as a native leaf; "the value is `#0`" | keep | |
| 45, 48 | abbrev | `loadClaim l`, `wrapperClaim l` | the load returns `#0`; the call of the reader returns `#0` | keep | written with `Code.callClaim` directly (compare `World.callClaim`) |
| 52 | abbrev | `wrapperUpdate l` | the stored update at `⊤ ⊤` whose postcondition asks `wrapperClaim l` | keep | a claim of one library inside a claim of the other |
| 56 | abbrev | `allocator` | `ref(#0)` returns a location whose `wrapperUpdate` is asked | keep | and the other way round |
| 62 | theorem | `load_known` | from the handle of the cell, the load is known; by `theory.known_of_wp` | keep | `Theory.known_of_wp` has no user in the library or the interface: only this file, `ImportReader.lean`, `Formula/Ambient.lean` and two limits |
| 74 | theorem | `wrapper_known` | the reader's call is known, by a β-step and then the known load carried into the generated knowledge (`hG.known_le`, `pwp_of_callClaim rfl`) | keep | one of two uses of `pwp_of_callClaim` (the other: `Positions.lean:53`) |
| 80 | theorem | `wrapperUpdate_known` | `l ↦ #0 ⊢ (wrapperUpdate l).pred known`, by `storedUpdate_intro` and `handle_alloc` | keep | the stored update allocates the invariant that the claim under it needs |
| 85 | theorem | `allocator_known` | the allocation's claim is known from nothing | keep | |
| 100 | theorem | `client_wp` | `⊢ wp ⊤ client fun v => ⌜v = #0⌝` | keep | `Theory.known_wp_wand`, `storedUpdate_elim`, `known_wp` |
| 115 | theorem | `client_safe` | `Adequate client σ (fun v => v = #0)` | keep | closed, with a result |
| 123 | example | | negative: a stored update of `False` is not eliminated at every generated knowledge | move | the instance at this theory of `UpdateLimit.not_storedUpdate_elim_generated`, which is general in the theory and already instantiated in its own file (`Limits/Model/UpdateLimit.lean:72-76`) |
| 129 | example | | negative: `¬ ∀ G, theory.Generated G → ∀ c, G c ⊢ known c` | move | a limit ("a claim of a generated knowledge is not known"); belongs in `Limits/` |

**Findings.**

1. **minor - a section of limits inside a test, and the import of `Limits/` that it costs.**
   `Integration.lean:118-133` ("## The limit"). The first `example` adds nothing to
   `Limits/Model/UpdateLimit.lean`: `not_storedUpdate_elim_generated (T : Theory L) [FragmentIn updates A]`
   is stated for every theory, so its instance at one more theory cannot fail apart from it. The
   second is a statement of its own (that `known` is not above every generated knowledge) and is
   proved here only for `MixedWorld.theory`, by the stored update of `False`; it is a limit of the
   second foundation, which a reader would look for under `Limits/`. Because of this section a test
   imports `Limits.Model.UpdateLimit` (l.4), which itself imports a test
   (`Tests.Model.Formula.UpdateWorld`). Recommendation: move both to `Limits/` (the second stated
   for every theory with the stored updates, next to `not_storedUpdate_elim_generated`; Lean check
   V12), and drop the import.

2. **minor - this is the only place where a stored update is used in the proof of a program, and
   where the claims of two libraries nest in both directions with real resources.** Searches:
   `grep -rlE storedUpdate` over `NoStepIndex` gives, outside the library, `Limits/Model/UpdateLimit.lean`,
   `Tests/Model/Formula/{ThirdParty,UpdateWorld}.lean` (no language), `Tests/Interface/Saved.lean:69-76`
   (one introduction and one elimination, no program) and this file; no file of `Examples/`. So the
   capability "stored updates beside calls" rests on this test. It is not stated at the interface
   although the interface has both fragments (`stdAsks`, `Sig.storedUpdate_intro`,
   `Sig.storedUpdate_elim`, `HeapLang/Sig/Invariants.lean:91-98`): `load_known` and
   `allocator_known` introduce the claims of a bare load and a bare allocation by
   `Theory.known_of_wp`, a rule the interface does not offer (its claims are introduced by a pure
   step of their program). Recommendation: keep; consider a variant at `{S : Sig}` whose claims are
   about closures, as a second case study of the stored updates, or say in the docstring why it is
   below the interface.

3. **nit - `rw [show hl_val(λ _, !#l) = reader l from rfl]`** (l.111): the re-folding idiom of
   `Client.lean:114`; an `abbrev reader` (as `Limits/ProgramLogic/PlainNotKnownTask.lean:103`)
   removes it.

**To verify with Lean.** V12.

**Good.** The most convincing test of the formula layer in the directory: closed by adequacy with a
result, every hypothesis discharged, each of the four claims introduced "at every generated
knowledge" using only `hG.known_le`, and the proof of the program is ten lines.

## 8. `Tests/ProgramLogic/Formula/CellList.lean` (59 lines)

**Purpose.** A code built by recursion on a list (`Code.bigSepL` over the cell of `World.makeCell`),
its meaning by computation, and the replacement judgment `Moves` on it: all its claims are in
positive positions, so it goes from what is known to the plain-known knowledge and to every
generated knowledge with no bridge. The docstring is accurate. Cited by `docs/two-foundations.md`
l.1283 and l.1462-1463.

Lines: 6 of setup, 28 of statements and proofs. No program.

**Inventory.**

| line | kind | name | what it says | verdict | why |
|---|---|---|---|---|---|
| 26 | def | `cells ι ls` | the separating conjunction over `ls` of "`l` holds some `f` with `□ known (ι f)`" | keep | the only `Code.bigSepL` below the interface (the other user is `Tests/Interface/Codes.lean:74`) |
| 29 | theorem | `cells_nil` | its meaning at `[]` is `emp`, by `rfl` | keep | pins computation of `pred` |
| 32 | theorem | `cells_cons` | its meaning at `l :: ls` is `(∃ f, l ↦ f ∗ □ ∀ _ : Unit, G (ι f)) ∗ …`, by `rfl` | keep | the strongest of the three: `pred` reduces through `bigSepL`, `existsData`, `sep`, `box`, `forallData`, `call` |
| 37 | theorem | `cells_read` | `level.eval G (cells ι ls).form = (cells ι ls).pred G`, by `(cells ι ls).read G` | remove | `Code.read` holds for every code; this instance pins nothing |
| 42 | def | `allPositive` | the polarity with every claim positive | keep | a candidate for the library (see finding 2) |
| 44 | theorem | `moves_cells` | `Moves allPositive (cells ι ls).pred` | keep | the only use of `Moves.bigSepL`; also uses `Moves.exists`, `sep`, `const`, `intuitionistically`, `forall`, `claim` |
| 48 | theorem | `withdraw_cells` | the list at what is known gives the list at the plain-known knowledge | keep | the only use of `Formula.Theory.positive` |
| 52 | theorem | `cells_generated` | the list at what is known gives the list at every generated knowledge | keep | the only use of `Formula.Theory.Generated.positive` |

**Findings.**

1. **minor - the two results are monotonicity, and the file does not say that this is the whole
   content of "positive".** `withdraw_cells` and `cells_generated` follow from `known a ⊢ plain a`
   (`Theory.known_plain`) and `known ≤ G` (`Generated.known_le`) by the monotonicity of `∗`, `∃`,
   `□`, `∀`; the test shows that the judgment `Moves` derives them without unfolding the code,
   which is its purpose. As the only test of `Theory.positive` and `Generated.positive` it is fine,
   but it exercises the bridge-free half only; the half with a bridge is in `Decorator.lean`, where
   the bridge is never discharged (see there). Recommendation: say in the docstring that the test
   pins the constructors of `Moves` and that a positive position is monotonicity.

2. **nit - three tests write the same polarities by hand.** `CellList.lean:42`
   `⟨fun _ => True, fun _ => False⟩`, `Knowledge/Replacement.lean:28` `⟨fun _ => False, (· = c)⟩`,
   `:41` `⟨(· = c₁), (· = c₂)⟩`, `Decorator.lean:49`. The library has `Polarity.flip` only
   (`Extensions/Model/Knowledge/Polarity.lean:36`). If replacement stays in the package, the two
   constants "all positive" and "all negative" belong beside `Theory.positive`/`Theory.negative`,
   whose hypotheses they discharge by `fun _ h => h`.

3. **nit - `cells_read`** (l.37-39) is `Code.read` at one code. Remove.

**To verify with Lean.** None.

**Good.** Compact: 59 lines for a recursive code, its equations by `rfl`, and a derivation of
`Moves` that follows the shape of the code constructor by constructor.

## 9. `Tests/ProgramLogic/Formula/Positions.lean` (105 lines)

**Purpose.** The test of the table "Positions" of `docs/two-foundations.md` §5 (l.1375-1386): a
wrapper `indirect l := λ _, (!#l) #()` whose claim follows from the claim of the callback in the
cell, once as a wand between known claims (mixed position, `Theory.mixed_intro`) and once as a wand
between plain weakest preconditions; then the eliminations. The docstring is accurate for the first
two theorems and silent about the other six. The review guide adds "and the converse of the wands
needs a bridge", which no statement of the file says (`grep -n bridge` on the file: nothing); that
limit is `Limits/ProgramLogic/PlainNotKnown.lean`.

Lines: 21 of claims and codes (l.24-44), 55 of statements and proofs. No world assembled (it is
`World`). Nothing is closed by adequacy, and the hypothesis `World.known (callbackClaim f p)` is
never discharged for a concrete callback.

**Inventory.**

| line | kind | name | what it says | verdict | why |
|---|---|---|---|---|---|
| 25 | abbrev | `wandCode a b` | the code of a wand between the asks of two call claims | keep | used by `wandCode_alloc` only |
| 29 | abbrev | `callbackClaim f p` | "`f #()` runs with postcondition `p`" | merge | `World.task` generalised in the postcondition; `Client.unitClaim`, `Decorator.input` are the case `p = True` |
| 33 | def | `indirect l` | `λ _, (!#l) #()` | keep | |
| 36, 39 | abbrev | `wrapperClaim l p`, `success` | the wrapper's claim; the postcondition `True` | keep | |
| 42 | abbrev | `isolated f` | the weakest precondition of `f #()` under the bound `.rank 0`, at the decoder of what is known | keep | the hypothesis of `known_of_isolated` |
| 48 | theorem | `wrapper_known` | `l ↦ f ⊢ known (callback f p) -∗ known (wrapper l p)` | keep | the only use of `Formula.Theory.mixed_intro`; one of two uses of `pwp_of_callClaim`; the only test use of `Theory.valid_of_pure_step` |
| 59 | theorem | `wrapper_wp` | `l ↦ f ⊢ plain (callback f p) -∗ plain (wrapper l p)` | keep | the same program by `gwp_pure_step` and `gwp_load`, no knowledge |
| 68 | theorem | `wrapper_run_plain` | `l ↦ f ⊢ known (callback f p) -∗ plain (wrapper l p)`, from `wrapper_wp` and `known_plain` on the left of the wand | restate (as `example`) | finding 2 |
| 73 | theorem | `wrapper_run_known` | the same statement, from `wrapper_known` and `Theory.mixed_elim .rfl` | restate (as `example`) | finding 2; one of two uses of `Formula.Theory.mixed_elim` |
| 78 | theorem | `known_of_isolated` | a call verified under the least bound (it opens no invariant) gives the known claim | keep | the only use of `Formula.Theory.known_of_fupdLe`, and a real one: `fupdLe_below_dec` with no rank below 0 |
| 84 | theorem | `wrapper_run_isolated` | `(known cb -∗ known wr) ⊢ isolated f -∗ plain wr` | keep | the second use of `Theory.mixed_elim`, with a non-trivial `Q` |
| 89 | theorem | `wandCode_alloc` | from `l ↦ f`, an invariant whose body is the wand between the two asks is allocated | keep | pins that a wand of asks is a storable code and that its meaning is the wand of the known claims by definition; the invariant is never opened |
| 95 | theorem | `wands_of_pt` | the reading of the code `pt l f` at what is known gives both wands | remove | finding 3 |

**Findings.**

1. **major (coverage) - the rules this file tests are the copies at the formula layer; the
   originals on the critical path have no user at all.** The file applies `theory.mixed_intro`
   (`Model/Formula/Theory.lean:105`), `theory.mixed_elim` and `theory.known_of_fupdLe`
   (`ProgramLogic/Formula/Calls.lean:569, 490`). `ProgramLogic/Knowledge/Positions.lean`, which the
   document names as the home of the rules ("they are rules of any family of claims …
   `Claims.negative_elim`, `Claims.mixed_intro`, `Claims.mixed_elim`", `two-foundations.md`
   l.1378-1380), declares seven theorems; five have no use anywhere in `NoStepIndex/`:
   `Claims.known_of_fupdLe` (l.42), `Claims.plain_known_of_fupdLe` (l.52), `Claims.negative_elim`
   (l.63), `Claims.mixed_intro` (l.70), `Claims.mixed_elim` (l.75). Search: for each name,
   `grep -rnE "\b<name>\b" NoStepIndex` with comment lines dropped, then reading each hit to see
   whether the receiver is a `Claims` or a `Theory`: the hits are the declarations themselves, the
   `Theory.*` namesakes in `Calls.lean` and `Theory.lean`, this test (receiver `theory`), and a
   docstring of `Limits/ProgramLogic/NoSameRankImport.lean:8`. The census agrees (0 users each).
   The formula-layer versions are not derived from them: `Theory.mixed_intro` and
   `Theory.mixed_elim` repeat the two-line proofs
   (`wand_intro <| T.known_intro fun G hG => (sep_mono_right (hG.known_le c)).trans (h G hG)`;
   `(wand_mono_left h).trans (wand_mono_right (T.known_plain a))`), and `Claims.negative_elim` is
   `wand_mono_left h`. Three of the five are in the README's "Main theorems"
   (`Claims.mixed_intro`, `Claims.known_of_fupdLe`, `Claims.plain_known_of_fupdLe`; see the table in
   the answers). Why it matters: a file of the critical path whose main statements nothing applies
   is either untested theory or legacy of the design before the formula layer; the owner's
   criterion asks to tell which. Recommendation: either derive the `Theory.*` rules from the
   `Claims.*` ones (then this test covers both), or remove `negative_elim`, `mixed_intro`,
   `mixed_elim` from `ProgramLogic/Knowledge/Positions.lean` and keep the formula-layer ones; in
   either case add a test or drop `Claims.known_of_fupdLe` and `Claims.plain_known_of_fupdLe`.

2. **minor - two named theorems with one statement, kept by an exception of the naming lint.**
   `Positions.lean:68-75`:
   ```lean
   theorem wrapper_run_plain :
       l ↦ f ⊢ World.known (callbackClaim f p) -∗ plain (wrapperClaim l p) := …
   /-- The statement of `wrapper_run_plain`, through claims: the two routes meet at the output. -/
   theorem wrapper_run_known :
       l ↦ f ⊢ World.known (callbackClaim f p) -∗ plain (wrapperClaim l p) := …
   ```
   and `scripts/naming-allow.txt:42-44` ("One statement by the two routes of the table of
   positions"). Neither name is used or cited (`grep -rn wrapper_run_` over `NoStepIndex` and the
   named documents: these two lines and the allow-list). Recommendation: make both `example`s under
   one comment; the two entries of the allow-list go.

3. **minor - `wands_of_pt` is contrived.** `Positions.lean:95-100`: the hypothesis is
   `level.eval World.known (pt l f).form`, rewritten at once to `l ↦ f` by `(pt l f).read`, and the
   conclusion is the conjunction of `wrapper_known` and `wrapper_wp`. It pins nothing that those
   two do not, and the reading of a native leaf is tested in `NativeLeaves.lean`. Remove.

4. **minor - no closed instance.** `wrapper_known` consumes `l ↦ f` and needs a known callback;
   no theorem supplies one (for instance `skip` of `Client.skip_known`) and runs the wrapper under
   adequacy. A ten-line closing (`allocate l with skip; call indirect l`) would turn the file from
   "the rules type-check on a wrapper" into a program proof, and would exercise `mixed_intro`
   where a wand is actually applied.

**To verify with Lean.** None (finding 1 is established by search).

**Good.** `known_of_isolated` is a genuinely interesting use: a weakest precondition under the bound
`.rank 0`, which opens no invariant, is imported as a known claim with a vacuous side condition on
the ranks below; this is the smallest real instance of "introduction from another bound and
decoder", and the statement is easy to read. `wrapper_known` and `wrapper_wp` side by side show the
two proofs of the same step clearly.

## 10. `Tests/ProgramLogic/Formula/Decorator.lean` (189 lines)

**Purpose.** The test of replacement at the formula layer where a claim is in a negative position:
the contract of a decorator, `□ ∀ f, known (input f) -∗ known (decorated m f)`, whose output claim
has an ask in its postcondition; that it moves along a polarity (`moves_contract`); withdraw and
deposit with bridges (`withdraw_wp`, `deposit_wp`); withdraw with the input kept known
(`withdraw_known_input`, `withdraw_run`); and a decorator that satisfies the contract
(`contract_decorate`, `decorate_client`). The docstring is accurate as a list. Cited by
`docs/two-foundations.md` l.1472 (`withdraw_run`).

Lines: about 55 of claims, contracts and abbreviations of weakest preconditions, about 100 of
statements and proofs. No world assembled. Nothing closed by adequacy.

**Inventory.**

| line | kind | name | what it says | verdict | why |
|---|---|---|---|---|---|
| 27 | abbrev | `input f` | the claim "`f #()` runs" (`World.task f #()`) | keep | |
| 30 | abbrev | `returned g` | "`g #()` returns `#42`" | keep | |
| 34 | abbrev | `decorated m f` | "`m f` returns a `g` with the ask of `returned g`" | keep | an ask in a postcondition |
| 38 | abbrev | `contract m G` | `□ ∀ f, G (input f) -∗ G (decorated m f)` | keep | |
| 42 | abbrev | `contractCode m` | its code, with the meaning stated by `Code.stated` | keep | one of the few uses of `Code.stated` below the interface |
| 49 | def | `polarity m` | outputs positive, inputs negative | keep | |
| 52 | theorem | `moves_contract` | the contract moves along that polarity | keep | the only use of `Moves.wand` with a non-trivial polarity at the formula layer, and of `Moves.claim_inject` |
| 57 | theorem | `input_ne_decorated` | an input claim is never an output claim | keep | needed at l.121; a negative fact proved by `cases` on an equation of formulas |
| 67-78 | abbrev | `inputWp`, `decoratedWp`, `returnedWp`, `contractWp` | the plain weakest preconditions and the contract between them | keep | |
| 80, 83 | theorem | `plain_input`, `plain_decorated` | `plain (input f) = inputWp f`, `plain (decorated m f) = decoratedWp m f` | keep | instances of `Theory.plain_callClaim` |
| 86 | theorem | `contract_plain` | the contract at the plain-known knowledge is `contractWp m` | keep | pins `Theory.plainKnown_inject` under `simp` |
| 90 | theorem | `withdraw_wp` | *if* `∀ f, inputWp f ⊢ known (input f)` then `contract m known ⊢ contractWp m` | remove / restate | finding 1: the hypothesis is refuted in the package |
| 99 | theorem | `deposit_wp` | *if* `∀ f, decoratedWp m f ⊢ known (decorated m f)` then `contractWp m ⊢ contract m known` | remove / restate | finding 1: the hypothesis holds only when every output claim is known from nothing |
| 112 | def | `outputsWp m a` | a classical `if`: the plain weakest precondition at the outputs, the known claim elsewhere | remove | finding 2 |
| 116 | abbrev | `contractKnownInput m` | `□ ∀ f, known (input f) -∗ decoratedWp m f` | keep | |
| 119 | theorem | `withdraw_known_input` | `contract m known ⊢ contractKnownInput m` | restate | finding 2: it is `known_plain` on the right of a wand |
| 134, 137 | abbrev, theorem | `contractRun`, `withdraw_run` | then the returned call is run to `#42` | keep | the "second move, after the run" that the document cites |
| 145, 148 | def, abbrev | `decorate`, `wrapped f` | `λ f, λ _, f #(); #42` and the closure it returns | keep | |
| 150 | theorem | `returned_known` | `known (input f) ⊢ known (returned (wrapped f))` | keep | the only use of `pwp_of_callClaim_wand` |
| 164 | theorem | `decorated_known` | `known (input f) ⊢ known (decorated decorate f)` | keep | a claim whose postcondition asks another claim, introduced by a pure step |
| 172 | theorem | `contract_decorate` | `⊢ contract decorate known` | keep | |
| 178 | theorem | `decorate_client` | a client with `R ⊢ known (input f)` runs `decorate f` and the result returns `#42` | keep | honest hypothesis (the provider of the input); could be closed at `f := skip` |

**Findings.**

1. **major - the two theorems that apply `Theory.withdraw` and `Theory.deposit` with a bridge are
   vacuous: the package itself refutes the bridge of the first and trivialises that of the
   second.** `Decorator.lean:90-91`:
   ```lean
   theorem withdraw_wp (m : Val) (bridge : ∀ f, inputWp f ⊢ World.known (input f)) :
       contract m World.known ⊢ contractWp m := by
   ```
   `inputWp f` is `plain (input f)` (`plain_input`, l.80) and `input f` is `task f #()` (l.27).
   `Limits/ProgramLogic/PlainNotKnownTask.lean:140` proves, in the same world,
   ```lean
   theorem not_known_of_plain : ¬(plain (readTask l) ⊢ World.known (readTask l))
   ```
   with `readTask l := task (reader l) hl_val(#())` (l.106 there), that is `input (reader l)`. So
   `bridge` is false at `f := λ _, !#l`, no proof can ever supply it, and `withdraw_wp` holds for
   the wrong reason. For `deposit_wp` (l.99-101) the hypothesis is
   `∀ f, decoratedWp m f ⊢ World.known (decorated m f)`, a bridge at a full-mask call claim; by
   `PlainNotKnownTask.plain_entails_iff` (l.63 there; `task_entails_iff` is its instance at tasks)
   such a bridge holds exactly when `⊢ World.known (decorated m f)`, in which case the conclusion
   is trivial. These two are the only applications in the package of `Theory.withdraw_inject` and
   `Theory.deposit_inject`, hence of the README main theorems `Formula.Theory.withdraw` and
   `Formula.Theory.deposit` with a non-empty set of claims that need a bridge (the other
   applications, `Theory.positive` in `CellList.lean:50` and `Claims.negative`/`positive` in
   `Knowledge/Replacement.lean`, discharge the bridge by `False.elim`; search:
   `grep -rnE "bridge" NoStepIndex`, which shows a bridge only as a hypothesis or in a docstring,
   never as a proved statement). Why it matters: a reviewer who opens the test of a main theorem
   finds a statement whose hypothesis the `Limits/` directory disproves; and it raises the question
   whether `withdraw`/`deposit` with bridges have any instance that is not monotonicity. The
   documents do say "the bridges are hypotheses" and "there is no bridge in general"
   (`two-foundations.md` l.1469, l.1562; l.1415 says a bridge "holds in special cases"), but not that at the full mask a bridge is exactly a claim
   known from nothing, which makes every bridged instance at such claims degenerate.
   Recommendation: delete `withdraw_wp` and `deposit_wp`, or keep them as `example`s whose comment
   says that the hypothesis is refuted for some `f` (citing `not_known_of_plain`) and that only the
   shape of the rule is shown; and decide at the level of the theory whether `Theory.withdraw` and
   `Theory.deposit` (and `Claims.withdraw`, `Claims.deposit`) are main theorems. Lean checks V1 (the
   refutation) and V1b (the equivalence for `deposit_wp`).

2. **minor - the one bridge-free withdrawal is `known_plain` under a wand, proved through a
   classical case split.** `Decorator.lean:110-131`: to keep the inputs known the test defines
   ```lean
   open Classical in
   def outputsWp (m : Val) (a : CallClaim) : WProp :=
     if (polarity m).pos a then plain a else World.known a
   ```
   and applies `Moves.to_replaceLocal (H := outputsWp m)`, with `input_ne_decorated` to evaluate
   the `if`. The statement, `□ (∀ f, known (input f) -∗ known (decorated m f)) ⊢
   □ (∀ f, known (input f) -∗ decoratedWp m f)`, is the monotonicity of `□`, `∀` and the right of a
   wand applied to `Theory.known_plain` and `plain_decorated` (three lines, V13). As a test of
   `Moves.to_replaceLocal` at a replacement other than `plainKnown` it is legitimate, but then its
   docstring should say that the direct proof is monotonicity and that the test exists to exercise
   `to_replaceLocal`; as an illustration of what replacement buys, it shows the opposite.

3. **minor - nothing is closed.** `decorate_client` (l.178) has the hypothesis
   `provider : R ⊢ World.known (input f)`, which is reasonable, but no instance is given; with
   `f := skip`-like input (`Client.skip_known`, or `Limits/ProgramLogic/PlainNotKnown.skip_known`)
   and `pwp_adequacy_heap` the file would end in `Adequate (decorate skip #()) σ (· = #42)`-style
   statement and the contract would be seen to be usable.

**To verify with Lean.** V1, V1b, V13.

**Good.** The program part (l.142-184) is a good small test of a claim returned by a claim: the
postcondition of `decorated m f` asks `returned g`, both are introduced by one pure step each, and
the client runs the result through `withdraw_run`, "a second move, after the run". `moves_contract`
is four lines and shows the flipped polarity on the left of the wand exactly as the rule says.

## 11. `Tests/ProgramLogic/Formula/PrivateReader.lean` (78 lines)

**Purpose.** A fixture written as a small library: the reader `λ _, !l` of a cell kept under a
native invariant of rank 0, specified with no formula language, for any label family `U` with
native labels and any interpretation `D` that reads them, under any bound that contains rank 0.
`ImportReader.lean` is its only importer. The docstring is accurate ("proved with no formula, at
labels `U` it does not choose").

Lines: 22 of definitions, 18 of the two statements and proofs.

**Inventory.**

| line | kind | name | what it says | verdict | why |
|---|---|---|---|---|---|
| 26, 30 | abbrev | `WProp U`, `Interp U` | propositions and interpretations over labels `U`, at the base `HeapBase Unit` | keep | |
| 34 | def | `reader l` | `λ _, !#l` | merge | declared three times (`Integration.lean:31`, `Limits/ProgramLogic/PlainNotKnownTask.lean:103`) |
| 37 | abbrev | `readCall l` | `reader l #()` | keep | |
| 40 | def | `Answer v` | `v = #42` | keep | |
| 46, 49 | abbrev | `body U l`, `cellInv U l` | `l ↦ #42`; the native invariant `invP ⊤ (body U l)` | keep | |
| 55 | theorem | `cellInv_alloc` | `body U l ⊢ fupd β (dec D) E E (cellInv U l)` | keep | `invP_alloc` at this body; used once (`ImportReader.lean:108`) |
| 59 | theorem | `read` | `cellInv U l ⊢ pwp β (dec D) ∅ ⊥ ⊤ (readCall l) (fun v => ⌜Answer v⌝)` | keep | the library's specification, general in `U`, `D`, `β` |

**Findings.**

1. **minor - a fixture, not a test, and it could be shorter by being more general.** Nothing in
   the file fails on its own account that `Tests/HeapLang/` or `HeapLangBasic.lean` would not
   catch (`wp_rec`, `invP_acc`, `gwp_load`). Its role is to be "a third party's library that knows
   no formula", and for that role the base `HeapBase Unit` and the ghost state `Over U RegF` are
   fixed without need (`WProp U := iProp (HeapBase Unit) (Over U RegF)`, l.26-27): the statement
   uses only `[HeapLangIn B]`-style facts and `[InvIn GF U]`, as `Nested.lean` shows for a general
   world. Recommendation: either state it over `{B} [HeapLangIn B] {GF} [InvIn GF U]` (then it is
   also evidence that a library written without the formula layer is used in a formula world with
   other ghost state), or fold it into `ImportReader.lean` as its first section; a separate file
   is justified only if the library is to look independent.

2. **nit - the mask of the private invariant is `⊤`** (`invP ⊤ (body U l)`, l.50), so a client that
   holds the handle can open nothing else while the reader runs; `HiddenLibrary.lean` shows the
   same pattern with namespaces chosen properly. As a fixture this is harmless; as the "library
   with a private invariant" that the documents cite, a namespace would be the realistic choice.

**Good.** The statement of `read` is the right interface for an import: it quantifies over the
interpretation, so the importer can use it at every generated knowledge (`known_of_cellInv`) and at
what is known (`main_wp`).

## 12. `Tests/ProgramLogic/Formula/ImportReader.lean` (140 lines)

**Purpose.** The test of `Level.Above.import_plain` (README main theorem): a weakest precondition
at the level of rank 0, at what is known, becomes a known claim of the theory of the level of rank
1, is stored there in a cell beside the cell's content, and is run; closed by adequacy
(`main_safe : Adequate main σ Answer`). The docstring is accurate. The file is also a fixture: its
`theoryAt`, `level1`, `above`, `theory1` are stated for any ambient `J` only because
`Formula/Ambient.lean` reuses them.

Lines: 26 of levels and theories (l.38-63), 75 of statements and proofs.

**Inventory.**

| line | kind | name | what it says | verdict | why |
|---|---|---|---|---|---|
| 28, 31 | abbrev | `ok`, `readClaim f` | the postcondition `⌜Answer v⌝`; the claim "`f #()` returns `#42`" | keep | |
| 34 | theorem | `known_of_cellInv` | `cellInv U l ⊢ known (readClaim (reader l))`, by `known_of_wp` and `PrivateReader.read` at every `level.interp G` | keep | no user; shows that this library needs no import to be known at its own level (finding 1) |
| 41 | abbrev | `theoryAt J` | `callsTheory level J` | keep | `World.theory` is `theoryAt ∅` |
| 45 | abbrev | `level1 J` | the level of rank 1 above `level` at what `theoryAt J` knows | keep | `NativeLeaves.levelTwo` is the same construction at rank 2 and `J = ∅` |
| 49 | instance | `Connectives (level1 J) El := ⟨⟨rfl⟩⟩` | installation by hand at the level above | restate | `Level.above_algebraIn` (`Extensions/Model/Formula/Above.lean:91`) is the instance that should give it by search |
| 53 | theorem | `above J` | `level.Above (theoryAt J).known (level1 J)` | keep | `Theory.above_above` |
| 58, 63 | abbrev | `theory1 J`, `wp1` | the calls' theory at the level above; its weakest precondition at `J = ∅` | keep | |
| 68, 74 | abbrev | `readerCellCode l`, `readerCellInv l` | a cell at rank 1 holding `f` beside `□` the ask of the promoted claim of `f` | keep | the only use of `Level.promoteCall` in a code |
| 76 | theorem | `readerCellInv_alloc` | from `l ↦ f ∗ □ wp ⊤ (f #()) ok` the cell's invariant is allocated at rank 1 | keep | applies `import_plain` (l.86) for an arbitrary `f` given only its weakest precondition at what is known |
| 89 | theorem | `readerCellInv_wp` | the content of the cell is run at the level above | keep | `Level.Above.known_wp` |
| 104 | theorem | `cellInv_alloc_above` | the private invariant of rank 0 is allocated under the bound of the level above | keep | |
| 113-134 | def, theorem | `main`, `main_wp`, `main_safe` | the closed program returns `#42` | keep | closed |

**Findings.**

1. **minor - the docstring does not say why the import is needed here, and the first theorem
   suggests it is not.** `known_of_cellInv` (l.34-36) makes the reader's claim known at rank 0 with
   no import, because `PrivateReader.read` is proved at every interpretation. The import earns its
   keep at `readerCellInv_alloc` (l.76-87), whose hypothesis is `□ wp ⊤ hl(&f #()) ok` for an
   arbitrary `f`: a weakest precondition at what is known only, which `known_of_wp` cannot use and
   `Limits/ProgramLogic/NoSameRankImport.lean` shows cannot be turned into a claim at the same
   rank. That is the point of the test and it is convincing, but a reader has to work it out.
   Recommendation: two sentences in the docstring (what `known_of_cellInv` shows; why the cell of
   an arbitrary `f` needs the level above), or remove `known_of_cellInv`.

2. **minor - `import_plain` is applied only with equal ambient specifications.**
   `ImportReader.lean:86` `(above ∅).import_plain (theory1 ∅) (CallSpec.le_refl _) _ _ _` and
   `Formula/Ambient.lean:73` (again `CallSpec.le_refl _`). The hypothesis `hJ : J ≤ J'` of
   `import_plain` (`Extensions/ProgramLogic/Formula/Import.lean:95`) is never used at a strict
   inclusion; `import_plain_triple`, `known_wp_triple`, `known_wp_wand` and `known_wp_wand_triple`
   of the same file have no use outside it (census: 0 users for `Level.Above.known_wp_wand`;
   `grep -rnE "known_wp_wand" NoStepIndex` gives, for the receiver `Level.Above`, the declarations
   only).

3. **nit - a third hand-written installation** (`instance … : Connectives (level1 J) El := ⟨⟨rfl⟩⟩`,
   l.49-51). `Extensions/Model/Formula/Above.lean:91-93` declares
   `instance Level.above_algebraIn … [h : AlgebraOf algs alg] : AlgebraIn (L.above G₀ hG₀ algs) alg`,
   which is there to make this search succeed when the algebras are a declared family; with
   `algebrasAt` by cases on `Bool` (`World.lean:70`) there is no `AlgebraOf` instance, so the test
   falls back to `rfl`. Another consequence of World finding 1; with `stdAlgebras` the instance
   should be `⟨inferInstance⟩` (V3).

4. **nit - the fixture half** (`theoryAt`, `level1`, `above`, `theory1` for any `J`) serves
   `Formula/Ambient.lean`; in this file `J` is always `∅`. If the worlds are regrouped (X2) these
   four declarations belong with the world, beside `NativeLeaves.levelTwo`.

**To verify with Lean.** V3 (for the instance at l.49).

**Good.** Closed by adequacy with a result (`#42`); the import is used for an arbitrary stored
function, which is the case the same-rank limit forbids; the invariant of the lower rank is
allocated under the bound of the level above (`cellInv_alloc_above`), which shows that the two
ranks live in one world.

## 13. `Tests/ProgramLogic/Formula/Ambient.lean` (168 lines)

**Purpose.** The formula layer against a non-empty ambient call specification, and the two imports
by the level above with such a specification: the stored program `twice f` of
`Knowledge/Ambient.lean`, known in the theory `callsTheory level (incrSpec f)`, kept in a cell, run
at the level of rank 1 (`call_above`, `main_safe`), and imported as a known claim above against the
empty specification because each ambient call is a run of a claim known above
(`twice_known_above`, `twice_safe`). The docstring is accurate. Two closed theorems.

Lines: about 10 of setup (`ambient`, its instance, the claims), about 120 of statements and proofs.
The levels and theories come from `ImportReader.lean` (`theoryAt`, `level1`, `above`, `theory1`),
the programs and three lemmas from `Knowledge/Ambient.lean`.

**Inventory.**

| line | kind | name | what it says | verdict | why |
|---|---|---|---|---|---|
| 30 | abbrev | `ambient f` | `incrSpec f` at the world's types | keep | |
| 32 | instance | `ambient_preservesFits` | this specification preserves fitting at every rank | generalize, move | finding 1: the only instance of `CallSpec.PreservesFits` for a specification that is not `∅` or a union |
| 37, 40 | abbrev | `plusTwo n v`, `addTwo g n` | "the value is `#(n+2)`"; the claim "`g #n` returns `#(n+2)`" | keep | written with `Code.callClaim` directly |
| 42 | theorem | `twice_known` | the claims of `twice f` are known in the theory against `ambient f` | keep | `Theory.known_of_wp` with the proof `twice_spec` of the claims layer, reused unchanged |
| 47 | abbrev | `cell l` | `makeCell l Int addTwo` | keep | a cell whose stored claims are indexed by `Int` |
| 49 | theorem | `read_wp` | the content of the cell, called at `#n`, returns `#(n+2)` | keep | |
| 69 | theorem | `call_above` | the same at the level above | restate | finding 2: import followed at once by elimination |
| 76 | theorem | `cell_alloc_above` | the cell's invariant of rank 0 is allocated under the bound of the level above | keep | `Level.Above.fupdLe … .fupd_le`, a README main theorem used as stated |
| 92-116 | def, theorem | `main`, `main_wp`, `main_closed`, `main_safe` | `let l := ref (twice f); (!l) #0` returns `#2` once `incr` implements `f` | keep | closed; the third use of `CallSpec.pwp_close` in the tests (X5) |
| 122 | abbrev | `closedTheory` | the calls' theory at the level above against `∅` | keep | |
| 126, 130 | abbrev, theorem | `incrClaim n`, `incr_known` | above, the claim "`incr #n` returns `#(n+1)`" at the empty mask is known | keep | uses `Knowledge.Ambient.incr_wp` |
| 134 | theorem | `ambient_le` | every call of `ambient incr` is a run of a claim known above | keep | the only use of `Theory.knownRuns_spec_of_known` |
| 148 | theorem | `twice_known_above` | so the claim of `twice incr`, known below against `ambient incr`, is known above against `∅` | keep | the only use of `Level.Above.import_known` (README main theorem) |
| 155, 161 | theorem | `twice_above`, `twice_safe` | hence `twice incr #n` is safe and returns `#(n+2)`, with no closing | keep | closed |

**Findings.**

1. **major (library content in a test) - the only way to give a formula theory a non-empty ambient
   specification passes through an instance proved in this test.**
   `Formula/Ambient.lean:32-34`:
   ```lean
   instance ambient_preservesFits (f : Val) (b : Ordinal.{0}) : (ambient f).PreservesFits b where
     fits _ _ _ _ _ ha := Fits.exists fun _ => (fits_emp _).sep
       ((fits_pure _ _).sep (Fits.forall fun _ => (fits_pure _ _).wand (ha _)))
   ```
   `callsTheory L J` needs `J.PreservesFits` for its knowledge to fit (it is asked by
   `ImportReader.level1`, l.45). The library declares the class and two instances,
   `CallSpec.PreservesFits.empty` and `.union` (`ProgramLogic/WeakestPre/Fits.lean:51-57`), and none
   for `CallSpec.triples`, the constructor with which every specification of the tests is written
   (search: `grep -rnE "PreservesFits" ProgramLogic Extensions Model/Formula HeapLang` restricted to
   `class|instance|theorem`). The proof above uses nothing of `incrSpec` but that its precondition
   (`emp`) and its postcondition (a pure fact) fit. Why it matters: "a theory of the calls against
   an ambient specification `J`" is a stated capability of `ProgramLogic/Formula/Calls.lean`
   (`callsValidity L J`, `Calls T J`), and without this lemma no user can instantiate it at any `J`
   but `∅`; all other theories in the package, the interface included, are against `∅` (search:
   `grep -rnE "callsTheory|callsValidity " NoStepIndex`: `World.lean:82`, `Link.lean:138`,
   `MixedWorld.lean:78`, `HeapLang/Sig/Basic.lean:144` at `∅`; only `ImportReader.lean:42, 60` at a
   variable `J`, instantiated here). Recommendation: state it in the library for
   `CallSpec.triples P e E Φ` under `∀ i, Fits b (P i)` and `∀ i v, Fits b (Φ i v)` (V14) and derive
   this instance.

2. **minor - `call_above` imports a claim and eliminates it in the same line; it is the
   monotonicity of the weakest precondition along `Level.Above.fupdLe`.**
   `Formula/Ambient.lean:72-74`:
   ```lean
   (read_wp f l n).trans <|
     ((above (ambient f)).import_plain (theory1 (ambient f)) (CallSpec.le_refl _) ⊤ _
       (plusTwo n)).trans ((above (ambient f)).known_wp (theory1 (ambient f)) _ _ _)
   ```
   The claim made known by `import_plain` is consumed at once by `Level.Above.known_wp`, so nothing
   is stored or shared as a claim; `pwp_mono_fupdLe` (`ProgramLogic/WeakestPre/Simulation.lean:76`)
   with `(above (ambient f)).fupdLe _` should give the statement directly (V15), as
   `cell_alloc_above` does for the masked update two theorems later. As a test that `import_plain`
   elaborates with `J ≠ ∅` it is fine; as the application of a main theorem it is contrived, and
   the convincing one is `ImportReader.readerCellInv_alloc`, where the imported claim is stored.
   Recommendation: either say so in a comment, or make the test store the imported claim (a cell
   of rank 1 holding the promoted claim, as in `ImportReader.lean:68-71`).

3. **minor - the program does not need the level above.** `main` (l.92) could be verified in
   `theoryAt (ambient f)` at rank 0 from `read_wp` and the allocation of the cell, and closed by
   `CallSpec.pwp_close incr_step` there. The level above is in the proof because the file is about
   the import, which is legitimate, but it means that `main_safe` is not evidence that the import
   is needed. `twice_safe` (l.161) is: its weakest precondition is against `∅` and no closing rule
   is applied, only `import_known`.

**To verify with Lean.** V14, V15.

**Good.** The fourth section is the clearest demonstration in the package of what the second
import is for: a claim known against an ambient specification becomes a claim known against no
specification, one rank up, because the ambient calls are themselves claims known there
(`ambient_le`), and the result is closed by plain adequacy with no linking rule. The proofs of the
claims layer (`twice_spec`, `incr_wp`, `incr_step`) are reused unchanged, which shows that the two
layers share the weakest precondition.

---

# Part II. `Tests/ProgramLogic/Knowledge/` (8 files, 1,062 lines)

These files use `Claims` (`ProgramLogic/Knowledge/`) directly: a family of claims is a structure
written by hand (decoder, mask, expression, pre- and postcondition), with no formula. A fact that
frames all eight sections, established by search and stated once here: **outside these eight files,
two limits (`Limits/ProgramLogic/LinkingLimit.lean`, `UnguardedImport.lean`), one extension
(`Extensions/ProgramLogic/Knowledge/Replacement.lean`) and the unused `callsView_known`
(`ProgramLogic/Formula/CallsAlone.lean:69`), nothing in the package uses the "known" half of
`Claims`** (`Claims.Generated`, `Claims.known`, `Claims.known_intro*`, `known_cofix*`,
`known_plain`, `known_consequence`, `known_le_known`, `known_of_plain`, `tknown*`,
`AtRank.fits_known`, `AtRank.fits_tknown`). The formula layer, the interface, the libraries and the
case studies go through `Formula.Theory.known` and use from `Claims` only `valid`, `tvalid`,
`Consistent`, `licence`, `runOne`, `gwp_run*`, `valid_of_*`, `valid_consequence`,
`AtRank.fits_valid` and `AtRank.fits_tvalid`. The search is described under cross-file finding X1;
`docs/no-step-index-interface.md` l.953 says the same in its own words ("`Tests/ProgramLogic/Knowledge/`,
reduced to the rules they are the last user of"). So these tests are the only evidence for that
half of the API, and whether they stay depends on whether that half stays.

## 14. `Tests/ProgramLogic/Knowledge/StoredTask.lean` (145 lines)

**Purpose.** Claims at a rank of the tower, with a label family of its own (the heap cells, no
native label) and a decoder that reads the knowledge: a task is the claim "`t #()` runs" known
under the bound `.rank (succ r)`; it fits at `succ r`; Landin's knot and a task that stores itself
are tasks given the handle of the cell. The docstring is accurate, with two reservations: the
title ("A task stored in the invariant it opens") is not carried out, since no theorem allocates
the invariant (finding 2), and "the handle of the cell does not fit at `r` (`floor_cellInv`)" is a
restated limit (finding 3). The module docstring starts on l.7 directly after the last import,
with no blank line (every other file has one). The file is also the fixture of
`KnotFactorial.lean` (`CellU`, `CellGF`, `Base`, `WProp`, `cellInv`, `cellInv_acc`), and
`docs/two-foundations.md` l.183 cites `CellU` as an example of "a family of its own, with no native
label".

Lines: 62 of setting (labels, ghost state, decoder and its `DecBelow`, the family of claims and
its `AtRank`), 54 of statements and proofs about programs.

**Inventory.**

| line | kind | name | what it says | verdict | why |
|---|---|---|---|---|---|
| 26 | inductive | `CellU` | the labels of every rank: `cell l` | keep | cited by the document |
| 31-37 | abbrev | `CellGF`, `Base`, `WProp` | the world | keep | |
| 40 | abbrev | `cellInterp G` | the label `cell l` reads as `∃ t, l ↦ t ∗ □ G t` | merge | the same decoder is written again in `KnotFactorial.lean:34` (with an argument) and `Callback.lean:50-57` (finding 4) |
| 43 | theorem | `cellInterp_decBelow` | at a knowledge that fits at `b`, this decoder fits below `b` | keep | pins `DecBelow.dec_of_fits` |
| 50 | abbrev | `cellInv N r l` | `invAt N r (CellU.cell l)` | keep | |
| 55 | theorem | `cellInv_acc` | the invariant opens to the reading of the cell at any decoder | keep | `invAt_acc` restated at the label; used at l.97, 131 and in `KnotFactorial` |
| 61 | theorem | `floor_cellInv` | `floor r (cellInv N r l) ⊢ False` | remove | finding 3 |
| 67 | abbrev | `tasks` | the family of claims: `t ↦` "`t #()` at `⊤`, from and to `True`", decoder `dec (cellInterp G)` | keep | |
| 74 | theorem | `tasks_atRank b` | the family is at every rank | restate | finding 1: two fields repeat the library's instance |
| 82 | def | `isTask r t` | `tasks.known (.rank (succ r)) ∅ t` | keep | |
| 84 | theorem | `fits_isTask` | a task of rank `r` fits at `succ r` | keep | the point of the file; `Claims.AtRank.fits_known` is used only by tests: here, `Callback.lean:139` and `CallbackDecoder.lean:58` |
| 89 | theorem | `gwp_run_cell_of` | if every `G t` runs `t #()`, the content of the cell runs | keep | |
| 107 | theorem | `gwp_run_cell` | so it does when the licence of `G` is among the calls | keep | pins `Claims.gwp_run_post` |
| 116, 119 | def | `knot l`, `storeSelf l` | `λ _, (!#l) #()`; `rec f _ := #l ← f` | merge | `Examples/StoredTask.lean:31, 35` declares the same two programs (`storeSelf`, `callCell`) |
| 121 | theorem | `knot_isTask` | given the handle, the knot is a task | keep | `Claims.known_intro_pure_step`; interface twin `Examples.StoredTask.callCell_known` |
| 127 | theorem | `storeSelf_isTask` | given the handle, `storeSelf l` is a task, by coinduction for one claim | keep | `Claims.known_cofix_pure_step`; interface twin `Examples.StoredTask.storeSelf_known` |

**Findings.**

1. **minor - the program parameters are re-proved by hand in three files; the library has the
   instance.** `StoredTask.lean:78-79`, `Callback.lean:78-79`, `KnotFactorial.lean:71-72`, the same
   two lines:
   ```lean
   fits_stateInterp σ := fits_heapInterp (H := HeapLang.HeapF) b σ.heap
   fits_forkPost _ := fits_true b
   ```
   `HeapLang/Basic.lean:40-42` declares `instance heapLangProgramRank : ProgramRank B GF State Val
   Rank.zero` with exactly these two fields, and `ProgramRank.mono` (`ProgramLogic/WeakestPre/Fits.lean:80`)
   lifts it; the formula layer writes `toProgramRank := ProgramRank.mono ‹_› hs.le`
   (`ProgramLogic/Formula/WeakestPre.lean:74`). Recommendation:
   `toProgramRank := ProgramRank.mono heapLangProgramRank (Rank.zero_le b)` in the three files
   (V5), or a library constructor of `Claims.AtRank` from an instance of `ProgramRank`.

2. **major - the title's story is not completed: no theorem of the file allocates the cell or
   ends in a closed statement.** Both `knot_isTask` and `storeSelf_isTask` (l.121-140) have the
   hypothesis `cellInv N r l`, and the file never shows that this handle can exist together with
   a task in the cell: allocating it needs `∃ t, l ↦ t ∗ □ isTask r t` at the decoder
   `dec (cellInterp (tasks.known …))`, and for `storeSelf l` or the knot as the first content the
   handle itself is needed (the circularity that `invAt_alloc_self` resolves; `KnotFactorial.lean:46`
   does it for its own decoder). So the statement that gives the file its name, a task stored in
   the invariant that it opens, is shown only as "given the handle, the claim is known". The
   interface case study closes the same two tasks: `Examples/StoredTask.lean:48-134`
   (`storeSelf_known`, `callCell_known`, `mainPar_adequate`), on the same programs. What the test
   has and the case study has not: a label family of its own with no native label, a decoder that
   is not a formula's, the bound `.rank (succ r)` at every `r`, and `fits_isTask`. Recommendation:
   keep the setting and `fits_isTask` (they are what cannot be said at the interface), add the
   allocation and a closed theorem at `r := 0` (about fifteen lines, by `invAt_alloc_self` and
   `pwp_adequacy_heap`), or else say in the docstring that the tasks are closed in
   `Examples/StoredTask.lean` and reduce the file to the setting.

3. **minor - a restated limit, and an import of `Limits/` for it.** `StoredTask.lean:61-62`:
   ```lean
   theorem floor_cellInv : floor r (cellInv N r l) ⊢ iprop(False) :=
     Limits.Model.FloorHandle.floor_invAt
   ```
   `floor_invAt` is stated for every label family and every label (`Limits/Model/FloorHandle.lean:35`),
   so this instance cannot fail apart from it; it has no user (census; `grep -rn floor_cellInv`
   gives this line and the docstring). It is the only reason for the import at l.6. Remove it and
   cite `Limits.Model.FloorHandle.floor_invAt` in the docstring.

4. **minor - the same decoder three times.** "The label of a cell reads as: the cell holds a value
   with a persistent claim at the knowledge" is `StoredTask.cellInterp` (l.40-41),
   `KnotFactorial.cellInterp` (l.34-35, the claim takes an argument and a result) and
   `Callback.cellInterp` (l.53, through `body`), each with its own proof of `DecBelow`
   (`StoredTask.lean:43-47`, `KnotFactorial.lean:37-42`, `Callback.lean:61-64`). The formula layer
   exists to make this definition unnecessary (the cell is the code `∃ f, l ↦ f ∗ □ known(…)`); at
   the claims layer a single parametrised definition (a cell holding a value `t` with `□ P G t`)
   would serve the three files.

5. **nit - no blank line between the imports and the module docstring** (l.6-7).

**To verify with Lean.** V5.

**Good.** `fits_isTask` is one line and says the thing that the second foundation needs from the
first: what is known under `.rank (succ r)` fits at `succ r`. `storeSelf_isTask` shows coinduction
for one claim in ten lines with no auxiliary lemma.

## 15. `Tests/ProgramLogic/Knowledge/KnotFactorial.lean` (191 lines)

**Purpose.** The test of total claims at the claims layer (`Claims.tknown`, `tknown_intro`,
`tknown_total`, `AtRank.fits_tknown`): the factorial tied through a heap cell, each claim
`(f, n)` running only claims with a smaller argument; the closed program terminates
(`main_total`). The docstring is accurate.

Lines: about 55 of setting (the decoder of the cell and its `DecBelow`, `cellInv_alloc_self`, the
family and its `AtRank`, the order), about 80 of statements and proofs about programs.

**Inventory.**

| line | kind | name | what it says | verdict | why |
|---|---|---|---|---|---|
| 25, 29 | def, theorem | `factorial`, `factorial_succ` | the factorial on `Nat` | merge | `Examples/LandinsKnot.lean:27` declares the same function |
| 34 | abbrev | `cellInterp G` | the cell holds `f` with `□ ∀ n, G (f, n)` | merge | the decoder of `StoredTask.lean:40` with an argument (StoredTask finding 4) |
| 37 | theorem | `cellInterp_decBelow` | it fits below `b` at a knowledge that fits | keep | |
| 46 | theorem | `cellInv_alloc_self` | the cell's invariant is allocated with its own handle available to the body | keep | the only use of `invAt_alloc_self` in `Tests/ProgramLogic/` (the formula layer has `Code.handle_alloc_self`) |
| 60 | abbrev | `factClaims` | the family: `(f, n) ↦` "`f #n` returns `#(factorial n)`" | keep | |
| 67 | theorem | `factClaims_atRank` | the family is at every rank | restate | the two repeated fields (StoredTask finding 1) |
| 77, 79 | def, theorem | `fact l`, `fact_def` | the factorial through the cell; its unfolding by `rfl` | restate | finding 3 |
| 82 | def | `main` | allocate, store the closure, call at `#5` | keep | |
| 88, 90 | def, theorem | `factLt`, `factLt_wf` | the order by the argument; well-founded | keep | `factLt` is an exception of the naming lint (`scripts/naming-allow.txt:16-17`) |
| 93-100 | def, abbrev | `factKnowT`, `isFactT`, `factDecT` | what is known of total correctness under `.rank (succ r)`; its decoder | keep | |
| 103 | theorem | `fits_isFactT` | a total claim fits at `succ r` | keep | the only use of `Claims.AtRank.fits_tknown`; has no user itself |
| 106 | theorem | `isFactT_twp` | a known total claim gives its total weakest precondition | keep | the only use of `Claims.tknown_total` |
| 111 | theorem | `twp_load_cell` | loading the cell under a total weakest precondition gives the claims of its content | keep | |
| 125 | theorem | `fact_isFactT` | given the handle, `fact l` satisfies the claim at every `n` | keep | the only use of `Claims.tknown_intro`; the induction is on the order of the claims, not on `n` in Lean |
| 154 | theorem | `main_twp` | `⊢ twp ⊤ (factDecT r) ⊤ main (fun v => ⌜v = #120⌝)` | keep | the only use of `twp_mono_bound` |
| 185 | theorem | `main_total` | `main` is strongly normalizing from every state | restate | finding 2 |

**Findings.**

1. **major (coverage) - the file is the whole evidence for total claims at the claims layer, and
   two of that file's rules have none.** `ProgramLogic/Knowledge/TotalClaims.lean` declares
   `tvalid_intro`, `tvalid_elim`, `TConsistent.total`, `tknown_total`, `tknown_intro`,
   `tknown_cofix`. Search (`grep -rnE "\btknown(_intro|_total|_cofix)?\b|\bTConsistent\b|tvalid_intro|tvalid_elim"`
   over `NoStepIndex`, comment lines dropped): outside the declaring file and `AtRank.lean`, the
   hits are `ProgramLogic/Formula/TotalCalls.lean:205, 238` (`TConsistent`, `tvalid_intro` only) and
   this test (`tknown`, `tknown_total`, `tknown_intro`, `fits_tknown`). `tknown_cofix` (l.82) and
   `tvalid_elim` (l.54) have no use anywhere. The interface's total calls, which the case studies
   use (`Examples/LandinsKnot.lean`, `Examples/EvenOdd.lean`, `HeapLang/Lib/LandinsKnot.lean`), go
   through `Formula.Theory.known_total`/`known_twp`/`known_of_twp` and never through `tknown`.
   Conversely, **no file of `Tests/ProgramLogic/` tests the formula layer's total calls**
   (`ProgramLogic/Formula/TotalCalls.lean`: `totalCalls`, `Theory.known_total`, `known_twp`,
   `known_of_twp`): they are exercised only through the interface's `Sig.known_twp(_triple)` and
   `Sig.known_of_twp(_triple)`, in one case study and one library (`Examples/EvenOdd.lean:161-223`,
   `HeapLang/Lib/LandinsKnot.lean:138, 163`, and `Examples/LandinsKnot.lean` through the library);
   `Tests/Interface/Total.lean` is about the total triple of a loop and names no total claim. So the two layers of total correctness are each tested at one
   layer only, and the test at the lower one duplicates a case study on the same function.
   Recommendation: decide whether `Claims.tknown*` is public theory. If it is, keep this test and
   say so in the docstring; if the formula layer's total calls are the supported route, this file
   and `tknown`, `tknown_intro`, `tknown_cofix`, `tknown_total`, `fits_tknown` go together.

2. **minor - the closed theorem drops the result.** `KnotFactorial.lean:154-156` proves
   `⊢ twp ⊤ (factDecT r) ⊤ main (fun v => ⌜v = hl_val(#120)⌝)`, and l.185-186 concludes only
   ```lean
   theorem main_total (σ : State) : Relation.StronglyNormalizing ErasedStep ([main], σ) :=
     twp_total_heap (main_twp (r := (0 : Ordinal.{0})) ⊤)
   ```
   so no closed statement of the file says that the program computes `5!`. `twp_gwp`
   (`ProgramLogic/WeakestPre/TotalWeakestPre.lean:215`) and `pwp_adequacy_heap` give
   `Adequate main σ (fun v => v = hl_val(#120))` in one line (V16), as the interface does in
   `Sig.total_triple_adequacy` (`HeapLang/Sig/Triple.lean:52`) and `Examples.LandinsKnot.main_adequate`.

3. **nit - `fact_def` exists to fold a literal back.** `KnotFactorial.lean:79`
   `theorem fact_def : fact l = hl_val(λ n, …) := rfl`, used once as `rw [← fact_def]` (l.163) to
   turn the closure that `main` holds into `fact l`. The same idiom is at `Client.lean:114` and
   `Integration.lean:111`; the case studies avoid it by declaring the stored function as an
   `abbrev` (`Examples/Callback.lean:29-31`). Recommendation: `abbrev fact`, delete `fact_def`
   (Lean check V11 covers the pattern).

**To verify with Lean.** V5 (the `AtRank` fields), V16.

**Good.** `fact_isFactT` is a clear demonstration of the measure: the hypothesis `hrun` gives the
total weakest precondition of exactly the claims below `(fact l, k + 1)`, and the proof uses it at
`(f', k)` for whatever function `f'` the cell holds. The program is closed (allocation through
`cellInv_alloc_self`, then the run), unlike `StoredTask.lean`.

## 16. `Tests/ProgramLogic/Knowledge/Callback.lean` (185 lines)

**Purpose.** The worked case of "where the two foundations meet" in the documents
(`docs/two-foundations.md` l.643-669, `docs/consistent-knowledge.md` l.825-844): a world whose
labels are the heap cells beside the native ones (`WithNative CellU`), a decoder that reads the
knowledge at the cells and lifts the native labels, tasks known under `.rank (succ r)`; the
callback that stores itself is a task (`exchange_isTask`); the body of a cell is storable both by
its label at rank `r` and natively at `succ r` (`both_routes`, `save_both`); a client keeps a
private proposition beside a task in a native invariant one rank up and runs the task under any
bound that contains that rank (`outer_run`). The docstring is accurate. The file is also a
fixture: `Formula/Client.lean`, `Link.lean` and `MixedLink.lean` take its programs,
`CallbackDecoder.lean` its world.

Lines: 64 of setting (programs, labels, ghost state, decoder, family, `AtRank`), about 80 of
statements and proofs. General in the base `B` with `[HeapLangIn B]`.

**Inventory.**

| line | kind | name | what it says | verdict | why |
|---|---|---|---|---|---|
| 26 | def | `exchange l` | `rec self _ := xchg(#l, self) #()` | merge | declared again in `Examples/Callback.lean:31` |
| 29, 32 | def | `skip`, `demo` | the task that does nothing; the closed program | move | not used in this file; declared for `Formula/Client.lean` (Client finding 2) |
| 38, 41, 45 | abbrev | `CellU`, `CellGF`, `WProp B` | labels `ULift Loc`; invariants and saved propositions over `WithNative CellU` | keep | the only world of the tests with two ghost-state components over a non-formula label family |
| 50, 53, 57 | abbrev | `body`, `cellInterp`, `worldInterp` | the cell holds `t` with `□ G t`; extended by the native labels | merge | the decoder of `StoredTask.lean:40` again (StoredTask finding 4) |
| 61 | theorem | `worldInterp_decBelow` | the decoder fits below `b` at a knowledge that fits | keep | `DecBelow.extend_of_fits` (its other user is `Tests/Model/Ghost/Worlds.lean`) |
| 67, 74 | abbrev, theorem | `tasks`, `tasks_atRank` | the family "`t #()` runs" and its rank | restate | the two repeated fields (StoredTask finding 1) |
| 82, 85, 90 | def, abbrev | `isTask r`, `taskInterp r`, `handle r l` | what is known under `.rank (succ r)`; the decoder at it; the invariant of the cell at the full namespace | keep | |
| 94 | theorem | `handle_acc` | the handle opens, from `⊤` to `⊤ \ ⊤` | keep | finding 3 on the masks |
| 100 | theorem | `isTask_pwp` | a task runs | keep | one of the few uses of `Claims.known_plain` outside limits and extensions |
| 106 | theorem | `exchange_isTask` | given the handle, `exchange l` is a task | keep | third proof of this statement (finding 1) |
| 125 | theorem | `both_routes` | the body of a cell at what is known is `Storable` at `r` by its label and fits at `succ r` | keep | **the only application of `storable_and_fits_known`** (README main theorem of `Model/Combined/KnownFits.lean`) |
| 135, 137 | abbrev, theorem | `package r P t`, `fits_package` | `P ∗ □ isTask r t` fits at `succ r` | keep | uses `AtRank.fits_known` |
| 141 | theorem | `save_both` | two saved propositions are allocated: the body by its label at `r`, the package natively at `succ r` | keep | shows both routes on real ghost state |
| 153 | instance | `hasRank_package` | rank inference for the package | keep | |
| 159-166 | abbrev, theorem | `outer`, `outer_alloc` | the client's native invariant at `succ r` | keep | |
| 169 | theorem | `outer_run` | from that invariant, the task runs under any `β` containing `succ r` | keep | `invP_acc`, `gwp_mono_bound`; interface twin `Examples.Callback.keep_run` |

**Findings.**

1. **major (duplication across layers) - one story, three files, and only the interface version
   is closed here.** The statement "given the cell's handle, the callback that stores itself is a
   known task, by coinduction for one claim" is proved in `Knowledge/Callback.lean:106-121`
   (claims layer), `Formula/Client.lean:48-68` (formula layer, abstract level) and
   `Examples/Callback.lean:56-69` (interface), with the same steps (`known_cofix_pure_step`, open
   the cell, `xchg`, close with the claim being proved, run the old content by the licence). The
   client that keeps a private proposition is `outer_run` here and `keep_run` in the case study.
   This file declares `demo` (l.32) and never verifies it: the handle of `exchange_isTask` is never
   allocated and nothing is closed, while `demo` is closed at the formula layer (`Client.demo_closed`)
   and at the interface (`demo_adequate`). The docstrings say which file continues which
   (`Client.lean:12` "the callback `exchange` of `Callback.lean`, on codes") but none says that
   the case study tells the same story. What only this file has: a non-formula label family beside
   native labels, saved propositions, `both_routes`/`save_both` (the label route and the native
   route on the same body), and the bound `.rank (succ r)` at every `r`. Recommendation: keep the
   sections "Two routes of storage" and "A client one rank up" (they are the documents' worked
   case and the only use of `storable_and_fits_known`); for `exchange_isTask` either close it
   (allocate the handle with `skip`, run `demo`) or drop it in favour of the formula-layer and
   interface versions; state the correspondence in the docstring.

2. **major (coverage, for the lead) - two README main theorems of `Model/Combined/` are applied
   only by this file and the next.** `storable_and_fits_known`: `Callback.lean:128` only.
   `same_known_of_fitsAll`: `CallbackDecoder.lean:47` only (search:
   `grep -rnE "\b(same_known_of_fitsAll|storable_and_fits_known)\b" NoStepIndex`: the declarations
   in `Model/Combined/KnownFits.lean`, its docstring, and these two uses). So a decision to remove
   the claims-layer tests as legacy would leave the combination of the two foundations with no
   application outside `Theory.fits_known`.

3. **nit - the handle takes every name.** `handle r l := invAt ⊤ r (.inr ⟨l⟩)` (l.90), so
   `handle_acc` goes from `⊤` to `⊤ \ ⊤` (l.95-97) and a proof that opens one cell can open no
   other invariant. Harmless for the tests of this file; `StoredTask.cellInv` takes a namespace
   `N`, and the worked case of the documents would read better with one.

**To verify with Lean.** V5.

**Good.** `both_routes` and `save_both` are exactly what the documents need from a test: the same
body stored by a label at `r` and natively at `succ r`, with the ghost state actually allocated.
The file is general in the base.

## 17. `Tests/ProgramLogic/Knowledge/CallbackDecoder.lean` (64 lines)

**Purpose.** A test of `same_known_of_fitsAll` (`Model/Combined/KnownFits.lean`): at rank 0 a
decoder that floors the knowledge at the rank above each label is stratified at every knowledge,
equals the decoder of `Callback.lean` at the knowledges that fit, and therefore knows the same
tasks. The docstring is accurate. No program runs; the program logic appears only as the family
`tasks` and through `Claims.valid_eq`.

**Inventory.**

| line | kind | name | what it says | verdict | why |
|---|---|---|---|---|---|
| 24 | abbrev | `flooredInterp G s x` | the body of the cell at `fun t => floor (succ s) (G t)` | keep | |
| 28 | instance | `flooredInterp_stratified` | stratified at every `G` | keep | `fits_floor` |
| 32 | abbrev | `flooredTasks` | `tasks` with the floored decoder | keep | |
| 35 | theorem | `flooredInterp_eq_cellInterp` | at a `G` that fits at rank 1 the two interpretations are equal | keep | `floor_of_fits` (its only user outside `Extensions/Model/Tower/Floor.lean`) |
| 44 | theorem | `same_tasks` | `isTask 0 = flooredTasks.known (.rank 1) ∅` | keep | the only application of `same_known_of_fitsAll` |
| 55 | theorem | `cellInterp_stratified` | hence the unfloored interpretation is stratified at the tasks of rank 0 | keep | |

**Findings.**

1. **minor - placement and scope.** The statement is about two validities that agree where the
   knowledge fits; it needs a family of claims but no program. It sits under
   `Tests/ProgramLogic/Knowledge/` because the family is `Callback.tasks`. As the only application
   of a main theorem of `Model/Combined/` it should be findable from there: either a model-level
   instance (the stored updates of `Tests/Model/Foundations/StoredUpdate.lean` have the same
   shape, a decoder reading the knowledge) or a pointer in the docstring of
   `same_known_of_fitsAll`. The result is stated at rank 0 only; the docstring of the review guide
   says why ("Above the least rank the floors need not disappear"), the file's own docstring does
   not.

**Good.** Short, and it applies the theorem to two decoders that are really different.

## 18. `Tests/ProgramLogic/Knowledge/Mutual.lean` (187 lines)

**Purpose.** Two functions `even` and `odd` that take each other as an argument, "linked twice":
as two call specifications closed together (`parity_close`, by `CallSpec.pwp_close_union`) and as
the claims of one family known by coinduction over the family (`parity_known`, by
`Claims.known_cofix_map`). The docstring is accurate about what is proved. General in the base,
the ghost state, the label family, the bound and the decoder (`{B GF U β d}`); HeapLang.

Lines: no world at all; 44 of definitions (programs, `partSpec`, the family `parity`), about 110
of statements and proofs.

**Inventory.**

| line | kind | name | what it says | verdict | why |
|---|---|---|---|---|---|
| 29, 32 | def | `isEven`, `isOdd` | parity as a `Bool` | keep | |
| 35, 38 | def | `even`, `odd` | `rec f o n := if n = #0 then #b else o f (n - #1)` with `b = true`/`false` | keep | the two programs differ only in the constant |
| 41 | abbrev | `partSpec tok f g p` | the calls `f g #n`, from the token `tok n`, return `#(p n)` | keep | built with `CallSpec.triples` |
| 47 | theorem | `part_spec` | one step of either part, against `∅`, into the weakest precondition against any `J` that contains the calls of the other part from the tokens | keep | the real content of the file; the document's "guarded weakest precondition … parametric in the tokens" (`two-foundations.md` l.538) |
| 79, 85 | theorem | `even_spec`, `odd_spec` | its two instances | keep | |
| 94, 97 | abbrev | `evenSpec`, `oddSpec` | the calls with the token `emp` | keep | |
| 99 | theorem | `parity_close` | `pwp β d (evenSpec ∪ oddSpec ∪ J) ⊥ E' e Φ ⊢ pwp β d J ⊥ E' e Φ` | restate | finding 1 |
| 123 | inductive | `Claim` | `even n`, `odd n` | keep | |
| 130 | abbrev | `parity d` | the family: mask `∅`, precondition `True`, decoder constant `d` | keep | |
| 142 | theorem | `partSpec_le_relative` | the calls of a part from the tokens `G (ι n)` are below the licence of `G` | keep | |
| 160, 169 | theorem | `even_valid`, `odd_valid` | `G (.odd (n - 1)) ⊢ (parity d).valid β J G (.even n)` and the converse | restate | finding 2 |
| 178 | theorem | `parity_known` | every claim of the family is known, from nothing | keep | the only application of `Claims.known_cofix_map` |

**Findings.**

1. **major - neither linking rule is exercised in the feature that distinguishes it.**
   - `CallSpec.pwp_close_union` (`ProgramLogic/WeakestPre/Call.lean:92-100`) differs from
     `pwp_close` in its second hypothesis: the calls of `J₂` may take their step against
     `J₁ ∪ J`, "which may be a call of the first" (`two-foundations.md` l.526). In
     `Mutual.lean:103-118` both hypotheses are discharged by a step against the empty
     specification, weakened: l.106 `iapply wpStep_mono_callSpec (CallSpec.empty_le J)` and l.114
     `iapply wpStep_mono_callSpec (CallSpec.empty_le _)`. With such steps `CallSpec.pwp_close`
     at `J' := evenSpec ∪ oddSpec` and `or_elim` proves the same statement (Lean check V17), so
     the staged form is never used where it is needed. This is the only application of
     `pwp_close_union` in the package (search: `grep -rn "pwp_close_union" NoStepIndex`: the
     declaration, this use, two docstrings).
   - `Claims.valid_of_fupdLe` (`ProgramLogic/Knowledge/Claims.lean:318-333`) imports a first step
     from another bound, decoder, mask and specification. `Mutual.lean:166-167` and `175-176`
     apply it as
     ```lean
     (parity d).valid_of_fupdLe (c := .even n) (FUpdLe.refl β d) (CallSpec.empty_le _)
       (CallSpec.le_refl _) subset_refl fun _ => .rfl
     ```
     that is at the same bound, decoder, mask and postcondition, with `J₀ := ∅`: the whole use is
     "a step against `∅` is a step against `J`", which is `wpStep_mono_callSpec` (Lean check V4;
     `parity_close` l.106 does exactly this). Yet `docs/two-foundations.md` l.529 gives
     `Tests.ProgramLogic.Knowledge.Mutual.even_valid` as *the* example of `Claims.valid_of_fupdLe`.
     The real uses of the rule are inside the library (`Positions.lean:50`,
     `Calls.lean:469-506`, `Extensions/ProgramLogic/Formula/Import.lean:112`), where the bound and
     decoder do change.
   Recommendation: either make the test need the rules (a second specification whose first step
   *is* a call of the first, e.g. `odd` defined as a wrapper that calls `even`; a part verified
   under a lower bound or another decoder and imported), or prove `parity_close` by `pwp_close`
   and `even_valid` by monotonicity and correct the table of the document. As it stands the
   README main theorem `CallSpec.pwp_close_union` has no application that needs it.

2. **major - nothing is closed and nothing is linked with a client.** `parity_close` removes the
   two specifications from an arbitrary `e`, but no `e` is given: there is no client that calls
   `even odd #n`, no `pwp` of a closed program, no adequacy. `parity_known` proves the claims of a
   family whose decoder is a constant and whose pre- and postconditions do not mention the
   knowledge (`dec _ := d`, `pre _ _ := True`), so the "known" side is exercised only in its
   coinduction, not in what the knowledge is for (the decoder reading it). The interface case
   study `Examples/EvenOdd.lean` does both ends (`parity_adequate` l.145 returns `true` for 10,
   `parity_terminates` l.228) but for a different program (two closures in two cells, each
   reading the other cell) by a different rule (`Sig.known_cofix_map_pure_step`, which is
   `Formula.Theory.known_cofix_map`, not `Claims.known_cofix_map`). The review guide says "The
   case study at the interface is `Examples/EvenOdd.lean`" (l.650); the file's own docstring does
   not, and the two do not share a program. What only the test has: linking *as operations*
   (no file of `Examples/` closes a call specification), and the direct argument-passing form of
   mutual recursion. Recommendation: add a short client
   (`hl(&even &odd #4)` returns `#true`, closed by `parity_close` then `pwp_adequacy_heap`) so
   that the operations half is a closed test; keep `parity_known` as the claims-layer coinduction
   over a family and say in the docstring what the interface case study does differently.

3. **minor - `known_cofix_map` is applied at `ι := id` and `P := fun _ => emp`.**
   `Mutual.lean:180`: `Claims.known_cofix_map (P := fun _ => emp) id (fun G _ hP c => …) c`.
   The simultaneous coinduction is real (l.181 uses the hypothesis of `.odd (n - 1)` to prove
   `.even n`), so this is a fair test of "parts whose claims run each other are known together".
   The map `ι` and the tokens `P` are trivial here; the interface example
   (`Examples/EvenOdd.lean:71-111`) is the one with a proper sub-family (`Int ⊕ Int` mapped into the
   calls of the world) and a real `P` (the handle of the two cells), through the formula-layer
   rule. Say so where the document lists the examples of `Claims.known_cofix_map`
   (`two-foundations.md` l.530 lists `Examples.EvenOdd.parity_known` and
   `Examples.Reentrant.step_known` under the `Claims` rule, though they apply `Sig`/`Theory` rules).

4. **nit - the import is larger than the use.** `Mutual.lean:3` imports
   `NoStepIndex.ProgramLogic.Knowledge.Positions`, and uses nothing that file declares
   (`valid_of_plain`, `known_of_plain`, `known_of_fupdLe`, `plain_known_of_fupdLe`, `negative_elim`,
   `mixed_intro`, `mixed_elim`); everything it applies is in `Knowledge/Claims.lean` and
   `WeakestPre/Call.lean`. Half of the file ("Linked as operations", l.91-118) is about
   `CallSpec` and belongs with `WeakestPre/HiddenLibrary.lean` rather than under `Knowledge/`.

5. **nit - `even_valid` and `odd_valid` are one proof written twice** (l.160-176, eight lines
   each, differing in `even`/`odd`, `isOdd`/`isEven`), whereas the specifications share
   `part_spec`. A `part_valid` over the same parameters would halve it.

**To verify with Lean.** V4, V17.

**Good.** `part_spec` is the right shape for a library in a cycle: one step of its own, then
calls of the other part from tokens, parametric in the ambient specification. The file is fully
general in the world and needs no setting, which shows that linking at this layer costs nothing
when no decoder is involved.

## 19. `Tests/ProgramLogic/Knowledge/Ambient.lean` (139 lines)

**Purpose.** A program verified against an ambient call specification and then closed: the
operation `f` is specified by `incrSpec f` ("`f #n` returns `#(n + 1)`"), `twice f` is verified
against it, its claims are made known (`twice_known`), a client runs them (`client_spec`), and
the implementation `incr` closes the specification (`client_closed`, by `CallSpec.pwp_close`).
The docstring is accurate. General in `B GF U β d E`; HeapLang. The file is also a fixture:
`Formula/Ambient.lean` takes `incrSpec`, `twice`, `incr`, `incr_wp`, `incr_step`;
`Knowledge/Linking.lean` takes `twice`, `claims`, `twice_spec_of`; `Tests/Interface/Linking.lean`
takes `incrSpec`, `twice`, `client`, `incr`, `incr_step`.

Lines: 8 of setting (the family `claims`), about 90 of statements and proofs.

**Inventory.**

| line | kind | name | what it says | verdict | why |
|---|---|---|---|---|---|
| 29 | abbrev | `incrSpec f` | the calls `f #n`, from `emp`, at the mask `∅`, return `#(n + 1)` | keep | used by three files |
| 34 | def | `twice f` | `λ x, f (f x)` | keep | not the `twice` of `Examples/Twice.lean:28` (`λ f x, f (f x)`): here `f` is fixed outside the program |
| 37 | abbrev | `claims d E f` | the family: `n ↦` "`twice f #n` returns `#(n + 2)`", constant decoder, precondition `True` | keep | used by `Linking.lean` |
| 46 | theorem | `twice_spec_of tok hE'` | from the tokens of the two calls, `twice f #n` against the triples of `f` from tokens at a mask `E' ⊆ E` | keep | the general form; `Linking.lean:68` uses it at a real token |
| 73 | theorem | `twice_spec` | its instance at `emp` and `∅` | keep | |
| 78 | theorem | `twice_known` | every claim is known against `incrSpec f` | restate | finding 1 |
| 84 | def | `client f` | `twice f (twice f #0)` | keep | |
| 86 | theorem | `client_spec` | the client returns `#4`, against `incrSpec f` | restate | finding 1 |
| 109 | def | `incr` | `λ x, x + #1` | keep | |
| 111 | theorem | `incr_wp` | `incr #n` returns `#(n + 1)` against any `J` | move | not used in this file; its only user is `Formula/Ambient.lean:131` |
| 119 | theorem | `incr_step` | the implementation meets `incrSpec incr` by one pure step, against `∅` | generalize | stated at the ambient `∅` only (`incrSpec incr ∪ ∅`), which is all its three users need |
| 131 | theorem | `client_closed` | `⊢ pwp β d ∅ ⊥ E (client incr) (fun v => ⌜v = #4⌝)` | keep | one of three applications of `CallSpec.pwp_close` to an implementation (X5) |

**Findings.**

1. **minor - the knowledge makes a round trip and does no work.** `twice_known` (l.78-79)
   introduces the claims by the plain rule, `Claims.known_of_plain fun _ _ => wand_intro
   (sep_elim_left.trans (twice_spec f n))`, and `client_spec` (l.92-94, 99-101) eliminates them
   at once by `Claims.known_plain`; since the family's decoder, pre- and postcondition do not
   depend on the knowledge (`dec _ := d`, `pre _ _ := True`), what comes out is `twice_spec`
   again. The interface copy of this test shows it: `Tests/Interface/Linking.lean:57-71` proves
   the same client with `twice_wp` directly and no claim. So the file tests `CallSpec.triples`,
   `CallSpec.gwp_call_le` and `CallSpec.pwp_close`; of the knowledge it pins only that
   `known_of_plain` then `known_plain` type-check against a non-empty `J`. That last point is
   worth one `example` (known claims *against an ambient specification* occur nowhere else at
   this layer: `Mutual.parity_known` and `Linking.lean` are parametric in `J`, the formula
   layer's theories are against `∅` except in `Formula/Ambient.lean`), but the docstring should
   say that the knowledge is not needed for the client.

2. **major (duplication) - `Tests/Interface/Linking.lean` is this file again.** Its `twice_wp`
   (l.31-55) is a 25-line copy of `twice_spec_of` (l.46-71) at the token `emp`, with the same
   tactic script line for line; its `client_wp` (l.57-71) is `client_spec` without the claims;
   its `client_closed` (l.74-77) is `client_closed` followed by `gwp_of_empty`. The statements
   differ only in notation: `S.level.gwpAt G (incrSpec f) ⊥ ⊥ E e Φ` is by definition
   `gwp S.level.bound (S.level.dec G) (incrSpec f) ⊥ ⊥ E e Φ`
   (`ProgramLogic/Formula/WeakestPre.lean:35-38`, an `abbrev`), and this file's theorems are
   general in `β d E`. So the interface file can be three one-line instantiations (Lean check
   V6), or better a test of what its title promises and the interface document says is *not*
   available there (`docs/no-step-index-interface.md` §8.1: a user's own `J` is "still in the
   general program logic"): as written, "Linking at a signature" shows that the general rules
   apply at the level of a signature, which is true of every rule of `ProgramLogic/`.

3. **minor - three tests pin `CallSpec.pwp_close` with the same implementation** (X5):
   `Knowledge/Ambient.lean:134`, `Formula/Ambient.lean:114`, `Tests/Interface/Linking.lean:77`,
   all `CallSpec.pwp_close incr_step`. No other file applies `pwp_close` to an implementation
   supplied by a user (search `grep -rnE "pwp_close\b" NoStepIndex`: besides these, the library's
   own `Claims.Consistent.pwp_close`, `pwp_close_union`, `pwp_close_family`, and
   `Limits/ProgramLogic/LinkingLimit.lean:62` through `Consistent.pwp_close`). The implementation
   is a pure step; no test closes a specification whose implementation needs state (an invariant)
   except `WeakestPre/HiddenLibrary.lean` through `pwp_link`. One closed test with adequacy
   (`Formula/Ambient.twice_safe`) would be enough for the pure case.

4. **nit - `client_closed` stops before adequacy** here (general `β d`), while
   `Formula/Ambient.main_safe` and `twice_safe` conclude `Adequate`. Fine for a fixture, but then
   the title's "closed" means "closed against calls", not a closed theorem.

**To verify with Lean.** V6.

**Good.** `twice_spec_of` with tokens and a mask is the general form and is reused; the file needs
no world. `incr_step` is the smallest possible demonstration of what `pwp_close` asks of an
implementation.

## 20. `Tests/ProgramLogic/Knowledge/Linking.lean` (101 lines)

**Purpose.** A link between two families of claims (`Claims.known_le_known`): the claims of
`Ambient.lean` about `twice f`, known against a specification of the callback `f` from tokens
(`lower_known`), become known claims of the family above, whose known claims about `f` are the
tokens (`upper_twice`); a client then weakens one by consequence (`upper_above`). The docstring
is accurate. It is the worked case of `docs/two-foundations.md` l.504-510 and
`docs/consistent-knowledge.md` l.692-698. General in `B GF U β d E`; HeapLang.

Lines: 27 of definitions (`callbackSpec`, `Claim`, `upper`), about 40 of statements and proofs.

**Inventory.**

| line | kind | name | what it says | verdict | why |
|---|---|---|---|---|---|
| 29 | abbrev | `callbackSpec tok E f` | the calls `f #n` from the token `tok n` at the mask `E` | keep | |
| 34 | theorem | `lower_known` | from the two tokens, the claim `n` of `Ambient.claims` is known against `callbackSpec tok E f`, for every `tok` | keep | the lower library, parametric in the tokens |
| 42 | inductive | `Claim` | `call n`, `twice n`, `above n` | keep | |
| 51 | abbrev | `upper d E f` | the family above: `f #n`; `twice f #n`; `twice f #n` at the full mask with the postcondition "some `m > n`" | keep | |
| 68 | theorem | `callback_le` | at the tokens `known (.call n)`, `callbackSpec` is below the runs of the family above from its known claims | keep | the hypothesis `hJ` of `known_le_known` |
| 77 | theorem | `upper_twice` | `known (.call n) ∗ known (.call (n + 1)) ⊢ known (.twice n)` | keep | **the only application of `Claims.known_le_known`** |
| 85 | theorem | `upper_above` | `known (.twice n) ⊢ known (.above n)` | keep | **the only application of `Claims.known_consequence`** (README main theorem) |

**Findings.**

1. **major - the chain is never started, so nothing here is a theorem about a program.**
   `upper_twice` assumes `known (.call n)` and `known (.call (n + 1))`; no `f` is given for which
   these are proved, there is no client and no adequacy. With `f := Ambient.incr` the claim
   `.call n` is known by one pure step (`Claims.known_intro_pure_step`, or `known_of_plain` with
   `Ambient.incr_wp`), after which `⊢ (upper d E incr).known β ∅ (.above n)` and a closed client
   by `Claims.known_plain` and `pwp_adequacy_heap` follow in a few lines. Without that, the two
   README-level rules of this file are applied only to hypotheses. Recommendation: add the closed
   instance (it also gives `incr_wp` of `Ambient.lean` a user in its own directory).

2. **minor - `known_le_known` is exercised in one of its two dimensions.** Its hypotheses are a
   change of bound and decoder (`hw`) and an inclusion of the ambient specification in the runs of
   the claims above (`hJ`). The test gives `fun _ _ => FUpdLe.refl β d` for the first (l.82) and
   a real `callback_le` for the second. That is the right emphasis for "linking", but the
   statement "the bound and decoder of `A'` extend those at what is known for `A`"
   (`two-foundations.md` l.500) has no test at this layer; the formula layer tests the change of
   level by `Level.Above.import_known` (`Formula/Ambient.lean:152`). `Claims.known_gwp_fupdLe`
   (`Claims.lean:305`), the other rule of the documents' §2.2 row, has no use anywhere.

3. **minor - `known_consequence` at `R := emp`.** `Linking.lean:87`:
   `emp_sep.2.trans <| Claims.known_consequence (R := emp) rfl (NSet.subset_univ _) …`. The mask
   is really enlarged (`E` to `⊤`) and the postcondition weakened, so the use is fair; the
   resource `R` and the two masked updates of the rule are not exercised (both are `imodintro`).
   The interface example `Examples/Twice.lean:173-176` (`twice_known_above`, by
   `Sig.known_consequence_triple`) is the convincing one; the formula-layer
   `Theory.known_consequence` (`ProgramLogic/Formula/Calls.lean:537`) has no user (only its
   `_triple` form is used, by `HeapLang/Sig/Claims.lean:189`).

4. **nit - the name.** Four files are called "link": this one (`known_le_known`),
   `Formula/Link.lean` and `MixedLink.lean` (instantiation at a world), and
   `WeakestPre/HiddenLibrary.lean` whose rule is `CallSpec.pwp_link`; `Tests/Interface/Linking.lean`
   is `pwp_close` (X6). A name that says what is linked (`KnownAbove.lean`,
   `CallbackFromAbove.lean`) would help.

**Good.** `lower_known` is stated for every token, and the instantiation of the tokens with the
known claims of the family above (l.80) is exactly the idea the documents describe. `callback_le`
is four lines, which shows the rule is usable.

## 21. `Tests/ProgramLogic/Knowledge/Replacement.lean` (50 lines)

**Purpose.** Three `example`s that derive the rules of one claim by its position
(`Claims.negative_elim`-like, the wand between two claims, `Claims.mixed_elim`) from the rules of
replacement of `Extensions/ProgramLogic/Knowledge/Replacement.lean`, each at a hand-written
polarity. The docstring is accurate. The file is stated for every language
(`[Language Expr State Obs Val] [ProgramG B GF State Val]`) and every family; no program.

**Inventory.**

| line | kind | what it says | rule applied | verdict | why |
|---|---|---|---|---|---|
| 26 | example | `(plain c -∗ Q) ⊢ (known c -∗ Q)` | `Claims.negative` at `⟨fun _ => False, (· = c)⟩`, `Moves.wand (Moves.claim rfl) (Moves.const Q)` | keep | the only application of `Claims.negative`; the statement is `wand_mono_left known_plain` (V9) |
| 32 | example | from `h : plain c' ⊢ known c'`, `(plain c -∗ plain c') ⊢ (known c -∗ known c')` | `Claims.deposit` at `⟨(· = c'), (· = c)⟩` | restate | finding 1 |
| 39 | example | from `h : Q ⊢ known c`, `(known c -∗ known c') ⊢ (Q -∗ plain c')` | `Claims.positive` then `Moves.elim` | keep | the only application of `Claims.positive` (hence of `Claims.withdraw`) and the only direct use of `Moves.elim` in a test |

**Findings.**

1. **major (with Decorator finding 1) - at this layer too, a bridge is only ever assumed.** The
   second example takes the bridge as a hypothesis (`h : A.plain β J (A.known β J) c' ⊢
   A.known β J c'`, l.32) and is then `wand_mono known_plain h`. Together with
   `Formula/Decorator.lean:90, 99` this means that the README main theorems `Claims.withdraw`,
   `Claims.deposit` (and `Formula.Theory.withdraw`, `Formula.Theory.deposit`) are applied in the
   whole package either at a polarity with no claim on the side that needs a bridge (where they
   are monotonicity with `known_plain`) or under an assumed bridge. The library does have a
   supplier of bridges, `Claims.plain_known_of_fupdLe` (`ProgramLogic/Knowledge/Positions.lean:52`,
   README main theorem, **no user anywhere**): for a family whose decoder, pre- and
   postconditions do not read the knowledge it gives `plain ⊣⊢ known`. The family
   `Ambient.claims` is such a family, so one example closes both gaps (Lean check V18): a
   deposit whose bridge is proved. Recommendation: replace the second example by that one, or add
   it; say in the docstring that in general the bridge fails
   (`Limits.ProgramLogic.PlainNotKnownTask.not_known_of_plain`).

2. **minor - the three statements are monotonicity of the wand.** Each example's conclusion
   follows in one line from `known_plain` and the hypothesis (`wand_mono_left known_plain`,
   `wand_mono known_plain h`, `wand_mono h known_plain`). That is the point of the file (the
   position rules are *cases* of replacement), and it is a fair regression test of the signatures
   of `Claims.negative`, `Claims.deposit`, `Claims.positive`, `Moves.elim`, `Moves.wand`,
   `Moves.claim`, `Moves.const`. It does not show replacement doing something the position rules
   cannot: no predicate with a claim under two connectives, under a quantifier or a modality
   (`Moves.forall`, `Moves.exists`, `Moves.intuitionistically`, `Moves.sep` have no test at the
   claims layer; at the formula layer `CellList.lean:45-46` covers `bigSepL`, `exists`, `sep`,
   `intuitionistically`, `forall`, and `Decorator.lean` the wand under `□ ∀`). One such example would make the case for the judgment.

3. **minor - untested at this layer.** `Claims.withdraw_persistent`, `Claims.deposit_persistent`,
   `Claims.Generated.positive` (README main theorem), `Claims.Generated.negative`,
   `Claims.replaces_known_plain`, `Claims.replaces_plain_known` have no use outside their file
   (`grep -rnE "withdraw_persistent|deposit_persistent|Generated\.(positive|negative)|replaces_(known_plain|plain_known)" NoStepIndex`:
   the declarations at the claims layer and their `Theory.` namesakes only; the test
   `CellList.lean:50, 54` applies the formula-layer `Theory.positive` and
   `Theory.Generated.positive` by dot notation). The constructors of the judgment itself are in
   `Extensions/Model/Knowledge/Polarity.lean` (outside this scope); of them `Moves.pure`, `or`,
   `and`, `imp`, `persistently`, `bupd`, `weaken` and **`Moves.comp`** (README main theorem) are
   applied by no test and no file (`grep -rnE "Moves\.(pure|or|and|imp|persistently|bupd|weaken|comp)\b" NoStepIndex`
   and `grep -rnE "\bcomp\b"` over `Tests Examples Limits HeapLang Extensions Lib`: the
   declaration and one docstring).

4. **nit - polarities by hand.** `⟨fun _ => False, (· = c)⟩`, `⟨(· = c'), (· = c)⟩`,
   `⟨(· = c'), fun _ => False⟩`: the library has only `Polarity.flip`; constructors for "this
   claim positive", "this claim negative", "none" would make these readable (also
   `CellList.lean` and `Decorator.lean`).

**To verify with Lean.** V9, V18.

**Good.** The third example's docstring states a real subtlety ("`c` and `c'` may be one claim,
in both positions"), which is why `mixed_elim` needs two moves.

# Part III. `Tests/ProgramLogic/WeakestPre/` (5 files, 692 lines)

These files use neither claims nor the formula layer: weakest preconditions, call
specifications, invariants at labels, adequacy. Three are HeapLang (`HeapLangBasic`,
`HiddenLibrary`, `OrdinalHeap`), two are stated for every language (`BackEdge`, `Nested`).

## 22. `Tests/ProgramLogic/WeakestPre/HeapLangBasic.lean` (247 lines)

**Purpose.** "The laws of HeapLang and its adequacy, partial and total, in the proof mode": six
numbered sections, each a small program or statement, at every base, ghost state, label family,
bound and decoder (`{B GF U β d E}`). The docstring lists the six correctly. No world is
assembled; the two sections that need invariants take the decoder's meaning as a hypothesis.

**Inventory.**

| line | kind | name | what it says | verdict | why |
|---|---|---|---|---|---|
| 30-45 | def, theorem | `seq`, `seq_pwp` | allocate, store, load returns `#42`, partial | keep | the raw laws `gwp_alloc`, `gwp_store`, `gwp_load` |
| 47 | theorem | `seq_twp` | the same, total | keep | the raw laws `twp_alloc`, `twp_store`, `twp_load` |
| 65-74 | def, theorem | `loop`, `loopProg`, `loopProg_step`, `loop_pwp` | `rec f x := f x` applied is safe at every postcondition | keep | the only use of `gwp_of_pure_step_self`; interface twin `HeapLang/Lib/Diverge.wp_diverge` (by `wp_cofix`) |
| 77-90 | def, theorem | `countUp`, `countUp_pwp` | `countUp #n` is safe at every postcondition, by coinduction over the family of all `n` | keep | **the only use of `gwp_cofix_map`** |
| 92 | theorem | `loop_twp_false` | `twp β d E loopProg Φ ⊢ ∀ σ, stateInterp σ -∗ fupd β d E E False` | keep | negative test; the only uses of `twp_ind` and `wpPre_pure_step_elim` outside the library |
| 113-143 | def, theorem | `countdown`, `countdown_twp` | counting a cell down to zero terminates, by induction on `n` | merge | the same program and proof as `Tests/Interface/Total.lean:27-52` (`countdown_spec`) |
| 147-195 | def, theorem | `par`, `par_pwp` | a cell shared with a forked thread through an invariant returns `#0` or `#1` | restate | finding 1; the same program and proof as `Tests/Interface/Par.lean:23-63` (`par_wp`) |
| 199 | theorem | `stored_update_run` | an invariant whose label depends on its name stores an update at the mask without that name; allocated and run | move | finding 2: no program (`omit [HeapLangIn B]`) |
| 226-243 | def, theorem | `load`, `load_safe` | loading a location of the initial state is adequate | restate | finding 3; twin `Tests/Interface/Adequacy.lean:26-61` (`load_adequate`) |

**Findings.**

1. **major - `par_pwp` is conditional on a world that no file provides.** `HeapLangBasic.lean:149-152`:
   ```lean
   theorem par_pwp {D : (r : Ordinal.{0}) → LabelAt B GF U r → iProp B GF} {r : Ordinal.{0}}
       [RankIn r β] (N : NSet Name) [InfiniteNames N] {c : Loc → LabelAt B GF U r} (hNE : N ⊆ E)
       (hc : ∀ l, D r (c l) ⊣⊢ iprop(∃ n : Int, l ↦# n ∗ ⌜n = 0 ∨ n = 1⌝)) :
       ⊢ pwp β (dec D) ∅ ⊥ E par (fun v => iprop(⌜v = hl_val(#0) ∨ v = hl_val(#1)⌝))
   ```
   The interpretation `D`, the labels `c` and the equivalence `hc` are hypotheses; no declaration
   instantiates the theorem (`grep -rn "par_pwp" NoStepIndex`: this line only), so the test does
   not show that the fork and the invariant give a closed program. With native labels
   (`invP N (∃ n, …)`, as `HiddenLibrary.lean:118` and `OrdinalHeap.lean` do) there is nothing to
   assume; `Tests/Interface/Par.par_wp` is that proof for the same program, closed
   (`⊢ WP par {{ … }}`). What only this version has is the raw `gwp_fork` (its only application
   outside `HeapLang/Laws.lean`) and an invariant *at a label*. Recommendation: state it with
   `invP` in the world `Over NativeOnly RegF` and close it by `pwp_adequacy_heap`, or delete it
   in favour of the interface test and keep one `example` of `gwp_fork`.

2. **minor - section 5 is a model-level test.** `stored_update_run` (l.198-219) omits
   `[HeapLangIn B]` and mentions no expression: it is a statement about `invAt_alloc_dep`,
   `invAt_of_tagAt` and `invAt_acc` (`Model/Inv/Invariants.lean`), and it is the only use of the
   first two in the tests. `docs/two-foundations.md` l.263-266 cites it from the model chapter.
   It belongs in `Tests/Model/Inv/` (next to `Namespaces.lean`, `Tower.lean`); there, with
   `Tests/Model/Foundations/StoredUpdate.lean`, it would also be visible that the package has two
   tests named for a stored update that test different things (this one: a label depending on its
   name, an update that excludes its own invariant; that one: an update stored as a known claim).
   Like `par_pwp` it takes the decoder's meaning as a hypothesis (`hx`, l.203) and has no
   instance.

3. **minor - `load_safe` is quantified over a world that its conclusion does not mention.**
   `HeapLangBasic.lean:228-230`: `{d' : Label Ordinal.{0} (HeapBase Unit) GF U → iProp …}` with
   the section's `GF U [InvIn GF U]`, concluding `Adequate (load l) σ (fun w => w = v)`. A user
   must supply a ghost state and a decoder to obtain a statement about the operational
   semantics; the file gives none. `HiddenLibrary.main_safe` and `OrdinalHeap.counter_safe` fix
   the world (`Over NativeOnly RegF`) and are closed. Recommendation: fix the world here too
   (one line), so that the theorem is the closed statement its section title promises.

4. **minor - half of the file is repeated at the interface, program for program.** `par`
   (l.147 = `Tests/Interface/Par.lean:23`), `countdown` (l.113-114 = `Tests/Interface/Total.lean:27-28`),
   `load` (l.226 = `Tests/Interface/Adequacy.lean:26`) are the same definitions with the same
   proofs one layer up, and the loop has its interface form in `HeapLang/Lib/Diverge.lean`. No
   docstring on either side mentions the other. What is tested only here: the raw laws applied
   by `iapply` (the interface tests go through the tactics), `gwp_cofix_map`,
   `gwp_of_pure_step_self`, the negative `loop_twp_false`, generality in the bound and decoder.
   Recommendation: keep sections 1 to 3 as "the laws without the tactics", say so, and let the
   interface tests own `par`, `countdown`, `load`.

5. **nit - raw laws are the style of the whole directory, not only of this file.** Outside
   `HiddenLibrary.lean` (which uses `wp_alloc`, `wp_load`, `wp_store`, `iinv` at
   `pwp β (dec nativeOnlyInterp) J ⊥ E`, so the tactics do work below the interface), every test
   of `Tests/ProgramLogic/` applies the heap laws as `wp_bind; iapply gwp_load $$ Hl; iintro Hl`:
   `gwp_load` 12 times in 9 files, `gwp_alloc` 8 times in 6, `gwp_store` 4, `gwp_xchg` 2,
   `twp_*` 9 (counts by `grep -rnE "iapply (gwp|twp)_(load|store|alloc|xchg)\b" Tests/ProgramLogic`).
   In this file it is the purpose; elsewhere it reads as proofs written before
   `HeapLang/Tactics.lean` (cross-file finding X4, Lean check V19).

**To verify with Lean.** V19 (the tactics in place of the raw laws, where the laws are not the
subject).

**Good.** `loop_twp_false` is a real negative test, stated inside the logic: it would fail if the
total weakest precondition admitted coinduction. `countUp_pwp` is the smallest example of
coinduction over a family and the only one at this layer. Everything is stated at every bound and
decoder, which is the generality the library claims.

## 23. `Tests/ProgramLogic/WeakestPre/BackEdge.lean` (49 lines)

**Purpose.** One theorem, `loop_pwp`, presented as "a test of `gwp_bind_guarded`": if `e₀`, not
a value, returns only values `v` with `ctx (ofVal v) = ctx e₀`, then `ctx e₀` is safe at every
postcondition, by `pwp_pcoind` at the singleton `{(E, ctx e₀, Φ)}`. Stated for every language.
The docstring is honest: "It shows the shape of the rule; no `e₀` here returns."

**Inventory.**

| line | kind | name | what it says | verdict | why |
|---|---|---|---|---|---|
| 27 | theorem | `loop_pwp` | from `he₀ : toVal e₀ = none` and `hspec : ⊢ pwp β d J ⊥ E e₀ fun v => ⌜ctx (ofVal v) = ctx e₀⌝`, `⊢ pwp β d J ⊥ E (ctx e₀) Φ` | remove | finding 1 |

**Findings.**

1. **major - the test has no instance, and for HeapLang its hypothesis says that `e₀` never
   returns.** The postcondition of `hspec` is `ctx (ofVal v) = ctx e₀` with `toVal e₀ = none`.
   For an injective context (every `fill K` of HeapLang) this gives `ofVal v = e₀`, which
   contradicts `he₀`: the postcondition is `False`, `e₀` diverges, and the conclusion follows
   from the ordinary `gwp_bind` and monotonicity, with neither `gwp_bind_guarded` nor a
   coinduction (Lean check V8). The class `Context` of Iris-Lean
   (`.lake/packages/iris/Iris/Iris/ProgramLogic/Language.lean:272-281`) does not include
   injectivity, so the general statement is not literally an instance of `gwp_bind`; but the
   package has no language and no context at which the hypothesis is satisfied by an `e₀` that
   returns, and no declaration applies `loop_pwp` (`grep -rn "BackEdge" NoStepIndex`: the
   namespace lines of this file only). The rule itself does not need this test: `gwp_bind_guarded` is applied by
   four tactic lemmas (`HeapLang/TacticLemmas.lean:225, 265, 292, 417`: `tac_gwp_bind_guarded`,
   `tac_gwp_atomic`, `tac_gwp_alloc`, `tac_gwp_allocN`) and therefore by every proof that uses
   `wp_apply` or a heap tactic under a coinduction hypothesis, with programs that do return
   (`Tests/Interface/Iterate.lean:34-48`: `wp_cofix`, then `wp_apply Hf` under the bind of the
   argument; `Tests/Interface/Printing.lean:1062-1111`). `BackEdge.loop_pwp` is the only user of
   `pwp_pcoind` (`ProgramLogic/WeakestPre/WeakestPre.lean:286`), which would then have none.
   Recommendation: remove the file, or replace it by a HeapLang loop whose body returns to the
   head (the shape of `Iterate.lean`, proved with the raw rule); decide `pwp_pcoind` with it.

**To verify with Lean.** V8.

**Good.** The docstring says what the test does not show.

## 24. `Tests/ProgramLogic/WeakestPre/HiddenLibrary.lean` (185 lines)

**Purpose.** The test of linking with a hidden library (`CallSpec.pwp_link`,
`Extensions/ProgramLogic/WeakestPre/Link.lean`): a client verified against the specification of
a counter, at any mask and without any handle (`client_spec`); the counter implemented with a
private invariant of rank 0 in its own set of names (`counter_step`); the two linked at the full
mask (`main_closed`) and closed by adequacy (`main_safe`). The docstring is accurate. It is the
only file of `Tests/ProgramLogic/` whose proofs use the heap tactics (`wp_alloc`, `wp_load`,
`wp_store`, `iinv`).

Lines: 26 of the two specifications written as structures, 13 of world and names, about 100 of
statements and proofs.

**Inventory.**

| line | kind | name | what it says | verdict | why |
|---|---|---|---|---|---|
| 27-33 | def | `incr`, `read`, `client` | increment, read, a client that increments twice and reads | keep | |
| 41 | abbrev | `incrSpec c` | the call `incr c` returns `#()`; a `CallSpec` written field by field | restate | finding 2 |
| 55 | abbrev | `readSpec c` | the call `read c` returns some natural number; likewise | restate | finding 2 |
| 69 | abbrev | `counterSpec c` | their union | keep | |
| 71 | theorem | `client_spec` | the client returns a natural number, against `counterSpec c`, at every bound, decoder and mask | keep | the client names neither the handle nor a namespace |
| 98 | abbrev | `WProp` | `iProp (HeapBase Unit) (Over NativeOnly RegF)` | keep | the smallest world with invariants |
| 101-109 | abbrev, instance | `libNames`, `clientNames`, `libNames_infiniteNames` | the even names, the others, and that the even names are infinite | restate | finding 3 |
| 112, 115 | abbrev | `counterBody l`, `counterInv l` | the cell holds a natural number; its native invariant in `libNames` | keep | |
| 120 | theorem | `counter_step` | from the handle, at a mask that contains `libNames`, each call of the specification takes its β-step into its body, which opens the invariant | keep | the hypothesis `hJ'` of `pwp_link`, general in `W` and `J` |
| 161 | def | `main` | allocate the cell, run the client | keep | |
| 163 | theorem | `main_closed` | `⊢ pwp β (dec nativeOnlyInterp) ∅ ⊥ ⊤ main (…)` | keep | **the only application of `CallSpec.pwp_link`** (l.173) |
| 179 | theorem | `main_safe` | `Adequate main σ (fun v => ∃ n : Nat, v = #n)` | keep | closed |

**Findings.**

1. **major (coverage) - the linking rule is tested in its simplest case only, and the rest of its
   file has no user.** `HiddenLibrary.lean:173-174`:
   ```lean
   iapply CallSpec.pwp_link (E := clientNames) CallSpec.Frames.empty
     fun E e Q hE => counter_step hE l _ e Q
   ```
   so the residual specification is `J = ∅` and its side condition is `Frames.empty`. The
   condition that distinguishes linking from closing, "the calls of `J` must keep `R` above `T`"
   (`CallSpec.Frames`, `Link.lean:39-42`), is therefore never checked on a specification that has
   calls: `Frames.union` (l.49), `Frames.family` (l.53), `Frames.sep_spec` (l.59) have no use
   anywhere, `Frames.of_const` only inside `Frames.empty`
   (`grep -rnE "Frames\.(of_const|empty|union|family|sep_spec)|\.Frames\b" NoStepIndex` outside
   `Link.lean`: this one line). `CallSpec.pwp_close_frame` (README main theorem) is applied only
   by `pwp_link` itself (`Link.lean:252`), and `gwp_mono_callSpec_persistent` (README main
   theorem, `Simulation.lean:152`), whose hypothesis `Frames.sep_spec` is said to supply, by
   nothing. The client uses no invariant of its own, so the enlargement of the mask
   (`E ∪ T`) is not exercised against a client that holds names either. A second library linked
   after the first (or a client with its own invariant in `clientNames`) would test all of this:
   the first link then leaves a non-empty `J`, and `Frames` must be proved for it.
   Recommendation: add that second link, or cut `Frames.union`, `Frames.family`,
   `Frames.sep_spec` and `gwp_mono_callSpec_persistent` from the publication as untested.

2. **minor - the two specifications are written as raw structures.** `incrSpec` and `readSpec`
   (l.41-66) give the five fields of `CallSpec` by hand (26 lines); every other test builds its
   call specifications with `CallSpec.triples` (`ProgramLogic/WeakestPre/CallSpec.lean:112`), and
   these two are families of triples with the index `Unit` and the postconditions
   `⌜v = #()⌝` and `⌜∃ n : Nat, v = #n⌝` (Lean check V7). If the point is to show that a call
   specification need not be a family of triples, say so; otherwise use `triples`.

3. **nit - the namespace is made by hand.** `libNames := fun i => i % 2 = 0` with a five-line
   proof of `InfiniteNames` (l.101-109); the same definition and proof are in
   `Tests/Model/Ghost/Worlds.lean:22-28` (`even`, `even_infiniteNames`), and
   `ProofMode/Namespaces.lean:65` gives the instance for every `Namespace` (`nroot.@"counter"`),
   which is what the interface tests use. `clientNames := ⊤ \ libNames` is then `⊤ \ ↑N`.

4. **nit - the postcondition is as weak as the specification** ("returns a natural number"):
   the specification exposes no state of the counter. Enough for a test of linking; a reader may
   expect "returns 2", which needs a token in the specification and would also exercise
   `CallSpec.triples` with a real precondition.

**To verify with Lean.** V7.

**Good.** The best closed test of the directory after `Formula/Integration.lean`: the client's
proof really is independent of the library (any mask, no handle), the library's proof opens a real
invariant around each access, and the result goes down to `Adequate`. The proofs use the tactics,
which shows that the tactics of `HeapLang/Tactics.lean` work below the interface.

## 25. `Tests/ProgramLogic/WeakestPre/Nested.lean` (97 lines)

**Purpose.** The rank of a weakest precondition (`HasRank.pwp`,
`ProgramLogic/WeakestPre/Fits.lean:130`): an invariant stores one natively, and it runs under
every bound that contains its rank (`nested`); and the limit, that the bound `.rank b` does not
contain the rank of an invariant storing a weakest precondition under `.rank b`. Stated for
every language. The docstring is accurate.

**Inventory.**

| line | kind | what it says | verdict | why |
|---|---|---|---|---|
| 33 | example | `HasRank (pwp (.rank 3) (dec D) ∅ ⊥ ⊤ e Φ ∨ token γ) 3` by `inferInstance` | keep | pins the instance `HasRank.pwp` and the arithmetic `max 3 1 = 3`; would fail if the instance or `CallSpec.PreservesFits.empty` broke |
| 37 | theorem `nested` | `invP N (pwp (.rank 3) … ∨ token γ) ∗ token γ ⊢ pwp β (dec D) ∅ ⊥ ⊤ e Φ` for `[RankIn 3 β]` | keep | the one-shot pattern; `gwp_mono_bound` |
| 55, 62 | example | `nested` at `.rank 6` and at `⊤` | keep | pins the instances `RankIn 3 (.rank 6)`, `RankIn 3 ⊤` |
| 70 | example | `HasRank (pwp (.rank 6) …) 6` | keep | |
| 74 | example | `¬RankIn (6 : Ordinal.{0}) (.rank 6)` | keep | negative, by `Std.lt_irrefl` |
| 78 | example | `¬RankIn (max b r) (.rank b)` | keep | negative, general |
| 82 | example | `invP N (□ pwp (.rank 6) …) ⊢ pwp (.rank 7) …` | keep | the positive side of the limit |

**Findings.**

1. **minor - the total weakest precondition has no such test.** `fits_twp` (`Fits.lean:104`)
   is applied by `Claims.AtRank` (`ProgramLogic/Knowledge/AtRank.lean:79`) and by the instance
   `HasRank.twp` (`Fits.lean:143-152`); no `example` asks instance search for the rank of a
   `twp`, and I found no proposition that stores a `twp` in an invariant or a saved proposition
   (searches: `grep -rnE "HasRank.*twp|twp.*HasRank" NoStepIndex`: the declaration only;
   `twp` on a line with `inv`, `HasRank` or `code(` in `Examples HeapLang/Lib HeapLang/Sig Lib`:
   nothing). An instance used silently by instance search would leave no trace in the text, so
   this is "no test", not "no use". One line next to l.33 would cover it:
   `example … : HasRank (twp (.rank 3) (dec D) ⊤ e Φ) 3 := inferInstance`.

2. **minor - only the empty call specification.** Every statement is at `J = ∅`; the instance
   needs `[J.PreservesFits t]`, for which the library has `.empty` and `.union` only
   (`Fits.lean:46-57`), and the one other instance is in a test (`Formula/Ambient.lean:32`,
   finding 1 there, Lean check V14). So a weakest precondition against a non-empty specification
   stored in an invariant is not tested, and with the library alone cannot be.

3. **nit - "The predicativity limit"** (l.68) is the only occurrence of the word in the package;
   the documents call this the bound of a rank (`docs/no-step-index-review-guide.md` l.630: "The
   bound of a rank does not contain the rank of an invariant that stores a weakest precondition
   under it"). Rename the heading.

4. **nit - the negative examples are about `RankIn`, one level away from the claim.** They prove
   that the side condition of `invP_acc` is false, not that the invariant cannot be opened (which
   is not expressible). That is the right way to pin an instance failure without `#guard_msgs`;
   the docstring of l.73 ("is not opened under `.rank 6`") should say "its rank is not in
   `.rank 6`".

**Good.** Short, general in the language, and it shows the user-visible behaviour: no rank is
written in the proof of `nested`.

## 26. `Tests/ProgramLogic/WeakestPre/OrdinalHeap.lean` (114 lines)

**Purpose.** A HeapLang program whose invariant has an infinite ordinal rank: the body of the
invariant holds, next to the cell's content `n`, the handle of an invariant of the finite rank
`n`, so its rank is `ω`, given by one manual instance; the program is verified under every bound
that contains `ω` (`counter_spec`) and closed by adequacy (`counter_safe`). The docstring is
accurate.

Lines: about 30 of setting (`WProp`, `mark` and its instances, the body and its rank), about 50
of statement and proof.

**Inventory.**

| line | kind | name | what it says | verdict | why |
|---|---|---|---|---|---|
| 26 | abbrev | `WProp GF` | `iProp (HeapBase Unit) GF` | keep | |
| 33 | theorem | `hasRank_emp_ofNat n` | `emp` has the rank `ofNat n` | keep | by `HasRank.mono`; not an instance, on purpose |
| 37 | def | `mark N n` | `invP N emp` with `emp` ranked at `ofNat n` by a local instance | keep | finding 1 |
| 41, 44 | instance | `mark_persistent`, `hasRank_mark` | persistent; of rank `succ (ofNat n)` | keep | |
| 49 | abbrev | `counterBody N l` | `∃ n : Nat, l ↦# n ∗ mark N n` | keep | |
| 53 | instance | `hasRank_counterBody` | its rank is `ω` | keep | by `Tests.Model.Ranks.Omega.hasRank_exists` (finding 2) |
| 61 | def | `counter` | `let x := ref(#0); x ← #1; !x` | keep | |
| 63 | theorem | `mark_alloc` | a mark of rank `n` is allocated under any bound that contains `n` | keep | |
| 69 | theorem | `counter_spec` | under `[RankIn ω β]`, the program returns a natural number | keep | `invP_alloc`, `invP_acc` at rank `ω` |
| 106 | theorem | `counter_safe` | `Adequate counter σ (fun v => ∃ n : Nat, v = #n)` | keep | closed; `RankIn ω ⊤` |

**Findings.**

1. **minor - the infinite rank is manufactured.** `mark N n` is an invariant whose body is `emp`,
   given the rank `ofNat n` by weakening (`hasRank_emp_ofNat`, `HasRank.mono (Rank.zero_le _)`):
   nothing of rank `n` is stored anywhere. The test therefore pins rank inference and
   `RankIn ω β` on a program proof, which is its stated purpose, but it is not an example of a
   program that *needs* `ω`. If the package has one (the interface fixes the rank of the formulas
   at `ω` or above, `HeapLang/Sig/Basic.lean:223-224`, so every case study runs under a bound
   that contains `ω`), a sentence in the docstring pointing to it would place this test; the
   docstring could also say plainly that the marks are artificial.

2. **minor - a test imports a general lemma from another test.** `OrdinalHeap.lean:6, 55` takes
   `hasRank_exists` from `Tests/Model/Ranks/Omega.lean`, a file whose docstring says "Facts at
   the limit rank `ω` of the ordinals that the tests use". It is a general statement ("an
   existential over unbounded finite ranks has the rank `ω`, which instance search does not
   find"), used by three test files (`OrdinalHeap.lean:55`, `Tests/Model/Inv/Tower.lean:109`,
   `Tests/Model/Ranks/RankInference.lean:167`); a user who stores such a body will need it.
   It belongs in `Model/Inv/Ordinals.lean`.

3. **nit - `counter_safe` instantiates both namespaces at `⊤`** (`counter_spec ⊤ ⊤`, l.110): the
   invariant of the counter and the marks share all names. Sound (allocation needs no name in
   the mask), but two disjoint namespaces would read better, and `counter` is the third program
   called "counter" in this directory (`HiddenLibrary.counterBody`/`counterInv`,
   `OrdinalHeap.counter`/`counterBody`), with a different meaning each time.

**Good.** Closed by adequacy; general in the ghost state and the label family until the last
theorem; the manual instance is one line and the proof of `counter_spec` writes no rank.


---

# Part IV. Cross-file findings

**X1. major - the "known" half of `Claims` has no client but these tests, and its one bridge to
the formula layer is itself unused.**
`ProgramLogic/Knowledge/` (critical path) declares, for a family of claims, the validity and the
licence (`Claims.valid`, `licence`, `runOne`, `Consistent`, `gwp_run*`, `valid_of_*`,
`valid_consequence`, `tvalid*`, `TConsistent`) and, on top, what is known and its rules
(`Claims.Generated`, `known`, `known_intro`, `known_cofix`, `known_cofix_map`,
`known_*_pure_step`, `known_plain`, `known_consequence`, `known_gwp_fupdLe`, `known_le_known`;
`Positions.lean` entire; `tknown`, `tknown_intro`, `tknown_cofix`, `tknown_total`;
`AtRank.fits_known`, `fits_tknown`).
- What the formula layer takes from `Claims` (search:
  `grep -rnoE "Claims\.[A-Za-z_.']+|\(callsClaims L [A-Za-z']+\)\.[A-Za-z_']+|callsClaims_[a-zA-Z_]+\.[A-Za-z_']+"`
  over `ProgramLogic/Formula HeapLang Extensions/ProgramLogic/Formula Examples Lib ProofMode Model`):
  only `gwp_run`, `licence`, `runOne`, `valid`, `valid_of_fupdLe`, `family_runOne_spec`,
  `valid_consequence`, `valid_of_plain`, `valid_of_pure_step`, `Consistent.plain`,
  `Consistent.pwp_close` (all in `Calls.lean`) and `tvalid_intro` (`TotalCalls.lean`). What is
  known at the formula layer is the model's `Lattice.known` of the theory's validity, with its own
  copies of the rules (`Theory.known_intro`, `known_cofix`, `known_cofix_map`, `mixed_intro`, …).
- Who uses the "known" half (search: the names above with a `Claims` receiver, by
  `grep -rnE "Claims\.(known|tknown|Generated|plain_known|AtRank\.fits_(known|tknown))|\(?[A-Za-z']+\)?\.known β|\.known \(\.rank|\.known ⊤|\.tknown|callsClaims[^.]*\)\.known|claims[A-Za-z]*\.known|family\.known|\(A\.known|A'\.known|A\.Generated|A'\.Generated"`
  over `NoStepIndex`, each hit read: the hits with a `Theory` receiver, such as `World.known`,
  `(theory L).known`, `T.known`, are not uses of `Claims`): the eight files of `Tests/ProgramLogic/Knowledge/`,
  `Limits/ProgramLogic/UnguardedImport.lean:58-92`, `Limits/ProgramLogic/LinkingLimit.lean:40-55`,
  and `Extensions/ProgramLogic/Knowledge/Replacement.lean`. Nothing in `HeapLang/`, `Examples/`,
  `Lib/`, `ProofMode/`, `Tests/Interface/`: a second search,
  `grep -rnE "\bClaims\.|: Claims\b|Claims B|open Claims|namespace Claims"` over
  `HeapLang Examples Lib ProofMode Tests/Interface Tests/Model Model Prelude`, has no hit at all.
  `ProgramLogic/Formula/Calls.lean:6` imports `Knowledge/Positions.lean` and takes from it
  `Claims.valid_of_plain` alone.
- The one theorem that connects the two, `Formula.callsView_known`
  (`ProgramLogic/Formula/CallsAlone.lean:69-72`: "the local call claims carry a family of claims
  (`callsView`) that knows what the theory knows …, so a library written over a family of claims
  runs on the calls alone"), has no user and no test (`grep -rn "callsView" NoStepIndex`: its own
  file only).
- Within that half, with no use at all, tests included: `Claims.known_of_fupdLe`,
  `plain_known_of_fupdLe`, `negative_elim`, `mixed_intro`, `mixed_elim` (`Positions.lean:42-77`),
  `known_gwp_fupdLe` (`Claims.lean:305`), `pwp_of_claim` (`Claims.lean:167`), `valid_of_wpPre`
  (`:132`), `tknown_cofix` and `tvalid_elim` (`TotalClaims.lean:82, 54`),
  `Claims.withdraw_persistent`, `deposit_persistent`, `Generated.positive`, `Generated.negative`.
`docs/no-step-index-interface.md` l.953 records that these tests were kept as "the rules they are
the last user of". So the question for publication is not about the tests but about the API: if
`Claims.known` is public theory (the documents present it as the general statement of consistent
knowledge, `docs/consistent-knowledge.md` §2), it needs one test that a result proved for a
family of claims arrives at a formula world through `callsView_known`, and the eight tests need
closing (X7); if the formula layer is the supported route, the half and its tests go together,
and `ProgramLogic/Knowledge/` shrinks to what `Calls.lean` uses.

**X2. major - every formula world of the tests is assembled by hand, three times, and none by
the library's sums.** `World.lean:27-122` (96 lines), `MixedWorld.lean:24-91` (74 lines),
`Link.lean:63-138` (76 lines): each writes a slot type, a function from slots to fragments,
`FragmentIn` instances by `⟨slot, rfl⟩`, an algebra per slot by cases, `Handles`/`Connectives`
by `⟨rfl⟩`, and the theory. No file of the directory uses `⊕ₛ`, `Signature.single` on nodes,
`Algebras.single`, `.sum` or the interface's `stdNodes`/`stdAlgebras`
(`grep -rnE "⊕ₛ|stdNodes|stdAlgebras|Algebras\.single|Validities\.single|\.sum\b" Tests/ProgramLogic`:
no hit), although `docs/two-foundations.md` l.1219-1223 says a world of sums "writes none of
these lines" and `HeapLang/Sig/Basic.lean:48, 135` and `Tests/Model/Formula/Sums.lean:119-151`
do it. `MixedWorld.lean` is quoted by the document as the worked case of the construction by
hand and can stay as that one case. Further fixtures are scattered: `ImportReader.lean:41-60`
(`theoryAt`, `level1`, `above`, `theory1`, used by `Formula/Ambient.lean`),
`NativeLeaves.lean` (`levelTwo`), `PrivateReader.lean` (a non-formula world). Recommendation:
one fixture file with the HeapLang world of the calls built by sums (V3) and the level above it;
`Link.lean`'s second world as a sum with one more summand (which is the point that file wants
to make: adding a third party's fragment is one `⊕ₛ`).

**X3. major (structure) - fixtures, tests, limits and library content are not separated.**
- `Limits/` imports `Tests/` in four places (`Limits/ProgramLogic/PlainNotKnown.lean:3`,
  `NoSameRankImport.lean:3` → `Tests/ProgramLogic/Formula/World.lean`;
  `Limits/Model/UpdateLimit.lean:3` → `Tests/Model/Formula/UpdateWorld.lean`;
  `Limits/Model/WorldUpdate.lean:4` → `Tests/Model/Ghost/OneShot.lean`), and `Tests/` imports
  `Limits/` in two (`Knowledge/StoredTask.lean:6`, `Formula/Integration.lean:4`). The limits are
  theorems of the theory (the README lists them); their foundations should not be test files.
- Declarations in test files that only other files use: `World.top` (limits only),
  `Knowledge/Callback.skip`, `demo` (only `Formula/Client.lean`), `Knowledge/Ambient.incr_wp`
  (only `Formula/Ambient.lean:131`), `ImportReader`'s levels (also `Formula/Ambient.lean`).
- Library content in tests: `Formula/Ambient.ambient_preservesFits` (l.32-34, the only
  `CallSpec.PreservesFits` instance for a specification with calls; V14);
  `Formula/Link.lean:45-59`, which declares `Formula.Code.and` and `read_and` in the library's
  namespace (an exception in `README.md:508-509`); `Tests/Model/Ranks/Omega.hasRank_exists`
  (used by three tests); the two `ProgramRank` fields re-proved in three `AtRank` proofs (V5).
- Model-level tests under `Tests/ProgramLogic/`: `Formula/NativeLeaves.lean` (no program),
  `Knowledge/CallbackDecoder.lean` (no program), `WeakestPre/HeapLangBasic.stored_update_run`
  (omits the language), `Knowledge/StoredTask.floor_cellInv` (a restatement of a limit).
Recommendation: a `Fixtures/` (or `Worlds/`) directory that `Tests/` and `Limits/` both import;
the library lemmas into the library; the model-level tests into `Tests/Model/`.

**X4. minor - proofs in the style of before the tactics.** Outside `HiddenLibrary.lean`, the
heap laws are applied raw (`wp_bind; iapply gwp_load $$ Hl; iintro Hl`): 36 applications in 11
files of `Tests/ProgramLogic/` and three more in `Limits/ProgramLogic/`
(`grep -rnE "iapply (gwp|twp)_(load|store|alloc|xchg|fork)\b" Tests/ProgramLogic Limits`), no
`wp_apply` at all, while `HiddenLibrary.lean:137-155, 167` shows that `wp_alloc`, `wp_load`,
`wp_store` and `iinv` work at `pwp β (dec D) J ⊥ E`. Together with the re-fold idiom
`rw [show … = exchange l from rfl]` (`Client.lean:114`, `Integration.lean:111`,
`KnotFactorial.lean:79, 163`), which the case studies avoid by declaring the stored function as
an `abbrev`, this makes the tests read as older than the rest of the package. The interface
document confirms the history: these files were `Examples/ProgramLogic/` before the interface
existed (`docs/no-step-index-interface.md` §11.3). Lean check V19; V11.

**X5. minor - `CallSpec.pwp_close` is pinned three times by the same implementation.**
`Knowledge/Ambient.lean:134`, `Formula/Ambient.lean:114`, `Tests/Interface/Linking.lean:77`, all
`CallSpec.pwp_close incr_step`, where `incr_step` is a pure step. One closed test is enough;
none closes a specification by an implementation with state except through `pwp_link`.

**X6. nit - "link" names four different things.** `Formula/Link.lean` and `MixedLink.lean`:
instantiating a client, proved at an abstract level, at two worlds ("Linking is instantiation",
review guide l.664). `Knowledge/Linking.lean`: `Claims.known_le_known`, a lower family known in
the family above. `WeakestPre/HiddenLibrary.lean`: `CallSpec.pwp_link`.
`Tests/Interface/Linking.lean`: `CallSpec.pwp_close` at a signature. `Knowledge/Mutual.lean`
says "linked twice" for `pwp_close_union` and `known_cofix_map`. The README uses "linking" for
`pwp_link` only. Rename the others by what they do (`Instantiate`, `KnownAbove`, `Close`).

**X7. major - half of the tests stop before a closed statement.** With an adequacy (or
termination) theorem about a closed program: `Formula/Client.lean` (`exchange_safe`), `Link.lean`
(two), `MixedLink.lean` (one), `Integration.lean` (`client_safe`), `ImportReader.lean`
(`main_safe`), `Formula/Ambient.lean` (`main_safe`, `twice_safe`), `Knowledge/KnotFactorial.lean`
(`main_total`, which drops the result, V16), `WeakestPre/HiddenLibrary.lean` (`main_safe`),
`OrdinalHeap.lean` (`counter_safe`), and `HeapLangBasic.load_safe` (still quantified over a
world). Without one, though the file is about programs: `Formula/Positions.lean`,
`Formula/Decorator.lean`, `Knowledge/StoredTask.lean` (no allocation),
`Knowledge/Callback.lean` (declares `demo`, never verifies it), `Knowledge/Mutual.lean` (no
client), `Knowledge/Ambient.lean` (closed against calls, no adequacy), `Knowledge/Linking.lean`
(conditional on `known (.call n)`), `HeapLangBasic.par_pwp` (conditional on a world),
`BackEdge.lean` (conditional on a hypothesis that for HeapLang says "never returns"). A test
whose conclusion follows from hypotheses that no file discharges can hold vacuously. That is
the case of `StoredTask` and `Callback.exchange_isTask` (the handle is never allocated),
`Linking.upper_twice` (the claims of the callback are never proved), `HeapLangBasic.par_pwp` and
`stored_update_run` (the meaning of the labels is assumed), `Decorator.withdraw_wp` and
`deposit_wp` (bridges) and `BackEdge.loop_pwp`. The package's own definition of a test is "one
mechanism of a layer on its smallest instance" (`docs/two-foundations.md` l.1774); these seven
have no instance.

**X8. major - no bridge is ever proved, so replacement is tested only as monotonicity or under an
assumption that a limit refutes.** `Formula/Decorator.lean:90, 99` assume bridges (the first is
false by `Limits.ProgramLogic.PlainNotKnownTask.not_known_of_plain`, V1; the second holds only if
every output claim is known from nothing, V1b); `Knowledge/Replacement.lean:32` assumes one;
`CellList.lean:50, 54` and `Knowledge/Replacement.lean:28, 41` are at polarities that need none,
where the conclusion is monotonicity with `known_plain`. `grep -rnE "bridge" NoStepIndex` finds
bridges only as hypotheses and in docstrings. The supplier of bridges,
`Claims.plain_known_of_fupdLe`, is unused (V18 uses it). Consequence: the README main theorems
`Claims.withdraw`, `Claims.deposit`, `Formula.Theory.withdraw`, `Formula.Theory.deposit` have no
application in which the bridge hypothesis does work, and `Moves.comp` has no application.

**X9. minor - the same programs and statements at two or three layers, without cross-reference.**

| What | Below the interface | At the interface |
|---|---|---|
| the callback that stores itself (`exchange`, `skip`, `demo`) | `Knowledge/Callback.lean:26-33, 106`; `Formula/Client.lean:48-135` | `Examples/Callback.lean:29-128` |
| a task stored in a cell | `Knowledge/StoredTask.lean` | `Examples/StoredTask.lean` |
| factorial by Landin's knot | `Knowledge/KnotFactorial.lean` (`factorial` l.25) | `Examples/LandinsKnot.lean` (`factorial` l.27), `HeapLang/Lib/LandinsKnot.lean` |
| a library against an operation, closed | `Knowledge/Ambient.lean:46-134` | `Tests/Interface/Linking.lean:31-77` (a copy) |
| a consequence of a known claim | `Knowledge/Linking.lean:85` | `Examples/Twice.lean:173` |
| a callback from above / a cycle | `Knowledge/Linking.lean`, `Mutual.lean` | `Examples/Reentrant.lean`, `Examples/EvenOdd.lean` (other programs) |
| `par` (fork and invariant) | `HeapLangBasic.lean:147-195` | `Tests/Interface/Par.lean:23-63` |
| `countdown` (total, induction) | `HeapLangBasic.lean:113-143` | `Tests/Interface/Total.lean:27-52` |
| `load` of an initial location | `HeapLangBasic.lean:226-243` | `Tests/Interface/Adequacy.lean:26-61` |
| a diverging loop | `HeapLangBasic.lean:65-74` | `HeapLang/Lib/Diverge.lean` |
| `reader l := λ _, !#l` | `Integration.lean:31`, `PrivateReader.lean:34` | (`Limits/ProgramLogic/PlainNotKnownTask.lean:103`) |
| the cell decoder "holds `t` and `□ G t`" | `StoredTask.lean:40-47`, `KnotFactorial.lean:34-42`, `Callback.lean:50-64` | (a code at the interface) |
| the even names are infinite | `HiddenLibrary.lean:101-109` | (`Tests/Model/Ghost/Worlds.lean:22-28`) |

Only `Formula/Client.lean:12` names its lower-layer sibling; no test names its case study, and no
case study names its test. Each pair should carry one sentence saying what the lower version
adds, or one of the two should go (answers, question (d)).

**X10. minor - the documents cite tests for what they do not show.**
`docs/two-foundations.md` l.529 gives `Mutual.even_valid` as the example of
`Claims.valid_of_fupdLe` (a degenerate use, V4); l.530 lists `Examples.EvenOdd.parity_known` and
`Examples.Reentrant.step_known` under `Claims.known_cofix_map` (they apply
`Sig.known_cofix_map_pure_step`, the formula layer's copy); l.526-527 `pwp_close_union` with
`Mutual.parity_close` (which does not use the staged hypothesis, V17), and the row of
`CallSpec.pwp_close_family` has no example because there is none anywhere.
`docs/no-step-index-interface.md` §8.1 cites `ProgramLogic/WeakestPre/Link.lean` and
`ProgramLogic/Formula/Import.lean`; both are under `Extensions/ProgramLogic/`. The review
guide's line for `Formula/Positions.lean` promises a bridge for the converse that the file does
not contain (section 9). The README lists as main theorems `Claims.mixed_intro`,
`Claims.known_of_fupdLe`, `Claims.plain_known_of_fupdLe`, `Claims.Generated.positive`,
`Moves.comp`, `gwp_mono_callSpec_persistent`, none of which is applied anywhere (answers, table
of main theorems).


**Good across the directory.** Proof hygiene is clean: no `sorry`, `admit`, `axiom`,
`native_decide`, `set_option`, `erw` or bare `simp` in the 26 files
(`grep -rnE "\bsorry\b|\badmit\b|^axiom|native_decide|set_option|\berw\b"` and a search for
`simp` not followed by `only`: no hit); the only fragile idioms are two `rw [show … from rfl]`
(X4) and one `change` (`CallbackDecoder.lean:41`). Every file has a module docstring that
is accurate about the statements proved (the titles are another matter, question (f)), and its
definitions carry docstrings. The statements are general where generality is free (bound,
decoder, mask, base, ghost state are variables in most files). The closed tests go all the way
to `Adequate` from every state, with no intermediate assumption. And the directory does contain
the package's only evidence for several things the theory claims (answers, question (b)), so
the remedy is to repair and regroup it, not to delete it.


---

# Part V. Answers to the questions

## (a) Tests, fixtures, worked examples, library content

History first, because it explains the mixture: the interface document records that these 26
files were `Examples/ProgramLogic/{Basics,Formula,Knowledge}/` before the interface existed and
were renamed to `Tests/ProgramLogic/` when the case studies were rewritten at the interface
(`docs/no-step-index-interface.md` §11.3, l.944-953: "`Knowledge/…` → `Tests/ProgramLogic/Knowledge/`,
reduced to the rules they are the last user of"). They are therefore at once the old examples,
the documents' worked cases, and the last users of some rules.

| File | Role | Cited by the documents (lines naming it: `two-foundations.md` / `consistent-knowledge.md`) |
|---|---|---|
| `Formula/World.lean` | **fixture** (3 closing `example`s); foundation of 7 tests and 3 limits | 3 / 0 |
| `Formula/NativeLeaves.lean` | test of the **model** (no program); worked case of "formulas as labels" | 9 / 0 |
| `Formula/Client.lean` | test (closed) and **fixture** for `Link`, `MixedLink` | 3 / 0 |
| `Formula/Link.lean` | test (closed twice) + a second hand-made world + two declarations in the **library's namespace** | 2 / 0 (README 1) |
| `Formula/MixedWorld.lean` | **fixture** and the documents' worked case of a world assembled by hand | 4 / 0 |
| `Formula/MixedLink.lean` | test (two `example`s) | 1 / 0 |
| `Formula/Integration.lean` | test (closed) + two statements that are **limits** | 8 / 0 |
| `Formula/CellList.lean` | test | 3 / 0 |
| `Formula/Positions.lean` | test, conditional; worked case of the position table | 2 / 0 |
| `Formula/Decorator.lean` | test, conditional on bridges; worked case of replacement | 1 / 0 |
| `Formula/PrivateReader.lean` | **fixture** for `ImportReader` | 0 / 0 |
| `Formula/ImportReader.lean` | test (closed) and **fixture** (the level above) for `Formula/Ambient` | 1 / 0 |
| `Formula/Ambient.lean` | test (closed twice) + one instance that is **library content** | 3 / 0 |
| `Knowledge/StoredTask.lean` | test, not closed; **fixture** for `KnotFactorial`; one restated limit | 1 / 1 |
| `Knowledge/KnotFactorial.lean` | test (closed: termination) | 0 / 2 |
| `Knowledge/Callback.lean` | **worked example** of where the two foundations meet; fixture for `Client`, `CallbackDecoder` | 11 / 7 |
| `Knowledge/CallbackDecoder.lean` | test of the **model's combination** (no program) | 2 / 4 |
| `Knowledge/Mutual.lean` | worked example of linking a cycle; not closed | 4 / 5 |
| `Knowledge/Ambient.lean` | **fixture** (for `Formula/Ambient`, `Linking`, `Tests/Interface/Linking`) and test | 1 / 3 |
| `Knowledge/Linking.lean` | worked example of `known_le_known`; conditional | 5 / 5 |
| `Knowledge/Replacement.lean` | test (three `example`s) | 1 / 0 |
| `WeakestPre/HeapLangBasic.lean` | six tests; one is model-level | 1 / 0 |
| `WeakestPre/BackEdge.lean` | test with no instance | 0 / 0 |
| `WeakestPre/HiddenLibrary.lean` | test (closed); the documents' example of what a test is | 4 / 4 |
| `WeakestPre/Nested.lean` | test | 1 / 0 |
| `WeakestPre/OrdinalHeap.lean` | test (closed) | 1 / 0 |

(Counts: lines matching `Tests[./]ProgramLogic[./]<Dir>[./]<File>` in each document; they
undercount later mentions by bare file name.)

Content that belongs in the library: `Formula/Ambient.ambient_preservesFits` (as
`CallSpec.PreservesFits.triples`, V14); `Formula/Link.lean:45-59` `Formula.Code.and`, `read_and`
(either a fragment of the library or a declaration in the test's own namespace);
the `ProgramRank` fields of HeapLang at any rank (V5: `ProgramRank.mono heapLangProgramRank`);
`Tests/Model/Ranks/Omega.hasRank_exists` (outside this directory, imported by
`OrdinalHeap.lean`); a polarity vocabulary (`Polarity.only`, `Polarity.none`) for the three tests
that write `⟨(· = c), fun _ => False⟩`. Content that belongs in `Limits/`:
`Integration.lean:118-133`, `StoredTask.floor_cellInv`.

What `Limits/` takes: `Limits/ProgramLogic/PlainNotKnown.lean:3` and `NoSameRankImport.lean:3`
import `Formula/World.lean`, and `PlainNotKnownTask.lean` opens it; they take `level`, `theory`,
`known`, `plain`, `Know`, `CallClaim`, `WProp`, `Generated`, `top` (declared only for them),
`callClaim`, `task`, `pt`. No other file of this directory is imported by `Limits/`.
`Tests/Interface/Linking.lean` imports `Knowledge/Ambient.lean` (`incrSpec`, `twice`, `client`,
`incr`, `incr_step`).

## (b) Capabilities that only the tests show

"Interface" below means `HeapLang/Sig/`, `Examples/`, `HeapLang/Lib/`, `Tests/Interface/`.
Searches: `grep -rnlE "Moves\b|withdraw|deposit|Polarity"`, `"\.above\b|Level\.Above|import_plain|import_known|promoteCall"`,
`"CallSpec\.|pwp_link|pwp_close"`, `"storedUpdate"` over `HeapLang Examples Tests/Interface Lib ProofMode`.

| Capability | Tested in | Elsewhere | Only evidence? | At the library's generality? | Why below the interface |
|---|---|---|---|---|---|
| closing one's own call specification (`CallSpec.pwp_close`) | `Knowledge/Ambient`, `Formula/Ambient` | `Tests/Interface/Linking` (a copy, at `S.level.gwpAt`) | no (three copies of one pure implementation) | HeapLang; implementation by a pure step only | the interface's `WP` is against the calls of the knowledge; the copy shows that `S.level.gwpAt G J` can say it |
| linking with a hidden library (`pwp_link`) | `WeakestPre/HiddenLibrary` | nowhere | **yes** | one library, residual `J = ∅`, `Frames.empty` | same; could be stated at `S.level.gwpAt` |
| two specifications closed together (`pwp_close_union`) | `Knowledge/Mutual` | nowhere | **yes**, and not in the case that needs it (V17) | general in the world | same |
| a family of claims with its own labels, decoder and bound (`Claims`, `AtRank`) | `Knowledge/StoredTask`, `Callback`, `KnotFactorial` | at the interface a claim is a formula | **yes** for the claims layer | every rank `r`; `Callback` general in the base | the interface fixes `Form S.nodes S.asks` and `S.level.dec G` |
| known claims against a non-empty ambient specification | `Knowledge/Ambient`, `Linking`; `Formula/Ambient` (`callsTheory … (ambient f)`) | interface theories are against `∅` (`HeapLang/Sig/Basic.lean:144`) | **yes** | needs an instance that is in the test (V14) | the interface installs the calls against `∅` |
| a lower family known above (`known_le_known`) | `Knowledge/Linking` | nowhere | **yes**; conditional | same bound and decoder only | claims layer |
| consequence of a known claim | `Knowledge/Linking` | `Examples/Twice.lean:173` (formula layer) | yes for `Claims.known_consequence` | `R := emp` | — |
| coinduction over a family (`known_cofix_map`) | `Knowledge/Mutual` | `Examples/EvenOdd`, `Reentrant` (formula-layer copy) | yes for the `Claims` rule | `ι := id` | — |
| total claims of a measure at the claims layer (`tknown`) | `Knowledge/KnotFactorial` | interface: `Sig.known_twp` etc. through `Formula/TotalCalls.lean` | yes for `tknown`; **the formula layer's total calls have no test below the interface** | every rank | claims layer |
| positions and variance (mixed positions) | `Formula/Positions` (the `Theory` rules) | nowhere | **yes**; the `Claims` originals are applied by nothing | one world, not closed | no such rule at the interface |
| replacement (`Moves`, withdraw, deposit) | `Formula/CellList`, `Decorator`, `Knowledge/Replacement` | nowhere | **yes**; bridges only assumed (X8) | general statements in `Knowledge/Replacement` | an extension, not offered at the interface |
| the level above and imports (`Level.Above`, `import_plain`, `import_known`) | `Formula/ImportReader`, `Formula/Ambient`; readings in `NativeLeaves` | algebra side in `Tests/Model/Formula/Sums.lean:164-166`; the limit `NoSameRankImport` | **yes** for programs | one step (rank 0 to 1); `import_plain` only at `CallSpec.le_refl` | "one bound per signature" (`docs/no-step-index-interface.md` §8.1) |
| a claim made known from a plain weakest precondition, no step (`Theory.known_of_wp`) | `Integration`, `ImportReader`, `Formula/Ambient` (and two limits) | withheld at the interface | **yes** | — | withheld on purpose |
| calls and stored updates in one theory | `MixedWorld`, `MixedLink`, `Integration` | the interface has both; `Tests/Interface/Saved.lean:69-76` one introduction and elimination, no program | `Integration` is the only program proof that uses a stored update | one hand-made world | not: could be written at the interface |
| a third party's fragment in a world | `Formula/Link` (`Code.and`, `optionOps`) | `Tests/Interface/Extended.lean`, `Tests/Model/Formula/ThirdParty.lean` | no | — | not |
| one proof at several worlds | `Client` at `World`, `Link`'s world, `MixedWorld` | every interface proof is at a variable `S : Sig` | no | abstract level and theory | not |
| a weakest precondition stored natively in an invariant (`HasRank.pwp`) | `WeakestPre/Nested` | codes at the interface | yes for the instance | every language; `J = ∅` only | the interface stores claims, not weakest preconditions |
| a body ranked by hand at `ω` | `WeakestPre/OrdinalHeap` | every signature runs at rank `ω` or above | the only manual rank instance on a program | the marks are artificial | not |
| two routes of storage; decoders that know the same (`storable_and_fits_known`, `same_known_of_fitsAll`) | `Knowledge/Callback`, `CallbackDecoder` | nowhere | **yes** (both README main theorems of `Model/Combined/`) | rank 0 for the second | claims layer |
| the raw coinduction rules (`gwp_cofix_map`, `gwp_of_pure_step_self`), "no `twp` of a loop" | `WeakestPre/HeapLangBasic` | tactics (`wp_cofix`) at the interface | yes for these rules | every bound and decoder | below the tactics |

So: for ten capabilities (the rows marked **yes**) a file of this directory is the only evidence
in the package, and seven more rows are the only evidence for one rule, instance or proof. For
five of the ten the evidence is conditional or degenerate (`pwp_close_union`, `known_le_known`,
positions, replacement, and `pwp_link` in its side condition). Three rows could be written at
the interface and are below it only by history (mixed worlds, one proof at several worlds, a
third party's fragment).

## (c) Coverage, and the negative tests

Main statements of `ProgramLogic/` and `Extensions/ProgramLogic/` with **no test and no use
outside their own file** (each confirmed by `grep -rnE "\b<name>\b" NoStepIndex`, comment lines
dropped, and for names shared between layers by reading the receiver of each hit):

- `ProgramLogic/WeakestPre/`: `CallSpec.pwp_close_family` (`Call.lean:102`),
  `gwp_mono_callSpec_persistent` (`Simulation.lean:152`), `pwp_mono_bound` (`Simulation.lean:96`),
  `twp_mono_fupdLe`; the instance `HasRank.twp` (`Fits.lean:143`) has no test.
  Used by one test only: `gwp_cofix_map`, `gwp_of_pure_step_self`, `wpPre_pure_step_elim`
  (`HeapLangBasic`), `pwp_pcoind` (`BackEdge`), `twp_mono_bound` (`KnotFactorial`),
  `CallSpec.pwp_close_union` (`Mutual`).
- `ProgramLogic/Knowledge/`: `Claims.valid_of_wpPre` (`Claims.lean:132`), `pwp_of_claim` (`:167`),
  `Consistent.wpStep_relative` (`:204`), `known_gwp_fupdLe` (`:305`); `known_of_fupdLe`,
  `plain_known_of_fupdLe`, `negative_elim`, `mixed_intro`, `mixed_elim`
  (`Positions.lean:42, 52, 63, 70, 75`); `tvalid_elim`, `tknown_cofix` (`TotalClaims.lean:54, 82`).
  Used by one test only: `known_le_known`, `known_consequence` (`Linking`), `known_cofix_map`
  (`Mutual`), `tknown_intro`, `tknown_total`, `AtRank.fits_tknown` (`KnotFactorial`).
- `ProgramLogic/Formula/`: `triples_le_callsRelative` (`Calls.lean:172`), `Theory.plain_tripleClaim`
  (`:262`), `triples_le_knownRuns` (`:317`), `known_of_knownRuns` (`:509`), `known_consequence`
  (`:537`), `known_gwp_fupdLe` (`:559`), `pwp_of_tripleClaim` (`:611`), `pwp_of_tripleClaim_wand`
  (`:622`), `callsView_known` (`CallsAlone.lean:69`), `Code.eval_totalCallPost_totalCallClaim`
  (`TotalCalls.lean:111`), `Code.totalCall` (`:118`). Used by one test only:
  `Theory.known_of_fupdLe`, `mixed_elim` (`Positions`; `Theory.mixed_intro` is in `Model/`),
  `pwp_of_callClaim_wand` (`Decorator`), `knownRuns_spec_of_known` (`Formula/Ambient`),
  `known_wp_wand` (`Integration`). **No file of this directory tests `TotalCalls.lean`.**
- `Extensions/ProgramLogic/`: `CallSpec.Frames.union`, `.family`, `.sep_spec`
  (`WeakestPre/Link.lean:49-59`), `pwp_close_frame` except inside `pwp_link`;
  `Level.Above.known_wp_wand` (`Formula/Import.lean:71`), `import_plain_triple` and
  `known_wp_wand_triple` except inside their file; `Theory.plainKnown_of_ne`,
  `known_le_plainKnown`, `withdraw_persistent`, `deposit_persistent`, `Theory.negative`
  (`Formula/Replacement.lean:39-98`); `Claims.withdraw_persistent`, `deposit_persistent`,
  `Generated.positive`, `Generated.negative` (`Knowledge/Replacement.lean:42-75`).
  Used by one test only: `pwp_link` (`HiddenLibrary`), `import_known` (`Formula/Ambient`),
  `Theory.withdraw_inject`, `deposit_inject` (`Decorator`), `Theory.positive`,
  `Theory.Generated.positive` (`CellList`), `Claims.negative`, `positive`, `deposit`
  (`Knowledge/Replacement`).
- The documents' own list of untested rules (`docs/two-foundations.md` §6) is shorter than this
  one: it does not name `Claims.mixed_intro`, `Claims.known_of_fupdLe`,
  `Claims.plain_known_of_fupdLe`, `gwp_mono_callSpec_persistent`, `Claims.known_gwp_fupdLe`,
  `Theory.known_consequence`.

Negative tests. The directory has no `#guard_msgs`; every negative test is a theorem or an
`example` whose statement is a negation or an entailment to `False`, so it pins the failure by
proof, not by an error message:

| Where | Statement | What it pins |
|---|---|---|
| `HeapLangBasic.lean:92` `loop_twp_false` | `twp β d E loopProg Φ ⊢ ∀ σ, stateInterp σ -∗ fupd β d E E False` | a diverging program has no total weakest precondition (the least fixed point admits no coinduction) |
| `Nested.lean:74, 78` | `¬RankIn 6 (.rank 6)`, `¬RankIn (max b r) (.rank b)` | the bound `.rank b` does not contain the rank of an invariant that stores a weakest precondition under it |
| `Integration.lean:123` | not every generated knowledge eliminates a stored update | an instance of `Limits.Model.UpdateLimit.not_storedUpdate_elim_generated` |
| `Integration.lean:129` | `¬ ∀ G, theory.Generated G → ∀ c, G c ⊢ known c` | a claim of a generated knowledge need not be known (general form: V12) |
| `StoredTask.lean:61` `floor_cellInv` | the handle of a floored cell at a rank below is `False` | a restatement of `Limits.Model.FloorHandle.floor_invAt` |
| `NativeLeaves.lean` `ground_interp_call`, `ground_interp_node`, `above_interp_call` | a formula of the rank of the level reads as `False` at the ground level, as its meaning above | the readings by rank |
| `Decorator.lean:57` `input_ne_decorated` | the input and output claims differ | that the polarity is not degenerate |

What is missing among negative tests: nothing shows that a rule *without* its side condition
fails at this layer except through `Limits/` (which is the right place); and no test checks an
elaboration failure (for example that `HasRank` is not found for `pwp (.rank 6)` at rank 5, or
that `wp_apply` refuses a claim of the wrong mask). For a directory of tests of tactics-free
rules that is acceptable.

## (d) Duplication, and the test / case-study pairs

The table of twins is in X9. No file of `Tests/ProgramLogic/` mentions `Examples`, "case study"
or "interface" in its text, and no file of `Examples/`, `HeapLang/` or `Tests/Model/` mentions
`Tests/ProgramLogic` (`grep -rnE "StoredUpdate|Examples/|Examples\.|case study|interface" Tests/ProgramLogic`:
no hit; the reverse search finds only the import of `Tests/Interface/Linking.lean`). The review
guide says it once (`Mutual.lean`: "The case study at the interface is `Examples/EvenOdd.lean`").

| Pair | What the version below the interface adds | Verdict |
|---|---|---|
| `Knowledge/StoredTask.lean` / `Examples/StoredTask.lean` | labels of its own with no native label, the bound `.rank (succ r)` at every `r`, `fits_isTask`. It lacks what the case study has: allocation, a closed program, adequacy | **shrink** to the decoder, `knot_isTask` and `storeSelf_isTask` as the claims-layer worked case, add the allocation or say it is the fixture of `KnotFactorial`; move `floor_cellInv` to `Limits/`. **Go** if the claims-layer `known` goes (X1) |
| `Knowledge/Callback.lean` / `Formula/Client.lean` / `Examples/Callback.lean` | `Callback`: the two routes of storage on real ghost state, a client one rank up at every `r` (only uses of `storable_and_fits_known`). `Client`: the proof at an abstract level and theory, instantiated at three worlds, at rank 0 | `Callback`: **shrink** to "Two routes of storage" and "A client one rank up"; `exchange_isTask` is the third proof of one statement. `Client`: **stay** (it is what `Link` and `MixedLink` instantiate), taking its programs from `Examples/Callback.lean` |
| `Knowledge/KnotFactorial.lean` / `Examples/LandinsKnot.lean`, `HeapLang/Lib/LandinsKnot.lean` | the only test of `Claims.tknown`, `tknown_intro`, `tknown_total`; a measure on claims. The interface versions conclude more (`main_adequate` returns 120 and terminates) | **stay** only if `tknown` stays; restate `main_total` (V16) |
| `Knowledge/Mutual.lean` / `Examples/EvenOdd.lean` | linking as operations, the cycle by passing the other function as an argument, the claims-layer coinduction over a family. Different program; not closed; two rules applied degenerately | **restate**: a client and adequacy; V4, V17 |
| `Knowledge/Linking.lean` / `Examples/Twice.lean`, `Examples/Reentrant.lean` | the only uses of `known_le_known` and `Claims.known_consequence`; a lower library parametric in tokens | **stay** if X1 stays, with a closed instance |
| `Knowledge/Ambient.lean` / `Tests/Interface/Linking.lean` | generality in bound and decoder; it is the original | **stay**; the interface file shrinks to instantiations (V6) |
| `HeapLangBasic` `par`, `countdown`, `load` / `Tests/Interface/{Par,Total,Adequacy}.lean` | the raw laws; `par_pwp` is conditional on a world | **shrink**: keep sections 1 to 3, let the interface tests own the rest |
| `HeapLangBasic.stored_update_run` / `Tests/Model/Foundations/StoredUpdate.lean` | not the same story: a label that depends on its name (`invAt_alloc_dep`) against an update stored as a known claim | **move** to `Tests/Model/Inv/` and rename, so that the two are not confused |
| `Knowledge/StoredTask.lean`, `KnotFactorial.cellInv_alloc_self` / `Tests/Model/Foundations/StoredUpdate.lean` | the same story one layer up: a cell holds `□ G c`, is allocated from its own handle (`invAt_alloc_self` in both), and whoever takes the claim out runs it (`cell_run` there, `gwp_run_cell` here) | **document**: neither docstring names the other; one sentence each |
| `Formula/Integration.lean` / `Tests/Model/Formula/UpdateWorld.lean`, `Tests/Interface/Saved.lean:69-76` | the only program whose proof runs a stored update taken from a cell | **stay**; move its two limits |

Between the tests themselves: the statement "`demo` is adequate" four times
(`Client.exchange_safe`, `Link.lean:156, 160`, `MixedLink.lean:29`); `pwp_close incr_step` three
times (X5); the three `*_interp_native_true` of `NativeLeaves` (V10);
`Positions.wrapper_run_plain` and `wrapper_run_known` with identical statements (kept apart by
`scripts/naming-allow.txt:42-44`); `Mutual.even_valid` and `odd_valid`.

## (e) Hand-written worlds

Lines a file spends on signature, algebras, validities, theory, instances, decoder and family
before its first statement about a program, against lines of statements and proofs:

| File | Setting | Statements and proofs | Kind of setting |
|---|---|---|---|
| `Formula/World.lean` | 96 | 12 | formula world by hand (the shared fixture) |
| `Formula/MixedWorld.lean` | 74 | 21 | formula world by hand, two asks |
| `Formula/Link.lean` | 76 + 40 | about 50 | a second formula world by hand; a third party's fragment |
| `Formula/Client.lean` | 19 | 84 | none (abstract level) |
| `Formula/Integration.lean` | 30 | 73 | codes and claims |
| `Formula/Positions.lean` | 21 | 55 | codes and claims |
| `Formula/Decorator.lean` | about 55 | about 100 | claims, polarity, six abbreviations of one contract |
| `Formula/PrivateReader.lean` | 22 | 18 | a non-formula world |
| `Formula/ImportReader.lean` | 26 | 75 | the level above, by hand |
| `Formula/Ambient.lean` | about 10 | about 120 | one instance |
| `Formula/CellList.lean`, `MixedLink.lean`, `NativeLeaves.lean` | 6, 0, about 18 | 28, 9, about 90 | |
| `Knowledge/StoredTask.lean` | 62 | 54 | labels, ghost state, decoder, family, `AtRank` |
| `Knowledge/Callback.lean` | 64 | about 80 | the same, with native labels and saved propositions |
| `Knowledge/KnotFactorial.lean` | about 55 | about 80 | decoder, family, `AtRank`, order (reuses `StoredTask`'s labels) |
| `Knowledge/Mutual.lean`, `Ambient.lean`, `Linking.lean` | 0 (44, 8, 27 of definitions) | about 110, 90, 40 | families with a constant decoder |
| `WeakestPre/HiddenLibrary.lean` | 26 + 13 | about 100 | two `CallSpec` structures; names |
| `WeakestPre/OrdinalHeap.lean` | about 30 | about 50 | marks and ranks |
| `WeakestPre/HeapLangBasic.lean`, `BackEdge.lean`, `Nested.lean`, `Knowledge/Replacement.lean` | 0 | all | |

For comparison `Examples/Callback.lean` has 128 lines and no setting.

How often the text repeats: the formula world three times (246 lines: `World`, `MixedWorld`,
`Link`); the claims-layer world of a heap cell holding claims three times (about 180 lines:
`StoredTask`, `Callback`, `KnotFactorial`), with the same decoder and the same two `ProgramRank`
fields. What would remove it:
1. For the formula worlds nothing new is needed: `Signature.single … ⊕ₛ …`, `Algebras.single … .sum …`
   and `Level.ground` already exist, and `stdNodes`/`stdAlgebras` of `HeapLang/Sig/Basic.lean:48, 135`
   are generic in the asks. A fixture written with them is about 15 lines (V3). If below-interface
   worlds are meant to be written by users, moving `stdNodes`, `stdAlgebras` and a
   `heapLevel asks r` out of `Sig/` into `HeapLang/` would make that official.
2. For the claims-layer worlds: `Claims.AtRank` from `heapLangProgramRank` (V5), and one generic
   "cell decoder" (`fun G l => ∃ v, l ↦ v ∗ □ body G v`, with its `DecBelow` lemma) in `Lib/` or
   in a fixture, of which the three files are instances.
3. `CallSpec.PreservesFits.triples` (V14) for theories against a non-empty specification.
4. `Level.above_algebraIn` (`Extensions/Model/Formula/Above.lean:91`) already gives
   `Connectives (level1 J) El`; it applies to declared algebra families, which a world built by
   sums has (`ImportReader.lean:49-51` writes `⟨⟨rfl⟩⟩` because its world is by hand).

## (f) Names, docstrings, titles; legacy

- **Legacy, in the literal sense**: the directory is the former `Examples/ProgramLogic/`
  (`docs/no-step-index-interface.md` §11.3). Signs of it in the text: the raw heap laws and the
  re-fold idiom (X4); worlds assembled by hand from before the sums (X2); `Limits/` importing a
  "test" world, because the limits were once files of the same example directory (X3); the
  claims-layer files "reduced to the rules they are the last user of" (X1); the programs that
  the case studies later re-declared (X9); "formula tier" (`World.lean:9`); "The predicativity
  limit" (`Nested.lean:68`).
- **Titles that say more than the file does**: `Knowledge/StoredTask.lean` "A task stored in the
  invariant it opens" (the invariant is never allocated); `Knowledge/Mutual.lean` "linked twice" (never linked
  with a client); `Formula/Decorator.lean` (its two central theorems are conditional on bridges,
  one of which is false); `Knowledge/Ambient.lean` "…, closed" (closed against calls, no closed
  theorem); `WeakestPre/BackEdge.lean` "A back edge right after a return" (the docstring itself
  says no `e₀` here returns); `Tests/Interface/Linking.lean` "Linking at a signature" (it is the
  general rule instantiated).
- **Names**: "link" for four things (X6); `counter` for three programs
  (`HiddenLibrary`, `OrdinalHeap`); `incr` for two (`Knowledge/Ambient.incr` adds one,
  `HiddenLibrary.incr` increments a cell); `Ambient.lean` twice (`Formula/`, `Knowledge/`) and
  `Replacement.lean`, `Positions.lean`, `Linking.lean`, `StoredTask.lean`, `Callback.lean` each
  under two or more directories, so that a bare file name in the documents is ambiguous;
  `HeapLangBasic.stored_update_run` against `Tests/Model/Foundations/StoredUpdate.lean`.
  Exceptions of the naming lint exist only for this directory's fixtures and near-duplicates
  (`scripts/naming-allow.txt`: `Formula.World.*`, `factLt`, `wrapper_run_plain`/`_known`).
- **Docstrings**: accurate in almost every file about what is proved; what they omit is the
  relation to the other layers (no test names its case study or its model-level sibling) and
  the conditions (`par_pwp`, `Decorator`). `BackEdge.lean` and `MixedWorld.lean` are the two
  that say plainly what they do not show.

## The questions of the first brief, where not answered above

**Rules of the README's "Main theorems": which test or example applies each, and is the
application convincing?**

| Main theorem | Applied by | Judgment |
|---|---|---|
| `gwp_cofix` | the tactic `wp_cofix` (`ProofMode/Cofix.lean`), so every loop of `Examples/` and `HeapLang/Lib/`; in this directory through `gwp_acc` in `HeapLangBasic.loop_pwp` and `BackEdge` | convincing (at the interface) |
| `pwp_adequacy` | through `pwp_adequacy_heap`: seven tests of this directory, four limits, `HeapLang/Sig/Adequacy.lean` | convincing |
| `twp_total` | through `twp_total_heap`: `KnotFactorial.main_total`; `HeapLang/Sig/Adequacy.lean` | convincing |
| `CallSpec.pwp_close` | `Knowledge/Ambient.lean:134`, `Formula/Ambient.lean:114`, `Tests/Interface/Linking.lean:77`; in the library `Claims.Consistent.pwp_close`, hence every elimination of a known claim | convincing; the direct tests are one pure implementation three times |
| `CallSpec.pwp_close_union` | `Mutual.lean:102` only | **contrived**: both steps are against `∅`, `pwp_close` suffices (V17); no client |
| `gwp_mono_callSpec_persistent` | nothing | **no application** |
| `CallSpec.pwp_close_frame` | only inside `pwp_link` | indirect |
| `CallSpec.pwp_link` | `HiddenLibrary.lean:173` only | convincing for one library; side condition only at `Frames.empty` |
| `Claims.known_consequence` | `Linking.lean:87` only | fair (`R := emp`, conditional on unproved claims) |
| `Claims.known_cofix_map` | `Mutual.lean:180` only | fair (`ι := id`, `P := emp`); the examples the document lists use the formula-layer copy |
| `Claims.valid_of_fupdLe` | `Mutual.lean:166, 175` (degenerate, V4); really used inside the library (`Positions.lean:50`, `Calls.lean:469`, hence `Theory.known_of_fupdLe` in `Formula/Positions.lean:79` and `import_known` in `Formula/Ambient.lean:152`) | the direct test is **contrived**; the indirect uses are convincing |
| `Claims.known_of_plain` | `Knowledge/Ambient.lean:79`, `Linking.lean:36`, `Limits/ProgramLogic/LinkingLimit.lean:43` | fair |
| `Claims.known_of_fupdLe` | nothing (the `Theory` copy: `Formula/Positions.lean:79`) | **no application** |
| `Claims.plain_known_of_fupdLe` | nothing | **no application** (V18 would be one) |
| `Claims.mixed_intro` | nothing (the `Theory` copy: `Formula/Positions.lean:50`) | **no application** |
| `Moves.wand` | `Knowledge/Replacement.lean:29, 36, 42, 45`, `Decorator.lean:54` | fair |
| `Moves.comp` | nothing | **no application** |
| `Claims.withdraw` | only through `Claims.positive` at `Knowledge/Replacement.lean:41` | **contrived**: no negative claim, so it is monotonicity |
| `Claims.deposit` | `Knowledge/Replacement.lean:35` (bridge assumed); through `Claims.negative` at l.28 | **contrived** |
| `Claims.Generated.positive` | nothing (the `Theory` copy: `CellList.lean:54`) | **no application** |
| `Formula.Theory.known_plain` | `Formula/Positions.lean`, `Decorator.lean`, three limits, the import and replacement extensions | convincing |
| `Formula.Theory.known_wp` | the case studies (`Examples/Callback`, `EvenOdd`, `Reentrant`, `StoredTask`, `Twice`, …), five tests here | convincing |
| `Formula.Theory.Generated.valid_of_fupdLe` | inside the library only (`Calls.lean:487, 506`, `Import.lean:112`) | indirect, convincing through `import_known` |
| `Formula.Theory.withdraw`, `deposit` | `Decorator.lean:90, 99` through `withdraw_inject`, `deposit_inject`, under assumed bridges; `CellList.lean:50` through `Theory.positive` | **contrived or vacuous** (V1, V1b) |
| `Formula.Level.Above.import_plain` | `ImportReader.lean:86` (a reader with a private invariant, for every `f`); `Formula/Ambient.lean:73` | **convincing**; only at `CallSpec.le_refl` |
| `Formula.Level.Above.import_known` | `Formula/Ambient.lean:152` (`twice_safe`) | **convincing**, closed by adequacy |
| `Formula.Theory.known_total` | only by `Theory.known_twp_triple` in its own file, reaching `Examples/EvenOdd.lean:223` and `HeapLang/Lib/LandinsKnot.lean:163` through `Sig.known_twp(_triple)` | convincing at the interface; no test in this directory |
| `Formula.Level.Above.fupdLe`, `Formula.Theory.storedUpdate_elim`, `Formula.Code.handle_acc` | `Formula/Ambient.lean:80`; `Integration.lean:112` and others; many | convincing |
| `same_known_of_fitsAll`, `storable_and_fits_known` (`Model/Combined/`) | `CallbackDecoder.lean:47`; `Callback.lean:128`; nothing else | convincing, single |

Seven main theorems have no application at all (`gwp_mono_callSpec_persistent`,
`Claims.known_of_fupdLe`, `Claims.plain_known_of_fupdLe`, `Claims.mixed_intro`, `Moves.comp`,
`Claims.Generated.positive`, and `pwp_close_frame` outside `pwp_link`); five are applied only in
a way that does not need them (`pwp_close_union`, the direct `valid_of_fupdLe`, `Claims.withdraw`,
`Claims.deposit`, `Theory.withdraw`/`deposit`).

**The language.** HeapLang only. The one `Language` instance is HeapLang's, in the dependency
(`.lake/packages/iris/Iris/Iris/HeapLang/Instances.lean:23`), and the one `ProgramG` instance is
`heapLangProgramG` (`HeapLang/Basic.lean:33`; search:
`grep -rnE "instance[^:]*:\s*(ProgramG|Language)\b" NoStepIndex`). The generality of
`ProgramLogic/` in the language is exercised only in that some tests are *stated* for every
language and so check that the rules elaborate without HeapLang: `WeakestPre/BackEdge.lean`,
`WeakestPre/Nested.lean`, `Knowledge/Replacement.lean`, and syntactically
`Formula/NativeLeaves.lean` (`callsOnly Nat Nat`, `{Expr Val : Type}`). No second language is
instantiated anywhere, so nothing tests that the abstraction (`Language`, `ProgramG`,
`ProgramRank`) is the right one for another language; a ten-line toy language with one adequacy
theorem would.

**Setting against specification, per file**: the table of (e). **Theory inside tests**: the
library content listed in (a); the worked examples of the documents are `Knowledge/Callback`,
`Linking`, `Mutual`, `Formula/MixedWorld`, `Decorator`, `Positions`, `NativeLeaves`; legacy of an
earlier design is the list of (f).


---

# Part VI. Overall judgment

**Is `Tests/ProgramLogic/` publication-ready? No, not as it stands.** Nothing in it is wrong as
Lean (I found no false statement; `Decorator.withdraw_wp` is a true implication from a false
hypothesis), and several files are good tests by any standard: `Formula/Integration.lean`,
`Formula/ImportReader.lean`, `Formula/Ambient.lean` (`twice_safe`), `WeakestPre/HiddenLibrary.lean`,
`WeakestPre/Nested.lean`, `HeapLangBasic.loop_twp_false`. But measured against the owner's
criterion ("only the theory … and minimal examples, in clear and clean state", "get rid of any
legacy code") the directory is the least clean part I have read:

- It is the old example suite under a new name. What it tests is decided by what the old
  examples happened to use, not by what the library promises: seven README main theorems of the
  program logic have no application anywhere, five more are applied only where they are not
  needed, and the formula layer's total calls have no test at this level, while one pure
  implementation closes the same call specification three times and one adequacy statement is
  proved four times.
- Half of the files about programs end before a closed statement, and two of them rest on
  hypotheses that cannot be met (`BackEdge`, `Decorator.withdraw_wp`). A reader who follows the
  documents' citations (`Mutual.even_valid` for `valid_of_fupdLe`, `Decorator` for replacement,
  `Linking` for `known_le_known`) finds conditional or degenerate uses.
- Fixtures, tests, limits, worked examples and bits of library are in one directory, with
  `Limits/` importing `Tests/` and `Tests/` importing `Limits/`, and the shared world built in a
  way the documents say nobody needs to write.
- The eight files of `Knowledge/` test an API (`Claims.known` and its rules) that nothing else in
  the package uses and whose bridge to the formula layer is untested. Whether they are legacy
  depends on a decision about that API which the package has not made explicit.

**Three things to fix first.**

1. **Decide the status of the claims-layer knowledge (X1), then make its tests match.** If
   `Claims.known`, `known_le_known`, `tknown`, `Positions.lean` are public theory: add the missing
   test that a family of claims and a formula world know the same (`callsView_known`), close the
   five conditional files (`StoredTask`, `Callback.exchange_isTask`, `Mutual`, `Linking`,
   `Knowledge/Ambient`) with a client and adequacy, and give the five unused position rules a
   use or drop them. If the formula layer is the supported route: remove the half and the tests
   that are its last users, keeping `Callback`'s two routes of storage and `CallbackDecoder` as
   tests of `Model/Combined/`.
2. **Make every README main theorem either really applied or not a main theorem.** Concretely:
   a deposit and a withdraw whose bridge is proved (V18; and replace `Decorator.withdraw_wp`,
   whose bridge is refuted, V1); a use of `pwp_close_union` that needs its staged hypothesis or
   its removal from the list (V17); `Mutual.even_valid` without `valid_of_fupdLe` (V4) and a
   corrected table in `two-foundations.md`; a second link in `HiddenLibrary` that proves a
   `Frames` condition; a decision on `gwp_mono_callSpec_persistent`, `Moves.comp`,
   `Claims.mixed_intro`, `Claims.known_of_fupdLe`, `Claims.plain_known_of_fupdLe`,
   `Claims.Generated.positive`; remove `BackEdge.lean`.
3. **Separate fixtures from tests and build the worlds once, by the library's sums.** One
   fixture file (HeapLang world of the calls by `⊕ₛ`, the level above it) imported by tests and
   limits (V3, V2); `MixedWorld` kept as the single hand-assembled world the document quotes;
   library content out of the tests (V14, V5, `Code.and`); the model-level tests to `Tests/Model/`;
   the limits out of `Integration` and `StoredTask`; each test that has a case study or an
   interface twin says so in one sentence, and the copies go (`Tests/Interface/Linking.lean` to
   instantiations, V6; `par`, `countdown`, `load`).

After these, what remains is cosmetic: the raw laws (V19), names (X6), the nits listed per file.


---

# Part VII. To verify with Lean (consolidated)

None of this was run (the brief forbids Lean). Each item is a check the lead can paste; where a
proof term is given it was written by reading the declarations, not by elaboration, so a small
adjustment of names or implicit arguments may be needed. "Expected" says what outcome supports
the finding.

**V1. The bridge of `Decorator.withdraw_wp` is refuted** (Decorator finding 1, X8).
Expected: compiles.
```lean
import NoStepIndex.Tests.ProgramLogic.Formula.Decorator
import NoStepIndex.Limits.ProgramLogic.PlainNotKnownTask
open NoStepIndex NoStepIndex.Tests.ProgramLogic.Formula Iris Iris.BI
example : ¬ ∀ f, Decorator.inputWp f ⊢ World.known (Decorator.input f) := fun h =>
  Limits.ProgramLogic.PlainNotKnownTask.not_known_of_plain ⟨0⟩
    ((BiEntails.of_eq (Decorator.plain_input
      (Limits.ProgramLogic.PlainNotKnownTask.reader ⟨0⟩))).1.trans (h _))
```

**V1b. The hypothesis of `Decorator.deposit_wp` holds only if every output claim is known from
nothing.** Expected: compiles (uses the limit file's general `plain_entails_iff`).
```lean
example (m : Val) :
    (∀ f, Decorator.decoratedWp m f ⊢ World.known (Decorator.decorated m f)) ↔
      (∀ f, ⊢ World.known (Decorator.decorated m f)) :=
  forall_congr' fun f => by
    rw [← Decorator.plain_decorated]
    exact Limits.ProgramLogic.PlainNotKnownTask.plain_entails_iff World.theory
      ((Limits.ProgramLogic.PlainNotKnownTask.boxCode (Decorator.decorated m f)).read _) rfl
      (World.theory.known_plain _)
```

**V2. `World.tripleClaim` and `World.callClaim` are not needed** (World finding 2). Delete
`Tests/ProgramLogic/Formula/World.lean:102-109`; write `Code.callClaim` for `World.callClaim` /
`callClaim` at `World.lean:113`, `ImportReader.lean:32`, `Positions.lean:30`,
`Decorator.lean:31, 35`, `Limits/ProgramLogic/NoSameRankImport.lean:29`,
`Limits/ProgramLogic/PlainNotKnown.lean:38, 44`; rebuild `Tests.ProgramLogic.Formula.*` and
`Limits.ProgramLogic.*`. Expected: builds (the lemmas unify, as they do in
`Formula/Ambient.lean:40` and `Integration.lean:45-57`).

**V3. The shared world by sums** (World finding 1, X2). In `World.lean` replace l.34-39, 65-79 by
```lean
abbrev nodes : Signature.{1} := Signature.single handles ⊕ₛ Signature.single (connectives El)
abbrev level : Level nodes asks Base GF (0 : Ordinal.{0}) :=
  Level.ground ((Algebras.single handlesAlgebra).sum (Algebras.single (connectivesAlgebra El)))
example : Handles level := inferInstance
instance : Connectives level El := ⟨inferInstance⟩
```
(or `nodes := stdNodes`, `level := Level.ground (stdAlgebras 0)` from `HeapLang/Sig/Basic.lean:48, 135`),
keep `algebrasAt r` as the same sum at `r` for `ImportReader.lean:47`, and write
`ImportReader.lean:49-51` as `⟨inferInstance⟩` (through `Level.above_algebraIn`,
`Extensions/Model/Formula/Above.lean:91`). Rebuild the ten downstream files. Expected: builds,
possibly after replacing a few `rfl` that mention the `Bool` slots. The same for the second
world of `Link.lean:63-138` with one more summand.

**V4. `Mutual.even_valid` without `valid_of_fupdLe`** (Mutual finding 1, X10). In
`Tests/ProgramLogic/Knowledge/Mutual.lean`, after `partSpec_le_relative`. Expected: compiles.
```lean
example {J : CallSpec B GF Exp Val} (G : Claim → iProp B GF) (n : Int) :
    G (.odd (n - 1)) ⊢ (parity d).valid β J G (.even n) := by
  rw [Claims.valid_eq]
  exact wand_intro <| sep_elim_left.trans <|
    (sep_emp.2.trans (sep_mono_right (pure_intro rfl))).trans <|
    (even_spec (β := β) (E := ∅) (fun m => G (.odd m)) odd
      (partSpec_le_relative (J := J) G odd even isOdd Claim.odd (fun _ => rfl) fun _ _ => rfl)
      n ((parity d).post G (.even n))).trans (wpStep_mono_callSpec (CallSpec.empty_le _) _)
```

**V5. The `ProgramRank` fields of the three `AtRank` proofs** (StoredTask finding 1). In
`StoredTask.lean:78-79`, `Callback.lean:78-79`, `KnotFactorial.lean:71-72` replace the two fields
`fits_stateInterp`, `fits_forkPost` by
```lean
  toProgramRank := ProgramRank.mono heapLangProgramRank (Rank.zero_le b)
```
Expected: builds (`heapLangProgramRank`, `HeapLang/Basic.lean:40`; `ProgramRank.mono`,
`ProgramLogic/WeakestPre/Fits.lean:80`).

**V6. `Tests/Interface/Linking.lean` as instantiations** (Knowledge/Ambient finding 2). Replace
the proofs of `twice_wp` (l.31-55) and `client_wp` (l.57-71) by
```lean
theorem twice_wp (f : Val) (n : Int) (G : S.Know) (E : NSet Name) :
    ⊢ S.level.gwpAt G (incrSpec f) ⊥ ⊥ E hl(&(twice f) #n)
      fun v => iprop(⌜v = hl_val(#((n + 2 : Int)))⌝) :=
  Tests.ProgramLogic.Knowledge.Ambient.twice_spec f n

theorem client_wp (f : Val) (G : S.Know) (E : NSet Name) :
    ⊢ S.level.gwpAt G (incrSpec f) ⊥ ⊥ E (client f) fun v => iprop(⌜v = hl_val(#4)⌝) :=
  Tests.ProgramLogic.Knowledge.Ambient.client_spec f
```
Expected: compiles (`Level.gwpAt` is an `abbrev` for `gwp L.bound (L.dec G) J X Y E e Φ`).

**V7. The specifications of `HiddenLibrary` by `CallSpec.triples`** (HiddenLibrary finding 2).
Replace l.41-66 by
```lean
abbrev incrSpec (c : Val) : CallSpec B GF Exp Val :=
  CallSpec.triples (fun _ : Unit => emp) (fun _ => hl(&incr &c)) (fun _ => ∅)
    fun _ v => iprop(⌜v = hl_val(#())⌝)
abbrev readSpec (c : Val) : CallSpec B GF Exp Val :=
  CallSpec.triples (fun _ : Unit => emp) (fun _ => hl(&read &c)) (fun _ => ∅)
    fun _ v => iprop(⌜∃ n : Nat, v = hl_val(#(n : Int))⌝)
```
and adapt the three calls of `client_spec` (`iexists (); isplitr; · itrivial; isplitr;
· ipureintro; exact ⟨rfl, empty_subset, rfl⟩; iintro %v %hv; subst hv`) and the two cases of
`counter_step` (`⟨%u, -, %he, HQ⟩`, `obtain ⟨rfl, -, -⟩ := he`, and `iapply HQ; ipureintro; rfl`
or `exact ⟨n, rfl⟩` at the end). Expected: builds, about 20 lines shorter.

**V8. `BackEdge.loop_pwp` needs neither the guarded bind nor a coinduction when the context is
injective** (BackEdge finding 1). In `BackEdge.lean`. Expected: compiles.
```lean
example {ctx : Expr → Expr} [Context ctx] (hinj : Function.Injective ctx) {e₀ : Expr}
    (he₀ : toVal e₀ = none)
    (hspec : ⊢ pwp β d J ⊥ E e₀ fun v => iprop(⌜ctx (ofVal v) = ctx e₀⌝)) :
    ⊢ pwp β d J ⊥ E (ctx e₀) Φ :=
  (hspec.trans <| pwp_mono (g := ⊥) fun v => pure_elim' fun h => by
      have := congrArg toVal (hinj h)
      rw [toVal_coe, he₀] at this
      cases this).trans (gwp_bind ctx)
```

**V9. The first example of `Knowledge/Replacement.lean` is monotonicity.** Expected: compiles.
```lean
example {c : C} (Q : iProp B GF) :
    (A.plain β J (A.known β J) c -∗ Q) ⊢ (A.known β J c -∗ Q) :=
  wand_mono_left Claims.known_plain
```

**V10. One general statement in place of the three `*_interp_native_true` of `NativeLeaves`**
(l.86, 101, 142). Expected: compiles.
```lean
example {L : Level S A B GF r} (G : L.Know) (s) :
    L.interp G s (.native (repr s iprop(True))) = iprop(True) :=
  (L.interp_native G s _).trans (lift_repr (fits_true s))
```

**V11. `Client.lean` on the programs of the case study** (Client findings 2, 3; X4). Import
`NoStepIndex.Examples.Callback` in `Formula/Client.lean` instead of
`Tests.ProgramLogic.Knowledge.Callback`, `open Examples.Callback (exchange skip demo)`, and delete
the `rw [show … = exchange l from rfl]` at l.114. Expected: builds (`Examples.Callback.exchange`
is an `abbrev`, so the closure that `demo` stores is `exchange l` by unfolding); then
`Knowledge/Callback.skip`, `demo` have no user.

**V12. The second limit of `Integration.lean:129`, for every theory with stored updates**, in
`Limits/Model/UpdateLimit.lean`, section `Theory`. Expected: compiles.
```lean
theorem not_generated_le_known (T : Theory L) [FragmentIn updates A] [Updates T] :
    ¬ ∀ G, T.Generated G → ∀ c, G c ⊢ T.known c := fun h =>
  fupd_soundness (b := unit) unit_valid <| true_intro.trans <|
    (h _ T.generated_true _).trans <| T.storedUpdate_elim ⊤ ⊤ (falseCode (L := L))
```

**V13. `Decorator.withdraw_known_input` directly** (Decorator finding 2). Expected: compiles.
```lean
example (m : Val) : contract m World.known ⊢ contractKnownInput m :=
  intuitionistically_mono <| forall_mono fun f => wand_mono_right <|
    (theory.known_plain (decorated m f)).trans (BiEntails.of_eq (plain_decorated m f)).1
```

**V14. `PreservesFits` for a family of triples, in the library** (Formula/Ambient finding 1, X3),
in `ProgramLogic/WeakestPre/Fits.lean` after the instance for unions; then
`Formula/Ambient.ambient_preservesFits` is an instance of it. Expected: compiles.
```lean
theorem CallSpec.PreservesFits.triples {α : Type _} {P : α → iProp B GF} {e : α → Expr}
    {E : α → NSet Name} {Φ : α → Val → iProp B GF} {b : Ordinal.{0}}
    (hP : ∀ i, Fits b (P i)) (hΦ : ∀ i v, Fits b (Φ i v)) :
    (CallSpec.triples P e E Φ).PreservesFits b where
  fits _ _ _ _ _ ha := Fits.exists fun i => (hP i).sep
    ((fits_pure _ _).sep (Fits.forall fun v => (hΦ i v).wand (ha v)))
```

**V15. `Formula/Ambient.call_above` is monotonicity in the bound and decoder** (Formula/Ambient
finding 2). Expected: compiles.
```lean
example (f : Val) (l : Loc) (n : Int) :
    (cell l).handle ⊤ ⊢ (theory1 (ambient f)).wp ⊤ hl((!#l) #n)
      (fun v => iprop(⌜v = hl_val(#((n + 2 : Int)))⌝)) :=
  (read_wp f l n).trans <|
    pwp_mono_fupdLe ((above (ambient f)).fupdLe (theory1 (ambient f)).known)
      (CallSpec.le_refl _) subset_refl
```

**V16. `KnotFactorial` can state the result** (KnotFactorial finding 2). Expected: compiles.
```lean
example (σ : State) : Adequate main σ (fun v => v = hl_val(#120)) :=
  pwp_adequacy_heap ((main_twp (r := (0 : Ordinal.{0})) ⊤).trans twp_gwp)
```

**V17. `Mutual.parity_close` by `CallSpec.pwp_close` alone** (Mutual finding 1). Expected:
compiles, which shows that the test does not use the staged hypothesis of `pwp_close_union`.
```lean
example {J : CallSpec B GF Exp Val} {E' : NSet Name} {e : Exp} {Φ : Val → iProp B GF} :
    pwp β d (evenSpec ∪ oddSpec ∪ J) ⊥ E' e Φ ⊢ pwp β d J ⊥ E' e Φ :=
  CallSpec.pwp_close fun _ _ _ => or_elim
    (by
      iintro ⟨%n, Htok, %he, HQ⟩
      obtain ⟨rfl, -, -⟩ := he
      iapply wpStep_mono_callSpec (CallSpec.empty_le J)
      iapply even_spec _ odd (CallSpec.le_trans CallSpec.le_union_right CallSpec.le_union_left)
      iframe Htok
      iapply HQ
      ipureintro; rfl)
    (by
      iintro ⟨%n, Htok, %he, HQ⟩
      obtain ⟨rfl, -, -⟩ := he
      iapply wpStep_mono_callSpec (CallSpec.empty_le J)
      iapply odd_spec _ even (CallSpec.le_trans CallSpec.le_union_left CallSpec.le_union_left)
      iframe Htok
      iapply HQ
      ipureintro; rfl)
```

**V18. A deposit whose bridge is proved** (Knowledge/Replacement finding 1, X8): the family of
`Knowledge/Ambient.lean` does not read the knowledge, so `Claims.plain_known_of_fupdLe` (unused
so far) gives the bridge. In a file importing `Tests.ProgramLogic.Knowledge.Ambient` and
`Extensions.ProgramLogic.Knowledge.Replacement`, with the variables of `Ambient.lean`.
Expected: compiles.
```lean
example (f : Val) (n m : Int) :
    ((claims d E f).plain β (incrSpec f) ((claims d E f).known β (incrSpec f)) n -∗
        (claims d E f).plain β (incrSpec f) ((claims d E f).known β (incrSpec f)) m) ⊢
      ((claims d E f).known β (incrSpec f) n -∗ (claims d E f).known β (incrSpec f) m) :=
  Claims.deposit (s := ⟨(· = m), (· = n)⟩) (P := fun G => iprop(G n -∗ G m))
    (Moves.wand (Moves.claim rfl) (Moves.claim rfl)) fun _ _ =>
      (Claims.plain_known_of_fupdLe (fun _ _ => FUpdLe.refl β d) (fun _ _ => .rfl)
        fun _ _ _ => .rfl).1
```

**V19. The heap tactics below the interface** (HeapLangBasic finding 5, X4). In
`HeapLangBasic.lean`. Expected: compiles, as `HiddenLibrary.lean:137-155, 167` suggests; if so,
the 36 raw applications in the other tests can be tactics.
```lean
example : ⊢ pwp β d ∅ ⊥ E seq (fun v => iprop(⌜v = hl_val(#42)⌝)) := by
  unfold seq
  wp_alloc l with Hl
  wp_pures
  wp_store
  wp_pures
  wp_load
  ipureintro
  rfl
```

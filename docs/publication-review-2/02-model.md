# 2. `Prelude/`, `Model/`, `IProp.lean`

42 files, 7,324 lines, 1,010 declarations. I read every line of these files myself. The verdict on
each declaration, with the census evidence, is in
[`declarations/model.md`](declarations/model.md); this chapter gives the judgment file by file and
the findings that span files. The findings of chapter 1 are referred to as T1–T11.

How the 989 declarations of `Model/` (syntax declarations excluded) are used — "reach" is the dependency closure, declaration by declaration:

| Directory | Declarations | Case studies and libraries | Interface only | `Lib/`, `Extensions/` only | Limits only | Tests only | Nothing |
|---|---:|---:|---:|---:|---:|---:|---:|
| `Model/Logic` | 106 | 75 | 2 | 7 | 9 | 3 | 10 |
| `Model/Order` | 107 | 71 | 9 | 10 | 1 | 4 | 12 |
| `Model/Tower` | 169 | 101 | 8 | 2 | 1 | 39 | 18 |
| `Model/Ghost` | 135 | 27 | 21 | 3 | 3 | 47 | 34 |
| `Model/Inv` | 204 | 119 | 12 | 21 | 14 | 27 | 11 |
| `Model/Knowledge` | 41 | 14 | 0 | 9 | 3 | 8 | 7 |
| `Model/Combined` | 9 | 1 | 1 | 2 | 0 | 5 | 0 |
| `Model/Formula` | 218 | 135 | 14 | 5 | 7 | 33 | 24 |

`Model/Ghost` is the outlier: one declaration in five is used by a library or a case study.

## 2.1 Findings that span files

### M1 (medium). Proof-mode instances and a proof-mode class live in theory files

The review guide says that "the notation, the tactics and the proof-mode instances of the general
layer are in `ProofMode/`" (§1, point 3), and the header of `scripts/check-layers.py` says the
same. On the critical path there are nevertheless 33 proof-mode declarations in four files —
`Model/Inv/FUpd.lean` (13 instances, the class `MakeFUpd` and its two instances),
`Model/Logic/Own.lean` (5), `ProgramLogic/WeakestPre/WeakestPre.lean` (6),
`ProgramLogic/WeakestPre/TotalWeakestPre.lean` (6) — with the lemma `elimAcc_of_wp` that four of
them share, and more in `Model/Order/Lattice.lean` (`asEmpValid_le`) and `Model/Ghost/Saved.lean`
(the `combineSep…` and `asFractional…` instances). In `FUpd.lean` they are 146 of 330 lines.

They are of three kinds, by who selects them (an instance that a proof selects is named in its
proof term, so the census sees it):

| Selected by | Declarations |
|---|---:|
| proofs of the critical path | 5 |
| the layers above the path only: instance, libraries, examples, tests | 21 (three of them by tests only) |
| nothing | 7 |

- The five are `elimModal_fupd_fupd`, `fromModal_fupd`, `fromPure_fupd`, `fromSep_fupd` and
  `elimModal_fupd_twp`: 34 statements of the path are proved in the proof mode at an update
  (`imod`, `iintro !>`), among them `invAt_acc`, `wpPre_bind`, `gwp_mono`, `twp_bind` and
  `pwp_strong_adequacy`. These cannot be in `ProofMode/`, which imports the path.
- The seven that nothing selects: `addModal_fupd`, `elimAcc_fupd`, `intoAnd_ownNamed`,
  `fromSep_ownNamed`, `elimModal_bupd_twp`, `addModal_fupd_twp`, `addModal_fupd_gwp`.
- `elimModal_fupd_bound`, which the module docstring of `FUpd.lean` lists as a main statement,
  is selected by one test.

Upstream has the same shape where it has the same need: the instances of its weakest
preconditions close the files that define them (`ProgramLogic/WeakestPre.lean` ll. 626–713),
and those of its masked update are stated once, for the interface `BIFUpdate`, in
`ProofMode/InstancesUpdates.lean`, below every program logic. The package's `fupd β d E₁ E₂`
takes a bound and a decoder and is no `BIFUpdate`, so the instances are stated again; the
docstring of `FUpd.lean` says so.

A reader of the theory should not meet `ElimModal` between two laws, and the documents should
not say that it is elsewhere. **Recommendation:**

1. the 21 that only the layers above select, with `elimAcc_of_wp`: to `ProofMode/`, one file per
   theory file. No proof of the path changes, since none names them;
2. the five that proofs of the path select: in a file of their own directly after the laws they
   are proved from (`Model/Inv/FUpd.lean`, then its instances, then the files that use them), so
   that the file of the laws has no proof-mode class in it; and the sentence of the review guide
   and of the script changed to say which instances are on the path and why;
3. the seven that nothing selects: a test each, or drop.

### M2 (major). Negative results are on the critical path

`Model/Inv/Limits.lean` ("what fits at no rank", 137 lines) holds counterexamples only. It is on
the path because `Model/Formula/Syntax.lean` imports it — and uses no declaration of it (checked on
the edge list: 0). Its name collides with the directory `Limits/`, where such statements live.
The same holds for single statements in theory files: `not_fits_ownIn` (`Ghost/In.lean`),
`not_fits_own` (`Ghost/Named.lean`), `not_fits_saved`, `not_fits_savedProp` (`Ghost/Saved.lean`),
`not_fits_of_point` (`Tower/Fits.lean`). Move the file and the statements to `Limits/Model/`; let
`Syntax.lean` import what it uses (`Model/Inv/Invariants`, `Model/Inv/FUpd`).

### M3 (major). `Model/Ghost/Saved.lean` has no client and states its laws three times

420 lines, 64 declarations. No library and no case study stores a proposition by a saved name: the
interface's words (`Sig.savedProp`, `Sig.savedProp_alloc`, …) are used by tests only. Inside the
file, `saved`, `savedProp` and `savedPred` each carry about 17 laws; the proofs for the last two
are copies (`_update_2` is twenty identical lines). `savedPred` is used by one `example` of one
test (`Tests/Model/Ghost/Worlds.lean` l. 91); 11 of its 17 laws are reached by nothing. One
definition `∃ x, ⌜read x = t⌝ ∧ saved …` would give both. **Recommendation:** move the file to
`Extensions/`, keep `saved` and one derived notion, drop `savedPred` or obtain it as an instance.

### M4 (medium). The two toy label types are fixtures

`NativeOnly`, `nativeOnlyInterp`, `WithNative`, `WithNative.extend` and their lemmas
(`Model/Ghost/Labels.lean`, about 20 declarations) are label types for a model *without* the
formula language. Tests and limits use them; the interface's labels are the formulas. They are not
theory. Move them to the fixtures of the tests (chapter 6, E3) and keep `Label`, `dec`,
`Stratified`, `DecBelow`, `Storable`, `ReadsNative` here.

### M5 (medium). The comparison of updates serves `Extensions/` only

`Model/Inv/FUpdLe.lean` (`DecAgree`, `FUpdLe`, `fupdLe_below`, …) is imported by
`ProgramLogic/WeakestPre/Simulation.lean` and `Extensions/Model/Formula/Above.lean`. Every
declaration of it is reached only from `Extensions/`, limits or tests. The same holds for what
supports it: `fupd_mono_bound`, `wsat_union`, `pend_union`, `wsat_mono_on`, `wsat_congr_on`,
`BoundLe` and its instances. So the idea that the note presents as central to the invariants — the
world satisfaction over a *set* of cells, which splits along a disjoint union — is used, at the
level of declarations, to compare bounds, and comparing bounds is used to put a level above a
theory. Either the interface offers more than one bound (then show it), or this is an extension:
move `FUpdLe.lean` there, with the six rules of `ProgramLogic/` that are stated with `FUpdLe`
(P1), and say in `WSat.lean` what `wsat_union` is for.

### M6 (medium). The order library

- `Model/Order/Lattice.lean` is the first file of the second foundation, "any complete lattice",
  and it imports `Iris.BI` and `Iris.ProofMode.Classes` for one instance (`instBI`: every BI is a
  complete lattice, at low priority), one proof-mode instance and four lemmas on families. Split
  it: the order theory with no import, and `Lattice/BI.lean`.
- The API is what was needed plus some duals: `gfp_const` and no `lfp_const`; `lfp_mono`,
  `gfp_coind_strong`, `pi_sup_eq` with no user. Choose: minimal (drop the three) or complete.
- `⊥` is a definition with a scoped notation, `⊤` an instance of Iris-Lean's `Top`.
- `Model/Order/GPaco.lean` (359 lines) is a port of paco's `gpaco` to complete lattices. Nine
  lemmas of the ported API have no user. The adjunction of `gpaco_sim` is an inline hypothesis
  `∀ x y, ρ x ≤ y ↔ x ≤ ρ' y`. The file says where it comes from; `NOTICE` does not (chapter 7).
  As a port of a library it would be better as a library: a package of its own, or upstream.

### M7 (medium). Generic names in the root namespace

`proj`, `glue`, `sect`, `core_unit` (`Tower/World.lean`), `repr`, `lift` (`Tower/Fits.lean`),
`dec` (`Ghost/Labels.lean`), `own` (`Ghost/Named.lean`), `below`, `fupd`, `wsat`, `pend`
(`Model/Inv`), `array` (`HeapLang/Array.lean`) are declared directly in `namespace NoStepIndex`.
With `open NoStepIndex` — which every client file has — they shadow or collide: `repr` is Lean's
`Repr` function, `lift` and `proj` are everywhere, `array` is `Iris.HeapLang.array` (the file
itself has to write `unfold NoStepIndex.array`). Put the tower's maps in `World.` and `Fits.`
(`World.proj`, `World.glue`, `World.sect`, `Fits.repr`, `Fits.lift`).

### M8 (minor). `Model/Inv/Ordinals.lean` is not about invariants

It holds the `Rank` instance of the ordinals and classes that read numerals (`NatLe`, `OrdNat`,
`RankLe.of_ordNat`, `RankIn.of_omega`). It is in `Model/Inv/` for the last one. The instance is a
matter of the tower: `Model/Tower/Ordinals.lean`. The `Rank` instance of `Nat` is in `Tests/`.

### M9 (minor). The soundness of the basic update is stated in two places

`Pred.bupd_soundness` and `Pred.exists_holds_of_bupd` (`Model/Logic/BI.lean`) have no user;
`Pred.bupd_pure`, the form that is used, is in `Model/Inv/Soundness.lean`. One statement, in
`Model/Logic/BI.lean`.

### M10 (medium). `Prelude/Iris.lean` installs global instances that upstream scopes

The file (140 lines, 16 declarations) holds facts about Iris-Lean, all used, all candidates for
upstream. Among them are global instances of `COFE`, `Discrete`, `LeftCancelAdd`, `UCMRA`,
`ORADiscrete` on `Nat`, which Iris-Lean declares `scoped` on purpose. Their users are 9
declarations of `HeapLang/Lib/` and 5 of `Examples/`; nothing on the critical path. A library
must not turn a scoped instance of its dependency into a global one: `open scoped` in the files
that need it. `Pos.ofNat_toNat_sub_one` is in the root namespace.

### M11 (minor). Names of the formula layer

- `Level.Fm`, `Level.Claim`, `Level.Know`, `Level.PredK`, `Level.Local`: five abbreviations with
  clipped names, of which `Claim` is also `Formula.Claim`, and "claims" is the family of the
  program logic (`Claims`).
- `Model/Formula/Binders.lean` is titled "Open type codes" and holds `Ty`; the binders are in
  `Connectives.lean`.
- "invariant" has five spellings across the layers: `invAt` (a label), `invP` (a native body),
  `Code.handle` (the proposition of a code), `Code.inv` (the code of a handle), `Sig.inv`
  (the user's word).
- `Sig` (a user's whole setting), `Signature` (a list of fragments) and `Fragment`; and the
  variable `S` is a set of cells in `Model/Inv`, a `Signature` in `Model/Formula`, a `Sig` in
  `HeapLang/Sig`. The glossary of `docs/two-foundations.md` lists the overloads; it should not
  have to.

### M12 (minor). Smaller points

- `World` is an anonymous product: `w.1` and `w.2 r` throughout. Named fields (`base`, `ghost`)
  would make every statement of `Tower/World.lean` readable.
- "An infinite set of names" has two vocabularies: `PredInfinite φ` (`WSat.lean`) and
  `InfiniteNames N` (`Bound.lean`, `Invariants.lean`).
- `RegF K := Cells K` (`WSat.lean`) is a second name for one type.
- `IProp I B GF` (the tower's propositions, `Tower/Fits.lean`) and `iProp B GF` (`IProp.lean`,
  at the ordinals) differ by case; `Iris.IProp GF` is upstream's. With `Sig.iProp` there are four
  spellings of "the type of propositions" (`checks/Check2.lean`, check C5).
- The module docstring of `Tower/World.lean` says the base "holds what no stored proposition
  mentions, such as the heap"; stored propositions do mention the heap. It means: what mentions no
  stored proposition.
- `Model/Logic/BI.lean` has five identical non-expansiveness proofs.

## 2.2 File by file

For each file: what it is for, and whether it is in the right place and shape. "Table" refers to
`declarations/model.md`.

### `Prelude/Iris.lean` (140 lines)
Facts about Iris-Lean that the package needs. All used; all belong upstream; the `Nat` instances
are M10. Keep the file small by sending each lemma upstream.

### `Model/Logic/Pred.lean` (209)
`Pred M`: upward-closed predicates on the valid elements of an ordered resource algebra, with
validity built in (`holds_valid`). The right primitive; the `*_holds` lemmas are its interface.
The later is `True` (T7). Unused: `entails_iff`, `bientails_iff`, `intuitionistically_holds`.

### `Model/Logic/BI.lean` (175)
The `BI` instance; discreteness (so `≡` is `=`); soundness of the logic (`pure_soundness`,
`consistency`, used by limits). M9.

### `Model/Logic/Own.lean` (376)
Six things in one file: `UpdateV` (a frame-preserving update with no step index — the name does
not say so), the laws of `ownM`, the class `Component A B`, `ownOf`, updates of `GenMap`,
`ownNamed` with five proof-mode instances (M1), and big-operator lemmas used by `Lib/` only.
`Component` (T10) has seven semantic fields; its composition `Component.comp` is a definition
marked `instance_reducible` with 106 users, which deserves a sentence. The docstrings of the
`ownNamed` laws are cross-references to Iris-Lean's `iOwn_…` and nothing else; that is acceptable
for a port and should be said once at the top. Split the file: `Update.lean`, `Component.lean`,
`Own.lean`.

### `Model/Order/Lattice.lean` (272), `GPaco.lean` (359)
M6. The closure forms of Knaster–Tarski (`gfp_mem_of_sInf_closed`, `lfp_mem_of_sSup_closed`) are a
good idea, used for `fits_gfp_on`. `gpaco_bot_le_gpaco_bot_of_apply_le` is the closing theorem of
the file and has a name that is its statement.

### `Model/Tower/Rank.lean` (64)
`Rank`: a well-founded linear order with `max`, `succ`, `zero`, on Lean's core order classes.
Right and minimal. Three unused lemmas. The tower itself needs well-foundedness only; `succ` is for
"fits one rank up" and `max` for rank inference: a sentence saying so would help.

### `Model/Tower/World.lean` (326)
`Carrier` by well-founded recursion, `World`, the maps between ranks. The construction is the
mathematical core of the first foundation and is clean; it needs nothing of `GF` (chapter 1,
§1.2). M7, M12. Three lemmas serve nothing that is used (`glue_core` and `sect_core`;
`World.ghost_valid_iff`, through `World.ghostIn_valid_iff`); `ofPred_toPred` serves `repr_lift`
only.

### `Model/Tower/Fits.lean` (307)
`Fits r P`, `repr`, `lift`, and closure under every connective. `fits_iff_exists_lift` — a
proposition fits at `r` exactly when it is lifted from rank `r` — is the characterization and has
no user: it is a statement of the theory and should be listed as one. T10 (redundant `✓ w`), M2
(`not_fits_of_point`), M7. The naming `Fits.and` for closure and `fits_ownIn` for an atom is
consistent and good.

### `Model/Tower/HasRank.lean` (197)
Rank inference: `HasRank P r` with `r` an output, `RankLe`, `RankEq`. 30 declarations are
exercised by `Tests/Model/Ranks/RankInference.lean` only: the libraries declare `HasRank` for
their atoms, and no case study writes a native leaf with a connective. That is acceptable for an
inference mechanism, if the tests are complete: `HasRank.bigSepM` and `HasRank.bigSepS` are
selected by nothing.

### `Model/Tower/FitsFix.lean` (62)
Fitting of least and greatest fixed points. `fits_gfp_on`, `fits_lfp_on` are used (through the
`PreservesFits` obligation, T2); `fits_gfp`, `fits_lfp` are wrappers with no user.

### `Model/Ghost/Labels.lean` (191)
Labels, decoders, `Stratified`, `DecBelow`, `Storable`: the device that replaces the later. This
is where the comparison with Nola's stored syntax belongs (T11). M4. Three unused lemmas.

### `Model/Ghost/In.lean` (167), `Base.lean` (65), `Named.lean` (86)
Ownership at a rank, in the base, and named. T9: the nine predicates, with their users:

| Predicate | Place | Shape | Users outside the path |
|---|---|---|---|
| `ownM a` | the whole world | whole | tests 14, limits 4 |
| `ownOf c a` | a component `c` | component | `Lib/` 9, tests 4 |
| `ownNamed c γ a` | a component | named | `Lib/` 22, `HeapLang/Lib/` 12, tests 4 |
| `ownBase b` | the base | whole | `Lib/` 54, `HeapLang/Lib/` 15, `HeapLang/` 3, tests 24, limits 4 |
| `ownBaseIn a` | the base | component | `Lib/` 8, `HeapLang/` 1 |
| `ownBaseNamed γ a` | the base | named | `Lib/` 46, `HeapLang/Lib/` 23, tests 4 |
| `ownIn r a` | rank `r` | whole | none |
| `own r γ a` | rank `r` | named | tests 7 |
| `ownGhostIn f` | every rank | family | none |

At a rank there is no allocation rule (`own_alloc`); it exists only through `saved`. M2
(`not_fits_ownIn`, `not_fits_own`).

### `Model/Ghost/Saved.lean` (420)
M3. The headline property — agreement gives `P = Q` with no later — is real and worth a test; the
file is not worth 420 lines of the critical path.

### `Model/Inv/Bound.lean` (186)
`NSet`, `Name`, `Bound I` (a rank or `⊤`), `below`, the classes `RankIn` and `BoundLe`. Sound.
`Bound I` is `WithTop I`; `BoundLe` is defined by inclusion of `below`, which is the right
definition. `below_top` unused. M5 for `BoundLe`.

### `Model/Inv/Cells.lean` (171)
The cell algebra. Small and clean. T10 (the enabled token at every rank). One lemma
(`Cell.not_valid_fresh_op_fresh`) serves the negative results of `Model/Inv/Limits.lean` only
(M2), as `pendAt_apply_fresh` of `WSat.lean` does.

### `Model/Inv/WSat.lean` (381)
`InvIn`, `tagAt`, `ownE`, `ownD`, `pend`, `wsat S d`. The proof that opening gives the body itself,
with no later (`tagAt_open`), is here and is the point of the first foundation. M5 (`wsat_union`),
M12. Two private lemmas (the README says there are none, chapter 7).

### `Model/Inv/FUpd.lean` (330)
`fupd β d E₁ E₂ P` and its laws. About fifteen laws follow from five; none can come from Iris-Lean
(T7). An abstract structure of update laws over a family of modalities would give the derived
laws and the instances once, here and upstream. `fupd_eq` is `rfl` with no user; `fupd_pure_keep`
and `fupd_pure_forall_keep` are Iris's plain lemmas restricted to pure propositions, with no user.
M1: sixteen proof-mode declarations, of which `elimModal_fupd_bound` — a "main statement" of the
module docstring — is used by tests only.

### `Model/Inv/Fits.lean` (88)
Fitting of `wsat` and `fupd`. Clean. Reached by the user's side only through the `PreservesFits`
obligation (T2).

### `Model/Inv/Invariants.lean` (198)
`invAt N r x` and its rules, parametric in the label type and the decoder: the right generality.
`invP`, the invariant of a native proposition, is used by tests and one instance; keep it as the
rule of the first foundation alone.

### `Model/Inv/Soundness.lean` (109)
`fupd_soundness_of_holds` (the decoder is chosen after the update, which is what the program logic
needs), `fupd_soundness`. M9.

### `Model/Inv/Limits.lean` (137), `FUpdLe.lean` (101), `Ordinals.lean` (93)
M2, M5, M8.

### `Model/Knowledge/Knowledge.lean` (133)
T1. Apart from the choice of the class: `Generated.mem` and `known_mem` are the induction principle
and should be named so; seven statements of Theorem 1 are used by tests only, which is right for a
theorem of a note, and they should be listed in the review guide.

### `Model/Knowledge/Cut.lean` (68), `Measure.lean` (60), `BIKnowledge.lean` (52)
`Cut.lean`: an extension (T10). `Measure.lean`: `pureImp` and `measured`, used by total claims; the
module docstring ("a well-founded order on the claims is the closing that the model has, with no
step") needs rewriting; `knownAt_measured_le` is unused. `BIKnowledge.lean`: the rules in a BI, the
second of six layers (T6); the theorems are written `theorem Lattice.known_…` inside
`namespace NoStepIndex`, not in `namespace Lattice`.

### `Model/Combined/KnownFits.lean` (98)
T2. The combination is one fact: `Fits b` is closed under meets, so a validity that preserves
fitting has a known that fits. `storable_and_fits_known`, a "main statement", is the pair of its
two hypotheses.

### `Model/Formula/Syntax.lean` (294)
Fragments, signatures, `Form`, levels, evaluation, the decoder of a level. The design — a level
is at one rank, the other ranks are read by `rest` — is the right one. `FragmentIn` carries a type
equality `F = S.part slot` and the file casts along it; that is the price of open sums in Lean and
is paid in one place. M2 (the import), M11.

### `Model/Formula/Theory.lean` (178)
`Validity`, `Theory` (two one-field structures), `Theory.valid`, `Theory.known`, `ValidityIn`; then
the rules of `Lattice` restated at a theory, and again at an installed validity (T6); then
`PreservesFits` (T2). Two of the restated rules have no user.

### `Model/Formula/Single.lean` (113), `Sum.lean` (252)
`Single.lean`: tests only (T8). `Sum.lean`: sums of signatures, algebras and validities, with the
instance search; the two halves are one pattern (T8); the declared families are used by one test.

### `Model/Formula/Code.lean` (83)
`Code L`: a formula with its meaning and the proof that they agree. Small and right. `Code.ask`,
the generic leaf for a claim, is used by tests only: the interface's words for claims are built
without it, which is worth a look.

### `Model/Formula/Connectives.lean` (159), `Binders.lean` (106)
T8 (missing nodes, open type codes). `Code.existsData.{1}` needs a universe annotation at its
uses; the file says so.

### `Model/Formula/Invariants.lean` (126)
The invariant of a code, sealed (`Code.handle` is irreducible, with `handle_eq`): good practice.
The rules hold at every knowledge (T2). `HasRank.handle` is selected by nothing; `native_handle`
has no user.

### `Model/Formula/Meaning.lean` (240)
Two translations by instance search, in opposite directions: `Means p P` (a code to the meaning
shown to the user) and `HasCode L P` (a proposition to its code). 11 of the 29 `Means` and `HasCode`
instances are selected by nothing in the package, not even a test: `Means.native`, `.ite`, `.dite`, `.wand`,
`.forall`, `.exists`; `HasCode.or`, `.wand`, `.box`, `.bigSepL`, `.forall`. (The two `CoeDep`
instances are coercions and leave no trace.) An untested instance of an elaboration-time
translation is an unverified part of the user interface: one test per instance.

### `Model/Formula/Updates.lean` (126)
The stored update: the first validity, and the one place where self-reference goes through the
decoder. It has no library and no case study (T8).

### `IProp.lean` (26)
`iProp B GF := IProp Ordinal.{0} B GF`. T5, M12.

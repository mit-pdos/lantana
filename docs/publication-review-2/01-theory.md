# 1. The mathematical theory

This chapter evaluates the theory as mathematics: is each notion the right one, is it stated at its
natural generality, and does the development say clearly what rests on what. Findings about single
files and declarations are in chapters 2–6; this chapter holds the ones that change how the theory
should be told. Every number comes from the census (`census/`), every "checked" from a Lean file in
`checks/` that elaborates against the package with the axioms `propext`, `Classical.choice`,
`Quot.sound` at most.

## 1.1 The theory as the code states it

| Part | Where | Size | What it gives |
|---|---|---|---|
| Stratification | `Model/Logic`, `Model/Tower`, `Model/Ghost`, `Model/Inv` | 23 files, 4,439 lines | a tower of worlds over any well-founded linear rank order, `Fits r P`, labels and decoders, invariants with no later, the masked update `fupd β d E₁ E₂ P` |
| Consistent knowledge | `Model/Order`, `Model/Knowledge` | 6 files, 944 lines | for any map `V` on a complete lattice, `known V` with consistency, elimination, coinduction |
| Combination | `Model/Combined` | 1 file, 98 lines | what is known fits at a rank if `V` preserves fitting |
| Formula language | `Model/Formula`, `ProgramLogic/Formula` | 14 files, 2,742 lines | extensible syntax for same-rank contracts, read at a knowledge |
| Program logic | `ProgramLogic/WeakestPre`, `ProgramLogic/Knowledge` | 14 files, 3,128 lines | `gwp`/`pwp`/`twp`, call specifications, claims, adequacy |
| Interface | `HeapLang/Sig` | 8 files, 2,202 lines | one world for the user: `S.iProp`, `S.Code`, `known(…)`, triples |

What I checked myself: the gate passes (all nine steps, exit 0); there is no `sorry`, no axiom
beyond the three standard ones and no disabled check; the 118 main theorems of the README are the
ones the gate prints.

## 1.2 What is strong

These are the parts I would not change, and that a publication should lead with.

- **The knowledge theory is small and has no hypothesis.** `Model/Knowledge/Knowledge.lean` is 133
  lines: a class of knowledges, its meet, three rules, for an arbitrary map on a complete lattice.
- **Every side condition has a machine-checked counterexample.** `Limits/` (11 files) shows that the
  guard of a validity is necessary (`UnguardedImport`), that a label of rank `r` cannot be read at
  rank `r` (`Diagonal`), that plain does not give known (`PlainNotKnown`), and — the sharpest
  motivation for the whole second foundation — that the validity of the calls has *no* fixed point
  in a concrete world (`PlainNotKnownTask.ne_valid`). Non-vacuity witnesses are there
  (`known_inhabited`). This is rare and valuable; `ne_valid` deserves a place among the headline
  statements.
- **The step functional is factored through pre-fixed points.** `ProgramLogic/WeakestPre/Core.lean`
  proves the rules of `wpPre` once for any fixed point and any pre-fixed point; partial and total
  weakest preconditions and all 16 HeapLang laws inherit them.
- **Adequacy has a small statement base.** `pwp_adequacy` is stated with 105 definitions in 22
  files (`checks/Base.lean`); see T3.
- **The model needs nothing of the ghost constructor.** `GF` is any family with `∀ X, UCMRA (GF X)`:
  no functor, no positivity, no contractiveness. This is a selling point that is nowhere stated as
  such.

## 1.3 Findings

### T1 (major). The class of knowledges is not the canonical extreme it is presented as

**What the code does.** `Lattice.Generated V` is the least class closed under `V` and under
arbitrary meets; `known V := sInf (Generated V)`. `docs/consistent-knowledge.md` §1.4 justifies the
choice by optimality: among classes closed under meets *and under `V`*, the least one knows the
most (`knownAmong_le_known`), "so there are two extreme choices … the second choice loses nothing
against any class in between".

**What is missing.** Closure under `V` is never motivated, and it is not the classical choice. For
a map that is not monotone, the classical canonical post-fixed point is the *deflationary fixed
point*: iterate `y ↦ y ⊓ V y` from `⊤`, with meets at limits (the dual of the inflationary fixed
point of Gurevich–Shelah; see Dawar–Grädel–Kreutzer and Grädel–Kreutzer below). Its stages are a
decreasing chain; they are the transfinite approximation sequence that a step index enumerates.

**What I checked** (`checks/Chain.lean`; 24 theorems, none with a hypothesis on `V` except where
stated). Let `Chain V` be the least class closed under `y ↦ y ⊓ V y` and under meets, and
`knownC V := sInf (Chain V)`.

| Statement | Name in `checks/Chain.lean` |
|---|---|
| every knowledge of the chain is generated, so whatever `V` and meets preserve holds along the chain | `Chain.generated` |
| consistency: `knownC V ≤ V (knownC V)` | `knownC_consistent` |
| elimination: `knownC V ≤ V y` for every `y` of the chain | `Chain.knownC_le_apply` |
| coinduction, in the shape of `known_coind` | `knownC_coind` |
| introduction, in the shape of `le_known` | `le_knownC` |
| `known V ≤ knownC V` | `known_le_knownC` |
| for monotone `V` both are `gfp V` | `knownC_eq_gfp` |
| in the document's own terms: `knownAmong (Chain V) V = knownC V` | `knownAmong_chain` |
| optimality under a *weaker* closure hypothesis (meets and `y ↦ y ⊓ V y`) | `knownAmong_le_knownC` |
| a validity on three claims at which `known V₀ = ∅` and `knownC V₀ = {a}` | `known_lt_knownC` |

The strict example was found by brute force (`checks/chain.py`, `chain3.py`): there is none on one
or two claims; on three claims 16,524 of 200,000 sampled maps separate the two. In `V₀`,
`V ⊤ = {a}`, `V {a} = {a, b}`, `V {a, b} = ∅`: the claim `a` is valid when it alone is known, and
`{a}` is consistent, but `V {a} = {a, b}` is a generated knowledge at which `a` is not valid, so
nothing is known.

**Why it matters.** By the document's own criterion ("the more the class says, the more can be
proved"), the chain is the better class: it is smaller, it yields a consistent knowledge with the
same three rules, it knows at least as much and sometimes strictly more, and its optimality theorem
covers more classes. And no rule of the development needs the larger class: in the whole package the
constructor `Generated.apply` is used in five places, in four declarations —
`Generated.known_le_apply` (where `y ⊓ V y ≤ V y` would do), `same_generated` (twice),
`Generated.comp` and `knownAmong_generated` — and in no rule of the program logic, no test and no
limit.

I did not find a property that `known` has and `knownC` lacks which any client uses. One that it
does have: `known V ≤ Vⁿ (known V)` for every `n` (what is known is valid at what is valid at what
is known, and so on). If that robustness is wanted, it should be said and used.

**Recommendation.** Decide, and write the decision into §1.4 of the note:
- either define what is known by the chain (the rules, `Generated.mem`-style induction,
  `fits_known`, `Generated.comp` carry over; the statement "for monotone `V` it is the greatest
  fixed point" stays; the relation to step-indexing becomes a sentence instead of a silence),
- or keep the generated class and state the property that distinguishes it, with a client.

In both cases the related work must discuss inflationary and deflationary fixed points, and the
sentence "two extreme choices" must be corrected: it holds only among classes closed under `V`.

### T2 (major). The combination of the two foundations has no consumer on the user's side

The theory is told as two foundations and their combination: `fits_known`, "what is known fits at
a rank". At the level of declarations the user's side never uses it.

- `Sig` demands `extValidities.PreservesFitsAll` of every signature (a field of the structure, a
  hypothesis of `heapSig`, carried by every example). Its only consumer is
  `Sig.theoryOf_preservesFits` (`HeapLang/Sig/Basic.lean:194`), and the only users of that instance
  are two examples of `Tests/Interface/Extended.lean`.
- `Theory.PreservesFits` leads to `Theory.fits_valid` → `fits_generated` → `fits_known`, whose users
  are `Theory.above` (`Extensions/`), the instance `Theory.interp_known_stratified` (tests only) and
  tests.
- Of `Model/Combined/KnownFits.lean` the user's side reaches the definition `FitsAll` and
  `fits_pureImp`. `fits_known`, `fits_knownAt`, `same_known_of_fitsAll`, `FitsAll.inf` and
  `storable_and_fits_known` are used by tests only.
- The demonstration of the combination that the documents cite,
  `Tests/Model/Foundations/StoredUpdate.lean`, proves that the stored update fits (`fits_update`,
  by `fits_known`) and gives the result to one instance, which nothing uses: the file compiles
  with its section "It can be stored" and `fits_updateAt` removed (check C18). The cells, the run
  of a stored update and adequacy do not need it.
- 65 declarations of the critical path are reached from the user's side *only* through this
  obligation (`census/cut.py out '[Pp]reservesFits'`): `Stratified`, `DecBelow`, `fits_dec`,
  `fits_fupd`, `fits_wsat`, the fixed-point fitting lemmas, `CallSpec.PreservesFits`, `PostFits`,
  `FitsConf`, `fits_wpPre`/`fits_wpStep`/`fits_pwp`/`fits_twp`, `Claims.AtRank` and its two fitting
  theorems, `Level.fits_eval`, `Level.stratified`, six `gpaco` lemmas and `pwp_eq_gfp`.

**Why.** The invariant rules of the formula layer (`Level.inv_acc`, `Level.inv_alloc`,
`Code.handle_acc`, `Code.handle_alloc`) hold at *every* knowledge `G`, with no hypothesis that `G`
is generated or fits: a body that depends on the knowledge is stored as syntax and read again at
each knowledge, so nothing about the knowledge has to fit. Fitting of what is known is needed for
two things the interface does not offer: storing an update or a weakest precondition *natively*
under an invariant (rank inference at the decoder of what is known), and putting a level above a
theory (`Extensions/Model/Formula/Above.lean`, `Extensions/ProgramLogic/Formula/Import.lean`).

**Why it matters.** It changes what the paper can claim. The formula language is not "one layer
above the combination" in the sense of dependency: it is the device that makes the combination
unnecessary for the user. That is a stronger and simpler story — and the present one asks every
author of a validity for a proof (`PreservesFitsAll`) that nothing downstream consumes.

**Recommendation.** One of:
1. offer what the obligation buys in the interface (a native update or triple under an invariant,
   or a second level) and show it in a case study; or
2. drop the obligation from `Sig`, and move `Model/Combined/`, `ProgramLogic/WeakestPre/Fits.lean`,
   `ProgramLogic/Knowledge/AtRank.lean` and the `PreservesFits` classes to `Extensions/` beside
   `Above`, where their one client is.

### T3 (major for presentation). Soundness does not rest on knowledge or on the formula language

Statement bases, measured as the gate measures them (`checks/Base.lean`: definitions in the closure
of the *statement*, not the proof):

| Theorem | Definitions | Files | Uses `Model/Formula` | Uses `Model/Knowledge` |
|---|---|---|---|---|
| `fupd_soundness_of_holds` | 73 | 13 | no | no |
| `twp_total_heap` | 101 | 21 | no | no |
| `pwp_adequacy` | 105 | 22 | no | no |
| `pwp_adequacy_heap` | 118 | 25 | no | no |
| `Sig.triple_adequacy` | 291 | 48 | 71 definitions | 4 definitions |
| `Sig.wp_adequacy` | 293 | 48 | yes | yes |

The interface's closing theorem is an instance of `pwp_adequacy_heap` at one decoder and the empty
call specification. A reader who wants to trust the logic has to read 118 definitions, not 291,
and none of the second foundation: knowledge and the formula language are *proof devices* (how a
user obtains a `pwp`), not part of what is trusted. The documents say the opposite by their
emphasis: the review guide's count is of the interface theorem, and `docs/two-foundations.md`
spends 940 of its 1,933 lines on the formula language.

**Recommendation.** State `pwp_adequacy_heap` and `twp_total_heap` as the soundness theorems, with
their base; present `Sig.triple_adequacy` as the corollary a user applies. Say explicitly that the
knowledge theory and the formula language are outside the trusted base of a closed program.

### T4 (major). Total correctness is half a theory in the library and half under `docs/`

- `pwp` is the greatest fixed point of `wpStep β d J`, with a call specification `J`. `twp` is
  `lfp (wpPre β d)`, with none (`ProgramLogic/WeakestPre/TotalWeakestPre.lean`). So a total proof
  cannot call an unknown function by a specification, and total claims go through the separate
  device `Lattice.measured` (`Claims.tvalid`, `TotalCalls.lean`).
- The general notion exists: `docs/total-correctness-calls/TotalCalls.lean` (721 lines) defines
  `twpJ β d J := lfp (wpStep β d J)`, proves `twpJ_empty_eq` (it is the library's `twp` at `∅`),
  closing with no guard and total claims against `J`. It declares into the namespaces of the
  package, the gate elaborates it (step 8), and it is not in the library.
- The measure of a total call is `Nat` (`TotalCallOp.measure`, `TotalCallsLt`), although
  `Claims.tvalid` is stated for any well-founded relation and the ranks of the package are ordinals.

A half-adopted design is the one state a publication should not be in: the reader of the library
sees an asymmetric theory, and the reader of `docs/` sees library code that the library does not
contain. **Recommendation:** adopt the design (the note estimates +55 lines in
`TotalWeakestPre.lean` and a 90-line closing module) and delete the file under `docs/`, or remove it
from the gate and present it as future work. Parameterize the measure by a type with a well-founded
relation; `Nat` is the instance.

### T5 (medium). The program logic is fixed at one rank type and one universe

`Model/` is general in the rank type (`[Rank I]`) and universe polymorphic. All of `ProgramLogic/`
is stated at `iProp B GF = IProp Ordinal.{0} B GF` with `B : Type` and `GF : Type 1 → Type 1`. I
checked every occurrence of `Ordinal` under `ProgramLogic/`: each is a type position; no lemma about
ordinals is used. The restriction is a choice, taken for the interface ("as Iris states its weakest
precondition at `iProp Σ`", `IProp.lean`).

For the *interface* the choice is right. For the *theory* it is a loss of generality with no
mathematical reason, and it hides a fact worth stating: the program logic needs of its ranks
exactly what `Rank` gives. **Recommendation:** either state the program logic over `[Rank I]` and
instantiate at the ordinals in `IProp.lean` (the proofs do not change), or say in one sentence in
the theory document that nothing depends on the ordinals and why the statements are specialized.

### T6 (major for clarity). Two knowledge interfaces, and one rule stated up to seventeen times

There are two ways to know something about a program:
(a) `Claims.known` (`ProgramLogic/Knowledge/Claims.lean`), a flat family of claims — used by tests
(the eight files of `Tests/ProgramLogic/Knowledge/`, E21), limits (2 files) and `Extensions/`;
(b) `Theory.known` with the `Calls` fragment (`ProgramLogic/Formula/Calls.lean`) — used by the
interface, the libraries and every example.
(b) uses of (a) the structure, its validity and the closing lemmas. The rules of (a) are restated
for (b), then again in `Sig`.

Counted in the census (statements of the package outside tests, examples and limits):

| Rule | Statements | Files | Layers |
|---|---|---|---|
| coinduction for what is known | 17 | 6 | `Lattice.known_coind`; `Lattice.known_cofix(_map)`; `Theory.known_cofix(_map)`, `Theory.known_inject_cofix(_map)`; `Claims.known_cofix(_map, _pure_step)`, `Claims.tknown_cofix`; `Theory.known_cofix_pure_step(_triple)`; six `Sig.known_cofix_*` |
| introduction | 13 | 7 | `Lattice.le_known`, `Lattice.known_intro`, `Theory.known_intro`, `Theory.known_inject_intro`, three in `Claims`, two in `Calls`, three in `Sig` |
| elimination, in its forms | 46 | 13 | from `Generated.known_le_apply` to `Sig.known_wp` |

Of the 17 coinduction statements, 4 have no user at all and 5 more are used by tests or limits
only. In `Calls.lean` 14 rules come in pairs `X_triple` / `X`, the second obtained from the
first by a precondition `True`; there are 11 more such pairs in `TotalCalls.lean`,
`Extensions/…/Import.lean` and `HeapLang/Sig/Claims.lean`.

The cost is not the lines. It is that a reader cannot tell which statement is *the* rule, and that
the package's own convention (`docs/naming.md`: "one fact has one name: a lemma is not restated …
in another layer") is broken systematically.

**Recommendation.** Choose one presentation per layer: the order-theoretic rule (`Lattice`), the
rule for a theory (`Theory`, stated once for an installed validity), and the user's rule (`Sig`).
Derive (a) as the one-fragment instance of (b) or move it to `Extensions/`; generate the
`X`/`X_triple` pairs or keep the general one only.

### T7 (medium; upstream). The later modality is `True`

`Model/Logic/Pred.lean` interprets `▷ P` as `True`, because Iris-Lean's `BI` class bundles a later
with the law `later_false_impl_sExists`, which `▷ P := P` does not satisfy. The documents say so
(`docs/two-foundations.md` §6). Consequences that they do not draw:

- Iris-Lean's `BIFUpdate` cannot be instantiated: its law `except0` reads
  `◇ (|={E₁,E₂}=> P) ⊢ |={E₁,E₂}=> P`, and with this later `◇ Q` is `True`. Together with the
  indexing of `fupd` by a bound and a decoder, this is why `Model/Inv/FUpd.lean` restates the
  derived laws and 13 proof-mode instances, and why `HeapLang/` re-does the proof mode of upstream's
  HeapLang (its `AbstractWP` is stated over Iris-Lean's `IProp GF` and `|={E}=>`).
- A `▷` in a user's statement type-checks and means nothing. A specification ported from Iris with
  `▷ P` in a precondition silently loses the precondition.
- `HasRank.later` gives `▷ P` rank zero for every `P`. So at the interface `code(▷ B)` is a code
  for every proposition `B`, of any rank, and `⊢ |={⊤}=> inv N (▷ False)` holds at every signature
  (check C23): an invariant that reads as a contradiction is allocated from nothing and gives
  nothing when opened. The notation refuses a later over a code ("a code has no `▷`",
  `Tests/Interface/Codes.lean` ll. 954–965) and accepts it over a proposition.

**Recommendation.** Propose upstream a `BI` without later (the laws about `▷` in a separate class),
and an update interface indexed by a parameter. Until then: one paragraph in the usage guide ("never
write `▷`"), and a check in the gate that no statement of the package outside `Model/Logic` mentions
`later`.

### T8 (medium). The formula language: missing nodes and unexercised generality

- **Missing nodes.** The connective fragment (`Model/Formula/Connectives.lean`) has `pure`, `∗`,
  `-∗`, `∨`, `□`, `∀`, `∃`. It has no `∧`, `→`, `emp`, basic update, `<pers>` or `<affine>`,
  although `Fits` is closed under each. `HasCode.and` codes `P ∧ Q` as `P ∗ Q` when one side is
  persistent. The document says a missing connective "is a native leaf when it has a rank"; that is
  a workaround, and it does not cover a conjunction of two bodies that mention the knowledge. Add
  the nodes or state the reason.
- **Generality with no client.** The open type codes `Ty.types`, `Ty.arr`, `Ty.list`, `Ty.app` and
  `TyOps` (`Model/Formula/Binders.lean`) are used by two tests; the libraries use `data` and
  `carrier`. `AlgebraFor`, `AlgebrasFor`, `ValidityFor`, `ValiditiesFor`, `Level.declared` and
  `Theory.declared` (`Model/Formula/Sum.lean`) are used by one test. `Model/Formula/Single.lean`
  (a one-fragment theory as a flat family) is used by tests only. The first validity of the theory,
  the stored update (`Model/Formula/Updates.lean`), has no example and no library: `Sig`'s words
  for it (`storedUpdate_intro`, `storedUpdate_elim`) are used by tests only.
- **Two halves, one pattern.** In `Sum.lean` the algebras and the validities are the same
  family-over-a-signature construction written twice (`sum`, `single`, `none`, `Of`, `For`).

### T9 (medium). Nine ownership predicates for one notion

`ownM`, `ownOf c`, `ownNamed c γ`, `ownBase`, `ownBaseIn`, `ownBaseNamed γ`, `ownIn r`, `own r γ`,
`ownGhostIn f`: two places (the base, a rank) times three shapes (whole, component, named), two
generic ones and one family. The names are not parallel (`own` at a rank against `ownBaseNamed` at
the base; `ownIn` against `ownBaseIn`), the allocation rules differ in form (`∗` at the base, `∧`
and dependent in the generic one, none at a rank), and the users are uneven: `ownBaseNamed` is the
API of every library (69 uses in `Lib/` and `HeapLang/Lib/`), `own r γ` is used on the path and in
tests only, `ownIn` on the path only. Chapter 2 has the table. **Recommendation:** one predicate
with the place as a `Component`, and named ownership as its `GenMap` instance; keep `ownBaseNamed`
as the user's abbreviation.

### T10 (minor). Smaller points of the theory

- **Enabled tokens.** The enabled token of a *name* is a field of the cell at every rank
  (`Model/Inv/Cells.lean`) and is used at rank zero only (`ownE`). The price is the side condition
  `Rank.zero < b` in `fits_ownE`, `fits_fupd` and `HasRank.fupd`. A component of its own would
  remove it. Justify or change.
- **`Fits` has a redundant hypothesis.** `Fits r P` quantifies over `w` with `✓ w`; a predicate
  holds only at valid elements (`Pred.holds_valid`), so the hypothesis follows from `P.holds w`
  (checked: `checks/Check1.lean`, check C1).
- **`Claims.Consistent` and `Claims.TConsistent`** are `Lattice.Consistent` of the validity,
  unfolded and defined a second time (checked by `Iff.rfl`: checks C2 and C2′). Make them abbreviations.
- **`known V = gfp V` for monotone `V`** (`Lattice.known_generated_eq_gfp`) is the theorem that
  says the construction generalizes coinduction. It is in `Extensions/`, has no user and no test,
  and its name does not describe it. It belongs beside `known`, as `known_eq_gfp_of_monotone`.
- **`Model/Knowledge/Cut.lean`** has no client on the user's side: `knownAt` is used by
  `Extensions/` and tests; `Measure.lean` imports it for `knownAt_measured_le`, which nothing uses.
  By the package's own rule it is an extension.
- **`Adequate`** (`ProgramLogic/WeakestPre/Adequacy.lean`) re-defines Iris-Lean's `adequate`, which
  upstream ties to its step-indexed weakest precondition. Propose the split upstream.
- **`Component`** has seven semantic fields; every instance is a product injection. A retraction
  would derive four of them. Worth one experiment before publication.
- **Robust knowledge.** `Lattice.env F` is `Lattice.robust (fun _ => True) F` written a second
  time; `Robust` (the property) and `robust` (the form) differ by case only.

### T11 (medium). Related work

- **The first foundation has none.** `docs/two-foundations.md` cites CRIS for the formula language
  and nothing for stratification by ranks, predicative storage or a tower of worlds. A publication
  needs the comparison with the stratified and predicative models of higher-order state, and with
  Nola, which also removes the later by storing syntax.
- **Nola** is credited in `docs/consistent-knowledge.md` ("we learned the canonical class from
  Nola") and nowhere else: not in `docs/two-foundations.md`, not in the README, not in the file that
  defines `Generated` and `known`.
- **Fixed points of non-monotone maps** (T1) are not discussed: inflationary and deflationary fixed
  points; approximation fixpoint theory is mentioned.
- **paco.** `Model/Order/GPaco.lean` says it follows `gpacoN.v`; the repository's `NOTICE` has no
  entry for paco (chapter 7, B2).

## 1.4 References used in this chapter

- A. Dawar, E. Grädel, S. Kreutzer, *Inflationary Fixed Points in Modal Logics*, CSL 2001 (LNCS
  2142, 277–291); ACM TOCL 5(2), 282–315, 2004.
  <https://www.cs.ox.ac.uk/publications/publication1707-abstract.html>
- E. Grädel, S. Kreutzer, *Will Deflation Lead to Depletion? On Non-Monotone Fixed Point
  Inductions*, LICS 2003. <https://www.logic.rwth-aachen.de/pub/kreutzer/kreutzer.pdf>
- Y. Matsushita, T. Tsukada, *Nola: Later-Free Ghost State for Verifying Termination in Iris*,
  PLDI 2025 (PACMPL 9, article 151).
  <https://pldi25.sigplan.org/details/pldi-2025-papers/5/Nola-Later-Free-Ghost-State-for-Verifying-Termination-in-Iris>

I looked these up to confirm titles and venues; I did not read the papers for this review, and the
statement that `Generated`/`known` is Nola's derivability is the package's own
(`docs/consistent-knowledge.md` §3).

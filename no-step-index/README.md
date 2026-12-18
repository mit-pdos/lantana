# NoStepIndex: a separation logic with no step index

A higher-order concurrent separation logic with invariants, higher-order ghost state and a
program logic, built with no step index and no later modality, in Lean 4. It rests on two
foundations, stratification and consistent knowledge, each a theory of its own in the model,
where neither imports the other (rule R6 of `scripts/check-layers.py`); they meet in one theorem,
and the program logic uses both. Above their combination, an open formula language, to which
libraries add ways of building an assertion and kinds of claims, holds the contracts that
libraries verified apart share. The model is general in the type of the ranks and in its logic;
the program logic fixes both, the ranks at the ordinals and the logic at the tower's propositions
`iProp B GF`, as Iris fixes its step index and `iProp Σ`, and is general in the language, of which
HeapLang is the instance. The logic proves safety, and termination with the total weakest
precondition; it has no fairness and no liveness.
The package is separate from Lantana. It uses Transfinite Iris-Lean, at the revision Lantana pins,
for its resource algebras, the `BI` interface, the proof mode and the definition of a language,
and none of its step-indexed models. It has no `sorry` and no axiom beyond `propext`,
`Classical.choice` and `Quot.sound`.

## What it is

Each paragraph names the section of the design, `docs/two-foundations.md`, that explains it.

**Stratification** says where a stored proposition lives (§2). Ghost state of rank `r` stores only
propositions about the world below `r`, so the world is a tower built by recursion on the rank
(`Model/Tower/World.lean`). A rank stores what an interpretation, given after the tower is built,
reads its *labels* as (`Storable`); with native labels it stores every proposition that *fits* at
it, one that cannot tell apart two worlds that agree below the rank (`Fits`, `storable_of_fits`).
Storage is exact: two saved propositions under one ghost name are equal (`savedProp_agree`), and
an invariant opens to its body, with no later (`invAt_acc`, `invP_acc`).

**Invariants, masks and bounds** (§2). Invariants are a library over the tower and its ghost
state (`Model/Inv/`), as Iris-Lean's are over `IProp GF`: plain definitions in the logic of the
tower, and one class, `InvIn`, that a world has the ghost state of invariants. An invariant has a
rank and a name in its namespace. A mask and a namespace are sets of names, an Iris-Lean
namespace `N` is read as the set `↑N` (`Model/Inv/Namespaces.lean`), and opening an invariant
takes the enabled token of its name, whatever its rank, so two invariants open at once have
disjoint namespaces, as in Iris. A statement is under a bound, a rank or the top `⊤`:
`fupd β d E₁ E₂ P`, `pwp β d J ⊥ E e Φ`. The rules of invariants ask that the bound contain the
rank of the invariant (`RankIn`), which instance search finds, also for a finite rank under a
bound that contains `ω` (`RankIn.of_omega`), and which holds under the top, so a closed proof
writes no rank. Only what is stored in an invariant names a rank: a masked update under the top
fits at no rank (`not_fits_fupd_top`), and what is stated under a rank is used under every bound
that contains it (`fupd_mono_bound`, `gwp_mono_bound`).

**Consistent knowledge** says what a proposition means that refers to itself (§3). A *validity* is
a map `V` on knowledges, with no law, and what is known, `known V`, is the meet of the knowledges
that `V` generates from `⊤`. It is consistent, `known V ≤ V (known V)`
(`Lattice.known_consistent`), and a claim is established by coinduction (`Lattice.known_coind`).

**Their combination** is one induction (§4): if `V` preserves fitting at `b`, every generated
knowledge fits at `b`, and so does `known V` (`fits_known`, `Model/Combined/KnownFits.lean`). At
`b = succ r`, what is known can be what the interpretation reads a label of rank `r` as, while `V`
speaks of the ghost state of rank `r`: a proposition is stored at the rank it refers to.

**A known claim is a weakest precondition** (§3, "The guard"). A claim is valid at a knowledge
when its expression takes one step of the weakest precondition, a step of the program or a call
of the *ambient* call specification `J`, into the weakest precondition that may also run the
claims of that knowledge, by its *licence*: the step is the guard. A consistent knowledge implements
its licence, so a known claim is a weakest precondition against `J` alone (`Claims.known_plain`).
The later that the `BI` interface asks for is `True` (`Model/Logic/Pred.lean`), and no rule
eliminates it.

**The formula language** (§5), one layer above, writes the contracts of a rank as formulas over
two open signatures of *fragments*, which libraries contribute and a world chooses. A *node* builds
an assertion, read by the algebra of its fragment (`Formula.Level.reduce`); an *ask* is a *claim*
that the knowledge answers (`Formula.Level.eval_ofClaim`). A *theory* has a validity at each slot
of the asks, and its knowledge is one for all the libraries and consistent
(`Formula.Theory.known_consistent`), so libraries that do not know each other are installed
together as they are, in a sum of their signatures (`Formula.Signature.sum`). The pattern of
fragments follows CRIS-lean (see `NOTICE`).

**Codes** are the formulas a user writes (§5, "Writing a contract"). A `Formula.Code` is a
formula, its meaning and the proof that the formula reads as the meaning at every knowledge
(`Formula.Code.read`); the formula is the label of the invariant of the code, which opens to its
meaning (`Formula.Code.handle_acc`).

## Where to read

1. [`docs/two-foundations.md`](../docs/two-foundations.md): the two foundations, their
   combination and the formula layer, what to expect from the Lean files, a glossary.
2. [`docs/no-step-index-usage.md`](../docs/no-step-index-usage.md): how to use the logic: where
   to start by what a proof needs, what a user meets, each with its shortest example, what a user
   needs to know of ranks, and the rules of linking.
3. [`docs/consistent-knowledge.md`](../docs/consistent-knowledge.md): consistent knowledge in
   full, with its proofs on paper.
4. [`docs/no-step-index-review-guide.md`](../docs/no-step-index-review-guide.md): every file,
   bottom-up, with what it is for in at most two sentences.

## Layout

Paths are relative to `NoStepIndex/`. The table of the layers, with the foundation of each
directory and the directories it imports, is printed by `python3 scripts/check-layers.py`.

- `Prelude/`: facts about Iris-Lean's types that Iris-Lean does not have, in its namespaces.
- `Model/Order/`: complete lattices and their fixed points; coinduction up to a closure, the
  closing theorem, simulation (`GPaco.lean`).
- `Model/Logic/`: upward-closed predicates on a resource algebra, their `BI` instance, ownership
  through a component and under a name, soundness.
- `Model/Tower/`: ranks, the tower of worlds, its propositions and fitting, the floor, rank
  inference, fixed points that stay at their rank.
- `Model/Ghost/`: the base and the ghost state of a rank as components, named state, labels (a
  family of labels and its interpretation, native labels as a capability, `NativeOnly`,
  `WithNative`), saved propositions.
- `Model/Inv/`: invariants, a library over the tower and its ghost state: names, masks, cells and
  bounds (`Bound.lean`), the resource algebra of the cells, the ghost state of invariants, with
  the enabled tokens at the rank zero, and world satisfaction (`WSat.lean`), the masked update
  under a bound, what fits under the bound of a rank, the invariant at a label and at a native
  label (`Invariants.lean`), a larger bound and another decoder (`FUpdLe.lean`), soundness, what
  fits at no rank (`Limits.lean`), Iris-Lean's namespaces as sets of names and the tactic
  `solve_ndisj` (`Namespaces.lean`), and rank inference at the numerals of the ordinals
  (`Ordinals.lean`).
- `Model/Knowledge/`: what is known, its characterization, its rules in a logic; at a cut; along
  a well-founded order (`Strata.lean`); the monotone case and a measure; the predicates of a
  knowledge that move along a polarity (`Polarity.lean`).
- `Model/Combined/`: what is known, stored at the rank it speaks of.
- `Model/Formula/`: the formula layer, with no language: formulas over two open signatures and
  their reading at a level, with the types and the masked update of a level (`Syntax.lean`),
  validities, theories and the one knowledge of a theory (`Theory.lean`), the signature of one
  fragment alone (`Single.lean`), sums of signatures and the families of their parts (`Sum.lean`),
  codes, the connectives and type codes, invariants and the fragment of their handles, replacement
  at the claims of one fragment, the level above, and the stored masked updates, a library of
  claims (`Updates.lean`).
- `IProp.lean`: the propositions of the program logic, `iProp B GF`, the tower's at the ordinals,
  at which `ProgramLogic/`, `Lib/` and `HeapLang/` are stated; a layer of one file, which reaches
  the model only.
- `ProgramLogic/WeakestPre/`: the weakest precondition in the tower, over any language, under a
  bound and against a call specification, the rule of a call and the closing of a call
  specification, simulation, a larger bound and another decoder (`Simulation.lean`), linking with
  a hidden library (`Link.lean`), adequacy, the total weakest precondition and its adequacy
  (`TotalWeakestPre.lean`, `TotalAdequacy.lean`), and what fits under a rank (`Fits.lean`).
- `ProgramLogic/Knowledge/`: claims against an ambient call specification, their positions,
  replacement at a family of claims; total claims; claims at a rank, which fit there
  (`AtRank.lean`).
- `ProgramLogic/Formula/`: the weakest preconditions of a level at a knowledge and the family of
  claims read there (`WeakestPre.lean`); the library of the calls, the claims about programs
  (`Calls.lean`): its fragment, its validity by the claims of `ProgramLogic/Knowledge/` frozen at a
  knowledge, the weakest preconditions of a theory, its rules, among them the introduction from
  runs of known claims; the total calls, a library beside it with the same shape
  (`TotalCalls.lean`); the calls alone, their theory and the calls as a family of claims
  (`CallsAlone.lean`), replacement at the calls, the import of the call claims of a lower level
  (`Import.lean`).
- `Lib/`: libraries on the theory that no theorem of `Model/` or `ProgramLogic/` rests on: Iris's
  first-order ghost state in the base, tokens, ghost variables, ghost maps and monotone natural
  numbers (`Token.lean`, `GhostVar.lean`, `GhostMap.lean`, `MonoNat.lean`), and `Lib/Heap/`: the
  algebra of the heap, and the heap in the base, its points-to assertions and their laws
  (`Heap.lean`).
- `HeapLang/`: the instance: the state interpretation and the notation `l ↦ v` (`Basic.lean`),
  the laws of the heap and of fork (`Laws.lean`), evaluation contexts by instance search
  (`Reshape.lean`), the laws of `twp` (`Total.lean`), the tactics (`Tactics.lean`), adequacy
  from every initial state (`Adequacy.lean`); `HeapLang.lean` imports them.
- `Examples/Model/`, `Examples/ProgramLogic/`: a test of each statement and each stated limit.
  `Examples/Model/`: the limits of a logic with no step index, of the diagonal of a decoder and
  of the floor of a handle, each foundation alone in the model and then both (`Foundations/`),
  ghost state and families of labels, the ghost-state libraries of `Lib/` (`Ghost/Libraries.lean`),
  invariants in the proof mode (`Inv/Tower.lean`) and in namespaces (`Inv/Namespaces.lean`),
  knowledge along a well-founded order, the naturals as ranks (`Ranks/Naturals.lean`), the limit
  rank ω of the ordinals and rank inference, and the formula layer at small worlds: levels and
  theories from sums of signatures (`Formula/Sums.lean`), the stored updates and a third party's
  library of claims beside them (`Formula/`).
  `Examples/ProgramLogic/`: `Basics/` (HeapLang, a weakest precondition inside an invariant, a
  limit rank, the shape of a back edge right after a return, a higher-order call specification, a
  library the client does not see),
  `Knowledge/` (claims about stored programs, with no formula language: tasks stored in the
  invariants they open, Landin's knot, a callback that stores itself (`Callback.lean`) and a
  decoder with a floor that knows the same tasks, claims against an ambient call specification, a
  lower library taken into the family above it, parts that call each other, and the limits of
  linking), `Formula/` (the world of the calls, its formulas as
  labels and the readings of native leaves (`NativeLeaves.lean`), a client at abstract
  signatures linked at three worlds, positions and replacement, an ambient call specification
  and the level above, the calls and the stored updates in one world (`MixedWorld.lean`,
  `Integration.lean`), and the limits),
  `Modules/` (libraries verified apart) and `QueueLibrary/` (the library under the queue).
- `Core.lean`: the core, in the order of `docs/two-foundations.md`. `import NoStepIndex.Core`
  is the entry of the library, and `import NoStepIndex` (`../NoStepIndex.lean`) adds every
  example.

## Main theorems

The gate checks every declaration of the package for axioms (step 6 of "How to check"). A main
theorem states what a part of the package establishes, for a reader who does not read its
proofs: a law of a foundation, a rule that the clients of a part build on, the point where two
parts meet, or the witness of a stated limit. For the reader, `scripts/Axioms.lean` counts two
lists, which that check covers like every other declaration: the 30 closed theorems, the
statements about executions, and the 77 main theorems below; the gate compares the second list
with this section.

Ownership through a component and under a name, in `Model/Logic/Own.lean`:

- `ownOf_updateV`: an update of an element of a component is a basic update of its ownership.
- `ownNamed_alloc`: a fresh ghost name for any valid element, which may depend on the name.

Ghost state, labels and saved propositions, in `Model/Ghost/`:

- `not_fits_ownIn`: valid ghost state of rank r that is not below the unit does not fit at r.
- `ReadsNative.read_repr`: an interpretation that reads native labels reads the native label of
  a proposition that fits at r as the proposition itself.
- `storable_nativeOnlyInterp_iff`: with native labels only, a rank stores exactly what fits at it.
- `WithNative.storable_extend_iff`: with native labels beside the labels of a family, a rank
  stores exactly what fits at it and what the interpretation reads the labels of the family as.
- `savedProp_alloc`: a fresh ghost name for any proposition that a rank can store.
- `savedProp_agree`: two saved propositions under one ghost name are equal.
- `savedPred_agree`: two saved predicates under one ghost name are equal.

Invariants and masked updates under a bound, in `Model/Inv/`, and the heap, in
`Lib/Heap/Heap.lean`:

- `fupd_pure_keep`: a pure fact proved under a masked update from a resource is proved with the
  resource kept, by cases on the fact.
- `invAt_alloc_open`: an invariant allocated open, under every bound that contains its rank: its
  handle at once, at the mask without its namespace, and its body only when it is closed.
- `fupd_soundness`: a pure fact under a masked update under a bound, at the full mask, from the
  ownership of a valid base is true.
- `fits_fupd`: a masked update under the bound of the rank b, above the rank zero, at a decoder
  that fits below b, at every mask, of what fits at b fits at b.
- `not_fits_fupd_top`: a masked update under the top, to the false proposition, fits at no rank,
  so what is stored in an invariant is stated under a rank.
- `heap_update`: the whole points-to assertion of a location writes it, by an update of the heap
  algebra in the base.
- `heap_alloc`: an unallocated location is allocated, with its whole points-to assertion.

What is known, at a cut, its characterization, along a well-founded order, in
`Model/Knowledge/`:

- `Lattice.known_consistent`: what is known is consistent, with no hypothesis.
- `Lattice.known_coind`: what is valid at every generated knowledge that contains it is known.
- `Lattice.same_known`: validities that agree at the knowledges the first generates know the same.
- `Lattice.knownAt_consistent`: what is known at a cut is consistent for the validity itself.
- `Lattice.knownAmong_le_known`: no class closed under meets and the validity knows more.
- `Lattice.knownAmong_generated`: what is known is the greatest robust knowledge for the class
  that the validity generates.
- `Lattice.knownStrat_consistent`: knowledge along a well-founded order, each stratum read at the
  knowledge of the strata below, is consistent at every stratum where it is admissible.

Where the two foundations meet, in `Model/Combined/KnownFits.lean`:

- `fits_known`: if the validity preserves fitting at b, what is known fits at b.
- `fits_knownAt`: so does what is known at a cut that fits at b.
- `same_known_of_fitsAll`: validities that agree at the knowledges that fit know the same, if one
  preserves fitting.
- `storable_and_fits_known`: a body read at what is known, as which the interpretation reads a
  label of rank r at the knowledges that fit at succ r, is stored at r by that label, and it fits
  at succ r, where an interpretation that reads native labels stores it.

The closing of a call specification, in `ProgramLogic/WeakestPre/Call.lean`, and linking with a
library that the client does not see, in `ProgramLogic/WeakestPre/Simulation.lean` and
`ProgramLogic/WeakestPre/Link.lean`:

- `CallSpec.pwp_close`: a call specification whose calls each take one step against an ambient
  one, into the weakest precondition against their union, is removed from that weakest
  precondition.
- `CallSpec.pwp_close_union`: two call specifications that call each other are removed together,
  when each call of the first takes one step against the ambient one and each call of the second
  one step against the first and the ambient one.
- `gwp_mono_callSpec_persistent`: a persistent proposition moves a weakest precondition to
  another call specification, when with it every call of the first satisfies the second with the
  proposition added to the family that the call is given.
- `CallSpec.pwp_close_frame`: the closing, at a mask that contains a given set of names, of a
  call specification whose calls take their step there from persistent handles, when the ambient
  calls keep the handles above those names.
- `CallSpec.pwp_link`: a client verified against the specification of a library is linked with
  it, under the same bound and at its mask enlarged by the names of the library, without seeing
  its persistent handles or its invariants.

The rules of a known claim, in `ProgramLogic/Knowledge/Claims.lean`:

- `Claims.known_consequence`: a known claim and a resource give the known claim about the same
  expression at a larger mask whose postcondition follows from the resource and its own, after a
  masked update.
- `Claims.known_cofix_map`: coinduction over a family mapped into the claims: parts whose claims
  run each other are known together.
- `Claims.valid_of_fupdLe`: a first step under a bound and decoder that those of the knowledge
  extend, whose calls are calls of the ambient specification or runs of claims from their
  validity, gives the validity of a claim.

The rules of a claim in a position, in `ProgramLogic/Knowledge/Positions.lean`, the predicates
that move along a polarity, in `Model/Knowledge/Polarity.lean`, and the replacement of the
knowledge in them, in `ProgramLogic/Knowledge/Replacement.lean`:

- `Claims.known_of_plain`: the plain weakest precondition at every generated knowledge gives the
  known claim.
- `Claims.known_of_fupdLe`: so does a weakest precondition under a bound and decoder that those of
  every generated knowledge extend.
- `Claims.plain_known_of_fupdLe`: where the bound and decoder of every generated knowledge extend
  those of what is known, the plain weakest precondition at what is known is the known claim.
- `Claims.mixed_intro`: a wand between known claims, from the validity of its output at every
  generated knowledge.
- `Moves.wand`: a wand moves, its left side along the flipped polarity.
- `Moves.comp`: a predicate that moves, read through predicates that move, moves.
- `Claims.withdraw`: a predicate that moves, at what is known, gives itself at the plain weakest
  preconditions, given bridges at its negative claims.
- `Claims.deposit`: a predicate that moves, at the plain weakest preconditions, gives itself at
  what is known, given bridges at its positive claims.
- `Claims.Generated.positive`: a predicate that moves with no negative claim, at what is known,
  gives itself at every generated knowledge.

The formula layer, in `Model/Formula/`, with the stored updates of `Model/Formula/Updates.lean`:

- `Formula.Level.eval_ofClaim`: an ask reads as the knowledge at its claim, at every knowledge.
- `Formula.Level.fits_eval`: at a knowledge that fits at succ r, a formula reads as what fits
  there.
- `Formula.Level.reduce`: a node reads by the algebra installed for its fragment.
- `Formula.Level.interp_native`: a native leaf of any rank reads as its lift, at every level and
  knowledge.
- `Formula.Theory.valid_inject`: in a theory, the validity at the claim of a local claim is that
  of the validity installed for its fragment.
- `Formula.Theory.known_consistent`: what is known in a theory is valid at what is known, at the
  claims of every library at once.
- `Formula.Theory.fits_known`: when every validity of a theory preserves fitting at succ r, what
  is known fits there.
- `Formula.Theory.restrictLocal_known`: in a signature with one slot, what is known, restricted
  to the local claims, is what the installed validity knows on the local claims.
- `Formula.Level.Above.fupdLe`: the bound and decoder of a level above a level at a knowledge,
  which reads the formulas of the ranks below as the lower level reads them there, extend at every
  knowledge those of the lower level at that knowledge.
- `Formula.Code.handle_acc`: the invariant of a code opens to its meaning at every knowledge.
- `Formula.Code.native_handle`: the handle of the native code of a proposition is the
  invariant with that body, at the same rank, by definition.
- `Formula.Theory.storedUpdate_elim`: a known stored update runs at what is known, from its
  initial mask to its final mask.

The libraries of the calls and of the total calls, in `ProgramLogic/Formula/`:

- `Formula.Theory.known_plain`: a known call claim gives its plain weakest precondition at what is
  known, against the ambient call specification alone.
- `Formula.Theory.known_wp`: the call claim of a family of codes runs with their meanings as its
  postcondition.
- `Formula.Theory.Generated.valid_of_fupdLe`: a first step under a bound and decoder that those of
  a generated knowledge extend, whose calls are calls of the ambient specification or runs of the
  claims known in the theory, gives the validity of a call claim at that knowledge.
- `Formula.Theory.withdraw`: a predicate that moves, at what is known, gives itself with the call
  claims run, given bridges at its negative call claims.
- `Formula.Theory.deposit`: a predicate that moves, with the call claims run, gives itself at
  what is known, given bridges at its positive call claims.
- `Formula.Level.Above.import_plain`: the weakest precondition below of a call claim of codes,
  against an ambient call specification, gives its promoted claim known above, in a theory whose
  calls are installed against a larger one.
- `Formula.Level.Above.import_known`: a call claim known below gives its known claim above, when
  each ambient call below is a call above or a run of a claim known above.
- `Formula.Theory.known_total`: a known total call claim gives its total weakest precondition at
  what is known, by induction on its measure.

The calls and the stored updates in one world, in
`Examples/ProgramLogic/Formula/Integration.lean`:

- `Formula.Integration.client_safe`: a program proved by claims of the two libraries that mention
  each other is safe from every state and returns zero.

The limits of the formula layer, in `Examples/Model/Formula/` and `Examples/ProgramLogic/Formula/`:

- `Formula.UpdateLimit.not_storedUpdate_elim_generated`: a stored update is not eliminated at
  every generated knowledge, since the knowledge where every claim is true is generated.
- `Formula.PlainNotKnown.not_known_of_plain`: the plain weakest precondition at what is known
  does not give the known claim.
- `Formula.PlainNotKnown.not_negative_elim_plain`: what takes the known claim need not take the
  plain weakest precondition.
- `Formula.PlainNotKnown.not_known_wand_of_plain_wand`: a wand between plain weakest
  preconditions gives none between the known claims.
- `Formula.PlainNotKnownTask.plain_entails_iff`: at any theory with the calls installed, for a
  call claim at the full mask and a knowledge whose claim runs, the plain weakest precondition
  gives the claim exactly when the claim holds from nothing.
- `Formula.PlainNotKnownTask.not_known_of_plain`: the plain weakest precondition does not give
  the known claim of a task whose β-redex takes a step on every heap either.
- `Formula.PlainNotKnownTask.ne_plain`: in the formula world, no knowledge equals at the call
  claims its plain weakest preconditions.
- `Formula.PlainNotKnownTask.ne_valid`: in the formula world, no knowledge equals its validity.
- `Formula.NoSameRankImport.not_fupdLe_top`: no import within one rank: the bound and decoder at
  the top knowledge do not extend those at what is known.
- `Formula.NoRewriteUnderHandle.equal_reading_distinct_tags`: two formulas that read alike have
  distinct tags.

The limits of linking, in `Examples/ProgramLogic/Knowledge/`:

- `Knowledge.UnguardedImport.not_unguarded`: without the guard, the import of a weakest
  precondition whose first step may already run the licence is unsound, under every bound and at
  every decoder: a library and its callback would prove a stuck call safe.
- `Knowledge.LinkingLimit.not_licence_le`: a licence that is closed need not be included in the
  runs of the known claims at the top knowledge.

## Limits

`docs/two-foundations.md` states each limit of the logic beside what it limits, with the example
that proves it: in §1, that a meaning that refers to itself has no solution in general; in §2 and
§3, what each foundation cannot do, and in §3 the limits of linking; in §5, those of the formula
layer ("The limits"). What the package does not have is listed once, in its §6, "What you will
not find". The main theorems above include the limits of the formula layer and of linking.

## How to check

From `no-step-index/`: `lake build` builds the package (its dependencies are read from
`../.lake/packages`), and `scripts/check-all.sh` runs eight steps, each of which can fail:

1. the build, with no warning and no `sorry`, so with no finding of the linters that
   `lakefile.toml` switches on;
2. the layering (`scripts/check-layers.py`): the model and the libraries of `Lib/` reach no
   program logic, the model and the program logic no library of `Lib/`, the program logic no
   object language, each directory imports exactly its row of the table, `Model/Knowledge/`
   assumes no monotonicity outside its monotone case and the comparison of a monotone map with
   the envelope (`le_env_of_monotone`), the two foundations stay apart in the model, the root
   files import every module, and every file is a module of the form of "Conventions", with its
   module docstring and no line over 100 characters;
3. the citations (`scripts/check-citations.py`): every declaration, module and path cited in a
   comment of the package, in this file and in the four documents of "Where to read" exists (the
   names of the environment are dumped by `scripts/AllNames.lean`);
4. the review guide lists every file once, after the files it imports, with its length and
   what it is for in at most two sentences (`scripts/check-guide.py`, whose option `--fix`
   rewrites the lengths);
5. Batteries' linters report exactly the findings listed in `scripts/LintAll.lean`;
6. no axiom is declared, nothing uses `sorry`, and no declaration of the package depends on an
   axiom other than `propext`, `Classical.choice`, `Quot.sound` (`scripts/Axioms.lean`), whose
   main theorems are those of this file;
7. the naming lint reports exactly the findings of `scripts/naming-allow.txt`, each with its
   reason, and no declaration name contains a part of `scripts/naming-dropped.txt`, a word that
   the terminology does not use (`scripts/naming-lint.sh`);
8. the proofs of the design of total correctness against a call specification
   (`docs/total-correctness-calls.md`), in `../docs/total-correctness-calls/TotalCalls.lean`, a
   file outside the library, elaborate against the built package with no error and no warning,
   and depend on no axiom other than those three.

## Conventions

- Paths in comments and documents are relative to `NoStepIndex/`, or else to `no-step-index/`; a
  document of `docs/` is named from the repository (`docs/two-foundations.md`).
- Every file is a module: `module`, its imports, each a `public import`, its module docstring,
  and its declarations in one section, `@[expose] public section`, or
  `@[expose] public noncomputable section` in a file whose definitions are noncomputable, closed
  at its last line, so that every declaration is public and every definition unfolds for an
  importer. No line is over 100 characters. Rule R8 of `scripts/check-layers.py` checks the form,
  the module docstring after the imports and the length of the lines; the programs of the gate
  under `scripts/` are plain files, which import each module whole, with the bodies of its
  theorems.
- The package builds under the linters of Iris-Lean: the options of `lakefile.toml` are those of
  `../lakefile.toml`.
- The core declares in `NoStepIndex`, but for `Prelude/`, which declares in the namespaces of
  Iris-Lean's types; an example declares in `NoStepIndex.<Directory>.<File>`, and the documents
  cite an example so (`Knowledge.StoredTask.main_safe`). Two exceptions: as the pattern of a third
  party's fragment, `Formula.Code.and` (`Examples/ProgramLogic/Formula/Link.lean`), and the
  instances at the naturals, in the namespaces of their classes (`RankLe.nat_zero`,
  `Examples/Model/Ranks/Naturals.lean`).
- Names follow Iris-Lean's conventions, which are Mathlib's (`docs/naming.md`).
- A module docstring says what its file declares; a docstring is there only where the name and
  the statement do not say it.

## Provenance

The design comes from notes on ordinal levels
(`ordinal-semantic-levels-for-higher-order-separation-logic.md`), on positive recursion
(`positive-recursion-and-wp-inside-invariants.md`) and on relational tests
(`fixed-points-of-relational-tests.md`), and from the proposals of separate foundations and of a
formula language (`separating-lantana-foundations.md`, `lantana-two-foundations-proposal.md`,
`lantana-cris-syntax.md`), kept as [records](../docs/history/no-step-index/README.md).

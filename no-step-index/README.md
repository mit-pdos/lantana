# NoStepIndex: a separation logic with no step index

A higher-order concurrent separation logic with invariants, higher-order ghost state and a
program logic, built **with no step index and no later modality**, in Lean 4. It rests on two
foundations that do not depend on each other, stratification and consistent knowledge, which
meet in one theorem; above their combination, an open formula language, to which libraries add
ways of building an assertion and kinds of claims, holds the contracts that libraries verified
apart share. The program logic is general in the language, and HeapLang is its instance. The
logic proves safety, and termination with the total weakest precondition; it has no fairness and
no liveness.
The package is separate from Lantana. It uses Transfinite Iris-Lean, at the revision Lantana pins,
for its resource algebras, the `BI` interface, the proof mode and the definition of a language,
and none of its step-indexed models. It has no `sorry` and no axiom beyond `propext`,
`Classical.choice` and `Quot.sound`.

## What it is

**Stratification** says where a stored proposition lives. Ghost state of rank `r` stores only
propositions about the world below `r`, so the world is a tower built by recursion on the rank
(`Model/Tower/World.lean`). A proposition about the ghost state of rank `r` is held by a *label*
of rank `r`, an element of `U (Carrier B GF r)` for the family of labels `U` that the world
chooses, read by an interpretation `D` given after the tower is built (`dec D ⟨r, x⟩ = D r x`):
rank `r` stores the image of `D` at `r` (`Storable`). Native storage is a capability of a
family: a native label for every carrier predicate (`NativeLabel`), read as its lift
(`ReadsNative`), stores every proposition that *fits* at `r`, one that cannot tell apart two
worlds that agree below `r` (`Fits`, `storable_of_fits`). The carrier of rank `r`, the predicates
on the world below `r`, is in bijection with the propositions that fit at `r`: `lift` maps it onto
them and `repr` back (`lift_repr`, `repr_lift`). With native labels only, a rank stores
exactly what fits at it (`NativeOnly`, `storable_nativeOnlyInterp_iff`); `WithNative U'` adds
them to the labels of `U'` (`WithNative.storable_extend_iff`); a formula world stores its
formulas, whose native leaf is the native label. Storage is exact: two saved propositions under
one ghost name are equal (`savedProp_agree`), and an invariant opens to its body, with no later
(`invAt_acc`, `invP_acc`).

**Consistent knowledge** says what a proposition means that refers to itself. A *validity* is a
map `V` on knowledges, with no law, and what is known, `known V`, is the meet of the knowledges
that `V` generates from `⊤`. It is consistent, `known V ≤ V (known V)`
(`Lattice.known_consistent`), and a claim is established by coinduction (`Lattice.known_coind`).
The order on families of propositions is pointwise entailment, so these are entailments at each
claim.

**Their combination** is one induction: if `V` preserves fitting at `b`, every generated
knowledge fits at `b`, and so does `known V` (`fits_known`, `Model/Combined/KnownFits.lean`). At
`b = succ r`, what is known can be what the interpretation reads a label of rank `r` as, while `V`
speaks of the ghost state of rank `r`: a proposition is stored at the rank it refers to. Fitting
is not storage: to store a known claim at rank `r` one also needs a label of rank `r` that the
interpretation reads as it (`Storable`; `storable_and_fits_known` has both premises), and to store
it natively at `succ r` an interpretation that reads native labels. So three promises are
separate, and none implies another: a proposition has a rank bound (`Fits`, `HasRank`), a decoder
represents it at a rank (`Storable`, `Code.read`), and a program proof admits a token that runs
(`Claims.known_intro`, registration). For programs, claims about programs that open the
invariants of rank `r` fit at `succ r` (`Claims.AtRank.fits_known`).

**A known claim is a weakest precondition.** Claims are about programs that may call the
operations of an *ambient* call specification `J`, which the claims do not implement (`J = ∅` for
closed programs). A claim is valid at a knowledge when its expression takes one step of the
weakest precondition against `J`, a step of the program or a call of `J`, into the weakest
precondition that may also run the claims of that knowledge (the *licence*, `Claims.licence`,
joined with `J` in `Claims.relative`): the step is the guard, and with it the proof of a claim may
run the claims of its own knowledge. Without it, a claim about an expression that is not a value
would justify itself by running itself (`Claims.pwp_of_claim`). A consistent knowledge implements
its licence, so the closing of a call specification removes it (`Claims.Consistent.pwp_close`,
from `CallSpec.pwp_close`, one application of the closing theorem of the coinduction,
`Lattice.gpaco_bot_le_gpaco_bot_of_apply_le`): a known claim is a weakest precondition against
`J` alone (`Claims.known_plain`). The later that the `BI` interface asks for is `True`
(`Model/Logic/Pred.lean`), and no rule eliminates it: program proofs get their recursive
hypotheses from guarded steps of the program, by coinduction, or from well-founded descent.

**The formula language**, one layer above, writes the contracts of a rank as formulas over two
open signatures of *fragments*, which libraries contribute and a world chooses. A *node* builds an
assertion: a *level* gives its fragment an algebra, and a library reasons by the *local reduction
law* (`Formula.Level.reduce`), so its rules hold at every level where its fragment is installed.
An *ask* is a *claim* that the knowledge answers: it reads as the knowledge at that claim
(`Formula.Level.eval_ofClaim`). The formulas are the labels of the world, and a native leaf is the
native label. At every knowledge that fits at `succ r`, a formula reads as a proposition that fits
there, with no proof by its author (`Formula.Level.fits_eval`); at every knowledge a native leaf
of any rank reads as its lift (`Formula.Level.interp_native`), so the rules of `invP` hold at
every level and knowledge. A *library of claims* brings a fragment of asks and its *validity*,
which says when its local claims are valid at a knowledge (`Formula.Validity`). A *theory* has a
validity at each slot of the asks (`Formula.Theory`): its validity gives each claim to the
validity of its slot (`Formula.Theory.valid_inject`), and its knowledge, what is known for that
validity, is one for all the libraries and consistent (`Formula.Theory.known_consistent`). A
library proves its rules once, at every theory where its validity is installed, so libraries that
do not know each other are installed together as they are. Preserving fitting is a separate
theorem: when every validity of a theory preserves fitting at `succ r`, what is known fits there
(`Formula.Theory.fits_known`). The language-independent part is in `Model/Formula/`, and the
stored masked updates are a library of claims on it (`Lib/Update.lean`,
`Formula.Theory.storedUpdate_elim`). The claims about programs are the library of the calls, in
`ProgramLogic/Formula/`: a known call claim runs as a plain weakest precondition against the
ambient call specification alone, by the consistency of the call part of what is known, with no
second knowledge (`Formula.Theory.known_plain`). The pattern of fragments follows CRIS-lean (see
`NOTICE`).

**Codes** are the formulas a user writes. A `Formula.Code` is a formula, its meaning (a
predicate of the knowledge) and the proof that the formula reads as the meaning at every
knowledge (`Formula.Code.read`); its constructors build the three together, and the code of an
ask means the knowledge at its claim (`Formula.Code.ask`). The user stores the formula and
reasons about the meaning: the formula is the label of the invariant of the code
(`Formula.Code.handle`), which opens to its meaning (`Formula.Code.handle_acc`), and the call
claim of a family of codes runs with their meanings as its postcondition
(`Formula.Theory.known_wp`). The handle of the native code of `P` is the invariant `invP` with
body `P`, at the same rank and by definition (`Formula.Code.native_handle`).

## Where to read

1. [`docs/two-foundations.md`](../docs/two-foundations.md): the two foundations, their
   combination and the formula layer, what to expect from the Lean files, a glossary.
2. [`docs/consistent-knowledge.md`](../docs/consistent-knowledge.md): consistent knowledge in
   full, with its proofs on paper.
3. [`docs/no-step-index-review-guide.md`](../docs/no-step-index-review-guide.md): every file,
   bottom-up, with what it is for in at most two sentences.

## Layout

Paths are relative to `NoStepIndex/`. The table of the layers, with the foundation of each
directory and the directories it imports, is printed by `python3 scripts/check-layers.py`.

- `Prelude/`: facts about Iris-Lean's types that Iris-Lean does not have, in its namespaces.
- `Model/Order/`: complete lattices and their fixed points; coinduction up to a closure, the
  closing theorem, simulation (`GPaco.lean`).
- `Model/Logic/`: upward-closed predicates on a resource algebra, their `BI` instance, ownership
  through a component and under a name, soundness.
- `Model/Inv/`: sets of names (`NSet.lean`), invariants over an abstract registry, the masked
  update and its soundness, the extension of a domain and a decoder (`FUpdLe.lean`).
- `Model/Tower/`: ranks, the tower of worlds, its propositions and fitting, the floor, rank
  inference.
- `Model/Ghost/`: the base and the ghost state of a rank as components, named state, labels (a
  family of labels and its interpretation, native labels as a capability, `NativeOnly`,
  `WithNative`), saved propositions.
- `Model/InvTower/`: invariants in the tower: the registry as ghost state, the names below a rank
  and a decoder that fits below one, the invariant at a label and at a native label.
- `Model/Knowledge/`: what is known, its characterization, its rules in a logic; at a cut; along
  a well-founded order (`Strata.lean`); the monotone case and a measure; the predicates of a
  knowledge that move along a polarity (`Polarity.lean`).
- `Model/Combined/`: what is known, stored at the rank it speaks of.
- `Model/Formula/`: the formula layer, with no language: formulas over two open signatures and
  their reading at a level (`Syntax.lean`), mask maps (`Masks.lean`), validities, theories and
  the one knowledge of a theory (`Theory.lean`), the signature and the theory of one fragment
  alone (`Single.lean`), codes, the connectives and type codes, invariants and the fragment of
  their handles, replacement at the claims of one fragment, and the level above.
- `ProgramLogic/WeakestPre/`: the weakest precondition over any language against a call
  specification, the rule of a call and the closing of a call specification, simulation and the
  extensions of the domain and the decoder (`Simulation.lean`), linking with a hidden library
  (`Link.lean`), adequacy, the total weakest precondition and its adequacy
  (`TotalWeakestPre.lean`, `TotalAdequacy.lean`).
- `ProgramLogic/Ranks/`: the weakest precondition over the names below a rank, and where it
  fits.
- `ProgramLogic/Knowledge/`: claims against an ambient call specification, their positions,
  replacement at a family of claims; total claims.
- `ProgramLogic/Combined/`: claims in the tower.
- `ProgramLogic/Formula/`: the library of the calls, the claims about programs (`Calls.lean`):
  its fragment, its validity by the claims of `ProgramLogic/Knowledge/` frozen at a knowledge, its
  rules; the calls alone, their theory and the calls as a family of claims (`CallsAlone.lean`),
  replacement at the calls, the import of the call claims of a lower level (`Import.lean`).
- `Lib/`: libraries on the theory that no theorem of `Model/` or `ProgramLogic/` rests on: the
  stored masked updates, a library of claims of the formula layer (`Update.lean`), and
  `Lib/Heap/`: the heap interface, the algebra of the heap, the heap as a component of the base.
- `HeapLang/`: the instance: the state interpretation and the notation `l ↦ v` (`Basic.lean`),
  the laws of the heap and of fork (`Laws.lean`), evaluation contexts by instance search
  (`Reshape.lean`), the laws of `twp` (`Total.lean`), the tactics (`Tactics.lean`), adequacy
  from the empty heap (`Adequacy.lean`); `HeapLang.lean` imports them.
- `Examples/Model/`, `Examples/ProgramLogic/`: a test of each statement and each stated limit.
  `Examples/Model/`: the limits of a logic with no step index, of a decoder fixed in advance and
  of the floor of a handle, the foundations in the model, ghost state and families of labels,
  invariants over any registry and the registry on a flat world (`Inv/Flat.lean`), knowledge
  along a well-founded order, the naturals as ranks (`Ranks/Naturals.lean`) and rank inference,
  and the formula layer at small worlds: the stored updates and a third party's library of claims
  beside them (`Formula/`).
  `Examples/ProgramLogic/`: `Basics/`
  (HeapLang, nested invariants, a limit rank, the shape of a back edge right after a return),
  `Foundations/` (one callback that stores itself, proved once and closed on each foundation),
  `Knowledge/` (claims about stored programs, all but one with no formula language: against an
  ambient call specification, a lower library taken into the family above it, parts that call
  each other, a library the client does not see, a higher-order call specification, and the
  limits of linking), `Formula/` (the world of the calls, its formulas as labels and the readings
  of native leaves (`NativeLeaves.lean`), a client at abstract signatures linked at three worlds,
  positions and replacement, an ambient call specification and the level above, the calls and the
  stored updates in one world (`MixedWorld.lean`, `Integration.lean`), and the limits),
  `Modules/` (libraries verified apart) and `QueueLibrary/` (the library under the queue).
- `Core.lean`: the core, in the order of `docs/two-foundations.md`. `import NoStepIndex.Core`
  is the entry of the library, and `import NoStepIndex` (`../NoStepIndex.lean`) adds every
  example.

## Main theorems

The gate checks every declaration of the package for axioms (step 6 of "How to check"). A main
theorem states what a part of the package establishes, for a reader who does not read its
proofs: a law of a foundation, a rule that the clients of a part build on, the point where two
parts meet, or the witness of a stated limit. For the reader, `scripts/Axioms.lean` counts two
lists, which that check covers like every other declaration: the 35 closed theorems, the
statements about executions, and the 76 main theorems below; the gate compares the second list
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

Invariants over any registry, in `Model/Inv/FUpd.lean` and `Model/Inv/Invariants.lean`:

- `fupd_pure_keep`: a pure fact proved under a masked update from a resource is proved with the
  resource kept, with no property of the model.
- `inv_alloc_open`: an invariant allocated open: its handle at once, at the mask without its
  namespace, and its body only when it is closed.

Invariants, in the tower and on a flat world, in `Model/InvTower/` and
`Examples/Model/Inv/Flat.lean`, and the heap, in `Lib/Heap/HeapTower.lean`:

- `instRegistry`: the registry of the tower, at any family of labels; a name of rank r takes a
  label of rank r.
- `fupd_soundness`: a pure fact under a masked update from the ownership of a valid base is true.
- `fits_fupd`: a masked update over the names below b, at masks below b, of what fits at b fits
  at b.
- `Inv.Flat.instRegistry`: the registry of the flat world, with no ranks.
- `instHeapG`: the heap of the tower, a component of the base.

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
- `CallSpec.pwp_close_frame`: the closing, at a mask that contains given names of the domain,
  of a call specification whose calls take their step there from persistent handles, when the
  ambient calls keep the handles above those names.
- `CallSpec.pwp_link`: a client verified against the specification of a library is linked with
  it, over more names and at larger masks, without seeing its persistent handles or its
  invariants.

The rules of a known claim, in `ProgramLogic/Knowledge/Claims.lean`:

- `Claims.known_consequence`: a known claim and a resource give the known claim about the same
  expression at a larger mask whose postcondition follows from the resource and its own, after a
  masked update.
- `Claims.known_cofix_map`: coinduction over a family mapped into the claims: parts whose claims
  run each other are known together.
- `Claims.valid_of_fupdLe`: a first step over a domain and decoder that those of the knowledge
  extend, whose calls are calls of the ambient specification or runs of claims from their
  validity, gives the validity of a claim.

The rules of a claim in a position, in `ProgramLogic/Knowledge/Positions.lean`, the predicates
that move along a polarity, in `Model/Knowledge/Polarity.lean`, and the replacement of the
knowledge in them, in `ProgramLogic/Knowledge/Replacement.lean`:

- `Claims.known_of_plain`: the plain weakest precondition at every generated knowledge gives the
  known claim.
- `Claims.known_of_fupdLe`: so does a weakest precondition over a domain and decoder that those of
  every generated knowledge extend.
- `Claims.plain_known_of_fupdLe`: where the domain and decoder of every generated knowledge extend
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

The formula layer, in `Model/Formula/`, and the stored updates, in `Lib/Update.lean`:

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
- `Formula.Level.Above.fupdLe`: the domain and decoder of a level above a level at a knowledge,
  which reads the formulas of the ranks below as the lower level reads them there, extend at every
  knowledge those of the lower level at that knowledge.
- `Formula.Code.handle_acc`: the invariant of a code opens to its meaning at every knowledge.
- `Formula.Code.native_handle`: the handle of the native code of a proposition is the
  invariant with that body, at the same rank, by definition.
- `Formula.Theory.storedUpdate_elim`: a known stored update runs at what is known, from the mask
  of its first code to that of its second.

The library of the calls, in `ProgramLogic/Formula/`:

- `Formula.Theory.known_plain`: a known call claim gives its plain weakest precondition at what is
  known, against the ambient call specification alone.
- `Formula.Theory.known_wp`: the call claim of a family of codes runs with their meanings as its
  postcondition.
- `Formula.Theory.withdraw`: a predicate that moves, at what is known, gives itself with the call
  claims run, given bridges at its negative call claims.
- `Formula.Theory.deposit`: a predicate that moves, with the call claims run, gives itself at
  what is known, given bridges at its positive call claims.
- `Formula.Level.Above.import_plain`: the weakest precondition below of a call claim of codes,
  against an ambient call specification, gives its promoted claim known above, in a theory whose
  calls are installed against a larger one.
- `Formula.Level.Above.import_known`: a call claim known below gives its known claim above, when
  each ambient call below is a call above or a run of a claim known above.

The calls and the stored updates in one world, in
`Examples/ProgramLogic/Formula/Integration.lean`:

- `Formula.Integration.client_safe`: a program proved by claims of the two libraries that mention
  each other is safe from the empty heap and returns zero.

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
- `Formula.PlainNotKnownTask.not_isTask_of_wp`: the same at the queue: the weakest precondition
  of the call at what is known does not give its task.
- `Formula.PlainNotKnownTask.ne_plain`: in the formula world, no knowledge equals at the call
  claims its plain weakest preconditions.
- `Formula.PlainNotKnownTask.ne_valid`: in the formula world, no knowledge equals its validity.
- `Formula.NoSameRankImport.not_fupdLe_top`: no import within one rank: the domain and decoder at
  the top knowledge do not extend those at what is known.
- `Formula.NoRewriteUnderHandle.equal_reading_distinct_tags`: two formulas that read alike have
  distinct registry tags.

The limits of linking, in `Examples/ProgramLogic/Knowledge/`:

- `Knowledge.UnguardedImport.not_unguarded`: without the guard, the import of a weakest
  precondition whose first step may already run the licence is unsound, at every decoder: a
  library and its callback would prove a stuck call safe.
- `Knowledge.LinkingLimit.not_licence_le`: a licence that is closed need not be included in the
  runs of the known claims at the top knowledge.

## Using the logic

What a user meets, each with its shortest example. Program proofs are written in `IProp`. A body
that fits at the rank that stores it goes into `invP` or a native saved proposition. A stored
contract that refers to claims of its own rank is a code, built with `Code`, which carries the
proof of what it means at every knowledge; in a formula world `invP` and `Code.native` use the
same native label. An operation that the language lacks is a fragment, installed in the signature
with the rule that reads it, once; a kind of claim that knowledge answers is a library of claims,
a fragment of asks with its validity, installed in a theory. The model takes other families of
labels, for foundational constructions and for backends of their own; a client of the formula
language meets `Code` first and writes no label by hand. Where to start, by what the proof needs:

| What the proof needs | Start with |
|---|---|
| An assertion about an ordinary program | `IProp` and the weakest precondition (items 7 to 12) |
| Storing a proposition that fits at the rank that stores it | native storage (`invP`, `savedProp_alloc_native`), or `Code.native` in a code |
| A stored contract that mentions claims of its own rank, or needs a formula | a code (`Code` and its constructors) and its handle (`Code.handle`, `Code.inv`); the queue (item 15) |
| A callback stored in a cell, proved and run | a call claim of codes (`Code.callClaim`) in the code of the cell (`Code.call`), known from a program proof (`Theory.known_of_plain`, `Theory.known_intro_pure_step`, `Theory.known_cofix_pure_step`), the cell allocated with its own handle (`Code.handle_alloc_self`), the claim run (`Theory.known_wp`) and adequacy (`pwp_adequacy_heap`): `Examples/ProgramLogic/Formula/Factorial.lean`, the shortest complete client (items 1 and 3) |
| A finite list or tree of contracts | a code by structural recursion (`Formula.CellList.cells`) |
| Another connective, or another operation that the language lacks | a fragment and its algebra, with the proof that its meaning fits (`Formula.Link.conjunctionAlgebra`), installed in the signature, codes by `Code.node`, the rules of `Moves` that the proof uses (item 2) |
| Another kind of claim, which knowledge answers | a library of claims: a fragment of asks, its local claims and codes by `Code.ofClaim`, a validity with the proof that it preserves fitting, an installation class and the rules of the library (`Formula.ThirdParty.Holds`, item 2) |
| A masked update stored for later | a stored update (`Code.storedUpdate`), known from the update at every generated knowledge (`Theory.storedUpdate_intro`) and run at what is known (`Theory.storedUpdate_elim`; `Formula.UpdateWorld.allocCell_run`) |
| A callback that reuses its own invariant | a claim, proved at every generated knowledge (`Claims.known_cofix_pure_step`; on codes, `Theory.known_cofix_pure_step`) |
| A stored program that calls an operation implemented later | claims against an ambient call specification, closed by `CallSpec.pwp_close` (item 14) |
| A callback for a library that asks less than its provider proved | `Claims.known_consequence`; on codes, `Theory.known_consequence` (item 14) |
| A lower library that runs the programs of the library above it | `Claims.known_le_known` (linking) |
| Two libraries that call each other | `CallSpec.pwp_close_union`, or claims of one family by `Claims.known_cofix_map` (linking) |
| A library whose handles and invariants its client does not see | `CallSpec.pwp_link` (linking) |
| A library verified at a lower rank, reused above | `Theory.above`, `Level.Above.import_plain`, `Level.Above.import_known` (item 13) |
| A loop whose back edge follows a return | `gwp_bind_guarded` (item 9) |
| A library of ghost state of its own, or a backend | a family of labels of its own, with `invAt` and `Storable` (`Knowledge.StoredTask.cellInv`, `Modules.Mailbox.slotInv`; item 7) |

1. **Codes carry their reading.** A `Formula.Code` is built with its meaning by `ofForm`,
   `native`, `ofClaim`, `ask`, `node`, `stated`, `pure`, `sep`, `wand`, `or`, `box`, `forall`,
   `exists`, `bigSepL`, `existsData`, `forallData`, `inv`, and by the libraries of claims `call`
   and `storedUpdate`, and reads as its meaning at every knowledge (`Code.read`). The constructors
   are reducible, so the proof mode sees the meaning of a code, and a rule over codes covers every
   formula (`Code.ofForm`). Its formula is the label of its invariant (`Code.handle`), so a client
   writes no label, and the native code of `P` has the handle `invP N P` (`Code.native_handle`).
   `Examples/ProgramLogic/Formula/CellList.lean`. The claims of codes are local claims whose
   children are the formulas of codes (`Code.callClaim`, `Code.storedUpdateClaim`), and a local
   claim of an installed fragment is a claim by a coercion (`Claim.inject`), so the rules are
   stated at `T.known ↑a`. Where unification cannot recover the family of codes of a claim from
   its formulas, the family is given: the postcondition of `Theory.known_wp` at a run
   (`Formula.Factorial.call_fact`), and `(p := fun _ => Code.pure True)` at an introduction
   (`Formula.PlainNotKnown.skip_known`); a world writes its claims by the definition of
   `Code.callClaim` at its level (`Formula.World.callClaim`), so that they unify with the claims of
   the rules.
2. **Fragments and libraries by instance search.** `FragmentIn`, `AlgebraIn`, `Connectives` and
   `Handles` let `p.sep q` find its slot and algebra, and `ValidityIn` and the installation class
   of a library of claims (`Calls`, `Updates`) let the rules of the library find its slot and its
   validity. `Examples/ProgramLogic/Formula/Link.lean` adds a third party's fragment of nodes
   (`Formula.Link.Conjunction`), and `Examples/Model/Formula/ThirdParty.lean` a third party's
   library of claims beside the stored updates (`Formula.ThirdParty.Holds`). A library of claims
   is a fragment of asks, the local claim of a family of codes and its code by `Code.ofClaim`
   (`Formula.ThirdParty.holdsClaim`, `Formula.ThirdParty.holdsCode`), a validity with the proof
   that it preserves fitting (`Validity.PreservesFits`), an installation class, a `Prop` class
   over the membership of its fragment (`[FragmentIn F A]`) whose one field installs the validity,
   and its rules, proved once from the local rules of an installed validity
   (`Theory.known_inject_intro`, `Theory.known_inject_cofix_map`, `Theory.known_inject_elim`) at
   every theory where it is installed. A fragment installed at two slots of a signature gives
   formulas with equal readings and different codes, and a handle observes the code, so its
   membership (`FragmentIn`) may be given explicitly, and libraries that share a handle use the
   same one.
3. **A world in a few lines.** A level from the algebras of its nodes (`Level.ground`,
   `Formula.World.level` in `Examples/ProgramLogic/Formula/World.lean`) reads the formulas of the
   ranks it does not otherwise read by `defaultRest`: a native leaf as its lift, an ask and a node
   as `False`; a level made by hand gives `Level.rest_native`, so every level reads the native
   leaves of every rank as their lift (`Level.interp_native`,
   `Examples/ProgramLogic/Formula/NativeLeaves.lean`). A mask map reads the mask codes of the
   libraries that need masks (`MaskMap.ground`). A theory is the slot type of the asks, the
   table of their fragments and that of their validities, the slots `⟨slot, rfl⟩`, the
   installations `⟨⟨rfl⟩⟩` and the instance that it preserves fitting, by cases on the slot: 29
   lines of code for the calls and the stored updates (`Formula.MixedWorld.theory`); the theory of
   one fragment alone is `Theory.single`, and `callsTheory` for the calls alone. The calls are
   installed against an ambient call specification `J`, and the installation determines the mask
   map and `J`: a theory has the weakest precondition and the plain weakest precondition at a
   knowledge and at what is known, `T.wpAt G E e Φ`, `T.wp E e Φ`, `T.plainAt G a`, `T.plain a`
   (`Theory.wp`), and the stored updates the masked update at a knowledge, `T.fupdAt G E₁ E₂ P`.
   A statement over an abstract theory names the expressions of its installation,
   `[Calls (Expr := Exp) T masks ∅]` (`Formula.Client.exchange_known`). The examples pass `∅`, and
   `World.lean` keeps short names at `∅` (`Formula.World.known`, `Formula.World.wp`,
   `Formula.World.plain`); `Examples/ProgramLogic/Formula/Ambient.lean` takes another and closes
   it at the end by `CallSpec.pwp_close`. `Theory.above` makes the level of a higher rank above
   what a theory knows (`Formula.ImportReader.level1`), and `Level.above` above any knowledge that
   fits. HeapLang's program parameters fit at the least rank (`heapLangProgramRank`), and instance
   search finds `RankLe Rank.zero (Rank.succ 0)`, the side condition of a level of rank `0`. A
   concrete world declares the algebras of its base and of its ghost state once, as scoped
   instances at a high priority (`Formula.World.baseAlg`, `Formula.World.ghostAlg`), since the
   type of every carrier mentions them and elaboration searches them at each mention; a client
   activates them by `open` or `open scoped` of the world.
4. **Replacement by composition.** One rule of `Moves` per connective
   (`Model/Knowledge/Polarity.lean`). The meaning of a code is made of connectives, so the rules
   apply to it as they are. A predicate that moves goes from a knowledge to the same with the
   claims of one fragment replaced, given bridges at its local claims (`Moves.to_replaceLocal`);
   for the calls, `Theory.withdraw` and `Theory.deposit` replace each call claim by its plain
   weakest precondition at what is known (`Theory.plainKnown`).
   `Formula.Decorator.moves_contract` (`Examples/ProgramLogic/Formula/Decorator.lean`).
5. **Rank inference.** `HasRank`, with `RankEq`, `RankLe`, `MaskBelow`, `ProgramRank`, finds the
   rank of what `invP` or `savedProp_alloc_native` stores, and that the heap fits. A maximum of two
   ranks is the greater where `RankLe` orders them, and the successor of a maximum for two
   successors (`RankEq.max_eq_left`, `RankEq.max_eq_right`, `RankEq.max_succ_succ`), at successors
   written `Rank.succ`: one written with the ordinals' own successor (`succ ω` after
   `open Ordinals.Ordinal`) is not matched, and such a maximum stays as it is. For a masked update
   or a weakest precondition over the names below a rank it asks that the decoder fit below the
   rank (`DecBelow`), which instance search finds for a stratified interpretation, at a level for
   the decoder at what is known in a theory that preserves fitting
   (`Theory.interp_known_stratified`). A decoder that reads a knowledge fits below a rank at a
   knowledge that fits there (`DecBelow.dec_of_fits`; beside native labels,
   `DecBelow.extend_of_fits`; `Knowledge.StoredTask.cellInterp_decBelow`): no decoder needs the
   floor (`Model/Tower/Floor.lean`), which has no rules in the proof mode. An interpretation need
   not be stratified to be used: soundness, adequacy and the rules of invariants at a label take any
   decoder. Being stratified serves two things only: a decoder that fits below every rank by
   instance search (`DecBelow.of_stratified`), and a bound on what a rank stores, which fits at its
   successor (`fits_dec`, `fits_of_storable`). The rank found is an upper bound, and `invP N P` is
   the invariant at the rank found, so a handle that two proofs share states its rank at its
   definition (`Ranks.RankInference.defaultHandle_ne_weakenedHandle`).
   `Examples/Model/Ranks/RankInference.lean`.
6. **Ownership through a component.** A library asks that its algebra be a `Component` of the
   world's, found by instance search: of the base (`Component.base`), of the ghost state of a rank
   (`Component.point`, `GhostIn`), of invariants (`InvIn`), of the heap (`HeapIn`). Ownership is
   `ownOf` at it, with its laws proved once (`ownOf_op`, `ownOf_update`, `ownOf_mono`), and
   `ownBase`, `ownBaseIn`, `ownIn` are its cases; ownership under a name is `ownNamed`, with
   `ownNamed_alloc` and `ownNamed_mono`, and `own`, `ownBaseNamed` are its cases. A library is
   stated once for every world that holds it. Instance search picks a component by its type, so two
   components of one type need named projections. `Examples/Model/Ghost/Worlds.lean`,
   `Examples/Model/Ghost/BaseNames.lean`.
7. **Invariants at a label, as in Iris.** `invAt` is the invariant at a label of a rank, allocated
   from its body (`invAt_alloc`), from a body that may use its own handle (`invAt_alloc_self`),
   or open, with the handle at once at the mask without its namespace and the body only when it
   is closed (`invAt_alloc_open`; over any registry, `inv_alloc_open`), and opened to its body,
   with no later (`invAt_acc`), at every family of labels and every interpretation. `invP N P` is
   `invAt` at the native label of `P`, for a family with native labels, with its rules under an
   interpretation that reads them; a family of one's own uses `invAt` itself
   (`Knowledge.StoredTask.cellInv`), and so does a label `a` of `U'` in `WithNative U'`, as
   `invAt N r (.inr a)`. `imod invP_acc … with ⟨HP, Hclose⟩`
   opens an invariant, and the masked update is in the proof mode (`Model/Inv/FUpd.lean`).
   `Examples/ProgramLogic/Basics/Nested.lean`; over any registry,
   `Examples/Model/Inv/Opening.lean`. At a label that depends on the fresh name (`inv_alloc_dep`,
   `invAt_alloc_dep`) the body may store an update at the mask without that name
   (`Basics.HeapLangBasic.stored_update_run`). Pure facts under masked updates combine by cases
   on whether they hold, with no property of the model (`fupd_pure_forall`, `fupd_pure_keep`,
   `fupd_pure_forall_keep`).
8. **Call specifications.** The weakest precondition is relative to a `CallSpec`, which states the
   precondition and the postcondition of a call once, with four obligations; `CallSpec.triples`
   makes one from a family of preconditions, expressions, masks and postconditions
   (`Knowledge.Ambient.incrSpec`). Every rule of the weakest precondition holds against any call
   specification, with no hypothesis on it, and a call is a step (`CallSpec.gwp_call_le`); a
   client of two libraries is verified against the union of their specifications, their least
   upper bound (`CallSpec.union_le`); a weakest precondition stored at a rank asks that its
   specification preserve fitting (`CallSpec.PreservesFits`, instances for `∅` and for a union).
   `Claims.runOne`. A specification may use the weakest preconditions it is given, as that of a
   function that runs its argument does. The laws of `CallSpec` hold at every family and not only
   at weakest preconditions, so such a
   specification states its own weakening: intermediate postconditions, a wand to the
   postcondition, a smaller mask (`Knowledge.HigherOrder.twiceSpec`). Stored at a rank, it
   quantifies over intermediate postconditions that fit there, and so preserves fitting
   (`Knowledge.HigherOrder.twiceSpec_preservesFits`). A specification may also
   hand a weakest precondition to the component that implements it, as a task to a queue: over
   the names below `b`, against a specification that preserves fitting at `b`, the weakest
   precondition fits at `b` (`fits_pwp`), so the implementation can store it in an invariant that
   it opens.
9. **The rules of the weakest precondition.** `elimModal_fupd_gwp` lets `imod` take a masked
   update at the mask of the goal. Around an atomic step the masks may change:
   `elimModal_fupd_gwp_atomic` takes a mask-changing update, and the goal becomes the weakest
   precondition of the atomic expression at
   the inner mask, against the empty call specification at the empty hypothesis (`gwp_atomic`),
   since a configuration of a hypothesis at the inner mask is not one at the outer mask.
   `gwp_cofix`, `gwp_cofix_map`, `pwp_pcoind` prove a loop or a server in one step:
   coinduction plays the part of Löb induction. `Modules.MailboxRun.poll`
   (`Examples/ProgramLogic/Modules/MailboxRun.lean`). The continuation of an expression that
   takes a step may use the guarded hypothesis at once (`gwp_bind_guarded`), for a back edge right
   after a return (`Basics.BackEdge.loop_pwp`, a conditional lemma that shows the shape). A
   weakest precondition at the empty hypothesis is one at any hypotheses (`gwp_of_pwp_bot`).
10. **Programs as steps.** Evaluation contexts by instance search (`Reshape`), the tactics
    `hl_pure`, `hl_pures`, `hl_rec`, `hl_bind`, `hl_value`, the notation `l ↦ v`. To step through
    a program: `hl_pures` until the next redex is not pure (`hl_rec` first at a call of a named
    function); then `hl_bind` and the law of the redex (`iapply gwp_load $$ Hl`, …); at an atomic
    redex, open invariants with `imod invP_acc …` before the law and close them in its
    continuation; finish with `hl_value`. The `gwp` rules keep the hypotheses of the goal, and the
    guarded hypothesis is usable at once after `gwp_pure_reshape`, `gwp_rec_reshape` and
    `gwp_fork_ctx`; `pwp_bind_reshape` and `pwp_seq` put the bound expression at `⊥`. Where a
    proof gives the step of a validity or of a call itself (`wpPre_pure_step`), a pure step at
    the first redex is one of the expression (`Reshape.pure_step`), and the first step of a call
    `f v₁ v₂` of a function of two arguments is the β-step of `f v₁` (`pure_step_app2`;
    `Knowledge.Reentrant.count_spec`). `Examples/ProgramLogic/Basics/HeapLangBasic.lean`, the
    tour of the instance.
11. **Heap laws proved once,** for any pre-fixed point (`HeapLang/Laws.lean`), for `gwp` and
    `twp` (`HeapLang/Total.lean`). `Basics.HeapLangBasic.seq_pwp`, `Basics.HeapLangBasic.seq_twp`:
    one program under both.
12. **Adequacy closed at the instance.** `pwp_adequacy_heap`, `twp_total_heap`, `fupd_soundness`,
    `exists_heap_init`: a closed theorem is one line and names no model. The base is the heap and
    any first-order ghost state (`HeapBase`). Safety is adequacy for a pure postcondition
    (`Adequate`): no thread of a reachable pool is stuck, so progress is stated thread by thread,
    and a value that the main thread returns satisfies the postcondition.
    `Formula.Factorial.factorial_safe`
    (`Examples/ProgramLogic/Formula/Factorial.lean`). The theorems they instantiate take the
    decoder after a basic update, so that it may read the ghost names allocated at the start
    (`fupd_soundness_of_holds`, `pwp_adequacy`, `twp_total`; `Examples/Model/Ghost/Worlds.lean`).
13. **Knowledge and claims in the proof mode.** `Lattice.known_intro`, `Lattice.known_cofix`,
    `Claims.known_intro`, `Claims.known_plain` are entailments, and so are their forms at a theory,
    `Theory.known_intro`, `Theory.known_of_plain`, `Theory.known_plain` and `Theory.known_wp`; the
    rules of the lattice hold at each claim, where the proof mode reads the order as entailment
    (`Lattice.asEmpValid_le`). A family of claims is best an `abbrev`, so that the proof mode sees
    through its decoder and its expressions. `Theory.above` makes the level above what a theory
    knows, and `Level.Above.import_plain` imports a weakest precondition below, proved against an
    ambient call specification, into the theory above, whose calls are installed against a larger
    one (`Examples/ProgramLogic/Formula/ImportReader.lean`); `Level.Above.import_known` imports a
    known claim below, when each ambient call below is a call above or a run of a claim known above
    (`Formula.Ambient.twice_known_above`).
14. **Claims against an ambient call specification.** A stored program may call an operation that
    the knowledge does not implement, an operation of the environment or a library linked later: its
    claims are valid against an ambient call specification (`Claims.valid`), known from an
    ordinary weakest precondition against it (`Claims.known_of_plain`) and run against it
    (`Claims.known_plain`). When the operation is implemented, the closing of a call specification
    removes it (`CallSpec.pwp_close`): each call takes one step against what remains into the
    weakest precondition against the union. `Knowledge.Ambient.client_safe`
    (`Examples/ProgramLogic/Knowledge/Ambient.lean`). A known claim and a resource give the known
    claim about its expression at a larger mask whose postcondition follows from its own
    (`Claims.known_consequence`; at codes, `Theory.known_consequence`): a callback handed to a
    library that asks less than its provider proved (`Knowledge.Linking.upper_above`).
15. **Patterns for libraries.** A proof against an interface realized on both foundations
    (`Foundations.Callback.Layout`), contracts as structures of `Prop` (`Modules.Registration`),
    the accessor of a lock (`QueueLibrary.Lock.Access`). The queue shows the layers: the lock is
    proved at any label that the decoder reads as its body (`QueueLibrary.Lock.Access.of_invAt`,
    `QueueLibrary.Lock.lockInvAt_alloc`), the task queue at any decoder and task predicate whose
    decoder reads a label as the lock over its content (`QueueLibrary.TaskQueue.Layout`), and the
    queue at every theory with the calls installed takes for that label the formula of a code with
    the ask of a call claim for each task (`Modules.Queue.bodyCode`, `Modules.Queue.layout`, by
    `Level.interp_self` and `Code.read`); a task at a knowledge is a claim of it
    (`Modules.Queue.isTask`), and its contracts name no label.
    `Modules.QueueLink.jobs`, a link. Two callbacks that put each other into the queue become
    tasks together (`Modules.RegistrationPair.register_pair`). One proof serves several worlds in
    two ways: `Examples/ProgramLogic/Foundations/Callback.lean` proves against a layout that each
    foundation realizes, and `Examples/ProgramLogic/Formula/Client.lean` proves on codes at
    abstract signatures, at every theory with the calls installed, linked by instantiation
    (`Formula.Link.exchange_safe`; at the world of two libraries,
    `Examples/ProgramLogic/Formula/MixedLink.lean`).

**Linking.** Parts verified apart are put together by one rule each.

| Rule | When | Example |
|---|---|---|
| `CallSpec.pwp_close` | a library implemented after its clients were verified against its specification: each call takes one step against what remains | `Knowledge.Ambient.client_closed` |
| `Claims.known_le_known` | a lower library whose ambient calls are runs of the known claims of the family above it | `Knowledge.Linking.upper_twice` |
| `CallSpec.pwp_close_union` | two parts that call each other, as operations: each call of the first takes one step against `J`, each call of the second one step against the first and `J` | `Knowledge.Mutual.ten_safe` |
| `CallSpec.pwp_close_family` | a family of parts that call each other, each member from its token | |
| `Claims.valid_of_fupdLe` | a program proved over a domain and decoder that those of the knowledge extend, which runs the licence after a step of its own | `Knowledge.Mutual.even_valid`, `Knowledge.Reentrant.count_valid` |
| `Claims.known_cofix_map` | parts that call each other as claims of one family: each proves its own claims at every generated knowledge that contains them all | `Knowledge.Mutual.nine_safe`, `Knowledge.Reentrant.four_safe` |
| `CallSpec.pwp_link` | a library whose persistent handles and invariants the client does not see: each call, with the handles, at a mask that contains the names of the invariants, takes one step | `Knowledge.HiddenLibrary.main_safe` |
| `Level.Above.import_plain` | a level of a lower rank used by a level above | `Formula.ImportReader.readerCellInv_alloc`, `Formula.Ambient.call_above` |
| `Level.Above.import_known` | the known claims of a lower level whose ambient calls the theory above serves, as calls or as runs of claims known above | `Formula.Ambient.twice_known_above` |

Each part of a cycle exports the weakest precondition of its program against a call
specification that contains the calls of the other part, from any tokens, after a step of its own
(`Knowledge.Mutual.even_spec`,
`Knowledge.Reentrant.count_spec`). `known_le_known` and `Claims.known_of_fupdLe` are instances
of `valid_of_fupdLe`, whose first step is the guard: without it a library and its callback prove
anything (`Knowledge.UnguardedImport.not_unguarded`). `pwp_link` asks that the calls of `J` keep
the handles above the hidden names (`CallSpec.Frames`), as every specification does that does not
use the weakest preconditions it is given (`CallSpec.Frames.of_const`).

## Limits

- No proposition `P` is equivalent to `□ (P -∗ False)`
  (`Limits.NegativeFixpoint.no_negative_fixpoint`), and an update of the world is neither
  monotone nor antitone in it (`Limits.WorldUpdate.not_monotone_worldUpd`,
  `Limits.WorldUpdate.not_antitone_worldUpd`): knowledge assumes no law of a validity.
- Storage is predicative: owning ghost state of rank `r` does not fit at `r` (`not_fits_ownIn`,
  `not_fits_savedProp`), nor the handle of an invariant at the rank of its label (`not_fits_invAt`),
  whose floor there is `False` (`Limits.FloorHandle.floor_invAt`).
- A rank stores only what the interpretation reads its labels as (`Storable`): a family with no
  label has a stratified interpretation and stores nothing, not even `True`
  (`Foundations.Storage.not_storable_emptyInterp`); what fits is stored where the family has native
  labels and the interpretation reads them (`storable_of_fits`). A saved proposition about the
  cell that holds it does not fit at its rank, so only a label that is not native holds it, one
  that the interpretation reads as that proposition (`Foundations.Storage.exists_savedProp_self`,
  `Foundations.Storage.not_fits_selfInterp`).
- Consistency alone does not choose a knowledge (`Lattice.exists_consistent_no_upper_bound`), and
  a validity may have no fixed point, where what is known exists
  (`Foundations.TwoClaims.no_solution`).
- On the flat world a decoder is fixed before a client chooses what it stores: one decoder reads
  every proposition that does not depend on the cells (`Limits.FlatDecoder.alloc_of_base`), and
  none reads every proposition of its own world (`Limits.FlatDecoder.ne_diagonal`).
- A claim of a library is used at what is known, not at every generated knowledge: the knowledge
  where every claim is `True` is generated (`Formula.Theory.generated_true`), so at a generated
  knowledge a stored update of `False` is not eliminated
  (`Formula.UpdateLimit.not_storedUpdate_elim_generated`), and a claim need not be known.
- For a call claim at the full mask, the plain weakest precondition at what is known gives the
  known claim exactly when the claim holds from nothing
  (`Formula.PlainNotKnownTask.plain_entails_iff`):
  not for a load that is stuck on the empty heap (`Formula.PlainNotKnown.not_known_of_plain`), nor
  for the task `(λ _, !#l) #()`, whose β-redex takes a step on every heap
  (`Formula.PlainNotKnownTask.not_known_of_plain`), and no knowledge equals its own plain weakest
  preconditions or its own validity (`Formula.PlainNotKnownTask.ne_plain`,
  `Formula.PlainNotKnownTask.ne_valid`). There is no import within one rank
  (`Formula.NoSameRankImport.not_fupdLe_top`), and no rewriting under a handle
  (`Formula.NoRewriteUnderHandle.equal_reading_distinct_tags`).
- The mask map above (`MaskMap.above`) reads every mask code with all the names of the upper
  ranks, so a claim of codes cannot run above with an upper invariant open
  (`Formula.ExactMasks.not_mask_subset_diff`). A theory chooses its mask map: one whose codes are
  sets of names, each read at a rank as its part below it, reads every mask exactly and serves the
  import all the same (`Formula.ExactMasks.project_mask`, `Formula.ExactMasks.project_import`).
- The known claims of a lower library cannot be imported into a cycle: their validity may begin
  with a call of their ambient specification, which inside the cycle is a run of the licence
  above. For a cycle the lower library exports the guarded weakest precondition of its program,
  parametric in the tokens (`Knowledge.Reentrant.count_spec`). The hypothesis of
  `Claims.known_le_known` on `J`, an inclusion at every generated knowledge above, is stronger
  than closing `J` there: the order on call specifications tests every result of a continuation,
  reachable or not (`Knowledge.LinkingLimit.not_licence_le`), so a lower library whose
  postcondition depends on the knowledge needs an adapter.
- `CallSpec.pwp_link` asks the calls of `J` to keep the frame: a `J` that runs a continuation at a
  mask without the hidden names does not (`CallSpec.Frames`).
- Registration is uniform in the registry, the domain and the decoder, so the proof of a
  registered callback has no rule to open an invariant that it names. It may run a task admitted
  directly that opens one, proved as a known claim (`Modules.QueueLink.scheduleExchange`). The
  mailbox, on ranks alone, has no registration (`Modules.MailboxLimit.no_registration`).
- The contracts of the queue are safety contracts: they say that what runs is safe and, if the
  main thread returns, what it returns; a backend that discards every task satisfies them.
- The call claims are of partial correctness only.

Not done:

- No example uses `Claims.Generated.negative`, `Claims.replaces_known_plain`,
  `Claims.replaces_plain_known`, `Formula.Theory.negative`, `Formula.Theory.Generated.negative`,
  `Theory.known_inject_cofix_map`, `Theory.known_inject_cofix`, `Claims.tknown_cofix`,
  `invAt_alloc_dep`, `CallSpec.pwp_close_family`, `fupd_pure_keep` or the open allocation of an
  invariant (`inv_alloc_open`, `invAt_alloc_open`).
- Nothing finds `Moves` by instance search.
- Total correctness against a call specification: the total weakest precondition has none, and
  `docs/total-correctness-calls.md` gives a design whose statements are proved.

## How to check

From `no-step-index/`: `lake build` builds the package (its dependencies are read from
`../.lake/packages`), and `scripts/check-all.sh` runs eight steps, each of which can fail:

1. the build, with no warning and no `sorry`, so with no finding of the linters that
   `lakefile.toml` switches on;
2. the layering (`scripts/check-layers.py`): the model and the libraries of `Lib/` reach no
   program logic, the model and the program logic no library of `Lib/`, the program logic no
   object language, each directory imports exactly its row of the table, `Model/Knowledge/`
   assumes no monotonicity outside its monotone case and the comparison of a monotone map with
   the envelope (`le_env_of_monotone`), the two foundations stay apart, the root files import
   every module, and every file is a module of the form of "Conventions", with its module
   docstring and no line over 100 characters;
3. the citations (`scripts/check-citations.py`): every declaration and path cited in a comment of
   the package, in this file and in the three documents above exists;
4. the review guide lists every file once, after the files it imports, with its length
   (`scripts/check-guide.py`);
5. Batteries' linters report exactly the findings listed in `scripts/LintAll.lean`;
6. no axiom is declared, nothing uses `sorry`, and no declaration of the package depends on an
   axiom other than `propext`, `Classical.choice`, `Quot.sound` (`scripts/Axioms.lean`), whose
   main theorems are those of this file;
7. the naming lint reports exactly the findings of `scripts/naming-allow.txt`, each with its
   reason, and no declaration name contains a part of `scripts/naming-dropped.txt`
   (`scripts/naming-lint.sh`).
8. the proofs of the design of total correctness against a call specification
   (`docs/total-correctness-calls.md`), in `../docs/total-correctness-calls/TotalCalls.lean`, a
   file outside the library, elaborate against the built package with no error and no warning,
   and depend on no axiom other than those three.

## Conventions

- Paths in comments and documents are relative to `NoStepIndex/`.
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

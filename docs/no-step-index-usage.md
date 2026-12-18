# Using the logic

How to use the logic of `no-step-index/` (library `NoStepIndex`): where to start by what a proof
needs, the definitions and rules that a user meets, each with its shortest example, what a user
needs to know of ranks, and the rules that link parts verified apart. It is for a reader who
writes proofs with the package or adapts it, after its README and the design,
`docs/two-foundations.md`, whose §7 is the glossary of the words used here.

Paths are relative to `no-step-index/NoStepIndex/`. Names drop `NoStepIndex.`, and those of the
formula layer may drop `Formula.`; a declaration of an example is named with its directory and file
(`Formula.Factorial.call_fact`).

## What a user meets

What a user meets, each with its shortest example. Program proofs are written in `iProp B GF`,
the tower's propositions at the ordinals, over a base `B` and a ghost state `GF`. A body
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
| An assertion about an ordinary program | `iProp B GF` and the weakest precondition (items 7 to 12) |
| First-order ghost state: a token, a ghost variable, a ghost map, a monotone counter | Iris-Lean's libraries in the base (`Lib/Token.lean`, `Lib/GhostVar.lean`, `Lib/GhostMap.lean`, `Lib/MonoNat.lean`; `Examples/Model/Ghost/Libraries.lean`, item 6) |
| Storing a proposition that fits at the rank that stores it | native storage (`invP`, `savedProp_alloc_native`), or `Code.native` in a code |
| A stored contract that mentions claims of its own rank, or needs a formula | a code (`Code` and its constructors) and its handle (`Code.handle`, `Code.inv`); the queue (item 15) |
| A callback stored in a cell, proved and run | a call claim of codes (`Code.callClaim`) in the code of the cell (`Code.call`), known from a program proof (`Theory.known_of_plain`, `Theory.known_intro_pure_step`, `Theory.known_cofix_pure_step`), the cell allocated with its own handle (`Code.handle_alloc_self`), the claim run (`Theory.known_wp`) and adequacy (`pwp_adequacy_heap`): `Examples/ProgramLogic/Formula/Factorial.lean`, the shortest complete client (items 1 and 3) |
| A finite list or tree of contracts | a code by structural recursion (`Formula.CellList.cells`) |
| Another connective, or another operation that the language lacks | a fragment and its algebra, with the proof that its meaning fits (`Formula.Link.conjunctionAlgebra`), installed in the signature, codes by `Code.node`, the rules of `Moves` that the proof uses (item 2) |
| Another kind of claim, which knowledge answers | a library of claims: a fragment of asks, its local claims and codes by `Code.ofClaim`, a validity with the proof that it preserves fitting, an installation class and the rules of the library (`Formula.TruthLibrary.Truth`, item 2) |
| A masked update stored for later | a stored update (`Code.storedUpdate`), known from the update at every generated knowledge (`Theory.storedUpdate_intro`) and run at what is known (`Theory.storedUpdate_elim`; `Formula.UpdateWorld.allocCell_run`) |
| A callback that reuses its own invariant | a claim, proved at every generated knowledge (`Claims.known_cofix_pure_step`; on codes, `Theory.known_cofix_pure_step`) |
| A stored program that terminates | a total claim with a measure, run as a total weakest precondition (`Claims.tknown_total`; `Knowledge.KnotFactorial.main_total`); on codes, a total call claim (`Code.totalCallClaim`), introduced with its measure (`Theory.known_of_twp`) and run (`Theory.known_twp`) |
| A stored program that calls an operation implemented later | claims against an ambient call specification, closed by `CallSpec.pwp_close` (item 14) |
| A callback for a library that asks less than its provider proved | `Claims.known_consequence`; on codes, `Theory.known_consequence` (item 14) |
| A lower library that runs the programs of the library above it | `Claims.known_le_known`; on codes, `Theory.known_of_knownRuns` (linking) |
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
   library of claims (`Examples/Model/Formula/TruthLibrary.lean`, `Formula.TruthLibrary.Truth`)
   beside the stored updates. A library of claims is a fragment of asks, the local claim of a
   family of codes and its code by `Code.ofClaim` (`Formula.TruthLibrary.truthClaim`,
   `Formula.TruthLibrary.truthCode`), a validity with the proof that it preserves fitting
   (`Validity.PreservesFits`), an installation class, a `Prop` class over the membership of its
   fragment (`[FragmentIn F A]`) whose one field installs the validity, and its rules, proved once
   from the local rules of an installed validity (`Theory.known_inject_intro`,
   `Theory.known_inject_cofix_map`, `Theory.known_inject_elim`) at every theory where it is
   installed. A fragment installed at two slots of a signature gives formulas with equal readings
   and different codes, and a handle observes the code, so its membership (`FragmentIn`) may be
   given explicitly, and libraries that share a handle use the same one.
3. **A world in a few lines.** A level from the algebras of its nodes (`Level.ground`,
   `Formula.World.level` in `Examples/ProgramLogic/Formula/World.lean`) reads the formulas of the
   ranks it does not otherwise read by `defaultRest`: a native leaf as its lift, an ask and a node
   as `False`; a level made by hand gives `Level.rest_native`, so every level reads the native
   leaves of every rank as their lift (`Level.interp_native`,
   `Examples/ProgramLogic/Formula/NativeLeaves.lean`). The masks of the claims are sets of names. A
   theory is the slot type of the asks, the table of their fragments and that of their validities,
   the slots `⟨slot, rfl⟩`, the installations `⟨⟨rfl⟩⟩` and the instance that it preserves fitting,
   by cases on the slot: 19 lines of code for the calls and the stored updates, 26 with the level
   (`Formula.MixedWorld.theory`); the theory of one fragment alone is `Theory.single`, and
   `callsTheory` for the calls alone. Signatures that are sums of signatures of one fragment
   (`S₁ ⊕ₛ S₂`) need none of these lines: instance search finds the slots, the installed algebras
   and validities and the fitting of the theory (`Examples/Model/Formula/Sums.lean`); the calls,
   whose installation names `J`, take one line, `instance : Calls T J := ⟨inferInstance⟩`, and
   the total calls another, `instance : TotalCalls T Exp := ⟨inferInstance⟩`. A theory
   has the weakest preconditions and the masked update of its level at a knowledge,
   `T.gwpAt G J X Y E e Φ`, `T.twpAt G E e Φ`, `T.fupdAt G E₁ E₂ P`. The calls are installed
   against an ambient call specification `J`, and the installation determines `J`: a theory has
   the weakest precondition and the plain weakest precondition at a knowledge and at what is known,
   `T.wpAt G E e Φ`, `T.wp E e Φ`, `T.plainAt G a`, `T.plain a` (`Theory.wp`). A statement over an
   abstract theory names the expressions of its installation, `[Calls (Expr := Exp) T ∅]`
   (`Formula.Client.exchange_known`). The examples pass
   `∅`, and `World.lean` keeps short names at `∅` (`Formula.World.known`, `Formula.World.wp`,
   `Formula.World.plain`); `Examples/ProgramLogic/Formula/Ambient.lean` takes another and closes it
   at the end by `CallSpec.pwp_close`. `Theory.above` makes the level of a higher rank above what a
   theory knows (`Formula.ImportReader.level1`), and `Level.above` above any knowledge that fits.
   HeapLang's program parameters fit at the least rank (`heapLangProgramRank`), and instance search
   finds `RankLe Rank.zero (Rank.succ 0)`, the side condition of a level of rank `0`. A world over
   HeapLang's base with invariants declares no algebra: the type of every carrier mentions the
   algebras of its base and of its ghost state, so the library gives them once, as instances at a
   high priority beside their types (`HeapBase.instUCMRA`, `Cells.instUCMRA`). A world whose base or
   ghost state is a type of its own gives its algebra in the same way, once, beside the type, or
   instance search builds it from its parts at each mention.
4. **Replacement by composition.** One rule of `Moves` per connective
   (`Model/Knowledge/Polarity.lean`). The meaning of a code is made of connectives, so the rules
   apply to it as they are. A predicate that moves goes from a knowledge to the same with the
   claims of one fragment replaced, given bridges at its local claims (`Moves.to_replaceLocal`);
   for the calls, `Theory.withdraw` and `Theory.deposit` replace each call claim by its plain
   weakest precondition at what is known (`Theory.plainKnown`).
   `Formula.Decorator.moves_contract` (`Examples/ProgramLogic/Formula/Decorator.lean`).
5. **Rank inference.** `HasRank`, with `RankEq`, `RankLe`, `ProgramRank`, finds the
   rank of what `invP` or `savedProp_alloc_native` stores, and that the heap fits. A maximum of two
   ranks is the greater where `RankLe` orders them, and the successor of a maximum for two
   successors (`RankEq.max_eq_left`, `RankEq.max_eq_right`, `RankEq.max_succ_succ`), at successors
   written `Rank.succ`: one written with the ordinals' own successor (`succ ω` after
   `open Ordinals.Ordinal`) is not matched, and such a maximum stays as it is. A finite rank, a
   numeral or `Rank.succ` of one, is compared as the natural number it is, and computed as a
   numeral (`RankLe.of_ordNat`, `RankEq.of_ordNat`, `Model/Inv/Ordinals.lean`). For a masked update
   or a weakest precondition under the bound `.rank b` it asks that the decoder fit below `b`
   (`DecBelow`), which instance search finds for a stratified interpretation, at a level for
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
   `ownBase`, `ownBaseIn`, `ownIn` are its cases; ownership under a ghost name is `ownNamed`, with
   `ownNamed_alloc` and `ownNamed_mono`, and `own`, `ownBaseNamed` are its cases. A library is
   stated once for every world that holds it: Iris-Lean's tokens, ghost variables, ghost maps and
   monotone natural numbers are in the base under a component (`Lib/Token.lean`, `token`), with
   Iris-Lean's notation, and an invariant of any rank stores them. Instance search picks a
   component by its type, so two components of one type need named projections.
   `Examples/Model/Ghost/Worlds.lean`, `Examples/Model/Ghost/BaseNames.lean`.
7. **Invariants at a label, as in Iris.** `invAt` is the invariant at a label of a rank, allocated
   from its body (`invAt_alloc`), from a body that may use its own handle (`invAt_alloc_self`), or
   open, with the handle at once at the mask without its namespace and the body only when it is
   closed (`invAt_alloc_open`), and opened to its body, with no later (`invAt_acc`), at every
   family of labels and every interpretation, under every bound that contains its rank
   (`[RankIn r β]`) and from every mask that contains its namespace (`N ⊆ E`), as the section on
   ranks below says. `invP N P` is `invAt` at the native label of `P`, for a family
   with native labels, with its rules under an interpretation that reads them; a family of one's own
   uses `invAt` itself (`Knowledge.StoredTask.cellInv`), and so does a label `a` of `U'` in
   `WithNative U'`, as `invAt N r (.inr a)`. `imod invP_acc … with ⟨HP, Hclose⟩` opens an invariant,
   and the masked update is in the proof mode (`Model/Inv/FUpd.lean`).
   `Examples/Model/Inv/Tower.lean`. At a label that depends on the name it is allocated at
   (`invAt_alloc_dep`) the body may store an update at the mask without that name
   (`Basics.HeapLangBasic.stored_update_run`). Pure facts under masked updates combine by cases on
   whether they hold, with no property of the model (`fupd_pure_forall`, `fupd_pure_keep`,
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
   postcondition, a smaller mask (`Basics.HigherOrder.twiceSpec`). Stored at a rank, it
   quantifies over intermediate postconditions that fit there, and so preserves fitting
   (`Basics.HigherOrder.twiceSpec_preservesFits`). A specification may also
   hand a weakest precondition to the component that implements it, as a task to a queue: under
   the bound `.rank b`, at a decoder that fits below `b`, against a specification that preserves
   fitting at `b`, the weakest precondition fits at `b` (`fits_pwp`), so the implementation can
   store it in an invariant that it opens.
9. **The rules of the weakest precondition.** `elimModal_fupd_gwp` lets `imod` take a masked
   update at the mask of the goal. Around an atomic step the masks may change:
   `elimModal_fupd_gwp_atomic` takes a mask-changing update, and the goal becomes the weakest
   precondition of the atomic expression at
   the inner mask, against the empty call specification at the empty hypothesis (`gwp_atomic`),
   since a configuration of a hypothesis at the inner mask is not one at the outer mask.
   `gwp_cofix`, `gwp_cofix_map`, `pwp_pcoind` prove a loop or a server in one step:
   coinduction plays the part of Löb induction. `Modules.Mailbox.poll`
   (`Examples/ProgramLogic/Modules/Mailbox.lean`). The continuation of an expression that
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
    `exists_heap_init`: a closed theorem is one line and names no model. It takes the weakest
    precondition at the full mask `NSet.univ`, the mask at which forked threads run, under every
    bound, as the section on ranks below says, and runs the program from every initial state.
    The base is the heap and any first-order ghost state (`HeapBase`). Safety is adequacy for a
    pure postcondition (`Adequate`): no thread of a reachable pool is stuck, so progress is stated thread by thread,
    and a value that the main thread returns satisfies the postcondition.
    `Formula.Factorial.factorial_safe` (`Examples/ProgramLogic/Formula/Factorial.lean`). The
    theorems they instantiate take the decoder after a basic update, so that it may read the ghost
    names allocated at the start (`fupd_soundness_of_holds`, `pwp_adequacy`, `twp_total`;
    `Examples/Model/Ghost/Worlds.lean`).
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
15. **Patterns for libraries.** Contracts as structures of `Prop` (`Modules.Registration`), the
    accessor of a lock (`QueueLibrary.Lock.Access`). The queue shows the layers: the lock is
    proved at any label that the decoder reads as its body (`QueueLibrary.Lock.Access.of_invAt`,
    `QueueLibrary.Lock.lockInvAt_alloc`), the task queue at any decoder and task predicate whose
    decoder reads a label as the lock over its content (`QueueLibrary.TaskQueue.Layout`), and the
    queue at every theory with the calls installed takes for that label the formula of a code with
    the ask of a call claim for each task (`Modules.Queue.bodyCode`, `Modules.Queue.layout`, by
    `Level.interp_self` and `Code.read`); a task at a knowledge is a claim of it
    (`Modules.Queue.isTask`), and its contracts name no label.
    `Modules.QueueLink.jobs`, a link. Two callbacks that put each other into the queue become
    tasks together (`Modules.RegistrationPair.register_pair`). One proof serves several worlds:
    `Examples/ProgramLogic/Formula/Client.lean` proves on codes at abstract signatures, at every
    theory with the calls installed, linked by instantiation
    (`Formula.Link.exchange_safe`; at the world of two libraries,
    `Examples/ProgramLogic/Formula/MixedLink.lean`).

## Ranks, masks and bounds

What a user needs to know of ranks, at the invariants of the tower (`Model/Inv/`).

**Masks and namespaces are sets of names.** A mask `E` and a namespace `N` are sets of names,
`NSet Name`, and the full mask is `NSet.univ`, written `⊤`. An Iris-Lean namespace `N` is the set
`↑N` (`Model/Inv/Namespaces.lean`): `↑(N .@ x)` is included in `↑N`, two namespaces below `N` at
distinct components are disjoint, and the tactic `solve_ndisj` closes the side conditions on masks
and namespaces. An invariant has a rank and a name in its namespace, and opening it takes the
enabled token of its name, whatever its rank. So two invariants open at once have disjoint
namespaces, as in Iris, whatever their ranks; opening one from the mask `E` asks `N ⊆ E` and leaves
the mask `E \ N`.

**A statement is under a bound.** A bound `β : Bound Ordinal.{0}` is a rank `.rank b` or the top
`⊤`. The masked update and the weakest preconditions are under a bound, at a decoder `d`, and the
goals of a proof are

```lean
fupd β d E₁ E₂ P
pwp β d J ⊥ E e Φ
```

A proof is stated under a variable bound `β`, which its side conditions name, and a closed proof
is under the top, where every side condition holds and no rank is written. A proof that opens no
invariant, such as a client proved against the specification of a library
(`Basics.HiddenLibrary.client_spec`), keeps the bound and the decoder as variables and says
nothing about them. HeapLang's adequacy is under every bound, from every initial state `σ`:

```lean
theorem pwp_adequacy_heap {φ : Val → Prop}
    {d : Label Ordinal.{0} (HeapBase M) GF U → iProp (HeapBase M) GF}
    (h : ⊢ pwp β d ∅ ⊥ NSet.univ e fun v => iprop(⌜φ v⌝)) : Adequate e σ φ
```

A closed proof under the top, or a closed program of a theory of the formula layer under the bound
of its level, is passed as it is. A proof under every bound names the bound it is applied at:
`Basics.HiddenLibrary.main_safe` is `pwp_adequacy_heap (β := ⊤) main_closed`.

**An assertion has a rank, and an invariant one above it.** Instance search finds the rank of an
assertion (`HasRank`, item 5). `invP N P` is the invariant whose body is `P`, at the rank `r`
found for `P`, and its own rank is the successor of `r`. It is allocated and opened under every
bound that contains `r`, `[RankIn r β]`, which instance search finds: under the top always
(`RankIn.top`), under `.rank b` when `Rank.succ r ≤ b` (`RankIn.rank`). The freshness `hN` of a
namespace is found by instance search (`InfiniteNames.predInfinite`).

```lean
theorem invP_alloc [HasRank P r] [RankIn r β] (hN : PredInfinite (· ∈ N)) :
    P ⊢ fupd β (dec D) E E (invP N P)

theorem invP_acc [HasRank P r] [RankIn r β] (hNE : N ⊆ E) :
    invP N P ⊢ fupd β (dec D) E (E \ N)
      iprop(P ∗ (P -∗ fupd β (dec D) (E \ N) E emp))
```

**What is stored names a rank.** A body stored in an invariant fits at a rank. A masked update or
a weakest precondition under `.rank b`, at a decoder that fits below `b` (`DecBelow`, item 5),
fits at every mask at every rank `m` from `b` up, above zero, at which its parts fit
(`fits_fupd_of_le`, `fits_fupd`, `fits_pwp`), and instance search finds its rank
(`HasRank.fupd`, `HasRank.pwp`):

```lean
theorem fits_pwp [DecBelow d b] (hbm : b ≤ m) (hm : Rank.zero < m)
    (hP : ProgramRank B GF State Val m) (hJ : J.PreservesFits m) (hΦ : PostFits m (E, e, Φ)) :
    Fits m (pwp (.rank b) d J ⊥ E e Φ)
```

Under the top it fits at no rank:

```lean
theorem not_fits_fupd_top (b : I) : ¬Fits b (fupd ⊤ d E₁ E₂ iprop(⌜False⌝))
```

So a stored update or weakest precondition is stated under a rank, and used under every larger
bound:

```lean
theorem fupd_mono_bound [h : BoundLe β β'] : fupd β d E₁ E₂ P ⊢ fupd β' d E₁ E₂ P

theorem gwp_mono_bound [BoundLe β β'] : gwp β d J r g E e Φ ⊢ gwp β' d J r g E e Φ

theorem pwp_mono_bound [BoundLe β β'] (hJ : J ≤ J') (hE : E ⊆ E') :
    pwp β d J ⊥ E e Φ ⊢ pwp β' d J' g E' e Φ

theorem twp_mono_bound [BoundLe β β'] : twp β d E e Φ ⊢ twp β' d E e Φ
```

`BoundLe β β'`, the bound `β'` is at least `β`, is found by instance search: at two ranks
(`BoundLe.rank`), under the top (`BoundLe.top`), and under a bound that contains a rank: from
`[RankIn b β]`, `BoundLe (.rank b) β` (`BoundLe.of_rankIn`), and from `[RankIn r β]`,
`BoundLe (.rank (Rank.succ r)) β` (`BoundLe.succ_of_rankIn`), so what an invariant of rank `r`
stores, stated under `.rank (Rank.succ r)`, is used under every bound under which the invariant is
opened. The successor is matched as it is written, as in rank inference (item 5):
`BoundLe (.rank 4) β` is not found from `[RankIn 3 β]`. `imod` takes a masked update under a
smaller bound in a masked update under a larger one (`elimModal_fupd_bound`).

**A worked example** (`Examples/ProgramLogic/Basics/Nested.lean`). A weakest precondition under
`.rank 3`, stored in a one-shot invariant guarded by an exclusive token, is run under every bound
that contains the rank `3` of its body. The rank of the body is found:

```lean
example (e : Expr) (Φ : Val → iProp B GF) [∀ v, HasRank (Φ v) 1] (γ : GName) :
    HasRank (iprop(pwp (.rank 3) (dec D) ∅ ⊥ NSet.univ e Φ ∨ tok γ ())) 3 :=
  inferInstance
```

The invariant is opened under `β` by `invP_acc`, whose one side condition is `N ⊆ NSet.univ`, and
the weakest precondition taken out is moved from `.rank 3` to `β` by `gwp_mono_bound`; both find
their instances from `[RankIn 3 β]`:

```lean
theorem nested {β : Bound Ordinal.{0}} [RankIn 3 β] (e : Expr) (Φ : Val → iProp B GF)
    [∀ v, HasRank (Φ v) 1] (N : NSet Name) (γ : GName) :
    invP N (iprop(pwp (.rank 3) (dec D) ∅ ⊥ NSet.univ e Φ ∨ tok γ ())) ∗ tok γ () ⊢
      pwp β (dec D) ∅ ⊥ NSet.univ e Φ := by
  iintro ⟨#Hinv, Htok⟩
  iapply fupd_gwp
  imod invP_acc (NSet.subset_univ N) $$ Hinv with ⟨Hbody, Hclose⟩
  icases Hbody with (Hwp | Htok')
  · imod Hclose $$ [Htok]
    · iright
      iexact Htok
    imodintro
    iapply gwp_mono_bound $$ Hwp
  · iexfalso
    iapply tok_exclusive
    iframe Htok Htok'
```

It is used under `.rank 6` and under the top as it is, `nested e Φ N γ`. The rank found for a
weakest precondition under `.rank b` is at least `b`, so the bound `.rank b` does not contain the
rank of an invariant that stores one: `example : ¬RankIn (6 : Ordinal.{0}) (.rank 6)`.

Instance search does not derive `RankIn r β` from `RankIn s β` at `r ≤ s`. A proof under a
variable bound asks `RankIn` at each rank whose invariants it allocates or opens, or gives a local
instance by `RankIn.of_le`. A bound that contains `ω` contains every finite rank, which instance
search finds (`RankIn.of_omega`; `Basics.OrdinalHeap.counter_spec`).

## Linking

Parts verified apart are put together by one rule each.

| Rule | When | Example |
|---|---|---|
| `CallSpec.pwp_close` | a library implemented after its clients were verified against its specification: each call takes one step against what remains | `Knowledge.Ambient.client_closed` |
| `Claims.known_le_known` | a lower library whose ambient calls are runs of the known claims of the family above it | `Knowledge.Linking.upper_twice` |
| `CallSpec.pwp_close_union` | two parts that call each other, as operations: each call of the first takes one step against `J`, each call of the second one step against the first and `J` | `Knowledge.Mutual.ten_safe` |
| `CallSpec.pwp_close_family` | a family of parts that call each other, each member from its token | |
| `Claims.valid_of_fupdLe` | a program proved under a bound and decoder that those of the knowledge extend, which runs the licence after a step of its own | `Knowledge.Mutual.even_valid`, `Knowledge.Reentrant.count_valid` |
| `Claims.known_cofix_map` | parts that call each other as claims of one family: each proves its own claims at every generated knowledge that contains them all | `Knowledge.Mutual.nine_safe`, `Knowledge.Reentrant.four_safe` |
| `CallSpec.pwp_link` | a library whose persistent handles and invariants the client does not see: each call, with the handles, at a mask that contains the namespaces of the invariants, takes one step; the client is under the same bound, and its mask is enlarged by those names | `Basics.HiddenLibrary.main_closed` |
| `Level.Above.import_plain` | a level of a lower rank used by a level above | `Formula.ImportReader.readerCellInv_alloc`, `Formula.Ambient.call_above` |
| `Level.Above.import_known` | the known claims of a lower level whose ambient calls the theory above serves, as calls or as runs of claims known above | `Formula.Ambient.twice_known_above` |
| `Theory.known_of_knownRuns` | on codes, a program whose calls are runs of the claims known in the same theory, such as those of a library below specified by triples over them (`Theory.triples_le_knownRuns`) | |

Each part of a cycle exports the weakest precondition of its program against a call
specification that contains the calls of the other part, from any tokens, after a step of its own
(`Knowledge.Mutual.even_spec`,
`Knowledge.Reentrant.count_spec`). `known_le_known` and `Claims.known_of_fupdLe` are instances
of `valid_of_fupdLe`, and on codes `Theory.known_of_knownRuns`, `Theory.known_of_fupdLe` and
`Level.Above.import_known` of `Theory.Generated.valid_of_fupdLe`, whose first step is the guard:
without it a library and its callback prove anything (`Knowledge.UnguardedImport.not_unguarded`).
`pwp_link` asks that the calls of `J` keep the handles at every mask that contains the hidden
names (`CallSpec.Frames`), as every specification does that does not use the weakest
preconditions it is given (`CallSpec.Frames.of_const`).

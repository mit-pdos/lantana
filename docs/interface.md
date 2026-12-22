# The interface a library is written against

A library, a client or a closed example of HeapLang is stated at a *signature* `S : Sig` and
written with its words: the propositions `S.iProp`, the codes `S.Code`, the knowledges `S.Know`,
the judgment `LWP e @ i ; E {{ Φ }}`, the triple `l{{ P }} e @ i l{{ x, RET w; Q }}`, the claims
`known(…)` and the temporal formulas. This document is the home of the signature and how a closed
one is built (§1), the words and their notation (§2), codes and invariants (§3), the predicates
of obligations that a specification states (§4), triples (§5), claims (§6), temporal formulas
and guarantees (§7), the tactics (§8), adequacy at a closed signature (§9) and the modules a
development imports (§10). The running example is the flag, `Lantana/HeapLang/Lib/Flag.lean`,
with its client `Lantana/HeapLang/Examples/FlagFork.lean` and its tests
`LantanaTest/HeapLang/Lib/Flag.lean`.

The model behind the predicates of obligations is in [`docs/model.md`](model.md), the judgment
and its rules in [`docs/program-logic.md`](program-logic.md), traces and guarantees in
`docs/temporal.md` and `docs/adequacy.md`. The signature follows the package's
(`docs/no-step-index-usage.md`, §3 to §7, explains codes, invariants, triples and claims for the
package's HeapLang); Lantana's judgment has a thread, and every step of a thread pays fuel for
its obligations.

## 1. The signature

`Sig`, in full `Lantana.HeapLang.Sig` (`Lantana/HeapLang/Sig/Basic.lean`), is what a user of
HeapLang chooses once. Its fields are the user's part; the core is added to each:

| Field | What | The core adds |
|---|---|---|
| `Idx`, with `[FairChoices Idx]` | the fair choices of the program (`docs/fairness.md`) | |
| `ExtRes` | first-order resources, an algebra in `Type 2` | `HeapLang.Core Idx`: the heap, the thread map, the cells of the model at `Idx`, the cells of the trace layer |
| `ExtGF` | a ghost constructor | invariants and saved propositions (`Standard.StdGF`) |
| `extNodes` | nodes of the syntax of codes | the handles of invariants and the connectives (`Standard.stdNodes`) |
| `extAsks` | asks, kinds of claim | HeapLang's live calls and the stored updates (`Standard.stdAsks`) |
| `rank` | the rank of the formulas, at least `ω` | |
| `extAlgebras`, `extValidities` | the algebras of the nodes, the validities of the asks | the standard ones |

The whole is `S.Base`, `S.GF`, `S.nodes`, `S.asks`, the level `S.level` of the formula layer at
the rank of `S`, and its theory `S.theory`. They are plain definitions, general in the language,
in the namespace `Lantana.Standard` (`Standard.BaseOf`, `Standard.nodesOf`, `Standard.asksOf`,
`Standard.GFOf`, `Standard.levelOf`, `Standard.theoryOf`,
`Lantana/ProgramLogic/Formula/Standard.lean`), and ToyMach's signature `ToyMach.Sig`
(`Lantana/ToyMach/Sig.lean`) is built from the same definitions at its own core. The fair choices
are a field because the base holds the cells of the model at their index: the signature fixes
it, and a library at a variable `{S : Sig}` is general in it.

Universes. The base is in `Type 2`, the ghost state in `Type 3`, and the ranks are
`Ordinal.{2}`: `iProp B GF` (`Lantana/IProp.lean`) is the package's propositions at universes
shifted by two. The base holds fuel, an ordinal of `Ordinal.{1}` one universe above the layers
(`docs/model.md`, §1), so the algebras of fuel are in `Type 2`. Lean's universes are not
cumulative, so a resource of a smaller universe is given at its own: `heapSig` takes resources in
`Type` as `heapSig (ExtRes := R)`, in `Type 1` (over layers or measures) as
`heapSig (ExtRes₁ := R)` and in `Type 2` (over fuel) as `heapSig (ExtRes₂ := R)`, and gathers
them with no lift (`Standard.ResOf`).

The standard signature `heapSig` (`Lantana/HeapLang/Sig/Standard.lean`) takes each field as an
argument with a default (no fair choice, no resource, no ghost constructor, no node, no ask, the
rank `ω`) and finds the algebras of the nodes and the validities of the asks by instance search.
A user names what they add. A library asks for what it uses by membership, as Iris asks `inG`
(`Lantana/HeapLang/Lib/TicketLock2/Specs.lean`):

```lean
variable {S : Sig} [GhostMapIn Int OblId IntMap S.Base] [GhostMapIn Int Bool IntMap S.Base]
  [Component (GenMap LockLevelR) S.Base]
```

and the closed example of its client names a signature that has them
(`Lantana/HeapLang/Examples/TicketLock2Client.lean`):

```lean
abbrev clientSig : Sig :=
  heapSig (ExtRes := GenMap (GhostMapR Int OblId IntMap) × GenMap (GhostMapR Int Bool IntMap))
    (ExtRes₁ := GenMap LockLevelR)
```

A client that needs no resource of its own is closed at `heapSig` (`FlagFork.main_adequacy`), and
one with a fair choice at `heapSig (Idx := Unit)` with the choice as a local instance
(`Coin.coinSig`).

Every statement is at a variable signature, the clients' too, and a closed statement is an
instance of it: `Sig.plwp_adequacy_temporal_main (S := clientSig) main_pre`. A proof is not
written at a closed signature: an instance that a library states at `{S : Sig}` (`HasCode`,
`Persistent`, a guarantee) is keyed on the projections of `S`, which a signature written out
reduces past, and instance search does not find it there.

## 2. The words and their notation

The words of `S` (`Lantana/HeapLang/Sig/Basic.lean`, `Lantana/HeapLang/Sig/Temporal.lean`) are
reducible abbreviations of the level's and the theory's, so every rule stated at a level applies
to them as it stands:

| Word | What |
|---|---|
| `S.iProp` | the propositions, `iProp S.Base S.GF`: an affine separation logic with a basic update, Iris-Lean's proof mode, no later |
| `S.Code` | the codes: a syntax of propositions that invariants and claims store (§3) |
| `S.Claim`, `S.Know` | the claims, and the knowledges: a proposition at each claim (§6) |
| `S.known` | what is known, the one knowledge of the theory |
| `S.Generated G` | `G` is generated by the theory: what is known, or a knowledge at which an introduction rule asks validity |
| `S.bound` | `.rank (Rank.succ S.rank)`, the one bound of the updates and the judgments of `S`; it contains `ω` and every finite rank |
| `S.fupdAt G E₁ E₂ P`, `S.mupdAt G E₁ E₂ P` | the masked update and the model update at the knowledge `G` |
| `S.callsAt G` | the runs of the live call claims that `G` holds: the judgment at `G` is against them |
| `S.glwpAt G r g i E e Φ`, `S.lwpAt G i E e Φ`, `S.lwp i E e Φ` | the judgment of thread `i` at `G` with the hypotheses of coinduction `r g`, at none, and at what is known |
| `S.guarAt G s P T`, `S.guar s P T` | the guarantee of the level `s`: from `P`, the run satisfies `T` (§7) |

The notation (`Lantana/HeapLang/Sig/Notation.lean`) is scoped in `Lantana.HeapLang.Sig`; a user's
file opens it once, with `open scoped Lantana.HeapLang.Sig`. A form is at the signature that
unification gives it or, if none, at the one `S : Sig` of the context (`sig%`); with none or
several in the context, the form asks for its type (`⊢@{S.iProp} …`). The expression of a
judgment carries its thread: `e @ i` at the mask `⊤`, `e @ i ; E`, and `e @ G ; i ; E` at the
knowledge `G`, with the mask written.

| Written | Means |
|---|---|
| `\|={E₁,E₂}=> P`, `\|={E₁,E₂}=>[G] P` | `S.fupd E₁ E₂ P`, `S.fupdAt G E₁ E₂ P` |
| `\|={E₁,E₂}=>m P`, `\|={E₁,E₂}=>m[G] P` | `S.mupd E₁ E₂ P`, `S.mupdAt G E₁ E₂ P` |
| `LWP e @ i ; E {{ v, Q }}` | `S.lwp i E e fun v => Q` |
| `LWP e @ G ; i ; E {{ v, Q }}` | `S.lwpAt G i E e fun v => Q` |
| `LWP[r, g] e @ G ; i ; E {{ v, Q }}` | `S.glwpAt G r g i E e fun v => Q` |
| `l{{ P }} e @ i ; E l{{ x, RET w; Q }}` | the triple (§5) |
| `known(l{{ p }} e @ i ; E l{{ v, q }})`, `known(c)` | the triple claim at what is known, a claim `c` at what is known (§6) |
| `known[G](…)` | the same at `G` |
| `inv N p` | `S.inv N p` (§3) |
| `alwaysI s N p`, `untilI s N k q p p'`, `finallyI s N k q p'`, `Obl.inv N k p p'` | the temporal formulas over codes (§7) |
| `P ⊨ₜ[s] T`, `P ⊨ₜ[s][G] T` | `S.guar s P T`, `S.guarAt G s P T` |

In a code, `known(…)`, `inv N p` and the temporal forms are codes. A single mask `E` stands for
`E, E`. The mask left out is `⊤`; the knowledge left out of `LWP`, of an update and of a
guarantee is `S.known`; the hypotheses left out of `LWP` are `⊥ ⊥`. Where a word takes a code,
the form reads its argument as `code(…)`. Goals print in the notation
(`Lantana/HeapLang/Sig/Printing.lean`): a term prints as a word of `S` only if it is that word.

## 3. Codes and invariants

An invariant, a saved proposition, a claim and a temporal formula store a code, `S.Code`: a
syntax of propositions, each code meaning one proposition at each knowledge. A code is written as
the proposition it means, `code(P)` (the package's `NoStepIndex/ProofMode/CodeNotation.lean`, with
the binders over data at the universe of the base from `Lantana/ProofMode/CodeBinders.lean`), and
`[p.Means P]` (`Code.Means`) says that `p` means `P G` at each knowledge `G`; instance search
finds it from the form of `p`, and unfolds an abbreviation for it. So a content is an `abbrev`
(`Lantana/HeapLang/Lib/Flag.lean`):

```lean
abbrev flagInv (l : Loc) (k : OblId) : S.Code :=
  code(untilI 0 pointsToN k (Qp.half 1) (l ↦ hl_val(#0)) (l ↦ hl_val(#1)) ∨
    (Obl.discharged k ∗ l ↦ hl_val(#1)))
```

A leaf of a code is a code, a proposition with a rank in `S.bound` (points-to, the token of a
thread, ghost state of the base and the predicates of obligations have the rank zero), or a
proposition with a code (`HasCode S.level P`): a library's handle, a temporal formula,
`inv N p`, a claim. An invariant and a temporal formula have the rank `Rank.succ S.rank`, outside
the bound, so a handle that holds one has no native code; the library declares its code in one
line, and a client then nests the handle in its own codes:

```lean
instance isFlag_hasCode (l : Loc) (k : OblId) (ℓ : Layer) :
    HasCode S.level (isFlag (S := S) l k ℓ) := by
  unfold isFlag; infer_instance
```

A rank is written only for a proposition of ghost state whose form instance search does not see
through, as `HasRank (ticketSt …) Rank.zero` (`Lantana/HeapLang/Lib/TicketLock/Invariant.lean`).
The package's account of codes, ranks and their limits is `docs/no-step-index-usage.md`, §4 and
§5.

The invariant of a code is `S.inv N p` (`Lantana/HeapLang/Sig/Invariants.lean`), the package's
handle `p.handle ↑N`. Its rules hold at every knowledge, take `[p.Means P]`, and have no later:

```lean
theorem inv_alloc (N : Namespace) (p : S.Code) [h : p.Means P] :
    P G ⊢ S.fupdAt G E E (S.inv N p)
theorem inv_acc [h : p.Means P] (hNE : ↑N ⊆ E := by solve_ndisj) :
    S.inv N p ⊢ S.fupdAt G E (E \ ↑N) iprop(P G ∗ (P G -∗ S.fupdAt G (E \ ↑N) E emp))
```

beside `Sig.inv_alloc_open` and `Sig.inv_alloc_self`, which allocates a body that mentions its own
invariant, where Iris uses Löb induction. The invariant is indexed by the formula of its code, so
there is no `inv_iff`. Iris-Lean's `iinv` opens it at the knowledge of the goal, giving what the
code means, around an atomic expression; around one that is not atomic, `iapply Sig.fupd_glwp`
comes first. A namespace is an `abbrev` (`Flag.flagN`), so that `solve_ndisj` sees it. A saved
proposition is `Sig.savedProp`, and a stored update, the claim of a masked update, is
`Sig.storedUpdateClaim`, known by `Sig.storedUpdate_intro` and run by `Sig.storedUpdate_elim`.

## 4. Obligations and fuel

A specification states what a thread owes and pays with the predicates of the interface of
obligations (`Lantana/ProgramLogic/Obligations/Defs.lean`; the model behind them is
`docs/model.md`):

| Predicate | What |
|---|---|
| `thCarriers i D` (`Th.carriers`) | the bill `D` of thread `i`: the obligations a step of `i` pays for |
| `thKids i K`, `oblKids k K`, `Par.kids p K` | the children of a thread, of an obligation, of a parent `p : Parent` |
| `Par.bill p D` | the bill of a parent: a thread's, nothing for an obligation |
| `thActive i`, `Th.done i` | thread `i` runs; thread `i` has terminated (persistent) |
| `Obl.fuel k ℓ μ`, `Obl.fuels D n` | fuel of the measure `μ` at the layer `ℓ` for `k`; `n` units for each obligation of `D` |
| `Obl.assigned k q`, `Obl.discharged k` | a fraction of the assignment of `k`; its discharge (persistent) |
| `Wit.layer k ℓ`, `Wit.cred k a` | the witness of `k` at the layer `ℓ` (persistent); its credits |
| `Par.le p ℓ` | a new obligation of layer `ℓ` may hang below `p` |
| `Fair.counts c`, `Fair.count f e` | the counts of the grants of the fair choices |

Layers are `Layer` (`Ordinal.{0}`) and measures `Measure` (`Lantana/Algebra/Measure.lean`), data
with nothing to do with ranks. Every step of thread `i` takes its bill `D`, one unit of fuel of
each obligation of `D` and the layers of the witnesses `W` it observes, `stepPre i D W`, and gives
back the bill and the credits of the witnesses, `stepPost i D W` (`Lantana/HeapLang/State.lean`).
A specification takes fuel at the lowest layer its proof allows, `[∗set] g ∈ D, Obl.fuel g 0 μ`;
the proof turns it into the units that the step tactics take, `Obl.fuels D μ`, by
`Obl.fuels_init`. A thread that waits for another's
obligation observes its witness at each read (`lwp_load $$ Wk with HW`), and the credit pays the
next round (`Wit.layer_ind`, in `Flag.wait_spec`).

## 5. Triples

The triple `l{{ P }} e @ i ; E l{{ x, RET w; Q }}` (`Lantana/HeapLang/Sig/Triple.lean`) is the
statement

```
∀ {G : S.Know} {r g : LConf S.Base S.GF Exp Val → S.iProp} (C : List ECtxItem),
  ⊢ ∀ Φ, threadExpr i C e ∗ P -∗ (∀ x, threadExpr i C (ofVal w) ∗ Q -∗ Φ w) -∗
    S.glwpAt G r g i E e Φ
```

at every knowledge `G`, so that it applies inside a claim; at all hypotheses of coinduction
`r g`, so that it applies inside a loop; and at every evaluation context `C` of the token of the
thread, `threadExpr i C e` before and `threadExpr i C (ofVal w)` after, so that it applies at a
subexpression bound in any context. The token is absorbed: a specification does not write it.
With `e @ G ; i ; E` the statement is at the named `G`; in a proposition, a triple names its `G`
and is `□ ∀ (C : List ECtxItem) Φ, … -∗ S.lwpAt G i E e Φ`. The fuel of a specification is a
measure that its proof chooses, quantified outside (`Lantana/HeapLang/Lib/Flag.lean`):

```lean
theorem set_spec : ∃ μ : Measure, ∀ (i : ThreadId) (D : OblIds) (l : Loc) (k : OblId) (ℓ : Layer)
    (p : Parent) (K : OblIds),
    l{{ thCarriers i D ∗ ([∗set] g ∈ D, Obl.fuel g 0 μ) ∗ Par.kids p K ∗ ⌜k ∈ K⌝ ∗ oblKids k ∅ ∗
        flagTk l k ∗ isFlag l k ℓ }}
      hl(v(&set) #l) @ i
    l{{ RET hl_val(#()); thCarriers i D ∗ Par.kids p (K.erase k) ∗ Obl.discharged k }}
```

A proof starts with `lwp_start` (`Sig.triple_intro`): the knowledge is named `G`, the context
`C`, the postcondition `Φ` and the token `HT`, and the goal is the plain judgment
`P -∗ (∀ x, threadExpr i C (ofVal w) ∗ Q -∗ Φ w) -∗ LWP e @ G ; i ; E {{ Φ }}`. A triple is
applied by `lwp_apply`, which binds the call and frames the token; the token comes back first in
the postcondition (`with ⟨HT, …⟩`). A client fixes its measure from its callees'
(`Flag.set_spec` from `Flag.set_body_spec`: `refine ⟨1 + μ, …⟩`). The structural rules at the
words are `Sig.glwp_of_lwp`, `Sig.glwp_wand`, `Sig.glwp_mono`, `Sig.glwp_fupd`,
`Sig.fupd_glwp`, `Sig.glwp_mupd` and `Sig.mupd_glwp` (`Lantana/HeapLang/Sig/Rules.lean`); the
judgment's own rules and HeapLang's laws apply to the words as they are
(`docs/program-logic.md`, §2 to §4).

A specification names its knowledge when it takes or gives what a code means there, `P G` under
`[R.Means P]`, or when it runs a claim of `G`; otherwise it is at every knowledge.

## 6. Claims

A claim is a datum, which a user stores in a code; a knowledge `G` holds it as `G c`, and what is
known as `S.known c` (`Lantana/HeapLang/Sig/Claims.lean`). A stored function is a triple claim:
`S.tripleClaim C E e p q` says that thread `i`, from its token at `e` in the context `C` and the
precondition `p i`, runs `e` from the mask `E`, and that a value `v` it returns comes with the
token at `v` in `C` and the postcondition `q i v`. What a user holds of a stored function is the
claim at every context, `S.knownTriple G E e p q`, written
`known[G](l{{ p }} e @ i ; E l{{ v, q }})`, whose thread `i` is a binder; its code stands in an
invariant. A hypothesis of a known triple under quantifiers is applied as a triple, by
`lwp_apply H $$ %x₁ … %xₖ spats` (`Sig.knownTriple_lwp`). There is no call claim: a claim is a
triple, whose precondition pays the first step.

A claim is known from a pure step of its program and the judgment of the reduct at every
generated knowledge `G`, where the claims of `G` run. The step replaces Iris's later: before it
the claims of `G` do not run. The token of the step is the claim's own, and the step is paid as
every step is, from the precondition (`stepPre i D W`):

```lean
theorem known_intro_pure_step_triple [∀ i, (p i).Means (P i)] [∀ i v, (q i v).Means (Q i v)]
    {R : S.iProp} {e' : Exp}
    (hR : ∀ G [S.Generated G] (C : List ECtxItem) (i : ThreadId)
      {r g : LConf S.Base S.GF Exp Val → S.iProp},
      ⊢ ∀ Φ, R ∗ P i G -∗ (∀ v, threadExpr i C (ofVal v) ∗ Q i v G -∗ Φ v) -∗
        ∃ D W, stepPre i D W ∗ (threadExpr i C e' ∗ stepPost i D W -∗ S.glwpAt G r g i E e' Φ))
    (hstep : e -ᵖ-> e' := by exact purePrimStep_of_pureExecCtx (by first | trivial | decide)) :
    R ⊢ S.knownTriple S.known E e p q
```

A claim whose proof needs the claim itself, or a family of claims whose proofs need each other,
is known by coinduction (`Sig.known_cofix_pure_step_triple`,
`Sig.known_cofix_map_pure_step_triple`, and `Sig.known_cofix_map_bupd_pure_step_triple` for a
precondition that pays its first step through a basic update). `Sig.known_consequence_triple`
weakens a known claim, `Sig.known_le` brings what is known to a generated knowledge, and
`Sig.known_lwp_triple` runs a claim of `G`. A library's function that may be stored bare states
one specification of its body, from which follow the triple of the application and the claim
(`Flag.set_body_spec`, `Flag.set_spec`, `Flag.set_known`). The theory behind claims is in
`docs/program-logic.md`, §2.5.

## 7. Temporal formulas and guarantees

The temporal formulas over codes (`Lantana/HeapLang/Sig/Temporal.lean`) abbreviate the level's
(`Lantana/ProgramLogic/Formula/Temporal.lean`): an always `alwaysI s N p`, an always registered
with a chosen trace property `alwaysIAs s N p T`, an until on an obligation `untilI s N k q p p'`
with its persistent part `untilIPers`, a finally `finallyI s N k q p'`, and the invariant over the
state of an obligation `Obl.inv N k p p'`. The level `s : Ordinal.{0}` of a formula is an index of
its own, not a rank: a formula of the level `s` guarantees at the levels above `s` what its
content guarantees at `s`, so a formula whose content holds another has a level above the
other's. A formula has a code, so it stands in the code of another. Its rules are the level's
(`Level.alwaysI_alloc`, `Level.alwaysI_acc`, `Level.untilI_alloc`, `Level.untilI_discharge`,
`Level.finallyI_alloc`, `Level.finallyI_discharge_mupd`, …,
`Lantana/ProgramLogic/Formula/TemporalRules.lean`), and `iinv` opens an always and the invariant
of an obligation (`Lantana/ProofMode/Temporal.lean`).

A guarantee `P ⊨ₜ[s] T` says that from `P` the run satisfies the trace property
`T : TrProp (EventCfg Exp State Empty)`. It is inferred from the shape of `P`: a library states
the guarantee of its handle as an instance, at every knowledge and every level above the
handle's, so that a formula that holds the handle infers it (`Lantana/HeapLang/Lib/Flag.lean`):

```lean
instance guarOfAt_isFlag (G : S.Know) (l : Loc) (k : OblId) (ℓ : Layer) {t : Ordinal.{0}}
    [RankLe (Rank.succ 1) t] :
    GuarOfAt S.bound (S.level.dec G) t (isFlag l k ℓ) (flagTrSpec l) := by
  unfold isFlag flagTrSpec; infer_instance
```

A resource is checked against a stated property by `guar_check` in a proof
(`FlagFork.guar_mainRes`) and by `IntoGuarAt.into_guar` as a term; a failed check reports the
property inferred, with the parts that no instance read written `TrProp.unread X`. The inference
and its limits are in `docs/adequacy.md`; trace properties in `docs/temporal.md`.

## 8. The tactics

The tactics of HeapLang (`Lantana/HeapLang/Tactics.lean`, `Lantana/HeapLang/TacticsHeap.lean`)
work at the goal `LWP e @ G ; i ; E {{ Φ }}` that `lwp_start` leaves, and at any judgment of
HeapLang. A step finds the token, the bill and one unit of fuel in the context by their shapes,
and gives them back under their names.

| Tactic | Does |
|---|---|
| `lwp_start` | opens the statement of a triple (§5) |
| `lwp_pure`, `lwp_pures`, `lwp_pures [h₁, …]` | one pure step; pure steps while they are paid, deciding comparisons by the facts `h₁, …` |
| `lwp_rec`, `lwp_let`, `lwp_if`, … | the named pure steps |
| `lwp_bind e` | focuses on a subexpression, a pattern with holes allowed |
| `lwp_load`, `lwp_store`, `lwp_alloc l with H`, `lwp_faa`, … | the steps of the heap; `… $$ W with pat` observes the witness `W` |
| `lwp_fork K $$ [H₁ …]` | fork, the children `K` and their fuel to the forked thread |
| `lwp_choose law $$ … with %n pat` | `chooseNat()` by one of its laws |
| `lwp_apply t $$ spats with pats` | applies a specification or a known triple |
| `lwp_value`, `lwp_finish` | the postcondition at a value, under a model update |
| `lwp_expr_simp` | computes the expression |
| `lwp_cofix as IH generalizing …` | coinduction, in the place of Iris's Löb induction (`Lantana/ProofMode/Cofix.lean`) |
| `iinv H with pat` | opens an invariant, an always or the invariant of an obligation around an atomic expression |
| `guar_check` | checks a guarantee (§7) |

When the fuel runs out, `lwp_pures` stops and the next step says so, naming the fuel and the
expression. What each tactic finds and leaves is in `docs/program-logic.md`, §5.

## 9. Adequacy at a closed signature

The adequacy theorems at a signature (`Lantana/HeapLang/Sig/Adequacy.lean`) are about the fair
runs from a configuration, `FairFrom S.Idx σ tp τ`: a behavior, fairly scheduled, on which the
fair choices are strongly fair, from `(tp, σ)`. Their premise starts from the initial resources of
the run (`Sig.initRes`: for each thread its token, its running handle, its empty children and
its empty bill; the counts of the fair choices at zero; the heap of `σ` as points-to,
`Sig.heapPointsTo`) and gives, under the model update of what is known, a resource `P` that
guarantees the property and, from `P`, the judgment at what is known of each thread. The forms
for one main thread take the premise of that thread alone:

```lean
theorem plwp_adequacy_temporal_main {T : TrProp (EventCfg Exp State Empty)}
    {Ψ : ThreadId → Val → S.iProp}
    (h : threadExpr 0 [] e ⊢ thActive 0 -∗ thKids 0 ∅ -∗ thCarriers 0 ∅ -∗
      Fair.counts (fun _ : S.Idx => some 0) -∗ S.heapPointsTo σ -∗
      S.mupd ⊤ ⊤ iprop(∃ (s : Ordinal.{0}) (P : S.iProp),
        S.guar s P T ∗ P ∗ (P -∗ S.mupd ⊤ ⊤ (S.lwp 0 ⊤ e (lwp.liftTerm 0 Ψ)))))
    {τ : Trace (EventCfg Exp State Empty)} (hτ : FairFrom S.Idx σ [e] τ)
    (hΨ : ∀ j v, Fits (Rank.succ S.rank) (Ψ j v) :=
      by exact fun _ _ => HasRank.fits_of_le RankLe.le) :
    T τ
```

beside `Sig.plwp_adequacy_temporal`, `Sig.plwp_adequacy_safety`,
`Sig.plwp_adequacy_temporal_safety` and `Sig.plwp_adequacy_temporal_notStuck`, each with its form
`_main`. A closed example proves the premise once at a variable signature (`FlagFork.main_pre`):
it allocates the thread's commitments as finallys, gives the resource with its guarantee, applies
the specification of the main thread at the empty context, and ends the thread by
`Sig.terminate_finally`. Each closed theorem is then one application at the closing signature
(`Lantana/HeapLang/Examples/FlagFork.lean`):

```lean
theorem main_adequacy (τ : Trace (EventCfg Exp State Empty)) (hbeh : isBehavior τ)
    (hfair : fairScheduling τ) (hpos : τ.pos = 0) (hinit : (τ.seq 0).cfg = (tp0, σ0)) :
    rMain 0 τ :=
  Sig.plwp_adequacy_temporal_main (S := heapSig) main_pre
    ⟨hbeh, hfair, Fairness.Assumptions.hold_empty _, hpos, hinit⟩
```

The theorems at a signature are those at its theory
(`Lantana/ProgramLogic/Formula/Adequacy.lean`), since what is known closes the calls of the
judgments of the threads; the proofs of adequacy are in `docs/adequacy.md`.

## 10. The modules

`import Lantana` (`Lantana.lean`) gives the whole library, and `LantanaTest.lean` the tests. The
layers, each importing only those before it, are `Init`, `Prelude`, `Temporal`, `Algebra`,
`Upstream`, `IProp`, `Lib`, `Model`, `ProgramLogic`, `ProofMode`, `Extensions` and the budget's
core; above them the languages `HeapLang` and `ToyMach`, neither importing the other; above both
the budget tree (`Lantana/Budget/`) and the examples of small languages (`Lantana/Examples/`).
`scripts/check-imports.sh` checks the layering, and that the critical path, the layers up to
`ProgramLogic`, imports of the package only its `Prelude/`, its `Model/` and
`NoStepIndex.ProofMode.Namespaces`. Each layer has a root module that imports its files
(`Lantana/Model.lean`, `Lantana/ProgramLogic.lean`, …).

A library of HeapLang imports `Lantana.HeapLang.Sig.Printing`, which brings the signature, its
notation, the triple, the temporal formulas with the heap assertions as atoms of trace properties
(`Lantana/HeapLang/TemporalLaws.lean`: without them the inference of a guarantee takes a heap
assertion for `⌜True⌝ₜ`) and the printing of goals, and the package's proof mode of invariants
and codes (`NoStepIndex.ProofMode.Invariants`, `NoStepIndex.ProofMode.Codes`); a client that
closes imports `Lantana.HeapLang.Sig.Adequacy` and `Lantana.HeapLang.Sig.Standard` too. The
ghost libraries are Lantana's (`Lantana/Lib/`, the package's at Lantana's universes and its own),
and no file of Lantana imports the parts of the package that Lantana states at its own universes
(`NoStepIndex.IProp`, `NoStepIndex.Lib`, `NoStepIndex.ProgramLogic`, `NoStepIndex.HeapLang`,
`NoStepIndex.Examples`): their notations and names would be declared twice.

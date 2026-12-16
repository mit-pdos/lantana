# A version on consistent knowledge alone: proposal

*A flat world, labels with a decoder, and consistent knowledge as the only theory of
self-reference. No resource hierarchy.*

## Status

A proposal; nothing here is implemented. It was written on 2026-12-12 against the prototype on
`agent/no-step-index-theory` at `374ca94` and Lantana on the stratified model on
`agent/no-step-index-port` at `cce96b1`. The plan is `docs/history/lantana/knowledge-only-plan.md`.

Statements about existing code cite Lean names read at those two commits. The counts of files
and lines come from four read-only surveys of the two branches made for this proposal. The
surveys classified files from their imports, definitions and statements, not from every proof.
A statement about the new version is a design, and where nothing equivalent has been checked in
Lean it is marked **[design]**.

The six Lean files that `docs/history/lantana/resource-stratification-and-knowledge.md` cites
(`FlatRegistry.lean`, `FlatExchange.lean`, `FlatLimit.lean`, `NativeTaskLimit.lean`,
`RankSeparation.lean`, `SavedLiar.lean`) are in no branch of this repository. This proposal
relies on what that note says about them (§8, decision 6).

## Summary

The prototype rests on two foundations. Semantic stratification gives generic higher-order ghost
state: a client stores an arbitrary assertion and gets it back exactly. Consistent knowledge
gives recursive specifications: a contract may mention itself. This version keeps the second and
drops the first, to find how far the second goes alone.

1. **The core is small and most of it exists.** The world is `B × (Name → Cell U)`: a base of
   heap and first-order ghost state, and one registry whose entries hold *labels*, data of a
   type `U` fixed before the logic. Propositions are predicates on that world. The meaning of a
   label is a *decoder* `d : U → IProp`, defined afterwards and passed as a parameter. Of the
   prototype's 21,911 lines of library, 14,439 do not mention the tower and are closed under
   imports. The flat world and its registry are about 800 lines, most of them adapted. The 5,066
   lines about ranks are not needed (§7).
2. **A user stores labels.** `inv N u` holds the label `u`, and opening it gives `d u`. A
   proposition can be stored when it has a label. "Has a label" is a side condition found by
   instance search, where "has a rank" was. One standard signature of formulas should serve most
   bodies: any assertion about the base, handles, claims, and the connectives (§3).
3. **Self-reference is knowledge.** A body that mentions its own handle needs nothing, because a
   handle is first-order. A body that mentions a judgment of code that opens the invariant holds
   a *claim*, and the guard of the program logic closes it. A body that mentions a view shift
   holds a claim under a *measure*. Staging is knowledge on a product, with names sorted by kind
   (§2.4, §2.5, §3.5).
4. **What is given up is known in advance.** No decoder stores every assertion. A proof of a
   claim is parametric in the knowledge, so what it captures must mean the same at every
   knowledge or be passed as a label. A stored view shift is used only below a measure (§4).
5. **Ranks leave every statement of Lantana but one.** In the trace layer the rank of a
   registered formula also orders the induction between records and the one-step property. That
   order stays, as a number in a first-order registry entry. Whether stored records then become
   measured claims or leave the invariants altogether is the least certain part of the design.
   The plan pilots it before the port of Lantana starts (§5.3).
6. **The result of the experiment is a table.** Every example of the prototype and of Lantana
   gets one outcome: unchanged, labels, a client's labels, a claim, staged, or not expressible.
   §6 predicts the table from the surveys. By lines, 62% of the prototype's examples are
   predicted to carry over unchanged in substance and 4% to be lost. Of Lantana's HeapLang
   examples, 26% store only assertions about the base or nothing, 10% nest temporal formulas in
   a body, 41% are generic libraries that take a proposition of their client, and 23% store
   code.
7. **Writing it anew is cheaper than refactoring**, as expected. For the prototype it is a
   selection of files plus a small model. For Lantana, 24,147 of the 32,155 lines of the core
   layers do not depend on the hierarchy or mention it only in instances and binders, and are
   copied; the rest is rewritten against the new interface (§7).

## 1. What this version is for

`docs/history/lantana/resource-stratification-and-knowledge.md` separates two questions that the tower answered
together.

- *Where does a stored assertion live?* Stratification answers it. An assertion that observes
  only the world below a rank is data of that rank, stored uncoded and recovered exactly. The
  price is a rank on every stored assertion and its side conditions (`HasRank`, `RankLe`,
  `IPropAt`, `floor`).
- *What does an assertion mean that refers to itself?* Consistent knowledge answers it. The
  self-reference becomes a parameter `G`, a contract is proved at every admissible `G`, and the
  least admissible one is consistent.

The prototype's own account says that the second needs none of the first: "Soundness of claims
needs no rank at all" (`docs/consistent-knowledge.md`, §2.3, with `StoredTaskFlat.main_safe`).
What the ranks add there is that claims coexist with native storage. This version removes native
storage, and then nothing is left for a rank to do in the model.

The experiment has one question: **which specifications and proofs need a client-supplied
assertion to be stored exactly, and which only instantiate a contract that was fixed in
advance?** The note calls this the deciding quantifier. A prototype answers it for small
examples. Lantana answers it for a framework with generic libraries, temporal guarantees, a
budget discipline and a machine.

## 2. The core theory

### 2.1 The world and the logic

Fix a discrete unital resource algebra `B`, the *base* (the heap and first-order ghost state),
and a type `U` of *labels*. Nothing is asked of `U` except that it is defined before the world.

```lean
abbrev World (B U : Type _) := B × (Name → Cell U)
abbrev IProp (B U : Type _) := Pred (World B U)
```

`Pred M` is the prototype's logic of upward-closed predicates on the valid elements of `M`
(`Model/Logic/Pred.lean`): a `BI` with a basic update and ownership, affine, the later modality
equal to `True` and unused. `Cell U` is the prototype's registry cell
(`Model/Algebra/Cell.lean`): a one-shot agreement on a label, a disabled token and an enabled
token. These definitions have no recursion, no rank and no universe above those of `B` and `U`.

### 2.2 The registry, world satisfaction and invariants

The prototype's invariant library is written over an abstract logic with a *registry*
(`class Registry PROP Nm K`, `Model/Inv/Registry.lean`): a persistent `tag k c` that agrees
(`tag k c ∗ tag k c' ⊢ ⌜c = c'⌝`), mask tokens `ownE E`, a disabled token `ownD k`, a relation
`admits k c`, and `pend` for the names not yet registered. No law mentions a decoder. The flat
world is a second model of this class. Everything above the class is what the prototype has, at
a domain `S` of names and a decoder `d`:

```lean
def wsat (S : NSet Nm) (d : K → PROP) : PROP         -- each registered name: tag k c ∗ ((d c ∗ ownD k) ∨ ownE {k})
def fupd (S) (d) (E₁ E₂ : NSet Nm) (P : PROP) : PROP  -- wsat S d ∗ ownE E₁ -∗ |==> (wsat S d ∗ ownE E₂ ∗ P)
def inv (N : NSet Nm) (c : K) : PROP                  -- ∃ k, ⌜N k⌝ ∗ tag k c

theorem inv_alloc : d c ⊢ fupd S d E E (inv N c)
theorem inv_acc   : inv N c ⊢ fupd S d E (E ∖ N) (d c ∗ (d c -∗ fupd S d (E ∖ N) E emp))
```

(`Model/Inv/WSat.lean`, `FUpd.lean`, `Invariants.lean`; side conditions on `N`, `S`, `E`
omitted.) `inv_alloc_dep` lets the label depend on the fresh name. `inv_alloc_open` gives the
handle before the body is owed.

Three facts carry the design.

- *The handle is first-order.* `inv N c` owns a tag. It does not mention `d`, it means the same
  at every decoder, and a body may mention any handle, its own included.
- *Opening gives the body itself.* There is no later to strip.
- *The rules hold at every decoder*, and so does adequacy (§2.6). A decoder needs a property
  only where a proof uses what a label means.

### 2.3 Labels and decoders

A decoder is an ordinary function. It is defined in one of three ways.

1. **Directly.** The body of a label is written with the base, handles and the decoder of
   *sub-labels*. The label type is inductive and the decoder is structural recursion.
2. **By a monotone equation.** A body may own the body of a label that is not a sub-label, if
   the equation is monotone in the decoder. The decoder is a least or a greatest fixed point and
   is exact (`Model/Regimes/Monotone.lean`; the prototype's blocks, `Model/Labels/Block.lean`,
   without their rank index).
3. **By knowledge.** A body mentions a judgment or an update that itself opens invariants. The
   judgment uses the decoder on both sides of a wand, so the equation has no variance. The body
   holds `G c` instead, for a family `G` of *claims*, and the decoder is a function `dec G` of
   the knowledge (§2.4).

Two choices about labels are part of the design.

**Assertions about the base are labels.** `B` is defined before the world, so `U` may contain
the predicates on `B`, decoded by lifting. Every assertion about the heap and first-order ghost
state alone is then stored uncoded. The note counts this as a flat registry (third row of the
table in its §1). It is the rank zero of the tower without the tower: the `HasRank … Rank.zero`
instances of the port's ghost state libraries and obligation model say exactly this **[design]**.

```lean
/-- `P` observes the base only. -/
class Base (P : IProp B U) : Prop where
  eq : P ⊣⊢ lift (restrict P)        -- restrict P b := P (b, ε);  lift p (b, _) := p b
```

What has no such label is an assertion that observes the registry: a handle, a body, a claim, a
judgment. Those are the subject of the experiment.

**Names may be sorted by kind.** `admits` is the hook. With names `κ × ℕ` and a kind for each
label, `admits k u := kind u = k.1`, and world satisfaction over the names of some kinds reads
the decoder at the labels of those kinds only (`DecAgree`, `SubWorld.of_subset_decAgree`,
`Model/Inv/WSat.lean` and `WorldOrder.lean`). This is what lets one group of contracts be closed
before another uses it (§3.5). With one kind, `admits` is `True` **[design]**.

Signatures compose as in the prototype (`Model/Labels/Signature.lean`), with plain types in
place of functors over the carriers of a rank **[design]**:

```lean
class LabelIn (F : Type _ → Type _) (U : Type _) where
  inj : F U → U
  inj_injective : Function.Injective inj

/-- The decoder `d` reads the labels of `F` by `body`. -/
class Decodes (d : U → PROP) (F) [LabelIn F U] (body : (U → PROP) → F U → PROP) : Prop where
  eq (x : F U) : d (LabelIn.inj x) ⊣⊢ body d x
```

A library with a label type of its own proves its specifications at every `d` that decodes it.
A closed development fixes `U` and `d` once.

### 2.4 Knowledge

This is `Model/Knowledge/` as it stands: 542 lines over an abstract complete lattice and over
the families of any `BI`. A *knowledge* is a family `G : C → PROP` over a type `C` of claims. A
*validity* is any map `V` on such families, with no law asked of it. The knowledges *generated*
by `V` are the least class closed under `V` and under meets, and `known V` is the least of them.

```lean
theorem known_elim  : known V c ⊢ V (known V) c
theorem known_intro : (∀ G, Generated V G → P ⊢ V G c) → P ⊢ known V c
theorem known_fix   : (∀ G, Generated V G → (P ⊢ G c) → P ⊢ V G c) → P ⊢ known V c
theorem Lattice.Generated.le         : Generated V G → known V c ⊢ G c
theorem Lattice.Generated.known_elim : Generated V G → known V c ⊢ V G c
theorem generated_mem : (meets preserve S) → (∀ G, S G → S (V G)) → Generated V G → S G
```

Whoever holds a claim may unfold it. Whoever establishes one proves it at every generated `G`,
knowing of `G` that it contains what is known and has every property that `V` and meets
preserve. `knownAt u V` is the same in the world closed at a cut `u`
(`Model/Knowledge/Cut.lean`).

One rule of the stratified prototype goes: *storage* (`fits_known`,
`Model/Knowledge/Tower.lean`). There, what is known had to fit at a rank before an invariant
could hold it. Here the decoder says that a label means `G c`, and nothing is to be shown.

### 2.5 The program logic

The judgment, interfaces, linking and claims are the prototype's
(`ProgramLogic/Coinduction/`, `Judgment/`, `Knowledge/{Licence,Claims,ClaimsTotal}.lean`), about
6,400 lines that do not mention a rank.

- **The judgment.** `gwp S d J r g E e Φ` is parameterized coinduction on a step of the program
  or an operation of the interface `J`, up to bind, weakening and updates. `r` is usable at once
  and `g` after a step. `pwp S d J X := gwp S d J ⊥ X`.
- **Claims.** A family of claims gives each claim an expression, a mask and a postcondition, and
  the decoder at a knowledge (`structure Claims`: `dec`, `mask`, `expr`, `post`). The *licence*
  of `G` is the call specification "from `G c`, run the expression of `c`". Validity is one step
  of the program into the judgment against the licence:

  ```lean
  def Claims.valid S J G c :=
    fupd S (A.dec G) (A.mask c) (A.mask c)
      (wpPre S (A.dec G) (pwp S (A.dec G) (A.iface J G) ⊥) (A.mask c, A.expr c, A.post G c))
  ```

  The step is the *guard*. With `A.known S J := known (A.valid S J)`:

  ```lean
  theorem Claims.known_fix_pure_step : A.expr c -ᵖ-> e' →
      (∀ G, A.Global S J G → (P ⊢ G c) →
        P ⊢ pwp S (A.dec G) (A.iface J G) ⊥ (A.mask c) e' (A.post G c)) →
      P ⊢ A.known S J c
  theorem Claims.known_pwp :
      A.known S J c ⊢ pwp S (A.dec (A.known S J)) J ⊥ (A.mask c) (A.expr c) (A.post (A.known S J) c)
  ```

  The first is how code is stored: prove it at every generated `G`, where a claim found in an
  invariant can be run and stored again. The second is how it is used: at the final decoder a
  claim is a weakest precondition with no licence. Between them is the closing theorem
  (`Claims.Consistent.pwp_close`).
- **A measure.** Total correctness and stored updates have no step to guard them. The validity
  is then *measured* by a well-founded order on the claims (`Lattice.measured`,
  `Model/Regimes/Measure.lean`): a proof of a claim may use the claims below it, and
  `le_of_le_measured` closes it by induction.
- **Interfaces.** A library whose operations are called by code that it does not store is an
  interface, linked by `pwp_link`. It needs no knowledge and is exact.

`Claims` fixes one expression and one postcondition for each claim, has no precondition, and
takes one ambient interface for the family. The examples need more: a precondition that is a
label (§4.2), a persistent function specification, a continuation. The knowledge of §2.4 allows
any validity; the plan generalizes `Claims` where the examples ask for it **[design]**.

### 2.6 Adequacy

`fupd_soundness_of_holds` (`Model/Inv/Plain.lean`) is stated for any `Pred M` with a registry.
The adequacy of the judgment from the empty heap (`pwp_adequacy_heap`,
`HeapLang/Adequacy.lean`) holds at every domain and every decoder, and uses of the tower only
the soundness of updates and the base component. The flat statement is the same with the world
replaced **[design]**:

```lean
theorem pwp_adequacy_heap {d : U → IProp (HeapCam Loc (Option Val) × G) U}
    (h : ⊢ pwp S d ∅ ⊥ S e fun v => ⌜φ v⌝) … :
    (∀ e' ∈ es', NotStuck (e', σ')) ∧ (∀ v, es'.head? = some (ofVal v) → φ v)
```

### 2.7 What is core and what is a library

| Core | Library |
|---|---|
| order base, `Pred`, cells, the flat world and its registry | first-order ghost state in the base, `Base` |
| world satisfaction, updates, invariants | signatures: `LabelIn`, `Decodes`, the formulas of §3.3 |
| `known`, `knownAt` and their rules | the regimes: monotone equations, antitone contracts, measure, strata |
| coinduction up to a closure, the closing theorem | tokens and tables |
| the judgment, interfaces, linking | the total judgment and its claims |
| claims, licence, validity, closing | |

The core has no rank, no `Fits`, no floor, no native label and no level of a judgment.

## 3. What a user sees

### 3.1 An invariant has a label

A lock that protects a resource of its client is, on the tower, `isLock γ l R` for a proposition
`R` with `[HasRank R r]`. In the flat world the client passes a label **[design]**:

```lean
inductive LockLabel (U : Type _) | lock (l : Loc) (c : U)

def lockBody (d : U → PROP) : LockLabel U → PROP
  | .lock l c => iprop(∃ b : Bool, l ↦ #b ∗ if b then emp else d c)

def isLock (N) (l : Loc) (c : U) : PROP := inv N (LabelIn.inj (LockLabel.lock l c))

theorem acquire_spec [Decodes d LockLabel lockBody] :
    isLock N l c ⊢ pwp S d J X E hl(acquire #l) fun _ => d c
```

The library never sees a proposition of the client, only a label and the decoder of all labels.

### 3.2 "Has a label" as a side condition

To state specifications over propositions, hide the label **[design]**:

```lean
/-- `P` is the meaning of the label `u`. -/
class Coded (d : U → PROP) (P : PROP) (u : outParam U) : Prop where
  eq : d u ⊣⊢ P

/-- The invariant with body `P`, by the label found for `P`. -/
def invP (d) (N) (P : PROP) {u : U} [Coded d P u] : PROP := inv N u

theorem invP_alloc [Coded d P u] : P ⊢ fupd S d E E (invP d N P)
theorem invP_acc   [Coded d P u] : invP d N P ⊢ fupd S d E (E ∖ N) (P ∗ (P -∗ fupd S d (E ∖ N) E emp))
```

`[Coded d R u]` stands where `[HasRank R r]` stood, and `∃ u : U` stands where a statement
quantified over `IPropAt GF s`. The difference is in who can discharge the condition. A rank
exists for every proposition built from the connectives. A label exists only for what the
signatures of the development contain.

### 3.3 A standard signature of formulas

Writing a label type for every invariant of every example is the cost that would decide against
this version. So the plan builds one signature that most bodies can share **[design]**.

```lean
inductive Fml (B : Type _) (C : Type _)
  | base (p : Pred B)                        -- any assertion about the base
  | inv (N : NSet Name) (p : Fml B C)        -- a handle
  | claim (c : C)                            -- a claim, read at the knowledge
  | sep (p q : Fml B C) | and (p q : Fml B C) | or (p q : Fml B C)
  | wand (p q : Fml B C) | pers (p : Fml B C)
  | ex {X : Type} (p : X → Fml B C) | all {X : Type} (p : X → Fml B C)

def Fml.interp (G : C → IProp B (Fml B C)) : Fml B C → IProp B (Fml B C)
```

The interpretation is structural. A connective is the connective of the logic. `inv N p` is the
handle with the label `p`: first-order, so there is no recursive call and no fixed point.
`claim c` is `G c`. The labels are the formulas themselves, `U := Fml B C`. Instances of `Coded`
for the connectives, for `Base` propositions, for `invP` and for claims find the formula of a
proposition written in the usual notation, as `HasRank` instances found its rank. The lock of
§3.1 then needs no label type: `isLock N l R := invP d N (∃ b, l ↦ #b ∗ if b then emp else R)`
under `[Coded d R u]`.

This is the syntax of Nola (Matsushita and Tsukada, PLDI 2025), with that paper's derivability
generalized to knowledge and with a logic that has no later. A quantifier of the syntax ranges
over a type below the formulas, so a formula cannot quantify over formulas. That is where the
limit of §4.1 shows in the syntax. The wand and the universal quantifier are there because a
stored guarantee of Lantana needs them (§5.3).

### 3.4 Stored code is a claim

`docs/history/lantana/ghost-state-review-guide.md` §7 proves `exchange ℓ = rec self _ := (xchg(ℓ, self)) ()` on
the tower with a floor in the decoder. On the flat world the decoder is
`d_G (cell ℓ) = ∃ t, ℓ ↦ t ∗ □ G t`, and the proof is the same without the lines that produce
and eliminate the floor (`FlatExchange.lean` of the note; `StoredTaskFlat.lean` in the
repository has the proof, still on the tower's types). The function installs itself by
`known_fix_pure_step` and calls what it finds by the licence.

### 3.5 Staging by kinds

On the tower a level closed its knowledge before a higher level used it
(`Examples/ProgramLogic/Knowledge/TwoLevels.lean`). The order theory of this does not mention
ranks (`Model/Regimes/Strata.lean`: triangular validities on a product of lattices along a
well-founded order). What the tower supplied is that world satisfaction below a cut reads only
the labels below it. In the flat world the kinds of §2.3 supply it: the low contracts have their
labels at the low kind, their knowledge is closed over the low names, and it is a constant of
the high decoder (`Claims.known_gwp_weaken`) **[design]**.

Kinds also give a second way to store a judgment, without knowledge: a label of kind `k` may
mean a judgment over the names of the kinds below `k`, and the decoder is then well-founded
recursion on kinds. This is the layout of the prototype's kernel examples, whose parked
continuations sit one level above the invariants they open. The experiment records for each
stored judgment whether it went through a claim or through a kind.

## 4. What is given up

### 4.1 No decoder stores every assertion

`FlatLimit.lean` of the note proves it for this model: for every label type with persistent,
agreeing, realizable tags and every decoder `d`, the assertion `□ ∃ c, T_i(c) ∗ (d c -∗ False)`
is the meaning of no label. The repository has the same diagonal for tables of propositions
indexed by keys (`Examples/Model/Tokens/NoUniversalTable.lean`, `exists_not_entry`). So:

- there is no `inv N P` for an arbitrary `P`, and no saved proposition that takes any `P`;
- a stored body cannot quantify over the propositions or the labels of its own world. The port
  does this in three places: the crash registry stores `∃ P Q : IPropAt GF s, promisePers …`,
  `requestMapInv` stores `∃ P, savedGuar k P G ∗ P`, and a test stores `∃ P : IPropAt 2, P.1`.

Quantification that does not end in storage is not affected. A specification may quantify over
any `Φ`. What needs a label is what two parties must agree on through the registry.

### 4.2 One inclusion, and what a proof of a claim may capture

`known V c ⊢ V (known V) c` holds and its converse does not. A weakest precondition that was
proved at the final decoder is not a claim.

The cost is in what the proof of a claim captures. `P ⊢ known V c` is proved from the same `P`
at every generated `G`, under the decoder `dec G`. So `P` must mean something at every `G`:

- a handle, a token, an assertion about the base: yes, these do not mention the decoder;
- a claim, or a formula in which claims occur positively: yes, by `Generated.le`;
- a fact that uses the decoder on the left of a wand (a guarantee of Lantana, a judgment proved
  earlier): no. It is passed as a *precondition label* of the claim, decoded at `G` like the
  rest **[design]**.

Lemmas about code that opens no invariant holding a claim are unchanged. Lemmas that do are
stated at an arbitrary knowledge.

### 4.3 A view shift has no guard

An update has no step. A stored view shift is used inside a proof of a claim only below it in a
well-founded order. A stored update that runs itself is refused, as it must be.

### 4.4 A closed world of contracts

The labels and the claims of a development are fixed with its decoder. Libraries are open in the
sense of §2.3. The closing is done once, by the closed development, as the cameras of a world
are fixed once today.

## 5. Lantana on this core

The port's core layers (`Prelude`, `Algebra`, `Temporal`, `BaseLogic`, `ProgramLogic`, `Trace`)
are 32,155 lines in 86 files.

| Dependence on the hierarchy | Files | Lines | What happens |
|---|---|---|---|
| none: no rank name | 51 | 12,601 | copied |
| names only: rank-zero instances, rank binders | 21 | 11,546 | copied; the instances become `Base`, the binders go or become levels |
| names, and stores a proposition of a client | 9 | 6,264 | restated over labels |
| the rank as a well-founded level in a proof | 1 | 772 | kept, the level as data (§5.3) |
| essential: `IProp`, `ClosedWorld`, `Guarantee`, `GuaranteeSaved` | 4 | 972 | rewritten |

### 5.1 The logic and the ghost state

`IProp GF` stays, at a world signature with the cameras `GF.G` and labels, and no rank order.
Ghost state is unchanged: the cameras of a world are a fixed family of discrete algebras placed
by `ElemG`, and none mentions `IProp`. Nothing of Lantana's ghost state is higher-order today.

`InvGS GF`, the interpretation of the labels, is already a class beside the model's ghost state
(decision D10 of the port). Today the closed worlds have no labels at all and the interpretation
is empty. Here it is the decoder. `ClosedWorld.lean` goes, with the ordinal ranks, `RankValue`,
`rank_decide` and `RankLe.closed`: a closed world is the formulas of §3.3 at the claims of the
development.

### 5.2 What the core stores

| Today | Stored | Flat **[design]** |
|---|---|---|
| `inv N P`, `cinv N γ P` | `P` | `[Coded d P u]`; `cinv` stores `P ∨ own γ 1` |
| `Obl.inv N k P R`, the obligation model's only invariant | `P` while live, `R` once discharged | `[Coded d P u] [Coded d R v]` |
| `alwaysI N P`, `untilI N k q P Q`, `finallyI` | `P`, `Q`, their guarantees, a record | labels for `P`, `Q`; §5.3 for the rest |
| `regEntryInterp` | `∃ P` fitting at `s`, `inv N P ∗ (P ⊨ₜ G)` | `∃ u, inv N u ∗ (d u ⊨ₜ[s] G)`. The registry is threaded state, not stored, so the quantifier is harmless |
| `untilDischarged s k G₂` | `recordAt s G₂ n'`, the floor of a record | §5.3 |
| crash registry, `promisePers S k t P Q` | `∃ P Q : IPropAt GF s` in a stored body | the formulas of a promise are a function of its tag, given by the registry's `Spec` (§4.1) |
| `savedGuar k P G` | `P`, by a saved proposition | agreement on a label; `∃ P` in a stored body is lost (§4.1) |
| stored tasks (`Task.isTask`, `Handoff.isTask`) | the floor of a judgment | a claim (§5.4) |

### 5.3 The trace layer keeps a level

The rank does two jobs in the trace layer. One is the job it has everywhere: a guarantee is kept
in a formula that is kept in an invariant, so it must fit at a rank. The other is its own. A
record assumes the one-step property of the system. The one-step property certifies the
registered entries. Certifying an entry uses the record of its guarantee. The port breaks this
cycle by `Rank.lt_wf.induction` (`sysStep_sysOf`, `Lantana/Trace/TemporalFormulaRun.lean`): the
check at rank `s` certifies the entries of rank below `s` (`cert`). That induction uses the rank
as an order only, and the rank is already a field of the first-order `RegEntry`.

So the second job does not need the hierarchy, and it does not go away. The level of an entry,
of `sysStep s`, of `record s G n` and of `P ⊨ₜ[s] G` becomes a natural number. Statements keep
`[s]`, and the conditions `s < t` at the temporal formulas stay. What goes is every condition
that a *content* has a rank.

What remains is the first job, for records. A record contains a masked update, so it has no
label by a direct decoder. Today three things hold one: the handle of an `alwaysI`
(`recordAt s G r`, the record at the registration, and the guarantee `P ⊨ₜ G`, which yields
records), the handle of an `untilI`, and the obligation invariant of an until once discharged
(`untilDischarged`). Clients put the handles in their own invariants. There are two designs, and
the pilot of the plan decides between them. Neither is checked.

- **A. Records are measured claims.** The claims are triples `(s, G, n)`. A body holds
  `R (s, G, n)` where the port holds `recordAt s G n`, and the validity of the claim is
  `record s G n` at the decoder of `R`, measured by the level. The proofs that read a stored
  record inside the proof of another do so strictly below it (`always_record` and `until_record`
  both take `s < t`), which is what `le_of_le_measured` needs. A guarantee is the formula
  `□ ∀ …, historyInterp … ∗ modelInterp … ∗ d u -∗ R (s, G, n)`. The rules that combine
  guarantees (`guarAt_and`, `guarAt_sep`, `guarAt_forall`, …) are proved by introduction, with
  `Generated.known_elim` on their premises. The decoder of every Lantana world is then a
  function of the knowledge of records, and so is the state interpretation.
- **B. Records are registered, not stored.** The temporal registry is threaded state and its
  entries are first-order. The record of a discharge becomes an entry, and the guarantee and the
  record of a formula are kept by the interpretation of its entry, where `regEntryInterp`
  already keeps `P ⊨ₜ G`. A handle is then first-order (`regIdx`, `histEvent`, `inv N u`,
  `eventObl`), the decoder does not depend on records, and the trace layer uses no knowledge.
  The price is that every rule that takes a guarantee out of a handle needs the registry at
  hand.

B is the better outcome for users: by §4.2 a first-order handle can be captured by any claim,
and under A a task that captures a flag's handle must pass it as a precondition label. A is the
direct translation and the real test of the measure regime. The pilot tries B first.

The port's own design was piloted on an abstract system before it was built into Lantana
(`NoStepIndex/Pilot/`, seven files at `7ac9ebc^`; `docs/history/lantana/trace-without-step-indexing.md`). The
plan repeats that pilot on the flat core and treats its result as a decision point.

### 5.4 The judgment and stored code

`lWP⟨r, g⟩`, the interface judgment `lwpI`, `lwp.CallSpec`, linking, the coinduction tactic and
the lifting lemmas have no rank name (about 4,400 lines) and are taken as they are. Two things
are new.

- *Claims for `lWP`.* The prototype's `Claims` is stated for its own judgment. Lantana's has a
  thread, a model update and the state interpretation in its step. The licence of a knowledge is
  an interface of `lwpI`, and the closing is the simulation that `lwpI_link` already uses
  (`Lattice.gpaco_bot_sim`). What is to be written is the licence law for `lwp.step`: a run of a
  claim under an evaluation context takes the step of its validity **[design]**.
- *Tasks.* A handoff cell or a queue that stores a task stores a claim, and what the task
  captures follows §4.2. The port's task queue also has the other shape, an interface of its own
  `putTask` (decision D12), which needs no knowledge. Both are kept, because which one a library
  needs is part of the result.

### 5.5 Adequacy and the closed world

The premise of the port's adequacy at an explicit rank is
`∃ (s : GF.I) (P : IProp GF), (P ⊨ₜ[s] G) ∗ P ∗ (P -∗ … lWP …)`. `P` is handed to the guarantee
and is not stored, so the premise stays, with `s` a level. The forms that pack `P` with its rank
go. All HeapLang examples share one closed world (`Lantana/HeapLang/Examples/World.lean`); it
becomes one closed signature with the claims of the examples.

## 6. The expected boundary

The tables are predictions from the surveys. The port replaces each by what happened.

**The prototype's examples** (74 files, 32,894 lines).

| Predicted outcome | Files | Lines | Which |
|---|---|---|---|
| unchanged in substance | 29 | 12,568 | the order theory and contracts on sets, the knowledge examples, `HeapLangBasic`, `SameInvariantWP`, `SlotContract`, `LockStatic`, the kernel machine |
| unchanged, on a library below that changes | 19 | 7,716 | clients of the task queue, of closures and tokens, the kernels above the store |
| labels for a client's proposition | 7 | 4,124 | `Lock`, `LockedQueue`, `WithLock`, `NodeInvariants`, `Lookup`, `LabelSum`, `LockScoped` |
| a stored judgment: a claim or a kind | 9 | 4,500 | `TaskQueue`, `TaskQueueStatic`, `LockHandle`, `Closures`, `OneShot`, the kernel's `Store` |
| needs more than the present claims | 3 | 2,216 | `StoredCodeFloor`, `TaskQueueFloor` (a specification per cell), `TwoLevels` (kinds) |
| not expressible | 4 | 1,223 | `Labels/Saved`, `SavedFn`, `TokenQueueSaved`, `Submit` |
| about the tower itself | 3 | 547 | `Nested`, `OrdinalHeap`, `Compose/MixedFixpoint` |

**Lantana's HeapLang examples** (28 files, 14,905 lines; the 24 ports under `Budget/HeapLang`,
10,655 lines, store the same bodies plus first-order fuel and get the same outcomes).

| Predicted outcome | Files | Lines | Which |
|---|---|---|---|
| nothing stored | 3 | 464 | |
| labels, bodies about the base | 10 | 3,466 | the flag's clients, `CertDischarge`, `Coin`, `Nondet`, the clients of `TicketLock2` |
| labels, with a temporal formula inside a body | 3 | 1,430 | `Flag`, `FlagStable`, `Paradox` |
| labels of a client | 5 | 6,049 | `TicketLock`, `TicketLockMono`, `TicketLock2`, `TicketLock2Iface`, `Queue` |
| a claim | 7 | 3,496 | `Task`, `Handoff`, `TaskQueue` and their four clients |

**ToyMach** (9,025 lines, and 1,190 under `Budget/ToyMach`) stores no code and no proposition of
a client. Its bodies are first-order mirrors of the machine, promises of the crash registry with
first-order sides, and temporal formulas nested to depth three. It depends on §5.3 and on the
crash registry, and on nothing else.

The rank machinery that leaves the examples: 315 `HasRank` conditions, 25 `RankLe` and 45 floors
in the HeapLang examples and their budget ports, and 44 `HasRank` in ToyMach.

**What is expected to be lost or to change its interface.**

1. Saved propositions and everything built on them: `Labels/Saved` with its ghost variable over
   propositions, `SavedFn` and `TokenQueueSaved` (functions that carry arbitrary specifications,
   "no table written"), `Submit`, and `GuaranteeSaved` in the port. They fall back to a table or
   a signature chosen by the development.
2. The crash registry's promises quantify over stored formulas. The formulas become a function
   of the tag.
3. A generic library takes a coded proposition. `Queue` takes an element predicate, which
   becomes a function into labels; its only client instantiates it with a stored task.
4. A task that captures temporal resources (`HandoffClient`, `TaskQueueClient` and their
   `FlagStable` variants). The outcome depends on §5.3.
5. The kernel examples of the prototype (the store and twelve files above it, about 6,300
   lines): a parked continuation is a wand into the judgment with registers and a frame, for
   which `Claims` has no shape. Kinds are the expected route.

**What is expected to become easier.** Invariants that hold handles at any depth, with no
`Rank.succ`. `TicketLockMono`'s chain of invariants, which has no rank today. The rules `nest`
and `renew` of `GuaranteeRec`, which the port removed for lack of a rank. The barriers
`not_fits_isQueue` and `not_fits_isCell` disappear, and what they protected needs a claim.

## 7. What is taken from the two branches

**From the prototype** (`agent/no-step-index-theory`, 90 library files, 21,911 lines).

| | Files | Lines | Use |
|---|---|---|---|
| does not mention the tower, closed under imports | 58 | 14,439 | taken as is, as modules; about 12,230 are needed by the flat core, 2,210 are optional libraries |
| uses the tower through a few names | 12 | 2,406 | rewritten mechanically (the registry instance, the heap and token instances, adequacy, signatures) |
| about the tower | 20 | 5,066 | not taken |

New in the model, with sizes that are estimates **[design]**: the flat world with its point
elements (about 150 lines, plus about 235 adapted from `Model/Tower/World.lean`), its `Registry`
instance with kinds, the initial resource and the soundness of updates (about 250, adapted from
`Model/Tower/Registry.lean`), `Base` (about 150), and the signature layer of §3 (`Coded`, `Fml`,
`invP`; not estimated).

**From the port** (`agent/no-step-index-port`).

- The first-order ghost state library of its package copy (`Ghost/Res`, `Ghost/Own`,
  `Ghost/Lib/*`, about 2,300 lines), with rank-zero instances turned into `Base`.
- `Lantana/`: the 72 files of the first two rows of the table in §5 (24,147 lines) with edits to
  instances and binders only, including the judgment, linking, lifting and the 7,200 lines of
  the obligation model. The other 14 files (8,008 lines) are rewritten with the port's file as
  the guide.
- The languages: HeapLang's syntax, semantics, laws and tactics, and ToyMach's machine, rules
  and resources, are independent of the model or use it through instances only.
- The examples are rewritten. Each keeps its program and its statement of correctness, and its
  proof is redone against the new rules with the port's proof at hand.

**Why not refactor.** In the prototype the tower is 20 files that 12 others touch, and the flat
core is a closed subset that needs none of them; selecting is less work than excising. In the
port every stored proposition goes through `HasRank`, and the examples alone carry 315 such
conditions, with the world, the saved propositions and the floors behind them. Replacing the
storage discipline under a building that must stay green would mean keeping both disciplines
alive in between. Starting from an empty tree and adding each file when it is redone gives a
green build at every commit, and `git diff agent/no-step-index-port -- <file>` still shows, file
by file, what dropping the hierarchy did.

## 8. Decisions for the owner

Each has a recommendation, which the plan assumes.

1. **One branch for the prototype and Lantana**, based on the head of
   `agent/no-step-index-port`, working name `agent/knowledge-only`. Its first commit removes
   `Lantana/`, `LantanaTest/` and `no-step-index/` from the tree; they stay in history and on
   their branches. One branch avoids the divergence that exists today between the prototype and
   the port's older copy of it.
2. **Keep the names** `no-step-index/` and `NoStepIndex`, with the prototype's current layout.
   Copied files then need no change of imports, and the lakefile is not touched.
3. **Assertions about the base are labels** (§2.3). The alternative is a syntax of first-order
   atoms; it measures the same boundary at a much higher cost in every example.
4. **Kinds of names in the registry** (§2.3, §3.5), as a parameter that is trivial by default.
   Without it a group of contracts cannot be closed before another group uses it.
5. **The decoder is a class in Lantana**, as `InvGS` is today, and an explicit parameter in the
   prototype.
6. **The six companion files of the note.** If they are added to the branch, Phase 1 starts
   from them. If not, Phase 1 proves the flat exchange and the limit again.
7. **Scope after the HeapLang examples.** ToyMach next, because it stores no code and is the
   probe for MachCSL; the budget framework last, because it changes no outcome.

## 9. Risks and open points

- **The trace layer** (§5.3). Neither design is checked. If both fail, the fallback is to keep
  stored records as a yardstick case and report that this layer needs one stratum above the
  base.
- **Instance search for labels.** `Coded` must find formulas for bodies as large as the
  obligation model's. `HasRank` search did comparable work, but it produced a rank, not a term
  of the size of the body.
- **Universes.** A quantifier of the syntax raises the universe of formulas above its domain.
  Assertions about the base absorb the quantifiers that do not scope over a handle or a claim,
  but the worlds of the examples already live in `Type 2`.
- **Claims with semantic parts.** A claim that sits in a label is data. A postcondition or a
  precondition in it must be a formula, which makes claims and formulas mutually recursive.
- **Parametric proofs.** How much of a client's proof must be stated at an arbitrary knowledge
  is the main usability question of §4.2, and no survey could measure it.
- **The closed signature.** One type of claims for all examples of a world is a global
  declaration, as the camera slots of `exG` are. Whether it stays manageable is part of the
  result.

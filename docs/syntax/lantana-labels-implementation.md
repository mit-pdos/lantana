# General label families and a single native encoding for formulas

## Implementation brief for Lantana’s no-step-index prototype

**Target** · [agent/no-step-index-theory](https://github.com/mit-pdos/lantana/tree/agent/no-step-index-theory/no-step-index) · [reviewed source at e3875be](https://github.com/mit-pdos/lantana/tree/e3875be95da5fa1b39d849fd0445e0f8a31a63fe/no-step-index) · Lean 4.34.1

Implement both changes in one migration.

1. **Generalize the model and remove the duplicate native code now.** Let `U` describe the entire label type. Factor the old sum into an optional `WithNative` adapter. In every standard formula world, use `Form` directly and make `invP` and `Encoded.native` select exactly the same label at a fixed rank.
2. **Make extensible formulas the standard way to write stored contracts.** Keep arbitrary label families available to the foundations. Teach library authors to use `Encoded` and extend the shared signature when necessary. Keep ordinary client proofs in `IProp`.

The result should be visible both in what Lean reduces by definition and in the first example a new library author encounters. A generic core that still instantiates the formula world with `WithNative (Form …)` leaves the first change unfinished.

This is a design and migration plan. Lean blocks specify target interfaces and proof shapes, with surrounding section parameters omitted where indicated. They have not been compiled as a patch. Paths beginning with `Model/`, `ProgramLogic/`, `HeapLang/` or `Examples/` are relative to `no-step-index/NoStepIndex/`. Paths beginning with `docs/` are relative to the repository root.

## 1. What changes in a concrete world

Write `X = Carrier B GF r` for the raw predicates on the world below rank `r`. Write `Fm X` for `Form Mask Expr Val S X`. A registry tag records a rank and a raw label. A decoder gives that label a meaning in `IProp` after the world has been built.

| At rank `r` | Current prototype | Target |
|---|---|---|
| Core parameter | `U'` describes extra names | `U` describes all labels |
| General label | `X ⊕ U' X` | `U X` |
| Old sum, when useful | Built into every world | `WithNative U' X = X ⊕ U' X` |
| Native-only world | `X ⊕ PEmpty` | `X` |
| Standard formula world | `X ⊕ Fm X` | `Fm X` |
| Label of `invP N P` | `.inl (repr r P)` | `.native (repr r P)` in a formula world |
| Label of `(Encoded.native P h).handle N` | `.inr (.native (repr r P))` | The same `.native (repr r P)` |

At the active rank the two old labels decode to `P` when `h : Fits r P`. Their tags are still distinct because the registry records data. Off the active rank the two readings can even differ. Section 3 resolves that difference in favor of the native reading.

**Which equalities should hold?** Share the canonical representation of a native leaf. Keep structural equality of raw labels throughout the registry and saved state. For example, a native `emp` and a syntax node for `emp ∗ emp` must still have distinct tags even when their readings coincide at every knowledge. No quotient or normalization by logical equivalence belongs here.

**Compatibility with existing worlds.** Instantiating the new core with `WithNative U'` recovers the old label and ghost component types by reduction and the old decoder equations by cases. Choosing `Form` alone intentionally changes `GF` and therefore can change `Carrier`, `IProp` and the types of claims. Rebuild the examples in their new worlds. Do not assume a transport of previously allocated resources, a bijection of labels, or equality of the two worlds’ knowledge.

## 2. Give the model a complete label family

### 2.1 Change storage and decoding together

Start in [Model/Ghost/Labels.lean](https://github.com/mit-pdos/lantana/blob/e3875be95da5fa1b39d849fd0445e0f8a31a63fe/no-step-index/NoStepIndex/Model/Ghost/Labels.lean). Keep the binder name `U` for the complete family to limit churn in named arguments. Use `U'` for extras only inside the adapter. With the file’s existing universe and section binders, the target is

```lean
abbrev Over (U F : Type w → Type w) (X : Type w) : Type w :=
  F (U X)

abbrev LabelAt (r : I) : Type (max u v) :=
  U (Carrier B GF r)

-- With I explicit, as in the current file
abbrev Label : Type (max u v) :=
  (r : I) × LabelAt B GF U r

def dec (D : (r : I) → LabelAt B GF U r → IProp I B GF) :
    Label I B GF U → IProp I B GF
  | ⟨r, c⟩ => D r c

def Storable (D : (r : I) → LabelAt B GF U r → IProp I B GF)
    (r : I) (P : IProp I B GF) : Prop :=
  ∃ c : LabelAt B GF U r, dec D ⟨r, c⟩ = P
```

`Over` tells the ghost component what it actually stores. Changing only `LabelAt` leaves `Slots` and `Agree` over the old sum. Keep the dependent pair in `Label` so each code still belongs to its rank. Keep `U : Type w → Type w` at the carrier universe. No action on maps, positivity condition on `U`, formula import or knowledge parameter is needed here.

The generic proofs can now use the decoder directly.

- `dec D ⟨r, c⟩ = D r c` by `rfl`. Store that meaning with witness `c`. Replace the generic `storable_name` with this fact.
- `Stratified D` means `∀ r c, Fits (Rank.succ r) (D r c)` for **all** labels. Prove `fits_dec` directly by unpacking the pair. A storable proposition under such a decoder fits one rank up, by rewriting with the witness equation.
- Keep `DecBelow d b` local. It asks for `Fits b (d c)` only when `c.1 < b`. In `DecBelow.dec_of_fits` use the hypothesis on every relevant label. Keep the implication from `Stratified` via `Rank.succ_le_of_lt`. Some clients establish only the local premise.
- `Storable D r P` is exactly membership in the image of `D r`. A family `U X := PEmpty` with its empty decoder is vacuously stratified. It cannot store even `True`, which fits at every rank. This is a useful negative test against accidentally baking native storage back into the core.

### 2.2 Separate the choice of code from the law for reading it

An invariant handle must choose its tag before the client picks a decoder or a candidate knowledge `G`. Give native-capable families one canonical constructor. Put the reading equation in a separate proposition about the decoder. One proposed Lean interface is

```lean
class NativeLabel (U : Type w → Type w) where
  encode : {X : Type w} → X → U X

-- In the decoder section, with U, I, B and GF in scope
class ReadsNative [NativeLabel U]
    (D : (s : I) → LabelAt B GF U s → IProp I B GF) : Prop where
  read : ∀ s (p : Carrier B GF s),
    D s (NativeLabel.encode (U := U) p) = lift s p
```

Use ordinary input parameters for these classes. Preserve `InvIn GF U` with its existing `outParam` so the registry family is inferred from the world. Give each concrete family a single canonical `NativeLabel` instance. The reading law alone makes no promise of injectivity on arbitrary raw predicates. The concrete constructors below are injective by construction.

| Operation | Additional native assumptions |
|---|---|
| `invAt` and its rules, tag agreement, `saved`, `savedProp_alloc` from `Storable` | None |
| Form `invP N P` | `NativeLabel U` and the existing `HasRank P r` |
| `dec_native`, `storable_of_fits` | `NativeLabel U`, `ReadsNative D` and `Fits r P` |
| `invP_alloc`, `invP_acc`, `savedProp_alloc_native` | Both native classes and the existing rank evidence |

Define `invP N P (r := r)` by `invAt N r (NativeLabel.encode (U := U) (repr r P))`. The proof of `dec_native` composes `ReadsNative.read` with `lift_repr hP`. Without `Fits r P` the reading of the representative is only `floor r P`. Keep `D` and `G` out of the definition of the handle. None of these native reading rules needs `Stratified D`.

### 2.3 Provide the two small model instances

For native-only worlds, keep the familiar names `NoNames` and `noNamesDec`. Define `NoNames X := X`, encode by identity, and set `noNamesDec s p := lift s p`. Prove `native_exact : Storable noNamesDec r P ↔ Fits r P` with `fits_lift` and `storable_of_fits`. Replace the old empty-elimination proof. Provide `ReadsNative noNamesDec` by reduction and `Stratified noNamesDec` by weakening `fits_lift` to the successor. Check instance inference through the reducible family, giving `(U := NoNames)` explicitly where needed.

For worlds that combine native labels with an independent type of names, implement the adapter in the model.

```lean
abbrev WithNative (U' : Type w → Type w) (X : Type w) := X ⊕ U' X

def WithNative.extend
    (D : (s : I) → U' (Carrier B GF s) → IProp I B GF) :
    (s : I) → WithNative U' (Carrier B GF s) → IProp I B GF
  | s, .inl p => lift s p
  | s, .inr a => D s a
```

Use `.inl` for `encode`. The two reduction lemmas and `ReadsNative` follow by definition. Lift `Stratified D` by cases using `(fits_lift s p).mono (Rank.le_succ s)` on the left. Put a parallel helper in `Model/InvTower/Below.lean` for local `DecBelow` when only the extra branch has a bound below `b`. Keep the old useful characterization **specialized to this adapter**.

```lean
Storable (WithNative.extend D) r P ↔ Fits r P ∨ ∃ a, D r a = P
```

Keep the name `storable_iff` for this specialized theorem and update its description in the theorem index. Keep `invU` as a convenience for this adapter alone, defined by `invAt N r (.inr a)`. Use explicit `(D := WithNative.extend D)` when applying `invAt_alloc` and `invAt_acc` in these wrappers. Never give the extended registry a competing `InvIn GF U'` instance.

## 3. Make formulas the entire label family

### 3.1 Preserve native storage at every rank

Begin the formula migration in [ProgramLogic/Formula/Syntax.lean](https://github.com/mit-pdos/lantana/blob/e3875be95da5fa1b39d849fd0445e0f8a31a63fe/no-step-index/NoStepIndex/ProgramLogic/Formula/Syntax.lean). Use `U := Form Mask Expr Val S` directly. Install `NativeLabel` with `encode := Form.native` in the formula layer, at the same universe as the existing `Level` parameters. Preserve the current `Form` constructors, `Claim`, `Level.eval` and the dependent test in `Level.interp`.

A level `L` is active at one rank `r`. Its decoder chooses `L.eval G` there and `L.rest s` at `s ≠ r`. The existing `eval` equation already gives the desired native reading at `r`. The old `fits_rest` only bounds support. It permits `False` as the meaning of every off-rank formula.

For a witness, take a ground level at natural rank 1 and `p := repr 0 iprop(True)`. The old outer `.inl p` at rank 0 reads as `True`, while `.inr (.native p)` reads as `False`. Rank 0 is in the domain of that level. Simply deleting the outer sum would break the native rule for a lower-rank invariant.

**Native decoding law.** Add this field to `Level` next to `fits_rest` and prove the following theorem.

```lean
-- Field of Level
rest_native : ∀ s (p : Carrier B GF s), rest s (.native p) = lift s p

-- In the existing Level section
theorem Level.interp_native (G : Know) (s : I) (p : Carrier B GF s) :
    L.interp G s (.native p) = lift s p := by
  by_cases h : s = r
  · subst s
    exact (L.interp_self G (.native p)).trans rfl
  · exact (L.interp_of_ne G h (.native p)).trans (L.rest_native s p)
```

Install `ReadsNative (L.interp G)` from this theorem for **every** `G`. In contrast, `Level.stratified` still requires `FitsAll (Rank.succ r) G` because of call leaves. Keep these two facts independent.

Use one shared fallback with a support lemma. Place it where both ground and imported levels can use it.

```lean
def defaultRest (s : I) : Form Mask Expr Val S (Carrier B GF s) → IProp I B GF
  | .native p => lift s p
  | .call ..  => iprop(False)
  | .node ..  => iprop(False)
```

Prove `Fits (Rank.succ s) (defaultRest s q)` by cases, using `fits_lift` weakened to the successor or `fits_false`. Apply this fallback only where the constructor previously supplied a constant `False`.

| Constructor or proof | Required change |
|---|---|
| `Level.ground` in `ProgramLogic/Formula/Invariants.lean` | Set `rest := defaultRest`, prove `rest_native` by reduction and use the fallback support lemma. Ground levels can be above rank zero. |
| `Level.above L J H hr` in `ProgramLogic/Formula/Import.lean` | If `s < Rank.succ r` for the lower rank `r`, continue to copy `L.interp (L.known J) s q` for **every** formula. Otherwise use `defaultRest s q`. Prove `rest_native` by splitting on the test and using `interp_native` or reduction. |
| `Level.above_above` | Update the explicit `show` that currently spells out `else iprop(False)`. Keep `Above.rest` for every lower formula, strict rank increase, mask extension and all `J` hypotheses. |
| `Level.promote`, `Level.subWorld`, `ExactMasks.project` | Preserve promotion through the native representative, pointwise agreement below the old bound, and mask projection. Record updates inherit the new field. |

In particular, importing rank 0 into rank 2 leaves rank 1 outside the copied region. Its native leaves must still read by `lift`. The fallback does not evaluate arbitrary rank-1 operations or rank-1 calls using the rank-2 knowledge.

### 3.2 Route formula handles straight to the registry

In `ProgramLogic/Formula/Invariants.lean` replace `invU N r p` with `invAt N r p`. Reprove `Level.inv_acc` and `Level.inv_alloc_self` with `invAt_acc` and `invAt_alloc` at `D := L.interp G`, rewriting the body with `L.interp_self G p`. `invAt_alloc` already allows the provisional handle. Derive ordinary `Level.inv_alloc` by ignoring that handle with `wand_intro sep_elim_left`.

Define `Encoded.handle` as `invAt N r p.form`. Set `handlesAlgebra.run N kids _ := invAt N.down r (kids ⟨⟩)`, retaining its dependence on the child’s **syntax**. Leave `Encoded.native` in `ProgramLogic/Formula/Code.lean` as the existing `.native (repr r P)` with its `lift_repr` proof. Keep `Level.claims.dec G := dec (L.interp G)` in `ProgramLogic/Formula/Formula.lean`.

The key public regression is an equality of handles. Put a lemma like this alongside `Encoded.handle`, with the file’s existing environment and `L` active at `r`.

```lean
example (P : IProp I B GF) [HasRank P r] (N : Name → Prop) :
    (Encoded.native (L := L) P (HasRank.fits (r := r))).handle N =
      invP N P (r := r) := rfl
```

Also check raw label equality by reduction before applying `invAt`. Fix the same `r` on both sides. `HasRank` supplies an upper bound, and different valid bounds may select different cells. A proof that the two bodies merely entail each other would miss the duplication.

## 4. Migrate the dependencies in order

### 4.1 Model and program logic

| Files | Implementation work |
|---|---|
| `Model/Ghost/Saved.lean` | Use the new `Over U SavedF` and `Over U (SavedPredF A)`. Keep `saved` and `savedFam` as agreements on raw data. Preserve `savedProp` and `savedPred` as existential presentations. Restrict extra assumptions to native conveniences. |
| `Model/InvTower/Registry.lean` | Retain `InvIn.refl`, product inference, rank admission, `tagAt`, `World.tagPoint`, initialization and soundness over the whole family. The abstract `Model/Inv/Registry.lean` already works over an arbitrary label type. |
| `Model/InvTower/Below.lean` and `WorldOrder.lean` | Remove generic sum cases. In `decAgree_dec_of_subset` use `admits_iff` to obtain the rank bound and finish with `h s hs x` for the whole label. Preserve `DecAgree` as logical equivalence on admitted labels. |
| `Model/InvTower/Invariants.lean` | Keep `invAt` and its dependent, open and self-allocation rules fully generic. Apply §2.2 to `invP`. Retain `floor_invAt` and `not_fits_invAt`. |
| `Model/Combined/Support.lean` | Pass whole codes to `two_routes`. After `have h := fits_known hV`, finish with `⟨⟨code, hD _ h⟩, hF _ h⟩`. The second conjunct is `Fits (Rank.succ r) (F K)`. Derive actual native storage there separately with `storable_of_fits` when the decoder supports it. |
| `ProgramLogic/Combined/AtLevel.lean`, `ProgramLogic/Ranks/WeakestPre.lean`, `HeapLang/Adequacy.lean` | Check all label and decoder parameters under the new meaning of `U`. Recheck the native-only adequacy specialization. Keep the knowledge construction, WP judgments, call guard and adequacy statements independent of the choice of formula syntax. |

### 4.2 Examples and library boundaries

Use the following cases to decide what each client actually needs. Avoid a global substitution on `.inl` or `.inr`. They also occur in disjunctions, ordinary sums and the registry’s internal resources.

- **Raw storage only.** In `Examples/Model/Foundations/Storage.lean` use `SelfU` itself for the self-referential saved label. Store `u` directly and update the dependent allocation witness. `StoredUpdate.lean` can likewise use `SlotLabel` directly. Neither example needs formula imports.
- **Both raw and native storage.** In `Examples/ProgramLogic/Foundations/CallbackTower.lean` use `WithNative CellU` for *both* the registry and the named saved component. Keep the cell-specific decoder small and extend it once at the world boundary. Use `.inr l` for its cell witness, including in `two_routes`, and retain native storage of the client’s private package one rank up. In `CallbackDecoder.lean` lift the equality of the two extra decoders through `WithNative.extend` and `dec`. Preserve `same_tasks` and the local `DecBelow` proof.
- **Generic native clients.** Review `Examples/Model/Ghost/{BaseNames,Saved,Worlds}.lean` and `Examples/ProgramLogic/Basics/{Nested,OrdinalHeap}.lean`. Add native assumptions only to declarations that use them. In `Examples/ProgramLogic/Knowledge/HiddenLibrary.lean` the old arbitrary decoder on an empty extra family was harmless. A variable decoder on the new `NoNames` must satisfy `ReadsNative` or be specialized to `noNamesDec`.
- **Independently verified reader.** `Examples/ProgramLogic/Formula/PrivateReader.lean` should import no formula theory. Require `NativeLabel T` for `cellInv` and `ReadsNative D` for allocation and `read`. In `ImportReader.lean` instantiate it at `level.interp G` for every `G`. Preserve the second route through `Level.Above` and `SubWorld` to the higher level. Keep `known_of_cellInv` and `main_result`. This test rules out an `invP` API tied to the sum adapter.
- **Formula clients.** Check `Examples/ProgramLogic/Formula/{World,Link}.lean`. Existing `Over U RegF` applications with `U := Form …` may already have the right spelling. Update `PlainNotKnownTask.lean`, `NoSameRankImport.lean` and `NoRewriteUnderHandle.lean` to use direct labels, including point worlds and raw `claims.dec` arguments. Drop `Sum.inr.inj` from the tag proof and use the raw equality obtained from `eq_of_tagAt_holds_point`.
- **Independent backends.** Keep `Examples/ProgramLogic/Knowledge/{StoredTask,KnotFactorial}.lean` and `Examples/ProgramLogic/Modules/Mailbox.lean` as low-level examples with their own proof objectives. Their codes can be direct raw labels where no native branch is used. Preserve measured total claims and the ranks-only mailbox comparison. Do not silently replace those results with partial-correctness proofs in the formula layer.

## 5. Make the formula route the normal development strategy

### 5.1 Use the queue as the worked example

A task is a claim, and the queue invariant contains a call leaf for each queued task. No new label type is required.

Follow [Examples/ProgramLogic/Modules/Queue.lean](https://github.com/mit-pdos/lantana/blob/e3875be95da5fa1b39d849fd0445e0f8a31a63fe/no-step-index/NoStepIndex/Examples/ProgramLogic/Modules/Queue.lean). At rank zero, `task f a` is the claim about running `f a`. Its reading at a candidate knowledge is `G (task f a)`. The library composes `elementCode`, `contentCode` and `bodyCode` with existing constructors. The structure of `Encoded L` explains why that suffices.

```lean
-- Fm is the formula type of L. Know is its Claim → IProp family.
form : Fm
pred : Know → IProp I B GF
read : ∀ G, L.eval G form = pred G
```

For `p := bodyCode l c` the desired layout equation follows in two steps.

```lean
claims.dec G ⟨0, p.form⟩ = level.eval G p.form   -- level.interp_self G _
level.eval G p.form = body l c G                -- p.read G
```

This is the entire decoding argument. The points-to assertions are native leaves. Each `Encoded.call` reads its claim at `G`. The library can use `.stated` to expose the familiar BI expression. The proof of task admission remains a separate program proof. At `K := level.known ∅` the public task assertion is `K (task f a)`. A known claim runs by `Level.run`. Constructing its formula gives no general conversion from an arbitrary plain WP into that claim.

Migrate the supporting library from the bottom up, under `Examples/ProgramLogic/Modules/`.

1. In `QueueLibrary/Lock.lean` generalize `Access.of_invU` and `lockInvU_alloc` to an arbitrary `x : LabelAt B GF U r` with `d ⟨r, x⟩ = lockBody c P` and handle `invAt N r x`. Rename the helpers to reflect `invAt`. Keep `d` arbitrary and preserve the lock’s independence from formulas and knowledge.
2. In `QueueLibrary/TaskQueue.lean` thread that whole label through allocation, put, take, the layout, running and initialization. In `Layout.read` retain `∀ G, A.Global S ∅ G → …` and change only the code argument from `⟨r, .inr u⟩` to `⟨r, x⟩`. Use `invAt` consistently, including in the coinduction invariant.
3. In `Queue.lean` instantiate `x` with `(bodyCode l c).form`. Keep the existing composition of `interp_self` and `read` and the handle `(bodyCode l c).handle N`. Preserve `QueueRegistration.groupRegistration`, the general contracts, the facade and the ordinary application proof. No new label or decoder arguments should appear in those client-facing contracts.

### 5.2 Give library authors a concrete extension path

| What the author needs | Recommended path | Example under `Examples/ProgramLogic/` |
|---|---|---|
| Ordinary program reasoning or a fitting invariant body | Work in `IProp`, use `invP` and native saved propositions | `Formula/PrivateReader.lean` |
| A native assertion inside a code | `Encoded.native P h` | `Formula/ImportReader.lean` |
| A same-rank claim in a stored contract | `Encoded.call` with the existing logical constructors and `.stated` | `Formula/World.lean`, `Modules/Queue.lean` |
| A finite family or recursive data structure | Build codes by structural recursion | `Formula/CellList.lean` |
| A missing operation or binder type | Install a fragment or extend binder codes, and provide smart constructors | `Formula/Link.lean` |

A reusable fragment specifies `Op` and `Pos`. Its `Algebra.run` receives the operation, child syntax and child meanings. Prove `Algebra.fits` once, install via `FragmentIn` and `AlgebraIn`, then expose a constructor using `Encoded.node` and a lemma for its meaning via `Level.reduce` or `Encoded.read`. Supply the movement lemmas required by any registration or replacement rule the client uses. Choose one installation for shared handles. Two slots can carry equal operations with distinct raw codes.

Keep the library parametric in the installed fragments it uses. The final assembly chooses the signature and algebras. `Formula/Client.lean` and `Formula/Link.lean` should still verify one client at two assemblies by instantiation. This is the relevant modularity test.

**Future reference only.** A knowledge-parameterized raw decoder can inspect arbitrary claims of `G`. Today a fragment obtains knowledge through its children, in particular call leaves. This difference leaves room for decoders whose dependence on the final claim language is hard to express with the current syntax. If a concrete use case requires it, revisit passing `G` to `Algebra.run` with a corresponding support premise and revised reduction laws. Leave `Algebra` and its interface unchanged in this migration. No universal expressiveness theorem is assumed.

### 5.3 Change what the documentation recommends

- In `no-step-index/README.md`, update the opening description of storage, “Main theorems”, “Using the logic” and “Limits”. Lead with native proofs, then `Encoded`, then extension by fragments. Use the queue for the same-rank case.
- In `docs/two-foundations.md`, revise §§2, 4 and 5. Give the generic image definition of storage, the optional native law, the sum-specific characterization and the formula instance in that order. Explain why `two_routes` needs a separate native capability to turn its second conclusion into storage.
- In `docs/consistent-knowledge.md`, align the callback and support discussion with the extended decoder. In `docs/no-step-index-review-guide.md`, update file descriptions and reading order. Mark custom families as demonstrations of independence, limits or specialized backends. Preserve those examples’ stated proof objectives.
- Update module comments as well as code. Distinguish a registry **name** `(r, i)`, a stored **label** `x`, a formula constructor and a ghost name `γ`. Remove claims that all labels are a fixed sum, native storage works for any decoder, or every off-rank formula defaults to `False`.

Suggested short wording for the user guide follows.

> Write program proofs in `IProp`. Use `invP` for a body that fits at its storage rank. When a stored contract refers to claims of that same rank, build its code with `Encoded`. The code carries a proof of what it means at every knowledge. In a formula world `invP` and `Encoded.native` use the same native label. If a reusable operation is missing, extend the signature and package its reading rule once. The underlying model accepts other label families for foundational constructions and specialized backends.

## 6. Acceptance criteria

Add checked Lean examples or named lemmas to the existing relevant modules. The package must exercise all of the following.

| Check | Expected result |
|---|---|
| Generality | An empty complete family has a stratified decoder and cannot store `True`. A nonempty raw-only family supports allocation and agreement with no native instance. |
| Sum adapter | `LabelAt B GF (WithNative U') r` and the corresponding `Over` reduce to their old types by `rfl`. Both readings, local support and the specialized `storable_iff` hold. |
| Native-only worlds | `native_exact`, saved-proposition nesting, rank inference and product-world registry inference still work. Preserve `defaultHandle_ne_weakenedHandle`. |
| Formula representation | `LabelAt B GF (Form Mask Expr Val S) r` reduces to `Form Mask Expr Val S (Carrier B GF r)`. Check direct `Over` reduction for registry and saved storage, the raw native code equality, and the fixed-rank handle equality from §3.2. |
| Native readings | Test arbitrary `G` at the active rank, ground rank 1 reading rank 0, and a 0-to-2 import reading rank 1. Use `repr s True` to expose a spurious `False`. Check that non-native fallback codes still read `False` and copied lower codes retain their original readings. |
| Positive integration | Preserve `CallbackDecoder.same_tasks`, `ImportReader.main_result`, `Link.exchange_safe`, `Link.safety`, `QueueLink.scheduleExchange` and both `QueueLink.application_safe` and `MailboxLink.application_safe`. |
| Negative integration | Preserve `NoRewriteUnderHandle.equal_reading_distinct_tags`, `NoSameRankImport.not_subWorld_top` and `PlainNotKnownTask.not_isTask_of_closedWp`. Check `ExactMasks` and the rank limits on handles and saved receipts. |

From the repository root, run the focused builds as each group stabilizes. Then refresh the review guide and run the full checks.

```bash
cd no-step-index
lake build NoStepIndex.Model.InvTower.WorldOrder NoStepIndex.Model.Ghost.Saved
lake build NoStepIndex.ProgramLogic.Formula.Import NoStepIndex.Theory
lake build NoStepIndex.Examples.ProgramLogic.Formula.ImportReader \
  NoStepIndex.Examples.ProgramLogic.Modules.QueueLink
python3 scripts/check-guide.py --fix
scripts/check-all.sh
lake env lean ../docs/total-correctness-calls/TotalCalls.lean
```

`check-guide.py --fix` updates the guide’s counts. Edit descriptions, any new file rows and counts quoted elsewhere manually. Keep `NoStepIndex.lean` and `NoStepIndex/Theory.lean` imports complete. If theorem names change, synchronize the README’s main theorem list with `scripts/Axioms.lean`. Review the exact lint expectations in `scripts/LintAll.lean` and `scripts/naming-allow.txt`. Preserve the dependency checks in `scripts/check-layers.py`. The last Lean invocation checks a downstream total-correctness example outside the default build.

**Completion report.** Give the changed public signatures, the names of the new regression lemmas, the full check results and a short reason for each remaining custom family. Confirm that the standard formula worlds store `Form` directly and that ordinary users encounter `Encoded` before the low-level label interface.

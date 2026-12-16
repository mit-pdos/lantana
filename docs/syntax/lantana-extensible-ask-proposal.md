# Extensible claims for Lantana’s no-step-index prototype

**Implementation proposal for [`agent/no-step-index-theory`][branch] · 16 December 2026**

Target the standalone **`no-step-index/`** package. This proposal uses [`bd5cb897`][baseline] as its source baseline. The Lantana port follows after this prototype is reviewed. Leave the port, the top-level Lantana implementation and its clients unchanged in this pass.

## Decision

Give `Form` two open signatures. Libraries use `node` to add ways of **building an assertion** and `ask` to add kinds of **claims justified by knowledge**. Reuse `Fragment`, `Signature` and `FragmentIn` for both. Move the current WP-specific `call` into a library. Implement a second, independently defined library for masked fancy updates. A client should be able to combine them without modifying either library.

Keep one interpretation of labels and one construction of knowledge per assembled theory at a rank. The proposal changes the formula layer and its adapters. It requires no change to the mathematical definition of knowledge, the stratified resource model, or the guarded WP closing theorem.

**The central proof obligation** is to derive an ordinary WP from the WP portion of the joint knowledge. Section 6 gives the derivation. The useful fact about that portion is consistency. It need not be the result of constructing knowledge a second time.

The Lean blocks below are schematic interfaces and proof targets. They abbreviate universe arguments, implicit instances and namespaces. They have not been typechecked. Links refer to existing source, while declarations marked as proposed are implementation work.

### How to use this document

| When working on | Read |
|---|---|
| The meaning of the change | [§1](#1-start-with-an-invariant) and [§2](#2-boundaries-of-the-design) |
| Syntax, instances and smart constructors | [§3](#3-the-syntax-and-its-lean-representation) and [§4](#4-reading-formulas-and-building-codes) |
| Validity, support and generic proof rules | [§5](#5-extensible-validity-and-the-two-foundations) |
| WP adapter and existing APIs | [§6](#6-recover-the-existing-wp-interface) and [§7](#7-rules-that-make-the-adapter-usable) |
| Independent update fragment and integration proof | [§8](#8-an-independent-authors-fragment) and [§9](#9-integration-test-with-real-resources) |
| Replacement, imports, queue clients and compatibility | [§10](#10-migrating-the-existing-development) |
| File plan, sequencing and acceptance checks | [§11](#11-file-plan-and-implementation-order) and [§12](#12-acceptance-criteria-and-later-port) |

## 1. Start with an invariant

Consider the callback cell in [`Formula/Client.lean`][client]. Here is its intended meaning, omitting a quantifier over `Unit`.

```text
c(f)       = the claim that f () runs at the full mask and returns True
cell(ℓ)    = ∃ f, native(ℓ ↦ f) ∗ □ askWP(c(f))
read G cell(ℓ) = ∃ f, ℓ ↦ f ∗ □ G(ιwp(c(f)))
```

The cell formula is a label. The WP claim is one part of the formula. The map `ιwp` puts a local WP claim into the set of all claim keys in this world. At a candidate knowledge `G`, opening the invariant gives the points-to assertion and a persistent copy of the corresponding assertion in `G`. Writing `askWP(c)` constructs a description of a resource. One still has to **prove** the resource to allocate or close the invariant.

Now suppose another library offers a stored update whose result is a known callback.

```text
u(f)       = the claim of an update from E to E that yields askWP(c(f))
delayed(ℓ) = ∃ f, native(ℓ ↦ f) ∗ □ askUpdate(u(f))
read G delayed(ℓ) = ∃ f, ℓ ↦ f ∗ □ G(ιupd(u(f)))
```

At the final knowledge `K`, after the invariant is closed and mask `E` restored, the client uses two rules.

```text
K(ιupd(u(f)))  ⊢  |={E}=>[d_K] K(ιwp(c(f)))
K(ιwp(c(f)))   ⊢  WP[d_K,J] f () @ E {{ _, True }}
```

Here `d_K` is the common decoder, and `J` is the ambient call specification of the WP library. The first rule follows from update validity. The second needs WP closing. Both run in the same world. A complete test in §9 constructs the resources needed for such nesting. In general, a linear update resource cannot simply be boxed. The test avoids assuming persistence.

The same reading discipline should remain familiar to an Iris user. Ordinary connectives reduce to the corresponding BI operations. Native propositions still use the rank’s representation and lift. Only an explicit `ask` consults the candidate knowledge.

## 2. Boundaries of the design

### 2.1 Four types worth keeping separate

Fix a rank `r`, put `b = Rank.succ r`, and write `D = below b` for the domain of names. Below, `IProp` abbreviates the proposition type of the chosen world.

| Name | Simplified type | Purpose |
|---|---|---|
| `X` | `Carrier B GF r` | Raw propositions about the part of the world below `r` |
| `Fm` | `Form S A X` | All formula labels of rank `r`, including native leaves and composites |
| `Key` | `Claim S A X` | One selected claim slot, operation and its raw formula children |
| `Know` | `Key → IProp` | Candidate interpretations of claims |

A registry label is a rank paired with a formula at that rank. At the selected rank, `d_G ⟨r,p⟩ = L.eval G p`. At other ranks `L.rest` supplies the interpretation. The arbitrary family `LabelAt r = U (Carrier B GF r)` in [the model][labels] stays intact. The formula world instantiates `U := Form S A`.

The map `G` assigns assertions to the claims. The map `L.eval G : Fm → IProp` gives the meaning of *all formulas*. This is like extending a valuation of propositional variables to an interpretation of formulas. The difference is that a claim key can carry entire subformulas, such as a postcondition.

### 2.2 Why the two operations have different meanings

| | `node` | `ask` |
|---|---|---|
| Input supplied by a library | An operation and its child positions | An operation and its child positions |
| What happens during reading | The algebra receives the raw children and their readings | The reader assembles a key and returns `G key` |
| What the library defines | How to evaluate the connective | What makes a claim valid at `G` |
| Local law to export | `eval G (put o k) = algebra.run o k (eval G ∘ k)` | `valid G (inject a) = judgment.valid inject G a` |
| Proof needed to use the result | The ordinary BI rule | Consistency plus any judgment-specific closing proof |

The existing [`Algebra.run`][syntax] deliberately has no `G` argument. If we simply deleted `call`, structural induction would make all readings independent of `G`. The generic `ask` supplies exactly the missing lookup. Keep ordinary algebras independent of `G`. Adding a judgment does not require adding a new branch to `eval`.

### 2.3 Why ordinary connectives stay structural

For an arbitrary validity operator `V`, the foundation gives `K ≤ V K`. Equality need not hold. If every formula received an independent knowledge entry, even simple logical equations could fail. On Booleans take keys `a,b` and define `V G a = false` and `V G b = ¬G a`. Both `⊤ = (true,true)` and `V ⊤ = (false,false)` are generated. Their presence forces `K = (false,false)`, while `¬K a = true`. So `K b` cannot be the structural interpretation of negation.

Keep `eval G (p -∗ q) = eval G p -∗ eval G q` for the installed logical connective at **every** `G`. A user wanting knowledge indexed by a whole formula can add a one-child `holds` fragment (§8.3).

## 3. The syntax and its Lean representation

### 3.1 Reuse the common shape

Retain [the current definitions][syntaxroot] of `Fragment.{x}` with `Op : Type x` and `Pos : Op → Type x → Type x`, and `Signature.{x}` with `Slot : Type` and `part : Slot → Fragment.{x}`. The two signatures are independent values of this same type.

```lean
inductive Form (S A : Signature.{x}) (X : Type x) : Type x where
  | native (p : X)
  | ask (i : A.Slot) (o : (A.part i).Op)
      (kids : (A.part i).Pos o X → Form S A X)
  | node (i : S.Slot) (o : (S.part i).Op)
      (kids : (S.part i).Pos o X → Form S A X)

structure Args (F : Fragment.{x}) (X Y : Type x) : Type x where
  op   : F.Op
  kids : F.Pos op X → Y

abbrev Claim (S A : Signature.{x}) (X : Type x) : Type x :=
  Σ i : A.Slot, Args (A.part i) X (Form S A X)
```

Define `Form` first, using direct constructor arguments. Define `Claim` afterward. This avoids a mutual inductive definition and keeps Lean’s positivity check simple. The recursive occurrence is the **codomain** of the children function. `Pos` depends on the operation and carrier, with no occurrence of the recursively defined syntax.

At the chosen level use the following abbreviations, with the ambient parameters implicit.

```lean
Fm       := Form S A X
Local F  := Args F X Fm
Key      := Claim S A X
Know     := Key → IProp
PredK    := Know → IProp
```

The name `Local F` here means the keys contributed by a particular fragment. The stored children remain full formulas over **both** signatures. This is how a WP postcondition can contain a stored update, and an update postcondition can contain a WP.

### 3.2 Universe and dependency constraints

- Keep `Form S A : Type x → Type x`. The signatures themselves may live in `Type (x+1)`. They are parameters fixed before building the tower. The stored data, including operation codes and positions, must fit in `Type x`.
- In a generic model-level file one can use `I : Type u`, `B : Type v` and `x = max u v`. At the existing WP specialization retain `B : Type (max v l)`, `Expr Val : Type l`, `Mask : Type u` and `x = max u v l`. Specify universe arguments where inference stalls. Update explicit universes in the binder library and examples.
- Do not put `IProp` of the completed world, `Know`, `Encoded`, the completed `Form` type itself, or a semantic function on that world into an operation code. A postcondition belongs in `kids`. The signature is chosen before `GF := Over (Form S A) RegF` and `IProp` exist.
- Use `ULift` where data live in a smaller universe. In the HeapLang examples `Mask : Type 1` while `Exp Val : Type`. A position type written simply as `Val` may fail to elaborate. Test this world early.
- Keep the CRIS-inspired binder codes and `TyOps`. A single formula type over a carrier suffices, with no new hierarchy of syntactic levels.

### 3.3 Local injections and coherent instances

Reuse [`FragmentIn F S`][member] for `node` and `FragmentIn F A` for `ask`. It contains a slot and an equality `F = A.part slot`. Implement these helpers once.

```lean
Claim.inject [h : FragmentIn F A] : Local F → Key
Form.ofClaim : Key → Fm
Form.askIn [h : FragmentIn F A] (a : Local F) : Fm :=
  Form.ofClaim (Claim.inject a)
```

For `inject` eliminate the membership equality as `Form.put` does, then return `⟨i, a⟩`. For `ofClaim` unpack the dependent pair and build `.ask i a.op a.kids`. Supply an injection lemma for a fixed witness and a disjointness lemma for distinct slots. Keep transports inside these helpers. A concrete `⟨i,rfl⟩` instance should compute.

`FragmentIn` carries data. Two equal shapes in two slots can have different meanings. Use nominal operation types for unrelated extensions with the same shape. When two installations of the same fragment are intentional, pass a witness explicitly or use a tagged wrapper. The injection used by the syntax, judgment, and execution rule must be the same. Do not rely on typeclass search to choose between competing instances.

## 4. Reading formulas and building codes

### 4.1 Keep a level independent of the judgments it will host

Build the data in this order.

1. Choose `S` and `A`. Form the label family, ghost functor, tower, carriers and `IProp`.
2. Build a **level** `L` with algebras for `S` and readings for other ranks. It can already evaluate any formula at any candidate `G`.
3. Define the judgments of `A` using that level. Assemble them into a **theory** `T` over `L`. It defines `V` and `K`.
4. Supply support proofs and judgment-specific derived rules. Instantiate at the selected level and ambient parameters.

The ordering matters. A WP judgment needs `L.eval` and `L.dec` to define its validity. Neither operation can require the completed theory. In particular, define `L.dec G := dec (L.interp G)` in the common layer and replace uses of `L.claims.dec G` there.

```lean
def Level.eval (L : Level S A B GF r) (G : Know) : Fm → IProp
  | .native p      => lift r p
  | .ask i o kids  => G ⟨i, ⟨o, kids⟩⟩
  | .node i o kids => (L.algebra i).run o kids
                         (fun j => L.eval G (kids j))
```

An `ask` is a leaf of *evaluation*, even when it has children in the syntax. The operation and raw children identify the claim. Its judgment decides how to use or interpret each child later. In particular, two syntactically different postconditions need not identify the same claim even if their readings agree.

Keep `L.domain = below (Rank.succ r)`. Preserve `interp_self`, `interp_of_ne`, `interp_native`, `ReadsNative` and the `defaultRest` policy for other ranks. In `defaultRest` a native leaf lifts and an `ask` or `node` reads as `False`. An upper level may override this policy to import a lower one.

Move code-specific mask interpretation into a reusable parameter for judgments that need masks.

```lean
structure MaskMap (r : I) (M : Type u) where
  read   : M → NSet (IName I)
  subset : ∀ E, NSet.Subset (read E) (below (Rank.succ r))
```

Reuse `MaskAt r` and `MaskAt.full` for the ground instance. An assembly can supply one map to both WP and updates. Keep the code type fixed across ranks in one tower. An upper level may interpret the same lower mask codes differently. A mask-free theory needs no such parameter.

### 4.2 Preserve the existing proof-carrying interface

Keep [`Encoded L`][encoded] with its three fields.

```lean
structure Encoded (L : Level ...) where
  form : Fm
  pred : Know → IProp
  read : ∀ G, L.eval G form = pred G
```

Implement `Encoded.askKey k` with `form := Form.ofClaim k` and `pred G := G k`. Prove its reading by cases on `k`. Add a fragment-indexed `Encoded.ask` that constructs `k` from a local operation and the `.form` fields of its encoded children. Its reduction law should be as easy to use as `Encoded.node_pred`.

```text
(Encoded.ask o p).pred G =
  G (Claim.inject ⟨o, fun j => (p j).form⟩)
```

This requires membership in `A` only. A judgment installation is needed to *justify or use* the key. Preserve `native`, `node`, `stated`, `Encoded.read` and the existing local law `Level.reduce`. Keep `Encoded.handle`, `handle_acc`, `handle_alloc` and `handle_alloc_self` generic over `G`. They only require the [invariant interpretation][invariants]. Provide a WP library wrapper `Encoded.call` so established examples still read like callback proofs.

The user’s ordinary heap facts, resources and proof-mode goals should remain native `IProp`. A user supplying a callback should see a call code, its pre-existing proof rules and its postcondition. The user should never have to construct a dependent slot pair, transport a fragment equality, or unfold `Generated` just to use a library.

## 5. Extensible validity and the two foundations

### 5.1 Let each judgment see its own injection

A WP judgment needs to know which keys it may invoke provisionally. If two slots have the same shape, guessing the slot from the shape alone is ambiguous. Pass the current slot’s injection explicitly to the semantic function.

```lean
structure Judgment (L : Level ...) (F : Fragment.{x}) where
  valid : (Local F → Key) → Know → Local F → IProp

structure Theory (L : Level ...) where
  rule : (i : A.Slot) → Judgment L (A.part i)

def Theory.valid (T : Theory L) (G : Know) : Key → IProp
  | ⟨i, a⟩ => (T.rule i).valid (fun z => ⟨i, z⟩) G a

abbrev Theory.Global (T : Theory L) (G : Know) :=
  Lattice.Generated T.valid G

def Theory.known (T : Theory L) : Know :=
  Lattice.known T.valid
```

Only validity authors see the injection argument. A judgment using no provisional licence can ignore it. Ordinary `Algebra.run` still sees only its operation, child syntax and child readings. The generic dispatch does not inspect the judgment’s kind. All parameters such as the ambient interface `J` or mask map are bound when building the relevant rule. Changing `J` can change `T.valid` and `T.known`. Preserve this dependency in APIs and instances.

Provide a local installation law, using the same membership witness `h` throughout.

```lean
class JudgmentIn (T : Theory L) {F : Fragment} [h : FragmentIn F A]
    (j : Judgment L F) : Prop where
  agrees : ∀ G a,
    T.valid G (inject_h a) = j.valid inject_h G a
```

Here `inject_h` means `Claim.inject` with `h` explicit. The displayed pointwise equation suffices. Alternatively, store equality of transported judgment records as in [`AlgebraIn`][algebra] and derive this law once. Expose a theorem `Theory.valid_inject` either way. Provide a convenient installation class per library that bundles membership and its semantic law, following `Connectives` or `Handles`. Avoid a rule that silently installs judgments for all fragments of a given shape.

### 5.2 Construct one knowledge for the entire assembly

Write `V = T.valid` and `K = T.known`. Generated families are closed under `V` and arbitrary meets, including the empty meet `⊤`. The family `K` is their meet. It is generated, so `V K` is generated and `K ≤ V K`. This is [the existing consistency proof][know]. It applies to the dependent sum of claim keys without any monotonicity hypothesis.

The following are the facts the adapter needs. The order is pointwise entailment.

| Fact | Source | Use |
|---|---|---|
| `Generated V K` | `Lattice.generated_known` | Instantiate a uniform proof at the final knowledge |
| `K c ⊢ G c` for generated `G` | `hG.known_le c` | Carry a proved claim into a candidate |
| `K c ⊢ V G c` for generated `G` | `hG.known_le_apply c` | Reuse a proved claim’s validity, including in consequence proofs |
| `K c ⊢ V K c` | `Lattice.known_consistent` | Eliminate at the final knowledge |

**Generated does not imply consistent.** There is no rule `G c ⊢ V G c` for arbitrary generated `G`. Similarly, a single proof of `V K c` generally cannot deposit `K c`. These distinctions matter most when a judgment mentions another judgment in its children.

For `ι : Local F → Key` and an installed judgment `j`, derive the following local proof rules by rewriting the dispatch law.

```text
Introduction
  (∀ G, Generated V G → P ⊢ j.valid ι G a)
  ─────────────────────────────────────────
  P ⊢ K (ι a)

Introduction with a recursive hypothesis
  (∀ G, Generated V G → (P ⊢ G (ι a)) → P ⊢ j.valid ι G a)
  ─────────────────────────────────────────────────────────
  P ⊢ K (ι a)

Use
  K (ι a) ⊢ j.valid ι K a
```

Use [`NoStepIndex.known_intro`, `known_fix` and `known_coind_map`][biknow]. For a family `P : Index → IProp` mapped by `k : Index → Key`, the coinduction hypothesis is `∀ i, P i ⊢ G (k i)` and each obligation is `P i ⊢ V G (k i)`. The map may select different slots at different indices. All obligations refer to the same `G`. The proof does not assume provisional elimination of another judgment.

### 5.3 Keep support as a separately supplied theorem

The semantic contract of any fragment used in a stratified assembly includes support. Represent this contract separately from its raw validity function so that ordinary WP rules remain available under their existing assumptions. In particular, the current theory defines `known` for arbitrary `J` and asks for `J.FitsAt b` only in support results.

```lean
def Judgment.Supported (j : Judgment L F) (ι : Local F → Key) : Prop :=
  ∀ G, FitsAll b G → ∀ a, Fits b (j.valid ι G a)

class Theory.Supported (T : Theory L) : Prop where
  slot : ∀ i, (T.rule i).Supported (fun a => ⟨i, a⟩)
```

The implementation can infer `b` from `L`. A supplied library usually proves its support lemma for every `ι`. An assembly proves `slot` by cases on its slots. Expose the following chain.

1. `Level.fits_eval hG p` by structural induction. Native leaves use `fits_lift` and rank weakening. An `ask` uses `hG key` directly. A `node` uses `Algebra.fits` on the induction hypotheses.
2. `Level.stratified hG` by splitting the active rank and other ranks. This gives the support for world satisfaction required by updates and WP.
3. `Theory.fits_valid hG : FitsAll b (T.valid G)` by unpacking the key and applying `slot`.
4. `Theory.fits_global` and `Theory.fits_known` from [`fits_generated` and `fits_known`][support] with the result of step 3. Restore the instance for `Stratified (L.interp T.known)` used by rank inference.

This ordering avoids circular reasoning. First assume a fitting candidate. Establish support of the validity operator at that candidate. Only then deduce the bound for `K`. `Fits b P` is a bound on what `P` observes. The storage witness is a label with the correct reading. The resource used to close an invariant is a third obligation. Preserve all three distinctions in the documentation.

## 6. Recover the existing WP interface

This section concerns the prototype’s **partial-correctness** judgment. Keep [`ProgramLogic/Knowledge/Claims.lean`][claims], including arbitrary `C`, as the independent engine for executable claims. The new adapter supplies it with a local key type. Other fragments do not have to invent an expression, mask or postcondition for every one of their claims.

### 6.1 The shape

Use the following WP fragment, with `x` the carrier universe. Bind `M`, `Expr` and `Val` when defining the fragment.

```lean
wpFrag.Op       := ULift.{x} (M × Expr)
wpFrag.Pos _ _  := ULift.{x} Val
WpKey           := Local wpFrag

pack E e Q      := ⟨⟨(E, e)⟩, fun j => Q j.down⟩
maskCode a      := a.op.down.1
wpExpr a        := a.op.down.2
postCode a v    := a.kids ⟨v⟩
```

Provide projection and round-trip lemmas, including the direction that needs function extensionality over lifted values. A named operation type can replace the lifted pair. Preserve the existing `Encoded.claim E e Q` sugar, using `(Q v).form`, and let `Encoded.call a` construct `Encoded.askKey (ιwp a)`. Keep a typed distinction between a local `WpKey` and a global `Key`.

### 6.2 Fix the whole world, then select the executable keys

Fix `G : Know`. Write `ρ G a = G (ιwp a)` and `d_G = L.dec G`. Build a family `W_G` of the existing type `Claims … WpKey`. In the following code `masks.read` interprets the mask codes of type `M`.

```lean
def wpClaims (G : Know) : Claims IProp Nm Label Expr Val WpKey where
  dec  _      := L.dec G
  mask a      := masks.read (maskCode a)
  expr a      := wpExpr a
  post _ a v  := L.eval G (postCode a v)

def wpJudgment : Judgment L wpFrag where
  valid ι G a := (wpClaims G).valid D J (fun z => G (ι z)) a
```

The anonymous arguments in `dec` and `post` are intentional. The existing `Claims` API accepts a family over WP keys there. We already have the full candidate `G`, including all other judgments. Use it for reading invariants and postconditions. The local family `ρ G` is still used by `runSpec` to require the resource of the invoked WP claim.

This yields the crucial dispatch equation.

```text
V G (ιwp a) = W_G.valid D J (ρ G) a
```

### 6.3 Where the first step and the provisional rule go

Expand the right side using [the existing validity definition][valid] and [`wpStep`][wpstep].

```text
ΦG,a(v)  = L.eval G (postCode a v)
RunG     = W_G.runSpec (ρ G)
RelativeG(E,e,Φ) = pwp D d_G (RunG ∪ J) ⊥ E e Φ

V G (ιwp a) =
  wpStep D d_G J RelativeG (W_G.mask a, W_G.expr a, ΦG,a)

wpStep D d_G J R (E,e,Φ) =
  fupd D d_G E E (wpPre D d_G R (E,e,Φ) ∨ J.call R (E,e,Φ))
```

The outer layer uses **`J` alone**. For non-values with empty `J`, the program must handle a genuine program step before it can rely on the additional provisional rule. An ambient call can supply the outer layer when `J` permits it. For values preserve the existing value case of `wpPre`. The theory branch permits values as WP keys, while the provisional call requires `toVal e = none`.

The provisional call specification expands to

```text
RunG.spec R E e Ψ =
  ∃ a : WpKey,
    G (ιwp a) ∗
    ⌜W_G.expr a = e ∧ W_G.mask a ⊆ E ∧ toVal e = none⌝ ∗
    (∀ v, ΦG,a(v) -∗ Ψ v)
```

The caller’s continuation `Ψ` here is semantic. The raw child family of `a` is interpreted separately in `ΦG,a`. [`CallSpec.call`][callspec] uses the surrounding evaluation context to form the continuation. There are three distinct operations in play. `Encoded.call` builds syntax, `eval` looks up the resource, and `RunG` justifies an invocation in a relative WP.

Keep the guard unchanged. If we allowed `RunG` immediately at the head of validity, [`Claims.pwp_of_claim`][unguard] would let any non-value, including stuck code, justify itself by invoking its own provisional claim.

### 6.4 The closing proof

Let `K = T.known`. For each local key `a` we have

```text
ρ K a = K (ιwp a)
      ⊢ V K (ιwp a)                 by joint consistency
      = W_K.valid D J (ρ K) a       by the installation law
```

The resulting statement **is** `W_K.Consistent D J (ρ K)`. The existing [`Claims.Consistent.pwp`][close] accepts any consistent family. Its conclusion has the full decoder and postcondition frozen at `K`, and has discharged the provisional calls.

```lean
theorem wp_consistent :
    (wpClaims K).Consistent D J (ρ K) := by
  intro a
  have h : K (ιwp a) ⊢ T.valid K (ιwp a) :=
    Lattice.known_consistent (V := T.valid) (ιwp a)
  rw [wp_valid_inject] at h
  exact h

theorem run (a : WpKey) :
    K (ιwp a) ⊢ (wpClaims K).plain D J (ρ K) a :=
  wp_consistent.pwp a
```

In particular, the public `execute` rule for codes should give

```text
K (ιwp (claim E e Q)) ⊢
  pwp D d_K J ⊥ (masks.read E) e (fun v => (Q v).pred K)
```

Rewrite the postcondition with `(Q v).read K`. Keep `J` visible where the API currently accepts one. Execution removes the provisional licence and preserves genuine ambient calls.

**No projection theorem for generated families is required.** Do not assume `ρ G` is generated by the frozen family, that `ρ K = W_K.known D J`, or that a proof for one completed assembly transfers to another. An independently authored library should quantify over the ambient signatures and its installation assumptions.

### 6.5 Support of the WP judgment

Assume `FitsAll b G`, `ProgramRank … s`, `RankLe s b` and `J.FitsAt b`. Build `(wpClaims G).AtLevel b` as follows.

| Field | Evidence |
|---|---|
| `wsat` | Use `L.stratified hG` and `fits_wsat` for the decoder frozen at `G` |
| `mask` | `masks.subset` on the mask code |
| `post` | `L.fits_eval hG` on the raw child |
| `state` and `fork` | Existing `ProgramRank` proofs weakened from `s` to `b` |

The `wsat` and `post` fields quantify over a second local family. Ignore it and use the outer `hG`. Apply [`Claims.AtLevel.fits_valid`][atlevel] to the fitting family `fun a => hG (ιwp a)`. This proves one slot’s support and hence participates in §5.3. Do not substitute `AtLevel.fits_known` here, since that theorem computes a different knowledge.

## 7. Rules that make the adapter usable

A formula-level API should recover the following operations without requiring clients to manually translate between local and global keys. The distinction that controls reuse is whether an existing lemma works **at a given candidate** or computes its own generated family.

| Client operation | Implementation |
|---|---|
| `known_of_plain` | For every joint generated `G`, use `Claims.valid_of_plain` at `W_G, ρ G`. Finish by joint introduction. |
| `known_intro_pure_step`, `known_fix_pure_step` | Start with the joint introduction or coinduction rule. Use `Claims.valid_of_pure_step` on the real step. Expose the relative WP in the premise. |
| `gwp_run_post`, `gwp_run` | Reuse the existing rules on `W_G, ρ G` when the current interface contains `RunG`. |
| `run`, `run_of_eq`, `Encoded.execute` | Use §6.4 and the reading equation. |
| `known_gwp_weaken` | Run at `K`, then use `pwp_weaken_wand` and `gwp_of_pwp` as in the current proof. |
| `mixed_intro` | From `K a` get `G a` using `hG.known_le`. Prove validity of the output at `G` and apply joint introduction under the wand. |
| `known_consequence` | Use validity of the source at each generated `G`, then weaken its guarded step in the same relative interface. |

For consequence, preserve the current resource `F`, expression equality, and inclusion of old mask `E` in new mask `E′`. At every generated `G` and return value `v` the premise is

```text
F ∗ (Q v).pred G ⊢ fupd D d_G E E ((Q′ v).pred G)
```

Both sides of the update use the **old** interpreted mask. Apply `hG.known_le_apply (ιwp a)` to the incoming key, reduce the two dispatch equations and follow [`Claims.known_consequence`][consequence] with `wpStep_weaken`. If useful, extract its single-candidate subproof as a lemma and use it from both implementations.

### A regression that must remain readable

Keep the self-referential exchange proof from [the current client][exchange] parametric in both signatures. Let `Hℓ` be the handle and `F` the callback `rec self _ := (Xchg ℓ self) ()`.

1. Apply the derived `known_fix_pure_step` to `c(F)`. The actual β-step supplies the guard.
2. At a joint generated `G` the hypothesis is `Hℓ ⊢ G (ιwp (c F))`. Open the invariant and obtain the old value `v`, the points-to and `□ G (ιwp (c v))`.
3. Exchange the cell contents. Close with the new points-to and the boxed new claim, deriving that claim from the persistent handle and the coinduction hypothesis under the box.
4. After closing, apply the relative `gwp_run_post` rule to the old claim. This uses membership of `RunG` in `RunG ∪ J`.
5. Coinduction yields `Hℓ ⊢ K (ιwp (c F))`. Use `execute` for the ordinary WP.

Run the same client proof at two assemblies, one with WP only and one also containing the update fragment. This tests the intended modularity more directly than a concrete proof with every slot in scope.

## 8. An independent author’s fragment

### 8.1 A stored fancy update

Implement this library using only the language-independent formula layer and the model. It should compile without importing the WP adapter. The existing [`StoredUpdate` example][stored] is evidence that updates are a useful independent instance of knowledge. This proposal makes the postcondition a formula supplied by the client.

```lean
updateFrag.Op      := ULift.{x} (M × M)
updateFrag.Pos _ _ := PUnit

upd E₁ E₂ p := ⟨⟨(E₁,E₂)⟩, fun _ => p⟩

updateJudgment.valid _ G a :=
  fupd D (L.dec G) (masks.read a.op.down.1) (masks.read a.op.down.2)
    (L.eval G (a.kids ⟨⟩))
```

As with WP, use a nominal operation type if needed to keep instances unambiguous. Pick `PUnit` at the universe of positions. Give this library its own installation class, `Encoded.storedUpdate E₁ E₂ P` and local rules, all polymorphic over the surrounding signatures. Prove support by [`fits_fupd_of`][below] with `fits_wsat`, the two mask bounds and `L.fits_eval hG`.

Write `u = ιupd (upd E₁ E₂ P.form)` and use interpreted masks in the equations below.

```text
Reading         (storedUpdate E₁ E₂ P).pred G = G u

Introduction    (∀ G, Generated V G →
                  R ⊢ fupd D d_G E₁ E₂ (P.pred G))
                → R ⊢ K u

Elimination     K u ⊢ fupd D d_K E₁ E₂ (P.pred K)
```

The elimination proof is joint consistency, the local dispatch equation and `P.read K`. There is no program step and no provisional execution rule for updates. If a new judgment needs a stronger public theorem than validity at `K`, its author must prove that theorem separately.

### 8.2 A small useful derived rule

Let `p` be the code for `askKey k`. At equal masks we have

```text
K k ⊢ K (ιupd (upd E E p.form))
```

For every generated `G`, use `K k ⊢ G k` and `fupd_intro`, then apply update introduction. This is an inexpensive first test of nesting, including for keys that the update library knows nothing about. It does not imply conversion of arbitrary updates at `K` into stored updates.

### 8.3 Optional extension exercise

An independent client can define `holds` with one operation and one child and validity `L.eval G child`. Its elimination rule is `K (ιholds p) ⊢ L.eval K p`. Up to the trivial operation and position arguments, this is knowledge indexed by an arbitrary formula. Use it as an optional third-party extension test. There is no need to make it a special case of the core or promise its converse.

A third-party contributor should need only a fragment, a smart constructor, a validity function, a support proof and the desired introduction and elimination lemmas. A final assembly chooses its slot and installation evidence. Adding a library must leave the shared syntax, reader, knowledge theorem and unrelated fragment implementations untouched.

### 8.4 What the final assembly supplies

The final program chooses the finite set of slots. Follow [the existing logical assembly][assembly]. Here is the additional code in schematic form for the two libraries above. The suffixes on the fragment names stand for the chosen universe and code types.

```lean
inductive LibrarySlot where
  | execute
  | update

def parts : LibrarySlot → Fragment.{1}
  | .execute => wpFrag Mask Exp Val
  | .update  => updateFrag Mask

abbrev asks : Signature.{1} := ⟨LibrarySlot, parts⟩
abbrev Labels := Form logicalSig asks
abbrev GF := Over Labels RegF

-- Build the level L with the logical algebras, then install both rules.
def rules (i : LibrarySlot) : Judgment L (asks.part i) :=
  match i with
  | .execute => wpJudgment L masks J
  | .update  => updateJudgment L masks

def combined : Theory L := ⟨rules⟩
```

Install the two membership witnesses `⟨.execute, rfl⟩` and `⟨.update, rfl⟩`. Each validity equation now follows by reducing the selected rule. Prove support by cases on `LibrarySlot`, delegating to the two library lemmas. Keep these instances local to the assembly. The update library should import no module mentioning this enumeration. The WP library should likewise compile independently of the choice of the other slots.

## 9. Integration test with real resources

This is the main acceptance test for the two signatures. A toy test using `True` everywhere misses the difference between a joint decoder and an isolated one. Use the HeapLang expression

```text
let x := ref #0 in (λ _, !x) #()
```

Work at rank zero with the full mask `E = D`, empty `J`, and one theory with WP and update slots. Let `H x` be an invariant handle for the native formula `x ↦ #0`, in an infinite namespace covered by `E`. Write `wpKey` and `updKey` for the already injected keys. Each occurrence of `ask` below turns its key into a formula.

```text
r x = wpKey E (!#x)                (λ v, ⌜v = #0⌝)
w x = wpKey E ((λ _, !#x) #())    (λ v, ⌜v = #0⌝)
u x = updKey E E (ask (w x))
a   = wpKey E (ref #0) (λ v, ∃ x : Loc, ⌜v = #x⌝ ∗ ask (u x))
```

These are four distinct keys. The allocator’s WP mentions an update key. The update’s child mentions another WP key. The wrapper uses the relative WP licence for the load. The following proof targets exercise construction and use in both directions.

### 9.1 Establish the load

**Target** `H x ⊢ K (r x)`.

For arbitrary joint generated `G`, prove the load’s ordinary WP at `d_G`. Use `Encoded.handle_acc G` to obtain `x ↦ #0`. Execute the atomic load with `gwp_load` and return the points-to to close the invariant. The returned value satisfies the equality. Apply `Claims.valid_of_plain` at the frozen family, then joint introduction. The atomic part of [`known_of_cellInv`][reader] is the template.

### 9.2 Establish the wrapper through the provisional call

**Target** `H x ⊢ K (w x)`.

At generated `G` use the previous theorem followed by `hG.known_le (r x)` to get `G (r x)`. The load expression is a non-value. Hence `Claims.pwp_of_claim` at `W_G, ρ G` gives the relative WP for the load. Use `Claims.valid_of_pure_step` for the wrapper’s β-step and then joint introduction. Keep this proof separate even though one could verify the wrapper directly. This is the test that the projected licence actually works.

### 9.3 Deposit an update from a physical cell

**Target** `x ↦ #0 ⊢ K (u x)`.

Unfold update introduction. For each generated `G` the obligation is

```text
x ↦ #0 ⊢ fupd D d_G E E (G (w x))
```

Allocate the invariant with `Encoded.handle_alloc G`, consuming the cell to obtain `H x` under the update. Use `fupd_mono` with the composition `H x ⊢ K (w x) ⊢ G (w x)`. The update has performed the ghost action of allocating an invariant. The WP claim was constructed once from the invariant handle and reused via the order on knowledge.

### 9.4 Deposit the allocator WP

**Target** `emp ⊢ K a`.

At each generated `G` prove a plain allocation WP in `d_G` with `gwp_alloc`. From the fresh points-to use §9.3 and `hG.known_le (u x)`. Supply the location, its return-value equality and `G (u x)` as the postcondition. Finish by validity of a plain WP and joint introduction. This direction checks that the WP adapter interprets postconditions in the **whole** candidate.

### 9.5 Execute the client

**Target** a closed WP that returns `#0` if the program returns, plus the usual reachable-state safety theorem.

1. Bind the allocation and run `K a`. Recover the location and `K (u x)`.
2. Reduce the let binding and eliminate the update at `K` under `fupd_gwp`. Obtain `K (w x)`.
3. Apply the closed WP elimination rule for `w x`.
4. Use [`pwp_adequacy_heap`][adequacy] to prove safety and the main thread’s return-value property from the empty initial state.

Throughout §§9.1–9.4 the allowed change of knowledge is `K c ⊢ G c`. During §9.5 the two eliminators are applied at `K`. No step uses `G c ⊢ K c` or `G c ⊢ V G c`.

### 9.6 Boundary tests

**Reject elimination at every generated candidate.** Define `bad = updKey E E (fact False)`. Let `G⊤` assign `True` to every key. By `Lattice.generated_true` it is generated. A rule

```text
∀ G, Generated V G → G bad ⊢ fupd D d_G D D ⌜False⌝
```

would give a full-mask update to `False` from `True`. Precompose with `ownBase unit ⊢ True` and apply [`fupd_soundness`][soundness] at the valid unit. Formalize the negation as a theorem. This checks the exact boundary between the two uses of knowledge.

**Exercise unequal masks.** Choose representable masks `F ⊂ E = D` and form `up = updKey F E (fact True)` and `down = updKey E F (ask up)`. Prove `ownE (E ∖ F) ⊢ K up` by joining masks at each generated candidate. Prove `emp ⊢ K down` by splitting the full mask and using `K up ⊢ G up`. Use [`ownE_diff_sep` and `fupd_elim`][fupd] to compose the updates at `K`. This detects an adapter that swaps or discards a mask.

**Retain the existing impossibility examples.** Include the unguarded call, failure of conversion from plain WP to a known task, failure of general same-rank import and failure of rewriting under a handle. These are mathematical regression tests. A theorem becoming unprovable after migration warrants investigation.

## 10. Migrating the existing development

### 10.1 A compatibility theorem for a WP-only assembly

Provide `wpOnly := ⟨Unit, fun _ => wpFrag⟩`. This is valuable for existing clients that rely on the entire API of the old `Claims` record. Prove that the generic dispatch agrees with the old style of constructing knowledge **inside this new world**. An equality across the old and new Lean types for the entire ghost tower would be the wrong target.

Here is a route that avoids changing the existential index of `runSpec`. Use local `WpKey` as the key type of a conventional `Claims` family `B`. Write `R` and `U` for restriction and extension just in this subsection.

```text
R G a       = G ⟨(), a⟩
U H ⟨_, a⟩  = H a

B.dec H      = L.dec (U H)
B.post H a v = L.eval (U H) (postCode a v)
F H          = B.valid D J H
```

Give `B` the same masks and expressions as `W_G`. Prove `R (U H) = H` and `U (R G) = G` by extensionality and cases on the unit slot. Both maps preserve arbitrary pointwise meets, including the empty one. The local WP licence on both sides ranges over `WpKey`. Unfold the relevant fields to prove

```text
R (V G) = F (R G)                     U (F H) = V (U H)
Generated V G → Generated F (R G)     Generated F H → Generated V (U H)
R (known V) = known F                 U (known F) = known V
```

For the second line use induction on generation, mapping the indexing family in the meet case. For the third, `known F ≤ R (known V)` because the right side is generated. Conversely `known V ≤ U (known F)` because that right side is generated. Apply `R` and its inverse law. The singleton hypothesis is essential for this proof.

This gives a small compatibility layer for old concrete consumers. In particular, `B.known D J` can still be used as the local WP family, with `U` at entry points expecting full knowledge. Keep `B` a derived view. All mixed examples and the abstract exchange proof should use the joint theory. Avoid maintaining a second formula datatype, evaluator or implementation of WP.

### 10.2 Polarity, replacement and handles

Keep [`Polarity`, `Moves` and `Moves.elim`][replacement] over the global `Key`. Give the WP library a target family `Pwp : Key → IProp` obtained by updating the WP slot of `K`. At `ιwp a` return `W_K.plain D J (ρ K) a`. At every other slot return the old `K k`. A dependent case split on the slot equality, classical if needed, suffices. Hide the casts behind lookup lemmas.

Prove `∀ k, K k ⊢ Pwp k` by WP elimination or identity. For a predicate `P : Know → IProp` with evidence `Moves s P`, the directions are then

| Goal | Additional bridges for replaced WP keys |
|---|---|
| Withdraw `P K ⊢ P Pwp` | `Pwp k ⊢ K k` for negative occurrences |
| Deposit `P Pwp ⊢ P K` | `Pwp k ⊢ K k` for positive occurrences |

Keys that occur with both polarities may need both directions. Unchanged keys discharge their part by reflexivity. Retain conditional variants with `□ Q` where used. The same construction works for an update component if the user supplies its bridges.

A key is atomic during reading. Replacing the outer WP in a decorated callback should leave its returned claim interpreted at `K`. An invariant handle observes the stored syntax. Do not rewrite below a handle using equality of its child’s current reading. Exercise [`Decorator`][decorator], `Positions`, `CellList` and `NoRewriteUnderHandle`. In `Decorator.input_ne_decorated` use local-key projections and injection to distinguish the postcondition syntax. Preserve the selective withdrawal proof that keeps inputs known.

### 10.3 Imports, exact masks and ambient calls

Keep [the import construction][import] for a higher rank of the same tower. The levels share the signature pair and label family. The lower and upper theories may give different readings and rules. Require the existing strict rank inequality, agreement on lower ranks at the lower `K₀`, and mask enlargement. The upper level reads the lower world through `rest`. It need not reconstruct lower claims by reinterpreting their raw syntax at the upper rank.

Promote a **local WP key** by retaining its expression and mask code and using the native representation at the higher rank of each `L₀.eval K₀ (postCode a v)`. Inject the result into the upper WP slot. `lift_repr` applies because lower support is at `succ r₀ ≤ r₁`. Keep the separate exact-mask construction in `ExactMasks`, with its mask map now supplied to the WP installation. Preserve the case where `J₀ ≤ J₁` for importing ordinary WPs.

For importing a known claim with calls supplied by the upper library, adapt [`Claims.known_le_known`][transfer]. Let `G₁` range over **joint** upper generated candidates. The relevant interface hypothesis is

```text
J₀ ≤ CallSpec.family (ρ₁ K₁) (W₁,G₁.runOne (ρ₁ G₁)) ∪ J₁
```

Here `W₁,G₁` denotes the upper WP family frozen at `G₁`. Obtain the lower guarded validity by projected consistency. Close only its continuation with `wpStep_monotone` and `Consistent.pwp_close` so the head step remains available. Map the upper tokens by `hG₁.known_le_apply` for the first-step premise of `valid_of_subWorld`, and by `hG₁.known_le` for its continuation premise. Apply that lemma at the upper frozen family and finish with joint introduction. Test the case in which an upper known claim really discharges a lower ambient call. Preserve `ImportReader`, `Ambient`, `ExactMasks` and `NoSameRankImport`.

### 10.4 Queue clients and independent libraries

[`QueueLibrary/TaskQueue.Layout`][layout] currently takes a real `Claims` family and uses its `Global` and `known`. In the existing WP-only queue assembly, supply the singleton family `B` of §10.1. Prove the decoder equation for `U H` using the code’s `read` theorem. Express local task claims through `R`. Keep the queue’s existing client-facing contracts, registration and individual provider proofs.

Check `Modules/Queue`, [`QueueRegistration`][reg], `QueueLink` and `RegistrationPair`. If the queue is later generalized to mixed assemblies, use the joint `known_coind_map` on injected task keys and pass the full decoder and local execution rules to the queue. Do not manufacture `Claims … Key` in a mixed assembly by giving arbitrary executable specifications to update keys.

A library proof quantified over `S`, `A`, `L`, `T` and its installations can be instantiated under a new assembly. This is the intended meaning of independent extension. A fact proved only about a previously closed `K` has no automatic transport to a larger signature, whose labels, world and set of generated candidates can all differ.

## 11. File plan and implementation order

### 11.1 Recommended source layout

Paths below are relative to `no-step-index/NoStepIndex/`. Keep the public `NoStepIndex.Formula` namespace. I recommend a new **combined** directory `Model/Formula/` for the language-independent part. This is a placement decision within the existing two-foundation architecture. The directory depends on their combination. Neither foundation depends on it.

| Proposed file or group | Work |
|---|---|
| `Model/Formula/Syntax.lean` | Move the generic part of today’s `ProgramLogic/Formula/Syntax.lean`. Add the two signatures, local arguments, keys, injection, `Level`, `eval`, `dec`, native readings and support of evaluation. |
| `Model/Formula/Theory.lean` | Add judgment dispatch, installation, theory, joint knowledge and support. Import `Model/Knowledge/BIKnowledge` for the BI-level rules. |
| `Model/Formula/Code.lean` | Keep generic `Encoded`, `native`, `askKey`, `ask`, `node` and `stated`. |
| `Model/Formula/Logic.lean`, `Binders.lean`, `Invariants.lean` | Migrate connectives, quantification and handles. Remove dependencies on object-language parameters and on `L.claims`. Update explicit universes and the notation macros. |
| `Model/Formula/Masks.lean`, `Update.lean` | Reusable mask maps and the independent update fragment. Merge the small mask file into a suitable generic file if that keeps the import graph simpler. |
| `ProgramLogic/Formula/Formula.lean` and WP-specific code | WP fragment, frozen `Claims`, support, execution, introduction, smart constructors and consequence. Separate a singleton adapter and replacement helpers where useful. |
| `ProgramLogic/Formula/Import.lean` | Higher-rank WP import and mask maps. Keep general `subWorld` reasoning with generic interpretations if it requires no programming language. |
| `Examples/Model/Formula/` | Update-only assembly, unequal masks, generated-candidate counterexample. This should compile without a programming language. |
| `Examples/ProgramLogic/Formula/` | Migrate the existing assemblies and clients. Add a mixed assembly and the §9 client. Keep a third-party extension example outside core files. |

Clean up old code paths once migration is complete. The slot definitions belong to the final assembly. In particular, the core should contain no closed enumeration of all supported judgment kinds.

### 11.2 Recommended sequence

1. **Baseline.** Run the existing package checks in a configured checkout. Record any pre-existing failures. Locate uses of `Form Mask Expr Val S`, `Claim`, `.call`, `.claims`, `.Global`, `.known`, `.plainWp` and `Level.mask`, including in the notation macros and examples. Distinguish syntactic `call` from `CallSpec.call`.
2. **Generic core.** Build the new syntax, reading and codes. Test native labels, empty claim signatures, explicit membership transports and support at the current HeapLang universe sizes. Compile focused modules as the root imports are being migrated.
3. **Knowledge and updates.** Add dispatch, support and local rules. Build the update-only example without importing the WP adapter. Prove the two boundary tests of §9.6.
4. **WP.** Build the adapter and prove projected consistency, execution and support. Migrate `World`, `Client` and `Link`. Confirm the exchange proof works polymorphically. Restore the singleton correspondence before migrating consumers tied to the old `Claims` interface.
5. **Mixed assembly.** Assemble WP and updates and prove §9. Instantiate the exchange proof here too. At this point an unrelated extension should require changes only in its own module and the assembly.
6. **Rest of the surface.** Complete consequence, polarity, imports, queue registration, the remaining examples and negative results. Keep proof obligations inside the libraries. Avoid copying the implementation of `pwp`, `runSpec` or the lattice construction.
7. **Package and review.** Update umbrella imports, scripts, documentation, examples and the review guide. Run the full checks, record the results and report the compatibility surface for the later port.

### 11.3 Repository-specific checks

The [layer checker][layers] enforces exact directory dependencies. Add a `Model/Formula` row classified as `combined` with the **actual direct** edges, expected to include `Model/Combined`, `Model/InvTower` and `Model/Knowledge`. Adjust `ProgramLogic/Formula` accordingly. Remove the old special case for `ProgramLogic.Formula.Syntax` after moving it. Preserve the ban on transitive imports of Iris program logic, HeapLang or the project’s program logic from any model module. Keep the existing separation checks on the two foundations. A dependency allowed by the table but unused by the source also fails this checker.

Update the exact imports in `NoStepIndex/Theory.lean` and `NoStepIndex.lean`. Review the declarations named in `scripts/Axioms.lean`, including `Level.read_call` and the moved rules. Replace renamed entries with their successors and include joint consistency, the WP projection, update elimination, and the mixed example’s adequacy theorem. Keep the package’s axiom policy. Address naming and linter findings at their source.

Update `no-step-index/README.md`, `docs/two-foundations.md`, `docs/consistent-knowledge.md` where the formula application is described, and `docs/no-step-index-review-guide.md`. The [review guide checker][guidecheck] tracks file coverage and line counts. The [citation checker][citecheck] validates paths and declarations. Retain the existing CRIS attribution. Document how to install a new fragment, including an example that has no WP assumptions.

Use the package’s pinned toolchain and dependencies. The baseline specifies Lean `v4.34.1` and shares `../.lake/packages` with the parent. From the repository root, the final check is

```bash
cd no-step-index
lake build
scripts/check-all.sh
```

The [full script][checks] covers compilation, layers, citations, guide coverage, lint, axioms and naming. Do not silence failed checks to accommodate a refactor.

## 12. Acceptance criteria and later port

The prototype is ready for review when the following results are available.

- [ ] The generic formula layer has two independent signatures, no built-in WP constructor and no object-language dependency. The label family stays in the carrier universe and native labels retain their old behavior.
- [ ] An external author can define an `ask` fragment, its smart constructor, installation and proof rules without modifying the reader or unrelated libraries. Demonstrate a second slot ordering or a changed assembly using the same abstract client.
- [ ] There is one joint `V` and `K` per assembled theory. The shared support proof, local dispatch equations, injection laws and one-way generic proof rules are mechanized.
- [ ] The WP-only correspondence and mixed WP execution theorem are proved. The old guard, postcondition interpretation, ambient interface and mask bounds survive.
- [ ] The update-only and mixed examples pass. The latter proves allocation, deposit, provisional invocation, closed execution, safety and the return-value property. The arbitrary-generated-candidate eliminator is formally refuted.
- [ ] Existing clients and boundary theorems remain available, including exchange, queue registration, polarity examples, higher-rank import and failed plain-to-known conversion. The public proofs do not expose dependent casts.
- [ ] The package checks pass, and the handoff identifies API changes, theorem names, any remaining limitations and the verification commands actually run.

**Defer the Lantana port.** Keep enough flexibility for its eventual adapter to encode non-value expressions and thread-indexed preconditions and postconditions as local WP data. Its rank treatment of liveness validity may need the port’s existing floor operation. No port-specific restriction belongs in `Form` or the generic knowledge theory.

**Scope boundary.** One executable WP fragment plus independent non-executable judgments is sufficient here. A second executable fragment can close its own licence by the same argument if it only invokes that licence provisionally. If different executable judgments need to invoke one another provisionally, they need a shared licence or a joint closing proof. A sum of claim shapes alone does not provide that theorem. Likewise, this design introduces no general reverse conversion, new total-correctness principle or exact solution of arbitrary recursive equations.

The deliverable for the theory branch is a working demonstration that **adding a new kind of claim is a library extension**, with the mathematical obligations of that extension explicit and its routine use hidden behind ordinary proof rules.

[branch]: https://github.com/mit-pdos/lantana/tree/agent/no-step-index-theory/no-step-index
[baseline]: https://github.com/mit-pdos/lantana/tree/bd5cb897defb8ffc16bdb85766998c43164f3f33/no-step-index
[client]: https://github.com/mit-pdos/lantana/blob/bd5cb897defb8ffc16bdb85766998c43164f3f33/no-step-index/NoStepIndex/Examples/ProgramLogic/Formula/Client.lean#L59
[labels]: https://github.com/mit-pdos/lantana/blob/bd5cb897defb8ffc16bdb85766998c43164f3f33/no-step-index/NoStepIndex/Model/Ghost/Labels.lean#L35
[syntax]: https://github.com/mit-pdos/lantana/blob/bd5cb897defb8ffc16bdb85766998c43164f3f33/no-step-index/NoStepIndex/ProgramLogic/Formula/Syntax.lean#L141
[member]: https://github.com/mit-pdos/lantana/blob/bd5cb897defb8ffc16bdb85766998c43164f3f33/no-step-index/NoStepIndex/ProgramLogic/Formula/Syntax.lean#L80
[algebra]: https://github.com/mit-pdos/lantana/blob/bd5cb897defb8ffc16bdb85766998c43164f3f33/no-step-index/NoStepIndex/ProgramLogic/Formula/Syntax.lean#L202
[encoded]: https://github.com/mit-pdos/lantana/blob/bd5cb897defb8ffc16bdb85766998c43164f3f33/no-step-index/NoStepIndex/ProgramLogic/Formula/Code.lean#L34
[invariants]: https://github.com/mit-pdos/lantana/blob/bd5cb897defb8ffc16bdb85766998c43164f3f33/no-step-index/NoStepIndex/ProgramLogic/Formula/Invariants.lean#L67
[know]: https://github.com/mit-pdos/lantana/blob/bd5cb897defb8ffc16bdb85766998c43164f3f33/no-step-index/NoStepIndex/Model/Knowledge/Knowledge.lean#L34
[biknow]: https://github.com/mit-pdos/lantana/blob/bd5cb897defb8ffc16bdb85766998c43164f3f33/no-step-index/NoStepIndex/Model/Knowledge/BIKnowledge.lean#L32
[support]: https://github.com/mit-pdos/lantana/blob/bd5cb897defb8ffc16bdb85766998c43164f3f33/no-step-index/NoStepIndex/Model/Combined/Support.lean#L44
[claims]: https://github.com/mit-pdos/lantana/blob/bd5cb897defb8ffc16bdb85766998c43164f3f33/no-step-index/NoStepIndex/ProgramLogic/Knowledge/Claims.lean#L37
[valid]: https://github.com/mit-pdos/lantana/blob/bd5cb897defb8ffc16bdb85766998c43164f3f33/no-step-index/NoStepIndex/ProgramLogic/Knowledge/Claims.lean#L103
[wpstep]: https://github.com/mit-pdos/lantana/blob/bd5cb897defb8ffc16bdb85766998c43164f3f33/no-step-index/NoStepIndex/ProgramLogic/Judgment/Closure.lean#L28
[callspec]: https://github.com/mit-pdos/lantana/blob/bd5cb897defb8ffc16bdb85766998c43164f3f33/no-step-index/NoStepIndex/ProgramLogic/Judgment/CallSpec.lean#L125
[unguard]: https://github.com/mit-pdos/lantana/blob/bd5cb897defb8ffc16bdb85766998c43164f3f33/no-step-index/NoStepIndex/ProgramLogic/Knowledge/Claims.lean#L165
[close]: https://github.com/mit-pdos/lantana/blob/bd5cb897defb8ffc16bdb85766998c43164f3f33/no-step-index/NoStepIndex/ProgramLogic/Knowledge/Claims.lean#L222
[atlevel]: https://github.com/mit-pdos/lantana/blob/bd5cb897defb8ffc16bdb85766998c43164f3f33/no-step-index/NoStepIndex/ProgramLogic/Combined/AtLevel.lean#L62
[consequence]: https://github.com/mit-pdos/lantana/blob/bd5cb897defb8ffc16bdb85766998c43164f3f33/no-step-index/NoStepIndex/ProgramLogic/Knowledge/Claims.lean#L277
[exchange]: https://github.com/mit-pdos/lantana/blob/bd5cb897defb8ffc16bdb85766998c43164f3f33/no-step-index/NoStepIndex/Examples/ProgramLogic/Formula/Client.lean#L74
[stored]: https://github.com/mit-pdos/lantana/blob/bd5cb897defb8ffc16bdb85766998c43164f3f33/no-step-index/NoStepIndex/Examples/Model/Foundations/StoredUpdate.lean#L71
[below]: https://github.com/mit-pdos/lantana/blob/bd5cb897defb8ffc16bdb85766998c43164f3f33/no-step-index/NoStepIndex/Model/InvTower/Below.lean#L122
[reader]: https://github.com/mit-pdos/lantana/blob/bd5cb897defb8ffc16bdb85766998c43164f3f33/no-step-index/NoStepIndex/Examples/ProgramLogic/Formula/PlainNotKnownTask.lean#L175
[adequacy]: https://github.com/mit-pdos/lantana/blob/bd5cb897defb8ffc16bdb85766998c43164f3f33/no-step-index/NoStepIndex/HeapLang/Adequacy.lean#L51
[soundness]: https://github.com/mit-pdos/lantana/blob/bd5cb897defb8ffc16bdb85766998c43164f3f33/no-step-index/NoStepIndex/Model/InvTower/Registry.lean#L310
[fupd]: https://github.com/mit-pdos/lantana/blob/bd5cb897defb8ffc16bdb85766998c43164f3f33/no-step-index/NoStepIndex/Model/Inv/FUpd.lean#L29
[replacement]: https://github.com/mit-pdos/lantana/blob/bd5cb897defb8ffc16bdb85766998c43164f3f33/no-step-index/NoStepIndex/ProgramLogic/Knowledge/Replacement.lean#L54
[decorator]: https://github.com/mit-pdos/lantana/blob/bd5cb897defb8ffc16bdb85766998c43164f3f33/no-step-index/NoStepIndex/Examples/ProgramLogic/Formula/Decorator.lean#L150
[import]: https://github.com/mit-pdos/lantana/blob/bd5cb897defb8ffc16bdb85766998c43164f3f33/no-step-index/NoStepIndex/ProgramLogic/Formula/Import.lean
[transfer]: https://github.com/mit-pdos/lantana/blob/bd5cb897defb8ffc16bdb85766998c43164f3f33/no-step-index/NoStepIndex/ProgramLogic/Knowledge/Claims.lean#L331
[layout]: https://github.com/mit-pdos/lantana/blob/bd5cb897defb8ffc16bdb85766998c43164f3f33/no-step-index/NoStepIndex/Examples/ProgramLogic/Modules/QueueLibrary/TaskQueue.lean#L93
[reg]: https://github.com/mit-pdos/lantana/blob/bd5cb897defb8ffc16bdb85766998c43164f3f33/no-step-index/NoStepIndex/Examples/ProgramLogic/Modules/QueueRegistration.lean#L27
[assembly]: https://github.com/mit-pdos/lantana/blob/bd5cb897defb8ffc16bdb85766998c43164f3f33/no-step-index/NoStepIndex/Examples/ProgramLogic/Formula/Link.lean#L106
[syntaxroot]: https://github.com/mit-pdos/lantana/blob/bd5cb897defb8ffc16bdb85766998c43164f3f33/no-step-index/NoStepIndex/ProgramLogic/Formula/Syntax.lean#L58
[layers]: https://github.com/mit-pdos/lantana/blob/bd5cb897defb8ffc16bdb85766998c43164f3f33/no-step-index/scripts/check-layers.py
[guidecheck]: https://github.com/mit-pdos/lantana/blob/bd5cb897defb8ffc16bdb85766998c43164f3f33/no-step-index/scripts/check-guide.py
[citecheck]: https://github.com/mit-pdos/lantana/blob/bd5cb897defb8ffc16bdb85766998c43164f3f33/no-step-index/scripts/check-citations.py
[checks]: https://github.com/mit-pdos/lantana/blob/bd5cb897defb8ffc16bdb85766998c43164f3f33/no-step-index/scripts/check-all.sh

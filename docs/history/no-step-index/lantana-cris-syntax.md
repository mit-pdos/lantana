# An extensible, unstratified syntax for Lantana

*Design note and Lean experiment · 14 December 2026*

**Recommendation.** Adopt CRIS’s interface for installing a syntax fragment together with its interpretation. Keep one inductive language of codes parameterized by the lower carrier. Let each library construct its code, its native assertion and their correspondence proof together. Use the tower for storage and the knowledge construction for recursive specifications. Both foundations work independently of this front end.

The most useful change to our earlier design is that **interpretation, replacement, and the right to establish a claim are separate judgments**. A new operator can have a perfectly good meaning without admitting all three rules. A proof of replacement can change without changing a stored name.

The companion archive contains a small, independent Lean implementation against [the Lantana theory branch at ec61f34](https://github.com/mit-pdos/lantana/tree/ec61f3451a20958cb06181d07449c82cdb088a6c/no-step-index). It reuses the existing callback program, proof and adequacy theorem. The two CRIS files were studied at revision `ab32103`. I checked the adaptation against Lantana, without building CRIS.

## 1. What to borrow from CRIS

The [Lilo paper, §5.1 and Fig. 5](https://sf.snu.ac.kr/publications/lilo.pdf) explains how to use syntactic propositions in higher-order state and reason in the semantic logic. CRIS gives a particularly reusable decomposition of that idea. The headers identify both Lean files as ports of CRIS’s Coq development. I use “generalization” to describe the structure of the design, without assuming a historical derivation or a formal embedding of Lilo.

### Two different indices

In [SAT.lean](https://github.com/snu-sf/CRIS-lean/blob/ab32103a45d22de7f5b79da2ee780243945ab0a1/CRIS/CRIS/Lib/SAT.lean#L48-L135) a fragment `F` is a family of operation codes and a type of child positions for each operation. An ambient signature `α` is a family of fragments. Schematically,

```lean
F.ops   : Type u
F.arity : F.ops → Type u → Type u
α       : Nat → SAT.t
```

There are two independent natural numbers. The index `i` selects a library in `α`. The level `n` determines what counts as syntax of the preceding level. Keep the role of `i`. Remove the role of `n`.

The key observation is that CRIS already defines an unstratified tree **before** introducing level iteration.

```lean
inductive Tree (α) (X : Type u) : Type u
  | leaf : X → Tree α X
  | node (i) (o : (α i).ops) :
      ((α i).arity o X → Tree α X) → Tree α X
```

This is `GTerm.term` with names simplified. The children of a node are full trees at the same parameter `X`. For example, `∗` has two positions, a pure fact has none, and an existential over `A` has one position for each `a : A`. A quantifier can therefore have infinitely many branches. Inductiveness guarantees well-founded child descent.

CRIS then iterates `Tree α` starting at the empty type. That supplies earlier syntax as `X`. For Lantana instantiate `X := Carrier r` independently at each semantic rank. The leaf's meaning becomes `lift r`. A value of `Carrier r` represents a predicate on the lower world. It need not retain any syntax for that predicate. This distinction matters when a program wants to inspect a stored name.

### The syntax analogue of Iris’s `inG`

Imagine verifying a library that uses `∗` before knowing which other operations the final application will install. There are two questions.

1. Where do I put my operation? `GAT.inG F α` selects a slot `i` with `F = α i`. This is enough to build a node.
2. How do I know what that node means? `GATIntp.inG` proves that the interpreter at **that same slot**, after transport across the equality, is the library’s interpreter.

Syntactic membership alone would allow someone to interpret the two children of `∗` as a conjunction. The second witness rules this out. The [generic reduction theorem](https://github.com/snu-sf/CRIS-lean/blob/ab32103a45d22de7f5b79da2ee780243945ab0a1/CRIS/CRIS/Lib/SAT.lean#L224-L242) lets a library reason without unfolding the global table.

$$
\mathsf{eval}_H(\mathsf{put}_F(o,k))
 = A_F(o,k,\lambda j.\mathsf{eval}_H(k(j))).
$$

Here `H` is the assembled interpreter and `A_F` is the fragment’s local implementation. The proof substitutes the two equalities. [SProp.lean](https://github.com/snu-sf/CRIS-lean/blob/ab32103a45d22de7f5b79da2ee780243945ab0a1/CRIS/CRIS/IrisSystem/SProp.lean#L191-L339) packages the witnesses as `synG` and `semG`. It repeats the pattern for [plainly, basic updates](https://github.com/snu-sf/CRIS-lean/blob/ab32103a45d22de7f5b79da2ee780243945ab0a1/CRIS/CRIS/IrisSystem/SProp.lean#L1065-L1220) and [ownership](https://github.com/snu-sf/CRIS-lean/blob/ab32103a45d22de7f5b79da2ee780243945ab0a1/CRIS/CRIS/IrisSystem/SProp.lean#L1376-L1537). For ownership, `subHG` separately connects the source resource family to the target. In Iris terms, having a constructor for `own` and having the right camera installed are distinct requirements.

### Why the interpreter sees children twice

[`SATIntp.t` and `GTermSem.termSem`](https://github.com/snu-sf/CRIS-lean/blob/ab32103a45d22de7f5b79da2ee780243945ab0a1/CRIS/CRIS/Lib/SAT.lean#L142-L187) implement structural recursion with access to the original subtrees, often called a *paramorphism*. This supports two fundamentally different operations.

| Operation | What the implementation uses | Typical result |
|---|---|---|
| Separating conjunction | Meanings of two children | `P ∗ Q` |
| Invariant ownership | Original child code `p` | Ownership of an entry named by `p` |
| Saved predicate | Original family of child codes | Ownership of a function from inputs to codes |

The distinction appears concretely in [`SInv.interpAux`](https://github.com/snu-sf/CRIS-lean/blob/ab32103a45d22de7f5b79da2ee780243945ab0a1/CRIS/CRIS/IrisSystem/SynInvariants.lean#L46-L85). The `ownI` and `ownD` cases ignore the semantic results and use the raw child. The [saved-predicate instance](https://github.com/snu-sf/CRIS-lean/blob/ab32103a45d22de7f5b79da2ee780243945ab0a1/CRIS/CRIS/IrisSystem/Lib/SavedProp.lean#L412-L487) illustrates a family of raw children, in that file at universe zero. This is a useful pattern for higher-order ghost state. No equation interpreting a tree in terms of itself is needed merely to mention its name.

### A second use of signatures for binder types

[`TypG` and `ST`](https://github.com/snu-sf/CRIS-lean/blob/ab32103a45d22de7f5b79da2ee780243945ab0a1/CRIS/CRIS/IrisSystem/SProp.lean#L101-L182) reuse `SAT.t`. Here the operations are type codes and their arities are the types denoted by those codes. A BI quantifier chooses a type-library slot and one of its codes. The denoted type becomes the set of child positions. This is higher-order abstract syntax for the binder. A Lean function supplies its body.

The useful part goes beyond a fixed enum of data sorts. `baseT A` admits an arbitrary host type one universe below the code, `metaT` denotes that host universe itself, and `sPropT` denotes the previous syntactic carrier. Sums, lists, maps and functions build more sorts. A concrete use of the earlier syntax is [`syn_wsat`](https://github.com/snu-sf/CRIS-lean/blob/ab32103a45d22de7f5b79da2ee780243945ab0a1/CRIS/CRIS/IrisSystem/SynInvariants.lean#L310-L327), which quantifies over a map of earlier-level propositions. In our design world satisfaction remains semantic. Replacing `sPropT` by a lower carrier is appropriate for lower predicates. It would change the meaning of a map of exact syntax names.


## 2. How the two foundations meet the syntax

### The order of construction

1. Fix small claim keys `A` and a signature `S`. Define `U X := Code S X` for an abstract `X`. In addition to `raw x` and `node`, add `ask a` for `a : A`. It could equally be a nullary operation in a distinguished fragment.
2. Build the resource tower using `U`. Its [labels at rank `r`](https://github.com/mit-pdos/lantana/blob/ec61f3451a20958cb06181d07449c82cdb088a6c/no-step-index/NoStepIndex/Model/Ghost/Labels.lean#L45-L110) have type `Carrier r ⊕ U (Carrier r)`. The left injection is still available for direct native storage. Only the right injection needs the new interpreter.
3. Once `IProp` exists, install the semantic handlers. Write `C r := Carrier r`, `P := IProp`, `b := succ r` and `G : A → P`. The experiment implements

$$
\begin{aligned}
D_G^r(\mathsf{raw}\ x) &= \mathsf{lift}_r(x),\\
D_G^r(\mathsf{ask}\ a) &= \mathsf{floor}_b(G(a)),\\
D_G^r(\mathsf{node}\ i\ o\ k)
 &= H_i(r,o,k,\lambda j.D_G^r(k(j))).
\end{aligned}
$$

4. Supply `dec (D G)` to the usual claim validity operator `V`. Construct `K := known V` using the existing knowledge theory. A proof with a provisional `G` and a client using `K` interpret the **same code**. Neither `G` nor `K` appears in the stored tree.

The extra requirement on a Lantana handler is a theorem `Alg.bound`. If every semantic child fits at `b`, so does the result, for any raw children. Induction gives `Stratified (D G)` for **every** `G`. For a supported `G`, the floor on `ask` disappears. The [level theorem for claims](https://github.com/mit-pdos/lantana/blob/ec61f3451a20958cb06181d07449c82cdb088a6c/no-step-index/NoStepIndex/ProgramLogic/Combined/Claims.lean#L88-L103) supplies this support at the relevant cut for generated knowledge. A lower native atom `p` uses `raw (repr r p)` with `Fits r p`. Mixing up `r` and `succ r` here would assume the very storage power we are trying to derive.

### The universe check

The working example chooses `Type 0` for HeapLang data and `Type 1` for the tower. Here are the actual sizes in `Core.lean` and `Logic.lean`.

| Object | Size |
|---|---|
| `Val`, keys and slot indices in the example | `Type 0` |
| `Ty T`, `F.Op`, `F.Pos o X` | `Type 1` |
| `X`, `Code S X`, `Carrier r`, `IProp` | `Type 1` |
| `Sig`, `Lang` and the specification of external type operations `TyOps` | `Type 2` |

The large signature is a **fixed parameter** to an inductive family. Each node stores only a small slot, an operation from that slot, and a family of children. It never existentially packages an arbitrary signature or handler. The Lean checker accepts `Code S : Type 1 → Type 1`. There is no additional universe increase when passing from a carrier to its name type.

For a tower in `Type (v+1)`, the same design admits arbitrary `A : Type v`, quantification over `Type v` itself, and types computed from `X`. In the experiment the new user type former `Option` composes with built-ins in either order. `Link.lean` checks binders over both `List (Option (C r))` and `Option (C r → C r)`. For such extensions the library provides

```lean
Tag : Type 1
Arg : Tag → Type 1
act : ∀ t, (Arg t → Type 1) → Type 1 → Type 1
```

The syntax has `Ty.ext t (children : Arg t → Ty T)`. Interpretation applies `act` to the interpreted children and `X`. This small addition solves a limitation of a plain sum of sort families. A library can put its new constructor around types defined by another library. The experiment takes one assembled `TyOps` parameter. A registry for independently selecting those type constructors would be a further convenience.

Two boundaries matter. Quantifying over an arbitrary `A : Type 1` by storing `A` directly would raise this particular code type. Quantifying over the current `Code S X` by a child of type `Code S X → Code S X` would violate strict positivity. The current `IProp` also depends on the language, so it is unavailable as a primitive input to this construction. Native semantic quantification remains available subject to the ordinary support obligations. An ordinary child tree may belong to the same syntax and may be passed as a raw argument to an interpreter.

## 3. The user-facing interface

[`SLRed n f P`](https://github.com/snu-sf/CRIS-lean/blob/ab32103a45d22de7f5b79da2ee780243945ab0a1/CRIS/CRIS/IrisSystem/SProp.lean#L55-L76) proves `⟦f⟧ ⊣⊢ P`. Both `f` and `P` are parameters. Its [compositional instances](https://github.com/snu-sf/CRIS-lean/blob/ab32103a45d22de7f5b79da2ee780243945ab0a1/CRIS/CRIS/IrisSystem/SProp.lean#L508-L627) are valuable when both expressions are available. They give no general procedure to find a code for arbitrary `P`.

There is a reason to change the default workflow. In the CRIS [elimination stack](https://github.com/snu-sf/CRIS-lean/blob/ab32103a45d22de7f5b79da2ee780243945ab0a1/CRIS/CRIS/Examples/Concurrent/EliminationStack/StackA.lean#L220-L587), `syn_list_inv` and `list_inv` are defined separately. The `list_inv_SLRed` declaration occupies 321 lines including its attribute. [The push proof](https://github.com/snu-sf/CRIS-lean/blob/ab32103a45d22de7f5b79da2ee780243945ab0a1/CRIS/CRIS/Examples/Concurrent/EliminationStack/StackIAPush.lean#L293-L309) then uses the reduction to reason semantically. This is one example of duplicated work. It gives no general lower bound on the cost of using `SLRed`.

I would start with a paired constructor interface. Here is the central record with the environment type expanded.

```lean
structure Built (H : Dispatch S) (r : Level) where
  code    : Code S (C S r)
  body    : (S.Key → P S) → P S
  correct : ∀ G, FitsAll (Rank.succ r) G → read H G r code = body G
```

The record is constructed after the tower. Only `code` goes into the registry. Every constructor composes the children's correspondence theorems using the local reduction law. Equality works here because we control the native body. A foreign implementation with BI equivalence can also use predicate extensionality in this model.

For the callback, the library author writes the following once using the checked constructors.

```lean
def cell (r : Level) (l : Loc) : Built H r :=
  someData T fun v : Val =>
    times T (points H r l v) (boxed T (claim H r v))
```

The native body computes to

$$\exists v:\mathrm{Val}.\ \ell\mapsto v * \Box G(v).$$

The proof against the **independently defined** `Layout.body G l` in Lantana is `(cell T H r l).correct G h`. The ordinary points-to operation is a wrapper around lower native storage. No dedicated heap or callback operator was added. In `Collections.lean` a structurally recursive list of cells has one definition and native empty/cons equations. Its correspondence is again a projection. This is a list of callback cells, a smaller example than the CRIS stack.

A production interface should expose smart constructors or notation to library authors. Ordinary clients should see `isCell`, `isTask` and their native Iris-style rules. A future elaborator could recognize supported native atoms and insert `repr` plus the support proof, then recursively elaborate the selected operations. Keep an explicit escape to a library-supplied code and correspondence theorem. The archive implements the constructors directly, with no quotation tactic.


## 4. The boundary between knowledge and syntax

### What actually closes the loop

For the [callback](https://github.com/mit-pdos/lantana/blob/ec61f3451a20958cb06181d07449c82cdb088a6c/no-step-index/NoStepIndex/Examples/ProgramLogic/Foundations/Callback.lean#L86-L181), let `V G a` be the validity of the call claim for `a` at decoder `D G`, with the provisional call interface and postcondition `True`. [`Generated V`](https://github.com/mit-pdos/lantana/blob/ec61f3451a20958cb06181d07449c82cdb088a6c/no-step-index/NoStepIndex/Model/Knowledge/Knowledge.lean#L56-L75) is the least class closed under application of `V` and arbitrary meets, including the empty meet. Its meet is `K`. Thus `K` is itself generated and `K a ⊢ G a` for every generated `G`. The [knowledge rules](https://github.com/mit-pdos/lantana/blob/ec61f3451a20958cb06181d07449c82cdb088a6c/no-step-index/NoStepIndex/ProgramLogic/Knowledge/Claims.lean#L363-L432) supply claim introduction, coinduction and execution.

To establish `K (exchange ℓ)` from the handle, the existing proof takes a pure step and works at arbitrary generated `G`. It may use its self hypothesis to close the invariant with `□ G (exchange ℓ)`. It got `□ G v` for the old occupant when it opened the same invariant. After closing it can call `v` using `gwp_run_post` and the provisional interface. The old occupant may be `exchange ℓ` itself. Once the claim is known, `known_pwp` gives the closed WP. The role of the front end is exactly to make the body equation true at all these `G`.

This is same-rank storage of a callable specification. It supplies the established knowledge API. It gives no general conversion of an arbitrary closed WP into a known claim. The experiment proves HeapLang safety and does not establish Lantana liveness.

### Directional laws are separate proofs

The archive defines `Moves σ p` **outside** `Code`. For persistent context `Q` and candidates `G,G′`, assume

$$
\begin{array}{ll}
Q * G(a) \vdash G'(a) & \text{for each positive input } a,\\
Q * G'(a) \vdash G(a) & \text{for each negative input } a.
\end{array}
$$

Then `Moves` gives `Q ∗ p.body G ⊢ p.body G′`. With supported candidates the same judgment applies to the decoded code. The separate sets of inputs may overlap. For this fragment the law for `body` holds even before imposing support. Other extensions may need the weaker version restricted to supported inputs.

| Expression | Sufficient evidence for replacement | What the user still owes |
|---|---|---|
| `□ G a` | Forward direction | Establish the claim using its introduction rule |
| `G a -∗ False` | Reverse direction | Supply the wand for the required argument, or prove it uniformly |
| `G a -∗ G b` | Reverse at `a` and forward at `b` | Both conversions if transporting an existing wand |
| `invU N r p.code` | None when `p.code` is fixed | The current interpretation of `p` to allocate or reclose |

These are sufficient structural requirements. Particular assertions can admit stronger laws. Taking `G := K` and `G′` generated gives the forward direction. Negativity exposes the missing reverse direction. A library can accept a continuation proved uniformly for the relevant candidates or prove a particular conversion. Syntax alone cannot justify reusing every original client wand. Also, proving a transport law does not prove the transported assertion.

`Handles.lean` checks both stability of the handle for `ask a -∗ False` and the allocation rule from `G a -∗ False` at supported `G`. The handle ignores the child’s meaning. The allocation rule uses it. This example separates **raw observation** from negative dependence on a semantic input.

### A checked counterexample to overly aggressive rewriting

Choose `p` to be the raw representative of `emp` and `q` to be a separating node with two children `p`. Every interpreter implementing BI reads them equally, for every `G`. The first code is a leaf, the other a node. The [point world of a registry tag](https://github.com/mit-pdos/lantana/blob/ec61f3451a20958cb06181d07449c82cdb088a6c/no-step-index/NoStepIndex/Model/InvTower/Registry.lean#L242-L265) owns the tag for `p` and could own the tag for `q` only if their codes coincided. Consequently their exact tag predicates differ. The proof is `same_read_different_tags` in `Identity.lean`.

The consequence for automation is precise. Rewriting a decoded BI goal by `correct` is sound. Replacing a raw child under an arbitrary code-observing constructor by a semantically equivalent one needs an additional theorem. Preserve the original code when opening and closing. This result concerns registry tags. It makes no claim that every abstract invariant handle distinguishes every pair of tags.

## 5. A practical extension policy

| Need | Mechanism | New obligation |
|---|---|---|
| New heap predicate with lower support | `atom` | `Fits r P`, normally from the library |
| Ordinary new data type | `someData` or the corresponding universal binder | None per type |
| Structural recursion over a list | Lean recursion returning `Built` | User-facing equations and any desired transport proof |
| New type constructor applied to lower or other library sorts | `Ty.ext` | Small tag, argument positions and type action |
| New modality or resource operation | `Sig`, `Alg` and local constructor | Rank preservation, plus any advertised replacement laws |
| A graph of potentially cyclic handles | Small stable names, e.g. locations, and a library decoder | Handle and opening rules using those names |
| A positive equation that reads other names’ meanings | Existing `SubBlock` infrastructure | Monotonicity in the recursive decoder and rank preservation |
| A call that can reuse the same invariant | Knowledge claim | Validity at the required provisional candidates |

A recursive Lean definition over finite lists is different from a heap cycle. A tree containing the entire next tree cannot directly describe a cycle. For cyclic structures, keep node identifiers and form handles to those identifiers. If the body needs the other node's **meaning**, the recursive decoder parameter `R` and the knowledge parameter `G` must be tracked independently. A wand might reverse one and ignore the other. The generic `Alg` in the archive has no `R` argument.

The production integration I would try is a sum of root-name families and the expression family. Use [`LabelIn`](https://github.com/mit-pdos/lantana/blob/ec61f3451a20958cb06181d07449c82cdb088a6c/no-step-index/NoStepIndex/Model/Labels/Signature.lean#L40-L65) for injection of whole name families and [`SubBlock`](https://github.com/mit-pdos/lantana/blob/ec61f3451a20958cb06181d07449c82cdb088a6c/no-step-index/NoStepIndex/Model/Labels/Block.lean#L49-L73) for monotone recursive decoders. Use CRIS-style slots for operations that can nest **inside** expressions. For a fixed `G`, the structural evaluator in the archive is independent of `R` and so is trivially monotone in `R`. Introduce explicit dependencies on `R` only where needed, with a separate proof of monotonicity. This integration with open blocks remains a proposal.

### Linking and priorities

* Prove a library in an abstract ambient signature, given a chosen inclusion and the interpretation law at that inclusion. Bundle those witnesses once in the library context. Choose explicit paths if an operation is installed twice. Keep the same paths for every module sharing a stored name.
* Fix the signature when instantiating a tower. The experiment checks a single client theorem at a one-slot signature and at a two-slot signature with an additional operation and a new type constructor. This is proof reuse by instantiation. Migrating an already allocated tag across two different worlds would require a separate relation between them.
* Start with generic logical constructors, native supported leaves, claim references and original-code handles. Add the remaining BI operations with their own preservation and replacement lemmas. Keep interpretation available even when a strong contextual rule is unavailable.
* Before expanding the core further, test a library that abstracts over another library’s claim interface in a mixed-variance continuation. Keep that experiment separate from interpreting the operators. The present evidence covers modular syntax and callback safety. It does not settle the full xv6 switch or the unrestricted task-queue API.

## 6. Replay and review

Unpack `lantana-cris-syntax.zip`. From the extracted directory run

```sh
bash check.sh /path/to/lantana/no-step-index
```

Use the pinned revision above and its Lean 4.34.1 toolchain. The script builds the imports and compiles fresh copies of the eight modules in a temporary directory. It checks the printed dependencies for 30 selected declarations against `propext`, `Classical.choice` and `Quot.sound`. The replay passed. The log is included.

Read `Core.lean` for the reduction theorem and rank proof, `Client.lean` for the one-definition interface, and `Link.lean` for the two assemblies. `Logic.lean` implements the binder extension and a small BI fragment. `Handles.lean` and `Identity.lean` isolate raw-code behavior. `Transport.lean` proves the signed rules, and `Collections.lean` checks structural recursion.


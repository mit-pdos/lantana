# Separating resource stratification and consistent knowledge in Lantana

A design and checked Lean refactoring of the [theory prototype](https://github.com/mit-pdos/lantana/tree/374ca948f46dfac31200ee363e1e9b21109c158b/no-step-index) with the [general ghost-state overlay](https://github.com/mit-pdos/lantana/tree/cce96b157d8356fb0591ce479dac132d0e5f41f4/docs/ghost-state-check).

## Recommendation

**Keep both foundations. Give each its own starting point, its own example that reaches a useful conclusion, and a short list of theorems that the combined development may use.** The place to bring them together is a proof that validation preserves a bound on the resources a claim can observe.

The simplest way to review the accompanying package is to open three files.

1. `Separate/Native.lean` saves a proposition, then saves the receipt. It uses no consistent knowledge, program logic, or invariant registry.
2. `Separate/Knowledge.lean` solves a two-claim problem whose exact recursive equation has no solution. Its results are stated over orders and ordinary propositions. It has no rank, invariant, or program parameter.
3. `Separate/Join.lean` combines the two at the model level. No weakest precondition occurs in the file.

The next example tests the organization with a real program. `Separate/Protocol.lean` proves one HeapLang callback protocol. `Separate/Flat.lean` realizes it on a heap and one registry. `Separate/Combined.lean` realizes the **same proof** on the tower, then gives a fresh client the freedom to add private state through native storage. `Separate/Refinement.lean` checks exactly when two different decoder definitions give the same knowledge.

I would use this order in a paper or review guide even if the build processes both branches in parallel.

## 1. Where the existing organization causes confusion

The [existing proposal](https://github.com/mit-pdos/lantana/blob/cce96b157d8356fb0591ce479dac132d0e5f41f4/docs/prototype-redesign-model-and-program-logic.md) separates the model from the program logic. That distinction is useful. A second, independent distinction is needed inside each part.

| Layer | Common infrastructure | Semantic stratification | Consistent knowledge | Combination |
|---|---|---|---|---|
| Model | BI, ghost ownership, complete lattices, labelled registry and arbitrary decoder | Truncation, support, representation, exact native storage | Validation, generated candidates, consistent solutions | Preservation of support, named interpretation and representation |
| Program logic | Generic updates, relative WP, linking and adequacy | Locality at a restricted domain, weakening to larger domains | Claims, provisional calls, guarded closing | Validation of claims preserves locality |
| Worked example | A heap cell and a callback | Save an arbitrary supported client package | Execute a callback that installs itself | A higher native invariant supplies a lower recursive callback |

I audited the transitive imports of the original manifest. The markers are `Model.Tower.Rank` and `Model.Knowledge.Knowledge`. The numbers classify source dependencies, so a module counted under both may need both only because of one imported convenience lemma.

| Original check list | Neither marker | Ranks only | Knowledge only | Both | Total |
|---|---:|---:|---:|---:|---:|
| Library | 44 | 31 | 14 | 7 | 96 |
| Examples | 7 | 30 | 7 | 9 | 53 |

The independent parts already exist. In particular, `ProgramLogic.Judgment.Adequacy` imports neither foundation, `ProgramLogic.Level.Level` reaches only ranks, and `ProgramLogic.Knowledge.Claims` reaches only knowledge. The confusing part is often the first example or import a reader encounters.

For example, [StoredTaskFlat](https://github.com/mit-pdos/lantana/blob/374ca948f46dfac31200ee363e1e9b21109c158b/no-step-index/NoStepIndex/Examples/ProgramLogic/Knowledge/StoredTaskFlat.lean) removes rank conditions from the argument while importing `StoredTask`, which supplies a tower-based model. A reader can reasonably wonder whether the knowledge technique depends on that model. The flat example in this package removes the dependency from the actual resource algebra and reaches a safety theorem.

## 2. The common interface

In familiar Iris terms, separate **what a ghost cell agrees on** from **what opening it gives you**.

Fix an ordinary type of raw labels $L$. The [registry](https://github.com/mit-pdos/lantana/blob/374ca948f46dfac31200ee363e1e9b21109c158b/no-step-index/NoStepIndex/Model/Inv/Registry.lean) provides persistent tags, allocation, enabled and disabled tokens, and the laws relating them. A tag agrees on a raw label. None of those operations needs to compute what the label means.

Once the assertion type exists, supply a decoder $d:L\to\mathsf{iProp}$. The invariant library defines world satisfaction relative to a domain of names $S$ and this decoder. A handle for a particular namespace and label can be defined before $d$ is chosen. Opening it under $d$ produces $d(c)$ and the corresponding closing rule. The generic WP and its adequacy theorem can likewise be parameterized by $S,d$.

This gives each foundation a precise job. The rank construction explains how raw data can faithfully represent a rich class of assertions. Knowledge explains how to justify a recursive protocol that refers to a candidate interpretation of its own labels. Neither construction has to define opening or the program semantics a second time.

```mermaid
flowchart TD
    A["BI and orders"] --> R["Ranked resources"]
    A --> K["Consistent knowledge"]
    A --> I["Registry and arbitrary decoder"]
    I --> W["Generic WP and linking"]
    R --> N["Native storage"]
    R --> J["Support preservation"]
    K --> J
    K --> C["Claims and guarded closing"]
    W --> C
    I --> F["Flat registry instance"]
    C --> P["One callback proof"]
    F --> X["Flat safety"]
    P --> X
    P --> Y["Ranked safety and reuse"]
    J --> Y
    N --> Y
```

The arrows express proof dependencies at the level of concepts. The concrete algebra for the combined development must be chosen once. One cannot generally take a fact proved about the concrete flat assertion type and reinterpret it as a fact about the concrete tower assertion type. The shared artifact is the proof parameterized by the interface.

## 3. First foundation — exact storage

Start with the base algebra and ranked components. There is one type of full-world assertions. Write $w|_r$ for the part of a world visible strictly below $r$. Informally, `Fits r P` says that replacing the rest of the world cannot change the truth of $P$.

The tower provides a carrier $C_r$ of predicates on the lower world, a representation map, and a lift. The basic theorem is

$$
\mathsf{Fits}_r(P)\quad\Longrightarrow\quad
\mathsf{lift}_r(\mathsf{repr}_r(P))=P.
$$

For this chapter take the application signature to be empty. A cell at rank $r$ can store an element of $C_r$. A client may choose any assertion satisfying the premise, even one unknown to the library author. The storage can remember it exactly.

In `Separate/Native.lean` the first theorem gives both directions.

$$
\mathsf{Storable}(\mathsf{noLabelDec},r,P)
\quad\Longleftrightarrow\quad \mathsf{Fits}_r(P).
$$

The example `receipt_rank` then shows a strict boundary. A receipt for a particular saved label at $r$ observes the new cell. It cannot be stored natively at $r$. It can be stored at $r+1$. The theorem `save_twice` performs both allocations for arbitrary supported $P$.

This example explains why a hierarchy is useful before introducing any recursive specification. The second resource is a proposition *about ownership of the first*. The client gets to use that proposition as data in the next storage operation.

### Add names only after this example

The [ghost-state overlay](https://github.com/mit-pdos/lantana/blob/cce96b157d8356fb0591ce479dac132d0e5f41f4/docs/ghost-state-check/NoStepIndex/Model/Ghost/Labels.lean) allows a preselected signature $U$ to carry parameters from $C_r$. A label at $r$ now has type

$$
C_r + U(C_r).
$$

The left branch decodes by lifting. The right branch decodes by a family $D_r$ supplied after construction of the world. No solver has been chosen yet. A body may even mention its own tag directly, since the tag depends only on the raw label.

The second useful theorem in `Native.lean` is the exact representation criterion

$$
\boxed{\quad
\mathsf{Storable}(D,r,P)
\iff
\mathsf{Fits}_r(P)\ \lor\ \exists u.\ D_r(u)=P
\quad}
$$

The proof is case analysis on a sum. This is the best place to draw the boundary between storage and recursion. A named representation requires a code and its decoding equation. A proof of $\mathsf{Fits}_{r+1}(P)$ alone is insufficient, as the empty signature illustrates. Conversely a named representation can be supplied without consistent knowledge.

The condition `Stratified D` requires the body of each name at $r$ to fit at $r+1$. This lets locality arguments bound the resources seen by world satisfaction. The generic rule for opening a labelled invariant under a chosen decoder already makes sense before proving locality.

## 4. Second foundation — justifying a recursive claim

Forget the resource algebra. Take a complete lattice of candidates, an arbitrary operator $V$, and the order $\le$. For families of assertions the order will eventually be pointwise entailment.

Start with the canonical construction used by the logic. Let $\mathcal G_V$ be the least class of candidates closed under applying $V$ and under arbitrary meets, including the empty meet. Set

$$
K=\bigwedge\mathcal G_V.
$$

Because the class is meet-closed, $K$ itself belongs to it. Then $V(K)$ belongs to it as well, giving $K\le V(K)$. This is the basic elimination principle. A useful introduction rule is

$$
\frac{\forall G\in\mathcal G_V.\quad
   X\le G\ \Longrightarrow\ X\le V(G)}
 {X\le K}.
$$

Prove $X\le G$ by induction on generation. Meets preserve that assertion and the premise handles the application step. This rule is where the producer’s proof gets to use its own proposed claims.

### A two-claim calculation

Take two claims $a,b$. Let $a$ always validate. Let $b$ validate precisely when the proposed knowledge omits $b$.

| Candidate $G$ encountered in generation | $V(G)$ |
|---|---|
| $\{a,b\}$ | $\{a\}$ |
| $\{a\}$ | $\{a,b\}$ |

The two rows are closed under meets and cover the generated class. Their intersection is $\{a\}$. Exact recursion would require $b\in G$ iff $b\notin G$. Yet there is still useful knowledge. The accepted claim $a$ can be used safely and the unsupported claim $b$ is excluded. `Separate/Knowledge.lean` checks both conclusions and the lack of a fixed point.

This is also why I would introduce the [more general robust construction](https://github.com/mit-pdos/lantana/blob/374ca948f46dfac31200ee363e1e9b21109c158b/no-step-index/NoStepIndex/Model/Knowledge/Knowledge.lean#L116) later. The implementation defines knowledge using a greatest fixed point of a monotone robust operator. [Its canonical specialization](https://github.com/mit-pdos/lantana/blob/374ca948f46dfac31200ee363e1e9b21109c158b/no-step-index/NoStepIndex/Model/Knowledge/Knowledge.lean#L212) is exactly the meet above. The meet presentation is sufficient for the first proof, the combination theorem, and the refactoring argument below.

### Only then add program execution

Choose $G:\mathsf{Claim}\to\mathsf{iProp}$. The decoder $d_G$ can place $G(c)$ in an invariant. [Claims.valid](https://github.com/mit-pdos/lantana/blob/374ca948f46dfac31200ee363e1e9b21109c158b/no-step-index/NoStepIndex/ProgramLogic/Knowledge/Claims.lean#L153) asks the program to take a genuine step into a judgment where running claims of $G$ is a licensed operation. Without the guard, the purported verification of a callback could immediately invoke the very same license.

There are two different proofs here. Consistency gives $K\le V(K)$. Guarded closing justifies the provisional operation and yields [known_pwp](https://github.com/mit-pdos/lantana/blob/374ca948f46dfac31200ee363e1e9b21109c158b/no-step-index/NoStepIndex/ProgramLogic/Knowledge/Claims.lean#L425) under the final decoder. An arbitrary lattice post-fixed point by itself has no operational safety content.

For the first programming example choose the actual flat algebra

$$
\mathsf{HeapCam}\ \times\ (\mathbb N\to\mathsf{Cell}(\mathsf{Loc})).
$$

A raw label is just a location. The task cell has the intended body

$$
B(G,\ell)=\exists t.\ \ell\mapsto t * \Box G(t).
$$

The callback atomically exchanges itself into the cell and invokes the old occupant. The proof gets a proposed claim for itself, opens the handle, reads the old occupant’s claim, installs its own claim, closes, and runs the old claim. The two callbacks may coincide. The closed example starts from an empty heap and may loop. The theorem proves safety. A linear transfer protocol, such as the Lantana queue, uses a spatial claim in place of the persistent claim in this particular cell.

## 5. The bridge — preservation, representation and execution

The mathematical connection is a single induction principle that already exists as [Generated.mem](https://github.com/mit-pdos/lantana/blob/374ca948f46dfac31200ee363e1e9b21109c158b/no-step-index/NoStepIndex/Model/Knowledge/Knowledge.lean#L221).

> If a property of candidates is closed under arbitrary meets and preserved by validation, every generated candidate has the property.

On the resource side choose

$$
M_b(G)=\forall c.\ \mathsf{Fits}_b(G(c)).
$$

Arbitrary meets preserve $M_b$ by the semantics of support. The knowledge side supplies the induction principle. The combined proof must show just

$$
\forall G.\ M_b(G)\Longrightarrow M_b(V(G)).
$$

Then both $M_b(K)$ and $M_b(G)$ for **every generated** $G$ follow. The latter is essential. To verify a callback that stores itself, the submission proof must close the invariant under a candidate $G$, before anyone specializes the proof to $K$.

### A precise interface for the callback proof

`Separate/Protocol.lean` introduces a small `Layout` consisting of a domain, a namespace, a location-to-label map, and a parameterized decoder. `Layout.Realizes` requires inclusion of the namespace, enough fresh admissible names, and the equation

$$
\forall G\in\mathcal G_V,\ell.\qquad
d_G(\mathsf{code}(\ell))=B(G,\ell).
$$

This interface hides *why* the equation holds. That is what makes the same proof usable twice.

| Obligation | Flat implementation | Ranked implementation at $b=r+1$ |
|---|---|---|
| World | Heap and one registry | Heap base, ranked registry and saved propositions |
| Name domain | All names | Names of rank less than $b$ |
| Cell code | $\ell$ | Rank $r$, application label $\ell$ |
| Body of the cell | $B(G,\ell)$ by definition | $B(\mathsf{floor}_{b}\circ G,\ell)$ |
| Proof of the requested equation | Reflexivity | Every generated $G$ fits at $b$, so each floor disappears |
| Closed program proof | `realizes.demo_closed` | `(realizes r).demo_closed` |

The ranked decoder in the package applies the appropriate floor at every slot rank. This makes the decoder stratified on *all* candidates. The claim proof asks for the unprojected equation only at its own active rank and only for generated candidates.

The model proof in `Separate/Join.lean` makes the premises visible. `two_routes` takes a code, an equation for its interpretation, and a locality proof. It concludes that this specific body has a named representation at $r$ and fits at $r+1$, where it can be stored natively.

For program claims the preservation premise is established by `Claims.AtLevel.fits_valid`. Its inputs are locality of world satisfaction at supported candidates, mask containment, locality of postconditions, state interpretation and fork postcondition, and locality preservation by the ambient interface. The program-specific verification is concentrated here. The generic knowledge development remains independent of all these inputs.

### An example that uses both foundations together

Suppose $K(t)$ is the closed callback claim for a rank-$r$ cell. A different client picks an arbitrary $P$ fitting at $r+1$. Give it the invariant

$$
\mathsf{invP}_{r+1}\big(P * \Box K(t)\big).
$$

The client can choose $P$ after the application codes and knowledge have been fixed. It does not have to add a constructor for $P$ or solve the callback equations again.

In `Separate/Combined.lean` the theorem `outer_run` opens this native invariant, retains a copy of the task claim, returns the private state and original claim, closes the mask, then executes the callback. Weakening moves its judgment from the smaller domain to the larger one. `save_both` also uses the saved-proposition library in the same world. One receipt describes the named body at $r$, the second describes the native package at $r+1$.

This is the example I would use to justify the two foundations together. Knowledge handles the callback’s recursive contract. The tower lets a later client abstract over new private assertions. The protocol author never has to see those assertions.

## 6. A useful test for future simplifications

Keeping two foundations separate raises a natural concern. Could changing the ranked implementation change what the knowledge solver selects, even when the final invariant equation looks the same?

I proved a sufficient criterion for the canonical generated construction in `Separate/Knowledge.lean`. On one lattice, suppose two validators satisfy

$$
\forall G\in\mathcal G_V.\quad V(G)=W(G).
$$

Then $\mathcal G_V=\mathcal G_W$ and $K_V=K_W$. It suffices to check candidates of the **old** operator.

For one inclusion, induct on generation by $V$ and replace each application by $W$ using agreement. For the other, observe that $\mathcal G_V$ is closed under $W$ by the same agreement. Finally, take meets. There is no uniqueness assumption.

`Separate/Join.lean` derives the practical rule `same_on_support`. Prove that $V$ preserves support and compare $V$ and $W$ only on supported candidates. `Separate/Refinement.lean` applies the rule to the actual task protocol at rank zero. For a candidate fitting at one, every floor at $s+1$ leaves it unchanged. Removing all the decoder floors gives the same selected task family. The final simpler decoder is stratified.

Three boundaries prevent misusing this result.

- It compares operators on the same carrier. The flat and tower instances share a verification proof. No equality between their assertion types is claimed.
- The unrestricted floor-removal result above is proved for the first active rank. For a higher active rank, lower slots may still see a different meaning. A new comparison must address those slots.
- Changing simultaneous closure into staged closure can change the solution. [Strata.lean](https://github.com/mit-pdos/lantana/blob/374ca948f46dfac31200ee363e1e9b21109c158b/no-step-index/NoStepIndex/Model/Regimes/Strata.lean#L83) proves counterexamples to both inclusion directions. Separating source modules should preserve the group of claims being solved together unless a separate argument justifies the change.

## 7. Concrete source organization

The package contains a working refactoring. It preserves the original `NoStepIndex` root for existing clients and adds a small `Separate` root with the review examples. Import narrow modules for ordinary proofs. The umbrella imports are useful for integration tests.

### Changes made in the package

| New implementation location | What moved there |
|---|---|
| `Model/Labels/Data` | Raw signature sums and injections. Neither foundation is needed. |
| `Model/Labels/BlockCore` and `OpenBlock` | The contract of a positive block, open composition and the meaning of satisfying a block. These need ranked labels and can be read before selecting a solver. |
| `Model/Regimes/BIMeasureCore` | Generic measured-knowledge rules, without a tower. |
| `ProgramLogic/Judgment/Licence` | A family of token-gated call specifications. Both foundations are optional. |
| `ProgramLogic/Level/Licence` and `Level/Floor` | Locality of such calls and the native WP floor rule. The latter now has a direct proof by locality and weakening. |
| `ProgramLogic/Knowledge/Closing` and `Stored/Basic` | Closing a consistent set of calls, and the generic monotone reading of stored judgments. |
| `Model/Combined/{Support,Measured,Block,Signature,Descent}` | The five mixed model implementations. |
| `ProgramLogic/Combined/{Claims,Stored}` | The two mixed program-logic implementations. |

Ten old paths are compatibility imports, including the seven former locations of mixed implementations. There are six newly extracted modules. The audit checks that mixed library implementations outside the two `Combined` directories have not crept back in. The old import shims are explicitly identified.

I retained the original independent `Model/Tower`, `Model/Ghost`, `Model/Inv`, `Model/InvTower`, `ProgramLogic/Judgment` and `ProgramLogic/Level` developments. The placement of algebraic infrastructure inside broader directories is less important than the transitive dependency boundary. A single `import` of an overly broad convenience file can erase that boundary.

### Rules I would keep in code review

1. The rank-only route must reach a useful example of higher-order storage. The knowledge-only route must reach a closed program theorem on a carrier without ranks. Check both in CI.
2. A protocol proof may ask for a decoding equation at the candidates it encounters. Keep representation choices such as `floor` inside implementations of this equation.
3. Treat support, existence of a representation, and execution as separate conclusions. Each theorem should say which it supplies.
4. Keep the raw signature fixed while solving claims. Combining two signatures is straightforward at the data level. Combining their already closed meanings requires an argument. Disjoint namespaces alone need not imply that the corresponding names admit disjoint labels.
5. For a larger domain, preserve the meanings of labels accessible to the smaller domain. `subWorld_cut_dec` supplies an update-transport rule under agreement. Immediate equality of saved propositions can require stronger evidence than logical equivalence of decoded bodies.
6. Keep three different operations distinct in exposition. `cut b` restricts which names an update can access. `floor b` restricts which resources support an assertion. `knownAt u` bounds a knowledge construction on an arbitrary lattice. A proof order for temporal evidence is another separate concept.

## 8. Applying this organization to the Lantana port

The deliverable restructures the higher-order ghost-state prototype. The [actual Lantana port](https://github.com/mit-pdos/lantana/blob/cce96b157d8356fb0591ce479dac132d0e5f41f4/docs/port-without-step-indexing.md#L58) has a separate base-logic implementation. I would migrate it in the following order.

1. Put the model of obligations, histories, ordinary ghost state, the program step, and the interfaces required by `lWP` in the common development wherever their statements permit. Keep the resource interpretation explicit.
2. Put supported saved guarantees, generic lock payloads, and the representation of bounded promise formulas on the ranked side. Isolate their assumptions as lemmas about support, representation and agreement.
3. Specify recursive tasks against an abstract proposed family. Keep the bill, parent, fuel and discharge obligations in the program proof. The Lantana queue transfers a linear claim. The persistent copy used by the HeapLang demonstration is specific to that demonstration.
4. Put the actual choice of labels, decoder, resource support proofs, and the interpretation of selected claims in the combined layer. Treat the well-founded order for certification of trace evidence independently of resource support.
5. Use the reentrant client and stable-flag client as integration tests. The desirable result is a single client proof with all rank reasoning confined to representation and linking lemmas.

## Verification and scope

The package was assembled from `agent/no-step-index-theory` at `374ca948f46dfac31200ee363e1e9b21109c158b` and `agent/no-step-index-port` at `cce96b157d8356fb0591ce479dac132d0e5f41f4`. It builds with Lean 4.34.1 and the upstream dependency pins. The archive contains the source, a reading guide, assembly and audit tools, and verification logs.

The build covers every module on the overlay’s original 149-module passing list, the extracted modules and compatibility imports, and the eight `Separate` modules. The overlay’s [status list](https://github.com/mit-pdos/lantana/blob/cce96b157d8356fb0591ce479dac132d0e5f41f4/docs/ghost-state-check/status.txt) records another 21 example files outside that check. They are excluded here. The comparison of the old and new `NoStepIndex` roots matched 5,822 declaration names and normalized printed type expressions. This checks the exposed statements under the supplied filter. It does not guarantee identical elaboration behavior for every downstream proof or preserve the identity of proof terms.

The most important regression test is small. Keep `Separate/Protocol.lean` free of rank imports, `Separate/Native.lean` free of knowledge imports, and `Separate/Join.lean` free of program logic. A reviewer should be able to understand any two of those files without reading the whole system.


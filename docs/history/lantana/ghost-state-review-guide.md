# How a callback can use the invariant that stores it

*A reading guide to Lantana’s no-step-index prototype and its general ghost-state redesign, for the Iris reader*

Consider one shared reference, initialized to a function that does nothing. All writers promise to leave a safe callback in it. Here is a particularly interesting writer.

```text
exchange ℓ = rec self _ := (xchg(ℓ, self)) ()
```

It installs itself and calls the previous occupant. The returned value may be a different client’s function or the very same closure. We want to prove safety knowing only the cell invariant. Keep two lines of that proof in mind.

1. **At the store**, why may I say that `self` satisfies the contract I am in the middle of proving?
2. **At the call**, why may I run the unknown function I just got from the invariant, even if it immediately opens this very invariant?

This guide builds up to a checked proof of both lines. The companion Lean example is new. The repository already has separate examples of each line in [StoredTask](https://github.com/mit-pdos/lantana/blob/374ca948f46dfac31200ee363e1e9b21109c158b/no-step-index/NoStepIndex/Examples/ProgramLogic/Knowledge/StoredTask.lean#L305-L356).

## 1. The Iris proof you already know

In Iris you might choose this invariant body, with the WP at the full mask.

$$
I_\ell = \exists t.\; \ell\mapsto t * \Box\,\mathrm{WP}(t\;())\{\_,\mathrm{True}\}.
$$

To prove the WP of `exchange ℓ ()`, you can use Löb induction, take the β-step, open around the atomic exchange, put the recursive specification back with the new contents, close, and use the old specification. There are two different uses of guarded recursion in the background.

- **Making sense of the assertions.** The interpretation of invariants and saved propositions lives in a world whose resources can themselves contain propositions. Iris solves a recursive domain equation using local contractiveness. The ordinary invariant accessor exposes a later on the body.
- **Making sense of the proof.** A guarded recursive hypothesis can be used after taking a step. The familiar proof can invoke this principle at the level of assertions.

The prototype separates these jobs further. A well-founded hierarchy builds the resource types. A decoder assigns meanings to stored data. Consistent knowledge justifies recursive contracts in those meanings. The program logic proves that certain recursive calls can be assumed after a step. The last two pieces have different soundness arguments.

For the Iris reference points, see the [Iris 4.0 reference](https://plv.mpi-sws.org/iris/appendix-4.0.pdf), especially the recursive domain construction, the invariant rules, and the counterexamples in §11.

### Which source am I reading?

The [directory you linked](https://github.com/mit-pdos/lantana/blob/17664f7b40d5f51884d7dd529443a88f2460c787/docs/ghost-state-check/README.md) is a **partial overlay** at `17664f7`. Its base is the [main prototype at 374ca94](https://github.com/mit-pdos/lantana/tree/374ca948f46dfac31200ee363e1e9b21109c158b/no-step-index/NoStepIndex) on `agent/no-step-index-theory`. Use that commit for inherited files. The package beside the linked directory on the port branch is older.

The main prototype already has knowledge, invariants, program logic and examples. Its world has a particular higher-order resource built in, the invariant registry. **The overlay makes the choice of higher-order resources a parameter.** You can now build invariants and saved propositions as independent libraries that coexist in one world. The generic knowledge argument still works. Links to mechanically ported examples below point to the readable sources at the base commit. Their generated copies have the new world parameter.

## 2. Start with a resource that can store assertions

Suppose we want agreement on propositions. A direct attempt would use `Agree iProp` inside the resource over which `iProp` is itself defined. Even before invoking an invariant or running any code, the type definition goes in a circle.

The main idea is easy to see by constructing three ranks by hand. Let $B$ be a resource algebra for the heap and any first-order ghost state. Let $F(X)$ be the type of ghost state we want when we can store data of type $X$. Write $C_r$ for the available predicate data at rank $r$.

$$
\begin{aligned}
C_0 &= B \to \mathrm{Prop},\\
C_1 &= (B \times F(C_0)) \to \mathrm{Prop},\\
C_2 &= (B \times F(C_0) \times F(C_1)) \to \mathrm{Prop}.
\end{aligned}
$$

When building $F(C_1)$ we already have $C_1$. There is no recursive occurrence left to guard in $F$. In [World](https://github.com/mit-pdos/lantana/blob/17664f7b40d5f51884d7dd529443a88f2460c787/docs/ghost-state-check/NoStepIndex/Model/Tower/World.lean#L63-L106), `GF` is just a type constructor here. To use it for the logic we need a unital resource algebra for each instance. No action on morphisms or contractiveness proof is needed to form this tower.

For a general well-founded rank order the construction is

$$
H_{<r}=B\times\prod_{s<r}F(C_s),\qquad C_r=H_{<r}\to\mathrm{Prop},
\qquad W=B\times\prod_r F(C_r).
$$

Now form a **single** type of assertions `iProp = Pred W`. An assertion is an upward-closed predicate on valid resources. The elements of $C_r$ are raw predicates, which makes the type construction independent of the algebraic proofs. Only the lifted version has to be a BI assertion. See [Pred](https://github.com/mit-pdos/lantana/blob/374ca948f46dfac31200ee363e1e9b21109c158b/no-step-index/NoStepIndex/Model/Logic/Pred.lean#L28-L40) and [Fits](https://github.com/mit-pdos/lantana/blob/17664f7b40d5f51884d7dd529443a88f2460c787/docs/ghost-state-check/NoStepIndex/Model/Tower/Fits.lean#L37-L58).

A rank measures **which coordinates of the resource can affect truth**. An execution can take a million steps at the same rank. In the other direction, a single assertion can depend on many ranks without taking any steps. The proof mode still has a `▷` because it reuses Iris-Lean’s BI interfaces. [Its interpretation is True](https://github.com/mit-pdos/lantana/blob/374ca948f46dfac31200ee363e1e9b21109c158b/no-step-index/NoStepIndex/Model/Logic/Pred.lean#L118), so a Löb premise would already require the conclusion.

### The off-by-one that matters

`Fits b P` says that any two valid worlds agreeing on $B$ and ranks strictly below $b$ agree on $P$. `HasRank` is how Lean finds a sufficient bound. In particular,

| Assertion or operation | What it can observe |
|---|---|
| Heap points-to in the base | Fits at 0 |
| Owning a nontrivial rank-0 entry | Needs access to rank 0, so fits at 1 |
| A native predicate stored at rank 0 | Sees only the base |
| A native predicate stored at rank 1 | Can speak about the rank-0 entry |
| WP over `cut 1`, with the level hypotheses below | Can open rank-0 invariants and fits at 1 |

`repr b P` evaluates $P$ with coordinates from $b$ upwards replaced by units. `lift b` takes an upward closure and reads the result on the projection of the real world. The composite is [floor](https://github.com/mit-pdos/lantana/blob/17664f7b40d5f51884d7dd529443a88f2460c787/docs/ghost-state-check/NoStepIndex/Model/Tower/Floor.lean).

$$
\mathrm{floor}_b(P)\vdash P,\qquad
\mathrm{Fits}(b,P)\ \Longrightarrow\ \mathrm{floor}_b(P)=P.
$$

Think of it as the most general sufficient condition for $P$ expressible using only the lower coordinates. It can be useless. For a rank-0 invariant handle, truncating at 0 erases the very tag that witnesses the handle. The proof [floor_cellInv](https://github.com/mit-pdos/lantana/blob/374ca948f46dfac31200ee363e1e9b21109c158b/no-step-index/NoStepIndex/Examples/ProgramLogic/Knowledge/StoredTask.lean#L171-L181) derives false from that floor. So “take the floor of the task specification at the cell’s rank” would miss the point of the example.


## 3. What the ghost-state redesign buys

Read [InvTower/Test](https://github.com/mit-pdos/lantana/blob/17664f7b40d5f51884d7dd529443a88f2460c787/docs/ghost-state-check/NoStepIndex/Model/InvTower/Test.lean#L15-L56) before the general implementation. The first example recovers the old world by `rfl`. The next few ask Lean to assemble two libraries in one world.

```lean
abbrev TestGF : Type → Type :=
  GProd (Over NoU RegF) (GNamed (Over NoU SavedF))
```

The left component is the invariant registry. The right component is a finite map of agreement resources for saved propositions. `NoU` means there are no application-specific labels in this test. Both components can already store lower-rank predicates. The registry supplies its own names, which explains why only the right component uses `GNamed`.

| Familiar Iris role | How to read the overlay |
|---|---|
| Choosing the ghost signature and proving membership | `GProd` assembles components. [GhostIn F GF](https://github.com/mit-pdos/lantana/blob/17664f7b40d5f51884d7dd529443a88f2460c787/docs/ghost-state-check/NoStepIndex/Model/Ghost/In.lean#L26-L46) embeds a component uniformly at each input type and proves the laws needed to lift its ownership rules. |
| `own γ a`, fresh names, validity and updates | [Named](https://github.com/mit-pdos/lantana/blob/17664f7b40d5f51884d7dd529443a88f2460c787/docs/ghost-state-check/NoStepIndex/Model/Ghost/Named.lean#L20-L68) gives `own r γ a`. Underneath, `ownIn` selects a component, `ownAt` selects a rank, and `ownGhost` owns a family across ranks. |
| Heap and ordinary ghost algebras | [BaseIn](https://github.com/mit-pdos/lantana/blob/17664f7b40d5f51884d7dd529443a88f2460c787/docs/ghost-state-check/NoStepIndex/Model/Ghost/Base.lean) and `BNamed` give the analogous facilities in $B$. These resources can be observed at every level. |
| Frame-preserving updates | [UpdV](https://github.com/mit-pdos/lantana/blob/17664f7b40d5f51884d7dd529443a88f2460c787/docs/ghost-state-check/NoStepIndex/Model/Ghost/Own.lean) quantifies over compatible frames with ordinary validity. For every such frame, some permitted outcome must remain compatible. |
| An invariant library’s ghost requirement | `InvIn GF U` asks for the registry component. The choice of interpretation is separate, and can be packaged as `LabelGS`. |

In particular, a library can now request only saved propositions. Previously saved propositions used invariant tags with an empty body. There was already exact agreement. The redesign lets allocation use a basic update on its own component, without masks, world satisfaction or a registry.

## 4. A rank-0 cell can still say something about itself

The type construction ruled out storing an arbitrary predicate about rank 0 directly at rank 0. Can we store the number 7 there? Certainly. Can an assertion that we write **after building the world** say “entry 7 holds the number 7”? Also yes.

That is the core idea of [Labels](https://github.com/mit-pdos/lantana/blob/17664f7b40d5f51884d7dd529443a88f2460c787/docs/ghost-state-check/NoStepIndex/Model/Ghost/Labels.lean#L34-L99). The data stored at rank $r$ can be either of two things.

$$
\mathrm{LabelAt}_r = C_r + U(C_r).
$$

- A **native label** contains a raw predicate $p$. It decodes to `lift r p`. For a fitting $P$, storing `repr r P` recovers precisely $P$.
- An **application label** contains data $u$ from a chosen signature. It decodes to $D(r,u)$. The signature is fixed when building the world. Its meaning is supplied afterwards. `Stratified D` allows that meaning to observe rank $r$ itself, up to the bound $r+1$.

`Over U F` just feeds this sum to $F$. The resource algebra operates on the sum as data. It never needs to run $D$ to check whether two entries agree.

The two useful implications are

$$
\mathrm{Fits}(r,P)\ \Longrightarrow\ \mathrm{Storable}(D,r,P)\
\Longrightarrow\ \mathrm{Fits}(r+1,P)
$$

for a stratified decoder. The middle means **there exists a label with precisely this meaning**. The upper bound alone does not provide such a label. A signature with no application labels makes that particularly clear. A fixed signature can still have infinitely many instances, for example a constructor `cell ℓ` for each heap location.

### A complete example with no WP and no knowledge

In [Saved](https://github.com/mit-pdos/lantana/blob/17664f7b40d5f51884d7dd529443a88f2460c787/docs/ghost-state-check/NoStepIndex/Model/Saved/Saved.lean#L39-L115), `saved r γ c` is persistent agreement on the discrete label $c$. The public predicate hides the representation.

$$
\mathrm{savedProp}(D,r,\gamma,P)
=\exists c.\;\ulcorner\mathrm{dec}_D(r,c)=P\urcorner \land \mathrm{saved}(r,\gamma,c).
$$

Two such facts for the same decoder, rank and key give $P=Q$ immediately. The very short proof goes from validity to equality of labels, then applies the same decoding function. There is **no general entailment to $P$** from having saved $P$. Agreement and possession of a body are different jobs.

Try [exists_savedProp_self](https://github.com/mit-pdos/lantana/blob/17664f7b40d5f51884d7dd529443a88f2460c787/docs/ghost-state-check/NoStepIndex/Model/Saved/Saved.lean#L193-L226). Choose a signature whose application labels are ghost keys. Define

$$
D(r,\gamma) = \mathrm{saved}(r,\gamma,\mathrm{inr}(\gamma)).
$$

Allocate a fresh $\gamma$ and put its own key there. The resulting saved proposition says of the very entry that stores it that it records its own key. `not_fits_selfD` shows why native storage at this rank could not express this. The definition of $D$ mentions ordinary ownership of data and calls no decoder recursively.

This explains why the usual Iris warning about immediate agreement on arbitrary saved propositions is relevant. Allowing a client to allocate **any** proposition at the chosen rank would change the rule. Here the client must exhibit a representation under the fixed decoder. The self-key construction only gives one specific family.

### How an invariant adds ownership of the body

An invariant handle is a persistent assertion about a registered label. For example $H_\ell=\mathrm{invU}(N,r,\mathrm{cell}(\ell))$. The actual invariant identity is a fresh pair $(r,i)$ within the namespace. The location $\ell$ is a parameter of the label. The callback $t$ will be an existential witness in the decoded body. These three things can vary independently.

The familiar Iris accounting is in [WSat](https://github.com/mit-pdos/lantana/blob/374ca948f46dfac31200ee363e1e9b21109c158b/no-step-index/NoStepIndex/Model/Inv/WSat.lean) and [FUpd](https://github.com/mit-pdos/lantana/blob/374ca948f46dfac31200ee363e1e9b21109c158b/no-step-index/NoStepIndex/Model/Inv/FUpd.lean#L26-L31). Suppressing bookkeeping for unused names, an entry contains

```text
tag k c ∗ ((d c ∗ ownD k) ∨ ownE {k})
```

When closed, the entry owns the interpreted body. When open, world satisfaction holds the enabling token instead. The accessor gives you the body immediately, removes the namespace from your mask, and demands the body back on closing. For [invP](https://github.com/mit-pdos/lantana/blob/17664f7b40d5f51884d7dd529443a88f2460c787/docs/ghost-state-check/NoStepIndex/Model/InvTower/Invariants.lean#L116) you get a native proposition. For [invU](https://github.com/mit-pdos/lantana/blob/17664f7b40d5f51884d7dd529443a88f2460c787/docs/ghost-state-check/NoStepIndex/Model/InvTower/Invariants.lean#L258-L297) you get $D(r,u)$.

A subtle feature is that the **handle is independent of the decoder**. The update judgment specifies the decoder that interprets the registered labels. A proof can be written parametrically in that decoder. This does not give a client permission to switch interpretations halfway through an execution.


## 5. The smallest example where knowledge helps

Start with [StoredUpdate](https://github.com/mit-pdos/lantana/blob/374ca948f46dfac31200ee363e1e9b21109c158b/no-step-index/NoStepIndex/Examples/Model/Knowledge/StoredUpdate.lean#L113-L160). There is no programming language here. A one-shot token is either pending or shot. Pending can be updated to shot. Shot is persistent. We would like a slot to store an update called `finish` which shoots the token **in the slot that stores the update**.

Try writing the desired specification directly. The body contains an update. The update is interpreted relative to world satisfaction. World satisfaction contains the body. Worse, the definition of fancy update is essentially

```text
wsat S d ∗ ownE E₁ -∗ |==> (wsat S d ∗ ownE E₂ ∗ P)
```

So the decoder occurs on **both sides of a wand**. Even a purely positive use of a task assertion in the displayed body does not give us monotonicity of the entire equation. We have a well-formed type of assertions, yet still need to justify the recursive promise.

### Leave one assertion abstract

Let $G$ assign an assertion to every claim. Here the interesting claim is `finish`. Assume nothing about whether $G(\mathrm{finish})$ can be executed. Define two ordinary, nonrecursive things in order.

1. Interpret the slot at $G$ as $(\mathrm{pending}\lor\mathrm{shot}) * \Box G(\mathrm{finish})$.
2. Define $V(G)(\mathrm{finish})$ to be the full-mask fancy update, using that interpretation, that returns $\mathrm{shot}$.

$G$ describes **what the slot carries**. $V(G)$ describes **what the promise must accomplish in that world**. $G$ is a mathematical family of spatial assertions. Holding $G(c)$ may cost resources. The explicit box is what permits copying it here.

Now prove the following entailment, where $H$ is the slot handle.

$$
\forall G.\quad H\vdash V(G)(\mathrm{finish}).
$$

Open the slot. Shoot the token if needed. Put back a copy of the shot token and the exact same opaque $\Box G(\mathrm{finish})$ that you found. Keep the other copy of shot. Done. You never used the mysterious promise to perform the action you were trying to justify. This is the entire proof of [finish_valid](https://github.com/mit-pdos/lantana/blob/374ca948f46dfac31200ee363e1e9b21109c158b/no-step-index/NoStepIndex/Examples/Model/Knowledge/StoredUpdate.lean#L316-L338).

### Turn that proof into a usable contract

The knowledge construction chooses a particular $K=\mathrm{known}(V)$ with two rules.

- **Introduction.** A proof uniform in $G$ as above gives $H\vdash K(\mathrm{finish})$. This is `finish_update`.
- **Elimination.** $K(c)\vdash V(K)(c)$. At the chosen interpretation you may carry out the promised action. This is `known_elim`.

Follow the resource flow in [main](https://github.com/mit-pdos/lantana/blob/374ca948f46dfac31200ee363e1e9b21109c158b/no-step-index/NoStepIndex/Examples/Model/Knowledge/StoredUpdate.lean#L361-L389) and [slot_run_of](https://github.com/mit-pdos/lantana/blob/374ca948f46dfac31200ee363e1e9b21109c158b/no-step-index/NoStepIndex/Examples/Model/Knowledge/StoredUpdate.lean#L278-L305).

1. Register a fresh tag, which gives the persistent handle $H$. The rule [invU_alloc_self](https://github.com/mit-pdos/lantana/blob/17664f7b40d5f51884d7dd529443a88f2460c787/docs/ghost-state-check/NoStepIndex/Model/InvTower/Invariants.lean#L350-L362) still demands the body given the handle. Supply the real pending token and use `finish_update` on $H$ for the boxed claim.
2. A client opens the slot at $K$, copies $K(\mathrm{finish})$, and closes it unchanged.
3. **Only now** is the original mask back. Eliminate the copied claim and run the update. It opens exactly the same slot again, changes the token and closes.

The same-rank cycle is real. It is present in a proof consisting entirely of ghost updates. No physical step was needed to break it. The important restriction was on how the producer established the contract. The consumer gets an ordinary update in the final world.

## 6. Why those two rules hold

Here is the shortest way I know to read [Knowledge](https://github.com/mit-pdos/lantana/blob/374ca948f46dfac31200ee363e1e9b21109c158b/no-step-index/NoStepIndex/Model/Knowledge/Knowledge.lean#L181-L221). Order families pointwise by entailment, so $X\leq G$ means $X(c)\vdash G(c)$ for each $c$. A meet is simultaneous logical conjunction, with the same resources. Separating conjunction would give a different construction.

Generate a class $\mathcal D$ of possible interpretations by two formation rules.

- If $G$ is generated, so is $V(G)$.
- The meet of any set of generated interpretations is generated. In particular the empty meet gives $\top$.

The theorem `known_generated_eq_sInf` identifies the result with

$$
K = \bigwedge_{G\in\mathcal D}G.
$$

**Elimination takes two lines.** $K$ is generated by the meet rule. Thus $V(K)$ is generated by the first rule. Since $K$ entails every generated interpretation, $K\leq V(K)$.

**Introduction is induction on how $G$ was generated.** To show $H\vdash K(c)$, show $H\vdash G(c)$ for every generated $G$. At a meet, use the induction hypotheses for its members. At $V(G)$ the hypothesis is $H\vdash G(c)$ and the goal is $H\vdash V(G)(c)$. We have just derived the more powerful rule [known_fix](https://github.com/mit-pdos/lantana/blob/374ca948f46dfac31200ee363e1e9b21109c158b/no-step-index/NoStepIndex/Model/Knowledge/BIKnowledge.lean#L96-L137).

$$
\frac{\forall G\in\mathcal D.\quad (H\vdash G(c))\;\Longrightarrow\;(H\vdash V(G)(c))}
     {H\vdash K(c)}
$$

Ignoring the hypothesis gives `known_intro` as used in `finish`. Using it will let `exchange` install itself. For mutually dependent claims, `known_coind` gives the whole candidate family as the induction hypothesis.

Here is the restriction worth remembering. **We may assume $H\vdash G(c)$. We may never infer $G(c)\vdash V(G)(c)$ merely from generation.** Even the interpretation giving everyone `True` is generated. Consistency is a theorem about the final $K$.

There is a useful way to read the result as a specification. By closure under $V$, $K(c)$ entails $V(G)(c)$ at **every** generated $G$. By introduction the converse holds if one supplies all those proofs. This is the content of `known_iff`. A proof of the contract survives a whole class of interpretations, one of which is the interpretation in which the client will run it.

### Why the implementation starts with a greatest fixed point

The file starts from a more general way of validating independently proved families. Define

$$
R(X)=\bigwedge_{\{G\in\mathcal D\ \mid\ X\leq G\}} V(G).
$$

As $X$ grows there are fewer tests to satisfy. So $R$ is monotone for any $V$. A family that passes its tests is called robust. Two robust families can be joined because a test covering their join covers each of them. This explains modularity. The implementation takes $\nu R$. For the generated class this equals the meet just used above. There is no assumption that $V$ itself is monotone.

### Where the converse can fail

As a tiny calculation, let claims be `bad` and `probe`, with truth values as assertions. Set

$$
V(G)(\mathrm{bad})=\bot,\qquad V(G)(\mathrm{probe})=\neg G(\mathrm{bad}).
$$

Taking $G=\top$ generates $V(\top)=(\bot,\bot)$, forcing $K=(\bot,\bot)$. Yet $V(K)(\mathrm{probe})=\top$. Thus even validity at the final interpretation need not suffice for introduction. This is a counterexample to a general theorem about arbitrary $V$. It says nothing by itself about impossibility for a specific WP.

If the protocol guarantees `bad` is excluded, [knownAt](https://github.com/mit-pdos/lantana/blob/374ca948f46dfac31200ee363e1e9b21109c158b/no-step-index/NoStepIndex/Model/Knowledge/Cut.lean#L14-L72) lets us specify $u=(\bot,\top)$ and apply the construction to $G\mapsto V(G\wedge u)\wedge u$. Here the result is $u$. In general this result is consistent and below $u$. For monotone recursive definitions an exact equation is available, as in [Block](https://github.com/mit-pdos/lantana/blob/17664f7b40d5f51884d7dd529443a88f2460c787/docs/ghost-state-check/NoStepIndex/Model/Labels/Block.lean). During review, distinguish this semantic bound $u$ from `cut b`, the set of invariant names of ranks below $b$, and from the current mask $E$.


## 7. Stored code adds one genuine difficulty

Try the parametric proof of `finish` on `exchange`. We can put a claim back in the cell. But the next command **calls** the old occupant. Treating its claim as opaque would now leave us stuck. We need a way to use such a call provisionally and later prove that every provisional call was justified.

### Read the equation for the cell first

In [StoredTask](https://github.com/mit-pdos/lantana/blob/374ca948f46dfac31200ee363e1e9b21109c158b/no-step-index/NoStepIndex/Examples/ProgramLogic/Knowledge/StoredTask.lean#L136-L234), take rank $r=0$, bound $b=1$, and domain $S=\mathrm{cut}(1)$. A claim is simply a value $t$. Its expression is $t()$, its mask is $S$ and its postcondition is True. The decoder for an arbitrary $G$ gives

$$
d_G(\mathrm{cell}(\ell))
=\exists t.\;\ell\mapsto t * \Box\,\mathrm{floor}_{1}(G(t)).
$$

Why did the floor come back? The decoder has to meet its rank bound even for an arbitrary input. [ClaimsTower](https://github.com/mit-pdos/lantana/blob/374ca948f46dfac31200ee363e1e9b21109c158b/no-step-index/NoStepIndex/ProgramLogic/Knowledge/ClaimsTower.lean) establishes that validity preserves fitting at the level if world satisfaction, state interpretation, masks, postconditions and the interface meet the level requirements. Meets also preserve fitting. Induction on generation now proves that **every generated $G$ fits**, including $K$. At the fixed rank of interest, the floor disappears.

Consequently `cellDec_isTask` gives an **exact body equation** in the final world.

$$
d_K(\mathrm{cell}(\ell))\;\dashv\vdash\;\exists t.\;\ell\mapsto t * \Box K(t),
\qquad K(t)=\mathrm{isTask}\;0\;t.
$$

Here $K(t)$ entails the closed WP of $t()$ **in this same world**, by `isTask_pwp`. That is what enables the consumer proof. The reverse implication would be a separate introduction theorem. The exact equation above is about the cell body. In a review, look at the conclusion of each theorem. The first gives a BI equivalence and the second gives an entailment. A client with a proof of the final WP alone has yet to show that the proof works across generated interpretations.

### The step belongs to the program logic

Read [Claims.valid](https://github.com/mit-pdos/lantana/blob/374ca948f46dfac31200ee363e1e9b21109c158b/no-step-index/NoStepIndex/ProgramLogic/Knowledge/Claims.lean#L120-L170) with empty ambient interface and suppress the masks. Its shape for a non-value is

```text
V(G)(t) = fancy update at d_G, then
          one real step of t(), then
          WP at d_G with run_G available
```

The step includes reducibility and obligations for the successors. A value must deliver its postcondition. For an ordinary closure application the first step is β-reduction. The residual WP has an extra rule `run_G`. If you have $G(t)$, are at the matching expression with a sufficient mask, and can continue from the specified postcondition, you may treat the call as meeting its specification. This rule works under an evaluation context. It is local to that relative judgment.

**Why insist on a step first?** Suppose the initial goal itself could be settled by the provisional rule. A proposed family could justify a stuck call by immediately citing the very same claim. No proof would ever establish reducibility. Requiring `wpPre` before the provisional interface is available prevents this proof.

### The new example, line by line

Set $s=\mathrm{exchange}(\ell)$ and $H=H_\ell$. We prove $H\vdash K(s)$ using `known_fix_pure_step`. At a generated $G$ the proof has the hypothesis `hself : H ⊢ G s` and must justify the first β-step and the residual program.

| Proof point | Resource or rule | What it buys |
|---|---|---|
| Enter the function | `PureExec.one_step` | The residual expression is `(xchg(ℓ,s)) ()`. Calls in the residual WP can use `run_G`. |
| Prepare the new contents | `hself`, persistence of $H$, `fits_global` | Obtain $\Box\,\mathrm{floor}_1(G(s))$. This is the proof for the **new** occupant. |
| Open around `xchg` | `cellInv_acc` | Obtain $\ell\mapsto t$ and $\Box\,\mathrm{floor}_1(G(t))$ for some unknown **old** occupant $t$. |
| Exchange and close | `gwp_xchg` and the closing wand | Restore the cell with $s$ and its prepared claim. Recover the full mask. Keep the old claim. |
| Call $t()$ | `floor_elim` and `gwp_run_post` | Use $G(t)$ in the relative WP. No inspection of $t$ and no consistency hypothesis about $G$ are needed. |

The cases $t=s$ and $t\ne s$ have **identical proofs**. That is a useful test of the abstraction. The repository’s `storeSelf_isTask` isolates the installation part, and `knot_isTask` isolates the call part. Try reading each first if this table feels dense.

### How the temporary rule disappears

[Consistent.wpStep_iface and Consistent.pwp_close](https://github.com/mit-pdos/lantana/blob/374ca948f46dfac31200ee363e1e9b21109c158b/no-step-index/NoStepIndex/ProgramLogic/Knowledge/Claims.lean#L235-L287) are the key program-logic proofs. Instantiate the abstract proof at $K$. Whenever the relative WP invokes `run_K` it has $K(t)$. Consistency turns that into $V(K)(t)$, which supplies a real step of the callee. The proof lifts that step through the pending evaluation context and uses coinduction on the residual judgment. Every time this reasoning repeats, a program step has intervened.

Thus the extra interface can be discharged, leaving the same decoder $d_K$ and just the ambient interface. For the example that interface is empty. If you see `gwp S d J r g E e Φ` in [Judgment](https://github.com/mit-pdos/lantana/blob/374ca948f46dfac31200ee363e1e9b21109c158b/no-step-index/NoStepIndex/ProgramLogic/Judgment/Judgment.lean), $r$ and $g$ there are coinduction hypotheses available now and after a step. That $r$ is unrelated to a resource rank. `pwp S d J X` takes the immediate hypothesis empty. With $J=\varnothing$ and $X=\bot$ the resulting judgment is ordinary partial WP.

**There are two proofs of soundness to keep separate.** The induction on generated interpretations justifies installing a claim. The coinductive simulation turns uses of the call interface into real execution. The update example needed only the first.

### What the client gets

The companion’s `demo_safe` starts from the empty heap, allocates a slot holding `skip`, invokes `exchange`, then loads and calls the installed task. The first call returns. In this sequential execution the next one keeps calling itself. The theorem says every thread in every reachable configuration is non-stuck. This is a deliberate test of safety in the presence of divergence.

For a returning, non-tail call, read [KnotFactorial](https://github.com/mit-pdos/lantana/blob/374ca948f46dfac31200ee363e1e9b21109c158b/no-step-index/NoStepIndex/Examples/ProgramLogic/Knowledge/KnotFactorial.lean). Its claims are pairs $(f,n)$ with a factorial postcondition. The loaded function may differ from the original one. The call occurs under multiplication, and the termination proof additionally controls the argument of calls. The main prototype has separate partial and total judgments. Neither this example nor the new proof establishes Lantana’s fairness or liveness theorem.

## 8. A route through the review

| Pass | Read | Question to answer before moving on |
|---|---|---|
| 1 | [Test](https://github.com/mit-pdos/lantana/blob/17664f7b40d5f51884d7dd529443a88f2460c787/docs/ghost-state-check/NoStepIndex/Model/InvTower/Test.lean), then [Saved](https://github.com/mit-pdos/lantana/blob/17664f7b40d5f51884d7dd529443a88f2460c787/docs/ghost-state-check/NoStepIndex/Model/Saved/Saved.lean) | What exactly is compared for equality? Can the library work without invariants? |
| 2 | [World](https://github.com/mit-pdos/lantana/blob/17664f7b40d5f51884d7dd529443a88f2460c787/docs/ghost-state-check/NoStepIndex/Model/Tower/World.lean), [Fits](https://github.com/mit-pdos/lantana/blob/17664f7b40d5f51884d7dd529443a88f2460c787/docs/ghost-state-check/NoStepIndex/Model/Tower/Fits.lean), [Labels](https://github.com/mit-pdos/lantana/blob/17664f7b40d5f51884d7dd529443a88f2460c787/docs/ghost-state-check/NoStepIndex/Model/Ghost/Labels.lean) | At what point does the meaning of a label enter the construction? |
| 3 | [StoredUpdate](https://github.com/mit-pdos/lantana/blob/374ca948f46dfac31200ee363e1e9b21109c158b/no-step-index/NoStepIndex/Examples/Model/Knowledge/StoredUpdate.lean), then [BIKnowledge](https://github.com/mit-pdos/lantana/blob/374ca948f46dfac31200ee363e1e9b21109c158b/no-step-index/NoStepIndex/Model/Knowledge/BIKnowledge.lean) | Who has to prove something uniformly, and who gets to eliminate a claim? |
| 4 | [StoredTask](https://github.com/mit-pdos/lantana/blob/374ca948f46dfac31200ee363e1e9b21109c158b/no-step-index/NoStepIndex/Examples/ProgramLogic/Knowledge/StoredTask.lean), then the companion proof | Which line uses the induction hypothesis, and which line uses the temporary call rule? |
| 5 | [Claims](https://github.com/mit-pdos/lantana/blob/374ca948f46dfac31200ee363e1e9b21109c158b/no-step-index/NoStepIndex/ProgramLogic/Knowledge/Claims.lean), [Closing](https://github.com/mit-pdos/lantana/blob/374ca948f46dfac31200ee363e1e9b21109c158b/no-step-index/NoStepIndex/ProgramLogic/Coinduction/Closing.lean), [ClaimsTower](https://github.com/mit-pdos/lantana/blob/374ca948f46dfac31200ee363e1e9b21109c158b/no-step-index/NoStepIndex/ProgramLogic/Knowledge/ClaimsTower.lean) | Where does the real step come from? Why can the decoder remain unchanged? |
| 6 | [Main review guide](https://github.com/mit-pdos/lantana/blob/374ca948f46dfac31200ee363e1e9b21109c158b/docs/no-step-index-review-guide.md), [redesign proposal](https://github.com/mit-pdos/lantana/blob/17664f7b40d5f51884d7dd529443a88f2460c787/docs/ghost-state-redesign-proposal.md), [port status](https://github.com/mit-pdos/lantana/blob/17664f7b40d5f51884d7dd529443a88f2460c787/docs/ghost-state-check/status.txt) | Which theorems are inherited, and which changes still need integration? |

**Verification scope.** I reconstructed the overlay on its pinned base and built its 149 selected modules with Lean 4.34.1. The manifest lists 96 of 96 non-example modules and 53 of 74 examples compiled. Six examples have direct port failures and fifteen depend on them. Some inherited comments still speak of a built-in registry. I checked the companion separately against that build with automatic implicit variables disabled. The proofs of `exchange_isTask` and `demo_safe` report only `propext`, `Classical.choice` and `Quot.sound`. The companion imports the mechanically ported `StoredTask` module. It needs the assembled package.

To check the companion after running the repository’s `check.sh`, use the same port checkout root, with `out` set to its output directory and the Lean file in the current directory. This follows the search path used by [build.py](https://github.com/mit-pdos/lantana/blob/17664f7b40d5f51884d7dd529443a88f2460c787/docs/ghost-state-check/tools/build.py#L85-L87).

```bash
LEAN_PATH="$out/olean:$(lake env printenv LEAN_PATH)" lean -DautoImplicit=false -DrelaxedAutoImplicit=false ExchangeAndRun.lean
```

The test I would apply to any later example is simple. Identify the label, write its body at $G$, and mark every place the producer **uses** an opaque claim. Carrying one through an update is easy. Calling one requires a justified rule. That distinction explains most of the design.


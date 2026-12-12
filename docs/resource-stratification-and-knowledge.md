# Does consistent knowledge make the resource tower redundant?

**For the recursive callback proof, yes. For an open-ended library of higher-order ghost state, there is a separate problem.** The distinction is whether the client chooses an instance of an already specified contract or supplies the meaning of a new entry as a semantic assertion.

These notes accompany six checked Lean files. They use the [ghost-state overlay at 17664f7](https://github.com/mit-pdos/lantana/blob/17664f7b40d5f51884d7dd529443a88f2460c787/docs/ghost-state-check/README.md) on the package at `374ca94`. All results about execution below are about partial correctness.

## 1. The deciding quantifier

Imagine two libraries.

- A callback library accepts a value $t$. The client can invent new closures at run time, close over private state, or call the library again. The library has already specified what it means for **any** $t$ to be a task.
- A saved-proposition library accepts a proposition $P$. The client can supply an arbitrary assertion about the resources visible to it, including a new higher-order protocol. The library must represent $P$ exactly even if its author never anticipated that protocol.

A fixed signature can be infinite. The first library can even have claims indexed by arbitrary semantic parameters if those parameters need not themselves be recorded as discriminable data. What matters is **which information must survive in the resource with exact agreement**.

| Goal | What suffices |
|---|---|
| Name a cell and have its meaning mention that very cell | A first-order registry and a decoder defined afterwards |
| Store and execute a recursive callback under a fixed protocol | The above, consistent knowledge, and the guarded call rule of the program logic |
| Save every predicate about the heap alone | A flat registry whose labels can carry predicates on a separately fixed heap algebra |
| Save every bounded predicate that can also inspect that registry | An additional place for codes outside the predicates’ observation boundary |
| Save every assertion about the entire world, including the very place that exactly records it | Impossible with the fixed, observable, immediately agreeing labels considered here |

## 2. Positive result with the tower removed

The main prototype’s [StoredTaskFlat](https://github.com/mit-pdos/lantana/blob/374ca948f46dfac31200ee363e1e9b21109c158b/no-step-index/NoStepIndex/Examples/ProgramLogic/Knowledge/StoredTaskFlat.lean) removes the rank side conditions but still instantiates the tower. The companion `FlatRegistry.lean` and `FlatExchange.lean` remove the hierarchy from the actual model as well. The whole world is

$$
W = \mathrm{HeapCam}\times(\mathbb N\to\mathrm{Cell}(\mathrm{Loc})),
\qquad \mathrm{iProp}=\mathrm{Pred}(W).
$$

Each registry entry carries a location as its label. A candidate $G:\mathrm{Val}\to\mathrm{iProp}$ gives the decoder

$$
d_G(\ell)=\exists t.\ \ell\mapsto t * \Box G(t).
$$

The final contract $K$ is `known` for the task validity. The registry never stores a semantic function $G$ or a WP. It stores $\ell$. World satisfaction owns the decoded body, including the current occupant’s claim.

```text
exchange ℓ = rec self _ := (xchg(ℓ, self)) ()
```

The proof of `exchange_task` has two uses of $G$. At a generated $G$ the candidate hypothesis $H_\ell\vdash G(\mathrm{self})$ lets us put the new occupant in. Having established the first β-step, the proof may call the unknown old occupant using $G(t)$ through the provisional call rule. At $K$, consistency and a simulation on actual program steps discharge that rule. Neither argument uses any observation bound. `demo_safe` proves safety from the empty heap, including the case where the old occupant is the function itself.

The result is $K(t)\vdash\mathrm{WP}_{d_K}(t())\{\mathrm{True}\}$. A theorem converting an arbitrary closed WP back into a task would require an additional argument. That distinction persists in the flat model.

## 3. Native storage alone really does miss this example

For the tower’s [StoredTask](https://github.com/mit-pdos/lantana/blob/374ca948f46dfac31200ee363e1e9b21109c158b/no-step-index/NoStepIndex/Examples/ProgramLogic/Knowledge/StoredTask.lean), put $f=\lambda\_.\,(!\ell)()$. Write $H$ for the rank-$r$ cell handle and $W_f$ for the closed WP of $f()$ at the actual task decoder. The companion `NativeTaskLimit.lean` proves

$$
\forall P.\quad (H\vdash P)\ \land\ (P\vdash W_f)
\quad\Longrightarrow\quad\neg\mathrm{Fits}(r,P).
$$

Here is the proof.

1. A world consisting of just the cell’s persistent tag satisfies $H$. No heap fragment is needed to own the handle.
2. Projection strictly below $r$ erases that tag. If $P$ fit at $r$, it would hold at the unit resource. Upward closure would give $\vdash P$ and therefore $\vdash W_f$.
3. Start with a heap containing $\ell\mapsto 0$ and no registered invariant. A β-step followed by the load reaches $0()$, which is stuck. This contradicts adequacy for $\vdash W_f$.

This is a semantic result for a particular program. Better rank inference or a different intermediate certificate cannot overcome it under those two entailments. In particular, $\mathrm{floor}_r(W_f)$ retains the elimination rule but loses introduction from $H$. Both the actual task assertion and the raw WP fit at $r+1$. The WP has an exact native code there. The named cell at $r$ uses the knowledge contract instead.

The proof rules out this use of **native** storage. A specially solved semantic equation or another sound technique for interpreting names could in principle handle a recursive protocol too.


## 4. Why knowledge cannot replace the other direction

Suppose a flat library offers exact storage of **every** assertion using labels of type $C$, with a decoder $d:C\to\mathrm{iProp}$. Require that a tag $T_i(c)$ is persistent, two tags at the same key immediately agree on the label, and each label has a realizable tag at that key. All three properties hold in `FlatRegistry.lean`.

In `FlatLimit.lean` we prove that every such decoder in this flat model misses the following assertion.

$$
L_i = \Box\exists c:C.\ T_i(c) * (d(c)\mathbin{-\!*}\mathrm{False}).
$$

It says that entry $i$ has a label whose meaning can be refuted. This uses ordinary BI connectives. The contradiction requires no step-index argument.

Assume $d(a)\dashv\vdash L_i$ and take a persistent $T_i(a)$.

1. If we also had $d(a)$, we would have $L_i$. Open a copy, keeping the original. Agreement identifies the witness with $a$, so its wand refutes $d(a)$. The retained $L_i$ gives exactly that $d(a)$. Hence $T_i(a)$ alone gives $d(a)\mathbin{-\!*}\mathrm{False}$.
2. Now use $a$ as the existential witness. The persistent tag and the refutation just proved suffice to establish $L_i$. This gives $d(a)$ and a contradiction. Yet the tag is realizable.

The quantifiers matter. **For every fixed decoder there exists a missing assertion.** Enlarging the signature or computing the decoder using knowledge simply gives a new decoder to which the same argument applies. A fixed finite set of application examples rarely demonstrates this boundary.

### How one extra layer helps

The tower guarantees

$$
\forall P.\quad \mathrm{Fits}(r+1,P)\ \Longrightarrow\
\mathrm{dec}_D(r+1,\mathrm{inl}(\mathrm{repr}_{r+1}(P)))=P.
$$

Such a $P$ can observe all rank-$r$ tags. Its own new code resides outside its observation bound. `RankSeparation.lean` proves that for every $D$ and every $r$ some $P$ within this bound has no representation at $r$, even up to BI equivalence. It uses the [repository’s table diagonalization](https://github.com/mit-pdos/lantana/blob/374ca948f46dfac31200ee363e1e9b21109c158b/no-step-index/NoStepIndex/Examples/Model/Tokens/NoUniversalTable.lean) with all labels of a rank in place of the table keys.

`SavedLiar.lean` makes the point using the [public saved-proposition library](https://github.com/mit-pdos/lantana/blob/17664f7b40d5f51884d7dd529443a88f2460c787/docs/ghost-state-check/NoStepIndex/Model/Saved/Saved.lean) alone to express the assertion. Write $S_r(\gamma,P)$ for `savedProp D r γ P`. Consider

$$
L_\gamma = \Box\exists P:\{P\mid\mathrm{Fits}(r+1,P)\}.\;
S_r(\gamma,P) * (P\mathbin{-\!*}\mathrm{False}).
$$

This fits at $r+1$ and cannot be exactly stored at $r$. The same formula can be allocated as a saved proposition at $r+1$. Agreement at the higher layer refers to a different registry coordinate from the one mentioned in the formula. The proof also illustrates why saving a proposition need not entail its truth.

## 5. How much stratification is justified?

There are three independent design decisions.

1. **Choose the observable resources.** Fixed first-order protocols can use a flat model. Generic storage of arbitrary client assertions with immediate agreement requires an appropriate boundary between the observable resources and the storing resource. The tower makes this operation repeatable. One additional layer suffices for one such extension. These results do not establish a need for ordinals or even arbitrarily many layers in a given application.
2. **Choose which recursive promises to admit.** In the prototype the producer proves robustness under generated interpretations. Consistency gives use at the final interpretation. For program claims the guarded call interface ensures that provisional calls can be discharged productively. This solves a different problem from giving semantic data a representation.
3. **Choose how to group mutually dependent contracts.** A lower knowledge may be closed first and then used as a constant when proving higher claims. [TwoLevels](https://github.com/mit-pdos/lantana/blob/374ca948f46dfac31200ee363e1e9b21109c158b/no-step-index/NoStepIndex/Examples/ProgramLogic/Knowledge/TwoLevels.lean) gives a useful example. This staging is possible on an ordinary product of lattices, as [Strata](https://github.com/mit-pdos/lantana/blob/374ca948f46dfac31200ee363e1e9b21109c158b/no-step-index/NoStepIndex/Model/Regimes/Strata.lean) shows. In a flat world one can distinguish low and high protocols by labels and domains, preserving the low interpretation. Staging alone gives no necessity argument for the resource tower.

A finite tower can even be packaged as one product algebra. What matters for the separation is the restriction on which coordinates each class of stored predicates can observe. There is no theorem here that ranks are the unique possible implementation.

I would present the [main prototype’s foundations](https://github.com/mit-pdos/lantana/blob/374ca948f46dfac31200ee363e1e9b21109c158b/docs/consistent-knowledge.md#L286) by showing the flat callback first, introducing the generic saved-proposition API second, and using the real knot to show why a combined system needs a way to go beyond native storage for selected protocols.


# Doing CRIS in Iris

**Computational specifications · Open modular verification · Refinement through unary verification**

We want to make a library’s specification as compositional as a program, let people verify against it before its dependencies are available, and let them use proofs about one implementation to justify replacing it with an abstraction in a running system.

The research question is **how much of that work can a library author do once, in ordinary Iris-style separation logic?** Imagine writing a callback protocol today, verifying two clients against it tomorrow, then linking an implementation that imports a third library. Later, someone wants to reason about the same implementation in a system containing code nobody has verified. Which proofs survive each step? What extra evidence is needed, and who should supply it?

The three ideas below answer different parts of that question. Each should be useful independently. The larger ambition is to make them work together.

## 1. Computational specifications

**What if the specification could describe what happens between entry and return?**

Consider a setter that calls `k()` and stores its result in `ℓ`. The callback can itself call the setter on the same cell. If the outer specification keeps exclusive ownership of the cell throughout the call, the inner call cannot establish its precondition.

Here is a simplified version of the checked `lend` plan. Read it from the caller’s side.

```text
x ← take Val
assume    (ℓ ↦ x)       caller supplies the cell
guarantee (ℓ ↦ x)       caller gets it back for the callback
i ← run (k ())          callback can reenter the library
y ← take Val
assume    (ℓ ↦ y)       caller supplies the cell in its new state
guarantee (ℓ ↦ i)       caller receives the final cell
return ()
```

The key is that `y` may differ from `x`. In the checked client, the nested call stores 42. The callback then returns 5, which the outer call stores. The proof establishes safety and a final result of 5 if the program returns.

A specification can also decide *which proof is needed next*. The checked `branch` example runs a test and asks for the action callback only on the true branch. That action may use resources obtained while proving the test.

Technically, a plan computes a **precondition**. Fix the callback judgment and mask. Given a desired continuation `Q : A → IProp`, a plan `p : Plan A` computes `⟦p⟧ Q : IProp`. Its core equations include

```text
⟦return a⟧ Q       = Q a
⟦p >>= k⟧ Q        = ⟦p⟧ (fun a => ⟦k a⟧ Q)
⟦assume P⟧ Q       = P ∗ Q ()
⟦guarantee P⟧ Q    = P -∗ Q ()
```

For an Iris user, the payoff is a reusable calculus for sequencing, branching, framing and transferring ownership. One can express individual examples by hand with higher-order wands. The calculus lets us prove laws about whole families of specifications and reuse them across libraries.

**What it buys by itself.** We can verify the reentrant client without a trace model, a scheduler, or a liveness logic. But the safety plan alone cannot tell a debugger that the callback was actually invoked. A spinning setter can satisfy this partial-correctness rule. This gap motivates the third idea.

## 2. Open modular verification

**What if linking one dependency preserved every proof that still has other dependencies open?**

Compile a plan into a call rule. A client proves its code under a table of such rules. Separately, a provider proves that the exported rule is justified by its code using some residual imports. Those imports may themselves be abstract.

For example, suppose a client imports a queue and a logger. A queue implementation establishes the queue rule using a lock. After this proof is linked, the client proof depends on the lock and the logger. The client proof script is untouched. Nobody had to close the logger first.

Here is the checked safety principle, with the fixed logical world and other parameters suppressed. `A` is the exported rule table, `J` the provider’s remaining imports and `K` any additional imports.

```text
Implements A J
─────────────────────────────────────────────────────
gwp (A ∪ K) r g e Φ  ⊢  gwp (J ∪ K) r g e Φ
```

Even the immediate and delayed proof hypotheses `r, g` survive. At a fixed decoder, the stronger characterization `implements_iff_gwp` says that implementing a table is equivalent to being able to transfer **every** such open proof from that table to the residual one. The unrelated imports follow from `Implements.ambient`.

This is a theory of **staged proof composition**. We can strengthen specifications, verify independent providers, and discharge assumptions in stages. Cyclic imports still need a sound joint justification. The judgment preserves the program expression. It has yet to say what happens when a different program runs in an unverified context.

The mechanism also stands on its own. A rule table can contain rules written directly, and a simple plan needs no recursive knowledge construction. Consistent knowledge becomes relevant when a claim must survive inside a self-referential invariant.

## 3. Refinement through unary verification

**Can a provider prove facts about just its own code and obtain a theorem about every admissible client, including unverified ones?**

Let `M` be an implementation and `S` an abstract service. The target is a relational theorem.

```text
For every admissible C,
    Beh(link(M, C)) ⊆ Beh(link(S, C)).
```

This lets us establish a property of all behaviors using the abstract service and transfer it to the implementation. The context may contain arbitrary code within the stated operational interface. We cannot silently charge it an Iris proof, ownership of a ghost token, or a promise to return from a callback.

The proposal divides the work among three authors.

| Who | Proof obligation | What should be reusable |
|---|---|---|
| Provider | Prove a unary contract about the implementation’s own open executions. Include public actions, and progress when promised. | Ordinary local WP or lWP proofs and the interface’s adequacy rules |
| Specification author | Show that every behavior admitted by the contract can actually be realized by the abstract service. | One realization proof across providers |
| Language or linker author | Project a linked run and reconstruct it with the same client choices and observations, preserving any required fairness. | One linking theorem across the supported class of components |

At each compatible environment parameter `t`, the first two obligations give

```text
Beh_open(M, t)  ⊆  H(t)  ⊆  Beh_open(S, t).
```

Here `H` describes allowed observations. The second inclusion is easy to reverse by mistake. Two services that always return different constants can both satisfy “eventually responds.” This does not let one replace the other when answers are visible. The model has to **realize** the answers the contract allows. The linker must then reconstruct one coherent run, including for infinite interactions.

“Unary” describes the work we want each new provider to do. The comparison between executions remains real mathematics. The research payoff comes when the next provider inherits it.

## How the three ideas fit together

The long-term design is **one interface with two separately justified uses**. A verified caller interprets the interface as rules for obtaining and giving up resources. An arbitrary caller encounters actual public actions. For operations that promise both, we want the same operation lemmas to justify the logical exchanges and the concrete actions at the steps where they occur. A proof-only plan can remain useful without an operational interpretation.

Return to the setter. A verified caller asks, “Can my callback borrow the cell and call the setter again?” An external observer asks, “Did the provider actually invoke this callback, and did it store the matching result after the callback returned?” Those questions concern the same operation. The second needs an observation policy, a correspondence with real steps, and explicit conditions for progress if the callback can diverge. **Building a reusable connection between these two proofs is the central open problem.**

### What the experiments establish

- **Computational plans and open substitution** have checked safety results, including reentrancy, conditional calls, provider proofs and transfer under residual imports.
- **The protected mailbox** shows that the third idea can work end to end. Three HeapLang providers share a contextual argument. One route connects the plan calculus and an open Lantana proof to the result. The worker has private state, the dispatcher controls the interface, and a client cannot veto server scheduling. The experiment also shows why legal replies must be proved on raw runs.
- **The shared-heap experiment** takes a different route. It admits arbitrary interfering threads under a stronger open semantic premise. Deriving that premise generically from local lWP proofs remains open.

These experiments test different hypotheses. The mailbox’s request format, private heap and scheduling discipline belong to that example. A safety-only application need never import Lantana. The step-index-free Iris foundations, including stratified resources, consistent knowledge and formula syntax, should remain independently usable. The plan calculus and its adapters belong above them.

### A useful next test

Take a library that retains an outstanding obligation while it calls an unknown client, which may reenter the library. Ask a second implementer to change the internal algorithm. Can the original client proof, the treatment of residual imports, and the operational realization and linking theorems all survive? Record exactly which new unary obligations the implementer must prove. A need to reconstruct the abstract run separately for each algorithm would identify where the proposed division of labor breaks down.

**For the reviewing agent**

Start by identifying the general definitions and composition theorems each of the three ideas needs. For each result, distinguish what is proved once per logic, once per interface, and once per implementation. Use the examples to challenge those choices. Treat full CRIS-style cancellation, arbitrary shared-memory replacement, and a generic derivation of public behavior from plans as research goals.

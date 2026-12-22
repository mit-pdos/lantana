# Certified knowledge, exact recursion and the invariant decoder

[Interface decision](README.md#accepted-interface-decision) ·
[Earlier expressivity study](Expressivity.md) · [Reproduction](README.md#reproduction)

For a port allowed to change the producer interface, see the
[follow-up feasibility study](Feasibility.md). It derives a rule for
capturing older claims and tests how far one-sided certification can go
even when the equations below have no solution.

**Certification gives a way to use a recursive claim. Exact recursion also
gives a way to build it from its unfolding.** The missing direction matters
when a client hands us a finished proof and we want to store it again.
A decoder assigns an assertion to each invariant label. Storing a claim can
therefore change the very WP that the proof establishes.

The results below separate four questions. Let `K` be canonical knowledge
and `P(G)` the ordinary WP contracts interpreted at proposal `G`. Write
`N = P(K)`. All inequalities between assertions mean entailment, pointwise
for families. Thus `K ≤ N` says a certified proof can be used as an ordinary
one. A larger table admits more proofs.

| What must be preserved? | Decisive test | Result when it succeeds |
|---|---|---|
| The canonical table itself | `N ≤ K`, equivalently validity of `N` at every generated proposal | `K` folds and unfolds exactly |
| An interface `O(K)` that determines all contracts | `O(N) = O(K)` | `N` is the unique exact table with this interface |
| The visible decoder and every ordinary caller at an interface `O` | Decoder agreement at `N` and `O(N) ≤ O(P(N))`, under the variance conditions in §3 | `P(N)` is the unique exact table meeting both requirements |
| No existing interpretation | Solve the equations with the decoder recomputed at the solution | There are useful sufficient conditions and real WP examples with no solution |

The second and third rows make different promises. Preserving old records
allows the fields inside them to change. Accepting every old caller can
allow the surrounding records to change. Neither promise follows from
mere existence. Sections 1–5 give the general theory. Sections 6–9 apply
it to saved contexts and the actual MachCSL source.

For the port, start with [the source trace and proof obligations](#9-what-this-means-for-machcsl-and-xv6).
For the strongest positive and negative examples, see
[the WP obstruction](#5-what-a-visible-invariant-can-force) and
[the controlled changes to the switch](#8-what-the-checked-switch-models-distinguish).

## 1. Three operators and a canonical choice

Fix a rank bound `β`, a program logic and an ambient library `J`. For a
claim `c` the ordinary contract is

```text
P(G)(c) = pre(G,c) -∗ WP[d(G), J, E(c)] e(c) {post(G,c)}.
```

Here `WP` is `pwp` with no local hypotheses. In `H(G)` the declared
claims are available as guarded WP hypotheses. In `V(G)` they are licensed
as local operations after the initial step. The latter is the package's
`Claims.valid`. The proposal can affect the precondition, postcondition
and decoder with either variance. Keep the same `J` in all three.

[Exact.lean](CallStudy/Exact.lean) proves, for **any** return type,

```text
P(G) ≤ H(G) ≤ V(G)
G ≤ V(G)  ⇒  V(G) = H(G) = P(G).

G ≤ P(G)  ↔  G ≤ H(G)  ↔  G ≤ V(G)
G = P(G)  ↔  G = H(G)  ↔  G = V(G).
```

Weakening supplies the first inequalities. At a consistent proposal the
provisional library can be closed using that very proposal. This supplies
`V(G) ≤ P(G)`. The order argument is isolated as `Exact.Extension`.
It needs no monotonicity of any of the operators. In particular, choosing
between a local licence and ordinary guarded hypotheses cannot create an
exact solution to an otherwise insoluble equation.

The [knowledge construction](../../no-step-index/NoStepIndex/Model/Knowledge/Knowledge.lean)
closes under application of `V` and arbitrary meets, starting with the
empty meet `⊤`. Write `Gen(V)` for this least class. Its meet `K` is itself
generated. For every generated `Y` we have `K ≤ Y` and `K ≤ V(Y)`, hence
`K ≤ V(K) = P(K)`. Introducing a claim can use coinduction over generated
proposals. Conversely, even the proposal `⊤` can refute an attempted
introduction. The exact test is

```text
K = P(K)  ↔  ∀ Y ∈ Gen(V), P(K) ≤ V(Y).
```

The forward direction uses the preceding bounds. The reverse direction
uses `Lattice.le_known`. A single proof of `P(K)` at the final decoder
does not establish this family of obligations.

Generated proposals can be inconsistent. Consequently, knowing all the
consistent tables, even all the fixed points, does not in general identify
the canonical choice. [Separation.lean](CallStudy/Separation.lean) distinguishes
the two canonical choices for returning programs. For nonreturning claims
with impossible postconditions [Tail.lean](CallStudy/Tail.lean) proves the
stronger `H = V` at *every* proposal. Their canonical choices then agree.
This includes `Val = Empty`. The equality does not imply `K = P(K)`.

### When is canonical knowledge the greatest solution?

Here are two order arguments to help interpret these Lean results.
**Monotonicity of the ordinary contract `P` suffices**, even if we have
no monotonicity theorem for the licensed `V`. Take any consistent `Z`.
For generated `Y` with `Z ≤ Y` we have
`Z ≤ P(Z) ≤ P(Y) ≤ V(Y)`. Thus `known_coind` gives `Z ≤ K`.
Now `K ≤ P(K)` implies `P(K) ≤ P(P(K))`, so `P(K)` is itself consistent
and lies below `K`. This proves exactness and greatestness. A fixed
decoder and suitably contravariant preconditions and covariant
postconditions are one way to get this hypothesis. A positive peer
inside a wand's **input** introduces precisely the opposite variance.

Without such hypotheses even comparability can fail. As a small
order-theoretic example, use the product of chains `{0,1} × {0,1,2}`
and `P(a,b) = V(a,b) = (a,2−b)`. The generated class consists of
`(1,2)` and `(1,0)`. It contains the empty meet, is closed under meets
and application, and both elements are forced. Thus `K = (1,0)`.
The exact solutions are `(0,1)` and `(1,1)`. One is incomparable with
`K` and the other strictly extends it. This example is a calculation in
a finite lattice, separate from the program models below.

## 2. Exactness at a specified interface

Let `O` report everything a given interface observes. Assume

```text
O(X) = O(Y)  ⇒  P(X) = P(Y).
```

For **any** table `k`, [Exact.complete_iff and Exact.unique](CallStudy/Exact.lean)
give

```text
(∃ X, X = P(X) ∧ O(X) = O(k))  ↔  O(P(k)) = O(k).
```

Indeed, any such `X` is forced to equal `P(X) = P(k)`. Conversely,
the test makes `P(P(k)) = P(k)`. This constructs the unique solution
within the specified interface. No iteration or order
on decoder functions is needed.

For a consistent seed `k` and monotone `O`, one direction is automatic.
Prove only `O(P(k)) ≤ O(k)`. Every table between `k` and `P(k)` then has
the same observation and is consistent. The top endpoint is exact.
If `O` is the entire table, this recovers the first row of the table
above. Taking a smaller observation can genuinely reduce the proof burden.

For WPs, `Exact.factor` uses equality of preconditions and postconditions
and agreement of decoded bodies at **all labels visible below the bound**
(`DecAgree`). Bodies outside the bound can differ. A direct proof that a
particular WP ignores a difference can also suffice. For one direction
`Exact.transport` requires

```text
FUpdLe β d(G) β d(H)     pre(H) ≤ pre(G)     post(G) ≤ post(H)
────────────────────────────────────────────────────────────────
                         P(G) ≤ P(H).
```

`FUpdLe` transports masked updates. A pointwise implication between invariant
bodies alone does not supply the ability both to open and to close them.

Two auxiliary guarantees are useful. At `K`, `Exact.fits_next` gives fitting
of `N` under the package's `AtRank`, positive rank and library preservation
conditions. Also, any **consistent** `X`, including every exact solution,
can be recovered as `knownAt X V = X` using the [cut](../../no-step-index/NoStepIndex/Model/Knowledge/Cut.lean)
`Y ↦ V(Y ⊓ X) ⊓ X`. The theorem `consistent_iff_exists_knownAt` characterizes precisely the
consistent tables this way. The cut takes the proposed table as input.
It does not prove the missing reverse inequality or identify `X` with
the uncut `K`.

## 3. Accepting every old caller while keeping the decoder

An interface may have to accept every proof at the old ordinary contract
`N = P(k)`, even if those proofs fail the certification test. Here the
public interface is allowed to grow relative to `O(k)`. Let `W(X)` mean
that the decoder at `X` agrees with the old one at all visible labels.
The theorem works with any such property of proposals.

[Cover.criterion](CallStudy/Cover.lean) assumes

* `k ≤ N` and `O` monotone.
* Equality of `O` determines `P` and preserves `W`.
* In the old world, admitting more inputs can only make the contract
  harder to prove. Precisely, `W(X) ∧ O(k) ≤ O(X) ⇒ P(X) ≤ N`.

It proves the following equivalence for **each** candidate `X`.

```text
X = P(X)  ∧  W(X)  ∧  O(N) ≤ O(X)
    ↕
W(N)  ∧  O(N) ≤ O(P(N))  ∧  X = P(N).
```

To see necessity, `O(k) ≤ O(N) ≤ O(X)`. The last hypothesis gives
`X = P(X) ≤ N`. Therefore `O(X) = O(N)`, which forces the world test
and `X = P(N)`. For sufficiency the same variance bound gives `P(N) ≤ N`.
The missing public inequality in the test makes `O(P(N)) = O(N)`, so
`P(N)` is exact and has the required world.

This distinguishes two uses of contravariance. It is needed only for
comparisons **with the seed, in the old world**. We never compare the
order of arbitrary decoders. With `O = id`, the test forces `N = P(N)`.
If `O` hides, for instance, inadmissible arguments, only the public
components have to agree. The forced full table is then `P(N)`.
Failure rules out precisely this preservation and acceptance promise.
A solution that changes the decoder, or accepts fewer proofs, can remain.

## 4. Solving the equations when the decoder can move

Suppose two families `X,Y` consume each other negatively. For a frozen
decoder `w`, write their defining maps as `F_w` and `T_w`. The actual goal
is simultaneous.

```text
w = d(X,Y)       X = F_w(Y)       Y = T_w(X).
```

At fixed `w`, two antitone maps compose to a monotone map. The
[earlier construction](CallStudy/Paired.lean) selects a solution admitting
specified lower tests under compatibility conditions on those tests.
Recomputing `w` in the middle of this argument needs justification.

### A decoder that reads one role

When `w = d(X)`, eliminate `Y` exactly. The remaining equation is

```text
X = H(X) = F_{d(X)}(T_{d(X)}(X))       Y = T_{d(X)}(X).
```

[Feedback.polarized](CallStudy/Feedback.lean) works even for arbitrary
`d` if the following implication holds at each fixed `w`.

```text
Y ≤ T_w(X)  ⇒  X ≤ F_w(Y).
```

Reflexivity with `Y = T_w(X)` gives `X ≤ H(X)`. To understand why that
suffices without monotonicity, start from any desired lower test `p`.
Close it under `H` and nonempty joins. The join `u` of this whole class
belongs to it. So does `H(u)`, hence `H(u) ≤ u`. Growth supplies the other
direction. This yields an exact pair with `p ≤ X`. The proof uses the
complete lattice, without an assumption about convergence in finitely
many steps. Growth on just the reachable class suffices. A monotone `H`
also works from any seed `p ≤ H(p)` and gives leastness above the seed.

There are two separate checks on usefulness. Choose an upper bound
`b` with `p ≤ b` and `X ≤ b ⇒ H(X) ≤ b`. Then a second test `s` is
admitted by `Y` if `s ≤ T_{d(X)}(X)` for every `X ≤ b`
(`Feedback.tests`). Rank fitting propagates if it holds initially and is
preserved by the step (`fits_limit`). Existence alone gives neither
useful inhabitants on both sides nor a preferred unique solution.

A concrete source of compatibility is a **shared interaction**.

```text
F_w(Y)(i) = ∀ j, Y(j) -∗ B(w,i,j)
T_w(X)(j) = ∀ i, X(i) -∗ B(w,i,j)
```

Both inequalities say `X(i) ∗ Y(j) ⊢ B(w,i,j)` for all pairs. Currying
and commutativity suffice. [Interaction.exact_wp](CallStudy/Interaction.lean)
takes `B` to be a restored-context wand returning an actual full-mask
WP with the chosen decoder. It gives two fitting families at one rank
under the program, decoder and field fitting assumptions. The two
directions must justify the **same** interaction, or prove the weaker
one-way implication by some other argument. Opposite names for the roles
give no such theorem.

### A decoder that reads both roles

One option is to select for each `X` a consistent right side
`f(X) ≤ T_{d(X,f(X))}(X)`. Under the same compatibility premise, close
the left side using `F_{d(X,f(X))}(f(X))`. The proof above still gives
equality on the left. [Feedback.hybrid](CallStudy/Feedback.lean) always
has a selector available under that premise.

```text
Y = known (Z ↦ T_{d(X,Z)}(X))
X = F_{d(X,Y)}(Y)       Y ≤ T_{d(X,Y)}(X).
```

Here the right side uses the generic lattice construction for the
displayed operator with `X` fixed. This is a new, asymmetric definition.
It makes no claim of equality with joint canonical knowledge. A selector
with equality, or a proof of the missing reverse direction at the selected
point, would give exactness on both sides.

[Obstructions.lean](CallStudy/Obstructions.lean) gives sharp warnings in
the lattice of propositions.

* Let `F_w(a) = T_w(a) = (a → ¬w)`. Every frozen world has a solution
  `(True, ¬w)` and full polarity. Even the monotone assembly `w = X ∧ Y`
  destroys existence. A putative solution implies `¬(X ∧ Y)`, which makes
  both right sides true, a contradiction.
* Even with `w = X`, frozen antitonicity alone fails. Take `F_w(Y) = ¬w`
  and `T_w(X) = True`. We would need `X = ¬X`.
* There is a compatible one-sided family whose reduced operator on pairs
  of propositions is `H(X)(i) = X(i) ∨ ¬X(!i)`. It grows and fails
  monotonicity. The first construction still solves it.

These are order-theoretic counterexamples. The next obstruction uses the
prototype's actual updates, allocation and WP.

## 5. What a visible invariant can force

A persistent handle allows repeated opening subject to the mask discipline.
The assertion inside can still be linear. The crucial extra condition in
[Exposure.force](CallStudy/Exposure.lean) is that a visible body `Dℓ` can
**lend** `X` while retaining enough to reestablish itself. Write `U` for
the full-mask to full-mask update in this decoder.

```text
Dℓ ⊢ Dℓ ∗ X       X ⊢ Q       U(Q) ⊢ Q       R ∗ □Q ⊢ Dℓ
───────────────────────────────────────────────────────────
                           R ⊢ Q
```

First a handle suffices for `Q`. Open, borrow, close, then absorb the
update. Now use allocation with a reference to the invariant being
allocated (`invAt_alloc_self`). That handle is persistent and already
suffices for `Q`, so it supplies `□Q` for installation alongside `R`.
Use the resulting handle once more. No step of the program was taken.

In particular let `d(B)` encode a collection of labels of which at least
one visible label reads exactly `B`. Suppose `Q(w)` absorbs the update in
world `w`. A full-mask WP and a wand into such a WP have this property.
For **persistent** `R`, [Exposure.classify](CallStudy/Exposure.lean) gives

```text
X = Q(d(R ∗ □X))  ↔  X = Q(d(R)) ∧ (R ⊢ X).
```

The forward direction forces `R ⊢ X`. Persistence then gives
`R ⊢ R ∗ □X`, erasing the recursive field by equivalence. The reverse
direction uses just that erasure. Thus the equation has a unique answer
exactly when `R ⊢ Q(d(R))`. Other labels may depend arbitrarily on the
same body argument. For linear `R`, the forced entailment still holds,
and `R ⊢ R ∗ □X` remains sufficient for erasure. The duplication step is
unavailable in general.

### A same-rank WP with no exact solution

[Probe.lean](CallStudy/Probe.lean) uses a nonreturning command `check`.
In state `true` it can step and spin. In state `false` it is stuck.
The bad state's interpretation owns a full heap cell `free` at address 0.
A second full cell `slot` at address 1 is compatible with `free` in a
valid initial resource. Let `test(w)` be the ordinary WP for `check`.

* `slot ⊬ test(w)` for **every** decoder `w`. Instantiate the first step
  with the bad state and use update soundness on the initialized pair.
* A persistent read permission `permit` at address 0 excludes `free`.
  Hence `permit ⊢ test(w)` uniformly in `w`. We can create `permit` by
  updating `free`.

Use a cell label at rank zero visible at bound `succ 0`. The WP and
recursive assertion use this same bound. The label reads the proposed
body through `view`.

```text
X = test(view(slot ∗ □X))                   has no solution
X = test(view((slot ∗ permit) ∗ □X))        has a unique solution
```

In the first case exposure would give the impossible `slot ⊢ test(w)`.
In the second the permitted packet can supply the boxed field while
retaining the slot. The unique answer is `test(view(slot ∗ permit))`.
The packet can really be initialized. This example needs neither returns
nor a negative recursive precondition to defeat exactness. The result
does **not** rule out linear storage of a continuation that must be
withdrawn in exchange for another resource.

## 6. Applying the theory to suspended contexts

The remainder uses the [switch convention](CallStudy/Switch.lean).
The generic theorems quantify over the resources at the transfer.
The concrete examples use the prototype's semantics. The xv6 application
in §9 is a source analysis and a set of proof obligations.

Let `i` index a saved context, `m` its image and `a` a possible restoration.
A *ticket* is one linear continuation usable at any admissible restoration.
Writing `q = (i,m,a)`, suppressing some indices and using `R` for a family
of records gives

```text
ticket(G,i,m) = ∀ a, ⌜admissible(i,m,a)⌝ -∗ G(i,m,a)

record(G,i)   = ∃ m, ⌜good(i,m)⌝ ∗ cells(i,m) ∗ stack(i,m) ∗ ticket(G,i,m)

offer(R,i,j,true)  = park(i,j) ∗ R(j)
offer(R,i,j,false) = raw(i,j)

input(R,q) = restored(q) ∗ cells(i,m) ∗
             ∃ j b, offer(R,i,j,b) ∗ payload(i,a,j,b)

answer(R,q) = input(R,q) -∗ WP[d(R)] resume(a)
P(G)        = answer(record(G)).
```

The WP here is a full-mask nonreturning WP with an empty library. The
restored stack has already moved into the restored context. The live
peer appears negatively through the wand. The decoder can use *both*
roles' records. These definitions assume the other fields stay fixed as
`G` varies. Further recursive dependencies must enter the parameter and
be checked too.

### Preserving records

[Record.equations](CallStudy/Record.lean) eliminates the entire claim
table. An exact solution with records `R` exists iff

```text
R = record(answer(R)).
```

Conversely the table must then be `answer(R)`. The right side computes
the decoder using that very `R`. Specialize to `R = record(K)`. By §2,
the following single rule is necessary and sufficient to preserve these
records exactly, for every good image.

```text
cells(i,m) ∗ stack(i,m) ∗ ticket(N,i,m) ⊢ record(K,i).
```

This is `Record.completion_iff`. It lets the caller supply any ordinary
final wand. The existential image can be repacked. If other clients
require the same image, prove the stronger `keep_image` premise or include
the image in the observation. Cancelling cells and stack to require
`ticket(N) ≤ ticket(K)` can lose a real solution.

### Preserving the places where records are used

A lock may see a record only under a spatial frame. A live transfer also
includes authority and payload. [Sites.lean](CallStudy/Sites.lean) takes
these two families together as the observation.

```text
memory(G,l)       = frame(l) ∗ record(G,owner(l))
crossing(G,i,a,j) = (park(i,j) ∗ record(G,j)) ∗ payload(i,a,j,true).
```

Allow the entire decoder to be any function of `memory`. Equality of
both families implies equality of the decoder and the inputs. The raw
case is unchanged. For **any consistent seed** `k` and `N = P(k)`,
`Sites.iff_fold` gives the exact preservation test

```text
∀ l,     memory(N,l)       ⊢ memory(k,l)
∀ i a j, crossing(N,i,a,j) ⊢ crossing(k,i,a,j).
```

The live test is equivalent to the following obligation at every good
caller image `n` (`Sites.live_iff`).

```text
(park(i,j) ∗ cells(j,n) ∗ stack(j,n) ∗ ticket(N,j,n)) ∗ payload(i,a,j,true)
    ⊢ crossing(k,i,a,j).
```

The proof may use all those resources together and must return the
specified result. In particular, a resource retained on the right cannot
also be spent as a linear proof of the missing ticket. These are exact
tests for preserving the chosen individual sites. A decoder that sees only
a disjunction of sites might admit further solutions.

## 7. How much must a receiver actually accept?

### Exact recursion accepting every final caller

Take `O(G) = ticket(G)` over all contexts and images. Assume the decoder
depends on `G` through the records. Inputs are monotone in tickets. At
equal visible decoders, the WP is unchanged and therefore the contract
is antitone in these inputs. This proves the hypotheses of §3.

[Cover.exists_iff](CallStudy/Cover.lean) gives a test which does **not**
ask for equality of the individual sites. Fix a consistent `k`, set
`N = P(k)`, and write `WP_k(a)` for the final WP at the original decoder.
An exact table accepting all ordinary tickets `ticket(N)` in this visible
world exists iff **both** tests pass.

```text
DecAgree β d(record(N)) d(record(k))

∀ i m a, admissible(i,m,a) →
  ticket(N,i,m) ∗ input(record(N), (i,m,a)) ⊢ WP_k(a).
```

The second line consumes the **whole** old ticket with the **new** input.
It may exploit the restored context, peer and payload jointly. It needs
one proof for each admissible restoration, with no need to run the
continuation twice. It tests all images because the stated promise covers
all tickets. If only good images are public, that restriction belongs in
the observation and the factorization proof.

To see the test, curry the input, introduce the admissibility premise
and quantify over `a`. Decoder agreement transports the WP both ways.
The result is exactly `ticket(N) ≤ ticket(P(N))`. The solution is
`P(N)` and its public tickets equal `ticket(N)`. This criterion can
accept an opaque wand without ever turning it into a canonical ticket.
It still requires a proof that **every** caller in the stated class works.

### A single transfer without changing the interpretation

Suppose instead the target already has certified evidence. Its ordinary
continuation expects `B` and returns `Q`, but the sender supplies `A`.
For arbitrary continuations of that type the exact condition is

```text
Pass(A,B,Q)  ≜  (B -∗ Q) ∗ A ⊢ Q
             ↔  A ⊢ (B -∗ Q) -∗ Q.
```

[Receiver.lean](CallStudy/Receiver.lean) proves three different tests.
Let `U` now be a same-mask update at a specified decoder and mask.

| Required receivers | Equivalent obligation |
|---|---|
| Every answer `Q` | `A ⊢ B` |
| Every answer satisfying `U(Q) ⊢ Q` | `A ⊢ U(B)` |
| One such answer `Q`, all wands of that type | `Pass(A,B,Q)` |

Necessity in the first two rows uses `Q = B` and `Q = U(B)` respectively.
Sufficiency in the second row frames the receiving wand across the update
and absorbs it into the answer. Closure passes through `C -∗ Q` by framing
`C`. The last row can still be stronger than using one particular certified
receiver with extra evidence.

[ReceiverLimits.lean](CallStudy/ReceiverLimits.lean) separates the rows.
`free` can be updated into `permit`. Direct entailment would make the
persistent permission coexist with the exclusive cell. Separately,
`free` alone proves `test(w)`, hence passes for the answer `test(w)` even
when `B = free ∗ slot`. It cannot update into `B` because framing an
existing `slot` would duplicate it. The latter example deliberately
bypasses the wand. It shows why a single successful WP proves little about
which data were actually delivered.

For the switch, `Receiver.receive` uses a certified target ticket and a
`Pass` test against its full input. `Receiver.cross` specializes to a live
caller with the original ordinary ticket. An update from `crossing(N)` to
`crossing(K)` is sufficient. The target's restored context and cells are
framed through the update. This proves one final WP in the **old** world.
It does not imply the literal equality of any invariant body.

## 8. What the checked switch models distinguish

These experiments use actual invariant semantics and program logics in
the prototype. All have empty value type. The state-sensitive models use
`check` from §5. A process expects a live scheduler. The scheduler can also
receive a raw exit. Both run the same code. Varying what is stored gives
several distinct outcomes.

| Experiment | Result | What makes it work or fail |
|---|---|---|
| [Repack](CallStudy/Repack.lean) | Bare ticket conversion fails, complete record preservation succeeds | A process stack includes `slot ∗ permit` |
| [TwoSlots](CallStudy/TwoSlots.lean) | Complete record preservation fails, preserving lock arms and live crossings succeeds | The permission is outside the bare record |
| [ReceiverLimits](CallStudy/ReceiverLimits.lean) | Even a tagged live update fails, every old final caller still fits an exact solution | The untagged scheduler input permits raw exit independently |
| [Roles](CallStudy/Roles.lean), process exposed | Unique exact solution, no completion preserving the visible decoder | Exactness forces a freely available process wand |
| [Roles](CallStudy/Roles.lean), scheduler exposed | No exact solution, despite a solution in every frozen world | The exposed assertion would have to pass the impossible check |
| [Active](CallStudy/Active.lean) | In the earlier alternating machine `K` itself is exact | Every input already provides enough to run |

**How the first three separations work.** At the final input the process
can take the scheduler claim and run it with the raw alternative. This
gives its ordinary wand for free. At the generated proposal assigning
`True` to every claim, a purported free certificate would have to justify
the first physical step with a free peer. The bad-state argument forbids
this. In `Repack` the added permission can certify either role uniformly.
Consequently the process record is just the packet at generated proposals.
The scheduler can use its raw case at that common decoder. The proof
checks the exact equations, fitting, allocation from valid resources and
access through the handle.

In `TwoSlots` an actual lock label reads the disjunction

```text
(markₚ ∗ permit ∗ record(G,proc)) ∨ (markₛ ∗ permit ∗ record(G,sched)).
```

The exclusive markers are distinct. Parking the process also supplies
`permit` at the live crossing. A marker outside the lock excludes the
matching arm inside. `exchange` withdraws the scheduler and installs the
process using the opaque ordinary wand. `startup` and `safe` establish
initialization and adequacy. The bare process record no longer includes
the permission, so its fold fails. Here the cells and stack are trivial.
Both the lock and the live proof exploit a strong, duplicable permission
that already authorizes execution. The invariant can reconstruct the
ticket at generated proposals. Its presence in the formula is no proof
that a separate saved continuation is essential.

In the constant-decoder model of `ReceiverLimits`, the live process
package is freely available with the ordinary wand. Updating it into a
certified package with that same tag would again contradict the first
step at the all-true proposal. Yet `all_run` proves the §7 test. The
scheduler can use the raw alternative, and the process can apply its
scheduler peer to that alternative. This exploits the freedom in the
existential input. A payload tying the tag to external state may forbid it.

**Changing only the observed role.** In `Roles`, let `X` denote the
process claim, `Y` the scheduler claim and `T = test(d(X,Y))`. Raw exit
and the live input reduce exactness to

```text
Y = T        X = (Y -∗ T)        hence X = True.
```

If the decoder reads only `X`, substitute `True` and the remaining WP is
fixed. This works for *any* function of the process side. In particular,
for the body `slot ∗ □X` there is a unique solution. At canonical knowledge
`slot` cannot produce the process claim even by a full-mask update in the
new world. The proof of `no_transport` allocates a new handle and shows
that transporting the old accessor to the new world would produce just
that impossible update. Even `FUpdLe` from the canonical to the solved
world fails. With the body `slot ∗ □Y`, the equation for `Y` is exactly
the impossible one from §5. This is a controlled change of label, with
the same language, preconditions and roles.

**A limitation of the earlier machine.** [Machine.lean](CallStudy/Machine.lean)
checks two guarded steps, transfer of exclusive cells, a private saved
resource, migration and retirement. A second proof in `Active.run` needs
only the active-hart token for an arbitrary restored entry. Each step
returns that token, so ordinary guarded coinduction proves the entire
run without opening the slot. Every proposed input supplies it.
`Active.issue` proves `⊢ K(q)` for every index and `exact_known` proves
`K = V(K)`. The earlier proof still demonstrates the resource operations.
It cannot test the necessity of a private continuation or the difficulty
of accepting an opaque one.

## 9. What this means for MachCSL and xv6

I traced the Lean sources of `xv6iris-lean` at
`050cf08084dd3dd60b26459afb8bfa8604708f91`. Paths and line numbers below
refer to that revision. The Lantana port branch inspected at `f6d50696`
contains no MachCSL switch implementation to instantiate here. The
following comparison distinguishes the existing step-indexed proof from
what a port to the prototype would need.

### The switch has two logically different uses of a guard

`MachCSL/Lang.lean` lines 349 and 756–764 give an empty value type and
`toVal _ = none`. In `MachCSL/Wp.lean` lines 73–74 and 153–157,
`hartWP` is the full-mask safety WP and `wpLoop h` is
`genCert -∗ hartWP gen h (pure ())` at the cycle boundary. A return
instruction transfers control within that execution. For this hart
language the guarded-hypothesis and local-licence treatments agree
pointwise by §1. A returning higher-level specification needs its own
argument. In a port, factor `genCert` into the input by currying or keep
it in the answer and use `Receiver.under_wand`. It remains a resource
obligation either way.

In `MachCSL/SwtchCtx.lean` lines 88–118 and 157–186, the index includes
admissibility, context address, process and context identity. The saved
image contains fourteen words plus stack depth and has an aligned jump
target. The universal continuation takes a future hart, register map,
status bits and root subject to admissibility and image matching. It
expects the restored kernel context, PC, saved cells and a peer package.
`none` permits migration and `some h` pins the context. The adjacent
authority is respectively `ctxParked` or `ownCtx`. A live peer contributes
`parkTokAt ∗ ▷ rec` under an existential. A dead peer supplies raw cells.
The recursive occurrence is negative. Contractiveness at lines 187–232
gives the exact fold and unfold in the original model.

`Xv6/SpecSwtch.lean` lines 37–66 quantify over `VcPay` with a `CtxMorph`
premise. The live caller supplies a final wand `HΦ`. The switch sees its
type and can consume it once. It need not know who proved it. Follow
`Xv6/ProofSwtch.lean`.

| Lines | Existing proof | Question for a port |
|---|---|---|
| 236–250 | Save fourteen words, pass a guard, unpack the target | Where can guarded hypotheses first be used? |
| 251–275 | Move the target cells and stack, restore, move resources between contexts | Which assertions survive in the new context and at what mask? |
| 282–291 | Supply the caller's raw `ownCtxCells` and payload | Can this branch remain independent of recursive evidence? |
| 293–301 | Cross authorities, apply the target's `Hwand`, choose a live peer | Can the complete receiver test be proved at this point? |
| 302–316 | Split off `HP`, enter a later, invoke `validCtx_intro`, finish with `iexact HΦ` | What fold or certified producer accepts this opaque caller? |

A physical step addresses the first question. It does not justify the
last fold. In a direct use of the §6 live rule, retain
`Hpark ∗ Hcells ∗ Hold ∗ HΦ` together **with** `HP` before line 302.
For a §7 receiver proof, retain the target and its restored resources
before applying `Hwand` at line 299. This avoids prematurely choosing
the existential tag or spending linear evidence. A same-mask update
argument also needs the mask restored and the final WP available.
`CtxMorph` supplies movement across contexts. It gives no uniformity
theorem across proposals or decoders.

### The process lock sees both roles

Follow `Xv6/SchedCtx.lean` from `procsInv` (1633–1636), through
`procLockPay` and `procLockResAt` (1561–1570), into `procSlotsAt`
(1355–1361). A faithful decoder for these lock bodies has to account for
two different recursive fields, even though a given state selects only one.

| Slot state | Relevant field in the source | Proposed observation |
|---|---|---|
| `USED`, `RUNNABLE`, `SLEEPING` | `procCtxAt` (1223–1224) contains `ctxParked` and `▷ validCtx` at `none` | A migratable process record inside the complete parked arm |
| `RUNNING` | `runSlotAt` (1244–1246) contains raw process cells, half a hart tag and `▷ schedVcAt`. The latter (1204–1205) contains `ownCtx` and `validCtx` at `some h` | A pinned scheduler record inside the complete running arm |
| `UNUSED`, `ZOMBIE` | Dormant ownership in this slot | No live record fold here provided the remaining fields are independent |

The lock also owns state, channel and other fragments. `procSlots_running`
(1506–1537) uses the outside half tag to recover the specific hart.
Thus even a lock with a single state at a time can make the *definition*
of the WP depend on both families. Splitting the lock into two labels
read by the same WP would still leave joint dependence. The one-sided
theorem would require a separate independence argument.

`pSched` (1103–1117) discriminates the resumption by addresses. A resumed
process receives a live pinned scheduler and `RUNNING` resources. A
resumed scheduler gets the process's park state with
`back = decide (needsCtx st)`. By lines 67–80, `parkOk` excludes `USED`.
The returning parks are `RUNNABLE` and `SLEEPING`. `ZOMBIE` is raw and
`USED` still needs a separate stored record. The payload contains trap
CSRs, interrupt resources, the hart tag and `procHeldAt`. The last
includes the held lock, whole state, public resources and a conditional
element (687–693). The dormant payload at 779–787 matters on exit.

These facts limit three tempting transfers from the small examples.

1. The two roles have different restoration demands and different raw
   alternatives. A shared residual as in §4 has to be demonstrated.
2. A live state does not entitle us to choose a zombie payload. The raw
   fallback in `ReceiverLimits` depended on a much weaker protocol.
3. `slotUsed` is persistent and can be extracted at allocated slots
   (1271–1278, 1363–1366). It records allocation history. There is no
   proof here that it supplies a continuation, that it travels in the
   switch payload, or that it behaves like `permit`. Similarly, the
   persistent lock handle does not establish the lending premise in §5
   for a linear saved record.

### Proof obligations in the order I would try them

1. **Choose the promise.** For a port allowed to change producers, keep
   `K` and prove uniform production of the actual private continuation
   resources. Check the pinned scheduler producer in
   `Xv6/ProofScheduler.lean` 655–689, the migratable process producer in
   `Xv6/ProofSched.lean` 607–652, and initial creation in
   `Xv6/ProofForkretPark.lean` 259–273. Preserve the future-hart choice in
   `Xv6/SpecSched.lean` 64–73 and the raw exit at
   `Xv6/ProofSched.lean` 829–835. These changes require revisiting clients
   of the generic specification.
2. **For an exact fold, try the framed sites.** Define the two families
   of lock observations above, indexed by enough state to retain all
   tags, images and authority. Include every other use of these records
   in visible labels and contract inputs. Verify the factorization and
   fitting premises, including other recursive invariant dependencies.
   Prove `memory(N) ≤ memory(K)` on each arm and the two directional
   `crossing(N) ≤ crossing(K)` tests with their actual payloads. Success
   constructs the exact table `N` while preserving these observations.
   An impossibility proof for one arm rules out that preservation promise.
3. **For accepting every old final ticket**, the alternative exact target
   is §7. Prove visible decoder agreement at `N` and run each whole
   ordinary ticket on the new input, retaining all restoration choices.
   The unique table is then `P(N)`. Translating the general convention
   requires proving the correspondence of the existential context
   indices, generation certificate, masks and payloads. If only one
   switch proof is needed, the local receiver test may suffice without
   constructing any new recursive table.
4. **If the world has to change**, solve the joint equation and recheck
   the WP proofs in that world. For the original recursive specification
   a newly chosen exact interpretation can suffice if all clients use
   it. Preserving the old certified decoder is an additional requirement.
   Check actual initial resources, migration and both directions of
   resumption. An equation with no useful producers would not verify xv6.

The role restrictions of `pSched` could justify a specialized theorem.
The generic `SWTCH` quantifies over payloads and cannot assume them.
No result here establishes or refutes exact joint recursion for the
actual xv6 locks. In particular the boxed obstruction would need a
lending proof which the source does not provide. The recommendation
remains ordinary guarded WP hypotheses with `J = ∅` hidden by default,
an explicit library when needed, and a separate theorem stating exactly
which recursive interface a particular development can fold.

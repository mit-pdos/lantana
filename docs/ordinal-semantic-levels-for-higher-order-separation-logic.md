# Ordinal semantic levels for higher-order separation logic without global Löb

**Research note · December 2026**

**Yes.** For every set-sized ordinal height, one can construct a higher-order separation logic in which ghost resources store semantic assertions about earlier resource worlds. Clients can quantify over all assertions on a specified world, write formulas at one public assertion type, and provide a semantic level bound when storing them. The construction admits nested invariants and a later-free masked opening rule at every registry rank, including limits.

There are two distinct results. The first is an assertion model and an invariant protocol, for which this note gives a concrete construction and paper proofs. The second would be a concurrent program logic proving fair refinement or eventual discharge. To obtain that result one must supply an operational semantics, a suitable WP or simulation, and an adequacy proof. A comparison with Lilo has to keep both results in view. The proposed ordinal construction and interface have not been mechanized or benchmarked.

## 1. Build the worlds before storing predicates on them

Fix an ordinal $\Theta$. There is a world $H_\alpha$ at each cut $0\leq\alpha\leq\Theta$ and a registry at each rank $\alpha<\Theta$. A cut names precisely the registries *strictly below it*. The theory is parameterized by $\Theta$ throughout. Successor, limit, countable, and uncountable heights use the same definition.

Use the following concrete setting.

- $B$ is a unital, discrete partial commutative monoid (PCM) of ordinary resources. It can include the heap, first-order ghost resources and an immutable directory of symbolic levels. We reason at valid resources.
- $\mathrm{Pred}(H)$ is the set of upward-closed predicates on resources in $H$. Write $h\preceq h'$ when $h'$ extends $h$ by a compatible resource. Predicates are identified by equivalence at all resources. This is an affine model of intuitionistic bunched implications (BI).
- Given a carrier $X$, let $R_\alpha(X)$ be a specified unital resource algebra. For invariants it includes an authoritative finite map from local names to immutable values in $X$, with duplicable singleton agreement fragments. It also includes the mask resources described in §4. Other components, such as a ghost map containing lists of values in $X$, can be included. All components must be defined once $X$ is given and fit in the chosen metatheory.

Define by transfinite recursion

$$
H_\alpha = B\times\prod_{\beta<\alpha}R_\beta(A_\beta),
\qquad A_\alpha=\mathrm{Pred}(H_\alpha).
$$

The product uses componentwise composition and validity. To construct $H_\alpha$, every $A_\beta$ on its right-hand side has already been constructed. Consequently $R_\alpha(A_\alpha)$ can contain actual predicates, including predicates with implications, wands, or higher-order quantifiers. There is no variance condition on occurrences of a **previously fixed** $A_\alpha$ merely to define a set or PCM over it. Each chosen PCM still has to satisfy its own laws.

In particular $H_0=B$, and $H_{\alpha+1}\cong H_\alpha\times R_\alpha(A_\alpha)$. At a limit $\lambda$, a resource gives compatible information at every earlier cut. For the full product above, that is precisely an element of $H_\lambda$. We then take **all admissible predicates on this world**. Taking only predicates lifted from a single earlier cut would give a smaller logic. Section 4 uses the full product deliberately.

For $a\le b$, projection $\pi_a^b:H_b\to H_a$ drops the coordinates of ranks at least $a$. A section $e_a^b:H_a\to H_b$ fills those coordinates with units. These maps compose coherently and $\pi_a^b e_a^b=\mathrm{id}$. This provides cumulative levels of assertions by pullback, $\uparrow_a^b q=q\circ\pi_a^b$. Upward lifts preserve and reflect entailment.

**Size.** In ordinary set theory this is a family of set constructions along any given set ordinal. One can always state a new instance at a larger height. There is no single set of all ordinals or single last registry containing the entire extensible hierarchy. In Rocq or Lean, choose a small presentation of the level order, sufficiently large host universes for the carriers and products, and a representation of extensional predicate equality. A setoid with pointwise equivalence suffices for agreement. Each object-level rank need not cost a distinct host type universe. Because the construction is by initial segments, extending the height preserves earlier stages when the base and registry choices are kept fixed. An interface that also quantifies over arbitrary *types of PCMs* has a separate universe obligation. For a type-theoretic treatment of well-founded level orders and coherent lifting, see Kovács. [Generalized Universe Hierarchies][kovacs]

## 2. The exact storage test and the higher-order logic

Fix the public type $\mathsf{iProp}=A_\Theta$. For $P:\mathsf{iProp}$, abbreviate $\pi_a^\Theta,e_a^\Theta$ by $\pi_a,e_a$. Define

$$
\mathsf{Fits}(a,P)\quad\Longleftrightarrow\quad
\exists q:A_a.\ P\equiv q\circ\pi_a .
$$

Here $\equiv$ means global pointwise equivalence. The following three tests are equivalent.

1. $\mathsf{Fits}(a,P)$.
2. $P\equiv(P\circ e_a)\circ\pi_a$.
3. For every $h,h'$, if $\pi_a h=\pi_a h'$, then $P(h)\leftrightarrow P(h')$.

**Proof.** A lifted predicate is constant on projection fibers. Conversely $h$ and $e_a(\pi_a h)$ lie in the same fiber. The restriction $P\circ e_a$ is upward closed and supplies the required representative. Thus an implementation can compute the payload from $P$ and use the proof only to justify the conversion. No formula inspection or choice of a representative is needed. The same test applies between any two cuts.

For $a<\Theta$ this is a necessary and sufficient condition for representing the **denotation itself** in registry $a$ through this interface. At the ambient cut every predicate fits. An assertion that first fits at $\Theta$ can be stored if we extend to a world with registry $\Theta$ and lift the assertion there. Classically there is always a least cut at which a given ambient predicate fits, since the cuts form a well-order. Clients need only exhibit an upper bound. Holding some additional resource that currently makes $P$ true does not prove the global equivalence required by the test.

This gives a useful form of open-endedness. A larger theory can store **every assertion of an entire fixed earlier theory**, uniformly in its assertion parameter. Once clients use the new registry, the enlarged theory contains assertions whose denotations were unavailable in the earlier one. Reapplying the extension moves the boundary again.

### Logical operations

The usual affine BI interpretations apply. Separating conjunction splits the local resource, the wand quantifies over compatible frames, and intuitionistic implication quantifies over resource extensions. Pullback along a prefix projection preserves all three. A lower split can absorb the upper tail in one of its pieces. A lower frame or extension can be tested in the upper world by giving it a unit tail. These arguments use the independence of the product components. Affine $\mathsf{emp}$ holds at every valid resource. A linear model with an exact-unit $\mathsf{emp}$ would require a different lifting convention.

For an Iris-style persistence modality, choose resource algebras with the usual monotone idempotent core and take cores componentwise. Then $\Box P$ tests $P$ on the persistent core of the resource, and projection commutes with this operation. In §4 the core retains immutable agreement fragments and drops full authority and exclusive mask tokens. Thus the handles there can also be used as persistent hypotheses. This extra structure can be chosen for the base and any optional ghost components.

The basic frame-preserving update $\mathsf{bupd}(P)$ holds at $h$ when for every compatible frame $f$ there exists $h'$ compatible with $f$ and satisfying $P$. It also commutes with lifting. To lift a lower update, retain the current upper tail while applying the lower update to the lower portion of the frame. For the converse, test a lower frame with a unit tail and project the upper update witness. These observations justify the usual proof rules for bounds on BI connectives and basic updates.

**Quantification.** Once $H_a$ is fixed, so is $A_a$. Given $b\le a$ and an extensional family $F:A_b\to A_a$, define

$$
(\forall q:A_b.\,F(q))(h)=\forall q\in A_b.\,F(q)(h),
\qquad
(\exists q:A_b.\,F(q))(h)=\exists q\in A_b.\,F(q)(h).
$$

This ranges over **every semantic predicate** at the chosen cut. Even $b=a$ is legitimate in a suitably sized host logic. Quantifying over functions, tuples, or lists of earlier predicates works the same way. The storage restriction enters when a resource *carries* that quantified assertion. In particular, at $H_{a+1}$ one can write

$$
\exists q:A_a.\;\mathsf{Handle}_a(k,q)*\uparrow_a^{a+1}q .
$$

The witness is both named and spatially interpreted, and the return type makes the handle visible. This is one explicit form of higher-order spatial quantification. A second example of assertion-valued ghost state is an exclusive cell in $R_a(A_a)$ whose value is a continuation of type $V\to A_a$. Its sole owner can update the cell to a new continuation by a frame-preserving update. An immutable public fragment promising the old value would preclude that replacement. The resource algebra determines the update policy, and the rank determines which continuations are legal values.

For any fixed domain $X$, if $\mathsf{Fits}(r_x,P_x)$ for each $x:X$, then $\forall x.P_x$ and $\exists x.P_x$ fit at $\sup_x r_x$, within the chosen height. This gives an upper bound. Logical simplification can yield a smaller one. A world-dependent domain also needs a bound on how its membership or interpretation depends on the world. In this raw affine model global validity of $\exists x.P_x$ even gives a uniform witness by evaluating at the unit and applying upward closure. A witness under an update, or in a fair-refinement adequacy theorem, has additional premises.

### What ordinal ranks measure

Suppose registry $n$ contains a distinguishable flag for every natural $n$. Then $P=\exists n.\,\mathsf{ownFlag}(n)$ has exact depth $\omega$. At any finite cut $k$, the empty resource and the one owning only the flag at $k$ have the same projection and disagree on $P$. Both witnesses have finite support. Registry $\omega$ can store $P$. The resulting handle is observable at $\omega+1$.

More generally, for a **set-sized dependency graph** of modules or registries, draw an edge $v\to w$ when the interpretation at $v$ requires an earlier interpretation at $w$. A strict ordinal assignment exists exactly when this relation is well-founded. In that case $r(v)=\sup_{v\to w}(r(w)+1)$ supplies one. Conversely a strict descent along every edge permits induction by the assigned ordinal. The height must accommodate those ranks and the cuts at which clients use their handles. This statement covers arbitrary well-founded branching. Mere absence of finite cycles is insufficient for an infinite graph.

That graph theorem ranks specified dependencies. The exact criterion for an arbitrary semantic predicate remains the projection-fiber test. For example, in the full product, “infinitely many flags are owned” can survive any one-coordinate change while varying between two resources with the same finite prefix. Checking each coordinate in isolation would miss that dependence. Ordinals admit unbounded well-founded dependencies. Genuine self-dependence or mutual dependence requiring strict descent has no ordinal ranking.

## 3. What the client writes

A client can keep ordinary notation for $*$, $-\!*$, quantifiers, handles, and specifications. The public signature needs a way to establish and reuse bounds. One possible presentation is

```text
iProp                         -- one public BI type
Fits a P                      -- P has a semantic representative at cut a
Rank k a                      -- immutable first-order agreement on k's rank
Bound k P                     -- certified connection between P and that rank
Inv u N P                     -- handle for a body certified storable at u
```

The first usable implementation can give $\mathsf{Bound}(k,P)$ a hidden ordinal $v$, an immutable rank certificate for $k$, and a proof of $\mathsf{Fits}(v,P)$. Equivalently, the client can pass a sealed $\mathsf{xProp}\,k$ exposing its underlying assertion. Rank agreement must be tied to the storage certificate. An object-level $k\mapsto v$ can be a persistent first-order ghost fact at the chosen basis. Looking it up requires no interpretation of the assertion being certified. The certificate itself must justify conversion for all resources and, in any Kripke extension, uniformly over admissible future worlds. A proof of $P\leftrightarrow Q$ at one current local resource is too weak.

Suppose a client has $P$, $\mathsf{Bound}(i,P)$, $\mathsf{Rank}(i,v)$, and $\mathsf{Rank}(j,u)$. When $v\le u<\Theta$, lift the representative from $A_v$ to $A_u$, store it at destination $j$, and return the persistent handle. The representative may equally be taken to be $P\circ e_u$. Opening and closing reuse the equivalence from allocation. There is no new search for $P$'s level at each use.

| Client operation | Sufficient bound or obligation |
|---|---|
| Combine $P$ and $Q$ with $*$ or a wand | The larger certified depth |
| Quantify over a family | A common depth for its branches, or their supremum |
| Store a body of depth $v$ in registry $u$ | $v\le u$ |
| Use the handle produced by registry $u$ | Depth $u+1$ suffices. A distinguishable native handle first fits there. |
| Store that handle in an outer invariant | Any registry $w\ge u+1$ |
| Store a separately defined program specification | A semantic bound on the specification, including its world or update assumptions |

The non-strict comparison in the third row is intentional. A world of depth $u$ already excludes registry $u$. Expressed in terms of individual registry ranks actually read by the body, all must be **strictly below** $u$ and their supremum need not be attained.

Ordinary formulas can be elaborated directly into BI. A library exports a bound for an opaque constructor once. A tactic composes those lemmas when storage requires evidence, and a user can prove a tighter semantic bound by equivalence. A complete solver for unrestricted predicates is unrealistic. If $b$ is a forgotten ownership flag and $C$ a closed proposition, then $C\land\mathsf{own}(b)$ factors through the cut forgetting the flag exactly when $\neg C$. Rocq or Lean still checks ordinary terms, universe constraints, and certificates. This design removes the requirement to construct and typecheck a stratified formula AST at every connective. Its effect on elaboration time, proof size, and user annotations is an empirical question. USSL's shallow predicates, restriction/lift test and refinement automation give a mechanized precedent at finite levels. [USSL, §§2–4][ussl]

## 4. A masked invariant protocol at arbitrary ordinals

Agreement alone supplies a persistent name for a predicate. An invariant also needs shared resources satisfying the body while closed, and exclusive permission to transfer them out and back. Here is one concrete realization that works at every cut in the full-product model. It adapts the finite-registry invariant arguments in Iris and Lilo. The treatment of limit cuts, including the bundle of authorities, is part of the present construction. [Iris, §§7.1–7.2][iris] · [Iris world-satisfaction implementation][iris-wsat] · [Lilo, §5.2][lilo]

**Registry and masks.** A raw name is $k=(r,i)$ with $i\in\mathbb N$ local to rank $r$. At coordinate $r$ take three independent components.

1. An authoritative finite map to $A_r$ with exact, extensional agreement. From a full authority for $I_r$ and a singleton fragment for $(i,q)$ one learns $I_r(i)=q$ in the predicate setoid. The fragment composes with a copy of itself.
2. Enabled tokens $E(S)$ for sets of local names under disjoint union. The complete enabled mask may be infinite.
3. Disabled tokens $D(S)$ for **finite** sets of local names under disjoint union. This finiteness ensures that a frame cannot claim every prospective disabled name at a given rank.

Denote singleton tokens by $E_k,D_k$. A fragment $\mathsf{H}(k,q)$ in the first component is a duplicable handle. The public invariant at namespace $N$ hides the local ID and stores the lower representative of the certified body. We assume a fresh choice from infinitely many eligible names in $N$ at the chosen rank. Mask removal and restoration operate on the raw identity or its enclosing namespace in the usual way.

**World satisfaction at a cut $b$.** A table $M$ has finite domain in $\{(r,i)\mid r<b\}$ and $M(r,i)\in A_r$. Let $S_b(M)$ be **one resource** whose registry coordinate at each $r<b$ is the full authority for the rank-$r$ slice $M_r$, with all other components unit. At unused ranks this is the authority for the empty map. For $k=(r,i)$ let $P_k=\uparrow_r^b M(k)$. Define

$$
W_b =
\exists M.\;
\mathsf{own}(S_b(M)) *
\mathop{\Large\ast}_{k\in\mathrm{dom}(M)}
\bigl((D_k*P_k)\lor E_k\bigr).
$$

The left branch describes a closed invariant and holds its body in escrow. The right branch describes an open one. The rank-local authority makes each handle agree with **this particular table**. At a limit the table still has finite domain. There is one ordinary ownership assertion for $S_b(M)$ and a finite separating conjunction for its allocated entries. A full authority for an empty map is distinct from the PCM unit, so $S_b(\varnothing)$ can have infinite support. The initial model supplies this valid bundle and the full enabled mask. Manufacturing that bundle from a unit in the presence of arbitrary frames would be a different claim. A model restricting *all raw resources* to finite support needs a different authority representation.

**Opening.** From $W_b*\mathsf H(k,q)*E_k$ with $r<b$, lookup gives $M(k)=q$. The open branch inside $W_b$ would duplicate $E_k$, violating validity. The closed branch therefore supplies $D_k*\uparrow_r^b q$. Replace that entry by the externally supplied $E_k$ and reassemble $W_b$. The caller obtains the body and $D_k$. Keep a copy of the persistent handle for closing.

**Closing.** From $W_b*\mathsf H(k,q)*D_k*\uparrow_r^b q$, the closed branch would duplicate $D_k$. Recover $E_k$ from the open branch, install the returned body with $D_k$, and reassemble $W_b$. The original mask is restored. Both entailments are stable under disjoint frames. The closing capability is valid after other permitted updates because it works for any current witness $M$ agreeing with the surviving handle.

**Allocation.** With $W_b$ and the body, fix any compatible frame. At the chosen rank select a namespace name unused in $M$ and outside the finite disabled sets already held by the frame and the resources retained during the update. Generate its $D_k$, update the full authority to add the fresh name, and return the matching fragment. Because the old full authority was present, a compatible frame cannot contain an agreement fragment for an unregistered name. Store $D_k*P_k$ in the new entry. This is a frame-preserving basic update with an existential result, so the fresh witness may depend on the frame. This argument uses no later and no induction on program steps.

Define a masked update in $A_b$ by

$$
\mathsf{FU}_b^{E,E'}(Q) =
(W_b*\mathsf{En}_b(E))\;-\!*\;
\mathsf{bupd}\bigl(W_b*\mathsf{En}_b(E')*Q\bigr),
$$

where $\mathsf{En}_b(E)$ owns the enabled slices of the mask. The two token-transfer entailments package into an accessor. For $k\in E$, opening at $E$ yields $P$ at $E\setminus\{k\}$ and a continuation taking $P$ back and restoring $E$. Allocating an invariant with an established body is available under a fixed mask. To open across a *program instruction*, a program logic must enforce its atomicity or other reclosure discipline.

**Lifting a lower masked update.** In this particular construction, for $a\le b$,
$W_b\equiv\uparrow_a^b W_a * T_{a,b}$. To define $T_{a,b}$, use the same formula restricted to names of ranks in $[a,b)$, with their bodies interpreted on $H_b$. Splitting a finite $M$ into the two slices splits the authority bundle and the escrow conjunction. Conversely, the two finite tables have disjoint rank domains and can be united. A high body can own lower resources, so $T_{a,b}$ need not be a predicate on the upper coordinates alone. Separation gives precisely the frame that the proof needs.

For lower masks $E,E'$ and any unchanged higher mask $F$, it follows that

$$
\uparrow_a^b\bigl(\mathsf{FU}_a^{E,E'}(Q)\bigr)
\;\vdash\;
\mathsf{FU}_b^{E\cup F,E'\cup F}(\uparrow_a^b Q).
$$

Split $W_b$ and the enabled mask, apply the lifted lower update to the lower part, frame $T_{a,b}$ and the higher enabled tokens across the basic update, then reassemble. This is one direction for the specified update and registry. An upper update can use additional invariants. Program reductions and fair schedules play no role in this lemma.

**Nested invariants now follow.** Allocate a body $P$ at $r$, obtaining a persistent handle of depth $r+1$. Copy that handle into an invariant at $s\ge r+1$. Opening the outer invariant yields the lower handle, and opening the inner one yields $P$, subject to the masks for both. The same proof applies if either rank is transfinite. Cross-rank nesting therefore has both a representation and an access protocol.

## 5. A WP inside an invariant

Consider a callback $f$ whose proof reads a counter protected by an invariant at rank $r$. Fix a world $H_a$ with $r<a$ and suppose a program logic has supplied a semantic predicate
$Q_f=\mathsf{WP}_a(f(),\lambda v.\,v>0)\in A_a$.
For a callback slot $t$, the following is a valid invariant body at rank $a$ when the slot itself is visible at $a$.

$$
\exists f.\;t\mapsto f * Q_f .
$$

Opening this invariant at a higher cut gives the stored contract. If the contract must be copied out while the slot stays populated, the shared data structure must use a duplicable contract or a protocol for transferring a single use. This issue is ordinary separation of resources and is independent of levels.

There are three separate questions about this example.

| Question | Answer |
|---|---|
| Can one denote and store the lower WP? | Yes, once it is an admissible predicate on $H_a$. All of its semantic dependencies count, including world satisfaction, updates, continuation, and postcondition. A masked update defined entirely at $a$ is already an example of such a storable higher-order contract. |
| Can the callback execute safely, terminate, or refine something in the larger world? | That needs the corresponding WP semantics and a theorem of reuse under extension. Section 4 proves the update part for this model. A program theorem must also handle machine steps, interference, and the chosen observations. |
| Can the stored WP assume access to this very slot invariant to justify its own meaning? | A direct, genuine dependency on registry $a$ fails the $H_a$ projection test. The program may still call the same runtime object if its contract is justified by a lower interface or a separate operational argument. |

Thus “a WP can appear inside an invariant” and “any ambient WP can appear inside any invariant” describe different interfaces. A smaller mask on a full-world WP does not by itself establish a smaller semantic dependence. Even a value case can mention ambient fancy updates. A written occurrence of an upper-world connective can also simplify away. A semantic equivalence to a lower predicate suffices. [Iris WP definition][iris-wp] · [Nola, §4][nola]

## 6. Coverage against Lilo, Iris, and Transfinite Iris

| Feature | Ordinal semantic levels | Lilo | Iris with natural or transfinite step indices |
|---|---|---|---|
| What is indexed? | The resource world a predicate observes. Clients may use one ambient type. | The datatype of storable proposition codes and the world used to interpret or open them. The development also has an ambient semantic logic. | Approximation of truth and equality for one ambient assertion type. The index is hidden from ordinary invariant clients. |
| Higher-order binders | All semantic predicates on a specified constructed world, including same-cut quantification as in §2. | Higher-order spatial binders over earlier codes. A binder body can inspect a code. First-order binders have same-stratum bodies. | Higher-order quantification over ambient assertions, subject to the host universes and the model's admissibility requirements. |
| Higher-order ghost state | Registers earlier semantic predicates and algebraic structures built from them. Extensional agreement at a fixed raw ID is immediate. | Registers codes in invariant and protocol resources. Raw agreement uses code identity. | Admissible locally contractive ghost-state constructions over ambient assertions. Standard saved proposition agreement delivers later-guarded internal equality. |
| Nested invariants | Each observable native handle needs a higher cut. An outer body can store inner handles and open them under masks. | A token can name a same-stratum body. Actual opening uses a strictly higher world. | An arbitrary ambient assertion can be an invariant body. The usual accessor exposes it under later. |
| WPs in invariants | Any WP with a certified lower semantic interpretation. No generic same-world WP storage rule. | The artifact has stratified simulation WPs and triples. A WP can be registered at its own syntactic stratum and accessed from a higher world. | Any ambient WP can be the stored assertion. Reuse still follows the rules for later, masks, and the chosen program logic. |
| Recursion and Löb | Ordinary well-founded definitions and monotone least/greatest fixed points where applicable. No built-in global later or Löb. | Step-index-free stratified interpretation and operational simulation rules. | Guarded fixed points, the logical later, and Löb. Transfinite Iris retains these. |
| Liveness result | Assertion semantics and the invariant protocol have no per-step fuel rule. No fair-execution adequacy theorem is supplied here. | Mechanized fair relational reasoning, duties and promises, helping, and termination-guaranteeing examples. | Ordinary Iris supplies its safety logic. Transfinite Iris additionally demonstrates termination and termination-preserving refinement. Lantana supplies another program logic and temporal adequacy over Transfinite Iris. |

Sources for the comparison are [Lilo, §§5 and 7][lilo], the [Lilo artifact][lilo-art], [Iris from the Ground Up, §§4–7][iris], the [Iris invariant accessor][iris-inv], [saved propositions][iris-saved], [Transfinite Iris, §§4–7][ti], and [Lantana, §§5–7][lantana].

### Two obstacles to translating Lilo exactly

**The meaning of a level differs.** Lilo admits $\mathsf{syn\_inv}(i,N,c):S_i$ for $c:S_i$. The token names the code without evaluating it. Its invariant world $W_i$ is built at $S_{i+1}$, and the cumulative world at $x$ handles ranks $i<x$. In the artifact, $\mathsf{syn\_wpsim}(i,\ldots)$ and its postcondition can both live at $S_i$, while its invariant world covers smaller indices. Hence a body can be a same-syntactic-level WP without that WP gaining the power to open its containing invariant. [Lilo, Figs. 5–6][lilo] · [Invariant and update definitions][lilo-inv] · [Simulation WP][lilo-wp]

For an expressivity test, put $C_0=\mathsf{emp}$ and $C_{n+1}=\mathsf{Inv}(N_n,C_n)$. All $C_n$ can inhabit one Lilo stratum. The direct semantic translation, assigning every wrapper a native observable handle, needs unbounded finite depths. A limit cut can contain the whole family. A single source assertion can select among its members using $\exists n.\,\mathsf{tag}(n)*C_{n+1}$, with an exclusive first-order cell that fixes the witness $n$. For any proposed finite cut, choose a deeper branch and compare two local resources that agree on the tag and the lower coordinates but differ on its outer handle. Storing this combined denotation raises the handle depth again. This refutes a uniform *finite* rank per source stratum for that translation. A fixed small set of well-founded structural trees does have a set-sized supremum of ranks. Ranking trees alone gives no translation theorem for binders, agreement or program judgments.

**There is a stronger separation at every height.** In a Lilo stratum with an inhabited predecessor, the code for pure true and an explicit lift of the preceding code for pure true have different constructors and the same interpretation. Write them as $c$ and $d$. A higher-order binder can use the pure test $x=c$, distinguishing $c$ from $d$. At one *raw registration ID*, agreement fragments labelled $c$ and $d$ are incompatible, while two fragments labelled $c$ are compatible. In the extensional model their translated payloads are identical. No increase in ordinal height can recover an observation erased by that identification. Two public handles in one namespace can have different raw IDs, so that case supplies no such contradiction. [Lilo syntax and interpretation][lilo-syntax] · [Generic registry and raw handles][lilo-reg]

Replacing a binder over $S_i$ by one over all of $A_a$ also changes the range of witnesses. Even if clients observe only meanings, preservation needs a proof that the image suffices, or a binder explicitly restricted to that image. If exact compatibility is required, a library can keep the old code or another distinguishing descriptor as a ghost value, expose a shallow $P$, and certify that the fixed decoder sends that value to $P$. Lilo's invariant library already abstracts over a carrier and decoder. Retaining the old representation preserves those observations in the original subsystem. It gives a different interface from erasing every code, and it does not establish a whole-program embedding in the new model. [Lilo registry and decoder][lilo-reg] · [Nola, §§2 and 6][nola]

**Operational coverage matters separately.** Lilo's elimination stack stores a client-specific atomic update for a helper and can hide a client postcondition in an outer invariant. The verified specification is a mixture of LAT and HOCAP styles, including a commit-only update. The paper leaves the stronger full logically atomic specification for that example open. This model can type a bounded predicate of the same shape and transfer an escrowed resource. Deriving Lilo's atomic-update semantics, delayed promises, and fair progress for the helper requires separate proofs. [Lilo, §7.2][lilo-stack] · [Offer and outer invariant][lilo-offer] · [Stratified triples and atomic updates][lilo-triples]

### The role of the ordinal in Transfinite Iris

Iris solves a recursive equation of the form $\mathsf{iProp}\cong\mathsf{UPred}(F(\mathsf{iProp}))$, with suitable local contractiveness. That is what lets the same semantic assertion domain occur inside the ghost signature. In Transfinite Iris the truth of a step-indexed proposition is downward closed, and its later has the interpretation

$$
(\triangleright P)(\alpha)\;\Longleftrightarrow\;
\forall\beta<\alpha.\,P(\beta).
$$

Well-founded induction on the truth index yields Löb for this modality. Moving to suitable ordinal indices also gives the small-domain existential property. One cost is loss of the general rule commuting later outward through a nonempty existential. Ordinary Iris and Transfinite Iris accordingly have distinct proof theories even though both accept arbitrary ambient invariant bodies. [Iris, §§4–5][iris] · [Transfinite Iris, §§6–7][ti]

In the proposed tower, $P\in A_\Theta$ takes one local resource as input. A claim of low depth is a theorem about that function. Construction of registries uses well-founded induction in the metatheory, and no program instruction lowers a registry rank. There is no corresponding global later from which to derive the Iris Löb rule. The lattice of upward-closed predicates still supports ordinary monotone induction and coinduction. This does not solve an arbitrary mixed-variance recursive equation for the ambient assertion domain. A distinguishable fragment in registry $a$ can vary between resources with the same projection to $H_a$. Hence a body observing that fragment cannot be represented *extensionally in that very registry*. This obstruction applies to the native extensional storage interface defined in §2. Other foundations can use different representations.

## 7. What would turn this into the desired liveness CSL?

A liveness theorem must say what happens on a whole execution. The rank theorem says which observations a predicate can make on one resource world. A process can preserve every storage invariant forever while leaving an obligation pending. For the intended fair program logic, three proof obligations remain.

1. **Define the program judgment.** For example, supply a fair source–target simulation or a total WP at each cut, including the semantics of forks, continuations, observations and scheduling. Show that the particular nested contracts are admissible predicates and establish their depth bounds. A name for a promised postcondition is a payload. Transferring responsibility for establishing it requires rules with semantics.
2. **Prove reuse under interference.** State the extension theorem for programs or simulations. A client may install new high invariants that own low resources or start threads that change enabledness. Account for the machine transitions and for stalls introduced by projection. Section 4 supplies a mask-preserving lifting lemma for ghost updates. Projecting a fair execution to another fair execution, or accounting for its lost progress, is additional work.
3. **Prove temporal adequacy.** For the chosen fairness assumption, show that every fair maximal concrete execution satisfies the specified temporal property or matches an allowed abstract execution. This is where an eventual-discharge argument belongs. Eliminating global Löb removes one source of circularity. Soundness of a proposed fuel-free stepping rule still turns on this temporal theorem. Lantana's proof and counterexample are relevant tests of such a rule. [Lilo][lilo] · [Lantana paper][lantana] · [Lantana counterexample artifact][lantana-art]

**Relation to the starting literature.** USSL supplies the closest working precedent for a shallow storability interface and dynamically allocated, predicative invariants. Its presented client language uses finite layers. Its stored ghost actions and resource-carrying trades are useful precedents for communicating a client contract. Nola develops later-free, parameterized higher-order ghost state *inside Iris* and shows how a triple can mention higher-level pre- and postconditions while using a lower invariant world. Koronkevich and Bowman give a semantic stratification of higher-order reference dependencies in a programming-language model. Hobor, Dockins and Appel develop indirection via approximation. Parameterized coinduction provides compositional proofs for monotone greatest fixed points and can be used in a simulation layer. None of those results, by itself, is a fair-adequacy theorem for the ordinal resource model above. [USSL, §§3.5–3.6 and 4][ussl] · [Nola, §§2–4][nola] · [Type Universes as Kripke Worlds][kripke] · [A Theory of Indirection via Approximation][indirection] · [The Power of Parameterization in Coinductive Proof][paco]

**Conclusion.** The general affirmative result is higher-order semantic quantification, extensional assertion-valued ghost resources, and later-free masked invariants for **every specified set ordinal**. The projection test gives the exact storage boundary, including at limits. What it relinquishes is observable code identity and unrestricted same-world storage. What remains to establish for the intended application is a fair operational logic whose proofs can be stored and reused through that interface.

## References

- Jung, Krebbers, Jourdan, Bizjak, Birkedal and Dreyer. *Iris from the Ground Up* (JFP 2018). [Paper][iris] · [Invariant protocol][iris-wsat] · [Public invariant interface][iris-inv]
- Spies, Gäher, Gratzer, Tassarotti, Krebbers, Dreyer and Birkedal. *Transfinite Iris* (PLDI 2021). [Paper][ti]
- Lee, Lee, Yoon, Cho, Kang and Hur. *Lilo* (OOPSLA 2025). [Paper][lilo] · [Archived Rocq artifact, v3][lilo-art]
- Matsushita and Tsukada. *Nola* (PLDI 2025). [Paper][nola]
- *USSL: A Universe-Stratified Concurrent Separation Logic for Intrinsic Proofs of Dependently Typed Programs*. Earlier predicative PulseCore manuscript. The published PulseCore uses a different impredicative construction. [Manuscript][ussl] · [Published PulseCore][pulse]
- Kovács. *Generalized Universe Hierarchies and First-Class Universe Levels* (CSL 2022). [Paper][kovacs]
- Koronkevich and Bowman. *Type Universes as Kripke Worlds* (ICFP 2025). [Paper][kripke]
- Hobor, Dockins and Appel. *A Theory of Indirection via Approximation* (POPL 2010). [Paper][indirection]
- Hur, Neis, Dreyer and Vafeiadis. *The Power of Parameterization in Coinductive Proof* (POPL 2013). [Paper][paco]
- Lee, Kaashoek, Zeldovich and Tassarotti. *Decoupling Liveness Obligations from Threads in the Lantana Concurrent Separation Logic*. [Preprint][lantana]

[iris]: https://people.mpi-sws.org/~dreyer/papers/iris-ground-up/paper.pdf
[iris-wsat]: https://plv.mpi-sws.org/coqdoc/iris/iris.base_logic.lib.wsat.html
[iris-inv]: https://plv.mpi-sws.org/coqdoc/iris/iris.base_logic.lib.invariants.html
[iris-saved]: https://plv.mpi-sws.org/coqdoc/iris/iris.base_logic.lib.saved_prop.html
[iris-wp]: https://plv.mpi-sws.org/coqdoc/iris/iris.program_logic.weakestpre.html
[ti]: https://iris-project.org/pdfs/2021-pldi-transfinite-iris-final.pdf
[lilo]: https://sf.snu.ac.kr/publications/lilo.pdf
[lilo-stack]: https://sf.snu.ac.kr/publications/lilo.pdf#page=23
[lilo-art]: https://zenodo.org/records/14927742
[lilo-syntax]: https://github.com/snu-sf/fairness/blob/53462e030e402b02518ba97380f2f7f9db382126/src/tlogic/LogicSyntaxHOAS.v#L73-L206
[lilo-inv]: https://github.com/snu-sf/fairness/blob/53462e030e402b02518ba97380f2f7f9db382126/src/tlogic/TemporalLogic.v#L618-L715
[lilo-wp]: https://github.com/snu-sf/fairness/blob/53462e030e402b02518ba97380f2f7f9db382126/src/tlogic/TemporalLogic.v#L843-L865
[lilo-reg]: https://github.com/snu-sf/fairness/blob/53462e030e402b02518ba97380f2f7f9db382126/src/ra/IndexedInvariants.v#L12-L42
[lilo-triples]: https://github.com/snu-sf/fairness/blob/53462e030e402b02518ba97380f2f7f9db382126/src/tlogic/TemporalLogic.v#L1161-L1316
[lilo-offer]: https://github.com/snu-sf/fairness/blob/53462e030e402b02518ba97380f2f7f9db382126/src/example/elimstack/SpecHOCAP.v#L89-L126
[ussl]: https://fstar-lang.org/papers/ussl.pdf
[pulse]: https://doi.org/10.1145/3729311
[nola]: https://shiatsumat.github.io/papers/pldi2025-nola.pdf
[kovacs]: https://doi.org/10.4230/LIPIcs.CSL.2022.28
[kripke]: https://koronkevi.ch/files/tukw_preprint.pdf
[indirection]: https://doi.org/10.1145/1706299.1706322
[paco]: https://sf.snu.ac.kr/publications/ppcp.pdf
[lantana]: https://iris-project.org/pdfs/2027-popl-lantana.pdf
[lantana-art]: https://doi.org/10.5281/zenodo.23324854

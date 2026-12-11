# Consistent knowledge

*How a specification refers to itself without a step index: a parameter, a quantifier, and a closing argument*

A specification that mentions itself is an equation $X = V(X)$. If $V$ is monotone, the Knaster–Tarski theorem solves it. If $V(X)$ mentions only strata of $X$ that lie strictly below the one being defined, recursion on the stratum solves it. If $V$ is antitone, a well-chosen lower bound may select an exact solution (`docs/fixed-points-of-relational-tests.md`). The specifications of a higher-order concurrent separation logic are of none of these kinds. "This invariant holds a weakest precondition for code that opens this invariant" mentions the invariant on both sides of every update: its content is assumed when the invariant is opened and owed when it is closed. A step-indexed logic writes the equation with a later modality, solves it by contractiveness, and pays for every use with a step. This note is about what can be done when there is no step index.

The technique is the *global knowledge* of relation transition systems and parametric bisimulations (Hur, Dreyer, Neis, Vafeiadis; §3). The self-reference is replaced by a parameter $G$, the *knowledge*, so that nothing is circular for a fixed $G$. A specification is then proved for *every* $G$ that extends the thing being defined, and the greatest family of specifications that can be proved in this way is taken as the definition. It is not a solution of the equation. It satisfies the one inclusion that soundness uses, and it exists for every $V$.

Part 1 is order theory: consistent and robust knowledge, the theorem that makes the definition possible, how it specializes to the three classical ways of solving the equation, how it composes with a stratification, and the two arguments that turn a judgment relative to a knowledge into a plain judgment. Part 2 instantiates it in a separation logic without later, on top of the stratified model of `docs/ordinal-semantic-levels-for-higher-order-separation-logic.md` (note 1), and places the other devices of the prototype (interfaces, tokens, blocks, floors, anchored contracts) in the same picture. Part 3 is related work. Part 4 maps every statement to its Lean name; all of Part 1 and Part 2 is mechanized in the package `no-step-index/`.

## 1. Core mathematics

Throughout, $(L,\le)$ is a complete lattice, whose elements are called **knowledges**, and $V : L \to L$ is an arbitrary map: no law is assumed of it. Read $x \le y$ as "$y$ knows at least what $x$ knows" and $V(y)$ as "what is **valid** when the knowledge is $y$". In the application $L$ is a lattice of families of propositions indexed by *claims*, $y(c)$ is what the holder of the claim $c$ holds, and $V(y)(c)$ says that the claim $c$ is justified when the stored claims are read by $y$.

### 1.1 Consistency is not enough

A knowledge $x$ is **consistent** if

$$
x \le V(x) ,
$$

everything in $x$ is valid at $x$. Soundness arguments use only this inclusion (§1.5), so one does not need a solution of $x = V(x)$. When $V$ is monotone the consistent knowledges are closed under joins, their join is the greatest fixed point, and nothing else needs to be said. Without monotonicity all of this fails.

* $V$ need not have a fixed point: negation on $\{0,1\}$.
* Consistent knowledges need not have a consistent upper bound. On the subsets of $\{a,b\}$ let $V(y) = \{a \mid b\notin y\}\cup\{b\mid a\notin y\}$. Then $\{a\}$ and $\{b\}$ are consistent, and no knowledge that contains both is.

The second failure is the important one. A consistent knowledge is justified *as a whole*: adding to it may invalidate what was there. Two libraries, each with a consistent knowledge of its own stored code, need not have a consistent knowledge together, and a proof that has established some claims cannot go on to establish more.

### 1.2 Robust knowledge

Fix a set $A \subseteq L$ of **admissible** knowledges (it may be all of $L$). A knowledge $x$ is **robust** if it is valid at every admissible knowledge above it:

$$
\forall y \in A.\quad x \le y \;\Longrightarrow\; x \le V(y) .
$$

The justification of a robust knowledge does not depend on what else is known. The **robust form** of $V$ is

$$
\hat V(x) \;=\; \bigwedge\ \{\, V(y) \mid y \in A,\ x \le y \,\} ,
$$

and $x$ is robust exactly when $x \le \hat V(x)$. A **global knowledge** is an admissible knowledge above what is known (the $K$ of the theorem).

**Theorem 1 (robust Tarski).** For every map $V$ and every set $A$:

1. *Modularity.* Every join of robust knowledges is robust.
2. *Existence.* There is a greatest robust knowledge $K$, **what is known**. It is the join of the robust knowledges and the greatest fixed point of $\hat V$, which is monotone.
3. *Elimination.* $K \le V(y)$ for every global knowledge $y$.
4. *Introduction.* If $z \le V(y)$ for every global knowledge $y$, then $z \le K$. Hence $K = \bigwedge \{V(y) \mid y \text{ global}\}$: what is known is what is valid at every knowledge that knows it.
5. *Coinduction.* If $x \le V(y)$ for every global knowledge $y$ above $x$, then $x \le K$.
6. *Consistency.* If $K$ is admissible, it is the least global knowledge and $K \le V(K)$.

*Proof.* (1) Let the $x_i$ be robust and $y \in A$ above their join. Then $y$ is above each $x_i$, so $x_i \le V(y)$ for each $i$, so the join is below $V(y)$. No law of $V$ was used. (2) $\hat V$ is monotone because $x$ occurs in it only as a lower bound: a larger $x$ leaves fewer $y$ to take the meet over. Its post-fixed points are the robust knowledges, so its greatest fixed point is their join. (3) $K$ is robust. (4) $z \le \hat V(K) = K$. (5) $x \vee K \le \hat V(x \vee K)$ by the hypothesis and (3), so $x \vee K \le K$. (6) is (3) at $y = K$. $\qquad\blacksquare$

Three remarks on the definition.

*A parameter in place of the unknown.* In $\hat V$ the knowledge that is being defined occurs only as a lower bound of the knowledge that $V$ mentions. However $V$ uses its argument, positively, negatively, or both at once, the unknown itself occurs positively. This is the content of the slogan that a parameter turns negative occurrences into positive ones. It is not the recipe "replace the negative occurrences by a parameter $G$, solve the now monotone equation in $X$, then find $G = X_G$": the last step asks for a fixed point of an antitone map, and there is none in general. *All* occurrences are replaced, nothing is solved for a fixed $G$, and the unknown returns only as the bound $X \le G$. §1.3 shows that replacing all occurrences is also strictly better.

*Necessity.* Order the knowledges by extension and read them as the worlds of a Kripke frame. Then $\hat V(x)$ is "$V$ necessarily": valid at every admissible world that extends $x$. With every knowledge admissible, $\hat V$ is the greatest monotone map below $V$ (the monotone envelope of `docs/positive-recursion-and-wp-inside-invariants.md`, §5): $V \mapsto \hat V$ is the coreflection of all maps onto the monotone ones, and $K$ is the greatest fixed point of the coreflection.

*Parametricity.* By (3) and (4), a claim is known exactly when it can be justified against a global knowledge about which nothing is assumed except that it is global. A proof of a claim treats the stored claims abstractly: it may use them only in the ways that every global knowledge supports. What those ways are is decided by $V$ and by $A$.

The notion of a robust post-fixed point and the observation that it has a Tarski theorem without monotonicity are from the concluding section of the paper on relation transition systems, which leaves the connection for future work; Theorem 1 with its admissible class, the characterization (4), and what follows are worked out here.

**Proposition 2 (admissibility).** Let $S \subseteq L$ be closed under arbitrary meets and suppose $V(y) \in S$ for every $y \in A$. Then $K \in S$. In particular, if $A$ is closed under meets and $V$ maps $A$ into $A$, then $K$ is admissible, hence consistent.

*Proof.* $K = \hat V(K)$ is a meet of values of $V$ at admissible knowledges. $\qquad\blacksquare$

The class $A$ is the interface between the two sides of the definition. A proof of a claim knows of the knowledge it is proved against only that it is global, so the more $A$ says the more can be proved; and $A$ must hold of $K$ for the claims of $K$ to be used at $K$. $K$ grows when $A$ shrinks and when $V$ grows pointwise.

### 1.3 The three regimes of self-reference

**Proposition 3.** Let every knowledge be admissible.

1. *Positive.* If $V$ is monotone, robust is the same as consistent, and $K$ is the greatest fixed point of $V$. For any $V$ and $A$, if $K$ is admissible and $V(K) \le V(y)$ for every global $y$ (monotonicity on the global knowledges), then $K = V(K)$.
2. *Negative.* If $V$ is antitone, $\hat V$ is constant and $K = V(\top)$: what is valid at every knowledge.
3. *Mixed.* Let $V(x) = W(x,x)$ with $W$ monotone in its first argument and antitone in its second. Then the greatest fixed point of the *polarized approximation* $x \mapsto W(x,\top)$ is below $K$, and it can be strictly below.

*Proof.* (1) For monotone $V$, $\hat V = V$. For the second statement, $K \le V(K)$ by consistency and $V(K) \le K$ by introduction. (2) The meet of an antitone map over an up-set is its value at $\top$. (3) Let $g$ be that fixed point and $y \ge g$. Then $g = W(g,\top) \le W(y,\top) \le W(y,y)$, so $g$ is robust. For strictness take the subsets of $\{a,b\}$ and let $W(x,y)$ contain $a$ when $b \in y$ implies $b \in x$, and never contain $b$. Then $V(x) = \{a\}$ for every $x$, so $K = \{a\}$, while $W(x,\top)$ contains $a$ only if $b\in x$, and its greatest fixed point is empty. $\qquad\blacksquare$

So Knaster–Tarski is the case of positive self-reference, and nothing is lost there. For purely negative self-reference the construction is of no use; the tool there is the anchored fixed point of note 3, which selects an exact solution $d = V(d) = V(t)$ above a set $t$ of tests. For mixed self-reference (3) says that the two obvious alternatives are worse. The polarized approximation is what one gets by replacing only the negative occurrence, since $\bigwedge_{y \ge x} W(x,y) = W(x,\top)$; it assumes that the negative occurrence knows everything, where the robust form lets the positive occurrence know the same things. In general $K$ is not a fixed point of $V$: a claim that is valid at $K$ and not at the knowledges above it is not known.

### 1.4 Strata

Suppose the knowledge has two components, $L = L_1 \times L_2$, and validity is *triangular*: $V(y_1,y_2) = (V_1(y_1),\ V_2(y_1,y_2))$, the first component does not mention the second. There are two ways to proceed. The *flat* one takes what is known for $V$ on the product. The *stratified* one closes the first component first and takes the second at it:

$$
K_1 = \text{what is known for } V_1, \qquad K_2 = \text{what is known for } V_2(K_1,\,\cdot\,) .
$$

**Theorem 4 (strata).** Let admissibility on the product be componentwise, with $K_1$ and $K_2$ admissible and $\top$ admissible in $L_2$. Then $(K_1,K_2)$ is consistent for $V$; the first component of the flat knowledge is $K_1$; and its second component is below $K_2$, strictly in general.

*Proof.* Consistency is that of each component. A flat robust pair $(x_1,x_2)$ gives a robust $x_1$ for $V_1$ (extend by $\top$), and $(K_1,\bot)$ is robust for $V$; so the first components agree. For the second, if $(x_1,x_2)$ is flat-robust and $y_2 \ge x_2$ is admissible, then $(K_1,y_2) \ge (x_1,x_2)$, so $x_2 \le V_2(K_1,y_2)$: $x_2$ is robust for $V_2(K_1,\cdot)$. For strictness take $L_1 = L_2 = \{0,1\}$, $V_1 = 0$ and $V_2(y_1,y_2) = \neg y_1$. Stratified, $K_1 = 0$ and $K_2 = 1$. Flat, the second component must be below $V_2(1,y_2) = 0$. $\qquad\blacksquare$

The flat construction quantifies over the knowledges above *all* components; the stratified one quantifies only over the component being defined and uses the lower one as it is. A lower stratum is known exactly, not robustly. Along a well-founded order $(I,<)$ with a lattice $L_r$ for each rank $r$, an admissibility and a validity

$$
V_r :\ \Bigl(\prod_{s<r} L_s\Bigr) \times L_r \to L_r ,
$$

the **stratified knowledge** is defined by recursion on the rank, $K_r$ being what is known for $V_r\bigl((K_s)_{s<r},\,\cdot\,\bigr)$. It is consistent at every rank at which it is admissible. Its special cases are the three classical constructions:

| $V_r$ in its own rank | $K_r$ | |
|---|---|---|
| does not mention it | $V_r\bigl((K_s)_{s<r}\bigr)$, the unique solution of the recursion on the rank | stratification |
| monotone | the greatest fixed point of $V_r\bigl((K_s)_{s<r},\,\cdot\,\bigr)$, exact | positive recursion |
| arbitrary | the greatest robust knowledge, consistent | robust knowledge |

A rank mentions the ranks below it in any way and exactly, and itself in any way and robustly. This is the sense in which the technique composes with a stratified model: the stratification is not replaced, it is what keeps the quantifier of §1.2 confined to one stratum.

### 1.5 Closing

A knowledge is used through a judgment. Let $P$ be a second complete lattice, of *families of configurations*, and let a plain judgment be a greatest fixed point $\nu F_0$ of a monotone step $F_0 : P \to P$. A judgment *relative to* a knowledge $x$ has, besides the plain steps, the moves that $x$ **licenses**: for the knowledge of §2 the move "run the code of a claim that you hold". It is the greatest fixed point of a larger monotone step $F_x \ge F_{0}$ (in general both depend on $x$, since the knowledge also fixes what the stored propositions mean). Validity is defined through the relative judgment: $V(x) = \mathrm{val}_x(\nu F_x)$, where $\mathrm{val}_x(w)$ is the knowledge of the claims whose code takes a *plain step* into the family $w$.

**Theorem 5 (coinductive closing).** Suppose the *licence law* holds at $x$: if every claim of $x$ takes a plain step into $\nu F_x$, then every step of $F_x$ from $\nu F_x$ is a plain step, $F_x(\nu F_x) \le F_{0}(\nu F_x)$. Then for a consistent $x$ the relative judgment is the plain one, $\nu F_x = \nu F_{0}$, and every claim of $x$ takes a plain step into the plain judgment.

*Proof.* $\nu F_x = F_x(\nu F_x) \le F_0(\nu F_x)$ by consistency and the licence law, so $\nu F_x \le \nu F_0$ by coinduction. $\qquad\blacksquare$

The theorem is one line; its content is in the two hypotheses. The licence law is a property of the program logic (a licensed move under an evaluation context is replaced by the plain step of the claim, followed by the context; §2.2). The plain step in $\mathrm{val}$ is the **guard**. Without it validity would be $x \mapsto$ "the claims whose code is in $\nu F_x$", and every knowledge would be consistent, since a claim that one holds is run by its own licence. The guard is what makes the circular justification "a stored claim is fine because running it leads to code that is fine relative to the stored claims" sound, and it is sound because the judgment is a *greatest* fixed point.

For a judgment that is a least fixed point (total correctness) there is no such closing, and there must not be: a program that stores in a cell a function that calls the content of the cell, and then calls it, has a consistent knowledge and does not terminate (Landin's knot). The licence is then replaced by a hypothesis and the guard by a **measure**. Let $\prec$ be a well-founded order on the claims and $T_y(c)$ the plain judgment of the claim $c$ in the world of $y$. The *measured validity* is

$$
V(y)(c) \;=\; \Bigl(\,\forall c' \prec c.\ y(c') \le T_y(c')\,\Bigr) \Rightarrow T_y(c) ,
$$

the claim holds its judgment under the hypothesis that the claims below it entail theirs.

**Theorem 6 (inductive closing).** If $\prec$ is well founded and $y$ is consistent for the measured validity, then $y(c) \le T_y(c)$ for every claim $c$. No law of $T$ is used.

*Proof.* Induction on $\prec$. $\qquad\blacksquare$

The two theorems are the two halves of one statement: **the guard is the coinductive closing, and a measure is the inductive closing**. The order constrains which stored code the code of a claim *runs*. It does not constrain what the claim mentions, opens or stores: that is still governed by the knowledge.

### 1.6 Static and dynamic knowledge

The knowledge of this note is *static*: an element of a lattice fixed before any proof, like the interface of a library or the signature of a development. A knowledge can also grow during execution and be recorded in ghost state. The pattern is the same, with allocation in place of the quantifier:

| | knowledge | consistency | extension | closing |
|---|---|---|---|---|
| static | $x \in L$ | $x \le V(x)$ | modularity, Theorem 1(1) | Theorems 5 and 6 |
| dynamic | the persistent tokens handed out so far | an invariant: each token's promise is kept | allocation of a new token | from the empty set of tokens |

Invariants are the first example: `inv N P` is a piece of knowledge, world satisfaction is the consistency of the registry, allocation extends it, and adequacy closes it from the empty registry. The two kinds combine: a token may name a claim of a static knowledge.

## 2. In a separation logic without later

The setting is the prototype of `no-step-index/` (its `README.md`): a separation logic whose later modality is trivial, with invariants over a *stratified* world. World satisfaction, masked updates $\mathsf{fupd}_{S,d}$ and the weakest precondition $\mathsf{pwp}_{S,d}\,J\ldots$ are parameterized by a domain $S$ of invariant names, a **decoder** $d$ from the labels of invariants to propositions, and an *interface* $J$ of operations that are linked later.

### 2.1 Where the self-reference is not monotone

An invariant that stores code stores a proposition about the weakest precondition of that code. If the code opens invariants of the same rank, that weakest precondition is over a decoder that interprets, among others, the very label being defined. The weakest precondition is neither monotone nor antitone in its decoder: opening an invariant gives its decoded body and closing it asks for the body back. So the equation "the body is the weakest precondition at the decoder that this body defines" is of mixed variance. In this logic there is no solution to hope for in general: a proposition equivalent to the persistent statement that it implies falsity does not exist (`no_negative_fixpoint`).

### 2.2 Claims

*The world of a knowledge.* Fix a type $C$ of **claims**. The claim $c$ is about an expression $e_c$, a mask $E_c$ and a postcondition. A knowledge is a family $G : C \to \mathit{Prop}$; $G(c)$ is what a holder of $c$ holds. The decoder is a function $d_G$ of the knowledge: the body of an invariant mentions $G(c)$ where it would mention the weakest precondition of $e_c$. For a fixed $G$ nothing is circular.

*The licence.* "Run a claim" is a call specification: from $G(c)$, the expression $e_c$ returns values that satisfy the postcondition of $c$. The judgment relative to $G$ is $\mathsf{pwp}_{S,d_G}$ against this licence, joined with the ambient interface $J$.

*Validity.* The claim $c$ is valid at $G$ when $e_c$ takes a step of the program into the judgment relative to $G$:

$$
V(G)(c) \;=\; \mathsf{fupd}_{S,d_G}\ \mathsf{wpPre}_{S,d_G}\bigl(\mathsf{pwp}_{S,d_G}\,(\mathrm{run}_G \cup J)\bigr)(E_c, e_c, \Phi_{G,c}) .
$$

$G$ occurs in the decoder (mixed variance), in the licence and in the postcondition, and Theorem 1 does not care. What is known, $K$, has two rules, converse to each other:

$$
K(c) \;\dashv\vdash\; \forall G.\ \ulcorner G \text{ global} \urcorner \rightarrow V(G)(c) .
$$

A claim is *established* by a proof against an arbitrary global knowledge. In that proof a claim found in an invariant can be run (the licence) and can be deposited in an invariant again, and nothing else is known of it; a claim established earlier is available because $K \le G$; and a family of claims is established together by coinduction on the knowledge, each proof using the others as claims of $G$ (a function that stores itself in the cell that holds it).

*Closing.* Consistency is an implementation: a consistent knowledge implements its own licence, with no handle and no new name, in the sense of the algebra of implementations of the prototype. The licence law of Theorem 5 is the bind rule with a guarded continuation, and the closing is linking. So, when $K$ is admissible,

$$
K(c) \;\vdash\; \mathsf{pwp}_{S,d_K}\,J\ (E_c, e_c, \Phi_{K,c}) ,
$$

a claim that is known is a weakest precondition against the ambient interface alone, over the decoder at $K$. Outside the proofs of claims no licence is ever seen: a known claim is run at any coinduction hypotheses and against any interface that contains $J$. With $J = \emptyset$ the judgment is closed and adequacy applies.

*Total correctness.* The claims carry a well-founded order and validity is the measured validity of §1.5 for the total weakest precondition. No interface is involved. A claim of the knowledge is a total weakest precondition by Theorem 6.

### 2.3 With the stratified model

In the model of note 1 a proposition *fits at* a rank $b$ when it observes only the world below $b$, and what fits at $\mathrm{succ}\ r$ can be the body of a label of rank $r$. The knowledges that fit at $b$ are closed under meets. By Proposition 2, for any validity that fits at $b$ at the knowledges that fit at $b$, what is known among them fits at $b$. The validity of §2.2 over the cut at $b$ (the names of rank below $b$) is of this kind. So:

* what is known at the level $\mathrm{succ}\ r$ is stored in invariants of rank $r$, and its weakest preconditions open the invariants of rank $r$: a claim is stored at the rank that it opens, which neither native storage nor a floor can do;
* levels are strata in the sense of §1.4: the knowledge of a level is closed before a higher level uses it, and the higher level uses it as a specification (the weakest precondition above), with no quantification and no licence.

*What the ranks are for.* In the tower the rank of a stored judgment did two jobs. One is native storage: the type of propositions of a rank stores arbitrary lower propositions uncoded, which gives saved propositions, exact unfolding and libraries that are generic in a proposition of their client. The other is ordering a stored judgment below the invariants it opens. The knowledge replaces the second job, for claims, and does not touch the first. Soundness of claims needs no rank at all: with every knowledge admissible and a decoder that holds $G(c)$ with no condition, a program that stores Landin's knot in a cell is safe from the empty heap (`StoredTaskFlat.main_safe`). Fitting is what lets claims *coexist* with native storage and floors over one decoder.

### 2.4 The devices of the prototype, in one table

Every device by which a resource of the prototype refers to code or to itself is a choice of knowledge, a validity, a way to obtain a consistent knowledge, and a closing.

| device | the knowledge | validity | variance | how a consistent knowledge is obtained | closing |
|---|---|---|---|---|---|
| coinduction hypotheses of the judgment (`gwp … r g`) | configurations assumed to be in the judgment | one step of the program | monotone | parameterized greatest fixed point; accumulation | the step: a hypothesis is released by a step |
| interface (`Iface`, `CallSpec`) | operations implemented elsewhere | each operation takes a step into the client's judgment (`CallSpec.Impl`) | monotone | any implementation; unions of implementations | linking (`pwp_link`) |
| tokens (`tok`, `fnTok`) | a ghost table of code, growing at run time | the table's invariant holds the judgment of each entry, against the table's interface | monotone | registration | linking of the table |
| invariants | the registry of names and labels, growing at run time | world satisfaction | (dynamic) | allocation | adequacy, from the empty registry |
| recursive blocks of labels (`SubBlock`) | the interpretation of the labels of one rank | the block's operator | monotone | least or greatest fixed point, exact | none needed: adequacy holds at every decoder |
| native storage, floor | none: the rank | | only lower ranks | recursion on the rank, exact | none |
| contracts (note 3) | a set of contracts, which are also the tests | passing every test | antitone | anchored fixed point, exact | none |
| **claims** | a family $C \to \mathit{Prop}$ | a step into the judgment over the decoder at the knowledge, against its licence | mixed | greatest robust knowledge, inclusion only | linking (the guard), or a measure |

The first four rows are the positive regime of Proposition 3 and its dynamic form (§1.6); the fifth is the positive regime inside the logic; the sixth and seventh are the two exact constructions that the robust one does not subsume; the last is the general case. They share the closing: the interface of a library, the interface of a table of tokens and the licence of a knowledge are removed by the same linking theorem, and each of them is a statement of the form "every extra move is implemented by a step into the client's judgment". What the knowledge of claims adds to an interface is that the *world* depends on it too, which is why its consistency cannot be had from Knaster–Tarski.

### 2.5 What is given up

* Only the inclusion $K \le V(K)$ holds. A claim that is valid at $K$ and not robustly is not known.
* The claims are indices of a first-order type fixed with the decoder, as the labels are. This is a closed world of specifications, one shape per constructor of $C$; a table of propositions cannot contain every proposition.
* A proof of a claim is parametric in the knowledge, so every lemma it uses about the invariants that hold claims is stated at an arbitrary global knowledge. Lemmas about code that does not touch such invariants are not affected.
* The licence is for running code. A claim about a view shift has an elimination at $K$, but there is no closing for updates (they have no step to guard them), so a parametric proof cannot *apply* a stored view shift; the known paradoxes of invariants that are opened without a later are of this kind.
* For total correctness the stored code that a claim runs must decrease a measure. What it opens and stores is not constrained.

## 3. Related work

**Relation transition systems** (Hur, Dreyer, Neis, Vafeiadis, "The marriage of bisimulations and Kripke logical relations", POPL 2012) introduce the global knowledge $G$ to make a bisimulation-style proof of the equivalence of higher-order stateful programs compositional. A local knowledge $L$ is a function of $G$; it is *consistent* when, for every $G$ that contains $L(G)$, functions related by $L(G)$ beta-reduce to expressions related relative to $G$, where a call of $G$-related functions is an allowed move. Their Lemma 1 (the union of consistent local knowledges is consistent) is Theorem 1(1), their external call is the licence, their beta-reduction is the guard, and their adequacy is Theorem 5 at the least global knowledge. Their heap relations depend on $G$ as our decoder does. **Parametric bisimulations** (Hur, Neis, Dreyer, Vafeiadis, "A logical step forward in parametric bisimulations", 2014) characterize consistency as a post-fixed point of an operator on local knowledges, which is the robust form. The concluding section of the POPL paper names the robust post-fixed point and its Tarski theorem and relates it to Mendler-style recursion. What is different here: the knowledge is a family of propositions of a separation logic and is itself stored in invariants; ownership takes the place of the transition systems of the heap; the stratified model supplies the admissible class, and Theorem 4 says how the two stratifications interact; and total correctness has its own closing.

**Parameterized coinduction** (Hur, Neis, Dreyer, Vafeiadis, "The power of parameterization in coinductive proof", POPL 2013) parameterizes a greatest fixed point over the accumulated knowledge of the proof so far. It is the positive case: the parameter occurs monotonically, so nothing is quantified and the result is exact. The judgment of the prototype is defined by its generalized form, and the coinduction hypotheses and interfaces of §2.4 are its knowledge. The robust form extends the same idea to parameters of mixed variance, at the price of exactness.

**Nola** (Matsushita, Tsukada, "Nola: later-free ghost state for verifying termination in Iris", PLDI 2025) stores syntactic formulas and interprets them by a semantics that is parameterized over a candidate for the derivability of judgments; derivability is then the meet of the candidates closed under the semantics, and proofs quantify over such candidates. This is close in spirit to §1.2. Nola stratifies syntax where a later-free construct would be circular; the prototype stratifies the model and uses the knowledge within a stratum. We have not worked out a formal comparison.

**Approximation fixpoint theory** (Denecker, Marek, Truszczyński) studies non-monotone operators through approximations on intervals $[x,y]$; the *ultimate approximation* of $V$ maps $[x,y]$ to the meet and the join of $V$ over the interval. The robust form is its lower half at the intervals $[x,\top]$. The stratified/flat distinction of §1.4 is the familiar one between stratified negation and semantics that treat all of a program at once.

## 4. Lean

All statements are proved in `no-step-index/` with no `sorry` and no axiom beyond `propext`, `Classical.choice` and `Quot.sound`.

| this note | Lean | file |
|---|---|---|
| consistent, robust, robust form | `Lattice.Consistent`, `Lattice.Robust`, `Lattice.robust`, `Lattice.robust_monotone`, `Lattice.robust_iff` | `Fixpoint/Knowledge.lean` |
| §1.1, no consistent upper bound | `Lattice.exists_consistent_no_upper_bound` | |
| Theorem 1 (1) | `Lattice.Robust.sSup`, `Lattice.Robust.sup` | |
| Theorem 1 (2) | `Lattice.known`, `Lattice.robust_known`, `Lattice.Robust.le_known`, `Lattice.known_eq_sSup`, `Lattice.known_unfold` | |
| global knowledge; Theorem 1 (3), (4) | `Lattice.Global`, `Lattice.Global.known_le_apply`, `Lattice.le_known`, `Lattice.known_eq_sInf` | |
| Theorem 1 (5), (6) | `Lattice.known_coind`, `Lattice.Global.self`, `Lattice.known_consistent` | |
| the monotone envelope | `Lattice.robust_true`, `Lattice.le_env_of_monotone` | `Fixpoint/Knowledge.lean`, `Fixpoint/Lattice.lean` |
| Proposition 2; monotonicity in $A$ and $V$ | `Lattice.known_mem`, `Lattice.known_mono` | `Fixpoint/Knowledge.lean` |
| Proposition 3 (1) | `Lattice.robust_iff_consistent`, `Lattice.known_eq_gfp`, `Lattice.known_eq_apply` | |
| Proposition 3 (2) | `Lattice.known_of_antitone` | |
| Proposition 3 (3) | `Lattice.gfp_le_known_of_mixed`, `Lattice.exists_gfp_ne_known_of_mixed` | |
| $K$ need not be a fixed point | `Lattice.exists_gfp_env_ne` | `Fixpoint/Lattice.lean` |
| Theorem 4 | `Lattice.tri_consistent`, `Lattice.known_tri_fst`, `Lattice.known_tri_snd_le`, `Lattice.exists_known_tri_snd_ne` | `Fixpoint/Knowledge.lean` |
| the stratified knowledge and its table | `Lattice.knownStrat`, `Lattice.knownStrat_eq`, `Lattice.knownStrat_consistent`, `Lattice.knownStrat_eq_of_const`, `Lattice.eq_knownStrat_of_const`, `Lattice.known_eq_gfp` | |
| Theorem 5 | `Lattice.gfp_le_gfp_of_apply_le`, `Lattice.Consistent.sound` | |
| measured validity, Theorem 6 | `Lattice.measured`, `Lattice.le_of_le_measured` | |
| §2.1 | `no_negative_fixpoint` | `Examples/Basics/NegativeFixpoint.lean` |
| §2.2, in the logic | `known`, `Global.known_elim`, `known_intro`, `known_coind`, `known_coind_map`, `known_iff`, `known_elim` | `Fixpoint/BIKnowledge.lean` |
| claims, licence, validity | `Claims`, `Claims.runSpec`, `Claims.iface`, `Claims.valid`, `Claims.gwp_run` | `Program/Claims.lean` |
| why the guard | `Claims.pwp_of_claim` | |
| consistency is an implementation; closing | `Claims.Consistent.impl`, `Claims.Consistent.pwp_close`, `Claims.Consistent.pwp`, `Claims.Consistent.gwp_run` | |
| a known claim is a weakest precondition | `Claims.known_pwp`, `Claims.known_gwp_run` | |
| total correctness | `Claims.tvalid`, `Claims.TConsistent.twp`, `Claims.tknown_twp` | `Program/Total/Claims.lean` |
| §2.3 | `FitsAll.sInf`, `fits_known`, `Claims.AtLevel.fits_knownAt`, `Claims.AtLevel.knownAt_pwp`, `Claims.AtLevel.tknownAt_twp` | `Tower/Claims.lean` |
| a claim stored at the rank that it opens; Landin's knot | `StoredTask.knot_isTask`, `StoredTask.main_safe` | `Examples/Claims/StoredTask.lean` |
| no rank needed for soundness | `StoredTaskFlat.main_safe` | `Examples/Claims/StoredTaskFlat.lean` |
| termination with a measure | `StoredTaskTotal.mainT_total` | `Examples/Claims/StoredTaskTotal.lean` |
| linking, the common closing | `pwp_link`, `CallSpec.pwp_link_residual_names` | `Program/Link.lean`, `Program/Implements.lean` |

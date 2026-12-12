# Consistent knowledge

*How a specification refers to itself without a step index: a parameter, a quantifier, and a closing argument*

A specification that mentions itself is an equation $X = V(X)$. If $V$ is monotone, the Knaster–Tarski theorem solves it. If $V(X)$ mentions only strata of $X$ that lie strictly below the one being defined, recursion on the stratum solves it. If $V$ is antitone, a well-chosen lower bound may select an exact solution (`docs/fixed-points-of-relational-tests.md`). The specifications of a higher-order concurrent separation logic are of none of these kinds. "This invariant holds a weakest precondition for code that opens this invariant" mentions the invariant on both sides of every update: its content is assumed when the invariant is opened and owed when it is closed. A step-indexed logic writes the equation with a later modality, solves it by contractiveness, and pays for every use with a step. This note is about what can be done when there is no step index.

The technique is the *global knowledge* of relation transition systems and parametric bisimulations (Hur, Dreyer, Neis, Vafeiadis; §3). The self-reference is replaced by a parameter $G$, the *knowledge*, so that nothing is circular for a fixed $G$. A specification is then proved for *every* admissible $G$ that extends the thing being defined, and the greatest family of specifications that can be proved in this way is taken as the definition. It is not a solution of the equation. It satisfies the one inclusion that soundness uses, and it exists for every $V$. The *magic derivability* of Nola (Matsushita, Tsukada; §3) turns out to be the same construction for the smallest useful class of admissible knowledges, and that class is the best choice (Theorem 3).

Part 1 is order theory: consistent and robust knowledge, the theorem that makes the definition possible, the canonical class of admissible knowledges, how the construction specializes to the three classical ways of solving the equation, how it composes with a stratification, and the two arguments that turn a judgment relative to a knowledge into a plain judgment. Part 2 instantiates it in a separation logic without later, on top of the stratified model of `docs/ordinal-semantic-levels-for-higher-order-separation-logic.md` (note 1), and places the other devices of the prototype (interfaces, tokens, blocks, floors, anchored contracts) in the same picture. Part 3 is related work. Part 4 maps every statement to its Lean name; all of Part 1 and Part 2 is mechanized in the package `no-step-index/`.

## 1. Core mathematics

Throughout, $(L,\le)$ is a complete lattice, whose elements are called **knowledges**, and $V : L \to L$ is an arbitrary map: no law is assumed of it. Read $x \le y$ as "$y$ knows at least what $x$ knows" and $V(y)$ as "what is **valid** when the knowledge is $y$". In the application $L$ is a lattice of families of propositions indexed by *claims*, $y(c)$ is what the holder of the claim $c$ holds, and $V(y)(c)$ says that the claim $c$ is justified when the stored claims are read by $y$.

### 1.1 Consistency is not enough

A knowledge $x$ is **consistent** if

$$
x \le V(x) ,
$$

everything in $x$ is valid at $x$. Soundness arguments use only this inclusion (§1.6), so one does not need a solution of $x = V(x)$. When $V$ is monotone the consistent knowledges are closed under joins, their join is the greatest fixed point, and nothing else needs to be said. Without monotonicity all of this fails.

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

*A parameter in place of the unknown.* In $\hat V$ the knowledge that is being defined occurs only as a lower bound of the knowledge that $V$ mentions. However $V$ uses its argument, positively, negatively, or both at once, the unknown itself occurs positively. This is the content of the slogan that a parameter turns negative occurrences into positive ones. It is not the recipe "replace the negative occurrences by a parameter $G$, solve the now monotone equation in $X$, then find $G = X_G$": the last step asks for a fixed point of an antitone map, and there is none in general. *All* occurrences are replaced, nothing is solved for a fixed $G$, and the unknown returns only as the bound $X \le G$. §1.4 shows that replacing all occurrences is also strictly better.

*Necessity.* Order the knowledges by extension and read them as the worlds of a Kripke frame. Then $\hat V(x)$ is "$V$ necessarily": valid at every admissible world that extends $x$. With every knowledge admissible, $\hat V$ is the greatest monotone map below $V$ (the monotone envelope of `docs/positive-recursion-and-wp-inside-invariants.md`, §5): $V \mapsto \hat V$ is the coreflection of all maps onto the monotone ones, and $K$ is the greatest fixed point of the coreflection.

*Parametricity.* By (3) and (4), a claim is known exactly when it can be justified against a global knowledge about which nothing is assumed except that it is global. A proof of a claim treats the stored claims abstractly: it may use them only in the ways that every global knowledge supports. What those ways are is decided by $V$ and by $A$.

The notion of a robust post-fixed point and the observation that it has a Tarski theorem without monotonicity are from the concluding section of the paper on relation transition systems, which leaves the connection for future work; the technical report on parametric bisimulations expresses consistency as a post-fixed point of a monotone function and takes its greatest fixed point (§3). The statement over a lattice with a class of admissible knowledges, the characterization (4), and what follows are worked out here.

**Proposition 2 (admissibility).** Let $S \subseteq L$ be closed under arbitrary meets and suppose $V(y) \in S$ for every $y \in A$. Then $K \in S$. In particular, if $A$ is closed under meets and $V$ maps $A$ into $A$, then $K$ is admissible, hence consistent.

*Proof.* $K = \hat V(K)$ is a meet of values of $V$ at admissible knowledges. $\qquad\blacksquare$

The class $A$ is the interface between the two sides of the definition. A proof of a claim knows of the knowledge it is proved against only that it is global, so the more $A$ says the more can be proved; and $A$ must hold of $K$ for the claims of $K$ to be used at $K$. $K$ grows when $A$ shrinks. Proposition 2 says how small $A$ can be made, and there is a least choice.

### 1.3 The canonical class

Let $D$ be the least subset of $L$ that is closed under $V$ and under arbitrary meets: the knowledges **generated** by $V$. It contains $\top$ (the empty meet), $V(\top)$, $V(V(\top))$, their meets, and so on through the ordinals.

**Theorem 3 (the generated class).** Take $A = D$, and let $K_D$ be what is known.

1. Every generated knowledge is global: the global knowledges are exactly the generated ones.
2. $K_D = \bigwedge D$, the least generated knowledge. It is consistent, with no hypothesis.
3. *Induction.* A property of knowledges that is preserved by arbitrary meets and by $V$ holds of every global knowledge.
4. *Optimality.* For every class $A$ that is closed under meets and under $V$, what is known for $A$ is below $K_D$. In particular what is known when every knowledge is admissible is below $K_D$.
5. If $V$ is monotone, $K_D$ is the greatest fixed point of $V$.

*Proof.* (1) By induction on the generation of $y \in D$, $K_D \le y$: if $K_D \le y$ with $y \in D$ then $K_D \le V(y)$ because $K_D$ is robust, and $K_D$ is below a meet of knowledges that it is below. (2) $K_D \in D$ by Proposition 2, so with (1) it is the least element of $D$; consistency is Theorem 1(6). (3) is the induction principle of $D$. (4) Such a class contains $D$, and $K$ grows when the class shrinks. (5) $K_D \le \nu V$ by consistency. Conversely $\nu V \le y$ for every $y \in D$ by induction: $\nu V = V(\nu V) \le V(y)$ when $\nu V \le y$. $\qquad\blacksquare$

So there are two extreme choices. With every knowledge admissible, a proof of a claim knows nothing of the knowledge it is proved against except that it contains what is known; this is the choice of relation transition systems. With the generated class, a proof also knows everything that $V$ and meets preserve, the knowledge is the greatest that Proposition 2 can justify, and no side condition remains: this is the derivability of Nola, whose model is literally $D$ and $\bigwedge D$ (§3). Theorem 3(4) says that the second choice loses nothing against any class in between. **The rest of this note uses the generated class**; the properties that a model wants of a knowledge (in Part 2: that it fits at a rank) are obtained by the induction (3), and are no longer part of the definition.

### 1.4 The three regimes of self-reference

**Proposition 4.** Let every knowledge be admissible, or let the admissible class be the generated one.

1. *Positive.* If $V$ is monotone, $K$ is the greatest fixed point of $V$ (and with every knowledge admissible, robust is the same as consistent). For any $V$ and $A$, if $K$ is admissible and $V(K) \le V(y)$ for every global $y$ (monotonicity on the global knowledges), then $K = V(K)$.
2. *Negative.* If $V$ is antitone, $K = V(\top)$: what is valid at every knowledge.
3. *Mixed.* Let $V(x) = W(x,x)$ with $W$ monotone in its first argument and antitone in its second. Then the greatest fixed point of the *polarized approximation* $x \mapsto W(x,\top)$ is below $K$, and it can be strictly below.

*Proof.* With every knowledge admissible: (1) for monotone $V$, $\hat V = V$; for the second statement, $K \le V(K)$ by consistency and $V(K) \le K$ by introduction. (2) The meet of an antitone map over an up-set is its value at $\top$. (3) Let $g$ be that fixed point and $y \ge g$. Then $g = W(g,\top) \le W(y,\top) \le W(y,y)$, so $g$ is robust. For strictness take the subsets of $\{a,b\}$ and let $W(x,y)$ contain $a$ when $b \in y$ implies $b \in x$, and never contain $b$. Then $V(x) = \{a\}$ for every $x$, so $K = \{a\}$, while $W(x,\top)$ contains $a$ only if $b\in x$, and its greatest fixed point is empty. For the generated class: (1) is Theorem 3(5); in (2), $K_D \le V(\top)$ since $V(\top)$ is generated, and $V(\top)$ is below $K_D$ by Theorem 3(4); (3) follows from Theorem 3(4). $\qquad\blacksquare$

So Knaster–Tarski is the case of positive self-reference, and nothing is lost there. For purely negative self-reference the construction is of no use; the tool there is the anchored fixed point of note 3, which selects an exact solution $d = V(d) = V(t)$ above a set $t$ of tests. For mixed self-reference (3) says that the obvious alternative is worse. The polarized approximation is what one gets by replacing only the negative occurrence, since $\bigwedge_{y \ge x} W(x,y) = W(x,\top)$; it assumes that the negative occurrence knows everything, where the robust form lets the positive occurrence know the same things. In general $K$ is not a fixed point of $V$: a claim that is valid at $K$ and not at the global knowledges above it is not known.

### 1.5 Strata

Suppose the knowledge has two components, $L = L_1 \times L_2$, and validity is *triangular*: $V(y_1,y_2) = (V_1(y_1),\ V_2(y_1,y_2))$, the first component does not mention the second. There are two ways to proceed. The *flat* one takes what is known for $V$ on the product. The *stratified* one closes the first component first and takes the second at it:

$$
K_1 = \text{what is known for } V_1, \qquad K_2 = \text{what is known for } V_2(K_1,\,\cdot\,) .
$$

**Theorem 5 (strata).** Let admissibility on the product be componentwise, with $K_1$ and $K_2$ admissible and $\top$ admissible in $L_2$. Then $(K_1,K_2)$ is consistent for $V$; the first component of the flat knowledge is $K_1$; and its second component is below $K_2$, strictly in general.

*Proof.* Consistency is that of each component. A flat robust pair $(x_1,x_2)$ gives a robust $x_1$ for $V_1$ (extend by $\top$), and $(K_1,\bot)$ is robust for $V$; so the first components agree. For the second, if $(x_1,x_2)$ is flat-robust and $y_2 \ge x_2$ is admissible, then $(K_1,y_2) \ge (x_1,x_2)$, so $x_2 \le V_2(K_1,y_2)$: $x_2$ is robust for $V_2(K_1,\cdot)$. For strictness take $L_1 = L_2 = \{0,1\}$, $V_1 = 0$ and $V_2(y_1,y_2) = \neg y_1$. Stratified, $K_1 = 0$ and $K_2 = 1$. Flat, the second component must be below $V_2(1,y_2) = 0$. $\qquad\blacksquare$

The flat construction quantifies over the knowledges above *all* components; the stratified one quantifies only over the component being defined and uses the lower one as it is. A lower stratum is known exactly, not robustly.

Theorem 5 compares the two for componentwise classes, such as every knowledge being admissible. For the generated classes both knowledges are consistent, and neither contains the other in general: the class that the product generates passes through approximations of the lower component, and the higher validity may hold of more, or of less, at an approximation than at the lower knowledge itself. What the stratified knowledge has in every case is what a tower of levels needs. A level is closed without reference to the levels above it, and a higher level may use every fact about the knowledge of a lower level, not only the facts that hold at all of its approximations.

Along a well-founded order $(I,<)$ with a lattice $L_r$ for each rank $r$, an admissibility and a validity

$$
V_r :\ \Bigl(\prod_{s<r} L_s\Bigr) \times L_r \to L_r ,
$$

the **stratified knowledge** is defined by recursion on the rank, $K_r$ being what is known for $V_r\bigl((K_s)_{s<r},\,\cdot\,\bigr)$. It is consistent at every rank at which it is admissible; with the generated class at each rank, at every rank. Its special cases are the three classical constructions:

| $V_r$ in its own rank | $K_r$ | |
|---|---|---|
| does not mention it | $V_r\bigl((K_s)_{s<r}\bigr)$, the unique solution of the recursion on the rank | stratification |
| monotone | the greatest fixed point of $V_r\bigl((K_s)_{s<r},\,\cdot\,\bigr)$, exact | positive recursion |
| arbitrary | the greatest robust knowledge, consistent | robust knowledge |

A rank mentions the ranks below it in any way and exactly, and itself in any way and robustly. This is the sense in which the technique composes with a stratified model: the stratification is not replaced, it is what keeps the quantifier of §1.2 confined to one stratum.

### 1.6 Closing

A knowledge is used through a judgment. Let $P$ be a second complete lattice, of *families of configurations*, and let a plain judgment be a greatest fixed point $\nu F_0$ of a monotone step $F_0 : P \to P$. A judgment *relative to* a knowledge $x$ has, besides the plain steps, the moves that $x$ **licenses**: for the knowledge of §2 the move "run the code of a claim that you hold". It is the greatest fixed point of a larger monotone step $F_x \ge F_{0}$ (in general both depend on $x$, since the knowledge also fixes what the stored propositions mean). Validity is defined through the relative judgment: $V(x) = \mathrm{val}_x(\nu F_x)$, where $\mathrm{val}_x(w)$ is the knowledge of the claims whose code takes a *plain step* into the family $w$.

**Theorem 6 (coinductive closing).** Write $\nu F[g]$ for the judgment of a step $F$ that may assume the family $g$ after a step (parameterized coinduction; $\nu F[\bot] = \nu F$). Suppose the *licence law* holds at $x$: if every claim of $x$ takes a plain step into $\nu F_x$, then one step of the relative judgment from itself is a plain judgment that may assume the relative one, $F_x(\nu F_x) \le \nu F_0[g]$ for every $g \ge \nu F_x$. Then for a consistent $x$ the relative judgment is the plain one, $\nu F_x = \nu F_{0}$, and every claim of $x$ takes a plain step into the plain judgment.

*Proof.* By consistency the premise of the licence law holds, so $\nu F_x = F_x(\nu F_x) \le \nu F_0[g]$ for every $g \ge \nu F_x$. A family that is below $\nu F_0[g]$ for every $g$ that contains it is below $\nu F_0$ (accumulation of hypotheses). $\qquad\blacksquare$

Theorem 6 is the case $\rho = \mathrm{id}$ of a simulation theorem: for a left adjoint $\rho$ from the lattice of one judgment to that of another, if $\rho(F_1(\nu F_1)) \le \nu F_2[g]$ for every $g \ge \rho(\nu F_1)$, then $\rho(\nu F_1) \le \nu F_2$. It holds also when the two judgments are taken up to a closure (bind, weakening, updates), as the judgments of a program logic are, and the closure of the source need not be compatible with its step. With $\rho$ a change of world (frame the handles of a library, enlarge the domain of the names) it is **linking**: the hypothesis says that every operation of an interface, called from the client's judgment, is implemented by a judgment over the larger world that may continue as the client. So the interface of a library and the licence of a knowledge are discharged by one theorem. Its simplest case is the one in which a licensed move is exactly one plain step, $F_x(\nu F_x) \le F_0(\nu F_x)$.

The content of Theorem 6 is in its two hypotheses. The licence law is a property of the program logic (a licensed move under an evaluation context is replaced by the plain step of the claim, followed by the context; §2.2). The plain step in $\mathrm{val}$ is the **guard**. Without it validity would be $x \mapsto$ "the claims whose code is in $\nu F_x$", and every knowledge would be consistent, since a claim that one holds is run by its own licence. The guard is what makes the circular justification "a stored claim is fine because running it leads to code that is fine relative to the stored claims" sound, and it is sound because the judgment is a *greatest* fixed point.

For a judgment that is a least fixed point (total correctness) there is no such closing, and there must not be: a program that stores in a cell a function that calls the content of the cell, and then calls it, has a consistent knowledge and does not terminate (Landin's knot). The licence is then replaced by a hypothesis and the guard by a **measure**. Let $\prec$ be a well-founded order on the claims and $T_y(c)$ the plain judgment of the claim $c$ in the world of $y$. The *measured validity* is

$$
V(y)(c) \;=\; \Bigl(\,\forall c' \prec c.\ y(c') \le T_y(c')\,\Bigr) \Rightarrow T_y(c) ,
$$

the claim holds its judgment under the hypothesis that the claims below it entail theirs.

**Theorem 7 (inductive closing).** If $\prec$ is well founded and $y$ is consistent for the measured validity, then $y(c) \le T_y(c)$ for every claim $c$. No law of $T$ is used.

*Proof.* Induction on $\prec$. $\qquad\blacksquare$

The two theorems are the two halves of one statement: **the guard is the coinductive closing, and a measure is the inductive closing**. The order constrains which stored code the code of a claim *runs*. It does not constrain what the claim mentions, opens or stores: that is still governed by the knowledge.

### 1.7 Static and dynamic knowledge

The knowledge of this note is *static*: an element of a lattice fixed before any proof, like the interface of a library or the signature of a development. A knowledge can also grow during execution and be recorded in ghost state. The pattern is the same, with allocation in place of the quantifier:

| | knowledge | consistency | extension | closing |
|---|---|---|---|---|
| static | $x \in L$ | $x \le V(x)$ | modularity, Theorem 1(1) | Theorems 6 and 7 |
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

$G$ occurs in the decoder (mixed variance), in the licence and in the postcondition, and Theorem 1 does not care. What is known, $K$, is taken among the knowledges that $V$ generates (§1.3), which are the global knowledges. It has two rules, converse to each other:

$$
K(c) \;\dashv\vdash\; \forall G.\ \ulcorner G \text{ global} \urcorner \rightarrow V(G)(c) .
$$

A claim is *established* by a proof against an arbitrary global knowledge. In that proof a claim found in an invariant can be run (the licence) and can be deposited in an invariant again, and nothing else is known of it; a claim established earlier is available because $K \le G$; a family of claims is established together by coinduction on the knowledge, each proof using the others as claims of $G$ (a function that stores itself in the cell that holds it); and whatever validity and meets preserve is known of $G$ by induction.

*Closing.* The licence law of Theorem 6 holds. A run of a claim under an evaluation context takes the plain step of the claim, which consistency provides; the reduct and the context then continue in the relative judgment, which the guarded hypothesis contains (the bind rule with a guarded continuation). So the closing is Theorem 6, and it asks nothing of the ambient interface. Consistency is also an implementation of the licence in the sense of linking, with no handle and no new name, so linking discharges the licence together with the interfaces of libraries. $K$ is consistent (Theorem 3), so

$$
K(c) \;\vdash\; \mathsf{pwp}_{S,d_K}\,J\ (E_c, e_c, \Phi_{K,c}) ,
$$

with no side condition: a claim that is known is a weakest precondition against the ambient interface alone, over the decoder at $K$. Outside the proofs of claims no licence is ever seen: a known claim is run at any coinduction hypotheses and against any interface that contains $J$. With $J = \emptyset$ the judgment is closed and adequacy applies.

*Total correctness.* The claims carry a well-founded order and validity is the measured validity of §1.6 for the total weakest precondition. No interface is involved. A claim that is known is a total weakest precondition by Theorem 7.

*Both closings on one program.* A cell holds a function, and the function $\mathit{fact}_l = \lambda n.\ \mathtt{if}\ n = 0\ \mathtt{then}\ 1\ \mathtt{else}\ n * (!l)\,(n-1)$ calls whatever the cell holds: Landin's knot, computing the factorial. A claim is a pair $(f,n)$, about the call $f\,n$, with the postcondition that the result is $n!$; the cell holds a function together with its claims at every argument. The claim $(\mathit{fact}_l, n)$ is established with no induction on $n$. Against a global knowledge $G$, after the beta step, the proof reads the cell, finds some $f'$ with the claims $G(f',m)$, runs the claim $(f', n-1)$ by the licence, and multiplies. The recursive call is not a claim that was established before: it is a claim of the knowledge that the proof is parametric in, and all the proof does with it is run it. The guard makes this sound, and the program that stores $\mathit{fact}_l$ in a fresh cell and calls the content of the cell at $5$ returns $120$ if it returns (`KnotFactorial.main_result`). The function $\lambda n.\ (!l)\,n$ has the same claims by the same proof; that is partial correctness. For total correctness the same claims are ordered by their argument, the same proof uses the hypothesis that the claims below run where it used the licence, and the program terminates (`KnotFactorial.main_total`). The order is what excludes $\lambda n.\ (!l)\,n$, which runs the claim at its own argument. In both proofs the induction, or the coinduction, is in the closing and not in the proof of the claim.

### 2.3 With the stratified model

In the model of note 1 a proposition *fits at* a rank $b$ when it observes only the world below $b$, and what fits at $\mathrm{succ}\ r$ can be the body of a label of rank $r$. This is the only place where the model enters, and it enters as a property, not as a parameter. The knowledges that fit at $b$ are closed under meets. So, for any validity that maps the knowledges that fit at $b$ to knowledges that fit at $b$, every global knowledge fits at $b$ by the induction of Theorem 3(3), and what is known is one of them. The validity of §2.2 over the cut at $b$ (the names of rank below $b$) is of this kind. So:

* what is known at the level $\mathrm{succ}\ r$ is stored in invariants of rank $r$, and its weakest preconditions open the invariants of rank $r$: a claim is stored at the rank that it opens, which neither native storage nor a floor can do;
* levels are strata in the sense of §1.5: the knowledge of a level is closed before a higher level uses it, and the higher level uses it exactly. A claim that is known at a level is a weakest precondition in every larger world (a larger cut, at a decoder that agrees below the smaller one), against every interface, with no quantification and no licence; so it is a claim of every family of claims over such a world, and the theorems of the lower level apply as they are.

*Two levels.* A low cell of rank $r$ holds tasks of the level $\mathrm{succ}\ r$, and a high cell of rank $\mathrm{succ}\ r$ holds tasks of the level $\mathrm{succ}\,(\mathrm{succ}\ r)$ (`Examples/ProgramLogic/Knowledge/TwoLevels.lean`). The decoder of the high level reads the low cells by the knowledge $K_1$ of the low level, a constant, and the high cells by the knowledge $G_2$ that a proof is parametric in. The validity of the pair is triangular and $(K_1,K_2)$ is its stratified knowledge. A proof of the high level runs the content of the low cell as a closed specification, at every $G_2$, and stores tasks into the low cell by the theorems of the low level; of the content of the high cell it knows only that it can be run. A task that runs the low cell and then the high cell, stored in the high cell, is a knot of the high level over a knot of the low level, and the program is safe from the empty heap (`TwoLevels.main2_safe`). With one knowledge for both cells, the content of the low cell would be known only through the licence, and the theorems of the low level would be about another knowledge.

*What the ranks are for.* In the tower the rank of a stored judgment did two jobs. One is native storage: the type of propositions of a rank stores arbitrary lower propositions uncoded, which gives saved propositions, exact unfolding and libraries that are generic in a proposition of their client. The other is ordering a stored judgment below the invariants it opens. The knowledge replaces the second job, for claims, and does not touch the first. Soundness of claims needs no rank at all: with a decoder that holds $G(c)$ with no floor, and nothing asked to fit, a program that stores Landin's knot in a cell is safe from the empty heap (`StoredTaskFlat.main_safe`). Fitting is what lets claims *coexist* with native storage and floors over one decoder.

### 2.4 The devices of the prototype, in one table

Every device by which a resource of the prototype refers to code or to itself is a choice of knowledge, a validity, a way to obtain a consistent knowledge, and a closing.

| device | the knowledge | validity | variance | how a consistent knowledge is obtained | closing |
|---|---|---|---|---|---|
| coinduction hypotheses of the judgment (`gwp … r g`) | configurations assumed to be in the judgment | one step of the program | monotone | parameterized greatest fixed point; accumulation | the step: a hypothesis is released by a step |
| interface (`Iface`, `CallSpec`) | operations implemented elsewhere | each operation takes a step into the client's judgment (`CallSpec.Impl`) | monotone | any implementation; unions of implementations | Theorem 6 under a change of world: linking (`pwp_link`) |
| tokens (`tok`, `fnTok`) | a ghost table of code, growing at run time | the table's invariant holds the judgment of each entry, against the table's interface | monotone | registration | linking of the table |
| invariants | the registry of names and labels, growing at run time | world satisfaction | (dynamic) | allocation | adequacy, from the empty registry |
| recursive blocks of labels (`SubBlock`) | the interpretation of the labels of one rank | the block's operator | monotone | least or greatest fixed point, exact | none needed: adequacy holds at every decoder |
| native storage, floor | none: the rank | | only lower ranks | recursion on the rank, exact | none |
| contracts (note 3) | a set of contracts, which are also the tests | passing every test | antitone | anchored fixed point, exact | none |
| **claims** | a family $C \to \mathit{Prop}$ | a step into the judgment over the decoder at the knowledge, against its licence | mixed | what is known (§1.3), the inclusion only | Theorem 6 at the identity (the guard), or a measure |

The first four rows are the positive regime of Proposition 4 and its dynamic form (§1.7); the fifth is the positive regime inside the logic; the sixth and seventh are the two exact constructions that the robust one does not subsume; the last is the general case. They share the closing: the interface of a library, the interface of a table of tokens and the licence of a knowledge are removed by the same theorem (Theorem 6 in its general form, §1.6), and each of them is a statement of the form "every extra move is implemented by a step into the client's judgment". What the knowledge of claims adds to an interface is that the *world* depends on it too, which is why its consistency cannot be had from Knaster–Tarski.

### 2.5 What is given up

* Only the inclusion $K \le V(K)$ holds. A claim that is valid at $K$ and not robustly is not known.
* The claims are indices of a first-order type fixed with the decoder, as the labels are. This is a closed world of specifications, one shape per constructor of $C$; a table of propositions cannot contain every proposition.
* A proof of a claim is parametric in the knowledge, so every lemma it uses about the invariants that hold claims is stated at an arbitrary global knowledge. Lemmas about code that does not touch such invariants are not affected.
* The licence is for running code. A claim about a view shift has an elimination at $K$, but there is no closing for updates (they have no step to guard them), so a parametric proof cannot *apply* a stored view shift; the known paradoxes of invariants that are opened without a later are of this kind.
* For total correctness the stored code that a claim runs must decrease a measure. What it opens and stores is not constrained.

### 2.6 What is fundamental and what is derived

Two techniques carry the development, and neither replaces the other.

*Stratification.* What is stored has a lower rank, so its meaning is defined by recursion on the rank (Theorem 5 when no stratum mentions itself). No equation is solved. A judgment relative to assumptions does not replace it: it does not say where a stored proposition lives.

*The judgment relative to assumptions.* The judgment is a fixed point taken relative to hypotheses and to an interface, and Theorem 6 in its general form discharges both. Stratification does not replace it: it gives no meaning to a definition that mentions itself at its own rank (§2.1).

Everything else is a construction on these two. A recursive block is Knaster–Tarski on the labels of one rank. A table of tokens is first-order ghost state, an invariant and a family of interfaces. A stored judgment is what is known for the step of the program, which is monotone, so it is the judgment itself (Proposition 4 (1)); stored at a lower rank it is the floor of a judgment. An anchored fixed point is a theorem about lattices. So is Part 1: what is known is the greatest fixed point of the robust form, which is monotone, so consistent knowledge is derived from Knaster–Tarski, and its closing is Theorem 6 at the identity. Part 1 adds no primitive; it adds the observation that the robust form of an arbitrary validity is monotone, and what follows from it.

The prototype is divided in this way. Its core holds the two techniques and imports nothing else. Everything else is a library, and the library of consistent knowledge is the one in which the others are stated. The stored judgment is defined as what is known for the step of the program, and it fits at its cut by induction on the generation (Theorem 3 (3)). The licence of a knowledge is one definition, the family over the knowledge of the specifications of its members, and it is used both for the claims and for a table of tokens. Blocks and contracts keep their exact constructions, each with a file that states it as a consistent knowledge: a block is what is known for its operator, and an anchored fixed point is consistent and contains what is known. Tokens and scopes are the dynamic kind of §1.7. They are not what is known for any validity: what is known is one proposition, fixed before the program runs, and a token is allocated by a ghost update for an instance chosen at run time. What they share with the static kind is the licence and its closing; a table of tokens whose handles implement their calls implements its licence.

## 3. Related work

**Relation transition systems** (Hur, Dreyer, Neis, Vafeiadis, "The marriage of bisimulations and Kripke logical relations", POPL 2012) introduce the global knowledge $G$ to make a bisimulation-style proof of the equivalence of higher-order stateful programs compositional. A local knowledge $L$ is a function of $G$; it is *consistent* when, for every global knowledge $G$ that contains $L(G)$, functions related by $L(G)$ beta-reduce to expressions related relative to $G$, where a call of $G$-related functions is an allowed move. Their Lemma 1 (the union of consistent local knowledges is consistent) is Theorem 1(1), their external call is the licence, their beta-reduction is the guard, and their adequacy is Theorem 6 at the least global knowledge. Their heap relations depend on $G$ as our decoder does. The concluding section of the paper names the robust post-fixed point and its Tarski theorem and relates it to Mendler-style recursion. **Parametric bisimulations** (Hur, Neis, Dreyer, Vafeiadis, "A logical step forward in parametric bisimulations", technical report MPI-SWS-2014-003) express consistency as a post-fixed point of a monotone function on local knowledges (their Definition 3 and Lemma 2), so that the greatest consistent local knowledge is its greatest fixed point and proofs about it are incremental; this is the robust form of §1.2. What is different here: the statement is about an arbitrary map on a lattice, with a class of admissible knowledges; the knowledge is a family of propositions of a separation logic and is itself stored in invariants; ownership takes the place of the transition systems of the heap; the stratified model and the knowledge are composed (§1.5, §2.3); and total correctness has its own closing.

**Nola** (Matsushita, Tsukada, "Nola: later-free ghost state for verifying termination in Iris", PLDI 2025) removes the later modality from invariants by storing syntactic formulas, whose interpretation is a parameter of the invariant mechanism. Where the interpretation should mention judgments about itself (their example is an invariant up to semantic equivalence of its content), the paper introduces *magic derivability*: the semantics of formulas and of judgments is parameterized over a *derivability candidate* $\delta$, the set $\mathit{Deriv}$ of candidates is the least set closed under the semantics of judgments and under conjunctions, and the derivability $\mathit{der}$ is the conjunction of all candidates. This is §1.3 exactly: $\mathit{Deriv}$ is the generated class $D$ for the semantics of judgments as the validity, $\mathit{der}$ is $\bigwedge D = K_D$, their soundness rule is the consistency of Theorem 3(2), and their rule for deducing a judgment at every candidate from its semantics at every candidate is an instance of the induction of Theorem 3(3). The paper remarks that $\mathit{der}$ is the greatest fixed point when the semantics is monotone (Theorem 3(5)). So the global knowledge of relation transition systems and the derivability of Nola are one construction, Theorem 1, at the two extreme classes of admissible knowledges, and Theorem 3(4) compares them. We learned the canonical class from Nola. What is different here: the judgments are weakest preconditions about stored code, closed by Theorems 6 and 7; the propositions are stored through a stratified model with native storage, not through one syntax; and the knowledge is confined to a stratum (§1.5).

**Parameterized coinduction** (Hur, Neis, Dreyer, Vafeiadis, "The power of parameterization in coinductive proof", POPL 2013) parameterizes a greatest fixed point over the accumulated knowledge of the proof so far. It is the positive case: the parameter occurs monotonically, so nothing is quantified and the result is exact. The judgment of the prototype is defined by its generalized form, and the coinduction hypotheses and interfaces of §2.4 are its knowledge. The robust form extends the same idea to parameters of mixed variance, at the price of exactness.

**Approximation fixpoint theory** (Denecker, Marek, Truszczyński) studies non-monotone operators through approximations on intervals $[x,y]$; the *ultimate approximation* of $V$ maps $[x,y]$ to the meet and the join of $V$ over the interval. The robust form with every knowledge admissible is its lower half at the intervals $[x,\top]$. The distinction between the stratified and the flat knowledge of §1.5 is the familiar one between stratified negation and semantics that treat a whole program at once. We have not pursued this connection further.

## 4. Lean

All statements of Parts 1 and 2 are proved in `no-step-index/` with no `sorry` and no axiom beyond `propext`, `Classical.choice` and `Quot.sound`. One remark on what is derived from what. The definitions of Part 2 are instances of those of Part 1 (`known` is `Lattice.known` among `Lattice.Generated`; the total validity is `Lattice.measured`), and so are the theorems about what is known, the inductive closing (`Claims.TConsistent.twp` is `Lattice.le_of_le_measured`) and fitting (`fits_generated` is `Lattice.Generated.mem`). The coinductive closing of §2.2 is Theorem 6: `Claims.Consistent.pwp_close` is `Lattice.Consistent.sound` with the licence law `Claims.Consistent.wpStep_iface`. Theorem 6 is the simulation theorem of the core at the identity (`Lattice.gpaco_bot_le_gpaco_bot_of_apply_le`, from `Lattice.gpaco_bot_sim`), and linking is the same theorem under a change of world (`pwp_bot_sim`, `pwp_link`). The package is divided as in §2.6: `Core/` holds the stratified model and the judgment relative to hypotheses and an interface, and `Lib/` holds the libraries. This note is the library `Lib/Knowledge/`. Each other library is related to it in a file of its own: `ProgramLogic/Stored/Judgment.lean` (the stored judgment is `known` of the step), `Lib/Labels/Knowledge.lean`, `Lib/Contracts/Knowledge.lean` and `ProgramLogic/Tokens/Table.lean`.

| this note | Lean | file |
|---|---|---|
| consistent, robust, robust form | `Lattice.Consistent`, `Lattice.Robust`, `Lattice.robust`, `Lattice.robust_monotone`, `Lattice.robust_iff` | `Model/Knowledge/Knowledge.lean` |
| §1.1, no consistent upper bound | `Lattice.exists_consistent_no_upper_bound` | |
| Theorem 1 (1) | `Lattice.Robust.sSup`, `Lattice.Robust.sup` | |
| Theorem 1 (2) | `Lattice.known`, `Lattice.robust_known`, `Lattice.Robust.le_known`, `Lattice.known_eq_sSup`, `Lattice.known_unfold` | |
| global knowledge; Theorem 1 (3), (4) | `Lattice.Global`, `Lattice.Global.known_le_apply`, `Lattice.le_known`, `Lattice.known_eq_sInf` | |
| Theorem 1 (5), (6) | `Lattice.known_coind`, `Lattice.Global.self`, `Lattice.known_consistent` | |
| the monotone envelope | `Lattice.robust_true`, `Lattice.le_env_of_monotone` | `Model/Knowledge/Knowledge.lean`, `Model/Order/Lattice.lean` |
| Proposition 2; $K$ grows when $A$ shrinks | `Lattice.known_mem`, `Lattice.known_mono` | `Model/Knowledge/Knowledge.lean` |
| the generated class | `Lattice.Generated` | |
| Theorem 3 (1), (2) | `Lattice.Generated.global`, `Lattice.Generated.known_le`, `Lattice.generated_known`, `Lattice.known_generated_eq_sInf`, `Lattice.known_generated_consistent` | |
| Theorem 3 (3), (4), (5) | `Lattice.Generated.mem`, `Lattice.known_le_known_generated`, `Lattice.known_generated_eq_gfp` | |
| Proposition 4 (1) | `Lattice.robust_iff_consistent`, `Lattice.known_eq_gfp`, `Lattice.known_generated_eq_gfp`, `Lattice.known_eq_apply` | |
| Proposition 4 (2) | `Lattice.known_of_antitone` | |
| Proposition 4 (3) | `Lattice.gfp_le_known_of_mixed`, `Lattice.exists_gfp_ne_known_of_mixed` | |
| $K$ need not be a fixed point | `Lattice.exists_gfp_env_ne` | `Model/Order/Lattice.lean` |
| Theorem 5 | `Lattice.tri_consistent`, `Lattice.known_tri_fst`, `Lattice.known_tri_snd_le`, `Lattice.exists_known_tri_snd_ne` | `Model/Knowledge/Knowledge.lean` |
| the generated classes: flat and stratified are not comparable | `Lattice.exists_known_generated_tri_snd_not_le`, `Lattice.exists_known_generated_tri_snd_not_ge` | |
| the stratified knowledge and its table | `Lattice.knownStrat`, `Lattice.knownStrat_eq`, `Lattice.knownStrat_consistent`, `Lattice.knownStrat_generated_consistent`, `Lattice.knownStrat_eq_of_const`, `Lattice.eq_knownStrat_of_const` | |
| Theorem 6 | `Lattice.Consistent.sound`; the simulation theorem, its case at the identity and the plain case are in `ProgramLogic/Coinduction/Simulation.lean`: `Lattice.gpaco_bot_sim`, `Lattice.gpaco_bot_le_gpaco_bot_of_apply_le`, `Lattice.gfp_le_gfp_of_apply_le` | |
| measured validity, Theorem 7 | `Lattice.measured`, `Lattice.le_of_le_measured` | |
| §2.1 | `no_negative_fixpoint` | `Examples/Model/Basics/NegativeFixpoint.lean` |
| §2.2, in the logic | `known`, `Generated.known_elim`, `known_elim`, `known_intro`, `known_coind`, `known_fix`, `known_coind_map`, `known_iff`, `generated_mem`, `le_known`; the monotone case, `known_eq_gfp` | `Model/Knowledge/BIKnowledge.lean` |
| the licence of a knowledge: the family over it, its implementation, from a member to the family | `CallSpec.family`, `Iface.family`, `CallSpec.Implements.family`, `CallSpec.gwp_of_instance` | `ProgramLogic/Knowledge/Licence.lean` |
| claims, licence, validity | `Claims`, `Claims.runOne`, `Claims.runSpec`, `Claims.iface`, `Claims.valid`, `Claims.gwp_run` | `ProgramLogic/Knowledge/Claims.lean` |
| why the guard | `Claims.pwp_of_claim` | |
| the licence law; closing; consistency is an implementation | `Claims.Consistent.wpStep_iface`, `Claims.Consistent.pwp_close`, `Claims.Consistent.pwp`, `Claims.Consistent.gwp_run`, `Claims.Consistent.impl` | |
| what is known of claims | `Claims.Global`, `Claims.known`, `Claims.known_intro`, `Claims.known_coind`, `Claims.known_consistent` | |
| a known claim is a weakest precondition | `Claims.known_pwp`, `Claims.known_gwp_run` | |
| a known claim in a larger world, and in another family of claims | `Claims.known_gwp_weaken`, `Claims.known_le_known` | |
| total correctness | `Claims.tvalid`, `Claims.TConsistent.twp`, `Claims.tknown`, `Claims.tknown_twp` | `ProgramLogic/Knowledge/ClaimsTotal.lean` |
| §2.3 | `FitsAll.sInf`, `fits_generated`, `fits_known`, `Claims.AtLevel.fits_valid`, `Claims.AtLevel.fits_global`, `Claims.AtLevel.fits_known`, `Claims.AtLevel.fits_tknown` | `ProgramLogic/Knowledge/ClaimsTower.lean` |
| a claim stored at the rank that it opens; Landin's knot | `StoredTask.knot_isTask`, `StoredTask.main_safe` | `Examples/ProgramLogic/Knowledge/StoredTask.lean` |
| no rank needed for soundness | `StoredTaskFlat.main_safe` | `Examples/ProgramLogic/Knowledge/StoredTaskFlat.lean` |
| termination with a measure | `StoredTaskTotal.mainT_total` | `Examples/ProgramLogic/Knowledge/StoredTaskTotal.lean` |
| both closings on one program: the knot that computes the factorial | `KnotFactorial.fact_isFact`, `KnotFactorial.knot_isFact`, `KnotFactorial.main_result`, `KnotFactorial.fact_isFactT`, `KnotFactorial.main_total` | `Examples/ProgramLogic/Knowledge/KnotFactorial.lean` |
| two levels: exact across levels, robust within a level | `TwoLevels.isTask_tri_consistent`, `TwoLevels.isTask_gwp2`, `TwoLevels.isTask2_of_isTask`, `TwoLevels.gwp_run_low`, `TwoLevels.gwp_run_high`, `TwoLevels.runBoth_isTask2`, `TwoLevels.main2_safe` | `Examples/ProgramLogic/Knowledge/TwoLevels.lean` |
| linking, the common closing | `pwp_link`, `CallSpec.pwp_link_residual_names` | `ProgramLogic/Judgment/Link.lean`, `ProgramLogic/Judgment/Implements.lean` |
| a block is the positive case | `blockGfp_eq_known` | `Lib/Labels/Knowledge.lean` |
| an anchored fixed point is a consistent knowledge and contains what is known | `Lattice.Anchored.consistent`, `Lattice.Anchored.known_le` | `Lib/Contracts/Knowledge.lean` |
| a stored judgment is what is known for the step; it is the judgment, and it fits at its cut | `stored`, `stored_eq_gfp`, `stored_eq_pwp`, `fits_storedAt`, `storedAt_floor` | `ProgramLogic/Stored/Judgment.lean` |
| a table of tokens is consistent: it implements its licence | `CallSpec.Implements.invFam` | `ProgramLogic/Tokens/Table.lean` |

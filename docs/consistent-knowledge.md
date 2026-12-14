# Consistent knowledge

*How a specification refers to itself without a step index: a parameter, a quantifier, a cut, and a closing argument*

A specification that mentions itself is an equation $X = V(X)$. If $V$ is monotone, the Knaster–Tarski theorem solves it. If $V(X)$ mentions only strata of $X$ that lie strictly below the one being defined, recursion on the stratum solves it. If $V$ is antitone, a well-chosen lower bound may select an exact solution (`docs/fixed-points-of-relational-tests.md`). The specifications of a higher-order concurrent separation logic are of none of these kinds. "This invariant holds a weakest precondition for code that opens this invariant" mentions the invariant on both sides of every update: its content is assumed when the invariant is opened and owed when it is closed. A step-indexed logic writes the equation with a later modality, solves it by contractiveness, and pays for every use with a step. This note is about what can be done when there is no step index.

The technique is the *global knowledge* of relation transition systems and parametric bisimulations (Hur, Dreyer, Neis, Vafeiadis; §3). The self-reference is replaced by a parameter $G$, the *knowledge*, so that nothing is circular for a fixed $G$. Close the knowledge that knows everything under the specification and under meets: the knowledges so obtained are the *global* ones, and what is known is their meet, as in the *magic derivability* of Nola (Matsushita, Tsukada; §3). It is not a solution of the equation. It satisfies the one inclusion that soundness uses, it exists for every $V$, and a specification is established by a proof given at *every* global knowledge that contains what is being established (Theorem 1). One more parameter makes the construction the whole theory: close the world at a chosen knowledge, the *cut*, and take what is known there. For every $V$ and every cut the result is consistent, and every consistent knowledge is obtained in this way (Theorem 2). What is known is also the greatest family of specifications that are valid at every admissible knowledge above them, with the global knowledges as the admissible ones, and no other class of admissible knowledges that the specification and meets preserve knows more (§1.4): this is why it is the knowledge to take. The classical solutions are values of knowledge at particular cuts: Knaster–Tarski at the open world and at the least closed cut, the anchored fixed point at the cut of its tests (Proposition 5).

The theory has two parts, and the package is divided by them. The *model* is the logic, stratified storage and the theory of self-reference at one rank, which is knowledge at a cut with the exact solutions as its regimes. Stratified storage and knowledge are independent, and they meet in one induction, by which what is known is stored at the rank that it speaks of (§2.1). The *program logic* is the judgment, interfaces with their closing theorem, and claims about stored code. It adds one thing that the model cannot have, a guard: a step of a program, which lets a proof use a stored claim of the knowledge that it is proved against (§1.7, §2.6).

Part 1 is order theory: why consistency is not enough, what is known as the meet of the generated knowledges and its rules, knowledge at a cut, robust knowledge, which says why this knowledge and not another, the regimes, how knowledge composes with a stratification, and the two arguments that let a proof of a claim use the claims of its own knowledge, a measure and a guard. Part 2 instantiates it in a separation logic without later. Knowledge needs no tower, and it meets the stratified model of `docs/ordinal-semantic-levels-for-higher-order-separation-logic.md` (note 1) in one rule, storage. Part 2 treats first what the model gives with no program and where it stops, then claims about stored code, on a world with no ranks and on the tower, and then the other devices of the prototype (interfaces, tokens, blocks, floors, anchored contracts) in the same picture. Part 3 is related work. Part 4 maps every statement to its Lean name; all of Part 1 and Part 2 is mechanized in the package `no-step-index/`.

## 1. Order theory

Throughout, $(L,\le)$ is a complete lattice, whose elements are called **knowledges**, and $V : L \to L$ is an arbitrary map: no law is assumed of it. Read $x \le y$ as "$y$ knows at least what $x$ knows" and $V(y)$ as "what is **valid** when the knowledge is $y$". In the application $L$ is a lattice of families of propositions indexed by *claims*, $y(c)$ is what the holder of the claim $c$ holds, and $V(y)(c)$ says that the claim $c$ is justified when the stored claims are read by $y$.

### 1.1 Consistency is not enough

A knowledge $x$ is **consistent** if

$$
x \le V(x) ,
$$

everything in $x$ is valid at $x$. Soundness arguments use only this inclusion (§1.7), so one does not need a solution of $x = V(x)$. When $V$ is monotone the consistent knowledges are closed under joins, their join is the greatest fixed point, and nothing else needs to be said. Without monotonicity all of this fails.

* $V$ need not have a fixed point: negation on $\{0,1\}$.
* Consistent knowledges need not have a consistent upper bound. On the subsets of $\{a,b\}$ let $V(y) = \{a \mid b\notin y\}\cup\{b\mid a\notin y\}$. Then $\{a\}$ and $\{b\}$ are consistent, and no knowledge that contains both is.

The second failure is the important one. A consistent knowledge is justified *as a whole*: adding to it may invalidate what was there. Two libraries, each with a consistent knowledge of its own stored code, need not have a consistent knowledge together, and a proof that has established some claims cannot go on to establish more.

### 1.2 What is known

Let $D$ be the least subset of $L$ that is closed under $V$ and under arbitrary meets: the knowledges **generated** by $V$. It contains $\top$ (the empty meet), $V(\top)$, $V(V(\top))$, their meets, and so on through the ordinals. The generated knowledges are the **global knowledges**, against which a claim is proved, and **what is known** is their meet:

$$
K \;=\; \bigwedge D .
$$

**Theorem 1 (what is known).** For every map $V$:

1. *Least.* $K$ is generated, and it is the least generated knowledge.
2. *Elimination.* $K \le V(y)$ for every generated knowledge $y$. In particular $K \le V(K)$: what is known is consistent, with no hypothesis.
3. *Coinduction.* If $x \le V(y)$ for every generated knowledge $y$ above $x$, then $x \le K$.
4. *Introduction.* If $z \le V(y)$ for every generated knowledge $y$, then $z \le K$. Hence $K = \bigwedge \{V(y) \mid y \in D\}$: what is known is what is valid at every global knowledge. So $K$ has every property that is preserved by arbitrary meets and that $V(y)$ has at every generated $y$.
5. *Induction.* A property of knowledges that is preserved by arbitrary meets and by $V$ holds of every generated knowledge.
6. *Invariance.* If $V(y) = W(y)$ for every knowledge $y$ that $V$ generates, then $V$ and $W$ generate the same knowledges and know the same. No law of $V$ or $W$ is assumed, and no solution is asked to be unique.
7. *A monotone validity.* If $V$ is monotone, $K$ is the greatest fixed point $\nu V$.

*Proof.* (1) $D$ is closed under meets, so $K = \bigwedge D$ is in $D$, and it is below every element of $D$. (2) $V(y)$ is generated when $y$ is, so $K \le V(y)$ by (1); at $y = K$ this is consistency. (3) By induction on the generation of $y \in D$, $x \le y$: if $x \le y$ with $y \in D$, then $x \le V(y)$ by the hypothesis; and $x$ is below a meet of knowledges that it is below. So $x \le \bigwedge D$. (4) The hypothesis of (3) holds. The equation is (2) and (4), and the last statement follows from it. (5) is the induction principle of $D$. (6) By induction on its generation, a knowledge that $V$ generates is generated by $W$, since $V$ and $W$ agree at it. Conversely the knowledges that $V$ generates are closed under meets and under $W$, which agrees with $V$ there, so by (5) for $W$ they contain the knowledges that $W$ generates. The two classes are equal, and so are their meets. (7) $K \le \nu V$, since $K$ is consistent and $\nu V$ is the greatest consistent knowledge. Conversely, if $y$ is above $\nu V$ then $\nu V = V(\nu V) \le V(y)$, so $\nu V \le K$ by (3). $\qquad\blacksquare$

*A proof of a claim is parametric in the knowledge.* By (2) and (4), a claim is known exactly when it can be justified at every global knowledge, about which nothing is assumed except that it is generated. A proof of a claim treats the stored claims abstractly: it may use them only in the ways that every generated knowledge supports, which are the properties that $V$ and meets preserve (5). By (3) a family of claims is justified together, each proof using the claims of the family, its own among them, as claims of the knowledge that it is proved against.

*Two claims.* On the subsets of $\{a,b\}$ let $a$ be always valid and $b$ valid exactly when the knowledge omits $b$: $V(y) = \{a\} \cup \{b \mid b \notin y\}$. The equation $x = V(x)$ has no solution, since it asks that $b \in x$ exactly when $b \notin x$. Since $V(\{a,b\}) = \{a\}$ and $V(\{a\}) = \{a,b\}$, the generated class is $\{a,b\}$, $\{a\}$ and their meets, and what is known is $\{a\}$. The accepted claim is known and the unsupported one is not (`Examples/Model/Foundations/TwoClaims.lean`).

*Invariance* (6) says that what is known depends on the validity only at the knowledges that it generates. Two definitions of a validity know the same as soon as they agree there. In Part 2, for a validity that preserves fitting at a rank, it is enough that they agree at the knowledges that fit (§2.1, §2.3).

### 1.3 Knowledge at a cut

What is known is taken in an *open world*: a proof of a claim must hold at every global knowledge, $\top$ included, at which everything is known. Close the world instead at a knowledge $u$, the **cut**: knowledge is read below $u$, and only what is below $u$ is valid. The validity of the closed world is

$$
V_u(y) \;=\; V(y \wedge u) \wedge u ,
$$

and **what is known at the cut** $u$, written $K_u$, is what is known for $V_u$: the meet of the knowledges that $V_u$ generates. These are the *global knowledges of the closed world*. No law is asked of $V$, and none of $u$.

**Theorem 2 (knowledge at a cut).** For every map $V$ and every cut $u$:

1. *Existence.* $K_u \le u$ and $K_u \le V(K_u)$. For any validity and any cut there is a consistent knowledge inside the cut, and whoever holds a claim of it may unfold the claim.
2. *Coinduction.* If $x \le u$, and $x \le V(y \wedge u)$ for every global knowledge $y$ of the closed world above $x$, then $x \le K_u$. This is the introduction rule at a cut. A proof of a claim is parametric in the knowledge: it is given at every global knowledge of the closed world.
3. *Completeness.* If $x$ is consistent, then $K_x = x$. So the consistent knowledges are exactly the $K_u$: the construction loses nothing.
4. *The open world.* $V_\top = V$, so $K_\top = K$, what is known. It is the cut that needs no choice.
5. *Exactness.* If $V(K_u) \le K_u$, then $K_u = V(K_u)$.

*Proof.* (1) By Theorem 1(2) for $V_u$, $K_u \le V_u(K_u) = V(K_u \wedge u) \wedge u$. So $K_u \le u$, hence $K_u \wedge u = K_u$, and $K_u \le V(K_u)$. (2) The hypotheses say that $x \le V_u(y)$ for every global $y \ge x$ of the closed world, so $x \le K_u$ by Theorem 1(3) for $V_u$. (3) $K_x \le x$ by (1). Conversely, if $y \ge x$ then $y \wedge x = x$, and $x \le V(x)$; so $x \le K_x$ by (2). (4) $y \wedge \top = y$. (5) is (1) and antisymmetry. $\qquad\blacksquare$

A sixth rule, **storage**, is where knowledge meets the stratified model, and it is in §2.1: what is known at a cut that fits at a rank can be stored at that rank.

*Knowledges combine at one cut and not across cuts.* At one cut, knowledges that are justified separately are justified together. Let $x$ and $x'$ be below $u$, each valid at every global knowledge of the closed world above it. A knowledge above $x \vee x'$ is above each, so $x \vee x'$ is valid there too, and $x \vee x' \le K_u$ by (2): $K_u$ is the join of all such knowledges, which are the robust knowledges of the closed world (§1.4). Across cuts this fails. By (3) the knowledges $\{a\}$ and $\{b\}$ of §1.1 are $K_{\{a\}}$ and $K_{\{b\}}$, and they have no consistent upper bound. So a cut is a choice, and the theory says where the choice is made. The open world is the cut that every client can share.

*What the cut is for.* In the open world a claim must be justified against every global knowledge, $\top$ among them, which knows everything; for an antitone validity that leaves only what is valid at $\top$ (Proposition 5(2)). At a cut the global knowledges are read below the cut. The cut is the parameter by which the exact solutions of §1.5 are values of the one construction.

### 1.4 Robust knowledge

Why this knowledge and not another? A claim of $K$ is justified at every global knowledge above it. This section takes that property, *robustness*, as the definition, for any class of admissible knowledges in place of the generated one, and shows that $K$ is the greatest robust knowledge for the generated class and that no other class that $V$ and meets preserve knows more.

Fix a set $A \subseteq L$ of **admissible** knowledges (it may be all of $L$). A knowledge $x$ is **robust** if it is valid at every admissible knowledge above it:

$$
\forall y \in A.\quad x \le y \;\Longrightarrow\; x \le V(y) .
$$

The justification of a robust knowledge does not depend on what else is known. The **robust form** of $V$ is

$$
\hat V(x) \;=\; \bigwedge\ \{\, V(y) \mid y \in A,\ x \le y \,\} ,
$$

and $x$ is robust exactly when $x \le \hat V(x)$. **What is known among** $A$, written $K_A$, is the greatest robust knowledge (Theorem 3), and a **global knowledge** among $A$ is an admissible knowledge above $K_A$. With every knowledge admissible it is written $K_L$.

**Theorem 3 (robust Tarski).** For every map $V$ and every set $A$:

1. *Modularity.* Every join of robust knowledges is robust.
2. *Existence.* There is a greatest robust knowledge $K_A$. It is the join of the robust knowledges and the greatest fixed point of $\hat V$, which is monotone.
3. *Elimination.* $K_A \le V(y)$ for every global knowledge $y$.
4. *Introduction.* If $z \le V(y)$ for every global knowledge $y$, then $z \le K_A$. Hence $K_A = \bigwedge \{V(y) \mid y \text{ global}\}$: what is known is what is valid at every knowledge that knows it.
5. *Coinduction.* If $x \le V(y)$ for every global knowledge $y$ above $x$, then $x \le K_A$.
6. *Consistency.* If $K_A$ is admissible, it is the least global knowledge and $K_A \le V(K_A)$.

*Proof.* (1) Let the $x_i$ be robust and $y \in A$ above their join. Then $y$ is above each $x_i$, so $x_i \le V(y)$ for each $i$, so the join is below $V(y)$. No law of $V$ was used. (2) $\hat V$ is monotone because $x$ occurs in it only as a lower bound: a larger $x$ leaves fewer $y$ to take the meet over. Its post-fixed points are the robust knowledges, so its greatest fixed point is their join. (3) $K_A$ is robust. (4) $z \le \hat V(K_A) = K_A$. (5) $x \vee K_A \le \hat V(x \vee K_A)$ by the hypothesis and (3), so $x \vee K_A \le K_A$. (6) is (3) at $y = K_A$. $\qquad\blacksquare$

Three remarks on the definition.

*A parameter in place of the unknown.* In $\hat V$ the knowledge that is being defined occurs only as a lower bound of the knowledge that $V$ mentions. However $V$ uses its argument, positively, negatively, or both at once, the unknown itself occurs positively. This is the content of the slogan that a parameter turns negative occurrences into positive ones. It is not the recipe "replace the negative occurrences by a parameter $G$, solve the now monotone equation in $X$, then find $G = X_G$": the last step asks for a fixed point of an antitone map, and there is none in general. *All* occurrences are replaced, nothing is solved for a fixed $G$, and the unknown returns only as the bound $X \le G$. §1.5 shows that replacing all occurrences is also strictly better.

*Necessity.* Order the knowledges by extension and read them as the worlds of a Kripke frame. Then $\hat V(x)$ is "$V$ necessarily": valid at every admissible world that extends $x$. With every knowledge admissible, $\hat V$ is the greatest monotone map below $V$ (the monotone envelope of `docs/positive-recursion-and-wp-inside-invariants.md`, §5): $V \mapsto \hat V$ is the coreflection of all maps onto the monotone ones, and $K_L$ is the greatest fixed point of the coreflection.

*Parametricity.* By (3) and (4), a claim is known among $A$ exactly when it can be justified against a global knowledge about which nothing is assumed except that it is global. A proof of a claim treats the stored claims abstractly: it may use them only in the ways that every global knowledge supports. What those ways are is decided by $V$ and by $A$; for the generated class they are the properties that $V$ and meets preserve (§1.2).

The notion of a robust post-fixed point and the observation that it has a Tarski theorem without monotonicity are from the concluding section of the paper on relation transition systems, which leaves the connection for future work; the technical report on parametric bisimulations expresses consistency as a post-fixed point of a monotone function and takes its greatest fixed point (§3). The statement over a lattice with a class of admissible knowledges, the characterization (4), and what follows are worked out here.

**Proposition 4 (admissibility).** Let $S \subseteq L$ be closed under arbitrary meets and suppose $V(y) \in S$ for every $y \in A$. Then $K_A \in S$. In particular, if $A$ is closed under meets and $V$ maps $A$ into $A$, then $K_A$ is admissible, hence consistent.

*Proof.* $K_A = \hat V(K_A)$ is a meet of values of $V$ at admissible knowledges. $\qquad\blacksquare$

The class $A$ is the interface between the two sides of the definition. A proof of a claim knows of the knowledge it is proved against only that it is global, so the more $A$ says the more can be proved; and $A$ must hold of $K_A$ for the claims of $K_A$ to be used at $K_A$. $K_A$ grows when $A$ shrinks. Proposition 4 says how small $A$ can be made, and there is a least choice: the generated class $D$ of §1.2, the least class that is closed under meets and under $V$.

**The generated class.** For $A = D$ the greatest robust knowledge is what is known, $K_D = K$, and the global knowledges among $D$ are exactly the generated ones. *Optimality:* for every class $A$ that is closed under meets and under $V$, $K_A \le K$; in particular $K_L \le K$.

*Proof.* Such a class contains $D$, by Theorem 1(5). So $K_A$, which is valid at every admissible knowledge above it, is valid at every generated knowledge above it, and $K_A \le K$ by Theorem 1(3). $K$ is robust among $D$ by Theorem 1(2), so $K \le K_D$, and $K_D \le K$ by optimality. Every generated knowledge is above $K = K_D$ by Theorem 1(1), so it is global among $D$. $\qquad\blacksquare$

So there are two extreme choices. With every knowledge admissible, a proof of a claim knows nothing of the knowledge it is proved against except that it contains what is known; this is the choice of relation transition systems. With the generated class, a proof also knows everything that $V$ and meets preserve, the knowledge is the greatest that Proposition 4 can justify, and no side condition remains: this is the derivability of Nola, whose model is literally $D$ and $\bigwedge D$ (§3). Optimality says that the second choice loses nothing against any class in between. **The rest of this note uses the generated class**: what is known is $K$ of §1.2, which is defined with no robust form, and the properties that a model wants of a knowledge (in Part 2: that it fits at a rank) are obtained by the induction of Theorem 1(5) and are not part of the definition.

Everything in §1.2 to §1.4 but Theorem 1(7) holds for every validity, and it is the part of the core of the package that is about self-reference (`Model/Knowledge/`). A statement that assumes a variance, a stratification or a measure is a library derived from it (Theorem 1(7), §1.5 to §1.7).

### 1.5 The regimes

Each regime says what knowledge at a cut is for a validity with a variance. A cut $u$ is **closed** when $V(u) \le u$.

**Proposition 5 (the regimes).**

1. *Positive.* Let $V$ be monotone. Then $K_u$ is the greatest consistent knowledge below $u$, and it grows with $u$. At a closed cut it is a fixed point, the greatest one below $u$. At the two extreme closed cuts it is the two extreme fixed points: $K_\top = \nu V$ and $K_{\mu V} = \mu V$. And $\mu V = \bigwedge\{K_u \mid V(u) \le u\}$: the least solution is what is known in every closed world. With every knowledge admissible, robust is the same as consistent and $K_L = \nu V$. For any $V$, if $V(K) \le V(y)$ for every generated $y$ (monotonicity on the global knowledges), then $K = V(K)$; and so is $K_A$, for any class $A$, if it is admissible and $V(K_A) \le V(y)$ for every global $y$ among $A$.
2. *Negative.* Let $V$ be antitone. Then $K_u = V(u) \wedge u$: what passes the cut, within the cut. In the open world it is $V(\top)$, what is valid at every knowledge, and so it is with every knowledge admissible. At the cut $V(t)$ of what passes a set $t$ of tests: if $V(t)$ is consistent then $K_{V(t)} = V(t)$, and if moreover $t \le V(t)$ it is a fixed point of $V$.
3. *Mixed.* Let $V(x) = W(x,x)$ with $W$ monotone in its first argument and antitone in its second. Then the greatest fixed point of the *polarized approximation* $x \mapsto W(x,\top)$ is below $K$ and below $K_L$, and it can be strictly below.

*Proof.* (1) If $x \le u$ is consistent and $y \ge x$, then $x \le V(x) \le V(y \wedge u)$; so $x \le K_u$ by Theorem 2(2), and $K_u$ is consistent and below $u$ by Theorem 2(1). For $u \le u'$, $K_u$ is consistent and below $u'$, so $K_u \le K_{u'}$. If $u$ is closed, $V(K_u)$ is consistent, since $V$ is monotone, and below $V(u) \le u$; so $V(K_u) \le K_u$, and $K_u = V(K_u)$ by Theorem 2(5). $K_\top = \nu V$ by Theorem 2(4) and Theorem 1(7), and $K_{\mu V} = \mu V$ by Theorem 2(3). Every $K_u$ at a closed cut is a fixed point, so $\mu V$ is below it, and $\mu V$ is one of them. With every knowledge admissible, $\hat V = V$. For the last statement, $K \le V(K)$ by elimination and $V(K) \le K$ by introduction (Theorem 1(2), (4)), and so for $K_A$ (Theorem 3(6), (4)). (2) $V(\top) \le V(y)$ for every $y$, so $V(\top) \le K$ by introduction; and $K \le V(\top)$ by elimination, since $\top$ is generated, as the empty meet. With every knowledge admissible the robust form is constant, $\hat V(x) = V(\top)$, so $K_L = V(\top)$ too. $V_u$ is antitone, so $K_u = V_u(\top) = V(u) \wedge u$. At $u = V(t)$, if $V(t) \le V(V(t))$, this is $V(t)$; if moreover $t \le V(t)$, then $V(V(t)) \le V(t)$. (3) Let $g$ be that fixed point and $y \ge g$. Then $g = W(g,\top) \le W(y,\top) \le W(y,y)$. So $g$ is robust among all knowledges, hence below $K_L$, and it is below $K$ by coinduction (Theorem 1(3)). For strictness take the subsets of $\{a,b\}$ and let $W(x,y)$ contain $a$ when $b \in y$ implies $b \in x$, and never contain $b$. Then $V(x) = \{a\}$ for every $x$, so $K = K_L = \{a\}$, while $W(x,\top)$ contains $a$ only if $b\in x$, and its greatest fixed point is empty. $\qquad\blacksquare$

So the classical ways of solving $x = V(x)$ are knowledge at particular cuts. Knaster–Tarski is the positive regime at the open world and at the least closed cut, and nothing is lost there. The anchored fixed point of note 3, which selects an exact solution $d = V(d) = V(t)$ above a set $t$ of tests, is the negative regime at the cut of the tests: $d$ is anchored by $t$ exactly when $t \le d$, $V(t)$ is consistent and $d = K_{V(t)}$. In the open world the negative regime gives only $V(\top)$, which is of no use; the cut is what was missing. What a regime adds to Theorem 2 is the choice of the cut, the proof that the cut is closed or that the tests anchor it, and the proof principle of the regime (induction for the least fixed point, coinduction below the cut for a positive one). A regime assumes a variance, so it is a library and not part of the core.

For mixed self-reference (3) says that the obvious alternative is worse. The polarized approximation is what one gets by replacing only the negative occurrence, since $\bigwedge_{y \ge x} W(x,y) = W(x,\top)$; it assumes that the negative occurrence knows everything, where the robust form lets the positive occurrence know the same things. In general $K$ is not a fixed point of $V$ (the two claims of §1.2): a claim that is valid at $K$ and not at the global knowledges above it is not known.

### 1.6 Strata

Suppose the knowledge has two components, $L = L_1 \times L_2$, and validity is *triangular*: $V(y_1,y_2) = (V_1(y_1),\ V_2(y_1,y_2))$, the first component does not mention the second. There are two ways to proceed. The *flat* one takes what is known for $V$ on the product. The *stratified* one closes the first component first and takes the second at it:

$$
K_1 = \text{what is known for } V_1, \qquad K_2 = \text{what is known for } V_2(K_1,\,\cdot\,) .
$$

**Theorem 6 (strata).** Let admissibility on the product be componentwise and what is known be taken among the admissible knowledges (§1.4), with $K_1$ and $K_2$ admissible and $\top$ admissible in $L_2$. Then $(K_1,K_2)$ is consistent for $V$; the first component of the flat knowledge is $K_1$; and its second component is below $K_2$, strictly in general.

*Proof.* Consistency is that of each component. A flat robust pair $(x_1,x_2)$ gives a robust $x_1$ for $V_1$ (extend by $\top$), and $(K_1,\bot)$ is robust for $V$; so the first components agree. For the second, if $(x_1,x_2)$ is flat-robust and $y_2 \ge x_2$ is admissible, then $(K_1,y_2) \ge (x_1,x_2)$, so $x_2 \le V_2(K_1,y_2)$: $x_2$ is robust for $V_2(K_1,\cdot)$. For strictness take $L_1 = L_2 = \{0,1\}$, $V_1 = 0$ and $V_2(y_1,y_2) = \neg y_1$. Stratified, $K_1 = 0$ and $K_2 = 1$. Flat, the second component must be below $V_2(1,y_2) = 0$. $\qquad\blacksquare$

The flat construction quantifies over the knowledges above *all* components; the stratified one quantifies only over the component being defined and uses the lower one as it is. A lower stratum is known exactly, not robustly.

Theorem 6 compares the two for componentwise classes, such as every knowledge being admissible. For the generated classes both knowledges are consistent, with no hypothesis, and neither contains the other in general: the class that the product generates passes through approximations of the lower component, and the higher validity may hold of more, or of less, at an approximation than at the lower knowledge itself. What the stratified knowledge has in every case is what a tower of levels needs. A level is closed without reference to the levels above it, and a higher level may use every fact about the knowledge of a lower level, not only the facts that hold at all of its approximations.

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

A rank mentions the ranks below it in any way and exactly, and itself in any way and robustly. This is the sense in which the technique composes with a stratified model: the stratification is not replaced, it is what keeps the quantifier of §1.2 confined to one stratum. With a cut at every rank, itself a function of the knowledge of the ranks below, $K_r$ is knowledge at the cut of rank $r$; it is consistent at every rank for any validities and any cuts, and it is below its cut. In the tower, recursion on the rank also builds the propositions themselves, which are the lattice on which knowledge is defined. That recursion is not a case of knowledge, and the first row of the table relates the two.

### 1.7 Closing: a measure and a guard

A knowledge is used by unfolding its claims. Outside the proofs of claims the knowledge is $K$, or $K_u$, and each of its claims unfolds, by consistency. Inside a proof of a claim it is not: the proof is given at every global knowledge $G$ (Theorem 1(3), (4), Theorem 2(2)), and a claim of $G$ that the proof finds does not unfold, because elimination is for what is known and the proof is not at what is known. Since $\top$ is global, the proof must in particular hold where every claim is $\top$, and there a claim found gives nothing. There are two ways to let a proof of a claim use the claims of the knowledge that it is proved against. A **measure** is order theory, and it belongs to the model. A **guard** is a step of a program, and it is what the program logic adds.

**A measure.** Let $\prec$ be a well-founded order on the claims and $T_y(c)$ a judgment of the claim $c$ in the world of the knowledge $y$, any map: in §2.1 a masked update, in §2.2 the total weakest precondition. The *measured validity* is

$$
V(y)(c) \;=\; \Bigl(\,\forall c' \prec c.\ y(c') \le T_y(c')\,\Bigr) \Rightarrow T_y(c) ,
$$

the claim holds its judgment under the hypothesis that the claims below it entail theirs.

**Theorem 7 (inductive closing).** If $\prec$ is well founded and $y$ is consistent for the measured validity, then $y(c) \le T_y(c)$ for every claim $c$. No law of $T$ is used. In particular $K_u(c) \le T_{K_u}(c)$ at every cut $u$.

*Proof.* Induction on $\prec$; the second statement is the first with Theorem 2(1). $\qquad\blacksquare$

A proof of the claim $c$ may assume of the global knowledge it is at that the claims below $c$ entail their judgments, so it may use them, and Theorem 7 discharges the assumption at what is known.

**A guard.** Let $P$ be a second complete lattice, of *families of configurations*, and let a plain judgment be a greatest fixed point $\nu F_0$ of a monotone step $F_0 : P \to P$. A judgment *relative to* a knowledge $x$ has, besides the plain steps, the moves that $x$ **licenses**: for the knowledge of §2.2 the move "run the code of a claim that you hold". It is the greatest fixed point of a larger monotone step $F_x \ge F_{0}$ (in general both depend on $x$, since the knowledge also fixes what the stored propositions mean). Validity is defined through the relative judgment: $V(x) = \mathrm{val}_x(\nu F_x)$, where $\mathrm{val}_x(w)$ is the knowledge of the claims whose code takes a *plain step* into the family $w$.

**Theorem 8 (coinductive closing).** Write $\nu F[g]$ for the judgment of a step $F$ that may assume the family $g$ after a step (parameterized coinduction; $\nu F[\bot] = \nu F$). Suppose the *licence law* holds at $x$: if every claim of $x$ takes a plain step into $\nu F_x$, then one step of the relative judgment from itself is a plain judgment that may assume the relative one, $F_x(\nu F_x) \le \nu F_0[g]$ for every $g \ge \nu F_x$. Then for a consistent $x$ the relative judgment is the plain one, $\nu F_x = \nu F_{0}$, and every claim of $x$ takes a plain step into the plain judgment.

*Proof.* By consistency the premise of the licence law holds, so $\nu F_x = F_x(\nu F_x) \le \nu F_0[g]$ for every $g \ge \nu F_x$. A family that is below $\nu F_0[g]$ for every $g$ that contains it is below $\nu F_0$ (accumulation of hypotheses). $\qquad\blacksquare$

Theorem 8 is the case $\rho = \mathrm{id}$ of a simulation theorem: for a left adjoint $\rho$ from the lattice of one judgment to that of another, if $\rho(F_1(\nu F_1)) \le \nu F_2[g]$ for every $g \ge \rho(\nu F_1)$, then $\rho(\nu F_1) \le \nu F_2$. It holds also when the two judgments are taken up to a closure (bind, weakening, updates), as the judgments of a program logic are, and the closure of the source need not be compatible with its step. With $\rho$ a change of world (frame the handles of a library, enlarge the domain of the names) it is **linking**: the hypothesis says that every operation of an interface, called from the client's judgment, is implemented by a judgment over the larger world that may continue as the client. So the interface of a library and the licence of a knowledge are discharged by one theorem. Its simplest case is the one in which a licensed move is exactly one plain step, $F_x(\nu F_x) \le F_0(\nu F_x)$.

The content of Theorem 8 is in its two hypotheses. The licence law is a property of the program logic (a licensed move under an evaluation context is replaced by the plain step of the claim, followed by the context; §2.2). The plain step in $\mathrm{val}$ is the **guard**. Without it validity would be $x \mapsto$ "the claims whose code is in $\nu F_x$", and every knowledge would be consistent, since a claim that one holds is run by its own licence. The guard is what makes the circular justification "a stored claim is fine because running it leads to code that is fine relative to the stored claims" sound, and it is sound because the judgment is a *greatest* fixed point.

For a judgment that is a least fixed point (total correctness) there is no such closing, and there must not be: a program that stores in a cell a function that calls the content of the cell, and then calls it, has a consistent knowledge and does not terminate (Landin's knot). The licence is then replaced by the hypothesis of the measured validity, and the guard by the measure (Theorem 7).

The two theorems are the two halves of one statement: **the guard is the coinductive closing, and a measure is the inductive closing**. The order constrains which stored code the code of a claim *runs*. It does not constrain what the claim mentions, opens or stores: that is still governed by the knowledge. The two are in different parts. A measure needs no step; it is a regime, in the model. A guard is a step; Theorem 8 is in the core of the program logic, with the judgment, and the model, which has no step, cannot have it (§2.1).

### 1.8 Static and dynamic knowledge

The knowledge of this note is *static*: an element of a lattice fixed before any proof, like the interface of a library or the signature of a development. A knowledge can also grow during execution and be recorded in ghost state. The pattern is the same, with allocation in place of the quantifier:

| | knowledge | consistency | extension | closing |
|---|---|---|---|---|
| static | $x \in L$ | $x \le V(x)$ | modularity, Theorem 3(1) | Theorems 7 and 8 |
| dynamic | the persistent tokens handed out so far | an invariant: each token's promise is kept | allocation of a new token | from the empty set of tokens |

Invariants are the first example: `inv N P` is a piece of knowledge, world satisfaction is the consistency of the registry, allocation extends it, and adequacy closes it from the empty registry. The two kinds combine: a token may name a claim of a static knowledge.

## 2. In a separation logic without later

The setting is the prototype of `no-step-index/` (its `README.md`; paths below are relative to `no-step-index/NoStepIndex/`): a separation logic whose later modality is trivial, with invariants over a *stratified* world, or over a world with no ranks (§2.3). World satisfaction, masked updates $\mathsf{fupd}_{S,d}$ and the weakest precondition $\mathsf{pwp}_{S,d}\,J\ldots$ are parameterized by a domain $S$ of invariant names, a **decoder** $d$ from the labels of invariants to propositions, and an *interface* $J$ of operations that are linked later.

### 2.1 Self-reference in the model, and where it stops

*Where the self-reference is not monotone.* An invariant of rank $r$ may hold a name of rank $r$, and the meaning of the name may speak of the invariants of rank $r$, the one that holds it included. It is then an equation on the decoder: the meaning of the name is a proposition at the decoder that this meaning defines. A masked update takes world satisfaction and gives it back, so it uses the decoder on both sides: it is neither monotone nor antitone in its world (`Examples/Model/Labels/WorldUpdate.lean`). An invariant that stores code stores a proposition about the weakest precondition of that code, which is built from such updates: opening an invariant gives its decoded body and closing it asks for the body back. So the equation "the body is the update, or the weakest precondition, at the decoder that this body defines" is of mixed variance. In this logic there is no solution to hope for in general: a proposition equivalent to the persistent statement that it implies falsity does not exist (`no_negative_fixpoint`).

*In the logic.* A knowledge is a family $G : C \to \mathit{Prop}$ over a type $C$ of claims, ordered by pointwise entailment, and a validity $V$ is any map on such families. What is known, $\mathsf{known}\,V$, and what is known at a cut, $\mathsf{knownAt}\,u\,V$, are the constructions of §1.2 and §1.3, and their rules are entailments. What is known has two rules, converse to each other,

$$
\mathsf{known}\,V\,c \;\dashv\vdash\; \forall G.\ \ulcorner G \text{ global} \urcorner \rightarrow V\,G\,c ,
$$

elimination at $\mathsf{known}\,V$ itself with no side condition, and coinduction for a family of claims, each proved at the global knowledges that contain the family. At a cut, $\mathsf{knownAt}\,u\,V\,c \vdash u\,c$ and $\mathsf{knownAt}\,u\,V\,c \vdash V\,(\mathsf{knownAt}\,u\,V)\,c$, with coinduction at the global knowledges of the closed world, completeness, the open world and exactness (Theorem 2). For a monotone validity the regime of Proposition 5(1) holds as entailments: a closed cut gives an exact solution, the open world the greatest fixed point and the least closed cut the least one.

*Storage at the rank that it speaks of.* Knowledge and the tower are independent theories: neither `Model/Knowledge/` nor `Model/Tower/` imports the other. They meet in one induction, in `Model/Combined/Support.lean`. In the model of note 1 a proposition *fits at* a rank $b$ when it observes only the world below $b$, the base and the ghost state of the ranks below $b$, and what fits at $\mathrm{succ}\ r$ can be the meaning of a name of rank $r$, which ghost state of rank $r$ holds. This is the only place where the tower enters, and it enters as a property, not as a parameter. The knowledges that fit at $b$ are closed under meets. So, for any validity that maps the knowledges that fit at $b$ to knowledges that fit at $b$, every global knowledge fits at $b$ by the induction of Theorem 1(5), and what is known is one of them (`fits_generated`, `fits_known`). The same holds at a cut that fits at $b$, since the meet of two knowledges that fit fits (`fits_knownAt`). This is the sixth rule of the theory, **storage**. At $b = \mathrm{succ}\ r$, what is known is the meaning of a name of rank $r$, while its validity speaks of the ghost state of rank $r$. More generally, let a name of rank $r$ mean a body that reads the knowledge and that fits at $\mathrm{succ}\ r$ when the knowledge does. The body at what is known is then stored in two ways: as the meaning of the name, at rank $r$, and natively at $\mathrm{succ}\ r$, where it fits (`two_routes`). The name may be held by any library of ghost state, saved propositions as well as invariants, and the validity may speak of the ghost state of rank $r$ of every library, the invariants of rank $r$ among it. This is the impredicativity that the model has, for every validity that preserves fitting, and it mentions no program. With the invariance of Theorem 1(6), the same induction compares two validities: if one of them preserves fitting at $b$ and they agree at the knowledges that fit at $b$, they know the same (`same_on_support`). A definition may be changed where no global knowledge sees the change.

*What the model gives without a step* (`Examples/Model/Knowledge/StoredUpdate.lean`). Let $b = \mathrm{succ}\ r$, and let the validity of a claim be a masked update over the names of rank below $b$, at the decoder that reads the labels of rank $r$ by the knowledge, with every invariant of rank $r$ in its mask. The validity is of mixed variance, and no variance of it is used. Three things hold.

1. *It can be stored.* The validity preserves fitting at $b$, so what is known fits at $b$, and an invariant of rank $r$ holds a stored update that opens the invariants of rank $r$, that one included.
2. *Whoever takes it out can run it.* Outside the proofs of claims the decoder is the one of what is known. A client opens the invariant, takes the claim, unfolds it by elimination at what is known, and runs the update, which opens the invariant again. There is no condition on the client.
3. *The condition is on the proof that puts it in.* By introduction the update is proved at every global knowledge $G$. It may open any invariant of rank $r$. What it finds under a native label has a fixed meaning and is used freely. What it finds under a label of rank $r$ is some $G\,c'$, which it may keep, move and put back, and may not run: the knowledge at which every claim is $\mathsf{True}$ is global (the empty meet), so what is known is valid there.

A closed instance allocates the invariant from a body proved from its own handle and runs it, and the adequacy of masked updates applies (`StoredUpdate.main`, `StoredUpdate.main_adequate`). The same holds at any cut that fits.

*Where it stops.* One thing cannot be had so: an update stored at rank $r$ whose own proof runs a stored update of rank $r$ that it finds in an invariant, and the update that runs itself first of all.

* *With a measure it can* (`Examples/Model/Knowledge/MeasuredUpdate.lean`). Order the claims by a well-founded relation and take the measured validity of the update (§1.7). The proof of the claim $n+1$ opens a slot of rank $r$, finds there the claim $n$ of the knowledge that it is proved against, runs it by the hypothesis of the measure, and closes the slot with the result; the claim $n$ runs the claim $n-1$ in the same way, down to $0$. Theorem 7 closes it: a known claim entails its update, a client runs the stored update that a slot holds (`MeasuredUpdate.client_nat`), and the stored updates are stored at the rank whose invariants they open.
* *Without a measure it is refused, and it has to be.* An update has no step. A stored update that runs itself is a circular proof with nothing between the assumption and its use; the paradoxes of invariants that are opened without a later are of this kind (§2.5).

So the model gives impredicativity by itself and a closing by a measure. A proof of a claim that runs a stored claim of its own knowledge, at no smaller measure, needs a guard, a step of a program. That is the program logic (§2.2).

### 2.2 Claims

The program logic is a judgment relative to hypotheses and an interface, and Theorem 8 in its general form closes both. The judgment is in the positive regime of §1.5: the stored judgment, what is known for the step of the program, is the judgment itself, and it is knowledge in the open world; the total judgment, a least fixed point of its step, is knowledge at the least closed cut. A judgment over the cut at a rank fits at that rank, since its step preserves fitting and so does its greatest fixed point; the stored judgment is the judgment, so it fits there too. What the program logic adds is the guard, and claims about stored code are where it is used.

*The world of a knowledge.* Fix a type $C$ of **claims**. The claim $c$ is about an expression $e_c$, a mask $E_c$ and a postcondition. A knowledge is a family $G : C \to \mathit{Prop}$; $G(c)$ is what a holder of $c$ holds. The decoder is a function $d_G$ of the knowledge: the body of an invariant mentions $G(c)$ where it would mention the weakest precondition of $e_c$. For a fixed $G$ nothing is circular.

*The licence.* "Run a claim" is a call specification: from $G(c)$, the expression $e_c$ returns values that satisfy the postcondition of $c$. The judgment relative to $G$ is $\mathsf{pwp}_{S,d_G}$ against this licence, joined with the ambient interface $J$.

*Validity.* The claim $c$ is valid at $G$ when $e_c$ takes a step of the program into the judgment relative to $G$:

$$
V(G)(c) \;=\; \mathsf{fupd}_{S,d_G}\ \mathsf{wpPre}_{S,d_G}\bigl(\mathsf{pwp}_{S,d_G}\,(\mathrm{run}_G \cup J)\bigr)(E_c, e_c, \Phi_{G,c}) .
$$

$G$ occurs in the decoder (mixed variance), in the licence and in the postcondition, and Theorem 1 does not care. What is known, $K$, is taken in the open world, among the knowledges that $V$ generates (§1.2), which are the global knowledges. It has the two rules of §2.1, converse to each other:

$$
K(c) \;\dashv\vdash\; \forall G.\ \ulcorner G \text{ global} \urcorner \rightarrow V(G)(c) .
$$

A claim is *established* by a proof against an arbitrary global knowledge. In that proof a claim found in an invariant can be run (the licence) and can be deposited in an invariant again, and nothing else is known of it; a claim established earlier is available because $K \le G$; a family of claims is established together by coinduction on the knowledge, each proof using the others as claims of $G$ (a function that stores itself in the cell that holds it); and whatever validity and meets preserve is known of $G$ by induction.

*Closing.* The licence law of Theorem 8 holds. A run of a claim under an evaluation context takes the plain step of the claim, which consistency provides; the reduct and the context then continue in the relative judgment, which the guarded hypothesis contains (the bind rule with a guarded continuation). So the closing is Theorem 8, and it asks nothing of the ambient interface. Consistency is also an implementation of the licence in the sense of linking, with no handle and no new name, so linking discharges the licence together with the interfaces of libraries. $K$ is consistent (Theorem 1(2)), so

$$
K(c) \;\vdash\; \mathsf{pwp}_{S,d_K}\,J\ (E_c, e_c, \Phi_{K,c}) ,
$$

with no side condition: a claim that is known is a weakest precondition against the ambient interface alone, over the decoder at $K$. Outside the proofs of claims no licence is ever seen: a known claim is run at any coinduction hypotheses and against any interface that contains $J$. With $J = \emptyset$ the judgment is closed and adequacy applies.

*Total correctness.* The claims carry a well-founded order and validity is the measured validity of §1.7 for the total weakest precondition. No interface is involved. A claim that is known is a total weakest precondition by Theorem 7.

*Both closings on one program.* A cell holds a function, and the function $\mathit{fact}_l = \lambda n.\ \mathtt{if}\ n = 0\ \mathtt{then}\ 1\ \mathtt{else}\ n * (!l)\,(n-1)$ calls whatever the cell holds: Landin's knot, computing the factorial. A claim is a pair $(f,n)$, about the call $f\,n$, with the postcondition that the result is $n!$; the cell holds a function together with its claims at every argument. The claim $(\mathit{fact}_l, n)$ is established with no induction on $n$. Against a global knowledge $G$, after the beta step, the proof reads the cell, finds some $f'$ with the claims $G(f',m)$, runs the claim $(f', n-1)$ by the licence, and multiplies. The recursive call is not a claim that was established before: it is a claim of the knowledge that the proof is parametric in, and all the proof does with it is run it. The guard makes this sound, and the program that stores $\mathit{fact}_l$ in a fresh cell and calls the content of the cell at $5$ returns $120$ if it returns (`KnotFactorial.main_result`). The function $\lambda n.\ (!l)\,n$ has the same claims by the same proof; that is partial correctness. For total correctness the same claims are ordered by their argument, the same proof uses the hypothesis that the claims below run where it used the licence, and the program terminates (`KnotFactorial.main_total`). The order is what excludes $\lambda n.\ (!l)\,n$, which runs the claim at its own argument. In both proofs the induction, or the coinduction, is in the closing and not in the proof of the claim.

### 2.3 With the stratified model

Storage (§2.1) applies to claims, and this is where claims meet the tower (`ProgramLogic/Combined/Claims.lean`). The validity of §2.2 over the cut at $b$ (the invariant names of rank below $b$) maps the knowledges that fit at $b$ to knowledges that fit at $b$, for claims whose masks lie below $b$ and whose decoder and postconditions fit at $b$ at every knowledge that fits. So every global knowledge fits at $b$, and so does what is known (`Claims.AtLevel.fits_valid`, `Claims.AtLevel.fits_global`, `Claims.AtLevel.fits_known`):

* what is known at the level $\mathrm{succ}\ r$ is stored in invariants of rank $r$, and its weakest preconditions open the invariants of rank $r$: a claim is stored at the rank that it opens, which neither native storage nor a floor can do;
* levels are strata in the sense of §1.6: the knowledge of a level is closed before a higher level uses it, and the higher level uses it exactly. A claim that is known at a level is a weakest precondition in every larger world (a larger cut, at a decoder that agrees below the smaller one), against every interface, with no quantification and no licence; so it is a claim of every family of claims over such a world, and the theorems of the lower level apply as they are.

*Two levels.* A low cell of rank $r$ holds tasks of the level $\mathrm{succ}\ r$, and a high cell of rank $\mathrm{succ}\ r$ holds tasks of the level $\mathrm{succ}\,(\mathrm{succ}\ r)$ (`Examples/ProgramLogic/Knowledge/TwoLevels.lean`). The decoder of the high level reads the low cells by the knowledge $K_1$ of the low level, a constant, and the high cells by the knowledge $G_2$ that a proof is parametric in. The validity of the pair is triangular and $(K_1,K_2)$ is its stratified knowledge. A proof of the high level runs the content of the low cell as a closed specification, at every $G_2$, and stores tasks into the low cell by the theorems of the low level; of the content of the high cell it knows only that it can be run. A task that runs the low cell and then the high cell, stored in the high cell, is a knot of the high level over a knot of the low level, and the program is safe from the empty heap (`TwoLevels.main2_safe`). With one knowledge for both cells, the content of the low cell would be known only through the licence, and the theorems of the low level would be about another knowledge.

*Claims need no tower.* The judgment and the claims are stated over any separation logic with a registry of invariants, and the registry has a model with no ranks (`Model/Inv/Flat.lean`): a base resource and a cell for every name, with labels of a type given before the propositions. Labels are first-order there, so an invariant holds only what the decoder gives a label. That is enough for claims. A callback that puts itself in a cell and runs the previous occupant is proved once, by knowledge alone, against an interface that asks for the equation of the decoder at the label of a cell only at the generated knowledges (`Examples/ProgramLogic/Foundations/Callback.lean`). On the flat world the label of a cell is its location and the decoder is the body of the cell, so the equation holds by definition, and the program that runs the callback is safe from the empty heap (`CallbackFlat.demo_safe`). It is not enough for a proposition chosen by a client, which an invariant holds only if the decoder already gives it to a label.

*What the ranks are for.* In the tower the rank of a stored judgment does two jobs. One is native storage: a rank stores, uncoded, every proposition that fits at it, and besides those only the meanings of its names (`storable_iff`), which gives saved propositions, exact unfolding and libraries that are generic in a proposition of their client. The other is ordering a stored judgment below the invariants it opens. The knowledge replaces the second job, for claims, and does not touch the first. Fitting is what lets claims *coexist* with native storage and floors over one decoder. The proof of the callback holds on the tower as it is (`Examples/ProgramLogic/Foundations/CallbackTower.lean`): the decoder reads the knowledge at a cell of rank $r$ through a floor at $\mathrm{succ}\ r$, every generated knowledge fits there, and so the floor changes nothing where the interface asks (`CallbackTower.read_supported`, `CallbackTower.realizes`). A client then chooses any proposition $P$ that fits at $\mathrm{succ}\ r$ and keeps it next to a task in an invariant of rank $\mathrm{succ}\ r$; it opens the invariant, puts $P$ back and runs the task (`CallbackTower.outer_run`), and the proof of the callback never sees $P$. At rank $0$ the decoder with no floor selects the same tasks, by `same_on_support` (`CallbackDecoder.same_tasks`).

### 2.4 The devices of the prototype, in one table

Every device by which a resource of the prototype refers to code or to itself is a choice of knowledge, a validity, a way to obtain a consistent knowledge, and a closing.

| device | the knowledge | validity | variance | how a consistent knowledge is obtained | closing |
|---|---|---|---|---|---|
| coinduction hypotheses of the judgment (`gwp … r g`) | configurations assumed to be in the judgment | one step of the program | monotone | parameterized greatest fixed point; accumulation | the step: a hypothesis is released by a step |
| interface (`Iface`, `CallSpec`) | operations implemented elsewhere | each operation takes a step into the client's judgment (`CallSpec.Impl`) | monotone | any implementation; unions of implementations | Theorem 8 under a change of world: linking (`pwp_link`) |
| tokens (`tok`, `fnTok`) | a ghost table of code, growing at run time | the table's invariant holds the judgment of each entry, against the table's interface | monotone | registration | linking of the table |
| invariants | the registry of names and labels, growing at run time | world satisfaction | (dynamic) | allocation | adequacy, from the empty registry |
| recursive blocks of labels (`SubBlock`) | the interpretation of the names of one rank | the block's operator | monotone | least or greatest fixed point, exact | none needed: adequacy holds at every decoder |
| native storage, floor | none: the rank | | only lower ranks | recursion on the rank, exact | none |
| contracts (note 3) | a set of contracts, which are also the tests | passing every test | antitone | anchored fixed point, exact | none |
| **claims** | a family $C \to \mathit{Prop}$ | a step into the judgment over the decoder at the knowledge, against its licence | mixed | what is known (§1.2), the inclusion only | Theorem 8 at the identity (the guard), or a measure |

The first four rows are the positive regime of Proposition 5 and its dynamic form (§1.8). The fifth is the positive regime inside the logic, at a cut: a block is interpreted at any cut that its operator maps into itself and that fits, and its least and greatest interpretations are those at the least closed cut and in the open world. It uses both theories: its contract is a property of the tower (`Model/Labels/Block.lean`) and its interpretations are knowledge at a cut (`Model/Combined/Block.lean`). The sixth is recursion on the rank, which knowledge does not cover, because it builds the propositions on which knowledge is defined (§1.6); it is stratification alone. The seventh is the negative regime at the cut of the tests (Proposition 5(2)). The last is the general case, in the open world; it needs no tower, and with one it is stored at the rank that it opens (§2.3). The rows that need a closing share one theorem of the program logic: the interface of a library, the interface of a table of tokens and the licence of a knowledge are removed by Theorem 8 in its general form (§1.7), and each of them is a statement of the form "every extra move is implemented by a step into the client's judgment". The last row may instead be closed by a measure, which is the model's. What the knowledge of claims adds to an interface is that the *world* depends on it too, which is why its consistency cannot be had from Knaster–Tarski.

### 2.5 What is given up

* Only the inclusion $K \le V(K)$ holds. A claim that is valid at $K$ and not robustly is not known. An exact solution needs a regime and a cut.
* A cut is a choice. Knowledges at different cuts need not combine (§1.3); the open world is the cut that every client shares.
* The claims are indices of a first-order type fixed with the decoder, as the labels are. This is a closed world of specifications: one shape per constructor of $C$, or, in the formula language of §3, what a formula over a fixed type of binder codes expresses; a table of propositions cannot contain every proposition.
* A proof of a claim is parametric in the knowledge, so every lemma it uses about the invariants that hold claims is stated at an arbitrary global knowledge. Lemmas about code that does not touch such invariants are not affected.
* The licence is for running code. A claim about a view shift has an elimination at $K$ and a closing by a measure (§2.1), and no closing by a guard: an update has no step. So a parametric proof can apply a stored view shift of its own knowledge only below it in a well-founded order; the known paradoxes of invariants that are opened without a later are of this kind.
* For total correctness the stored code that a claim runs must decrease a measure. What it opens and stores is not constrained.

### 2.6 What is fundamental and what is derived

The theory has two parts, a model and a program logic, and the theory of self-reference is in the model.

*The model: stratification and knowledge at a cut.* Stratification says where a stored proposition lives. What is stored has a lower rank, its meaning is defined by recursion on the rank, and no equation is solved. Knowledge at a cut says what a proposition means that refers to itself at its own rank. For any validity and any cut there is a consistent knowledge inside the cut, and every consistent knowledge is one; a claim of it is introduced by a proof that is parametric in the knowledge and eliminated by unfolding; and what is known at a cut that fits is stored at the rank that it speaks of (Theorem 2, §2.1). Neither replaces the other. Knowledge does not say where a proposition lives, and stratification gives no meaning to a definition that mentions itself at its own rank (§2.1). The two are independent, and each is of use alone: stratification stores a proposition that a client chooses, and then the receipt of that storage one rank up, with no knowledge (`Examples/Model/Foundations/Storage.lean`); knowledge selects what is known of claims that have no exact solution, and closes a callback that stores itself, with no tower (`Examples/Model/Foundations/TwoClaims.lean`, §2.3). They meet in one induction, storage (§2.1). Knowledge at a cut is the impredicativity of the prototype, the tower is where it is stored, and both are in the model: a stored update opens the invariant that stores it, and no program is involved (§2.1). Knowledge adds no primitive to the order base: what is known is the meet of an inductively defined class, and the cut is one more parameter.

*The exact solutions are regimes of knowledge at a cut, and they are libraries.* Each assumes a variance, a stratification or a measure, and each is derived from knowledge at a cut: defined from it where that costs its clients nothing, and characterized by a theorem otherwise.

* A *block of labels* is defined at a cut: at each rank, what is known for its operator in the world closed at a cut that the operator maps into itself and that fits. Its greatest interpretation is the open world and its least the least closed cut. Storage and exact unfolding are proved once for every such cut, and the definitions by least and greatest fixed points are theorems.
* An *anchored fixed point* stays the three conditions of note 3 on a partial order, because clients use them on partial orders that are not given as complete lattices. It is characterized as what is known at the cut of what passes its tests.
* *Strata* are knowledge by recursion on the rank, also with a cut at every rank (§1.6).
* A *measure* is a validity that guards each claim by the claims below it, and Theorem 7 is its closing, at any cut.
* The *stored judgment* is defined as what is known for the step of the program; it is the judgment, and knowledge in the open world. The *total judgment* stays a least fixed point, defined with the judgment, and it is characterized as knowledge at the least closed cut of its step.

*The program logic: the monotone regime with a guard.* The judgment relative to assumptions (hypotheses and an interface) is a greatest fixed point of a monotone step, taken by parameterized coinduction. In the terms of §1.5 it is the positive regime: the judgment is knowledge in the open world of its step, and the total judgment knowledge at the least closed cut of its step (§2.2). It is not a second theory of self-reference. What the program logic adds is the guard: Theorem 8, which lets a proof of a claim run a claim of the knowledge that it is proved against after a step, and which discharges in one statement the hypotheses of the judgment, the interfaces of libraries and the licence of a knowledge. The model cannot have it, because the model has no step (§2.1).

*What it costs.* Two arguments speak for the other design: a block built beside the theory, because building it on knowledge adds a quantifier over knowledges, and an anchored fixed point kept beside it, because for an antitone validity what is known is only $V(\top)$. The second argument is about the open world, and the cut answers it; the structure of an anchored fixed point is not redefined, so it costs nothing. The first cost is real and small. The least and the greatest interpretation of a block do not unfold to least and greatest fixed points by definition: they unfold to a quantifier over generated knowledges, and the definitions by least and greatest fixed points are theorems. No client unfolds them. What is gained is one proof of storage and one of unfolding for every closed cut that fits, and a third kind of interpretation, at any such cut.

*The layout.* The package is divided in the same way. Its *core* is the directories that every library is built from: in the model the order base, the logic, the tower, ghost state (ownership at a rank, names, labels and their decoder) and knowledge at a cut; in the program logic coinduction up to a closure with the closing theorem, the judgment and levels. Knowledge at a cut is the part of the core that is about self-reference. No declaration of it assumes a variance, and it is built on the order base alone. Neither `Model/Knowledge/` nor `Model/Tower/` imports the other, and a module of the library that uses both is in `Model/Combined/` or `ProgramLogic/Combined/`, or in the formula language one layer above them (`ProgramLogic/Formula/`, §3): storage (`Model/Combined/Support.lean`), the interpretations of a block (`Model/Combined/Block.lean`), the tower as an instance of the descent of note 3 (`Model/Combined/Descent.lean`), claims at a level (`ProgramLogic/Combined/Claims.lean`), the stored judgment at a rank (`ProgramLogic/Combined/Stored.lean`), and formulas whose call leaves are claims at a level. The regimes, blocks and contracts are libraries of the model. Saved propositions and invariants are libraries of ghost state, and the core of the program logic is built on the library of invariants, whose registry has a model in the tower (`Model/InvTower/`) and a model with no tower (`Model/Inv/Flat.lean`). The stored judgment, claims, tables of tokens and the formula language are libraries of the program logic. The licence of a knowledge is one definition of the judgment (`ProgramLogic/Judgment/Licence.lean`), the family over the knowledge of the specifications of its members, and it is used both for the claims and for a table of tokens. Tokens and scopes are the dynamic kind of §1.8. They are not what is known for any validity: what is known is one proposition, fixed before the program runs, and a token is allocated by a ghost update for an instance chosen at run time. What they share with the static kind is the licence and its closing; a table of tokens whose handles implement their calls implements its licence.

## 3. Related work

**Relation transition systems** (Hur, Dreyer, Neis, Vafeiadis, "The marriage of bisimulations and Kripke logical relations", POPL 2012) introduce the global knowledge $G$ to make a bisimulation-style proof of the equivalence of higher-order stateful programs compositional. A local knowledge $L$ is a function of $G$; it is *consistent* when, for every global knowledge $G$ that contains $L(G)$, functions related by $L(G)$ beta-reduce to expressions related relative to $G$, where a call of $G$-related functions is an allowed move. Their Lemma 1 (the union of consistent local knowledges is consistent) is Theorem 3(1), their external call is the licence, their beta-reduction is the guard, and their adequacy is Theorem 8 at the least global knowledge. Their heap relations depend on $G$ as our decoder does. The concluding section of the paper names the robust post-fixed point and its Tarski theorem and relates it to Mendler-style recursion. **Parametric bisimulations** (Hur, Neis, Dreyer, Vafeiadis, "A logical step forward in parametric bisimulations", technical report MPI-SWS-2014-003) express consistency as a post-fixed point of a monotone function on local knowledges (their Definition 3 and Lemma 2), so that the greatest consistent local knowledge is its greatest fixed point and proofs about it are incremental; this is the robust form of §1.4. What is different here: the statement is about an arbitrary map on a lattice, with a class of admissible knowledges; the knowledge is a family of propositions of a separation logic and is itself stored in invariants; ownership takes the place of the transition systems of the heap; the stratified model and the knowledge are composed (§1.6, §2.3); and total correctness has its own closing.

**Nola** (Matsushita, Tsukada, "Nola: later-free ghost state for verifying termination in Iris", PLDI 2025) removes the later modality from invariants by storing syntactic formulas, whose interpretation is a parameter of the invariant mechanism. Where the interpretation should mention judgments about itself (their example is an invariant up to semantic equivalence of its content), the paper introduces *magic derivability*: the semantics of formulas and of judgments is parameterized over a *derivability candidate* $\delta$, the set $\mathit{Deriv}$ of candidates is the least set closed under the semantics of judgments and under conjunctions, and the derivability $\mathit{der}$ is the conjunction of all candidates. This is §1.2 exactly: $\mathit{Deriv}$ is the generated class $D$ for the semantics of judgments as the validity, $\mathit{der}$ is $\bigwedge D = K$, their soundness rule is the consistency of Theorem 1(2), and their rule for deducing a judgment at every candidate from its semantics at every candidate is an instance of the induction of Theorem 1(5). The paper remarks that $\mathit{der}$ is the greatest fixed point when the semantics is monotone (Theorem 1(7)). So the global knowledge of relation transition systems and the derivability of Nola are one construction, Theorem 3, at the two extreme classes of admissible knowledges, and the optimality of §1.4 compares them. We learned the canonical class from Nola. What is different here: the judgments are weakest preconditions about stored code, closed by Theorems 7 and 8; storage is native in the stratified model, where a rank stores every proposition that fits at it, with no syntax (§2.1), and what is known at the rank whose invariants it opens (§2.3); and the knowledge is confined to a stratum (§1.6). A syntax is a library above the combination of the two (`ProgramLogic/Formula/`), used where a stored contract mentions a claim of its own rank. There it is close to Nola's: the names of a rank are formulas, a *call leaf* stands for a claim, a judgment about code, and is read at the knowledge, as Nola's semantics is read at a derivability candidate, and what is known for the validity of the claims is the counterpart of the derivability. Three things differ. The meaning of the leaves is a parameter of the syntax, a *level*, where in Nola the syntax is a parameter of the invariants: the syntax names no ghost state, and invariants are one choice of its ghost leaves. A *native leaf* holds a proposition of the rank as it is, with no syntax for it. And a call leaf is read through a floor at the successor of the rank, so that every formula reads as a proposition that the rank can store, at every knowledge; at a global knowledge, which fits (§2.3), the floor disappears and the call leaf is the claim.

**Parameterized coinduction** (Hur, Neis, Dreyer, Vafeiadis, "The power of parameterization in coinductive proof", POPL 2013) parameterizes a greatest fixed point over the accumulated knowledge of the proof so far. It is the positive case: the parameter occurs monotonically, so nothing is quantified and the result is exact. The judgment of the prototype is defined by its generalized form, and the coinduction hypotheses and interfaces of §2.4 are its knowledge. The robust form extends the same idea to parameters of mixed variance, at the price of exactness.

**Approximation fixpoint theory** (Denecker, Marek, Truszczyński) studies non-monotone operators through approximations on intervals $[x,y]$; the *ultimate approximation* of $V$ maps $[x,y]$ to the meet and the join of $V$ over the interval. The robust form with every knowledge admissible is its lower half at the intervals $[x,\top]$. The distinction between the stratified and the flat knowledge of §1.6 is the familiar one between stratified negation and semantics that treat a whole program at once. We have not pursued this connection further.

## 4. Lean

All statements of Parts 1 and 2 are proved in `no-step-index/` with no `sorry` and no axiom beyond `propext`, `Classical.choice` and `Quot.sound`. Paths are relative to `no-step-index/NoStepIndex/`. The package is divided as in §2.6. Part 1 but for Theorem 8 is in the model: Theorems 1 to 3 and Proposition 4 are in `Model/Knowledge/` (Theorem 1(7), which assumes monotonicity, is in `Model/Regimes/Monotone.lean`), and the regimes, strata and the measure are the libraries of `Model/Regimes/`. Storage, where knowledge meets the tower, is in `Model/Combined/Support.lean`. Theorem 8 is in the core of the program logic, `ProgramLogic/Coinduction/`. The exact solutions are derived from knowledge at a cut in the files that define them: blocks by definition in `Model/Combined/Block.lean`, anchored fixed points by a theorem in `Model/Contracts/Antitone.lean`, and the two judgments by theorems in `ProgramLogic/Stored/Judgment.lean`. A table of tokens is related to the licence of a knowledge in `ProgramLogic/Tokens/Table.lean`.

One remark on what is derived from what. The definitions of Part 2 are instances of those of Part 1 (`known` is `Lattice.known`, the meet of `Lattice.Generated`; `knownAt` is `Lattice.knownAt`; the total validity is `Lattice.measured`), and so are the theorems about what is known, the inductive closing (`Claims.TConsistent.twp` is `Lattice.le_of_le_measured`) and fitting (`fits_generated` is `Lattice.Generated.mem`). The coinductive closing of §2.2 is Theorem 8: `Claims.Consistent.pwp_close` is `Lattice.Consistent.sound` with the licence law `Claims.Consistent.wpStep_iface`. Theorem 8 is the simulation theorem at the identity (`Lattice.gpaco_bot_le_gpaco_bot_of_apply_le`, from `Lattice.gpaco_bot_sim`), and linking is the same theorem under a change of world (`pwp_bot_sim`, `pwp_link`).

A blank file cell means the file of the row above.

| this note | Lean | file |
|---|---|---|
| consistent; the generated knowledges; what is known | `Lattice.Consistent`, `Lattice.Generated`, `Lattice.generated_top`, `Lattice.known` | `Model/Knowledge/Knowledge.lean` |
| §1.1, no consistent upper bound | `Lattice.exists_consistent_no_upper_bound` | |
| Theorem 1 (1), (2) | `Lattice.generated_known`, `Lattice.Generated.known_le`, `Lattice.Generated.known_le_apply`, `Lattice.known_consistent` | |
| Theorem 1 (3), (4) | `Lattice.known_coind`, `Lattice.le_known`, `Lattice.known_eq_sInf`, `Lattice.known_mem` | |
| Theorem 1 (5), (6) | `Lattice.Generated.mem`, `Lattice.same_generated`, `Lattice.same_known` | |
| Theorem 1 (7) | `Lattice.known_generated_eq_gfp` | `Model/Regimes/Monotone.lean` |
| §1.2, two claims with no exact solution: the first is known, the second is not | `TwoClaims.valid`, `TwoClaims.first_known`, `TwoClaims.second_not_known`, `TwoClaims.no_solution` | `Examples/Model/Foundations/TwoClaims.lean` |
| §1.3, the cut | `Lattice.cutAt`, `Lattice.knownAt` | `Model/Knowledge/Cut.lean` |
| Theorem 2 (1), (2) | `Lattice.knownAt_le`, `Lattice.knownAt_consistent`, `Lattice.le_knownAt` | |
| Theorem 2 (3), (4), (5) | `Lattice.knownAt_self`, `Lattice.consistent_iff_exists_knownAt`, `Lattice.cutAt_top`, `Lattice.knownAt_top`, `Lattice.knownAt_eq_apply` | |
| robust, robust form | `Lattice.Robust`, `Lattice.robust`, `Lattice.robust_monotone`, `Lattice.robust_iff` | `Model/Knowledge/Robust.lean` |
| Theorem 3 (1) | `Lattice.Robust.sSup`, `Lattice.Robust.sup` | |
| Theorem 3 (2) | `Lattice.knownAmong`, `Lattice.robust_knownAmong`, `Lattice.Robust.le_knownAmong`, `Lattice.knownAmong_eq_sSup`, `Lattice.knownAmong_unfold` | |
| global knowledge among $A$; Theorem 3 (3), (4) | `Lattice.Global`, `Lattice.Global.knownAmong_le_apply`, `Lattice.le_knownAmong`, `Lattice.knownAmong_eq_sInf` | |
| Theorem 3 (5), (6) | `Lattice.knownAmong_coind`, `Lattice.Global.self`, `Lattice.knownAmong_consistent` | |
| the monotone envelope | `Lattice.robust_true`, `Lattice.le_env_of_monotone` | `Model/Knowledge/Robust.lean`, `Model/Order/Lattice.lean` |
| Proposition 4; $K_A$ grows when $A$ shrinks | `Lattice.knownAmong_mem`, `Lattice.knownAmong_mono` | `Model/Knowledge/Robust.lean` |
| §1.4, the generated class: $K_D = K$, and its global knowledges are the generated ones; optimality | `Lattice.robust_known`, `Lattice.knownAmong_generated`, `Lattice.Generated.global`, `Lattice.knownAmong_le_known` | |
| Proposition 5 (1), at a cut | `Lattice.le_knownAt_of_monotone`, `Lattice.knownAt_mono_cut`, `Lattice.knownAt_eq_apply_of_monotone`, `Lattice.le_knownAt_of_eq_apply`, `Lattice.knownAt_top_of_monotone`, `Lattice.knownAt_lfp`, `Lattice.lfp_le_knownAt`, `Lattice.lfp_eq_sInf_knownAt` | `Model/Regimes/Monotone.lean` |
| Proposition 5 (1), every knowledge admissible | `Lattice.robust_iff_consistent`, `Lattice.knownAmong_eq_gfp`, `Lattice.knownAmong_const` | |
| Proposition 5 (1), monotone on the global knowledges | `Lattice.known_eq_apply`, `Lattice.knownAmong_eq_apply` | `Model/Knowledge/Knowledge.lean`, `Model/Knowledge/Robust.lean` |
| Proposition 5 (2) | `Lattice.robust_of_antitone`, `Lattice.knownAmong_of_antitone`, `Lattice.known_generated_of_antitone`, `Lattice.knownAt_of_antitone`, `Lattice.knownAt_tests`, `Lattice.knownAt_tests_eq_apply` | `Model/Regimes/Antitone.lean` |
| Proposition 5 (3) | `Lattice.gfp_le_knownAmong_of_mixed`, `Lattice.exists_gfp_ne_knownAmong_of_mixed` | `Model/Regimes/Monotone.lean` |
| an anchored fixed point is what is known at the cut of its tests | `Lattice.anchored_iff_knownAt`, `Lattice.Anchored.eq_knownAt`, `Lattice.Anchored.knownAt_eq`, `Lattice.Anchored.knownAt_tests`, `Lattice.Anchored.consistent`, `Lattice.Anchored.known_le` | `Model/Contracts/Antitone.lean` |
| $K_L$ need not be a fixed point | `Lattice.exists_gfp_env_ne` | `Model/Order/Lattice.lean` |
| Theorem 6 | `Lattice.tri_consistent`, `Lattice.knownAmong_tri_fst`, `Lattice.knownAmong_tri_snd_le`, `Lattice.exists_knownAmong_tri_snd_ne` | `Model/Regimes/Strata.lean` |
| the generated classes: the stratified pair is consistent; flat and stratified are not comparable | `Lattice.tri_generated_consistent`, `Lattice.exists_known_generated_tri_snd_not_le`, `Lattice.exists_known_generated_tri_snd_not_ge` | |
| the stratified knowledge and its table | `Lattice.knownStrat`, `Lattice.knownStrat_eq`, `Lattice.knownStrat_consistent`, `Lattice.knownStrat_generated_consistent`, `Lattice.knownStrat_eq_of_const`, `Lattice.eq_knownStrat_of_const` | |
| with a cut at every rank | `Lattice.knownStratAt`, `Lattice.knownStratAt_eq`, `Lattice.knownStratAt_consistent`, `Lattice.knownStratAt_le` | |
| measured validity, Theorem 7 | `Lattice.measured`, `Lattice.le_of_le_measured`, `Lattice.knownAt_measured_le` | `Model/Regimes/Measure.lean` |
| Theorem 8 | `Lattice.Consistent.sound` | `ProgramLogic/Coinduction/Closing.lean` |
| the simulation theorem, its case at the identity, and the plain case | `Lattice.gpaco_bot_sim`, `Lattice.gpaco_bot_le_gpaco_bot_of_apply_le`, `Lattice.gfp_le_gfp_of_apply_le` | `ProgramLogic/Coinduction/Simulation.lean` |
| §2.1, an update is neither monotone nor antitone in its world | `WorldUpdate.not_monotone_worldUpd`, `WorldUpdate.not_antitone_worldUpd` | `Examples/Model/Labels/WorldUpdate.lean` |
| §2.1, no solution | `no_negative_fixpoint` | `Examples/Model/Basics/NegativeFixpoint.lean` |
| §2.1, what is known, in the logic | `known`, `Generated.known_elim`, `known_elim`, `known_elim_true`, `known_intro`, `known_coind`, `known_fix`, `known_coind_map`, `known_iff`, `known_exact`, `generated_mem`, `le_known` | `Model/Knowledge/BIKnowledge.lean` |
| §2.1, what is known at a cut, in the logic | `knownAt`, `knownAt_le`, `knownAt_elim`, `knownAt_coind`, `knownAt_self`, `knownAt_top`, `knownAt_exact` | |
| §2.1, the positive regime in the logic | `known_eq_gfp`, `knownAt_unfold`, `knownAt_coind_mono`, `knownAt_top_eq_gfp`, `knownAt_lfp` | `Model/Regimes/BIMonotone.lean` |
| §2.1, the measured validity in the logic: introduction, Theorem 7 at what is known | `measured_intro`, `known_measured_le` | `Model/Regimes/BIMeasure.lean` |
| §2.1, storage, where knowledge meets the tower; the measured validity preserves fitting | `FitsAll`, `FitsAll.sInf`, `FitsAll.inf`, `fits_generated`, `fits_known`, `fits_knownAt`, `fits_measured` | `Model/Combined/Support.lean` |
| §2.1, a body that reads what is known is stored by a name of rank $r$ and natively at $\mathrm{succ}\ r$; two validities that agree where they fit know the same | `two_routes`, `same_on_support` | |
| §2.1, the meaning of a name of rank $r$ fits at $\mathrm{succ}\ r$, and ghost state of rank $r$ can hold it | `Stratified`, `fits_dec`, `storable_name`, `Storable.fits` | `Model/Ghost/Labels.lean` |
| §2.3, what a rank stores: what fits at it and the meanings of its names; with no names, what fits | `storable_iff`, `native_exact` | |
| §2.1, a stored update with no program: stored, run by a client, proved without running a stored claim; at a cut | `StoredUpdate.fits_update`, `StoredUpdate.dec_slot_update`, `StoredUpdate.slot_run`, `StoredUpdate.finish_update`, `StoredUpdate.copy_update`, `StoredUpdate.update_valid_true`, `StoredUpdate.main`, `StoredUpdate.main_adequate`, `StoredUpdate.fits_updateAt`, `StoredUpdate.slot_runAt` | `Examples/Model/Knowledge/StoredUpdate.lean` |
| §2.1, a stored update whose proof runs a stored update below it | `MeasuredUpdate.pre_stored`, `MeasuredUpdate.stored_run`, `MeasuredUpdate.run_slot`, `MeasuredUpdate.client_nat`, `MeasuredUpdate.fits_stored`, `MeasuredUpdate.slotDec_stored` | `Examples/Model/Knowledge/MeasuredUpdate.lean` |
| §2.2, the judgment is a knowledge: the stored judgment in the open world, the total judgment at the least closed cut | `stored`, `stored_eq_gfp`, `stored_eq_pwp`, `stored_eq_knownAt`, `twp_eq_knownAt` | `ProgramLogic/Stored/Judgment.lean` |
| a stored judgment fits at its cut | `fits_storedAt`, `storedAt_floor` | `ProgramLogic/Combined/Stored.lean` |
| the licence of a knowledge: the family over it, its implementation, from a member to the family | `CallSpec.family`, `Iface.family`, `CallSpec.Implements.family`, `CallSpec.gwp_of_instance` | `ProgramLogic/Judgment/Licence.lean` |
| claims, licence, validity | `Claims`, `Claims.runOne`, `Claims.runSpec`, `Claims.iface`, `Claims.valid`, `Claims.gwp_run` | `ProgramLogic/Knowledge/Claims.lean` |
| why the guard | `Claims.pwp_of_claim` | |
| the licence law; closing; consistency is an implementation | `Claims.Consistent.wpStep_iface`, `Claims.Consistent.pwp_close`, `Claims.Consistent.pwp`, `Claims.Consistent.gwp_run`, `Claims.Consistent.impl` | |
| what is known of claims | `Claims.Global`, `Claims.known`, `Claims.known_intro`, `Claims.known_coind`, `Claims.known_consistent` | |
| a known claim is a weakest precondition | `Claims.known_pwp`, `Claims.known_gwp_run` | |
| a known claim in a larger world, and in another family of claims | `Claims.known_gwp_weaken`, `Claims.known_le_known` | |
| total correctness | `Claims.tvalid`, `Claims.TConsistent.twp`, `Claims.tknown`, `Claims.tknown_twp` | `ProgramLogic/Knowledge/ClaimsTotal.lean` |
| §2.3, claims at a level fit | `Claims.AtLevel.fits_valid`, `Claims.AtLevel.fits_global`, `Claims.AtLevel.fits_known`, `Claims.AtLevel.fits_tknown` | `ProgramLogic/Combined/Claims.lean` |
| a claim stored at the rank that it opens; Landin's knot | `StoredTask.knot_isTask`, `StoredTask.main_safe` | `Examples/ProgramLogic/Knowledge/StoredTask.lean` |
| termination with a measure | `StoredTaskTotal.mainT_total` | `Examples/ProgramLogic/Knowledge/StoredTaskTotal.lean` |
| both closings on one program: the knot that computes the factorial | `KnotFactorial.fact_isFact`, `KnotFactorial.knot_isFact`, `KnotFactorial.main_result`, `KnotFactorial.fact_isFactT`, `KnotFactorial.main_total` | `Examples/ProgramLogic/Knowledge/KnotFactorial.lean` |
| two levels: exact across levels, robust within a level | `TwoLevels.isTask_tri_consistent`, `TwoLevels.isTask_gwp2`, `TwoLevels.isTask2_of_isTask`, `TwoLevels.gwp_run_low`, `TwoLevels.gwp_run_high`, `TwoLevels.runBoth_isTask2`, `TwoLevels.main2_safe` | `Examples/ProgramLogic/Knowledge/TwoLevels.lean` |
| §2.3, the registry of invariants with no tower: its model, adequacy | `Flat.instRegistry`, `Flat.fupd_soundness_mask` | `Model/Inv/Flat.lean` |
| §2.3, a callback that stores itself, proved once against an interface that asks for the decoder at the generated knowledges | `Callback.Layout`, `Callback.Layout.Realizes`, `Realizes.exchange_task`, `Realizes.demo_closed` | `Examples/ProgramLogic/Foundations/Callback.lean` |
| §2.3, the callback on the flat world | `CallbackFlat.flat_safety`, `CallbackFlat.realizes`, `CallbackFlat.demo_safe` | `Examples/ProgramLogic/Foundations/CallbackFlat.lean` |
| §2.3, the callback on the tower, and a client that stores a private proposition next to a task one rank up | `CallbackTower.level`, `CallbackTower.read_supported`, `CallbackTower.realizes`, `CallbackTower.demo_safe`, `CallbackTower.both_routes`, `CallbackTower.save_both`, `CallbackTower.outer_alloc`, `CallbackTower.outer_run` | `Examples/ProgramLogic/Foundations/CallbackTower.lean` |
| §2.3, at rank $0$ the decoder with no floor selects the same tasks | `CallbackDecoder.same_decoder`, `CallbackDecoder.same_tasks`, `CallbackDecoder.simple_stratified` | `Examples/ProgramLogic/Foundations/CallbackDecoder.lean` |
| §2.6, stratification alone: a receipt is stored one rank up | `Storage.receipt_rank`, `Storage.save_twice` | `Examples/Model/Foundations/Storage.lean` |
| linking, the common closing | `pwp_link`, `CallSpec.pwp_link_residual_names` | `ProgramLogic/Judgment/Link.lean`, `ProgramLogic/Judgment/Implements.lean` |
| §2.4, a block: its contract and a cut | `SubBlock`, `Block.Cut` | `Model/Labels/Block.lean` |
| §2.4, a block is interpreted at a cut: stratified, exact, the greatest solution inside the cut | `blockAt`, `stratified_blockAt`, `blockAt_unfold`, `blockAt_le`, `blockAt_coind` | `Model/Combined/Block.lean` |
| its least and greatest interpretations are the two extreme cuts | `Block.Cut.least`, `Block.Cut.top`, `blockLfp`, `blockGfp`, `blockLfp_eq_lfp`, `blockGfp_eq_gfp`, `blockGfp_eq_known` | |
| a table of tokens is consistent: it implements its licence | `CallSpec.Implements.invFam` | `ProgramLogic/Tokens/Table.lean` |
| §3, the formula language: formulas, a level, the reading of a call leaf through a floor, which disappears at a global knowledge; a known claim runs | `Formula.Form`, `Formula.Level`, `Formula.Level.eval`, `Formula.Level.fits_eval`, `Formula.Level.read_call`, `Formula.Level.run` | `ProgramLogic/Formula/Formula.lean` |
| §3, invariants as one choice of ghost leaves | `Formula.Level.inv` | `ProgramLogic/Formula/Invariants.lean` |

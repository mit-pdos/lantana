# Consistent knowledge

*How a specification refers to itself without a step index: a parameter, a quantifier, a cut, and a closing argument*

A specification that mentions itself is an equation $X = V(X)$. If $V$ is monotone, the Knaster–Tarski theorem solves it. If $V(X)$ mentions only strata of $X$ that lie strictly below the one being defined, recursion on the stratum solves it. The specifications of a higher-order concurrent separation logic are of neither kind. "This invariant holds a weakest precondition for code that opens this invariant" mentions the invariant on both sides of every update: its content is assumed when the invariant is opened and owed when it is closed. A step-indexed logic writes the equation with a later modality, solves it by contractiveness, and pays for every use with a step. This note is about what can be done when there is no step index.

The technique is the *global knowledge* of relation transition systems and parametric bisimulations (Hur, Dreyer, Neis, Vafeiadis; §3). The self-reference is replaced by a parameter $G$, the *knowledge*, so that nothing is circular for a fixed $G$. Close the knowledge that knows everything under the specification and under meets: the knowledges so obtained are the *global* ones, and what is known is their meet, as in the *magic derivability* of Nola (Matsushita, Tsukada; §3). It is not a solution of the equation. It satisfies the one inclusion that soundness uses, it exists for every $V$, and a specification is established by a proof given at *every* global knowledge that contains what is being established (Theorem 1). One more parameter makes the construction the whole theory: close the world at a chosen knowledge, the *cut*, and take what is known there. For every $V$ and every cut the result is consistent, and every consistent knowledge is obtained in this way (Theorem 2). What is known is also the greatest knowledge that is valid at every generated knowledge above it, and no other class of admissible knowledges that the specification and meets preserve knows more (§1.4): this is why it is the knowledge to take. The classical solutions of a monotone equation are values of knowledge at particular cuts: the greatest fixed point in the open world, the least at the least closed cut (Proposition 4).

The theory has two parts, and the package is divided by them. The *model* is the logic, stratified storage and the theory of self-reference at one rank, which is knowledge at a cut. Stratified storage and knowledge are independent, and they meet in one induction, by which what is known is stored at the rank that it speaks of (§2.1). The *program logic* is the judgment, call specifications, the closing theorem, and claims about stored code. It adds one thing that the model cannot have, a guard: a step of a program, which lets a proof use a stored claim of the knowledge that it is proved against (§1.6, §2.6).

Part 1 is order theory. Part 2 instantiates it in a separation logic without later: what the model gives with no program and where it stops, claims about stored code on a world with no ranks and on the tower, and the other devices of the prototype in the same picture. Knowledge needs no tower, and it meets the stratified model (`docs/two-foundations.md` §2) in one rule, storage. Part 3 is related work, and Part 4 maps every statement to its Lean name: all of Part 1 and Part 2 is mechanized in the package `no-step-index/`.

## 1. Order theory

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

*Knowledges combine at one cut and not across cuts.* At one cut, knowledges that are justified separately are justified together. Let $x$ and $x'$ be below $u$, each valid at every global knowledge of the closed world above it. A knowledge above $x \vee x'$ is above each, so $x \vee x'$ is valid there too, and $x \vee x' \le K_u$ by (2). Across cuts this fails. By (3) the knowledges $\{a\}$ and $\{b\}$ of §1.1 are $K_{\{a\}}$ and $K_{\{b\}}$, and they have no consistent upper bound. So a cut is a choice, and the theory says where the choice is made. The open world is the cut that every client can share.

*What the cut is for.* In the open world a claim must be justified against every global knowledge, $\top$ among them, which knows everything. At a cut the global knowledges are read below the cut. The cut is the parameter by which the exact solutions of the monotone regime (§1.5) are values of the one construction.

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

and **what is known among** $A$, written $K_A$, is the greatest fixed point of $\hat V$. With every knowledge admissible it is written $K_L$.

**Theorem 3 (robust knowledge).** For every map $V$ and every set $A$:

1. *The robust form.* $\hat V$ is monotone, and $x$ is robust exactly when $x \le \hat V(x)$.
2. *Existence.* $K_A$ is robust, and every robust knowledge is below it: it is the greatest robust knowledge.
3. *The generated class.* $K$ is robust among $D$, and $K_D = K$.
4. *Optimality.* For every class $A$ that is closed under arbitrary meets and under $V$, $K_A \le K$; in particular $K_L \le K$.

*Proof.* (1) $x$ occurs in $\hat V(x)$ only as a lower bound: a larger $x$ leaves fewer $y$ to take the meet over. And $x \le \hat V(x)$ says that $x \le V(y)$ for every admissible $y$ above $x$. (2) By (1) the robust knowledges are the post-fixed points of the monotone map $\hat V$, and its greatest fixed point is the greatest of them (Knaster–Tarski). (4) Such a class contains $D$, by Theorem 1(5). So $K_A$, which is valid at every admissible knowledge above it, is valid at every generated knowledge above it, and $K_A \le K$ by Theorem 1(3). (3) $K$ is robust among $D$ by Theorem 1(2), so $K \le K_D$ by (2), and $K_D \le K$ by (4). $\qquad\blacksquare$

Two remarks on the definition.

*A parameter in place of the unknown.* In $\hat V$ the knowledge that is being defined occurs only as a lower bound of the knowledge that $V$ mentions. However $V$ uses its argument, positively, negatively, or both at once, the unknown itself occurs positively. This is the content of the slogan that a parameter turns negative occurrences into positive ones. It is not the recipe "replace the negative occurrences by a parameter $G$, solve the monotone equation in $X$, then find $G = X_G$": the last step asks for a fixed point of an antitone map, and there is none in general. *All* occurrences are replaced, nothing is solved for a fixed $G$, and the unknown returns only as the bound $X \le G$.

*Necessity.* Order the knowledges by extension and read them as the worlds of a Kripke frame. Then $\hat V(x)$ is "$V$ necessarily": valid at every admissible world that extends $x$. With every knowledge admissible, $\hat V$ is the *monotone envelope* of $V$, the greatest monotone map below $V$, and $K_L$ is its greatest fixed point; that need not be a fixed point of $V$: for negation on $\{0,1\}$ the envelope is constantly $0$.

The class $A$ is what a proof of a claim knows of the knowledge it is proved against: the more $A$ says, the more can be proved. The generated class $D$ of §1.2 is the least class that is closed under meets and under $V$, and optimality says that no class closed under them knows more. So there are two extreme choices. With every knowledge admissible, a proof of a claim knows nothing of the knowledge it is proved against except that it contains what is known; this is the choice of relation transition systems. With the generated class, a proof also knows everything that $V$ and meets preserve, and no side condition remains: this is the derivability of Nola, whose model is literally $D$ and $\bigwedge D$ (§3). Optimality says that the second choice loses nothing against any class in between. **The rest of this note uses the generated class**: what is known is $K$ of §1.2, which is defined with no robust form, and the properties that a model wants of a knowledge (in Part 2: that it fits at a rank) are obtained by the induction of Theorem 1(5) and are not part of the definition.

Everything in §1.2 to §1.4 but Theorem 1(7) holds for every validity. §1.2 is the part of the core of the package that is about self-reference (`Model/Knowledge/Knowledge.lean`, and in a logic `Model/Knowledge/BIKnowledge.lean`); §1.3 is one file on it (`Model/Knowledge/Cut.lean`), which the claims about code do not use; §1.4 says why this knowledge, and nothing depends on it. A statement that assumes a variance or a measure is a library on the core (Theorem 1(7), §1.5, §1.6).

### 1.5 The monotone regime

The monotone regime says what knowledge at a cut is for a monotone validity. A cut $u$ is **closed** when $V(u) \le u$.

**Proposition 4 (the monotone regime).** Let $V$ be monotone.

1. $K_u$ contains every consistent knowledge below $u$: it is the greatest consistent knowledge below $u$.
2. At a closed cut $K_u$ is a fixed point, the greatest one below $u$.
3. At the two extreme closed cuts it is the two extreme fixed points: $K_\top = \nu V$ and $K_{\mu V} = \mu V$. And $\mu V \le K_u$ at every closed cut: the least solution is what is known in every closed world.
4. For any $V$, monotone or not, if $V(K) \le V(y)$ for every generated $y$ (monotonicity on the global knowledges), then $K = V(K)$.

*Proof.* (1) If $x \le u$ is consistent and $y \ge x$, then $x \le V(x) \le V(y \wedge u)$; so $x \le K_u$ by Theorem 2(2), and $K_u$ is consistent and below $u$ by Theorem 2(1). (2) If $u$ is closed, $V(K_u)$ is consistent, since $V$ is monotone, and below $V(u) \le u$; so $V(K_u) \le K_u$ by (1), and $K_u = V(K_u)$ by Theorem 2(5). (3) $K_\top = \nu V$ by Theorem 2(4) and Theorem 1(7), and $K_{\mu V} = \mu V$ by Theorem 2(3). Every $K_u$ at a closed cut is a fixed point by (2), so $\mu V$ is below it. (4) $K \le V(K)$ by elimination and $V(K) \le K$ by introduction (Theorem 1(2), (4)). $\qquad\blacksquare$

So the classical ways of solving a monotone $x = V(x)$ are knowledge at particular cuts: Knaster–Tarski at the open world and at the least closed cut, and nothing is lost there. What the regime adds to Theorem 2 is the choice of the cut, the proof that the cut is closed, and the proof principle of the regime (induction for the least fixed point, coinduction below the cut for the greatest). It assumes a variance, so it is a library and not part of the core. In general $K$ is not a fixed point of $V$ (the two claims of §1.2): a claim that is valid at $K$ and not at the global knowledges above it is not known.

### 1.6 Closing: a measure and a guard

A knowledge is used by unfolding its claims. Outside the proofs of claims the knowledge is $K$, or $K_u$, and each of its claims unfolds, by consistency. Inside a proof of a claim it is not: the proof is given at every global knowledge $G$ (Theorem 1(3), (4), Theorem 2(2)), and a claim of $G$ that the proof finds does not unfold, because elimination is for what is known and the proof is not at what is known. Since $\top$ is global, the proof must in particular hold where every claim is $\top$, and there a claim found gives nothing. There are two ways to let a proof of a claim use the claims of the knowledge that it is proved against. A **measure** is order theory, and it belongs to the model. A **guard** is a step of a program, and it is what the program logic adds.

**A measure.** Let $\prec$ be a well-founded order on the claims and $T_y(c)$ a judgment of the claim $c$ in the world of the knowledge $y$, any map: a masked update (§2.1), or the total weakest precondition (§2.2). The *measured validity* is

$$
V(y)(c) \;=\; \Bigl(\,\forall c' \prec c.\ y(c') \le T_y(c')\,\Bigr) \Rightarrow T_y(c) ,
$$

the claim holds its judgment under the hypothesis that the claims below it entail theirs.

**Theorem 5 (inductive closing).** If $\prec$ is well founded and $y$ is consistent for the measured validity, then $y(c) \le T_y(c)$ for every claim $c$. No law of $T$ is used. In particular $K_u(c) \le T_{K_u}(c)$ at every cut $u$.

*Proof.* Induction on $\prec$; the second statement is the first with Theorem 2(1). $\qquad\blacksquare$

A proof of the claim $c$ may assume of the global knowledge it is at that the claims below $c$ entail their judgments, so it may use them, and Theorem 5 discharges the assumption at what is known.

**A guard.** Let $P$ be a second complete lattice, of *families of configurations*, and let a plain judgment be a greatest fixed point $\nu F_0$ of a monotone step $F_0 : P \to P$. A judgment *relative to* a knowledge $x$ has, besides the plain steps, the moves that $x$ **licenses**: for the knowledge of §2.2 the move "run the code of a claim that you hold". It is the greatest fixed point of a larger monotone step $F_x \ge F_{0}$ (in general both depend on $x$, since the knowledge also fixes what the stored propositions mean). Validity is defined through the relative judgment: $V(x) = \mathrm{val}_x(\nu F_x)$, where $\mathrm{val}_x(w)$ is the knowledge of the claims whose code takes a *plain step* into the family $w$.

**Theorem 6 (coinductive closing).** Write $\nu F[g]$ for the judgment of a step $F$ that may assume the family $g$ after a step (parameterized coinduction; $\nu F[\bot] = \nu F$). Suppose the *licence law* holds at $x$: if every claim of $x$ takes a plain step into $\nu F_x$, then one step of the relative judgment from itself is a plain judgment that may assume the relative one, $F_x(\nu F_x) \le \nu F_0[g]$ for every $g \ge \nu F_x$. Then for a consistent $x$ the relative judgment is the plain one, $\nu F_x = \nu F_{0}$, and every claim of $x$ takes a plain step into the plain judgment.

*Proof.* By consistency the premise of the licence law holds, so $\nu F_x = F_x(\nu F_x) \le \nu F_0[g]$ for every $g \ge \nu F_x$. A family that is below $\nu F_0[g]$ for every $g$ that contains it is below $\nu F_0$ (accumulation of hypotheses). $\qquad\blacksquare$

The proof uses the knowledge only through consistency and the licence law. It is one application of the *closing theorem* of parameterized coinduction, which knows no knowledge: for monotone steps $F$ and $F_0$, if $F(\nu F) \le \nu F_0[g]$ for every $g \ge \nu F$, then $\nu F \le \nu F_0$; at a consistent $x$ the licence law gives its hypothesis at $F = F_x$. The closing theorem holds also when the two judgments are taken up to one closure (bind, weakening, updates), as the judgments of a program logic are, and the closure need not be compatible with the step: a judgment up to a closure is below the closure of one step from itself, whatever the closure. A second theorem compares two judgments family by family (*simulation at the identity*): if the closure of the first is below that of the second, and one step of the first from any family $g$ is a judgment of the second that may assume $g$ after a step, then the first judgment is below the second. It gives the monotonicity of the weakest precondition in its world, its interface and its hypotheses.

The content of Theorem 6 is in its two hypotheses. The licence law is a property of the program logic (a licensed move under an evaluation context is replaced by the plain step of the claim, followed by the context; §2.2). The plain step in $\mathrm{val}$ is the **guard**. Without it validity would be $x \mapsto$ "the claims whose code is in $\nu F_x$", and every knowledge would be consistent, since a claim that one holds is run by its own licence. The guard is what makes the circular justification "a stored claim is fine because running it leads to code that is fine relative to the stored claims" sound, and it is sound because the judgment is a *greatest* fixed point.

For a judgment that is a least fixed point (total correctness) there is no such closing, and there must not be: a program that stores in a cell a function that calls the content of the cell, and then calls it, has a consistent knowledge and does not terminate (Landin's knot). The licence is then replaced by the hypothesis of the measured validity, and the guard by the measure (Theorem 5).

The two theorems are the two halves of one statement: **the guard is the coinductive closing, and a measure is the inductive closing**. The order constrains which stored code the code of a claim *runs*. It does not constrain what the claim mentions, opens or stores: that is still governed by the knowledge. The two are in different parts. A measure needs no step; it is a library of the model. A guard is a step; Theorem 6 is in the core of the program logic, with the judgment, and the model, which has no step, cannot have it (§2.1).

## 2. In a separation logic without later

The setting is the prototype of `no-step-index/` (its `README.md`; paths below are relative to `no-step-index/NoStepIndex/`): a separation logic whose later modality is trivial, with invariants over a *stratified* world, or over a world with no ranks (§2.3). World satisfaction, masked updates $\mathsf{fupd}_{S,d}$ and the weakest precondition $\mathsf{pwp}_{S,d}\,J\ldots$ are parameterized by a domain $S$ of invariant names, a **decoder** $d$ from the labels of invariants to propositions, and an *interface* $J$, a call specification of the operations that the program uses without implementing them. A step of the weakest precondition is a step of the program or a call of $J$ in an evaluation context; the empty specification $\emptyset$ has no call.

### 2.1 Self-reference in the model, and where it stops

*Where the self-reference is not monotone.* An invariant of rank $r$ may hold a name of rank $r$, and the meaning of the name may speak of the invariants of rank $r$, the one that holds it included. It is then an equation on the decoder: the meaning of the name is a proposition at the decoder that this meaning defines. A masked update takes world satisfaction and gives it back, so it uses the decoder on both sides: it is neither monotone nor antitone in its world (`Examples/Model/Limits/WorldUpdate.lean`). An invariant that stores code stores a proposition about the weakest precondition of that code, which is built from such updates: opening an invariant gives its decoded body and closing it asks for the body back. So the equation "the body is the update, or the weakest precondition, at the decoder that this body defines" is of mixed variance. In this logic there is no solution to hope for in general: a proposition equivalent to the persistent statement that it implies falsity does not exist (`Limits.NegativeFixpoint.no_negative_fixpoint`).

*In the logic.* A knowledge is a family $G : C \to \mathit{Prop}$ over a type $C$ of claims, ordered by pointwise entailment, and a validity $V$ is any map on such families. What is known, $\mathsf{known}\,V$, and what is known at a cut, $\mathsf{knownAt}\,u\,V$, are the constructions of §1.2 and §1.3 on this lattice, and their rules are its rules, which are entailments at each claim. What is known has two rules, converse to each other,

$$
\mathsf{known}\,V\,c \;\dashv\vdash\; \forall G.\ \ulcorner G \text{ global} \urcorner \rightarrow V\,G\,c ,
$$

elimination at $\mathsf{known}\,V$ itself with no side condition, and coinduction for a family of claims, each proved at the global knowledges that contain the family. At a cut, $\mathsf{knownAt}\,u\,V\,c \vdash u\,c$ and $\mathsf{knownAt}\,u\,V\,c \vdash V\,(\mathsf{knownAt}\,u\,V)\,c$, with coinduction at the global knowledges of the closed world, completeness, the open world and exactness (Theorem 2).

*Storage at the rank that it speaks of.* Knowledge and the tower are independent theories: neither `Model/Knowledge/` nor `Model/Tower/` imports the other. They meet in one induction, in `Model/Combined/Support.lean`. In the stratified model a proposition *fits at* a rank $b$ when it observes only the world below $b$, the base and the ghost state of the ranks below $b$, and what fits at $\mathrm{succ}\ r$ can be the meaning of a name of rank $r$, which ghost state of rank $r$ holds. This is the only place where the tower enters, and it enters as a property, not as a parameter. The knowledges that fit at $b$ are closed under meets. So, for any validity that maps the knowledges that fit at $b$ to knowledges that fit at $b$, every global knowledge fits at $b$ by the induction of Theorem 1(5), and what is known is one of them (`fits_generated`, `fits_known`). The same holds at a cut that fits at $b$, since the meet of two knowledges that fit fits (`fits_knownAt`). This is the sixth rule of the theory, **storage**. At $b = \mathrm{succ}\ r$, what is known is the meaning of a name of rank $r$, while its validity speaks of the ghost state of rank $r$. More generally, let a name of rank $r$ mean a body that reads the knowledge and that fits at $\mathrm{succ}\ r$ when the knowledge does. The body at what is known is then stored in two ways: as the meaning of the name, at rank $r$, and natively at $\mathrm{succ}\ r$, where it fits (`two_routes`). The name may be held by any library of ghost state, saved propositions as well as invariants, and the validity may speak of the ghost state of rank $r$ of every library, the invariants of rank $r$ among it. This is the impredicativity that the model has, for every validity that preserves fitting, and it mentions no program. With the invariance of Theorem 1(6), the same induction compares two validities: if one of them preserves fitting at $b$ and they agree at the knowledges that fit at $b$, they know the same (`same_on_support`). A definition may be changed where no global knowledge sees the change.

*What the model gives without a step* (`Examples/Model/Foundations/StoredUpdate.lean`). Let $b = \mathrm{succ}\ r$, and let the validity of a claim be a masked update over the names of rank below $b$, at the decoder that reads the labels of rank $r$ by the knowledge, with every invariant of rank $r$ in its mask. The validity is of mixed variance, and no variance of it is used. Three things hold.

1. *It can be stored.* The validity preserves fitting at $b$, so what is known fits at $b$, and an invariant of rank $r$ holds a stored update that opens the invariants of rank $r$, that one included.
2. *Whoever takes it out can run it.* Outside the proofs of claims the decoder is the one of what is known. A client opens the invariant, takes the claim, unfolds it by elimination at what is known, and runs the update, which opens the invariant again. There is no condition on the client.
3. *The condition is on the proof that puts it in.* By introduction the update is proved at every global knowledge $G$. It may open any invariant of rank $r$. What it finds under a native label has a fixed meaning and is used freely. What it finds under a label of rank $r$ is some $G\,c'$, which it may keep, move and put back, and may not run: the knowledge at which every claim is $\mathsf{True}$ is global (the empty meet), so what is known is valid there.

A closed instance allocates the invariant from a body proved from its own handle and runs it, and the adequacy of masked updates applies (`Foundations.StoredUpdate.main`, `Foundations.StoredUpdate.main_adequate`). The same holds at any cut that fits.

*Where it stops.* One thing cannot be had so: an update stored at rank $r$ whose own proof runs a stored update of rank $r$ that it finds in an invariant, and the update that runs itself first of all.

* *With a measure it can.* Order the claims by a well-founded relation and take the measured validity of the update (§1.6). The proof of a claim may then run a stored claim below it, and Theorem 5 closes the knowledge at every cut. A measured validity fits wherever its judgments do, so its knowledge is stored like any other.
* *Without a measure it is refused, and it has to be.* An update has no step. A stored update that runs itself is a circular proof with nothing between the assumption and its use; the paradoxes of invariants that are opened without a later are of this kind (§2.5).

So the model gives impredicativity by itself and a closing by a measure. A proof of a claim that runs a stored claim of its own knowledge, at no smaller measure, needs a guard, a step of a program. That is the program logic (§2.2).

### 2.2 Claims

The judgment of the program logic is a greatest fixed point of a monotone step, relative to coinduction hypotheses and a call specification. What the program logic adds is the guard, and claims about stored code are where it is used.

*The world of a knowledge.* Fix a type $C$ of **claims**. The claim $c$ is about an expression $e_c$, a mask $E_c$ and a postcondition. A knowledge is a family $G : C \to \mathit{Prop}$; $G(c)$ is what a holder of $c$ holds. The decoder is a function $d_G$ of the knowledge: the body of an invariant mentions $G(c)$ where it would mention the weakest precondition of $e_c$. For a fixed $G$ nothing is circular.

*The licence.* "Run a claim" is a call specification: from $G(c)$, the expression $e_c$ returns values that satisfy the postcondition of $c$. The judgment relative to $G$ is $\mathsf{pwp}_{S,d_G}$ against this licence, $\mathrm{run}_G$.

*Validity.* The claim $c$ is valid at $G$ when $e_c$ takes a step of the program into the judgment relative to $G$:

$$
V(G)(c) \;=\; \mathsf{fupd}_{S,d_G}\ \mathsf{wpPre}_{S,d_G}\bigl(\mathsf{pwp}_{S,d_G}\,\mathrm{run}_G\bigr)(E_c, e_c, \Phi_{G,c}) .
$$

$G$ occurs in the decoder (mixed variance), in the licence and in the postcondition, and Theorem 1 does not care. What is known, $K$, is taken in the open world, among the knowledges that $V$ generates (§1.2), which are the global knowledges. It has the two rules of §2.1, converse to each other:

$$
K(c) \;\dashv\vdash\; \forall G.\ \ulcorner G \text{ global} \urcorner \rightarrow V(G)(c) .
$$

A claim is *established* by a proof against an arbitrary global knowledge. In that proof a claim found in an invariant can be run (the licence) and can be deposited in an invariant again, and nothing else is known of it; a claim established earlier is available because $K \le G$; a family of claims is established together by coinduction on the knowledge, each proof using the others as claims of $G$ (a function that stores itself in the cell that holds it); and whatever validity and meets preserve is known of $G$ by induction.

*Closing.* The licence law of Theorem 6 holds. A run of a claim under an evaluation context takes the plain step of the claim, which consistency provides; the reduct and the context then continue in the relative judgment, which the guarded hypothesis contains (the bind rule, after the step, where the guarded hypothesis is usable). So the closing is Theorem 6, one application of the closing theorem of the coinduction with the licence law as its hypothesis: over a consistent knowledge the judgment against the licence is the judgment against $\emptyset$. $K$ is consistent (Theorem 1(2)), so

$$
K(c) \;\vdash\; \mathsf{pwp}_{S,d_K}\,\emptyset\ (E_c, e_c, \Phi_{K,c}) ,
$$

with no side condition: a claim that is known is a weakest precondition against the empty specification, over the decoder at $K$. Outside the proofs of claims no licence is ever seen: a known claim is run at any coinduction hypotheses and against any call specification. Against $\emptyset$ the judgment is closed and adequacy applies.

*Total correctness.* The claims carry a well-founded order and validity is the measured validity of §1.6 for the total weakest precondition. No interface is involved. A claim that is known is a total weakest precondition by Theorem 5.

*Both closings on one program.* A cell holds a function, and the function $\mathit{fact}_l = \lambda n.\ \mathtt{if}\ n = 0\ \mathtt{then}\ 1\ \mathtt{else}\ n * (!l)\,(n-1)$ calls whatever the cell holds: Landin's knot, computing the factorial. A claim is a pair $(f,n)$, about the call $f\,n$, with the postcondition that the result is $n!$; the cell holds a function together with its claims at every argument. The claim $(\mathit{fact}_l, n)$ is established with no induction on $n$. Against a global knowledge $G$, after the beta step, the proof reads the cell, finds some $f'$ with the claims $G(f',m)$, runs the claim $(f', n-1)$ by the licence, and multiplies. The recursive call is not a claim that was established before: it is a claim of the knowledge that the proof is parametric in, and all the proof does with it is run it. The guard makes this sound, and the program that stores $\mathit{fact}_l$ in a fresh cell and calls the content of the cell at $5$ returns $120$ if it returns (`Knowledge.KnotFactorial.main_result`). The function $\lambda n.\ (!l)\,n$ has the same claims by the same proof; that is partial correctness. For total correctness the same claims are ordered by their argument, the same proof uses the hypothesis that the claims below run where it used the licence, and the program terminates (`Knowledge.KnotFactorial.main_total`). The order is what excludes $\lambda n.\ (!l)\,n$, which runs the claim at its own argument. In both proofs the induction, or the coinduction, is in the closing and not in the proof of the claim.

### 2.3 With the stratified model

Storage (§2.1) applies to claims, and this is where claims meet the tower (`ProgramLogic/Combined/AtLevel.lean`). A configuration is *below* $b$ when its mask lies below $b$ and its postcondition fits at $b$ (`ConfBelow`). A judgment over the names below $b$ (the invariant names of rank below $b$), at the empty hypotheses, fits at $b$ at every configuration below $b$ when world satisfaction, the state interpretation and the postcondition of forked threads fit at $b$ and the call specification preserves fitting: for a family that fits at the configurations below $b$ (`FitsConf`), its calls at those configurations fit at $b$ (`CallSpec.FitsAt`). The judgment is the greatest fixed point of its step, and the step preserves those families (`fits_pwp_of`, `ProgramLogic/Ranks/WeakestPre.lean`). The licence of a knowledge that fits preserves fitting. So the validity of §2.2 over the names below $b$ maps the knowledges that fit at $b$ to knowledges that fit at $b$, for claims whose masks lie below $b$ and whose world satisfaction and postconditions fit at $b$ at every knowledge that fits, with a state interpretation and a postcondition of forked threads that fit. So every global knowledge fits at $b$, and so does what is known (`Claims.AtLevel.fits_valid`, `Claims.AtLevel.fits_global`, `Claims.AtLevel.fits_known`):

* what is known at the level $\mathrm{succ}\ r$ is stored in invariants of rank $r$, and its weakest preconditions open the invariants of rank $r$: a claim is stored at the rank that it opens, which neither native storage nor a floor can do;
* a claim that is known at a level is a weakest precondition in every larger world (a larger domain, at a decoder that agrees below the smaller one), at any hypotheses and against every call specification, with no quantification and no licence; so it is a claim of every family of claims over such a world, and the theorems of the lower level apply as they are. The level above of the formula language is built on this (`docs/two-foundations.md` §5).

*Claims need no tower.* The judgment and the claims are stated over any separation logic with a registry of invariants, and the registry has a model with no ranks (`Model/Inv/Flat.lean`): a base resource and a cell for every name, with labels of a type given before the propositions. Labels are first-order there, so an invariant holds only what the decoder gives a label. That is enough for claims. A callback that puts itself in a cell and runs the previous occupant is proved once, by knowledge alone, against an interface that asks for the equation of the decoder at the label of a cell only at the generated knowledges (`Examples/ProgramLogic/Foundations/Callback.lean`). On the flat world the label of a cell is its location and the decoder is the body of the cell, so the equation holds by definition, and the program that runs the callback is safe from the empty heap (`Foundations.CallbackFlat.demo_safe`). It is not enough for a proposition chosen by a client, which an invariant holds only if the decoder already gives it to a label.

*What the ranks are for.* In the tower a rank does two jobs for a stored proposition. One is native storage: a rank stores, uncoded, every proposition that fits at it, and besides those only the meanings of its names (`storable_iff`), which gives saved propositions, exact unfolding and libraries that are generic in a proposition of their client. The other is ordering a stored judgment below the invariants it opens. For claims the knowledge does the second job, and it leaves the first alone. Fitting is what lets claims *coexist* with native storage and floors over one decoder. The proof of the callback holds on the tower as it is (`Examples/ProgramLogic/Foundations/CallbackTower.lean`): the decoder reads the knowledge at a cell of rank $r$ through a floor at $\mathrm{succ}\ r$, every generated knowledge fits there, and so the floor changes nothing where the interface asks (`Foundations.CallbackTower.read_supported`, `Foundations.CallbackTower.realizes`). A client then chooses any proposition $P$ that fits at $\mathrm{succ}\ r$ and keeps it next to a task in an invariant of rank $\mathrm{succ}\ r$; it opens the invariant, puts $P$ back and runs the task (`Foundations.CallbackTower.outer_run`), and the proof of the callback never sees $P$. At rank $0$ the decoder with no floor selects the same tasks, by `same_on_support` (`Foundations.CallbackDecoder.same_tasks`). The formula language needs no floor: a call leaf reads as its claim at every knowledge, the reading fits at $\mathrm{succ}\ r$ at every knowledge that fits there (`Formula.Level.fits_eval`), and every global knowledge does (`Formula.Level.fits_global`).

### 2.4 The devices of the prototype, in one table

Every device by which a resource of the prototype refers to code or to itself is a choice of knowledge, a validity, a way to obtain a consistent knowledge, and a closing.

| device | the knowledge | validity | variance | how a consistent knowledge is obtained | closing |
|---|---|---|---|---|---|
| coinduction hypotheses of the judgment (`gwp … r g`) | configurations assumed to be in the judgment | one step of the program | monotone | parameterized greatest fixed point; accumulation | the step: a hypothesis is released by a step |
| interface (a call specification, `CallSpec`) | operations that the program uses without implementing them | the specification of each call | monotone | a hypothesis of the proof | none in the logic: a closed program is against the empty interface |
| invariants | the registry of names and labels, growing at run time | world satisfaction | — | allocation | adequacy, from the empty registry |
| native storage, floor | none: the rank | | only lower ranks | recursion on the rank, exact | none |
| **claims** | a family $C \to \mathit{Prop}$ | a step into the judgment over the decoder at the knowledge, against its licence | mixed | what is known (§1.2), the inclusion only | Theorem 6 (the guard), or a measure (Theorem 5) |

The first row is the greatest fixed point of a monotone step, the judgment itself. The second is used by the rule of a call (`CallSpec.gwp_call_le`) and is not closed in the logic: modules verified apart are linked by instantiation (`docs/two-foundations.md` §5), and a closed program is against the empty interface. The third grows by allocation and is closed by adequacy. The fourth is recursion on the rank, which knowledge does not cover, because it builds the propositions on which knowledge is defined; it is stratification alone. The last is the general case, in the open world; it needs no tower, and with one it is stored at the rank that it opens (§2.3). Its closing is Theorem 6: the licence of a knowledge is a call specification each of whose calls is implemented by a step into the client's judgment. It may instead be closed by a measure, which is the model's. What the knowledge of claims adds to a call specification is that the *world* depends on it too, which is why its consistency cannot be had from Knaster–Tarski.

### 2.5 What is given up

* Only the inclusion $K \le V(K)$ holds. A claim that is valid at $K$ and not robustly is not known. An exact solution needs a regime and a cut. In the program logic, a known claim gives its plain weakest precondition at what is known (the weakest precondition of its expression over the decoder at $K$, against the empty interface), and the converse, a *bridge*, fails in general (`Formula.PlainNotKnown.not_known_of_plain`): the knowledge at which every claim is $\mathsf{True}$ is global. So replacing what is known by plain weakest preconditions in a proposition, or back, needs a bridge at the claims of one sign (§2.6).
* A cut is a choice. Knowledges at different cuts need not combine (§1.3); the open world is the cut that every client shares.
* The claims are indices of a first-order type fixed with the decoder, as the labels are. This is a closed world of specifications: one shape per constructor of $C$, or, in the formula language (`docs/two-foundations.md` §5), what a formula over the signature of the world expresses. Libraries add fragments and binder types, but a world fixes its signature when it is made, and a table of propositions cannot contain every proposition.
* A formula is more than its reading. An operation of the formula language may observe the formula of a child, as the handle of an invariant does, and a child under it is not replaced by another formula with the same meaning: two formulas that read alike at every knowledge are distinct names (`Formula.NoRewriteUnderHandle.equal_reading_distinct_tags`).
* A proof of a claim is parametric in the knowledge, so every lemma it uses about the invariants that hold claims is stated at an arbitrary global knowledge. Lemmas about code that does not touch such invariants are not affected.
* The licence is for running code. A claim about a view shift has an elimination at $K$ and a closing by a measure (§2.1), and no closing by a guard: an update has no step. So a parametric proof can apply a stored view shift of its own knowledge only below it in a well-founded order; the known paradoxes of invariants that are opened without a later are of this kind.
* For total correctness the stored code that a claim runs must decrease a measure. What it opens and stores is not constrained.

### 2.6 What is fundamental and what is derived

The theory has two parts, a model and a program logic, and the theory of self-reference is in the model.

*The model: stratification and knowledge at a cut.* Stratification says where a stored proposition lives. What is stored has a lower rank, its meaning is defined by recursion on the rank, and no equation is solved. Knowledge at a cut says what a proposition means that refers to itself at its own rank. For any validity and any cut there is a consistent knowledge inside the cut, and every consistent knowledge is one; a claim of it is introduced by a proof that is parametric in the knowledge and eliminated by unfolding; and what is known at a cut that fits is stored at the rank that it speaks of (Theorem 2, §2.1). Neither does the work of the other. Knowledge does not say where a proposition lives, and stratification gives no meaning to a definition that mentions itself at its own rank (§2.1). The two are independent, and each is of use alone: stratification stores a proposition that a client chooses, and then the receipt of that storage one rank up, with no knowledge (`Examples/Model/Foundations/Storage.lean`); knowledge selects what is known of claims that have no exact solution, and closes a callback that stores itself, with no tower (`Examples/Model/Foundations/TwoClaims.lean`, §2.3). They meet in one induction, storage (§2.1). Knowledge at a cut is the impredicativity of the prototype, the tower is where it is stored, and both are in the model: a stored update opens the invariant that stores it, and no program is involved (§2.1). Knowledge adds no primitive to the order base: what is known is the meet of an inductively defined class, and the cut is one more parameter.

*The exact solutions and the measure are libraries.* Each assumes something of the validity, a variance or an order on the claims, and each is derived from knowledge at a cut: for a monotone validity the least and the greatest fixed points are knowledge at the least closed cut and in the open world (§1.5), and a measured validity is closed by Theorem 5 at any cut.

*The program logic: a monotone judgment with a guard.* The judgment relative to assumptions (hypotheses and a call specification) is a greatest fixed point of a monotone step, taken by parameterized coinduction. It is not a second theory of self-reference. What the program logic adds is the guard: Theorem 6, which lets a proof of a claim run a claim of the knowledge that it is proved against after a step, and which removes the licence of a knowledge. The model cannot have it, because the model has no step (§2.1).

*Positions and replacement are about claims, not syntax.* Where a claim occurs in a proposition decides which knowledge may replace another there. A *polarity* gives the claims in a positive position and those in a negative one (a claim in a mixed position is in both), and a predicate of the knowledge *moves along* it when it is preserved by replacing the knowledge by one that is larger at the positive claims and smaller at the negative ones; there is one rule per connective, and the left of a wand moves along the flipped polarity. A known claim gives its plain weakest precondition at what is known, so in a predicate that moves along a polarity, replacing what is known by the plain weakest preconditions (*withdraw*) is free at the positive claims, and replacing them by what is known (*deposit*) is free at the negative ones; the other direction needs a bridge (§2.5). Replacement is a judgment about a predicate of the knowledge, in any BI and for any type of claims, so it is a library of claims, in the knowledge foundation, and the formula language applies it to the meanings of its codes (`docs/two-foundations.md` §5, "Positions and replacement"). A move neither proves a predicate nor establishes a claim.

## 3. Related work

**Relation transition systems** (Hur, Dreyer, Neis, Vafeiadis, "The marriage of bisimulations and Kripke logical relations", POPL 2012) introduce the global knowledge $G$ to make a bisimulation-style proof of the equivalence of higher-order stateful programs compositional. A local knowledge $L$ is a function of $G$; it is *consistent* when, for every global knowledge $G$ that contains $L(G)$, functions related by $L(G)$ beta-reduce to expressions related relative to $G$, where a call of $G$-related functions is an allowed move. Their Lemma 1 (the union of consistent local knowledges is consistent) is the modularity of robust knowledge of §1.4: a knowledge above a join of robust knowledges is above each of them. Their external call is the licence, their beta-reduction is the guard, and their adequacy is Theorem 6 at the least global knowledge. Their heap relations depend on $G$ as our decoder does. The concluding section of the paper names the robust post-fixed point and its Tarski theorem and relates it to Mendler-style recursion. **Parametric bisimulations** (Hur, Neis, Dreyer, Vafeiadis, "A logical step forward in parametric bisimulations", technical report MPI-SWS-2014-003) express consistency as a post-fixed point of a monotone function on local knowledges (their Definition 3 and Lemma 2), so that the greatest consistent local knowledge is its greatest fixed point and proofs about it are incremental; this is the robust form of §1.4. What is different here: the statement is about an arbitrary map on a lattice, with a class of admissible knowledges; the knowledge is a family of propositions of a separation logic and is itself stored in invariants; ownership takes the place of the transition systems of the heap; the stratified model and the knowledge are composed (§2.1, §2.3); and total correctness has its own closing.

**Nola** (Matsushita, Tsukada, "Nola: later-free ghost state for verifying termination in Iris", PLDI 2025) removes the later modality from invariants by storing syntactic formulas, whose interpretation is a parameter of the invariant mechanism. Where the interpretation should mention judgments about itself (their example is an invariant up to semantic equivalence of its content), the paper introduces *magic derivability*: the semantics of formulas and of judgments is parameterized over a *derivability candidate* $\delta$, the set $\mathit{Deriv}$ of candidates is the least set closed under the semantics of judgments and under conjunctions, and the derivability $\mathit{der}$ is the conjunction of all candidates. This is §1.2 exactly: $\mathit{Deriv}$ is the generated class $D$ for the semantics of judgments as the validity, $\mathit{der}$ is $\bigwedge D = K$, their soundness rule is the consistency of Theorem 1(2), and their rule for deducing a judgment at every candidate from its semantics at every candidate is an instance of the induction of Theorem 1(5). The paper remarks that $\mathit{der}$ is the greatest fixed point when the semantics is monotone (Theorem 1(7)). So the global knowledge of relation transition systems and the derivability of Nola are one construction, robust knowledge, at the two extreme classes of admissible knowledges, and the optimality of §1.4 compares them. We learned the canonical class from Nola. What is different here: the judgments are weakest preconditions about stored code, closed by Theorems 5 and 6; storage is native in the stratified model: a rank stores, with no syntax, every proposition that fits at it (§2.1), and what is known is stored at the rank that it opens (§2.3). A syntax is one layer above the combination of the two, used where a stored contract mentions a claim of its own rank (`docs/two-foundations.md` §5). There it is close to Nola's: a *call leaf* stands for a claim, a judgment about code, and is read at the knowledge, as Nola's semantics is read at a derivability candidate, and what is known for the validity of the claims is the counterpart of the derivability. It differs in two ways. The meaning of the operations is a parameter of the syntax, a *level*, where in Nola the syntax is a parameter of the invariants, and the syntax is open: its operations come in fragments that libraries add. And a *native leaf* holds a proposition of the rank as it is, with no syntax for it. A call leaf reads as its claim at every knowledge; where it is stored is said by the stratified model and not by the syntax, since its reading fits at the successor of the rank at every global knowledge (§2.3).

**CRIS** (CRIS-lean, https://github.com/snu-sf/CRIS-lean, commit ab32103) is the source of the pattern of the open syntax of the formula language (the repository `NOTICE`; `docs/two-foundations.md` §5): a fragment is a family of operations with the positions of their children, a signature is a family of fragments, a library asks that its fragment and its interpreter be at a slot of the signature, and a reduction theorem lets it reason without unfolding the assembled interpreter. What differs here: CRIS stratifies its syntax, the syntax of each stage being the carrier of the next, where here one formula type is read at a rank of the stratified model, over the predicates on the world below it, so a native leaf holds a predicate and not a syntax for it; and a claim is not an operation of a fragment but a call leaf, read at the knowledge, so an algebra never sees the knowledge.

**Parameterized coinduction** (Hur, Neis, Dreyer, Vafeiadis, "The power of parameterization in coinductive proof", POPL 2013) parameterizes a greatest fixed point over the accumulated knowledge of the proof so far. It is the positive case: the parameter occurs monotonically, so nothing is quantified and the result is exact. The judgment of the prototype is defined by its generalized form, and the coinduction hypotheses and interfaces of §2.4 are its knowledge. The robust form extends the same idea to parameters of mixed variance, at the price of exactness.

**Approximation fixpoint theory** (Denecker, Marek, Truszczyński) studies non-monotone operators through approximations on intervals $[x,y]$; the *ultimate approximation* of $V$ maps $[x,y]$ to the meet and the join of $V$ over the interval. The robust form with every knowledge admissible is its lower half at the intervals $[x,\top]$. We have not pursued this connection further.

## 4. Lean

All statements of Parts 1 and 2 are proved in `no-step-index/` with no `sorry` and no axiom beyond `propext`, `Classical.choice` and `Quot.sound`. Paths are relative to `no-step-index/NoStepIndex/`. The package is divided as in §2.6. Part 1 but for Theorem 6 is in the model, in `Model/Knowledge/`: Theorems 1 to 3 in `Knowledge.lean`, `Cut.lean` and `Robust.lean` (with the monotone envelope), Theorem 1(7) and Proposition 4, which assume monotonicity, in `Monotone.lean`, and the measure and Theorem 5 in `Measure.lean`. Storage, where knowledge meets the tower, is in `Model/Combined/Support.lean`. The closing theorem of Theorem 6 is in the core of the program logic, `ProgramLogic/Coinduction/GPaco.lean`, and its application to claims in `ProgramLogic/Knowledge/Claims.lean`.

One remark on what is derived from what. The definitions of Part 2 are those of Part 1 on the lattice of families of propositions, ordered by pointwise entailment: what is known of claims is `Lattice.known` of their validity (`Claims.known`), its global knowledges are `Lattice.Generated` (`Claims.Global`), knowledge at a cut is `Lattice.knownAt`, and the total validity is `Lattice.measured`. So the rules of Part 1 are entailments at each claim, and `Model/Knowledge/BIKnowledge.lean` adds only those that say more in a logic. The theorems about what is known, the inductive closing (`Claims.TConsistent.twp` is `Lattice.le_of_le_measured`) and fitting (`fits_generated` is `Lattice.Generated.mem`) are instances too. The coinductive closing of §2.2 is one application of the closing theorem: `Claims.Consistent.pwp_close` is `Lattice.gpaco_bot_le_gpaco_bot_of_apply_le` at the relative step, the plain step and the closure of the judgment, with the licence law `Claims.Consistent.wpStep_iface` as its hypothesis.

A blank file cell means the file of the row above.

| this note | Lean | file |
|---|---|---|
| consistent; §1.1, no consistent upper bound | `Lattice.Consistent`, `Lattice.exists_consistent_no_upper_bound` | `Model/Knowledge/Knowledge.lean` |
| the generated knowledges; what is known | `Lattice.Generated`, `Lattice.generated_top`, `Lattice.known` | |
| Theorem 1 (1), (2) | `Lattice.generated_known`, `Lattice.Generated.known_le`, `Lattice.Generated.known_le_apply`, `Lattice.known_consistent` | |
| Theorem 1 (3), (4) | `Lattice.known_coind`, `Lattice.le_known`, `Lattice.known_eq_sInf`, `Lattice.known_mem` | |
| Theorem 1 (5), (6) | `Lattice.Generated.mem`, `Lattice.same_generated`, `Lattice.same_known` | |
| Theorem 1 (7) | `Lattice.known_generated_eq_gfp` | `Model/Knowledge/Monotone.lean` |
| §1.2, two claims with no exact solution: the first is known, the second is not | `Foundations.TwoClaims.valid`, `Foundations.TwoClaims.first_known`, `Foundations.TwoClaims.second_not_known`, `Foundations.TwoClaims.no_solution` | `Examples/Model/Foundations/TwoClaims.lean` |
| §1.3, the cut | `Lattice.cutAt`, `Lattice.knownAt` | `Model/Knowledge/Cut.lean` |
| Theorem 2 (1), (2) | `Lattice.knownAt_le`, `Lattice.knownAt_consistent`, `Lattice.le_knownAt` | |
| Theorem 2 (3), (4), (5) | `Lattice.knownAt_self`, `Lattice.consistent_iff_exists_knownAt`, `Lattice.cutAt_top`, `Lattice.knownAt_top`, `Lattice.knownAt_eq_apply` | |
| robust, robust form; Theorem 3 (1) | `Lattice.Robust`, `Lattice.robust`, `Lattice.robust_le_apply`, `Lattice.le_robust`, `Lattice.robust_monotone`, `Lattice.robust_iff` | `Model/Knowledge/Robust.lean` |
| what is known among $A$; Theorem 3 (2) | `Lattice.knownAmong`, `Lattice.knownAmong_unfold`, `Lattice.robust_knownAmong`, `Lattice.Robust.le_knownAmong` | |
| Theorem 3 (3), (4) | `Lattice.robust_known`, `Lattice.knownAmong_generated`, `Lattice.knownAmong_le_known` | |
| §1.4, the monotone envelope, the greatest monotone map below $V$; its greatest fixed point need not be a fixed point of $V$ | `Lattice.env`, `Lattice.env_monotone`, `Lattice.env_le`, `Lattice.le_env_of_monotone`, `Lattice.env_not`, `Lattice.exists_gfp_env_ne` | |
| Proposition 4 (1), (2) | `Lattice.le_knownAt_of_monotone`, `Lattice.knownAt_eq_apply_of_monotone` | `Model/Knowledge/Monotone.lean` |
| Proposition 4 (3) | `Lattice.known_generated_eq_gfp`, `Lattice.knownAt_lfp`, `Lattice.lfp_le_knownAt` | |
| Proposition 4 (4) | `Lattice.known_eq_apply` | `Model/Knowledge/Knowledge.lean` |
| measured validity, Theorem 5 | `Lattice.guard`, `Lattice.measured`, `Lattice.le_of_le_measured`, `Lattice.knownAt_measured_le` | `Model/Knowledge/Measure.lean` |
| Theorem 6: the closing theorem, up to a closure that need not be compatible with the step; accumulation | `Lattice.gpaco_bot_le_gpaco_bot_of_apply_le`, `Lattice.gpaco_bot_le_rclo_step`, `Lattice.gpaco_cofix` | `ProgramLogic/Coinduction/GPaco.lean` |
| simulation at the identity, from every family | `Lattice.gpaco_le_gpaco` | |
| at the weakest precondition, its monotonicity in the world | `gwp_mono_world`, `pwp_mono_world` | `ProgramLogic/Judgment/World.lean` |
| §2.1, an update is neither monotone nor antitone in its world | `Limits.WorldUpdate.not_monotone_worldUpd`, `Limits.WorldUpdate.not_antitone_worldUpd` | `Examples/Model/Limits/WorldUpdate.lean` |
| §2.1, no solution | `Limits.NegativeFixpoint.no_negative_fixpoint` | `Examples/Model/Limits/NegativeFixpoint.lean` |
| §2.1, what is known, in the logic: introduction, coinduction for one claim and along a map of claims, the two rules converse to each other; what is known is valid where every claim is $\mathsf{True}$ | `known_intro`, `known_fix`, `known_coind_map`, `known_iff`, `known_elim_true` | `Model/Knowledge/BIKnowledge.lean` |
| §2.1, storage, where knowledge meets the tower; a measured validity fits where its judgments do | `FitsAll`, `FitsAll.sInf`, `FitsAll.inf`, `fits_generated`, `fits_known`, `fits_knownAt`, `fits_guard` | `Model/Combined/Support.lean` |
| §2.1, a body that reads what is known is stored by a name of rank $r$ and natively at $\mathrm{succ}\ r$; two validities that agree where they fit know the same | `two_routes`, `same_on_support` | |
| §2.1, the meaning of a name of rank $r$ fits at $\mathrm{succ}\ r$, and ghost state of rank $r$ can hold it | `Stratified`, `fits_dec`, `storable_name` | `Model/Ghost/Labels.lean` |
| §2.3, what a rank stores: what fits at it and the meanings of its names; with no names, what fits | `storable_iff`, `native_exact` | |
| §2.1, a stored update with no program: stored, run by a client, proved without running a stored claim; at a cut | `Foundations.StoredUpdate.fits_update`, `Foundations.StoredUpdate.dec_slot_update`, `Foundations.StoredUpdate.slot_run`, `Foundations.StoredUpdate.finish_update`, `Foundations.StoredUpdate.copy_update`, `Foundations.StoredUpdate.update_valid_true`, `Foundations.StoredUpdate.main`, `Foundations.StoredUpdate.main_adequate`, `Foundations.StoredUpdate.fits_updateAt`, `Foundations.StoredUpdate.slot_runAt` | `Examples/Model/Foundations/StoredUpdate.lean` |
| §2.3, a configuration below a rank, a family that fits at its configurations; a judgment over the names below a rank fits at it; a call specification that preserves fitting | `ConfBelow`, `FitsConf`, `fits_pwp_of`, `CallSpec.FitsAt` | `ProgramLogic/Ranks/WeakestPre.lean` |
| the licence: the family over a knowledge of the specifications of its members | `CallSpec.family` | `ProgramLogic/Judgment/CallSpec.lean` |
| §2.4, the rule of a call | `CallSpec.gwp_call_le` | `ProgramLogic/Judgment/Call.lean` |
| claims, licence, validity | `Claims`, `Claims.runOne`, `Claims.runSpec`, `Claims.valid`, `Claims.gwp_run`, `Claims.valid_of_pure_step` | `ProgramLogic/Knowledge/Claims.lean` |
| why the guard | `Claims.pwp_of_claim` | |
| the licence law; closing | `Claims.Consistent.wpStep_iface`, `Claims.Consistent.pwp_close`, `Claims.Consistent.pwp` | |
| what is known of claims | `Claims.Global`, `Claims.known`, `Claims.global_known`, `Claims.known_intro`, `Claims.known_fix` | |
| a known claim is a weakest precondition | `Claims.known_pwp` | |
| §2.3, a known claim in a larger world, and in another family of claims | `Claims.known_gwp_weaken`, `Claims.known_le_known` | |
| total correctness | `Claims.RunsBelow`, `Claims.tvalid`, `Claims.TConsistent.twp`, `Claims.TGlobal`, `Claims.tknown`, `Claims.tknown_intro`, `Claims.tknown_twp` | `ProgramLogic/Knowledge/ClaimsTotal.lean` |
| §2.3, claims at a level fit | `Claims.AtLevel`, `Claims.AtLevel.fits_valid`, `Claims.AtLevel.fits_global`, `Claims.AtLevel.fits_known`, `Claims.AtLevel.fits_tknown` | `ProgramLogic/Combined/AtLevel.lean` |
| a claim stored at the rank that it opens; Landin's knot | `Knowledge.StoredTask.knot_isTask`, `Knowledge.StoredTask.main_safe` | `Examples/ProgramLogic/Knowledge/StoredTask.lean` |
| §2.2, both closings on one program: the knot that computes the factorial | `Knowledge.KnotFactorial.fact_isFact`, `Knowledge.KnotFactorial.knot_isFact`, `Knowledge.KnotFactorial.main_result`, `Knowledge.KnotFactorial.fact_isFactT`, `Knowledge.KnotFactorial.main_total` | `Examples/ProgramLogic/Knowledge/KnotFactorial.lean` |
| §2.3, the registry of invariants with no tower: its model; ownership of a valid base is the premise of adequacy | `Flat.instRegistry`, `Flat.initW_holds` | `Model/Inv/Flat.lean` |
| §2.3, a callback that stores itself, proved once against an interface that asks for the decoder at the generated knowledges | `Foundations.Callback.Layout`, `Foundations.Callback.Layout.Realizes`, `Foundations.Callback.Layout.Realizes.exchange_task`, `Foundations.Callback.Layout.Realizes.demo_closed` | `Examples/ProgramLogic/Foundations/Callback.lean` |
| §2.3, the callback on the flat world | `Foundations.CallbackFlat.flat_safety`, `Foundations.CallbackFlat.realizes`, `Foundations.CallbackFlat.demo_safe` | `Examples/ProgramLogic/Foundations/CallbackFlat.lean` |
| §2.3, the callback on the tower, and a client that stores a private proposition next to a task one rank up | `Foundations.CallbackTower.level`, `Foundations.CallbackTower.read_supported`, `Foundations.CallbackTower.realizes`, `Foundations.CallbackTower.demo_safe`, `Foundations.CallbackTower.both_routes`, `Foundations.CallbackTower.save_both`, `Foundations.CallbackTower.outer_alloc`, `Foundations.CallbackTower.outer_run` | `Examples/ProgramLogic/Foundations/CallbackTower.lean` |
| §2.3, at rank $0$ the decoder with no floor selects the same tasks | `Foundations.CallbackDecoder.same_decoder`, `Foundations.CallbackDecoder.same_tasks`, `Foundations.CallbackDecoder.simple_stratified` | `Examples/ProgramLogic/Foundations/CallbackDecoder.lean` |
| §2.6, stratification alone: a receipt is stored one rank up | `Foundations.Storage.receipt_rank`, `Foundations.Storage.save_twice` | `Examples/Model/Foundations/Storage.lean` |
| §2.5, the plain weakest precondition; it is valid, it gives a known claim when it holds at every global knowledge or over a smaller world, and it is the known claim in special cases (a known claim gives it: `Claims.known_pwp`, above) | `Claims.plain`, `Claims.valid_of_plain`, `Claims.known_of_plain`, `Claims.known_of_subWorld`, `Claims.stable_call` | `ProgramLogic/Knowledge/Positions.lean` |
| §2.6, the rules of a claim in a negative and in a mixed position | `Claims.negative_elim`, `Claims.mixed_intro`, `Claims.mixed_elim` | |
| §2.6, replacement: a polarity, replacement along it, a predicate that moves along it, one rule per connective | `Polarity`, `Polarity.flip`, `Polarity.Rel`, `Moves`, `Moves.const`, `Moves.claim`, `Moves.sep`, `Moves.wand`, `Moves.forall`, `Moves.comp`, `Moves.elim` | `ProgramLogic/Knowledge/Replacement.lean` |
| §2.6, withdraw and deposit, with bridges; with no bridge; from what is known to every global knowledge | `Claims.withdraw`, `Claims.deposit`, `Claims.rel_withdraw`, `Claims.rel_deposit`, `Claims.positive`, `Claims.negative`, `Claims.Global.positive`, `Claims.Global.negative` | |
| §2.5, the plain weakest precondition at what is known does not give the known claim | `Formula.PlainNotKnown.not_known_of_plain`, `Formula.PlainNotKnownCall.not_known_of_plain_call` | `Examples/ProgramLogic/Formula/PlainNotKnown.lean`, `PlainNotKnownCall.lean` |
| §2.5, two formulas that read alike have distinct registry tags | `Formula.NoRewriteUnderHandle.equal_reading_distinct_tags`, `Formula.NoRewriteUnderHandle.eval_inv_wandCode` | `Examples/ProgramLogic/Formula/NoRewriteUnderHandle.lean` |

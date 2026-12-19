# Consistent knowledge

*How a specification refers to itself without a step index: a parameter, a quantifier, a cut, and a
closing argument*

A specification that mentions itself is an equation $X = V(X)$. If $V$ is monotone, the
Knaster–Tarski theorem solves it. If $V(X)$ mentions only strata of $X$ that lie strictly below the
one being defined, recursion on the stratum solves it. The specifications of a higher-order
concurrent separation logic are of neither kind. "This invariant holds a weakest precondition for a
program that opens this invariant" mentions the invariant on both sides of every update: its content
is assumed when the invariant is opened and owed when it is closed. A step-indexed logic writes the
equation with a later modality, solves it by contractiveness, and pays for every use with a step.
This note is about what can be done when there is no step index.

The technique comes from relation transition systems and parametric bisimulations (Hur, Dreyer,
Neis, Vafeiadis; §3). The self-reference is replaced by a parameter $G$, the *knowledge*, so that
nothing is circular for a fixed $G$. Close the knowledge that knows everything under the
specification and under meets: the knowledges so obtained are the *generated* ones, and what is
known is their meet, as in the *magic derivability* of Nola (Matsushita, Tsukada; §3). It is not a
solution of the equation. It satisfies the one inclusion that soundness uses, it exists for every
$V$, and a specification is established by a proof given at *every* generated knowledge that
contains what is being established (Theorem 1). One more parameter makes the construction the whole
theory: read the knowledge below a chosen knowledge, the *cut*, count as valid only what is below
it, and take what is known there. For every $V$ and every cut the result is consistent, and every
consistent knowledge is obtained in this way (Theorem 2). What is known is also the greatest
knowledge that is valid at every generated knowledge above it, and no other class of admissible
knowledges that the specification and meets preserve knows more (§1.4): this is why it is the
knowledge to take. The classical solutions of a monotone equation are values of knowledge at
particular cuts: the greatest fixed point at the cut $\top$, the least at the least closed cut
(Proposition 4).

The theory has two parts, and the package is divided by them. The *model* is the logic, stratified
storage and the theory of self-reference at one rank, which is knowledge at a cut. In the model
stratified storage and knowledge are theories of their own, neither of which imports the other (the
layer check of the package, `scripts/check-layers.py`, verifies it), and they meet in one induction,
by which what is known is stored at the rank that it speaks of (§2.1). The *program logic* is the
weakest precondition, call specifications and their closing, and claims about stored programs. It
adds one thing that the model cannot have, a guard: a step of a program, or a call of an operation
that the program uses without implementing it, which lets a proof use a stored claim of the
knowledge that it is proved against (§1.6, §2.6).

Part 1 is order theory. Part 2 instantiates it in a separation logic without later: what the model
gives with no program and where it stops, claims about stored programs on the tower, and the other
devices of the package in the same picture. The rules of knowledge use no rank, and knowledge
meets the stratified model (`docs/two-foundations.md` §2) in one rule, storage. Part 3 is related
work, and Part 4 maps every statement to its Lean name: all of Part 1 and Part 2 is mechanized in
the package `no-step-index/`.

## 1. Order theory

Throughout, $(L,\le)$ is a complete lattice, whose elements are called *knowledges*, and
$V : L \to L$ is an arbitrary map: no law is assumed of it. Read $x \le y$ as "$y$ knows at least
what $x$ knows" and $V(y)$ as "what is *valid* when the knowledge is $y$". In the application $L$
is a lattice of families of propositions indexed by *claims*, $y(c)$ is what the holder of the claim
$c$ holds, and $V(y)(c)$ says that the claim $c$ is justified when the stored claims are read by
$y$.

### 1.1 Consistency is not enough

A knowledge $x$ is *consistent* if

$$
x \le V(x) ,
$$

everything in $x$ is valid at $x$. Soundness arguments use only this inclusion (§1.6), so one does
not need a solution of $x = V(x)$. When $V$ is monotone the consistent knowledges are closed under
joins, their join is the greatest fixed point, and nothing else needs to be said. Without
monotonicity all of this fails.

* $V$ need not have a fixed point: negation on $\{0,1\}$.
* Consistent knowledges need not have a consistent upper bound. On the subsets of $\{a,b\}$ let
  $V(y) = \{a \mid b\notin y\}\cup\{b\mid a\notin y\}$. Then $\{a\}$ and $\{b\}$ are consistent, and
  no knowledge that contains both is.

The second failure is the important one. A consistent knowledge is justified *as a whole*: adding to
it may invalidate what was there. Two libraries, each with a consistent knowledge of its own stored
programs, need not have a consistent knowledge together, and a proof that has established some
claims cannot go on to establish more.

### 1.2 What is known

Let $\mathcal G$ be the least subset of $L$ that is closed under $V$ and under arbitrary meets: the
knowledges *generated* by $V$. It contains $\top$ (the empty meet), $V(\top)$, $V(V(\top))$, their
meets, and so on through the ordinals. A claim is proved against the generated knowledges, and
*what is known* is their meet:

$$
\mathsf{known} \;=\; \bigwedge \mathcal G .
$$

**Theorem 1 (what is known).** For every map $V$:

1. *Least.* $\mathsf{known}$ is generated, and it is the least generated knowledge.
2. *Elimination.* $\mathsf{known} \le V(y)$ for every generated knowledge $y$. In particular
   $\mathsf{known} \le V(\mathsf{known})$: what is known is consistent, with no hypothesis.
3. *Coinduction.* If $x \le V(y)$ for every generated knowledge $y$ above $x$, then
   $x \le \mathsf{known}$.
4. *Introduction.* If $z \le V(y)$ for every generated knowledge $y$, then $z \le \mathsf{known}$.
   Hence $\mathsf{known} = \bigwedge \{V(y) \mid y \in \mathcal G\}$: what is known is what is valid
   at every generated knowledge. So $\mathsf{known}$ has every property that is preserved by
   arbitrary meets and that $V(y)$ has at every generated $y$.
5. *Induction.* A property of knowledges that is preserved by arbitrary meets and by $V$ holds of
   every generated knowledge.
6. *Invariance.* If $V(y) = W(y)$ for every knowledge $y$ that $V$ generates, then $V$ and $W$
   generate the same knowledges and know the same. No law of $V$ or $W$ is assumed, and no solution
   is asked to be unique.
7. *A monotone validity.* If $V$ is monotone, $\mathsf{known}$ is the greatest fixed point $\nu V$.

*Proof.* (1) $\mathcal G$ is closed under meets, so $\mathsf{known} = \bigwedge \mathcal G$ is in
$\mathcal G$, and it is below every element of $\mathcal G$. (2) $V(y)$ is generated when $y$ is, so
$\mathsf{known} \le V(y)$ by (1); at $y = \mathsf{known}$ this is consistency. (3) By induction on
the generation of $y \in \mathcal G$, $x \le y$: if $x \le y$ with $y \in \mathcal G$, then
$x \le V(y)$ by the hypothesis; and $x$ is below a meet of knowledges that it is below. So
$x \le \bigwedge \mathcal G$. (4) The hypothesis of (3) holds. The equation is (2) and (4), and the
last statement follows from it. (5) is the induction principle of $\mathcal G$. (6) By induction on
its generation, a knowledge that $V$ generates is generated by $W$, since $V$ and $W$ agree at it.
Conversely the knowledges that $V$ generates are closed under meets and under $W$, which agrees with
$V$ there, so by (5) for $W$ they contain the knowledges that $W$ generates. The two classes are
equal, and so are their meets. (7) $\mathsf{known} \le \nu V$, since $\mathsf{known}$ is consistent
and $\nu V$ is the greatest consistent knowledge. Conversely, if $y$ is above $\nu V$ then
$\nu V = V(\nu V) \le V(y)$, so $\nu V \le \mathsf{known}$ by (3). $\qquad\blacksquare$

*A proof of a claim is parametric in the knowledge.* By (2) and (4), a claim is known exactly when
it can be justified at every generated knowledge, about which nothing is assumed except that it is
generated. A proof of a claim treats the stored claims abstractly: it may use them only in the ways
that every generated knowledge allows, which are the properties that $V$ and meets preserve (5). By
(3) a family of claims is justified together, each proof using the claims of the family, its own
among them, as claims of the knowledge that it is proved against.

*Two claims.* On the subsets of $\{a,b\}$ let $a$ be always valid and $b$ valid exactly when the
knowledge omits $b$: $V(y) = \{a\} \cup \{b \mid b \notin y\}$. The equation $x = V(x)$ has no
solution, since it asks that $b \in x$ exactly when $b \notin x$. Since $V(\{a,b\}) = \{a\}$ and
$V(\{a\}) = \{a,b\}$, the generated class is $\{a,b\}$, $\{a\}$ and their meets, and what is known
is $\{a\}$. The accepted claim is known and the paradoxical one is not
(`Tests/Model/Foundations/TwoClaims.lean`).

*Invariance* (6) says that what is known depends on the validity only at the knowledges that it
generates. Two definitions of a validity know the same as soon as they agree there. In Part 2, for a
validity that preserves fitting at a rank, it is enough that they agree at the knowledges that fit
(§2.1, §2.3).

### 1.3 Knowledge at a cut

What is known is taken at the cut $\top$: a proof of a claim must hold at every generated knowledge,
$\top$ included, at which everything is known. Take instead a knowledge $u$, the *cut*: knowledge
is read below $u$, and only what is below $u$ is valid. The validity at the cut $u$ is

$$
V_u(y) \;=\; V(y \wedge u) \wedge u ,
$$

and *what is known at the cut* $u$, written $\mathsf{known}_u$, is what is known for $V_u$: the
meet of the knowledges that $V_u$ generates. These are the *knowledges generated at the cut* $u$. No
law is asked of $V$, and none of $u$.

**Theorem 2 (knowledge at a cut).** For every map $V$ and every cut $u$:

1. *Existence.* $\mathsf{known}_u \le u$ and $\mathsf{known}_u \le V(\mathsf{known}_u)$. For any
   validity and any cut there is a consistent knowledge inside the cut, and whoever holds a claim of
   it may unfold the claim.
2. *Coinduction.* If $x \le u$, and $x \le V(y \wedge u)$ for every knowledge $y$ generated at the
   cut above $x$, then $x \le \mathsf{known}_u$. This is the introduction rule at a cut. A proof of
   a claim is parametric in the knowledge: it is given at every knowledge generated at the cut.
3. *Completeness.* If $x$ is consistent, then $\mathsf{known}_x = x$. So the consistent knowledges
   are exactly the $\mathsf{known}_u$: the construction loses nothing.
4. *The cut $\top$.* $V_\top = V$, so $\mathsf{known}_\top = \mathsf{known}$, what is known. It is
   the cut that needs no choice.
5. *Exactness.* If $V(\mathsf{known}_u) \le \mathsf{known}_u$, then
   $\mathsf{known}_u = V(\mathsf{known}_u)$.

*Proof.* (1) By Theorem 1(2) for $V_u$,
$\mathsf{known}_u \le V_u(\mathsf{known}_u) = V(\mathsf{known}_u \wedge u) \wedge u$. So
$\mathsf{known}_u \le u$, hence $\mathsf{known}_u \wedge u = \mathsf{known}_u$, and
$\mathsf{known}_u \le V(\mathsf{known}_u)$. (2) The hypotheses say that $x \le V_u(y)$ for every
$y \ge x$ generated at the cut, so $x \le \mathsf{known}_u$ by Theorem 1(3) for $V_u$. (3)
$\mathsf{known}_x \le x$ by (1). Conversely, if $y \ge x$ then $y \wedge x = x$, and $x \le V(x)$;
so $x \le \mathsf{known}_x$ by (2). (4) $y \wedge \top = y$. (5) is (1) and antisymmetry.
$\qquad\blacksquare$

A sixth rule, *storage*, is where knowledge meets the stratified model, and it is in §2.1: what is
known at a cut that fits at a rank can be stored at that rank.

*Knowledges combine at one cut and not across cuts.* At one cut, knowledges that are justified
separately are justified together. Let $x$ and $x'$ be below $u$, each valid at every knowledge
generated at the cut above it. A knowledge above $x \vee x'$ is above each, so $x \vee x'$ is valid
there too, and $x \vee x' \le \mathsf{known}_u$ by (2). Across cuts this fails. By (3) the
knowledges $\{a\}$ and $\{b\}$ of §1.1 are $\mathsf{known}_{\{a\}}$ and $\mathsf{known}_{\{b\}}$,
and they have no consistent upper bound. So a cut is a choice, and the theory says where the choice
is made. The cut $\top$ is the one that every client can share.

*What the cut is for.* At the cut $\top$ a claim must be justified against every generated
knowledge, $\top$ among them, which knows everything. At a cut $u$ the generated knowledges are read
below $u$. The cut is the parameter by which the exact solutions of the monotone regime (§1.5) are
values of the one construction.

### 1.4 Robust knowledge

Why this knowledge and not another? A claim of $\mathsf{known}$ is justified at every generated
knowledge above it. This section takes that property, *robustness*, as the definition, for any class
of admissible knowledges in place of the generated one, and shows that $\mathsf{known}$ is the
greatest robust knowledge for the generated class and that no other class that $V$ and meets
preserve knows more.

Fix a set $A \subseteq L$ of *admissible* knowledges (it may be all of $L$). A knowledge $x$ is
*robust* if it is valid at every admissible knowledge above it:

$$
\forall y \in A.\quad x \le y \;\Longrightarrow\; x \le V(y) .
$$

The justification of a robust knowledge does not depend on what else is known. The *robust form*
of $V$ is

$$
\hat V(x) \;=\; \bigwedge\ \{\, V(y) \mid y \in A,\ x \le y \,\} ,
$$

and *what is known among* $A$, written $\mathsf{known}_A$, is the greatest fixed point of
$\hat V$. With every knowledge admissible it is written $\mathsf{known}_L$.

**Theorem 3 (robust knowledge).** For every map $V$ and every set $A$:

1. *The robust form.* $\hat V$ is monotone, and $x$ is robust exactly when $x \le \hat V(x)$.
2. *Existence.* $\mathsf{known}_A$ is robust, and every robust knowledge is below it: it is the
   greatest robust knowledge.
3. *The generated class.* $\mathsf{known}$ is robust among $\mathcal G$, and
   $\mathsf{known}_{\mathcal G} = \mathsf{known}$.
4. *Optimality.* For every class $A$ that is closed under arbitrary meets and under $V$,
   $\mathsf{known}_A \le \mathsf{known}$; in particular $\mathsf{known}_L \le \mathsf{known}$.

*Proof.* (1) $x$ occurs in $\hat V(x)$ only as a lower bound: a larger $x$ leaves fewer $y$ to take
the meet over. And $x \le \hat V(x)$ says that $x \le V(y)$ for every admissible $y$ above $x$. (2)
By (1) the robust knowledges are the post-fixed points of the monotone map $\hat V$, and its
greatest fixed point is the greatest of them (Knaster–Tarski). (4) Such a class contains
$\mathcal G$, by Theorem 1(5). So $\mathsf{known}_A$, which is valid at every admissible knowledge
above it, is valid at every generated knowledge above it, and $\mathsf{known}_A \le \mathsf{known}$
by Theorem 1(3). (3) $\mathsf{known}$ is robust among $\mathcal G$ by Theorem 1(2), so
$\mathsf{known} \le \mathsf{known}_{\mathcal G}$ by (2), and
$\mathsf{known}_{\mathcal G} \le \mathsf{known}$ by (4). $\qquad\blacksquare$

Two remarks on the definition.

*A parameter in place of the unknown.* In $\hat V$ the knowledge that is being defined occurs only
as a lower bound of the knowledge that $V$ mentions. However $V$ uses its argument, positively,
negatively, or both at once, the unknown itself occurs positively. This is the content of the slogan
that a parameter turns negative occurrences into positive ones. It is not the recipe "replace the
negative occurrences by a parameter $G$, solve the monotone equation in $X$, then find $G = X_G$":
the last step asks for a fixed point of an antitone map, and there is none in general. *All*
occurrences are replaced, nothing is solved for a fixed $G$, and the unknown returns only as the
bound $X \le G$.

*Necessity.* Order the knowledges by extension and read them as the points of a Kripke frame. Then
$\hat V(x)$ is "$V$ necessarily": valid at every admissible point that extends $x$. With every
knowledge admissible, $\hat V$ is the *monotone envelope* of $V$, the greatest monotone map below
$V$, and $\mathsf{known}_L$ is its greatest fixed point; that need not be a fixed point of $V$: for
negation on $\{0,1\}$ the envelope is constantly $0$.

The class $A$ is what a proof of a claim knows of the knowledge it is proved against: the more $A$
says, the more can be proved. The generated class $\mathcal G$ of §1.2 is the least class that is
closed under meets and under $V$, and optimality says that no class closed under them knows more. So
there are two extreme choices. With every knowledge admissible, a proof of a claim knows nothing of
the knowledge it is proved against except that it contains what is known; this is the choice of
relation transition systems. With the generated class, a proof also knows everything that $V$ and
meets preserve, and no side condition remains: this is the derivability of Nola, whose model is
literally $\mathcal G$ and $\bigwedge \mathcal G$ (§3). Optimality says that the second choice loses
nothing against any class in between. The rest of this note uses the generated class: what is
known is $\mathsf{known}$ of §1.2, which is defined with no robust form, and the properties that a
model wants of a knowledge (in Part 2: that it fits at a rank) are obtained by the induction of
Theorem 1(5) and are not part of the definition.

*Knowledge along a well-founded order.* The robust form also gives a meaning in strata. Let the
strata be ordered by a well-founded relation, each with its own lattice of knowledges, and let the
validity and the admissible knowledges of a stratum read the knowledge of the strata below. Take,
stratum by stratum, what is known among the admissible knowledges of the stratum at the knowledge
already taken below (`Lattice.knownStrat`): a stratum mentions the strata below exactly and itself
robustly. This knowledge is consistent at every stratum where it is admissible, so always with the
generated class (`Lattice.knownStrat_generated_consistent`), and if no stratum mentions itself it is
the only solution of the recursion on the strata (`Lattice.eq_knownStrat_of_const`).

Everything in §1.2 to §1.4 but Theorem 1(7) holds for every validity. §1.2 is the part of the core
of the package that is about self-reference (`Model/Knowledge/Knowledge.lean`, and in a logic
`Model/Knowledge/BIKnowledge.lean`); §1.3 is one file on it (`Model/Knowledge/Cut.lean`), which the
claims about programs do not use; §1.4 says why this knowledge, and the knowledge along a
well-founded order is built on it (`Extensions/Model/Knowledge/Strata.lean`). A statement that
assumes a variance or a measure is a library on the core (Theorem 1(7), §1.5, §1.6).

### 1.5 The monotone regime

The monotone regime says what knowledge at a cut is for a monotone validity. A cut $u$ is *closed*
when $V(u) \le u$.

**Proposition 4 (the monotone regime).** Let $V$ be monotone.

1. $\mathsf{known}_u$ contains every consistent knowledge below $u$: it is the greatest consistent
   knowledge below $u$.
2. At a closed cut $\mathsf{known}_u$ is a fixed point, the greatest one below $u$.
3. At the two extreme closed cuts it is the two extreme fixed points: $\mathsf{known}_\top = \nu V$
   and $\mathsf{known}_{\mu V} = \mu V$. And $\mu V \le \mathsf{known}_u$ at every closed cut: the
   least solution is what is known at every closed cut.
4. For any $V$, monotone or not, if $V(\mathsf{known}) \le V(y)$ for every generated $y$
   (monotonicity on the generated knowledges), then $\mathsf{known} = V(\mathsf{known})$.

*Proof.* (1) If $x \le u$ is consistent and $y \ge x$, then $x \le V(x) \le V(y \wedge u)$; so
$x \le \mathsf{known}_u$ by Theorem 2(2), and $\mathsf{known}_u$ is consistent and below $u$ by
Theorem 2(1). (2) If $u$ is closed, $V(\mathsf{known}_u)$ is consistent, since $V$ is monotone, and
below $V(u) \le u$; so $V(\mathsf{known}_u) \le \mathsf{known}_u$ by (1), and
$\mathsf{known}_u = V(\mathsf{known}_u)$ by Theorem 2(5). (3) $\mathsf{known}_\top = \nu V$ by
Theorem 2(4) and Theorem 1(7), and $\mathsf{known}_{\mu V} = \mu V$ by Theorem 2(3). Every
$\mathsf{known}_u$ at a closed cut is a fixed point by (2), so $\mu V$ is below it. (4)
$\mathsf{known} \le V(\mathsf{known})$ by elimination and $V(\mathsf{known}) \le \mathsf{known}$ by
introduction (Theorem 1(2), (4)). $\qquad\blacksquare$

So the classical ways of solving a monotone $x = V(x)$ are knowledge at particular cuts:
Knaster–Tarski at the cut $\top$ and at the least closed cut, and nothing is lost there. What the
regime adds to Theorem 2 is the choice of the cut, the proof that the cut is closed, and the proof
principle of the regime (induction for the least fixed point, coinduction below the cut for the
greatest). It assumes a variance, so it is a library and not part of the core. In general
$\mathsf{known}$ is not a fixed point of $V$ (the two claims of §1.2): a claim that is valid at
$\mathsf{known}$ and not at the generated knowledges above it is not known.

### 1.6 Closing: a measure and a guard

A knowledge is used by unfolding its claims. Outside the proofs of claims the knowledge is
$\mathsf{known}$, or $\mathsf{known}_u$, and each of its claims unfolds, by consistency. Inside a
proof of a claim it is not: the proof is given at every generated knowledge $G$ (Theorem 1(3), (4),
Theorem 2(2)), and a claim of $G$ that the proof finds does not unfold, because elimination is for
what is known and the proof is not at what is known. Since $\top$ is generated, the proof must in
particular hold where every claim is $\top$, and there a claim found gives nothing. There are two
ways to let a proof of a claim use the claims of the knowledge that it is proved against. A
*measure* is order theory, and it belongs to the model. A *guard* is a step of a program, and it
is what the program logic adds.

**A measure.** Let $\prec$ be a well-founded order on the claims and $V$ a validity, any map:
$V(y)(c)$ is, for instance, a masked update at the decoder of the knowledge $y$ (§2.1), or the total
weakest precondition there (§2.2). The *measured validity* of $V$ is

$$
V_\prec(y)(c) \;=\; \Bigl(\,\forall c' \prec c.\ y(c') \le V(y)(c')\,\Bigr) \Rightarrow V(y)(c) ,
$$

$V$ holds of the claim under the hypothesis that the claims below it entail theirs.

**Theorem 5 (inductive closing).** If $\prec$ is well founded and $y$ is consistent for $V_\prec$,
then $y(c) \le V(y)(c)$ for every claim $c$. No law of $V$ is used. In particular, at every cut $u$,
what is known for $V_\prec$ at $u$, written $\mathsf{known}_u$, satisfies
$\mathsf{known}_u(c) \le V(\mathsf{known}_u)(c)$.

*Proof.* Induction on $\prec$; the second statement is the first with Theorem 2(1).
$\qquad\blacksquare$

A proof of the claim $c$ may assume of the generated knowledge it is at that the claims below $c$
entail their validity by $V$, so it may use them, and Theorem 5 discharges the assumption at what is
known.

**A guard.** Let $L'$ be a second complete lattice, of *families of configurations*, and let a plain
weakest precondition be a greatest fixed point $\nu F_0$ of a monotone step $F_0 : L' \to L'$. A
weakest precondition *relative to* a knowledge $x$ has, besides the plain steps, the moves that $x$
*licenses*: for the knowledge of §2.2 the move "run the program of a claim that you hold". It is
the greatest fixed point of a larger monotone step $F_x \ge F_{0}$ (in general both depend on $x$,
since the knowledge also fixes what the stored propositions mean). Validity is defined through the
relative weakest precondition: $V(x) = \mathrm{val}_x(\nu F_x)$, where $\mathrm{val}_x(W)$ is the
knowledge of the claims whose program takes a *plain step* into the family $W$. (In the program
logic a plain step is a step of the program or a call of the operations that the program uses
without implementing them, §2.2.)

**Theorem 6 (coinductive closing).** Write $\nu F[g]$ for the greatest fixed point of a step $F$
that may assume the family $g$ after a step (parameterized coinduction; $\nu F[\bot] = \nu F$).
Suppose the *licence law* holds at $x$: if every claim of $x$ takes a plain step into $\nu F_x$,
then one step of the relative weakest precondition from itself is a plain one that may assume the
relative one, $F_x(\nu F_x) \le \nu F_0[g]$ for every $g \ge \nu F_x$. Then for a consistent $x$ the
relative weakest precondition is the plain one, $\nu F_x = \nu F_{0}$, and every claim of $x$ takes
a plain step into the plain weakest precondition.

*Proof.* By consistency the premise of the licence law holds, so
$\nu F_x = F_x(\nu F_x) \le \nu F_0[g]$ for every $g \ge \nu F_x$. A family that is below
$\nu F_0[g]$ for every $g$ that contains it is below $\nu F_0$ (accumulation of hypotheses).
$\qquad\blacksquare$

The proof uses the knowledge only through consistency and the licence law. It is one application of
the *closing theorem* of parameterized coinduction, which knows no knowledge: for monotone steps $F$
and $F_0$, if $F(\nu F) \le \nu F_0[g]$ for every $g \ge \nu F$, then $\nu F \le \nu F_0$; at a
consistent $x$ the licence law gives its hypothesis at $F = F_x$. In the program logic the closing
theorem closes any call specification each of whose calls takes a plain step into the weakest
precondition that uses it, and the licence of a consistent knowledge is one (§2.2). The closing
theorem holds also when the two fixed points are taken up to one closure (bind, weakening, updates),
as the weakest preconditions of a program logic are, and the closure need not be compatible with the
step: a fixed point up to a closure is below the closure of one step from itself, whatever the
closure. A second theorem compares two fixed points family by family (*simulation at the identity*):
if the closure of the first is below that of the second, and one step of the first from any family
$g$ is below the second fixed point with $g$ assumed after a step, then the first fixed point is
below the second. It gives the monotonicity of the weakest precondition in its bound, its decoder,
its call specification and its hypotheses. Both theorems are the identity case of a simulation along
a map that has a right adjoint and maps the first closure into the second, which carries a weakest
precondition across a translation of programs.

The content of Theorem 6 is in its two hypotheses. The licence law is a property of the program
logic (a licensed move under an evaluation context is replaced by the plain step of the claim,
followed by the context; §2.2). The plain step in $\mathrm{val}$ is the *guard*. Without it
validity would be $x \mapsto$ "the claims whose program is in $\nu F_x$", and every knowledge of
claims about programs that are not values would be consistent, since a claim that one holds is run
by its own licence. (A claim about a value with a false postcondition is not.) In the program logic
the plain step may be a call of the ambient call specification and not a step of the program. The
guard is what makes the circular justification "a stored claim is fine because running it leads to a
program that is fine relative to the stored claims" sound, and it is sound because the weakest
precondition is a *greatest* fixed point.

For a weakest precondition that is a least fixed point (total correctness) there is no such closing,
and there must not be: a program that stores in a heap cell a function that calls the content of
the cell, and then calls it, has a consistent knowledge and does not terminate (Landin's knot). The
licence is then replaced by the hypothesis of the measured validity, and the guard by the measure
(Theorem 5).

The two theorems are the two halves of one statement: the guard is the coinductive closing, and a
measure is the inductive closing. The order constrains which stored programs the program of a
claim *runs*. It does not constrain what the claim mentions, opens or stores: that is still governed
by the knowledge. The two are in different parts. A measure needs no step; it is a library of the
model. A guard is a step; Theorem 6 is in the core of the program logic, with the weakest
precondition, and the model, which has no step, cannot have it (§2.1).

## 2. In a separation logic without later

The setting is the package `no-step-index/` (its `README.md`; paths below are relative to
`no-step-index/NoStepIndex/`): a separation logic whose later modality is trivial, with invariants
over a *stratified* world, the tower (`docs/two-foundations.md` §2). World satisfaction, masked
updates $\mathsf{fupd}_{\beta,d}$ and the weakest precondition $\mathsf{pwp}_{\beta,d}\,J\ldots$ are
under a *bound* $\beta$, a rank or the top, whose invariants are those of the ranks below it, at a
*decoder* $d$ from the labels of invariants to propositions, and against a *call specification* $J$
of the operations that the program uses without implementing them. One step of the weakest
precondition against $J$, $\mathsf{wpStep}_{\beta,d}\,J\,W$, is a masked update followed by a step
of the program into the family $W$ or a call of $J$ in an evaluation context whose continuation is
in $W$; at the empty hypotheses the weakest precondition is the greatest fixed point of this step
(`pwp_eq_gfp`). The empty specification $\emptyset$ has no call, and the union $J \cup J'$ has the
calls of both. A mask is a set of names, and opening an invariant takes the enabled token of its
name.

### 2.1 Self-reference in the model, and where it stops

*Where the self-reference is not monotone.* An invariant of rank $r$ holds a label of rank $r$, and
the meaning of the label may speak of the invariants of rank $r$, the one that holds it included. It
is then an equation on the decoder: the meaning of the label is a proposition at the decoder that
this meaning defines. A masked update takes world satisfaction and gives it back, so it uses the
decoder on both sides: the update relative to a world $W$, `W -∗ |==> (W ∗ Q)`, is neither monotone
nor antitone in $W$ (`Limits/Model/WorldUpdate.lean`). An invariant that stores a program
stores a proposition about the weakest precondition of that program, which is built from such
updates: opening an invariant gives its decoded body and closing it asks for the body back. So the
equation "the body is the update, or the weakest precondition, at the decoder that this body
defines" is of mixed variance. In this logic there is no solution to hope for in general: a
proposition equivalent to the persistent statement that it implies falsity does not exist
(`Limits.Model.NegativeFixpoint.no_negative_fixpoint`).

*In the logic.* A knowledge is a family $G : C \to \mathit{Prop}$ over a type $C$ of claims, ordered
by pointwise entailment, and a validity $V$ is any map on such families. What is known,
$\mathsf{known}\,V$, and what is known at a cut, $\mathsf{knownAt}\,u\,V$, are the constructions of
§1.2 and §1.3 on this lattice, and their rules are its rules, which are entailments at each claim.
What is known has two rules, converse to each other,

$$
\mathsf{known}\,V\,c
\;\dashv\vdash\; \forall G.\ \ulcorner G \text{ generated} \urcorner \rightarrow V\,G\,c ,
$$

elimination at $\mathsf{known}\,V$ itself with no side condition, and coinduction for a family of
claims, each proved at the generated knowledges that contain the family. At a cut,
$\mathsf{knownAt}\,u\,V\,c \vdash u\,c$ and
$\mathsf{knownAt}\,u\,V\,c \vdash V\,(\mathsf{knownAt}\,u\,V)\,c$, with coinduction at the
knowledges generated at the cut, completeness, the cut $\top$ and exactness (Theorem 2).

*Storage at the rank that it speaks of.* Knowledge and the tower are theories of their own: neither
`Model/Knowledge/` nor `Model/Tower/` imports the other (`scripts/check-layers.py`). They meet in
one induction, in `Model/Combined/KnownFits.lean`. In the stratified model a proposition *fits at* a
rank $b$ when it observes only the world below $b$, the base and the ghost state of the ranks below
$b$, and what fits at $\mathrm{succ}\ r$ can be the meaning of a label of rank $r$, which ghost
state of rank $r$ holds. This is the only place where the tower enters, and it enters as a property,
not as a parameter. The knowledges that fit at $b$ are closed under meets. So, for any validity that
maps the knowledges that fit at $b$ to knowledges that fit at $b$, every generated knowledge fits at
$b$ by the induction of Theorem 1(5), and what is known is one of them (`fits_generated`,
`fits_known`). The same holds at a cut that fits at $b$, since the meet of two knowledges that fit
fits (`fits_knownAt`). This is the sixth rule of the theory, storage. At $b = \mathrm{succ}\ r$,
what is known is the meaning of a label of rank $r$, while its validity speaks of the ghost state of
rank $r$. More generally, let a label of rank $r$, of any family, mean a body that reads the
knowledge and that fits at $\mathrm{succ}\ r$ when the knowledge does. The body at what is known is
then stored as the meaning of the label, at rank $r$, and it fits at $\mathrm{succ}\ r$
(`storable_and_fits_known`). Fitting is not storage: a family with native labels, under an
interpretation that reads them as their lift, stores it natively at $\mathrm{succ}\ r$ as well
(`storable_of_fits`), which gives the body two routes of storage. The label may be held by any
library of ghost state, saved propositions as well as invariants, and the validity may speak of the
ghost state of rank $r$ of every library, the invariants of rank $r$ among it. This is the
impredicativity that the model has, for every validity that preserves fitting, and it mentions no
program. With the invariance of Theorem 1(6), the same induction compares two validities: if one of
them preserves fitting at $b$ and they agree at the knowledges that fit at $b$, they know the same
(`same_known_of_fitsAll`). A definition may be changed where no generated knowledge sees the change.

*What the model gives without a step* (`Tests/Model/Foundations/StoredUpdate.lean`). Let
$b = \mathrm{succ}\ r$, and let the validity of a claim be a masked update under the bound of the
rank $b$, at the decoder that reads the labels of rank $r$ by the knowledge, with every invariant
of rank $r$ in its mask. The validity is of mixed variance, and no variance of it is used. Three
things hold.

1. *It can be stored.* The validity preserves fitting at $b$, so what is known fits at $b$, and an
   invariant of rank $r$ holds a stored update that opens the invariants of rank $r$, that one
   included.
2. *Whoever takes it out can run it.* Outside the proofs of claims the decoder is the one of what is
   known. A client opens the invariant, takes the claim, unfolds it by elimination at what is known,
   and runs the update, which opens the invariant again. There is no condition on the client.
3. *The condition is on the proof that puts it in.* By introduction the update is proved at every
   generated knowledge $G$. It may open any invariant of rank $r$. What it finds at a native label,
   in a family that has them, has a fixed meaning and is used freely. What it finds at a label that
   the decoder reads by the knowledge is some $G\,c'$, which it may keep, move and put back, and may
   not run: the knowledge at which every claim is $\mathsf{True}$ is generated (the empty meet,
   `Lattice.generated_true`), so what is known is valid there (`Lattice.known_elim_true`).

A closed instance allocates the invariant from a body proved from its own handle and runs it, and
the adequacy of masked updates applies (`Tests.Model.Foundations.StoredUpdate.finish_run`,
`Tests.Model.Foundations.StoredUpdate.finish_adequate`). The same holds at any cut that fits.

*Where it stops.* One thing cannot be had so: an update stored at rank $r$ whose own proof runs a
stored update of rank $r$ that it finds in an invariant, and the update that runs itself first of
all.

* *With a measure it can.* Order the claims by a well-founded relation and take the measured
  validity of the update (§1.6). The proof of a claim may then run a stored claim below it, and
  Theorem 5 closes the knowledge at every cut. A measured validity fits wherever the validity it
  measures does, so its knowledge is stored like any other.
* *Without a measure it is refused, and it has to be.* An update has no step. A stored update that
  runs itself is a circular proof with nothing between the assumption and its use; the paradoxes of
  invariants that are opened without a later are of this kind (§2.5).

So the model gives impredicativity by itself and a closing by a measure. A proof of a claim that
runs a stored claim of its own knowledge, at no smaller measure, needs a guard, a step of a program.
That is the program logic (§2.2).

### 2.2 Claims

The weakest precondition of the program logic is a greatest fixed point of a monotone step, relative
to coinduction hypotheses and a call specification. What the program logic adds is the guard, and
claims about stored programs are where it is used.

*The decoder of a knowledge.* Fix a type $C$ of *claims*. The claim $c$ is a triple: an expression
$e_c$ at a mask $E_c$, with a precondition and a postcondition, which depend on the knowledge; a
claim with no precondition has the precondition $\mathsf{True}$ (`Claims`). A knowledge is a family
$G : C \to \mathit{Prop}$; $G(c)$ is what a holder of $c$ holds. The decoder is a function $d_G$ of
the knowledge: the body of an invariant mentions $G(c)$ where it would mention the weakest
precondition of $e_c$. For a fixed $G$ nothing is circular.

*The licence.* "Run a claim" is a call specification: from $G(c)$, the token of the claim, and its
precondition, the expression $e_c$ returns values that satisfy the postcondition of $c$. The stored
programs may also
call operations that the knowledge does not implement, an operation of the environment or a library
linked later. They form the *ambient* call specification $J$, fixed with the claims; with
$J = \emptyset$ the stored programs are closed. The weakest precondition relative to $G$ is
$\mathsf{pwp}_{\beta,d_G}$ against the licence joined with the ambient specification,
$\mathsf{licence}_G \cup J$.

*Validity.* The claim $c$ is valid at $G$ when, under its precondition $P_{G,c}$, $e_c$ takes one
step of the weakest precondition against $J$ alone, a step of the program or a call of $J$, into the
weakest precondition relative to $G$:

$$
V(G)(c) \;=\; P_{G,c} \mathrel{-\!\!\ast}
\mathsf{wpStep}_{\beta,d_G}\,J\ \bigl(\mathsf{pwp}_{\beta,d_G}\,(\mathsf{licence}_G \cup J)\bigr)
(E_c, e_c, \Phi_{G,c}) .
$$

The step is the guard: any step that is not a use of the licence. Without it every claim of $G$
about an expression that is not a value would be valid by running itself (`Claims.pwp_of_claim`). A
step of the program gives it (`Claims.valid_of_wpPre`; after a pure step,
`Claims.valid_of_pure_step`), and so does a call of $J$. $G$ occurs in the decoder (mixed variance),
in the licence and in the postcondition, and Theorem 1 does not care. What is known,
$\mathsf{known}$, is taken at the cut $\top$, among the knowledges that $V$ generates (§1.2). It has
the two rules of §2.1, converse to each other:

$$
\mathsf{known}(c)
\;\dashv\vdash\; \forall G.\ \ulcorner G \text{ generated} \urcorner \rightarrow V(G)(c) .
$$

A claim is *established* by a proof against an arbitrary generated knowledge. In that proof a claim
found in an invariant can be run (the licence) and can be deposited in an invariant again, and
nothing else is known of it; a claim established earlier is available because
$\mathsf{known} \le G$; a family of claims is established together by coinduction on the knowledge,
each proof using the others as claims of $G$ (a function that stores itself in the heap cell that
holds it; `Claims.known_cofix_map`); and whatever validity and meets preserve is known of $G$ by
induction. A weakest precondition of $e_c$ against $J$ alone, under the precondition of $c$, is
valid: it is one step against $J$
into weakest preconditions against $J$, which are weakest preconditions relative to $G$
(`Claims.valid_of_plain`). So one at every generated knowledge establishes the claim
(`Claims.known_of_plain`): an ordinary proof against the ambient specification is a proof of a
claim.

*Consequence.* A known claim is weakened as a specification is. With a resource $R$,
$\mathsf{known}(c)$ gives $\mathsf{known}(c')$ for a claim $c'$ about the same expression at a
larger mask, if at every generated knowledge $R$ and the precondition of $c'$ give, after a masked
update at the mask of $c'$, the precondition of $c$ and, from the postcondition of $c$, that of $c'$
after a masked update at the mask of $c$ (`Claims.known_consequence`): at each generated knowledge
the step of the validity of $c$ is weakened. A callback passed to a library that asks less of it
than its provider proved is handed over in this way.

*Closing a call specification.* Let $J'$ be a call specification and $J$ an ambient one. If each
call of $J'$ takes one step of the weakest precondition against $J$ into the weakest precondition
against $J' \cup J$,

$$
J'\bigl(\mathsf{pwp}_{\beta,d}\,(J' \cup J)\bigr)(E, e, Q)
\;\vdash\; \mathsf{wpStep}_{\beta,d}\,J\ \bigl(\mathsf{pwp}_{\beta,d}\,(J' \cup J)\bigr)(E, e, Q)
\qquad \text{for all } E, e, Q,
$$

then $J'$ is removed from that weakest precondition:
$\mathsf{pwp}_{\beta,d}\,(J' \cup J) \vdash \mathsf{pwp}_{\beta,d}\,J$ (`CallSpec.pwp_close`). This
is the closing theorem of the coinduction (§1.6) at the step against $J' \cup J$ and the step
against $J$. Its hypothesis, the licence law of $J'$, is one step against a union: a step of the
program and a call of $J$ stay, and a call of $J'$ under an evaluation context takes the step that
the hypothesis gives, after which the reduct and the context continue in the weakest precondition
against $J' \cup J$, which the guarded hypothesis contains (the bind rule, after the step, where the
guarded hypothesis is usable; `CallSpec.wpStep_union`, `CallSpec.wpStep_close`). The step that the
hypothesis asks for is the guard, as in validity. The closing serves a library implemented after its
clients were verified against its specification $J'$, and a specification of an operation derived
from another specification $J$ of the same operation, whose step is a call of $J$.

*Closing with a hidden library.* A client verified under a bound $\beta$ against $J' \cup J$ need
not see the library that implements $J'$: neither its persistent handles $R$ nor its invariants,
whose namespaces are in a set of names $T$. If each call of $J'$ at a mask that contains $T$, with
$R$, takes one step against $J$ into the weakest precondition that still has $J'$, and the calls of
$J$ keep $R$ above $T$ (`CallSpec.Frames`), then

$$
R \ast \mathsf{pwp}_{\beta,d}\,(J' \cup J)\,(E, e, \Phi)
\;\vdash\; \mathsf{pwp}_{\beta,d}\,J\,(E \cup T, e, \Phi)
$$

(`CallSpec.pwp_link`, `Extensions/ProgramLogic/WeakestPre/Link.lean`). Linking hides a set of names
under one bound: forked threads run at the full mask, which contains $T$, so no condition relates
$T$ and the bound. The proof is a simulation along the map that adds $R$ at the masks that contain
$T$. A specification that uses none of the weakest preconditions it is given keeps every frame
(`CallSpec.Frames.of_const`); a residual $J$ that runs a continuation at a mask without $T$ does
not. `Tests/ProgramLogic/WeakestPre/HiddenLibrary.lean` links a client, at the mask of the names
outside the library's namespace, with a counter kept in a private invariant, into a program at the
full mask (`Tests.ProgramLogic.WeakestPre.HiddenLibrary.main_closed`,
`Tests.ProgramLogic.WeakestPre.HiddenLibrary.main_safe`).

*Closing a knowledge.* A consistent knowledge implements its licence: a run of a claim of $G$, from
$G(c)$, at a mask that contains $E_c$ and with a postcondition weaker than that of $c$, is the step
of the validity of $c$, weakened (`Claims.Consistent.licence_step`). So over a consistent knowledge
the closing applies at $J' = \mathsf{licence}_G$, with the licence law
`Claims.Consistent.wpStep_relative`: the weakest precondition relative to the knowledge is the one
against $J$ alone (`Claims.Consistent.pwp_close`). No law of $J$ is needed. $\mathsf{known}$ is
consistent (Theorem 1(2)), so

$$
\mathsf{known}(c)
\;\vdash\; P_{\mathsf{known},c} \mathrel{-\!\!\ast}
\mathsf{pwp}_{\beta,d_{\mathsf{known}}}\,J\ (E_c, e_c, \Phi_{\mathsf{known},c}) ,
$$

with no side condition: a claim that is known is, under its precondition, a weakest precondition
against the ambient specification, over the decoder at $\mathsf{known}$ (`Claims.known_plain`).
Outside the proofs of
claims no licence is ever seen: a known claim is run at any coinduction hypotheses and against any
call specification that contains $J$. With $J = \emptyset$ the weakest precondition is closed and
adequacy applies. Otherwise the client closes $J$ when it implements it.
`Tests/ProgramLogic/Knowledge/Ambient.lean` goes the whole way: the claims of a stored program
that calls an operation $f$ are known from an ordinary weakest precondition against the
specification of $f$, a client runs them against it, and an implementation of $f$ takes a step of
the program at each call, so the specification is closed and the client is a weakest precondition
against the empty specification, to which adequacy applies
(`Tests.ProgramLogic.Knowledge.Ambient.client_closed`, `pwp_adequacy_heap`). At the interface of
the package a user writes a claim as `known(…)`, introduces it by a pure step of its program and
runs it at what is known (usage guide §7; `Sig.known_intro_pure_step`, `Sig.known_wp`).

*Importing a program that takes a step.* Validity at $G$ asks for a first step that is not a use of
the licence of $G$. A weakest precondition under a bound and at a decoder that $(\beta, d_G)$
extends, whose first step is a step of the program, a call of $J$ or a run of a claim from its
validity at $G$, into the weakest precondition relative to $G$, gives the validity at $G$ of a claim
about the same expression at a larger mask with a weaker postcondition (`Claims.valid_of_fupdLe`). A
run from the validity of a claim is a step, that of the validity. The imports below are instances of
it.

*Another family.* A claim $c$ that is known for one family of claims, against $J$, gives the known
claim $c'$ of another family, against $J'$, about the same expression at a larger mask
(`Claims.known_le_known`, an instance of `Claims.valid_of_fupdLe`), if at every generated knowledge
$G'$ of the other family the bound and decoder at $G'$ extend those at $\mathsf{known}$, what is
known for the first, the postcondition of $c$ at $\mathsf{known}$ gives that of $c'$ at $G'$, and
each call of $J$ is a call of $J'$ or a run, at $G'$, of a claim $c_1$ of the other family from the
token $\mathsf{known}'(c_1)$ of what is known for it. With $J \le J'$ the last condition holds. The
token is that of $\mathsf{known}'$, not of $G'$: the first step of the validity of $c$ may be a call
of $J$, and validity at $G'$ asks for a first step that is not a use of the licence of $G'$. A run
from $\mathsf{known}'(c_1)$ is such a step, since $\mathsf{known}'(c_1)$ is valid at every generated
knowledge (Theorem 1(2)); a run from $G'(c_1)$ would be one only if $G'$ were consistent, and a
generated knowledge need not be ($\top$ is generated). In this way a lower library, verified against
an ambient specification whose operations are runs of claims of the family above, is taken into that
family, whose known claims implement them. `Tests/ProgramLogic/Knowledge/Linking.lean` does this:
the claims of a lower library are known from the tokens of their calls against the specification of
a callback that asks a token $P(n)$ for its call at $n$, for every $P$
(`Tests.ProgramLogic.Knowledge.Linking.lower_known`); at $P(n) = \mathsf{known}'(c_n)$, the known
claim of the family above about the call of the callback at $n$, each call is a run of $c_n$ from
that token (`Tests.ProgramLogic.Knowledge.Linking.callback_le`), so the lower claims are known
claims above (`Tests.ProgramLogic.Knowledge.Linking.upper_twice`). The condition on $J$, an
inclusion at every generated knowledge $G'$, is stronger than closing $J$ at $G'$: the order on
call specifications tests a postcondition at every result, reachable or not. A licence can be
closed and yet not be included in the runs of the known claims at the top knowledge
(`Limits.ProgramLogic.LinkingLimit.licence_closed`,
`Limits.ProgramLogic.LinkingLimit.not_licence_le`), so a call from one library into another whose
postcondition depends on the knowledge needs an adapter. A weakest precondition against $J$ under a
bound and at a decoder that those at every generated knowledge extend is imported in the same way
(`Claims.known_of_fupdLe`).

*Parts that call each other.* Two libraries that call each other are not linked so:
`Claims.known_le_known` takes its tokens from claims already known above, and neither part is known
before the other. Each part exports instead the weakest precondition of its program against a call
specification that contains the calls of the other part, from any tokens, after a step of its own.
As operations, two call specifications are closed together when each call of the first takes one
step against $J$ and each call of the second one step against the first and $J$, into the weakest
precondition against both (`CallSpec.pwp_close_union`; a family, each member from its token,
`CallSpec.pwp_close_family`). As claims of one family, at a generated knowledge the calls of the
other part from its claims are runs of the licence, so each part gives the validity of its own
claims by `Claims.valid_of_fupdLe`, and coinduction over the family knows them all
(`Claims.known_cofix_map`). `Tests/ProgramLogic/Knowledge/Mutual.lean` links two parts of a
parity test in both ways (`Tests.ProgramLogic.Knowledge.Mutual.parity_close`,
`Tests.ProgramLogic.Knowledge.Mutual.parity_known`); at the interface the case study
`Examples/EvenOdd.lean` closes the two parts from every state
(`Examples.EvenOdd.parity_adequate`), and `Examples/Reentrant.lean` a lower library with a
callback that re-enters it (`Examples.Reentrant.step_adequate`). The first step is needed: without
it a library and its callback prove anything (`Limits.ProgramLogic.UnguardedImport.not_unguarded`).
So the known claims of a lower library cannot be imported into a cycle, since their validity may
begin with a call of their ambient specification, which inside the cycle is a run of the licence
above. For a cycle the lower library exports the guarded weakest precondition of its program,
parametric in the tokens (`Tests.ProgramLogic.Knowledge.Mutual.even_spec`); at the interface, a
triple that takes the triple of its callback in its precondition (`Examples.Reentrant.count_spec`).

*Total correctness.* The claims carry an order and validity is the measured validity of §1.6 for the
total weakest precondition. No call specification is involved. For a well-founded order a claim that
is known is a total weakest precondition by Theorem 5 (`Claims.tknown_total`). Only then does a
known claim say something about termination: with an order in which a claim is below itself,
coinduction knows that claim from anything (`Claims.tknown_cofix`).

*Both closings on one program.* A heap cell holds a function, and the function $\mathit{fact}_l =
\lambda n.\ \mathtt{if}\ n = 0\ \mathtt{then}\ 1\ \mathtt{else}\ n * (!l)\,(n-1)$ calls whatever the
cell holds: Landin's knot, computing the factorial. A claim is a pair $(f,n)$, about the call
$f\,n$, with the postcondition that the result is $n!$; the cell holds a function together with its
claims at every argument. The claim $(\mathit{fact}_l, n)$ is established with no induction on $n$.
Against a generated knowledge $G$, after the beta step, the proof reads the cell, finds some $f'$
with the claims $G(f',m)$, runs the claim $(f', n-1)$ by the licence, and multiplies. The recursive
call is not a claim that was established before: it is a claim of the knowledge that the proof is
parametric in, and all the proof does with it is run it. The guard makes this sound, and the program
that stores $\mathit{fact}_l$ in a fresh cell and calls the content of the cell at $5$ returns $120$
if it returns (at the interface, by Landin's knot of `HeapLang/Lib/LandinsKnot.lean`:
`Examples.LandinsKnot.main_adequate`). The function $\lambda n.\ (!l)\,n$ has the same claims by the
same proof; that is partial correctness. For total correctness the same claims are ordered by their
argument, the same proof uses the hypothesis that the claims below run where it used the licence,
and the program terminates (`Tests.ProgramLogic.Knowledge.KnotFactorial.main_total`; at the
interface, `Examples.LandinsKnot.main_terminates`). The order is what excludes $\lambda n.\
(!l)\,n$, which runs the claim at its own argument. In both proofs the induction, or the
coinduction, is in the closing and not in the proof of the claim.

### 2.3 With the stratified model

Storage (§2.1) applies to claims, and this is where claims meet the tower
(`ProgramLogic/Knowledge/AtRank.lean`). A configuration fits at $b$ when its postcondition does
(`PostFits`): a mask has no rank, since the enabled tokens of the names are kept at the rank zero. A
weakest precondition under the bound of the rank $b$, at a decoder that fits below $b$ (`DecBelow`,
below), at the empty hypotheses, fits at every rank $m$ from $b$ up, above the rank zero, at every
configuration that fits at $m$, at every mask, when the state interpretation and the postcondition
of forked threads fit at $m$ (`ProgramRank`) and the call specification preserves fitting at $m$:
for a family that fits at the configurations that fit at $m$ (`FitsConf`), its calls at those
configurations fit at $m$ (`CallSpec.PreservesFits`); the empty specification does, and so does
the union of two that do (`CallSpec.PreservesFits.union`). The weakest precondition is the
greatest fixed point of its step, and the step preserves those families (`fits_wpStep`,
`fits_pwp`, `ProgramLogic/WeakestPre/Fits.lean`). So a call specification may hand a weakest
precondition to a component, a task for a queue: that weakest precondition still fits at $b$, and
an invariant that the implementation opens can store it. The licence of a knowledge that fits
preserves fitting. So the validity of §2.2 under the bound of the rank $b$, one step against $J$
into the weakest precondition against the licence joined with $J$, maps the knowledges that fit at
$b$ to knowledges that fit at $b$, for an ambient specification that preserves fitting at $b$ and
claims at the rank $b$ (`Claims.AtRank`): at every knowledge that fits at $b$, their decoder fits
below $b$ and their postconditions fit at $b$, at every mask, with a state interpretation and a
postcondition of forked threads that fit. So every generated knowledge fits at $b$, and so does
what is known (`Claims.AtRank.fits_valid`, `Claims.AtRank.fits_generated`,
`Claims.AtRank.fits_known`):

* what is known at the rank $\mathrm{succ}\ r$ fits at $\mathrm{succ}\ r$, so a label of rank $r$
  that the decoder reads as a claim stores it in an invariant of rank $r$ (fitting alone is not
  storage: a rank stores the image of its interpretation, `Storable`), and its weakest preconditions
  open the invariants of rank $r$: a claim is stored at the rank that it opens, which native storage
  cannot do, since the handle of an invariant of rank $r$ does not fit at $r$ (`not_fits_invAt`) and
  its floor at $r$, the largest proposition below it that fits at $r$, is $\mathsf{False}$
  (`Limits.Model.FloorHandle.floor_invAt`);
* a claim that is known at a rank is a weakest precondition under every bound and at every decoder
  that extend its own (a larger bound, whose masked updates include those of the smaller one), at
  any hypotheses and against every call specification that contains the ambient one, with no
  quantification and no licence (`Claims.known_gwp_fupdLe`); so, under the conditions of §2.2, it is
  a known claim of another family of claims under such a bound and at such a decoder
  (`Claims.known_le_known`), and the theorems of the lower rank apply as they are. The level above
  of the formula language imports the level below, with its ambient specification, along the same
  extension: from a plain weakest precondition at what is known below, against every larger
  specification, at the same mask (`Claims.known_of_fupdLe`, `Level.Above.import_plain`), and from a
  known claim of a theory below, when each call of its ambient specification is a call of the larger
  one or a run of a claim known above (`Level.Above.import_known`; `docs/two-foundations.md` §5).

*Claims use no rank.* The rules of §2.2 hold under every bound and at every decoder, and use no
fitting: the tower enters claims by storage only. What knowledge does not give is storage. An
invariant holds what the decoder reads from a label, and no decoder reads at the labels of a rank
every proposition of its own world, which speaks of the labels registered there: that is a
diagonal (`Limits.Model.Diagonal.ne_diagonal`, `Limits/Model/Diagonal.lean`). Storing what a
client chooses is the job of the ranks, and a rank does not store the diagonal: for a decoder that
reads the native labels, the diagonal at a rank does not fit at that rank
(`Limits.Model.Diagonal.not_fits_diagonal`).

*What the ranks are for.* In the tower a rank does two jobs for a stored proposition. One is native
storage: a rank stores the image of the interpretation of its labels, and a family with a native
label for every carrier predicate, under an interpretation that reads it as its lift, stores,
uncoded, every proposition that fits at the rank (`storable_of_fits`); beside the native labels the
meanings of the other labels are stored, and nothing else (`WithNative.storable_extend_iff`). This
gives saved propositions, exact unfolding and libraries that are generic in a proposition of their
client. The other is ordering a stored weakest precondition below the invariants it opens. For
claims the knowledge does the second job, and it leaves the first alone. Fitting is what lets claims
*coexist* with native storage over one decoder. A masked update under the bound of the rank $b$, of
what fits at $b$, fits at $b$ when its decoder *fits below* $b$: the meaning of every label of a
rank below $b$ fits at $b$ (`DecBelow`, `Model/Ghost/Labels.lean`; `fits_fupd`,
`Model/Inv/Fits.lean`), and so does a weakest precondition under that bound (`fits_pwp`). A
stratified decoder fits below every rank (`DecBelow.of_stratified`). A decoder that reads the
knowledge fits below $b$ at a knowledge that fits at $b$ (`DecBelow.dec_of_fits`; extended by the
native labels, `DecBelow.extend_of_fits`), and claims at the rank $b$ ask no more of it, since
every generated knowledge fits at $b$. A callback that stores itself in a heap cell and runs the
previous occupant is stored so (`Tests/ProgramLogic/Knowledge/Callback.lean`): the labels are
the heap cells beside the native labels (`WithNative CellU`), the meaning of a heap cell of every
rank reads the knowledge itself (`Tests.ProgramLogic.Knowledge.Callback.cellInterp`), the
interpretation of the world extends it by the native labels
(`Tests.ProgramLogic.Knowledge.Callback.worldInterp`), and its decoder fits below $b$ at a
knowledge that fits at $b$ (`Tests.ProgramLogic.Knowledge.Callback.worldInterp_decBelow`), so the
claims are at every rank (`Tests.ProgramLogic.Knowledge.Callback.tasks_atRank`), and the tasks,
known under the bound
$.\mathrm{rank}\ (\mathrm{succ}\ r)$, fit at $\mathrm{succ}\ r$. A client then chooses any
proposition $P$ that fits at $\mathrm{succ}\ r$ and keeps it next to a task in an invariant of rank
$\mathrm{succ}\ r$, at a native label; under every bound that contains that rank it opens the
invariant, puts $P$ back and runs the task (`Tests.ProgramLogic.Knowledge.Callback.outer_run`),
and the proof of the callback never sees $P$; the same callback at the interface is the case study
`Examples/Callback.lean`. At rank $0$ an interpretation that reads the knowledge through the floor
at the rank above each label is stratified at every knowledge
(`Tests.ProgramLogic.Knowledge.CallbackDecoder.flooredInterp_stratified`), and, extended by the
native labels, it knows the same tasks, by `same_known_of_fitsAll`: at a knowledge that fits at
$\mathrm{succ}\ 0$ the floor is the identity and the two interpretations are equal
(`Tests.ProgramLogic.Knowledge.CallbackDecoder.flooredInterp_eq_cellInterp`,
`Tests.ProgramLogic.Knowledge.CallbackDecoder.same_tasks`).
The formula language reads the knowledge in the same way:
an ask reads as the knowledge at its claim at every knowledge, the reading fits at
$\mathrm{succ}\ r$ at every knowledge that fits there (`Formula.Level.fits_eval`), and when every
validity of a theory preserves fitting, every generated knowledge of the theory fits there
(`Formula.Theory.fits_generated`).

### 2.4 The devices of the package, in one table

Every device by which a resource of the package refers to a program or to itself is a choice of
knowledge, a validity, a way to obtain a consistent knowledge, and a closing.

| device | the knowledge | validity | variance | how a consistent knowledge is obtained | closing |
|---|---|---|---|---|---|
| coinduction hypotheses of the weakest precondition (`gwp … r g`) | configurations assumed to be in the weakest precondition | one step of the weakest precondition | monotone | parameterized greatest fixed point; accumulation | the step: a hypothesis is released by a step |
| call specification (`CallSpec`) | operations that the program uses without implementing them | the specification of each call | monotone | a hypothesis of the proof | an implementation whose calls each take a step (`CallSpec.pwp_close`); a closed program is against the empty one |
| invariants | the invariants registered, with their labels, growing at run time | world satisfaction | — | allocation | adequacy, from no invariant registered |
| native storage | none: the rank | | only lower ranks | recursion on the rank, exact | none |
| claims | a family $C \to \mathit{Prop}$ | one step against the ambient specification into the weakest precondition over the decoder at the knowledge, against its licence and the ambient specification | mixed | what is known (§1.2), the inclusion only | Theorem 6 (the guard): the closing of its licence; or a measure (Theorem 5) |

The first row is the greatest fixed point of a monotone step, the weakest precondition itself. The
second is used by the rule of a call (`CallSpec.gwp_call_le`) and closed by an implementation: a
specification each of whose calls takes one step against an ambient specification into the weakest
precondition against both is removed from that weakest precondition (§2.2). A closed program is
against the empty call specification, and a library proved over every theory where its claims are
installed is linked by instantiation (`docs/two-foundations.md` §5). The third grows by allocation
and is closed by
adequacy. The fourth is recursion on the rank, which knowledge does not cover, because it builds the
propositions on which knowledge is defined; it is stratification alone. The last is the general
case, at the cut $\top$; its rules use no rank, and on the tower it is stored at the rank that it
opens (§2.3). Its closing is the closing of the second row at its licence (Theorem 6): over a
consistent knowledge each run of a claim is the step of its validity. It may instead be closed by a
measure, which is the model's. What the knowledge of claims adds to a call specification is that the
*decoder* depends on it too, which is why its consistency cannot be had from Knaster–Tarski.

### 2.5 What is given up

* Only the inclusion $\mathsf{known} \le V(\mathsf{known})$ holds. A claim that is valid at
  $\mathsf{known}$ and not robustly is not known. An exact solution needs a regime and a cut. In the
  program logic, a known claim gives its plain weakest precondition at what is known (the weakest
  precondition of its expression over the decoder at $\mathsf{known}$, against the ambient
  specification alone), and the converse, a *bridge*, fails in general
  (`Limits.ProgramLogic.PlainNotKnown.not_known_of_plain`): the knowledge at which every claim is
  $\mathsf{True}$ is generated. For a call claim at the full mask, at a knowledge whose claim at it
  runs, the bridge holds exactly when that claim is provable from nothing. So it fails for the task
  `(λ _, !#l) #()` with the postcondition $\mathsf{True}$, whose β-redex takes a step on every heap,
  and in the formula world no knowledge equals its own plain weakest preconditions at the call
  claims, and none equals its own validity
  (`Limits.ProgramLogic.PlainNotKnownTask.plain_entails_iff`,
  `Limits.ProgramLogic.PlainNotKnownTask.not_known_of_plain`,
  `Limits.ProgramLogic.PlainNotKnownTask.ne_plain`,
  `Limits.ProgramLogic.PlainNotKnownTask.ne_valid`). So replacing what is known by plain weakest
  preconditions
  in a proposition, or back, needs a bridge at the claims of one sign (§2.6).
* A cut is a choice. Knowledges at different cuts need not combine (§1.3); the cut $\top$ is the one
  that every client shares.
* The claims are indices of a first-order type fixed with the decoder, as the labels are. The
  specifications are a closed set: one shape per constructor of $C$, or, in the formula language
  (`docs/two-foundations.md` §5), what a formula over the signatures of the world expresses.
  Libraries add fragments of operations, fragments of claims with their validities, and type codes,
  but a world fixes its signatures and its theory when it is made, and a table of propositions
  cannot contain every proposition.
* A formula is more than its reading. An operation of the formula language may observe the formula
  of a child, as the handle of an invariant does, and a child under it is not replaced by another
  formula with the same reading: two formulas that read alike at every knowledge are distinct labels
  (`Limits.Model.NoRewriteUnderHandle.equal_reading_distinct_tags`). Likewise a fragment installed
  at two
  slots of a signature gives two distinct formulas with equal readings, and, at two slots of the
  asks, two claims.
* A proof of a claim is parametric in the knowledge, so every lemma it uses about the invariants
  that hold claims is stated at an arbitrary generated knowledge. Lemmas about programs that do not
  touch such invariants are not affected.
* The licence is for running programs. A claim about a masked update has an elimination at
  $\mathsf{known}$ and a closing by a measure (§2.1), and no closing by a guard: an update has no
  step. So a parametric proof can apply a stored masked update of its own knowledge only below it in
  a well-founded order; the paradoxes of invariants that are opened without a later are of this
  kind.
* For total correctness the stored programs that a claim runs must decrease a measure. What it opens
  and stores is not constrained.

### 2.6 What is fundamental and what is derived

The theory has two parts, a model and a program logic, and the theory of self-reference is in the
model.

*The model: stratification and knowledge at a cut.* Stratification says where a stored proposition
lives. What is stored has a lower rank, its meaning is defined by recursion on the rank, and no
equation is solved. Knowledge at a cut says what a proposition means that refers to itself at its
own rank. For any validity and any cut there is a consistent knowledge inside the cut, and every
consistent knowledge is one; a claim of it is introduced by a proof that is parametric in the
knowledge and eliminated by unfolding; and what is known at a cut that fits is stored at the rank
that it speaks of (Theorem 2, §2.1). Neither does the work of the other. Knowledge does not say
where a proposition lives, and stratification gives no meaning to a definition that mentions itself
at its own rank (§2.1). In the model the two are theories of their own, neither of which imports the
other (`scripts/check-layers.py`), and each is of use alone: stratification stores a proposition
that a client chooses, and then the receipt of that storage one rank up, with no knowledge
(`Tests/Model/Foundations/Storage.lean`); knowledge selects what is known of claims that have no
exact solution, with no rank (`Tests/Model/Foundations/TwoClaims.lean`). They meet in one
induction, storage (§2.1). Knowledge at a cut is the impredicativity of the package, the tower is
where it is stored, and both are in the model: a stored update opens the invariant that stores it,
and no program is involved (§2.1). Knowledge adds no primitive to the order base: what is known is
the meet of an inductively defined class, and the cut is one more parameter.

*The exact solutions and the measure are libraries.* Each assumes something of the validity, a
variance or an order on the claims, and each is derived from knowledge at a cut: for a monotone
validity the least and the greatest fixed points are knowledge at the least closed cut and at the
cut $\top$ (§1.5), and a measured validity is closed by Theorem 5 at any cut.

*The program logic: a monotone weakest precondition with a guard.* The weakest precondition relative
to assumptions (hypotheses and a call specification) is a greatest fixed point of a monotone step,
taken by parameterized coinduction. It is not a second theory of self-reference. What the program
logic adds is the guard: Theorem 6, which lets a proof of a claim run a claim of the knowledge that
it is proved against after a step, and which removes the licence of a knowledge as it removes any
call specification whose calls each take a step (§2.2). The model cannot have it, because the model
has no step (§2.1).

*Positions and replacement are about claims, not syntax.* Where a claim occurs in a proposition
decides which knowledge may replace another there. A *polarity* gives the claims in a positive
position and those in a negative one (a claim in a mixed position is in both), and a predicate of
the knowledge *moves along* it when it is preserved by replacing the knowledge by one that is larger
at the positive claims and smaller at the negative ones; there is one rule per connective, and the
left of a wand moves along the flipped polarity. A known claim gives its plain weakest precondition
at what is known, the weakest precondition against the ambient specification alone, so in a
predicate that moves along a polarity, replacing what is known by the plain weakest preconditions
(*withdraw*) is free at the positive claims, and replacing them by what is known (*deposit*) is free
at the negative ones; the other direction needs a bridge (§2.5). Replacement is a property of a
predicate of the knowledge, in any BI and for any type of claims, so it uses neither foundation
(`Extensions/Model/Knowledge/Polarity.lean`); its rules at a family of claims hold at every ambient
specification and are in the knowledge layer of the program logic
(`Extensions/ProgramLogic/Knowledge/Replacement.lean`), and
the formula language applies them over its claims, replacing the claims of one library and leaving
the others, to the meanings of its codes (`docs/two-foundations.md` §5, "Positions and
replacement"). A move neither proves a predicate nor establishes a claim.

## 3. Related work

**Relation transition systems** (Hur, Dreyer, Neis, Vafeiadis, "The marriage of bisimulations and
Kripke logical relations", POPL 2012) introduce a knowledge $G$, which they call *global*, to make a
bisimulation-style proof of the equivalence of higher-order stateful programs compositional. A local
knowledge $L$ is a function of $G$; it is *consistent* when, for every knowledge $G$ that contains
$L(G)$, functions related by $L(G)$ beta-reduce to expressions related relative to $G$, where a call
of $G$-related functions is an allowed move. Their Lemma 1 (the union of consistent local knowledges
is consistent) is the modularity of robust knowledge of §1.4: a knowledge above a join of robust
knowledges is above each of them. Their external call is the licence, their beta-reduction is the
guard, and their adequacy is Theorem 6 at the least generated knowledge. Their heap relations depend
on $G$ as our decoder does. The concluding section of the paper names the robust post-fixed point
and its Tarski theorem and relates it to Mendler-style recursion. **Parametric bisimulations** (Hur,
Neis, Dreyer, Vafeiadis, "A logical step forward in parametric bisimulations", technical report
MPI-SWS-2014-003) express consistency as a post-fixed point of a monotone function on local
knowledges (their Definition 3 and Lemma 2), so that the greatest consistent local knowledge is its
greatest fixed point and proofs about it are incremental; this is the robust form of §1.4. What is
different here: the statement is about an arbitrary map on a lattice, with a class of admissible
knowledges; the knowledge is a family of propositions of a separation logic and is itself stored in
invariants; ownership takes the place of the transition systems of the heap; the stratified model
and the knowledge are composed (§2.1, §2.3); and total correctness has its own closing.

**Nola** (Matsushita, Tsukada, "Nola: later-free ghost state for verifying termination in Iris",
PLDI 2025) removes the later modality from invariants by storing syntactic formulas, whose
interpretation is a parameter of the invariant mechanism. Where the interpretation should mention
statements about itself (their example is an invariant up to semantic equivalence of its content),
the paper introduces *magic derivability*: the semantics of formulas and of their *judgments* is
parameterized over a *derivability candidate* $\delta$, the set $\mathit{Deriv}$ of candidates is
the least set closed under that semantics and under conjunctions, and the derivability
$\mathit{der}$ is the conjunction of all candidates. This is §1.2 exactly: $\mathit{Deriv}$ is the
generated class $\mathcal G$ for that semantics as the validity, $\mathit{der}$ is
$\bigwedge \mathcal G = \mathsf{known}$, their soundness rule is the consistency of Theorem 1(2),
and their rule for deducing a statement at every candidate from its semantics at every candidate is
an instance of the induction of Theorem 1(5). The paper remarks that $\mathit{der}$ is the greatest
fixed point when the semantics is monotone (Theorem 1(7)). So the knowledge of relation transition
systems and the derivability of Nola are one construction, robust knowledge, at the two extreme
classes of admissible knowledges, and the optimality of §1.4 compares them. We learned the canonical
class from Nola. What is different here: the claims are about stored programs, closed by Theorems 5
and 6; storage is native in the stratified model: in a family with native labels a rank stores, with
no syntax, every proposition that fits at it (§2.1), and what is known is stored at the rank that it
opens (§2.3). A syntax is one layer above the combination of the two, used where a stored contract
mentions a claim of its own rank (`docs/two-foundations.md` §5). There it is close to Nola's: an
*ask* stands for a claim, about a program or of another kind, and is read at the knowledge, as
Nola's semantics is read at a derivability candidate, and what is known for the validity of the
claims is the counterpart of the derivability. It differs in two ways. The meaning of the operations
is a parameter of the syntax, a *level*, where in Nola the syntax is a parameter of the invariants,
and the syntax is open: its operations and its kinds of claims come in fragments that libraries add,
each kind of claim with its own validity, and a world puts the validities into one theory, with one
validity on all the claims and one knowledge. And a *native leaf* holds a proposition of the rank as
it is, with no syntax for it. An ask reads as the knowledge at its claim at every knowledge; where
it is stored is said by the stratified model and not by the syntax, since its reading fits at the
successor of the rank at every generated knowledge of a theory whose validities preserve fitting
(§2.3).

**CRIS** (CRIS-lean, https://github.com/snu-sf/CRIS-lean, commit ab32103) is the source of the
pattern of the open syntax of the formula language (the repository `NOTICE`;
`docs/two-foundations.md` §5): a fragment is a family of operations with the positions of their
children, a signature is a family of fragments, a library asks that its fragment and its interpreter
be at a slot of the signature, and a reduction theorem lets it reason without unfolding the
interpreter of the whole signature. What differs here: CRIS stratifies its syntax, the syntax of
each stage being the carrier of the next, where here one formula type is read at a rank of the
stratified model, over the predicates on the world below it, so a native leaf holds a predicate and
not a syntax for it; and the claims are a second signature of fragments, the asks, whose meaning is
given by validities and read at the knowledge, so an algebra never sees the knowledge, and a library
of claims reasons by the dispatch law of its validity as a library of operations reasons by the
reduction theorem.

**Parameterized coinduction** (Hur, Neis, Dreyer, Vafeiadis, "The power of parameterization in
coinductive proof", POPL 2013) parameterizes a greatest fixed point over the accumulated knowledge
of the proof so far. It is the positive case: the parameter occurs monotonically, so nothing is
quantified and the result is exact. The weakest precondition of the package is defined by its
generalized form, and the coinduction hypotheses and call specifications of §2.4 are its knowledge.
The robust form extends the same idea to parameters of mixed variance, at the price of exactness.

**Approximation fixpoint theory** (Denecker, Marek, Truszczyński) studies non-monotone operators
through approximations on intervals $[x,y]$; the *ultimate approximation* of $V$ maps $[x,y]$ to the
meet and the join of $V$ over the interval. The robust form with every knowledge admissible is its
lower half at the intervals $[x,\top]$. We have not pursued this connection further.

## 4. Lean

All statements of Parts 1 and 2 are proved in `no-step-index/` with no `sorry` and no axiom beyond
`propext`, `Classical.choice` and `Quot.sound`. Paths are relative to `no-step-index/NoStepIndex/`.
The package is divided as in §2.6. Part 1 but for Theorem 6 is in the model, in `Model/Knowledge/`:
Theorems 1 to 3 in `Knowledge.lean`, `Cut.lean` and `Robust.lean` (with the monotone envelope),
knowledge along a well-founded order in `Strata.lean`, Theorem 1(7) and Proposition 4, which assume
monotonicity, in `Monotone.lean`, and the measure and Theorem 5 in `Measure.lean`. Storage, where
knowledge meets the tower, is in `Model/Combined/KnownFits.lean`. The closing theorem of Theorem 6
is in the model, with the lattices, `Model/Order/GPaco.lean`, its application to call specifications
in `ProgramLogic/WeakestPre/Call.lean`, and its application to claims in
`ProgramLogic/Knowledge/Claims.lean`. The first table below maps each statement to its Lean name,
and the second gives, by section of this note, the tests, the limits and the case studies; the
rules of claims at the interface of the package are in `HeapLang/Sig/Claims.lean`
(`Sig.known_intro_pure_step`, `Sig.known_cofix_map_pure_step`, `Sig.known_wp`), and the usage
guide shows them at work (`docs/no-step-index-usage.md` §7).

One remark on what is derived from what. The definitions of Part 2 are those of Part 1 on the
lattice of families of propositions, ordered by pointwise entailment: what is known of claims is
`Lattice.known` of their validity (`Claims.known`), its generated knowledges are `Lattice.Generated`
(`Claims.Generated`), knowledge at a cut is `Lattice.knownAt`, and the total validity is
`Lattice.measured`. So the rules of Part 1 are entailments at each claim, and
`Model/Knowledge/BIKnowledge.lean` adds only those that say more in a logic. The theorems about what
is known, the inductive closing (`Claims.TConsistent.total` is `Lattice.le_of_le_measured`) and
fitting (`fits_generated` is `Lattice.Generated.mem`) are instances too. The coinductive closing of
§2.2 is one application of the closing theorem: `CallSpec.pwp_close` is
`Lattice.gpaco_bot_le_gpaco_bot_of_apply_le` at the step against $J' \cup J$, the step against $J$
and the closure of the weakest precondition, with `CallSpec.wpStep_close` as its hypothesis;
`Claims.Consistent.pwp_close` is `CallSpec.pwp_close` at the licence, which a consistent knowledge
implements (`Claims.Consistent.licence_step`), and the licence law
`Claims.Consistent.wpStep_relative` is `CallSpec.wpStep_close` there. The closing theorem and
simulation at the identity are `Lattice.gpaco_bot_sim` and `Lattice.gpaco_sim` at the identity map.
Coinduction along a map of indices, for what is known (`Lattice.known_cofix_map`) and for `gpaco`
(`Lattice.gpaco_cofix_map`, of which `gwp_cofix_map` is an instance), is coinduction at the image of
the family along the map, the least family above it at the indices the map reaches
(`Lattice.image_le_iff`, `Model/Order/Lattice.lean`).

**The statements.** Each statement of this note and its Lean name, in the order of the note; a
blank file cell means the file of the row above.

| this note | Lean | file |
|---|---|---|
| consistent; §1.1, no consistent upper bound | `Lattice.Consistent`, `Lattice.exists_consistent_no_upper_bound` | `Model/Knowledge/Knowledge.lean` |
| the generated knowledges; what is known | `Lattice.Generated`, `Lattice.generated_top`, `Lattice.known` | |
| Theorem 1 (1), (2) | `Lattice.generated_known`, `Lattice.Generated.known_le`, `Lattice.Generated.known_le_apply`, `Lattice.known_consistent` | |
| Theorem 1 (3), (4) | `Lattice.known_coind`, `Lattice.le_known`, `Lattice.known_eq_sInf`, `Lattice.known_mem` | |
| Theorem 1 (5), (6) | `Lattice.Generated.mem`, `Lattice.same_generated`, `Lattice.same_known` | |
| Theorem 1 (7) | `Lattice.known_generated_eq_gfp` | `Extensions/Model/Knowledge/Monotone.lean` |
| §1.3, the cut | `Lattice.cutAt`, `Lattice.knownAt` | `Model/Knowledge/Cut.lean` |
| Theorem 2 (1), (2) | `Lattice.knownAt_le`, `Lattice.knownAt_consistent`, `Lattice.le_knownAt` | |
| Theorem 2 (3), (4), (5) | `Lattice.knownAt_self`, `Lattice.consistent_iff_exists_knownAt`, `Lattice.cutAt_top`, `Lattice.knownAt_top`, `Lattice.knownAt_eq_apply` | |
| robust, robust form; Theorem 3 (1) | `Lattice.Robust`, `Lattice.robust`, `Lattice.robust_le_apply`, `Lattice.le_robust`, `Lattice.robust_monotone`, `Lattice.robust_iff` | `Extensions/Model/Knowledge/Robust.lean` |
| what is known among $A$; Theorem 3 (2) | `Lattice.knownAmong`, `Lattice.knownAmong_unfold`, `Lattice.robust_knownAmong`, `Lattice.Robust.le_knownAmong` | |
| Theorem 3 (3), (4) | `Lattice.robust_known`, `Lattice.knownAmong_generated`, `Lattice.knownAmong_le_known` | |
| §1.4, the monotone envelope, the greatest monotone map below $V$; its greatest fixed point need not be a fixed point of $V$ | `Lattice.env`, `Lattice.env_monotone`, `Lattice.env_le`, `Lattice.le_env_of_monotone`, `Lattice.env_not`, `Lattice.exists_gfp_env_ne` | |
| §1.4, what is known among a class is consistent where it is admissible; with every knowledge admissible, what is known for a constant validity is that constant | `Lattice.knownAmong_consistent`, `Lattice.knownAmong_const` | |
| §1.4, knowledge along a well-founded order: consistent at every stratum where it is admissible, so with the generated class; the only solution when no stratum mentions itself | `Lattice.knownStrat`, `Lattice.knownStrat_eq`, `Lattice.knownStrat_consistent`, `Lattice.knownStrat_generated_consistent`, `Lattice.knownStrat_eq_of_const`, `Lattice.eq_knownStrat_of_const` | `Extensions/Model/Knowledge/Strata.lean` |
| Proposition 4 (1), (2) | `Lattice.le_knownAt_of_monotone`, `Lattice.knownAt_eq_apply_of_monotone` | `Extensions/Model/Knowledge/Monotone.lean` |
| Proposition 4 (3) | `Lattice.known_generated_eq_gfp`, `Lattice.knownAt_lfp`, `Lattice.lfp_le_knownAt` | |
| Proposition 4 (4) | `Lattice.known_eq_apply` | `Model/Knowledge/Knowledge.lean` |
| measured validity, Theorem 5 | `Lattice.pureImp`, `Lattice.measured`, `Lattice.le_of_le_measured`, `Lattice.knownAt_measured_le` | `Model/Knowledge/Measure.lean` |
| Theorem 6: the closing theorem, up to a closure that need not be compatible with the step; accumulation, also along a map of indices | `Lattice.gpaco_bot_le_gpaco_bot_of_apply_le`, `Lattice.gpaco_bot_le_rclo_step`, `Lattice.gpaco_cofix`, `Lattice.gpaco_cofix_map` | `Model/Order/GPaco.lean` |
| simulation at the identity, from every family | `Lattice.gpaco_le_gpaco` | |
| simulation along a map with a right adjoint; from the fixed point itself, at the empty hypotheses | `Lattice.gpaco_sim`, `Lattice.gpaco_bot_sim`, `Lattice.rclo_le_of_adjoint` | |
| up to a closure: an operator that preserves every `gupaco` preserves every `gpaco`; up to `gupaco` itself the closure is no stronger; the join of two weakly compatible closures; under weak compatibility `gpaco` at the empty hypotheses unfolds | `Lattice.gpaco_uclo`, `Lattice.gpaco_weaken`, `Lattice.wcompatible_sup`, `Lattice.gpaco_bot_unfold` | |
| at the weakest precondition, simulation and its monotonicity along an extension of the bound and the decoder; under a persistent proposition, in the call specification | `gwp_sim`, `gwp_mono_fupdLe`, `pwp_mono_fupdLe`, `gwp_mono_callSpec_persistent` | `ProgramLogic/WeakestPre/Simulation.lean` |
| §2, one step of the weakest precondition against a call specification; at the empty one | `wpStep`, `wpStep_empty` | `ProgramLogic/WeakestPre/Step.lean` |
| §2, at the empty hypotheses the weakest precondition is the greatest fixed point of the step | `pwp_eq_gfp` | `ProgramLogic/WeakestPre/WeakestPre.lean` |
| §2.1, what is known, in the logic: introduction, coinduction for one claim and along a map of claims, the two rules converse to each other; the knowledge where every claim is $\mathsf{True}$ is generated, and what is known is valid there | `Lattice.known_intro`, `Lattice.known_cofix`, `Lattice.known_cofix_map`, `Lattice.known_equiv_forall`, `Lattice.generated_true`, `Lattice.known_elim_true` | `Model/Knowledge/BIKnowledge.lean` |
| §2.1, storage, where knowledge meets the tower | `FitsAll`, `FitsAll.sInf`, `FitsAll.inf`, `fits_generated`, `fits_known`, `fits_knownAt` | `Model/Combined/KnownFits.lean` |
| §2.1, a body that reads what is known is stored by a label of rank $r$ and fits at $\mathrm{succ}\ r$; two validities that agree where they fit know the same | `storable_and_fits_known`, `same_known_of_fitsAll` | |
| §2.1, the meaning of a label of rank $r$ fits at $\mathrm{succ}\ r$, and ghost state of rank $r$ stores it: a rank stores the image of the interpretation, which fits one rank up when the interpretation is stratified | `Stratified`, `fits_dec`, `Storable`, `storable_label`, `fits_of_storable` | `Model/Ghost/Labels.lean` |
| §2.1, §2.3, native storage: a native label for every carrier predicate, read as its lift, stores every proposition that fits; with native labels only, exactly what fits; with native labels beside the labels of $U'$, what fits and the meanings of the labels of $U'$ | `NativeLabel`, `ReadsNative`, `ReadsNative.read_repr`, `storable_of_fits`, `storable_nativeOnlyInterp_iff`, `WithNative.extend`, `WithNative.storable_extend_iff` | |
| §2.3, a configuration whose postcondition fits at a rank, a family that fits at those configurations; a weakest precondition under the bound of a rank, at a decoder that fits below it, fits at every rank from it up, at every mask; a call specification that preserves fitting, and the union of two | `PostFits`, `FitsConf`, `fits_wpStep`, `fits_pwp`, `CallSpec.PreservesFits`, `CallSpec.PreservesFits.union` | `ProgramLogic/WeakestPre/Fits.lean` |
| §2.3, a decoder that fits below a rank, and a masked update under the bound of the rank at such a decoder, which fits at every rank from the rank up; a stratified decoder, and one that reads a knowledge that fits, also extended by the native labels | `DecBelow`, `fits_fupd_of_le`, `fits_fupd`, `DecBelow.of_stratified`, `DecBelow.dec_of_fits`, `DecBelow.extend_of_fits` | `Model/Ghost/Labels.lean`, `Model/Inv/Fits.lean` |
| §2.3, the handle of an invariant of rank $r$ does not fit at $r$ | `not_fits_invAt` | `Model/Inv/Limits.lean` |
| the licence: the family over a knowledge of the specifications of its members; the union of two call specifications | `CallSpec.family`, `CallSpec.le_union_left`, `CallSpec.le_union_right`, `CallSpec.union_le` | `ProgramLogic/WeakestPre/CallSpec.lean` |
| §2.4, the rule of a call | `CallSpec.gwp_call_le` | `ProgramLogic/WeakestPre/Call.lean` |
| §2.2, closing a call specification; one step against a union | `CallSpec.pwp_close`, `CallSpec.wpStep_close`, `CallSpec.wpStep_union` | |
| §2.2, parts that call each other: two call specifications closed together; a family | `CallSpec.pwp_close_union`, `CallSpec.pwp_close_family` | |
| §2.2, closing with a hidden library: a specification that keeps a frame, and the cases that do; closing and linking | `CallSpec.Frames`, `CallSpec.Frames.of_const`, `CallSpec.Frames.empty`, `CallSpec.Frames.union`, `CallSpec.Frames.family`, `CallSpec.Frames.sep_spec`, `CallSpec.pwp_close_frame`, `CallSpec.pwp_link` | `Extensions/ProgramLogic/WeakestPre/Link.lean` |
| claims, triples with a precondition and a postcondition; licence, the weakest precondition relative to a knowledge, validity; the plain weakest precondition | `Claims`, `Claims.runOne`, `Claims.licence`, `Claims.relative`, `Claims.valid`, `Claims.gwp_run`, `Claims.valid_of_wpPre`, `Claims.valid_of_pure_step`, `Claims.plain` | `ProgramLogic/Knowledge/Claims.lean` |
| why the guard | `Claims.pwp_of_claim` | |
| a consistent knowledge implements its licence; the licence law; closing | `Claims.family_runOne_step`, `Claims.Consistent.licence_step`, `Claims.Consistent.wpStep_relative`, `Claims.Consistent.pwp_close`, `Claims.Consistent.plain` | |
| what is known of claims; coinduction for one claim and over a family | `Claims.Generated`, `Claims.known`, `Claims.generated_known`, `Claims.known_intro`, `Claims.known_cofix`, `Claims.known_cofix_map` | |
| a known claim is, under its precondition, a weakest precondition against the ambient specification; consequence | `Claims.known_plain`, `Claims.known_consequence` | |
| §2.2, importing a program that takes a step | `Claims.valid_of_fupdLe` | |
| §2.2, §2.3, a known claim under a bound and at a decoder that extend its own, and in another family of claims | `Claims.known_gwp_fupdLe`, `Claims.known_le_known` | |
| total correctness | `Claims.RunsBelow`, `Claims.tvalid`, `Claims.TConsistent.total`, `Claims.TGenerated`, `Claims.tknown`, `Claims.tknown_intro`, `Claims.tknown_cofix`, `Claims.tknown_total` | `ProgramLogic/Knowledge/TotalClaims.lean` |
| §2.3, claims at a rank, whose decoder fits below it and whose postconditions fit at it, fit there; a measured validity fits where the validity it measures does | `Claims.AtRank`, `Claims.AtRank.fits_valid`, `Claims.AtRank.fits_generated`, `Claims.AtRank.fits_known`, `fits_pureImp`, `Claims.AtRank.fits_tknown` | `ProgramLogic/Knowledge/AtRank.lean` |
| §2.5, the plain weakest precondition (`Claims.plain`, above) is valid, it gives a known claim when it holds at every generated knowledge or under a bound and at a decoder that those at every generated knowledge extend, and it is the known claim in special cases (a known claim gives it: `Claims.known_plain`, above) | `Claims.valid_of_plain`, `Claims.known_of_plain`, `Claims.known_of_fupdLe`, `Claims.plain_known_of_fupdLe` | `ProgramLogic/Knowledge/Positions.lean` |
| §2.6, the rules of a claim in a negative and in a mixed position | `Claims.negative_elim`, `Claims.mixed_intro`, `Claims.mixed_elim` | |
| §2.6, replacement: a polarity, replacement along it, a predicate that moves along it, one rule per connective | `Polarity`, `Polarity.flip`, `Polarity.replaces`, `Moves`, `Moves.const`, `Moves.claim`, `Moves.sep`, `Moves.wand`, `Moves.forall`, `Moves.comp`, `Moves.elim` | `Extensions/Model/Knowledge/Polarity.lean` |
| §2.6, withdraw and deposit, with bridges, also under a persistent context; with no bridge; from what is known to every generated knowledge | `Claims.withdraw`, `Claims.deposit`, `Claims.withdraw_persistent`, `Claims.deposit_persistent`, `Claims.replaces_known_plain`, `Claims.replaces_plain_known`, `Claims.positive`, `Claims.negative`, `Claims.Generated.positive`, `Claims.Generated.negative` | `Extensions/ProgramLogic/Knowledge/Replacement.lean` |

**The tests, the limits and the case studies.** The tests (`Tests/`) of the statements above on
their smallest instance, the limits (`Limits/`) that this note cites, and the case studies
(`Examples/`) in which a statement is used at the interface of the package (`HeapLang/Sig/`); a
name is given in full, and a blank file cell means the file of the row above.

| this note | Lean | file |
|---|---|---|
| §1.2, two claims with no exact solution: the first is known, the second is not | `Tests.Model.Foundations.TwoClaims.valid`, `Tests.Model.Foundations.TwoClaims.first_known`, `Tests.Model.Foundations.TwoClaims.second_not_known`, `Tests.Model.Foundations.TwoClaims.no_solution` | `Tests/Model/Foundations/TwoClaims.lean` |
| §1.4, two strata, the upper one negative in itself | `Tests.Model.Knowledge.Strata.upper_eq`, `Tests.Model.Knowledge.Strata.upper_zero` | `Tests/Model/Knowledge/Strata.lean` |
| §2.1, the update relative to a world is neither monotone nor antitone in the world | `Limits.Model.WorldUpdate.not_monotone_worldUpd`, `Limits.Model.WorldUpdate.not_antitone_worldUpd` | `Limits/Model/WorldUpdate.lean` |
| §2.1, no solution | `Limits.Model.NegativeFixpoint.no_negative_fixpoint` | `Limits/Model/NegativeFixpoint.lean` |
| §2.1, a stored update with no program: stored, run by a client, proved without running a stored claim; at a cut | `Tests.Model.Foundations.StoredUpdate.fits_update`, `Tests.Model.Foundations.StoredUpdate.cellInterp_self`, `Tests.Model.Foundations.StoredUpdate.cell_run`, `Tests.Model.Foundations.StoredUpdate.finish_update`, `Tests.Model.Foundations.StoredUpdate.copy_update`, `Tests.Model.Foundations.StoredUpdate.update_valid_true`, `Tests.Model.Foundations.StoredUpdate.finish_run`, `Tests.Model.Foundations.StoredUpdate.finish_adequate`, `Tests.Model.Foundations.StoredUpdate.fits_updateAt`, `Tests.Model.Foundations.StoredUpdate.cell_runAt` | `Tests/Model/Foundations/StoredUpdate.lean` |
| §2.2, a client linked with a counter that it does not see | `Tests.ProgramLogic.WeakestPre.HiddenLibrary.client_spec`, `Tests.ProgramLogic.WeakestPre.HiddenLibrary.counter_step`, `Tests.ProgramLogic.WeakestPre.HiddenLibrary.main_closed`, `Tests.ProgramLogic.WeakestPre.HiddenLibrary.main_safe` | `Tests/ProgramLogic/WeakestPre/HiddenLibrary.lean` |
| §2.2, claims against an ambient call specification: known from an ordinary weakest precondition, run by a client, the specification closed by an implementation | `Tests.ProgramLogic.Knowledge.Ambient.twice_known`, `Tests.ProgramLogic.Knowledge.Ambient.client_spec`, `Tests.ProgramLogic.Knowledge.Ambient.incr_step`, `Tests.ProgramLogic.Knowledge.Ambient.client_closed` | `Tests/ProgramLogic/Knowledge/Ambient.lean` |
| §2.2, another family: a lower library known against the specification of a callback, for every token, taken into the family above, whose known claims are the tokens; consequence | `Tests.ProgramLogic.Knowledge.Linking.callbackSpec`, `Tests.ProgramLogic.Knowledge.Linking.lower_known`, `Tests.ProgramLogic.Knowledge.Linking.upper`, `Tests.ProgramLogic.Knowledge.Linking.callback_le`, `Tests.ProgramLogic.Knowledge.Linking.upper_twice`, `Tests.ProgramLogic.Knowledge.Linking.upper_above` | `Tests/ProgramLogic/Knowledge/Linking.lean` |
| §2.2, at the interface: a function that applies its argument twice, with the triple of its function in its precondition, and a closed client | `Examples.Twice.twice_spec`, `Examples.Twice.twiceClient_adequate` | `Examples/Twice.lean` |
| §2.2, a licence that is closed and not included in the runs of the known claims at the top knowledge | `Limits.ProgramLogic.LinkingLimit.licence_closed`, `Limits.ProgramLogic.LinkingLimit.not_licence_le` | `Limits/ProgramLogic/LinkingLimit.lean` |
| §2.2, parts that call each other: what a part exports; linked as operations; linked as claims of one family | `Tests.ProgramLogic.Knowledge.Mutual.even_spec`, `Tests.ProgramLogic.Knowledge.Mutual.parity_close`, `Tests.ProgramLogic.Knowledge.Mutual.even_valid`, `Tests.ProgramLogic.Knowledge.Mutual.parity_known` | `Tests/ProgramLogic/Knowledge/Mutual.lean` |
| §2.2, at the interface: the two parts as a family of claims, closed from every state; total | `Examples.EvenOdd.parity_known`, `Examples.EvenOdd.parity_adequate`, `Examples.EvenOdd.parity_total_known`, `Examples.EvenOdd.parity_terminates` | `Examples/EvenOdd.lean` |
| §2.2, at the interface: a lower library that runs a callback which re-enters it, the lower library from the triple of its callback, the claims of the callback by coinduction over the family, the closed program | `Examples.Reentrant.count_spec`, `Examples.Reentrant.step_known`, `Examples.Reentrant.step_spec`, `Examples.Reentrant.step_adequate` | `Examples/Reentrant.lean` |
| §2.2, without the first step the import is unsound | `Limits.ProgramLogic.UnguardedImport.known_of_unguarded`, `Limits.ProgramLogic.UnguardedImport.not_unguarded` | `Limits/ProgramLogic/UnguardedImport.lean` |
| §2.2, both closings on one program, total: the knot that computes the factorial | `Tests.ProgramLogic.Knowledge.KnotFactorial.fact_isFactT`, `Tests.ProgramLogic.Knowledge.KnotFactorial.main_total` | `Tests/ProgramLogic/Knowledge/KnotFactorial.lean` |
| §2.2, at the interface, by Landin's knot: partial and total | `Examples.LandinsKnot.factF_spec`, `Examples.LandinsKnot.main_adequate`, `Examples.LandinsKnot.factF_total_spec`, `Examples.LandinsKnot.main_terminates` | `Examples/LandinsKnot.lean` |
| §2.3, a claim stored at the rank that it opens; Landin's knot; the decoder fits below the rank at a knowledge that fits | `Tests.ProgramLogic.Knowledge.StoredTask.knot_isTask`, `Tests.ProgramLogic.Knowledge.StoredTask.storeSelf_isTask`, `Tests.ProgramLogic.Knowledge.StoredTask.cellInterp_decBelow` | `Tests/ProgramLogic/Knowledge/StoredTask.lean` |
| §2.3, the floor at $r$ of the handle of an invariant of rank $r$ is $\mathsf{False}$ | `Limits.Model.FloorHandle.floor_invAt` | `Limits/Model/FloorHandle.lean` |
| §2.3, no decoder reads at the labels of a rank every proposition of its own world, a diagonal; for a decoder that reads the native labels, the diagonal at a rank does not fit at it | `Limits.Model.Diagonal.diagonal`, `Limits.Model.Diagonal.ne_diagonal`, `Limits.Model.Diagonal.not_fits_diagonal` | `Limits/Model/Diagonal.lean` |
| §2.3, the callback on the tower: the meaning of the heap cells reads the knowledge, the interpretation of the world extends it by the native labels, and its decoder fits below a rank at a knowledge that fits; the claims are at every rank; the tasks; a client that stores a private proposition next to a task one rank up | `Tests.ProgramLogic.Knowledge.Callback.cellInterp`, `Tests.ProgramLogic.Knowledge.Callback.worldInterp`, `Tests.ProgramLogic.Knowledge.Callback.worldInterp_decBelow`, `Tests.ProgramLogic.Knowledge.Callback.tasks_atRank`, `Tests.ProgramLogic.Knowledge.Callback.isTask`, `Tests.ProgramLogic.Knowledge.Callback.exchange_isTask`, `Tests.ProgramLogic.Knowledge.Callback.both_routes`, `Tests.ProgramLogic.Knowledge.Callback.save_both`, `Tests.ProgramLogic.Knowledge.Callback.outer_alloc`, `Tests.ProgramLogic.Knowledge.Callback.outer_run` | `Tests/ProgramLogic/Knowledge/Callback.lean` |
| §2.3, at the interface: the callback, closed from every state; a client that keeps a proposition of its own beside a task | `Examples.Callback.exchange_known`, `Examples.Callback.demo_adequate`, `Examples.Callback.keep_run` | `Examples/Callback.lean` |
| §2.3, at rank $0$ an interpretation that reads the knowledge through a floor is stratified, equals the other at a knowledge that fits, and knows the same tasks; the interpretation that reads the knowledge itself is stratified at the tasks | `Tests.ProgramLogic.Knowledge.CallbackDecoder.flooredInterp`, `Tests.ProgramLogic.Knowledge.CallbackDecoder.flooredInterp_stratified`, `Tests.ProgramLogic.Knowledge.CallbackDecoder.flooredInterp_eq_cellInterp`, `Tests.ProgramLogic.Knowledge.CallbackDecoder.same_tasks`, `Tests.ProgramLogic.Knowledge.CallbackDecoder.cellInterp_stratified` | `Tests/ProgramLogic/Knowledge/CallbackDecoder.lean` |
| §2.5, the plain weakest precondition at what is known does not give the known claim | `Limits.ProgramLogic.PlainNotKnown.not_known_of_plain` | `Limits/ProgramLogic/PlainNotKnown.lean` |
| §2.5, at the full mask the plain weakest precondition gives the known claim exactly for a claim known from nothing; a task for which it fails; no knowledge equals its plain weakest preconditions or its validity | `Limits.ProgramLogic.PlainNotKnownTask.plain_entails_iff`, `Limits.ProgramLogic.PlainNotKnownTask.not_known_of_plain`, `Limits.ProgramLogic.PlainNotKnownTask.ne_plain`, `Limits.ProgramLogic.PlainNotKnownTask.ne_valid` | `Limits/ProgramLogic/PlainNotKnownTask.lean` |
| §2.5, two formulas that read alike have distinct tags | `Limits.Model.NoRewriteUnderHandle.equal_reading_distinct_tags`, `Limits.Model.NoRewriteUnderHandle.eval_inv_wandCode` | `Limits/Model/NoRewriteUnderHandle.lean` |
| §2.6, stratification alone: a receipt is stored one rank up | `Tests.Model.Foundations.Storage.receipt_rank`, `Tests.Model.Foundations.Storage.save_twice` | `Tests/Model/Foundations/Storage.lean` |

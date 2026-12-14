# Positive recursion and weakest preconditions inside invariants

**Mathematical research note · December 2026**

A later-free ordinal hierarchy can already store a WP defined on a lower world. It can also define positively recursive assertions over any one of its fixed resource worlds. There is a further possibility: **the body of a named invariant can contain a specification of an operation that opens and restores that same invariant**. This note gives two such protocols. The first has an exact calculation. The second distinguishes termination of each callback from eventual discharge of the original obligation.

The relevant test is monotonicity in the **whole candidate interpretation of the recursive names**. A magic wand with a fixed antecedent preserves monotonicity of its consequent. A WP with a fixed operational world preserves monotonicity of its postcondition. A WP that may borrow and restore the invariant under definition has an additional parameter of mixed variance. Some protocols make that dependence monotone, and there is a precise way to ask for a stronger, uniform contract when they do not. The constructions below are paper arguments, with no general concurrent-liveness adequacy theorem assumed for the ordinal hierarchy.

## 1. Which variable is positive?

Order assertions by entailment, so $P\le Q$ means that $Q$ accepts every resource accepted by $P$. A map $F$ is monotone when $X\le Y$ implies $F(X)\le F(Y)$. Give every arrow in this test a specific domain and vary only the proposed recursive argument.

| Expression | What follows |
|---|---|
| $A-\!*X$ with fixed $A$ | Monotone in $X$. Given a compatible resource satisfying $A$, the first wand delivers $X$, which entails $Y$. |
| $X-\!*A$ with fixed $A$ | Antitone in $X$. Increasing the class of inputs increases the obligation. Two reversals can give a positive dependency. |
| $\mathsf{WP}^{d}(e,\lambda v.X_v)$ at fixed decoder $d$ | Monotone in the postcondition for a WP with the usual consequence law. This includes an operational total WP when changing the postcondition leaves executions and fairness unchanged. |
| $\mathsf{WP}^{d}(e,Q)$ as $d$ varies | Needs a separate proof. Even an atomic command with postcondition true can distinguish invariant interpretations nonmonotonically. |
| $\mathsf{Inv}(X)$ exposing $X$ for both reading and restoration | No general covariance rule in $X$. Opening allows a client to consume $X$ and obliges it to return $X$. |
| $\mathsf{OwnTag}(\gamma,c)$ at fixed raw label $c$ | Constant in an external decoder $d$. The assertion can observe registration, while $d(c)$ can be defined by a separate fixed point. |

There are two independent restrictions in the **unchanged ordinal model**. A body stored extensionally at rank $a$ must factor through $H_a$, the resource projection forgetting all registries of rank at least $a$. The positive expression $\mathsf{emp}-\!*\mathsf{Have}_a(\gamma)$ is equivalent to $\mathsf{Have}_a(\gamma)$ and observes the very coordinate being forgotten. Positivity cannot lower its rank. Conversely, a negative occurrence of an already interpreted lower-world assertion poses no circularity.

**If “positive” describes a quantified proposition, there is a sharp simplification.** Let $A$ be a complete assertion lattice and $G:A\to A$ monotone in its bound variable. For the ordinary pointwise higher-order binders,
$$
\forall X:A.\,G(X)\;\equiv\;G(\bot),
\qquad
\exists X:A.\,G(X)\;\equiv\;G(\top).
$$
Indeed $G(\bot)\le G(X)\le G(\top)$ for every $X$, and the quantified range contains both endpoints. In particular, restricting the range to lifted predicates from an earlier cut gives the same answers whenever it contains the relevant endpoint, as the prefix lifts here do. The result can still depend on higher registries through other parameters of $G$. An exclusively positive quantified variable, by itself, adds no expressive power over endpoint substitution. Useful specifications often gain their force by using the bound predicate in both an assumption and a guarantee, or by naming it in an exact agreement test. The **recursive decoder variable** in §3 is different from the **bound label variable** in its existential, so the positive fixed-point example there survives this simplification.

On a fixed $H_a$, the admissible resource predicates form a complete lattice under pointwise entailment. For a monotone $F$ one may take

$$
\mu F=\bigwedge\{X\mid F(X)\le X\},
\qquad
\nu F=\bigvee\{X\mid X\le F(X)\}.
$$

Both unfold exactly. These definitions are impredicative in the fixed-domain sense: their quantifiers range over all candidate predicates, including the resulting predicate. The premise of the meet selects pre-fixed predicates and therefore makes substantive use of the bound $X$. Positivity is required of $F$ in its recursive argument, rather than of that entire selection test. The recursive variable ranges over meanings on a resource type that has already been constructed. No global later or Löb principle enters. Krebbers, van der Maas and Tassi give a closely related *internal* higher-order BI construction of least fixed points with a separation-logic monotonicity premise, including automation for opaque predicate constructors. Here we use external monotonicity on an explicit semantic lattice. [Tarski][tarski] · [Inductive Predicates via Least Fixpoints in Higher-Order Separation Logic, §§2–3][inductive]

## 2. An exact same-invariant WP

Take a shared cell at $\ell$ holding a natural number. A client has its persistent handle and permission to perform an atomic action while the cell is closed. All other heap resources are framed. Suppose that the cell's admissible contents form an unknown set $I\subseteq\mathbb N$ with $0\in I$.

Define $W_I(k)$ to be the total contract for a single atomic operation: open **this cell**, overwrite it with $k$, restore **this cell's invariant**, and return. At the closed interface the client does not know the old protected value. Thus the weakest condition on $k$ for the operation is

$$
W_I(k)\quad\Longleftrightarrow\quad
\forall x\in I.\ k\in I
\quad\Longleftrightarrow\quad k\in I.
$$

The final equivalence uses $0\in I$. An overwrite always returns in one atomic step and preserves every disjoint heap frame. If $k\notin I$, the initial protected value $0$ witnesses failure to restore. The concrete step is still possible; its verification condition fails. The handle and mask are fixed interface premises and are required at invocation.

Now give the invariant the following body for a current value $x$:

$$
x=0\quad\lor\quad\exists k.\; x=k+2\ \land\ W_I(k).
$$

This defines the operator $F(I)=\{0\}\cup\{k+2\mid W_I(k)\}$ on the complete lattice of subsets containing zero. The previous calculation gives **monotonicity in $I$ itself**. Its unique fixed point is the even naturals. Zero belongs, one does not, and for every $k$, membership of $k+2$ is equivalent to membership of $k$. Induction establishes uniqueness.

In spatial form one escrows the cell together with this pure, persistent contract about a future operation. For example, opening on $8$ yields the specification of an atomic write of $6$ **to the same cell**. Retain the specification, restore the cell, and close the opening. The retained specification remains usable even if another thread first changes the cell to another even value. Under the alternative candidate $I=\{0,8\}$, the write of $6$ would fail. Its semantic dependence on the containing invariant is genuine.

The concrete carrier (locations, numbers, and the atomic machine action) was fixed independently of $I$. The definition could be compiled to the familiar invariant “the cell contains an even value.” That equivalence is the proof that the self-relative specification has a meaning. Fresh cells can instantiate the same solved schema. This example establishes the ordinary region-relative WP of this operation, with a closed-region calling convention. It does not assert equality to an unrestricted Iris WP on all raw resources and masks.

### A read–modify–write counterexample

For a general total atomic action $f$, the analogous contract is $V_I(f)\iff\forall x\in I.\ f(x)\in I$. Let $f(0)=2$, $f(1)=1$, and $f(2)=2$. Along the chain of nonempty sets
$$
\{1\}\subseteq\{0,1\}\subseteq\{0,1,2\},
$$
the contract is successively true, false, and true. Its explicit postcondition is true throughout. Even enclosing this WP in $\mathsf{emp}-\!*(\cdot)$ cannot make the operator monotone in $I$. This is a failure of a uniform inference rule. A particular equation involving a nonmonotone operator can still have fixed points.

## 3. How to express a positive recursive block at one ordinal level

One can keep the ordinal tower and distinguish native storage from a **predeclared family of names interpreted together**.

1. At a chosen level fix a set $K$ of protocol labels or application data, including any permitted lower-level semantic parameters. First construct a raw resource algebra $R$ with registration and agreement on $K$. Neither the carrier nor its validity test calls the decoder. Let $A=\mathrm{Pred}(R)$.
2. A module supplies $F:(K\to A)\to(K\to A)$ and a proof that $F$ is monotone for pointwise entailment. It chooses a least or greatest solution according to the desired specification. Write $D=\mu F$ or $D=\nu F$. Then $D(c)\equiv F(D)(c)$ for **each** label. The module can use ordinary semantic functions and lemmas to specify $F$.
3. In world satisfaction, a closed entry with concrete label $c$ escrows $D(c)$. The ordinal model's enabled/disabled tokens and agreement table work as before: lookup identifies $c$, opening yields $D(c)$, and closing requires $D(c)$. The same fixed decoder is used throughout allocation, opening, and closing. This construction changes what is stored at this coordinate. The native registry that stores only predicates on $H_a$ still obeys its original projection test.

Here is an example that also addresses **impredicative quantification**. In one fixed signature take base labels for lower predicates and labels $\mathsf{lookup}(j)$ for names. Define
$$
F(D)(\mathsf{base}(p))=\uparrow p,
\qquad
F(D)(\mathsf{lookup}(j))=
  \exists c:K.\;\mathsf{OwnTag}(j,c)*D(c).
$$
The existential ranges over the **same** label set, and the witness is actually interpreted. It can itself be $\mathsf{lookup}(j)$. The ownership atom depends only on the raw label, so this operator is monotone. The least fixed point admits lookup chains with an established base. A greatest interpretation can additionally admit a cycle backed by duplicable lookup fragments. This distinction concerns the denotation of the decoder. New invariant allocation always requires establishing the body; a cycle of as-yet unallocated names supplies no initial resources.

This is a restricted version of a feature discussed in Nola §4. Nola points out the circularity of directly interpreting a same-language binder whose witness is both interpreted and named. Here the entire recursive block has been restricted until a fixed-point proof is available. Binders range over the fixed $K$, which may itself have lower semantic parameters. There is no total quotation operation for *every* assertion of $A$ and no need for every BI connective to have a constructor in $K$. [Nola, §§2–4][nola]

For WPs a block may use $\mathsf{WP}^{d_0}(e,\lambda v.D(k_v))$ with an independently fixed $d_0$. It may also use a self-world WP **when the whole block passes the semantic test**, as in §2. A client can register fresh instances of a solved schema. Installing a new schema that changes what old quantifiers range over or what old WPs may open needs a conservative-extension proof. A simple modular case fixes the old block and interprets a new block relative to it, with no reverse dependency. Ordinal levels remain useful for these earlier meanings and for negative dependencies. A proof assistant can request a monotonicity lemma at the recursive module boundary alongside ordinary level certificates at native storage sites.

## 4. Why the ordinary invariant and WP constructors require care

**Read and restore.** Suppose clients could convert $\mathsf{Inv}(P)$ to $\mathsf{Inv}(Q)$ whenever $P\vdash Q$. Allocate $P=(\ell\mapsto 0)$ and take $Q=(\ell\mapsto 0\lor\ell\mapsto 1)$. Keep the original persistent $P$ handle. Using the alleged $Q$ handle, write $1$ and close by establishing $Q$. Then use the retained $P$ handle to prove that a load returns $0$. The real load returns $1$. Both accesses can be single atomic instructions. A sound conversion must explain how to restore the original invariant after receiving the new body back. Exact raw agreement also distinguishes two unequal payloads at the same ID, even when one entails the other. [Iris invariant interface, including alteration rules][inv]

**Implicit world argument.** Write an Iris-style same-mask world-relative update, suppressing an unchanged mask, as
$$
U_W(Q)=W-\!*\mathsf{bupd}(W*Q).
$$
$Q$ appears positively. $W$ is both supplied and owed back. This is a real obstacle even for a bare logical update. Take a PCM with a unit, an exclusive pending token $p$, and a duplicable finished token $d$. The only nontrivial product is $d\cdot d=d$. Finishing $p$ to $d$ is frame preserving. Write $P=\mathsf{own}(p)$ and $K=\mathsf{own}(d)$. Evaluate $U_W(K)$ at the unit.

| $W$ | Truth | Reason |
|---|---|---|
| $P$ | False | Restoring $P$ next to $K$ is impossible. |
| $P\lor K$ | True | At $p$ finish the token. At $d$ keep it. In either case duplicate $d$ to supply both conjuncts. |
| $\top$ | False | Supply the unit as the world resource. A compatible adversarial frame $p$ excludes every output owning $d$. |

Thus a world-relative update is neither monotone nor antitone in an arbitrary semantic world, already in a finite affine model. This example refutes a *generic variance lemma*; it makes no assertion that every restricted family of world satisfactions realizes this chain. Iris's value-WP law exposes a fancy update even when the program is a value. Nola gives both a Landin's-knot counterexample for unrestricted later-free access to total triples and a purely logical obstruction to an unrestricted same-world view-shift constructor. These give additional reasons to check a proposed WP interface beyond the polarity of its printed postcondition. [Nola, Paradox 1.3 and §§2.1, 4][nola] · [Iris WP value rule][wp]

## 5. A general parameterized alternative for mixed variance

Suppose $L$ is a complete lattice of candidate interpretations on fixed carriers. For each candidate $Y$, assume a closed-world specification $S(Y)\in L$ has already been defined. It may use $Y$ to provide and restore invariants. Define a stronger specification
$$
S_{\forall}(X)=\bigwedge_{Y\ge X}S(Y).
$$
Increasing $X$ removes tests from the meet. Hence $S_{\forall}$ is monotone even if $S$ is not. Taking $Y=X$ gives $S_{\forall}(X)\le S(X)$. In fact this is the **greatest monotone operator below $S$**: if monotone $T$ lies below $S$, then for every $Y\ge X$, $T(X)\le T(Y)\le S(Y)$.

Consider $D=\nu S_{\forall}$. Unfolding gives $D=\bigwedge_{Y\ge D}S(Y)$ and therefore $D\le S(D)$. So opening can yield a certificate usable at the actual decoder, even when it contains a same-world WP. Closing still requires $D$. Replacing that obligation with the weaker $S(D)$ needs an independent theorem. Boolean negation is a two-element counterexample to a general equality. If $S$ itself is monotone, then $S_{\forall}=S$ and exact unfolding is recovered. A fixed complete interval of candidates satisfying an independently justified protocol interface can be used in place of the whole lattice, with an endomap on that interval.

There is an explicit calculation of what the stronger certificate demands. Suppose $S$ evaluates a deterministic total atomic callback $f$ by asking whether it preserves the hidden cell. Then
$$
\bigl[\forall Y\supseteq X.\;f[Y]\subseteq Y\bigr]
\quad\Longleftrightarrow\quad
\forall y.\; f(y)=y\ \lor\ f(y)\in X .
$$
For necessity, test the single candidate $Y=X\cup\{y\}$. For sufficiency, any $Y\supseteq X$ containing $y$ contains either allowed output. The rule admits arbitrary reads and branches, unchanged states, and writes whose changed outputs land in $X$. A callback tested under just its actual invariant can preserve it for other reasons. This computation exhibits exactly what uniformity costs for this family.

This connects directly to the *robustly postfixed point* condition discussed in §9 of Hur, Dreyer, Neis and Vafeiadis: $X\le S_{\forall}(X)$ is precisely $\forall Y\ge X.\,X\le S(Y)$. Their relation transition systems develop the global/local knowledge construction for higher-order program equivalence and explicitly model calls to unknown external functions. The monotone-envelope argument above is an adaptation for specifications on an already available resource lattice. For concurrent total WPs it is conditional on a valid fixed-candidate WP and a justified open-program interpretation. Uniform contracts can be too strong to establish for a particular client. [The Marriage of Bisimulations and Kripke Logical Relations, §§3–6, 9][rts]

## 6. Why the choice between induction and coinduction matters for liveness

Consider a single worker with a queue slot protecting either a job $j$, an idle marker, or a temporary reservation. The invariant $I_X$ allows a full slot exactly when $j\in X$. A claim removes the job and hands the worker the unique reservation for the now-physically-empty slot. Validity of the ticket forces the reserved phase. All candidates admit that phase. Other threads can make atomic observations and cannot publish while the reservation is held.

Let $B(X)$ be the set of jobs whose invocation, starting with that reservation, returns on every fair run, having either discharged a specified obligation or published a successor $k$ to the **same slot**, transferring responsibility once. The overwrite rule must restore $I_X$, so a publication requires $k\in X$. In this protocol the starting phase, possible physical transitions, termination of the invocation, and observer schedules are independent of $X$. Count a bad restoration as a verification failure. Thus $B(X)$ consists of jobs satisfying the fixed return-and-transfer conditions whose possible handoff targets all belong to $X$. This proves monotonicity in the interpretation that the WP itself opens and restores.

For explicit code values let $j_0$ discharge, $j_{n+1}$ publish $j_n$, $c$ publish itself, and $s$ spin forever. All actions except spinning complete in finitely many worker instructions. Then
$$
B(X)=\{j_0\}\ \cup\ \{j_{n+1}\mid j_n\in X\}\ \cup\ \{c\mid c\in X\}.
$$
The least solution contains precisely the finite countdowns. The greatest adds $c$. Each invocation of $c$ returns, yet the original obligation is never discharged. At the least solution the full-slot condition unfolds to the **fair total specification of the stored job relative to that very slot**. In the stated one-worker system, assume the worker stays enabled while a job is pending and weak fairness schedules it. By induction on $n$, starting with $j_n$ eventually discharges the obligation. Arbitrarily many observational steps may intervene, and none needs to debit the worker's measure. Removing the reservation or permitting unaccounted-for publishers changes the theorem. This is a protocol model, not a proposed adequacy proof for arbitrary clients or Lilo's open concurrent language.

In *The Power of Parameterization in Coinductive Proof*, the generator is monotone **before** parameterization. Its construction is
$$
G_F(r)=\nu Y.\,F(r\vee Y),
\qquad G_F(\bot)=\nu F.
$$
The accumulation rule lets a proof modularly use previously established candidates under a generator step. Section 6.2 is especially relevant to mechanization on lattices of predicates carrying extra conditions. This is a good tool for coinductive simulation or ongoing protocol compatibility once the order, generator, and progress conditions are chosen. Applying it to $B$ above as a proof of eventual discharge would select the wrong solution. Least-fixed-point induction, a separate progress relation, or a sound mixed induction/coinduction argument must carry that part of the proof. [PPCP, Def. 1, Thm. 4, §6.2][ppcp]

## Implication for the ordinal model

The useful generalization is to assign ordinals to **dependencies between interpreted families**, and permit same-level recursive definitions inside a family with a proved semantic variance law. This includes right-hand occurrences of a wand with fixed antecedent, mutually recursive predicate postconditions, and restricted WPs that use the same invariant. An exact same-world identification requires an actual fixed-point argument; a robust certificate can instead offer the one direction its interface needs. Raw names, state transitions, validity, and admissible frames have to be defined independently or justified as part of that argument. The construction exposes no global Löb rule and claims no arbitrary same-level saved-assertion operation.

Yoshida, Honda and Berger give related sequential evidence by exhibiting behavioral specifications inside local invariants for mutually recursive stored functions. Their privacy and return conditions give a different access discipline from a publicly openable CSL invariant. Goncharov et al. give another general mathematical pattern: treat one argument of a mixed-variance generator as a parameter, solve a positive fixed point, and separately justify a solution in the negative argument. Neither result identifies polarity of the postcondition alone as a criterion for unrestricted invariant opening. [Logical Reasoning for Higher-Order Functions with Local State, §§5.5, 6.5][yhb] · [Logical Predicates in Higher-Order Mathematical Operational Semantics, §§3–4][goncharov]

[tarski]: https://people.csail.mit.edu/carroll/probSem/Documents/Tarski.pdf
[inductive]: https://iris-project.org/pdfs/2025-itp-inductive.pdf
[nola]: https://shiatsumat.github.io/papers/pldi2025-nola.pdf
[inv]: https://plv.mpi-sws.org/coqdoc/iris/iris.base_logic.lib.invariants.html
[wp]: https://plv.mpi-sws.org/coqdoc/iris/iris.program_logic.weakestpre.html
[rts]: https://people.mpi-sws.org/~dreyer/papers/marriage/popl.pdf
[ppcp]: https://sf.snu.ac.kr/publications/ppcp.pdf
[yhb]: https://lmcs.episciences.org/830/pdf
[goncharov]: https://arxiv.org/abs/2401.05872

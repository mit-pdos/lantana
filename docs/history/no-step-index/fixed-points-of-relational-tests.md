# Fixed points of relational tests

*An order-theoretic account of exact characterization, positive construction, and parameterized coinduction*

Suppose that a class is meant to consist of exactly the objects that pass every test belonging to that same class. Enlarging the class supplies more tests, so fewer objects pass. The defining operation reverses inclusion. How, then, can we construct the class, and how can we tell whether we have found the intended one?

The answer developed here is to find a family of **admissible tests that already determines the entire class**. For example, a real square-summable sequence has nonnegative inner product with every nonnegative sequence exactly when it passes the coordinate-vector tests. The coordinate vectors themselves are nonnegative. This small observation selects the nonnegative cone from among many possible solutions of a self-referential equation.

Part 1 isolates the order argument and its limits. Part 2 develops ways to meet its hypotheses. The sequence-space example in §2.3 and the continuation invariant in §2.7 use the same theorem. The latter explains why a continuation's execution contract can also serve as the payload for the very slot through which it resumes.

## 1. Core mathematics

### 1.1 An exact fixed point above a chosen lower bound

Let $(L,\leq)$ be a partially ordered set. A map $C:L\to L$ is **antitone** if $x\leq y$ implies $C(y)\leq C(x)$. We seek a solution of $d=C(d)$. A chosen element $t$ specifies the lower bound that the intended solution must contain.

**Theorem 1.** Suppose $d,t\in L$ satisfy

$$
\underbrace{t\leq d}_{\text{admissibility}},
\qquad
\underbrace{d\leq C(d)}_{\text{internal compatibility}},
\qquad
\underbrace{C(t)\leq d}_{\text{sufficiency}} .
$$

Then

$$
\boxed{d=C(d)=C(t).}
$$

Moreover, $d$ is the **greatest** $x$ with $t\leq x\leq C(x)$, and the **unique fixed point of $C$ above $t$**.

**Proof.** Antitonicity gives the chain $d\leq C(d)\leq C(t)\leq d$. For any $x$ satisfying $t\leq x\leq C(x)$, we have $x\leq C(x)\leq C(t)=d$. If also $x=C(x)$, then $x\leq d$ implies $d=C(d)\leq C(x)=x$. Hence $x=d$. ∎

The proof uses only the order and antitonicity. Either the candidate or the test family can serve as the starting point.

- **Start with $d$.** Obtain it from an independent mathematical description. Find a lower bound $t$ and prove the three inequalities. The result identifies the independent description with the recursive one.
- **Start with $t$.** Set $d=C(t)$. Check $t\leq C(t)$ and $C(t)\leq C^2(t)$. The third inequality is now equality by definition. This version constructs the solution by evaluating $C$ once and checking internal compatibility.

The theorem is a sufficient method for selecting a solution above a *specified* $t$. Uniqueness above that $t$ alone does not imply $C(t)=d$. For instance, $C(x)=1-x$ on $[0,1]$ has a unique fixed point $1/2$, but $C(0)=1$. Taking $t=d$ always works once an exact solution is known. The useful cases give $t$ an independent characterization.

### 1.2 The relational equation and its exact meaning

Let $U$ be a set and $R\subseteq U\times U$ a relation. Read $uRv$ as “$u$ passes the test $v$.” The two arguments have a common type and may play different roles. Define

$$
C_R(X)=\{u\in U\mid \forall v\in X,\ uRv\}.
$$

This operator is antitone. In fact, it sends arbitrary unions to intersections, with $C_R(\varnothing)=U$ for the empty union. Conversely, **every** powerset operator with this union-to-intersection law arises uniquely this way. Set $uRv$ iff $u\in C(\{v\})$, then write $X=\bigcup_{v\in X}\{v\}$. Thus the relational formulation has a precise scope within the more general poset theorem.

In classical set theory, $D=C_R(D)$ holds exactly when both conditions below hold.

1. Every member passes every member, so $D\times D\subseteq R$.
2. Each outsider $u\notin D$ fails at least one test $v\in D$.

If $R$ is reflexive, draw an arrow $u\to v$ precisely when $u$ fails $v$. The resulting directed graph has no loops. In graph theory, a **kernel** is an independent set such that every outside vertex has an outgoing arrow to it. Here the kernels are precisely the solutions. A directed triangle has no kernel. Membership of each vertex would have to be the negation of membership of the next. A directed two-cycle has two kernels, its two singletons. Even a reflexive passing relation therefore guarantees neither existence nor uniqueness. Theorem 1 specifies additional information that can deliver both. [Graph kernels and absorption][kernels]

For constructive reasoning, use the inclusions $D\subseteq C_R(D)$ and $C_R(D)\subseteq D$ directly. The proof of Theorem 1 works constructively. Converting a negated universal test into an explicit failing witness generally needs more assumptions.

## 2. Methods for constructing and recognizing solutions

### 2.1 Composition and testing

Fix a candidate $D$ and a test family $T\subseteq D$. The roles of composition and testing are visible in the inclusions

$$
D\ \underbrace{\subseteq}_{\text{composition}}\ C_R(D)
\ \underbrace{\subseteq}_{T\subseteq D}\ C_R(T)
\ \underbrace{\subseteq}_{\text{testing}}\ D .
$$

**Composition** means proving that two admissible objects satisfy the joint relation $R$. For example, $R(u,v)$ may mean that a binary product $m(u,v)$ belongs to a specified set. No product is required in the general theorem. If only compatible pairs are relevant, build that condition into the relation as $R(u,v)=(K(u,v)\Rightarrow O(u,v))$. An exposing test must then be compatible and must violate $O$.

**Testing** means proving that passing the tests in $T$ suffices for membership of $D$. Classically, the family $T$ must meet the rejection set $\{v\in D\mid\neg uRv\}$ for every outsider $u$. A single universal test is one possibility. Some exact solutions require infinitely many tests. In either case, Theorem 1 shows that every fixed point containing the whole family $T$ must equal $D$.

### 2.2 Positive construction and coinduction

An interesting candidate is often easier to construct using a second operator. Here **positive** means monotone in the chosen order. On a complete lattice a monotone $F$ has a least fixed point $\mu F$ and a greatest fixed point $\nu F$. In particular, $x\leq F(x)$ implies $x\leq\nu F$. This is the coinduction principle. Dually, $F(x)\leq x$ implies $\mu F\leq x$. [Tarski’s fixed-point theorem][tarski]

Positivity is a property of the *whole map*. In a predicate $F(X)=\{u\mid \forall v,\ K(u,v)\Rightarrow v\in X\}$ with fixed $K$, enlarging $X$ preserves every successful test. In $C_R(X)=\{u\mid \forall v,\ v\in X\Rightarrow uRv\}$, enlarging the same parameter creates new tests. If a parameter occurs in both positions, its net variance needs a proof. One can also use nested positive definitions. For $H$ monotone in both arguments, $z\mapsto\mu y.\,H(z,y)$ is monotone by comparison of least fixed points. Hence $\nu z.\,\mu y.\,H(z,y)$ is a legitimate candidate, subject to exactly the same three checks of Theorem 1.

**Corollary 2.** Let $C$ be antitone on the same lattice. It suffices to prove

$$
t\leq\nu F,\qquad \nu F\leq C(\nu F),\qquad C(t)\leq F(C(t)).
$$

Then $\nu F=C(\nu F)=C(t)$ and is the unique $C$-fixed point above $t$. Indeed, coinduction on the last inequality yields $C(t)\leq\nu F$, the remaining premise of Theorem 1. One may likewise establish the first inequality by $t\leq F(t)$. This identifies the solution of an antitone equation by coinduction on an independently justified monotone operator. An arbitrary choice of $F$ gives no agreement between the equations.

Sometimes the composition proof is itself coinductive. Let $F$ and $G$ be monotone on complete lattices $L$ and $M$, and let $J:L\to M$ form a joint object. Given the one-step inequality $J(F(x))\leq G(J(x))$ for all $x$, substitute $x=\nu F$. Coinduction on $G$ then yields $J(\nu F)\leq\nu G$. For sets, $J(X)=X\times X$ and $R=\nu G$ yield exactly the internal compatibility needed above.

### 2.3 Worked example — the positive cone in sequence space

Take $U=\ell^2(\mathbb N;\mathbb R)$ with $uRv$ iff $\langle u,v\rangle\geq0$. Thus $C_R(X)$ is the positive dual of $X$. Put $D=\{u\mid \forall n,\ u_n\geq0\}$ and let $T=\{e_n\mid n\in\mathbb N\}$ be the coordinate unit vectors.

- **Composition.** For $u,v\in D$, the terms $u_n v_n$ are nonnegative. Their sum exists by Cauchy–Schwarz, so $uRv$.
- **Testing.** $\langle u,e_n\rangle=u_n$. Hence $C_R(T)=D$ and $T\subseteq D$. It follows that $D=C_R(D)$ and $D$ is the unique self-dual set containing all the coordinate vectors. The negative cone $-D$ is another self-dual set when that requirement is dropped.
- **Positive presentation.** Let $\sigma$ be the left shift and $F(X)=\{u\mid u_0\geq0,\ \sigma u\in X\}$. Iterating $F$ from $U$ checks the first coordinate, then the first two, and so on. Their intersection is $D$, which is fixed by $F$. Every postfixed set has only nonnegative coordinates by induction on the coordinate index. Thus $D=\nu F$. Directly in the form of Corollary 2, if $u$ passes every $e_n$, then $u_0\geq0$ and $\sigma u$ passes every $e_n$, since $\langle\sigma u,e_n\rangle=\langle u,e_{n+1}\rangle$.

**Infinitely many tests are necessary here.** Given any finite family in $D$, its span has a nonzero orthogonal vector $z$. Both $z$ and $-z$ pass the finite family, since every tested inner product is zero. At least one has a negative coordinate. No finite admissible family characterizes $D$.

### 2.4 Paco as an incremental proof rule

For monotone $F$ on a complete lattice, define

$$
P_F(r)=\nu y.\,F(r\vee y).
$$

The parameter $r$ records hypotheses available after one unfolding. At $r=\bot$, this is the ordinary greatest fixed point $\nu F$. Its unfolding and accumulation laws are

$$
\begin{aligned}
P_F(r)&=F(r\vee P_F(r)) &&\text{(unfold)},\\
s\leq P_F(r)&\iff s\leq P_F(r\vee s) &&\text{(accumulate)} .
\end{aligned}
$$

To see why accumulation works, put $y=P_F(r\vee s)$ and suppose $s\leq y$. Then $y=F(r\vee s\vee y)=F(r\vee y)$, so $y\leq P_F(r)$ by greatestness. The other direction follows from monotonicity in $r$. [Hur, Neis, Dreyer and Vafeiadis, Definition 1, Lemma 3 and Theorem 4][paco]

For example, separate proofs of $s_1\leq P_F(r\vee s_2)$ and $s_2\leq P_F(r\vee s_1)$ establish $s_1\vee s_2\leq P_F(r)$. By monotonicity of $P_F$, both premises place their left sides below $P_F(r\vee s_1\vee s_2)$. Accumulation then removes the two additional hypotheses. This is useful when a postfixedness argument such as Corollary 2 breaks into mutually dependent pieces. The method works on $F$. The relation $R$ and the sufficiency of a test family still need their own justification.

### 2.5 Two roles and the danger of squaring

Suppose the two roles are genuinely distinct, with antitone maps $A:M\to L$ and $B:L\to M$ between complete lattices. To solve $x=A(y)$ and $y=B(x)$, choose a fixed point of the monotone map $A\circ B$ and put $y=B(x)$. This gives an exact **pair**.

For a single relation between sets $U$ and $V$, the two universal tests against opposite arguments have more structure. Put $A(Y)=\{u\mid\forall v\in Y,\ uRv\}$ and $B(X)=\{v\mid\forall u\in X,\ uRv\}$. Then $X\subseteq A(Y)$ iff $Y\subseteq B(X)$. These are the two antitone maps of a Galois connection. The double applications are closure operators and their closed sets give the familiar pairs of formal concept analysis. An arbitrary pair of antitone maps need not satisfy this adjunction. [Ganter, Rudolph and Stumme on formal concept analysis][fca]

If one uses $A=B=C$ on a single carrier, the construction only proves $x=C(y)$ and $y=C(x)$. To solve $x=C(x)$ the diagonal condition $x=y$ matters. Boolean negation gives a two-cycle and no diagonal. On $[0,1]$, $C(x)=1-x$ has the diagonal $1/2$, although every point is fixed by $C^2$. Solving the squared equation and selecting a diagonal solution are different mathematical steps.

### 2.6 Stratification and representation on a coarser carrier

There are two ways a hierarchy can simplify these equations.

**Well-founded dependence.** In the directed graph of failures, suppose vertices have ordinal ranks and each edge $u\to v$ satisfies $\rho(v)<\rho(u)$. Define $u\in D$ precisely when every such $v$ lies outside $D$. This is ordinary well-founded recursion and gives the unique kernel by induction on rank. An infinite acyclic graph can have multiple kernels. For the edges $n\to n+1$ on the natural numbers, both parity classes are solutions. A positive construction with testing is useful when a meaningful cyclic relation has no such decreasing rank.

**Descent along a projection.** Let $\pi:U\twoheadrightarrow U_0$ forget distinctions, and lift a predicate on $U_0$ by inverse image $j=\pi^{-1}$. A selected solution $D$ is representable on $U_0$ exactly when membership in $D$ is constant on every fiber of $\pi$. When Theorem 1 gives $D=C_R(T)$, it suffices to show that *passing the whole test family* depends only on $\pi(u)$. Individual test outcomes may still distinguish members of a fiber.

There is an exact criterion for transferring the test operator itself. For each $b\in U_0$, put $B_b=C_R(\pi^{-1}\{b\})$. The operator sends every union of fibers to a union of fibers if and only if every $B_b$ is a union of fibers. Necessity follows by taking one fiber as input. Sufficiency follows from $C_R(\pi^{-1}Y)=\bigcap_{b\in Y} B_b$. Under this condition define $a\,\bar R\,b$ when one, equivalently every, representative of $a$ belongs to $B_b$. Then $C_R(jY)=j(C_{\bar R}(Y))$ for all $Y\subseteq U_0$.

To transfer a positive definition, suppose its monotone generators on the two powersets satisfy $F(jX)=jF_0(X)$ for every candidate $X$. Inverse image preserves the empty set, the entire set, arbitrary unions, and arbitrary intersections. Transfinite iteration from bottom or top therefore gives $\mu F=j(\mu F_0)$ and $\nu F=j(\nu F_0)$. This suffices to transfer a whole recursive definition. Fiber constancy suffices to transfer just the selected solution.

### 2.7 Worked example — a continuation WP in the invariant it can open

Consider two coroutines sharing one slot $s$. At a switch, the running coroutine saves its own continuation in $s$ and resumes the one previously parked there. The resumed code may immediately switch through $s$ again. What should the invariant require of the saved continuation? We want the caller to be able to deposit the contract it already has, namely that *this continuation is safe to run with any valid continuation in the slot*. The word “valid” refers back to the very contract we are defining.

**The two operators.** A raw packet $u$ consists of saved control state and its owned private heap. Write $(u,v)$ for a machine state with $u$ active and $v$ parked, and $u\mathrel{\#}v$ for compatibility, including disjoint private heaps. The active packet chooses an instruction, possibly nondeterministically. Every local choice is available with every compatible peer, and its residual remains compatible with that peer. Compatibility is symmetric. An exchange is atomic.

| Instruction of $u$ | Next machine state | Outgoing continuation |
|---|---|---|
| Private step with residual $u'$ | $(u',v)$ | $u'$ keeps running |
| Exchange with residual $u'$ | $(v,u')$ | $u'$ is parked in the same slot $s$ |

Write $\operatorname{Safe}(u,v)$ when no finite execution from $(u,v)$ reaches a fault or a stuck nonterminal. Successful termination ends the experiment, and infinite safe executions are allowed. For this interface the **contextual WP** is

$$
C(X)=\{u\mid \forall v\in X,\quad u\mathrel{\#}v\ \Rightarrow\ \operatorname{Safe}(u,v)\}.
$$

This is precisely §1.2 with $R(u,v)=(u\mathrel{\#}v\Rightarrow\operatorname{Safe}(u,v))$. It is antitone because enlarging $X$ gives the caller more possible peers. Define a second operator $F(X)$ by admitting successful terminals and each nonterminal that has an enabled instruction, cannot immediately fault, and has **every** private-step or exchange residual $u'$ in $X$. This operator follows the outgoing continuation, even across a switch where the machine starts running $v$. That difference lets us define $F$ using only raw instructions. It is monotone. Take $W=\nu F$ as the candidate class of valid packets.

**Instantiating Theorem 1.** Assume the calling convention admits an empty-footprint packet $b$, compatible with every packet, whose sole instruction exchanges through $s$ with outgoing residual $b$. This peer always hands control straight back. Use the singleton $T=\{b\}$ as the lower bound.

1. **Admissibility, $T\subseteq W$.** The only residual of $b$ is $b$, so $T\subseteq F(T)$. Coinduction gives $b\in W$.
2. **Composition, $W\subseteq C(W)$.** Start from any compatible $u,v\in W$. From $W=F(W)$, each outgoing $u'$ is in $W$. A private step gives $(u',v)$ and an exchange gives $(v,u')$. Both preserve the property that the active and parked packets are compatible members of $W$. Induction over finite prefixes proves safety.
3. **Testing, $C(T)\subseteq W$.** Write $S=C(T)=\{u\mid\operatorname{Safe}(u,b)\}$. For a private step from $u\in S$, the next state is $(u',b)$, so $u'\in S$. For an exchange the machine takes **two** steps, $(u,b)\longrightarrow(b,u')\longrightarrow(u',b)$. Hence even the parked residual lies in $S$. Safety excludes an immediate fault or stuck nonterminal. This proves $S\subseteq F(S)$ for every local choice, so $S\subseteq W$ by coinduction, as in Corollary 2.

Thus $W=C(W)=C(\{b\})$, and $W$ is the unique solution containing $b$. The two steps in the testing proof matter. Against a peer that takes private steps forever, a packet can park a residual that would fault on resumption and the linked run can still be safe. The returning peer exposes that fault. It must be a peer the calling convention actually admits. Paco (§2.4) can organize the coinduction on $F$ when proofs are split across coroutines. The returning peer supplies the test that makes this coinduction establish an exact contextual WP.

**Putting the WP in the invariant.** Write a packet as $(k,h_0)$ with saved control state $k$ and exact private footprint $h_0$. Assume these data and their instruction semantics are available at a lower resource level $a$, and unused private heap can be framed unchanged. For a heap $h$ available at that level, let

$$
Q_k(h)\ \equiv\ \exists h_0\preceq h.\ (k,h_0)\in W,
\qquad
B_s\ \equiv\ \exists k.\ s\mapsto k * Q_k .
$$

Here $h_0\preceq h$ means that $h$ extends $h_0$ by a disjoint frame. Register $B_s$ at rank $a$, with the slot cell disjoint from the saved private heap. Its handle is available at level $a+1$. While the invariant is closed, it holds both the cell and the private ownership described by $Q_k$. By the proved equality, $Q_k(h)$ is exactly $\exists h_0\preceq h.\,(k,h_0)\in C(W)$. The same footprint is chosen **before** quantifying over peers. Since $Q_k$ uses only lower-level data, forgetting higher registries preserves its truth, as required by §2.6.

At the atomic switch, open the invariant, take the incoming $Q_k$, install the outgoing packet with its private ownership, and close the invariant before running the incoming code. **Deposit** uses $C(W)\subseteq W$ to accept a caller's opaque contextual WP. **Resumption** uses $W\subseteq C(W)$ to recover that WP from the stored packet. With the opening mask restored, the resumed code can use the shared slot handle to open the same invariant again. The recursive dependency is real at the level of execution contracts, while the registered body has an independently constructed lower-level denotation.

This proves the equivalence for the stated safety observation and exchange interface, using ordinary coinduction and finite-prefix induction. An arbitrary masked Iris WP or the concrete xv6 switch contract would require its own composition, testing, and lower-level representation proofs. The companion note also develops a recurring-progress instance with marked exchanges and a nested least and greatest fixed point. [Detailed exchange model, §§2–5 and §7][continuation]

**In brief.** Once $t\leq d$, internal compatibility and test sufficiency close the chain $d\leq C(d)\leq C(t)\leq d$. Its mathematical value comes from finding $d$ and $t$ independently. A positive generator can provide $d$, composition supplies one inclusion, and a sufficient family of admissible tests supplies the other. Together they identify a self-referential class exactly and state the condition under which it is unique.

[kernels]: https://www.cip.ifi.lmu.de/~grinberg/t/22s/graphs.pdf#page=331
[tarski]: https://msp.org/pjm/1955/5-2/pjm-v5-n2-p11-s.pdf
[paco]: https://sf.snu.ac.kr/publications/ppcp.pdf
[fca]: https://iccl.inf.tu-dresden.de/w/images/4/49/IntroFCA-RW2019.pdf
[continuation]: https://chatgpt.com/library?file_id=libfile_fde3_f-2b659a4a8ae4819185f6b1350485d94e_d37bc0f7a7708191958dec42fabbf17c&account_id=personal

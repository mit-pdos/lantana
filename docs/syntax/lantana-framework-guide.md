# How Lantana stores a callback that can reopen its own invariant

*An Iris reader’s guide to the two foundations, the formula language, and the proof rules*

[Lean source snapshot, 8a4f3bc](https://github.com/mit-pdos/lantana/tree/8a4f3bcae1153f15b81cc988c0bd6801045addf6/no-step-index) · 14 December 2026

## The big picture

**Yes, the design has two foundations, a theorem connecting them, one extensible syntax, and proof-carrying smart constructors.** There is one more ingredient to keep in view. To turn a recursive specification into a runnable WP, the program logic must justify provisional calls by actual program steps.

| Question | Answer in the framework |
|---|---|
| What can this ghost state store? | **Semantic stratification** constructs the resource model and proves when an assertion can be represented exactly. |
| How can a specification refer to the world that stores it? | **Consistent knowledge** gives a way to establish recursive claims by proving them uniformly across candidate interpretations. |
| Why can those claims be stored here? | **The combination theorem** proves the candidates used by the proof respect the chosen resource boundary. |
| Why is it safe to execute a claim? | **The WP closing theorem** discharges provisional calls for a consistent candidate. |
| How do I describe a new invariant body? | **An unstratified formula language** supplies extensible names with a compositional interpretation. |
| How much of this appears in a client proof? | **`Encoded` constructors** package a formula, a native predicate and the theorem relating them. A library can expose ordinary `IProp` contracts. |

The source now contains both the language and its constructors. The earlier experimental `Built` record is called `Encoded`. The earlier `ask a` has become `call E e Q`, so the mask, expression and postcondition of a call are explicit.

**If you have five minutes**, read [the program](#1-the-program-that-motivates-everything), jump to [the two proofs of the same cell](#running-example-now-in-lean), then look at [the queue contracts](#8-what-a-queue-client-actually-proves).

**For the theory**, follow [ranks](#2-foundation-one--where-an-assertion-can-live), [knowledge](#3-foundation-two--what-it-means-to-know-a-claim), [WP closing](#4-how-a-known-claim-becomes-a-wp) and [their combination](#5-how-the-foundations-combine) in order. [The language](#6-one-formula-language-many-libraries) and [the constructor API](#7-the-user-interface-from-definition-to-execution) then explain how proofs use those results. [The failed converse](#a-concrete-counterexample-to-the-general-bridge) and [higher-rank import](#10-why-keep-ranks-if-knowledge-already-handles-the-callback) explain the boundary.

Rules below use Iris notation with ambient arguments suppressed. Lean snippets abbreviate types and are intended as reading aids.

## 1. The program that motivates everything

Suppose a location `ℓ` holds a function. The function `exchange ℓ` installs itself in that location, then invokes the previous occupant.

```text
skip        ≜ λ _, ()
exchange ℓ  ≜ rec self _ := (Xchg ℓ self) ()

let ℓ = ref skip in
  exchange ℓ ();
  (!ℓ) ()
```

The first exchange calls `skip`. The second call finds `exchange ℓ`, installs it again, and calls it again. This program can run forever. Its theorem is **safety**. No thread in any reachable configuration gets stuck.

An Iris proof suggests an invariant with body

$$
\exists f.\;\ell\mapsto f * \Box\,\mathsf{WP}(f\,())\{\_.\;\mathsf{True}\}.
$$

The WP must allow `f` to open this very invariant. An apparent circle arises when we try to define its meaning. WP uses world satisfaction, world satisfaction interprets registered invariants, and the body asks for WP again.

The prototype factors this into two statements. Let `c(f)` be a description of the call `f ()` with postcondition `True`, and let `K c(f)` be the assertion that this claim is known.

$$
\begin{aligned}
\mathsf{Body}_K(\ell) &\equiv
  \exists f.\;\ell\mapsto f * \Box K(c(f)),\\
K(c(f)) &\vdash \mathsf{WP}_K(f\,())\{\_.\;\mathsf{True}\}.
\end{aligned}
$$

The subscript on WP matters. This is the WP of the world whose invariant really contains `Body K ℓ`. Opening it allows us to execute the old occupant. Putting a new occupant in requires proof of a known claim. We will see why that distinction matters.

[HeapLang definitions](https://github.com/mit-pdos/lantana/blob/8a4f3bcae1153f15b81cc988c0bd6801045addf6/no-step-index/NoStepIndex/Examples/ProgramLogic/Foundations/Callback.lean#L70-L78) · [Proof using the formula language](https://github.com/mit-pdos/lantana/blob/8a4f3bcae1153f15b81cc988c0bd6801045addf6/no-step-index/NoStepIndex/Examples/ProgramLogic/Formula/Client.lean)

### The mental model for an Iris user

In ordinary Iris, guarded recursion supports a domain in which resources can contain propositions about resources. Opening an invariant exposes its body under a later. In this prototype, the resource model is built in rank order, and the recursion needed to run code is justified by a separate program proof.

There is still one BI of assertions, separating conjunction, a persistent invariant handle, masks, fancy updates and weakest preconditions. The useful change in perspective is to distinguish a registered **label** from its meaning.

```text
i      : invariant identifier
κ      : Label
d      : Label → IProp
inv N κ  ≜  ∃ i ∈ N, tag i κ
```

The tag records which label the invariant owns. World satisfaction uses `d κ` for the body of the closed invariant. In a proof at a fixed decoder `d`, opening transfers `d κ` and gives the obligation to restore it before recovering the mask. There is no later on that body.

We can reason about **one handle** at several candidate decoders. Each proof uses its own decoder consistently for world satisfaction, fancy updates and WP. There is no rule to change the decoder halfway through an opening.

[Invariant handle and access](https://github.com/mit-pdos/lantana/blob/8a4f3bcae1153f15b81cc988c0bd6801045addf6/no-step-index/NoStepIndex/Model/Inv/Invariants.lean) · [World satisfaction](https://github.com/mit-pdos/lantana/blob/8a4f3bcae1153f15b81cc988c0bd6801045addf6/no-step-index/NoStepIndex/Model/Inv/WSat.lean)

## 2. Foundation one — where an assertion can live

### Build the resource world in order

Start with a base resource algebra `B`, for example the heap. Let `GF X` be the ghost-state algebra whose stored predicates can have representation type `X`. Write `I` for a well-founded linear order of ranks with a least element and successors. Natural numbers suffice for the picture below.

```text
Hlt r      ≃ B × (Π s < r, GF (Carrier s))
Carrier r  ≃ Hlt r → Prop
World      ≃ B × (Π r : I, GF (Carrier r))
IProp      = Pred World
```

Only the definition of `Carrier` recurses on ranks. `Carrier 0` contains raw predicates of the base. `Carrier 1` can additionally inspect ghost state at rank 0. `Pred World` consists of predicates that hold only on valid resources and are upward closed among valid resources.

A rank bounds **which resources a proposition observes**. Taking a program step consumes no rank. There is a single `IProp`, so in a proof we can write `P ∗ Q` without assigning both operands the same rank.

[World and carrier](https://github.com/mit-pdos/lantana/blob/8a4f3bcae1153f15b81cc988c0bd6801045addf6/no-step-index/NoStepIndex/Model/Tower/World.lean#L65-L117) · [The semantic predicates](https://github.com/mit-pdos/lantana/blob/8a4f3bcae1153f15b81cc988c0bd6801045addf6/no-step-index/NoStepIndex/Model/Logic/Pred.lean#L29-L48)

### The exact test for native storage

`proj r` forgets all ghost state of rank `r` and above. The definition of `Fits` says that a valid world can be replaced by another with the same projection.

```lean
def Fits (r : I) (P : IProp) : Prop :=
  ∀ w w', ✓ w → ✓ w' → proj r w = proj r w' →
    P.holds w → P.holds w'
```

By symmetry this is an equivalence of truth values. The representation functions and their key laws are

```text
repr r : IProp → Carrier r
lift r : Carrier r → IProp

Fits.iff_exists_lift   Fits r P ↔ ∃ p : Carrier r, P = lift r p
lift_repr              Fits r P → lift r (repr r P) = P
```

`repr` tests `P` with the missing resources filled by units. `lift` takes the upward closure of a raw predicate over the projected world. These operations make sense even for a predicate that fails the test. In that case the round trip can lose information.

**Example.** A points-to assertion uses the base and fits at rank 0. Save it at rank 0. The receipt for this save observes the saved-proposition ghost state at rank 0, so the receipt itself fits at rank 1. In a model with only native labels, `receipt_rank` proves the receipt cannot be stored at rank 0 and `save_twice` actually stores it one rank up.

[Definitions and representation laws](https://github.com/mit-pdos/lantana/blob/8a4f3bcae1153f15b81cc988c0bd6801045addf6/no-step-index/NoStepIndex/Model/Tower/Fits.lean#L37-L108) · [Two successive saves](https://github.com/mit-pdos/lantana/blob/8a4f3bcae1153f15b81cc988c0bd6801045addf6/no-step-index/NoStepIndex/Examples/Model/Foundations/Storage.lean)

### Why a formula at rank 0 can mention rank 0

There are two forms of label at a rank.

```text
LabelAt r = Carrier r ⊕ U (Carrier r)

dec D ⟨r, inl p⟩ = lift r p
dec D ⟨r, inr u⟩ = D r u

Stratified D  ≜  ∀ r u, Fits (succ r) (D r u)
```

Here `U` is the type family of names chosen by the library. A native label directly contains a lower predicate. A named label contains data whose meaning the decoder supplies. It is the **successor** in `Stratified` that lets this meaning see ghost state of its own rank.

For a fixed decoder, `storable_iff` states the precise boundary.

$$
\mathsf{Storable}(D,r,P)
\;\iff\;
\mathsf{Fits}(r,P)\;\lor\;\exists u.\;D(r,u)=P.
$$

In particular, `Fits (succ r) P` alone supplies no name for `P`. We must exhibit one. The formula language in §6 is a reusable way to construct such names.

[Labels, decoders and storage](https://github.com/mit-pdos/lantana/blob/8a4f3bcae1153f15b81cc988c0bd6801045addf6/no-step-index/NoStepIndex/Model/Ghost/Labels.lean#L45-L110)

### A useful operation on arbitrary assertions

Define `floor b P := lift b (repr b P)`. Its three laws are worth remembering.

```text
Fits b (floor b P)
floor b P ⊢ P
Fits b P → floor b P = P
```

More generally, any `R` that fits at `b` and entails `P` also entails `floor b P`. Thus proving the floor can demand more resources than proving `P`. In §5 we use it to make an interpreter well-defined on arbitrary inputs and then prove it disappears on the inputs that matter.

[Floor and its laws](https://github.com/mit-pdos/lantana/blob/8a4f3bcae1153f15b81cc988c0bd6801045addf6/no-step-index/NoStepIndex/Model/Tower/Floor.lean)


## 3. Foundation two — what it means to know a claim

Forget ranks, heaps and programs for a moment. We want to justify a family of assertions even if the test for whether they are justified mentions that very family.

### Four objects with different types

Let `C` be any type of claims. A claim is a **key** for a specification. A value of type `C` contains no proof of its specification.

```text
Know       := C → IProp
G          : Know                 a candidate interpretation
V          : Know → Know          the test of validity
K          : Know                 the result, known V
```

Read `G c` as “the resource assigned to claim `c` by this candidate.” Read `V G c` as “the obligation for implementing `c` if the world uses `G`.” For example, a key may describe calling a function. Its validity will involve a WP over that candidate's decoder.

Order these families by pointwise entailment.

$$
G\le H \quad\Longleftrightarrow\quad
\forall c.\;G(c)\vdash H(c).
$$

A candidate is **consistent** if `G ≤ V G`. That is the direction needed to use an assumed claim. We may have no solution to the stronger equation `G = V G`.

### Constructing K

The construction works in any complete lattice `A`. The following are the essential definitions with implicit parameters made local.

```lean
inductive Generated (V : A → A) : A → Prop
  | apply {y} : Generated V y → Generated V (V y)
  | sInf {s : A → Prop} :
      (∀ y, s y → Generated V y) → Generated V (sInf s)

def known (V : A → A) : A := sInf (Generated V)
```

The empty meet gives `⊤`. Close under `V` and arbitrary meets. Finally take the meet of every candidate obtained in this way. In the assertion instance that last meet behaves pointwise like universal quantification over generated candidates.

A key distinction is `Generated V G : Prop` versus `G c : IProp`. The former classifies the candidate at the meta-level. The latter is a resource one can frame, store or consume in a separation-logic proof.

**A generated candidate need not be consistent.** For example, `⊤ c = True` even when `c` describes a stuck program. This is why an arbitrary `G` cannot be used as a closed program specification.

### A calculation small enough to do by hand

Use sets of two claims `a` and `b`. Make `a` always valid, and make `b` valid exactly when `b` is absent from the candidate.

| Candidate `X` | `V X` |
|---|---|
| `{a,b}` | `{a}` |
| `{a}` | `{a,b}` |

These are all the generated sets. Their intersection is `K = {a}`. Thus `K ⊆ V K`, yet `V K` contains an extra element. No fixed point exists because membership of `b` would equal its own negation.

This explains why the generic theorem gives one direction. Section 9 gives a separate HeapLang example showing the practical consequence for WP.

[The two-claim example](https://github.com/mit-pdos/lantana/blob/8a4f3bcae1153f15b81cc988c0bd6801045addf6/no-step-index/NoStepIndex/Examples/Model/Foundations/TwoClaims.lean)

### Why the rules are sound

Write `Global G` for `Generated V G`. Three facts account for most of the framework.

1. **Elimination.** `Global G` implies `K ≤ G` and `K ≤ V G`. Both `G` and `V G` belong to the class whose meet defines `K`. In particular `K` itself is generated, by meet closure, so `K ≤ V K`.
2. **Introduction.** If `X ≤ V G` for every global `G`, then `X ≤ K`.
3. **Coinduction.** For introduction it suffices to show `X ≤ V G` only for global `G` satisfying `X ≤ G`.

The last rule looks circular. Its proof is ordinary induction on the derivation of `Generated V G`. Prove `X ≤ G`. At a meet, apply the induction hypotheses to all members. At `V Y`, the induction hypothesis gives `X ≤ Y`, exactly the premise that allows the proposed proof to establish `X ≤ V Y`. Taking the meet finishes the proof.

For one claim and a precondition `P`, the version used by a programmer is

$$
\frac{\forall G.\;\mathsf{Global}(G)\Rightarrow
       (P\vdash G(c))\Rightarrow(P\vdash V(G)(c))}
     {P\vdash K(c)}
\quad\text{(known\_fix)}
$$

The self hypothesis is an entailment `P ⊢ G c`. The user must still supply `P` to use it. No monotonicity of `V` was needed. When `V` is monotone, the construction [recovers the greatest fixed point](https://github.com/mit-pdos/lantana/blob/8a4f3bcae1153f15b81cc988c0bd6801045addf6/no-step-index/NoStepIndex/Model/Regimes/Monotone.lean). For general `V`, calling `K` the greatest consistent candidate would be wrong. Two consistent candidates can even lack a common consistent upper bound.

[Construction and proofs](https://github.com/mit-pdos/lantana/blob/8a4f3bcae1153f15b81cc988c0bd6801045addf6/no-step-index/NoStepIndex/Model/Knowledge/Knowledge.lean#L56-L154) · [Single-claim rules](https://github.com/mit-pdos/lantana/blob/8a4f3bcae1153f15b81cc988c0bd6801045addf6/no-step-index/NoStepIndex/ProgramLogic/Knowledge/Claims.lean#L363-L428)

**Optional detail for reading the model files.** The more general construction [`knownAt u V`](https://github.com/mit-pdos/lantana/blob/8a4f3bcae1153f15b81cc988c0bd6801045addf6/no-step-index/NoStepIndex/Model/Knowledge/Cut.lean) applies `known` to `fun Y => V (Y ⊓ u) ⊓ u`. Here `u` is an upper bound in the knowledge lattice. The ordinary construction uses `u = ⊤`. The rank boundary `cut b` used for invariant masks in §5 is a different object.

## 4. How a known claim becomes a WP

The order-theoretic construction alone says nothing about programs. We now choose `V` so that its consistency proof actually lets us run code.

### The program-specific data

In the generic program logic, a family `A : Claims … C` supplies these four fields.

```text
dec  : Know → Label → IProp
mask : C → NSet Nm
expr : C → Expr
post : Know → C → Val → IProp
```

Fix the domain of invariant names `S` and write `d_G := A.dec G`. To simplify the presentation take the ambient library interface to be empty, as it is for formula levels. Write `E_c`, `e_c`, `Φ_G,c` for the mask, expression and postcondition of `c`.

There are two judgments at the **same** decoder.

```text
WP_G  E e Φ  := pwp S d_G ∅      ⊥ E e Φ
RWP_G E e Φ  := pwp S d_G Run_G  ⊥ E e Φ
```

`Run_G` is a provisional call interface. The `⊥` says we are using no additional coinduction hypothesis. The interface can justify the following rule for a non-value expression when `E_c ⊆ E`.

$$
G(c)\ \vdash\ \mathsf{RWP}_G(E,e_c,\Phi_{G,c}).
$$

This is `Claims.gwp_run_post` specialized to the relative judgment. For `c(f)` it applies to `f ()`, an application, even when `f` itself is a value. It is a rule **inside a judgment that explicitly allows the call**. Merely holding `G c` cannot establish the plain WP of arbitrary `G`.

### Why validation requires a step

If validity were just `RWP_G`, any non-value call could immediately justify itself through `Run_G`. Even a stuck expression would pass. Instead, the actual definition has the following shape.

```text
V G c := fupd S d_G E_c E_c
           (wpPre S d_G RWP_G (E_c, e_c, Φ_G,c))
```

`wpPre` is one unfolding of operational WP. A value must establish the postcondition through an update. For a non-value, we must prove reducibility from the state interpretation and handle every possible step. Only the reduct and forked threads are passed to the recursive judgment `RWP_G`.

This is why a β-step is useful in a callback proof. It discharges the outer operational obligation before the body can use provisional calls.

### Removing the provisional interface

The closing theorem, `Claims.Consistent.pwp_close`, says

$$
G\le V(G)
\quad\Longrightarrow\quad
\mathsf{RWP}_G(E,e,\Phi)\vdash\mathsf{WP}_G(E,e,\Phi).
$$

Operationally, replace each provisional call by its validity proof. Every replacement of a non-value call exposes a real program step before further provisional calls. This supports the coinductive safety argument. Throughout the proof, the decoder stays `d_G`.

Apply this at `G = K`. The resulting theorem is `Claims.known_pwp`.

$$
K(c)\;\vdash\;V(K)(c)
\;\vdash\;\mathsf{RWP}_K(E_c,e_c,\Phi_{K,c})
\;\vdash\;\mathsf{WP}_K(E_c,e_c,\Phi_{K,c}).
$$

**Two separate arguments justify recursion.** Induction on `Generated` justified using the candidate claim while constructing `K`. Operational coinduction justified executing it. Neither supplies an unrestricted Löb rule.

[One operational layer](https://github.com/mit-pdos/lantana/blob/8a4f3bcae1153f15b81cc988c0bd6801045addf6/no-step-index/NoStepIndex/ProgramLogic/Judgment/Core.lean#L61-L72) · [Provisional calls and validity](https://github.com/mit-pdos/lantana/blob/8a4f3bcae1153f15b81cc988c0bd6801045addf6/no-step-index/NoStepIndex/ProgramLogic/Knowledge/Claims.lean#L118-L214) · [Closing](https://github.com/mit-pdos/lantana/blob/8a4f3bcae1153f15b81cc988c0bd6801045addf6/no-step-index/NoStepIndex/ProgramLogic/Knowledge/Claims.lean#L275-L300)


## 5. How the foundations combine

We now have a specification `K c` that runs. What ensures that an invariant of rank `r` can use it? There are two obligations. Its meaning must fit at `b := succ r`, and the invariant must have a label with that meaning.

### The support theorem

```text
FitsAll b G := ∀ c, Fits b (G c)

Assume  ∀ G, FitsAll b G → FitsAll b (V G).

fits_generated   Generated V G → FitsAll b G
fits_known       FitsAll b (known V)
```

The first proof is induction on `Generated`. Meets preserve fitting because all their components are insensitive to the missing resources. The `apply` case is the assumption. The second theorem follows because `K` is generated.

For program claims, the work is in proving that assumption. In the formula instance, `Level.atLevel` assumes the program resources fit at some `s ≤ succ r`, expressed by `ProgramRank` and `RankLe`. `Claims.AtLevel.fits_valid` checks the state interpretation, fork postcondition, world satisfaction, masks, postconditions and the permitted calls. The domain `cut b` contains invariant identifiers of ranks strictly below `b`. Thus at `b = 1` a rank-0 callback can access rank-0 invariants.

[Generic support theorem](https://github.com/mit-pdos/lantana/blob/8a4f3bcae1153f15b81cc988c0bd6801045addf6/no-step-index/NoStepIndex/Model/Combined/Support.lean#L50-L67) · [The program-specific proof](https://github.com/mit-pdos/lantana/blob/8a4f3bcae1153f15b81cc988c0bd6801045addf6/no-step-index/NoStepIndex/ProgramLogic/Combined/Claims.lean#L58-L108)

### Why the support proof does not go in circles

A call formula naming claim `c` has the following interpretation.

$$
\mathsf{eval}_G(\mathsf{call}\ c)=\mathsf{floor}_{b}(G(c)).
$$

The order of the proof is important.

1. **All candidates.** The floor fits at `b` even for a completely arbitrary `G`. Induction over formulas now proves that every reading fits. This is `Level.fits_eval`.
2. **Validity.** Given `FitsAll b G`, the formula readings and the other program parameters give `FitsAll b (V G)`.
3. **Generated candidates.** The support theorem gives `FitsAll b G` for every `Global G`, including `K`.
4. **Exact reading.** The floor disappears. `Level.read_call` gives `eval G (call c) = G c` under `Global G`.

Now take the actual name of the cell formula. Its reading at `K` is literally `Body K ℓ`. We can store this by name at rank 0. Since that reading fits at rank 1, we can also store it natively at rank 1. These are the two routes of storage.

**Which equation is exact?** The decoder equation for the stored body is exact. The claim-to-WP theorem is an entailment. This is how one can have same-rank storage and still lack a general fixed-point equation for WP.

[Reading and support](https://github.com/mit-pdos/lantana/blob/8a4f3bcae1153f15b81cc988c0bd6801045addf6/no-step-index/NoStepIndex/ProgramLogic/Formula/Formula.lean#L214-L248) · [Level and call theorems](https://github.com/mit-pdos/lantana/blob/8a4f3bcae1153f15b81cc988c0bd6801045addf6/no-step-index/NoStepIndex/ProgramLogic/Formula/Formula.lean#L319-L347) · [Two storage routes](https://github.com/mit-pdos/lantana/blob/8a4f3bcae1153f15b81cc988c0bd6801045addf6/no-step-index/NoStepIndex/Model/Combined/Support.lean#L144-L162)

### What each foundation contributes on its own

| If we use… | What remains available | What still needs an argument |
|---|---|---|
| Ranks alone | Exact native storage, saved propositions, and a higher rank for a new client’s private assertion | Interpreting a callback that needs the invariant in which its own claim is stored |
| Knowledge alone | A recursive callback at a fixed, flat registry of names | A general place to put previously unanticipated semantic predicates and their ownership receipts |
| Both | Same-rank recursive contracts and higher-rank reuse of completed proofs | An appropriate label, the domain-specific validity proof, and the usual resource obligations |

The repository contains both the [flat callback](https://github.com/mit-pdos/lantana/blob/8a4f3bcae1153f15b81cc988c0bd6801045addf6/no-step-index/NoStepIndex/Examples/ProgramLogic/Foundations/CallbackFlat.lean) and the [tower instance](https://github.com/mit-pdos/lantana/blob/8a4f3bcae1153f15b81cc988c0bd6801045addf6/no-step-index/NoStepIndex/Examples/ProgramLogic/Foundations/CallbackTower.lean). Their shared proof is evidence that the two ideas really do separate. The formula client repeats this proof pattern directly with structured claim keys. It is a separate proof of the same program.

## 6. One formula language, many libraries

The two foundations already work with application-specific labels. The point of the formula language is to avoid designing a fresh label type, decoder and support proof for every new invariant.

### Construction order

The language sits above the foundations as an API. There is one subtlety in how Lean constructs the model. **Raw syntax is defined before the world. Its semantics comes afterward.**

```mermaid
flowchart TD
    A["Fragments and Form X"] --> B["Tower with formula labels"]
    B --> C["Carrier r and IProp"]
    C --> D["Level and evaluation at G"]
    D --> E["Claim validity V"]
    F["Generic knowledge theorem"] --> G["Global candidates and K"]
    E --> G
    C --> H["Support theorem"]
    E --> H
    G --> I["Exact reading at global G"]
    H --> I
    I --> J["Encoded constructors and invariant rules"]
    G --> K["WP closing at K"]
    J --> L["Library and client proofs"]
    K --> L
```

The syntax is unstratified in the sense that there is no family `Form₀, Form₁, …` where a formula can quantify over the previous syntax. There is one inductive family `Form … X`, instantiated at `X := Carrier r`. A `Level` picks an actual semantic rank and supplies an interpretation at that rank. These are different choices.

### What is stored

Suppress fixed language parameters and write `Fm X` for `Form Mask Expr Val S X`. Here `S` denotes a signature. In the WP rules `S` denoted an invariant domain. In the formula implementation that domain is `L.domain`.

```lean
structure Fragment where
  Op  : Type u
  Pos : Op → Type u → Type u

inductive Fm (X : Type u) where
  | native (p : X)
  | call (E : Mask) (e : Expr) (Q : Val → Fm X)
  | node (i : S.Slot) (o : (S.part i).Op)
      (kids : (S.part i).Pos o X → Fm X)

structure Claim where
  mask : Mask
  expr : Expr
  post : Val → Fm (Carrier r)
```

This gives an exact answer to “What is a claim?” in the formula instance. It is the triple `⟨E,e,Q⟩`, including **the postcondition syntax**. In the abstract knowledge theorem it could have been any key type. A formula may contain another call in a postcondition. The syntax is still a well-founded tree.

The interpreter is parameterized by `G : Claim → IProp`.

```text
L.eval G (.native p)      = lift r p
L.eval G (.call E e Q)    = floor (succ r) (G ⟨E,e,Q⟩)
L.eval G (.node i o kids) =
    (L.algebra i).run o kids (fun j => L.eval G (kids j))
```

Notice where the evaluator stops. A call looks up the **whole key**. To determine what the call promises on return, `L.claims.post G c v` evaluates `c.post v` at `G`. This separation allows a returned value to carry another known claim.

A claim stores a mask **code**. The level resolves it to an actual set of invariant names by `L.claims.mask c = L.mask c.mask`. It also supplies a fixed interpreter `rest` for the other ranks. The current rank uses `eval G`. Together these supply `L.claims.dec G`. The assembled level takes the ambient call interface to be empty.

[Form, Claim and Level](https://github.com/mit-pdos/lantana/blob/8a4f3bcae1153f15b81cc988c0bd6801045addf6/no-step-index/NoStepIndex/ProgramLogic/Formula/Formula.lean#L108-L300)

### What CRIS contributes

A fragment is a library of operations. `Pos o X` is the type indexing the children of operation `o`. A separating conjunction has a left and a right child. An existential has one child for every possible witness.

The Iris analogue is an `inG` instance with a second witness for interpretation.

| Evidence | What a library can conclude |
|---|---|
| `FragmentIn F S` | There is a chosen slot for `F` in this language. The library can build a node. |
| `AlgebraIn L a` | The implementation at that same slot is `a`. The library can use its own reduction theorem. |
| `Algebra.fits` | If the child readings fit, the result fits at `succ r`. |

`Level.reduce` is the generic payoff. It reduces an abstractly installed operation to its local implementation without unfolding all the other libraries.

```text
L.eval G (Form.put o kids)
  = a.run o kids (fun j => L.eval G (kids j))
```

Why pass the children twice? `∗` combines the two **meanings**. An invariant operation uses the original **formula** as its label. Its handle should stay the same even when the provisional interpretation changes.

There is a concrete reason to preserve the original formula. Take a native leaf for `emp` and the separating conjunction of that leaf with itself. The two trees have equal readings at every candidate while the registry assigns them distinguishable tags. The theorem `equal_reading_distinct_tags` proves this. Rewriting a decoded body by its meaning is sound. Replacing syntax underneath every operation that inspects code would require additional evidence.

[CRIS design carried into Lantana](https://github.com/mit-pdos/lantana/blob/8a4f3bcae1153f15b81cc988c0bd6801045addf6/docs/syntax/cris-syntax-plan.md) · [Reduction](https://github.com/mit-pdos/lantana/blob/8a4f3bcae1153f15b81cc988c0bd6801045addf6/no-step-index/NoStepIndex/ProgramLogic/Formula/Formula.lean#L233-L253) · [Distinct tags](https://github.com/mit-pdos/lantana/blob/8a4f3bcae1153f15b81cc988c0bd6801045addf6/no-step-index/NoStepIndex/Examples/ProgramLogic/Formula/NoRewriteUnderHandle.lean)

### What can we quantify over?

In native `IProp`, quantification is semantic. In particular, it can range over `IProp` itself. To prove `Fits r (∀ x, Φ x)` it suffices to prove `Fits r (Φ x)` for every `x`. Binding a variable and storing an arbitrary value of that variable are different questions.

For a stored formula, the binder needs a type of positions available when building the raw syntax. The current `Ty` library provides the following choices for `X : Type (d+1)`.

| Binder code | What the variable ranges over |
|---|---|
| `.data A` | Any host type `A : Type d`, with a universe lift hidden by the constructors |
| `.types` | `Type d` itself |
| `.lower` | `X`, here the lower predicate carrier |
| `.arr a b` and `.list a` | Function spaces and lists built from these sorts |
| `.ext o args` | A library-defined type constructor applied to other sorts |

The example uses HeapLang data in `Type 0` and a carrier and formulas in `Type 1`. A larger signature description is a fixed parameter. Each node stores a small slot, operation and family of children. The tree stays in the carrier universe. The implementation demonstrates quantification over `List (Option X)`, `Option (X → X)` and `Type 0`.

A direct binder with children `Fm X → Fm X` would put the inductive type in a negative position. The final semantic `IProp` also depends on this very syntax and is unavailable as an arbitrary raw binder sort. The practical default is to bind ordinary data, quantify over the lower carrier when necessary, and keep supported semantic subformulas native.

[Binder definitions](https://github.com/mit-pdos/lantana/blob/8a4f3bcae1153f15b81cc988c0bd6801045addf6/no-step-index/NoStepIndex/ProgramLogic/Formula/Binders.lean#L40-L76) · [Extension and linking example](https://github.com/mit-pdos/lantana/blob/8a4f3bcae1153f15b81cc988c0bd6801045addf6/no-step-index/NoStepIndex/Examples/ProgramLogic/Formula/Link.lean#L171-L258)


## 7. The user interface, from definition to execution

### Write a body once

A library author works with this record. Here `Fm` abbreviates the formulas at the chosen rank and `Know` the family `Claim → IProp`.

```lean
structure Encoded (L : Level … r) where
  form : Fm
  pred : Know → IProp
  read : ∀ G, L.Global G → L.eval G form = pred G
```

Read the fields as “what to store,” “what I want to reason about,” and “why opening gives me that.” Only `form` is stored. `pred` and `read` live outside the resource world.

| Smart constructor | Meaning at `G` | Proof it packages |
|---|---|---|
| `Encoded.native P h` | `P` | `lift_repr h`, where `h : Fits r P` |
| `Encoded.call c` | `G c` | `Level.read_call` |
| `p.sep q` | `p.pred G ∗ q.pred G` | Local reduction and both child proofs |
| `Encoded.existsData f` | `∃ x, (f x).pred G` | The binder rule, including universe lifting |
| `p.inv N` | `p.handle N` | The handle operation observes `p.form` |

`p.handle N` is a native `IProp`, ready for the proof mode. `p.inv N` is an `Encoded L` that embeds the handle into another formula. Only the latter requires installing the handles fragment.

The implementation also has `p.stated P h`. It retains exactly the same formula and presents `P` as its predicate using `h : p.pred = P`. Often `rfl` suffices. This lets the proof mode see an existential or a wand directly.

[The Encoded record and constructors](https://github.com/mit-pdos/lantana/blob/8a4f3bcae1153f15b81cc988c0bd6801045addf6/no-step-index/NoStepIndex/ProgramLogic/Formula/Code.lean#L72-L162) · [Connectives](https://github.com/mit-pdos/lantana/blob/8a4f3bcae1153f15b81cc988c0bd6801045addf6/no-step-index/NoStepIndex/ProgramLogic/Formula/Logic.lean)

### The three rules a user encounters first

Fix `p : Encoded L` and a global `G`. Let `N` abbreviate the namespace at this rank, and use fancy updates over the decoder of `G`. Allocation needs the usual supply of fresh identifiers. Access requires `N ⊆ E`.

```text
inv_alloc       p.pred G ⊢ |={E}=> p.handle N

inv_alloc_self  (p.handle N -∗ p.pred G) ⊢ |={E}=> p.handle N

inv_acc         p.handle N ⊢ |={E,E∖N}=>
                  p.pred G ∗ (p.pred G -∗ |={E∖N,E}=> emp)
```

The self-allocation rule lets a proof use the handle while supplying the body of a *fixed code*. It does not manufacture a solution to an arbitrary recursive equation on assertions.

For a family `q : Val → Encoded L`, `Encoded.claim E e q` packages `E`, `e` and `fun v => (q v).form`. The execution rule exposes the native postcondition.

```text
Encoded.execute
  L.known (Encoded.claim E e q)
    ⊢ L.wp E e (fun v => (q v).pred L.known)
```

[Invariant rules](https://github.com/mit-pdos/lantana/blob/8a4f3bcae1153f15b81cc988c0bd6801045addf6/no-step-index/NoStepIndex/ProgramLogic/Formula/Invariants.lean#L110-L130) · [Execution](https://github.com/mit-pdos/lantana/blob/8a4f3bcae1153f15b81cc988c0bd6801045addf6/no-step-index/NoStepIndex/ProgramLogic/Formula/Code.lean#L149-L165)

### Running example, now in Lean

The rank-0 callback proof uses a native points-to, a call with the trivial postcondition, and a persistent assertion about the occupant. Here is the shape of `FormulaClient.taskCell`, with the ambient arguments and the single `Unit` argument suppressed.

```lean
abbrev task (f : Val) :=
  Encoded.claim full hl(v(&f) #()) (fun _ => Encoded.fact True)

abbrev cell (ℓ : Loc) : Encoded L :=
  (Encoded.existsData fun f : Val =>
    (pt ℓ f).sep (Encoded.call (task f)).box).stated
      fun G => iprop(∃ f : Val, ℓ ↦ f ∗ □ G (task f))
```

The source uses `□ (∀ a : Unit, G (unitCall f a))`. Instantiating at `()` gives the fact above. For every global `G` the entire correspondence proof is `(cell ℓ).read G hG`.

Write `Hℓ` for the persistent handle and `F` for `exchange ℓ`. Compare the two proofs that use the same handle.

| | Proving the new occupant is a task | Running an occupant |
|---|---|---|
| Goal | `Hℓ ⊢ K (task F)` | `Hℓ ⊢ WP_K ((!ℓ) ()) { True }` |
| Decoder during the proof | Arbitrary generated `G` | The final `K` |
| What opening yields | `ℓ ↦ v ∗ □ G (task v)` | `ℓ ↦ v ∗ □ K (task v)` |
| How the call is justified | `gwp_run_post` in the relative judgment | `Encoded.execute` in the closed judgment |

**Producer proof — `exchange_known`.** This is where the new proof principle earns its keep.

1. Apply `known_fix_pure_step` to the β-step of `F ()`. The remaining expression is `(Xchg ℓ F) ()`.
2. Fix arbitrary `G` and `hG : Global G`. The rule gives `hself : Hℓ ⊢ G (task F)`. The goal is a relative WP at `G`.
3. Focus on `Xchg` with bind. Open `Hℓ` at `hG` and obtain the old `v`, the heap cell and `□ G (task v)`.
4. Exchange the heap value. We now have `ℓ ↦ F`. The persistent handle is still available, so `hself` proves the new claim. Since its premise is persistent, we can establish the boxed claim needed to close.
5. Close the invariant and recover the full mask. The old claim remains available. Apply `gwp_run_post` to `v ()` using `Run_G`, the restored mask, and the fact that an application is a non-value.
6. The relative proof is complete for every generated `G`. The introduction rule gives `K (task F)`. No case split on `v = F` was necessary.

**Consumer proof — `run_cell`.** Open at `K` using `L.global_known`, load `v`, put the cell and persistent claim back, close, and execute the retained `K (task v)`. Here no provisional call rule is required.

The closed theorem `exchange_safe` quantifies over reachable thread pools and states. It mentions no ranks, formulas or candidate interpretations. The proof is instantiated again with a third-party conjunction fragment and an extra binder constructor. This is reuse of one parametric proof in two assemblies. It does not transport an already allocated invariant across different resource models.

[Cell and both proofs](https://github.com/mit-pdos/lantana/blob/8a4f3bcae1153f15b81cc988c0bd6801045addf6/no-step-index/NoStepIndex/Examples/ProgramLogic/Formula/Client.lean#L82-L178) · [Closed client theorem](https://github.com/mit-pdos/lantana/blob/8a4f3bcae1153f15b81cc988c0bd6801045addf6/no-step-index/NoStepIndex/Examples/ProgramLogic/Formula/Client.lean) · [Second assembly](https://github.com/mit-pdos/lantana/blob/8a4f3bcae1153f15b81cc988c0bd6801045addf6/no-step-index/NoStepIndex/Examples/ProgramLogic/Formula/Link.lean#L201-L258)

### What happened to bind and atomic?

The familiar proof structure survives. The implementation distinguishes the ambient call interface `J` from an additional coinduction hypothesis `X`.

- `pwp_bind` proves the focused expression with hypothesis `⊥` and puts the original `X` back on the continuation. At `X = ⊥` this is ordinary WP bind. A more general `gwp_bind` is available when the focused proof also needs hypotheses.
- `gwp_atomic` changes masks around a weakly atomic expression. The inner WP uses the empty interface and empty hypotheses. The atomic operation supplies a real step. The proof above uses this for the exchange and makes the provisional call only after restoring the mask.

[Bind](https://github.com/mit-pdos/lantana/blob/8a4f3bcae1153f15b81cc988c0bd6801045addf6/no-step-index/NoStepIndex/ProgramLogic/Judgment/Judgment.lean#L641-L651) · [Atomic](https://github.com/mit-pdos/lantana/blob/8a4f3bcae1153f15b81cc988c0bd6801045addf6/no-step-index/NoStepIndex/ProgramLogic/Judgment/Judgment.lean#L790-L800)


## 8. What a queue client actually proves

The queue implementation generalizes the callback from `f ()` to `f a`. It uses the following key and predicate, with `K` the knowledge of the assembled level.

```text
task(f,a)      := ⟨full, f a, λ _. code(True)⟩
isTask G f a   := G (task(f,a))
T f a          := isTask K f a
```

The queue's lock protects a list. Its protected content has the shape

$$
\exists ts.\;c\mapsto\mathsf{listVal}(ts) \;*\;
\mathop{\Large\ast}_{t\in ts}
\bigl(\exists f,a.\;\ulcorner t=(f,a)\urcorner * G(\mathsf{task}(f,a))\bigr).
$$

Here the lock and list remain ordinary proof concepts. The formula author encodes the points-to natively and the claim by a call. `Encoded.bigSep` combines the elements. Unlike the callback cell, the queue can transfer a task resource just once. Its contract does not demand a boxed task for every item.

### Three different roles

**A client** sees an abstract WP `W`, a queue handle `H` and a task predicate `T`. The actual contract fields include

```text
Send   □ H q ∗ T f a ∗ Φ () ⊢ W (put q (f,a)) Φ
Poll   □ H q                ⊢ W (run q) (λ _. True)
Call   T f a                ⊢ W (f a) (λ _. True)
```

**A callback author** can use `Registration.register`. For a precondition `D`, show that `f a` β-reduces to `e`. Then prove `e` safe from `D` uniformly over registry, domain, decoder, interface and provisional task predicate `U`. In that proof the author gets

- the `Send`, `Poll` and `Call` rules using `U`,
- `T g b ⊢ U g b` for previously established tasks, and
- `D ⊢ U f a` for the callback being registered.

The conclusion is `D ⊢ T f a`. The self premise is what permits a callback such as `repeatInc` to put itself back on the same queue. This API hides ranks and `Generated`. The uniform body proof remains a real obligation.

**A library author** proves that the concrete knowledge-backed queue implements these contracts and this registration rule. A callback that needs a particular decoder to open its own encoded invariant can instead be established directly as a known claim. `scheduleExchange` takes the cell handle from §7, derives this claim, and uses the ordinary `Send` contract. The queue itself needs no change.

The linked application theorem establishes safety and that the main thread, if it has returned, has value `#37`. It makes no scheduling or eventual-return guarantee.

[Queue body](https://github.com/mit-pdos/lantana/blob/8a4f3bcae1153f15b81cc988c0bd6801045addf6/no-step-index/NoStepIndex/Examples/ProgramLogic/Modules/Queue.lean#L70-L112) · [Client contracts](https://github.com/mit-pdos/lantana/blob/8a4f3bcae1153f15b81cc988c0bd6801045addf6/no-step-index/NoStepIndex/Examples/ProgramLogic/Modules/Contracts.lean#L59-L105) · [Registration rule](https://github.com/mit-pdos/lantana/blob/8a4f3bcae1153f15b81cc988c0bd6801045addf6/no-step-index/NoStepIndex/Examples/ProgramLogic/Modules/Registration.lean) · [Its proof](https://github.com/mit-pdos/lantana/blob/8a4f3bcae1153f15b81cc988c0bd6801045addf6/no-step-index/NoStepIndex/Examples/ProgramLogic/Modules/QueueRegistration.lean) · [Linked client and exchange](https://github.com/mit-pdos/lantana/blob/8a4f3bcae1153f15b81cc988c0bd6801045addf6/no-step-index/NoStepIndex/Examples/ProgramLogic/Modules/QueueLink.lean#L65-L110)

## 9. The boundary — when can I replace a known claim by WP?

This section is for authors who want an Iris-style API involving ordinary WPs. Write `W c` for the **plain** WP of `c` at the decoder of `K`, with the postcondition also interpreted at `K`.

Three judgments answer three different questions.

| Question | Judgment |
|---|---|
| Does a formula mean the intended predicate? | `p.read G hG` |
| Can I replace claims inside this predicate? | `Moves s p.pred` plus the indicated entailments |
| Can I establish a claim from my resources? | `D ⊢ K c`, usually by `known_intro`, `known_fix` or a library rule |

### The sign tells you which direction costs work

The direction supplied by the framework is `K c ⊢ W c`. Call the reverse direction `W c ⊢ K c` a **bridge** for `c`. Say that we *deposit* when converting the plain version into the stored version and *withdraw* when converting back. These words refer only to assertion conversion. Allocation or opening still has its own mask and resource rules. The table lists sufficient premises for the generic structural rules.

| Stored predicate | Deposit from the WP version | Withdraw to the WP version |
|---|---|---|
| `K a` | Bridge for `a` | Free |
| `K a -∗ R` | Free | Bridge for `a` |
| `K a -∗ K b` | Bridge for `b` | Bridge for `a` |

For the second row, suppose you have `W a -∗ R`. Given `K a`, execute it to obtain `W a`, then supply that to the wand. Going the other way would require turning the caller's `W a` into the `K a` expected by the stored wand.

There are useful ways to avoid a blanket bridge.

- **Positive.** Prove `D ⊢ K a` directly. `known_of_plain` suffices if `D` gives the plain WP at every generated candidate. The queue registration rule packages a recursive alternative.
- **Negative.** Keep the input abstract. If `D ⊢ K a`, then `(K a -∗ R) ⊢ (D -∗ R)`. A task certificate or a suitable lower-level WP can be `D`.
- **Mixed.** Prove the output directly given a provisional input. `Claims.mixed_intro` says that `F ∗ G a ⊢ V G b` at every global `G` suffices for `F ⊢ K a -∗ K b`. To consume the result, `D ⊢ K a` gives `D -∗ W b` from the stored wand.

### How replacement generalizes

A polarity `s` selects sets `s.pos` and `s.neg` of claim keys. They may overlap. Under a persistent context `□ Q`, define

```text
s.Rel Q G G' :=
  (∀ c ∈ s.pos, □ Q ∗ G  c ⊢ G' c) ∧
  (∀ c ∈ s.neg, □ Q ∗ G' c ⊢ G  c)

Moves s P :=
  ∀ Q G G', s.Rel Q G G' → (□ Q ∗ P G ⊢ P G')
```

Conjunction-like operations preserve the signs. The left of a wand flips them. A fixed invariant handle ignores the child’s meaning, so it moves under any polarity. `Claims.withdraw` requires bridges for negative inputs and `Claims.deposit` for positive inputs. These are sufficient structural rules. A particular predicate can have a more precise proof.

**Nested example.** A decorator `m` takes a function `f` and returns a function `g` whose call returns 42. Its contract is `□ ∀ f, K(input f) -∗ K(decorated m f)`. We can retain the known input, convert the output to an ordinary WP, and get `K(returned g)` in its postcondition. Running that claim yields the WP for `g ()` returning 42. One replacement treats the outer claim as a unit. It does not silently replace every call in its postcondition.

[One-claim rules](https://github.com/mit-pdos/lantana/blob/8a4f3bcae1153f15b81cc988c0bd6801045addf6/no-step-index/NoStepIndex/ProgramLogic/Knowledge/Positions.lean) · [General replacement](https://github.com/mit-pdos/lantana/blob/8a4f3bcae1153f15b81cc988c0bd6801045addf6/no-step-index/NoStepIndex/ProgramLogic/Knowledge/Replacement.lean) · [Rules for codes](https://github.com/mit-pdos/lantana/blob/8a4f3bcae1153f15b81cc988c0bd6801045addf6/no-step-index/NoStepIndex/ProgramLogic/Formula/Replacement.lean) · [Decorator](https://github.com/mit-pdos/lantana/blob/8a4f3bcae1153f15b81cc988c0bd6801045addf6/no-step-index/NoStepIndex/Examples/ProgramLogic/Formula/Decorator.lean#L72-L101)

### A concrete counterexample to the general bridge

The abstract two-claim calculation did not settle whether actual program validity admitted a stronger theorem. The prototype now has a HeapLang counterexample.

Fix a location `x` and two claim keys.

- `a` describes the value `()` with postcondition `x ↦ 0`, at the mask left after opening the following invariant.
- `b` describes `!x` at the full mask, with postcondition `True`.

Let `H` be the handle of an invariant whose formula is `call a`. Compare the **same handle** at two candidate decoders.

| At `K` | At the generated candidate `⊤` |
|---|---|
| Opening yields `K a`. The WP of the value yields `x ↦ 0` through an update. We can load, turn the cell back into `K a`, and close. Thus `H ⊢ W b`. | The invariant body reads `True`. We can allocate `H` on an empty heap. There is no cell at `x`. |

Suppose `W b ⊢ K b`. Then `H ⊢ K b` by composition. Elimination for known claims gives `H ⊢ V ⊤ b`. In the right-hand world we can therefore obtain the validity of the load on an empty heap. The first operational layer demands that `!x` be reducible. It is stuck. Contradiction.

We never transferred an open invariant from one decoder to another. We composed entailments about the handle and used the defining property of a known claim at `⊤`.

**Exact scope.** The general converse fails. A second witness uses a function applied to a value with a native points-to postcondition. These witnesses leave open the narrower question for every value application with postcondition `True`, the shape of the queue’s task claims. The registration theorem is a sufficient method in that case.

[Load counterexample](https://github.com/mit-pdos/lantana/blob/8a4f3bcae1153f15b81cc988c0bd6801045addf6/no-step-index/NoStepIndex/Examples/ProgramLogic/Formula/PlainNotKnown.lean#L95-L205) · [Application counterexample and its scope](https://github.com/mit-pdos/lantana/blob/8a4f3bcae1153f15b81cc988c0bd6801045addf6/no-step-index/NoStepIndex/Examples/ProgramLogic/Formula/PlainNotKnownCall.lean#L1-L34)


## 10. Why keep ranks if knowledge already handles the callback?

Here is a practical reason. You have already proved a library correct, using its private invariant and its own decoder. Another library wants to store that result as a claim. Do you have to reopen the first proof and generalize it over every candidate?

**At a higher rank, the prototype can import the closed result.** Let `L` and `L′` be levels of the same signature in the same tower. `L.Above L′` means that

1. the rank `r′` of `L′` is strictly above the rank `r` of `L`,
2. the fixed decoder of `L′` on ranks below `succ r` agrees with the final decoder of `L`, and
3. the masks at `L′` include the corresponding masks at `L`.

The result is `Level.Above.import_plain`.

$$
W_L(c) \;\vdash\; K_{L'}(\mathsf{promote}_{L,r'}(c)).
$$

`promote` keeps the expression and mask code. It interprets the postcondition at the lower `K` and stores that meaning as a native predicate upstairs. This works because it fits at `succ r ≤ r′`. Every candidate upstairs preserves the completed interpretation downstairs, including the lower library’s private invariants. That is exactly what failed for the same-rank load in §9.

The [private reader example](https://github.com/mit-pdos/lantana/blob/8a4f3bcae1153f15b81cc988c0bd6801045addf6/no-step-index/NoStepIndex/Examples/ProgramLogic/Formula/ImportReader.lean) compares both techniques on a function that reads a cell containing 42. A decoder-parametric library theorem can be applied afresh at every candidate at the same rank. Alternatively, apply the theorem once at the final lower decoder and import its WP upstairs. The second route is particularly useful at a library boundary.

[Definition of Above and import theorems](https://github.com/mit-pdos/lantana/blob/8a4f3bcae1153f15b81cc988c0bd6801045addf6/no-step-index/NoStepIndex/ProgramLogic/Formula/Import.lean#L76-L145)

## 11. A practical guide to choosing an approach

| What the proof needs | Start with |
|---|---|
| A normal Iris-style assertion or a proof about ordinary code | Native `IProp` and WP |
| Storage of a predicate already known to fit | Native storage, or `Encoded.native` as part of a formula |
| A finite list or tree of contracts | Structural recursion returning `Encoded`, as in [CellList](https://github.com/mit-pdos/lantana/blob/8a4f3bcae1153f15b81cc988c0bd6801045addf6/no-step-index/NoStepIndex/Examples/ProgramLogic/Formula/CellList.lean) |
| An actual cyclic graph of heap nodes | Stable node names. Use handles for references, and a separate equation proof when the decoder reads another node’s meaning. A finite inductive code alone cannot contain itself. |
| A callback reusing its own invariant | A call claim and a uniform proof, such as `known_fix_pure_step` |
| Reuse of an already verified lower library | `Level.Above.import_plain`, subject to decoder and mask agreement |
| A new connective which inspects child syntax or has special semantics | A fragment, its algebra, a support proof and smart constructors. Add replacement laws for the directions actually used. |

### What the result establishes

This is a framework for **selective same-rank reasoning**. An invariant can contain a known specification for code that opens that very invariant. A library can often hide how the claim was established. A client can open the invariant, recover the native assertion, and call the function by a WP rule.

The strongest reusable lesson is to ask separately whether a body has a code, whether a provider can establish it, and what a consumer can derive from it. The answer can differ in each direction even when the body is easy to write.

The formula layer here uses partial correctness. The separate [total-claim theory](https://github.com/mit-pdos/lantana/blob/8a4f3bcae1153f15b81cc988c0bd6801045addf6/no-step-index/NoStepIndex/ProgramLogic/Knowledge/ClaimsTotal.lean) places a well-founded restriction on which stored claims can be executed recursively. The callback and queue results described here establish safety. A liveness proof for the Lantana port would require its own progress argument.

### Suggested source-reading order

1. Read [FormulaClient](https://github.com/mit-pdos/lantana/blob/8a4f3bcae1153f15b81cc988c0bd6801045addf6/no-step-index/NoStepIndex/Examples/ProgramLogic/Formula/Client.lean) first. Locate `taskCell`, `exchange_known` and `run_cell`. The distinction between `G` and `K` is visible in the two calls to `inv_acc`.
2. Follow the constructors into [Code](https://github.com/mit-pdos/lantana/blob/8a4f3bcae1153f15b81cc988c0bd6801045addf6/no-step-index/NoStepIndex/ProgramLogic/Formula/Code.lean) and [Invariants](https://github.com/mit-pdos/lantana/blob/8a4f3bcae1153f15b81cc988c0bd6801045addf6/no-step-index/NoStepIndex/ProgramLogic/Formula/Invariants.lean). Notice exactly where `read` rewrites a body.
3. Read [Knowledge](https://github.com/mit-pdos/lantana/blob/8a4f3bcae1153f15b81cc988c0bd6801045addf6/no-step-index/NoStepIndex/Model/Knowledge/Knowledge.lean), then [Claims](https://github.com/mit-pdos/lantana/blob/8a4f3bcae1153f15b81cc988c0bd6801045addf6/no-step-index/NoStepIndex/ProgramLogic/Knowledge/Claims.lean). Locate the induction on generated candidates and the separate operational closing argument.
4. Follow [Fits](https://github.com/mit-pdos/lantana/blob/8a4f3bcae1153f15b81cc988c0bd6801045addf6/no-step-index/NoStepIndex/Model/Tower/Fits.lean), [Support](https://github.com/mit-pdos/lantana/blob/8a4f3bcae1153f15b81cc988c0bd6801045addf6/no-step-index/NoStepIndex/Model/Combined/Support.lean) and [Formula](https://github.com/mit-pdos/lantana/blob/8a4f3bcae1153f15b81cc988c0bd6801045addf6/no-step-index/NoStepIndex/ProgramLogic/Formula/Formula.lean) to see why the floor disappears.
5. Finish with [PlainNotKnown](https://github.com/mit-pdos/lantana/blob/8a4f3bcae1153f15b81cc988c0bd6801045addf6/no-step-index/NoStepIndex/Examples/ProgramLogic/Formula/PlainNotKnown.lean) and [Import](https://github.com/mit-pdos/lantana/blob/8a4f3bcae1153f15b81cc988c0bd6801045addf6/no-step-index/NoStepIndex/ProgramLogic/Formula/Import.lean). They show exactly what the same rank can lose and a higher rank can recover.

The repository also has a [theory overview](https://github.com/mit-pdos/lantana/blob/8a4f3bcae1153f15b81cc988c0bd6801045addf6/docs/two-foundations.md) and a [file-by-file review guide](https://github.com/mit-pdos/lantana/blob/8a4f3bcae1153f15b81cc988c0bd6801045addf6/docs/no-step-index-review-guide.md). All Lantana source links in this guide refer to the pinned revision above.


### Verification of this guide

I built the pinned `no-step-index` package with Lean 4.34.1. The build completed all 483 jobs. The repository’s [check script](https://github.com/mit-pdos/lantana/blob/8a4f3bcae1153f15b81cc988c0bd6801045addf6/no-step-index/scripts/check-all.sh) passed. It found no axioms declared by the package and checked dependencies for 97 closed theorems and 54 main theorems. Their dependencies were confined to `propext`, `Classical.choice` and `Quot.sound`. These checks apply to the source development. The equations and abbreviated snippets above explain the declarations.

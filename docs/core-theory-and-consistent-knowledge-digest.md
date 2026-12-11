# The core theory of the redesigned prototype and consistent knowledge: a digest

This digest explains how the prototype of the logic without step-indexing was redesigned on the
branch `agent/no-step-index-theory`. The redesign rests on two techniques and one theorem, and
everything else is a library derived from them. A new piece of theory, *consistent knowledge*,
gives a meaning to the one kind of self-reference that the earlier prototype could not express:
code stored in an invariant that the code itself opens.

The reader is assumed to know Iris and the stratified model
(`docs/stratified-model-and-anchored-fixed-points-digest.md`).

**What is described.** The package `no-step-index/` of that branch at commit `62c2af9`. Names in
`code font` are definitions and theorems there, and paths are relative to
`no-step-index/NoStepIndex/`. They are not names of this branch, whose `no-step-index/` is an
earlier state of the package. To read a source from here:

    git show agent/no-step-index-theory:no-step-index/NoStepIndex/Core/Fixpoint/Simulation.lean

The full account is that branch's `no-step-index/README.md` and `docs/consistent-knowledge.md`
("note 4"). The sources contain no `sorry` and no `axiom` (checked by search); the package was
not built for this digest.

**Relation to the port.** The port on this branch already has the floor, interfaces with
linking by simulation, and the coinduction rule, under its own names
(`docs/port-without-step-indexing.md`). It has no consistent knowledge and no claims.

## 1. The problem

A specification that mentions itself is an equation `X = V(X)`. The example to keep in mind: an
invariant protects a cell that holds a function, and the function reads the cell and calls what
it finds (Landin's knot). The body of the invariant must say that the stored function is safe to
call, and calling it opens the invariant. So the body mentions a weakest precondition that
mentions the body.

How the equation can be solved depends on how `V` uses `X`.

| `V` uses `X` | Solution | Exact |
|---|---|---|
| only at lower ranks | recursion on the rank | yes |
| monotonically | Knaster–Tarski | yes |
| antitonically | an anchored fixed point above chosen tests | yes |
| both ways at once | none in general; keep only `X ≤ V(X)` | no |

A weakest precondition uses the meaning of an invariant both ways: opening the invariant gives
its body, and closing it asks for the body back. So the example is in the last row. A
step-indexed logic writes the equation with a later, solves it by contractiveness, and pays a
step at every use. Without a later there is no solution in general: a proposition equivalent to
the persistent statement that it implies falsity does not exist (`no_negative_fixpoint`). The
last row is what consistent knowledge is for (§6).

## 2. Two techniques, and how the package is divided

A logic with invariants and stored code has to answer two questions without a step index. The
core is the two answers. Neither is derived from the other.

1. *Where does a proposition live that is stored in the state?* Stratification (§3).
2. *What does a specification mean that refers to itself, or to code verified elsewhere?* One
   judgment taken relative to assumptions (§4), and one theorem that discharges assumptions
   (§5).

| Part | Holds | May import |
|---|---|---|
| `Core/` | the two techniques: the logic, fixed points, invariants, the judgment, the tower | Iris-Lean |
| `Lang/` | the heap and HeapLang, an instance of the core's language interface | `Core/` |
| `Lib/` | six libraries, one per derived technique (§8) | `Core/`, and `Lang/` for two of them |
| `Examples/` | closed programs for each mechanism | everything |

A script checks these imports (`scripts/check-layers.py`).

**The second technique is not a theory of impredicativity.** It is a definition of the weakest
precondition and one theorem about fixed points of that kind. It says nothing about propositions
other than judgments about running code. "Core" on that branch means what every library is
built from, not what gives impredicativity.

It is in the core because the later of Iris does two jobs, and the redesign has one technique
for each.

- *Storage.* The later makes it sound to store a proposition in the state. Stratification
  replaces it, and it is predicative: what is stored at a rank speaks of the world below it.
- *Löb induction.* The later is also the proof principle for code that refers to itself. The
  judgment relative to assumptions replaces it.

The two meet at one point. A specification of *code* that reaches back to its own rank (a
stored task that calls an operation whose implementation opens the invariant that stores it)
is not given a meaning by making storage impredicative. It is stated relative to an assumption,
an operation of an interface or a knowledge, in place of what it would refer to. For a fixed
assumption nothing is circular, and the assumption is discharged afterwards by coinduction on
the steps of the program (§5). The step of the program has the part of the later.

So the prototype avoids impredicativity for code; it does not recover it in general. A
self-reference with no step of a program, such as a stored view shift, has no closing (§9).
What the package has of impredicativity proper is elsewhere:

- quantification over all propositions inside a proposition, since the logic is a complete
  lattice (`Core/Fixpoint/BIFix.lean` defines least and greatest fixed points with it);
- at one rank, labels interpreted together by a monotone operator that may quantify over all
  the labels of that rank, its own included (`Lib/Labels/Block.lean`).

The general statement about self-reference is consistent knowledge (§6): order theory for any
validity on any lattice. The branch keeps it as a library because it is derived from
Knaster–Tarski, and it is used only through the closing theorem. One could present the two the
other way round: hypotheses and interfaces are the monotone case of a knowledge (the first
rows of the second table of §8), and the judgment of §4 is then an instance of the general
scheme.

## 3. Core technique 1: stratification

Fix a well-founded linear order of ranks `I`, a base algebra `B` and a constructor `U` of
application labels. By recursion on the rank `r`:

    H r       = B × ((s : I) → s < r → Name → Cell (LabelAt s))     the world below r
    Carrier r = H r → Prop                                          predicates on it
    LabelAt r = Carrier r ⊕ U (Carrier r)                           the labels of rank r
    World     = B × ((r : I) → Name → Cell (LabelAt r))
    iProp     = Pred World

An invariant name of rank `r` carries a label: a predicate on the world below `r`, or an
application label, which a *decoder* reads as a proposition. So the meaning of what is stored is
defined by recursion on the rank. It is exact, and no equation is solved.

- **`Fits r P`**: `P` looks only at the world below `r`. This is what lets `P` be the body of an
  invariant of rank `r`, and opening the invariant returns `P` itself, with no later
  (`invP_alloc`, `invP_acc`).
- **`floor s P`**: the largest proposition below `P` that fits at `s`; in the model, `P`
  evaluated on the world truncated below `s`. An invariant of rank `s` stores `floor s Q` for
  any `Q`. Where Iris stores `▷ Q` and pays a step to use it, the floor is eliminated for free
  (`floor_elim : floor s P ⊢ P`) and the price is paid at the introduction: the proof may use
  only hypotheses that fit at `s` (`floor_intro : Fits s Γ → (Γ ⊢ P) → Γ ⊢ floor s P`).
- **`cut b`**: the invariant names of rank below `b`. A judgment that opens only those fits at
  `b`. So a specification has two coordinates, a level and an interface:
  `pwpAt b J X E e Φ`.
- **The limit.** The handle of an invariant of rank `r` does not fit at `r`: its floor there is
  `False` (`floor_invP`). So what is stored at rank `r` cannot mention the invariant that stores
  it. Stratification gives no meaning to a definition that refers to itself at its own rank.

## 4. Core technique 2: one judgment relative to assumptions

There is one weakest precondition, over any language, any registry of invariants and any
decoder.

    gwp S d J r g E e Φ      := gpaco (wpStep S d J) (wpClo S d) r g (E, e, Φ)
    wpStep S d J W (E, e, Φ)  = fupd S d E E (wpPre S d W (E, e, Φ) ∨ J W (E, e, Φ))
    wpClo S d W               = bindClo W ∨ weakenClo S d W ∨ fupdClo S d W
    pwp S d J X              := gwp S d J ⊥ X

It is the greatest fixed point of "a step of the program, or an operation of the interface `J`",
taken relative to two kinds of assumptions.

- **Hypotheses.** `r` is a family of configurations assumed now, and `g` one assumed once a step
  has been taken. The rule of coinduction, `gwp_cofix`, adds the family being proved to `g`.
  This is Löb induction with the later moved out of the propositions and into the judgment:
  "after a step" is the guard.
- **An interface `J`.** The operations that the program calls and does not implement, those of
  the components it is linked with later. `J W a` reads: the configuration `a` is at an
  operation, its precondition holds, and the program continues in the family `W`. The empty
  interface gives the closed judgment, the only one adequacy speaks of.

The two are one mechanism: a hypothesis usable at once is a constant interface
(`gwp_iff_pwp_const`).

`gpaco F clo r g` is generalized parameterized coinduction: a proof of membership in the
greatest fixed point of `F` that may use `r` now and `g` after a step, up to the closure `clo`.
Bind, consequence and the masked update are in the closure, so their rules hold at any
hypotheses and against any interface, with no law asked of the interface. The world `(S, d)`, a
domain of names and a decoder, is a parameter of the judgment; the tower is one model of it.

## 5. The closing theorem

One theorem discharges assumptions. On complete lattices, for a left adjoint `ρ` that maps the
closure `clo₁` into `clo₂` (`Lattice.gpaco_bot_sim`, in its simplest form):

    P := gpaco F₁ clo₁ ⊥ ⊥
    (∀ g' ≥ ρ P,  ρ (F₁ P) ≤ gpaco F₂ clo₂ ⊥ g')   →   ρ P ≤ gpaco F₂ clo₂ ⊥ ⊥

In words: if one step of the source judgment, taken from the source judgment itself, is a target
judgment that may assume the whole source judgment after a step, then the source judgment is a
target judgment.

The proof has two lines. The source judgment is the closure of one step from itself, whatever
the closure is (`gpaco_bot_le_rclo_step`). The target accumulates `ρ P` as a guarded hypothesis
(`gpaco_cofix`). The closure of the source need not be compatible with its step.

The theorem has two readings.

- **`ρ` changes the world**: frame the handles of a library, enlarge the domain of names. This
  is linking (`pwp_bot_sim`, `pwp_link`). The hypothesis says that every operation of `J`,
  called from client code, is implemented by code over the larger world that may continue as
  the client.
- **`ρ` is the identity**, and the source step is the plain step with extra licensed moves
  (`Lattice.gpaco_bot_le_gpaco_bot_of_apply_le`). This removes the licence of a knowledge
  (§7).

So the interface of a library and the licence of a knowledge are removed by the same theorem.
A second simulation theorem, from any hypotheses (`gpaco_sim`), gives the monotonicity of the
judgment in the world, the interface, the hypotheses and the mask at once (`gwp_mono_world`).

## 6. Consistent knowledge

This is order theory (`Lib/Knowledge/Knowledge.lean`). Take a complete lattice of *knowledges*
and any map `V`, with no law. Read `x ≤ y` as "`y` knows at least what `x` knows" and `V y` as
"what is valid when the knowledge is `y`".

**Consistency is not enough.** A knowledge `x` is *consistent* when `x ≤ V x`. Soundness needs
only this inclusion. But consistent knowledges do not combine. On the subsets of `{a, b}` let
`V y` contain `a` when `b ∉ y` and `b` when `a ∉ y`. Then `{a}` and `{b}` are consistent, and no
knowledge that contains both is (`Lattice.exists_consistent_no_upper_bound`). A consistent
knowledge is justified as a whole: adding to it may invalidate what was there. Two libraries
could not be verified separately.

**Robust knowledge.** Fix a class of *admissible* knowledges. A knowledge `x` is *robust* when
`x ≤ V y` for every admissible `y ≥ x`: it is justified whatever else turns out to be known.
Robust knowledges are closed under joins for any `V` (`Lattice.Robust.sSup`).

**Why it works.** The *robust form* of `V` is

    V̂ x = ⋀ { V y | y admissible, y ≥ x }

and `x` is robust exactly when `x ≤ V̂ x`. In `V̂` the knowledge `x` occurs only as a lower
bound: a larger `x` leaves fewer `y` to take the meet over. So `V̂` is monotone whatever `V` is,
and Knaster–Tarski applies to it. The unknown is not solved for; every occurrence of it in `V`
is replaced by a parameter `y`, and the unknown returns only as the bound `x ≤ y`.

**What is known.** `K` is the greatest fixed point of `V̂` (`Lattice.known`), the greatest robust
knowledge. A *global* knowledge is an admissible knowledge above `K`, and

    K = ⋀ { V y | y global }                                    (Lattice.known_eq_sInf)

So a claim is known exactly when it is valid at every global knowledge. A proof of a claim is
parametric in the global knowledge and treats the stored claims abstractly.

**The admissible class** is the least class closed under `V` and under meets
(`Lattice.Generated`). With it:

- every admissible knowledge is global, and `K` is the least of them;
- `K` is consistent, with no side condition (`Lattice.known_generated_consistent`);
- a property that `V` and meets preserve holds of every global knowledge
  (`Lattice.Generated.mem`). This is how a model obtains what it wants of a knowledge, such as
  fitting at a rank (§7).

**What `K` is, by regime.** `K` is not a solution of `X = V(X)` in general
(`Lattice.exists_gfp_env_ne`).

- Monotone `V`: `K` is the greatest fixed point, so nothing is lost
  (`Lattice.known_generated_eq_gfp`).
- Antitone `V`: `K` is `V ⊤`, what is valid at every knowledge, which is of no use
  (`Lattice.known_of_antitone`). The anchored fixed points of note 3 are the tool there.
- Mixed `V`: `K` contains the greatest fixed point of the approximation that replaces only the
  negative occurrences, strictly in general.

**Strata.** If the validity of a lower component does not mention a higher one, the lower
knowledge is closed first and the higher is taken at it (`Lattice.knownStrat`). A rank mentions
the ranks below it exactly, and itself robustly. So the stratification of the tower is not
replaced: it confines the quantifier over global knowledges to one rank.

**Closing.** A knowledge is used through a judgment that has, besides the plain steps, the moves
that the knowledge licenses.

- For a greatest fixed point (partial correctness), the closing theorem of §5 at the identity
  removes the licence, provided a licensed move takes the step of its validity (the *licence
  law*; `Lattice.Consistent.sound`). The step in the definition of validity is the *guard*.
- For a least fixed point (total correctness) there is no such closing, and there must not be:
  Landin's knot is consistent and diverges. Validity is then taken under the hypothesis that
  the claims below, in a well-founded order, hold; induction closes (`Lattice.measured`,
  `Lattice.le_of_le_measured`).

The guard is the coinductive closing, and a measure is the inductive one.

**Related work.** With every knowledge admissible, `K` is the global knowledge of relation
transition systems (Hur, Dreyer, Neis, Vafeiadis, POPL 2012). With the generated class it is
the derivability of Nola (Matsushita, Tsukada, PLDI 2025). The note shows that they are one
construction.

## 7. Claims: the theory applied to stored code

`Lib/Knowledge/Claims.lean`. A family of *claims* is indexed by a type `C`: the claim `c` names
an expression, a mask and a postcondition. A knowledge is a family `G : C → PROP`, and `G c` is
what a holder of `c` holds. The decoder is a function of the knowledge: the body of an
invariant holds `G c` where it would hold the weakest precondition of `c`. For a fixed `G`
nothing is circular.

    valid S J G c := fupd S (dec G) (mask c) (mask c)
                       (wpPre S (dec G) (pwp S (dec G) (run G ∪ J) ⊥) (mask c, expr c, post G c))

    known S J c  ⊣⊢  ∀ G, ⌜Global S J G⌝ → valid S J G c
    known S J c  ⊢   pwp S (dec (known S J)) J ⊥ (mask c) (expr c) (post (known S J) c)

(`Claims.valid`, `known_iff`, `Claims.known_pwp`.)

- **The licence `run G`** is an operation of an interface (`Claims.runSpec`): from `G c`, the
  expression of `c` returns values that satisfy its postcondition. In a proof of a claim, this
  is all that can be done with a claim found in an invariant, besides putting it back.
- **The guard** is the step of the program in `valid` (the `wpPre`). Without it every claim
  would be valid by running itself (`Claims.pwp_of_claim`).
- **Establishing a claim.** A proof against an arbitrary global knowledge `G`
  (`Claims.known_intro`). It knows of `G` that claims established earlier are in it, that its
  claims can be run, and whatever validity and meets preserve.
- **The last line is the closing.** Over a consistent knowledge, a licensed run under an
  evaluation context is replaced by the step that validity provides, and the context continues
  under the guarded hypothesis (the licence law, `Claims.Consistent.wpStep_iface`). The closing
  theorem at the identity then removes the licence (`Claims.Consistent.pwp_close`). It asks
  nothing of the ambient interface `J`. Outside the proofs of claims no licence is seen.

**Example** (`Examples/Claims/KnotFactorial.lean`). A cell holds a function with its claims at
every argument; a claim `(f, n)` says that `f #n` returns the factorial of `n`. The function

    fact = λ n, if n = #0 then #1 else n * (!#l) (n - #1)

calls whatever the cell holds. Its claim at every `n` is proved with no induction on `n`
(`fact_isFact`): after the β-step, the proof reads the cell, finds some `f'` with its claims at
`G`, runs the claim `(f', n - 1)` by the licence, and multiplies. The recursive call is not a
claim that was established before; it is a claim of the knowledge that the proof is parametric
in. The recursion is in the closing theorem, not in the proof of the claim. The program that
stores `fact` in a fresh cell and calls the cell at `#5` returns `#120` if it returns
(`main_result`).

**Termination** (`Lib/Knowledge/ClaimsTotal.lean`). The claims carry a well-founded order and a
claim runs only the claims below it. A known claim is then a total weakest precondition by
induction (`Claims.tknown_twp`). The same factorial proof, with the hypothesis that the claims
at smaller arguments run in place of the licence, gives termination (`fact_isFactT`,
`main_total`). The order excludes the knot `λ n, (!#l) n`, which runs the claim at its own
argument.

**What the tower adds** (`Lib/Knowledge/ClaimsTower.lean`). One fact. Validity over the cut at
`b` maps knowledges that fit at `b` to knowledges that fit at `b`, and so do meets; so every
global knowledge fits at `b`, and so does what is known (`Claims.AtLevel.fits_known`). At
`b = succ r` a known claim is the body of a label of rank `r`, while its weakest precondition
opens the invariants of rank `r`. Code is stored at the rank that it opens, which neither
native storage nor a floor can do (`StoredTask.knot_isTask`, `StoredTask.main_safe`).

Levels are strata. The knowledge of a level is closed with no reference to the levels above it,
and a higher level uses it exactly, as a closed specification (`Examples/Claims/TwoLevels.lean`).

Soundness of claims needs no rank at all (`StoredTaskFlat.main_safe`). In the earlier prototype
the rank of a stored judgment did two jobs: native storage, and ordering a stored judgment
below the invariants it opens. The knowledge does the second job for claims and leaves the
first as it is.

## 8. The libraries

Each library is built from the core alone.

| Library | Gives | Built from | Regime |
|---|---|---|---|
| `Lib/Labels` | recursive blocks of labels, label signatures that sum, saved propositions with exact agreement | the labels and decoders of the tower, Knaster–Tarski | monotone, exact |
| `Lib/Tokens` | a table of instances that grows at run time, with persistent tokens of rank zero; families of invariants | first-order ghost state, one invariant, a family of interfaces | monotone and dynamic; the table is linked |
| `Lib/Stored` | a judgment kept in an invariant, over a cut or as a floor | the floor, the judgment at a level | no self-reference: the rank |
| `Lib/Contracts` | anchored fixed points of relational tests, descent | lattices, `Fits` | antitone, exact |
| `Lib/Knowledge` | consistent knowledge, claims | Knaster–Tarski on the robust form, an interface as the licence, the closing theorem | mixed, one inclusion |
| `Lib/Scoped` | handles of instances known in a scope | the judgment instantiated at a second logic | none: a second model |

`Lang/` is the heap and HeapLang. It is not a technique.

Every way in which a resource refers to code, or to itself, is a knowledge with a validity, a
way to obtain a consistent knowledge, and a closing.

| Device | The knowledge | A consistent knowledge by | Closing |
|---|---|---|---|
| the hypotheses `r`, `g` of `gwp` | configurations assumed to be in the judgment | parameterized coinduction (`gwp_cofix`) | a step releases a hypothesis |
| an interface | operations implemented elsewhere | an implementation | linking (`pwp_link`) |
| tokens | a ghost table of code that grows at run time | registration | linking of the table |
| invariants | the registry, which grows at run time | allocation | adequacy, from the empty registry |
| a recursive block of labels | the interpretation of the labels of one rank | the least or greatest fixed point, exact | none needed |
| native storage, the floor | none: the rank | recursion on the rank, exact | none needed |
| contracts | a set of contracts, which are also the tests | an anchored fixed point, exact | none needed |
| claims | a family `C → PROP` | what is known, the inclusion only | the closing theorem at the identity, or a measure |

What a knowledge of claims adds to an interface is that the world, the decoder of the
invariants, depends on it too. That is why its consistency cannot be had from Knaster–Tarski
on `V` itself.

## 9. What claims give up

- Only `K ≤ V(K)` holds. A claim that is valid at `K` and not robustly is not known.
- Claims are indices of a first-order type fixed with the decoder, as labels are: one shape of
  specification per constructor.
- A proof of a claim is parametric in the knowledge, so every lemma it uses about the invariants
  that hold claims is stated at an arbitrary global knowledge.
- The licence is for running code. A stored view shift has no step to guard it, so it has no
  closing.
- For total correctness the stored code that a claim runs must decrease a measure. What it opens
  and stores is not constrained.

## 10. Where to read

| Statement | Lean | File |
|---|---|---|
| fitting; the floor | `Fits`; `floor`, `floor_intro`, `floor_elim` | `Core/Tower/Fits.lean`, `Core/Tower/Floor.lean` |
| invariants with no later; the limit | `invP_alloc`, `invP_acc`; `floor_invP` | `Core/Tower/Invariants.lean` |
| the judgment at a level | `pwpAt` | `Core/Tower/Level.lean` |
| the step and the closure | `wpStep`, `wpClo` | `Core/Program/Closure.lean` |
| the judgment, coinduction | `gwp`, `pwp`, `gwp_cofix` | `Core/Program/Judgment.lean` |
| interfaces | `Iface` | `Core/Program/Iface.lean` |
| generalized parameterized coinduction | `Lattice.gpaco`, `Lattice.gpaco_cofix` | `Core/Fixpoint/GPaco.lean` |
| the closing theorem | `Lattice.gpaco_bot_sim`, `Lattice.gpaco_bot_le_gpaco_bot_of_apply_le` | `Core/Fixpoint/Simulation.lean` |
| simulation and monotonicity in the program logic | `pwp_bot_sim`, `gwp_mono_world`, `gwp_iff_pwp_const` | `Core/Program/World.lean` |
| linking | `pwp_link` | `Core/Program/Link.lean` |
| consistent, robust, what is known | `Lattice.Consistent`, `Lattice.Robust`, `Lattice.robust`, `Lattice.Robust.sSup`, `Lattice.known`, `Lattice.known_eq_sInf` | `Lib/Knowledge/Knowledge.lean` |
| the generated class | `Lattice.Generated`, `Lattice.known_generated_consistent`, `Lattice.Generated.mem` | `Lib/Knowledge/Knowledge.lean` |
| regimes, strata | `Lattice.known_generated_eq_gfp`, `Lattice.known_of_antitone`, `Lattice.knownStrat` | `Lib/Knowledge/Knowledge.lean` |
| the two closings on a lattice | `Lattice.Consistent.sound`; `Lattice.measured`, `Lattice.le_of_le_measured` | `Lib/Knowledge/Knowledge.lean` |
| what is known, in the logic | `known_iff` | `Lib/Knowledge/BIKnowledge.lean` |
| claims, the licence, validity | `Claims`, `Claims.runSpec`, `Claims.valid`, `Claims.pwp_of_claim` | `Lib/Knowledge/Claims.lean` |
| the licence law, the closing, a known claim | `Claims.Consistent.wpStep_iface`, `Claims.Consistent.pwp_close`, `Claims.known_intro`, `Claims.known_pwp` | `Lib/Knowledge/Claims.lean` |
| total correctness | `Claims.tknown_twp` | `Lib/Knowledge/ClaimsTotal.lean` |
| claims at a level of the tower | `Claims.AtLevel.fits_known` | `Lib/Knowledge/ClaimsTower.lean` |
| a block and an anchored fixed point as knowledge | `blockGfp_eq_known`, `Lattice.Anchored.consistent` | `Lib/Knowledge/Instances.lean` |
| a task stored in the invariant it opens | `knot_isTask`, `storeSelf_isTask`, `main_safe` | `Examples/Claims/StoredTask.lean` |
| the knot that computes the factorial | `fact_isFact`, `main_result`, `fact_isFactT`, `main_total` | `Examples/Claims/KnotFactorial.lean` |
| two levels | `main2_safe` | `Examples/Claims/TwoLevels.lean` |
| no rank needed for soundness | `main_safe` | `Examples/Claims/StoredTaskFlat.lean` |

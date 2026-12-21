# The fixes made after the review tag of 2026-12-18

The code review of `no-step-index/` reads the commit tagged `reviewed-2026-12-18` (`688eff0e`).
After that tag the owner asked for three changes of design, and they are made in the tree. This
document says what was asked, what the tree is, what is given up, and what each file and
declaration of the reviewed commit has become, so that a review note written against the tag can
be read against the code. Paths are under `no-step-index/NoStepIndex/` unless they start with
`docs/` or `scripts/`.

Three commits are tagged, all local:

| Tag | Commit | State |
|---|---|---|
| `reviewed-2026-12-18` | `688eff0e` | what the review reads |
| `rank-interface-phase1` | `1742ae7e` | the first change alone (§1.1), the gate passing; the class of §1.2 and the flat world still present |
| `review-fixes-2026-12-18` | `a6069bd1` | the three changes, the gate passing; this document is committed after it |

Contents: [what was asked](#1-what-was-asked); [the answer](#2-the-answer);
[what a user writes](#3-what-a-user-writes);
[the four questions about ranks](#4-the-four-questions-about-ranks);
[the design](#5-the-design); [what stays, and why](#6-what-stays-and-why);
[what is given up](#7-what-is-given-up);
[what was studied and not taken](#8-what-was-studied-and-not-taken);
[reading a review note against the tree](#9-reading-a-review-note-against-the-tree);
[the map of files](#10-the-map-of-files); [the checks](#11-the-checks);
[decisions for the owner](#12-decisions-for-the-owner);
[appendix: every declaration that is gone](#appendix-every-declaration-that-is-gone).

## 1. What was asked

### 1.1 The interface: no set of names with ranks in what a user writes

> `(S : NSet Nm)` propagates from `wsat` to all the way up to `wp`. This is not an acceptable user
> interface. Ideally, at least in the user-visible interface (such as `fupd` and `wp`), the user
> should not need to directly reason about `(S : NSet Nm)` (the invariant names and the rank). The
> invariant names should be easy to abstract away, as Iris did. The question is whether can we
> abstract away the rank part. In principle, it should be possible because users don't care which
> ranks are allocated or not; in fact, what information should users know about the rank of each
> assertion? How do assertions presented to the user in the proof mode, and how do users track
> rank of each assertion when it's privately held, stored in an invariant (you'll need some rank
> reasoning here), and taken out. The user interacts with `wsat` through invariant handles, so my
> guess is that the handles should track the rank information.

> It's not only about `wp`, but also `fupd` and such, that's visible to the user. The user should
> not need to do the rank-accounting, unless where fundamentally required such as interacting
> with invariants.

The request began as an investigation with a report and became "Let's just implement the fixes",
with "a report on the fixes, so it's easy to read the reviews later": this document.

### 1.2 No class between the theory and the invariants

> I think this "Registry" type class with `S` and `d` parametrized is over-generalized. In
> practice there will be only one instances users will ever use. I think this generalization can
> confuse the readers, in particular when it shows up to library writers and users. In fact, I
> don't understand why `Inv` does not depend on `Tower`; `Tower` feels more closer and
> fundamental to `Pred`, it almost feels like a part of `Pred` in our theory, and `Inv` should be
> just a library on top of these theory.

> One detail: we may not even need an explicit type class. Iris-Lean doesn't have a type class
> for it's invariant machinery (if I remember correctly), and we should just follow that approach
> (just directly implement it without a type class).

### 1.3 The two foundations are a rule of the model

On a proposal to keep "the knowledge layer of the program logic names no rank" as a checked rule:

> I don't think "knowledge needs no rank" is a valuable rule we should keep in the program logic
> layer; it should be kept in the model layer, but in program logic layer two models will need
> to be mixed; rather than trying to bend things to make this rule true in the program logic
> layer, please don't stick to that and try to have a clean code structure.

## 2. The answer

The interface asked for in §1.1 is possible, with one exception that is a theorem.

- **Names.** A mask and a namespace are sets of plain names, `NSet Name`, as in Iris. The full
  mask is `NSet.univ` at every rank and in every layer. Opening an invariant asks `N ⊆ E` and
  nothing else about names.
- **Ranks.** Every statement a user writes is under a bound `β : Bound I`, a rank `.rank b` or
  the top `⊤`: `fupd β d E₁ E₂ P`, `pwp β d J ⊥ E e Φ`, `twp β d E e Φ`. A closed proof is under
  `⊤` and writes no rank. A specification that is used elsewhere is stated for a variable `β`.
  No statement outside `Model/Inv/` has a set of cells or world satisfaction, and no rule has a
  side condition on one.
- **Handles carry the rank.** The rank of the body of `invP N P` is found by instance search
  (`HasRank P r`), and the rules ask that the bound contain it, `[RankIn r β]`, also found by
  instance search: at once under `⊤`, by comparison of numerals under `.rank b`, from the
  hypothesis of the specification under a variable `β`.
- **The exception: what is stored names a rank.** A masked update or a weakest precondition kept
  in an invariant is stated under `.rank b`, because it has to fit at a rank and under `⊤` it
  fits at none (`not_fits_fupd_top`, `Model/Inv/Limits.lean`). It is used under every bound that
  contains `b`, by instance search (`imod`, `fupd_mono_bound`, `gwp_mono_bound`).
- **One cost.** A name guards its cell at every rank, so two invariants that are open at the same
  time have disjoint namespaces whatever their ranks, as in Iris. At the reviewed commit two
  namespaces at different ranks never met.

For §1.2: there is no class. `Model/Inv/` is a library of invariants over the tower and its ghost
state, as Iris-Lean's (`Iris/Instances/Lib/WSat.lean`, `FUpd.lean`, `Invariants.lean`) is over
`IProp GF`: plain definitions in `IProp I B GF`, and one class, `InvIn GF U`, which says that the
world has the ghost state of invariants (the counterpart of Iris-Lean's `WsatGS`).
`Model/InvTower/` is merged into it. The weakest preconditions, the knowledge layer of the program
logic, HeapLang's laws and every example are stated at the tower. The flat world, the second
instance of the class, is removed.

For §1.3: the rule of the layering check that keeps the two foundations apart (R6 of
`scripts/check-layers.py`) covers `Model/` only. The program logic has three directories,
`ProgramLogic/WeakestPre/`, `Knowledge/`, `Formula/`; the two directories of one file that existed
for the rule, `ProgramLogic/Ranks/` and `ProgramLogic/Combined/`, are gone, and so is
`Examples/ProgramLogic/Foundations/`.

In numbers:

| | Reviewed commit | Tree |
|---|---|---|
| Files, lines of the package | 158, 23,980 | 148, 23,691 |
| Files, lines of the core (`Prelude/`, `Model/`, `ProgramLogic/`, `Lib/`, `HeapLang/`) | 82, 13,813 | 77, 13,758 |
| Proofs in the examples that a namespace is inside a domain (`nspace_subset_below`, `nspace_subset_domain`) | 70 | 0 |
| Uses in the package of mask codes and mask maps (`MaskMap`, `MaskAt`, `masks.read`) | 107 | 0 |
| Type variables of the invariant layer besides the tower's | `PROP`, `Nm`, `K` | none |
| Classes of the invariant layer | `Registry`, `BUpdPure`, `MaskBelow`, `InvIn` | `InvIn`, `RankIn`, `BoundLe` |

108 declarations of the reviewed commit are gone and 50 are new; the appendix lists the first.
What the examples write in place of what is gone: `NSet.subset_univ N` where an invariant is
opened at the full mask (43 times), `[RankIn r β]` on a specification for every bound, and `⊤`
at nine applications of adequacy and four of soundness.

## 3. What a user writes

The example of the request, a weakest precondition stored in an invariant, opened and run
(`Examples/ProgramLogic/Basics/Nested.lean`). At the reviewed commit:

```lean
example (e : Expr) (Φ : Val → IProp Nat B GF) [∀ v, HasRank (Φ v) 1] (N : NSet Name)
    (γ : GName) :
    invP N (iprop(pwp (below 3) (dec D) ∅ ⊥ (below 3) e Φ ∨ tok γ ())) ∗ tok γ () ⊢
      pwp (below 6) (dec D) ∅ ⊥ (below 6) e Φ := by
  iintro ⟨#Hinv, Htok⟩
  iapply fupd_gwp
  imod invP_acc (nspace_subset_below (by decide)) (nspace_subset_below (by decide))
    $$ Hinv with ⟨Hbody, Hclose⟩
  icases Hbody with (Hwp | Htok')
  · imod Hclose $$ [Htok]
    · iright
      iexact Htok
    imodintro
    iapply gwp_mask_mono (below_mono (by decide : (3 : Nat) ≤ 6))
    iapply gwp_mono_below (by decide : (3 : Nat) ≤ 6) $$ Hwp
  · iexfalso
    iapply tok_exclusive
    iframe Htok Htok'
```

In the tree:

```lean
theorem nested {β : Bound Nat} [RankIn 3 β] (e : Expr) (Φ : Val → IProp Nat B GF)
    [∀ v, HasRank (Φ v) 1] (N : NSet Name) (γ : GName) :
    invP N (iprop(pwp (.rank 3) (dec D) ∅ ⊥ NSet.univ e Φ ∨ tok γ ())) ∗ tok γ () ⊢
      pwp β (dec D) ∅ ⊥ NSet.univ e Φ := by
  iintro ⟨#Hinv, Htok⟩
  iapply fupd_gwp
  imod invP_acc (NSet.subset_univ N) $$ Hinv with ⟨Hbody, Hclose⟩
  icases Hbody with (Hwp | Htok')
  · imod Hclose $$ [Htok]
    · iright
      iexact Htok
    imodintro
    iapply gwp_mono_bound $$ Hwp
  · iexfalso
    iapply tok_exclusive
    iframe Htok Htok'
```

The only rank written is the `3` of what is stored. `nested e Φ N γ` is the statement under
`.rank 6` and under `⊤` with no further proof (the two examples after it in the file).

A closed program with invariants at the ordinals (`Examples/ProgramLogic/Basics/OrdinalHeap.lean`):

```lean
theorem counter_spec [RankIn ω β] {N N' : NSet Name} (hN : PredInfinite (· ∈ N))
    (hN' : PredInfinite (· ∈ N')) :
    ⊢ (pwp β (dec D) ∅ ⊥ NSet.univ counter
        (fun v => iprop(⌜∃ n : Nat, v = hl_val(#(n : Int))⌝)) : WProp GF)

theorem counter_safe : Adequate counter default (fun v => ∃ n : Nat, v = hl_val(#(n : Int))) :=
  pwp_adequacy_nativeOnly (β := ⊤)
    (counter_spec NSet.predInfinite_univ NSet.predInfinite_univ)
```

At the reviewed commit the same specification was at the domain and the mask
`below (Rank.succ ω)`, and its proof passed `nspace ω N ⊆ below (Rank.succ ω)` five times.

## 4. The four questions about ranks

**What should a user know about the rank of an assertion?** That it has one, found by instance
search on its syntax (`HasRank P r`, `Model/Tower/HasRank.lean`), and that it matters at two
places only. The body of an invariant has a rank, and the invariant has the rank above it
(`HasRank.invAt`). And what is stored must have a rank at all: a masked update or a weakest
precondition has one only under `.rank b`, and its rank is at least `b` (`HasRank.fupd`,
`HasRank.pwp`, `HasRank.twp`). An assertion that is only held and used has no rank that a user
meets.

**How is an assertion presented in the proof mode?** As it is written. A rank is not part of the
type of an assertion and no hypothesis of the proof mode shows one. A goal is
`fupd β (dec D) E₁ E₂ P` or `pwp β (dec D) J ⊥ E e Φ`, with `β` the bound of the specification
being proved; a stored update among the hypotheses shows its own `.rank b`.

**How does a user track the rank of an assertion that is privately held, stored, and taken
out?**
- Privately held: not at all.
- Stored: `invP_alloc` finds the rank `r` of the body and asks `[RankIn r β]`. If the body has no
  rank, as with an update under `⊤` or under a variable bound, instance search fails at the
  allocation with `HasRank` of the body as the missing instance; the remedy is to state what is
  stored under `.rank b`.
- Taken out: `invP_acc` asks the same `[RankIn r β]` and `N ⊆ E`. The body comes out as it was
  stored. A stored update is run by `imod` under every bound that contains its rank
  (`elimModal_fupd_bound`); a stored weakest precondition by `iapply gwp_mono_bound $$ H`.

**Do the handles track the rank?** Yes. `invP N P` is `invAt N r x` for the rank `r` found for
`P` and the native label `x` of `P` (`Model/Inv/Invariants.lean`). The cell of the invariant is
at the rank `r`, and its label is typed at that rank; the rules of allocation and of opening ask
that the bound contain `r`.

The same for a user, with the worked example, in `docs/no-step-index-usage.md`, section "Ranks,
masks and bounds".

## 5. The design

### 5.1 The invariant layer, `Model/Inv/`

Nine files, in reading order; the module docstring of the first introduces the layer.

| File | What it is for |
|---|---|
| `Bound.lean` | The words (name, mask, namespace, cell, bound); `NSet`; `Name`, `IName I`; `Bound I`, `below`, `RankIn`, `BoundLe` |
| `Cells.lean` | The resource algebra of the cells |
| `WSat.lean` | The class `InvIn GF U`; the atoms `tagAt`, `ownE`, `ownD`, `pend` and their laws; `wsat S d` over a set of cells |
| `FUpd.lean` | `fupd β d E₁ E₂ P`, its laws, `fupd_mono_bound`, the proof-mode instances |
| `Fits.lean` | What fits under a rank: `fits_wsat`, `fits_fupd`, `HasRank.fupd` |
| `Invariants.lean` | `invAt N r x`, `invP N P`, their rules and their rank |
| `FUpdLe.lean` | A larger bound and another decoder: `DecAgree`, `FUpdLe`, `fupdLe_below_dec` |
| `Soundness.lean` | The model half of adequacy: `fupd_soundness` |
| `Limits.lean` | What fits at no rank: `not_fits_invAt`, `not_fits_fupd_top` |

A cell is a rank and a name, `IName I = I × Name`, and holds a label of its rank by typing. The
enabled token of a name is kept once, at the rank zero (`ownE E := ownIn Rank.zero (Cells.en E)`),
so it fits at every rank above zero whatever `E` is. An entry of world satisfaction is closed,
holding its body and the disabled token of the cell, or open, holding the enabled token of the
name of the cell:

```lean
abbrev wsatEntry (d : Label I B GF U → IProp I B GF) (k : IName I) : IProp I B GF :=
  iprop(∃ x : LabelAt B GF U k.1, tagAt k.1 k.2 x ∗ ((d ⟨k.1, x⟩ ∗ ownD k) ∨ ownE {k.2}))

def fupd (β : Bound I) (d : Label I B GF U → IProp I B GF) (E₁ E₂ : NSet Name)
    (P : IProp I B GF) : IProp I B GF :=
  iprop(wsat (below β) d ∗ ownE E₁ -∗ |==> (wsat (below β) d ∗ ownE E₂ ∗ P))

def invAt (N : NSet Name) (r : I) (x : LabelAt B GF U r) : IProp I B GF :=
  iprop(∃ i, ⌜i ∈ N⌝ ∗ tagAt r i x)
```

Several cells have one name, one at each rank. This is sound for the reason a namespace is sound
in Iris: world satisfaction keeps the enabled token of the name of every open cell and the token
is exclusive, so at most one cell of a name is open, and opening a cell whose name is enabled
finds it closed.

World satisfaction is over a set of cells, inside the layer, so that it splits along a disjoint
union (`wsat_union`): the cells under a bound are those under a smaller bound and the rest, which
is how `fupd_mono_bound` is proved. Outside `Model/Inv/` no statement has a set of cells or
names world satisfaction: what fits is stated from the decoder, `[DecBelow d b]` (§5.3).

### 5.2 Bounds

The definitions of `Model/Inv/Bound.lean`, their docstrings left out:

```lean
inductive Bound (I : Type u) where
  | rank (b : I)
  | top

def below : Bound I → NSet (IName I)
  | .rank b => fun k => k.1 < b
  | .top => NSet.univ

class RankIn (r : I) (β : Bound I) : Prop where
  mem : ∀ i : Name, (r, i) ∈ below β

class BoundLe (β β' : Bound I) : Prop where
  subset : below β ⊆ below β'
```

Instances: `RankIn r ⊤`; `RankIn r (.rank b)` from `RankLe (Rank.succ r) b`; `BoundLe β β`;
`BoundLe β ⊤`; `BoundLe (.rank b) (.rank b')` from `RankLe b b'`; `BoundLe (.rank b) β` from
`RankIn b β`; `BoundLe (.rank (Rank.succ r)) β` from `RankIn r β`. The rules:

```lean
theorem invP_alloc [HasRank P r] [RankIn r β] (hN : PredInfinite (· ∈ N)) :
    P ⊢ fupd β (dec D) E E (invP N P)

theorem invP_acc [HasRank P r] [RankIn r β] (hNE : N ⊆ E) :
    invP N P ⊢ fupd β (dec D) E (E \ N)
      iprop(P ∗ (P -∗ fupd β (dec D) (E \ N) E emp))

theorem fupd_mono_bound [h : BoundLe β β'] : fupd β d E₁ E₂ P ⊢ fupd β' d E₁ E₂ P

theorem fits_fupd [DecBelow d b] (hb : Rank.zero < b) (hP : Fits b P) :
    Fits b (fupd (.rank b) d E₁ E₂ P)

theorem not_fits_fupd_top (b : I) : ¬Fits b (fupd ⊤ d E₁ E₂ iprop(⌜False⌝))

theorem fupd_soundness {b : B} (hb : ✓ b) {φ : Prop}
    (h : ownBase b ⊢ fupd β d NSet.univ NSet.univ iprop(⌜φ⌝)) : φ
```

### 5.3 The program logic and HeapLang

`wpStep`, `gwp`, `pwp`, `twp` and their lemmas are at `IProp I B GF`, under a bound. Forked
threads run at the full mask `NSet.univ`, and adequacy is at the full mask.

```lean
theorem gwp_mono_bound [BoundLe β β'] : gwp β d J r g E e Φ ⊢ gwp β' d J r g E e Φ
theorem pwp_mono_bound [BoundLe β β'] (hJ : J ≤ J') (hE : E ⊆ E') :
    pwp β d J ⊥ E e Φ ⊢ pwp β' d J' g E' e Φ
theorem twp_mono_bound [BoundLe β β'] : twp β d E e Φ ⊢ twp β' d E e Φ

theorem pwp_adequacy_heap {d : Label I (HeapBase M) GF U → IProp I (HeapBase M) GF}
    (h : ⊢ pwp β d ∅ ⊥ NSet.univ e fun v => iprop(⌜φ v⌝)) : Adequate e default φ
```

Linking hides a set of names at one bound (`CallSpec.pwp_link : R ∗ pwp β d (J' ∪ J) ⊥ E e Φ ⊢
pwp β d J ⊥ (E ∪ T) e Φ`). What of the weakest preconditions fits under a rank, and their rank
inference (`HasRank.pwp`, `HasRank.twp`, under `.rank b`), is `ProgramLogic/WeakestPre/Fits.lean`.
Its lemmas are stated from the decoder, as `fits_fupd` is, and at every rank from the bound up,
since a postcondition may fit only above it:

```lean
theorem fits_pwp [DecBelow d b] (hbm : b ≤ m) (hm : Rank.zero < m)
    (hP : ProgramRank I B GF State Val m) (hJ : J.PreservesFits m) (hΦ : PostFits m (E, e, Φ)) :
    Fits m (pwp (.rank b) d J ⊥ E e Φ)
```

`Conf`, `CallSpec` and `ProgramG` stay generic in the logic: they are data that use nothing of the
tower. The knowledge layer has its claims at the tower, `Claims I B GF U Expr Val C`, valid and
known under a bound; `AtRank.lean` (the claims of a family fit at a rank) is beside them in
`ProgramLogic/Knowledge/`. A family of claims is at a rank when its decoder fits below it and its
postconditions and the program parameters fit there:

```lean
structure AtRank (A : Claims I B GF U Expr Val C) (b : I) : Prop
    extends ProgramRank I B GF State Val b where
  decBelow : ∀ G, FitsAll b G → DecBelow (A.dec G) b
  fits_post : ∀ G, FitsAll b G → ∀ c v, Fits b (A.post G c v)
```

### 5.4 The formula layer

A level of the rank `r` has the bound `Level.bound = .rank (Rank.succ r)`. A claim of a call or
of a stored update is at sets of names; there is no type of mask codes and no mask map, and
`Model/Formula/Masks.lean` is deleted. `Code.handle_acc G (hNE : N ⊆ E)`. A claim keeps its mask
when it is imported to a level above (`Level.Above.import_plain`, `import_known`). The weakest
precondition of a theory, `T.wp E e Φ`, is `pwp L.bound (L.dec G) J ⊥ E e Φ` at what is known, and
HeapLang's adequacy takes `⊢ T.wp NSet.univ e Φ` as it is.

### 5.5 The layering

| | Reviewed commit | Tree |
|---|---|---|
| Invariants | `Model/Inv/` over any registry (9 files); `Model/InvTower/` the tower's instance (4 files) | `Model/Inv/` over the tower (9 files) |
| Program logic | `WeakestPre/`, `Ranks/`, `Knowledge/`, `Combined/`, `Formula/` | `WeakestPre/`, `Knowledge/`, `Formula/` |
| R6, the two foundations | every directory of the core has a foundation; three directories of examples are listed module by module | the directories of `Model/` have a foundation; `Examples/Model/Foundations/` is listed |

`Model/Knowledge/` (the order theory of knowledge) reaches no rank, no logic and no program;
`Model/Tower/`, `Model/Ghost/`, `Model/Inv/` reach no knowledge; `Model/Combined/` and
`Model/Formula/` are where the two meet. The program logic uses both.

## 6. What stays, and why

1. **What is stored names a rank.** `not_fits_fupd_top`: a masked update over all cells fits at
   no rank, since its world satisfaction owns cells of every rank. This is the predicativity of
   the tower, the same limit as before, stated once.
2. **The bound of what is stored is above zero.** The enabled tokens are at the rank zero, so
   `HasRank (fupd (.rank b) …)` asks `RankLe (Rank.succ Rank.zero) b`, found by instance search.
   Under `.rank 0` there is no cell and nothing to open.
3. **Disjoint namespaces for invariants open together**, whatever their ranks (the cost of §2).
4. **A specification under a variable bound lists each rank whose invariants it uses**, as in
   `[RankIn 2 β] [RankIn 3 β]`. `RankIn.of_le` derives the smaller from the larger as a theorem;
   as an instance Lean rejects it (no synthesization order: the larger rank is not determined by
   the goal). Under `⊤` and under `.rank b` nothing is listed.
5. **At the ordinals**, "the bound contains `ω`" gives "it contains every finite rank" by a local
   instance (`OrdinalHeap.rankIn_ofNat`), as rank inference at a limit already asked one manual
   instance.
6. **A successor written as a numeral is not matched.** `BoundLe (.rank (Rank.succ r)) β` is
   found from `[RankIn r β]`; at `Nat`, `BoundLe (.rank 4) β` is not found from `[RankIn 3 β]`
   (instance search keys on `Rank.succ`). No example needs it; a `Nat` instance for `r + 1` is
   tested and not added (`Examples/Model/Ranks/RankInference.lean` records the limit).
7. **`(β := ⊤)` where a theorem for every bound is passed straight to adequacy or to
   soundness.** Both hold under every bound, so they do not fix the bound of what they are given.
   A closed program stated under `⊤`, and a closed program of a theory, are passed as they are.
8. **`β` and `d` are two arguments of every `fupd` and `pwp`.** The package has no notation for
   either; see §12.

## 7. What is given up

- **The flat world and what it showed.** `Examples/Model/Inv/Flat.lean`,
  `Examples/Model/Limits/FlatDecoder.lean` and
  `Examples/ProgramLogic/Foundations/CallbackFlat.lean` are deleted. They were a second model,
  with no rank, of the invariant layer, on which the callback example ran: the witness that the
  claims of the knowledge layer are realized without ranks. The diagonal argument of
  `FlatDecoder.lean` is kept, on the tower (`Examples/Model/Limits/Diagonal.lean`).
- **The check that the program logic keeps the foundations apart.** At the reviewed commit the
  import graph showed that the weakest preconditions reach neither foundation and that the
  knowledge layer of the program logic reaches no rank. Both are stated at the tower and reach
  it. What is checked is the model: `Model/Knowledge/` against the tower (§5.5).
- **Statements for any logic.** The proofs of `wsat`, `fupd`, the weakest preconditions and the
  claims used only the laws of the class; they are the same proofs, stated at `IProp I B GF`
  with the tower's binders (`I B GF U` and their instances).

## 8. What was studied and not taken

Four studies came before the first change: a prototype of the tower's interface, a prototype of
the formula layer, a census of what the examples wrote about domains, masks and ranks, and a
reading of what Iris-Lean offers.

- **Masks of names read at the bound**, with the model unchanged (a mask `E` under `β` stands for
  the cells below `β` whose name is in `E`). It works for invariants, but the rule of a fork,
  adequacy and coinduction each need a wrapper, call specifications stay at the model's masks,
  and an update that grows its mask does not move to a larger bound (refuted in Lean in both
  prototypes: it would make a second copy of a token of the larger bound). Moving the tokens to
  names in the model removes all of these.
- **Iris-Lean's `BIFUpdate` and its `|={E₁,E₂}=> P` notation.** The class cannot be instantiated:
  its law `except0` is false in a logic whose later modality is `True` (proved in the study). The
  notation alone would ask `CoPset` masks and about 300 copied lines of instances.
- **A bundle of the domain and the decoder**, or a class that carries them: the knowledge layer
  varies the decoder at a fixed bound (`Claims.valid β J G c` reads `A.dec G` for every knowledge
  `G`).
- **Enabled tokens in the base of the world.** It would also make `ownE` fit everywhere, but it
  puts the registry's state into every base.
- **A modality indexed by the bound** (the logic as a family over bounds). It hides `β` in
  statements, and every rule of the proof mode would be restated for the family.
- **The class kept as an internal seam**, with only the user-facing statements at the tower. It
  keeps the second model and the checked independence of the program logic, at the cost of two
  vocabularies (cells and names of a registry beside ranks and bounds). Not taken (§1.2).
- **A textual rule** that no file of `ProgramLogic/Knowledge/` names a rank. Not taken (§1.3).
- **Adequacy of HeapLang at the top only**, so that a theorem for every bound is passed with no
  argument. Merged for a while and withdrawn: the closed program of a theory is under the bound
  of its level, and each of the ten applications of adequacy to one would add a step of
  monotonicity. Under every bound the proof of adequacy is the same.
- **A default instance that picks `⊤` for an undetermined bound.** It would serve both cases with
  no argument, through an instance argument that no proof uses. Not taken.
- **`fupd_soundness` at the top only.** Four of its seven uses are at the bound of a level.
- **`Conf`, `CallSpec`, `ProgramG` at the tower.** It would put six binders on each and use none.

The census, at the reviewed commit: of 227 statements with a domain, 132 pass a variable `S`
unread; the examples prove `nspace r N ⊆ below b` 57 times and `nspace r N ⊆ L.domain` 16 times;
only the hidden library and two uses of the empty domain used a domain that is not "below a
rank" or "everything"; no stored update that changes the mask moves between ranks.

## 9. Reading a review note against the tree

A note written against `reviewed-2026-12-18` that mentions one of these reads as follows.

| The note mentions | In the tree |
|---|---|
| the class `Registry PROP Nm K`, "over any registry", `instRegistry` | no class: `tagAt`, `ownE`, `ownD`, `pend` are definitions of `Model/Inv/WSat.lean` at `IProp I B GF`, and the laws of the class are theorems under the names they had (`ownE_union`, `ownE_disjoint`, `ownD_exclusive`, `pend_congr`, `pend_union`, `pend_tag`, `pend_alloc`, `tagAt_agree`) |
| `PROP`, `Nm`, `K` as variables of the invariant layer or the program logic | `IProp I B GF`, `Name`, `Label I B GF U` |
| `Model/InvTower/…` | `Model/Inv/…` (§10) |
| `S : NSet Nm` in `wsat` | `wsat (S : NSet (IName I)) d`, a set of cells, used inside `Model/Inv/` only |
| `S` in `fupd`, `gwp`, `pwp`, `twp`, `FUpdLe`, `DecAgree`, `Initial`, `Claims.valid`, `Claims.known` | a bound `β : Bound I` |
| a mask or a namespace of type `NSet (IName I)` | `NSet Name` |
| the domain used as the full mask (`pwp S d ∅ ⊥ S e Φ`, `fupd S d S S P`) | `NSet.univ` |
| `nspace r N`, `nspace_subset_below`, `nspace_subset_domain`, `nspace_fresh` | gone: a namespace is `N` itself, the conditions are `[RankIn r β]` and `N ⊆ E` |
| `below b` in a statement | the bound `.rank b`; `below` is the set of cells under a bound, inside `Model/Inv/` |
| `MaskBelow` | gone: a mask has no rank |
| `localAt`, `enAt`, `disAt` | `namesAt` (for `pendAt` only); `ownIn Rank.zero (Cells.en E)`; `ownD (r, i)` |
| `inv N c`, `inv_alloc`, `inv_alloc_self`, `inv_alloc_dep`, `inv_alloc_open`, `inv_acc`, `tag_acc` | `invAt N r x` and `invAt_alloc`, `invAt_alloc_self`, `invAt_alloc_dep`, `invAt_alloc_open`, `invAt_acc`, under `[RankIn r β]` |
| `tag k c`, `admits`, `tag_admits`, the equation of ranks in the tag | `tagAt r i x` with `x : LabelAt B GF U r`: the label is typed at the rank of the cell |
| `fupd_below_mono`, `fupd_lift`, `fupd_mono_domain`, `gwp_mono_below`, `gwp_mono_domain`, `pwp_mono_below` | `fupd_mono_bound`, `gwp_mono_bound`, `pwp_mono_bound`, `twp_mono_bound`, with `[BoundLe β β']` |
| `FUpdLe.subset`, `FUpdLe.of_subset`, `FUpdLe.of_subset_decAgree`, `FUpdLe.inv_acc` | `FUpdLe.boundLe`, `fupdLe_below`, `(FUpdLe.of_decAgree h).trans fupdLe_below`, `FUpdLe.invAt_acc` |
| `BUpdPure` | the theorem `Pred.bupd_pure` |
| `fits_inv`, `not_fits_fupd_of_mem` | `fits_invAt`, `not_fits_fupd_of_rankIn` |
| `ConfBelow` | `PostFits` (only the postcondition has a rank) |
| `pwp_link` into the domain `S ∪ T` | `pwp_link` at one bound, hiding the names `T` |
| `pwp_adequacy_heap` at a domain `S` and the mask `S` | under a bound `β`, at the mask `NSet.univ` |
| `MaskMap`, `MaskAt`, mask codes, `masks.read`, `full`, `Model/Formula/Masks.lean` | gone: claims are at sets of names |
| `Claims.AtRank.mask_subset` | gone |
| `Claims.AtRank.fits_wsat : … → Fits b (wsat (below b) (A.dec G))` | `Claims.AtRank.decBelow : ∀ G, FitsAll b G → DecBelow (A.dec G) b` |
| `fits_wpPre`, `fits_wpStep`, `fits_pwp`, `fits_twp` from `hw : Fits b (wsat S d)` | from `[DecBelow d b]`, under `.rank b`, at every rank `m` with `b ≤ m` |
| `Theory.wp_eq_pwp_domain` | gone: `T.wp NSet.univ e Φ` is the `pwp` by definition |
| `import_plain_above`, `import_known_above`, `MaskMap.above`, `MaskMap.lift` | `import_plain`, `import_known`: the claim keeps its mask |
| `Level.domain` | `Level.bound` |
| `Claims PROP Nm K Expr Val C` | `Claims I B GF U Expr Val C` |
| the flat world, `FlatWorld`, `FlatProp`, `Inv.Flat.instRegistry` | deleted (§7) |

The answers that `docs/no-step-index-review.md` gives to the owner's notes describe the reviewed
commit; that file is not edited here. What they say reads as follows in the tree.

- **`Model/Inv/NSet.lean`.** `NSet` is the first section of `Model/Inv/Bound.lean`. It is still
  the package's own type on Iris-Lean's interface of sets, used at two types: sets of names
  (masks, namespaces) and sets of cells (inside the layer).
- **`Model/Inv/WSat.lean`, why `wsat` has `S`.** `wsat` keeps a set of cells, inside the layer,
  for the first reason given there: over the cells under `.rank b`, at a decoder that fits below
  `b`, world satisfaction fits at `b` (`fits_wsat`), which is what lets a weakest precondition be
  stored. The second reason does not stand: linking does not add the names of a library to a
  domain, it hides a set of names of the mask (`CallSpec.pwp_link`). No statement above
  `WSat.lean` has the parameter; it is a bound.
- **`Model/Inv/FUpdLe.lean`, whether `S` is needed.** `FUpdLe β d β' d'` compares two bounds and
  two decoders; its first field is `BoundLe β β'`.
- **`Examples/Model/Inv/Flat.lean`.** The file is deleted; the question about its instances has
  no object.

## 10. The map of files

Every file of the reviewed commit that is gone, and every file that is new. A file that is in
neither table has its path and its subject; its statements may read differently (§9).

| File of the reviewed commit | In the tree |
|---|---|
| `Model/Inv/NSet.lean` | the first section of `Model/Inv/Bound.lean` |
| `Model/Inv/Cell.lean` | merged into `Model/Inv/Cells.lean` |
| `Model/Inv/Registry.lean` (the class) | gone; the atoms and their laws are in `Model/Inv/WSat.lean` |
| `Model/InvTower/Registry.lean` (the tower's instance) | `Model/Inv/WSat.lean` (the atoms), `Fits.lean`, `Soundness.lean`, `Limits.lean` |
| `Model/InvTower/Below.lean` | `Model/Inv/Bound.lean` (`below`), `FUpd.lean` (`fupd_mono_bound`), `Fits.lean`, `Limits.lean` |
| `Model/InvTower/Invariants.lean` | `Model/Inv/Invariants.lean`, `Limits.lean` (`not_fits_invAt`) |
| `Model/InvTower/FUpdLe.lean` | `Model/Inv/FUpdLe.lean` |
| `Model/Formula/Masks.lean` | gone, with mask codes and mask maps |
| `ProgramLogic/Ranks/WeakestPre.lean` | `ProgramLogic/WeakestPre/Fits.lean`; the lemmas of a larger bound in `WeakestPre/Simulation.lean` |
| `ProgramLogic/Combined/AtRank.lean` | `ProgramLogic/Knowledge/AtRank.lean` |
| `Examples/Model/Inv/Flat.lean` | gone (§7) |
| `Examples/Model/Inv/Opening.lean` | merged into `Examples/Model/Inv/Tower.lean` |
| `Examples/Model/Limits/FlatDecoder.lean` | `Examples/Model/Limits/Diagonal.lean`: the diagonal, on the tower |
| `Examples/ProgramLogic/Formula/ExactMasks.lean` | gone: it was about mask maps |
| `Examples/ProgramLogic/Foundations/Callback.lean` (the abstract layout) | gone |
| `Examples/ProgramLogic/Foundations/CallbackFlat.lean` | gone (§7) |
| `Examples/ProgramLogic/Foundations/CallbackTower.lean` | `Examples/ProgramLogic/Knowledge/Callback.lean` |
| `Examples/ProgramLogic/Foundations/CallbackDecoder.lean` | `Examples/ProgramLogic/Knowledge/CallbackDecoder.lean` |

| New file | What it holds |
|---|---|
| `Model/Inv/Bound.lean` | the introduction of the layer; `NSet`; names, cells, bounds; `RankIn`, `BoundLe` |
| `Model/Inv/Fits.lean` | what fits under `.rank b`: the atoms, world satisfaction, masked updates, `HasRank.fupd` |
| `Model/Inv/Limits.lean` | `not_fits_invAt`, `not_fits_fupd_top`, `not_fits_fupd_of_rankIn` |

By directory, files and lines:

| Directory | Reviewed commit | Tree |
|---|---|---|
| `Model/Inv/` | 9, 1,093 | 9, 1,788 |
| `Model/InvTower/` | 4, 734 | gone |
| `Model/Formula/` | 10, 1,568 | 9, 1,479 |
| `ProgramLogic/WeakestPre/` | 10, 2,709 | 11, 2,943 |
| `ProgramLogic/Ranks/` | 1, 179 | gone |
| `ProgramLogic/Knowledge/` | 4, 668 | 5, 811 |
| `ProgramLogic/Combined/` | 1, 105 | gone |
| `ProgramLogic/Formula/` | 4, 823 | 4, 798 |
| `HeapLang/` | 7, 1,117 | 7, 1,135 |
| `Examples/Model/` | 24, 2,841 | 22, 2,739 |
| `Examples/ProgramLogic/Foundations/` | 4, 514 | gone |
| `Examples/ProgramLogic/Knowledge/` | 9, 1,587 | 11, 1,984 |
| `Examples/ProgramLogic/Formula/` | 18, 2,644 | 17, 2,512 |
| `Examples/ProgramLogic/` others (`Basics/`, `Modules/`, `QueueLibrary/`) | 21, 2,581 | 21, 2,698 |

`Model/Order/`, `Model/Logic/`, `Model/Tower/`, `Model/Ghost/`, `Model/Knowledge/`,
`Model/Combined/`, `Prelude/` and `Lib/Heap/` have the lines they had, but for docstrings.

## 11. The checks

The gate of the package, `scripts/check-all.sh` from `no-step-index/`, at `a6069bd1` on a build
from nothing, ends with "all checks passed":

| Step | Result |
|---|---|
| 1. build, warnings as errors | 402 jobs |
| 2. layering (`scripts/check-layers.py`) | ok |
| 3. citations | 0 not found in the comments of the package; 0 in the README and the four documents |
| 4. review guide (`scripts/check-guide.py`) | 148 files, 23,691 lines; ok |
| 5. lint | 5 findings, 5 expected |
| 6. axioms | no axiom declared, no `sorry`; 4,034 declarations checked, 31 closed theorems and 74 main theorems, which depend on `propext`, `Classical.choice` and `Quot.sound` only; the main theorems of `scripts/Axioms.lean` are those of the README |
| 7. naming | 49 findings in 2,515 declarations, all in the allow-list |
| 8. `docs/total-correctness-calls/TotalCalls.lean` | elaborates |

At the reviewed commit the same gate checked 75 main theorems: `instRegistry` and
`Inv.Flat.instRegistry` are gone from the list, `inv_alloc_open` is `invAt_alloc_open`, and
`not_fits_fupd_top` is added.

Of this document: every declaration and path that it gives as of the tree exists
(`scripts/check-citations.py` on it reports only names and paths of the reviewed commit), and the
code that it quotes from the reviewed commit is that of `688eff0e`.

The documents that describe the tree are rewritten to it: `no-step-index/README.md`,
`docs/two-foundations.md`, `docs/consistent-knowledge.md`, `docs/no-step-index-usage.md` (its
section "Ranks, masks and bounds" is what a user reads first about ranks),
`docs/no-step-index-review-guide.md`, and `docs/total-correctness-calls.md` with its proof file.

## 12. Decisions for the owner

Each of these is made one way in the tree and can be made the other way; none blocks the review.

1. **HeapLang's adequacy is under every bound.** `pwp_adequacy_heap`, `pwp_adequacy_nativeOnly`
   and `twp_total_heap` take a weakest precondition under any `β`. A closed program stated under
   `⊤`, and the closed program of a theory of the formula layer (under the bound of its level),
   are passed as they are; a theorem for every bound passed straight to adequacy writes
   `(β := ⊤)` (nine applications in the examples). The other way, at the top only, removes
   those arguments and adds a step of monotonicity (`pwp_mono_bound`) to each formula-layer
   example or module that applies adequacy (ten).
2. **The flat world is deleted**, with the three examples of §7. It was the second instance of
   the class, so it cannot stay without the class. The tag `rank-interface-phase1` has both.
3. **No notation for the masked update or the weakest preconditions.** `fupd β d E₁ E₂ P` and
   `pwp β d J ⊥ E e Φ` are written in full, as at the reviewed commit. A notation in the shape of
   Iris's `|={E₁,E₂}=> P` has to find `β` and `d` somewhere: a notation local to a section that
   fixes them is possible, a global one is not.
4. **`Conf`, `CallSpec` and `ProgramG` are generic in the logic** (`CallSpec (IProp I B GF) Expr
   Val`). They are data that use nothing of the tower. At the tower they would be written
   `CallSpec I B GF Expr Val`, with the tower's binders on each definition.
5. **Names.** `invAt N r x` (the handle of an invariant at a rank and a label), `invP N P` (of a
   proposition, as it was), `tagAt`, `Bound`, `RankIn`, `BoundLe`, `fupd_mono_bound`,
   `Level.bound`, `Claims.AtRank.decBelow`. A rename is mechanical.
6. **At the naturals, a successor written as a numeral** (§6, item 6): `BoundLe (.rank 4) β` is
   not found from `[RankIn 3 β]`. An instance for `r + 1` at `Nat` finds it; it is tested and
   not added, as no example asks for it.
7. **`docs/no-step-index-review.md` is not edited.** Three of its answers describe the reviewed
   commit and read differently in the tree (§9).

Open from before the tag, and unchanged by these fixes: the restoration of `World.ghost`
(`004df377`, in the reviewed commit), and the decisions of the cleanup before the review
(`Lib/` and `Prelude/` as directories, the notation of sets for masks, `Adequate`, `Conf`, the
internal form of replacement, the split of the README).

## Appendix: every declaration that is gone

The declarations of the reviewed commit whose name is in no file of the tree, by the file they
were in, with what each is. A declaration that kept its name is not listed, whatever its file
and its statement; §9 gives the reading of the statements. The list is made from the names as
the files write them, so a name is as short as its namespace leaves it.

### The core

| File of the reviewed commit | Declaration | In the tree |
|---|---|---|
| `Model/Inv/Registry.lean` | `Registry` | gone (§5.1) |
| `Model/Inv/WSat.lean` | `tag_open`, `tag_close`, `tag_alloc_dep`, `tag_alloc_open` | `tagAt_open`, `tagAt_close`, `tagAt_alloc_dep`, `tagAt_alloc_open` |
| `Model/Inv/FUpd.lean` | `fupd_mono_domain`, `fupd_lift`, `fupd_lift_domain` | `fupd_mono_bound` |
| `Model/Inv/Invariants.lean` | `inv` | `invAt` |
| | `inv_alloc`, `inv_alloc_self`, `inv_alloc_dep`, `inv_alloc_open`, `inv_alloc_open_dep` | `invAt_alloc`, `invAt_alloc_self`, `invAt_alloc_dep`, `invAt_alloc_open`, `invAt_alloc_open_dep` |
| | `inv_persistent` | `invAt_persistent` |
| | `inv_eq` | gone: `invAt` unfolds |
| | `tag_acc` | `tagAt_acc`, private; the rule of use is `invAt_acc` |
| `Model/Inv/FUpdLe.lean` | `FUpdLe.inv_acc` | `FUpdLe.invAt_acc` |
| | `FUpdLe.of_subset` | `fupdLe_below` |
| | `FUpdLe.of_subset_decAgree` | gone: `(FUpdLe.of_decAgree h).trans fupdLe_below` |
| `Model/Inv/Soundness.lean` | `BUpdPure`, `Pred.bupdPure` | the theorem `Pred.bupd_pure` |
| | `fupd_pure_elim` | gone: it had no use |
| `Model/InvTower/Registry.lean` | `enAt`, `enAt_union`, `disjoint_of_valid_enAt` | `ownE`, `ownE_union`, `ownE_disjoint` |
| | `disAt` | `ownD` |
| | `localAt`, `mem_localAt` | `namesAt`, `mem_namesAt` |
| | `mem_below` | `mem_below_rank` |
| | `tag_mk`, `tag_eq`, `admits_iff` | gone: a label is typed at the rank of its cell |
| `Model/InvTower/Below.lean` | `MaskBelow`, its instances `union` and `diff` | gone: a mask has no rank |
| | `fupd_below_mono` | `fupd_mono_bound` |
| | `fits_tag`, `fits_inv` | `fits_tagAt`, `fits_invAt` |
| | `fits_fupd_of_fits_wsat` | `fits_fupd_of_le` |
| | `fits_wsat_of_subset` | gone: `fits_wsat` is proved directly |
| | `rank_eq_of_tag_holds` | gone: a label is typed at the rank of its cell |
| `Model/InvTower/Invariants.lean` | `nspace`, `mem_nspace`, `nspace_disjoint_of_ne`, `nspace_fresh`, `nspace_fresh_dep`, `nspace_subset_below`, `nspace_subset_below_diff`, `nspace_subset_diff_below`, `nspace_not_subset_below` | gone: a namespace is a set of names |
| `Model/InvTower/FUpdLe.lean` | `decAgree_dec_of_subset` | gone: `decAgree_dec` |
| `Model/Formula/Syntax.lean` | `Level.domain` | `Level.bound` |
| `Model/Formula/Invariants.lean` | `Level.nspace_subset_domain` | gone: `Code.handle_acc` asks `N ⊆ E` |
| `Model/Formula/Masks.lean` | `MaskAt`, `MaskAt.full`, `MaskMap`, `MaskMap.Le`, `MaskMap.ground`, `MaskMap.above`, `MaskMap.above_read_eq`, `MaskMap.le_above`, `MaskMap.lift`, `MaskMap.le_lift` | gone: a claim is at sets of names |
| `ProgramLogic/WeakestPre/Simulation.lean` | `gwp_mono_domain` | `gwp_mono_bound` |
| `ProgramLogic/Ranks/WeakestPre.lean` | `gwp_mono_below`, `pwp_mono_below` | `gwp_mono_bound`, `pwp_mono_bound` |
| | `ConfBelow` | `PostFits` |
| `ProgramLogic/Formula/Calls.lean` | `Theory.wp_eq_pwp_domain` | gone: `T.wp E e Φ` is the `pwp` by definition |
| `ProgramLogic/Formula/Import.lean` | `Level.Above.import_plain_above`, `import_known_above` | `import_plain`, `import_known` |

A field is not a declaration of its own in this list: `Claims.AtRank.fits_wsat` is `decBelow`,
`Claims.AtRank.mask_subset` is gone, `FUpdLe.subset` is `boundLe`, and the fields of `Registry`
(`tag`, `ownE`, `ownD`, `pend`, `admits`, `name` and their laws) are the definitions and theorems
of `Model/Inv/WSat.lean`, but for `admits` and `name`, which are gone.

### The examples

| File of the reviewed commit | Declaration | In the tree |
|---|---|---|
| `Examples/Model/Inv/Flat.lean` | `FlatWorld`, `FlatProp`, `ownR`, `instRegistry` | gone with the file |
| `Examples/Model/Limits/FlatDecoder.lean` | `fromBase`, `restrictBase`, `base_image`, `alloc_of_base` | gone; `Diagonal.lean` keeps `ne_diagonal` and has `not_fits_diagonal` |
| `Examples/Model/Formula/ThirdParty.lean` | `Mask`, `full`, `masks` | gone: the world has no mask codes |
| `Examples/ProgramLogic/Formula/ExactMasks.lean` | `project`, `project_mask`, `project_above`, `project_import`, `nspace_subset_mask`, `not_mask_subset_diff` | gone with the file |
| `Examples/ProgramLogic/Formula/Ambient.lean` | `exactMasks`, `exactTheory` | `closedTheory`, with no mask map |
| `Examples/ProgramLogic/Formula/ImportReader.lean` | `masks1`, `full_above` | gone |
| `Examples/ProgramLogic/Formula/Client.lean` | `sub_full` | gone: `NSet.subset_univ` |
| `Examples/ProgramLogic/Formula/PrivateReader.lean` | `sub` | gone: `NSet.subset_univ` |
| `Examples/ProgramLogic/Formula/MixedWorld.lean` | `domain` | gone: the bound of its level, `Level.bound` |
| `Examples/ProgramLogic/Modules/Mailbox.lean` | `ns`, `ns_subset_domain` | gone: the namespace is `NSet.univ` |
| `Examples/ProgramLogic/Foundations/Callback.lean` | `Layout`, `Realizes`, `access`, `allocate`, `closed`, `exchange_closed`, `isTask_closed` | gone with the layout; on the tower, `handle_acc`, `handle_alloc`, `isTask_run`, `demo_pwp` of `Knowledge/Callback.lean` |
| `Examples/ProgramLogic/Foundations/CallbackFlat.lean` | `flatHeap`, `realizes`, `flat_adequacy` | gone with the file |
| `Examples/ProgramLogic/Foundations/CallbackTower.lean` | `outerDomain` | gone: the client is under a bound |
| `Examples/ProgramLogic/Foundations/CallbackDecoder.lean` | `floored` | `flooredTasks` |

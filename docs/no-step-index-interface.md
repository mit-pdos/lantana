# The interface of a signature: the work after `sig-interface-base`

The owner reviewed `no-step-index/` at the tag `reviewed-2026-12-18`, and
`docs/no-step-index-review-fixes.md` maps that commit to the tag `review-fixes-2026-12-18`.
After it the owner asked for a clear boundary between the model and what a user writes, with
the aim of publishing the package as "Iris without step-index", took five decisions, and asked
that all of it be implemented. It is, in 44 lanes merged into `agent/no-step-index-theory`. This
document says what was asked, what the tree is, what each file and declaration of
`sig-interface-base` has become, what the integrator decided in the owner's place (for the owner
to confirm or reverse), what is given up and what is open. It continues
`docs/no-step-index-review-fixes.md`, whose §9 and appendix a note on the reviewed commit is
read through first. Paths are under `no-step-index/NoStepIndex/` unless they start with `docs/`
or `scripts/`.

A lane (`A1`, `G3`, `S6`, …) is a merge commit of the branch (`git log --grep "Merge lane G3"`).
The lanes' reports (`reports/G3.md`, cited as "G3 §n"), the design (`design.md`), the log
(`notes.md`) and the investigation (`comparison.md`) are in `local-plan/sig-interface/` and
`local-plan/interface-boundary/` of the worktree, which git does not track.

The tree described is the tag `sig-interface-done`, unless a sentence names another commit.

| Tag | Commit | State |
|---|---|---|
| `reviewed-2026-12-18` | `688eff0e` | what the review reads |
| `review-fixes-2026-12-18` | `a6069bd1` | the fixes of the earlier report, the gate passing |
| `sig-interface-base` | `55ff7c24` | the earlier report committed; the base of this work |
| `sig-interface-stage1` | `bab287c5` | stage 1 (the ordinals, `iProp B GF`), sums of signatures, namespaces, the formula tier; the gate passing |
| `sig-interface-validation` | `851222a5` | the signature, its notation, the tactics, the ghost-state libraries, the first libraries in the final style; the gate passing |
| `sig-interface-done` | `c1082b6e` | the final state: the libraries and case studies polished, the documents at the tree, the gate passing |

Contents: [what was asked](#1-what-was-asked); [the answer](#2-the-answer);
[each parameter](#3-each-parameter); [the interface](#4-the-interface);
[the libraries and the case studies](#5-the-libraries-and-the-case-studies);
[the heap and the arrays](#6-the-heap-and-the-arrays);
[decisions the integrator took](#7-decisions-the-integrator-took);
[what is given up, and what is not here](#8-what-is-given-up-and-what-is-not-here);
[open items](#9-open-items);
[reading a note against the tree](#10-reading-a-note-against-the-tree);
[the map of files](#11-the-map-of-files); [the checks](#12-the-checks);
[decisions for the owner](#13-decisions-for-the-owner);
[appendix: the core's declarations](#appendix-the-cores-declarations-gone-or-renamed).

## 1. What was asked

### 1.1 The goal

The request that opened the investigation (`local-plan/interface-boundary/brief.md`):

> I want to eventually publish the prototype as a separate developmend, as "Iris without
> step-index". However, I think the current user-facing interfaces exposes too much low-level
> details that can be abstracted away for this purpose. For example, `Claims` in
> `ProgramLogic/Knowledge/Claims.lean` requires `(I : Type u) [Rank I] (B : Type v) [UCMRA B]
> (GF U : Type (max u v) → Type (max u v)) [∀ X, UCMRA (GF X)] (Expr Val C : Type _)`, and among
> these parameters, at least `I` can be abstracted away, by fixing it to Ordinals. Our new goal
> is to find a clear boundary between the model and the user-facing interface, such that the
> model stays general and the user-facing interface fixes parameters which users should never
> need to worry about. For example, I think the current `IProp I B GF` exposes too much details
> in this sense; Iris's `IProp G` only exposes the user-given resources `G`, which is the only
> real parameter the user needs to care about. How about our case? I think `I` can go away, `B`
> looks like Iris's `G` so it should stay, and can `GF` be removed too? Also, for the `Claims`
> example, I think `U` and `C` can be abstracted away in the program logic layer, with the
> unstratified syntax abstraciton. However, this is a subtle task and we should be careful: we
> first need to clearly define what the "program logic" layer should provide, and decide which
> parameters can be removed for that purpose.

A third example, during the investigation (`local-plan/interface-boundary/notes.md`):

> `PROP` shows up in the program logic layer, such as `CallSpec (PROP : Type _) [BI PROP]`, but
> `PROP` should be fixed to `IProp` in the program logic layer.

The investigation's result is `local-plan/interface-boundary/comparison.md`: what the program
logic provides (§2), each parameter with who chooses it (§3), five candidate boundaries (§4),
the syntax as an extension point (§5), how Iris presents its libraries (§6), the
recommendation in five stages (§7) and the decisions it asked (§8).

### 1.2 The five decisions

The owner's answer (`local-plan/sig-interface/notes.md`, 2026-12-18):

> (1) `Sig`, (2) The program logic layer, as recommended, (3) As recommended, (4) Is this the
> lock example's spec? Please decide on a more general spec. (5) Implement all. We're switching
> to polishing thie prototype so that we can eventually publish it as a separate development.
> No cost is too expensive for having clear theory and a clean codebase.

As recorded in `local-plan/sig-interface/design.md` §0:

1. The bundle of the user-facing interface is named `Sig`.
2. The rank type and `PROP` are fixed in the program-logic layer: `I := Ordinal.{0}`, `PROP` the
   propositions of the tower over `B` and `GF`; `Model/` stays general in both.
3. The standard signature has the rank `ω` by default.
4. One general specification per library, not a variant per way of storing (for the lock, over
   a code: §7.4).
5. All five stages are implemented.

### 1.3 What the owner said along the way

These statements, from `local-plan/interface-boundary/notes.md`, are standing decisions
(`design.md` §0) and shaped the result.

- **`GF` stays open.** "For `GF`, Iris let users to define their own higher-order ghost states,
  such as the invariants or saved propositions; if we lose this extensibility, that's
  over-specialization." So `GF` is a field of the signature (`ExtGF`), asked by membership.
- **The syntax is the second extension point.** "A new node in the syntax is fine, if really
  needed in the example; user-extensibility is the purpose of adapting CRIS-inspired syntax in
  the first place. I consider this similar to how users extend ghost state with their custom
  resources; users ectend syntax with custom nodes or asks." So nodes and asks are fields too
  (`extNodes`, `extAsks`), with sums of signatures in the model.
- **Every weakest precondition at one rank.** "I think it's fine to assume that all `WP` are of
  the same rank, and if a user wants to store a `WP` in some invariant, the user should use the
  knowledge theory." So a signature has one bound, and a stored program is a claim: no lower
  level, no import from below, for a user.
- **The ordinals subsume the naturals.** "Iris's step-index type and our rank type are
  different story: in Iris, Nat vs Ordinals for step-index gives different interfaces; for us, I
  expect Ordinal ranks to subsume Nat ranks, and probably what we'll ever need is Ordinal
  ranks."
- **The examples should read as Iris's.** "Please be careful when examining examples, because
  some of them are toy or specialized unit tests, which don't have to survive in the
  user-facing interface. Probably examples in HeapLang, once they are re-proved in the cleaner
  user interface, are the ones we want to keep." And: "it feels like a bunch of collections of
  specialized instances rather than examples of a coherent program logic. [...] please study
  how Iris structures and presents their examples, such as how they organize the user-defined
  ghost states, how invariants are named and defined, and when they introduce example-specific
  concepts/definitions/notations, or not." And: "Also study how Iris organizes their reusable
  library proofs and specs, and how they present top-level proofs for closed programs."

- **Nested invariants and impredicative proofs.** "Please check if our HeapLang examples
  include nontrivial nested invariants and impredicative proofs (such as `wp` in a same-rank
  invariant). I believe they already do, but if not, we should include these examples." The
  impredicative proofs were there (§5.2); a library's handle could not be written in the body of
  an invariant, so nested invariants were there only through a claim or a node of the user's.
  Lane N4 closed that (§4, "The code of a handle") and added three case studies (§5.2). The
  owner then asked whether the code of a handle is an ask, as the weakest precondition is. It is
  not: a handle is a node of the core's syntax, whose algebra reads it as ownership of the
  invariant of its child's formula at every knowledge, and a weakest precondition is an ask,
  answered by the knowledge; N4 adds no node and no ask, only the way from a handle's name to
  the code its definition spells.

Earlier decisions in force (`local-plan/interface-boundary/brief.md`): no class or abstraction
with one real instance; direct definitions, as Iris-Lean does; a clean code structure over a
checked rule; the separation of the two foundations is a rule of `Model/` only.

## 2. The answer

There are three layers, as the investigation recommended (`comparison.md` §4.3, `design.md`
§1), and the interface is a thin layer of words, notation and printing over one general program
logic: a statement of the interface is a statement of the layer below, so every rule, proof-mode
instance and tactic of that layer applies in a proof at a signature.

| Layer | Where | Open | Fixed | Its reader |
|---|---|---|---|---|
| the model | `Prelude/`, `Model/` | the rank type `I`, `B`, `GF`, label families, decoders; `PROP` in `Model/Knowledge/` | nothing | who studies or changes the theory |
| the general program logic | `IProp.lean`, `ProgramLogic/`, `Lib/`, the laws and tactics of `HeapLang/` | `B`, `GF`, the label family `U`, the decoder `d`, the bound `β`, the call specification `J`, the language | `I := Ordinal.{0}`; the propositions `iProp B GF` | who adds a rule, a language or a ghost-state library; the tests of the model |
| the interface | `HeapLang/Sig/`, `HeapLang/Lib/`, `Examples/` | a signature `S : Sig` (its extension: resources, ghost constructor, nodes, asks, rank); a knowledge `G` where a statement needs it; `r g` in a loop | `U := Form S.nodes S.asks`, `d := S.level.dec G`, `β := S.bound`, `J := S.callsAt G` | every user of HeapLang, library authors included |

The words of a signature and their unfolding are the module docstring of
`HeapLang/Sig/Basic.lean`; for a reader who knows Iris, `docs/no-step-index-usage.md` §1–§3.

### 2.1 One statement, before and after

Taking the lock. At `sig-interface-base`, `Examples/ProgramLogic/QueueLibrary/Lock.lean`, with
the file's variables:

```lean
variable {I : Type u} [Rank I] {B : Type} [UCMRA B] [HeapIn Loc (Option Val) B]
  {GF : Type u → Type u} [∀ X, UCMRA (GF X)] {U : Type u → Type u} [InvIn GF U]
  {P : IProp I B GF}

variable {β : Bound I} {E N : NSet Name} {d : Label I B GF U → IProp I B GF} {l : Loc}
  {R : IProp I B GF} [Persistent R] {J : CallSpec (IProp I B GF) Exp Val}
  {r g : Conf (IProp I B GF) Exp Val → IProp I B GF} {Φ : Val → IProp I B GF}

theorem gwp_acquire (h : Access β d N l P R) (hNE : N ⊆ E) :
    iprop(R ∗ (P -∗ Φ hl_val(#()))) ⊢ gwp β d J r g E hl(v(&acquire) #l) Φ := by
```

`Access β d N l P R` is a structure of the file that abstracts how the lock's invariant is owned
and opened. In the tree, `HeapLang/Lib/SpinLock.lean`, with the file's variables:

```lean
variable {S : Sig} [Component (GenMap TokenR) S.Base] {G : S.Know}

theorem acquire_spec (γ : GName) (lk : Val) (R : S.Code) {P : S.Know → S.iProp} [R.Means P] :
    {{ isLock γ lk R }} hl(&acquire &lk) @ G ; ⊤ {{ RET hl_val(#()); locked γ ∗ P G }} := by
```

The proof, and Iris-Lean's beside it, are `docs/no-step-index-usage.md` §1. The investigation
counted 21 binders for `gwp_acquire` by `#check` (`comparison.md` §4.2).

Iris-Lean's statement differs in `R : IProp GF` for the code and its meaning, and in `@ G ; ⊤`
(P3 item 9 gives each remaining difference of each library from Iris-Lean's, with its reason).

### 2.2 Sizes

Files and lines under `NoStepIndex/` (`git ls-tree` and `wc -l` of each tree):

| Directory | `sig-interface-base` | `sig-interface-done` |
|---|---|---|
| `Prelude/` | 1, 86 | 1, 159 |
| `Model/Order/`, `Model/Knowledge/`, `Model/Combined/` | 11, 1,556 | 11, 1,556 |
| `Model/Logic/` | 3, 646 | 3, 811 |
| `Model/Tower/` | 6, 1,068 | 6, 1,056 |
| `Model/Ghost/` | 5, 685 | 5, 1,064 |
| `Model/Inv/` | 9, 1,788 | 12, 2,257 |
| `Model/Formula/` | 9, 1,479 | 14, 2,904 |
| `IProp.lean`, `Core.lean` | 1, 112 (`Core.lean`) | 2, 207 |
| `ProgramLogic/WeakestPre/` | 11, 2,943 | 12, 3,251 |
| `ProgramLogic/Knowledge/` | 5, 811 | 5, 843 |
| `ProgramLogic/Formula/` | 4, 798 | 6, 1,542 |
| `Lib/` | 5, 651 | 5, 1,277 |
| `HeapLang/` (state, laws, tactics, adequacy) | 7, 1,135 | 8, 3,044 |
| `HeapLang/Sig/` | none | 8, 2,671 |
| `HeapLang/Lib/` | none | 19, 3,395 |
| `Examples/` | 71, 9,933 | 19, 3,146 |
| `Tests/` | none | 59, 11,491 |
| `Limits/` | none | 11, 1,230 |
| all | 148, 23,691 | 206, 41,904 |

The core as the earlier report counts it (`Prelude/`, `Model/`, `ProgramLogic/`, `Lib/`,
`HeapLang/` without `Sig/` and `Lib/`, the root files of the core) is 77 files and 13,758 lines
at `sig-interface-base` and 90 files and 19,971 lines in the tree; the interface and the
libraries add 27 files and 6,066 lines. `git diff --shortstat sig-interface-base
sig-interface-done -- no-step-index` reports 225 files changed, 25,709 insertions, 7,297
deletions, in 229 commits of which 44 are the merges of lanes.

### 2.3 What a user no longer writes

Lines that contain each word, in the HeapLang proofs a user reads: `Examples/ProgramLogic/` (49
files, 7,194 lines) at `sig-interface-base`; `Examples/` and `HeapLang/Lib/` (38 files, 6,541
lines) at `sig-interface-done`. Counted by `grep -c` on each file of each tree.

| Word | Before | After | What stands there now |
|---|---|---|---|
| `IProp ` | 148 | 0 | `S.iProp` |
| `WProp` (a carrier built per example) | 122 | 0 | a signature, `heapSig (…)` |
| `CallSpec` | 119 | 0 | none: the calls of a knowledge (`S.callsAt G`) |
| `Label ` (a decoder's type) | 37 | 0 | none: `S.level.dec G` |
| `pwp` | 67 | 0 | `WP e @ G ; E {{ Φ }}`, triples |
| `NSet.univ` | 169 | 0 | `⊤` |
| `NSet.predInfinite_univ` | 22 | 0 | `[InfiniteNames N]`, found |
| `RankIn` | 41 | 0 | the bound contains every finite rank and `ω` |
| `HasRank` | 32 | 11 | only the rank `0` of a library's own token or tracker |
| `Ordinal.{0}` | 59 | 1 | the rank of a node's algebra, `Examples/RecursiveMailbox.lean` |
| `imod … _acc` (an invariant opened by hand) | 32 | 0 | `iinv` (44 lines) |
| `iapply gwp_…`, `iapply pwp_…` | 130 | 0 | `wp_apply` and `wp_smart_apply` (206 lines), `wp_*` tactics, `Sig.wp_wand` and its kin |
| `.pred` (the meaning of a code by hand) | 16 | 0 | `[R.Means P]`, `P G` |
| `v(&…)` (a value where an expression stands) | 0 | 0 | `hl(&f &x)`, as Iris-Lean (140 lines) |

No library or case study applies a rule of the general layer by name (`wp_par` starts with
`Sig.gwp_of_wp`) or reads the meaning of a code by `.pred` (P3). The base wrote no `v(&…)`: its
programs were constants of `Examples/`, applied with `hl(v(&acquire) #l)`; the count at
`sig-interface-validation` and after is in `reports/P2b.md` §4 (item 1: 503 uses changed, 81 kept as
pins of the long form).

At the investigation the same HeapLang proofs had six forms of reusable specification and four
ways to own an invariant, and nine files defined their own propositions (`comparison.md` §6.2).
In the tree a specification is a triple, an invariant is `inv N p` over a code, and a library
or a case study defines no label family, interpretation, decoder, bound, level, theory or
family of claims (`design.md` §5; `docs/no-step-index-usage.md` §8).

## 3. Each parameter

The parameters of `comparison.md` §3, who chose them at `sig-interface-base`, and where each is
now. "General layer" is `ProgramLogic/`, `Lib/` and the laws of `HeapLang/`.

| Parameter | Chosen at `sig-interface-base` by | Now | Lane |
|---|---|---|---|
| the rank type `I`, `[Rank I]`, its universe | nobody: 2 values, the ordinals and `Nat` | fixed to `Ordinal.{0}` in the general layer (`IProp.lean`, `iProp B GF := IProp Ordinal.{0} B GF`); `Model/` keeps `{I} [Rank I]`; the numerals at the ordinals by `Model/Inv/Ordinals.lean` | A1 |
| the logic `PROP`, `[BI PROP]` | nobody: 1 value | fixed: `CallSpec B GF Expr Val`, `Conf B GF Expr Val`, `ProgramG B GF State Val`, `Claims B GF U Expr Val C`; `Model/Knowledge/` keeps `PROP` | A1 |
| the class of the heap `HeapG PROP Loc Val` | nobody: one instance | gone; the heap is a component of the base, `[HeapLangIn B]` (Iris-Lean's `HeapView`, §6) | A1, H1 |
| universes of the resources | `{u v}` on every definition | none in the general layer: `B : Type`, `GF U : Type 1 → Type 1`, signatures `Signature.{1}` | A1, E2 |
| `B`, the first-order resources | the user | open in the general layer; at a signature `S.Base`, the heap beside the field `ExtRes` | A1, G1, G2 |
| `GF`, the higher-order ghost state | in the tree, nobody; in principle the author of a library | open (the owner's decision); at a signature `S.GF`, the standard constructor (invariants, saved propositions) beside the field `ExtGF`; a library asks `[GhostIn F S.GF]` | G1, G2 |
| the language | the user, 1 value | open in the general layer (`ProgramG`); `Sig` is HeapLang's | G1 |
| `J`, the call specification | the user: `∅` and about 8 values | open in the general layer; at a signature none: the weakest precondition at `G` is against the calls at `G`, `S.callsAt G` | G3 |
| `r`, `g` of `gwp` | the proof of a loop | `S.gwpAt G r g`, `WP[r, g] e @ G ; E {{ Φ }}`; a triple quantifies them | N1, G3 |
| `U`, the label family | whoever decides what a cell stores: 18 values | open in the general layer; at a signature the formulas `Form S.nodes S.asks` | G1 |
| `D`, `d`, the decoder | the same: 17 values | at a signature the level's reading at a knowledge, `S.level.dec G` | G1 |
| `C`, the index of a family of claims | the author of a family: 10 values | an ask of the signature (`extAsks`), with its validity; the core's asks are the calls, the total calls and the stored updates | G1 |
| `β`, the bound | the statement: 6 shapes | at a signature `S.bound`, `.rank (Rank.succ S.rank)` | G1 |
| `S`, `A`, the node and ask signatures | the user: 9 pairs, each world by hand | open (the owner's decision); sums `⊕ₛ` with membership by instance search (`Model/Formula/Sum.lean`); at a signature the fields `extNodes`, `extAsks` beside the standard ones | B1, G1 |
| `L`, `T`, the level's rank | follow from the syntax; the rank from who closes | `S.level`, `S.theory`, defined from the fields; the field `rank`, at least `ω` (`[RankLe ω rank]`), `ω` by default in `heapSig` | G1 |
| a knowledge `G` | the proof of a claim | `{G : S.Know}` where a statement reads a code's meaning or runs a claim; `[S.Generated G]` where it brings what is known to `G` | G1, G3 |
| a mask, a namespace | `NSet Name`, written `NSet.univ`, a namespace a set | Iris-Lean's `Namespace`, read as a set by `↑N`; the full mask written `⊤` | P1, M1 |
| the infinitude of a namespace | a hypothesis `PredInfinite (· ∈ N)` | the class `[InfiniteNames N]`, found for `⊤` and `↑N` | P1, C2 |

A library binds `{S : Sig}`, the membership of what it uses, and `{G : S.Know}`; a closed proof
names one signature, `heapSig (…)`, once. Where a field is fixed in the interface's words, and
what the words unfold to: §4.

## 4. The interface

The interface is `HeapLang/Sig/` (8 files, 2,671 lines). Its words are
abbreviations of the general program logic, so a proof at a signature uses every rule,
proof-mode instance, rank instance and tactic of the layer below with none restated; a `def` at
fixed parameters would have needed about 78 restatements (`comparison.md` §4.4). Its tests are
`Tests/Interface/` (12 files, 3,693 lines). Each paragraph below names the file and the section
of `docs/no-step-index-usage.md` (the guide) that teaches it.

**`Sig` and `heapSig`** (`HeapLang/Sig/Basic.lean`, 428 lines; `Standard.lean`, 57; guide §3).
`structure Sig` holds what a user adds and nothing else: `ExtRes` (first-order resources beside
the heap), `ExtGF` (a ghost constructor beside the standard one), `extNodes`, `extAsks` (syntax
beside the standard nodes and asks), `rank` with `[RankLe ω rank]`, and the algebras and
validities of the added syntax. The whole is built by definitions (`Sig.BaseOf`, `nodesOf`,
`asksOf`, `GFOf`, `levelOf`, `theoryOf`) on which the instances are stated, so that they are
found both at a variable `S` and at a concrete signature (G1 §6, shape A). `heapSig` takes each
field by name with a default (`Unit`, the unit constructor, `Signature.none`, `ω`); a user names
what they add, `heapSig (ExtRes := A × B)`. A library asks membership in the whole:
`[Component A S.Base]`, `[GhostIn F S.GF]`, `[FragmentIn F S.nodes]`, `[AlgebraIn S.level alg]`,
`[ValidityIn S.theory V]` (G2).

**The words** (`HeapLang/Sig/Basic.lean`; guide §3, §13). `S.iProp`, `S.Base`, `S.GF`,
`S.level`, `S.theory`, `S.Claim`, `S.Know`, `S.Code`, `S.bound`, `S.known`, `S.fupdAt G`,
`S.fupd`, `S.callsAt G`, `S.gwpAt G r g`, `S.wpAt G`, `S.wp`, `S.twpAt G`, `S.twp`, each an
`abbrev`. The weakest precondition at a knowledge `G` is against the calls at `G`:
`S.gwpAt G r g E e Φ := S.level.gwpAt G (S.callsAt G) r g E e Φ`, `S.wpAt G` at the hypotheses
`⊥`, `S.wp := S.wpAt S.known` (design §7.1; G3 §3). `Sig.instBIAffine` is stated once, for the
cost of instance search (G2 §8).

**Codes and `code(…)`** (`Model/Formula/Notation.lean`, 551; `Model/Formula/Meaning.lean`, 306;
guide §4). A code, `S.Code`, is a formula of the signature's syntax with its meaning at each
knowledge. A proposition with a rank in the bound is a code, `↑P` (`Code.ofProp`), inserted by a
coercion. `code(P)` writes a code as the proposition it means: each connective and binder a code has
is the code's, a leaf is a code, a ranked proposition or a library's handle (N2, N4). `[p.Means P]`
says that `p` means `P G` at each `G`, and is found by instance search on the syntax of the code
(G1's `Code.Reads`, renamed by G2; `Means.ofProp`, `ite`, `dite` by N2; two levels of abbreviation
by M2). A code defined by a user is an `abbrev`, so that its meaning is found with no second
statement (design §7.4).

**Invariants** (`HeapLang/Sig/Invariants.lean`, 171; guide §5). One word, `S.inv N p`, written
`inv N P`, whose argument is read as `code(P)`; in a code it is the code of that invariant.
`Sig.inv_alloc`, `inv_alloc_self`, `inv_alloc_open` and `inv_acc` hold at every `G`, with the body
what the code means (`[p.Means P]`), the mask conditions by default (`solve_ndisj`) and no
hypothesis of infinitude; `Sig.inv_ofForm` says that the invariant of the code of a formula is the
model's `invAt` of the formula, as a node's algebra writes it (P2b). The handle of a
code, `Code.handle`, is an `@[irreducible] def` (`Model/Formula/Invariants.lean:75`; N1, N3), so
that `iinv` opens it to the code's meaning (`intoAcc_handle`, `Model/Formula/ProofMode.lean`) and
a bare proposition where a code is expected fails at once. The module docstring has Iris's rules
of invariants beside these (G2 §5). Saved propositions with fractions (`S.savedProp G γ dq P`,
C3) and the stored updates (`Sig.storedUpdate_intro`, `_elim`) are in the same file.

**The code of a handle** (`Model/Formula/Meaning.lean`, the section "A proposition with a
code"; guide §5, §8). A library's handle, `isLock γ lk R := ∃ l, ⌜lk = #l⌝ ∧ inv N (lockInv γ l R)`,
holds an invariant of the signature's own rank, so it has no rank in the bound and no native
code; before lane N4 `code(c ↦ lk ∗ isLock γ lk R)` was refused, and no client could store a
lock in a lock. `HasCode L P` says that a code means `P` at every knowledge, the class
in the direction opposite to `Code.Means`. Instance search builds the code from the handle's
definition as `code(…)` takes its syntax apart: the connectives and binders of codes, `∧` with a
persistent side, the handle of an invariant (`Code.inv`), a ranked proposition. A library
declares one instance per handle, `instance isLock_hasCode … := by unfold isLock;
infer_instance`, and an interface has it as a field (`Lock.isLock_hasCode`,
`RwLock.isRwLock_hasCode`, `TaskQueue.isQueue_hasCode`). A leaf of `code(…)` that is a handle
is `Code.ofHasCode P`, printed as the handle; `iinv` and the libraries' specifications give the
handle back under its name. No node and no ask is added: the code of a handle is built from
the nodes of the core (N4).

**Triples** (`HeapLang/Sig/Triple.lean`, 336; guide §6). `{{ P }} e @ E {{ v, RET w; Q }}` is
`∀ {G} {r g}, ⊢ ∀ Φ, P -∗ (∀ v, Q -∗ Φ w) -∗ S.gwpAt G r g E e Φ`: usable at every knowledge and
inside a loop. The form `@ G ; E` names the knowledge, for a specification that reads a code's
meaning or runs a claim of `G`. The total triple is `[{ P }] e @ E [{ v, RET w; Q }]`. A triple
is applied by `wp_apply` and proved from `wp_start` (`Sig.triple_intro`). Inside `iprop(…)` a
triple is Iris-Lean's persistent proposition at the knowledge it names,
`□ ∀ Φ, P -∗ (∀ v, Q -∗ Φ w) -∗ S.wpAt G E e Φ`, printed back as a triple (N3). The rules a
proof applies by name are under Iris-Lean's names: `Sig.wp_wand`, `wp_mono`, `wp_fupd`,
`fupd_wp`, and `twp_wand`, `twp_mono`, `twp_fupd`, `fupd_twp`, at `S.gwpAt G r g` (P2b). A rule
that is not a triple and holds inside a loop, as Iris-Lean's `wp_par`, concludes
`WP[r, g] e @ G ; E {{ Φ }}` and starts with `Sig.gwp_of_wp`.

**Claims and `known(…)`; generated knowledge** (`HeapLang/Sig/Claims.lean`, 450; guide §7). A
stored program is a claim: a triple claim `known({{ p }} e @ E {{ v, q }})` (`Sig.tripleClaim`),
a call claim `known(WP e @ E {{ v, q }})` (the triple claim at `True`, P2 and G4), their total
forms with a measure, and the stored update. `known(c)` is `S.known c`, `known[G](c)` is `G c`,
and in a code `known(c)` is the code of the claim. A claim runs at every `G` that holds it
(`Sig.known_wp_triple`), is introduced by a pure step into a program that has the triple at
every generated `G` (`known_intro_pure_step_triple`), alone, for itself or for a family together
(`known_cofix_pure_step_triple`, `known_cofix_map_pure_step_triple`, S6), and is weakened by
`known_consequence_triple`; each has its case with no precondition. The premise of each rule
is a triple, proved from `wp_start` as a specification is; the forms whose premise is a wand
are kept under `…_wand`, and the triple forms are derived from them (P3). A generated knowledge is
asked by `[S.Generated G]`, whose one instance is `Sig.generated_known` at what is known (G3;
`no_index`, S6); `Sig.known_le` brings what is known into it, and a hypothesis `known(c)` closes
a goal `known[G](c)` (`Sig.fromAssumption_known`, P2b).

**The plain weakest precondition** (`HeapLang/Sig/Notation.lean`; guide §5).
`WP[plain] e @ G ; E {{ Φ }}` is the weakest precondition of the signature's theory, against no
call (`S.theory.wpAt G`). It is the goal inside an invariant opened around an atomic expression:
a call does not run across the change of mask of an opened invariant (`gwp_atomic`), so a triple
does not apply there, and the heap's rules and tactics do (G3 §12.1, G4).

**Adequacy** (`HeapLang/Sig/Adequacy.lean`, 92; `Triple.lean`; guide §10). From every state:
`Sig.wp_adequacy` (at what is known), `Sig.twpAt_total` (at any knowledge), `Sig.twp_total`,
each with a `_pointsTo` form that starts from cells of the initial state (C2, H1); and the
adequacy of a triple, `Sig.triple_adequacy`, at `{{ emp }} e @ S.known ; ⊤ {{ v, RET v; ⌜φ v⌝ }}`
(N1; at what is known, S6), and of a total triple, `Sig.total_triple_adequacy` (P2b). The partial
forms at another knowledge were removed as false: at a knowledge whose calls are not closed,
every call runs (G3 §5).

**Notation and printing** (`HeapLang/Sig/Notation.lean`, 443; `Printing.lean`, 694; guide §11).
Iris-Lean's syntax for the update, the weakest precondition, the invariant and the triple,
given this logic's meaning by scoped macro rules, with `@ G ;` and `WP[r, g]` where this logic
has a parameter Iris has not (N1, G3). Delaborators on the model's constants print every goal
in that notation; `Tests/Interface/Printing.lean` (1,437 lines) pins each form.

**Tactics** (`HeapLang/Tactics.lean`, 1,379; `HeapLang/TacticLemmas.lean`, 519;
`ProgramLogic/WeakestPre/Cofix.lean`, 271; `Model/Inv/ProofMode.lean`, `Model/Inv/FUpd.lean`;
guide §11). They work at every bound and decoder, so at every signature. Iris-Lean's names
(T1); goals and lemmas matched by pattern, `Reshape` removed, messages and tests of refusals
(T2); `wp_apply` holds back instances until the hypotheses fix them, leaves open premises after
the main goals and closes those that are `⌜True⌝` or `emp` (T3, T4, T5), and takes the knowledge
of the rule from the goal (P2b); `wp_smart_apply` (T5); `wp_cofix` where Iris has `iloeb`;
`pure_step` for the step of a claim (G3, T3); a read at a fraction and at `□` (H1); `wp_alloc`
at a count (S8). `iinv H with pat` is Iris-Lean's form with no named close, the body asked back
in the postcondition, and `iinv H with pat Hclose` names the closing update (P3). Ownership by
name has Iris-Lean's laws and proof-mode instances of `iOwn` (`ownNamed_valid_op`,
`ownNamed_update_op`, `intoSep_ownNamed`, `combineSepAs_ownNamed`, `combineSepGives_ownNamed`;
`Model/Logic/Own.lean`), so `icombine H₁ H₂ gives %Hv` and a splitting pattern work at a ghost
resource (P3). Their tests are `Tests/HeapLang/ProofMode.lean` (905) and
`ProofModeErrors.lean` (192).

What an Iris user finds changed is the guide's §2, with its file for each row. The lane that
made each:

| Iris | Here | Lanes |
|---|---|---|
| `iProp Σ` | `S.iProp` | A1, G1 |
| `inG Σ A`, `subG` | `[Component A S.Base]`, `[GhostIn F S.GF]` | G1, G2 |
| `Σ` from a list | `heapSig (ExtRes := A × B)` | G1, G2 |
| `inv N P` | `inv N P`, the body a code | G1, N1, N2 |
| `iinv` to `▷ P` | `iinv` to what the code means | T1, N1, N3, P3 |
| `inv N (… is_lock γ lk R …)` | the same, the handle a leaf of the code by its code | N4 |
| `iCombine` at `own γ a` | `icombine` at a ghost resource by name | P3 |
| `▷`, `Timeless` | a rank, by instance search | (the model, before this work) |
| `iloeb` for a loop | `wp_cofix` | T1, T2 |
| Löb for a stored program | a claim, `known(…)` | N1, G3, P2, G4 |
| a guarded recursive predicate | a node of the syntax (`Examples/RecursiveMailbox.lean`) | B1, S6 |
| saved propositions | `S.savedProp` | C3, G2 |
| `WP`, masks, `\|={E}=>` | the same, at a knowledge `G` | N1, G3, M1 |
| Texan triples | the same, at every knowledge; in a proposition at a named one | N1, G3, N3 |
| namespaces, `↑N`, `solve_ndisj` | the same | P1, C2 |
| `wp_*` tactics | the same names | T1–T5, H1, S8 |
| adequacy | `Sig.wp_adequacy`, `Sig.triple_adequacy`, `Sig.total_triple_adequacy` | G1, N1, S6, P2b |
| later credits, logical relations | not here (§8) | — |

## 5. The libraries and the case studies

### 5.1 `HeapLang/Lib/`

Each of Iris-Lean's `Iris/HeapLang/Lib/` files beside this package's of the same name. Lines at
`sig-interface-done` here; Iris-Lean's at the revision the repository pins
(`.lake/packages/iris/Iris/Iris/HeapLang/Lib/`).

| File | Here | Iris-Lean | Lane |
|---|---|---|---|
| `Arith.lean` | 86 | 94 | S5 |
| `Array.lean` | 292 | 258 | S8 |
| `Assert.lean` | 58 | 43 | S5 |
| `ClairvoyantCoin.lean` | not ported | 110 | (prophecy, §8) |
| `Counter.lean` | 292 | 303 | S1, M2 |
| `Diverge.lean` | 48 | 45 | S5 |
| `LandinsKnot.lean` | 200 | 69 | V1, G3, G4, N3 |
| `LazyCoin.lean` | not ported | 115 | (prophecy, §8) |
| `Lock.lean` | 102 | 102 | V1 |
| `NondetBool.lean` | 66 | 49 | S5 |
| `Par.lean` | 97 | 77 | S1 |
| `Quicksort.lean` | 343 | 314 | S5 |
| `RwLock.lean` | 122 | 107 | S7 |
| `RwSpinLock.lean` | 439 | 469 | S7 |
| `Spawn.lean` | 144 | 163 | S1 |
| `SpinLock.lean` | 201 | 222 | V1, G4 |
| `TicketLock.lean` | 288 | 338 | S1 |
| `Unwrap.lean` | 41 | 52 | S5 |
| `LockedQueue.lean` | 222 | none | S2 |
| `Mailbox.lean` | 198 | none | S2, S6 |
| `TaskQueue.lean` | 156 | none | S2 |

Sixteen of Iris-Lean's eighteen files are ported; the two coins need prophecy variables, which
the package lacks at every layer (S5 §10). `LockedQueue` is a task queue over any lock,
`Mailbox` a cell of one message, a task queue too, and `TaskQueue` an interface whose tasks are
stored programs (S2). The knot is longer than Iris-Lean's because it has three forms: the
functional's specification given as claims at `G` (`landinsKnot_spec`), Iris-Lean's statement
(`wp_landinsKnot`) and a total form (`landinsKnot_total_spec`) (G4, N3). P2b's §7 gives each
remaining difference of the spin lock from Iris-Lean's with its reason, and P3 item 9 has the
table of every library beside Iris-Lean's file, with what differs and why.

A library file has the shape of the guide's §8: the docstring with Iris-Lean's counterpart and
what differs; the programs as values and the namespace as an `abbrev`; the predicates at
`variable {S : Sig}` with what the library asks, the bodies of invariants as
`abbrev … : S.Code := code(…)`, the handles as `def`; the specifications as triples at
`{G : S.Know}` over a code `R : S.Code` with `[R.Means P]`; the instance of an interface. The
pattern was set by V1 and G4 and accepted after review of each (`notes.md`, "Review of V1",
"Review of G4's two libraries"). An interface is a class at a signature: `Lock`, `RwLock`,
`TaskQueue`. Every handle has its code (`isLock`, `isRwLock`, `isQueue`, `isMailbox`,
`joinHandle`, declared; the counters' `mcounter`, `ccounterCtx`, found), so a client stores it
in an invariant (N4).

### 5.2 `Examples/`: the case studies

Nineteen files, 3,146 lines, each at the interface and each closed by a theorem
`…_adequate` (or `…_terminates`) at `heapSig` or a signature of its own; the clients of the task
queue are closed in `TaskQueue/Closed.lean`, at its two implementations.

| File | Lines | What it verifies | Lane |
|---|---|---|---|
| `ArrayClient.lean` | 146 | an array read by two threads | S8 |
| `Callback.lean` | 150 | a callback stored in the heap and called later | S3, S4b |
| `CounterClient.lean` | 78 | a client of the monotone counter | S1 |
| `EvenOdd.lean` | 257 | even and odd through two cells (a family of claims; total) | S3, S6 |
| `LandinsKnot.lean` | 175 | the factorial by Landin's knot (partial and total) | V1, G4 |
| `LockClient.lean` | 190 | two clients of a lock, over the interface `Lock` | V1 |
| `LockedCallback.lean` | 198 | a callback under a lock that holds a lock: nested and impredicative at once | N4, P4 |
| `NestedLocks.lean` | 180 | a lock in a lock, the spin lock outside and the ticket lock inside | N4, P4 |
| `ParClient.lean` | 92 | two threads in parallel | S1 |
| `ReadOnlyCell.lean` | 68 | a read-only cell, `l ↦□ v` | H1 |
| `RecursiveMailbox.lean` | 226 | a mailbox of mailboxes: a node of the user's in the syntax | S6 |
| `Reentrant.lean` | 100 | a re-entrant callback | S3 |
| `RwLockClient.lean` | 174 | a client of a reader-writer lock | S7 |
| `SentHandles.lean` | 183 | a lock sent through a queue on a lock; a join handle through a mailbox | N4, P4 |
| `StoredTask.lean` | 202 | tasks that store themselves | S3 |
| `TaskQueue/Clients.lean` | 212 | clients of a task queue | S2 |
| `TaskQueue/Closed.lean` | 69 | the same clients closed at two implementations | S2 |
| `Twice.lean` | 303 | a function applied twice, its specification a nested triple | S3 |
| `TwoLocks.lean` | 143 | the interface of a lock at its two instances | S1 |

A client that uses a known claim of its own is a triple at every generated knowledge and is
closed by `Sig.triple_adequacy` (S4b, S6); the total clients are total triples closed by
`Sig.total_triple_adequacy` (P2b).

What the body of an invariant mentions, with the case study of each (the guide's §5 has the
table with Iris's form beside each):

| The body mentions | Written | Case studies |
|---|---|---|
| a program (impredicative) | a call claim, `□ known(runs f)` | `Callback`, `LockClient`, `StoredTask`, `TaskQueue/` |
| a program with a specification | a triple claim, `□ ∀ v, known({{ p v }} f v {{ u, q u v }})` | `HeapLang/Lib/LandinsKnot.lean`, `Twice`, `EvenOdd`, `Reentrant` |
| a library's handle (nested) | the handle, by its code | `NestedLocks` (a lock in a lock), `SentHandles` (a lock through a queue on a lock, three invariants deep; a join handle through a mailbox) |
| a handle and a program that opens the invariant itself | both | `LockedCallback`; `TaskQueue/Clients.lean` (tasks that own the handle of their queue) |
| its own invariant, as a predicate (Iris's guarded fixpoint) | a node of the user's | `RecursiveMailbox` |

### 5.3 `Tests/` and `Limits/`

`Tests/` (59 files, 11,491 lines) tests the rules of each layer: `Tests/Model/` (19 files, 2,822
lines: ranks, the foundations, ghost state, invariants, formulas), `Tests/ProgramLogic/` (26
files, 3,879: the weakest precondition, the knowledge tier, the formula tier, at the general
layer), `Tests/HeapLang/` (2 files, 1,097: the tactics and their refusals) and
`Tests/Interface/` (12 files, 3,693: the signature, codes, printing, linking at a signature, the
extension point with a node and an ask). `Limits/` (11 files, 1,230) holds the counter-witnesses,
one theorem each: `Limits/Model/` (6) and `Limits/ProgramLogic/` (5); the guide's §12 lists
them. The tests of the general layer keep the old examples whose rule has no other user (S4 §4;
A2 item 3).

## 6. The heap and the arrays

At `sig-interface-base` the heap was the package's own algebra, `Lib/Heap/HeapCam.lean` (170
lines), with fractions in `Qp` only: no `l ↦{dq} v` and no persistent `l ↦□ v`. A read-only
study (H0, `local-plan/sig-interface/heap-study/report.md`) compared four designs and recommended
Iris-Lean's `HeapView` in the base with no name; the evidence it gives: `DFrac` inside the
package's algebra fails (`¬ discard ≼ own 1` beside the authority), `HeapView` over function
maps fails (instance search picks the pointwise algebra), and the ghost map at a fixed name
brings a name back (`notes.md`, "Heap study back").

H1 did it. The algebra is `HeapR Loc Val H := HeapView Loc (Agree (DiscreteO Val)) H`, with `H`
the state's own finite map; `class HeapIn (Loc Val) (H) [LawfulFiniteMap H Loc] B`, and
`HeapLangIn B` for HeapLang's (`HeapLang/Basic.lean`). The points-to is `pointsTo l dq v`,
written `l ↦{dq} v`, `l ↦ v` and `l ↦□ v`; the laws are Iris-Lean's in shape and, but for six,
in name (§7.4); `HeapCam.lean` went, and `Lib/Heap/` went from 517 to 410 lines (H1). The
tactics read at a fraction and at `□`, and compare the location before unifying (`notes.md`).

S8 added the arrays on it. `HeapLang/Array.lean` (165 lines) is Iris-Lean's array points-to,
`l ↦∗{dq} vs`, with its laws under Iris-Lean's names (`array_nil`, `array_cons`,
`update_array`, `pointsTo_seq_array`, …) and a rank-0 instance in the place of `Timeless`; the
laws of the allocation of `n` locations and of the accesses at an offset are in
`HeapLang/Laws.lean` and `Total.lean`; the allocation of a block is `heap_alloc_big` (H1).
`wp_alloc` allocates at a count, with `0 < n` closed by `omega` or left after the main goal, and
refuses a count that is not positive or not an integer (S8 §3). `HeapLang/Lib/Array.lean` (292
lines) and `Examples/ArrayClient.lean` (146) use it. There is no persistent array, as in
Iris-Lean (S8).

## 7. Decisions the integrator took

The owner did not rule on these. Each was taken in the owner's place, from `design.md` §7, the
log (`notes.md`) and the lanes' reports; each says why, and what reversing it costs.

### 7.1 The signature

1. **A signature is written `S`.** `Σ` is a reserved token in Lean (`notes.md`, decisions of
   2026-12-18). Reversing: a rename of the binder in every file of the interface, mechanical.
2. **`Sig` is HeapLang's**, its base the heap beside the user's resources (`HeapBase Res`,
   design §3.3), as Iris's `heapGS` is; a second language would have its own. A bundle
   generic in the language would be a class with one instance, which the owner's rule excludes
   (`notes.md`, audit of stage 3; G2). Reversing: a parameter of the language in every word,
   for a language the package does not have; the general layer is already generic
   (`ProgramG`).
3. **The rank is at least `ω`** (`[RankLe ω rank]`, a field). The owner chose `ω` as the default
   (decision 3); "at least" is G1's: a bound that contains `ω` contains every finite rank
   (`RankIn.of_omega`), so the coercion `↑P` and a library's rank-0 or rank-1 bodies need no
   hypothesis (G1 §6). Reversing: a library writes `[RankIn r S.bound]` for each rank it stores,
   as design §3.3 first proposed.
4. **No resource bundle in the general layer**; it keeps `{B} {GF}` and `B : Type` (`notes.md`,
   2026-12-18; `plan.md`). Reversing: a structure there, which the interface does not need.
5. **`Sig.BaseOf` is a `def`** with three instances, not an `abbrev`: with `Sig.instBIAffine`,
   instance search fell from 729 to 236 ms on `Par.lean` and from 757 to 238 ms on
   `SpinLock.lean`, and the user's resources are no longer taken for the heap when they are a
   heap of the same type (G2 §8). Reversing: the cost again.
6. **`Sig.generated_known` is `no_index`**: at a signature written out, the instance was not
   found (S6 §6 item 1). Reversing: closed proofs at a concrete signature fail.

### 7.2 Codes, invariants, specifications, claims

7. **One general specification over a code, and one `inv`.** The owner asked for "a more
   general spec" (decision 4); the integrator chose one specification per library over a code,
   `isLock γ lk (R : S.Code)`, with a ranked proposition a code, and so one invariant word,
   `S.inv N p` (`notes.md`, "Decision 4, mine as asked"; G1 validated it). The fallback, two
   words (`S.inv` of a proposition and `p.handle N`), was not needed (design §3.3).
   Reversing: a native and a code variant of each specification and each rule.
8. **`Code.Means`.** G1's `Code.Reads p P` became `Code.Means p P` because the canon's
   "meaning" is `Code.pred` and "reading" is `Level.eval` (`notes.md`, audit of stage 3; G2).
   Reversing: a rename.
9. **No call specification at the interface** (design §7.1; G3). V1's knot showed it: a
   specification spelled out at a named call specification, a triple at what is known only, the
   formula tier's names in the proof (K3–K5). The weakest precondition at `G` is against the
   calls at `G`; one rule runs a claim; adequacy closes the calls at what is known
   (`Theory.wp_close`); `WP[J]` and `Sig.known_of_wp` left. Reversing: `J` in every word and
   triple, as G1 had it. What is given up is in §8.
10. **A call claim is a triple** (design §7.3; P2, G4): a claim has a precondition, a code, and
    the claim with none is the case `True`. The stored function of the knot then takes a
    resource that mentions claims, as Iris's `□ ∀ v, P v -∗ WP f v {{ Q v }}`. Reversing: the
    knot back to a pure index (K2).
11. **`code(…)`** (design §7.4; N2): codes are written as the propositions they mean, and a
    code's definition is an `abbrev`, in place of codes built by constructors, each with a
    second statement of its meaning (V1's L6, L7, K1). Reversing: the constructors, which
    remain the same terms.
12. **A generated knowledge, asked where needed** (design §7.2; G3): `[S.Generated G]` only on a
    rule or specification that brings what is known into `G`; the triple does not ask it. In
    the model, a claim valid at a generated `G` is not thereby held by it, so claims are
    introduced only as known (`notes.md`, decisions after V1). Reversing: every triple at
    generated knowledges only.
13. **`WP[plain]`** (`notes.md`, decision on G3 §12.1; G4 §6). The model's atomic rule cannot
    keep the call specification, so the goal inside an opened invariant is against no call; it
    gets its own form rather than the ambiguous `WP`. Alternatives: print it as `WP` (the base's
    behaviour) or as the level's word (G3's first choice).
14. **The triple in a proposition names its knowledge** (`notes.md`, review of G4; N3):
    Iris-Lean's second reading of its triple, `□ ∀ Φ, …`, for the specification of a function a
    specification takes; with no `@ G` it is an error. Reversing: the spelled-out
    `□ ∀ Φ, P -∗ (∀ v, Q -∗ Φ v) -∗ WP …` in the libraries and case studies that take a
    function (the knot, `Twice`).
15. **The handle sealed** (`notes.md`, review of G4; N1, N3): `Code.handle` a `def`, then
    `@[irreducible]`, its rules through `Code.handle_eq`. `iinv` on a handle of a code gave the
    decoder's reading before (T1, open); a bare proposition given for a code now fails at once
    with a type mismatch, where it ran to the heartbeat limit (N3 §4 item 3). Reversing: the
    proofs that unfold the handle go back to `rfl`, and the message to the heartbeat limit.
16. **`newlock_spec` fixes `R` before the call**, as Rocq Iris's standard `newlock_spec`;
    Iris-Lean's file quantifies it after (`notes.md`, merge of P2b, "ACCEPTED"). `R` cannot
    then depend on `lk` or `γ`; P2b offers the general form with `⌜R.Means P⌝` (P2b §6).
    `release_spec` keeps Iris-Lean's order of arguments (`notes.md`).
17. **The specifications at `⊤`, with the library's namespace and `R` explicit** (N1 §6;
    `notes.md`, merge of N1): no `N`, `E`, `hNE` in a lock's specification, as Iris's.

### 7.3 Libraries, case studies, layout

18. **The mailbox is a plain code; the mailbox of mailboxes is the case study of a node**
    (`notes.md`, merge of S2; S6). A node only where a code cannot say it, as the owner's "if
    really needed": the recursive mailbox, whose node stands where Iris has a guarded fixpoint.
    Reversing: `HeapLang/Lib/Mailbox.lean` back to its node (S6 took it from 240 to 193 lines).
19. **The rule of a family of claims is the interface's** (`Sig.known_cofix_map_pure_step` and
    `_triple`, S6): two tasks that put each other need it, since one claim's coinduction holds
    at the outer `G` only (S2 §"To move to the interface"); the one-claim rules are its case.
    Reversing: a local copy in each user (`EvenOdd`, `Reentrant`, `TaskQueue/Clients`).
20. **The layout**: `HeapLang/Lib/` (libraries), `Examples/` (case studies at the interface
    only), `Tests/{Model,ProgramLogic,HeapLang,Interface}/`, `Limits/{Model,ProgramLogic}/`, all
    in the one library with no change of the lakefile (`notes.md`, "Layout decided"; S4,
    S4b). A separate lake library for the tests, as Iris-Lean has, is left to the owner (§13).
21. **More of Iris-Lean's libraries than the plan named**: S5's six, S7's two, S8's array, so
    that every library of Iris-Lean's HeapLang is here except those that need prophecy
    (`notes.md`, launch of S5). Reversing: remove them; nothing depends on them but their
    clients.
22. **`wp_fork`'s goal order is Rocq Iris's rule's**, the forked thread first (`notes.md`, after
    S6), not changed to Iris-Lean's tactic's.

### 7.4 The heap

23. **The heap on Iris-Lean's `HeapView`**, in the base with no name (`notes.md`, "DECIDED: do
    C"; H0, H1), so that `l ↦{dq} v` and `l ↦□ v` exist and the arrays have Iris-Lean's form.
24. **The package's names kept for six laws**: `pointsTo_valid`, `pointsTo_valid_2`,
    `pointsTo_lookup`, `heap_update`, `heap_alloc`, `heap_alloc_big`, where Iris-Lean has
    `pointsTo_cmraValid`, `pointsTo_op_cmraValid`, `genHeap_valid`, `genHeap_update`,
    `genHeap_alloc(_big)`: the package has no `genHeap` layer (`notes.md`, merge of H1, "KEPT").
    Each docstring names Iris-Lean's. Reversing: a rename.
25. **`wp_alloc`'s side goal `0 < n` comes after the main goal**, as `wp_apply`'s premises; a
    difference from Iris-Lean (`notes.md`, merge of S8). **No persistent array**: Iris-Lean has
    none.

### 7.5 The audit of the core

26. **Families kept whole, no test per law** (A2; `notes.md`, merge of A2, "ACCEPTED as is").
    Of 2,024 declarations of the core, 302 have no user (instances and the complete families of
    the ghost-state libraries, the ranks of the connectives, siblings in the lattice and gpaco
    theory); they are kept as Iris-Lean keeps its families, and 205 tests were not written, since
    Iris-Lean tests no law singly. One declaration went (`FUpdLe.fupd_mask`), and the mailbox
    limit with its three scaffolding files (621 lines; A2 item 4). A2 offers tests of the
    ghost-state libraries as one task.
27. **The classes with one instance that stay** (A2 item 5): `ProgramG` (the language, an
    extension point), `ProgramRank` (removing it makes it a hypothesis of 7 modules),
    `DecBelow` (an explicit argument of the rules of 4 modules), `Formula.TotalCalls` (its
    `outParam` `Expr`, which membership cannot infer). "No class of the core has exactly one
    instance and no reason to be a class."
28. **The layout of the core after the stage-1 audit** (`notes.md`, decisions on the audit):
    `IProp.lean` a layer of one file below `Lib/` and `ProgramLogic/` (C2); the stored updates
    back in the model, generic (`Model/Formula/Updates.lean`, C1); `[InfiniteNames N]` in place
    of a hypothesis (C2); adequacy in Iris's form and with the points-to of the initial state
    (C2); masks written `⊤` (M1). No name for the decoder's type: 55 of its 60 uses are the
    core's, and a name would need the ordinals or a second name (C1).

### 7.6 Tactics and smaller choices

29. **Accepted from the tactics lanes**: `checkSynthOrder false` on three instances, as
    Iris-Lean, and on `intoAcc_handle`; a bare `wp_bind` binding the head redex; `trivial`
    extended by `solve_ndisj`, scoped, failing at once off its goals (T1, T2, N1). The counting
    proofs keep a local `hdec` (T3's variant with cast lemmas, `reports/T3-variant-b.diff`, not
    adopted). `‖` is global, as in Iris-Lean (S1).
30. **The spelling `@ G ; E`**, Iris-Lean's atom and its formatter's spelling (G3 §12 item 5).
31. **No exclusive-authoritative ghost library**: `GhostVar` covers its use (C3).
32. **The title** "NoStepIndex: Iris without step-index" (D2a), the owner's phrase.

### 7.7 The last polish, the handles and the documents

33. **The claim rules take a triple premise under the short names** (P3): the form an Iris user
    writes, proved from `wp_start`; the wand forms are `…_wand`. Reversing: a rename.
34. **`isRwLock` at the meaning of its family** (`{P} [∀ q, (Φ q).Means (P q)]`,
    `⌜∀ G, Fractional (P · G)⌝`), so no `.pred` is left in a library; the lint's finding that
    the instance is unused in the body is in the expected list, as the `HasRank` ones are (P3).
35. **`par` curried and `iinv` with no named close**, as Iris-Lean's (P3). The names of the
    variables a code binds are not kept by `iinv`; a user names them in the pattern (§9.2).
36. **The code of a handle is a class, `HasCode`, with an instance per handle and a field of
    each interface** (N4): every lock, reader-writer lock and task queue gives the code of its
    handle, as every `is_lock` of Iris is storable. The alternatives N4 tried: the code written
    out in the instance (the body twice, and a proof of `∧ = ∗`); the handle defined as the
    meaning of its code (it does not read as Iris-Lean's definition); the leaf unfolding the
    definition (fails at an interface's abstract handle); a node per library (the extension
    point used where the core's nodes suffice). Reversing: only clients that nest a handle ask
    `[HasCode S.level (L.isLock γ lk R)]` themselves.
37. **The main theorems** (`scripts/Axioms.lean`, equal to the README's list) gained
    `Sig.total_triple_adequacy`, `arrayClient_adequate` (D2b) and the closings of the three
    case studies of nested invariants (N4); `readOnlyCell_adequate` is not among them.
38. **The review guide by part, with a set of ★ files in reading order** (D2b); its check counts
    the core, the case studies, the tests and the limits apart. `LockedCallback.lean` is ★.

## 8. What is given up, and what is not here

### 8.1 What a user could write at `sig-interface-base` and cannot at the interface

Each is still in the general program logic or the model, where the tests use it.

| At `sig-interface-base` | At the interface | Where it still is |
|---|---|---|
| a weakest precondition against a call specification `J` of one's own, and linking | none: the weakest precondition at `G` is against the calls at `G` (§7, item 9); a library proved against an operation it does not implement is stated at the level's word `S.level.gwpAt G J r g` and closed by linking; it cannot make known a stored program that calls that operation (G1 §10) | `CallSpec.pwp_close`, `CallSpec.pwp_link` (`ProgramLogic/WeakestPre/Link.lean`); `Tests/Interface/Linking.lean`; `Tests/ProgramLogic/WeakestPre/HiddenLibrary.lean` |
| a label family, a decoder, a bound (`⊤`, `.rank r`) and an interpretation of one's own | none: `Form S.nodes S.asks`, `S.level.dec G`, `S.bound` | `gwp β d J r g` (`ProgramLogic/WeakestPre/WeakestPre.lean`); `Tests/ProgramLogic/` |
| a weakest precondition stored natively at a lower level, an import from below | none: one bound per signature; a stored program is a claim (the owner, §1.3) | `ProgramLogic/Formula/Import.lean`, `Level.Above`; `Tests/ProgramLogic/Formula/`; the limits `NoSameRankImport`, `UnguardedImport` |
| a claim made known from its weakest precondition with no step (`Sig.known_of_wp`, G1–G2) | none: a claim is introduced by a pure step of its program (design §7.1) | `Theory.known_of_wp` (`ProgramLogic/Formula/Calls.lean`); `Limits/ProgramLogic/PlainNotKnown.lean` says why the step is needed |
| partial adequacy at a knowledge other than what is known (`Sig.wpAt_adequacy`, G1–G2) | none: false at a knowledge whose calls are not closed (G3 §5) | — |
| the rank type `Nat`, or another, above the model | the ordinals, which subsume the naturals (the owner, §1.3) | `Model/` keeps `{I} [Rank I]`; `Tests/Model/Ranks/Naturals.lean`, `Tests/Model/Inv/Tower.lean` |
| `CallSpec`, `Conf`, `ProgramG` at any `PROP` | at `iProp B GF` (A1) | `Model/Knowledge/` keeps `PROP` |
| contracts over an abstract weakest precondition, and a backend whose tasks are not claims (the closed grammar of jobs of `Modules/Mailbox.lean`) | a task is a known claim (`TaskQueue`); the demonstration that the clients use no knowledge has no counterpart (S2 §8 item 1) | nowhere in Lean since A2 removed `Tests/ProgramLogic/Modules/`, nor in the documents since D2b |
| `MailboxLimit.no_registration` | none (A2 item 4) | the limit beneath it: `Limits/Model/FloorHandle.lean` and `not_fits_fupd_top` |

### 8.2 What Iris has and this package has not

- **Prophecy variables**, so not Iris-Lean's `ClairvoyantCoin` and `LazyCoin`. S5 §10 says what
  they need: the state interpretation takes the future observations (a change of the program
  logic, not only of HeapLang: the step passes them, adequacy allocates the prophecy map), a
  prophecy map in the base on `Lib/GhostMap.lean`, and the laws `gwp_newProph`, `gwp_resolve`
  with their total forms; HeapLang already has the steps (`subst_newProph`, `subst_resolve`).
- **The rules of invariants that need a later or change a body**: `inv_iff`, `inv_alter`,
  `inv_split`, `inv_combine`, `inv_acc_strong`, `inv_contractive`; an invariant is that of the
  formula of its code (the table of `HeapLang/Sig/Invariants.lean`, G2 §5). So no `isLock_iff`,
  `is_lock_iff` or `isRwLock_iff`; a user converts what the lock's rules give and take
  (`Tests/Interface/Lock.lean`).
- **`Timeless` instances**: a rank-0 instance stands there (`locked_hasRank`, `HasRank.array`).
- **The rest is the guide's §12**: later credits, the step-indexed models of types, guarded
  fixpoints of propositions (a node stands there, `Examples/RecursiveMailbox.lean`), fairness and
  liveness beyond the termination of the total weakest precondition, and the eleven limits of
  `Limits/`.

From the ports, not carried over: the `meta` tokens of Iris-Lean's heap (`metaToken`,
`metaInfo`; H1); a persistent array (Iris-Lean has none; S8). `newlock_spec` fixes the
protected resource before the call (§7, item 16).

## 9. Open items

### 9.1 For the Iris-Lean fork

None is made: `lake-manifest.json`, `lakefile.toml` and `lean-toolchain` are the same at
`sig-interface-base` and `sig-interface-done`, so the pinned Iris-Lean is too. Each item with the
report that has its exact text.

| Change in Iris-Lean | Why | Report |
|---|---|---|
| move the `wp_expr_simp` lemmas and simprocs of `Iris/HeapLang/ProofMode.lean` into the WP-free `Iris/HeapLang/Tactic.lean` | the package keeps copies in `NoStepIndex.HeapLangSimp` | audit-stage3, T2 §5 item 1 |
| make `iLoebCore` public, or add `elabLoebWith (core)` | `wp_cofix` copies `iloeb`'s elaborator | audit-stage3, T2 §5 item 2 |
| declare each HeapLang tactic's syntax once, so that both proof modes can be imported | importing `Iris.HeapLang.ProofMode` beside the package makes the package's tactics fail with Iris-Lean's messages | audit-stage3, T2 §5 item 3 (untested) |
| an extension point in `iSolveSidecondition` | the package hooks `solve_ndisj` through `trivial` | audit-stage3, `notes.md` |
| `iapply` keeps the goal on a failed instance search; optionally postpones auto-params and instances as `wp_apply` does | the package's `wp_apply` does it itself | audit-stage3, T2 §5 item 4 |
| `ProofModeM.runTactic` synthesises only what the tactic left pending, and `iHaveCore` makes no goal of a pending instance (F1 + F2), or instance goals last (F2') | `wp_apply … $$ [] HΦ` cannot leave the claim as its one goal; `(G := G)` in `ihave` | T3 §4 item 1 |
| the unexpanders `unexpBinop`, `unexpUnop` and the unit case of `unexpLit` match the constant, not its printed name | the package exports 17 operator names in `HeapLangNotation` so that goals print | S7 §5, T5 §5 item 3 |
| `(ℕ, +)` as a resource algebra in `Iris/Algebra/Numbers.lean` | `Prelude/Iris.lean` declares it; Iris-Lean has scoped copies | M2 §4 item 2 (text given) |
| the facts of `Prelude/Iris.lean` (`GenMap.singleton_update`, `unit_ord_singleton`, `HeapView.auth_discard_coreId`, `bigSepL_filter_split`, …) | "facts about Iris-Lean's types that Iris-Lean does not have" (its docstring) | L1, C3 |
| an instance `AsEmpValid0 .into (emp ⊢ P) … P` over any BI | `Sig.asEmpValid_emp_entails` is its copy at `S.iProp` | P2b §5 |
| `iinv`, or `icases` of an existential, keeps the user's binder names | instance search names the variable `x`; a user names it in the pattern | P2b §5; P3 item 5 (no clean fix in the package) |
| `frame_sep_both` (`frame_sep_persistent_l`) fills metavariables in one conjunct only | `$$ [$H₁ $H₂]` fails at `A ?x ∗ A ?y` with both persistent: `send_spec middle inner` explicit in `Examples/RecursiveMailbox.lean` | P3 |
| the pure-step instances see through a `def` value, as `wp_rec` does | `unfold par` before a pure step, here and in Iris-Lean | P3 |
| remove `Lock.lock_name_inhabited`, `instInhabitedLockName` | used by no file of Iris-Lean; the package's `Lock` has no such field | P3 |
| a `FromAssumption` for `iapply` of a wand | three `iapply Sig.known_le` stay in `Examples/TaskQueue/Clients.lean` | P2b §6 |
| `iframe` splits a goal that is an abbreviation of a `∗` | the abbreviation is unfolded first; the task queue's clients write the resource out in the statement instead (P3) | S2 §9, `notes.md` |

### 9.2 Leftovers at the interface

- **What still reads differently from Iris-Lean.** P2b listed it (P2b §4 item 6) and P3 did all
  but: the names of bound variables after `iinv`; a persistent hypothesis framed at two
  conjuncts with metavariables (both in §9.1); and four local routes (`rw [Int.natCast_succ]`
  before two closings of `TicketLock`, `by_cases` and `isList_cons` in `Quicksort`, one framing
  after a rewrite in `HeapLang/Lib/Array.lean`, the order of `wp_apply … with` in `Counter`).
  P3 item 9 is the table of every library beside Iris-Lean's file.
- **The message for a bare proposition where a code is expected.** In the notation, `inv N B`
  and `code(B ∗ p)` name the three ways a leaf is a code (N4). At an argument of type `S.Code`
  with no notation, `S.inv N B`, it is Lean's type mismatch: a failed coercion has no hook for a
  message (N3 §4 item 3; P3 item 8). Both are pinned in `Tests/Interface/Codes.lean`.
- **A release keeps a short side goal** for the resource it gives back: `$$ [$Hlk $Hγ $Hc]`
  does not frame it, since `wp_apply` finds the meaning of the code after the frames. Finding
  `[R.Means P]` before them would let a lock's client frame the whole premise, as Iris's does
  (P4).
- **No code for a handle that quantifies over a type code** (`HasCode` has the quantifiers over
  data only); no library's handle needs it (N4).
- **Goals print `v(&f)`** where a proof writes `&f`, as Iris-Lean's unexpander does
  (`notes.md`, merge of P2b).
- **A node's algebra is stated over the model's binders** (`S A B GF r` and its classes), the
  one place a user of the extension point sees the model's vocabulary; inherent, since the
  algebra is part of the signature (`notes.md`, merge of S6, "For the owner").
- **The cost of instance search at a signature**: 1.5 to 3 times that at explicit parameters
  at G1 (G1 §9 d); G2 brought `Par.lean`'s from 729 to 236 ms (G2 §8). Not measured since.
- **The measure of a total claim is a `Nat`**; an ordinal or a chosen well-founded order would
  be more general (`notes.md`, merge of F1).
- **No test of each law of the ghost-state libraries** (A2 item 2: 205 declarations without a
  test; one task, `Tests/Model/Ghost/Libraries.lean`).
- **`(S := S)` where no goal fixes the signature**: in the statement of a closed `⊢ known(…)`
  lemma, and at two `have` of `ccounter_op` in `Examples/ParClient.lean` (P2b §4, the sixth item
  not local; no `ihave` names it any more).

### 9.3 Studied and not taken

| Idea | Where studied | Why not |
|---|---|---|
| fix `GF := StdGF U` (B3) | `comparison.md` §4.1 | the owner: user-defined higher-order ghost state is the extension point; kept as the default of `ExtGF` |
| a native-only interface (B4: `U := NativeOnly`) | `comparison.md` §4.1 | subsumed by the formula interface; a second vocabulary |
| one bundle only (Z), the general layer removed | `comparison.md` §4.2 | a proof at the bundle gives the general statement, not the converse; the tests of the model need the general layer |
| the words as definitions at fixed parameters | `comparison.md` §4.4 | about 78 restatements of rules, instances and tactics |
| hide `G` by knowledge-indexed propositions (a pointwise BI over generated knowledges, as Iris's `monPred`) | `notes.md`, after V1 | a second proof-mode layer: a research step of its own |
| `Sig` generic in the language | `notes.md`, audit of stage 3 | one instance |
| a resource bundle in the general layer | `notes.md`, 2026-12-18 | the interface bundles them |
| `WP[J]` at the interface | G1, N1; removed by G3 | design §7.1 |
| the weakest precondition against `∅` printed as `WP` | G3 §12 item 1 | ambiguous; `WP[plain]` |
| a word for a user's node (`S.Algebra F`) | S2 §9, S6 item 2 | not needed once the mailbox is a plain code |
| an elaborator that names `code(…)` for a bare proposition | N3 §4 item 3 | misses `@`, named arguments and `open Sig` calls |
| the cast lemmas for counting proofs | T3, `reports/T3-variant-b.diff` | not adopted; `hdec` stays |
| the heap's designs B (`DFrac` in `HeapCam`) and D (the ghost map at a fixed name) | `heap-study/report.md` | B fails, D brings a name back |
| a name `Decoder` for the decoder's type | audit-stage1 2.2, C1 | 55 of 60 uses are the core's |
| an exclusive-authoritative ghost library | design §4.5, C3 | `GhostVar` covers it |
| a separate lake library for the tests | `notes.md`, "Layout decided" | a question for the owner (§13) |

## 10. Reading a note against the tree

A note on `reviewed-2026-12-18`, read through `docs/no-step-index-review-fixes.md` §9 and its
appendix, reaches `sig-interface-base`; from there:

| A note names | In the tree |
|---|---|
| `{I : Type u} [Rank I]` above the model, a universe `u` | gone: the ordinals, `Ordinal.{0}` (`IProp.lean`); `Model/` keeps them |
| `IProp I B GF` | `iProp B GF` in the general layer; `S.iProp` at the interface |
| `PROP`, `[BI PROP]` in `CallSpec`, `Conf`, `ProgramG` | `CallSpec B GF Expr Val`, `Conf B GF Expr Val`, `ProgramG B GF State Val` |
| `HeapG`, `instHeapG`, `HeapG.ofComponent` | `[HeapLangIn B]`; the heap's laws are theorems of `Lib/Heap/Heap.lean` (§6) |
| `HeapCam`, `pointsToFrac l q v`, `l ↦{q} v` | `HeapView`; `pointsTo l (.own q) v`, `l ↦{.own q} v`; `l ↦□ v` |
| `Claims I B GF U Expr Val C` | `Claims B GF U Expr Val C`, with a precondition (`pre`, P2); at the interface the claims of a signature (§4) |
| `CallSpec`, `J` in a HeapLang statement | none at the interface: the calls at `G`; `S.level.gwpAt G J r g` below |
| `gwp β d J r g E e Φ`, `pwp β d J ⊥ E e Φ` | `S.gwpAt G r g E e Φ`, `S.wpAt G E e Φ`; written `WP[r, g] e @ G ; E {{ Φ }}`, `WP e @ G ; E {{ Φ }}` |
| `fupd β d E₁ E₂ P` | `S.fupdAt G E₁ E₂ P`, written `\|={E₁,E₂}=>[G] P` |
| `invP N P`, `invAt N r x` in a HeapLang proof | `inv N P` over a code; `invP`, `invAt` stay in `Model/Inv/Invariants.lean` |
| `Code.native`, `Code.handle`, `p.pred G` | `↑P` or `code(P)`; `inv N p`; `[p.Means P]` and `P G` |
| a structure `Access`, `Layout` of an example | none: a library is stated over a code `R : S.Code` |
| a label family, a decoder, a `WProp`, a world written per example | `heapSig (…)`, or a signature with the user's nodes and asks |
| `NSet.univ`, `NSet.predInfinite_univ`, `hN : PredInfinite (· ∈ N)` | `⊤`; `[InfiniteNames N]`, found for `⊤` and `↑N` |
| a mask a set of names, `N ⊆ E` | a namespace `N : Namespace`, `↑N ⊆ E`, closed by `solve_ndisj` |
| `iapply gwp_load $$ …` and the other heap steps by hand | `wp_load`, `wp_store`, `wp_alloc l with H`, … (T1) |
| `iloeb`, `refine gwp_cofix_map …` | `wp_cofix as IH` |
| `pwp_adequacy_nativeOnly`; adequacy "from the empty heap" | `pwp_adequacy_heap (β := ⊤)`; adequacy from every state `σ`; at the interface `Sig.wp_adequacy` |
| `saved r γ x`, `savedProp D r γ P`, `savedPred D r γ Φ` | `saved r γ dq x`, `savedProp D r γ dq P`, `savedPred D r γ dq Φ`; `S.savedProp G γ dq P` (C3) |
| a file of `Examples/` | §11 |
| a declaration of the core (`hl_*`, `Reshape`, `Lib/Update.lean`, `Theory.known_of_plain`, …) | the appendix |

### 10.1 The earlier report's decisions for the owner

`docs/no-step-index-review-fixes.md` §12 left seven decisions to the owner.

| | Decision there | Now |
|---|---|---|
| 1 | HeapLang's adequacy under every bound | unchanged below the interface (`pwp_adequacy_heap` takes `β`; `HeapLang/Adequacy.lean`); at the interface adequacy is at `S.bound` and no user writes a bound |
| 2 | the flat world deleted | unchanged |
| 3 | no notation for the masked update or the weakest preconditions | settled at the interface: the signature fixes `β` and `d`, so Iris's notation is global under `open scoped Sig` (N1); below the interface the terms are written in full |
| 4 | `Conf`, `CallSpec`, `ProgramG` generic in the logic | settled the other way, by the owner's remark on `PROP` (§1.1): `CallSpec B GF Expr Val` (A1) |
| 5 | the names `invAt`, `invP`, `tagAt`, `Bound`, `RankIn`, … | unchanged in the model; at the interface the word is `inv N P`, and `RankIn` appears in no library (§2.3) |
| 6 | a successor written as a numeral at the naturals | no longer met above the model: the program logic is at the ordinals, where a bound that contains `ω` contains every finite rank (`RankIn.of_omega`) |
| 7 | `docs/no-step-index-review.md` not edited | unchanged: no commit since `sig-interface-base` touches it |

## 11. The map of files

Every file of `NoStepIndex/` at `sig-interface-base` that is not at the same path at
`sig-interface-done` (`git diff -M30% --name-status`, checked against `git ls-tree` of both trees).
The other 72 files of the core are where they were. No file of `Examples/` at the base is in
`Examples/` now: the 71 moved or went.

### 11.1 The core

| At `sig-interface-base` | Now | Lane |
|---|---|---|
| `HeapLang/Reshape.lean` | removed; `wp_bind`, `wp_fork`; `pure_step_app2` in `HeapLang/TacticLemmas.lean` | C2, T2 |
| `Lib/Heap/HeapCam.lean` | removed; Iris-Lean's `HeapView` (`Lib/Heap/Heap.lean`) | H1 |
| `Lib/Heap/HeapPred.lean`, `Lib/Heap/HeapTower.lean` | merged into `Lib/Heap/Heap.lean` | A1 |
| `Lib/Update.lean` | `Model/Formula/Updates.lean` | C1 |

New in the core: `IProp.lean`; `Model/Formula/{Meaning,Notation,ProofMode,Sum,Updates}.lean`;
`Model/Inv/{Namespaces,Ordinals,ProofMode}.lean`; `ProgramLogic/Formula/{TotalCalls,
WeakestPre}.lean`; `ProgramLogic/WeakestPre/Cofix.lean`; `Lib/{Token,GhostVar,GhostMap,
MonoNat}.lean`; `HeapLang/{Array,TacticLemmas}.lean`; `HeapLang/Sig/` (8) and `HeapLang/Lib/`
(19).

### 11.2 `Examples/Model/` (22 files)

| At `sig-interface-base` | Now |
|---|---|
| `Limits/{Diagonal,FloorHandle,NegativeFixpoint,WorldUpdate}.lean` | `Limits/Model/`, same names |
| `Formula/{NoRewriteUnderHandle,UpdateLimit}.lean` | `Limits/Model/`, same names |
| `Formula/{SmallWorlds,ThirdParty,TruthLibrary,UpdateWorld}.lean` | `Tests/Model/Formula/` |
| `Foundations/{Storage,StoredUpdate,TwoClaims}.lean` | `Tests/Model/Foundations/` |
| `Ghost/{BaseNames,OneShot,Saved,Worlds}.lean` | `Tests/Model/Ghost/` |
| `Inv/Tower.lean`, `Knowledge/Strata.lean` | `Tests/Model/Inv/`, `Tests/Model/Knowledge/` |
| `Ranks/{Naturals,Omega,RankInference}.lean` | `Tests/Model/Ranks/` |

### 11.3 `Examples/ProgramLogic/` (49 files)

| At `sig-interface-base` | Now |
|---|---|
| `Basics/{BackEdge,HeapLangBasic,HiddenLibrary,Nested,OrdinalHeap}.lean` | `Tests/ProgramLogic/WeakestPre/` |
| `Basics/HigherOrder.lean` | removed; `Examples/Twice.lean` (`twice_spec`, `twice_known`, `twiceClient_adequate`) |
| `Formula/{Ambient,CellList,Client,Decorator,ImportReader,Integration,Link,MixedLink,MixedWorld,NativeLeaves,Positions,PrivateReader,World}.lean` | `Tests/ProgramLogic/Formula/` (`MixedLink` changed enough that git does not pair it) |
| `Formula/{NoSameRankImport,PlainNotKnown,PlainNotKnownTask}.lean` | `Limits/ProgramLogic/` |
| `Formula/Factorial.lean` | removed; `HeapLang/Lib/LandinsKnot.lean`, `Examples/LandinsKnot.lean` |
| `Knowledge/{Ambient,Callback,CallbackDecoder,KnotFactorial,Linking,Mutual,Replacement,StoredTask}.lean` | `Tests/ProgramLogic/Knowledge/`, reduced to the rules they are the last user of (A2 item 3) |
| `Knowledge/{LinkingLimit,UnguardedImport}.lean` | `Limits/ProgramLogic/` |
| `Knowledge/Reentrant.lean` | moved by S4, removed by A2; `Examples/Reentrant.lean` |
| `Modules/Application.lean` | removed; `Examples/TaskQueue/Clients.lean` (`application_spec`), `Closed.lean` |
| `Modules/{Contracts,Registration}.lean` | moved by S4, removed by A2 with `MailboxLimit`; the contracts are the class `TaskQueue`, the registrations its introduction rules and `Sig.known_cofix_map_pure_step` (S2 §3) |
| `Modules/Facade.lean` | removed; the class is the facade; `packageJobs` has no counterpart, none is needed |
| `Modules/Mailbox.lean` | moved by S4, removed by A2; `HeapLang/Lib/Mailbox.lean`; its closed grammar of jobs has no counterpart (§8.1) |
| `Modules/MailboxLimit.lean` | moved to `Limits/` by S4, removed by A2 (§8.1) |
| `Modules/{MailboxLink,QueueLink}.lean` | removed; `Examples/TaskQueue/Closed.lean` (`application_adequate_mailbox`, `_queue`); `scheduleExchange` not written |
| `Modules/Providers.lean` | removed; `Examples/TaskQueue/Clients.lean` (`twice_known`, `repeatInc_known`, `through_known`) |
| `Modules/Queue.lean` | removed; `HeapLang/Lib/TaskQueue.lean` with `LockedQueue.instTaskQueue`; `member_known` |
| `Modules/RegistrationPair.lean` | removed; `Clients.member_known`, `pairMain_spec`; `Closed.pairMain_adequate_queue`, `_mailbox` |
| `QueueLibrary/Lock.lean` | removed; `HeapLang/Lib/SpinLock.lean` and the interface `HeapLang/Lib/Lock.lean` |
| `QueueLibrary/LockedQueue.lean` | removed; `HeapLang/Lib/LockedQueue.lean` |
| `QueueLibrary/Programs.lean` | removed; the programs of `SpinLock`, `LockedQueue`, `TaskQueue` |
| `QueueLibrary/TaskQueue.lean` | removed; `HeapLang/Lib/TaskQueue.lean` (`worker_spec`, `start_spec`, `put_spec`) |

Files made and moved within this work, which a report may name: `Examples/Sig/` (15 files, G1
to S6) is `Tests/Interface/` (12; S4b, which removed `Callback`, `StoredCaller`, `Counter` as
repeated by the case studies); `Examples/StoredCallback.lean` is `Examples/Callback.lean` (S4b);
`ProgramLogic/IProp.lean` is `IProp.lean` (C2); `Model/Formula/Reading.lean` is
`Model/Formula/Meaning.lean` (G2). The declaration-level tables are in `reports/S4.md` §3,
`reports/S4b.md` §3 and `reports/A2.md` §3.

The last lanes (D2b, P3, N4, P4) move and remove no file; N4 adds
`Examples/{NestedLocks,SentHandles,LockedCallback}.lean`.

## 12. The checks

`scripts/check-all.sh` runs eight steps from `no-step-index/` and names those that fail: (1) the
build with no warning, `sorry` included; (2) the layering, rules R1 to R8 (`check-layers.py`);
(3) the citations of the package's comments, `README.md` and five documents
(`check-citations.py`); (4) the review guide (`check-guide.py`); (5) Batteries' linters against
the expected findings (`LintAll.lean`); (6) the axioms and the main theorems of `Axioms.lean`
against the README's list; (7) the naming lint against its allow-list; (8) the design file
`docs/total-correctness-calls/TotalCalls.lean` against the built package.

At `sig-interface-done` (`c1082b6e`), on a build from nothing (`rm -rf .lake/build`), it ends
with `all checks passed`:

| Step | Output |
|---|---|
| 1 | `Build completed successfully (464 jobs).`, with no warning |
| 2 | `layering: ok` |
| 3 | `citations: 0 not found`, in the comments of the package and in `README.md` with the five documents |
| 4 | `review guide: 206 files, 41904 lines; ok` |
| 5 | `lint: 13 findings, 13 expected` |
| 6 | no axiom declared and no `sorryAx`; 5,941 declarations checked, 22 closed theorems and 118 main theorems, which are the README's; they depend on `propext`, `Classical.choice` and `Quot.sound` only |
| 7 | `naming: 45 findings in 3663 declarations, 45 of them in the allow-list; … 0 problems` |
| 8 | `TotalCalls.lean` elaborates against the built package, on the same three axioms |

Not in the gate: the 21 fenced Lean blocks of `README.md` and `docs/no-step-index-usage.md` are
excerpts of the files they name, compared by a script of the integrator's; all are equal at the
tag.

## 13. Decisions for the owner

Each is made one way in the tree and can be made the other way; none blocks the review.

1. The integrator's decisions of §7, each with its cost of reversing; those that change what a
   user writes: one specification over a code (item 7), no call specification at the interface
   (9), a call claim a triple (10), a generated knowledge asked where needed (12), `WP[plain]`
   (13), the triple in a proposition at a named knowledge (14), `newlock_spec`'s resource fixed
   before the call (16), the mailbox a plain code (18), the heap's law names (24).
2. Hiding the knowledge `G` from specifications by knowledge-indexed propositions (§9.3): a
   second proof-mode layer, not attempted.
3. A separate lake library for `Tests/` and `Limits/`, as Iris-Lean has (§7, item 20).
4. Prophecy variables (§8.2): a change of the program logic's state interpretation and
   adequacy; the two coins wait for it.
5. The changes for the Iris-Lean fork (§9.1): none made; F1/F2 of T3 change the goal order of
   every Iris-Lean tactic.
6. The single-instance classes left (§7, item 27), against the rule of no class with one
   instance.
7. A node's algebra stated over the model's vocabulary (§9.2).
8. The measure of a total claim, a `Nat` (§9.2).

9. The code of a handle as a field of each interface (§7, item 36), against asking it only of
   the clients that nest handles.
10. `readOnlyCell_adequate` among the main theorems or not (§7, item 37).
11. A change of `wp_apply` so that a premise that is the meaning of a code is framed whole
    (§9.2); it touches the tactic every proof uses.

## Appendix: the core's declarations gone or renamed

The core is `Prelude/`, `Model/`, `ProgramLogic/`, `Lib/` and `HeapLang/` outside `Lib/`. A
declaration of `sig-interface-base` whose name or statement changed, with what a reader uses
now and the lane; from the reports' "Old → new" sections, checked by comparing the declared
names of the two trees. `Prelude/` loses nothing. Declarations made and changed within this
work (`Code.Reads`, `MonoNat.authOwn`, `S.wpAt G J`, `triples_le_*`, …) are in the lanes' reports.

### Families changed the same way

- **Every declaration of `ProgramLogic/`, `Lib/` and `HeapLang/`** lost `{I : Type u} [Rank I]`
  and its universes: `IProp I B GF` is `iProp B GF`, `Bound I` is `Bound Ordinal.{0}`, a named
  `(I := …)` is dropped (A1, `reports/A1.md` §3).
- **The data of the program logic are at the tower**: `CallSpec PROP Expr Val` is
  `CallSpec B GF Expr Val`, and likewise `Conf`, `ProgramG`, `noHyp`, `CallSpec.Frames`;
  `ProgramRank I B GF …` and `Claims I B GF U Expr Val C` lose `I`; `CallOp`, `calls`,
  `callsOnly` are at universe 1 with no universe argument, `Expr Val : Type` (A1; `UpdateOp`
  and `updates`, put there by A1, are generic again in `Model/Formula/Updates.lean`, C1);
  `CallSpec.call_not_value`, `call_bind`, `Frames.of_const`, `Frames.empty`,
  `Frames.sep_spec` lose `[BIAffine PROP]` (A1).
- **A family of claims has a precondition**: `Claims` gains `pre`, `Claims.AtRank` gains
  `fits_pre`, and `valid`, `plain`, `total`, `runOne`, `licence_spec`, `family_runOne_spec`,
  `valid_eq`, `valid_pwp`, `valid_of_wpPre`, `valid_of_pure_step`, `gwp_run`, `gwp_run_post`,
  `pwp_of_claim`, `known_intro_pure_step`, `known_cofix_pure_step`, `valid_consequence`,
  `known_consequence`, `known_gwp_fupdLe`, `valid_of_fupdLe`, `Consistent.valid_fupdLe`,
  `known_le_known`, `known_of_fupdLe`, `plain_known_of_fupdLe` are restated with it (P2 §5).
- **Allocation takes the namespace and its infinitude by instance**: `(hN : PredInfinite (· ∈ N))`
  is `(N : NSet Name) [InfiniteNames N]` in `invAt_alloc_dep`, `invAt_alloc_self`, `invAt_alloc`,
  `invP_alloc`, `invAt_alloc_open_dep`, `invAt_alloc_open`, `Level.inv_alloc_self`,
  `Level.inv_alloc`, `Code.handle_alloc`, `Code.handle_alloc_self` (C2).
- **The full mask is `⊤`** in every statement that had `NSet.univ`; no lemma renamed (M1 §3).
- **Adequacy is from every state**: `pwp_adequacy_heap`, `twp_total_heap` take `{σ : State}`
  where they had `default` (A1), and are the case `ls = []` of the `_pointsTo` forms (C2).
- **Saved propositions have a fraction**: `saved r γ dq x`, `savedProp D r γ dq P`,
  `savedPred D r γ dq Φ`, and every rule of `Model/Ghost/Saved.lean` with it; the persistent one
  is at `.discard` (C3 §3).

### `Model/`

| At `sig-interface-base` | Now | Lane |
|---|---|---|
| `NSet.predInfinite_univ` (`Inv/Bound.lean`) | removed; the instance `InfiniteNames.univ`, the fact `PredInfinite.true` | C2 |
| `FUpdLe.fupd_mask` (`Inv/FUpdLe.lean`) | `(h.fupd_le E E P).trans (fupd_mask_mono hE)` | A2 |
| `instance : Rank Ordinals.Ordinal` (`Tower/Rank.lean`) | the same instance in `Inv/Ordinals.lean`; `Tower/Rank.lean` names no rank type | C2 |
| `Signature.single_fragmentIn` (`Formula/Single.lean`) | `FragmentIn.single` | C1 |
| `Theory.single`, `Theory.single_validityIn`, `Theory.single_preservesFits` | removed: the theory of one validity is `(Validities.single V).theory` | C1 |
| the scoped notations `Fm`, `Cl`, `Know`, `PredK`, `Local F` (`Formula/Syntax.lean`) | `Level.Fm`, `Level.Claim`, `Level.Know`, `Level.PredK`, `Level.Local` | C1 |
| `class Handles` with its field | `abbrev Handles L := AlgebraIn L handlesAlgebra` | C1 |
| `Formula.Code.handle`, an `abbrev` | an `@[irreducible] def`, its laws proved through `Code.handle_eq` | N1, N3 |
| `UpdateV.genMap_alloc (hf)` (`Logic/Own.lean`) | `UpdateV.genMap_alloc (hP : PredInfinite P) (hf)`; `ownNamed_alloc` the same statement, derived from `ownNamed_alloc_strong` | C3 |

### `Lib/Update.lean`, now `Model/Formula/Updates.lean`

| At `sig-interface-base` | Now | Lane |
|---|---|---|
| `Theory.fupdAt T G` | `Level.fupdAt L G`, no theory argument (`Model/Formula/Syntax.lean`) | F1, C1 |
| `class Updates` with its field | `abbrev Updates T := ValidityIn T (updatesValidity L)` | C1 |
| the other declarations | the same names, generic in the rank type | C1 |

### `ProgramLogic/`

| At `sig-interface-base` | Now | Lane |
|---|---|---|
| `callsClaims_atRank` (`Formula/Calls.lean`) | `Level.claimsAt_atRank`; `callsClaims G` is `L.claimsAt G callMask callExpr callPre callPost` | C1, P2 |
| `Theory.known_of_plain`, `Theory.valid_of_plain` | `Theory.known_of_wp`, `Theory.valid_of_wp` | C1 |
| `callsTheory_preservesFits` (`Formula/CallsAlone.lean`) | removed; found by the sums' instances | C1 |
| `Formula.callClaim E e Q` (generic) | `Formula.tripleClaim E e P Q`; `Code.callClaim` is `Code.tripleClaim` at `True` | P2 |
| the positions of `calls`, `ULift Val` | `CallPos Val` (`pre`, `post v`); `callPre a`, `callPost a v` | P2 |
| `Theory.plainAt G a`, `Level.promoteCall`, `Theory.known_plain_of_eq h` | under the precondition; `known_plain_of_eq hpre hpost` | P2 |

### `Lib/Heap/`

| At `sig-interface-base` | Now | Lane |
|---|---|---|
| `class HeapG PROP Loc Val` and its fields `heapInterp`, `pointsToFrac`, `heap_update`, `heap_alloc`, … | definitions and theorems of `Lib/Heap/Heap.lean` under `[HeapLangIn B]` | A1, H1 |
| `HeapG.ofComponent`, `instHeapG` | removed | A1 |
| `class HeapIn (Loc Val) B` | `class HeapIn (Loc Val) (H) [LawfulFiniteMap H Loc] B`; `HeapLangIn B` | H1 |
| `HeapCam Loc Val` and its laws (20 declarations, `Lib/Heap/HeapCam.lean`) | `HeapR Loc Val H := HeapView Loc (Agree (DiscreteO Val)) H` | H1 |
| `Heap Loc Val`, `Heap.set`, `Heap.set_self`, `Heap.set_of_ne` | a finite map `σ : H Val`, `Std.insert σ l v` | H1 |
| `pointsToFrac l q v`; `pointsTo l v` | `pointsTo l (.own q) v`; `pointsTo l (.own 1) v`, written `l ↦ v` | H1 |
| `pointsToFrac_lookup`, `pointsToFrac_valid`, `pointsToFrac_valid_2`, `pointsToFrac_agree` | `pointsTo_lookup` (at any `dq`), `pointsTo_valid`, `pointsTo_valid_2`, `pointsTo_agree` | H1 |
| `pointsToFrac_add`, `pointsTo_split`; `pointsToFrac_combine`, `pointsTo_combine` | `pointsTo_op`; `pointsTo_combine` (at `dq₁ • dq₂`) | H1 |
| `pointsTo_exclusive_frac`, `pointsTo_exclusive` (to `False`); `pointsTo_ne` | `pointsTo_frac_ne (h : ¬✓ (dq₁ • dq₂))`, to `⌜l₁ ≠ l₂⌝`; `pointsTo_ne` in Iris-Lean's statement, `l₁ ↦ v₁ ∗ l₂ ↦{dq₂} v₂ ⊢ ⌜l₁ ≠ l₂⌝` | H1 |
| `fits_pointsToFrac`, `HasRank.pointsToFrac` | `fits_pointsTo`, `HasRank.pointsTo` | H1 |
| `ownBaseIn_frags`, `ownBaseIn_heapInit` | `ownBaseIn_heapFrags`, `ownBase_heapInit` | H1 |

### `HeapLang/` outside `Lib/`

| At `sig-interface-base` | Now | Lane |
|---|---|---|
| `HeapLang/Reshape.lean`: the class `Reshape`, its instances, `Reshape.pure_step`, `gwp_seq`, `pwp_seq`, `pwp_fork_hyp_reshape`, the `*_reshape` laws (64 declarations) | removed; the tactics `wp_bind`, `wp_pure`, `wp_rec`, `wp_fork`; `pure_step_app2` and `pureExec_binop` in `TacticLemmas.lean` | C2, T2 |
| `twp_bind_reshape`, `twp_pure_reshape`, `twp_rec_reshape`; `twp_seq` (`Total.lean`) | removed | C2; T2 |
| `pwp_adequacy_nativeOnly` (`Adequacy.lean`) | `pwp_adequacy_heap (β := ⊤)` | A1 |
| `heapLangProgramRank` (`Adequacy.lean`) | the same instance in `Basic.lean`, beside `heapLangProgramG` | C2 |
| `heapOf`, `heapOf_initHeap_one`, `heapOf_initHeap_one_self` (`Basic.lean`) | `σ.heap`, `stateInterp_eq`, Iris-Lean's `State.initHeap_singleton`, `σ.get? l` | H1 |
| `HeapLangSimp.*` (`Tactics.lean`) | the same names in `TacticLemmas.lean`, tagged `@[wp_expr_simp]`, Iris-Lean's simp set | T1 |
| `HeapLangSimp.subst_var_ne`, `subst_rec_ne` | `subst_var_neq`, `subst_rec_neq` (Iris-Lean's) | T2 |
| `decide_natCast_succ_eq_zero`, `natCast_succ_sub_one` | removed; a local `have` at each counting proof | T2 |
| the tactics `hl_pures`, `hl_pure` and `hl_pure_step`, `hl_rec` and `hl_rec_release`, `hl_bind`, `hl_value`, `hl_norm` | `wp_pures`, `wp_pure`, `wp_rec`, `wp_bind`, `wp_value`, `wp_expr_simp` | T1 |
| the tactic `hl_strict t` | `fail_on_error t` (T1), itself removed when the design file got its own tactics (T2 §4 item 2.8) | T1, T2 |

The last lanes rename no declaration of `sig-interface-base`: P3's renames (the monotone
numbers' laws, the claim rules' premises, `par`) and N4's additions are of declarations made in
this work (P3 §3, N4 §3).

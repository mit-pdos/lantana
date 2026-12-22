# Review notes: the metaprogramming of the package (tactics, notation, elaborators, delaborators)

Reader: delegated reader, scope "metaprogramming". Tree: `/work/wt/lantana-publication-review-2`
(`no-step-index/` at commit `db320d1b`). Paths below are relative to `no-step-index/NoStepIndex/`
unless they start with `Iris/` (the pinned Iris-Lean, `.lake/packages/iris/Iris/Iris/…`).

Files read in full, every line (9 files, 3,736 lines):

| file | lines |
|---|---|
| `ProofMode/Namespaces.lean` | 119 |
| `ProofMode/Invariants.lean` | 77 |
| `ProofMode/Codes.lean` | 50 |
| `ProofMode/Cofix.lean` | 253 |
| `ProofMode/CodeNotation.lean` | 513 |
| `HeapLang/TacticLemmas.lean` | 448 |
| `HeapLang/Tactics.lean` | 1,245 |
| `HeapLang/Sig/Notation.lean` | 376 |
| `HeapLang/Sig/Printing.lean` | 655 |

Read for comparison or context (not reviewed): Iris-Lean `Iris/HeapLang/Tactic.lean`,
`Iris/HeapLang/ProofMode.lean`, `Iris/ProofMode/Tactics/{Loeb,Inv,HaveCore,Specialize,Apply}.lean`,
`Iris/ProofMode/{ProofModeM,SolveSideCondition,Classes}.lean`, `Iris/BI/{Updates,WeakestPre}.lean`,
`Iris/Std/{Namespaces,DelabRule}.lean`, `Iris/Instances/Lib/Invariants.lean`,
`Iris/HeapLang/{Semantics,Instances}.lean` (the parts cited); in the package
`Model/Formula/{Code,Meaning}.lean`, `Model/Inv/{Bound,Invariants}.lean`, `HeapLang/Sig/{Basic,
Invariants,Triple}.lean`, `HeapLang/{Laws,Total,Basic}.lean`, `Lib/Heap/Heap.lean`, `Core.lean`,
`Prelude/Iris.lean`, the header of `scripts/check-layers.py`, the tests
`Tests/HeapLang/{ProofMode,ProofModeErrors}.lean`, `Tests/Model/Inv/Namespaces.lean`,
`Tests/Interface/{Codes,Printing}.lean` (as far as cited), README, `docs/no-step-index-usage.md`,
`docs/naming.md`, `docs/two-foundations.md` (§§1, 6, glossary).

No Lean was run. Everything marked "to verify" is a claim from reading; the exact check is given.
Uses were searched with `grep -rnw -e NAME no-step-index/NoStepIndex no-step-index/scripts`
(word match) unless another pattern is stated.

The order of the sections: the five files of `ProofMode/` (small to large), then the four of
`HeapLang/`; then the answers to the scope questions (classification against Iris-Lean, the tactic
table, `code(…)`, the delaborators) and the cross-file findings.

---

## 1. `ProofMode/Namespaces.lean` (119 lines)

### Purpose

Reads Iris-Lean's `Namespace` as a set of names of this package (`↑N : NSet Name`), transports the
four facts about `.@` from Iris-Lean's `CoPset` to `NSet Name`, shows a namespace infinite (so that
allocation in it has no hypothesis), and gives the tactic `solve_ndisj` for the side conditions
`↑N ⊆ E`, `↑N ## ↑N'`; `trivial` is extended by it inside `namespace NoStepIndex`.

The module docstring (ll. 8-19) agrees with the file and is accurate (I checked the claim "`.@`
does not associate": Iris-Lean declares `infix:80 ".@" => ndot`, `Iris/Std/Namespaces.lean:39`).
It does not mention the extension of `trivial` (l. 115), which is the one global-looking effect of
the file.

### Inventory

| line | kind | name | what it says | verdict | why |
|---|---|---|---|---|---|
| 30 | def, `@[coe]` | `nclose` | `i ∈ ↑N` iff `Pos.ofNat i` is in Iris-Lean's `↑N : CoPset` | keep | the one definition; `Sig.inv` and the elaborator of `inv N p` (`HeapLang/Sig/Notation.lean`) insert it |
| 32 | instance (anonymous) | `CoeOut Namespace (NSet Name)` | `↑N` | keep | - |
| 36 | theorem | `mem_nclose` | the definition as an `iff`, by `.rfl` | keep | used ll. 42, 68 |
| 40 | theorem | `nclose_root` | `↑nroot = ⊤` | keep or remove | no use anywhere (searched `nclose_root`: only l. 40 and Iris-Lean's `_root_.nclose_root` at l. 42); it mirrors Iris-Lean's lemma of the same name, 3 lines |
| 45 | theorem | `nclose_subset` | `↑(N.@x) ⊆ ↑N` (Iris-Lean's `nclose_subseteq`) | keep | rule of `solve_ndisj` (l. 107), and ll. 51, 56 |
| 49, 54 | theorem | `ndot_preserve_disjoint_left`, `ndot_preserve_disjoint_right` | disjointness passes below `.@` | keep | rules of `solve_ndisj` (ll. 109-110) |
| 58 | theorem | `ndot_ne_disjoint` | `x ≠ y → ↑(N.@x) ## ↑(N.@y)` | keep | rule of `solve_ndisj` (l. 104) |
| 65 | instance | `InfiniteNames.nclose` | a namespace is infinite | keep | found by instance search at every `inv_alloc … ↑N` (no use by name) |
| 75 | meta def | `isNamesGoal` | whether a `Prop` is `S ⊆ T` or `S ## T` at `NSet Name` (Qq match) | keep | guard of the tactic |
| 86 | syntax (docstring 81-85) | `solve_ndisj` | the tactic | keep | - |
| 89-111 | elab_rules | - | refuses a goal of another shape or with metavariables, then a fixed rule set under `with_reducible` | keep | see finding 1.2 |
| 115 | scoped macro_rules | `trivial ⇒ solve_ndisj` | inside `namespace NoStepIndex`, `trivial` tries `solve_ndisj` | document | see finding 1.1 |

### Findings

**1.1 (minor) The extension of `trivial` is a scoped, undocumented hook on which `iinv` depends.**
`ProofMode/Namespaces.lean:113-115`:
```lean
/-- In the namespace `NoStepIndex`, `trivial` tries `solve_ndisj`, so that the solver of the side
conditions of the proof mode closes those on masks and namespaces. -/
scoped macro_rules | `(tactic| trivial) => `(tactic| solve_ndisj)
```
Iris-Lean's solver of side conditions is `and_intros <;> (first | trivial | infer_instance |
(simp [*] <;> done))` (`Iris/ProofMode/SolveSideCondition.lean:25-27`). So whether `iinv N with …`
closes `↑N ⊆ E` by `solve_ndisj` depends on whether the *user's* file has the scope of the
namespace `NoStepIndex` open (inside `namespace NoStepIndex`, or after `open NoStepIndex`). Every
file of the package is inside the namespace, so the gate cannot see the other case. Outside it the
solver falls to `simp [*]` and, when that fails, the whole conjunction
`(↑N ⊆ E ∧ RankIn r β ∧ ReadsNative D) ∧ True` is left as a goal (the shape is the one pinned in
`Tests/HeapLang/ProofModeErrors.lean:166-172`). The usage guide (§5, l. 335: "closed by
`solve_ndisj` (`ProofMode/Namespaces.lean`), as Iris's") and the module docstrings of
`ProofMode/Invariants.lean:12-13` and `ProofMode/Codes.lean:12-13` state "closed by `solve_ndisj`"
without the condition. Recommendation: say in the usage guide and in the module docstring of this
file that the hook is scoped to `NoStepIndex` and what a user sees without it; or make the
dependency explicit and independent of the user's scope (an instance of Iris-Lean's
`TCSideCondition`-style tactic instance for `NSet Name` inclusions, or the side condition of the
`IntoAcc` instances as an auto-bound `solve_ndisj`). Second effect to state: inside the namespace
every `trivial` (also the ones run by Iris-Lean's tactics on goals that are not about names) first
runs `isNamesGoal`; cheap, and the pinned test `ProofModeErrors.lean:29-37` shows the message of
`trivial` is unchanged.

**1.2 (minor) Two of the three refusals of `solve_ndisj` are not pinned, and the last one is
generic.** `Namespaces.lean:96` ("solve_ndisj: the goal has metavariables") and `:111`
(`fail "solve_ndisj: no rule closes the goal"`) occur in no test (searched "no rule closes" and
"goal has metavariables" in `NoStepIndex` and `scripts`: only these two lines), although
`Tests/HeapLang/ProofModeErrors.lean:7-8` says the refusals of `solve_ndisj` are pinned "one test
per refusal". The message at l. 111 is produced by `fail` inside `all_goals first | …`, after
`repeat' refine NSet.subset_diff_of_disjoint ?_ ?_` has split the goal: the goal printed is the
residual conjunct (`↑N ## ↑N'`), not the user's goal. That is informative, but it is not what the
docstring promises, and a user who gave an *opaque* (`def`) namespace constant gets "no rule closes
the goal" with no hint that the constant must be an `abbrev` (docstring l. 84). Recommendation: pin
both messages; add to the last message the one hint that matters ("a namespace constant must be
reducible").

**1.3 (nit) `nclose_root` is unused** (see inventory). Keep as the mirror of Iris-Lean's API or
remove; the owner's criterion ("only the theory and minimal examples") leans to remove, the cost is
3 lines.

**1.4 (nit) The test of this file is `Tests/Model/Inv/Namespaces.lean`**, the directory of the
file's former place (`Model/Inv/`). By the README's rule ("a test in
`NoStepIndex.Tests.<Directory>.<File>`") it belongs to `Tests/ProofMode/`. (The tests are another
reader's scope; noted because the move of commit `5936b9ca` left it.)

**1.5 (nit) Is this file "proof mode"?** Lines 26-69 are a definition, five theorems and an
instance about sets of names: mathematics, not notation or tactics, and nothing a theory reviewer
needs for the closing theorems (the model's rules are over any `N : NSet Name` with
`[InfiniteNames N]`, and the only instance on the path is `InfiniteNames.univ`,
`Model/Inv/Bound.lean:75`). So the placement off the path is right; the directory name fits only
the second half. Nothing here is HeapLang-specific. No change needed beyond the description
("namespaces" is listed in the README row for `ProofMode/`).

### To verify with Lean

- V1.a: outside the namespace, the hook is off. In a scratch file: `import NoStepIndex`, no
  `namespace NoStepIndex`, no `open NoStepIndex`, then
  `example (N : Iris.Namespace) (E : NoStepIndex.NSet NoStepIndex.Name) (h : (↑N : NoStepIndex.NSet NoStepIndex.Name) ⊆ E) : (↑(N.@"a") : NoStepIndex.NSet NoStepIndex.Name) ⊆ E := by trivial`
  expected: fails; with `open NoStepIndex in` before it: succeeds.
- V1.b: `example (N : Iris.Namespace) (E : NSet Name) : (↑N : NSet Name) ⊆ E := by solve_ndisj`
  inside `namespace NoStepIndex`: expected error "solve_ndisj: no rule closes the goal" followed
  by the goal `⊢ ↑N ⊆ E`.
- V1.c: `def myN : Iris.Namespace := nroot.@"x"` then
  `example : (↑(myN.@"a") : NSet Name) ## ↑(myN.@"b") := by solve_ndisj` (expected: closes, the
  rule `ndot_ne_disjoint` needs no unfolding) and
  `example : (↑myN : NSet Name) ## ↑(nroot.@"y") := by solve_ndisj` (expected: fails unless `myN`
  is an `abbrev`; the message does not say why).

### Good

- The tactic refuses a goal with metavariables before any rule runs (l. 95), so it never chooses a
  mask; the rule set is closed (no `simp`, no open instance search), every recursive rule strips
  one constructor (`∪`, `\`, `.@`), so it terminates; `with_reducible` keeps `NSet` opaque.
- The docstring of the syntax (ll. 81-85) says the goal shapes, what is and is not chained, the
  `abbrev` condition and the behaviour on metavariables: this is the standard the other tactics
  should meet.
- The transported lemmas are one-liners over Iris-Lean's (`fun i => _root_.nclose_subseteq N x
  (Pos.ofNat i)`), named by `docs/naming.md` (`subset`, `_left`/`_right`), with the Iris-Lean name
  in the docstring.

---

## 2. `ProofMode/Invariants.lean` (77 lines)

### Purpose

Three instances of Iris-Lean's classes `IntoInv` and `IntoAcc` so that Iris-Lean's own `iinv`
tactic (not redefined here) opens `invAt N r x` and `invP N P` with a body without `▷`. The module
docstring (ll. 6-16) is accurate; "the side condition `↑N ⊆ E` is closed by `solve_ndisj`" holds
under the scope condition of finding 1.1.

### Inventory

| line | kind | name | what it says | verdict | why |
|---|---|---|---|---|---|
| 35 | instance | `intoInv_invAt` | `invAt ↑N r x` is the invariant of the namespace `N` (for `iinv N with …`) | keep | covers `invP ↑N P` too (`invP` is an `abbrev` of `invAt`, `Model/Inv/Invariants.lean:178`) |
| 42 | instance (`checkSynthOrder false`) | `intoAcc_invAt` | accessor `fupd β (dec D) E (E \ N)` / back, body `D r x`, side condition `N ⊆ E ∧ RankIn r β` | keep | Iris-Lean's `intoAcc_inv` (`Iris/Instances/Lib/Invariants.lean:97-99`) without `▷`, at a bound and a decoder |
| 60 | instance (priority high, `checkSynthOrder false`) | `intoAcc_invP` | the same for `invP N P` with body `P` itself, side condition `N ⊆ E ∧ RankIn r β ∧ ReadsNative D` | keep | - |

Classification: (b) adaptations of Iris-Lean's `intoInv_inv`/`intoAcc_inv`; about 12 of the 30
lines of proof are the same script (`dsimp only [accessor, Option.getD]; iintro … #Hinv -; imod …;
iexists (); …`). Not reusable: Iris-Lean's instances are stated for its `inv` in `IProp GF` with
`CoPset` masks and `▷ P`.

### Findings

**2.1 (minor) A side condition that fails leaves the instances `RankIn r β` and `ReadsNative D` to
the user as a conjunction.** `Invariants.lean:43` and `:61` put the instance facts into `φ`:
```lean
IntoAcc (X := Unit) (invP N P) (N ⊆ E ∧ RankIn r β ∧ ReadsNative D) iprop(True)
```
This is the right design (`β` and `D` are outputs fixed only when the accessor is eliminated in the
goal, so instance arguments would be searched too early; the comment ll. 38-39 says so). Its cost:
Iris-Lean's `iSolveSidecondition` runs one tactic on the whole `φ₁ ∧ φ₂` and on failure returns the
*whole* goal (`Iris/ProofMode/SolveSideCondition.lean:41`: `(observing? …) <&> (·.getD
[pf.mvarId!])`), so one unsolved mask inclusion makes the user write
`exact ⟨⟨h, inferInstance, inferInstance⟩, trivial⟩` — pinned as intended behaviour in
`Tests/HeapLang/ProofModeErrors.lean:166-172`. A user reads `RankIn rk β ∧ ReadsNative D` in a goal
without having been told these words belong to `iinv`. Recommendation: document the shape of the
leftover goal in the module docstring ("when the inclusion is not closed, the goal is
`(N ⊆ E ∧ RankIn r β ∧ ReadsNative D) ∧ True`; give it as …"), or upstream a per-conjunct
`iSolveSidecondition` (the fix belongs to Iris-Lean).

**2.2 (nit) The two proofs are the same seven lines** (`:46-53`, `:64-71`), differing in
`invAt_acc … x hNE`/`invP_acc … hNE`. Acceptable; a shared `theorem into_acc_of_acc` would cost as
much.

### To verify with Lean

- V2.a: that `intoAcc_invP` is chosen over `intoAcc_invAt` for `invP N P` and that the body is `P`:
  covered by the gate if `Tests/HeapLang/ProofMode.lean` has an `iinv` on `invP` followed by a use
  of the body as `P` (I saw `ProofModeErrors.lean:167-175`, which does).

### Good

- Nothing is redefined: the tactic is Iris-Lean's, the file is 3 instances. The reason for
  `set_option synthInstance.checkSynthOrder false` is stated at the place (ll. 38-39).
- General in the type of ranks (`I : Type u`, `[Rank I]`), in `B`, `GF`, `U`: nothing of HeapLang,
  nothing of the signature.

---

## 3. `ProofMode/Codes.lean` (50 lines)

### Purpose

The same two instances for the handle `p.handle N` of the invariant of a code, with body "what the
code means at the knowledge of the goal" (`[p.Means P]`, body `P G`). The docstring (ll. 6-14) is
accurate.

### Inventory

| line | kind | name | what it says | verdict | why |
|---|---|---|---|---|---|
| 29 | instance | `intoInv_handle` | `p.handle ↑N` is the invariant of the namespace `N` | keep | - |
| 32 | instance (`checkSynthOrder false`) | `intoAcc_handle` | accessor `L.fupdAt G E (E \ N)` / back with body `P G` where `p.Means P`; side condition `N ⊆ E` | document | no docstring and no comment on the option, unlike its two siblings |

### Findings

**3.1 (nit) `intoAcc_handle` has no docstring, the option no comment, the file no "Main
statements".** `Codes.lean:31-32`:
```lean
set_option synthInstance.checkSynthOrder false in
instance intoAcc_handle (p : Code L) {P : L.PredK} [h : p.Means P] (N : NSet Name)
```
The siblings in `Invariants.lean:38-41, 55-59` have both. README, Conventions: "A module docstring
says what its file is for, its one idea and its main statements". Recommendation: one line each.

**3.2 (nit) Placement relative to `ProofMode/Invariants.lean`.** The file imports
`ProofMode/Invariants.lean` only for the namespaces (it uses neither `intoAcc_invAt` nor
`intoAcc_invP`); the two files could be one (`ProofMode/Invariants.lean`, 110 lines) if
`Model/Formula/Meaning.lean` may be imported there, or `Codes.lean` should import
`ProofMode/Namespaces.lean`. To verify: replace the import by `NoStepIndex.ProofMode.Namespaces`
and build `NoStepIndex.ProofMode.Codes`.

### Good

- The body is the *meaning* of the code (`P G`), found by the out-parameter of `Code.Means`, so a
  user who opens `inv N (code(l ↦ v ∗ …))` sees the proposition they wrote, not the decoder's
  reading; the rewrite `rw [← h.pred_eq]` is the whole bridge.

---

## 4. `ProofMode/Cofix.lean` (253 lines)

### Purpose

Coinduction of the weakest precondition as a proof-mode tactic. A class `IntoCofix` reads a goal
`∀ x…, H… -∗ gwp β d J r g E e Φ` as a predicate on configurations; `tac_gwp_cofix` derives from
`gwp_cofix` (`ProgramLogic/WeakestPre/WeakestPre.lean:209`) the rule in the shape of Löb induction
(`Δ ⊢ □ W g' g' -∗ W r g'` for every `g' ⊒ g` gives `Δ ⊢ Q`); the tactic `wp_cofix as IH
[generalizing[!] …]` is Iris-Lean's `iloeb` with that rule in the place of Löb's.

The module docstring (ll. 6-15) is accurate. It has no "## Main statements" heading (the README's
convention), but names the three in prose. Nothing in the file is HeapLang-specific: it is stated
for any `Language Expr State Obs Val`, at the generality of `gwp` itself (`B : Type`,
`GF : Type 1 → Type 1`, `Ordinal.{0}` are those of `gwp`, `WeakestPre.lean:30-54`). Nothing is
theory a reviewer of the model needs: the theorem is `gwp_cofix`, on the path; `tac_gwp_cofix` is
its packaging for a telescope.

### Inventory

| line | kind | name | what it says | verdict | why |
|---|---|---|---|---|---|
| 29-44 | class | `IntoCofix Q β d J r g P W` | `Q ⊣⊢ W r g`, and `W r' g' ⊣⊢ ∀ a, P a -∗ gwpConf β d J r' g' a` for all `r' g'`; all but `Q` are out-parameters | keep | the one new idea of the file |
| 55 | instance | `intoCofix_gwp` | base: `gwp β d J r g E e Φ`, `P a := ⌜a = (E, e, Φ)⌝` | keep | - |
| 70 | instance | `intoCofix_wand` | `H -∗ Q` adds the premise `H` | keep | - |
| 86 | instance | `intoCofix_forall` | `∀ x, Q x` adds the variable (`∃ x` in `P`) | keep | - |
| 108-137 | theorem | `tac_gwp_cofix` | Löb-shaped coinduction for an intuitionistic context `Δ` | keep | used once, l. 203; searched `tac_gwp_cofix` |
| 146 | meta partial def | `renameBinders` | copies the binder names of the goal onto the telescope `W g' g'` that instance search built | keep | used ll. 198-199 only; `partial` because of `headBeta` before the recursion |
| 159-203 | meta def | `wpCofixStep` | builds the instance problem with 16 fresh metavariables, runs `synthInstance?`, introduces `g'` and `hg`, returns `tac_gwp_cofix … hΔ hstep` | keep | Qq-typed against the class: a change of `IntoCofix` breaks it at compile time, not silently |
| 207-219 | meta def | `wpCofixCore` | "a copy of Iris-Lean's `iLoebCore`, which is private" (docstring) | keep; see 4.2 | used ll. 236, 247 |
| 225 | syntax (docstring 221-224) | `wp_cofix as IH (generalizing[!] pats)?` | the tactic | keep | - |
| 228-247 | elab_rules | - | "A copy of the elaborator of Iris-Lean's `iloeb`" (comment l. 227) | keep; see 4.2 | - |

Classification against Iris-Lean (`Iris/ProofMode/Tactics/Loeb.lean`, 87 lines): the class, the
three instances, `tac_gwp_cofix`, `renameBinders`, `wpCofixStep` are **(c) new** (about 195
lines). The syntax line (l. 225 ↔ `Loeb.lean:21`), the 20 lines of `elab_rules` (ll. 228-247 ↔
`Loeb.lean:49-79`, identical token for token but for `iloeb`/`wp_cofix`, `iLoebCore`/`wpCofixCore`,
`mvid`/`mvar` and the comments) and about 5 lines of the skeleton of `wpCofixCore` (the signature
and `iRevertIntro … iIntroCore hyps goal [(IH, .intro ⟨IH, .intuitionistic ⟨IH, .one IH⟩⟩)]
(k · · addBIGoal)`, ↔ `Loeb.lean:23-26, 34`) are **(a) copies**: about 26 lines.

### Findings

**4.1 (minor) One refusal for four different causes, and its text is hard to read.**
`Cofix.lean:188-190`:
```lean
  let some inst ← synthInstance? T
    | throwIPMError "{Q} is not a telescope of universal quantifiers and wands that ends in a \
        weakest precondition whose hypotheses are those of every configuration"
```
The same message is given when (i) the goal does not end in a weakest precondition at all (the
pinned case, `Tests/HeapLang/ProofModeErrors.lean:136-144`, a `fupd`); (ii) it ends in a *total*
weakest precondition `twp`, which has no coinduction at all (the user needs Lean's induction, and
the usage guide §7 says so, the message does not); (iii) the user generalized a variable on which
the bound, the decoder, the call specification or the hypotheses `r g` depend (e.g.
`generalizing %G` at an interface goal `WP e @ G ; E {{ Φ }}`: `β d J` are out-parameters fixed
outside the telescope); (iv) the telescope has a connective other than `∀` and `-∗`. The clause
"whose hypotheses are those of every configuration" is the only hint for (iii) and I could not
parse it without reading the class. Recommendation: test the head after the telescope and give
(ii) its own message ("a total weakest precondition is proved by induction, not by `wp_cofix`");
reword the rest: "…that ends in a weakest precondition `WP[r, g] …` whose bound, knowledge and
hypotheses `r g` do not depend on the generalized variables".

**4.2 (minor) 26 lines are a copy of private code of Iris-Lean; the pinned Iris-Lean is the
owner's fork, so the copy can be removed at the source.** `Cofix.lean:205-207, 227-228`:
```lean
/-- The core of `wp_cofix`: a copy of Iris-Lean's `iLoebCore`, which is private, with
`wpCofixStep` in the place of Löb's rule. -/
…
-- A copy of the elaborator of Iris-Lean's `iloeb`, with `wpCofixCore` in the place of its core.
elab_rules : tactic
```
The copy is honestly marked, which is the right thing in a publication. The cost is silent
divergence: a fix to `iloeb`'s handling of `generalizing` (`checkDependentHyps`,
`getDependentHyps`, `getCompleteSelTargets`) will not reach `wp_cofix`. `lake-manifest.json` pins
`https://github.com/dongjaelee1/iris-lean`, so the clean fix is available: in
`Iris/ProofMode/Tactics/Loeb.lean` make the two pieces public and parameterised — a
`resolveGeneralizing (tac : Name) (IH) (hs) : … → ProofModeM (List SelTarget)` for the two
`elab_rules` arms, and `iLoebCore` taking the rule
(`(Δ Q) → (intro : (goal) → ProofModeM Q($Δ ⊢ $goal)) → ProofModeM Q($Δ ⊢ $Q)`) — after which
`wp_cofix` is the syntax, `wpCofixStep` and two lines. If the fork is not to be touched, keep as is.

**4.3 (nit) `g'` and `hg` enter the context under accessible, generated names, and the syntax's
docstring mentions only `g'`.** `Cofix.lean:192-193`:
```lean
  let gName := (← getLCtx).getUnusedName `g'
  let hgName := (← getLCtx).getUnusedName `hg
```
`hg : ∀ a, g a ⊢ g' a` is what lets a proof use an *older* guarded hypothesis under the new one;
when the old `g` is `⊥` it is the trivial `hg : ∀ a, ⊥ a ⊢ g' a` and only clutter (it is in the
pinned goal of `Tests/Interface/Printing.lean:1073-1074`). No proof of `HeapLang/Lib/` or
`Examples/` mentions `hg` or `g'` after a `wp_cofix` (searched the 12 lines after each use).
Recommendation: document both names in the docstring of the syntax; do not introduce `hg` when the
old `g` is `noHyp`; or let the user name them (`wp_cofix as IH with g' hg`).

**4.4 (nit) Two of the three messages are not pinned; one branch looks unreachable.**
"the propositions of {Q} are not those of the program logic" (l. 212) and "the context is not
intuitionistic" (l. 217) occur in no test (searched both strings). The second cannot occur as far
as I can see: `.spatial` is always among the targets (ll. 232, 240, 243), so after `iRevertIntro`
the context has no spatial hypothesis and `Hyps.buildIntuitionisticProof`
(`Iris/ProofMode/Expr.lean:680-691`) returns `some`. Harmless as a defensive branch.

### To verify with Lean

- V4.a (finding 4.1 ii): `wp_cofix as IH` at a goal `⊢ twp β d E e Φ` (any HeapLang `e`), in the
  context of `Tests/HeapLang/ProofModeErrors.lean:39-41`: expected the message of ll. 189-190.
- V4.b (finding 4.1 iii): in `HeapLang/Lib/Diverge.lean`, `theorem t {S : Sig} (G : S.Know) (E)
  (Φ) (v) : ⊢ WP hl(&diverge &v) @ G ; E {{ Φ }} := by wp_cofix as IH generalizing %G`: expected
  the same message.
- V4.c (finding 4.4): a goal in another BI, e.g. `example {PROP} [BI PROP] (P : PROP) : P ⊢ P :=
  by wp_cofix as IH`: expected "wp_cofix: the propositions of … are not those of the program
  logic".

### Good

- The rule is stated once, for every language, and the tactic is general: it lives rightly outside
  `HeapLang/`. The telescope class is small (two fields, three instances) and its instance search
  is closed and deterministic (one instance per head symbol).
- `wpCofixStep` is written in Qq against the class, so the sixteen arguments are checked when the
  file is compiled; compare the unchecked `mkAppN` at fixed positions in
  `ProofMode/CodeNotation.lean` (finding 5.3).
- `renameBinders` keeps the user's binder names in `IH`; without it `IH` would show the instance's
  `x`.
- The tests cover `generalizing` and `generalizing!` with pure variables and Lean hypotheses
  (`Tests/HeapLang/ProofMode.lean:704-752`, `HeapLang/Lib/Quicksort.lean:248`).

---

## 5. `ProofMode/CodeNotation.lean` (513 lines)

### Purpose

The notation `code(P)`: a code written as the proposition it means. Three parts: macros that map
the connectives a code has to the constructors of `Model/Formula/` (ll. 60-158); elaborators for a
leaf (a code, a proposition with a rank in the bound, a proposition with a `HasCode` instance), for
the binders and for the delayed check of the rank (ll. 160-365); delaborators that print the
constructors back as `code(…)` (ll. 367-508).

The module docstring (ll. 5-28) is accurate: I checked each row of its table against the macro
rules (ll. 108-158) and `elabPropLeaf` (ll. 222-227). It does not say how the notation is
extended (finding 5.7), and it has no "Main statements" list (reasonable for a notation file).
Nothing in the file is HeapLang-specific; two messages use the words of the interface `Sig`
(finding 5.5). Nothing is theory.

Grammar (answer to the scope question): `code(` term `)` at `max` precedence; the argument is an
ordinary term, read by macro rules in this order (later blocks first): the fifteen forms only a
proposition has (ll. 142-158) → `code_prop% "c" (…)`; `∀` (ll. 130-139) and `∃` (ll. 123-128) →
nested `code_forall%`/`code_exists%`; the thirteen forms of ll. 108-121; anything else →
`code_leaf% t` (l. 105). How a connective finds its code: by the constructor name written in the
macro rule (`Formula.Code.sep` …), elaborated at the expected type `Code L`; the level's type
codes are found by the class `Connectives L El` of the constructor. A leaf is elaborated first at
the code type (so that `inv N p` and `known(c)` of `HeapLang/Sig/Notation.lean`, which read the
expected type, become codes), else as a proposition of the level.

### Inventory

| line | kind | name | what it says | verdict | why |
|---|---|---|---|---|---|
| 37 | syntax | `codeNotation`: `code(` term `)` | the notation; global (not scoped) | keep | - |
| 42, 45, 48, 51, 54 | syntax | `Code.codeLeaf` (`code_leaf%`), `Code.codeProp` (`code_prop%`), `Code.codeExists` (`code_exists%`), `Code.codeForall` (`code_forall%`), `Code.codeRank` (`code_rank%`) | internal forms the macros expand to; global tokens; each has a docstring | keep | the `%` suffix marks them internal |
| 62 | meta def | `Code.binderVar` | the identifier of a binder, or `_` | keep | used ll. 72, 77, 89, 92 |
| 68 | meta def | `Code.explicitBinderList` | variables and types of the `explicitBinders` of `∃`, by raw positions | restate | finding 5.4 |
| 82 | meta def | `Code.forallBinderList` | the same for the binders of `∀`; error "a code quantifies with explicit binders" | restate | finding 5.4 |
| 99 | meta def | `Code.nestBinders` | fold of the binders around the body | keep | - |
| 104-105 | macro_rules | default | `code(t)` ⇒ `code_leaf% t` | keep | declared first, so tried last |
| 108-121 | macro_rules | connectives | `(P)`, `∗`, `-∗`, `∨`, `□`, `⌜φ⌝`, `True`, `False`, `[∗list] x ∈ xs, P`, `if`, `if h :`, `fun xs =>`, `fun xs : τ =>` | keep | - |
| 123-128 | macro_rules | `∃` | nested `code_exists%` | keep | - |
| 130-139 | macro_rules | `∀` | matches every `code(t)`, tests the node kind, reads `stx.raw[1]`, `[2][0][1]`, `[4]` | restate | finding 5.4 |
| 142-158 | macro_rules | proposition-only forms | `∧ → ↔ ∗-∗ -∗? ¬ <pers> <affine> <absorb> ▷`, `[∗list] k ↦ x`, `[∧list]`, `[∨list]`, `[∗map]`, `[∗set]` ⇒ `code_prop% "name" (…)` | keep | a closed list that only improves a message; a form not in it is still read as a leaf |
| 168 | meta def | `Code.levelOf?` | the `L` of a type `Code L` after `whnfR`, by `isAppOfArity ``Code 10` | merge | duplicated as `Sig.codeLevel?`, `HeapLang/Sig/Notation.lean:93-95` (finding 8.1) |
| 173 | meta def | `Code.levelType` | the universes and the nine arguments of `Level S A B GF r` | restate | finding 5.3 |
| 179 | meta def | `Code.propTypeOf` | `IProp I B GF` of a level, by positions `0 1 4 5 6 7` | restate | finding 5.3; used also in `Sig/Notation.lean` |
| 185 | meta def | `Code.mkNative` | `Code.ofProp P` with the two instances left as metavariables and a postponed `code_rank%` on a dummy `Unit` metavariable | document | findings 5.3, 5.6 |
| 199 | meta def | `Code.rankInBound` | dry run of the two instance searches under `saveState`/`restore` | keep | nit: the result is thrown away and searched again by `code_rank%` |
| 214 | meta def | `Code.ofHasCode?` | `Code.ofHasCode P` when `HasCode L P` is found | keep | - |
| 222 | meta def | `Code.elabPropLeaf` | rank in bound ⇒ native; else `HasCode`; else postpone if `P` has metavariables; else native, whose check reports | keep | the order is the documented one; used by `Sig/Notation.lean` |
| 230 | meta def | `Code.expectedLevel` | the level of the expected type or one of two errors | keep; reword | finding 5.5 |
| 241 | term_elab | `Code.elabLeaf` | `code_leaf%`: try as a term of the code type, `catch _`, then as a proposition | keep | finding 5.2 |
| 271 | term_elab | `Code.elabProp` | `code_prop%`: a proposition, or "a code has no {c} …" | keep | good message |
| 286 | meta def | `Code.isTypeCode` | "type code" iff `elabType τ` throws | restate | finding 5.1 |
| 297 | meta def | `Code.elabBinder` | data binder or type-code binder | keep | - |
| 311, 315 | term_elab | `Code.elabExists`, `Code.elabForall` | instances of `elabBinder` | keep | - |
| 320 | meta def | `Code.refusal` | the two refusal texts | keep; reword | finding 5.5 |
| 332 | term_elab | `Code.elabRank` | `code_rank% h hs`: synthesizes the two instances when `P` is known, or reports; assigns `sorry` on error | keep | findings 5.3, 5.6 |
| 375 | meta def | `Code.isCodeForm` | whether a printed proposition would be read as a form of codes; closed list; kinds ``Lean.«term∃_,_»``, ``Iris.BI.«term∃_,_»`` by name | document | finding 5.7 |
| 389 | meta def | `Code.unpackCode` | strips `code(…)`; `↑P` ⇒ `P`, or `iprop(P)`/`↑P` when `P` would read as a form | keep | used by `Sig/Printing.lean` (3 uses) |
| 401 | meta def | `Code.delabArg` | `unpackCode` at an argument | keep | - |
| 405 | meta def | `Code.whenNotation` | run when `pp.notation` and not `pp.explicit` | keep; move | should also guard `Sig/Printing.lean`, which does not use it (cross-file) |
| 411, 417, 423, 429 | delab | `Code.delabSep`, `Code.delabWand`, `Code.delabOr`, `Code.delabBox` | at arity 15, 15, 15, 14 | restate | finding 5.3 |
| 435 | delab | `Code.delabPure` | arity 14; `True`, `False` special | restate | finding 5.3 |
| 445, 461, 465 | meta def, delab ×2 | `Code.delabDataBinder`, `Code.delabExistsData`, `Code.delabForallData` | arity 14; merges nested binders; drops the binder type | keep | - |
| 469, 479, 483 | meta def, delab ×2 | `Code.delabTypeCodeBinder`, `Code.delabExists`, `Code.delabForall` | arity 15 | keep | - |
| 487 | delab | `Code.delabBigSepL` | arity 16 | keep | - |
| 496 | delab at `app.ite` | `Code.delabIte` | every `ite` whose type is a type of codes prints `code(if c then p else q)` | remove or complete | finding 5.8 |

### Findings

**5.1 (minor) Whether a binder is over a type code is decided by *failure* of `elabType`, any
failure.** `CodeNotation.lean:286-294`:
```lean
def isTypeCode (τ : Term) : TermElabM Bool := do
  let saved ← saveState
  try
    discard <| withoutErrToSorry <| elabType τ
    saved.restore
    return false
  catch _ =>
    saved.restore
    return true
```
A data type that does not elaborate for any reason (a typo, a missing argument, a universe
problem) is taken for a type code, and the user's error is then the one of
`Code.exists τ fun x => …`: about `Connectives`/`Ty`, words the user did not write. For a typo
the two messages coincide ("unknown identifier"); for `∃ x : Vector Nat, …` they do not (V5.a).
The test is also the only thing that separates two different constructors (`Code.existsData` /
`Code.exists`) written with the same syntax. Recommendation: decide positively — elaborate `τ`
once as a term; if its type is a sort it is data, if it is the type of type codes of the level
(`Ty _`, or what `Connectives L El` gives) it is a type code, otherwise report "the annotation of a
binder of a code is a type or a type code"; keep the fallback only for a `τ` that needs the
expected type (`.carrier`).

**5.2 (minor) A leaf is elaborated up to twice and the first error is discarded whatever it is.**
`CodeNotation.lean:250-256`:
```lean
  let e? ← try
      some <$> (withoutErrToSorry <| withSynthesize (postpone := .partial) do
        let e ← elabTerm (← `(iprop($t))) ety
        …
        return e)
    catch _ => saved.restore; pure none
```
The order "as a code, then as a proposition" is forced by the forms that read the expected type
(`inv N p`, `known(c)`), and the docstring says so. Three costs: (i) a leaf whose first attempt
throws (every proposition polymorphic in the BI, as `emp`) is elaborated twice; (ii) `catch _`
catches every exception that `Core.tryCatch` lets through, not only elaboration errors, and the
message the user finally sees is always the one of the second attempt; (iii) `saved.restore`
restores the elaborator's state but keeps the info trees of the failed attempt (default
`restoreInfo := false`), so the editor may show two hovers on the leaf (to verify, V5.d).
Recommendation: `catch ex => if ex is not an elaboration error then throw ex`, and
`saved.restore (restoreInfo := true)`; same in `isTypeCode`.

**5.3 (minor) The elaborator and the delaborators address the declarations of `Model/Formula/` by
position: 17 positional tests in this file, none checked by the compiler.** Elaborator,
`CodeNotation.lean:181, 188-190, 196`:
```lean
  return mkAppN (.const ``IProp us) #[a[0]!, a[1]!, a[4]!, a[5]!, a[6]!, a[7]!]
  …
  let hasRank := mkAppN (.const ``HasRank us) #[a[0]!, a[1]!, a[4]!, a[5]!, a[6]!, a[7]!, P, s]
  let bound := mkAppN (.const ``Formula.Level.bound us) (a.push L)
  let rankIn := mkAppN (.const ``RankIn [us[0]!]) #[a[0]!, a[1]!, s, bound]
  …
  return mkAppN (.const ``Code.ofProp us) (a ++ #[L, P, s, h, hs])
```
The universe list of `Level` is reused for `IProp`, `HasRank`, `Level.bound`, `Code.ofProp`,
`HasCode`, `Code.ofHasCode`, and its head for `RankIn`; the positions `0 1 4 5 6 7` are the
`variable` line of `Model/Formula/Syntax.lean:144-145`. `elabRank` reads back `hTy.getArg! 6`,
`hTy.getArg! 7`, `hsTy.getArg! 2`, `hsTy.getArg! 3`, `(hsTy.getArg! 3).appArg!` (ll. 338-356);
`levelOf?` tests `isAppOfArity ``Code 10`. The delaborators test `getAppNumArgs == 15 / 14 / 16`
and read arguments 13, 14, 15 (ll. 413-499). All are right today (I checked each against
`Model/Formula/{Syntax,Code,Connectives,Binders,Meaning}.lean`). A reordering of a `variable` line
or of universe names in the model compiles, and breaks `code(…)` at its first use (elaborator) or
silently turns off a printer (delaborator); only the tests see it. `ProofMode/Cofix.lean` shows the
alternative in the same package: Qq terms checked at compile time. Recommendation: (a) elaborator —
build the terms with Qq, or state three one-line definitions next to `Code.ofProp` that take the
level explicitly (the proposition type of a level, "`P` has rank `s`", "`s` is in the bound of
`L`") and build with `mkAppM`, which infers universes and implicit arguments; (b) delaborators of
`sep`, `wand`, `or`, `box`, `pure` — Iris-Lean's `delab_rule` (`Iris/Std/DelabRule.lean`), which
matches the explicit arguments only:
`delab_rule Formula.Code.sep | `($_ $p $q) => do ``(code($(← unpackCode p) ∗ $(← unpackCode q)))`
(5 delaborators, 33 lines, 5 arities → about 12 lines, no arity; `unpackCode` made polymorphic in
the monad as `unpackIprop` is).

**5.4 (minor) Syntax is taken apart by raw position where a quotation pattern exists.**
`CodeNotation.lean:130-135`:
```lean
  | `(code($stx:term)) => do
    unless stx.raw.getKind == ``Lean.Parser.Term.forall do Lean.Macro.throwUnsupported
    let type? : Option Lean.Term :=
      if stx.raw[2].isNone then none else some ⟨stx.raw[2][0][1]⟩
    let P : Lean.Term := ⟨stx.raw[4]⟩
```
and `explicitBinderList` (`bs[0]`, `bs[1][1]`, `g[1]`, `g[3]`, ll. 69-77), `forallBinderList`
(`b[2][1]`, `b[1]`, ll. 87-88; a binder's default value `b[3]` is dropped silently), `elabBinder`
(`stx[1]`, `stx[2][1]`, `stx[4]`, ll. 298-304). The `∀` rule is the only macro rule of the file
that matches every `code(…)` and filters by hand. Core writes the same match as
`` `(∀ $xs* : $ty, $b) `` / `` `(∀ $xs*, $b) ``; `elabBinder` can match
`` `(code_exists% $x $[: $τ]?, $p) ``. Raw positions are unchecked against the grammar and
unreadable for a reviewer. Recommendation: quotation patterns in these four places.

**5.5 (nit) Two messages of the general layer speak the interface's words.**
`CodeNotation.lean:233` "write it, `(code(…) : S.Code)`" and `:323-324` "give its arguments, or
its type `(P : S.iProp)`". `S.Code` and `S.iProp` are words of `HeapLang/Sig/Basic.lean`; this file
imports only `Model/Formula/Meaning.lean`. Harmless for the user of the interface, wrong for a user of a
`Level`. Recommendation: "`(code(…) : Code L)` (at a signature, `S.Code`)".

**5.6 (minor) The delayed check of the rank passes metavariables through identifiers; the same
device is built a second time in `HeapLang/Sig/Notation.lean`.** `CodeNotation.lean:193-195`:
```lean
  let check ← mkFreshExprMVar (mkConst ``Unit) .syntheticOpaque
  let stx ← withRef ref `(code_rank% $(mkIdent h.mvarId!.name) $(mkIdent hs.mvarId!.name))
  registerSyntheticMVar stx check.mvarId! (.postponed (← saveContext))
```
and `:334` `let h ← instantiateMVars (.mvar ⟨stx[1].getId⟩)`. The purpose is good (an error that
names the proposition, its rank and the bound instead of "failed to synthesize `HasRank …`", and a
proposition known late), and it is tested. But it is the most delicate code of the file: a dummy
`Unit` metavariable exists only to carry a postponed elaborator, two `.synthetic` metavariables are
created without being registered (they are assigned only by `elabRank`, by `sorry` on error), and
`MVarId`s travel as identifier names. A reader meets it twice (`sig_default%`,
`Sig/Notation.lean:50-90`), each time without a description of the device. Recommendation: one
helper in `ProofMode/`, e.g. `postponeCheck (ref : Syntax) (k : TermElabM Unit)`-like, documented
once (what is registered, when it runs, what happens on error), used by both.

**5.7 (minor) The notation is closed where the theory is open: adding a connective is
undocumented, and the printing guarantee cannot be kept by an extension.** The syntax of codes is
extensible by design (fragments and algebras; `Tests/ProgramLogic/Formula/Link.lean` has
`Formula.Code.and` "as the pattern of a third party's fragment"). In `code(…)` a user's node
enters only as a leaf: a term of type `S.Code` (`mailboxCode l`,
`Examples/RecursiveMailbox.lean:66-71`) or a proposition with a `HasCode` instance. No file adds a
rule to `code(…)` (searched ``| `(code(`` outside this file: none). To give `Code.and` the syntax
`P ∧ Q` a user would add a `macro_rules` (tried before l. 143, to verify V5.c) and a delaborator;
but `isCodeForm` (ll. 375-384) is a closed `def`, so a native code `↑iprop(A ∧ B)` inside a form
would still print as `code((A ∧ B) ∗ p)` and then read back as the user's `Code.and`, against the
docstring's "what is printed reads back as the same code" (ll. 27-28). Recommendation: state in the
module docstring the three steps of an extension and this limit; or make the list of forms a table
(an environment extension or a simp-like attribute on the constructor) from which the macro rule,
the delaborator and `isCodeForm` are derived — this would also remove finding 5.3 (b).

**5.8 (minor) `delabIte` is a global hook on `ite` for a cosmetic difference, and `dite` has no
twin.** `CodeNotation.lean:495-500`:
```lean
@[delab app.ite]
def delabIte : Delab := whenNotation do
  let e ← getExpr
  guard (e.getAppNumArgs == 5)
  guard (← levelOf? (e.getArg! 0)).isSome
```
Every `ite` printed in a file that imports the package runs `whnfR` on its type argument first.
Without the hook an `ite` of codes prints as `if c then p else q`, which is correct and reads back
as the same term; with it, it prints `code(if c then p else q)`, while the dependent conditional
that the notation also accepts (l. 119) prints without `code(…)` — both pinned,
`Tests/Interface/Codes.lean:190` and `:198`. Recommendation: remove `delabIte` (10 lines, one
global hook less), or add the `dite` twin.

**5.9 (nit) Redundant instance searches.** `rankInBound` (ll. 199-211) finds the rank and its
membership, restores the state, and `mkNative` + `elabRank` search again; `refusal` (l. 321)
searches `HasCode` again after `elabPropLeaf` did. Cheap (cached), but the dry run could return
the instances and skip the postponed check in the common case.

### To verify with Lean

- V5.a (5.1): `example {S : Sig} (p : S.Code) : S.Code := code(∃ x : Vector Nat, p)` — record the
  message; expected: not "type expected", but a failure about the type codes of the level.
- V5.b (5.3): the positions are right today: covered by `Tests/Interface/Codes.lean` (gate).
  Robustness: `set_option pp.explicit true in #check (code(p ∗ q) : S.Code)` prints the raw
  application; `set_option pp.notation false in …` the same.
- V5.c (5.7): after `macro_rules | `(code($P ∧ $Q)) => ``(Formula.Code.sep code($P) code($Q))` in
  a scratch file, `#check (code(A ∧ B) : S.Code)` uses the new rule (later rules are tried first),
  and `#check (code((A ∧ B) ∗ p) : S.Code)` printed and read back is no longer the same code.
- V5.d (5.2 iii): in the editor, hover on `emp` in `(code(emp ∗ p) : S.Code)`: one type shown, or
  two (one from the failed attempt at the code type)?
- V5.e (5.8): delete `delabIte`; expected changes: only the two pinned strings
  `Tests/Interface/Codes.lean:130, 190` (and any in `Tests/Interface/Printing.lean`).

### Good

- The table of the module docstring is complete and exact; the usage guide §4 repeats it with the
  two forms of the interface.
- The refusals are specific and pinned (`Tests/Interface/Codes.lean`): the connective a code has
  not is named (`elabProp`), the proposition, its rank and the bound are named (`elabRank`), and
  the hint for a handle whose arguments were not known is the right one.
- Printing is designed for reading back: `unpackCode` prints `iprop(P)`/`↑P` exactly when `P`
  would be read as a form of codes.
- Every delaborator guards the exact arity and `pp.explicit`, so a partial application or
  `pp.explicit` falls back to the default printer instead of printing something wrong.
- The split of the notation by layer is right in this direction: the file knows nothing of
  HeapLang, of `Sig`, of invariants or of claims; `inv N p` and `known(c)` are added by the
  interface through the expected type, without a rule here.

---

## 6. `HeapLang/TacticLemmas.lean` (448 lines)

### Purpose

The object-level half of the HeapLang tactics: (i) the simp set `wp_expr_simp` that normalises a
program expression (substitutions, arithmetic on literals, a simproc that decides integer tests by
`omega`); (ii) the lemmas `tac_gwp_*` / `tac_twp_*` that each tactic applies at the evaluation
context it found; (iii) an instance of `PureExec` for binary operations and two facts about pure
steps.

The module docstring (ll. 6-18) is accurate, with the "Main statements" list. It does not mention
the `omega` simproc, which is the one piece of the file a user must know about (finding 6.1).

### Inventory

"Uses" = occurrences outside this file, by word search in `NoStepIndex` and `scripts`.

| line | kind | name | what it says | verdict | why |
|---|---|---|---|---|---|
| 39-94 | theorem ×26, `@[wp_expr_simp]` | `HeapLangSimp.subst_anon`, `subst_ofVal`, `subst_var_eq`, `subst_var_neq`, `subst_rec_eq`, `subst_rec_neq`, `subst_app`, `subst_unop`, `subst_binop`, `subst_if`, `subst_pair`, `subst_fst`, `subst_snd`, `subst_injL`, `subst_injR`, `subst_case`, `subst_allocN`, `subst_free`, `subst_load`, `subst_store`, `subst_cmpXchg`, `subst_xchg`, `subst_faa`, `subst_fork`, `subst_newProph`, `subst_resolve` | substitution on each constructor of `Exp` | remove (after a move upstream) | the same 26 names and statements as `Iris/HeapLang/ProofMode.lean:28-151`; finding 6.2 |
| 98, 100 | theorem ×2, `@[wp_expr_simp]` | `HeapLangSimp.subst_assert`, `subst_stuck` | substitution on the two derived formers | keep | not in Iris-Lean's set (its `Exp.assert_subst`, `Exp.stuck_subst` are about `substStr` and untagged) |
| 102 | theorem, `@[wp_expr_simp]` | `HeapLangSimp.getD_eval_int` | `(BinOp.eval op #n₁ #n₂).getD v` is the integer evaluation | keep | normal form of `pureExec_binop` at integers |
| 112-115 | attribute | 15 lemmas added to `wp_expr_simp`: `BinOp.evalInt`, `Option.map_some`, `Option.getD_some`, `Option.map_eq_map`, `decide_true`, `decide_false`, `ne_eq`, `not_false_eq_true`, `not_true_eq_false`, `Binder.named.injEq`, `or_true`, `true_or`, `or_false`, `false_or`, `eq_self_iff_true` | - | keep | 5 of them (`ne_eq not_false_eq_true Binder.named.injEq or_true true_or`) are Iris-Lean's line `ProofMode.lean:155`; the set is Iris-Lean's (finding 6.5) |
| 120-136 | dsimproc ×3, simproc ×6 | `wpReduceAdd`, `wpReduceSub`, `wpReduceMul`, `wpReduceLE`, `wpReduceLT`, `wpReduceEq`, `wpReduceNe`, `wpReduceStringEq`, `wpReduceCtorEq` | core's simprocs re-declared into the set | merge | 18 lines; the last two copy Iris-Lean's `String.reduceEq_copy`, `reduceCtorEq_copy`; `attribute [wp_expr_simp_proc] Int.reduceAdd …` may do it in one line (V6.b) |
| 143-160 | simproc | `wpDecideOmega` | `decide p`, `p` an integer `=`, `≤`, `<` without metavariables: `true`/`false` when `omega` proves `p`/`¬p` from all local hypotheses | document | finding 6.1 |
| 162 | theorem | `tac_wp_expr_eq` | `e = e'` and `Δ ⊢ W e'` give `Δ ⊢ W e`, for any `W : Exp → PROP` | keep | 3 uses (`Tactics.lean`); one lemma for `gwp` and `twp` |
| 166 | theorem | `entails_wand_sep_of_split` | in an affine BI, `Δ ⊣⊢ Δ' ∗ □?p P` gives `Δ ⊢ (P -∗ Δ) ∗ P` | move | no use outside (ll. 284, 368); a fact about any BI: `Prelude/Iris.lean` (finding 6.6) |
| 184 | instance, priority high | `pureExec_binop` | a binary operation on two values steps to `(BinOp.eval op v₁ v₂).getD v₁` when `(BinOp.eval op v₁ v₂).isSome` | keep; see 6.3 | found by instance search |
| 193 | theorem | `tac_pure_step` | `PureExec φ 1 e₁ e₂`, `φ`, `fill K e₂ = e'` give `fill K e₁ -ᵖ-> e'` | keep | 1 use (tactic `pure_step`) |
| 199 | theorem | `pure_step_app2` | the first β-step of a two-argument call | move or remove | not a tactic lemma: its only use is `Tests/ProgramLogic/Knowledge/Mutual.lean:57` (finding 6.6) |
| 213 | theorem | `tac_gwp_bind` | `h.trans (gwp_bind (fill K))` | keep | 1 use; language-generic content |
| 221 | theorem | `tac_gwp_bind_guarded` | bind of a non-value at `r`: inner goal at `⊥ g`, continuation at `g g` | keep; see 6.4 | 2 uses; restates `gwp_bind_guarded` (`WeakestPre.lean:328`) from the wand shape to the postcondition shape |
| 234 | theorem | `tac_gwp_pure` | `PureExec φ (n+1) e₁ e₂` in context `K`: goal at `g g` after the step | keep | 1 use |
| 240, 243 | theorem ×2 | `tac_gwp_of_pwp`, `tac_gwp_of_pwp_bot` | `h.trans gwp_of_pwp`, `h.trans gwp_of_pwp_bot` | keep | 1 use each (`wp_apply`), named in two tests |
| 247, 252 | theorem ×2 | `tac_gwp_value`, `tac_gwp_value_nofupd` | `h.trans gwp_value_fupd`, `h.trans gwp_value` | keep | 1 use each |
| 258 | theorem | `tac_gwp_atomic` | an atomic step by a law given as an argument, `∀ Ψ, ⊢ P -∗ (Q -∗ Ψ w) -∗ gwp ⊥ g E e Ψ`; context split `Δ ⊣⊢ Δ' ∗ P`; continuation at `g g` | keep | 5 uses (store, xchg, faa, free, cmpxchg); the best lemma of the file |
| 280 | theorem | `tac_gwp_read` | the same for a law that gives back what it reads; `P` from either context (`□?p`) | keep | 2 uses (load, cmpxchg-fail) |
| 287 | theorem | `tac_gwp_alloc` | `ref v`: continuation under `∀ l` with `l ↦ v` | merge | 1 use; same proof as `tac_gwp_allocN` (finding 6.4) |
| 307 | theorem | `tac_gwp_cmpXchg` | both outcomes of a `cmpXchg`, by cases on `v = v₁` | keep | 1 use |
| 320 | theorem | `gwp_fork_guarded` | fork whose thread and continuation are at `g g` | move | 2 uses (`wp_fork`); it is a law (`⊢ … -∗ … -∗ gwp …`), the case `ctx := id` of `gwp_fork_ctx` (`HeapLang/Laws.lean:315`): belongs next to it |
| 335, 341, 346, 350, 353, 364, 370, 381 | theorem ×8 | `tac_twp_bind`, `tac_twp_pure`, `tac_twp_value`, `tac_twp_value_nofupd`, `tac_twp_atomic`, `tac_twp_read`, `tac_twp_alloc`, `tac_twp_cmpXchg` | the twins at `twp β d E` | merge | 1-5 uses each; finding 6.4 |
| 401 | theorem, `@[wp_expr_simp]` | `HeapLangSimp.getD_eval_offset` | `l +ₗ i` evaluates to the location `l + i` | keep | reopens the namespace 300 lines after `getD_eval_int`; put the two together |
| 412, 433 | theorem ×2 | `tac_gwp_allocN`, `tac_twp_allocN` | `allocn(#n, v)` with `0 < n` | merge | 1 use each; finding 6.4 |

Generality (the scope question, per lemma): every lemma is at an arbitrary mask `E`, bound `β`,
decoder `d` and call specification `J`; the context is split as the proof mode gives it
(`Δ ⊣⊢ Δ' ∗ P`, or `□?p P` for a read). The language: `tac_gwp_bind`, `tac_gwp_bind_guarded`,
`tac_gwp_pure`, `tac_gwp_of_pwp`, `tac_gwp_of_pwp_bot`, `tac_gwp_value`, `tac_gwp_value_nofupd`,
`tac_gwp_atomic`, `tac_gwp_read`, their six `twp` twins, `tac_wp_expr_eq` and `tac_pure_step` use
of HeapLang only the names `Exp`, `Val`, `ECtxItem` and, through the section's `[HeapLangIn B]`
(ll. 175-176), the state interpretation `heapLangProgramG`: their proofs go through
`EctxLanguage.instContextFill` and `EctxLanguage.pureExec_fill` and the language-generic laws
(`gwp_bind`, `gwp_pure_steps`, `gwp_value`, …), so they hold for any evaluation-context language
of Iris-Lean and any `ProgramG`. Iris-Lean's own `tac_wp_*` are stated for HeapLang too, so this is
parity, not a regression; under the owner's standard of generality they could be stated once in
`ProofMode/` (next to `tac_gwp_cofix`, which is language-generic), leaving here only what is
HeapLang's (the simp set, `pureExec_binop`, alloc, cmpXchg, allocN, fork). Verdict: generalize if a
second language is in view; otherwise say in the docstring that they are generic.

Against Iris-Lean (`Iris/HeapLang/ProofMode.lean`): (a) copies — the 26 `subst_*` (62 lines here,
124 there), 2 simprocs, 5 attribute entries, `tac_wp_expr_eq` (its `tac_wp_expr_simp`, made generic
in `W`); (b) adaptations — bind, pure (no `▷^[n]`; `n + 1` steps and the move to `g g` for `gwp`),
value, alloc, cmpXchg, allocN, `entails_wand_sep_of_split` (its `later_lookup_split` without the
later), `tac_gwp_atomic`/`tac_gwp_read` (its `tac_wp_heap_op`, used directly: Iris-Lean adds one
lemma per operation, `tac_wp_free/load/store/xchg/faa/cmpXchg_fail/cmpXchg_suc`, the package none);
(c) new — `tac_gwp_bind_guarded`, `tac_gwp_of_pwp(_bot)`, `gwp_fork_guarded`, `pureExec_binop`,
`tac_pure_step`, `pure_step_app2`, `wpDecideOmega`, the seven integer simprocs, `getD_eval_int`,
`getD_eval_offset`, `subst_assert`, `subst_stuck`.

### Findings

**6.1 (major for predictability; minor if documented) Every step that meets an integer test runs
`omega` on the whole local context, and no document says so.** `TacticLemmas.lean:143-160`:
```lean
simproc [wp_expr_simp] wpDecideOmega (decide _) := fun e => do
  …
  let byOmega (q : Expr) : MetaM (Option Expr) := observing? do
    let g ← mkFreshExprMVar q
    let some g' ← g.mvarId!.falseOrByContra | failure
    g'.withContext do omega (← getLocalHyps).toList g'
    mkAuxTheorem q (← instantiateMVars g) (zetaDelta := true)
  if let some h ← byOmega p then …
  if let some h ← byOmega (mkNot p) then …
```
The simproc is in the simp set that `wp_pure`, `wp_pures`, `wp_finish`, `wp_expr_simp`,
`wp_apply`, and through them every heap tactic, run on the program expression
(`Tactics.lean:177-185`). Consequences: (i) what a step tactic leaves depends on *all* Lean
hypotheses in scope, not on the goal: adding or removing an arithmetic hypothesis changes whether
`if #x < #5 then … else …` is decided, hence which goal the next tactic sees
(`Tests/HeapLang/ProofMode.lean:136-142` pins the feature); (ii) when the test is not decided —
the normal case at a loop test — both `omega` runs go to failure, and they are repeated by every
later simp call until the literal is consumed, since nothing is cached across calls; (iii) each
success adds an auxiliary theorem to the environment; (iv) the body is a copy of the body of core's
`omega` tactic over `Lean.Elab.Tactic.Omega.omega`, an internal entry point. The usage guide's
table of differences from Iris-Lean (§11, ll. 660-672) lists `omega` only for `wp_alloc`; a reader
who knows Iris-Lean's `wp_pures` does not expect arithmetic reasoning in it. Recommendation: at
least document it in §11 and in the docstrings of `wp_pure`/`wp_pures` ("an integer test is decided
by `omega` from the context when it can be"); better, make it an explicit step (`wp_pures` leaves
`decide (x < 5)`, a tactic `wp_decide`/the user's `by_cases` resolves it), which is what the second
pinned test (`ProofMode.lean:144-150`) already does when `omega` cannot decide. Measure before
deciding (V6.c).

**6.2 (minor) 26 lemmas, 2 simprocs and 5 attribute entries are restated from Iris-Lean because of
where Iris-Lean put them; the pinned Iris-Lean is the owner's fork.** `TacticLemmas.lean:30-33`:
```
Iris-Lean's lemmas `subst_*` (`Iris/HeapLang/ProofMode.lean`), restated because that module loads
Iris-Lean's step-indexed weakest precondition, and the evaluations on integer literals.
```
The reason is true: the attribute `wp_expr_simp` is registered in `Iris/HeapLang/Tactic.lean:16`
(imported here), the lemmas tagged with it are in `Iris/HeapLang/ProofMode.lean:26-157`, which
imports `Iris.ProgramLogic.WeakestPre`. They depend only on `Exp.subst`. Moving that block (130
lines) to `Iris/HeapLang/Tactic.lean` in the fork removes ll. 39-94 and 133-136 here (about 66
lines) and the two-copies-of-each-lemma state of a file that imports both proof modes. Until then
the restatement is correct and marked.

**6.3 (to verify; major for the tactics if confirmed, else drop) `pureExec_binop` has priority `high` and so also overrides Iris-Lean's
instance for equality; the simp set normalises its result only at integers and at an offset.**
`TacticLemmas.lean:184-186`:
```lean
instance (priority := high) pureExec_binop {op : BinOp} {v₁ v₂ : Val} :
    PureExec ((BinOp.eval op v₁ v₂).isSome) 1 (Exp.binop op (ofVal v₁) (ofVal v₂))
      (ofVal ((BinOp.eval op v₁ v₂).getD v₁)) where
```
The docstring's reason concerns `instPureExecBinOp` (whose result `v'` is an unconstrained
output). But `high` is above `default + 10`, the priority of `instPureExecEqOp`
(`Iris/HeapLang/Instances.lean:228`, result `.lit (.bool (v1 == v2))`, side condition
`v1.compareSafe v2`), and `findAnyPureExec` (`Tactics.lean:377-382`) takes the first instance. So an
equality test steps to `(BinOp.eval .eq v₁ v₂).getD v₁` as well. The simp set has `getD_eval_int`
(two integers) and `getD_eval_offset` (location + integer) and nothing for two booleans
(`BinOp.evalBool`), two locations (`BinOp.evalLoc`, `≤`, `<`), or `=` at literals that are not
integers (`#true = #false`, `#l = #l'`, `#() = #()`): by reading, such a step leaves the
unevaluated `(BinOp.eval …).getD …` in the program, and the next `wp_if` finds no pure step. The
same for an equality test at a value that is not a literal (`&v = #()`, `v : Val` a variable):
Iris-Lean's instance asks `v.compareSafe #()` and steps to `#(v == #())`
(`Iris/HeapLang/Instances.lean:228-230`); here the side condition is
`(BinOp.eval .eq v #()).isSome` (the shape pinned for `+` at
`Tests/HeapLang/ProofModeErrors.lean:148`) and the result is not normalised. No program of
`HeapLang/Lib/`, `Examples/` or `Tests/` has such an operation: every equality test in a program
is between integer literals (`Examples/EvenOdd.lean:68-69`, `Tests/HeapLang/ProofMode.lean:102,
139, 146`; searched `=`/`≠` between operands, `&&`, `||` in program text), so the gate cannot see
it. Recommendation: verify
(V6.a); then either add the three missing evaluation lemmas (`BinOp.eval_lit_bool` exists
upstream) and one for `=` at `compareSafe` literals, or lower the priority below
`instPureExecEqOp` and normalise `v1 == v2`.

**6.4 (minor) The lemmas are written twice (`gwp`, `twp`), and alloc twice more.** Nine twin
pairs: bind, pure, value, value_nofupd, atomic, read, alloc, cmpXchg, allocN — the `twp` halves are
ll. 329-392 and 433-442, 74 lines, and each tactic of `Tactics.lean` branches on the kind to pick
one (see section 7). Within one kind, `tac_gwp_alloc` (ll. 287-305) and `tac_gwp_allocN`
(ll. 412-431) have the same 16-line proof with `l ↦ v` / `l ↦∗ replicate n v` and
`gwp_alloc` / `gwp_allocN hn` exchanged. Two generalisations would state each fact once:
(a) the atomic lemma over a law with a bound result,
`(hlaw : ∀ Ψ, ⊢ P -∗ (∀ x, Q x -∗ Ψ (w x)) -∗ gwp β d J ⊥ g E e Ψ)` and
`(hcont : ∀ x, Δ' ∗ Q x ⊢ …)`, of which `tac_gwp_atomic` is the case `x : Unit` and alloc, allocN
are instances (the law of `ref` taken with `P := emp`): 4 lemmas, about 56 lines, go;
(b) a record of the three weakest preconditions a step relates — the goal's `W`, the law's `W₀`,
the continuation's `W'` (`gwp r g`, `gwp ⊥ g`, `gwp g g`; all three `twp` for the total one) —
with the guarded bind, the pure step and the value law as fields, proved twice, over which each
`tac_*` lemma is stated once. `Laws.lean` already does this one level down ("Primitive laws for
any pre-fixed point of the step functional", `wpPre_fold_*`). Also: `tac_gwp_bind_guarded` spends
7 lines turning `gwp_bind_guarded` from the wand shape into the postcondition shape; the model has
both shapes for the unguarded bind (`gwp_bind_wand`, `gwp_bind`) and one for the guarded.
I am sure of the duplication, less of the cost of (b); (a) is a local change.

**6.5 (nit) The file extends a simp set that belongs to Iris-Lean.** `wp_expr_simp` is registered
upstream; ll. 112-160 add 15 library lemmas, 9 simprocs and the `omega` simproc to it, and
`pureExec_binop` is a high-priority instance of an upstream class on upstream's language. A file
that imports both this package and `Iris.HeapLang.ProofMode` gets Iris-Lean's own `wp_pure`
changed (and two tactics for each name). Not a supported combination, but nothing says so.
Recommendation: one sentence in the README ("not to be imported together with Iris-Lean's
HeapLang proof mode"), or an own simp set.

**6.6 (nit) Two declarations are in the wrong file.** `entails_wand_sep_of_split` (l. 166) is a
fact about any affine BI (`docs/naming.md`: general facts about Iris-Lean's types go to
`Prelude/`); `pure_step_app2` (l. 199) serves one test and no tactic — the test could prove its
step by the tactic `pure_step` (V6.d) or keep the lemma locally; `gwp_fork_guarded` (l. 320) is a
law, for `HeapLang/Laws.lean`.

### To verify with Lean

- V6.a (6.3), in the context of `Tests/HeapLang/ProofMode.lean`:
  `example (Φ : Val → iProp B GF) : Φ hl_val(#1) ⊢ gwp β d J r g E hl(if #true = #true then #1 else #2) Φ := by iintro H; wp_pures; iexact H`
  and the same with `#l = #l` (a location variable `l`) and with `#true && #false` as the test.
  Expected by reading: `wp_pures` stops with `(BinOp.eval … ).getD …` in the test position, or
  with the side condition `(BinOp.eval …).isSome = true` unsolved. And, as the pinned test of
  `Tests/HeapLang/ProofModeErrors.lean:146-152`:
  `example (v : Val) (Φ : Val → iProp B GF) : ⊢ gwp β d J r g E hl(if &v = #() then #1 else #2) Φ := by wp_pure +!failOnUnsolved`
  — expected: `failed to solve side condition (BinOp.eq.eval v hl_val(#())).isSome = true`, where
  Iris-Lean's instance would ask `v.compareSafe #()`.
- V6.b: replace ll. 119-136 by
  `attribute [wp_expr_simp_proc] Int.reduceAdd Int.reduceSub Int.reduceMul Int.reduceLE Int.reduceLT Int.reduceEq Int.reduceNe String.reduceEq reduceCtorEq`
  and build `NoStepIndex.Tests.HeapLang.ProofMode`.
- V6.c (6.1): erase the simproc (`attribute [-wp_expr_simp_proc] wpDecideOmega` after its
  declaration, or comment it out) and build `HeapLang/Lib`, `Examples`, `Tests`: the proofs that
  break are the ones that rely on it; compare build times of `HeapLang/Lib/Quicksort.lean` and
  `HeapLang/Lib/Array.lean` with and without.
- V6.d (6.6): in `Tests/ProgramLogic/Knowledge/Mutual.lean:57` replace `(pure_step_app2 rfl)` by
  `(by pure_step)`.
- V6.e (6.6): move `entails_wand_sep_of_split` to `Prelude/Iris.lean` (it needs `Iris.BI` only).

### Good

- `tac_gwp_atomic` / `tac_gwp_read` take the law as an argument: one lemma serves store, xchg, faa,
  free and the successful cmpXchg, another load and the failed cmpXchg, where Iris-Lean has a
  lemma per operation. The read lemma takes the points-to from either context.
- No later anywhere: the "step" side conditions of Iris-Lean's lemmas (`hlater : Δ₀ ⊢ ▷ Δ''`,
  `hlaterP`, the second split) are gone, and the statements are shorter for it. The guard is in the
  types (`⊥ g` for the law, `g g` for the continuation), which is the idea of the package made
  visible at the tactic level.
- `tac_wp_expr_eq` is generic in `W`; the `subst_*` are proved by `rfl` where upstream uses `simp`.
- The side conditions of the substitution lemmas are discharged inside the closed set
  (`wpReduceStringEq`, `ne_eq`, `not_false_eq_true`); the set is not the default simp set, so a
  user's `@[simp]` lemmas do not change a step.

---

## 7. `HeapLang/Tactics.lean` (1,245 lines)

### Purpose

The tactics of the HeapLang proof mode, under the names of Iris-Lean's, at a goal `Δ ⊢ W` whose
conclusion is, up to reducible definitions, `gwp β d J r g E e Φ` or `twp β d E e Φ` of HeapLang.
Six parts: the parsed goal (ll. 46-171), simplification and values (173-298), binding (300-367),
pure steps (369-513), applying a rule (515-783), the heap (785-1238).

The module docstring (ll. 9-30) is accurate and lists every tactic. It says why Iris-Lean's file is
not imported ("it loads Iris-Lean's step-indexed weakest precondition"). It does not say that the
simplification decides integer tests by `omega` (finding 6.1) nor that `wp_expr_simp` fails when
nothing changes (Iris-Lean's does not).

### Inventory

Every `def`, `structure` and `inductive` below is used only inside this file (searched each name
with `grep -rnF -e NAME NoStepIndex scripts`; the only hits outside are the unrelated
`Sig.isNoHyp` of `Sig/Printing.lean:95`). All are public (`public meta section`). Class: (a) text of
Iris-Lean's `Iris/HeapLang/ProofMode.lean`, (b) adaptation, (c) new.

| line | kind | name | what it does | verdict | class / why |
|---|---|---|---|---|---|
| 54 | inductive | `WpKind` | `gwp J r g` or `twp` | keep; see 7.2 | (c) |
| 62 | structure | `Wp` | a weakest precondition by components `β d kind E e Φ` | keep | (b) of the fields of `WpGoal` |
| 78, 85 | def | `Wp.toExpr`, `Wp.withExp` | the proposition; the same at another expression | keep | (c) |
| 89 | partial def | `reduceProj` | reduces `(E, e, Φ).1`, `.2.1`, … to the component | keep | (c); needed after `wp_cofix`, whose hypothesis is over configurations |
| 102 | def | `Wp.reduce` | `reduceProj` on `E`, `e`, `Φ` | keep | (c) |
| 107 | def | `parseWp?` | recognises `gwp`/`twp` of HeapLang at `heapLangProgramG`, by Qq patterns, up to reducible unfolding | keep | (b) of the match in `runTacticWp` |
| 121 | structure | `WpGoal` | the proof-mode goal with its `Wp` and the instances | keep | (b) |
| 156 | def | `WpGoal.with` | the goal at other hypotheses and conclusion | keep | (c) |
| 161 | def | `runTacticWp` | runs a continuation on the main goal; one refusal message | keep | (b) |
| 177 | def | `simpExp` | simp with the set `wp_expr_simp`; `none` if unchanged | keep | (a) `iWpExprSimp` (upstream ll. 252-264) |
| 189 | def | `wrapExprEq` | transports a proof along `e = e'` (`tac_wp_expr_eq`) | keep | (c) |
| 202, 208 | def | `isNil`, `isNoHyp` | `K = []`; `r = ⊥` (reducibly) | keep | (c) |
| 215 | def | `elimsFUpd` | whether the goal eliminates a masked update (instance of `ElimModal`, side condition solved) | keep | (a) the test inside `iWpValueHead` (upstream ll. 228-236) |
| 230 | def | `asVal?` | the value of `ofVal v` / `Exp.val v` | keep | (c) |
| 239 | def | `valueHead?` | at a value: goal `Φ v`, or `fupd β d E E (Φ v)` | keep | (b) `iWpValueHead` |
| 264 | def | `wpFinish` | simp, then `valueHead?` | keep | (b) `iWpFinish` |
| 276 | elab | `wp_expr_simp` | simp the expression; fails "no progress" | keep; document the difference | (b) |
| 284 | elab | `wp_finish` | `wpFinish` | keep | (a) |
| 290 | elab | `wp_value` | at a value only | keep | (b) `wp_value_head` |
| 303 | def | `notValue?` | proof of `toVal e = none` by `rfl` | keep | (c) |
| 309 | def | `wpBind` | bind at `K`; at `r = ⊥` and a non-value, inner goal at `⊥ g`, continuation at `g g` | keep | (b) `iWpBindCore` + the guarded case (new) |
| 339 | elab | `wp_bind e` | bind at the first subexpression that unifies with `e` | keep | (a) without the traces |
| 349 | partial def | `headRedex?` (with `extend`) | innermost non-value on the evaluation path, extended over `appL` items to the whole curried call | keep | (c) |
| 363 | elab | `wp_bind` | bind at the head redex | keep | (c) |
| 373 | abbrev | `PureStep` | `φ`, `n`, `e₂` and the instance | keep | (c) |
| 377 | def | `findAnyPureExec` | instance search for `PureExec ?φ ?n e₁ ?e₂` | remove after a move upstream | (a) upstream ll. 411-419, verbatim |
| 386 | def | `wpPureStep` | first redex with a pure step; side condition; continuation at `g g` | keep | (b) `iWpPure` (no `▷^[n]`) |
| 410 | def | `wpPure` | `wpPureStep` then `wpFinish` | keep | (c) glue |
| 416 | elab | `wp_pure e` (`+!failOnUnsolved`) | pure step at `e` | keep | (a) |
| 424, 427 | macro | `wp_pure`, `wp_pure +!failOnUnsolved` | at `_` | keep | (a) |
| 432 | macro | `wp_pures` | every pure step whose side condition is solved, else `wp_finish` | keep | (a) |
| 439 | def | `recStep` | β-step of `f a`, `f` unfolded by `whnf`, kept folded in the body | keep | (a) the closure of upstream's `wp_rec` (ll. 446-454) |
| 449 | elab | `wp_rec` | `wpPure` with `recStep` | keep | (a) |
| 455 | def | `pureStep` | proof of `e -ᵖ-> e'` by the step `wp_rec`/`wp_pure` takes | keep | (c) |
| 471 | elab | `pure_step` | closes `e -ᵖ-> e'` | keep | (c) |
| 485-513 | macro ×15 | `wp_if`, `wp_if_true`, `wp_if_false`, `wp_unop`, `wp_binop`, `wp_op`, `wp_lam`, `wp_let`, `wp_seq`, `wp_proj`, `wp_case`, `wp_inj`, `wp_pair`, `wp_closure`, `wp_match` | `wp_pure` at a pattern | remove after a move upstream | (a) upstream ll. 459-474 verbatim (said at l. 429), a one-line docstring added to each |
| 519, 529 | structure, def | `SideConditions`, `SideConditions.close` | premises, instances and tactic arguments of a rule, run after the rule is applied; what fails becomes a goal | keep | (c) |
| 552, 560 | def | `instInputsKnown`, `synthKnownInsts` | synthesise the instances whose inputs have no metavariable | keep | (c) |
| 569 | partial def | `ruleConclusion` | the conclusion under wands and `∀` | keep; see 7.5 | (c) |
| 580 | def | `unifyKnowledge` | unifies `β d J` of the rule with the goal's | keep | (c) |
| 592 | def | `assertRule` | Iris-Lean's `iHave` with postponed side conditions | generalize upstream | (b) of the private `iHaveCore`; finding 7.3 |
| 640 | def | `applyAtHyps` | tries at `W`, then at `pwp g`, then at `pwp ⊥` | keep | (c) |
| 666, 680 | def | `trivialProof?`, `closeTrivialGoals` | closes goals `True`, `emp` | keep | (c) |
| 692 | partial def | `wpPuresUntil` | pure steps until the rule applies | keep | (b) the loop of `iWpApplyCore` |
| 712, 738, 750 | def | `wpApplyCore`, `wpApplyRaw`, `wpApplyTactic` | the rule at the first evaluation context where it applies; order of goals | keep | (b) |
| 760, 768 | syntax + elab_rules | `wp_apply`, `wp_smart_apply` | | keep | (a) syntax, (b) behaviour |
| 777 | syntax + macro_rules | `wp_fork` | `first \| wp_apply gwp_fork_guarded \| wp_apply twp_fork` | keep; see 7.6 | (c) |
| 789 | def | `runTacticHeap` | `wp_pures`, then the continuation; two refusals | keep | (a) the prologue of `runTacticHeapWp` (upstream ll. 863-882) without the later |
| 804, 813 | def | `findRedex`, `expLoc?` | the redex on the evaluation path; `#l` | keep | (c) |
| 820 | structure | `PointsTo` | a points-to removed from the context | keep | (b) `PointsToLookup` |
| 837, 844, 850 | def | `fracOfPointsTo?`, `isPointsTo`, `pointsToOf?` | points-to of `l` among the hypotheses | restate | finding 7.5 |
| 860, 874 | def | `takePointsTo`, `findPointsTo` | for a write (whole, spatial); for a read (any fraction, either context) | keep | (b) `lookupPointsTo`, with the refusal by fraction (new) |
| 885, 900, 908 | def | `heapCont`, `readCont`, `heapStep` | the continuation at `g g`; the driver | keep | (b) `finishHeapOp` |
| 916, 941, 971, 1000, 1031 | elab | `wp_load`, `wp_store`, `wp_xchg`, `wp_faa`, `wp_free` | | merge (7.2) | (b) |
| 1056, 1065 | def | `cmpXchgRedex`, `cmpXchgStep` | | keep | (b) |
| 1115, 1120, 1125 | elab | `wp_cmpxchg_suc`, `wp_cmpxchg_fail`, `wp_cmpxchg with h₁ h₂` | | keep | (b) |
| 1160 | def | `positiveCount` | `0 < n` by `omega`, a goal, or a refusal | keep | (c) |
| 1172 | def | `allocNStep` | `allocn(#n, v)` | keep | (b) |
| 1204, 1238 | elab, macro | `wp_alloc l with H`, `wp_alloc l` | | keep | (b), (a) |

### The tactics, one by one

Accepted goal, all `wp_*`: the main goal, a proof-mode goal or an entailment that starts one, in
`iProp B GF`, whose conclusion unfolds reducibly to `gwp`/`twp` of HeapLang **at the instance
`heapLangProgramG`** (so `pwp`, `gwpConf`, and the interface's `WP …` words are accepted). Otherwise:
`<tactic>: the goal <goal> is not a weakest precondition of HeapLang` (l. 165; the heap tactics say
it without the goal, l. 792). Every `elab`, `macro` and `syntax` of the file has a docstring on it,
so hover shows it; I found none missing.

| tactic | what it does | refusals (besides "not a weakest precondition") | differs from Iris-Lean |
|---|---|---|---|
| `wp_expr_simp` | simp of `e` by the set `wp_expr_simp` | `no progress` | Iris-Lean's never fails; not in the guide's table |
| `wp_finish` | the same, then at a value the goal `Φ v`, or `fupd β d E E (Φ v)` if the goal does not eliminate the update | none | - |
| `wp_value` | at a value only | `<e> is not a value` | name (`wp_value_head`) |
| `wp_bind e` | bind at the outermost subexpression on the evaluation path that unifies with `hl(e)` | `cannot find <e> in an evaluation context of <e₀>` (pinned) | continuation at `g g` when `r = ⊥` and `e` is not a value |
| `wp_bind` | bind at the head redex, the whole call at a curried call | `the expression has been reduced to a value, there is no redex left` | new |
| `wp_pure e`, `wp_pure` | the pure step at the first redex that unifies with `e` and has an instance of `PureExec`; side condition by `iSolveSidecondition`, left as a goal **before** the main goal if unsolved; then `wp_finish` | `no pure step in <e₀>`; with `+!failOnUnsolved`: `failed to solve side condition φ` (pinned); `the reduction of <e₁> takes no step` | no `▷`; `gwp` goal continues at `g g`; `pureExec_binop` |
| `wp_pures` | `wp_pure +!failOnUnsolved` as long as it applies, else `wp_finish` | none on a WP goal: stops silently at a step whose side condition is not solved | integer tests decided by `omega` (6.1) |
| `wp_rec`, `wp_lam` | β-step of the first call whose head unfolds (by `whnf`, default transparency) to a `rec` | `no pure step in <e₀>` | - |
| `wp_if`, `wp_if_true`, `wp_if_false`, `wp_unop`, `wp_binop`, `wp_op`, `wp_let`, `wp_seq`, `wp_proj`, `wp_case`, `wp_inj`, `wp_pair`, `wp_closure`, `wp_match` | `wp_pure` at a pattern | `wp_pure: no pure step in <e₀>`: the message names `wp_pure` and not the pattern | - |
| `pure_step` | closes a Lean goal `e -ᵖ-> e'` | `the goal is not a pure step of HeapLang`; `no pure step in` (pinned); `is not one step`; `the step of e is to e' not to e₂`; `leaves goals` (unreachable, 7.7) | new |
| `wp_apply t $$ spats with pats`, `wp_smart_apply …` | asserts `t` (a hypothesis or a Lean term), unifies its `β d J` with the goal's, applies it at the outermost evaluation context where its conclusion unifies with the bound goal (also as a rule for `pwp g` or `pwp ⊥`), `wp_expr_simp` on the goals, `iintro pats` in the last; goals: main ones first, then premises left open, instances and tactic arguments that failed; `True`/`emp` premises closed | `cannot apply <A> at a subexpression of <e>:` + the error of the last attempt (pinned); `<t> is not a proposition`; `<ty> is not an entailment` | see 7.3; guide §11 "Differs" lists it |
| `wp_fork $$ spats` | `wp_apply gwp_fork_guarded`, else `wp_apply twp_fork` | the error of `wp_apply twp_fork`, also at a `gwp` goal (7.6) | new |
| `wp_load` | `wp_pures`; load at `!#l` on the path; points-to at any fraction, either context | `no load in <e>`; `cannot find a points-to …` (pinned); `the expression has been reduced to a value …` (pinned) | no `▷` stripped from the context |
| `wp_store`, `wp_xchg`, `wp_faa`, `wp_free`, `wp_cmpxchg_suc` | `wp_pures`; the step with the whole points-to in the spatial context, replaced under its name; `wp_store`/`wp_xchg` then `try wp_seq` | `no store in <e>` …; `the points-to H of l is at the fraction dq: a write needs the whole points-to` (pinned, good); `cannot find a points-to l ↦ _ in the spatial context` | better message than Iris-Lean's |
| `wp_cmpxchg_fail` | as a read; `v ≠ v₁`, `compareSafe` solved or left | as `wp_load` | - |
| `wp_cmpxchg with h₁ h₂` | two goals, `h₁ : v = v₁`, `h₂ : v ≠ v₁` | as a write | - |
| `wp_alloc l with H`, `wp_alloc l` | at `allocn(#n, v)`: `H : l ↦ v` if `n` is the literal `1`, else `H : l ↦∗ replicate n v` with `0 < n` by `omega` or left last | `the count … is not an integer` (pinned); `the allocation of n locations is stuck` when `omega` proves `n ≤ 0` (pinned) | guide §11 lists it |

Predictability, in one place:
- **Simp**: one closed, named set, default configuration (`Tactics.lean:182-183`); no `simp` with
  the default set on the program. Two caveats: the set is Iris-Lean's and global (6.5), and it
  contains the `omega` simproc that reads the local context (6.1).
- **Side conditions** go through Iris-Lean's `iSolveSidecondition`, which runs
  `and_intros <;> (first | trivial | infer_instance | (simp [*] <;> done))`
  (`Iris/ProofMode/SolveSideCondition.lean:25-27`): the default simp set with every hypothesis. This
  is where an open simp set enters (`wp_pure`, `wp_cmpxchg_*`, `wp_value`'s test of `ElimModal`).
  Parity with Iris-Lean; `trivial` is extended by `solve_ndisj` in the package's scope (finding 1.1).
- **Instance search**: `PureExec` (three out-parameters), first instance by priority; the package
  adds one at priority `high` (6.3). `ElimModal` decides whether a value goal keeps the update.
  `SideConditions.close` and `synthKnownInsts` call `synthInstance` under `observing?`. I saw no
  search that can loop.
- **Normal form left**: `Δ ⊢ gwp β d J g g E e' Φ` (after any step of a `gwp` goal the
  hypotheses are `g g`), `e'` normalised by the set; at a value `Δ ⊢ Φ v` (head-β-reduced) or
  `Δ ⊢ fupd β d E E (Φ v)`. The goal is rebuilt from the parsed components (`Wp.toExpr`, ll. 78-82),
  so the interface's words (`S.wp`, `WP …`) are unfolded to `gwp` after the first step; what the
  user sees stays `WP …` only because `Sig/Printing.lean` recognises the unfolded term
  (cross-file finding X.3).

### Against Iris-Lean: how much is copied, and could it have been reused

Compared: `Iris/HeapLang/ProofMode.lean` (1,157 lines: 130 of simp set, about 200 of lemmas,
about 800 of metaprograms) against this file (1,245) and `TacticLemmas.lean` (448).

- (a) text taken over, verbatim or with names changed: `simpExp` 9 lines, the `ElimModal` test of
  `elimsFUpd` 8, `findAnyPureExec` 6, `wp_pure e` 6, the two `wp_pure` macros 2, `wp_pures` 4,
  `recStep` 7, the 15 macros 15, `wp_bind e` 7, the syntax of `wp_apply`/`wp_smart_apply` 4, the
  prologue of `runTacticHeap` 10, `wp_alloc l` 1, the shared lines of `assertRule` 12:
  **about 90 lines** here, plus about 66 in `TacticLemmas.lean` (6.2).
- (b) same skeleton, rewritten for two kinds of goal and no later: goals 126 lines (upstream 34),
  finish 126 (110), bind 47 (57), pure steps about 75 (60), heap 454 (387 + the 179 of lemmas, which
  the package replaces by 2 generic ones): **about 830 lines**.
- (c) new: the postponed side conditions and the `pwp` fallbacks of `wp_apply` (about 165 lines
  more than upstream's 104), `wp_bind` at the head redex 21, `pure_step` 28, `wp_fork` 9, the
  guarded bind, the refusal by fraction, `positiveCount`: **about 330 lines**.

Could Iris-Lean's tactics be reused as they are? No. `ProofModeM.runTacticWp` matches
`Wp.wp (A := Stuckness) (Expr := Exp) (self := wp.def (ι := $ι)) $s $E $e $Φ` in `IProp GF` with
`UPred.instBIUPred` and `CoPset` masks (upstream ll. 181-193), and every `tac_wp_*` is proved from
the step-indexed laws with `▷`. Upstream's functions carry a parameter
`(κ : Q(Wp $prop Exp Val Stuckness) := q(wp.def)) (_hwp : $κ =Q wp.def := ⟨⟩)`, which shows the
intent to abstract the weakest precondition and pins it to one. Two things of the package do not
fit Iris-Lean's notation class `Wp PROP Expr Val A` even in principle: a step changes the goal's
index (`r g` to `g g`), and there is no step modality.

What would allow sharing, in the owner's fork (in increasing cost):
1. Move what does not depend on any weakest precondition out of `Iris/HeapLang/ProofMode.lean`
   into `Iris/HeapLang/Tactic.lean` (which the package imports): the simp set (130 lines),
   `iWpExprSimp`, `findAnyPureExec`, and the *syntax* and macros of `wp_pure`, `wp_pures`,
   `wp_if` … `wp_match`, `wp_alloc l` (declared with `syntax`, the elaborators given by
   `elab_rules` in each proof mode). Removes about 110 copied lines here and the sentence
   "are Iris-Lean's text". Small, mechanical.
2. Export `iHave` with an option to postpone side conditions (7.3) and `iLoebCore` (4.2).
3. A structure of laws over a family `W : ι → Mask → Exp → (Val → PROP) → PROP` — bind, value,
   pure step with a step modality `M n` and an index map `next : ι → ι` — over which
   `wp_finish`, `wp_bind`, `wp_pure`, `wp_apply` and the generic atomic step are written once;
   Iris-Lean's `wp.def` (`M n = ▷^[n]`, `next = id`) and the package's `gwp`, `twp` (`M n = id`,
   `next (r, g) = (g, g)`) are three instances. The package's `tac_gwp_atomic`, which takes the
   law as an argument, is already the right shape for the heap half. This is a redesign of
   Iris-Lean's file; I would not make it a condition of publication, but it is the only way the
   830 adapted lines go away.

### Findings

**7.1 (minor) The tactics are tied to one language and to one instance, more than Iris-Lean's.**
`Tactics.lean:111-112`:
```lean
  | ~q(@gwp _ _ _ _ $U $IU Exp Iris.HeapLang.State _ Val _ (@heapLangProgramG _ _ _ _ $HI)
      $β $d $J $r $g $E $e $Φ) =>
```
`parseWp?` accepts only the state interpretation `heapLangProgramG`, for every tactic. The heap
tactics need it; `wp_expr_simp`, `wp_finish`, `wp_value`, `wp_bind`, `wp_pure`, `wp_pures`,
`wp_rec`, `wp_apply` do not: the proofs of their lemmas use no law of the heap, although the
lemmas too are stated under `[HeapLangIn B]` (`TacticLemmas.lean:175-176`; section 6,
"Generality"). Iris-Lean makes this distinction: its pure tactics take any
`IrisGS_gen hlc Exp GF` and only `runTacticHeapWp` asks for `heapLangInst` (upstream l. 877). A
user who gives HeapLang another state interpretation (a second ghost heap, prophecies) loses
`wp_pures` here and keeps it there. Recommendation: state the nine generic lemmas for any
`[ProgramG B GF State Val]`, match `$inst` in `parseWp?`, and let `runTacticHeap` ask for
`heapLangProgramG`.

**7.2 (minor) Every tactic is written twice in one body, and the five atomic steps five times.**
The file has 18 matches on the kind and 19 arms `| .twp` (`grep -c`). In each heap tactic the two
arms restate the type of the continuation and pick `tac_gwp_X` or `tac_twp_X`
(`Tactics.lean:956-966`, and the same at 985-995, 1017-1027, 1043-1053, 1079-1090, 1100-1111,
1142-1154, 1190-1198, 1227-1235). Separately, `wp_store` (ll. 947-966) and `wp_xchg` (977-995)
differ in three tokens — the constructor of the redex, the law, the result `#()` or `v` — and
`wp_faa`, `wp_free` and the success branch of `cmpXchgStep` have the same body with another new
points-to; the two `cont` closures of allocation (ll. 1181-1189, 1218-1226) differ in the
hypothesis added. The lemma is generic (`tac_gwp_atomic` takes the law), the metaprogram is not.
Recommendation: one `atomicStep` taking the redex pattern, the new points-to, the result and the
two laws (about 130 lines become about 60); with 6.4(b), one arm instead of two everywhere.

**7.3 (minor) `assertRule` is an extended copy of a private function of Iris-Lean and edits the
elaborator's list of pending metavariables.** `Tactics.lean:600-612`:
```lean
  let pending := (← getThe Term.State).pendingMVars
  let val ← instantiateMVars (← elabTerm pmt.term none (mayPostpone := true))
  …
      match ← Term.getSyntheticMVarDecl? m with
      | some { kind := .tactic code ctx kind .., .. } => …
      | some { kind := .typeClass .., .. } => side := { side with insts := side.insts.push m }
  …
  modifyThe Term.State fun s =>
    { s with pendingMVars := s.pendingMVars.filter (!postponed.contains ·) }
```
and ll. 613-627 are the lines of `iHaveCore` (`Iris/ProofMode/Tactics/HaveCore.lean:69-98`). The
purpose is sound and tested (`Tests/HeapLang/ProofMode.lean:508-617`: an instance or a
`(h : φ := by tac)` argument of a rule is run after the rule has fixed the mask and the knowledge;
what fails becomes a goal after the main ones). The cost: the most delicate metaprogram of the
package depends on `Term.State.pendingMVars`, on the constructors of `SyntheticMVarKind`, and on a
copy of upstream text that will not follow upstream. Recommendation: in the fork, give `iHave` this
behaviour (an argument `postpone := true` returning the postponed goals), and call it.

**7.4 (minor) The refusal of `wp_apply` shows the last fallback, a goal the user did not write.**
Pinned at `Tests/HeapLang/ProofModeErrors.lean:90-93`:
```
error: wp_apply: cannot apply gwp β d J r g E hl(!#l) ?Ψ at a subexpression of hl((#1 + #2)):
  wp_apply: cannot apply gwp β d J r g E hl(!#l) ?Ψ to pwp β d J ⊥ E hl(#1) fun v =>
    gwp β d J r g E hl((v(&v) + #2)) Φ
```
The first line is good. The detail is the error of the third attempt (`pwp ⊥`, ll. 658-661) at the
innermost context, because `err` keeps the last (`Tactics.lean:647-648`); the informative one is
the first attempt, at the goal's own hypotheses and at the outermost context where the expression
has the rule's head. Recommendation: keep the first error at each context, or the one at the
context whose expression has the same head constructor as the rule's.

**7.5 (minor) Positional tests where the file otherwise uses Qq.** `Tactics.lean:839-841`:
```lean
  unless ty.isAppOfArity ``pointsTo 12 do return none
  unless ← isDefEq (ty.getArg! 9) l do return none
  return some (ty.getArg! 10)
```
(12 = the 9 implicit arguments of `pointsTo`, `Lib/Heap/Heap.lean:60-66`, and `l dq v`; correct
today.) Iris-Lean's lookup is `let ~q(pointsTo $l' $dq' (some $v)) := ty` (upstream l. 807). If
`pointsTo` gains an argument, this test fails silently and every heap tactic reports "cannot find
a points-to". Also `ruleConclusion` (ll. 571-573: `BIBase.wand 4`, `BIBase.forall 4`, `getArg! 3`)
and `trivialProof?` (ll. 669, 672). Recommendation: Qq patterns, as in the rest of the file.

**7.6 (nit) Messages.** (i) `wp_fork` is `first | wp_apply gwp_fork_guarded | wp_apply twp_fork`
(ll. 779-783): when it fails at a `gwp` goal the user reads the refusal of `twp_fork`. (ii) The
macros `wp_if` … `wp_match` fail as `wp_pure: no pure step in <e>` — neither the macro nor the
pattern is named (Iris-Lean: `Cannot find expression to evaluate`, no better). (iii) Not pinned by
any test (searched the texts in `NoStepIndex/Tests`): `is not a weakest precondition of HeapLang`
(the commonest mistake), `no <operation> in <e>` (the second commonest), `no progress`,
`is not a value`, `takes no step`, `is not one step`, `is not a pure step of HeapLang`,
`is not a proposition`, `is not an entailment`.

**7.7 (nit) Small things.** Dead code: `ex.isInterrupt || ex.isRuntime` at l. 705 (such
exceptions do not reach a `catch`), and `leaves goals` at l. 478 (`pureStep` calls
`iSolveSidecondition` with its default `failOnUnsolved := true`, so no goal is left; to verify,
V7.c). `pure_step` runs the proof-mode monad by hand,
`((pureStep e).run { tacName := `pure_step }).run {}` (l. 477). `withLocalDeclDQ `v` (l. 315) names
the bound value of every bind `v` (shown to the user in `fun v => …`; as Iris-Lean). About 55
helper definitions are public and used only here (public by the package's rule R8, see X.10); `isNoHyp` has a namesake with another
implementation in `Sig/Printing.lean:95`. Iris-Lean's trace classes (`wp_bind`, `wp_pure`,
`wp_apply`, `wp_heap`) have no counterpart: these tactics cannot be traced. `simpExp` finds the
simp set by the name `` `wp_expr_simp `` (as Iris-Lean).

### To verify with Lean

- V7.a (7.1): in `Tests/HeapLang/ProofMode.lean`, a `gwp` of HeapLang at a local
  `[ProgramG B GF Iris.HeapLang.State Val]` instead of `heapLangProgramG`, then `wp_pures`:
  expected refusal "is not a weakest precondition of HeapLang".
- V7.b (7.6): `example (Φ : Val → iProp B GF) : ⊢ gwp β d J r g E hl(#1 + #2) Φ := by wp_fork`
  — the message is expected to mention `twp`.
- V7.c (7.7): delete ll. 478 and the `|| ex.isInterrupt || ex.isRuntime` of l. 705; the tests
  must still pass.
- V7.d: `example (Φ : Val → iProp B GF) : ⊢ gwp β d J r g E hl(#1) Φ := by wp_expr_simp`
  — expected `wp_expr_simp: no progress` (Iris-Lean's succeeds); add to the guide's table if so.

### Good

- The goal is parsed once into a typed record (`Wp`, `WpGoal`) and rebuilt by `Wp.toExpr`; almost
  everything is Qq-typed, so a change of `gwp`'s signature breaks this file at compile time.
- `wp_bind` without an argument (the head redex, extended to the whole curried call) removes the
  commonest reason to write an expression pattern by hand.
- The refusal of a write at a fraction names the hypothesis and the fraction (ll. 866-869); the
  allocation distinguishes "not positive" from "not known positive" (ll. 1160-1168).
- `wp_apply`'s extensions each have a test and a stated reason: side conditions after the rule,
  rules for `pwp`, `True`/`emp` premises closed syntactically ("nothing is unfolded", l. 664).
- Every syntax has a docstring; the file says where its text is Iris-Lean's (ll. 11-12, 429).
- Reuse where it was possible: `findECtx`, `findECtxRev`, `fillQ`, `iApply`, `iHave`,
  `processWand`, `iSolveSidecondition`, `Hyps.removeG` are Iris-Lean's, not copies.

---

## 8. `HeapLang/Sig/Notation.lean` (376 lines)

### Purpose

The surface syntax of the interface `Sig`: Iris-Lean's own syntax for the masked update, the
weakest precondition, the triple and the invariant, re-targeted in the scope `Sig` to the words of
a signature `S` that is not written (a hole `sig%`: assigned by unification, else the one `S : Sig`
of the local context), plus the forms that Iris-Lean does not have: `[G]` on an update,
`WP[r, g]`, `WP[plain]`, `known(…)`, `known[G](…)`, the claim forms inside `known(…)`, and `↑P`
at an expected code.

The module docstring (ll. 6-30) is a table of every form and its meaning; I checked each row
against the macros and found it accurate.

### Inventory

| line | kind | name | what it does | verdict | why |
|---|---|---|---|---|---|
| 46 | syntax (global) | `sig%` (`sigHole`) | the signature of a form | keep | nit: internal, not scoped |
| 50 | syntax (global) | `sig_default% ident` (`sigDefault`) | the postponed default of a hole | keep | the metavariable travels as an identifier (as in 5.6) |
| 53 | def | `sigsOfContext` | the local variables whose type is syntactically `Sig` | keep | |
| 62 | term_elab | `elabSigDefault` | if the hole is unassigned when elaboration ends: the unique `S : Sig`, else one of three errors | keep | the errors say what to write |
| 83 | term_elab | `elabSigHole` | a natural metavariable `?S : Sig` and the postponed check | keep | |
| 93 | def | `codeLevel?` | the level `L` of a type `Code L` | remove | the same function as `Formula.Code.levelOf?` (finding 8.1) |
| 99 | def | `elabPropCode` | `P` as a proposition of the level `L`, then its code | move | nothing of `Sig` in it (8.1) |
| 107 | scoped term_elab on `coeNotation` | `elabCoeCode` | `↑P` at an expected code | move | nothing of `Sig` in it (8.1) |
| 118, 120, 122, 124 | scoped syntax ×4 | `\|={E₁,E₂}=>[G] P`, `\|={E}=>[G] P`, `P ={E₁,E₂}=∗[G] Q`, `P ={E}=∗[G] Q` | | keep | precedences are Iris-Lean's |
| 128 | scoped syntax | `WP[r, g] e @ G ; E {{ … }}` | | keep | |
| 131 | scoped syntax | `inv N p` | | keep; see 8.3 | makes `inv` a keyword in the scope |
| 135, 137 | scoped syntax | `known(t)`, `known[G](t)` | | keep | |
| 140, 143, 145 | scoped syntax ×3 (unnamed) | `WP e [{ … }] at n`; `{{ p }} e {{ v, q }}`; `[{ p }] e [{ v, q }] at n` | claim forms, as terms | restate | finding 8.2 |
| 149 | scoped syntax | `WP[plain] e @ G ; E {{ … }}` | | keep | |
| 153-159 | scoped macro_rules (6 rules) | the updates | `Sig.fupd sig% …` | keep | |
| 161-170 | scoped macro_rules (8 rules) | the updates at `G` | `Sig.fupdAt sig% G …` | keep | |
| 177 | meta def | `parseWpArgs` | `e`, optional `G`, mask (default `⊤`); refuses `?` | keep | (b) of Iris-Lean's `parseWpExpr`: the slot of the stuckness is the knowledge |
| 183-206 | scoped macro_rules (3 rules) | `WP`, `WP[r, g]`, `WP[plain]` | `Sig.wp`/`wpAt`/`twp`/`twpAt`; `Sig.gwpAt`; `Formula.Theory.wp`/`wpAt (Sig.theory sig%)` | keep | nit: the plain one has no word in `Sig` |
| 212 | meta def | `tripleBinders` | binders of the postcondition | remove after upstream is public | (a) copy of the private `transformTexanBinders` (`Iris/BI/WeakestPre.lean:113-120`) |
| 222 | meta def | `tripleCont` | `∀ xs, Q -∗ Φ w` | keep | (b) of the `k` of `parseTexanTriple` |
| 229-244 | scoped macro_rules (2 rules) | the triples | `∀ {G} {r g}, ⊢ ∀ Φ, P -∗ k -∗ Sig.gwpAt _ G r g E e Φ`; total: `∀ {G}, ⊢ … Sig.twpAt _ G …` | keep; see 8.4 | (b): no `▷` before `k` |
| 248-262 | scoped macro_rules (2 rules) | the triples in `iprop(…)` | `□ ∀ Φ, P -∗ k -∗ Sig.wpAt sig% G …`; `G` must be written | keep | |
| 267 | syntax (global) | `inv_or_code%` (`invOrCode`) | | keep | |
| 269 | scoped macro_rules | `inv N p` | to `inv_or_code% N p` | keep | |
| 276 | meta def | `parseClaimPost` | `{{ v, q }}` to `fun v => code(q)`; `{{ p }}` to `p` | keep | |
| 286 | meta def | `parseClaim` | the six claim forms, else the term itself | keep | four precise refusals |
| 317, 319 | syntax (global) | `known_claim%`, `known_at%` | | keep | |
| 321-326 | scoped macro_rules (2 rules) | refusal of a claim form outside `known(…)` | | keep | the third form has none (8.2) |
| 328-330 | scoped macro_rules (2 rules) | `known(t)`, `known[G](t)` | | keep | |
| 338 | term_elab | `elabKnownClaim` | at an expected code `Code.ofClaim c`, else `Sig.known sig% c` | keep | |
| 352 | term_elab | `elabInvOrCode` | at an expected code `Code.inv code(p) (nclose N)`, else `Sig.inv sig% N code(p)` | keep | |
| 366 | term_elab | `elabKnownAtClaim` | `(G : Sig.Know sig%) c` | keep | |

Against Iris-Lean (`Iris/BI/Updates.lean:73-98`, `Iris/BI/WeakestPre.lean:48-158`): the *grammar*
is reused, not copied — `wpExpr`, `wpPostcond`, `texanPrecond`, `totalTexanPrecond`, and the syntax
nodes of `WP`, the triples and the updates are Iris-Lean's, and the package only adds scoped
`macro_rules`, which are tried first. Copied: `tripleBinders` (7 lines). Adapted: `parseWpArgs`,
`tripleCont` and the four triple rules (about 45 lines). Could Iris-Lean's macros have been kept
and its notation classes instantiated? No: `FUpd.fupd : CoPset → CoPset → PROP → PROP` and
`Wp.wp : A → CoPset → Expr → (Val → PROP) → PROP` fix the type of masks to `CoPset`
(`Updates.lean:68-69`, `WeakestPre.lean:41-42`), the package's masks are `NSet Name`, and the
signature is not a function of the type of propositions (`S.iProp` is `iProp S.B S.GF`), so an
instance could not find it. The hole `sig%` is the package's answer and it is a reasonable one.

### Findings

**8.1 (minor) Three declarations of the general layer are in the `Sig` file, one of them a
duplicate.** `Sig/Notation.lean:93-95`:
```lean
def codeLevel? (ty : Expr) : MetaM (Option Expr) := do
  let ty ← whnfR (← instantiateMVars ty)
  if ty.isAppOf ``Formula.Code then return some ty.appArg! else return none
```
and `ProofMode/CodeNotation.lean:168-170`, which this file imports and whose namespace it opens:
```lean
def levelOf? (ty : Expr) : MetaM (Option Expr) := do
  let ty ← whnfR (← instantiateMVars ty)
  if ty.isAppOfArity ``Code 10 then return some ty.appArg! else return none
```
with the same docstring. `elabPropCode` (l. 99) and `elabCoeCode` (l. 107) — `↑P` at an expected
`Code L` — mention no signature: they work at any level `L`, and a user of the general layer
(`Formula` without HeapLang) does not get them. The scope question "anything general stuck in the
`Sig` file": these three. Recommendation: delete `codeLevel?`; move the other two to
`ProofMode/CodeNotation.lean` (scoped in `Formula`, or registered in both scopes by
`attribute [scoped term_elab coeNotation]`). In the other direction, the code branches of
`elabInvOrCode` and `elabKnownClaim` (`Formula.Code.inv code(p) (nclose N)`, `Formula.Code.ofClaim c`)
are the only notation for the code of an invariant and of a claim: the general `code(…)` has no
form for either. That is acceptable (the term forms `inv`, `known` are the interface's), but the
general layer's documentation should say that these two nodes are written by their constructors
there.

**8.2 (minor) The claim forms are term syntaxes that exist only to be consumed by `known(…)`.**
`Sig/Notation.lean:140-145`:
```lean
scoped syntax "WP " Iris.wpExpr ppSpace wpPostcond " at " term : term
scoped syntax texanPrecond ppSpace Iris.wpExpr ppSpace wpPostcond : term
scoped syntax totalTexanPrecond ppSpace Iris.wpExpr ppSpace wpPostcond " at " term : term
```
`known(` takes a `term` (l. 135), so `parseClaim` (ll. 286-314) inspects the syntax of that term,
and each claim form had to become a term. Consequences: (i) in the scope, `{{ p }} e {{ v, q }}`
and `… at n` parse as terms anywhere, and two macros exist only to refuse them (ll. 321-326); the
third form, `WP e [{ v, q }] at n`, has no refusal, so outside `known(…)` the user gets Lean's
"elaboration function for '…' has not been implemented" with the generated name of an unnamed
syntax (to verify, V8.a); (ii) the same text reads differently by position: `WP e {{ v, q }}` is a
proposition, and inside `known(…)` a call claim whose `q` is a code. The second is documented
(module docstring, ll. 22-28) and is the intended economy; the first is an artefact.
Recommendation: a syntax category for what `known(…)` takes — the six forms and `term` as the
last alternative — with `parseClaim` as `macro_rules` on it. The three term syntaxes and the
refusal macros go, and a user's own claim form becomes one `syntax` and one rule (today: a term
macro that produces the claim, which works because of the fallback `| _ => return t`, l. 314).
At least: add the third refusal and name the three syntaxes.

**8.3 (minor) `inv` is a keyword wherever the scope is open.** `Sig/Notation.lean:131`:
```lean
scoped syntax:lead "inv " term:max ppSpace term:max : term
```
Iris-Lean has no such token (`inv N P` there is the application of a definition). Under
`open scoped Sig` an identifier `inv` — a hypothesis, a local definition, a field written `(inv)` —
no longer parses (to verify, V8.b). The reason for the token is good (the body is read as
`code(…)`, and the signature is not written). Recommendation: say it in the usage guide where the
form is introduced; no change needed.

**8.4 (minor, to verify) The binders that a triple introduces cannot be named by its user.**
`Sig/Notation.lean:236`:
```lean
      `(∀ {G : Sig.Know sig%} {r g}, ⊢ ∀ $Φ:ident, $P -∗ $k -∗ Sig.gwpAt _ G r g $E $e $Φ)
```
`G`, `r`, `g` are written in a quotation, so they carry the macro's scope: the lemma's implicit
arguments are `G✝`, `r✝`, `g✝`, and `spec (G := G₀)` should be refused. Signs that this is so:
`wp_start` renames the introduced knowledge to `G` itself (`Sig/Triple.lean:119-121`), and no file
passes `(G := …)`, `(r := …)` or `(g := …)` to a lemma stated as a triple (searched
`Examples`, `HeapLang/Lib`, `Tests/Interface`; the three hits are lemmas stated without the
notation). When the knowledge matters, the user writes `@ G ; E` with their own `G` (l. 237),
which is documented; `r`, `g` have no such form. Recommendation: verify (V8.c); if confirmed,
either generate the three names unhygienically on purpose and document them as the triple's
argument names, or state in the docstring of the triple that they are found by unification only.

**8.5 (nit) Small things.** `let Φ : Lean.Ident := ⟨(← `(Φ)).raw⟩` four times (ll. 232, 240,
253, 260). Raw positions `stx[1]`, `stx[2]` in the four elaborators (ll. 63, 111, 340, 354-355,
367-368) where a quotation pattern would name the parts (as 5.4). The five internal syntaxes
`sig%`, `sig_default%`, `inv_or_code%`, `known_claim%`, `known_at%` are global tokens for every
importer. Iris-Lean's macros attach the source span of the notation to the constant
(`wrapIpropSpan`, `Updates.lean:79-86`) so that hover on `|={E}=>` shows `FUpd.fupd`; the scoped
rules here do not, so hover on the interface's forms shows nothing. `WP[plain]` expands to
`Formula.Theory.wp (Sig.theory sig%)`, the one form of the table with no word in `Sig`.
`open Iris.HeapLang (Exp Val)` (l. 37) looks unused.

### To verify with Lean

In a file with `open scoped Sig` and `variable {S : Sig}`:
- V8.a (8.2): `example (e : Exp) (n : Nat) : S.iProp := WP e [{ v, True }] at n` — expected:
  "elaboration function for … has not been implemented"; compare
  `example (e : Exp) : S.iProp := {{ True }} e {{ v, True }}`, which has the written refusal.
- V8.b (8.3): `example (inv : Nat) : inv = inv := rfl` — expected: a parse error.
- V8.c (8.4): for a lemma `spec` stated `{{ P }} e {{ v, RET v; Q }}` and a `G₀ : S.Know`:
  `#check spec (G := G₀)` — expected: "invalid argument name 'G'"; `#check @spec` shows the names.
- V8.d (8.1): replace the three uses of `codeLevel?` by `Code.levelOf?` and delete it.

### Good

- The grammar is Iris-Lean's own, re-read by scoped macros: a reader who knows Iris reads the
  statements at once, and nothing of the grammar is copied.
- `sig%` gives the interface statements without `S.` on every word, and the three errors of
  `elabSigDefault` (ll. 70-77) each say what to write.
- Expected-type dispatch (`inv_or_code%`, `known_claim%`) lets one written form be the proposition
  or its code. It is also the working way to extend `code(…)`: a term whose elaborator returns a
  code when a code is expected is accepted as a leaf, with no change to `code(…)` itself. This
  answers part of finding 5.7 and deserves a sentence in the documentation of `code(…)`.
- `parseClaim`'s refusals are specific ("a total call claim has a measure: `… [{ … }] at n`").

---

## 9. `HeapLang/Sig/Printing.lean` (655 lines)

### Purpose

The delaborators that print a goal at a signature `S` in the notation of `Sig/Notation.lean`,
"whatever spelling the rules and the tactics leave" (l. 8). Each notion — masked update, weakest
precondition, total one, invariant, knowledge, the types — has up to four spellings in a goal: the
model's constant at the parameters of `S` (`gwp S.bound (S.level.dec G) (S.callsAt G) …`), the
level's word (`Level.gwpAt`), the theory's word (`Theory.wpAt`), and the word of `S`
(`S.gwpAt`), each an `abbrev` of the one before; the file recognises all of them.

The module docstring (ll. 5-25) states this and gives a table of what is printed for which terms.
I checked each of its ten rows against the delaborators: accurate. The condition is stated
("a form prints so when its bound and decoder are those of one signature; the knowledge is printed
when it is not what is known, the hypotheses when one is not `⊥`, the mask when it is not `⊤`").

### Inventory

33 delaborators are registered (`grep -c "scoped delab"`), all scoped in `Sig`; the other 30
declarations are their helpers. Of the helpers only `isFullMask` is used outside the file
(`Sig/Triple.lean`); all are public.

| line | kind | name | what it does | verdict | why |
|---|---|---|---|---|---|
| 40, 48, 55, 65 | def | `sigOfLevel?`, `sigOfBound?`, `sigOfDec?`, `sigOfTheory?` | the signature of a level, a bound, a decoder (with the path to its knowledge), a theory; also of the unfoldings `Sig.levelOf S.ExtRes …`, `Sig.theoryOf S.ExtRes …` | keep | syntactic, by arity (1, 8, 10, 11, 8, 11, 9); the unfoldings are recognised by their first argument only (9.5) |
| 74 | def | `isKnownOf` | `G` is `S.known` or `Theory.known` at the theory of `S` | keep | |
| 79, 83, 88, 95 | def | `isFullMask`, `isEmptySpec`, `isCallsAt`, `isNoHyp` | `⊤`/`NSet.univ`; `∅`; `S.callsAt G` or `callsRelative L ∅ G`; `noHyp` | keep | `isNoHyp` shares its name with `HeapLangTactics.isNoHyp` |
| 99, 104, 108 | def | `delabAtWith`, `delabAt`, `getAt` | delaborate / read the subterm at a path of argument indices | keep | |
| 115 | def | `mkSigWord` | `S.w`, or `Sig.w S` when `S` is not a name | keep | |
| 121, 127 | def | `delabTheorySig`, `delabLevelSig` | `S` for `S.theory` / `S.level` and their unfoldings | keep | |
| 133 | def | `postInner` | `v, Q` from a printed `fun v => Q` | keep | falls back to the term |
| 143, 153, 170, 177 | def | `mkFupd`, `mkWp`, `mkLevelGwpAt`, `mkPlainWp` | the four printed forms from their parts | keep | well factored |
| 165 | def | `delabHyp` | `⊥` for `noHyp` | keep | |
| 186 | def | `delabKnow?` | the knowledge of a decoder, `none` if it is what is known | keep | |
| 196, 207, 217, 228 | delab | `delabFupd` (`app.NoStepIndex.fupd`, 13 args), `delabFupdAt` (`Sig.fupdAt`, 5), `delabLevelFupdAt` (`Level.fupdAt`, 15), `delabSigFupd` (`Sig.fupd`, 4) | the update | keep | four spellings |
| 237 | delab at `app.Iris.BI.BIBase.wand` | `delabWandFupdAt` | `P ={E₁,E₂}=∗[G] Q` | restate | finding 9.1 |
| 249 | def | `delabModelWp` | `gwp`/`pwp`/`twp` at a signature: the notation, `WP[plain]`, or the level's word | keep | indices computed from `i := 12` |
| 285, 291, 297 | delab | `delabGwp` (20), `delabPwp` (19), `delabTwp` (17) | the model's constants | keep | |
| 303 | def | `delabWord` | a word from the indices of its knowledge, hypotheses, mask | keep | the generic part |
| 318, 325, 332, 339, 346 | delab | `delabGwpAt` (7), `delabWpAt` (5), `delabWp` (4), `delabTwpAt` (5), `delabSigTwp` (4) | the words of `S` | merge | five wrappers of one line of content each (9.2) |
| 354, 372, 384, 394, 402 | delab | `delabLevelGwpAt` (22), `delabTheoryWpAt` (23), `delabTheoryWp` (22), `delabLevelTwpAt` (19), `delabTheoryTwp` (19) | the level's and the theory's words | merge | (9.2) |
| 410 | delab | `delabUniv` | `NSet.univ` as `⊤` | move | about the general `NSet`, not `Sig` (nit) |
| 417, 422 | def | `delabInvArg`, `mkInv` | `inv N P` from a code and `↑N` | keep | fails unless the set is `nclose N` |
| 432, 441, 449 | delab | `delabHandle` (`Code.handle`, 13), `delabCodeInv` (`Code.inv`, 15), `delabSigInv` (`Sig.inv`, 3) | the invariant | keep | |
| 458 | def | `delabClaimPost` | `v, q` of a family of codes | keep | |
| 469 | def | `isTruePre` | the precondition is the native code of `True` | restate | looks at the head of a proof term, `fits_true` (9.5) |
| 475 | def | `delabClaim` | the five claim forms, as words of `S` and as `Claim.inject (Code.…Claim …)`; else the term | keep | 57 lines; the two families are the same code at other indices |
| 536, 543, 553 | delab | `delabKnown` (`Sig.known`, 2), `delabTheoryKnown` (`Theory.known`, 11 or 12), `delabOfClaim` (`Code.ofClaim`, 11) | `known(c)`, `S.known` | keep; fix 9.4 | |
| 562 | delab at `app` | `delabKnowAt` | `known[G](c)` for a variable `G : S.Know` applied to a claim | keep | the generic key is the only hook for a variable head; its guard is cheap |
| 574 | def | `delabLevelWord` | `S.w` for a type of the level of `S` | keep | |
| 582, 586, 590, 594 | delab | `delabCode`, `delabLevelKnow`, `delabLevelClaim`, `delabLevelBound` | `S.Code`, `S.Know`, `S.Claim`, `S.bound` | keep | one line each: the table style the WP wrappers could have |
| 599 | delab | `delabHeapSig` | `heapSig (ExtRes := R)`: explicit arguments at their defaults not printed | keep | reads the constant's type: no arity written (the model for 9.2) |
| 619 | def | `sigOfBaseGF?` | the signature of a base and a ghost constructor | keep | |
| 636, 644 | delab | `delabIProp` (`IProp`, 6), `delabIProp'` (`iProp`, 4) | `S.iProp` | keep | |

### Answers to the scope questions on the delaborators

- **What is printed, for which terms**: the table of the module docstring is complete and right.
- **Partial application**: every delaborator but one tests the exact number of arguments first and
  fails otherwise, so a partial application prints as Lean prints it. The exception is
  `delabTheoryKnown` (9.4).
- **Metavariables**: the recognisers are syntactic (`isAppOfArity`, `==`), with no `whnf` and no
  instantiation beyond what the pretty printer does. An unassigned bound or decoder is not
  recognised and the term prints raw, with its eight explicit arguments: safe, unreadable.
- **`pp.explicit`**: not honoured (9.3). `pp.notation false` is (`whenPPOption getPPNotation`).
- **Is 655 lines justified?** For what the file is asked to do, mostly yes: it is systematic, the
  builders (`mkWp`, `mkFupd`, `delabWord`, `delabModelWp`, `delabClaim`) are shared, and the
  per-constant delaborators are 5-7 lines. The size is the product *notions × spellings*
  (4 updates, 13 weakest preconditions, 3 invariants, 4 knowledges, 6 types), and the spellings
  exist because the words of `Sig`, `Level` and `Theory` are layered abbreviations that the proof
  mode and the tactics unfold (`Tactics.lean:78-82` rebuilds every goal at `gwp`). About 100 lines
  could go by a table (9.2). More would need fewer spellings in goals (cross-file X.3).
- **Table- or attribute-driven, user-extensible?** Half-way there: `delabWord S total gIdx rIdx
  eIdx` is already the generic delaborator and each wrapper is a row written as a definition. The
  rows could be data (9.2). Extension by a user is by ordinary Lean delaborators: a claim form of
  their own prints inside `known(…)` through the fallback `delab` of `delabClaim` (l. 531); nothing
  package-specific is needed, and nothing says so.

### Findings

**9.1 (minor; visible effect to verify) Every wand is delaborated twice, so printing is
exponential in the nesting of wands.** `Sig/Printing.lean:236-243`:
```lean
@[scoped delab app.Iris.BI.BIBase.wand]
def delabWandFupdAt : Delab := whenPPOption getPPNotation do
  guard ((← getExpr).getAppNumArgs == 4)
  let P ← unpackIprop (← withNaryArg 2 delab)
  match ← withNaryArg 3 delab with
  | `(iprop(|={$E₁,$E₂}=>[$G] $Q)) => `(iprop($P ={$E₁,$E₂}=∗[$G] $Q))
  | `(iprop(|={$E}=>[$G] $Q)) => `(iprop($P ={$E}=∗[$G] $Q))
  | _ => failure
```
In the scope this is tried first at every `P -∗ Q`. It prints both sides, and unless the right side
came out as an update at a knowledge — almost never — it fails, and Lean's application delaborator
prints both sides again. In `P₁ -∗ P₂ -∗ … -∗ Pₙ -∗ Q` the tail is printed twice at each level:
`2ⁿ` times for the innermost. The delaborator's step counter is not reset on failure, so the work
also counts against `pp.maxSteps` (5000): I expect `⋯` in a goal with about ten nested wands, and
a slower Infoview before that. The package's own statements nest at most three or four (searched
`-∗` per line in `Examples`, `HeapLang/Lib`, `Tests/Interface`), which is why it does not show.
All other delaborators of the file, and those of `Sig/Triple.lean:225-238` on `forallE`,
`EmpValid` and `intuitionistically`, test the expression before printing anything; this is the
only one that prints first. Iris-Lean prints the same form at what is known by a rule on the
*printed* arguments, which costs nothing when it does not match (`Iris/BI/Updates.lean:96-98`):
```lean
delab_rule BIBase.wand
  | `($_ $P iprop(|={$E₁,$E₂}=> $Q)) => do `(iprop($(← unpackIprop P) ={$E₁,$E₂}=∗ $Q))
```
Recommendation: the same two rules with `[$G]` (an `app_unexpander` on `BIBase.wand`), in place of
ll. 234-243.

**9.2 (minor) 66 tests of arity and 224 written positions, none checked by the compiler.**
Counted with `grep` (`isAppOfArity`/`getAppNumArgs`: 66 lines; numeric arities and indices: 224).
Typical, `Sig/Printing.lean:354-359`:
```lean
  guard (e.getAppNumArgs == 22)
  let some S := sigOfLevel? (e.getArg! 13) | failure
  if isCallsAt S (e.getArg! 15) (e.getArg! 16) then
    delabWord S false (some 15) (some 17) 19
```
When a definition of the model gains an implicit argument, nothing fails to compile: the guard
fails at run time and the goal prints raw. The net is `Tests/Interface/Printing.lean` (1,407
lines), which pins the output — it works, but the same numbers are also in
`ProofMode/CodeNotation.lean` (finding 5.3), `Sig/Triple.lean` and `Tactics.lean:839-841`, so one
change of signature is repaired in four files by hand. Two ways to shrink the surface, both
already used once in this file: (i) read the arity and the explicit positions from the constant's
type, as `delabHeapSig` does (ll. 602-610), and address the arguments from the end (the last
eight of `gwp` are `β d J r g E e Φ` whatever is implicit); (ii) for the nine words of `S`, whose
arguments are all explicit (`Sig.fupd`, `fupdAt`, `gwpAt`, `wpAt`, `wp`, `twpAt`, `twp`, `inv`,
`known`), rules on the printed application (Iris-Lean's `delab_rule`), which need no number and
which Lean switches off under `pp.explicit` by itself. With either, the thirteen wrappers of
ll. 283-406 become one table of rows (constant, positions of signature, knowledge, calls,
hypotheses, mask, total or not) and one generic delaborator: about 100 lines less.

**9.3 (minor) `pp.explicit` is not honoured here, and is in the other printing file.**
`ProofMode/CodeNotation.lean:405-408`:
```lean
def whenNotation (d : Delab) : Delab :=
  whenPPOption getPPNotation do
    guard !(← getPPOption getPPExplicit)
    d
```
is used by every delaborator of `code(…)` and by none of this file, which uses
`whenPPOption getPPNotation` 33 times. A user who sets `pp.explicit true` to see why two goals
that print alike do not unify — the bound, the decoder, the instance are exactly what this
notation hides — still gets `WP e {{ Φ }}`; the way out is `pp.notation false`, which also turns
`∗` and `-∗` into applications. No test sets either option (searched `pp.explicit`, `pp.notation`,
`pp.all` in `NoStepIndex`: no hit). Recommendation: use `Code.whenNotation` here (move it next to
the general helpers), and pin one case of each option.

**9.4 (minor, to verify) `delabTheoryKnown` reads an argument before it tests the arity.**
`Sig/Printing.lean:543-549`:
```lean
def delabTheoryKnown : Delab := whenPPOption getPPNotation do
  let e ← getExpr
  guard (sigOfTheory? (e.getArg! 10)).isSome
  match e.getAppNumArgs with
  | 11 => mkSigWord (← withNaryArg 10 delabTheorySig) `known
  | 12 => `(known($(← withNaryArg 11 delabClaim)))
  | _ => failure
```
`Expr.getArg! e 10` is `getRevArg! e (n - 10 - 1)` with truncated subtraction: with fewer than 11
arguments it returns the last argument, and at the bare constant `@Formula.Theory.known` (key
`app.NoStepIndex.Formula.Theory.known` too) `getRevArg!` panics ("invalid index"). The result is
still a failed guard, so the output is right, but a `PANIC` line is written each time the constant
is printed alone. Every other delaborator of the file tests the arity first. Recommendation: move
the guard into the two arms.

**9.5 (nit) Small things.** (i) `isTruePre` (ll. 469-471) decides between `WP e {{ q }}` and
`{{ True }} e {{ q }}` by whether the last argument of `Code.native`, a proof, is headed by
`fits_true`: proofs are not canonical; both outputs are correct readings, so the worst case is the
longer form. (ii) `sigOfLevel?`, `sigOfTheory?` take `Sig.levelOf S.ExtRes …` for the level of `S`
by its first argument alone (ll. 42-44, 67-69); the other seven are not compared. (iii) A `gwp`
against another call specification prints as `S.level.gwpAt G J r g E e Φ` (`mkLevelGwpAt`), an
application of a constant that is not in the term: `unfold`/`rw` by that name will not find it.
(iv) `delabUniv` (l. 409) is about the general `NSet` and lives in the `Sig` scope. (v) `inv N P`
is printed only when the set of names is `nclose N` (`mkInv`, ll. 425-426): an invariant at
another set prints raw; right, and not said in the table.

### To verify with Lean

In a file with `open scoped Sig`, `variable {S : Sig} (P : S.iProp)`:
- V9.a (9.1): `example : ⊢ P -∗ P -∗ P -∗ P -∗ P -∗ P -∗ P -∗ P -∗ P -∗ P -∗ P -∗ P -∗ P := by
  trace_state; sorry` — expected: `⋯` in the printed goal or a visible delay; the same without
  `open scoped Sig` prints at once. Then replace ll. 234-243 by the two `delab_rule`/unexpander
  rules and rebuild `Tests/Interface/Printing.lean`.
- V9.b (9.3): `set_option pp.explicit true in #check (S.wp ⊤ e Φ)` — expected: still
  `WP e {{ Φ }}`.
- V9.c (9.4): `#check @Formula.Theory.known` under `open scoped Sig` — expected: a `PANIC at
  Lean.Expr.getRevArg!` line on stderr.
- V9.d (9.5 ii): not needed unless the recognisers are changed.

### Good

- The docstring table is a specification of the printing, and it is true.
- Fail-fast everywhere but in 9.1: the expression is tested before anything is printed, so a
  delaborator that does not apply costs a few comparisons.
- The condition "bound and decoder of one signature" (`guard (S == S')`, ll. 201, 254) keeps a
  mixed term from being printed as a form of `S`.
- What is hidden is exactly what the notation re-supplies when read back (`S.known`, `⊥`, `⊤`),
  so the printed form elaborates to the term (with one `S` in the context).
- `delabHeapSig` shows the robust technique (the constant's type drives the printing).

---

# Answers to the scope questions that span files

### Q1. Copy, adaptation or new — and how much text is duplicated from Iris-Lean

Line counts are estimates made by comparing the blocks named in each section; the last column
includes headers, docstrings and blank lines.

| file | lines | (a) Iris-Lean's text | (b) adapted (same skeleton) | (c) new |
|---|---|---|---|---|
| `ProofMode/Namespaces.lean` | 119 | 0 | the five transported lemmas, one line each over Iris-Lean's | `nclose`, `InfiniteNames.nclose`, `solve_ndisj` |
| `ProofMode/Invariants.lean` | 77 | about 12 lines of proof script | the 3 instances (`intoInv_inv`, `intoAcc_inv` without `▷`) | - |
| `ProofMode/Codes.lean` | 50 | 0 | the 2 instances | - |
| `ProofMode/Cofix.lean` | 253 | about 26 (elaborator of `iloeb`, skeleton of `iLoebCore`) | - | about 195 (`IntoCofix`, `tac_gwp_cofix`, `wpCofixStep`) |
| `ProofMode/CodeNotation.lean` | 513 | 0 | 0 | all (`code(…)`) |
| `HeapLang/TacticLemmas.lean` | 448 | about 66 (26 `subst_*`, 2 simprocs) + 5 attribute entries | about 180 (`tac_gwp_*`, `tac_twp_*`) | about 110 (the `omega` simproc, `pureExec_binop`, the guarded bind, the `pwp` lemmas, fork, `pure_step`) |
| `HeapLang/Tactics.lean` | 1,245 | about 90 | about 830 | about 330 |
| `HeapLang/Sig/Notation.lean` | 376 | 7 (`tripleBinders`) | about 45 (WP and triple macros) | the rest (`sig%`, `[G]`, `WP[r, g]`, `WP[plain]`, `known(…)`, `inv`) |
| `HeapLang/Sig/Printing.lean` | 655 | 0 | 0 | all |
| total | 3,736 | **about 200 (5 %)** | about 1,150 | about 2,400 |

Reuse without change was not possible for the tactics (section 7, "Against Iris-Lean") nor for the
notation classes (section 8). What *is* reused unchanged is substantial and should be said in the
package's favour: Iris-Lean's whole proof mode, `iinv` (through five instances), `findECtx`,
`fillQ`, `iApply`, `iHave`, `iSolveSidecondition`, the `PureExec` instances, the grammar of `WP`,
of the triples and of the updates.

### Q2. The tactics: syntax, goals, effect, failure, documentation

`solve_ndisj`: section 1. `iinv` (Iris-Lean's tactic on the package's instances): sections 2, 3.
`wp_cofix`: section 4. All `wp_*` tactics and `pure_step`: the table of section 7. `wp_start` is in
`HeapLang/Sig/Triple.lean:103-128`, outside my nine files (see "For the lead").
Every tactic of my scope has a docstring on its syntax. The user-facing table of the usage guide
(§11) is not accurate for four entries (cross-file X.6).

Predictability in one line each: `solve_ndisj` — closed rule set, refuses metavariables (good);
`iinv` — Iris-Lean's, side conditions through `trivial`, which the package extends only inside its
own namespace (1.1); `wp_cofix` — one closed instance search (good), one message for four causes
(4.1); the step tactics — a closed, named simp set, but with a simproc that reads the whole local
context (6.1), and side conditions through Iris-Lean's open `simp [*]` (parity); `wp_apply` — the
order of the goals it leaves is fixed and documented, its refusal shows the last fallback (7.4).

### Q3. `code(…)`

Grammar, how a connective finds its code, the split by layer: section 5 ("Grammar") and finding
8.1. What a user sees for a connective with no code: `code_prop%` reports "a code has no `∧`, and
the form is not a proposition of the level of the codes" (pinned,
`Tests/Interface/Codes.lean:941, 955`) — good. How a user adds a node: three ways, none
documented as such: (1) a term of type `Code L` is a leaf; (2) a `HasCode` instance on the
proposition; (3) a term whose elaborator returns a code when a code is expected, which is how
`inv N p` and `known(c)` enter (section 8, "Good"); a new *connective* needs a `macro_rules` on
`code(` and cannot keep the print/read round trip (finding 5.7).

### Q4. The delaborators

Section 9 for `Sig/Printing.lean`; findings 5.3, 5.8 for those of `code(…)`. Three more are in
`Sig/Triple.lean:225-238` (on `forallE`, `BIBase.EmpValid`, `BIBase.intuitionistically`): they
test the expression before printing, so they are cheap; I did not review that file line by line.

### Q5. Is `ProofMode/` only notation, instances and tactics of the general layer?

Nothing in it is HeapLang-specific (two messages of `CodeNotation.lean` use the words `S.Code`,
`S.iProp`: 5.5). No file of `Model/` or `ProgramLogic/` imports it (searched the imports): it is
off the path of the general theory, as the README says. One half-exception:
`ProofMode/Namespaces.lean:26-69` is mathematics (a definition, five lemmas, an instance), and the
definition `nclose` is used by a definition of the interface (`Sig.inv`,
`HeapLang/Sig/Invariants.lean:33`, which imports the file): so the HeapLang interface's path goes
through `ProofMode/` for one definition (finding 1.5). In the other direction, general things
that are in `HeapLang/`: findings 6.6, 8.1, 9.5 (iv), and the nine language-generic tactic
lemmas (section 6, "Generality").

### Q6. `HeapLang/TacticLemmas.lean`, lemma by lemma

The inventory of section 6: generality, uses (each `tac_*` lemma is used by 1 to 5 tactic bodies of
`Tactics.lean`; two are also named in tests; none is used elsewhere), and the three that are not
tactic lemmas (`gwp_fork_guarded`, a law; `pure_step_app2`, used by one test;
`entails_wand_sep_of_split`, a fact about any BI). Duplicates of a law in another shape: two —
`gwp_fork_guarded` (l. 320) is the case `ctx := id` of `gwp_fork_ctx` (`HeapLang/Laws.lean:315`),
and `tac_gwp_bind_guarded` (l. 221) spends seven lines turning `gwp_bind_guarded` from the wand
shape into the postcondition shape (6.4). The others wrap the laws (`h.trans gwp_bind`,
`gwp_alloc`, …) and add the split of the context; the remaining duplication is internal
(`gwp`/`twp` twins, 6.4).

### Q7. Code quality of the metaprograms

- `unsafe`, `sorry`, `axiom`: none in the nine files (searched the three words; the one hit is a
  comment, `CodeNotation.lean:355`, on the elaborator's own error recovery).
- `partial`: five — `reduceProj`, `headRedex?`, `ruleConclusion`, `wpPuresUntil`
  (`Tactics.lean:89, 349, 569, 692`), `renameBinders` (`Cofix.lean:146`); each recurses on
  something that is not a subterm; acceptable. (`Sig/Triple.lean`, outside my scope, has three
  more.)
- Names matched as strings or by position: the simp set looked up as `` `wp_expr_simp ``
  (`Tactics.lean:177-185`, as Iris-Lean); syntax kinds by name in `isCodeForm`
  (`CodeNotation.lean:375-384`); the head of a proof term (`fits_true`, `Printing.lean:471`);
  positional arities: 17 tests in `CodeNotation.lean` (5.3), 10 lines in `Tactics.lean` (7.5),
  66 tests and 224 written positions in `Printing.lean` (9.2).
- Hygiene: generated accessible names `g'`, `hg` (4.3); the triple's `G r g` are hygienic, hence
  unnameable (8.4); metavariables passed as identifiers twice (5.6, section 8).
- Metaprograms that re-implement what the proof mode has: `wpCofixCore` and the elaborator of
  `wp_cofix` (private `iLoebCore`, 4.2), `assertRule` (private `iHaveCore`, 7.3), `tripleBinders`
  (private `transformTexanBinders`, section 8). All three because the original is private.
- Broad `catch`: `CodeNotation.lean:256, 292` (5.2, 5.1: the error caught decides what the syntax
  means); `Tactics.lean:542, 647, 704, 792` (by design: what fails becomes a goal or the next
  attempt; l. 792 replaces any error of `wp_pures` by "not a weakest precondition").
- Dead branches: `Cofix.lean:217` (4.4), `Tactics.lean:478, 705` (7.7).
- Unused: `nclose_root` (1.3); `pure_step_app2` outside one test (6.6). I found no legacy code:
  no commented-out block, no declaration kept for an older design.

# Cross-file findings

**X.1 (minor) About 200 lines in five files are Iris-Lean's text, nearly always for the same
reason (the original is private, or sits in a module that loads the step-indexed weakest
precondition), and the pinned Iris-Lean is the owner's fork.** `Cofix.lean:205-247` (private `iLoebCore` and the
elaborator of `iloeb`), `TacticLemmas.lean:39-94, 133-136` (the simp set is in a module that loads
the step-indexed weakest precondition), `Tactics.lean` — `simpExp` (l. 177), `findAnyPureExec`
(l. 377), `wp_pure`/`wp_pures` (ll. 416-435), `recStep` (l. 439), the fifteen macros
(ll. 485-513), the shared lines of `assertRule` (ll. 613-627, private `iHaveCore`) and the smaller
pieces listed in section 7 —, `Sig/Notation.lean:212-218` (private `transformTexanBinders`), and
about 12 lines of proof script in `ProofMode/Invariants.lean`. The copies in `Cofix.lean`,
`TacticLemmas.lean` and `Tactics.lean` are marked as such in a docstring or a comment, which is
the honest state; `tripleBinders` says only "as Iris-Lean takes them". One change set in the fork
removes most of them: (i) move the block
`Iris/HeapLang/ProofMode.lean:26-157` and the syntax and macros of the pure tactics to
`Iris/HeapLang/Tactic.lean`; (ii) make `iLoebCore`, `transformTexanBinders` public and give
`iHave` an option that postpones side conditions. If the fork is to stay untouched, keep as is and
say once, in the README, which blocks are Iris-Lean's.

**X.2 (minor) General code in the HeapLang directories.** `entails_wand_sep_of_split`
(`TacticLemmas.lean:166`, any affine BI); `codeLevel?`, `elabPropCode`, `elabCoeCode`
(`Sig/Notation.lean:93-111`, any level; the first a duplicate of `Code.levelOf?`); `delabUniv`
(`Sig/Printing.lean:409-410`, the general `NSet`); the tactic lemmas whose proofs use nothing of
HeapLang but its evaluation contexts (section 6, "Generality") and, with them, the restriction of
the pure tactics to `heapLangProgramG` (7.1). Under the owner's standard ("very high standard on
generality") the first five belong to `Prelude/` and `ProofMode/`; the lemmas are a judgment call
(parity with Iris-Lean, which also states them for HeapLang).

**X.3 (minor, design) One notion has four spellings in a goal, and three files pay for it.** The
words of `Sig`, `Formula.Level` and `Formula.Theory` are layered abbreviations over the model's
constants. `Tactics.lean:78-82` rebuilds every goal at `gwp`/`twp` after the first step;
`Sig/Printing.lean` therefore recognises the model's constant at the parameters of a signature,
the level's word, the theory's word and the word of `S`, also at the unfoldings
`Sig.levelOf S.ExtRes …` (33 delaborators, section 9); `Sig/Triple.lean` recognises a triple only
at the words of `S`. This works and is pinned by 1,407 lines of printing tests, but it is the
reason for the size of `Printing.lean` and for the arities written in four files. Not a defect of
any one file; the question for the owner is whether a goal should have *one* normal form (the
model's constant at `S.bound`, `S.level.dec G`, `S.callsAt G`, printed by one delaborator per
constant; the words of `S` only as input notation). I do not know the cost on the theory side
(the rules stated with `Level.gwpAt`, `Theory.wpAt`), so this is a question, not a recommendation.

**X.4 (minor) The signatures of the model are written as numbers in four files.**
`CodeNotation.lean` (5.3), `Tactics.lean:839-841, 571-573, 669-672` (7.5), `Sig/Printing.lean`
(9.2), `Sig/Triple.lean:110-250` (`EmpValid 3`, `Sig.Know 1`, `BIBase.forall 4`, `BIBase.wand 4`,
`Sig.twpAt 5`, `Sig.gwpAt 7`, `Sig.wpAt 5`). The package already has both remedies: Qq, checked at compile
time (`Cofix.lean`, most of `Tactics.lean`), and reading the constant's type
(`Printing.lean:602-610`). Recommendation: no bare `getArg! n` on a constant of the model outside
one small module of helpers that derive the positions from the constant's type.

**X.5 (minor) Two regimes of printing.** The delaborators of `code(…)` are global, guard
`pp.notation` and `pp.explicit` (`Code.whenNotation`), and include a global hook on `ite` (5.8);
those of `Sig` are scoped, guard `pp.notation` only (9.3), and include hooks on every wand (9.1),
on the generic key `app` (`delabKnowAt`, which tests for a variable head first), and — in
`Sig/Triple.lean:225-238` — on every Lean `∀`/`→` with an implicit binder, every `⊢` and every
`□`. All but the wand hook test the expression before printing, so they cost a few comparisons.
Recommendation: one helper (`whenNotation`) for both files; unexpanders where the pattern is on
printed arguments (9.1; 5.3 b); a sentence in the README that opening the scope `Sig` installs
these hooks for every proposition printed in the file, of any BI.

**X.6 (minor) The usage guide's table of tactics (§11, `docs/no-step-index-usage.md:659-673`) says
"Same name and use" for tactics that differ.** By reading the code: (i) `wp_pure`, `wp_pures`,
`wp_if`: an integer test is decided by `omega` from the local context (6.1); (ii) `wp_binop`,
`wp_op`, `wp_pure` at a binary operation: the side condition is `(BinOp.eval op v₁ v₂).isSome`
and the result `(BinOp.eval op v₁ v₂).getD v₁`, normalised by the simp set
(`TacticLemmas.lean:184-186`; pinned message `Tests/HeapLang/ProofModeErrors.lean:148`), where
Iris-Lean has `op.eval v1 v2 = some v'`; and equality goes through this instance too (6.3);
(iii) `wp_expr_simp` fails with "no progress" (`Tactics.lean:278`), Iris-Lean's does not;
(iv) `wp_smart_apply` is listed as the same while `wp_apply` is listed as different: they share
one implementation (`wpApplyTactic`). Also not in the table: after a step of a `gwp` goal the
hypotheses are `g g`; the heap tactics name the fraction in their refusal. Recommendation: move
these four to "Differs".

**X.7 (nit) The package changes two extension points that belong to Iris-Lean, and uses its
tactic names.** The simp set `wp_expr_simp` (registered in `Iris/HeapLang/Tactic.lean:16`; the
package adds its own lemmas, 15 library lemmas and 10 simprocs) and the class `PureExec` (an
instance at priority `high`) are extended globally (6.5); the tactics have the names of
`Iris/HeapLang/ProofMode.lean`. A file that imports the package together with that module would
have Iris-Lean's own `wp_pure` changed and two tactics under each name: not a supported
combination, and neither the README nor a check says so (the rules R1-R9 in the header of
`scripts/check-layers.py` do not exclude `Iris.HeapLang.ProofMode` or
`Iris.ProgramLogic.WeakestPre` from `HeapLang/`; today no file imports them).

**X.8 (nit) Refusals that no test pins** (each searched by its text in `NoStepIndex/Tests`):
`solve_ndisj` ×2 (1.2); `wp_cofix` ×2 (4.4); "is not a weakest precondition of HeapLang",
"no <operation> in", "no progress", "is not a value", "takes no step", "is not one step",
"is not a pure step of HeapLang", "is not a proposition", "is not an entailment" (7.6);
`wp_start`'s "is not the statement of a triple". And no test sets `pp.explicit`, `pp.notation` or
`pp.all`, nor steps a binary operation on booleans or locations (6.3).

**X.9 (nit) The same device twice.** A postponed check registered on a dummy `Unit`
metavariable, with `MVarId`s passed as identifiers: `CodeNotation.lean:185-197, 332-362` and
`Sig/Notation.lean:46-90`. One documented helper (5.6).

**X.10 (nit) Conventions.** The README's rule on namespaces (ll. 503-511: a library declares in
`NoStepIndex.HeapLang.<File>`) does not mention `NoStepIndex.HeapLangTactics` and
`NoStepIndex.HeapLangSimp`, where the tactics, their about 55 helpers and the simp lemmas are
declared. That the helpers are public is the package's rule (R8 of `scripts/check-layers.py`:
"every declaration is public"), not an oversight; its cost here is about 115 metaprogramming
helpers visible to an importer (55 in `Tactics.lean`, 30 in `Sig/Printing.lean`, 21 in
`CodeNotation.lean`, 8 in `Sig/Notation.lean`, 3 in `Cofix.lean`, 1 in `Namespaces.lean`), two of
them namesakes (`isNoHyp`). The test of `ProofMode/Namespaces.lean` is under `Tests/Model/Inv/` (1.4). "Main
statements" is missing in `ProofMode/Codes.lean` (3.1).

## Missing coverage, wrong directory — summary

- Wrong directory: X.2; `gwp_fork_guarded` → `HeapLang/Laws.lean`; `pure_step_app2` → its test
  (6.6); `Tests/Model/Inv/Namespaces.lean` → `Tests/ProofMode/` (1.4).
- Missing documentation where a user looks: the `omega` simproc (6.1); the scope condition of
  the `trivial` hook (1.1); the shape of the goal that a failed side condition of `iinv` leaves
  (2.1); how to extend `code(…)` (5.7); `inv` as a keyword (8.3); the names of a triple's
  implicit arguments (8.4); X.6; X.7.
- Missing tests: X.8.

## Overall judgment

The metaprogramming is clean in the sense the owner asks for: no `sorry`, no `axiom`, no `unsafe`,
no legacy code, every syntax documented, the copies from Iris-Lean marked, the refusals mostly
specific and many pinned, and the hard parts (`wp_apply` with postponed side conditions,
`wp_cofix`, `code(…)`, the hidden signature) each have a stated reason and tests. I found no
blocker. It is not yet at the stated standard of generality and clarity in three respects, which
are the three things to fix first:

1. **Make the step tactics do what a reader of Iris-Lean expects, or say where they do not.**
   Verify 6.3 (binary operations on booleans, locations, and `=` off the integers: if confirmed,
   a step leaves an unevaluated `(BinOp.eval …).getD …` and the next tactic fails); document or
   make explicit the `omega` simproc (6.1); correct the guide's table (X.6).
2. **Repair the printing defects**: the wand hook that delaborates twice (9.1), the argument read
   before the arity test (9.4), `pp.explicit` (9.3).
3. **Remove the duplication at its source and put the general pieces in the general layer**: the
   change set in the fork (X.1), then X.2 (8.1, 6.6, 7.1), and one generic atomic step with one
   arm per tactic (6.4, 7.2).

After these, what remains is design questions for the owner (X.3: one normal form of goals; 8.2:
a syntax category for claims) and nits.

# To verify with Lean (consolidated; the exact checks are in the sections)

In the order in which I would run them:

1. **V6.a** — `wp_pures` at `hl(if #true = #true then #1 else #2)`, at `#l = #l`, at
   `#true && #false` (finding 6.3). Decides whether 6.3 is a defect.
2. **V9.a** — a goal with twelve nested wands under `open scoped Sig`: `⋯` or delay (9.1).
3. **V9.c** — `#check @Formula.Theory.known` under `open scoped Sig`: `PANIC` (9.4).
4. **V9.b**, **V5.b** — `pp.explicit true` on `S.wp ⊤ e Φ` and on `code(p ∗ q)` (9.3).
5. **V8.a** — `WP e [{ v, True }] at n` outside `known(…)`: Lean's generic error (8.2).
6. **V8.c** — `spec (G := G₀)` on a lemma stated as a triple (8.4).
7. **V7.d** — `wp_expr_simp` at a goal it does not change: "no progress" (X.6 iii).
8. **V6.c** — the tests and libraries without `wpDecideOmega`: which proofs depend on it; timing
   (6.1).
9. **V7.a** — `wp_pures` at a `gwp` of HeapLang with another `ProgramG` instance (7.1).
10. **V7.b** — `wp_fork` at a `gwp` goal with no `fork`: the message names `twp` (7.6).
11. **V1.a** — `trivial` on `↑(N.@"a") ⊆ E` outside `namespace NoStepIndex` (1.1); **V1.b**,
    **V1.c** — the two unpinned refusals of `solve_ndisj` (1.2).
12. **V4.a**, **V4.b**, **V4.c** — the refusals of `wp_cofix` at `twp`, at a generalized
    knowledge, in another BI (4.1, 4.4).
13. **V5.a** — `code(∃ x : Vector Nat, p)`: which message (5.1); **V5.c** — a user's `macro_rules`
    on `code(` and the round trip (5.7); **V5.d** — hovers on a leaf elaborated twice (5.2);
    **V5.e** — delete `delabIte` (5.8).
14. **V8.b** — an identifier `inv` under `open scoped Sig` (8.3).
15. Mechanical simplifications, each "apply and rebuild": **V6.b** (simprocs by attribute),
    **V6.d** (`pure_step` in place of `pure_step_app2`), **V6.e** (move
    `entails_wand_sep_of_split`), **V7.c** (two dead branches), **V8.d** (`codeLevel?`),
    **V2.a** (covered by the gate), 3.2 (the import of `ProofMode/Codes.lean`).

# For the lead

- Rules: I did not read `docs/publication-review/` nor commit `69133aaa` by any means; I stayed in
  the worktree (plus the pinned Iris-Lean under `.lake/packages/iris/` and this directory); I
  changed nothing in the repository and ran no git command that changes state; I ran no `lake`,
  `lean` or lean-lsp tool (such tools became available during the session; not used); I spawned no
  agent; I wrote only this file. Of `docs/` I read only `no-step-index-usage.md`, `naming.md` and
  `two-foundations.md` (the parts cited).
- The session was interrupted once by the usage limit, and its context was compacted twice. Each
  file's section was written from a full reading of that file held in context at the time; this
  last part (answers, cross-file findings, consolidated checks) was written after the second
  compaction, from the sections themselves, and every reference in it that I had not just read was
  checked again by a targeted `grep` or `sed` (the line numbers of the `catch` sites, the pinned
  messages, the importers of `ProofMode/`, `wp_apply`/`wp_smart_apply`, `gwp_fork_guarded`).
- No Lean was run. Every item of "To verify with Lean" is a prediction from reading. The three
  that carry a finding's severity are V6.a (6.3), V9.a (9.1) and V8.c (8.4).
- Outside my nine files but part of the metaprogramming: `HeapLang/Sig/Triple.lean`, ll. 100-262
  (`wp_start`, ll. 103-128, and about 130 lines of delaborators of triples, ll. 130-262, with
  hooks on `forallE`, `BIBase.EmpValid`, `BIBase.intuitionistically`). I read these lines for
  context, not as a review. Three things I noticed: (i) `wp_start` introduces every leading binder
  of the goal by `MVarId.intros`, renames the knowledge to `G` (an unused name from `G`), clears
  the hypotheses `r g` when the goal no longer mentions them, and leaves any other leading binder
  under an inaccessible name; (ii) its one refusal, "the goal is not the statement of a triple"
  (ll. 111, 116), is in no test (searched the text in `NoStepIndex`); (iii) the delaborators
  recognise a triple only while the weakest precondition is spelled `Sig.gwpAt`, `Sig.wpAt`,
  `Sig.twpAt` (ll. 185-186, 247-248): unlike the forms of `Sig/Printing.lean`, a triple at the
  level's words or at the model's constants prints in the long form (see X.3).
- The docstrings of `Tactics.lean` (ll. 11-12) and `TacticLemmas.lean` (ll. 30-33) rest on the
  fact that the package never loads Iris-Lean's step-indexed weakest precondition. Today that
  holds (the package imports `Iris.ProgramLogic.Language`, `Iris.HeapLang.Tactic`,
  `Iris.HeapLang.Instances` and nothing else of `Iris.ProgramLogic*`, `Iris.HeapLang*`; searched
  the import lines of `NoStepIndex`). No rule of `scripts/check-layers.py` checks it (I read the
  rules R1-R9 in its header, ll. 20-88; R2 and R3 only require that `Iris.ProgramLogic.Language`
  and `Iris.HeapLang*` are reached). For a package named "Iris without step-index" this is the
  one-line check I would add.

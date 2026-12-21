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
`Iris/ProofMode/{ProofModeM,SolveSideCondition,Classes}.lean`, `Iris/BI/Updates.lean`,
`Iris/Std/{Namespaces,DelabRule}.lean`, `Iris/Instances/Lib/Invariants.lean`; in the package
`Model/Formula/{Code,Meaning}.lean`, `Model/Inv/{Bound,Invariants}.lean`, `HeapLang/Sig/{Basic,
Invariants,Triple}.lean`, `HeapLang/{Laws,Total}.lean`, `Prelude/Iris.lean`, the tests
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
| 168 | meta def | `Code.levelOf?` | the `L` of a type `Code L` after `whnfR`, by `isAppOfArity ``Code 10` | merge | duplicated as `Sig.codeLevel?`, `HeapLang/Sig/Notation.lean:93-95` (finding 7.x there) |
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
is under `Model/Formula/` only. Harmless for the user of the interface, wrong for a user of a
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

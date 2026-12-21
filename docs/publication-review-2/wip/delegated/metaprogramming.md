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

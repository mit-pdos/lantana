# Reading notes: the tests of the interface and of the tactics

Reader: delegated reader, scope `Tests/Interface/` and `Tests/HeapLang/` of
`/work/wt/lantana-publication-review-2/no-step-index/NoStepIndex/` at commit `db320d1b`.
Rules followed: brief `/home/agent/.claude-3/jobs/38cbe7d4/tmp/review/BRIEF.md` (read-only, no Lean,
no lake, no agents, never `docs/publication-review/`, searches scoped to
`no-step-index/NoStepIndex` and `no-step-index/scripts`).

All paths below are relative to `no-step-index/NoStepIndex/` unless they start with `docs/` or
`scripts/`. "PM" = `Tests/HeapLang/ProofMode.lean`, "PME" = `Tests/HeapLang/ProofModeErrors.lean`.

## 0. The files of the scope

| # | File | Lines | `example` | `theorem` | `def`/`abbrev`/`instance` | `#guard_msgs` | `#guard_expr` | `trace_state` | pinned `error:` |
|---|---|---|---|---|---|---|---|---|---|
| 1 | `Tests/Interface/Lock.lean` | 46 | 0 | 2 | 0 | 0 | 0 | 0 | 0 |
| 2 | `Tests/Interface/Total.lean` | 54 | 0 | 1 | 1 | 0 | 0 | 0 | 0 |
| 3 | `Tests/Interface/Iterate.lean` | 66 | 0 | 1 | 1 | 0 | 0 | 0 | 0 |
| 4 | `Tests/Interface/ClaimFamily.lean` | 67 | 0 | 2 | 3 | 0 | 0 | 0 | 0 |
| 5 | `Tests/Interface/Par.lean` | 79 | 1 | 1 | 3 | 0 | 0 | 0 | 0 |
| 6 | `Tests/Interface/Linking.lean` | 82 | 0 | 3 | 1 | 0 | 0 | 0 | 0 |
| 7 | `Tests/Interface/Adequacy.lean` | 95 | 0 | 9 | 2 | 0 | 0 | 0 | 0 |
| 8 | `Tests/Interface/Saved.lean` | 102 | 1 | 8 | 3 | 0 | 0 | 0 | 0 |
| 9 | `Tests/Interface/Var.lean` | 131 | 0 | 5 | 10 | 0 | 0 | 0 | 0 |
| 10 | `Tests/Interface/Extended.lean` | 195 | 16 | 6 | 7 | 2 | 0 | 0 | 1 |
| 11 | `Tests/HeapLang/ProofModeErrors.lean` | 182 | 16 | 0 | 0 | 15 | 0 | 0 | 15 |
| 12 | `Tests/HeapLang/ProofMode.lean` | 854 | 68 | 11 | 6 | 2 | 0 | 2 | 0 |
| 13 | `Tests/Interface/Codes.lean` | 1086 | 34 | 0 | 20 | 117 | 37 | 4 | 15 |
| 14 | `Tests/Interface/Printing.lean` | 1407 | 16 | 0 | 0 | 132 | 2 | 22 | 8 |
| | **Total** | **4446** | 152 | 49 | 57 | 268 | 39 | 28 | 39 |

(Counts by `grep -c` on the first token of a line; `#guard_msgs` counts every occurrence.)
The scope is 4,446 of the 10,405 lines of `Tests/` (43%); `Codes.lean` and `Printing.lean` alone
are 2,493 lines, 24% of all tests of the package.

Verdict vocabulary (brief): keep · generalize · specialize · move · rename · merge · remove ·
restate · document · split. Severities: blocker / major / minor / nit. "(unsure)" marks a finding
I could not confirm without Lean.

The per-file sections follow in the order of the table (short files first).

---

## 1. `Tests/Interface/Lock.lean` (46 lines, read in full)

**Purpose.** Two derived rules for any lock of the interface `Lock S`: taking the lock and
converting what its resource means through a persistent wand (`acquire_spec_wand`), and the dual
for giving it back (`release_spec_wand`). The module docstring says the same and is accurate about
the content. It is not a test: nothing in it can fail that the clients of `Lock` would not catch.

**Inventory.**

| line | kind | name | what it says, in plain words | verdict | why |
|---|---|---|---|---|---|
| 23 | theorem | `acquire_spec_wand` | for a lock `L`, a code `R` that means `P`, and `□ (P G -∗ Q)`: `L.acquire lk` returns with `L.locked γ ∗ Q` | remove (or move) | a `wp_apply L.acquire_spec` followed by one `iapply`; no user (searched `acquire_spec_wand` in `NoStepIndex` and `scripts`: this file only) |
| 33 | theorem | `release_spec_wand` | the dual: release with `Q` and `□ (Q -∗ P G)` | remove (or move) | same; no user |

**Findings.**

1. **minor — the file is a remark of the user's guide written as two theorems, not a test.**
   Evidence, `Tests/Interface/Lock.lean:7-9`: "Where Iris-Lean changes the resource of a lock by
   `is_lock_iff`, a client of the interface of a lock converts what the rules give and take".
   What the file really records is a limit of the interface: a handle `L.isLock γ lk R` holds the
   *code* `R`, so there is no `isLock_iff` (as `HeapLang/Sig/Invariants.lean:13` says there is no
   `inv_iff`). The two theorems are the weakening every triple admits; `L.acquire_spec` and
   `L.release_spec` are applied 36 times in `Examples/` and 14 times in `HeapLang/Lib/` (text
   search `acquire_spec\|release_spec`), so these add no coverage.
   Recommendation: delete the file and say in the guide (section on libraries) "there is no
   `isLock_iff`; convert at the call", with the four proof lines of `acquire_spec_wand` as the
   example. If the owner wants them as rules, they belong to `HeapLang/Lib/Lock.lean` as
   `Lock.acquire_spec_wand` / `Lock.release_spec_wand`, not to `Tests/`.

**To verify with Lean.** Nothing.

**Good.** Entirely in the interface's vocabulary (`Lock S`, `S.Code`, `R.Means P`, the triple
notation, `wp_start`, `wp_apply … $$ … with`); the proofs are 5 and 6 lines. As a sample of what a
client of a library writes it is clean.

---

## 2. `Tests/Interface/Total.lean` (54 lines, read in full)

**Purpose.** One total triple at every signature and every knowledge: a countdown loop, proved by
`wp_start` and induction on the counter. The docstring says so and is accurate (a top-level triple
with no `@ G ;` quantifies the knowledge: `HeapLang/Sig/Notation.lean:239-243`).

**Inventory.**

| line | kind | name | what it says | verdict | why |
|---|---|---|---|---|---|
| 27 | def | `countdown` | `rec f l := let n := !l; if n = 0 then () else (l ← n - 1; f l)` | merge | the same text as `Tests/ProgramLogic/WeakestPre/HeapLangBasic.lean:113` (`def countdown`) |
| 30 | theorem | `countdown_spec` | `[{ l ↦# n }] countdown #l @ E [{ RET #(); l ↦# 0 }]`, by induction on `n : Nat` | move | it is the guide's example of a total triple (`docs/no-step-index-usage.md:425`), a fixture of `Adequacy.lean:75` and a statement pinned at `Printing.lean:582` |

**Findings.**

1. **minor — an example that the guide cites and two tests import lives in `Tests/`.**
   `docs/no-step-index-usage.md:425`: "as `countdown_spec` (`Tests/Interface/Total.lean`) by
   induction on `n`"; `Tests/Interface/Adequacy.lean:3` and `Printing.lean:4` import the module.
   It pins: the total triple notation as a statement, `wp_start` at a total triple, the heap
   tactics at `twp`. All three are also exercised by `HeapLang/Lib/LandinsKnot.lean` and
   `Examples/EvenOdd.lean` (total triples closed by `Sig.total_triple_adequacy`).
   Recommendation: move it to `Examples/` with its closing (now `Adequacy.lean:68`,
   `countdown_terminatesAt`), so that the guide cites an example and `Tests/` holds tests.
2. **minor — the same program is proved twice in `Tests/`, at two layers, in two styles.**
   `Tests/ProgramLogic/WeakestPre/HeapLangBasic.lean:113-139` has `countdown` and
   `countdown_twp` with the same induction; there each heap step is
   `wp_bind; iapply twp_load $$ Hl; iintro Hl` where this file writes `wp_load`
   (`Total.lean:37,44,47`). The older file is outside my scope, but the pair is a duplicate and the
   general-layer one is written in the style from before the heap tactics.

**To verify with Lean.** Nothing.

**Good.** The proof is 17 lines and uses nothing below the interface. The right size for an
example.

---

## 3. `Tests/Interface/Iterate.lean` (66 lines, read in full)

**Purpose.** A higher-order specification "as Iris writes it": the triple of the function argument
stands in the precondition (`□ ∀ k, {{ … }} f #k @ G ; E {{ … }}`), the loop is proved by
`wp_cofix … generalizing!`, and the triple of `f` is applied under the hypotheses of coinduction.
The docstring says so and is accurate.

**Inventory.**

| line | kind | name | what it says | verdict | why |
|---|---|---|---|---|---|
| 26 | def | `iter` | `rec iter f n x := if n = 0 then x else iter f (n - 1) (f x)` | keep | |
| 28 | theorem | `iter_spec` | given the triple of `f` (`f #k` returns `#(k+1)`) and `0 ≤ n`, `0 ≤ m`: `iter f n m` returns `#(m + n)` | keep or move | the only use of `wp_cofix … generalizing!` at a signature (searched `generalizing!`: this file and PM:752); overlaps `Examples/Twice.lean:34` in what it shows about triples as hypotheses |

**Findings.**

1. **minor — overlap with `Examples/Twice.lean`.** `twice_spec` (`Examples/Twice.lean:34-38`) has
   the same shape of statement:
   `{{ (□ ∀ (k : Int) (y : Val), {{ P k y }} hl(&f &y) @ G ; E {{ z, RET z; P (k + 1) z }}) ∗ P n x }} …`
   and applies the hypothesis with `wp_apply Hf`. What only `iter_spec` tests is the application
   under `wp_cofix` (goal `WP[g', g']`) and `generalizing!` reverting `hn` and `hm`
   (`Iterate.lean:34`, then `iapply IH $$ [] [] [HΦ]` at l.51). Its statement is pinned again at
   `Printing.lean:647`. Recommendation: say in the docstring that this is the test of
   `generalizing!` at a signature, or move it beside `twice` as the looping example.
2. **nit — the undecided conditional is handled by a third idiom.** `Iterate.lean:37-44`:
   `by_cases h0 : n = 0` then `isimp only [decide_true]` / `isimp only [h0, decide_false]`.
   PM:148-153 shows `by_cases` then `wp_expr_simp` as the way; `ClaimFamily.lean:50-53` splits
   before `wp_pures` so that the simproc `wpDecideOmega` decides the test. A reader who looks for
   "how do I get past `if #n = #0`" finds three answers in three tests. Recommendation: one idiom
   (the one the guide names) in all three.

**To verify with Lean.** Replace `isimp only [decide_true]` (l.39) and
`isimp only [h0, decide_false]` (l.44) by `wp_expr_simp` and build
`NoStepIndex.Tests.Interface.Iterate`; if it builds, the file can show the idiom of PM:145-154.

**Good.** The statement reads as the Iris one would; 30 lines of proof, all at the interface.

---

## 4. `Tests/Interface/ClaimFamily.lean` (67 lines, read in full)

**Purpose.** The rule for a family of triple claims known together by coinduction,
`Sig.known_cofix_map_pure_step_triple`, on two functions that count a cell down and call each
other. The docstring says so and is accurate. It is the only application of that rule in the
package (text search of the name: this file, its declaration, and the statement pin at
`Printing.lean:786`).

**Inventory.**

| line | kind | name | what it says | verdict | why |
|---|---|---|---|---|---|
| 23 | def | `member : Bool → Val` | the two functions on `(l, (f, g))` | keep | |
| 28 | def | `memberBody` | their bodies after the β-step, written out | keep, document | the rule takes the reducts as data (finding 1) |
| 34 | theorem | `member_beta` | `member b a` steps to `memberBody a b`, by `cases b <;> pure_step` | keep | one of three uses of the tactic `pure_step` in the scope (PM:679 as a default argument, PME:159) |
| 38 | abbrev | `pairArg` | the argument `(#l, (member true, member false))` | keep | |
| 43 | theorem | `member_known` | for both `b`: `known({{ ∃ n, ⌜0 ≤ n⌝ ∗ l ↦ #n }} member b (pairArg l) {{ _u, l ↦ #0 }})` | keep | pins the family rule, `wp_start` on the goal the rule leaves, and `wp_apply Sig.known_wp_triple $$ Hc [Hl] HΦ` |

**Findings.**

1. **minor — the test shows that a family's programs are written twice.**
   `ClaimFamily.lean:23-32`: `member` and `memberBody` are the same ten lines of program, once
   under `λ p,` and once with `&a` substituted. A single claim gets its reduct from the default
   argument `by pure_step` (`Printing.lean:736`,
   `autoParam (PurePrimStep e e') Sig.known_intro_pure_step_triple._auto_1`); the family rule
   takes `e' : α → Exp` and `∀ a, e a -ᵖ-> e' a` and the user supplies both.
   `Examples/TaskQueue/Clients.lean:115-129` repeats the pattern (`member`, `memberBody`,
   `member_beta`). This is a gap of the interface that the test documents, not a defect of the
   test. Recommendation for the interface: either a form of the family rule whose premise is
   stated at `e a` with the β-step taken by `wp_rec` inside, or a sentence in the guide saying why
   the bodies are written out.
2. **nit — four names are shared with an example.** `member`, `memberBody`, `member_beta`,
   `member_known` are also declared in `Examples/TaskQueue/Clients.lean:115,122,128,137` for a
   different family. Namespaces keep them apart; a search does not.

**To verify with Lean.** Nothing.

**Good.** The smallest possible exercise of the family rule, with the idiom "state it for every
member, so that the families are found from the statement" in the docstring.

---

## 5. `Tests/Interface/Par.lean` (79 lines, read in full)

**Purpose.** The base case of "Iris-Lean's notation and tactics at a variable signature": a cell
shared with a forked thread through one invariant (`par_wp`), and the same invariant allocated
open (`Sig.inv_alloc_open`). The docstring says so and is accurate.

**Inventory.**

| line | kind | name | what it says | verdict | why |
|---|---|---|---|---|---|
| 23 | def | `par` | `let x := ref 0; fork (x ← 1); !x` | merge | identical to `Tests/ProgramLogic/WeakestPre/HeapLangBasic.lean:147` |
| 26 | abbrev | `parN` | `nroot.@"par"` | keep | same name and value as `HeapLang/Lib/Par.lean:30` |
| 31 | abbrev | `parBody` | the body as a proposition, `∃ n : Int, l ↦# n ∗ ⌜n = 0 ∨ n = 1⌝`, stored as `↑(parBody l)` | keep | shows the native code of a proposition (`↑P`), not `code(…)` |
| 34 | theorem | `par_wp` | `⊢ WP par {{ v, ⌜v = #0 ∨ v = #1⌝ }}` at every signature | keep | pins `Sig.inv_alloc`, `wp_fork`, `iinv … Hclose`, `wp_store`, `wp_load` at the interface; its proof is copied whole in `Printing.lean:891-962` |
| 66 | example | — | `l ↦# 0 ⊢ \|={⊤}=> inv parN (parBody l)` by `Sig.inv_alloc_open` | keep | the only use of `Sig.inv_alloc_open` in the package (text search: this file and its declaration) |

**Findings.**

1. **minor — one proof, three copies in `Tests/`.** `par_wp` (`Par.lean:34-63`) is the proof of
   `par_pwp` of `Tests/ProgramLogic/WeakestPre/HeapLangBasic.lean:147-…` (same program, same
   invariant `∃ n : Int, l ↦# n ∗ ⌜n = 0 ∨ n = 1⌝`, same postcondition) redone at a signature,
   and `Printing.lean:891-962` repeats it line for line with four `trace_state`. Recommendation:
   keep this one; let `Printing.lean` pin goals on a shorter local example (see there); the
   general-layer copy is for the reader of that scope to judge.
2. **nit — `par_wp` is never closed.** The file is titled "A closed program…", and no test or
   example takes `par_wp` to `Adequate` (searched `par_wp`: `Par.lean` and the statement pin
   `Printing.lean:514`). One line with `Sig.wp_adequacy` would make the file the minimal
   end-to-end example it almost is (`Sig.wp_adequacy` is otherwise used only in
   `Extended.lean:74,149` and `HeapLang/Lib/Quicksort.lean:301`).
3. **nit — two spellings of one proposition across the interface tests.** `Par.lean:32`,
   `Var.lean:83` and `Total.lean:31` write `l ↦# n` (`HeapLang/Basic.lean:65`, a scoped input
   notation); the other tests and every pinned goal read `l ↦ hl_val(#n)` (`Printing.lean`
   traces of this very proof). The user writes one and reads the other.

**To verify with Lean.** Nothing.

**Good.** 30 lines, an invariant shared by two threads, nothing below the interface. The second
example is the single test of `Sig.inv_alloc_open` and is 9 lines.

---

## 6. `Tests/Interface/Linking.lean` (82 lines, read in full)

**Purpose.** A library (`twice f`) and its client proved against a call specification
(`incrSpec f`) with the level's weakest precondition `S.level.gwpAt G (incrSpec f) ⊥ ⊥ E e Φ`, then
closed by an implementation into the weakest precondition of the signature (`client_closed`). The
docstring says so and is accurate. What it does not say: every definition comes from
`Tests/ProgramLogic/Knowledge/Ambient.lean`, where the same development exists at the general
layer, and no line of the proofs is in the interface's vocabulary.

**Inventory.**

| line | kind | name | what it says | verdict | why |
|---|---|---|---|---|---|
| 5, 22 | import/open | — | `twice`, `client`, `incr`, `incr_step` come from `Tests.ProgramLogic.Knowledge.Ambient` | merge | a test of the program logic is the fixture library of a test of the interface |
| 28 | abbrev | `incrSpec f` | `Tests.ProgramLogic.Knowledge.Ambient.incrSpec f` at `S.Base`, `S.GF` | merge | a wrapper of a test's definition |
| 31 | theorem | `twice_wp` | against `incrSpec f`, `twice f #n` returns `#(n + 2)` | move | proof = `twice_spec_of` of `Ambient.lean:46-…`, the same `iapply CallSpec.gwp_call_le (CallSpec.le_refl _)` twice |
| 57 | theorem | `client_wp` | `client f` returns `#4` against the specification | move | |
| 74 | theorem | `client_closed` | `⊢ WP (client incr) @ G ; E {{ v, ⌜v = #4⌝ }}` | move | the guide's reference for linking (`docs/no-step-index-usage.md:712`) |

**Findings.**

1. **major — "linking at a signature" has no interface; the test is the model's proof at
   `S.Base`, `S.GF`, and the guide cites it as the way.** Evidence:
   - the statement is not in the notation, `Linking.lean:32`:
     `⊢ S.level.gwpAt G (incrSpec f) ⊥ ⊥ E hl(&(twice f) #n) fun v => iprop(⌜v = hl_val(#((n + 2 : Int)))⌝)`;
   - each call is discharged by hand, `Linking.lean:37-44` (and again 45-52):
     ```lean
     iapply CallSpec.gwp_call_le (CallSpec.le_refl _)
     iexists n
     isplitr
     · itrivial
     isplitr
     · ipureintro; exact ⟨rfl, empty_subset, rfl⟩
     iintro %v %hv
     subst hv
     ```
     (the anonymous constructor is the unfolded precondition of `incrSpec`);
   - the closing is four lemmas of `ProgramLogic/`, `Linking.lean:76-77`:
     `(client_wp incr G E).trans <| (gwp_mono_callSpec CallSpec.le_union_left).trans <| (CallSpec.pwp_close incr_step).trans gwp_of_empty`.

   Names below the interface used here: `CallSpec`, `CallSpec.gwp_call_le`, `CallSpec.le_refl`,
   `gwp_mono_callSpec`, `CallSpec.le_union_left`, `CallSpec.pwp_close`, `gwp_of_empty`, `gwp_wand`,
   `S.level.gwpAt`. `docs/no-step-index-usage.md:712` says "`Tests/Interface/Linking.lean` does it
   at a signature (`client_closed`)", and the README lists "linking at a signature" among what
   `Tests/Interface/` tests. Why it matters: a reader takes this as the user's way to link, and it
   is a transcript of `Tests/ProgramLogic/Knowledge/Ambient.lean` (`twice_spec_of`, `client_spec`,
   `client_closed` there). Recommendation: decide whether linking is offered at the interface. If
   yes: a notation for the weakest precondition against a call specification, a rule or tactic
   for a call (the 8 lines above are one `wp_apply`), one closing rule, and this file becomes
   `Examples/Linking.lean`. If no: delete this file (the model's test covers it) and cut the
   sentence of the guide.
2. **minor — duplicate of `Tests/ProgramLogic/Knowledge/Ambient.lean`.** Same programs, same
   call specification, same three theorems; only the base and the ghost constructor are the
   signature's. Nothing in it would fail that `Ambient.lean` does not catch, except the
   instantiation `CallSpec S.Base S.GF Exp Val`.

**To verify with Lean.** Nothing.

**Good.** `client_closed` states the result in the interface's notation; the three-step closing
chain is a clear record of what linking is in the model.

---

## 7. `Tests/Interface/Adequacy.lean` (95 lines, read in full)

**Purpose.** The four forms of adequacy of `HeapLang/Sig/Adequacy.lean` that no example uses:
partial and total from the points-to assertions of the initial state (`load_adequate`,
`load_terminates`), total at a knowledge from the initial state (`countdown_terminatesAt`), total
at a knowledge for a closed program (`allocLoad_terminatesAt`). The docstring lists three of the
four results (it omits `load_terminates`) and is otherwise accurate.

**Inventory.**

| line | kind | name | what it says | verdict | why |
|---|---|---|---|---|---|
| 26 | def | `load l` | `!#l` | merge | identical to `Tests/ProgramLogic/WeakestPre/HeapLangBasic.lean:226` |
| 28 | theorem | `load_wpAt` | `l ↦ v ⊢ WP (load l) @ G ; ⊤ {{ w, ⌜w = v⌝ }}` | keep | fixture |
| 35 | theorem | `load_twpAt` | the same, total; the same 4-line proof | keep | fixture |
| 43 | theorem | `initial_pointsTo` | from the big separating conjunction that adequacy gives at `[l]`: `l ↦ v` | move | every user of a `_pointsTo` form needs it (finding 2) |
| 52 | theorem | `initial_nodup` | `[l].Nodup` | keep | helper |
| 54 | theorem | `initial_allocated` | `l` is allocated in `σ` | keep | helper |
| 58 | theorem | `load_adequate (S : Sig)` | `Adequate (load l) σ (· = v)` when `σ.get? l = some (some v)` | keep | the only use of `Sig.wp_adequacy_pointsTo` |
| 63 | theorem | `load_terminates (S : Sig)` | `load l` terminates | keep | the only use of `Sig.twp_total_pointsTo` |
| 68 | theorem | `countdown_terminatesAt (S) (G)` | the countdown of `Total.lean` terminates | keep | the only use of `Sig.twpAt_total_pointsTo` |
| 81 | def | `allocLoad` | `let l := ref 1; !l` | keep | |
| 83 | theorem | `allocLoad_terminatesAt (S) (G)` | it terminates | keep | the only use of `Sig.twpAt_total` |

**Findings.**

1. **minor — four of the six adequacy forms of the interface have this file as their only
   user.** Text search over `NoStepIndex` and `scripts`: `Sig.wp_adequacy_pointsTo`,
   `Sig.twp_total_pointsTo`, `Sig.twpAt_total_pointsTo`, `Sig.twpAt_total` occur only at
   `Adequacy.lean:60,65,71,85` (and their declarations); `Sig.twp_total` is used only inside
   `Sig.total_triple_adequacy` (`HeapLang/Sig/Triple.lean:61`) and has no direct test;
   `Sig.wp_adequacy` has three users (`Extended.lean:74,149`, `HeapLang/Lib/Quicksort.lean:301`).
   The examples close by `Sig.triple_adequacy` (30 uses). The test is honest about it ("that the
   case studies do not use"). For the owner's criterion the question is whether the four forms
   are interface or surplus; if they stay, the guide should show one.
2. **minor — a `_pointsTo` form costs three helper lemmas for one location.**
   `Adequacy.lean:43-56` (14 lines) to feed `Sig.wp_adequacy_pointsTo`. The premise the user
   receives is
   `[∗list] l' ∈ [l], ∃ o, ⌜σ.get? l' = some o⌝ ∗ pointsTo l' (DFrac.own 1) o` (l.44): the raw
   `pointsTo` with an `Option Val`, not `l' ↦ v`. Recommendation: `initial_pointsTo`, stated for
   `l ∈ ls`, belongs beside `Sig.wp_adequacy_pointsTo`; then this test is three lines per form.
3. **nit — `(S : Sig)` is an explicit argument that the conclusions do not mention**
   (`load_adequate (S : Sig) … : Adequate (load l) σ (fun w => w = v)`, l.58-59). It is how the
   test says "at every signature"; a comment would say it better.

**To verify with Lean.** Nothing.

**Good.** One theorem per form, each two or three lines once the helpers exist; the docstring
states exactly why the file exists.

---

## 8. `Tests/Interface/Saved.lean` (102 lines, read in full)

**Purpose.** Three ways of storing at a signature: saved propositions (`Sig.savedProp`, which
agree as `⌜P = Q⌝`), a stored update (`S.storedUpdateClaim`, known from its update at every
generated knowledge, then run), and a handle stored in an invariant through its code. The
docstring says so and is accurate. The file name names only the first.

**Inventory.**

| line | kind | name | what it says | verdict | why |
|---|---|---|---|---|---|
| 27 | theorem | `saved_pointsTo` | allocate a discarded saved proposition holding `l ↦ #0` | keep | `Sig.savedProp_alloc` at a native code |
| 32 | abbrev | `runs f : S.Claim` | the claim that `f #()` runs, postcondition `↑iprop(True)` | merge | fourth `runs` of the package, and a different code (finding 2) |
| 35 | theorem | `saved_runs` | a saved proposition holding `known(runs f)` | keep | impredicative content in three lines; statement pinned again at `Printing.lean:594` |
| 40 | example | — | two saved propositions under one name agree, `⌜P = Q⌝` | keep | by the model's `savedProp_agree` (finding 1) |
| 45 | theorem | `saved_write` | allocate whole, update to `known(runs f)`, discard | keep | the only use of `Sig.savedProp_update`; `savedProp_persist` is the model's |
| 55 | theorem | `saved_halves` | two halves updated together | keep | the only use of `Sig.savedProp_update_halves` |
| 65 | abbrev | `cellN` | `nroot.@"cell"` | keep | same name and value at PM:809 |
| 68 | abbrev | `storedInv l : S.Claim` | the stored update that allocates `inv cellN (l ↦ #0)` | keep | |
| 71 | theorem | `storedInv_known` | from `l ↦ #0` the stored update is known | keep | the only interface-level use of `Sig.storedUpdate_intro` |
| 74 | theorem | `storedInv_run` | a known stored update runs | keep | the only interface-level use of `Sig.storedUpdate_elim` |
| 78 | theorem | `load_wp` | run it, open the invariant, load | keep | |
| 91 | theorem | `stored_handle` | `inv N (inv N' (l ↦ #0)) ⊢ \|={⊤}=> inv N' (l ↦ #0)` | move | the guide's "case study" of an invariant in an invariant (`docs/no-step-index-usage.md:346`) |

**Findings.**

1. **minor — the saved propositions of a signature are used by this file only, and with two
   rules of the model.** `Sig.savedProp_alloc` (3 uses), `Sig.savedProp_update` (1),
   `Sig.savedProp_update_halves` (1), all in this file; no example and no library of
   `HeapLang/Lib/` mentions `savedProp` (text search). The agreement and the discarding are not
   `Sig.` rules: `Saved.lean:42` `savedProp_agree`, `Saved.lean:50`
   `imod savedProp_persist $$ H with H`. So the feature has three rules at the interface, two
   below it, and one user, a test. For the lead: either an example uses saved propositions (then
   `Sig.savedProp_agree`/`Sig.savedProp_persist` should exist or the guide should say the model's
   names are the ones to use), or the `Sig.savedProp_*` block is surplus.
2. **minor — `runs` is defined four times, and this one is another claim.**
   `Saved.lean:32-33`:
   ```lean
   abbrev runs (f : Val) : S.Claim :=
     S.callClaim ⊤ hl(&f #()) fun _ => ↑iprop(True)
   ```
   `Examples/Callback.lean:49-50`, `Examples/LockClient.lean:81-82`,
   `Examples/LockedCallback.lean:66-67`: `S.callClaim ⊤ hl(&f #()) fun _ => code(True)`.
   `↑iprop(True)` is the native code of the proposition (`Code.ofProp`), `code(True)` is
   `Code.pure True` (`Codes.lean:40`): two codes with one meaning, hence two claims that are not
   equal. Recommendation: one `runs`, written `code(True)`, declared once (a library or the first
   example) and imported.
3. **minor — the guide's case study of a nested invariant is a five-line lemma.**
   `docs/no-step-index-usage.md:346` gives `Tests/Interface/Saved.lean` as the case study of
   "`inv N' p` in the code". That is `stored_handle` (l.91-97): it opens the outer invariant and
   returns the inner handle; no program allocates or uses such an invariant here.
   `Examples/NestedLocks.lean` and `Codes.lean:458-469` (a lock in a lock) are real cases.
   Recommendation: point the guide to an example; keep `stored_handle` as the test it is.
4. **nit — file name.** `Saved.lean` holds saved propositions, stored updates and stored
   handles. `Stored.lean`, or three files of 30 lines.

**To verify with Lean.** Nothing.

**Good.** `saved_runs` and `storedInv_known`/`storedInv_run`/`load_wp` are the shortest
demonstrations in the package of what replaces Iris's impredicative storage; each is one to
eight lines and states its content in the notation.

---

## 9. `Tests/Interface/Var.lean` (131 lines, read in full)

**Purpose.** A user's own ghost constructor, `VarF` (Iris-Lean's exclusive authoritative element
over a discrete type), with a five-declaration library stated at every ghost constructor that has
it, and a client at a variable signature whose invariant holds a variable containing a proposition
of a rank `s`. The docstring says so and is accurate. It is a library plus an example; the only
"test" is that it compiles.

**Inventory.**

| line | kind | name | what it says | verdict | why |
|---|---|---|---|---|---|
| 27 | abbrev | `VarF X` | `ExclAuth.ExclAuthUR (A := DiscreteO X)` | move | the guide's example of a user's constructor (`docs/no-step-index-usage.md:589`) |
| 30 | instance | `VarF.instUCMRA` | the algebra "in one step, so that instance search does not take `VarF X` apart" | document | a workaround a user must know (finding 3) |
| 39, 43 | def | `auth`, `frag` | the authority and the fragment of the variable `γ` of rank `r` holding `p : Carrier B GF r` | move | bare names in a test namespace, imported by `Extended.lean:4,25` |
| 46, 49 | instance | `auth_hasRank`, `frag_hasRank` | rank `Rank.succ r`, by `unfold …; infer_instance` | move | |
| 52, 57, 61 | theorem | `alloc`, `agree`, `update` | allocation, agreement `⌜p = q⌝`, update of both | move | the rules of the library |
| 70 | def | `varClient` | `let x := ref 0; x ← 1; !x` | keep | |
| 73 | abbrev | `varN` | namespace | keep | |
| 78 | abbrev | `varBody γ` | `∃ p : Carrier S.Base S.GF s, auth s γ p ∗ lift s p` | keep | model vocabulary in the body of a user's invariant |
| 82 | abbrev | `cell l n` | `repr s iprop(l ↦# n)` | keep | |
| 86 | theorem | `varClient_wpAt [RankIn (Rank.succ s) S.bound]` | the client returns `#1`, at every rank `s` | keep | |
| 125 | theorem | `varClient_wp` | at the rank `0` | keep | closed at `Extended.lean:73` |

**Findings.**

1. **major — the package's only worked user's ghost constructor is a test file that other tests
   import and the guide cites, and it is written below the interface.**
   `docs/no-step-index-usage.md:589-590`: "`Tests/Interface/Var.lean` builds one, a variable that
   holds a proposition (`VarF`, `Var.alloc`, `Var.agree`, `Var.update`)". The client
   (`Var.lean:86-122`) uses, of `Model/`: `Carrier S.Base S.GF s`, `lift s p`, `repr s iprop(…)`,
   `lift_repr`, `fits_pointsTo`, `own (F := VarF) r γ …`, `ownNamed_alloc`, `ownNamed_op`,
   `ownNamed_valid_op`, `ownNamed_update_op`, `GhostIn (GNamed VarF) GF`,
   `RankIn (Rank.succ s) S.bound`; none is a word of `HeapLang/Sig/`. `ExtGF` has no other user:
   text search for `ExtGF` outside `HeapLang/Sig/` finds `Extended.lean:52,159` only. Why it
   matters: `ExtGF` is one of the extension points of `Sig`, and higher-order ghost state is a
   headline of the logic; what the package shows of it is this file. Recommendation: if the point
   is published, make this an example (`Examples/GhostVariable.lean`) with the rules named
   `Var.alloc` etc. in a namespace of their own, and give the interface the two words the client
   needs (a signature-level spelling of "a proposition of rank `s` as data" and of its
   round trip, now `rw [lift_repr (fits_pointsTo _ _ _)]`).
2. **minor — the client's proof repeats two blocks.** `Var.lean:93-96`, `105-108`, `117-120` are
   the same four lines (`iexists cell s l _; iframe Ha; rw [lift_repr (fits_pointsTo _ _ _)];
   iexact Hl`), and `98-101`, `111-114` the same four
   (`…; ihave Hl := (BiEntails.of_eq (lift_repr (fits_pointsTo _ _ _))).1 $$ Hp`). Two lemmas
   (`l ↦# n ⊣⊢ lift s (cell s l n)`) would make the proof read as the example the guide needs.
3. **minor (unsure) — a workaround in the first declaration.** `Var.lean:29-30`:
   "Its algebra in one step, so that instance search does not take `VarF X` apart."
   `instance VarF.instUCMRA (X : Type 1) : UCMRA (VarF X) := inferInstance`. If every user's
   constructor written as an `abbrev` needs this, the guide must say so; if it is not needed any
   more, it is a leftover.

**To verify with Lean.** Delete `Var.lean:29-30` and build
`NoStepIndex.Tests.Interface.Extended`. If it builds, the instance and its comment go.

**Good.** The library part (l.34-65) is stated at every `B`, `GF` with
`[GhostIn (GNamed VarF) GF]`: 30 lines, the right generality, proofs of one to three lines from
Iris-Lean's `ExclAuth`.

---

## 10. `Tests/Interface/Extended.lean` (195 lines, read in full)

**Purpose.** (1) Instance search finds the standard core at a variable signature. (2) Three
signatures with a user's extensions: `mailSig` (a node, a ghost constructor, first-order
resources), `factSig` (an ask), `omegaSig` (a rank above `ω`), with clients. The docstring says
the clients of all three "are adequate from every state"; for `omegaSig` that is not shown
(finding 2).

**Inventory.**

| line | kind | name | what it says | verdict | why |
|---|---|---|---|---|---|
| 33-44 | example ×4 | — | at a variable `S`: `InvIn S.GF (Form S.nodes S.asks)`; `GhostIn (GNamed (Over (Form …) SavedF)) S.GF`; `Connectives S.level Sig.El`; and a conjunction of nine (`Handles`, `Calls S.theory ∅`, `TotalCalls`, `Updates`, `PreservesFits`, `RankIn ω`, `RankIn 3`, `RankIn S.rank`, `Stratified (S.level.interp S.known)`) | merge | regression tests of the wiring of `Sig`; one conjunction would do |
| 51 | abbrev | `mailSig` | `heapSig (ExtRes := GenMap MonoNat) (ExtGF := GNamed VarF) (extNodes := .single mailboxes)` | keep | the only signature with three kinds of extension |
| 54-69 | example ×6 | — | instance search at `mailSig` (node, its algebra, the constructor, the resources, the connectives, a conjunction of six) | merge | as above |
| 73 | theorem | `varClient_adequate` | `Adequate varClient σ (· = #1)` by `Sig.wp_adequacy (S := mailSig)` | keep | |
| 76 | example | — | `Examples.CounterClient.counterClient` adequate at `mailSig` by `Sig.triple_adequacy` | keep | a specification at a variable signature instantiated at a larger one, in one line |
| 84 | abbrev | `factSig` | `heapSig (extAsks := .single facts)` | keep | `facts` is from `Tests/Model/Formula/Sums.lean` |
| 86, 89 | example ×2 | — | the ask is in `factSig.asks`; its validity is in the theory | keep | |
| 96 | abbrev | `factClaim φ` | `Claim.inject (F := facts) ⟨⟨φ⟩, nofun⟩` | move | the user's claim, built with the constructor of the sum of fragments |
| 98, 101 | theorem | `known_fact`, `fact_of_known` | `φ → ⊢ S.known (factClaim φ)` and `S.known (factClaim φ) ⊢ ⌜φ⌝` | move | the rules of the user's ask; proved by `S.theory.known_inject_intro/_elim` |
| 105 | abbrev | `evenN` | namespace | keep | |
| 108 | abbrev | `evenCell l` | the cell holds a number known to be even | restate | raw constructors and `.{0}` (finding 3) |
| 113 | def | `evenClient` | `let l := ref 0; l ← 2; !l` | keep | |
| 116 | theorem | `evenClient_wp` | it returns an even number | keep | |
| 147 | theorem | `evenClient_adequate` | closed at `factSig` | restate | seven lines for a one-line closing (finding 4) |
| 159 | abbrev | `omegaSig` | `heapSig (ExtGF := GNamed VarF) (rank := Rank.succ ω)` | keep | |
| 161 | example | — | `RankIn (Rank.succ ω) omegaSig.bound` | keep | |
| 164 | theorem | `varClient_omega_wp` | the WP of `varClient` at `omegaSig`, the variable of rank `ω` | restate | not closed (finding 2) |
| 170, 173 | example ×2 | — | `monoNatLb` is a proposition of a signature with the component; a component of `S.ExtRes` is one of `S.Base` | keep | |
| 177-185 | `#synth` pin | — | `factSig.Base` has no monotone numbers | restate | pins Lean's own text (finding 5) |
| 188-190 | `#synth` pin | — | the heap of a signature whose user resources are another heap is `Sig.BaseOf.heapIn` | keep | the instance name is the point here |

**Findings.**

1. **major — three of the five extension points of a signature are exercised only here, with
   fixtures from two other tests.** Text search for `ExtGF|extAsks|extNodes|ExtRes|(rank :=`
   outside `HeapLang/Sig/`: `ExtRes` in 8 examples; `extNodes` in
   `Examples/RecursiveMailbox.lean:176`; `ExtGF` (l.52, 159), `extAsks` (l.84) and `rank` (l.159)
   in this file only. The constructor is `Tests/Interface/Var.lean`'s; the ask (`facts`,
   `factsValidity`) is `Tests/Model/Formula/Sums.lean`'s (l.6, 26); its two rules are stated here
   (l.98-102) through `Claim.inject (F := facts) ⟨⟨φ⟩, nofun⟩`,
   `S.theory.known_inject_intro (factsValidity S.level)` and `known_inject_elim`: model
   vocabulary. `docs/no-step-index-usage.md:590,628` cites this file for both. Recommendation:
   for each point, an example in `Examples/` written at the interface, or the point leaves the
   published `Sig`. As it stands a third of the generality of `Sig` is documented by a test.
2. **minor — the docstring and the guide claim a closing at `omegaSig` that the file does not
   contain.** `Extended.lean:10-12`: "(`mailSig`, `factSig`, `omegaSig`), whose clients are
   adequate from every state"; `docs/no-step-index-usage.md:590`: "`Tests/Interface/Extended.lean`
   closes it (`omegaSig`)". At `omegaSig` there is only (l.164-165)
   ```lean
   theorem varClient_omega_wp : ⊢@{omegaSig.iProp} WP varClient {{ v, ⌜v = hl_val(#1)⌝ }} :=
     varClient_wpAt ω
   ```
   The closing `varClient_adequate` (l.73-74) is at `mailSig`, with the variable of rank `0`.
   Recommendation: add the one-line closing (below) or correct both texts.
3. **minor — a code written with raw constructors and a universe.** `Extended.lean:108-110`:
   ```lean
   abbrev evenCell (l : Loc) : S.Code :=
     Code.existsData.{0} fun n : Int =>
       Code.sep ↑(l ↦ hl_val(#n)) (Code.box known(factClaim (n % 2 = 0)))
   ```
   Every other code of the interface tests is written `code(…)`. Either the notation fails here
   (a user's claim under `□` under a binder), which is a defect to pin among the refusals of
   `Codes.lean`, or this is a leftover from before the notation. The same file also spells one
   thing two ways: `S.known (factClaim φ)` (l.98, 101) and `known(factClaim …)` (l.110).
4. **minor — a closing that reaches for the general layer.** `Extended.lean:147-154`: seven
   lines with `iapply pwp_wand` to turn the postcondition `∃ n : Int, ⌜…⌝` of `evenClient_wp`
   into the `⌜φ v⌝` that `Sig.wp_adequacy` asks. `Sig.wp_wand` (`HeapLang/Sig/Triple.lean:74`)
   exists and is not used; stating `evenClient_wp` with `⌜∃ n, …⌝` makes the closing one line.
5. **minor — a pinned message is Lean's.** `Extended.lean:177-185` pins
   "failed to synthesize … Hint: Additional diagnostic information may be available using the
   `set_option diagnostics true` command." The hint is core Lean's and has changed between
   versions. What is to be pinned is that there is no instance:
   `example : True := by fail_if_success (exact (inferInstance : Component (GenMap MonoNat) factSig.Base)); trivial`
   or `#guard_msgs (drop error) in` with a comment.

**To verify with Lean.**
```lean
-- (a) in Extended.lean, replacing lines 108-110
abbrev evenCell (l : Loc) : S.Code :=
  code(∃ n : Int, l ↦ hl_val(#n) ∗ □ known(factClaim (n % 2 = 0)))
-- (b) after line 165
theorem varClient_omega_adequate (σ : State) :
    Adequate varClient σ (fun v => v = hl_val(#1)) :=
  Sig.wp_adequacy (S := omegaSig) varClient_omega_wp σ
```

**Good.** `mailSig` and the example at l.76-79 (the counter's client of `Examples/` closed again
at a signature with two more extensions, in one line) are the best evidence in the package that
specifications at a variable signature compose. `evenClient_wp` is a complete, small use of a
user's ask in an invariant.

---

## 11. `Tests/HeapLang/ProofModeErrors.lean` (182 lines, read in full)

**Purpose.** The refusals of the tactics of HeapLang, of `wp_cofix` and of `solve_ndisj`, each
pinned by its message with `#guard_msgs`. The docstring says "one test per refusal". That is not
accurate: the 15 tests pin 12 messages, which are 10 of the 30 error sites of the three sources
the docstring names and 2 messages of Lean and of Iris-Lean (finding 1).

**Inventory.** Every entry is `#guard_msgs in example … := by <tactic>`; the general layer's
variables (`β d J E r g`) are declared at l.39-42.

| line | tactic | pinned message | from | verdict | why |
|---|---|---|---|---|---|
| 21-27 | `solve_ndisj` at `1 = 1` | "solve_ndisj: the goal is not an inclusion or a disjointness of sets of names / 1 = 1" | `ProofMode/Namespaces.lean:93` | keep | clear |
| 30-37 | `trivial` at `1 = 2` | "Tactic `assumption` failed / ⊢ 1 = 2" | Lean core | restate | pins Lean's text; the point is that the scoped extension of `trivial` leaves its failure as it was |
| 45-49 | `wp_load` at a value | "wp_load: the expression has been reduced to a value, there is no redex left" | `Tactics.lean:797` | keep | clear |
| 52-55 | `wp_load`, no points-to | "wp_load: cannot find a points-to `l ↦{_} _` in the context" | `Tactics.lean:880` | keep | clear |
| 58-66 | `wp_store` at an owned fraction | "wp_store: the points-to Hl of l is at the fraction DFrac.own q: a write needs the whole points-to `l ↦ _` in the spatial context" | `Tactics.lean:867` | keep | says what is needed; prints a constructor (finding 5) |
| 69-77 | `wp_store` at a persistent points-to | "… is at the fraction DFrac.discard: …" | same | keep | same |
| 80-86 | `wp_bind (#1 + #2)` under a branch | "wp_bind: cannot find hl((#1 + #2)) in an evaluation context of hl(if #true then (#1 + #2) else #0)" | `Tactics.lean:344` | keep | clear |
| 89-98 | `wp_apply spec`, the rule's expression occurs nowhere | two lines, see finding 2 | `Tactics.lean:728` | restate (message) | the second line misleads |
| 101-109 | `wp_smart_apply spec` | "… at a subexpression of hl(#3): …" | same | restate (message) | names an expression the user did not write (finding 3) |
| 112-117 | `wp_alloc` of `allocn(#0, #0)` | "wp_alloc: the allocation of 0 locations is stuck: its count is not positive" | `Tactics.lean:1167` | keep | clear |
| 120-125 | the same with `hn : n ≤ 0`, at `twp` | "… of n locations is stuck …" | same | keep | |
| 128-134 | `allocn(#true, #0)` | "wp_alloc: the count hl_val(#true) of the allocation is not an integer: the allocation is stuck" | `Tactics.lean:1214` | keep | clear |
| 137-144 | `wp_cofix` at a masked update | "wp_cofix: fupd β d E E P is not a telescope of universal quantifiers and wands that ends in a weakest precondition whose hypotheses are those of every configuration" | `ProofMode/Cofix.lean:189` | restate (message) | finding 4 |
| 147-152 | `wp_pure +!failOnUnsolved` | "wp_pure: failed to solve side condition (BinOp.plus.eval v hl_val(#1)).isSome = true" | Iris-Lean, `ProofMode/SolveSideCondition.lean:43` | keep | Iris-Lean's text |
| 155-159 | `pure_step` at a value | "pure_step: no pure step in hl(#1)" | `Tactics.lean:460` | keep | clear; the first component of the pair is the positive case |
| 166-175 | (no error) `iinv` whose side condition `solve_ndisj` does not close | the side condition is the first goal | — | move | a positive example in the file of errors; belongs to the `iinv` section of PM |

**Findings.**

1. **major — "one test per refusal" is far from true; most user-facing failures of the tactics
   have no pinned message.** `HeapLang/Tactics.lean` raises an error at 24 sites a user can reach
   (I leave out l.179, 181, 224, internal). Pinned: 8 (l.344, 460, 728, 797, 867, 880, 1167, 1214).
   Not pinned by any test of the package (text search of each message over `Tests/`, with line
   breaks removed):

   | `Tactics.lean` | message | how a user gets it |
   |---|---|---|
   | 165 | "the goal {goal} is not a weakest precondition of HeapLang" | `wp_pures`, `wp_bind`, … at a goal that is not a `gwp`/`twp` |
   | 792 | "{tac}: the goal is not a weakest precondition of HeapLang" | a heap tactic at such a goal |
   | 278 | "no progress" | `wp_expr_simp` with nothing to simplify |
   | 296 | "{e'} is not a value" | `wp_value` at a redex |
   | 366 | "the expression has been reduced to a value, there is no redex left" | `wp_bind` at a value (the pinned one is the heap tactics', l.797) |
   | 800 | the same, the proof mode's variant | a heap tactic at a value, second path |
   | 395 | "no pure step in {e}" | `wp_pure` at `!#l` (the pinned one is `pure_step`'s, l.460) |
   | 401 | "the reduction of {e₁} takes no step" | a `PureExec` of zero steps (perhaps unreachable with the instances that exist) |
   | 461 | "the reduction of {e₁} is not one step" | `pure_step` at a `PureExec` of several steps (perhaps unreachable likewise) |
   | 476 | "pure_step: the goal is not a pure step of HeapLang" | `pure_step` elsewhere |
   | 478 | "pure_step: the step of … leaves goals" | a side condition not solved |
   | 480 | "pure_step: the step of … is to … not to …" | the reduct stated is not the reduct |
   | 622 | "{val} is not a proposition" | `wp_apply` of a term that is not a proof |
   | 627 | "{ty} is not an entailment" | `wp_apply` of a proof of something else |
   | 809 | "no load in {e}" (and "store", "exchange", "fetch and add", "free", "compare and exchange", "allocation") | `wp_load` where the expression has no load |
   | 869 | "cannot find a points-to `l ↦ _` in the spatial context" | `wp_store` with no points-to of `l` at all |

   Also not pinned: `ProofMode/Cofix.lean:212` ("the propositions of {Q} are not those of the
   program logic") and `:217` ("the context is not intuitionistic"); `ProofMode/Namespaces.lean:96`
   ("solve_ndisj: the goal has metavariables") and `:111` ("solve_ndisj: no rule closes the goal",
   the failure a user meets most); `HeapLang/Sig/Triple.lean:111,116` ("wp_start: the goal is not
   the statement of a triple"), which has no test in `Tests/Interface/` either.
   Why it matters: the pinned messages are the ones somebody read and polished; the l.480 one is
   what a user of `Sig.known_cofix_map_pure_step` sees when a body is mistyped
   (`ClaimFamily.lean:28-34`), and nobody has seen it print. Recommendation: one five-line test
   per site (exact code under "To verify with Lean"), then correct the docstring or keep it true.
2. **minor — the refusal of `wp_apply` appends the error of the last place tried, which is the
   least relevant one.** PME:89-93:
   ```
   error: wp_apply: cannot apply gwp β d J r g E hl(!#l) ?Ψ at a subexpression of hl((#1 + #2)):
     wp_apply: cannot apply gwp β d J r g E hl(!#l) ?Ψ to pwp β d J ⊥ E hl(#1) fun v =>
       gwp β d J r g E hl((v(&v) + #2)) Φ
   ```
   The second line is the attempt at the value `#1` under the context `□ + #2`, stated with the
   bound goal `pwp β d J ⊥ E hl(#1) fun v => …`, which the user never wrote
   (`Tactics.lean:718-728`: `err` keeps the last error of the search). At the interface the same
   mechanism produces the message of `Printing.lean:1124-1129` (see there), where it hides the
   reason. Iris-Lean's own message is the first line alone
   (`.lake/packages/iris/Iris/IrisTest/HeapLang/Apply.lean:84,92`). Recommendation: report the
   attempt at the whole expression (the first tried), or none.
3. **minor — `wp_smart_apply` names an expression the user did not write.** PME:101-104: the
   goal is `hl(#1 + #2)`, the message says "at a subexpression of hl(#3)". Iris-Lean pins the
   opposite choice on purpose: "out of pure steps: the error is about the original goal, not a
   mid-reduction one" (`IrisTest/HeapLang/Apply.lean:175`). The comment here ("the refusal is
   after the pure steps") records the divergence without a reason.
4. **minor — the message of `wp_cofix` is not written for a user.** PME:138-140: "… is not a
   telescope of universal quantifiers and wands that ends in a weakest precondition whose
   hypotheses are those of every configuration". The last clause is the model's vocabulary (`r`,
   `g : Conf … → iProp`); the message does not say what to do. The misuse a user is most likely
   to make, `wp_cofix` at a total weakest precondition, has no test: a `twp` goal *is* a weakest
   precondition, so this text would mislead there (to verify with Lean, below).
5. **nit — two messages print Lean's constructors.** "at the fraction DFrac.own q", "at the
   fraction DFrac.discard" (PME:59, 70); the goal shows `l ↦{.own q} v` and `l ↦□ v`. A
   persistent points-to is not "at a fraction": "is persistent (`l ↦□ _`)".
6. **nit — PME:30-37 pins Lean's message of `trivial`** ("Tactic `assumption` failed"), which
   depends on the order of the alternatives of core's `trivial`. `fail_if_success trivial` says
   what the comment says.
7. **nit — the positive example at PME:166-175 shows what the general layer hands the user when
   `solve_ndisj` fails:**
   `exact ⟨⟨Iris.Std.LawfulSet.subset_refl, inferInstance, inferInstance⟩, trivial⟩`, a
   conjunction of the inclusion, two instances and `True`
   (`ProofMode/Invariants.lean:61`: the side condition is `N ⊆ E ∧ RankIn r β ∧ ReadsNative D`).
   At the interface the side condition is `N ⊆ E` alone (`ProofMode/Codes.lean:34`), and that
   case has no test.

**To verify with Lean.** Each of these should be run in this file's section (variables of l.39-42)
and its message read and pinned:
```lean
example (P : iProp B GF) : P ⊢ P := by wp_pures
example (P : iProp B GF) : P ⊢ P := by wp_load
example (l : Loc) (Φ : Val → iProp B GF) : ⊢ gwp β d J r g E hl(!#l) Φ := by wp_pure
example (Φ : Val → iProp B GF) : ⊢ gwp β d J r g E hl(ref(#1)) Φ := by wp_load
example (l : Loc) (Φ : Val → iProp B GF) : ⊢ gwp β d J r g E hl(#l ← #2) Φ := by wp_store
example (Φ : Val → iProp B GF) : ⊢ gwp β d J r g E hl(#1 + #1) Φ := by wp_value
example (Φ : Val → iProp B GF) : ⊢ gwp β d J r g E hl(#1 + #1) Φ := by wp_expr_simp
example (Φ : Val → iProp B GF) : ⊢ gwp β d J r g E hl(#1) Φ := by wp_bind
example (Φ : Val → iProp B GF) : ⊢ twp β d E hl(#1 + #1) Φ := by wp_cofix as IH
example (Φ : Val → iProp B GF) : ⊢ gwp β d J r g E hl(#1 + #1) Φ := by wp_apply (1 : Nat)
example (Φ : Val → iProp B GF) : ⊢ gwp β d J r g E hl(#1 + #1) Φ := by wp_apply (rfl : 1 = 1)
example : Iris.ProgramLogic.Language.PurePrimStep hl(#1 + #1) hl(#3) := by pure_step
example (N : Namespace) (E : NSet Name) : ↑N ⊆ E := by solve_ndisj
-- and at the interface (`open scoped Sig`, `variable {S : Sig}`):
example (P : S.iProp) : P ⊢ P := by wp_start
example (N : Namespace) (E : NSet Name) (p : S.Code) {P : S.Know → S.iProp} [p.Means P]
    (hE : ↑N = E) : inv N p ⊢ |={E}=> True := by
  iintro #H
  iinv H with HP Hclose   -- what is the goal left for `↑N ⊆ E`?
  all_goals sorry
```

**Good.** Short, one comment per test, the messages of the heap tactics say what is needed
("a write needs the whole points-to `l ↦ _` in the spatial context"). The file is the right
shape; it is incomplete, not wrong.

---

## 12. `Tests/HeapLang/ProofMode.lean` (854 lines, read in full)

**Purpose.** The tactics of `HeapLang/Tactics.lean`, of `ProofMode/Cofix.lean` and `iinv`, at the
three weakest preconditions of the general layer (`gwp β d J r g E e Φ`, `pwp β d J g E e Φ`,
`twp β d E e Φ`), by small programs. The docstring says "One example per tactic of
`HeapLang/Tactics.lean` and kind of goal, at `gwp`, `pwp` and `twp`"; that is the intent, not the
state (finding 1). The rest of the docstring (what is left at a value, at a step, at a bind) is
accurate and useful.

**Inventory.** 68 examples, 11 theorems, 6 definitions, in nine sections.

| line | kind | what it pins | verdict | why |
|---|---|---|---|---|
| 29 | def `succ` | `λ x, x + #1` | keep | |
| 32 | example | `wp_let`, `wp_op`, `wp_if`, `wp_pair` one by one, `gwp` | keep | the only use of `wp_let`, `wp_op`, `wp_if`, `wp_pair`, `wp_seq`, `wp_proj` by name outside this file is `wp_if` (2 in `HeapLang/Lib/`) |
| 45, 52 | example ×2 | `wp_pures` at `twp` and at `pwp` | keep | |
| 58 | example | `wp_pure (e)`, `wp_pure`, `wp_pure +!failOnUnsolved` | keep | |
| 66 | example | an unsolved side condition is a goal before the main goal; the reduct is `(BinOp.eval .plus v #1).getD v` | keep | |
| 75 | example | `wp_expr_simp` on a written `Exp.subst`; `wp_finish` | keep | the only test of `wp_finish` |
| 83-106 | trace pin | after a β-step the substitution enters `assert` and `Exp.stuck` | restate | 15 lines of context for one line of goal; `guard_target =ₛ` would pin it (as l.600, 687, 694 do) |
| 109 | example | `wp_rec`, `wp_seq`, `wp_proj` | keep | |
| 121 | example | `wp_inj`, `wp_match` at `twp` | keep | the only test of both (`wp_case`, `wp_closure` run inside `wp_match`) |
| 130 | example | `wp_closure`, `wp_lam` | keep | |
| 137 | example | a test on a variable decided by `omega` from the context (`wpDecideOmega`) | keep | |
| 145 | example | an undecided test stays; `by_cases` then `wp_expr_simp` decides it | keep | the idiom other tests should follow |
| 157, 163 | example ×2 | `wp_value`: the postcondition under the masked update; at a postcondition that is a weakest precondition | keep | the only tests of `wp_value` |
| 173, 185 | example ×2 | `wp_alloc l with Hl`, `wp_store`, `wp_faa`, `wp_load` at `gwp`, at `twp` | keep | two lemma families (`tac_gwp_*`, `tac_twp_*`) |
| 197 | example | `wp_alloc l` with no name for the points-to, `pwp` | keep | |
| 204, 216 | example ×2 | `wp_xchg`, `wp_cmpxchg_fail`, `wp_cmpxchg_suc` at `gwp`, at `twp` | keep; fix the docstring of 216 | finding 2 |
| 229, 258 | example ×2 | `wp_free` at `twp`, at `gwp` | keep | |
| 236, 247 | example ×2 | `wp_cmpxchg with h h` at `gwp`, at `twp`: one goal per outcome | keep | the only proofs that use `tac_twp_cmpXchg`; identical proof text |
| 265 | example | reads from a persistent points-to in the intuitionistic context | keep | |
| 275 | example | a load from an owned fraction | keep | |
| 282 | example | `pointsTo_persist`, then two loads, `pwp` | keep | |
| 292, 302, 312 | example ×3 | `wp_fork` at `gwp`; `wp_fork $$ [Hl]` at `pwp`; `wp_fork` at `twp` | keep | |
| 327 | example | `allocn(#3, #0)`; store and load at an offset by `wp_apply gwp_store_offset (off := 1) rfl $$ Hl` | keep | |
| 340 | example | a load at an owned fraction of an array, `twp` | keep | |
| 350, 357 | example ×2 | allocation at a count that `omega` proves positive; and one it does not: `0 < n` is the second goal | keep | |
| 365 | example | a load at an index of a vector (`gwp_load_offset_vec`) | keep | |
| 375, 378 | def, theorem | `incr`, `incr_spec` (a specification as a wand) | keep | fixture; `incr` is identical to `Tests/ProgramLogic/WeakestPre/HiddenLibrary.lean:27` |
| 389, 402 | example ×2 | `wp_apply incr_spec $$ Hl with Hl`; `wp_smart_apply` the same | keep | |
| 414 | example | `wp_bind (!_)` at hypotheses `r g` | keep | |
| 424, 433 | example ×2 | at the empty `r`, `wp_bind e; wp_load` and `wp_load` alone leave the continuation at `g g` (one statement, two proofs) | keep | |
| 441, 444 | def, example | `add`; `wp_bind` with no argument binds a whole curried call | keep | |
| 451, 462, 474 | theorem, example ×2 | `incr_twp` (a specification as an entailment); `wp_apply` and `wp_smart_apply` of it at `twp` | keep | |
| 487, 493, 501 | theorem, example ×2 | `incr_pwp`; `wp_apply` of a rule for `pwp g` and for `pwp ⊥` at a `gwp r g` goal | keep | the only proofs that use `tac_gwp_of_pwp` and `tac_gwp_of_pwp_bot` |
| 509, 516, 524 | theorem, example ×2 | `masked_spec` (`↑N ⊆ E := by solve_ndisj`); the side condition runs after the rule has fixed the mask | keep | |
| 531, 539 | theorem, example | `split_spec` (`[IntoSep P A₁ A₂]`); the instance is synthesised after `$$ HPQ` | keep | |
| 548, 563, 570 | theorem, example ×2 | `gwp_mask_mono_pure`, "a rule of the shape of `Sig.known_wp`"; premise from a hypothesis (no goal left); premise as a goal (first; the instance and the inclusion last) | keep | a stand-in for an interface rule, since this file is below the interface |
| 580, 592, 606 | theorem, example ×2 | `exchange_spec` (a Lean premise on a resource that only the precondition fixes); premise as `?_`; premise not given, named `hupd` | keep | |
| 621-673 | theorem ×3, abbrev, example ×3 | `true_spec`, `emp_spec`, `trueByDef_spec`: `wp_apply` closes a precondition `True` or `emp`, not one that unfolds to `True` | merge | finding 4 |
| 678, 684, 691 | theorem, example ×2 | `gwp_pure_step_reduct` ("as `Sig.known_intro_pure_step`"); `pure_step` gives the reduct as `wp_rec` and `wp_pure` leave it | keep | pinned by `guard_target =ₛ`, the right device |
| 700, 703, 710 | def, example ×2 | `count`; `wp_cofix` at `gwp` (the hypothesis at `g' g'` is usable after the β-step) and at `pwp` (the spatial context goes into the hypothesis) | keep | |
| 719-747 | trace pin | the coinduction hypothesis quantifies the generalized variables under their names | keep, trim | shows `g'` and `hg` in the context |
| 750 | example | `generalizing!` also reverts `hn` | keep | |
| 767, 780, 796 | example ×3 | `iinv` at a masked update (two invariants at once), around a load in `gwp`, at `twp` with no closing pattern | keep | at `invP`, the general layer's invariant |
| 809, 812 | abbrev, example | `cellN`; `iinv cellN with …` by the namespace at `invAt` | keep | the only test of `intoInv_invAt` |
| 827 | example | `iframe` closes a masked update at one mask | keep | |
| 832, 839 | example ×2 | `ElimAcc.elim_acc (self := elimAcc_gwp_nonatomic _ _ _) trivial`, and at `twp` | document | two instances tested by naming them; says nothing a user can read |
| 848 | example | `trivial` closes `↑(N.@"a") ⊆ E` | keep | |

Uses of each tactic as the first word of a proof line (`grep -E "^\s+(· )?<tactic>( |$)"`):

| tactic | PM | PME | `Tests/Interface` | other `Tests` | `Examples` | `HeapLang/Lib` |
|---|---|---|---|---|---|---|
| `wp_pures` | 39 | 0 | 20 | 33 | 71 | 71 |
| `wp_pure` | 4 | 1 | 2 | 6 | 3 | 2 |
| `wp_rec` | 7 | 0 | 5 | 6 | 22 | 48 |
| `wp_lam` | 1 | 0 | 0 | 0 | 0 | 5 |
| `wp_let` / `wp_seq` / `wp_proj` / `wp_pair` | 3 / 5 / 7 / 2 | 0 | 0 | 0 | 0 | 0 |
| `wp_op` | 11 | 0 | 0 | 0 | 0 | 0 |
| `wp_if` | 1 | 0 | 0 | 0 | 0 | 2 |
| **`wp_if_true` / `wp_if_false`** | **0** | 0 | 0 | 0 | 0 | 2 / 2 |
| **`wp_unop` / `wp_binop` / `wp_case`** | **0** | 0 | 0 | 0 | 0 | 0 |
| `wp_inj` / `wp_closure` / `wp_match` | 1 / 1 / 1 | 0 | 0 | 0 | 0 | 0 |
| `wp_expr_simp` / `wp_finish` / `wp_value` | 3 / 1 / 2 | 0 | 0 | 1 / 0 / 0 | 0 | 0 |
| `wp_bind` | 4 | 1 | 5 | 36 | 14 | 18 |
| `wp_apply` | 18 | 1 | 13 | 0 | 57 | 42 |
| `wp_smart_apply` | 4 | 1 | 0 | 0 | 82 | 18 |
| `wp_fork` | 3 | 0 | 2 | 0 | 12 | 3 |
| `wp_alloc` | 6 | 3 | 5 | 1 | 25 | 16 |
| `wp_load` / `wp_store` | 17 / 6 | 2 / 2 | 11 / 6 | 2 / 1 | 30 / 22 | 21 / 13 |
| `wp_xchg` / `wp_faa` / `wp_free` | 2 / 2 / 2 | 0 | 0 | 0 | 3 / 1 / 0 | 2 / 1 / 1 |
| `wp_cmpxchg_suc` / `_fail` / `wp_cmpxchg` | 2 / 3 / 2 | 0 | 1 / 1 / 0 | 0 | 0 | 1 / 1 / 4 |
| `wp_cofix` | 4 | 1 | 2 | 0 | 1 | 13 |
| `wp_start` | 0 | 0 | 8 | 0 | 42 | 68 |
| `iinv` | 5 | 1 | 18 | 3 | 18 | 24 |
| `pure_step` (as a tactic line) | 0 | 0 | 0 | 0 | 0 | 0 |

(`pure_step` runs as `by pure_step` in a term: PME:159, `ClaimFamily.lean:35`, and as the
default argument of the rules of claims.)

**Findings.**

1. **minor — the docstring promises a complete matrix that the file does not have.**
   "One example per tactic … and kind of goal". Not so:
   - `wp_if_true`, `wp_if_false` (`Tactics.lean:487,489`) have no test anywhere (2 uses each in
     `HeapLang/Lib/`); `wp_unop`, `wp_binop`, `wp_case` (`Tactics.lean:491,493,505`) are called by
     name nowhere in the package; they run only inside `wp_op` and `wp_match`;
   - no program of `Tests/HeapLang/` or `Tests/Interface/` has a unary operation, so `wp_unop`
     and the first alternative of `wp_op` are never run by a test of this scope;
   - the array allocation at `twp` has no positive test: `tac_twp_allocN`
     (`HeapLang/TacticLemmas.lean:433`) is used by no proof of the package (the census gives 0
     users; text search of `allocn` finds a `twp` goal only in the refusal PME:124);
   - most tactics appear at one or two of the three kinds (`wp_value`: `gwp` only; `wp_xchg`:
     `gwp` and `twp`; `iinv`: no `pwp`).
   Recommendation: five more examples (below), and "at `gwp`, and at `pwp`/`twp` where the tactic
   has a separate lemma" in the docstring.
2. **nit — a stale docstring.** PM:215: "The same at `twp`, with `wp_free`." The example
   (l.216-226) has no `wp_free`; `wp_free` at `twp` is the next one (l.229).
3. **minor — the file tests the tactics where they live, so it is no how-to for a user.** Every
   goal is in the model's spelling (`gwp β d J r g E hl(…) Φ`, l.32) with the variables of
   l.21-24; a user writes `WP e @ G ; E {{ Φ }}`. Two fixtures stand in for interface rules
   because the file may not import the interface: `gwp_mask_mono_pure` (l.547, "a rule of the
   shape of `Sig.known_wp`") and `gwp_pure_step_reduct` (l.677, "as
   `Sig.known_intro_pure_step`"). That is correct layering (`scripts/check-layers.py` R4), but
   the docstring should say that the user-level uses are in `Tests/Interface/` and `Examples/`,
   and the guide should not send a reader here for "how do I use `wp_cmpxchg`".
4. **minor — 53 lines for one detail.** `true_spec`, `emp_spec`, `trueByDef_spec` (l.621-664)
   are one statement with three preconditions and the same five-line proof three times, then
   three examples (l.630-673). One lemma with the precondition as a parameter gives the same
   three tests in 20 lines.
5. **minor — the two trace pins carry the whole context.** l.84-100 and l.720-739 print
   `inst✝³ : UCMRA B`, `inst✝² : (X : Type 1) → UCMRA (GF X)`, `inst✝¹ : InvIn GF U`,
   `inst✝ : HeapLangIn B` and seven more lines; the daggers come from the anonymous instance
   binders of `variable` (l.21-22). The first pin needs only its goal (`guard_target =ₛ`). The
   second is worth keeping for `g'`, `hg : ∀ (a : Conf B GF Exp Val), g a ⊢ g' a` and
   `□IH : ∀ k m n, gwp β d J g' g' E …`, which is what a user must understand about
   `wp_cofix`.
6. **nit — l.832-843 test two instances by naming them** (`(self := elimAcc_gwp_nonatomic _ _ _)`)
   on a statement about `accessor … (fun _ => none)`. If the point is that `iinv` works around a
   non-atomic expression when the masks are equal, an `iinv` example says it; as written a
   reader cannot tell what would be lost.

**To verify with Lean.** In this file's section:
```lean
-- the array allocation at twp (no test, no user of tac_twp_allocN): PM:350-354 at `twp`
example (n : Int) (hn : 2 ≤ n) (Φ : Val → iProp B GF)
    (hΦ : ∀ l : Loc, l ↦∗ List.replicate n.toNat hl_val(#0) ⊢ Φ hl_val(#l)) :
    ⊢ twp β d E hl(allocn(#n, #0)) Φ := by
  wp_alloc l with Hl
  iapply hΦ $$ Hl
-- the conditional macros
example : ⊢ gwp β d J r g E hl(if #true then (if #false then #0 else #1) else #2)
    (fun v => iprop(⌜v = hl_val(#1)⌝)) := by
  wp_if_true
  wp_if_false
  ipureintro
  rfl
-- wp_binop and wp_case by name, and a unary operation by wp_unop and by wp_op
example : ⊢ gwp β d J r g E hl(match injl(#1 + #1) with | injl(x) => x | injr(y) => #0)
    (fun v => iprop(⌜v = hl_val(#2)⌝)) := by
  wp_binop
  wp_inj
  wp_case
  wp_pures
  ipureintro
  rfl
-- a unary operation (`~e`, `-e` in Iris-Lean's notation): none in the package's programs
example : ⊢ gwp β d J r g E hl(~#true) (fun v => iprop(⌜v = hl_val(#false)⌝)) := by
  wp_unop
  ipureintro
  rfl
```

**Good.** The best-organised file of the scope: nine sections by kind of step, every example with
a one-line docstring that says what is tested, `guard_target =ₛ` where the goal is the point
(l.600, 687, 694). It tests behaviours that matter and are easy to break: the order of the goals
after `wp_apply` (l.570-577, 592-618), instance synthesis after `$$` (l.539), side conditions
after the rule has fixed the mask (l.516), what `wp_apply` closes by itself (l.630-673). Keep it,
at about 830 lines after findings 4 and 5 and with the five examples added.

---

## 13. `Tests/Interface/Codes.lean` (1086 lines, read in full)

**Purpose.** The notation `code(…)` at a variable signature: which constructor each form gives
(`#guard_expr`), how codes print, what each form means (`Code.Means`, pinned by printing the
instance found), the invariants and handles of the libraries (`HasCode`), meanings through
abbreviations, and the refusals. The docstring says so and is accurate. This file is the nearest
thing the package has to a specification of `S.Code`; a third of it is one mechanism pinned 48
times (finding 1).

**Inventory.** 37 `#guard_expr`, 117 `#guard_msgs` (99 `#check`, one of them an error; 4 traces;
14 failing examples), 34 `example`, 20 definitions. Families are folded; the count of each is
given.

| lines | what | count | what it pins | verdict | why |
|---|---|---|---|---|---|
| 35-43 | `#guard_expr`, connectives | 9 | `∗ -∗ ∨ □ ⌜φ⌝ True False`, nesting and precedence give `Code.sep/wand/or/box/pure` | keep | the grammar; fails if the elaborator changes; independent of printing |
| 45-53 | `#guard_expr`, leaves | 8 | a code is itself; a ranked proposition is `↑A`; `emp` (by `=~`); `known(c)` is `Code.ofClaim c`; `inv N p`; `inv N (A ∗ p)` is `Code.inv … ↑N` | keep | l.52 compares the notation with itself (finding 10) |
| 55-57 | `#guard_expr`, forms codes lack | 3 | `A ∧ B` and `iprop(A ∗ B)` are native codes of the proposition | keep | `∧` is the only one of 15 such forms tested (cross-file §C) |
| 59-74 | `#guard_expr`, binders | 8 | data binders (`Code.existsData/forallData`, several binders, no annotation), a type code (`.carrier`: `Code.exists/forall`), `[∗list]` (`Code.bigSepL`) | keep | |
| 76-83 | `#guard_expr`, `if`, `if h :`, `fun`, no type written | 4 | conditionals and families are Lean's; the type of codes comes from the leaves | keep | |
| 93-148 | `#check` pins, printing | 18 | codes print as `code(…)`, with Iris's precedences; a native code prints as its proposition, `↑A` alone, `iprop(…)` when it reads as a form; `inv N …` prints its code as the proposition reads | keep 10 | l.124 pins `Ty.carrier` and `⋯` |
| 160-206 | `#check (inferInstance : (…).Means _)` | 10 | the meaning found for each form (connectives, pure, native, `known`+`inv`, `∃`, `∀∃`, `[∗list]`, `if`, `if h :`, `∃` over `if`) | keep | the only way to see that the default `Means.pred` was not taken; pins binder names `x`, `x_1` (finding 5) |
| 210-235 | the same, "codes that `code(…)` does not write" | 4 | `Code.ofForm x` has the default; `Code.native` means its proposition; under a carrier quantifier the body has the default | keep 2 | finding 11 |
| 238-247 | abbrev `pointsToZero`, 2 pins | 3 | a native code under an abbreviation, alone and under a binder | merge | into the six of finding 1 |
| 260 | def `isLock` | 1 | the spin lock's handle "with the invariant written in place" | remove | a second definition of `HeapLang.SpinLock.isLock` (`HeapLang/Lib/SpinLock.lean:57`) with `∗` for `∧` (finding 6) |
| 265-277 | pin, `example … := rfl` | 2 | the meaning of the library's `lockInv`; the invariant written in place is the abbreviation's | keep 1 | |
| 279-337 | traces | 2 | after `iinv`: the meaning of the body at `S.known`, the closing update | keep 1 | the user's view of an open invariant; `inst✝¹`, `✝ : Unit`, `x✝` |
| 340-356 | example ×2 | 2 | `Sig.inv_alloc spinLockN code(…)`, in a tactic proof and in a term | keep 1 | |
| 371-380 | `#guard_expr`, handles | 5 | a handle as a leaf is `Code.ofHasCode`; a handle where a code is expected is coerced; `inv N R` as a proposition has the code of the invariant | keep | |
| 383-403 | `#check` pins | 7 | a handle prints under its name in a code, under binders, in a list, as `↑(…)` | keep 4 | |
| 406-424 | `Means` pins | 3 | a handle means itself; a conjunction with a persistent side means what is written | keep | |
| 427-455 | trace | 1 | the invariant that stores a handle opens to the handle under its name | keep | pins `γ'✝`, `lk'✝` that the test itself causes (finding 9) |
| 458-469 | example ×2 | 2 | allocation of an invariant storing a handle; a lock in a lock (`L.acquire_spec` at a code that holds a lock) | keep | the second is the guide's nested-handle case in four lines |
| 480-482 | example `… .form = … .form := rfl` | 1 | the code of the spin lock's handle is the one written by hand, its `∧` a `∗` | move | a test of `HeapLang/Lib/SpinLock.lean`'s `HasCode` instance: beside it |
| 494-508 | `example … : HasCode S.level (…) := inferInstance` | 8 | each library's handle has a code | remove | each library declares that instance (finding 7) |
| 516-521 | `#check` pins | 2 | the counters' handles, reducible, print under their names | keep 1 | |
| 534-573 | pin, `rfl`, trace | 3 | Landin's knot's invariant: meaning, constructors, what `iinv` gives | keep 1 | library internals again |
| 585-643 | abbrev ×18 | 18 | `again`, one abbreviation per form, `counterCode`, `boundCode` | merge | fixtures of the next row |
| 649-857 | `Means` pins through abbreviations | 48 | each of 15 forms under one abbreviation, under two, under two with an argument; the counter's shape | merge to 6 | finding 1 |
| 867-878 | `Means` pins | 2 | the counter library's `mcounterInv`, `ccounterInv` | move | beside the library |
| 889-908 | error pins | 2 | a proposition with no rank and no code, in `code(B ∗ p)` and in `inv N B` | keep 1 | the same text twice |
| 911-922 | error pin | 1 | `S.inv N B` (the word, not the notation): Lean's mismatch | restate | pins Lean's text; the fact is worth a line (finding 3) |
| 925-937 | error pin | 1 | a rank outside the bound (`¬ inv N p`) | keep | |
| 940-966 | error pins | 2 | a code under `∧` and under `▷` | keep, restate (message) | finding 4 |
| 969-976 | error pin | 1 | a leaf that is a family `S.Know → S.iProp` | keep, restate (message) | finding 4 |
| 979-990 | error pins | 2 | the type of codes unknown; the expected type is not one | keep | good messages |
| 993-1004 | error pin | 1 | data in `Type 1`: Lean's mismatch, with `?m.21` | restate | findings 3, 4 |
| 1007-1034 | error pins | 2 | a proposition given to `Sig.inv_alloc`: Lean's mismatch; in a tactic: `icases: IntoWand …` | merge | finding 2 |
| 1041-1064 | error pins | 2 | the two refusals again through `↑` | keep 1 | same text as l.890, 926 |
| 1067-1079 | error pin, example | 2 | `example : S.Code := iprop(…)` is not coerced (`?m.9 ?m.11`); with its type it is | restate | finding 3 |

**Findings.**

1. **major — "Meanings through abbreviations" pins one mechanism 48 times in 281 lines
   (l.577-857).** The mechanism: the search for `Code.Means` unfolds an `abbrev`, and when it
   does not find the specific instance it takes the default `Means.pred` silently
   (`Model/Formula/Meaning.lean:49`), so only a pin of the printed instance shows a regression.
   That is worth testing. But it does not depend on the constructor: the instance of each
   constructor is pinned without abbreviation at l.160-206. The block tests the product: 15 forms
   × {one abbreviation, two, two with an argument}, e.g. `Codes.lean:649-660`:
   ```lean
   /-- info: inferInstance : Code.Means (nativeCode A) fun x => A -/
   /-- info: inferInstance : Code.Means (again (nativeCode A)) fun x => A -/
   /-- info: inferInstance : Code.Means (again (nativeCode (l ↦ hl_val(#0)))) fun x => l ↦ hl_val(#0) -/
   ```
   and the same three for `pureCode`, `claimCode`, `invCode`, `sepCode`, `wandCode`, `orCode`,
   `boxCode`, `existsCode`, `forallCode`, `existsTyCode`, `forallTyCode`, `listCode`, `iteCode`,
   `diteCode`. Each pin also fixes presentation (`fun x =>` when the meaning ignores the
   knowledge and `fun G =>` when not; `#↑x`; `if h : true = true`), so the block breaks on any
   change of printing. Recommendation: six pins, each under two abbreviations with arguments: a
   native code, a claim, an invariant, a list, a conditional, and the binder over a family that
   is the real case (`counterCode B l`, `boundCode 0 l`, l.843-857). About 45 lines.
2. **major — one known defect of the interface is pinned four times in two files, by messages
   that do not name the fix.** A proposition given to a rule that takes a code:
   `Codes.lean:1007-1022` (a term in `have`), `1024-1034` (in `imod`), `Printing.lean:117-130`
   and `131-143` (`Sig.inv_alloc`, `Sig.inv_alloc_self` as terms). The pinned messages:
   ```
   error: Application type mismatch: The argument
     l ↦ hl_val(#0)
   has type
     iProp ?_ ?_
   but is expected to have type
     Sig.Code ?_
   in the application
     @Sig.inv_alloc ?_ ?_ ?_ ?_ N (l ↦ hl_val(#0))
   ```
   ```
   error: icases: IntoWand type class synthesis failed with iprop(?_ ?_ ={?_}=∗[?_] inv N ?_) and l ↦
     hl_val(#0)
   ```
   ```
   error: Type mismatch
     Sig.inv_alloc N ?_
   has type
     ?_ ?_ ⊢ |={?_}=>[?_] inv N ?_
   but is expected to have type
     l ↦ hl_val(#0) ⊢ |={⊤}=> inv N (l ↦ hl_val(#0))
   ```
   This is the first rule a user applies and the first mistake they make: the notation
   `inv N (l ↦ v)` takes the proposition, the rule `Sig.inv_alloc N (l ↦ v)` does not, and the
   fix (`code(…)` or `↑(…)`) is in the test's comment (l.1006-1007), not in any message. The
   second message (the tactic form, `imod Sig.inv_alloc …`, which is how the rule is applied in
   20 of its 23 successful applications in the package: text search over `Tests/`, `Examples/`,
   `HeapLang/Lib/`) is the worst: it speaks of `IntoWand`. Why it matters: four tests record that the authors know;
   a published interface should not have its first rule fail this way. Recommendation (for the
   interface): make the rules' code argument elaborate a proposition (an elaborator for the
   argument, or a form of the rules stated with `[HasCode S.level P]`), or failing that a custom
   error. For the tests: one pin in term mode and one in tactic mode, in this file only.
3. **minor — pins that contain metavariable numbers or Lean's own text.**
   `Codes.lean:999` (`?m.21 → S.Code`), `1071` (`iProp ?m.9 ?m.11`), and Lean's "Application
   type mismatch"/"Type mismatch" wording at l.912-919, 994-1001, 1009-1016, 1068-1073. The
   numbers change with any change of elaboration order (a Lean bump, an edit of the notation);
   l.1019 and l.1030 use `set_option pp.mvars false in`, l.1003 and l.1075 do not. Recommendation:
   `pp.mvars false` everywhere a metavariable can print; for messages that are Lean's, pin the
   fact (`fail_if_success`, or `#guard_msgs (drop error) in`) and keep the text in a comment.
4. **minor — the messages of `code(…)` are correct and precise, and do not say what to do.**
   - l.890-894: "the proposition B has no rank (no instance of `HasRank`) and no code (no instance
     of `HasCode`), so it is not a code: a leaf of a code is a code, a proposition with a rank in
     the bound of the codes, or a proposition with a code, as a library's handle". It lists what
     a leaf may be; it does not say "give `B` a rank (`[HasRank B r]`, guide §4)". "The bound of
     the codes" is the model's phrase; the user knows `S.bound`.
   - `Printing.lean:267-272`: the same text for a triple written in a code,
     `code({{ P }} e @ G ; E {{ v, RET v; l ↦ v }})`. This is what every Iris user tries (a
     specification stored in an invariant), and the answer is the claim
     `known({{ p }} e {{ v, q }})`; the message should say it.
   - l.941-949: "a code has no `∧`, and the form is not a proposition of the level of the codes:
     Application type mismatch: The argument p has type S.Code but is expected to have type
     S.iProp in the application BI.and p". The nested Lean error leaks `BI.and p`; "a proposition
     of the level of the codes" is opaque. What to do (use `∗` when a side is persistent, or
     write the conjunction of the meanings as a proposition with a rank) is not said.
   - l.970-973: "a leaf of a code is a code or a proposition of its level, and P has the type
     S.Know → S.iProp". The mistake is the meaning `P` written for the code `p`; one clause would
     say so.
   - l.994-1001: `code(∃ x : Type 1, ⌜x = x⌝)` gets Lean's mismatch of sorts with
     `?m.21 → S.Code`; the limit (the data of a signature are in `Type`) is in the comment only.
   The good ones, to keep as they are: l.980 ("the type of the code is not known; write it,
   `(code(…) : S.Code)`") and l.986.
5. **minor — the names a user gives to the variables of a code are lost when the invariant is
   opened, and five pins record it as expected.** `Codes.lean:159`: "the instances name the bound
   variables `x`"; l.174: `code(∃ v, l ↦ v ∗ p).Means fun G => iprop(∃ x, l ↦ x ∗ P G)`; l.179:
   `∀ x, ∃ x_1, ⌜x = x_1⌝ -∗ Q G`; l.443:
   `∗Hclose : (∃ x x_1, c ↦ x_1 ∗ Lock.isLock x x_1 R) ={⊤ \ ↑N,⊤}=∗ emp` for a code written
   `∃ (γ : L.name) (lk : Val), …`; l.559-560 (the knot); `Printing.lean:1253-1274` ("the meaning
   binds `x` (`Code.Means.exists`), not `f`"). The guide concedes it (§4: "instance search does
   not keep the name the code gives it"). `ProofMode/Cofix.lean:144` already has `renameBinders`
   for the coinduction hypothesis (PM:737 shows `∀ k m n`), so the package knows how to carry
   names. Recommendation: carry them here too (in `iinv`'s instance or in the delaborator), then
   one pin that shows the user's names.
6. **minor — a second `isLock`, and six tests that are tests of the spin lock's internals.**
   `Codes.lean:260-262` re-defines the handle of `HeapLang/Lib/SpinLock.lean:57`; l.265-356 and
   l.480-482 depend on `locked`, `spinLockN`, `lockInv` and on the exact `.form` of the
   library's code. A change of the spin lock breaks them without any change of `code(…)`.
   Recommendation: a local body (as `Par.parBody`) for the tests of the notation; the two pins
   about the library (`lockInv`'s meaning, the `.form` equation) beside the library.
7. **minor — eight examples that re-find an instance the library declares.** l.494-508, e.g.
   `example … : HasCode S.level (SpinLock.isLock γ lk R) := inferInstance`, where
   `HeapLang/Lib/SpinLock.lean:65` declares exactly that instance (likewise
   `TicketLock.lean:94`, `RwSpinLock.lean:90`, `LockedQueue.lean:67`, `Mailbox.lean:56`,
   `Spawn.lean:52`, and the fields `Lock.isLock_hasCode`, `TaskQueue.isQueue_hasCode`). They
   fail only if a library drops its instance, which its clients (`Examples/NestedLocks.lean`,
   `SentHandles.lean`) catch. The header says "Every handle of `HeapLang/Lib/` has its code",
   which eight examples cannot check for a library added later.
8. **minor (unsure until run) — `▷` over a proposition is accepted and stores `True`; the only
   test of `▷` is its refusal over a code.** The later of this logic is `True`
   (`Model/Logic/Pred.lean:102`: `protected def later (_ : Pred M) : Pred M := Pred.pure True`),
   and every `▷ P` has the rank zero (`Model/Tower/HasRank.lean:113`:
   `instance later (P : IProp I B GF) : HasRank iprop(▷ P) Rank.zero := ⟨fits_later _ P⟩`).
   `code(▷ $P)` elaborates the proposition `▷ P` and takes it as a leaf
   (`ProofMode/CodeNotation.lean:152, 269-283`), and a leaf with a rank in the bound is its native
   code. So `code(▷ B)` with `B` of no rank, the leaf refused at l.890, should be accepted, and
   `inv N (▷ B)` is then an invariant of `True`, allocated from nothing. An Iris user writes
   `inv N (▷ P)` out of habit, and a user refused at `B` may try `▷ B`. The guide says "`S.iProp`
   … has no `▷`" (`docs/no-step-index-usage.md:249-250`) and lists `▷` among the forms that are
   "the native code of a proposition when it is one" (l.269-270). If Lean confirms, either
   `code(…)` and `inv N …` refuse `▷` always, with "this logic has no later; write `P`", or the
   behaviour is pinned and the guide says what it stores.
9. **nit — a pin with daggers that the test causes.** l.430-431: `γ γ'✝ : Lock.name S`,
   `lk lk'✝ : Val`, because the pattern `⟨%γ', %lk', Hc, #Hl⟩` (l.449) shadows the section
   variables `γ'`, `lk'` (l.367). The `✝ : Unit` of every trace after `iinv` (l.287, 314, 436,
   554) is inherited from Iris-Lean (`intoAcc_inv` has `X := Unit` there too:
   `.lake/packages/iris/Iris/Iris/Instances/Lib/Invariants.lean:99`).
10. **nit — l.52 compares the notation with itself**:
    `#guard_expr (code(inv N p ∗ p) : S.Code) =ₛ (Code.sep (inv N p) p : S.Code)`; l.53 pins the
    constructor.
11. **minor (unsure) — a meaning that falls to the default is pinned without comment.**
    l.222-235: under a quantifier over the carrier, the leaf `Code.native (lift S.rank x) ⋯`
    means `(Code.native (lift S.rank x) ⋯).pred G`, the default; outside a binder the same leaf
    means `lift S.rank y` (l.218), and other bodies under the same binder get their meaning
    (l.769-792). The block's header (l.159) reads "The meaning found, not the default
    `Code.pred`". Either `Means.native` does not fire under a binder (its proof argument,
    `Model/Formula/Meaning.lean:52-56`), a defect, or it is intended and a comment should say
    why.
12. **nit — `if h :` codes have no delaborator.** l.196 prints
    `Code.Means (if _h : φ then p else q) fun G => if h : φ then P G else Q G`, where the `if` of
    l.190 prints inside `code(…)`.
13. **minor — the quantifier over a type code is tested only in the model's words, and is used
    nowhere.** `code(∃ x : .carrier, …)` and `code(∀ x : .carrier, …)` give `Code.exists`,
    `Code.forall` (l.69-72). Their tests have the body
    `Code.native (lift S.rank x) (fits_lift S.rank x)` (l.69-72, 124-126, 223-235) or a body that
    ignores the variable (`⌜x = x⌝ ∗ A`, l.619-625, 769-792). No example and no library writes
    such a binder (text search of `.carrier`, `Ty.carrier`, `TyCode` in `Examples/`,
    `HeapLang/Lib/`, `HeapLang/Sig/`: nothing), and the guide's table of the forms of a code
    (`docs/no-step-index-usage.md:261`) has `∃ x : α, P` only. With finding 11, the one
    meaning a user could want from it is the default. For the lead: either it is a form of the
    published notation (then one example where a code quantifies over stored propositions, in
    the interface's words, and a row in the guide), or it leaves `code(…)` and these eleven pins
    go with it.

**To verify with Lean.** In a section with `variable {S : Sig} {p : S.Code}` and
`open scoped Sig`:
```lean
-- finding 8: is the later of an unranked proposition a code, and what does it mean?
example (B : S.iProp) : S.Code := code(▷ B)
#check fun (B : S.iProp) => (inferInstance : (code(▷ B) : S.Code).Means _)
example (N : Namespace) (B : S.iProp) : ⊢ |={⊤}=> inv N (▷ B) := by
  imod Sig.inv_alloc N code(▷ B) $$ [] with #H
  · iintro !>; itrivial   -- or whatever closes `▷ B`
  iexact H
-- the refusals with no test (see cross-file §C): each should print its message
example : S.Code := code(∃ (x : Nat) y, ⌜x = y⌝)        -- "a code quantifies with explicit binders"?
example : S.Code := code(p → p)                          -- "a code has no `→`"
example : S.Code := code(<pers> p)                       -- "a code has no `<pers>`"
example [L : HeapLang.Lock S] (γ : L.name) (lk : Val) : S.Code := code(L.isLock γ lk _)
                                                         -- the variant "and has a code …: give its arguments"
```

**Good.** The grammar by `#guard_expr … =ₛ …` (l.35-83, 371-380) is the right device: one line
per form, independent of printing, and it reads as the specification of the notation. The
`Means` pins of l.160-206 are a sound answer to a silent default. The refusals for an unknown
type (l.980, 986) are model messages. The handle section (l.365-471) shows in 100 lines what
replaces Iris's nested invariants, with a lock in a lock in four lines (l.465-469).

---

## 14. `Tests/Interface/Printing.lean` (1407 lines, read in full)

**Purpose.** What the user reads: the forms of `HeapLang/Sig/Notation.lean` as they print (the
words of the signature, and the model's terms that rules and tactics leave, each printed back in
the notation by a delaborator of `HeapLang/Sig/Printing.lean`), the errors of the forms, the
statements of 21 theorems of libraries, examples and tests and of 17 rules of the interface, and
the goals after the tactics. The docstring is accurate. The file imports five other test files,
four examples and two libraries (l.3-13): it is the top of the test graph, and it breaks when
any of them changes a statement.

Counts: 132 `#guard_msgs` (117 `#check`, 13 examples with 22 `trace_state`, 2 error examples),
2 `#guard_expr`, 3 unguarded examples, 8 pinned errors; 48 pins with `whitespace := lax`.

**Inventory.**

| lines | what | pins | what it pins | verdict | why |
|---|---|---|---|---|---|
| 39-64 | the masked update | 5 | `\|={E}=> P`, `\|={E,∅}=>[G] P`, `P ={⊤}=∗ Q` (as a statement: `⊢ …`) | keep | round trip of the notation |
| 65-100 | the weakest preconditions | 7 | `WP e {{ … }}`, `@ E`, `@ G ; E`, `WP[r, g]`, total `[{ … }]` | keep | |
| 101-116 | `inv` | 3 | of a code, of a proposition, of an invariant | keep | |
| 117-145 | a proposition given to `Sig.inv_alloc`, `Sig.inv_alloc_self` | 2 errors, 1 example | Lean's "Type mismatch" | merge | the defect of Codes finding 2, third and fourth pin; the only occurrence of `Sig.inv_alloc_self` in the tests is this failure |
| 146-176 | the known claims | 6 | `known(WP …)`, `known[G](…)`, total `… at 3`, `at n + 1`, a stored update, a claim in a code | keep 5 | l.173 is a code (Codes.lean) |
| 177-203 | the triple claims | 5 | `known({{ p }} e {{ v, q }})`, total, in a code under a binder; a triple claim with precondition `True` prints as a call claim | keep | l.199-203 is a subtle case, well chosen |
| 204-233 | a triple in a proposition | 5 + 2 `#guard_expr` | prints as a triple; unfolds to `□ ∀ Ψ, P -∗ (∀ v, Q -∗ Ψ v) -∗ WP …` ("Iris-Lean's, with no later") | keep | the `#guard_expr` are the definition of the form |
| 234-255 | four propositions of that shape that are not triples | 4 | each prints as it is | keep | tests the delaborator's guard; the best four pins of the file |
| 256-266 | a triple in a proposition with no knowledge | 2 errors | "a triple in a proposition names its knowledge: `{{ P }} e @ G ; E {{ v, RET w; Q }}`" | keep | good message |
| 267-277 | a triple in `code(…)` | 1 error | the refusal "has no rank … and no code …" | keep, restate (message) | Codes finding 4 |
| 278-293 | the plain weakest precondition | 3 | `WP[plain] e @ G ; E {{ Φ }}` | keep | |
| 295-387 | the model's spellings | 18 | `fupd S.bound (S.level.dec S.known) E ∅ P`, `pwp …`, `gwp …`, `twp …`, `p.handle ↑N`, `S.inv`, `S.known (S.callClaim …)`, … print in the notation; three with no notation print as `S.level.gwpAt G J r g E e Φ` | keep | one per delaborator; reaches below the interface on purpose |
| 388-449 | the words of the signature, of its level and theory | 12 | `S.fupdAt`, `S.level.fupdAt`, `S.wpAt`, `S.gwpAt`, `S.level.gwpAt`, `S.level.twpAt`, `S.theory.wpAt`, `S.theory.wp`, `S.theory.twp`, `S.theory.known` | keep | one per delaborator |
| 450-465 | the types of the level | 3 | `S.Know → S.Claim → S.iProp`, `S.Code`, `S.bound` | keep | |
| 469-479 | `heapSig` | 2 | default arguments not printed | keep | |
| 483-506 | the signature of a form | 2 errors, 1 info | no signature in the context; two; a type names it | keep | l.494-495 pins a line break inside a list (finding 5) |
| 510-695 | statements of libraries, examples and tests | 21 | `#check @X` of `Par.par_wp`, 3 of `SpinLock`, `Callback.exchange_known`, 4 of `Examples.Twice`, `RecursiveMailbox.take_spec`, `Total.countdown_spec`, `LandinsKnot.main_total_spec`, 3 of `Saved`, 2 of `Linking`, `Iterate.iter_spec`, 3 of `HeapLang.LandinsKnot` | keep 3, remove 18 | finding 1 |
| 699-883 | statements of the rules of known claims | 17 | `#check @Sig.known_le`, `known_wp_triple`, `known_wp`, `known_intro_pure_step(_triple)`, `known_cofix_pure_step(_triple)`, `known_cofix_map_pure_step(_triple)`, `triple_adequacy`, `total_triple_adequacy`, `wp_wand`, `known_consequence_triple`, `known_twp(_triple)`, `known_of_twp(_triple)` | keep 2, remove 15 | finding 1 |
| 890-962 | `Par.par_wp` proved again, 4 traces | 1 | goals after `wp_alloc`/`wp_pures`, `iinv`, `wp_store`, `imod Hclose` | restate | finding 2 |
| 964-1060 | `SpinLock.tryAcquire_spec` proved again, 3 traces | 1 | after `wp_start`; after `iinv` (the plain weakest precondition, `Hclose`); after `wp_cmpxchg_suc` | restate | finding 2 |
| 1062-1121 | `SpinLock.acquire_spec` proved again, 2 traces | 1 | after `wp_cofix` (`g'`, `hg`, `□IH`, `WP[⊥, g']`); after `wp_apply … with %b Hb` | keep, restate | findings 2, 4 |
| 1123-1137 | `wp_apply Sig.known_wp_triple` at `WP[plain]` | 1 error | the refusal | keep, restate (message) | finding 3 |
| 1139-1174 | `Sig.known_intro_pure_step`, `wp_apply Sig.known_wp`, 3 traces | 1 | the goals at the generated knowledge | keep | the only test of the scope that applies either rule |
| 1176-1182 | `wp_apply Sig.known_wp $$ Hc HΦ` leaves no goal | 1 | no message | keep | `#guard_msgs in` with nothing to guard (finding 7) |
| 1184-1203 | `wp_apply Sig.known_wp_triple $$ Hc [] HΦ`, 1 trace | 1 | the goal of `[]` is the meaning of the precondition | keep | |
| 1205-1251 | `iinv` at a code variable, at `S.known` and at `G`, 2 traces | 2 | `P S.known`, `P G`; `iinv N with …` by the namespace (l.1247) | keep | the only test of `iinv` by namespace at the interface |
| 1253-1274 | `iinv` at `code(∃ f : Val, …)`, 1 trace | 1 | "the meaning binds `x`, not `f`" | restate | Codes finding 5 |
| 1276-1329 | `wp_apply` of a library's triple, `ispecialize`, 3 traces | 1 | at what is known the meaning is `P S.known` | keep 1 trace | |
| 1331-1400 | a triple in the context, 3 traces | 2 | under a quantifier it prints as a triple; under its `□` alone, as the proposition (`∀ Φ_1, …`) | keep | "as in Iris-Lean" |

**Findings.**

1. **major — 38 pins copy the statements of 21 theorems and 17 rules (l.508-883, 376 lines);
   they test the libraries' statements, not printing.** What each protects, "this statement
   prints in the signature's notation with no term of the model", is shown by three of them. The
   rest fail when a binder is renamed, an instance binder named, a default argument added or a
   library's statement improved, none of which is a regression of printing. They pin:
   - instance binder names and anonymous instances: `[inst : Component (GenMap TokenR) S.Base]`
     (l.516, 525, 534), `[inst : FragmentIn … S.nodes]` (l.568);
   - the names of default arguments: `autoParam (E ⊆ E') Sig.known_wp_triple._auto_1 →
     autoParam (toVal e = none) Sig.known_wp_triple._auto_3` (l.711-712, and l.723-724, 736,
     746, 758, 769, 828);
   - a universe name: `{α : Type u_1}` (l.774, 788);
   - the statements of five test files that are imported for this only (`Par.par_wp` l.514,
     `Total.countdown_spec` l.582, three of `Saved` l.594-606, two of `Linking` l.615-622,
     `Iterate.iter_spec` l.647).
   Every rule pinned at l.699-883 except one is applied in `Examples/` or `HeapLang/Lib/`
   (text search of each name), so a broken rule is caught there; the exception,
   `Sig.known_cofix_pure_step_triple`, is applied nowhere in the package (occurrences:
   its declaration `HeapLang/Sig/Claims.lean:170`, this pin l.751-762, and the model's rule of
   the same name), so the pin is its only "use". Recommendation: keep `SpinLock.acquire_spec`
   (a triple with a code parameter), `Total.countdown_spec` or `main_total_spec` (a total one),
   `Sig.known_wp_triple` and `Sig.triple_adequacy`; delete the other 34. If a listing of the
   interface's rules is wanted for readers, the guide's table is its place, generated, not
   pinned.
   What these pins show about the interface itself (for the lead; not defects of the test):
   - the instance arguments of the rules are named in some and not in others: `[hp : Code.Means
     p P] [hq : …]` (`known_wp_triple` l.708-709, `known_consequence_triple` l.824-826,
     `known_twp_triple` l.836), `[h : …]` (`known_wp` l.720, `known_intro_pure_step` l.744,
     `known_cofix_map_pure_step` l.790, `known_twp` l.846, `known_of_twp` l.873, `known_le`
     l.700), anonymous (`known_intro_pure_step_triple` l.732-733, `known_cofix_pure_step_triple`
     l.753-754, `known_cofix_pure_step` l.766, `known_cofix_map_pure_step_triple` l.777,
     `known_of_twp_triple` l.854);
   - the pure step is a default argument in the four single rules
     (`autoParam (PurePrimStep e e') …`) and an explicit premise in the two family rules
     (`(∀ (i : α), PurePrimStep (e i) (e' i)) →`, l.782, 795), which is why `ClaimFamily.lean`
     writes each program twice;
   - `Linking.twice_wp` prints in the level's word, `S.level.gwpAt G (Linking.incrSpec f) ⊥ ⊥ E
     hl(…) fun v => iprop(…)` (l.610-612): linking has no notation (see §6);
   - `Saved.saved_runs` prints `S.savedProp S.known γ DFrac.discard known(Saved.runs f)`
     (l.590-591): saved propositions have no notation;
   - the premise of `Sig.known_of_twp_triple` (l.857-865) is a rule of nine implicit arguments
     stated inside the rule, seven lines when printed.
2. **major — the goals after the tactics are pinned on three proofs copied from elsewhere
   (l.890-1121, 232 lines), with the whole context each time.**
   - l.931-962 is `Par.par_wp` (`Tests/Interface/Par.lean:34-63`) line for line, with four
     `trace_state`. It is the third copy of that proof in the package
     (`Tests/ProgramLogic/WeakestPre/HeapLangBasic.lean`, `Par.lean`, here).
   - l.1028-1060 restates `HeapLang.SpinLock.tryAcquire_spec` and proves it differently from the
     library: the library has `iinv Hinv with (Hl | ⟨Hl, Hγ, HR⟩)` and `iintro !> {$Hl}`
     (`HeapLang/Lib/SpinLock.lean:111-117`); the copy has `iinv … Hclose`,
     `imod Hclose $$ [Hl]`, `· ileft; iexact Hl`, `imodintro` (l.1040-1044). The copy shows
     `Hclose`, which the library's proof no longer uses: the test pins an idiom the library
     left.
   - l.1105-1121 is `HeapLang.SpinLock.acquire_spec` (`SpinLock.lean:125-137`) line for line.
   Each trace prints 9 to 14 lines of context for 1 to 3 lines that are the point, and the
   context is where the churn is: `inst✝¹ : Component (GenMap TokenR) S.Base`,
   `inst✝ : Code.Means R P`, `✝ : Unit`, `a✝ : n = 0 ∨ n = 1`, `x✝ : S.Generated G` (l.900,
   902, 968, 974, 990, 1065, 1071, 1145, 1211, 1212, 1279, 1284 and the repeats). Two of these
   are the test's own doing: `%_` in the pattern (l.941) and `fun G _ =>` (l.1167).
   Recommendation: five traces on local examples of ten lines with named binders, one per thing
   a user must recognise: after `wp_start`; after `iinv … Hclose` (the plain weakest
   precondition, the closing update); after `wp_cofix`; after `wp_apply` of a triple; after
   `Sig.known_intro_pure_step`. With the other goal tests trimmed to one trace each, the section
   is about 250 lines instead of 520.
3. **minor — the refusal of a claim at the plain weakest precondition does not give its
   reason, and its pin has metavariable numbers.** l.1124-1129:
   ```
   error: wp_apply: cannot apply iprop((∀ v, Q v G -∗ ?m.103 v) -∗
       WP[?m.101, ?m.102] hl(v(&f) #()) @ G ; ?m.100 {{ ?m.103 }}) at a subexpression of hl(v(&f) #()):
     wp_apply: cannot apply WP[?m.101, ?m.102] hl(v(&f) #()) @ G ; ?m.100
       {{ ?m.103 }} to WP[plain] hl(v(&f)) @ G ; E {{ v, WP[plain] hl(v(&v) #()) @ G ; E {{ Φ }} }}
   ```
   The reason is in the test's comment (l.1123: "A claim does not run in the plain weakest
   precondition") and in the guide (`docs/no-step-index-usage.md:333-334`: "a triple does not,
   since a call does not run across the change of mask"). The user is in this state after every
   `iinv` (l.907, 1002), with a goal that differs from the one they wrote by `[plain]`. The
   message shows the rule and, as its detail, the attempt at the value `f` (PME finding 2). A
   line "the goal is the plain weakest precondition (`WP[plain]`, left by `iinv`): a claim or a
   triple does not apply there" would end the search. The pin needs
   `set_option pp.mvars false in` (as l.128, 140 have).
4. **minor — what `wp_cofix` adds to the user's context is in the model's words, pinned without
   a comment and not explained in the guide.** l.1073-1081:
   ```
   g' : Conf S.Base S.GF Exp Val → S.iProp
   hg : ∀ (a : Conf S.Base S.GF Exp Val), ⊥ a ⊢ g' a
   …
     □IH : (… -∗ Φ hl_val(#())) -∗ WP[g', g'] hl(v(&HeapLang.SpinLock.acquire) v(&lk)) @ G ; ⊤ {{ Φ }}
     ⊢ WP[⊥, g'] hl(v(&HeapLang.SpinLock.acquire) v(&lk)) @ G ; ⊤ {{ Φ }}
   ```
   The user wrote `WP e @ G ; ⊤ {{ Φ }}` and now reads `WP[⊥, g']`, a variable `g'` of type
   `Conf S.Base S.GF Exp Val → S.iProp` and a hypothesis `hg` they will never use. The guide
   (§7, l.430-433) says "The hypothesis `IH` is the goal, usable after a step of the program"
   and nothing of `g'`, `hg` or the two positions of `WP[r, g]`. Either the tactic hides them
   (clear `hg` when the goal does not need it; print `g'` as an opaque name), or the guide
   shows this very trace and says what to ignore.
5. **minor — `whitespace := lax` on 48 of 132 pins: in the file that pins printing, the layout
   of everything long is not pinned, and the expected texts are re-wrapped by hand.** E.g.
   l.681-684, where a line starts with an arrow and an instance is cut in the middle:
   ```
   info: @HeapLang.LandinsKnot.landinsKnot_total_spec : ∀ {S : Sig} (p : Val → S.Code) (q : Val → Val
     → S.Code)
     {P : Val → S.Know → S.iProp} {Q : Val → Val → S.Know → S.iProp} [∀ (v : Val), Code.Means (p v)
       (P v)]
   ```
   (also l.538-539 `hl(…) @` / `G ; ⊤ {{ … }}`, l.596-597 `|={⊤}=> inv` / `Saved.cellN (…)`,
   l.834-839). A reader of the test does not see what Lean prints, and a real layout problem
   (l.669-676, a precondition printed over seven lines with `{{` alone on a line) is neither
   pinned nor visible as a problem. The one exact pin of a message fixes a bad break, l.494-495:
   ```
   error: the signature of this form is not determined, and the context has several: [S,
    _S']; write its type, `⊢@{S.iProp} …` or `(… : S.iProp)`
   ```
   Recommendation: exact pins (no `lax`) for the few long outputs kept, and for the message the
   list last or on its own line.
6. **minor — the errors of the forms are pinned for 2 messages of 13.**
   `HeapLang/Sig/Notation.lean` raises ten different messages in its macros and three in `sig%`.
   Pinned: "a triple in a proposition names its knowledge" (l.258, 263) and the two "is not
   determined" (l.485, 494). Not pinned by any test (text search over `Tests/`): "a weakest
   precondition of a signature is not stuck: no `?`" (`Notation.lean:181`), "a total weakest
   precondition has no hypothesis of coinduction" (196), "the plain weakest precondition is
   partial: `{{ … }}`" (203), "a claim has no knowledge: `known[G](…)`" (290, 296, 302, 308), "a
   total triple claim is written `[{ p }] e [{ v, q }] at n`" (292, 298), "a claim with a
   measure is total: `[{ … }]`" (304), "a total call claim has a measure: `… [{ … }] at n`"
   (310), "a triple claim is written in `known(…)` or `known[G](…)`; a triple has `RET`: …"
   (323), "a total triple claim is written in `known(…)` or `known[G](…)`" (326), "the signature
   of this form is not the one of the context" (71). The one of l.323 is the first a user meets
   (a triple written without `RET`). Exact inputs under "To verify with Lean".
7. **nit — small things.** l.1177: `#guard_msgs in` before an example that prints nothing
   (the example alone says the same under `--wfail`). l.173-176, 194-197, 267-277, 457-460 are
   pins about codes and belong to `Codes.lean`; the refusal text of l.268-272 is pinned four
   times in the package (`Codes.lean:890`, `901`, `1057`, here) and quoted in the guide (l.275).
   l.488, 497: the `info:` lines after the errors pin what the elaborator prints after recovery.

**To verify with Lean.** In this file's `Forms` section (variables of l.35-37):
```lean
-- the messages of the forms that have no test (finding 6)
#check (WP e ? {{ Φ }} : S.iProp)
#check (WP[r, g] e @ G ; E [{ Φ }] : S.iProp)
#check (WP[plain] e [{ Φ }] : S.iProp)
#check (known({{ p }} e @ G ; E {{ v, l ↦ v }}) : S.iProp)
#check (known({{ p }} e [{ v, l ↦ v }]) : S.iProp)
#check (known([{ p }] e {{ v, l ↦ v }} at n) : S.iProp)
#check (known(WP e {{ v, l ↦ v }} at n) : S.iProp)
#check (known(WP e [{ v, l ↦ v }]) : S.iProp)
#check ({{ p }} e {{ v, l ↦ v }} : S.iProp)
#check ([{ p }] e [{ v, l ↦ v }] at n : S.iProp)
```
and: remove `(whitespace := lax)` at l.541, 599, 678, 694, 841 and read what Lean prints
(finding 5); put `set_option pp.mvars false in` before the example of l.1131 and check that the
message is stable (finding 3); check whether "the signature of this form is not the one of the
context" (`Notation.lean:71`) can be reached at all (I could not construct an input from
reading: the hole must be an unassigned metavariable that does not unify with the only
signature of the context).

**Good.** The first 480 lines are a specification of the notation that a user can read: each
form as written and as printed, the model's term behind it printed back, the four near-triples
that must not print as triples (l.234-255), and the unfolding of a triple pinned by
`#guard_expr` (l.210-211, 222-223). The package has 47 delaborators (33 in
`HeapLang/Sig/Printing.lean`, 3 in `HeapLang/Sig/Triple.lean`, 11 in
`ProofMode/CodeNotation.lean`); I went through their heads and found a pin for each in this file
or in `Codes.lean` (by reading, not by running: a head could still be reached only through
another path). That is why the 33 pins of l.295-465 are not redundant with each other: each is
another term that must print as the same form. The two `sig%` messages say what to write. The
`iinv` pair at a code variable (l.1205-1251) shows in twenty lines what "the meaning at a
knowledge" is.

---

## 15. Cross-file findings

### X1. major — six of the fourteen files are not tests: they are the package's only examples of features of the interface, and the guide cites them as such

| File | The feature it is the only worked example of | Cited by | Written at the interface? |
|---|---|---|---|
| `Tests/Interface/Var.lean` | a user's ghost constructor (`Sig.ExtGF`) | guide l.589-590; imported by `Extended.lean` | no: `Carrier`, `lift`, `repr`, `lift_repr`, `fits_pointsTo`, `own`, `ownNamed_*`, `GhostIn`, `RankIn` |
| `Tests/Interface/Extended.lean` | a user's ask (`extAsks`), a rank above `ω` (`rank`), a signature with three extensions | guide l.590, 628 | partly: `Claim.inject`, `S.theory.known_inject_intro/_elim`, `Code.existsData.{0}`, `pwp_wand` |
| `Tests/Interface/Linking.lean` | linking against a call specification | guide l.712; README l.162 | no: `S.level.gwpAt G J ⊥ ⊥ E`, `CallSpec.*`, `gwp_mono_callSpec`, `gwp_of_empty` |
| `Tests/Interface/Saved.lean` | saved propositions (`Sig.savedProp_*`), stored updates, a handle in an invariant | guide l.346; imported by `Printing.lean` | mostly; agreement and persistence are the model's `savedProp_agree`, `savedProp_persist` |
| `Tests/Interface/Total.lean` | a total triple proved by induction | guide l.425; imported by `Adequacy.lean`, `Printing.lean` | yes |
| `Tests/Interface/Adequacy.lean` | four of the six adequacy statements | — | yes, with three helper lemmas a user would need |

For each feature the owner's criterion gives two choices: it is part of the published interface,
and then it has an example in `Examples/` written in the interface's words (which for `ExtGF`,
asks and linking means adding those words to `HeapLang/Sig/`); or it is not, and it leaves `Sig`
and the guide. (The same choice is open for one form of `code(…)`, the quantifier over a type
code, which no example or library writes: §13 finding 13.) Today the test directory hides that
the choice has not been made. `ExtGF`,
`extAsks`, `rank` have no user outside `HeapLang/Sig/` except `Extended.lean:52,84,159` (text
search). `Sig.savedProp_*` have no user except `Saved.lean`. The four adequacy forms have no user
except `Adequacy.lean:60,65,71,85`.

### X2. major — about 1,300 of the 4,446 lines are copies, or tests of something other than what the file is about

| What | Where | Lines | Copy of |
|---|---|---|---|
| 38 statement pins | `Printing.lean:508-883` | 376 | the statements of 21 theorems and 17 rules |
| three proofs with traces | `Printing.lean:890-1121` | 232 | `Par.lean:34-63`, `HeapLang/Lib/SpinLock.lean:101-137` |
| 42 of the 48 meanings through abbreviations | `Codes.lean:577-857` | about 240 | each other (one mechanism, 15 forms × 3) |
| 8 `HasCode` examples | `Codes.lean:486-510` | 25 | the instances the libraries declare |
| the spin lock's and the knot's internals | `Codes.lean:251-359, 476-482, 527-575` | about 160 | tests of two libraries, with a second `isLock` (l.260) |
| `Linking.lean` | whole file | 82 | `Tests/ProgramLogic/Knowledge/Ambient.lean` at `S.Base`, `S.GF` |
| `Lock.lean` | whole file | 46 | a remark of the guide |
| `Total.countdown`, `Par.par`, `Adequacy.load` | 3 programs and their proofs | about 75 | `Tests/ProgramLogic/WeakestPre/HeapLangBasic.lean:113, 147, 226` (older style, outside this scope) |
| `true_spec`/`emp_spec`/`trueByDef_spec` | PM:621-673 | 35 of 53 | each other |
| refusal pins repeated | `Codes.lean:901, 1041-1064`, `Printing.lean:117-143, 267-277` | about 70 | `Codes.lean:890, 926, 1007` |

Names defined more than once across `Tests/`, `Examples/`, `HeapLang/Lib/` (text search of each
definition): `runs` ×4 (`Saved.lean:32` with `↑iprop(True)`; `Examples/Callback.lean:49`,
`LockClient.lean:81`, `LockedCallback.lean:66` with `code(True)`); `isLock` (`Codes.lean:260`,
`HeapLang/Lib/SpinLock.lean:57`, `TicketLock.lean:80`); `par` (`Par.lean:23`,
`HeapLangBasic.lean:147`; `HeapLang/Lib/Par.lean:34` is another program); `parN` (`Par.lean:26`,
`HeapLang/Lib/Par.lean:30`); `countdown` ×2; `load` ×2; `incr` (PM:375 =
`Tests/ProgramLogic/WeakestPre/HiddenLibrary.lean:27`; three more in `HeapLang/Lib/Counter.lean:36`,
`Examples/Twice.lean:50`, `Ambient.lean:109`); `twice` ×3 (`Ambient.lean:34`,
`Examples/Twice.lean:28`, `Examples/TaskQueue/Clients.lean:35`); `cellN` (PM:809, `Saved.lean:65`);
`counterCode` (`Codes.lean:639`, `Examples/LockedCallback.lean:70`, `NestedLocks.lean:66`);
`member`, `memberBody`, `member_beta`, `member_known` (`ClaimFamily.lean`,
`Examples/TaskQueue/Clients.lean:115-137`). None is a clash (namespaces differ); each is a search
that returns several answers, and `runs` is two different claims under one name.

### X3. major — the refusals: the claims of coverage are not true, and the first mistake a user makes has the worst message

Messages pinned by a test, by source (text search of each message over `Tests/`; the unit is the
error site for the tactics, where a few sites share a text, and the message elsewhere):

| Source | User-facing errors | Pinned | Not pinned |
|---|---|---|---|
| `HeapLang/Tactics.lean` | 24 sites (27 less 3 internal) | 8 | 16 (table in §11) |
| `ProofMode/Cofix.lean` (`wp_cofix`) | 3 | 1 | "the propositions of … are not those of the program logic"; "the context is not intuitionistic" |
| `ProofMode/Namespaces.lean` (`solve_ndisj`) | 3 | 1 | "the goal has metavariables"; "no rule closes the goal" |
| `HeapLang/Sig/Triple.lean` (`wp_start`) | 1 (2 sites) | 0 | "wp_start: the goal is not the statement of a triple" |
| `HeapLang/Sig/Notation.lean`, macros | 10 | 1 | 9 (list in §14 finding 6) |
| `HeapLang/Sig/Notation.lean`, `sig%` | 3 | 2 | "the signature of this form is not the one of the context" |
| `ProofMode/CodeNotation.lean` | 10 | 6 | "a code quantifies with explicit binders"; "code(…): not a level" (internal); "the rank of the proposition … is not determined"; the refusal "… and has a code …: give its arguments, or its type" |
| | **54** | **19** | **35** |

Against that: PME's docstring says "one test per refusal"; the guide says
"`Tests/Interface/Codes.lean` pins each message" (`docs/no-step-index-usage.md:272`). Of the form
"a code has no `c`", two connectives of fifteen are tested (`∧`, `▷`:
`ProofMode/CodeNotation.lean:143-158` lists `→ ↔ ∗-∗ -∗? ¬ <pers> <affine> <absorb>`,
`[∗list] k ↦ x`, `[∧list]`, `[∨list]`, `[∗map]`, `[∗set]` besides).

Messages that are pinned and are not good enough to publish (quoted in the file sections):
1. a proposition given to a rule that takes a code: Lean's "Application type mismatch … `iProp ?_
   ?_` … `Sig.Code ?_`", and in a tactic "icases: IntoWand type class synthesis failed"
   (`Codes.lean:1007-1034`, `Printing.lean:117-143`); four pins, no message of the package;
2. `wp_apply` at the plain weakest precondition (`Printing.lean:1124-1129`): no reason;
3. `wp_apply`'s detail line, the attempt at the last subexpression (PME:89-93);
4. the leaf refusal, which describes and does not instruct, also given for a triple in a code
   (`Codes.lean:890-894`, `Printing.lean:267-272`);
5. "a code has no `∧` … in the application BI.and p" (`Codes.lean:941-949`);
6. `wp_cofix`: "… whose hypotheses are those of every configuration" (PME:138-140);
7. data in `Type 1`: Lean's mismatch with `?m.21 → S.Code` (`Codes.lean:994-1001`).

The good ones show the standard the others should meet: "wp_store: the points-to Hl of l is at
the fraction …: a write needs the whole points-to `l ↦ _` in the spatial context" (PME:59); "the
type of the code is not known; write it, `(code(…) : S.Code)`" (`Codes.lean:980`); "a triple in a
proposition names its knowledge: `{{ P }} e @ G ; E {{ v, RET w; Q }}`" (`Printing.lean:258`);
"the signature of this form is not determined: write its type, …" (`Printing.lean:485`).

### X4. minor — pinned text that will change for reasons unrelated to the package

| Kind | Where | Why it churns |
|---|---|---|
| metavariable numbers | `Codes.lean:999` (`?m.21`), `1071` (`?m.9 ?m.11`); `Printing.lean:1125-1128` (`?m.100`-`?m.103`) | elaboration order; `pp.mvars false` is used at `Codes.lean:1019, 1030`, `Printing.lean:128, 140` and missing here |
| Lean's own messages | `Codes.lean:912-919, 994-1001, 1009-1016, 1068-1073`; `Printing.lean:120-125, 132-137`; `Extended.lean:178-183` ("failed to synthesize … Hint: Additional diagnostic information …"); PME:31-33 ("Tactic `assumption` failed") | reworded by Lean releases |
| Iris-Lean's message | PME:148 ("failed to solve side condition …") | Iris-Lean's to change |
| hygiene names in traces | every trace: `inst✝¹`, `inst✝`, `✝ : Unit`, `a✝`, `x✝`; `Codes.lean:430-431` `γ'✝`, `lk'✝` | the number of anonymous instances; three are caused by the test's own patterns (`%_`, `fun G _`, shadowed variables) |
| auto-param and universe names | `Printing.lean:711-712, 723-724, 736, 746, 758, 769, 774, 788, 828` | a default argument added or reordered |
| instance binder names | `Printing.lean:516, 525, 534, 568`; `[hp : …]`, `[h : …]` in 9 rule pins | naming an instance binder |
| layout | 48 pins with `whitespace := lax` (not pinned), `Printing.lean:494-495` (pinned break in a list) | `format.width`, hand re-wrapping |
| an instance name | `Extended.lean:188` (`Sig.BaseOf.heapIn`) | acceptable: the name is the point |

No `sorry`, no `TODO`/`FIXME`, no `set_option` that relaxes a check in the 14 files (text search
for `TODO|FIXME|sorry|workaround|hack`; the only options are `pp.mvars false`, 4 times).

### X5. minor — defects and workarounds that the tests record as the expected behaviour

Each is a pin or a comment that says, in effect, "this is how it is"; a reader of the published
tests will take each as intended.

1. A proposition given to `Sig.inv_alloc` is a type error; the code is written `code(…)` or `↑(…)`
   (`Codes.lean:1006-1034`, `Printing.lean:117-145`).
2. A proposition whose type is not yet the signature's is not coerced: `example : S.Code :=
   iprop(…)` fails, `(… : S.iProp)` works (`Codes.lean:1066-1079`).
3. The names of the variables a code binds are lost when the invariant is opened: `∃ x x_1, …`
   (`Codes.lean:159, 174-179, 443, 559-560`; `Printing.lean:1253-1274`; guide §4 concedes it).
4. Under a quantifier over the carrier a native code has the default meaning
   (`Codes.lean:222-235`, unsure whether intended).
5. A dependent conditional of codes prints raw (`Codes.lean:196`).
6. `wp_cofix` leaves `g'` and `hg` in the model's types (`Printing.lean:1073-1074`; PM:728-730).
7. After `iinv` the goal is `WP[plain]`, where `wp_apply` of a claim fails with a message that
   does not say so (`Printing.lean:907, 1002, 1124-1129`).
8. At the general layer an unsolved side condition of `iinv` is the conjunction
   `(N ⊆ E ∧ RankIn r β ∧ ReadsNative D) ∧ True` (PME:166-175).
9. A user's ghost constructor written as an `abbrev` needs its algebra declared "in one step"
   (`Var.lean:29-30`, unsure whether still needed).
10. A family of claims is stated with its bodies written out a second time
    (`ClaimFamily.lean:23-32`).
11. `✝ : Unit` in every context after `iinv`: inherited from Iris-Lean (its `intoAcc_inv` has
    `X := Unit` too), not this package's.

### X6. minor — what has no test (questions "features with no test at all", (c))

Tactics (`HeapLang/Tactics.lean`), by text search of each tactic name at the start of a proof
line over `Tests/`, `Examples/`, `HeapLang/Lib/` (table in §12):
- `wp_unop`, `wp_binop`, `wp_case`: called by name nowhere in the package. `wp_binop` and
  `wp_case` run inside `wp_op` and `wp_match`. No program of `Tests/`, `Examples/` or
  `HeapLang/Lib/` has a unary operation (`~e`, `-e`: text search of `Exp.unop`, `UnOp.`, `hl(~`,
  `hl(-`), so `wp_unop`, the first branch of `wp_op` and `subst_unop` never run.
- `wp_if_true`, `wp_if_false`: no test (2 uses each in `HeapLang/Lib/`).
- `wp_alloc` of an array at `twp`: no test, no proof; `tac_twp_allocN`
  (`HeapLang/TacticLemmas.lean:433`) is referenced by `Tactics.lean:1198` only.
- `wp_start`: 8 uses in `Tests/Interface/`, no test of a refusal.
- `solve_ndisj`: its successes are tested in `Tests/Model/Inv/Namespaces.lean` (outside this
  scope) and at PM:577, 848; one refusal is pinned (PME:21, a goal of another shape); its failure
  on a goal of the right shape ("no rule closes the goal"), the one a user meets, has no test.
- `iinv` whose side condition fails at the interface (`↑N ⊆ E` alone): no test.
- At the interface (`Tests/Interface/`) there is no use of `wp_xchg`, `wp_faa`, `wp_free`,
  `wp_cmpxchg with`, `wp_smart_apply`, `wp_value`, `wp_bind` with no argument or the array rules;
  PM tests them at the general layer and `Examples/`, `HeapLang/Lib/` use them at a signature.

Rules of `HeapLang/Sig/` (text search of each name; a statement pin `#check @X` is not counted
as a test of the rule):
- applied nowhere in the package: `Sig.inv_acc` (`Sig/Invariants.lean:54`; the guide's table of
  §5 lists it; the one mention outside `Sig/` is a docstring, `HeapLang/Lib/RwSpinLock.lean:139`),
  `Sig.known_cofix_pure_step_triple` (`Sig/Claims.lean:170`), `Sig.wp_mono`, `Sig.fupd_wp`,
  `Sig.twp_mono`, `Sig.twp_fupd`, `Sig.fupd_twp` (`Sig/Triple.lean:77-95`);
- applied only inside `HeapLang/Sig/`: `Sig.twp_total` (`Sig/Triple.lean:61`), and the `_wand`
  forms `known_cofix_map_pure_step_triple_wand`, `known_cofix_pure_step_triple_wand`,
  `known_of_twp_triple_wand`;
- applied in `Examples/` or `HeapLang/Lib/` and in no test: `Sig.known_le`,
  `known_intro_pure_step_triple`, `known_intro_pure_step_triple_wand`,
  `known_consequence_triple`, `known_cofix_map_pure_step`, `known_cofix_pure_step`,
  `known_twp_triple`, `known_twp`, `known_of_twp_triple`, `known_of_twp`,
  `Sig.total_triple_adequacy`, `Sig.inv_ofForm`, `Sig.gwp_of_wp`, `Sig.wp_wand`, `Sig.wp_fupd`,
  `Sig.twp_wand`; `Sig.inv_alloc_self` occurs in the tests only in an example that must fail
  (`Printing.lean:131-143`);
- applied by a test of this scope: `Sig.inv_alloc` (9 applications), `Sig.inv_alloc_open`
  (`Par.lean:68`), `Sig.known_wp_triple` (`ClaimFamily.lean:59`, `Printing.lean:1200`; refused at
  1137), `Sig.known_wp` (`Printing.lean:1171, 1182`), `Sig.known_intro_pure_step`
  (`Printing.lean:1167`), `Sig.known_cofix_map_pure_step_triple` (`ClaimFamily.lean:46`),
  `Sig.triple_adequacy` (`Extended.lean:79`), `Sig.wp_adequacy` (`Extended.lean:74, 149`), the
  four other adequacy forms (`Adequacy.lean`), `Sig.savedProp_alloc/_update/_update_halves`,
  `Sig.storedUpdate_intro/_elim` (`Saved.lean`); the instances `Sig.fromAssumption_known`
  (`Printing.lean:1171`, `$$ Hf` with a known claim at a generated knowledge) and
  `Sig.asEmpValid_emp_entails` (`ClaimFamily.lean:49`, `ihave Hc := IH (!b)`).

So the tests of the interface apply 4 of the 15 rules of known claims; total claims
(`known_twp*`, `known_of_twp*`), `known_le` and the rule of consequence are tested by the
examples only. That is acceptable if the examples are the tests; then the 17 statement pins of
`Printing.lean` have no purpose.

`ProofMode/`: `nclose_root` (`ProofMode/Namespaces.lean:40`) has no user at all (l.42 uses
Iris-Lean's `_root_.nclose_root`). Every instance of `ProofMode/Codes.lean`,
`ProofMode/Invariants.lean`, `ProofMode/Cofix.lean` is reached by a test (`intoInv_handle` only
by `Printing.lean:1247`, `intoInv_invAt` only by PM:816).

The census (`docs/publication-review-2/census/out/census.tsv`) was used as a first filter only.
Two of its rows were wrong for this purpose, as the lead warned: it has `Sig.known_wp` and
`Sig.known_intro_pure_step` without the uses under `#guard_msgs` (`Printing.lean:1167-1182`),
and it cannot see instances and tactics. Each "no user" above is from a text search.

### X7. minor — docstrings and titles that say more than the file does (question (e))

| Where | Says | Is |
|---|---|---|
| PME:7-8 | "pinned by their messages, one test per refusal" | 10 of the 30 error sites of the three sources it names |
| PM:7 | "One example per tactic of `HeapLang/Tactics.lean` and kind of goal" | five tactics have none; most have one or two kinds |
| PM:215 | "The same at `twp`, with `wp_free`." | no `wp_free` in the example |
| `Extended.lean:10-12`, guide l.590 | the clients of `mailSig`, `factSig`, `omegaSig` "are adequate from every state"; "closes it (`omegaSig`)" | no adequacy at `omegaSig` |
| guide l.272 | "`Tests/Interface/Codes.lean` pins each message" | 6 of 10 |
| `Codes.lean:486-490` | "Every handle of `HeapLang/Lib/` has its code" | eight examples that restate eight instances |
| `Adequacy.lean` docstring | three results | four (`load_terminates`) |
| `Par.lean` title | "A closed program" | never taken to `Adequate` |
| `Saved.lean` name | saved propositions | also stored updates and stored handles |
| `Lock.lean` | a test | two unused lemmas |
| guide l.346 | `Saved.lean` as the case study of an invariant in an invariant | a five-line lemma |

Traces of an earlier state of the design (what I take to be legacy; each is unsure as to
history, certain as to the present text):
- `Printing.lean:1040-1044` proves the spin lock's rule with `Hclose`/`imod`/`ileft`, where the
  library now writes `iinv … ` with no closing name and `iintro !> {$Hl}`.
- `Extended.lean:108-110` builds a code with `Code.existsData.{0}`, `Code.sep`, `Code.box`.
- `Saved.lean:32` writes `↑iprop(True)` where the examples write `code(True)`.
- `Iterate.lean:39, 44` decides a conditional with `isimp only [decide_true]`; PM:145-154 shows
  `wp_expr_simp`.
- `Total`, `Par`, `Adequacy.load` redo `HeapLangBasic.lean`, which keeps the style from before
  the heap tactics (`wp_bind; iapply twp_load $$ Hl`).
- `Linking.lean` is the model's linking with the signature's base.

### X8. nit — one thing, several spellings, across the tests a reader compares

- `l ↦# n` (`Par.lean:32`, `Var.lean:83`, `Total.lean:31`) and `l ↦ hl_val(#n)` (everything
  else, and every printed goal).
- `S.known (factClaim φ)` and `known(factClaim …)` in one file (`Extended.lean:98, 110`).
- `↑(parBody l)` (`Par.lean:38`), `code(…)` (most), raw constructors (`Extended.lean:108`) for
  the code of an invariant.
- three idioms for an undecided conditional (`Iterate.lean:37-44`, PM:148-153,
  `ClaimFamily.lean:50-53`).
- `Sig.inv_alloc N code(…) $$ [Hl] with #Hinv` in a tactic, `Sig.inv_alloc N code(…)` as a term,
  and `iinv … Hclose` + `imod Hclose` against `iinv …` + `iintro !> {$Hl}` for closing.

---

## 16. Counts: tests per feature

A "test" is an `example`, a `theorem` or a pin (`#guard_msgs`, `#guard_expr`) of the 14 files.

| Feature of the interface | Tests | Where |
|---|---|---|
| the forms of the notation, written and printed (one pin per delaborator head and more) | 78 pins, 2 `#guard_expr` | `Printing.lean:32-479` |
| the signature of a form (`sig%`) | 3 | `Printing.lean:481-506` |
| the errors of the forms | 2 pins (1 message of 10), and 1 refusal of a triple in `code(…)` | `Printing.lean:256-277` |
| statements print in the notation | 38 pins | `Printing.lean:508-883` |
| the grammar of `code(…)` (constructor per form) | 37 `#guard_expr` | `Codes.lean:35-83, 371-380` |
| codes as they print | 27 pins | `Codes.lean:93-148, 383-403, 516-521` |
| `Code.Means` (meaning found, not the default) | 71 pins | `Codes.lean:160-247` (16), `265-271`, `406-424` (3), `534-539`, `649-878` (50) |
| handles of libraries (`HasCode`) | 5 `#guard_expr`, 10 pins, 1 trace, 3 examples, 8 instance examples | `Codes.lean:365-510` |
| refusals of `code(…)` and of the coercion | 15 pins, 6 messages of 10 | `Codes.lean:889-1079` |
| goals after the tactics, at the interface | 17 examples, 26 traces | `Printing.lean:885-1400`, `Codes.lean:279-337, 427-455, 549-573` |
| `Sig.inv_alloc` | 9 applications in 6 files, and 3 that must fail | `Codes.lean:343, 356, 460`, `Printing.lean:145, 936`, `Par.lean:38`, `Saved.lean:72`, `Var.lean:92`, `Extended.lean:120`; failing: `Codes.lean:1021, 1033`, `Printing.lean:130` |
| `Sig.inv_alloc_open` | 1 | `Par.lean:68` |
| `Sig.inv_alloc_self`, `Sig.inv_acc`, `Sig.inv_ofForm` | 0 | — |
| `iinv` at the interface | 18 uses | Printing 6, Codes 4, Par 2, Saved 2, Var 2, Extended 2 |
| triples: `wp_start` | 8 uses, no refusal | Printing 3, Lock 2, Total, Iterate, ClaimFamily |
| a triple in a proposition, as a hypothesis | 1 theorem, 2 examples, 7 pins and 4 near-misses | `Iterate.lean`, `Printing.lean:204-255, 1331-1400` |
| rules of known claims (15 in `HeapLang/Sig/Claims.lean`) | 4 rules applied: `known_wp_triple` ×2 (+1 refused), `known_wp` ×2, `known_intro_pure_step` ×1, `known_cofix_map_pure_step_triple` ×1; 11 rules: 0 | `ClaimFamily.lean`, `Printing.lean:1123-1203` |
| total claims (`known_twp*`, `known_of_twp*`) | 0 (printing only: 4 pins) | — |
| total triples | 1 theorem, 3 closings | `Total.lean`, `Adequacy.lean` |
| adequacy | 5 of the 6 statements of `HeapLang/Sig/Adequacy.lean` applied (not `Sig.twp_total`); 1 of the 2 for triples (not `Sig.total_triple_adequacy`) | `Adequacy.lean:60, 65, 71, 85`, `Extended.lean:74, 79, 149` |
| saved propositions, stored updates | 8 theorems, 1 example | `Saved.lean` |
| extension points of `Sig` | `ExtRes`: 1 signature and 4 checks of components; `ExtGF`: 2 signatures; `extNodes`: 1; `extAsks`: 1; `rank`: 1 | `Extended.lean:51, 84, 159, 170-190` |
| linking | 3 theorems, none in the interface's words | `Linking.lean` |
| the tactics, general layer | 68 examples, 2 traces | PM |
| the refusals of the tactics | 15 pins, 10 of 30 sites | PME |

Features with no test at all in the scope: `wp_if_true`, `wp_if_false`, `wp_unop`, `wp_binop` and
`wp_case` by name, a unary operation, the array allocation at `twp`; any refusal of `wp_start`;
35 of the 54 messages (X3); `Sig.inv_acc`, `Sig.inv_alloc_self` (positive), `Sig.inv_ofForm`;
11 of the 15 rules of known claims, among them every rule of total claims, `Sig.known_le` and
the rule of consequence; `Sig.total_triple_adequacy`; `Sig.wp_wand`, `Sig.wp_mono`,
`Sig.wp_fupd`, `Sig.fupd_wp`, `Sig.gwp_of_wp` and their total forms; `code(▷ P)` accepted;
13 of the 15 connectives that a code refuses; the binders a code refuses.

---

## 17. Answers to the questions

**(a) Specification of the interface, or repetition?**

| File | Specification of | Repeats |
|---|---|---|
| `Printing.lean:32-506` | the notation, its delaborators, `sig%` | 6 pins about codes repeat `Codes.lean` (l.117-143, 173-176, 194-197, 267-277, 457-460) |
| `Printing.lean:508-883` | — | the statements of 38 declarations |
| `Printing.lean:885-1400` | what the user sees after `wp_start`, `iinv`, `wp_cofix`, `wp_apply`, the rules of claims | three proofs of `Par.lean` and `HeapLang/Lib/SpinLock.lean` |
| `Codes.lean:29-250` | `S.Code`: grammar, printing, `Means` | — |
| `Codes.lean:251-575` | handles in codes (365-471) | internals of the spin lock and of the knot; 8 declared instances |
| `Codes.lean:577-881` | `Means` through an abbreviation (6 cases) | itself, 42 times |
| `Codes.lean:882-1081` | the refusals | 4 texts pinned twice |
| PM | every tactic's behaviour, at the general layer | three identical `True`-precondition tests |
| PME | 10 refusals | — |
| `ClaimFamily.lean` | the family rule of triple claims | — |
| `Iterate.lean` | a triple as a hypothesis under coinduction | overlaps `Examples/Twice.lean:34` |
| `Par.lean` | the base case at a signature; `Sig.inv_alloc_open` | `HeapLangBasic.lean:147` at the layer below |
| `Adequacy.lean` | four adequacy statements | `load` of `HeapLangBasic.lean:226` |
| `Saved.lean` | saved propositions, stored updates | `runs` (three examples) |
| `Extended.lean` | the wiring of `Sig`, three extended signatures | fixtures of two other tests |
| `Total.lean` | a total triple by induction | `HeapLangBasic.lean:113-139` |
| `Var.lean` | (a library and an example, no test) | — |
| `Linking.lean` | — | `Tests/ProgramLogic/Knowledge/Ambient.lean` |
| `Lock.lean` | — | a weakening of `L.acquire_spec`, `L.release_spec` |

Duplication between `Tests/Interface/`, `Tests/HeapLang/`, `Examples/` and `HeapLang/Lib/`: the
table and the list of names in X2. Between `Tests/Interface/` and `Tests/HeapLang/` there is
almost none (PM is at the general layer, `cellN` is the one shared name); the duplication is
`Tests/Interface/` against `Tests/ProgramLogic/` (three programs, linking), against
`HeapLang/Lib/` (the spin lock: a second `isLock`, two proofs, three statements, its invariant's
meaning; the knot: three statements, its invariant's meaning; the counters) and against
`Examples/` (`runs`, `member*`, `counterCode`, `twice`, seven statements).

**(b) Fixtures and libraries.** Imported by other files of the scope: `Var.lean` (by `Extended`),
`Total.lean` (by `Adequacy`, `Printing`), `Par.lean`, `Saved.lean`, `Linking.lean`,
`Iterate.lean` (by `Printing`). The scope imports as fixtures
`Tests/ProgramLogic/Knowledge/Ambient.lean` (by `Linking`), `Tests/Model/Formula/Sums.lean` (by
`Extended`), `Examples/RecursiveMailbox`, `Examples/CounterClient` (by `Extended`), four examples
and two libraries (by `Printing`), eight libraries (by `Codes`). Not imported by anything:
`Adequacy`, `ClaimFamily`, `Codes`, `Extended`, `Lock`, `Printing`, PM, PME.
Declarations that are interface or library content:
- `Var.lean:27-65` (`VarF`, `auth`, `frag`, their ranks, `alloc`, `agree`, `update`): a library
  of a ghost variable; `Examples/` or `HeapLang/Lib/`.
- `Adequacy.lean:43-56` (`initial_pointsTo`, `initial_nodup`, `initial_allocated`): what a user of
  a `_pointsTo` adequacy statement needs; beside `Sig.wp_adequacy_pointsTo`, for `l ∈ ls`.
- `Extended.lean:96-102` (`factClaim`, `known_fact`, `fact_of_known`): the rules of a user's ask;
  they show that the interface has no word for "the claim of an ask" (`Claim.inject (F := facts)
  ⟨⟨φ⟩, nofun⟩`).
- `Saved.lean:32` `runs`: the claim "this closure runs", defined four times; one definition.
- `Lock.lean:23, 33`: `HeapLang/Lib/Lock.lean` or deletion.
- `Linking.lean:28-77`: the interface of linking that does not exist.
- `Total.countdown_spec`, `Par.par_wp` (with a closing), `Saved.stored_handle`: examples that
  the guide cites.
- PM:548 `gwp_mask_mono_pure`, PM:678 `gwp_pure_step_reduct`: stand-ins for `Sig.known_wp` and
  `Sig.known_intro_pure_step`, correct as fixtures of a file that may not import the interface.

**(c) Coverage.** Pinned and unpinned refusals: X3, with the tables of §11 (tactics) and §14
finding 6 (notation) and §13 (codes). Declarations with no test: X6.

**(d) Through the interface only?**

| File | Below the interface | A gap of the interface? |
|---|---|---|
| `Lock`, `Total`, `Iterate`, `ClaimFamily`, `Par` | nothing | — |
| `Adequacy` | the premise `pointsTo l' (DFrac.own 1) o` of the `_pointsTo` statements | minor: the statement hands the user the raw points-to |
| `Saved` | `savedProp_agree`, `savedProp_persist` | yes: three `Sig.savedProp_*` rules, two missing |
| `Var` | `Carrier`, `lift`, `repr`, `lift_repr`, `fits_pointsTo`, `own`, `ownNamed_*`, `GhostIn`, `RankIn` | yes: `ExtGF` is offered and nothing above the model supports it |
| `Extended` | `Claim.inject`, `S.theory.known_inject_intro/_elim`, `Code.existsData.{0}`, `pwp_wand`; class names of the model in the instance checks (on purpose) | yes for asks; the rest is the test's choice |
| `Linking` | everything | yes: no interface for linking |
| `Codes` | constructors of `Code` in `#guard_expr` (on purpose); `Code.ofForm`, `Code.native`, `lift`, `.carrier` at l.208-235; `HasRank A Rank.zero` in every statement about a proposition | `HasRank`/`Rank.zero` are words the user must write; no `Sig` spelling |
| `Printing` | the model's `fupd`, `gwp`, `pwp`, `twp` at l.295-387 (on purpose: delaborators); `Conf S.Base S.GF Exp Val` in the context after `wp_cofix` (l.1073) and in `variable` (l.35-36) | the second: `WP[r, g]` is a form of the interface whose arguments have a type the interface does not name |
| PM, PME | the general layer by design (`scripts/check-layers.py` R4) | no |

**(e) Names, docstrings, titles; legacy.** X7.

**The questions of the first brief.**
- *Would each test fail if the feature broke?* Yes for the `#guard_expr`, the `Means` pins, the
  message pins, PM. No, or not for that reason, for: the 8 `HasCode` examples (they restate
  declared instances); the two `rfl` examples `Codes.lean:274-277, 542-546` (both sides come
  from the same elaborator); `Codes.lean:52` (notation against notation); PM:832-843 (the
  instance under test is named in the proof, so the test passes if instance search no longer
  finds it); the 48 pins under `whitespace := lax` as tests of layout; `Lock.lean` (nothing can
  fail there that 50 other applications do not catch).
- *User-visible text or churn?* X4. The message pins of the package's own messages are
  user-visible text and worth pinning; the statement pins and the full contexts of the traces
  are churn.
- *Can a reader find "how do I write X"?* In PM yes (sections by kind of step, a docstring per
  example), but at the general layer's spelling. In `Printing.lean:32-479` yes for the notation.
  In `Codes.lean` yes for the grammar and the refusals, no for the middle (l.251-881, where the
  libraries' internals and the abbreviation matrix are). For "how do I link", "how do I add a
  ghost constructor", "how do I add an ask", the reader is sent to tests written below the
  interface.
- *Guide, doc-test, or delete?* To the guide: `Lock.lean` (as two sentences), the trace after
  `wp_cofix` and after `iinv`, a table generated from `Printing.lean:32-479`. To `Examples/`:
  `Total`, `Var`, `Par` (closed), and `Linking`/the asks if their interface is made. Beside the
  libraries: the pins of `lockInv`, `knotInv`, `mcounterInv`, `ccounterInv` and the `.form`
  equation (`Codes.lean:265-277, 480-482, 534-546, 867-878`). Deleted: 34 statement pins, 42
  abbreviation pins, 8 instance examples, two proof copies, `Lock.lean`.
- *Tests that pin a defect or a workaround:* X5. No `TODO`, no `sorry`.
- *Are the messages good?* X3: four are models, seven are not fit to publish, 35 have never
  been looked at in a test.

---

## 18. Where the scope is larger than needed, and a lean version

| File | Now | Lean version | How |
|---|---|---|---|
| `Printing.lean` | 1407 | about 670 | forms kept, in one-line docstrings where they fit (as `Codes.lean` writes them): 450 → 300; 4 statement pins instead of 38: 376 → 45; 5 traces on local examples instead of three copied proofs, the other goal tests with one trace each: 520 → 250; the 9 untested messages of the forms: + 50; `sig%`: 25 |
| `Codes.lean` | 1086 | about 620 | abbreviation matrix 281 → 45; library internals and instance examples 195 → 40 (moved beside the libraries or deleted); refusals deduplicated and completed (13 more connectives in one parametrised block, the binder refusal) 200 → 190; the rest as it is |
| PM | 854 | about 830 | the three `True`-precondition tests merged (− 35); five examples added (+ 30); the first trace as a `guard_target` (− 20) |
| PME | 182 | about 330 | one test per site: + 20 tests |
| `Extended.lean` | 195 | about 160 | the 10 instance examples as 2 conjunctions; `evenCell` in `code(…)`; the closing at `omegaSig` |
| `Saved.lean` | 102 | 100 | `runs` imported |
| `Adequacy.lean` | 95 | about 70 | helpers moved beside the statements |
| `Par.lean` | 79 | 82 | one closing line |
| `ClaimFamily.lean` | 67 | 67 | |
| `Iterate.lean` | 66 | 66 | |
| `Total.lean`, `Var.lean` | 185 | 0 in `Tests/` | to `Examples/` (about 200 lines there, with their closings) |
| `Linking.lean`, `Lock.lean` | 128 | 0 | deleted, or `Examples/Linking.lean` after an interface exists |
| **Total** | **4446** | **about 3,000** | two thirds of the present size, with the 35 unpinned messages and the 5 untested tactics covered |

The reduction is in three places only: the statement pins, the abbreviation matrix, the copied
proofs. Everything else in the scope is the right size or too small (PME).

---

## 19. Overall judgment of this part

Not ready to publish as it is; nothing in it is wrong, and nothing is a blocker. The 14 files
build without `sorry` or `TODO`, PM and the first third of `Codes.lean` and `Printing.lean` are
good specifications, and the tests are honest: where the interface has a gap or a defect, a
test shows it and a comment says so. The problems are of three kinds.

1. **The test directory carries what the owner's criterion puts elsewhere.** It holds the only
   examples of four features of `Sig` (`ExtGF`, `extAsks`, `rank`, saved propositions), of
   linking and of four adequacy statements, some written in the model's vocabulary, and the
   guide cites them. First thing to fix: decide for each whether it is published; then it is an
   example at the interface, or it is cut (X1; `Var.lean`, `Extended.lean`, `Linking.lean`,
   `Saved.lean`, `Adequacy.lean`).
2. **The refusals are neither covered nor all fit to read.** 19 of 54 messages are pinned while
   two texts say all are; the first mistake of a user (a proposition given to `Sig.inv_alloc`)
   produces Lean's unification error or "IntoWand type class synthesis failed", pinned four
   times; the refusal after `iinv` gives no reason. Second thing to fix: that rule's argument,
   then one test per message, and the seven messages of X3 reworded.
3. **A third of the volume is copies.** 38 statement pins, 42 abbreviation pins, three copied
   proofs, two files that restate other files. Third thing to fix: cut them (§18); the scope
   goes from 4,446 to about 3,000 lines and covers more.

Smaller, but visible to a reader on the first day: the names of bound variables lost when an
invariant is opened (pinned as expected in five places), `g'` and `hg` after `wp_cofix`, and
the docstrings of X7 that promise more than the files hold.

---

## 20. To verify with Lean (consolidated)

None of this was run (the brief forbids Lean to readers). Each snippet is written from the
conventions of the file it names and may need a binder adjusted. The first group decides
findings marked "(unsure)"; the second is the missing tests; the third is simplifications.

### 20.1 Checks that decide a finding

```lean
-- (1) Codes finding 8. In Tests/Interface/Codes.lean, section Refusals
--     (`variable {S : Sig} {p : S.Code}`, `open scoped Sig`).
--     Is the later of an unranked proposition accepted as a code, and what does it mean?
example (B : S.iProp) : S.Code := code(▷ B)
#check fun (B : S.iProp) => (inferInstance : (code(▷ B) : S.Code).Means _)
example (N : Namespace) (B : S.iProp) : ⊢@{S.iProp} |={⊤}=> inv N (▷ B) := by
  imod Sig.inv_alloc N code(▷ B) $$ [] with #H
  · trace_state          -- what must be proved to store `▷ B`?
    sorry
  iexact H

-- (2) Codes finding 11. In the section Meanings of Codes.lean (after l.235).
--     Does `Means.native` fire under a binder over the carrier?
#synth ∀ y : Carrier S.Base S.GF S.rank,
  (Code.native (L := S.level) (lift S.rank y) (fits_lift S.rank y)).Means fun _ => lift S.rank y

-- (3) Var finding 3. Delete Tests/Interface/Var.lean:29-30 (`instance VarF.instUCMRA`) and
--     build NoStepIndex.Tests.Interface.Extended.

-- (4) Extended finding 3. Replace Tests/Interface/Extended.lean:108-110 by
abbrev evenCell (l : Loc) : S.Code :=
  code(∃ n : Int, l ↦ hl_val(#n) ∗ □ known(factClaim (n % 2 = 0)))
--     and build the file. If it fails, the failure is a refusal to add to Codes.lean.

-- (5) Extended finding 2. After Tests/Interface/Extended.lean:165:
theorem varClient_omega_adequate (σ : State) :
    Adequate varClient σ (fun v => v = hl_val(#1)) :=
  Sig.wp_adequacy (S := omegaSig) varClient_omega_wp σ

-- (6) PME finding 4. In Tests/HeapLang/ProofModeErrors.lean (variables of l.39-42).
--     What does `wp_cofix` say at a total weakest precondition?
example (Φ : Val → iProp B GF) : ⊢ twp β d E hl(#1 + #1) Φ := by
  wp_cofix as IH

-- (7) PME finding 7 / X6. In Tests/Interface/Printing.lean, section Goals (`variable {S : Sig}`).
--     What does the user get when `solve_ndisj` cannot close the side condition of `iinv`?
example (N : Namespace) (E : NSet Name) (p : S.Code) {P : S.Know → S.iProp} [p.Means P]
    (hE : E = ↑N) : inv N p ⊢ |={E}=> True := by
  iintro #H
  iinv H with HP Hclose
  all_goals (trace_state; sorry)

-- (8) PM finding 1. In Tests/HeapLang/ProofMode.lean, section Arrays: PM:350-354 at `twp`.
example (n : Int) (hn : 2 ≤ n) (Φ : Val → iProp B GF)
    (hΦ : ∀ l : Loc, l ↦∗ List.replicate n.toNat hl_val(#0) ⊢ Φ hl_val(#l)) :
    ⊢ twp β d E hl(allocn(#n, #0)) Φ := by
  wp_alloc l with Hl
  iapply hΦ $$ Hl

-- (9) X6. `Sig.inv_acc` has no user: is it usable as stated? Printing.lean:1220-1227 with the
--     rule in the place of `iinv`.
example (N : Namespace) (p : S.Code) {P : S.Know → S.iProp} [p.Means P] :
    inv N p ⊢ |={⊤}=> True := by
  iintro #H
  imod Sig.inv_acc (N := N) (p := p) $$ H with ⟨HP, Hclose⟩
  imod Hclose $$ HP
  imodintro
  itrivial

-- (10) Printing finding 5. Remove `(whitespace := lax)` at Printing.lean:541, 599, 678, 694,
--      841 and read the layout Lean prints.
-- (11) Printing finding 3 / X4. Put `set_option pp.mvars false in` before the examples at
--      Printing.lean:1131, Codes.lean:1004 and Codes.lean:1076; the pins should lose their
--      `?m.N`.
```

### 20.2 The refusals that have no test (each should print its message; then pin it)

```lean
-- Tactics, in Tests/HeapLang/ProofModeErrors.lean (variables of l.39-42).
example (P : iProp B GF) : P ⊢ P := by wp_pures                                   -- Tactics.lean:165
example (P : iProp B GF) : P ⊢ P := by wp_load                                    -- :792
example (Φ : Val → iProp B GF) : ⊢ gwp β d J r g E hl(#1 + #1) Φ := by wp_expr_simp -- :278 (if nothing simplifies)
example (Φ : Val → iProp B GF) : ⊢ gwp β d J r g E hl(#1 + #1) Φ := by wp_value   -- :296
example (Φ : Val → iProp B GF) : ⊢ gwp β d J r g E hl(#1) Φ := by wp_bind         -- :366
example (l : Loc) (Φ : Val → iProp B GF) : ⊢ gwp β d J r g E hl(!#l) Φ := by wp_pure -- :395
example : Iris.ProgramLogic.Language.PurePrimStep hl(#1 + #1) hl(#3) := by pure_step -- :480
example : (1 : Nat) = 1 := by pure_step                                           -- :476
example (Φ : Val → iProp B GF) : ⊢ gwp β d J r g E hl(#1 + #1) Φ := by wp_apply (1 : Nat)       -- :622
example (Φ : Val → iProp B GF) : ⊢ gwp β d J r g E hl(#1 + #1) Φ := by wp_apply (rfl : 1 = 1)   -- :627
example (Φ : Val → iProp B GF) : ⊢ gwp β d J r g E hl(ref(#1)) Φ := by wp_load    -- :809 "no load in"
example (l : Loc) (Φ : Val → iProp B GF) : ⊢ gwp β d J r g E hl(#l ← #2) Φ := by wp_store -- :869
example (P : iProp B GF) (Φ : Val → iProp B GF) : P ⊢ gwp β d J r g E hl(#1 + #1) Φ := by
  iintro HP
  wp_cofix as IH                                                                   -- Cofix.lean:217
example (N : Namespace) (E : NSet Name) : ↑N ⊆ E := by solve_ndisj                -- Namespaces.lean:111
example (N : Namespace) : ∃ E : NSet Name, ↑N ⊆ E := ⟨_, by solve_ndisj⟩          -- :96 (metavariable)

-- `wp_start`, in a file of Tests/Interface (`open scoped Sig`, `variable {S : Sig}`).
example (P : S.iProp) : P ⊢ P := by wp_start                                      -- Sig/Triple.lean:111

-- The forms, in Tests/Interface/Printing.lean, section Forms (variables of l.35-37).
#check (WP e ? {{ Φ }} : S.iProp)                           -- Notation.lean:181
#check (WP[r, g] e @ G ; E [{ Φ }] : S.iProp)               -- :196
#check (WP[plain] e [{ Φ }] : S.iProp)                      -- :203
#check (known({{ p }} e @ G ; E {{ v, l ↦ v }}) : S.iProp)  -- :290
#check (known({{ p }} e [{ v, l ↦ v }]) : S.iProp)          -- :292
#check (known([{ p }] e {{ v, l ↦ v }} at n) : S.iProp)     -- :298
#check (known(WP e {{ v, l ↦ v }} at n) : S.iProp)          -- :304
#check (known(WP e [{ v, l ↦ v }]) : S.iProp)               -- :310
#check ({{ p }} e {{ v, l ↦ v }} : S.iProp)                 -- :323
#check ([{ p }] e [{ v, l ↦ v }] at n : S.iProp)            -- :326

-- Codes, in Tests/Interface/Codes.lean, section Refusals.
example : S.Code := code(∀ {x : Nat}, ⌜x = x⌝)              -- CodeNotation.lean:94 (an implicit binder)
example : S.Code := code(p → p)                             -- :144 "a code has no `→`"
example : S.Code := code(<pers> p)                          -- :149
example : S.Code := code(¬ p)                               -- :148
example (xs : List Loc) : S.Code := code([∗list] k ↦ x ∈ xs, p)   -- :154
```
For three messages I could not write an input from reading: "the signature of this form is not
the one of the context" (`Notation.lean:71`), "the rank of the proposition … is not determined"
(`CodeNotation.lean:344`), and the refusal "… and has a code …: give its arguments, or its type"
(`CodeNotation.lean:321-324`; a candidate: a handle with an argument left as `_` that a later
unification assigns). If no input reaches them, they are dead branches.

### 20.3 Simplifications to try

```lean
-- Iterate finding 2: in Tests/Interface/Iterate.lean replace `isimp only [decide_true]` (l.39)
-- and `isimp only [h0, decide_false]` (l.44) by `wp_expr_simp`.

-- PM finding 1: the tactics with no test, in Tests/HeapLang/ProofMode.lean, section Pure steps.
example : ⊢ gwp β d J r g E hl(if #true then (if #false then #0 else #1) else #2)
    (fun v => iprop(⌜v = hl_val(#1)⌝)) := by
  wp_if_true
  wp_if_false
  ipureintro
  rfl
example : ⊢ gwp β d J r g E hl(match injl(#1 + #1) with | injl(x) => x | injr(y) => #0)
    (fun v => iprop(⌜v = hl_val(#2)⌝)) := by
  wp_binop
  wp_inj
  wp_case
  wp_pures
  ipureintro
  rfl
example : ⊢ gwp β d J r g E hl(~#true) (fun v => iprop(⌜v = hl_val(#false)⌝)) := by
  wp_unop
  ipureintro
  rfl

-- Par finding 2: after Tests/Interface/Par.lean:63 (needs `open Iris.ProgramLogic` for `Adequate`).
theorem par_adequate (S : Sig) (σ : State) :
    Adequate par σ (fun v => v = hl_val(#0) ∨ v = hl_val(#1)) :=
  Sig.wp_adequacy (S := S) par_wp σ
```

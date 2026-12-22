# Review notes: `no-step-index/NoStepIndex/HeapLang/Lib/` (19 files, 2,964 lines)

Reader: delegated reader for the publication review. Tree: worktree
`/work/wt/lantana-publication-review-2`, package `no-step-index/` at the pinned commit.
Upstream compared against: `.lake/packages/iris/Iris/Iris/HeapLang/Lib/` (Iris-Lean, pinned).

Status of this file: complete. Sections 1 to 19 are the files in alphabetical order; then
"Cross-file findings" (X1 to X12), "Answers to the lead's questions" ((a) to (e)), "Compared with
Iris-Lean, library by library", "Overall judgment" and "To verify with Lean (consolidated)".

The five findings that matter most, in order (all in "Cross-file findings"):
X1 (rules that take a computation of the user take it at no hypothesis of coinduction: `Spawn`,
`Par`, `Array`, `Assert`), X2 (`newlock_spec_delay_init` fixes the resource before the call),
X5 (the total Landin's knot needs neither claims nor codes), X4 (the reader-writer lock's handle
depends on a meaning and an instance), X3 (`TaskQueue` below its natural generality; 56 duplicated
lines). X1 and X5 rest on Lean checks that were not run.

All 19 files were read in full, every line. For each ported file the Iris-Lean original of the same
name was also read in full. Lean was not run (brief, rule 4): every claim that needs a Lean check
is under "To verify with Lean" in the section of its file and collected again at the end.

Paths below are relative to `no-step-index/NoStepIndex/HeapLang/Lib/` unless they start with
another directory; "upstream" is `.lake/packages/iris/Iris/Iris/HeapLang/Lib/`.

Conventions of the tables: `line` is the line of the declaration in the file at the pinned commit;
verdict is one of keep / generalize / specialize / move / rename / merge / remove / restate /
document / split.

Searches for uses were scoped to `no-step-index/NoStepIndex` and `no-step-index/scripts` (grep on
the declaration's name, excluding the declaring file); where a declaration is said to be unused,
the pattern searched is given.

---

## 1. `Arith.lean` (77 lines; upstream `Arith.lean`, 94 lines)

**Purpose.** Two programs on integer literals, `minimum` and `maximum`, and four specifications: each
at `Int` arguments and at `Nat` arguments. The module docstring (L6–13) is accurate ("written as
the triples they are, with no later"); it does not say that upstream's `(s : Stuckness)` argument
is gone (the usage guide's table, `docs/no-step-index-usage.md` §8, does: "triples, no later, no
`Stuckness`").

**Used by.** Nothing. Searched `minimum_spec|maximum_spec|Arith\.(minimum|maximum)` in
`NoStepIndex/` and `scripts/`: only this file. Imported by `Core.lean` only. Not exercised by a
test or an example.

**Inventory.**

| line | kind | name | what it says | verdict | why |
|---|---|---|---|---|---|
| 25 | def | `minimum` | the value `λ m n, if m < n then m else n` | keep | upstream's program |
| 28 | def | `maximum` | the value `λ m n, if m < n then n else m` | keep | upstream's program |
| 32 | theorem | `minimum_spec` | `{{ True }} minimum #m #n @ E {{ RET #(min m n); True }}` for integers, any mask, every knowledge | keep | upstream's `▷ Φ #(min m n) -∗ WP … @ s; E {{ Φ }}` as a triple; as general (any mask); what an Iris user expects |
| 45 | theorem | `minimum_spec_nat` | the same at natural numbers (result the cast of `min m n`) | keep | 5-line corollary of L32; no user in the package |
| 53 | theorem | `maximum_spec` | as L32 for `max` | keep | — |
| 66 | theorem | `maximum_spec_nat` | as L45 for `max` | keep | no user in the package |

**Compared with upstream.** Same four statements. Changed: WP-with-continuation `▷ Φ v -∗ WP e @ s; E {{ Φ }}`
becomes the triple `{{ True }} e @ E {{ RET v; True }}` (equivalent content, lighter to apply);
`Stuckness` dropped (the package has no stuckness parameter); `GF`/`HeapLangGS` replaced by
`{S : Sig}`. Nothing of upstream is missing.

**Findings.**

1. **nit** — `Arith.lean:37-39`: `by_cases h : m < n` / `wp_pures` / `rw [Int.min_eq_left (by omega)]`.
   The hypothesis `h` is used by `wp_pures` without being named: the simproc `wpDecideOmega`
   (`HeapLang/TacticLemmas.lean:138-159`) decides the comparison of the `if` from the local
   context by `omega`. This is why the port needs no `rw [decide_eq_true h]` (upstream does), and
   it is a real gain; but the dependency is invisible in the proof text. Say it once in the module
   docstring of a library (or in the guide's §11) so that a reader knows why `by_cases` precedes
   `wp_pures`. The same pattern: `Quicksort.lean:184`, `Quicksort.lean:268` (a `have` that only
   the simproc uses).
2. **nit** — `Arith.lean:15`: `@[expose] public noncomputable section` in a file whose only
   definitions are two `Val`s. See "To verify" (a); the same header is in `Array`, `Assert`,
   `Diverge`, `NondetBool`, `Unwrap`, none of which defines a proposition.
3. **nit** — the docstring should say "no `Stuckness`", as the guide's table does (the brief asks
   whether "the one difference" is complete: it is not, by this one word).

**To verify with Lean.** (a) Replace `noncomputable section` by `section` in `Arith.lean`,
`Assert.lean`, `Diverge.lean`, `NondetBool.lean`, `Unwrap.lean`, `Array.lean`: does each still
compile? (b) Is `open Iris.ProofMode` (L19) used? (`set_option linter.unusedOpens`-style check, or
delete and rebuild.)

**Good.** Each proof is 9 lines; the Nat versions reuse the Int versions by `wp_apply` and one
`rw … by omega`. The statements are exactly what an Iris user would write.

---

## 2. `Array.lean` (259 lines; upstream `Array.lean`, 258 lines)

**Purpose.** Programs on arrays in the heap (`arrayFree`, `arrayCopyTo`, `arrayClone`, `arrayInit`
with its loop `arrayInitLoop`) and one specification for each, over the array points-to
`l ↦∗{dq} vs` of `HeapLang/Array.lean`. The docstring (L6–14) says "statement by statement", which
is true of the content; it does not say that every statement is renamed (upstream:
`wp_array_free`, `wp_array_copy_to`, `wp_array_clone`, `wp_array_init_loop`, `wp_array_init`,
`wp_array_init_fmap`; here `arrayFree_spec`, …) nor that `Stuckness` is dropped. "The loops are
proved by Lean's induction on the list or the count, where Iris-Lean has `iinduction`" is accurate.

**Used by.** `Examples/ArrayClient.lean` (`arrayInit_spec` L64, `arrayClone_spec` L78,
`arrayFree_spec` L112, L114). `arrayCopyTo_spec` and `arrayInitLoop_spec` only inside this file.
`arrayInit_spec_fmap` by nothing (searched `arrayInit_spec_fmap`).

**Inventory.**

| line | kind | name | what it says | verdict | why |
|---|---|---|---|---|---|
| 27 | def | `arrayFree` | free `n` consecutive cells, recursively | keep | upstream's program |
| 33 | def | `arrayCopyTo` | copy `n` cells from `src` to `dst` | keep | upstream's |
| 39 | def | `arrayClone` | allocate `n` cells and copy into them | keep | upstream's |
| 47 | def | `arrayInitLoop` | store `f i` at each index `i` from `i` to `n` | keep | upstream's |
| 53 | def | `arrayInit` | allocate `n` cells and initialize them by `f` | keep | upstream's |
| 59 | private theorem | `loc_add_ofNat_succ` | `l + (i + 1) = l + i + (1 : Int)` | move | a fact about `Loc`, not about this library; copy of upstream's private lemma of the same name (upstream L52). Belongs beside `Iris.HeapLang.loc_add_zero` or in `HeapLang/Array.lean` |
| 64 | private theorem | `loc_add_nat_zero` | `l + (0 : Nat) = l` | move | the `Nat` cast of upstream's public `loc_add_zero` (which `HeapLang/Array.lean:64` already uses); copy of upstream L58 |
| 73 | theorem | `arrayFree_spec` | `{{ l ↦∗ vs }} arrayFree #l #n @ E {{ RET #(); True }}` given `n = vs.length` | keep | upstream's `wp_array_free`; any mask; used by an example |
| 95 | theorem | `arrayCopyTo_spec` | copying keeps the source at any `dq` and overwrites the destination | keep | upstream's `wp_array_copy_to`; as general (any `dq`, any mask) |
| 128 | theorem | `arrayClone_spec` | cloning returns a fresh array equal to the source | keep | upstream's `wp_array_clone` |
| 146 | theorem | `arrayInitLoop_spec` | the loop from `i` for `k` cells, given the weakest precondition of each call `f #j` at `G` | generalize | finding 1 |
| 190 | theorem | `arrayInit_spec` | `arrayInit #n f` returns an array whose `k`-th value satisfies `Q k`, given `[∗list] i ∈ range n, WP f #i @ G ; E {{ Q i }}` | generalize | finding 1; used by an example |
| 218 | private theorem | `bigSepL_exists_eq` | `([∗list] k ↦ v ∈ vs, ∃ x, ⌜v = g x⌝ ∗ Q k x) ⊢ ∃ xs, ⌜vs = xs.map g⌝ ∗ [∗list] k ↦ x ∈ xs, Q k x` | move | a BI fact about `[∗list]`, 17 lines of raw `refine`; copy of upstream's private lemma (upstream L215); belongs in `Prelude/` (or upstream) |
| 236 | theorem | `arrayInit_spec_fmap` | `arrayInit` when each result is `g x` for some `x`: returns `xs.map g` | rename | `fmap` is Rocq vocabulary and the statement says `xs.map g`; `docs/naming.md` asks Lean's word. `arrayInit_spec_map`. No user |

**Compared with upstream.** All six statements are upstream's with the same hypotheses
(`hn : n = vs.length`, `hdst`, `hsrc`, `0 < n`), the same generality in the mask (`E` arbitrary)
and in the fraction (`dq` on the source of copy and clone), and the same postconditions. Changed:
names (above); `Stuckness` dropped; `arrayInit*` name the knowledge `G` because their precondition
is a weakest precondition at `G`. Nothing is missing.

**Findings.**

1. **major** (cross-file finding X1) — `Array.lean:148`, `Array.lean:191`, `Array.lean:237-238`.
   The calls of `f` are given as weakest preconditions at no hypothesis of coinduction:
   ```lean
   [∗list] j ∈ List.range' i k, WP hl(&f #(j : Nat)) @ G ; E {{ Q j }}
   ```
   `WP e @ G ; E {{ … }}` is `S.wpAt G = S.gwpAt G noHyp noHyp` (`HeapLang/Sig/Basic.lean:320-321`).
   Inside a loop proved by `wp_cofix`, the hypothesis `IH` concludes at `g' g'`
   (`ProofMode/Cofix.lean:108-111`), so it cannot prove these premises: a function that calls
   `arrayInit` with a closure that calls the function back cannot be verified with this rule and
   `wp_cofix`. In Iris-Lean the Löb hypothesis, once its `▷` is stripped by a step, proves the
   premises `WP f #i {{ Q i }}`. The docstring (L9–10) says "at the knowledge `G` of the triple"
   and nothing about the hypotheses. Recommendation: see X1 (premises at `WP[g, g]`, as the calls
   run after at least one step; to verify with Lean), or state the limit in the docstring.
2. **minor** — `Array.lean:59-67`, `Array.lean:218-234`: three general lemmas are private to a
   library file. `bigSepL_exists_eq` is the heaviest proof text of the file (17 lines of
   `refine … .trans …` in the raw BI calculus) and has nothing to do with arrays. By the package's
   own rule (README "Conventions": general facts go to the lowest layer) they should be public in
   `Prelude/Iris.lean` (the only file of `Prelude/`) or proposed upstream. That upstream keeps them
   private is not a reason to copy the placement.
3. **minor** — non-terminal `simp`: `Array.lean:102` and `Array.lean:112`
   (`simp at hdst hsrc; omega`), `Array.lean:138` (`(by simp; omega)`). Each is a `simp` whose
   result `omega` must then read; a change of the simp set breaks them. Replace by
   `simp only [List.length_nil, List.length_cons] at hdst hsrc; omega` and
   `by rw [List.length_replicate]; omega`.
4. **minor** — the renaming of the six statements is not in the docstring, which claims
   "statement by statement". A reader who comes from `Iris/HeapLang/Lib/Array.lean` looks for
   `wp_array_init`. One line: "Iris-Lean's `wp_array_free`, … are `arrayFree_spec`, …".
5. **nit** — `Array.lean:21`: `open Iris.ProgramLogic Iris.ProgramLogic.Language` looks unused
   (the file names no `Language` declaration; to verify).
6. **nit** — `Array.lean:160-165` and `Array.lean:183-188`: after `iapply HΦ $$ %vs` the proof
   writes `iframe Hl; imodintro; isplit …`. The `imodintro` after the `iapply` is correct (the
   instance `intoWand_fupd_args`, `Model/Inv/FUpd.lean`, leaves the masked update of the premise)
   but surprising to an Iris user, who expects the `imodintro` before `iapply HΦ`. The guide
   should say it once (§11).

**To verify with Lean.** (c) `arrayInitLoop_spec`/`arrayInit_spec` restated as rules with the
premise `[∗list] j ∈ …, WP[g, g] hl(&f #(j : Nat)) @ G ; E {{ Q j }}` and the conclusion
`WP[r, g] … @ G ; E {{ Φ }}` (see X1): does the present proof go through with `Sig.wp_wand` at
`g g`? (d) the `simp only` replacements of finding 3.

**Good.** The proofs are upstream's with fewer lines (no `wp_*_later`, no `inext`); the
induction is done in Lean before `wp_start`, so the inductive hypothesis is the triple itself and
applies by `wp_apply ih`. `ArrayClient` shows the three main statements in use.

---

## 3. `Assert.lean` (47 lines; upstream `Assert.lean`, 43 lines)

**Purpose.** The rule of `assert(e)`: it runs `e` and continues with `#()` if the result is
`#true`. Two rules: `wp_assert` (upstream's) and `twp_assert` (new: the same for the total weakest
precondition). Docstring accurate.

**Used by.** Nothing. Searched `wp_assert|twp_assert`: only this file. `Unwrap.lean` imports the
file and does not use it (the notation `assert(…)` and `Exp.assert` are upstream's).

**Inventory.**

| line | kind | name | what it says | verdict | why |
|---|---|---|---|---|---|
| 26 | theorem | `wp_assert` | `WP e @ G ; E {{ v, ⌜v = #true⌝ ∧ Φ #() }} -∗ WP assert(e) @ G ; E {{ Φ }}` | generalize | finding 1 |
| 35 | theorem | `twp_assert` | the same for `WP … [{ … }]` | keep | new; no user; the total WP has no hypotheses, so the statement is as general as it can be |

**Compared with upstream.** `wp_assert` is upstream's without the `▷` before `Φ #()`; any mask, as
upstream. `twp_assert` has no counterpart.

**Findings.**

1. **minor** (X1) — `Assert.lean:26-28`: both sides are at no hypothesis of coinduction:
   ```lean
   ⊢ WP e @ G ; E {{ v, ⌜v = hl_val(#true)⌝ ∧ Φ hl_val(#()) }} -∗
     WP hl(assert(&e)) @ G ; E {{ Φ }}
   ```
   The guide (§6) says "A rule that is not a triple and is used in a loop concludes
   `WP[r, g] e @ G ; E {{ Φ }}`". This rule does not; `wp_apply` still applies it in a loop (it
   tries the rule at no hypothesis, `tac_gwp_of_pwp_bot`), but then the asserted expression is
   proved without the loop's hypothesis. The proof (`wp_apply Sig.wp_wand $$ HΦ …; wp_if; iexact HΦ`)
   uses only `Sig.wp_wand`, which is stated at `gwpAt G r g`, so the statement at `{r g}` with
   `WP[r, g]` on both sides should have the same proof. To verify.
2. **nit** — no test or example applies either rule (`Unwrap`'s proof does not need them).

**To verify with Lean.** (e)
```lean
theorem wp_assert' {r g} (E : NSet Name) (Φ : Val → S.iProp) (e : Exp) :
    ⊢ WP[r, g] e @ G ; E {{ v, ⌜v = hl_val(#true)⌝ ∧ Φ hl_val(#()) }} -∗
      WP[r, g] hl(assert(&e)) @ G ; E {{ Φ }}
```
with the present proof text.

**Good.** Five-line proofs; the total rule comes for free.

---

## 4. `Counter.lean` (261 lines; upstream `Counter.lean`, 303 lines)

**Purpose.** One program text (`newcounter`, `incr` by compare-and-exchange in a loop, `read`) and
two specifications of it: the monotone counter (persistent lower bounds `mcounter N l n`) and the
counter with contributions (fractions `ccounter γ q n` that add up). Both come from two private
generic lemmas (`incr_spec`, `read_spec`) over an invariant `counterInv A l` with a tracker `A`.
The docstring (L9–20) is accurate.

**Used by.** `Examples/CounterClient.lean` (the three monotone specifications),
`Examples/ParClient.lean` (`newcounter_contrib_spec`, `incr_contrib_spec`, `read_contrib_spec_1`,
`ccounter_op`), `Tests/Interface/Codes.lean:516-521, 864-878` (the handles in codes, what the
invariants mean). `read_contrib_spec` (L226) is used by nothing (searched `read_contrib_spec\b`).

**Inventory.**

| line | kind | name | what it says | verdict | why |
|---|---|---|---|---|---|
| 33, 36, 40 | def | `newcounter`, `incr`, `read` | the programs | keep | upstream's |
| 51 | abbrev | `counterInv A l` | the code `∃ n, A n ∗ l ↦ #n`, for a tracker `A` with `[∀ n, HasRank (A n) Rank.zero]` | keep | abbrev so that its meaning is found (reason not stated here, stated at `SpinLock.lockInv`); the rank is fixed at `0` where "has a code" would do (nit 4) |
| 56 | private theorem | `incr_spec` | `incr` exchanges `P` for `Q` if the tracker can be advanced by a basic update `A c ∗ P ⊢ \|==> A (c+1) ∗ Q` | keep | upstream's private lemma, `HasRank … 0` for `Timeless` |
| 88 | private theorem | `read_spec` | `read` returns the `c` at which `A c ∗ P ⊢ \|==> A c ∗ Ψ c` | keep | upstream's |
| 112, 115 | abbrev | `mcounterAuth`, `mcounterFrag` | `γ ↪●MN n`, `γ ↪◯MN n` of `Lib/MonoNat.lean` | keep | upstream had raw `iOwn γ (● MaxNat.ofNat n)`; the general-layer notation is better |
| 118 | abbrev | `mcounterInv` | `counterInv (mcounterAuth γ) l` | keep | — |
| 121 | `@[reducible] def` | `mcounter N l n` | `∃ γ, inv N (mcounterInv γ l) ∧ γ ↪◯MN n` | document | finding 1 |
| 124 | instance | `mcounter_persistent` | the handle is persistent | keep | — |
| 127, 141, 156 | theorem | `newcounter_mono_spec`, `incr_mono_spec`, `read_mono_spec` | upstream's three triples, mask `⊤`, every knowledge | keep | same statements |
| 183 | abbrev | `ccounterAuth` | `ownBaseNamed γ (●F n)` | keep | — |
| 186, 189 | abbrev | `ccounterInv`, `ccounterCtx` | the code of the body; `inv N (ccounterInv γ l)` | keep | — |
| 192 | `@[reducible] def` | `ccounter γ q n` | `ownBaseNamed γ (◯F{q} n)` | document | finding 1 |
| 195 | theorem | `ccounter_op` | `ccounter γ (q₁+q₂) (n₁+n₂) ⊣⊢ ccounter γ q₁ n₁ ∗ ccounter γ q₂ n₂` | keep | upstream's; used by `ParClient` |
| 199, 214, 226, 242 | theorem | `newcounter_contrib_spec`, `incr_contrib_spec`, `read_contrib_spec`, `read_contrib_spec_1` | upstream's four triples | keep | same statements; L226 unused |

**Compared with upstream.** Every public statement is upstream's, at the same mask (`⊤`) and with
the same explicit `N`. Changed, and said in the docstring: `Timeless (A n)` → `HasRank (A n) Rank.zero`.
Changed, not said: the ghost-state classes `MCounterG`, `CCounterG` (and `MCounterRF`, `CCounterRF`)
are replaced by `[Component (GenMap MonoNat) S.Base]` and
`[Component (GenMap (FracAuth (A := Nat))) S.Base]`; `mcounterAuth_timeless` and
`ccounterAuth_timeless` have no counterpart because the rank instances are found by unfolding; the
monotone counter uses `Lib/MonoNat.lean` where upstream uses `Auth MaxNat` directly.

**Findings.**

1. **minor** — `Counter.lean:121` and `Counter.lean:192`:
   ```lean
   @[reducible] def mcounter (l : Loc) (n : Nat) : S.iProp :=
     iprop(∃ γ, inv N (mcounterInv γ l) ∧ mcounterFrag γ n)
   ```
   Every other handle of the directory is a plain `def` with a declared code
   (`instance isLock_hasCode … := by unfold isLock; infer_instance`), which is also the recipe of
   the usage guide (§8, step 3: "the handles as `def` … and the code of each handle"). These two
   are reducible definitions with no `HasCode` instance. The reason is written only in a test
   (`Tests/Interface/Codes.lean:488-489`: "the counters' handles, reducible, need no declaration").
   Two recipes for one thing in the showcase, and neither file says why `@[reducible] def` and not
   `abbrev` (the file has eight `abbrev`s). Recommendation: make them `def` with
   `mcounter_hasCode` / a rank instance for `ccounter`, as the locks do (then `unfold mcounter`
   at L125 stays as it is); or keep them and say in their docstrings "reducible, so that its code
   is found with no instance".
2. **minor** — the guide (§4) says "the counters ask it of the user's tracker,
   `[∀ n, HasRank (A n) Rank.zero]`". No user can give a tracker: `incr_spec` (L56) and `read_spec`
   (L88) are private, and only `mcounterAuth` and `ccounterAuth` instantiate `A`. Either the guide's
   sentence goes, or the two generic specifications become public (they are the reusable part of
   the file: a third counter would be eight lines).
3. **minor** (cross-file, X7) — `Counter.lean:64-68`:
   ```lean
   iinv Hinv with ⟨%c, HA, Hl⟩ Hclose
   wp_load
   imod Hclose $$ [HA Hl] with -
   · iexists c; iframe
   imodintro
   ```
   The "open, read, close unchanged" block in the long style. `LandinsKnot.lean:59-61` does the
   same job in three lines (`iinv Hinv with ⟨%f, Hl, #Hf⟩` / `wp_load` / `iintro !> {$Hl $Hf}`).
   The same long block is at `TicketLock.lean:182-185`, `TicketLock.lean:220-223`,
   `RwSpinLock.lean:187-190`. The directory has the two styles side by side: the closing
   hypothesis `Hclose` in `Counter`, `TicketLock`, `RwSpinLock`, `Mailbox` (21 uses of
   `imod Hclose`), the framing introduction `iintro !> {$…}` in `LandinsKnot`, `NondetBool`,
   `Spawn`, `SpinLock` (8 uses).
4. **nit** — `Counter.lean:51`: the tracker's rank is fixed at `Rank.zero`; the definition needs
   only that `A n` has a code (`[∀ n, HasCode S.level (A n)]`). No instance in the package needs
   more than rank `0`.
5. **nit** — `Counter.lean:172`: `imod monoNat_update (Nat.le_refl c) $$ Hγ with ⟨Hγ, Hγc⟩` runs
   an update to the same value to obtain a lower bound; `monoNat_lb_get` (`Lib/MonoNat.lean:105`)
   is the lemma for that. To verify (f).

**To verify with Lean.** (f) `read_mono_spec` with `monoNat_lb_get` in place of
`monoNat_update (Nat.le_refl c)`. (g) `mcounter`, `ccounter` as plain `def`s with
`instance mcounter_hasCode (l n) : HasCode S.level (mcounter N l n) := by unfold mcounter; infer_instance`:
do `Tests/Interface/Codes.lean:516-521` and the two examples still compile?

**Good.** The statements are upstream's word for word; the two instantiations are 15–20 lines
each; `Lib/MonoNat.lean` is used instead of re-deriving the algebra; the examples exercise both
counters, the second through `par`.

---

## 5. `Diverge.lean` (34 lines; upstream `Diverge.lean`, 45 lines)

**Purpose.** The program `rec diverge v := diverge v` and the rule that its weakest precondition
holds at every postcondition. The docstring (L6–9) is accurate; it has no "## Main statements"
header (the statement is named inline), unlike most files of the directory.

**Used by.** Nothing (searched `wp_diverge|Diverge\.diverge|&diverge`). No test, no example.

**Inventory.**

| line | kind | name | what it says | verdict | why |
|---|---|---|---|---|---|
| 21 | def | `diverge` | the value that calls itself for ever | keep | upstream's |
| 25 | theorem | `wp_diverge` | `⊢ WP diverge v @ G ; E {{ Φ }}` for every `Φ`, mask and knowledge | keep | upstream's without `Stuckness`. At no hypothesis, which is the strongest form for a rule with no premise (`Sig.gwp_of_wp` gives every `r g`) |

**Compared with upstream.** Same statement, same three-line proof with `wp_cofix as IH` for
`iloeb as IH`. `Stuckness` dropped, not said in the docstring.

**Findings.** None beyond the nits shared with `Arith` (the `noncomputable section`; no word on
`Stuckness`). It is the smallest demonstration that `wp_cofix` replaces `iloeb` line for line; a
partial-correctness logic should have it, and a test should apply it once (for instance
`{{ True }} diverge #() {{ RET v; False }}` in `Tests/Interface/`).

**Good.** Three lines, identical in shape to upstream.

---

## 6. `LandinsKnot.lean` (168 lines; upstream `LandinsKnot.lean`, 69 lines, namespace `LandinKnot`)

**Purpose.** Recursion through a heap cell: `landinsKnot F` stores in a cell a function that calls
`F` at the content of the cell. Three specifications of `landinsKnot F v`: `landinsKnot_spec`
(the specification of `F` is a Lean hypothesis `hF`), `wp_landinsKnot` (it is a known claim in the
precondition) and `landinsKnot_total_spec` (total correctness with a measure). It is the
package's showcase of the knowledge foundation in a library (README: two of its four library
"main theorems"; both are in `scripts/Axioms.lean:110-111`).

**Used by.** `landinsKnot_spec`: `Examples/LandinsKnot.lean:86`, `Examples/StoredTask.lean:164`.
`landinsKnot_total_spec`: `Examples/LandinsKnot.lean:142`. `wp_landinsKnot`: nothing but a
`#check` (`Tests/Interface/Printing.lean:679`). `knotInv`: `Tests/Interface/Codes.lean` (what it
means).

**Inventory.**

| line | kind | name | what it says | verdict | why |
|---|---|---|---|---|---|
| 31 | def | `landinsKnot` | the program | keep | upstream's |
| 34 | abbrev | `landinN` | the namespace `nroot.@"landin"` | keep | upstream's (a `def` there) |
| 36–37 | variable | `p`, `q`, `P`, `Q`, `Means` instances | pre- and postcondition as families of codes, with their meanings | — | the statements are about meanings of codes only: finding 2 |
| 42 | abbrev | `knotInv p q l` | the code `∃ f, l ↦ f ∗ □ ∀ v, known({{ p v }} f v {{ u, q u v }})` | keep | the invariant of the partial versions |
| 45 | theorem | `landinsKnot_spec` | if, at every generated `G`, `F f v` satisfies `{{ P v }} … {{ Q · v }}` given the claims of `f` at `G`, then so does `landinsKnot F v` | keep | the usable form; both examples use it. Proof text shared with L79 and L126: finding 3 |
| 79 | theorem | `wp_landinsKnot` | the same with the specification of `F` as a claim known at `S.known`, in the precondition | remove (or show a use) | finding 4 |
| 119 | variable | `μ : Val → Nat` | the measure | — | — |
| 122 | abbrev | `knotTotalInv p q μ l` | as `knotInv` with total claims `… at μ v` | remove if finding 1 holds | — |
| 126 | theorem | `landinsKnot_total_spec` | at `S.known` only: if `F f v` terminates given the total triples of `f` at smaller measures, so does `landinsKnot F v` | generalize | finding 1 |

**Compared with upstream.** Upstream has one theorem, for arbitrary propositions
`P : Val → IProp GF`, `Q : Val → Val → IProp GF`:
```lean
theorem wp_landinsKnot (P) (Q) (F v1 : Val) :
    {{ (∀ (f v2 : Val), {{ (∀ (v3 : Val), {{ P v3 }} hl(&f &v3) {{ u, RET u; Q u v3 }}) ∗ P v2 }}
          hl(&F &f &v2) {{ u, RET u; Q u v2 }}) ∗ P v1 }}
    hl(&landinsKnot &F &v1) {{ u, RET u; Q u v1 }}
```
Its invariant is the points-to of the cell alone, and the proof is Löb induction in which the Löb
hypothesis is handed to `F` as the specification of `f` (upstream L57–63:
`iloeb as IH generalizing %v1 %Φ … iapply H $$ [$HP] [$] ; iintro %v3 !> %Φ HP HQ ; iapply IH $$ HP HQ`).
The port: (i) `P`, `Q` are the meanings of codes `p`, `q`, not arbitrary propositions — weaker;
(ii) `F` receives claims `known[G](…)`, not triples (for `landinsKnot_spec` this is a weaker
hypothesis on `F`, so a stronger theorem; `F` may store the claims); (iii) `[S.Generated G]` is
asked; (iv) a total version is added. The README's "a port of Iris-Lean's file of the same name"
fits this file least of all: no statement is upstream's.

**Findings.**

1. **major, to verify** — `LandinsKnot.lean:126-133`: the total specification does not seem to need
   claims, codes, or `S.known`.
   ```lean
   theorem landinsKnot_total_spec (F : Val)
       (hF : ∀ {G : S.Know} [S.Generated G] (f v : Val),
         [{ (□ ∀ (v' : Val), [{ ⌜μ v' < μ v⌝ ∗ P v' G }] hl(&f &v') @ G ; ⊤
             [{ u, RET u; Q u v' G }]) ∗ P v G }]
           hl(&F &f &v) @ G ; ⊤ [{ u, RET u; Q u v G }])
       (v : Val) :
       [{ P v S.known }] hl(&landinsKnot &F &v) @ S.known ; ⊤
       [{ u, RET u; Q u v S.known }]
   ```
   `F` is handed total *triples* of `f` at smaller measures, not claims. The proof (L135–148)
   builds total claims `known([{ p v }] … at μ v)` in the invariant only to run them back through
   `hrun hlt` (L148), which is the induction hypothesis of a strong induction on `μ v`. The same
   theorem should follow by Lean's `Nat.strong_induction_on` on `μ v`, with the invariant
   `inv landinN code(l ↦ hl_val(λ x, &F (!#l) x))` (the points-to alone, as upstream), for
   **arbitrary** `P : Val → S.iProp` and `Q`, at **every** knowledge `G`, with no
   `[S.Generated G]`, no codes `p q` and no `known_of_twp_triple`. If so, the published statement
   is restricted three ways for no reason (codes only; `S.known` only; the explicit `p q` that the
   client must pass, `Examples/LandinsKnot.lean:142`:
   `landinsKnot_total_spec natPre factPost (hF := …)`), and the example's own comment "Stated at
   what is known, where the total claims run" (`Examples/LandinsKnot.lean:137`) describes a limit
   that the theorem need not have. Check (h) below. If it holds: replace the theorem by the general
   one; keep a claim-based total proof only as a test of `Sig.known_of_twp_triple` in `Tests/`. It
   also matters for the paper's story: this file is the one library use of total claims.
2. **major** (X1) — the docstring's reason for the claims is not the operative one.
   `LandinsKnot.lean:11-13`: "`F` is given the claims of the function where Iris-Lean's is given
   its triples, as an invariant stores claims and no weakest precondition." Upstream's invariant
   stores no triple either; it stores the points-to. What upstream does and this logic cannot is
   pass the *coinduction hypothesis* to `F` as the specification of `f`: a triple in a proposition
   is `□ ∀ Φ, … -∗ S.wpAt G …`, at no hypothesis, while the hypothesis of `wp_cofix` concludes at
   `g' g'` (X1). Hence the detour through claims, and hence restriction (i): `P` and `Q` must be
   meanings of codes. The docstring should say exactly that — it is the honest and interesting
   difference from Iris — and the guide's row ("the cell stores triple claims; total form") should
   add "pre- and postcondition are codes".
3. **minor** — one proof three times. `LandinsKnot.lean:63-77`, `101-115`, `149-163` are the same
   fifteen lines (`wp_start` / `iintro %Φ … HΦ` / `wp_bind (&landinsKnot _)` / `wp_rec` /
   `wp_alloc l with Hl` / `wp_store` / `wp_load` / `imod Sig.inv_alloc_self landinN (…) $$ [Hl] with #Hinv`
   / `· iintro #Hinv; iexists _; iframe Hl; iintro !> %v'; iapply hknown l v' $$ …` /
   `ihave Hc := hknown l v $$ …` / `wp_apply Sig.known_(t)wp_triple $$ Hc HP HΦ`), and `hknown` at
   L52–62 and L86–100 differ in two lines. The statement that all three prove on the way and none
   exports is the natural one: `landinsKnot F` returns a function `f` with
   `□ ∀ v, known({{ p v }} hl(&f &v) {{ u, q u v }})`. Stating it (a) removes the repetition, each
   applied form becoming `wp_bind; wp_apply tie; wp_apply Sig.known_wp_triple`, and (b) gives the
   client what the applied forms cannot: a tied function that is bound once and called at several
   arguments (`let f := landinsKnot F in f 1; f 2` has no specification in this file, nor
   upstream).
4. **minor** — `LandinsKnot.lean:79-84`, `wp_landinsKnot`: its precondition asks
   `□ ∀ f v', known({{ (□ ∀ v'', known(…)) ∗ p v' }} hl(&F &f &v') {{ u, q u v' }})`, a claim about
   `F` known at `S.known`. No example or test shows how a client obtains such a claim, nothing
   uses the theorem (searched `wp_landinsKnot`), its name is upstream's but its statement is not
   ("Iris-Lean's statement, with known claims", guide §8), and the name `wp_…` for a triple departs
   from the `…_spec` of the rest of the directory. Remove it, or add an example that needs it
   (a functional whose specification is itself stored) and call it `landinsKnot_spec_known`.
5. **minor** — the partial and the total version give `F` different things (claims at L47, triples
   at L128) and the docstring explains neither choice ("The claims of the total version carry a
   measure", L13–14, says what is stored, not what `F` gets).
6. **nit** — `LandinsKnot.lean:24`: `open Iris.ProgramLogic Iris.ProgramLogic.Language` looks
   unused; `LandinsKnot.lean:125` `include p q in` is needed only because of finding 1 (the
   statement mentions `p q` through instance binders alone).

**To verify with Lean.** (h) In a scratch file importing `NoStepIndex.HeapLang.Lib.LandinsKnot`:
```lean
theorem landinsKnot_total_spec' {S : Sig} (P : Val → S.iProp) (Q : Val → Val → S.iProp)
    (μ : Val → Nat) (F : Val) {G : S.Know}
    (hF : ∀ (f v : Val),
      [{ (□ ∀ (v' : Val), [{ ⌜μ v' < μ v⌝ ∗ P v' }] hl(&f &v') @ G ; ⊤ [{ u, RET u; Q u v' }]) ∗ P v }]
        hl(&F &f &v) @ G ; ⊤ [{ u, RET u; Q u v }])
    (v : Val) :
    [{ P v }] hl(&landinsKnot &F &v) @ G ; ⊤ [{ u, RET u; Q u v }] := by
  have key : ∀ (l : Loc) (n : Nat) (v : Val), μ v = n →
      [{ inv landinN code(l ↦ hl_val(λ x, &F (!#l) x)) ∗ P v }]
        hl(v(λ x, &F (!#l) x) &v) @ G ; ⊤ [{ u, RET u; Q u v }] := by
    intro l n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro v hv
      wp_start
      iintro %Φ ⟨#Hinv, HP⟩ HΦ
      wp_rec
      wp_bind (!_)
      iinv Hinv with Hl
      wp_load
      iintro !> {$Hl}
      wp_apply hF $$ [$HP] HΦ
      iintro !> %v' !> %Ψ ⟨%hlt, HP'⟩ HΨ
      iapply ih (μ v') (hv ▸ hlt) v' rfl $$ [$Hinv $HP'] HΨ
  wp_start
  iintro %Φ HP HΦ
  wp_bind (&landinsKnot _)
  wp_rec
  wp_alloc l with Hl
  wp_store
  wp_load
  imod Sig.inv_alloc landinN code(l ↦ hl_val(λ x, &F (!#l) x)) $$ [Hl] with #Hinv
  wp_apply key l (μ v) v rfl $$ [$Hinv $HP] HΦ
```
(the tactic lines are the file's own, L139–148 and L149–156, with `ih` for `hrun`; details may
need adjusting, the question is whether the statement is provable). (i) The unapplied statement of
finding 3 and the three applied forms from it.

**Good.** `landinsKnot_spec` is a strong statement that upstream does not have (the functional may
store what it is given), and two examples close it by adequacy; `Examples/LandinsKnot.lean` also
closes termination. `Sig.inv_alloc_self` (an invariant whose body mentions its own handle) is shown
doing real work.

---

## 7. `Lock.lean` (87 lines; upstream `Lock.lean`, 102 lines)

**Purpose.** The interface of a lock as a class `Lock S`: three programs, the type of ghost names,
the handle `isLock γ lk R` for a code `R`, the token `locked γ`, their laws (persistent; has a
code; rank `0`; exclusive) and three specifications; plus the derived `Lock.newlock_spec`. The
docstring (L6–16) is accurate about what is there; it is silent about what is not (finding 2) and
about the changed shape of `newlock_spec_delay_init` (finding 1).

**Used by.** Instances: `SpinLock.instLock`, `TicketLock.instLock`. Clients written against
`[L : Lock S]`: `LockedQueue.lean`, `Examples/LockClient.lean`, `Examples/SentHandles.lean`
(closed at both locks, L96 and L100), `Examples/TwoLocks.lean`, `Examples/NestedLocks.lean`,
`Examples/LockedCallback.lean`, `Examples/TaskQueue/Closed.lean`; `Tests/Interface/Lock.lean`,
`Tests/Interface/Codes.lean`. The field `newlock_spec_delay_init` is used only by
`Lock.newlock_spec` (searched `newlock_spec_delay_init`).

**Inventory.**

| line | kind | name | what it says | verdict | why |
|---|---|---|---|---|---|
| 29 | class | `Lock (S : Sig)` | the interface | keep | one class at a signature, as upstream's `Lock GF` |
| 31, 33, 35 | field | `newlock`, `acquire`, `release` | the programs | keep | — |
| 37 | field | `name : Type` | ghost names | keep | upstream also asks `Inhabited name`; dropped silently (finding 2) |
| 39 | field | `isLock γ lk (R : S.Code) : S.iProp` | the handle, indexed by the code | keep | the handle depends on the code only, not on a meaning (compare `RwLock.isRwLock`) |
| 41 | field | `locked γ` | the token | keep | — |
| 43 | field | `isLock_persistent` | — | keep | — |
| 45 | field | `isLock_hasCode : HasCode S.level (isLock γ lk R)` | a code can store the handle | keep | new; lets a lock protect a lock (`Examples/NestedLocks.lean`) |
| 47 | field | `locked_hasRank : HasRank (locked γ) Rank.zero` | the token is storable | keep | stands for upstream's `locked_timeless` |
| 49 | field | `locked_exclusive` | `locked γ ∗ locked γ ⊢ False` | keep | upstream's |
| 52 | field | `newlock_spec_delay_init` | for a code `R` fixed beforehand: `newlock #()` returns `lk γ` with `∀ E, P G ={E}=∗[G] isLock γ lk R` | restate | finding 1 |
| 56 | field | `acquire_spec` | `{{ isLock γ lk R }} acquire lk @ G ; ⊤ {{ RET #(); locked γ ∗ P G }}` | keep | upstream's with `P G` for `R` |
| 60 | field | `release_spec` | `{{ isLock γ lk R ∗ locked γ ∗ P G }} release lk @ G ; ⊤ {{ RET #(); True }}` | keep | upstream's |
| 65–66 | attribute | `instance_reducible`, `instance` on the law fields | — | keep | — |
| 72 | theorem | `Lock.newlock_spec` | `{{ P G }} newlock #() @ G ; ⊤ {{ lk γ, RET lk; isLock γ lk R }}` | keep | upstream's derived lemma; what every client uses |

**Compared with upstream** (`class Lock (GF)`, upstream L24–45).

| upstream | here | |
|---|---|---|
| `lockG : BundledGFunctors → Type`, first argument of `isLock`, `locked` | gone; an implementation asks its ghost state by `[Component (GenMap …) S.Base]` | fine, not said |
| `[lock_name_inhabited : Inhabited name]` | gone | not said |
| `isLock_iff : isLock N γ lk R₁ ⊢ ▷ □ (R₁ ∗-∗ R₂) -∗ isLock N γ lk R₂`, and the derived `isLock_contractive`, `is_lock_ne` | gone | said only in the guide's table ("no `isLock_iff`"), not in this file |
| `locked_timeless` | `locked_hasRank` | said |
| `newlock_spec_delay_init : {{ True }} newlock #() {{ v γ, RET v; ∀ R E, R ={E}=∗ isLock N γ v R }}` | `R` is an argument of the specification | **weaker**, not said (finding 1) |
| `acquire_spec`, `release_spec` at mask `⊤` | the same, at `@ G ; ⊤`, with `P G` | same generality |
| — | `isLock_hasCode` | new |

**Findings.**

1. **major** (X2) — `Lock.lean:52-54`:
   ```lean
   newlock_spec_delay_init {G : S.Know} (R : S.Code) {P : S.Know → S.iProp} [R.Means P] :
     {{ True }} hl(&newlock #()) @ G ; ⊤
     {{ lk γ, RET lk; ∀ E : NSet Name, P G ={E}=∗[G] isLock γ lk R }}
   ```
   Upstream quantifies `R` in the postcondition (`∀ R E, R ={E}=∗ isLock N γ v R`): the client
   chooses the protected resource *after* the call, when it knows `lk`, `γ` and whatever it
   allocated since. That is the whole purpose of "delay_init" (a lock whose resource mentions the
   lock, or names created later). Here `R` is fixed before the call, so only the *giving* of the
   resource is delayed, not its choice; `R` cannot mention `lk` or `γ`. The docstring ("the handle
   is made at any mask once the meaning of `R` is given", L50–51) reads as if nothing were lost.
   The same statement is in `SpinLock.lean:80-82` and `TicketLock.lean:121-123`. Both proofs
   introduce the mask and the resource only after the program has run (`SpinLock.lean:90`,
   `TicketLock.lean:134`: `iintro %E HR`), so the general form should be provable by the same
   text with `iintro %R %E HR`, the meaning being the default one, `R.pred G`:
   ```lean
   newlock_spec_delay_init {G : S.Know} :
     {{ True }} hl(&newlock #()) @ G ; ⊤
     {{ lk γ, RET lk; ∀ (R : S.Code) (E : NSet Name), R.pred G ={E}=∗[G] isLock γ lk R }}
   ```
   and `Lock.newlock_spec` rewrites `R.pred` to `P` by `Code.Means.pred_eq`. To verify (j). If it
   holds, restate the field; if something prevents it, say in the docstring that `R` is fixed
   before the call and why.
2. **minor** — what is dropped is not said where the reader looks. The module docstring says
   "Iris-Lean's interface of a lock" and lists what is there. Missing without a word: `isLock_iff`
   (and so contractiveness and non-expansiveness of the handle), `Inhabited name`, `lockG`. The
   first matters to users: the handle is indexed by the *code*, so `isLock γ lk code(A ∗ B)` and
   `isLock γ lk code(B ∗ A)` are two handles with no law between them, where Iris has
   `is_lock_iff`. What the package offers instead is in a test file,
   `Tests/Interface/Lock.lean:23` (`acquire_spec_wand`) and `:33` (`release_spec_wand`), whose
   docstring says exactly this ("Where Iris-Lean changes the resource of a lock by `is_lock_iff`, a
   client … converts what the rules give and take"). These two lemmas are derived rules of the
   interface that a client would use; they belong in `Lock.lean` beside `Lock.newlock_spec`
   (verdict **move**), and the docstring should have the sentence.
3. **minor** (shape, as upstream) — the class holds the programs together with the proofs, and it
   is indexed by the signature. So a client *program* is a function of the logic:
   `def counterClient (S : Sig) [L : Lock S] : Exp` (`Examples/LockClient.lean:35`),
   `LockedQueue.push (S : Sig) [L : Lock S] : Val` (`LockedQueue.lean:36`), and a closing theorem
   states adequacy of `twoLockClient twoLockSig SpinLock.instLock TicketLock.instLock`
   (`Examples/TwoLocks.lean:121`), a program applied to a signature and two proof-carrying
   dictionaries. Upstream has the same shape, and `scripts/StatementBase.lean` accepts the
   signature in closing statements, so this is not an error; but for a publication the programs
   and their trusted statements would read better if the three values were a structure of their
   own (`LockCode`) and `Lock S c` the specification of a `c : LockCode`. Worth one sentence in
   the review, not a blocker.
4. **nit** — two ways to name a program that depends on an interface: explicit signature with an
   instance argument (`LockedQueue.push S`, `counterClient S`) and explicit instance
   (`TaskQueue.run Q`, `TaskQueue.lean:81`). One convention would do.

**To verify with Lean.** (j) The field of finding 1 with `∀ (R : S.Code) (E : NSet Name), R.pred G ={E}=∗[G] isLock γ lk R`;
`SpinLock.newlock_spec` and `TicketLock.newlock_spec` with `iintro %R %E HR` (their
`Sig.inv_alloc … (lockInv γ l R)` should find `(lockInv γ l R).Means` with `R.pred` for `R`);
`Lock.newlock_spec` by `imod Hinit $$ %R %⊤ [HR]` after rewriting with `Code.Means.pred_eq`.

**Good.** The class is small and its instances share it exactly: `SpinLock.instLock` and
`TicketLock.instLock` fill the same thirteen fields from theorems with the same statements, and
clients are closed at either (`Examples/SentHandles.lean:96,100`) or at both in one program
(`Examples/TwoLocks.lean`). The handle is a function of the code alone. The instances are
`@[instance_reducible] def`s that the client chooses, which is what makes two locks at one
signature possible. `isLock_hasCode` is the one field Iris cannot have and it is used
(`Examples/NestedLocks.lean`).

---

## 8. `LockedQueue.lean` (200 lines; no upstream counterpart)

**Purpose.** A container on any lock: a pair of a lock and a cell holding a HeapLang list
(`listVal`); `push` puts an element in front and `pop` takes the first one, both under the lock.
Elements satisfy a family of codes `Φ`. With `Φ := TaskQueue.taskCode` it is an instance of
`TaskQueue`. The docstring is accurate. (It is a stack: last in, first out. The specifications
promise no order, so nothing is wrong, but "queue" in the file name and in `isQueue` promises
more than the program does.)

**Used by.** `Examples/SentHandles.lean` (`newQueue_spec`, `push_spec`, `pop_spec`, with handles as
elements), `Examples/TaskQueue/Closed.lean:31` (`instTaskQueue`), `Tests/Interface/Codes.lean:502`.
`put_spec` and `take_spec` only by `instTaskQueue`.

**Inventory.**

| line | kind | name | what it says | verdict | why |
|---|---|---|---|---|---|
| 27 | def | `listVal : List Val → Val` | the HeapLang value of a list (`injl #()` / `injr (t, ts)`) | keep | — |
| 32, 36, 41 | def | `newQueue S`, `push S`, `pop S` | the programs, over the lock `L : Lock S` | keep | explicit `S`: see `Lock.lean` nit 4 |
| 55 | abbrev | `content Φ c` | the code `∃ ts, c ↦ listVal ts ∗ [∗list] t ∈ ts, Φ t` | keep | abbrev so that its meaning is found; reason not stated here |
| 60 | def | `isQueue Φ q` | `∃ γ lk c, ⌜q = (lk, #c)⌝ ∗ L.isLock γ lk (content Φ c)` | keep | a function of the codes alone |
| 64, 67 | instance | `isQueue_persistent`, `isQueue_hasCode` | — | keep | the recipe of the guide |
| 76 | theorem | `newQueue_spec Φ` | `{{ True }} newQueue S #() {{ q, RET q; isQueue Φ q }}` | keep | — |
| 94 | theorem | `push_spec` | `{{ isQueue Φ q ∗ P t G }} push S q t @ G ; ⊤ {{ RET #(); True }}` | keep | the general statement; same shape as `Mailbox.send_spec` |
| 112 | theorem | `pop_spec` | `{{ isQueue Φ q }} pop S q @ G ; ⊤ {{ v, RET v; ⌜v = injl #()⌝ ∨ ∃ t, ⌜v = injr t⌝ ∗ P t G }}` | keep | same shape as `Mailbox.take_spec` |
| 153 | theorem | `put_spec` | `push_spec` at tasks: takes `known[G](task f a)` | merge | finding 1 |
| 165 | theorem | `take_spec` | `pop_spec` at tasks | merge / rename | findings 1, 2 |
| 184 | `@[instance_reducible] def` | `instTaskQueue` | the instance of `TaskQueue S` | keep | — |

**Findings.**

1. **major** (X3) — `LockedQueue.lean:153-180` and `Mailbox.lean:133-160` are the same 28 lines
   up to the names (`isQueue`/`isMailbox`, `push S`/`send`, `push_spec`/`send_spec`,
   `pop_spec`/`take_spec`, `%t`/`%m`). Compare `LockedQueue.lean:153-163`
   ```lean
   theorem put_spec (q f a : Val) :
       {{ isQueue taskCode q ∗ known[G](task f a) }} hl(&(push S) &q v((&f, &a))) @ G ; ⊤
       {{ RET hl_val(#()); True }} := by
     wp_start
     iintro %Ψ ⟨#Hq, Ht⟩ HΨ
     wp_apply push_spec $$ [$Hq Ht] with -
     · iexists f, a
       iframe Ht
       ipureintro; rfl
     iapply HΨ
     itrivial
   ```
   with `Mailbox.lean:133-143`. The cause is the generality of the class: both files first prove
   the same *general* specification of a container of elements `Φ` (`push_spec`/`pop_spec` and
   `send_spec`/`take_spec` have identical shapes), and `TaskQueue` then asks each for its
   specialization at `taskCode`. If the interface were the general one (a class with
   `isQueue (Φ : Val → S.Code) (q : Val)`, `put_spec` and `take_spec` under
   `[∀ t, (Φ t).Means (P t)]`), the specialization at tasks would be proved once, in
   `TaskQueue.lean`, for every instance; `Examples/SentHandles.lean`, which stores handles in both
   containers, could be written against the interface; and four theorems (56 lines) would go.
2. **minor** — names. Here `take_spec` (L165) is the *task* specialization of `pop_spec`; in
   `Mailbox.lean` `take_spec` (L98) is the *general* statement and `take_task_spec` (L145) the
   specialization. `put_spec` and `take_spec` are named after the fields of `TaskQueue`, but they
   are statements about `push S` and `pop S`. Until finding 1 is acted on: `push_task_spec`,
   `pop_task_spec` here, `send_task_spec`, `take_task_spec` there.
3. **nit** — `LockedQueue.lean:84, 107, 122, 125`: `simp only [listVal]` four times to unfold the
   list value at a constructor. Terminal in effect (the next tactic reads the unfolded goal), and
   harmless; noted only because it is the file's one recurring non-proof-mode step.

**Good.** The file is written entirely against `[L : Lock S]`: 13 and 26 lines of proof for the
two operations, with `L.acquire_spec`/`L.release_spec` applied by `wp_smart_apply … $$ Hlk`, the meaning of
`content Φ c` arriving already destructured (`with ⟨Hγ, %ts, Hc, Hts⟩`). This is the best
evidence in the directory that the `[R.Means P]` design composes: a library over an abstract
lock, with an abstract family of codes, needs no lemma about meanings.

---

## 9. `Mailbox.lean` (179 lines; no upstream counterpart)

**Purpose.** A cell that holds one message or none: `send` overwrites, `take` empties by an atomic
exchange. Messages satisfy a family of codes `Φ`; the handle `isMailbox Φ q` is an invariant and
has a code. With `Φ := taskCode` it is a `TaskQueue` that keeps one waiting task. Docstring
accurate (including "dropping one that waits").

**Used by.** `Examples/SentHandles.lean`, `Examples/RecursiveMailbox.lean` (the programs),
`Examples/TaskQueue/Closed.lean:42` (`instTaskQueue`, at `heapSig`: the one task queue that needs
no ghost state), `Tests/Interface/Codes.lean:504`.

**Inventory.**

| line | kind | name | what it says | verdict | why |
|---|---|---|---|---|---|
| 27, 30, 33 | def | `newMailbox`, `send`, `take` | the programs | keep | — |
| 36 | abbrev | `mailboxN` | the namespace | keep | — |
| 45 | abbrev | `mailboxInv Φ l` | the code `l ↦ injl #() ∨ ∃ m, l ↦ injr m ∗ Φ m` | keep | reason for `abbrev` stated |
| 50 | def | `isMailbox Φ q` | `∃ l, ⌜q = #l⌝ ∗ inv mailboxN (mailboxInv Φ l)` | keep | — |
| 53, 56 | instance | `isMailbox_persistent`, `isMailbox_hasCode` | — | keep | — |
| 65 | theorem | `newMailbox_spec Φ` | `{{ True }} newMailbox #() {{ q, RET q; isMailbox Φ q }}` | keep | — |
| 81 | theorem | `send_spec` | `{{ isMailbox Φ q ∗ P m G }} send q m @ G ; ⊤ {{ RET #(); True }}` | keep | — |
| 98 | theorem | `take_spec` | `{{ isMailbox Φ q }} take q @ G ; ⊤ {{ v, RET v; ⌜v = injl #()⌝ ∨ ∃ m, ⌜v = injr m⌝ ∗ P m G }}` | keep | — |
| 133 | theorem | `put_spec` | `send_spec` at tasks | merge | `LockedQueue.lean` finding 1 |
| 145 | theorem | `take_task_spec` | `take_spec` at tasks | merge | the same |
| 163 | `@[instance_reducible] def` | `instTaskQueue` | the instance | keep | — |

**Findings.**

1. **major** (X3) — `Mailbox.lean:133-160`: see `LockedQueue.lean` finding 1.
2. **nit** — `Mailbox.lean:107-121`: the two branches of `take_spec` begin with the same four
   lines (`wp_xchg` / `imod Hclose $$ [Hl]` / `· ileft; iexact Hl` / `imodintro`), where
   `send_spec` (L89–96) shares its branches by `all_goals`. The body that closes is the left
   disjunct in both branches, so the four lines can be shared the same way.
3. **nit** — `send_spec` drops the message that waits together with its resource (`-` at L89).
   That is sound in an affine logic and the docstring says so; a reader from Iris will look for
   the sentence in the statement's docstring too (L80 has it).

**Good.** 100 lines for a concurrent data structure with a higher-order invariant, an atomic
exchange, and a handle that a code stores; no ghost state. `iinv … with (Hl | ⟨%m, Hl, Hm⟩)` names
the cases of the body directly.

---

## 10. `NondetBool.lean` (50 lines; upstream `NondetBool.lean`, 49 lines)

**Purpose.** A boolean chosen by a race between a store in a forked thread and a load. One
specification. Docstring accurate; it names the renamed statement (upstream `nondetBool.spec`).
No "## Main statements" header.

**Used by.** Nothing (searched `nondetBool`).

**Inventory.**

| line | kind | name | what it says | verdict | why |
|---|---|---|---|---|---|
| 22 | def | `nondetBool` | the program | keep | upstream's |
| 25 | abbrev | `nondetBoolN` | the namespace `nroot.@"nondet_bool"` | keep | upstream writes `` `rnd `` inline; a named namespace is better |
| 29 | theorem | `nondetBool_spec` | `{{ True }} nondetBool #() {{ (b : Bool), RET #b; True }}` | keep | upstream's statement |

**Compared with upstream.** The same statement. The proof is upstream's line for line, without the
`>` of the timeless body, with `wp_fork` (the thread first) for `wp_apply wp_fork $$ [K] []`, and
`Sig.inv_alloc nondetBoolN code(∃ b : Bool, l ↦ hl_val(#b))` for `inv_alloc`.

**Findings.** None of substance. It is the one library that writes the body of its invariant
inline as `code(…)` (L36) and not as an `abbrev`, which shows that the `abbrev` of the other
files is a convenience and not a requirement — worth a sentence in the guide's §8, which
presents the `abbrev` as the way.

**Good.** 15 lines of proof for upstream's 14 (the extra one is `wp_start`); the smallest example
of fork with an invariant.

---

## 11. `Par.lean` (87 lines; upstream `Par.lean`, 77 lines)

**Purpose.** Parallel composition `e₁ ‖ e₂`: the value `par` (spawn the first thunk, run the
second, join) with the notation, the rule `par_spec` for two thunks and `wp_par` for two
expressions. The docstring (L5–15) says the two differences it sees: the first side's
postcondition is a family of codes, and there is no later. Its last sentence ("The conclusion is
at all hypotheses of coinduction, `WP[r, g]`, so that the rule applies inside a loop") is true and
leaves out that the premises are not (finding 1).

**Used by.** `wp_par`: `Examples/ParClient.lean:59`, `Examples/ArrayClient.lean:82`,
`Examples/RwLockClient.lean:122`. `par_spec`: only `wp_par`. The notation `‖`: the same three
examples.

**Inventory.**

| line | kind | name | what it says | verdict | why |
|---|---|---|---|---|---|
| 30 | abbrev | `parN` | the namespace of the join handles | keep | upstream's (a `def` there) |
| 34 | def | `par` | the program | keep | upstream's |
| 42, 44 | syntax, macro_rules | `e₁ ‖ e₂` | `par (λ _, e₁) (λ _, e₂)` | restate (scope it) | finding 3: the same unscoped production as upstream's |
| 51 | theorem | `par_spec` | from `WP f₁ #() @ G ; ⊤ {{ v, P₁ v G }}`, `WP f₂ #() @ G ; ⊤ {{ Ψ₂ }}` and the wand of the pair, `WP[r, g] par f₁ f₂ @ G ; ⊤ {{ Φ }}` | generalize | findings 1, 2 |
| 70 | theorem | `wp_par` | the same for expressions under thunks | generalize | findings 1, 2; what clients apply |

**Compared with upstream.**
```lean
-- upstream
theorem par_spec (Ψ1 Ψ2 : Val → IProp GF) (f1 f2 : Val) (Φ : Val → IProp GF) :
    ⊢ WP hl(&f1 #()) {{ Ψ1 }} -∗ WP hl(&f2 #()) {{ Ψ2 }} -∗
      (▷ ∀ (v1 v2 : Val), Ψ1 v1 ∗ Ψ2 v2 -∗ ▷ Φ hl_val((&v1, &v2))) -∗
      WP hl(&par &f1 &f2) {{ Φ }}
```
Same mask (`⊤`), same shape. Different: (i) no laters (said); (ii) `Ψ₁ : Val → S.Code` with its
meaning `P₁`, `Ψ₂ : Val → S.iProp` — asymmetric (said); (iii) the premises are at no hypothesis of
coinduction, which under Löb induction upstream's are not (not said). The proof is upstream's line
for line plus `iapply Sig.gwp_of_wp`.

**Findings.**

1. **major** (X1) — `Par.lean:54-56` and `Par.lean:73-75`:
   ```lean
   ⊢ WP hl(&f₁ #()) @ G ; ⊤ {{ v, P₁ v G }} -∗
     WP hl(&f₂ #()) @ G ; ⊤ {{ v, Ψ₂ v }} -∗
     (∀ v₁ v₂, P₁ v₁ G ∗ Ψ₂ v₂ -∗ Φ hl_val((&v₁, &v₂))) -∗
     WP[r, g] hl(&par &f₁ &f₂) @ G ; ⊤ {{ Φ }}
   ```
   Both branches must be proved at `S.wpAt G`, that is with no coinduction hypothesis, and the
   second line of the proof, `iapply Sig.gwp_of_wp` (L59), throws the hypotheses of the goal away.
   So in a function proved by `wp_cofix as IH` whose recursive calls are inside `‖` (parallel
   divide and conquer: a parallel Fibonacci, a parallel tree walk, a parallel quicksort), `IH`
   proves neither branch. In Iris-Lean `wp_par` under `iloeb` works, because the `▷` of the Löb
   hypothesis is gone after the first step and the hypothesis is then an ordinary persistent
   proposition. The package's own fork law lets the forked thread use the guarded hypotheses
   (`HeapLang/TacticLemmas.lean:319-322`, `gwp_fork_guarded`: "the forked thread at the hypotheses
   `g g`"), and `f₂ #()` runs in the current thread after steps, so both premises can plausibly be
   at `WP[g, g]`. To verify (k), (l). The alternative today is to go through a known claim
   (`Sig.known_cofix_pure_step_triple`), which asks `[S.Generated G]` and pre- and postconditions
   that are codes; neither the docstring nor the guide (§6, §7) says that this is what recursion
   through `par` costs.
2. **minor** — the asymmetry is paid by every client. All three applications write the
   postcondition twice, once as a code and once as a proposition:
   `Examples/ParClient.lean:59`
   ```lean
   wp_smart_apply wp_par (fun _ => ↑(ccounter γ (Qp.half 1) 1)) (fun _ => ccounter γ (Qp.half 1) 1)
   ```
   `Examples/RwLockClient.lean:122-123` (`fun v => code(⌜…⌝)` then `fun v => iprop(⌜…⌝)`),
   `Examples/ArrayClient.lean:83-86` (three lines each). In all three the first postcondition does
   not depend on the knowledge. A second rule for that common case would restore upstream's
   statement: `(Ψ₁ Ψ₂ : Val → S.iProp) [∀ v, HasCode S.level (Ψ₁ v)]`, derived from `wp_par` at the
   code of `Ψ₁ v` (the coercion `↑` that `ParClient` writes by hand). To verify (m).
3. **minor** (X8) — `Par.lean:42`: `syntax:55 hl_exp:56 " ‖ " hl_exp:55 : hl_exp` is not scoped,
   and is character for character upstream's production
   (`.lake/packages/iris/Iris/Iris/HeapLang/Lib/Par.lean:33`), with a macro to a different `par`.
   The package does not import upstream's `Lib/Par.lean`, so nothing breaks here; a user file that
   imports both (to compare, or to port a development gradually) gets two parses of every `‖`. The
   notations of `HeapLang/Sig/Notation.lean` are `scoped`; this one should be too
   (`scoped syntax` in `HeapLangNotation` or in `NoStepIndex.HeapLang.Par`).
4. **minor** (X9) — `Par.lean:52`, `Par.lean:71`:
   `{r g : Conf S.Base S.GF Exp Val → S.iProp}`. These are the only statements of the directory
   that must write the type of coinduction hypotheses, and they do it in the vocabulary of
   `ProgramLogic/` (`Conf`) and of the signature's fields (`S.Base`, `S.GF`). Any user rule "that
   is not a triple and is used in a loop" (guide §6) needs this binder. The interface should give
   it a word (say `S.Hyps`), next to `S.gwpAt` in `HeapLang/Sig/Basic.lean`.
5. **nit** — binder names: `Ψ₁` is a family of codes and `P₁` its meaning, `Ψ₂` a family of
   propositions. Elsewhere in the directory codes are `R`, `Φ` and meanings `P`. `(q₁ : Val → S.Code)`
   with `Q₁`, and `Q₂`, would read more easily.

**To verify with Lean.** (k) In a scratch file: a function whose recursive calls are under `‖`,
proved with `wp_cofix`:
```lean
def pfib : Val := hl_val(rec pfib n :=
  if n < #2 then n else let p := (pfib (n - #1) ‖ pfib (n - #2)); fst(p) + snd(p))
theorem pfib_spec (n : Nat) : {{ True }} hl(&pfib #n) {{ v, RET v; ⌜∃ k : Int, v = hl_val(#k)⌝ }} := by
  wp_start; iintro %Φ - HΦ
  wp_cofix as IH generalizing %n %Φ
  wp_rec
  …
  wp_smart_apply wp_par (fun v => code(⌜∃ k : Int, v = hl_val(#k)⌝))
    (fun v => iprop(⌜∃ k : Int, v = hl_val(#k)⌝))
  -- expected: the two premises are `WP … @ G ; ⊤ {{ … }}` and `iapply IH` fails on them
```
(l) The rules with guarded premises:
```lean
theorem spawn_spec' (Ψ : Val → S.Code) {P} [∀ v, (Ψ v).Means (P v)] (f : Val) {r g} (Φ : Val → S.iProp) :
    ⊢ WP[g, g] hl(&f #()) @ G ; ⊤ {{ v, P v G }} -∗
      (∀ l : Loc, joinHandle N l Ψ -∗ Φ hl_val(#l)) -∗
      WP[r, g] hl(&spawn &f) @ G ; ⊤ {{ Φ }}
theorem par_spec' … :
    ⊢ WP[g, g] hl(&f₁ #()) @ G ; ⊤ {{ v, P₁ v G }} -∗
      WP[g, g] hl(&f₂ #()) @ G ; ⊤ {{ v, Ψ₂ v }} -∗
      (∀ v₁ v₂, P₁ v₁ G ∗ Ψ₂ v₂ -∗ Φ hl_val((&v₁, &v₂))) -∗
      WP[r, g] hl(&par &f₁ &f₂) @ G ; ⊤ {{ Φ }}
```
with the present proof texts minus `iapply Sig.gwp_of_wp` (after `wp_rec` the goal is at `g g`;
`wp_fork $$ [Hf]` gives the thread at `g g`; `Sig.wp_wand` is stated at any `r g`). Then (k) with
`par_spec'`. (m) The symmetric rule of finding 2.

**Good.** The proof is ten lines and reuses `spawn_spec` and `join_spec` as triples by
`wp_smart_apply`; the notation makes the examples read as in Iris.

---

## 12. `Quicksort.lean` (308 lines; upstream `Quicksort.lean`, 314 lines)

**Purpose.** A list library in the heap (`nil`, `cons`, `append`, `partition`, `quicksort` over the
predicate `isList v ls`) with its specifications, and a closed program `sortAndCheck ls` (build
the list, sort it, check it) with its adequacy at the standard signature. Docstring accurate
("statement by statement"; `wp_cofix` for `iloeb` "with the same variables generalized").

**Used by.** Nothing imports it but `Core.lean`. `sortAndCheck_adequate` is one of the closing
theorems of `scripts/Axioms.lean` (L112) and of the README. No example, no test.

**Inventory.**

| line | kind | name | what it says | verdict | why |
|---|---|---|---|---|---|
| 30, 33, 36, 48, 64 | def | `nil`, `cons`, `append`, `partition`, `quicksort` | the programs | keep | upstream's |
| 79 | def | `makeList : List Int → Exp` | the program that builds a given list | move | part of the closed case study (finding 1) |
| 85 | def | `checkSorted` | the program that checks sortedness | move | the same |
| 104 | def | `isList v ls` | `v` is a heap list of the integers `ls` (recursive) | keep | upstream's; a proposition, not a code (nothing stores it) |
| 109, 111 | theorem | `isList_nil`, `isList_cons` | the two unfoldings, by `.rfl` | keep | upstream's |
| 121, 130 | theorem | `nil_spec`, `cons_spec` | constructors | keep | upstream's |
| 143 | theorem | `append_spec` | `{{ isList l1 ls1 ∗ isList l2 ls2 }} append l1 l2 {{ v, RET v; isList v (ls1 ++ ls2) }}` | keep | upstream's |
| 164 | theorem | `partition_spec` | the two filtered lists | keep | upstream's |
| 196 | theorem | `quicksort_spec` | returns a sorted permutation | keep | upstream's |
| 226 | theorem | `wp_makeList` | `{{ emp }} makeList l {{ v, RET v; isList v l }}` | rename, move | a triple named `wp_…` (upstream's name); `makeList_spec` |
| 241 | theorem | `wp_checkSorted` | on a sorted list the check returns `#true` | rename, move | `checkSorted_spec` |
| 281 | def | `sortAndCheck` | the closed program | move | finding 1 |
| 286 | theorem | `sortAndCheck_spec` | `{{ True }} sortAndCheck l {{ RET #true; True }}` | move | — |
| 299 | theorem | `sortAndCheck_adequate` | `Adequate (sortAndCheck l) σ (fun v => v = #true)` | move | upstream `sortAndCheckAdequate`; the renaming is not said |

**Compared with upstream.** Every statement is upstream's (mask `⊤`, no `@ E`, the same
postconditions). The adequacy statement is `Adequate e σ φ` with a postcondition on the value
alone, where upstream's is `adequate .NotStuck e σ (fun v _ => …)`. Proofs: `wp_cofix` for `iloeb`
with identical `generalizing` clauses (L148, L170, L201, L248); Lean `induction` for `iinduction`
in `wp_makeList`; shorter by the absence of `imodintro` before `iapply HΦ` and of
`rw [decide_eq_true …]`.

**Findings.**

1. **minor** — placement. The second half of the file (`makeList`, `checkSorted`, their two
   specifications, `sortAndCheck`, its specification and adequacy; L78–98, L226–301) is a closed
   case study, and `Quicksort.lean` is the only file of `HeapLang/Lib/` that imports
   `HeapLang/Sig/Adequacy` and `HeapLang/Sig/Standard` (L3–4): a library that depends on the
   standard signature and on adequacy. The package has a directory for closed programs
   (`Examples/`), where every other adequacy theorem of a client lives. Verdict **split**: the
   list library and `quicksort_spec` stay; the closed program goes to `Examples/Quicksort.lean`.
   Upstream keeps them together, which explains the present layout and does not justify it here.
2. **minor** — `Quicksort.lean:268-270`:
   ```lean
   · have hle : va ≤ hd := hva hd mem_cons_self
     wp_pures
   ```
   `hle` is never named again. It is there for the simproc `wpDecideOmega`, which decides
   `va ≤ hd` during `wp_pures` from the local context. Delete the `have` and the proof breaks in a
   place that does not mention it. One comment (`-- for wp_pures: decides the comparison`) or an
   explicit form (`wp_pures using hle`, if the tactic had one) would make the proof readable; the
   branch above (L262–267) is the same text without the `have`, so the two branches could then be
   one.
3. **nit** — `wp_makeList`, `wp_checkSorted`: triples named `wp_…` in a file whose other triples
   are `…_spec` (upstream's inconsistency, kept).
4. **nit** — `Quicksort.lean:23`: `open Iris.ProgramLogic Iris.ProgramLogic.Language` is needed for
   `Adequate` at most; to verify whether both are used.

**To verify with Lean.** Nothing specific.

**Good.** The most convincing "it is the same proof" exhibit of the package: seven specifications
whose proof texts differ from upstream's by `wp_start`, `wp_cofix` for `iloeb`, and deleted lines.
The closed theorem is three lines (`Sig.wp_adequacy (S := heapSig) …`).

---

## 13. `RwLock.lean` (98 lines; upstream `RwLock.lean`, 107 lines)

**Purpose.** The interface of a reader-writer lock as a class `RwLock S`: five programs, the handle
`isRwLock γ lk Φ` for a family of codes `Φ : Qp → S.Code`, the tokens `readerLocked γ q` and
`writerLocked γ`, their laws, and five specifications. The docstring (L7–18) is accurate and
explains the fractional requirement well ("fractional at every knowledge, as the handle is used at
every knowledge").

**Used by.** One instance (`RwSpinLock.instRwLock`), one client (`Examples/RwLockClient.lean`),
one test line (`Tests/Interface/Codes.lean:500`).

**Inventory.**

| line | kind | name | what it says | verdict | why |
|---|---|---|---|---|---|
| 32 | class | `RwLock (S : Sig)` | the interface | keep | a `structure` upstream; a class here, as `Lock` (not said) |
| 34–42 | field | the five programs | — | keep | — |
| 44 | field | `name : Type` | — | keep | — |
| 46 | field | `isRwLock γ lk Φ {P} [∀ q, (Φ q).Means (P q)] : S.iProp` | the handle, with the meaning and its instances as arguments | restate | finding 1 |
| 49, 51 | field | `readerLocked γ q`, `writerLocked γ` | the tokens | keep | — |
| 53, 56 | field | `isRwLock_persistent`, `isRwLock_hasCode` | — | restate with L46 | carry `{P} [Means]` too |
| 59, 61 | field | `readerLocked_hasRank`, `writerLocked_hasRank` | rank `0` | keep | stand for upstream's `*_timeless` |
| 63, 65 | field | `writerLocked_exclusive`, `writerLocked_not_readerLocked` | — | keep | upstream's |
| 67 | field | `newlock_spec` | `{{ P 1 G }} newlock #() @ G ; ⊤ {{ lk γ, RET lk; isRwLock γ lk Φ }}` under `[∀ G', Fractional (P · G')]` | keep | upstream's with `Fractional` for `AsFractional` |
| 71, 76, 81, 86 | field | `acquireReader_spec`, `releaseReader_spec`, `acquireWriter_spec`, `releaseWriter_spec` | upstream's four triples with `P q G` for `Φ q` | keep | same masks, same fractions |
| 91–93 | attribute | instances | — | keep | — |

**Compared with upstream** (`structure RwLock (GF)`, upstream L24–62). Same five specifications,
same postconditions (`acquireReader_spec` gives some fraction `q`), mask `⊤`. Gone: `rwlockG`;
`isRwLock_iff` and the derived `isRwLock_contractive` (upstream L41, L76) — not said in the file
nor in the guide's row ("the protected family a family of codes"); `*_timeless` → `*_hasRank`
(said). `newlock_spec` takes `[∀ G', Fractional (P · G')]` where upstream takes
`[AsFractional P ioΦ Φ ioq 1]` (said).

**Findings.**

1. **major** (X4) — `RwLock.lean:46-47`:
   ```lean
   isRwLock (γ : name) (lk : Val) (Φ : Qp → S.Code) {P : Qp → S.Know → S.iProp}
     [∀ q, (Φ q).Means (P q)] : S.iProp
   ```
   The handle takes the *meaning* of the codes and its instances as arguments. `P` is a function
   of `Φ` (`P q = (Φ q).pred`), so this is redundant data, and it makes the term
   `isRwLock γ lk Φ` depend on how instance search resolved `Means`: at an abstract `Φ` it is the
   default `Means.pred` (`P := fun q => (Φ q).pred`), at a concrete family it is the syntactic
   meaning. The two are equal only by unfolding `Code.pred` at the concrete codes. Every other
   handle of the directory is a function of its codes alone (`Lock.isLock γ lk R`,
   `LockedQueue.isQueue Φ q`, `Mailbox.isMailbox Φ q`, `Spawn.joinHandle N l Ψ`), and takes
   `Means` only in the specifications. The cost is visible in the gate: the instance argument is
   unused in the body, and `scripts/LintAll.lean:37` lists
   `(`unusedArguments, ``NoStepIndex.HeapLang.RwSpinLock.isRwLock)` among the expected findings,
   with a paragraph of justification (L25–33). The implementation needs `P` only for
   `⌜∀ G, Fractional (P · G)⌝` (`RwSpinLock.lean:83`), which can be said of the codes:
   `⌜∀ G, Fractional (fun q => (Φ q).pred G)⌝`. Then the handle is `isRwLock γ lk Φ`, three fields
   lose their `{P} [Means]`, the lint exception goes, and the specifications convert with
   `Code.Means.pred_eq` once (`newlock_spec` in, `tryAcquireReader_spec` and
   `releaseReader_spec` out). To verify (n), (o).
2. **minor** — the client must state `Fractional` at the syntactic meaning, by writing the body
   of its code a second time: `Examples/RwLockClient.lean:31-35`
   ```lean
   abbrev evenCell (c : Loc) (q : Qp) : S.Code :=
     code(∃ n : Int, c ↦{.own q} hl_val(#n) ∗ ⌜n % 2 = 0⌝)
   instance evenCell_fractional (c : Loc) :
       Fractional fun q => iprop(∃ n : Int, c ↦{.own q} hl_val(#n) ∗ ⌜n % 2 = 0⌝ : S.iProp) where
   ```
   The instance is found only if this copy matches what instance search computes for
   `(evenCell c q).Means`. That is the general price of `[R.Means P]` whenever a client has to
   *state* something about the meaning (also `Examples/LandinsKnot.lean:38-49`: codes `natPre`,
   `factPost`, and their bodies again in `factF_spec`). The guide should name this cost and the
   idiom that limits it (an `abbrev` for the proposition, used by both).
3. **minor** — `isRwLock_iff` dropped without a word (see `Lock.lean` finding 2; the same
   consequence: the handle is tied to the syntax of `Φ`).

**To verify with Lean.** (n) Does a handle built with the default instance match one built with
the structural instance? In a file importing `Examples/RwLockClient.lean`:
```lean
example {S : Sig} [L : RwLock S] (γ : L.name) (lk : Val) (c : Loc) :
    L.isRwLock γ lk (evenCell c) ⊢
      L.isRwLock γ lk (evenCell c) (P := fun q => (evenCell c q).pred) := by
  iintro H; iexact H
```
(o) `RwSpinLock.isRwLock` without `{P} [Means]`, with `⌜∀ G, Fractional (fun q => (Φ q).pred G)⌝`;
`RwLock` with `isRwLock (γ) (lk) (Φ) : S.iProp`; the seven specifications and the client.

**Good.** The docstring's account of why `Fractional` is asked at every knowledge is the kind of
explanation the other files lack. The specifications are upstream's exactly, fractions included.

---

## 14. `RwSpinLock.lean` (385 lines; upstream `RwSpinLock.lean`, 469 lines)

**Purpose.** The reader-writer spin lock: one cell holding the number of readers, or `-1` for the
writer; ghost state the authority over the multiset of the readers' fractions. Seven
specifications (two `tryAcquire…`, two `acquire…` loops, two `release…`, `newlock`) and the
instance of `RwLock`. Docstring accurate about what is there; silent on what is dropped.

**Used by.** `Examples/RwLockClient.lean:142` (`instRwLock`), `Tests/Interface/Codes.lean:498-499`.
Everything else only inside the file.

**Inventory.**

| line | kind | name | what it says | verdict | why |
|---|---|---|---|---|---|
| 32–53 | def | `newlock`, `tryAcquireReader`, `acquireReader`, `releaseReader`, `tryAcquireWriter`, `acquireWriter`, `releaseWriter` | the programs | keep | upstream's. The two `acquire…` are the same loop as `SpinLock.acquire` (X7) |
| 56, 59 | abbrev | `ReaderFracs`, `RwSpinLockR` | the multiset of fractions; `Auth` over it | keep | upstream's algebra, asked by `[Component (GenMap RwSpinLockR) S.Base]` |
| 62 | abbrev | `rwLockN` | the namespace | keep | — |
| 69 | abbrev | `own γ a` | `ownBaseNamed γ a` | keep (see X9) | the same abbreviation is `TicketLock.own` (`TicketLock.lean:62`) at another algebra |
| 73 | abbrev | `rwStateInv γ l Φ` | the code of the body: writer state, or readers' fractions with the `Φ q` that completes them | keep | reason for `abbrev` stated |
| 81 | def | `isRwLock γ lk Φ {P} [Means]` | `⌜∀ G, Fractional (P · G)⌝ ∗ ∃ l, ⌜lk = #l⌝ ∗ inv rwLockN (rwStateInv γ l Φ)` | restate | `RwLock.lean` finding 1 |
| 85, 89 | instance | `isRwLock_persistent`, `isRwLock_hasCode` | — | restate with L81 | — |
| 95, 99 | abbrev | `readerLocked γ q`, `writerLocked γ` | the tokens (a fragment `{q}`; three quarters of the authority at `∅`) | keep | `def` upstream; abbrev "so that the ownership frames it" (stated) |
| 101, 105 | instance | `readerLocked_hasRank`, `writerLocked_hasRank` | rank `0` | keep | — |
| 110 | theorem | `auth_valid_singleton` | validity of `●{dq} g • ◯ {v}` gives `v ∈ g` | keep, private | public as upstream; used only here; a fact about the algebra, not about locks |
| 114 | theorem | `own_auth_singleton_2` | the same for ownership | keep, private, rename | Rocq-style `_2`; used only here |
| 118 | private theorem | `own_auth_auth_false` | two authorities whose fractions exceed `1` are contradictory | keep | — |
| 125, 129 | theorem | `writerLocked_exclusive`, `writerLocked_not_readerLocked` | the two laws of the interface | keep | upstream's |
| 135–136 | variable | `Φ`, `P`, `Means` instances, `R` | — | — | — |
| 140 | private theorem | `rwStateInv_readLocked` | the parts of the "read-locked" state entail *whatever the code of the invariant means* | document | finding 2 |
| 151 | private theorem | `rwStateInv_unlocked` | the same for the unlocked state | keep | — |
| 161 | theorem | `newlock_spec` | the field of `RwLock` | keep | — |
| 178 | theorem | `tryAcquireReader_spec` | `{{ isRwLock γ lk Φ }} tryAcquireReader lk @ G ; ⊤ {{ (b : Bool), RET #b; if b then ∃ q, readerLocked γ q ∗ P q G else True }}` | keep | upstream's shape; the `if` costs `simp only [↓reduceIte]` (finding 3) |
| 229 | theorem | `acquireReader_spec` | the field | keep | loop text shared with L320 and `SpinLock.lean:125` |
| 247 | theorem | `releaseReader_spec` | the field | keep | — |
| 286 | theorem | `tryAcquireWriter_spec` | as L178 for the writer | keep | — |
| 320 | theorem | `acquireWriter_spec` | the field | keep | — |
| 336 | theorem | `releaseWriter_spec` | the field | keep | — |
| 359 | `@[instance_reducible] def` | `instRwLock` | the instance | keep | — |

**Compared with upstream.** The seven specifications have upstream's statements with `P q G` for
`Φ q` (same `Bool`-indexed postconditions of the `try…`, same existential fraction, mask `⊤`).
Gone without a word in the docstring: `isRwLock_iff` and the private `rwStateInv_mono` that proves
it; `RwSpinLockF`, `RwSpinLockG`; the two `…Timeless` instances (→ `…_hasRank`). Changed, said at
the definition: `▷ internalFractional Φ` in the handle becomes the pure `⌜∀ G, Fractional (P · G)⌝`.
Renamed: `own_auth_auth_False` → `own_auth_auth_false`, `instIsRwLockPersistent` →
`isRwLock_persistent`. The proofs are upstream's minus the laters: 385 lines for 469.

**Findings.**

1. **major** (X4) — `RwSpinLock.lean:81-83`: see `RwLock.lean` finding 1.
2. **minor** — `RwSpinLock.lean:138-149`: the idiom needed to state a lemma about the body of an
   invariant.
   ```lean
   private theorem rwStateInv_readLocked [hR : (rwStateInv γ l Φ).Means R] {z : Int} {q : Qp}
       {g : ReaderFracs} (hz : 0 ≤ z) (hsize : size g = z.toNat) (hfold : fold Qp.add q g = 1) :
       l ↦ hl_val(#z) ∗ own γ (● .ofSet g) ∗ P q G ⊢ R G := by
     rw [← hR.pred_eq]
     clear hR
     rw [Code.Means.pred_eq]
   ```
   Upstream's lemma concludes `⊢ rwStateInv γ l Φ`. Here the conclusion is "any `R` that the code
   means, at `G`", so that it unifies with whatever `iinv`/`Sig.inv_alloc` computed, and the proof
   starts by three lines that turn `R` back into the computed meaning. It works, and the docstring
   says why ("at what the code of the invariant means, as the laws of an invariant are stated").
   But it is the only place in the package's libraries where a user sees `Code.Means.pred_eq`
   (searched `pred_eq` in `NoStepIndex/`: otherwise only `Model/Formula/Meaning.lean`,
   `ProofMode/Codes.lean` and `HeapLang/Sig/`), every library with a helper lemma about its
   invariant will need it, and the guide (§5, §8) does not show it. Either a tactic or lemma of
   the interface for the three lines, or a paragraph in the guide's §8 with this lemma as the
   example.
3. **minor** — `simp only [↓reduceIte]` and `simp only [Bool.false_eq_true, ↓reduceIte]` seven
   times (`RwSpinLock.lean:215, 222, 226, 242, 311, 317, 333`) and three in `SpinLock.lean`
   (`116, 122, 136`). All come from the postcondition `if b then … else True` at a boolean of the
   `tryAcquire…` specifications, kept from upstream (which has seventeen such lines). A statement
   by cases removes them: `RET hl_val(#b); ⌜b = false⌝ ∨ ⌜b = true⌝ ∗ …`, or `match b with …`,
   whose branches reduce by `rfl` after `cases b`. Since the `try…` statements are used only by
   the `acquire…` loops of the same files, changing their shape costs nothing outside.
4. **minor** (X7) — the acquire loop three times: `RwSpinLock.lean:229-245`,
   `RwSpinLock.lean:320-334`, `SpinLock.lean:125-137`. Program and proof are the same up to the
   name of the `try…`:
   ```lean
   wp_start
   iintro %Ψ #Hlock HΨ
   wp_cofix as IH
   wp_rec
   wp_apply tryAcquireReader_spec $$ Hlock with %b Hb
   cases b
   · wp_if_false
     iapply IH $$ HΨ
   · wp_if_true
     simp only [↓reduceIte]
     …
   ```
   (`SpinLock` writes `wp_pure` where this file writes `wp_if_false`/`wp_if_true`: two spellings
   of one step.) One program `retry try` with one specification ("if `try l` returns `#b` with
   `if b then Q else True` from a persistent `I`, then `retry try l` returns with `Q`") would
   serve the three; upstream does not have it either.
5. **nit** — `RwSpinLock.lean:110`, `114`: two public lemmas about the algebra in the namespace of
   the lock; `own_auth_singleton_2` keeps a Rocq suffix.

**To verify with Lean.** (o) above. (p) `tryAcquireReader_spec`/`tryAcquireWriter_spec` (and
`SpinLock.tryAcquire_spec`) with a disjunctive postcondition: do the ten `simp only` lines go?

**Good.** The hard part of this lock, the multiset arithmetic (L204–211, L271–280), is carried
over unchanged, and the separation-logic part shrinks; `iinv … with ⟨%z, Hl, Hz⟩` followed by
`icases Hz with (⟨%hneg, -⟩ | ⟨-, %q, %g, Hauth, %hsize, %hfold, HΦ⟩)` reads better than
upstream's unfolding of a `▷` body.

---

## 15. `Spawn.lean` (118 lines; upstream `Spawn.lean`, 163 lines)

**Purpose.** `spawn f` runs `f #()` in a new thread and returns a cell; `join` waits for the
result. The result is kept in an invariant until it is joined, so its postcondition is a family of
codes `Ψ`. The handle `joinHandle N l Ψ` (a token and the invariant) has a code. Docstring
accurate.

**Used by.** `Par.lean` (both specifications), `Examples/SentHandles.lean:133, 147`,
`Tests/Interface/Codes.lean:507`.

**Inventory.**

| line | kind | name | what it says | verdict | why |
|---|---|---|---|---|---|
| 30, 34 | def | `spawn`, `join` | the programs | keep | upstream's |
| 43 | abbrev | `spawnInv γ l Ψ` | the code `∃ lv, l ↦ lv ∗ (⌜lv = none⌝ ∨ ∃ w, ⌜lv = some w⌝ ∗ (Ψ w ∨ token γ))` | keep | upstream's body; reason for `abbrev` stated |
| 48 | def | `joinHandle N l Ψ` | `∃ γ, token γ ∗ inv N (spawnInv γ l Ψ)` | keep | upstream's |
| 51 | instance | `joinHandle_hasCode` | a code stores the handle | keep | new; used by `SentHandles` |
| 61 | theorem | `spawn_spec` | `{{ WP f #() @ G ; ⊤ {{ v, P v G }} }} spawn f @ G ; ⊤ {{ (l : Loc), RET #l; joinHandle N l Ψ }}` | generalize | finding 1 |
| 90 | theorem | `join_spec` | `{{ joinHandle N l Ψ }} join #l @ G ; ⊤ {{ v, RET v; P v G }}` | keep | upstream's as a triple |

**Compared with upstream.** Upstream states both as `⊢ □ ∀ Φ, … -∗ WP … {{ Φ }}` with a
`-- TODO: redo with texan triples`; the port states them as triples, which is that TODO done.
`Ψ : Val → S.Code` with meaning `P`, for `Ψ : Val → IProp GF`. Gone: `SpawnG` (→
`[Component (GenMap TokenR) S.Base]`), `spawnInv_ne`, `joinHandle_ne` (non-expansiveness has no
counterpart for codes; not said). Mask `⊤`, explicit `N`, as upstream. Proofs: 24 and 19 lines for
upstream's 36 and 26.

**Findings.**

1. **major** (X1) — `Spawn.lean:63`: the precondition `WP hl(&f #()) @ G ; ⊤ {{ v, P v G }}` is at
   no hypothesis of coinduction, although the forked thread is allowed the guarded hypotheses
   (`wp_fork` applies `gwp_fork_guarded`, `HeapLang/TacticLemmas.lean:319-322`). A triple cannot
   say otherwise: its precondition is written outside the binder of `r g`. So the spawned function
   cannot be the function being verified by `wp_cofix`. See `Par.lean` finding 1 and the check (l)
   there. Stating `spawn_spec` as a rule (`WP[g, g]` premise, `WP[r, g]` conclusion) loses the
   triple form; the better fix may be in the notation (a way for a triple's precondition to say
   "a weakest precondition at the hypotheses of this triple"), which is outside this directory.
2. **nit** — the docstring does not say that `spawnInv_ne` and `joinHandle_ne` have no
   counterpart.

**To verify with Lean.** (l) in the section of `Par.lean`.

**Good.** The clearest small proof of the directory: `iinv Hinv with ⟨%lv, Hl, Hcond⟩` /
`wp_load` / `iintro !> {$Hl}` / `icases Hcond with (%Heq | ⟨%w, %Heq, (HΨ | Hγ')⟩) <;> subst Heq`
(L99–102) is upstream's argument with the laters and the `unfold`s gone. `joinHandle_hasCode` and
`Examples/SentHandles.lean` show something Iris needs `▷` for (a join handle sent through a
channel and joined by the receiver).

---

## 16. `SpinLock.lean` (177 lines; upstream `SpinLock.lean`, 222 lines)

**Purpose.** The spin lock: a boolean cell, `tryAcquire` by compare-and-exchange, `acquire` in a
loop, `release`; the handle is the invariant of the cell; the token is `Lib/Token.lean`'s. It is
the file the usage guide walks through (§1, §8). Docstring accurate about what is there.

**Used by.** `instLock`: `Examples/LockClient.lean:155`, `Examples/TaskQueue/Closed.lean:29`,
`Examples/TwoLocks.lean:121`, `Examples/NestedLocks.lean:147`, `Examples/LockedCallback.lean:157`.
`tryAcquire_spec`: `Tests/Interface/Printing.lean:1114`. Tests of codes and printing use
`isLock`, `lockInv`, `locked`, `spinLockN`.

**Inventory.**

| line | kind | name | what it says | verdict | why |
|---|---|---|---|---|---|
| 27, 30, 33, 36 | def | `newlock`, `tryAcquire`, `acquire`, `release` | the programs | keep | upstream's |
| 39 | abbrev | `spinLockN` | the namespace | keep | upstream `spinlockN` (said) |
| 46 | abbrev | `locked γ` | `token γ` | keep; align with `TicketLock.locked` | reason stated ("so that the token frames it"); `TicketLock.locked` is a `def` (finding 3) |
| 48 | instance | `locked_hasRank` | rank `0` | keep | — |
| 53 | abbrev | `lockInv γ l R` | the code `l ↦ #true ∨ l ↦ #false ∗ locked γ ∗ R` | keep | a disjunction where upstream has `∃ b`; the reason is stated ("so that `iinv` names each state") and it pays in every proof |
| 57 | def | `isLock γ lk R` | `∃ l, ⌜lk = #l⌝ ∧ inv spinLockN (lockInv γ l R)` | keep | upstream's (`∧` as there; `TicketLock.isLock` has `∗`) |
| 60, 64 | instance | `isLock_persistent`, `isLock_hasCode` | — | keep | — |
| 69 | theorem | `locked_exclusive` | `locked γ ∗ locked γ ⊢ False` | keep | upstream's `instLockedExclusive` (said) |
| 80 | theorem | `newlock_spec` | the delayed initialization, `R` fixed before the call | restate | `Lock.lean` finding 1 |
| 101 | theorem | `tryAcquire_spec` | `{{ isLock γ lk R }} tryAcquire lk @ G ; ⊤ {{ (b : Bool), RET #b; if b then locked γ ∗ P G else True }}` | keep | upstream's `try_acquire_spec` (said) |
| 125 | theorem | `acquire_spec` | the field | keep | one of the README's main theorems |
| 139 | theorem | `release_spec` | the field | keep | — |
| 159 | `@[instance_reducible] def` | `instLock` | the instance of `Lock S` | keep | upstream's is `@[implicit_reducible]`; a different attribute name, presumably deliberate |

**Compared with upstream.** `tryAcquire_spec`, `acquire_spec`, `release_spec` are upstream's with
`P G` for `R`, mask `⊤`. `newlock_spec` is weaker (`R` quantified outside). Gone: `SpinLockG`;
`instLockedTimeless` (→ `locked_hasRank`); `is_lock_iff` (upstream L74, 25 lines) — the guide's
table says so, this file does not.

**Findings.**

1. **major** (X2) — `SpinLock.lean:80-82`: see `Lock.lean` finding 1. The proof text already
   introduces the mask and the resource after the program has run (L90: `iintro %E HR`).
2. **minor** — `SpinLock.lean:116, 122, 136`: `simp only [… ↓reduceIte]`; see `RwSpinLock.lean`
   finding 3. `SpinLock.lean:125-137`: the acquire loop; see `RwSpinLock.lean` finding 4.
3. **minor** — the two instances of `Lock` make opposite choices for the same definition:
   `abbrev locked` here (L46), `def locked` in `TicketLock.lean:87` with `unfold … locked` at the
   head of the proofs (`TicketLock.lean:150, 215`). Neither file mentions the other's choice. A
   reader takes the showcase as the pattern to copy: there should be one, with its reason. (The
   `abbrev` leaks the representation — `SpinLock.locked γ` *is* `token γ` for the elaborator —
   which is harmless for clients of the interface, who see `L.locked`.)
4. **nit** — `release_spec` (L147–153) closes both cases of the invariant with the same text by
   `all_goals`, silently discarding the contradictory case's resources (`⟨Hl, -⟩`): fine in an
   affine logic, and shorter than deriving the contradiction; upstream does the same.

**To verify with Lean.** (j) and (p) above.

**Good.** This is the file to show an Iris user: the four proofs are 16, 19, 11 and 13 lines,
`iinv Hinv with (Hl | ⟨Hl, Hγ, HR⟩)` gives the two states by name with the meaning of `R`
already in hand (`HR : P G`), and nothing in the proof text mentions codes, ranks or knowledge.

---

## 17. `TaskQueue.lean` (134 lines; no upstream counterpart)

**Purpose.** The interface of a queue of *tasks*, stored programs: a task is a pair `(f, a)` with
the known claim that `f a` runs (`task f a`, a call claim with postcondition `True`); `put` takes
the claim at the knowledge `G` of the weakest precondition and `take` gives it back at `G`. On top
of the interface: `run` (take one task and run it), `worker` (run for ever), `start` (make a queue
and fork a worker), with their specifications. Docstring accurate and well written.

**Used by.** Instances: `LockedQueue.instTaskQueue`, `Mailbox.instTaskQueue`. Client:
`Examples/TaskQueue/Clients.lean` (written against `[Q : TaskQueue S]`), closed at both instances
in `Examples/TaskQueue/Closed.lean:31, 42`. `worker_spec` only by `start_spec`.

**Inventory.**

| line | kind | name | what it says | verdict | why |
|---|---|---|---|---|---|
| 34 | abbrev | `TaskQueue.task f a : S.Claim` | the call claim of `f a` at mask `⊤`, postcondition `True` | keep | — |
| 39 | abbrev | `TaskQueue.taskCode t : S.Code` | `∃ f a, ⌜t = (f, a)⌝ ∗ known(task f a)` | keep | the element code that both instances store |
| 48 | class | `TaskQueue (S : Sig)` | programs `newQueue`, `put`, `take`; handle `isQueue q` (persistent, has a code); three specifications | generalize | finding 1 |
| 62 | field | `newQueue_spec` | `{{ True }} newQueue #() {{ q, RET q; isQueue q }}` | keep | — |
| 64 | field | `put_spec` | `{{ isQueue q ∗ known[G](task f a) }} put q (f, a) @ G ; ⊤ {{ RET #(); True }}` | keep | — |
| 68 | field | `take_spec` | `take q` returns `injl #()` or `injr (f, a)` with `known[G](task f a)` | keep | — |
| 73–74 | attribute | instances | — | keep | — |
| 81, 87, 91 | def | `run Q`, `worker Q`, `start Q` | the derived programs | keep | explicit instance argument (see `Lock.lean` nit 4) |
| 96 | theorem | `run_spec` | `{{ isQueue q }} run q {{ v, RET v; True }}` | keep | used by the examples |
| 108 | theorem | `worker_spec` | `{{ isQueue q }} worker q {{ v, RET v; False }}` | keep | — |
| 117 | theorem | `start_spec` | `{{ True }} start #() {{ q, RET q; isQueue q }}` | keep | — |

**Findings.**

1. **major** (X3) — the class is the task instance of a more general interface that both of its
   implementations already satisfy. `LockedQueue.push_spec`/`pop_spec` and
   `Mailbox.send_spec`/`take_spec` are one statement: a container whose elements satisfy a family
   of codes `Φ`, `{{ isQ Φ q ∗ P t G }} put q t @ G ; ⊤ {{ RET #(); True }}` and
   `{{ isQ Φ q }} take q @ G ; ⊤ {{ v, RET v; ⌜v = injl #()⌝ ∨ ∃ t, ⌜v = injr t⌝ ∗ P t G }}`.
   `TaskQueue` asks for it only at `Φ := taskCode`, so each instance proves the specialization
   itself (28 duplicated lines each, `LockedQueue.lean` finding 1). With the general class,
   `put_spec` and `take_spec` at tasks are two lemmas of this file, proved once, and `run`,
   `worker`, `start` are unchanged.
2. **minor** — what the shared specification promises. Both instances satisfy it, one keeping
   every task and one keeping at most one (`Mailbox.send` overwrites); so would a `put` that does
   nothing. That is the nature of a partial-correctness specification and the docstring of
   `Mailbox.lean` is honest about it, but the docstring here says "`put q (f, a)` puts the task
   … into the queue `q`, and `take q` takes one out, if there is one", which a reader will take
   as a promise that a task put is a task taken. One sentence: the specification is about safety
   of what is taken; it does not say that tasks are kept.
3. **nit** — `worker_spec` (L108–115) and `start_spec` (L117–127) are stated at every knowledge
   and mask `⊤` with no `@ G`; `run_spec` too. Consistent with the rule "name `G` only when the
   statement mentions a meaning or a claim at `G`".

**Good.** The interface says something Iris says with `▷`: a queue of closures each carrying its
own weakest precondition, where a task may enqueue itself. `run_spec` is ten lines, the
stored program run by `wp_smart_apply Sig.known_wp $$ Ht`. The client file is written once and closed at two
implementations, one of them at `heapSig` with no ghost state.

---

## 18. `TicketLock.lean` (261 lines; upstream `TicketLock.lean`, 338 lines)

**Purpose.** The ticket lock: two counters (ticket served, next ticket); `acquire` takes a ticket
by compare-and-exchange and waits for it in `waitLoop`; `release` serves the next. Ghost state:
an exclusive "owner" and the disjoint set of tickets handed out, under `Auth`. Instance of `Lock`.
Docstring accurate about what is there.

**Used by.** `instLock`: `Examples/TwoLocks.lean:31, 121`, `Examples/NestedLocks.lean:147`,
`Examples/LockedCallback.lean:157`; `Tests/Interface/Codes.lean:496-497`. `waitLoop_spec`, `issued`:
only inside the file.

**Inventory.**

| line | kind | name | what it says | verdict | why |
|---|---|---|---|---|---|
| 32, 36, 39, 45 | def | `waitLoop`, `newlock`, `acquire`, `release` | the programs | keep | upstream's |
| 48, 52 | abbrev | `Tickets`, `TicketR` | finite sets of numbers; the algebra | keep | upstream's |
| 55 | abbrev | `ticketLockN` | the namespace | keep | — |
| 62 | abbrev | `own γ a` | `ownBaseNamed γ a` | keep (X9) | duplicate of `RwSpinLock.own` in shape |
| 65, 68, 71 | abbrev | `auth n`, `owner`, `ticket x` | the three elements | keep | upstream's |
| 75 | abbrev | `lockInv γ lo ln R` | the code of the body | keep | — |
| 80 | def | `isLock γ lk R` | `∃ lo ln, ⌜lk = (#lo, #ln)⌝ ∗ inv ticketLockN (lockInv γ lo ln R)` | keep | — |
| 84 | def | `issued γ x` | the ticket `x` | keep | used only by `waitLoop_spec` and `acquire_spec` |
| 87 | def | `locked γ` | `own γ owner` | keep; align with `SpinLock.locked` | `SpinLock.lean` finding 3 |
| 89, 93, 97 | instance | `isLock_persistent`, `isLock_hasCode`, `locked_hasRank` | — | keep | — |
| 102, 105 | private theorem | `own_owner_exclusive`, `own_ticket_exclusive` | two owners, or two copies of a ticket, are contradictory | keep | upstream's, by the general `ownNamed_valid_op` instead of a local `own_op_valid` |
| 110 | theorem | `locked_exclusive` | the law of the interface | keep | — |
| 121 | theorem | `newlock_spec` | delayed initialization, `R` fixed before the call | restate | `Lock.lean` finding 1 |
| 145 | theorem | `waitLoop_spec` | `{{ isLock γ lk R ∗ issued γ x }} waitLoop #x lk @ G ; ⊤ {{ RET #(); locked γ ∗ P G }}` | keep | upstream's |
| 173 | theorem | `acquire_spec` | the field | keep | — |
| 211 | theorem | `release_spec` | the field | keep | — |
| 243 | `@[instance_reducible] def` | `instLock` | the instance | keep | — |

**Compared with upstream.** `waitLoop_spec`, `acquire_spec`, `release_spec` are upstream's with
`P G` for `R`. `newlock_spec` is weaker (X2). Gone without a word: `TicketLockF`, `TicketLockG`,
the `RFunctorAffine` instance; `instOwnerTimeless`, `instLockedTimeless` (→ `locked_hasRank`);
`own_op_valid` (replaced by the general layer's lemma: good); `lockInv_mono` and `isLock_iff`
(upstream L137, L147).

**Findings.**

1. **major** (X2) — `TicketLock.lean:121-123`: see `Lock.lean` finding 1 (L134: `iintro %E HR`).
2. **minor** (X7) — `TicketLock.lean:182-185` and `TicketLock.lean:220-223` are the same four
   lines (open, load, close unchanged, `imodintro`), and `TicketLock.lean:206-209` a third
   closing of the unchanged body; the framing style would make each of them one line shorter and
   the file uniform with `SpinLock.lean`.
3. **minor** — `def locked`, `def issued` and an `unfold` of them at the head of the three proofs
   (L150, L176, L215), against `abbrev locked` in `SpinLock.lean`: see `SpinLock.lean` finding 3.
4. **nit** — the docstring's "Main statements" lists `waitLoop_spec`, an internal step that only
   `acquire_spec` uses.

**Good.** The ghost-state arithmetic is upstream's, the invariant work is shorter, and the local
validity lemma of upstream is replaced by `ownNamed_valid_op` of the general layer. Together with
`SpinLock` it makes `Lock` a real interface: `Examples/TwoLocks.lean` runs both locks in one
program.

---

## 19. `Unwrap.lean` (34 lines; upstream `Unwrap.lean`, 52 lines)

**Purpose.** `unwrap o` returns the content of `some(v)` and fails an assertion at `none()`; one
specification, for `some`. Docstring accurate; no "## Main statements" header.

**Used by.** Nothing (searched `unwrap_spec|Unwrap\.unwrap`).

**Inventory.**

| line | kind | name | what it says | verdict | why |
|---|---|---|---|---|---|
| 20 | def | `unwrap` | the program | keep | upstream's |
| 24 | theorem | `unwrap_spec` | `{{ True }} unwrap (some v) {{ RET v; True }}` | keep | upstream's `▷ Φ v ⊢ WP … {{ Φ }}` as a triple; mask `⊤` as upstream |

**Findings.**

1. **nit** — `Unwrap.lean:3`: the only import is `NoStepIndex.HeapLang.Lib.Assert`, and nothing of
   it is used: `assert(…)` and `Exp.assert` are upstream's (`Assert.lean:30` unfolds
   `Exp.assert` without defining it), and the proof (`wp_lam; wp_pures`) never reaches the
   assertion. The import mirrors upstream's and brings in `Sig.Triple` and `Tactics` by
   transitivity. Import those two directly.

**Good.** Five lines of proof (upstream's four and `wp_start`).


---

# Cross-file findings

The ids are the ones the sections above refer to. Severity in bold. "To verify" means that the
finding rests on a statement I believe provable (or unprovable) and could not check: Lean was not
run.

## X1. **major (to verify)** — rules that take a computation of the user take it at no hypothesis of coinduction

**Where.** `Spawn.lean:61-64` (`spawn_spec`), `Par.lean:51-56` (`par_spec`), `Par.lean:70-75`
(`wp_par`), `Array.lean:148`, `Array.lean:191`, `Array.lean:237-238` (`arrayInit…`),
`Assert.lean:26-28` (`wp_assert`). It is also the operative reason for the claims of
`LandinsKnot.lean` (its finding 2).

**The mechanism**, in three quotations.
- `HeapLang/Sig/Basic.lean:319-321`: "The weakest precondition at the knowledge `G`, at no
  hypothesis of coinduction. `abbrev wpAt … := S.gwpAt G noHyp noHyp E e Φ`". This is what
  `WP e @ G ; E {{ Φ }}` means in a precondition or a premise.
- `ProofMode/Cofix.lean:108-111`: the hypothesis that `wp_cofix as IH` gives is
  `□ W g' g'`, the goal at the guarded hypotheses.
- `HeapLang/Sig/Triple.lean:71`: `gwp_of_wp : S.wpAt G E e Φ ⊢ S.gwpAt G r g E e Φ` is the only
  bridge, and it goes from no hypothesis to any; nothing goes back.

So inside a loop the hypothesis `IH` cannot prove a premise of `wp_par`, `spawn_spec`,
`arrayInit_spec` or `wp_assert`. In Iris the Löb hypothesis is an ordinary persistent proposition
once a step has removed its `▷`, and it proves such premises. What is lost is recursion *through*
these rules: a recursive function whose recursive calls are under `‖`, in a spawned thread, or in
the function given to `arrayInit`. The guide's sentence "The hypothesis `IH` is the goal, usable
after a step of the program, as Löb's `▷` goal is" (`docs/no-step-index-usage.md:431-432`) is
true of sequential recursion (all of `Quicksort.lean`) and does not hold for these.

**Why it looks avoidable.** The package's own laws give the guarded hypotheses to exactly these
computations: the forked thread runs at `g g` (`HeapLang/TacticLemmas.lean:319-322`,
`gwp_fork_guarded`, which is what `wp_fork` applies, `HeapLang/Tactics.lean:781`), a goal after a
pure step is at `g g` (`tac_gwp_pure`), `Sig.wp_wand` is at any `r g`. So a loop that forks itself
with the primitive `fork` can use `IH` in the forked thread, and a loop that spawns itself with
`Spawn.spawn` cannot: the library is weaker than the primitive it wraps. No example or test has a
recursion through `spawn`, `‖` or a function argument (searched the uses of `wp_cofix` in
`Examples/` and `Tests/`: the loops there are sequential, `Tests/Interface/Iterate.lean:34`
included), so the gate does not see it. The proof of `par_spec` starts by discarding the hypotheses of its goal
(`iapply Sig.gwp_of_wp`, `Par.lean:59`), and `wp_assert` is stated at no hypothesis on both
sides although its proof is `Sig.wp_wand` and one pure step; if checks (e) and (l) hold, neither
needed to.

**Recommendation.** Restate the four rules with premises at `WP[g, g]` (for `wp_assert`,
`WP[r, g]` on both sides) and conclusions at `WP[r, g]`; keep the present statements as
corollaries by `Sig.gwp_of_wp` if the triple form of `spawn_spec` is wanted. Checks (c), (e), (k),
(l). If the restatement fails, the limit belongs in the guide's §7 and §12, with the claim-based
alternative shown on one example (a parallel recursive function); at present neither the
libraries nor the guide mention it.

## X2. **major** — `newlock_spec_delay_init` fixes the protected resource before the call

`Lock.lean:52-54`, `SpinLock.lean:80-82`, `TicketLock.lean:121-123`. Upstream's postcondition is
`∀ R E, R ={E}=∗ isLock N γ v R`; here `R` is an argument of the theorem. Weaker in the one
respect the lemma exists for, and not said. Both implementations already introduce the resource
after the program has run. Details and the proposed statement: `Lock.lean` finding 1; check (j).

## X3. **major (design)** — `TaskQueue` is the task instance of an interface that both implementations already prove

`TaskQueue.lean:48-71`. `LockedQueue.push_spec`/`pop_spec` (`LockedQueue.lean:94`, `112`) and
`Mailbox.send_spec`/`take_spec` (`Mailbox.lean:81`, `98`) are one specification of a container of
elements satisfying a family of codes `Φ`; the class asks for it at `Φ := taskCode` only, so
`LockedQueue.lean:153-180` and `Mailbox.lean:133-160` are the same 28 lines. A class for the
general container, with the task specialization proved once in `TaskQueue.lean`, removes four
theorems and lets `Examples/SentHandles.lean` be written against an interface. Check (q). Names:
`take_spec` is the specialized statement in one file and the general one in the other.

## X4. **major** — the handle of the reader-writer lock depends on a meaning and on an instance

`RwLock.lean:46-47`, `RwSpinLock.lean:81-83`; expected lint finding at `scripts/LintAll.lean:37`.
Every other handle is a function of its codes. Proposed: state the fractional condition at
`(Φ q).pred` inside the handle and keep `Means` in the specifications only. `RwLock.lean`
finding 1; checks (n), (o). Related cost of the `Means` design: a client that must *state*
something about a meaning writes the body of its code twice
(`Examples/RwLockClient.lean:31-35`; `Examples/LandinsKnot.lean:38-49`).

## X5. **major (to verify)** — the total Landin's knot needs neither claims, nor codes, nor `S.known`

`LandinsKnot.lean:126-133`. The functional is handed total triples at smaller measures, and the
proof stores total claims in the invariant only to run them back through the induction hypothesis
of `Sig.known_of_twp_triple`. A Lean induction on the measure with the invariant `l ↦ (λ x, F (!l) x)`
should prove the statement for arbitrary propositions at every knowledge; this is also the
guide's own recipe ("The total triple is proved by induction on a measure in Lean",
`docs/no-step-index-usage.md:424-425`). `LandinsKnot.lean` finding 1; check (h).

## X6. **minor** — what a port drops or renames is not said in the file

The README says each of the sixteen files is "a port of Iris-Lean's file of the same name"; the
recipe of the guide (§8) asks a module docstring for "Iris-Lean's counterpart, what differs, the
main statements". All nineteen docstrings name the counterpart or say there is none, and most
state one difference correctly. Not stated in the files (the guide's table or §12 covers some):

| dropped or changed | files | said where |
|---|---|---|
| `isLock_iff` / `is_lock_iff` / `isRwLock_iff`, and with them `isLock_contractive`, `is_lock_ne`, `isRwLock_contractive`, `lockInv_mono`, `rwStateInv_mono` | `Lock`, `SpinLock`, `TicketLock`, `RwLock`, `RwSpinLock` | guide §8 row of `Lock.lean` ("no `isLock_iff`") and §12 in general; a test file's docstring (`Tests/Interface/Lock.lean`) |
| the resource of `newlock_spec_delay_init` fixed beforehand (X2) | `Lock`, `SpinLock`, `TicketLock` | nowhere |
| premises at no hypothesis (X1) | `Spawn`, `Par`, `Array`, `Assert` | nowhere |
| `P`, `Q` of Landin's knot restricted to meanings of codes; total form at `S.known` only | `LandinsKnot` | the example's comment for the second |
| `Stuckness` | `Arith`, `Array`, `Diverge` | guide §8 rows |
| `Inhabited name`, `lockG`/`rwlockG`, the `…G` classes of ghost state (now `[Component (GenMap …) S.Base]`) | locks, `Counter`, `Spawn` | guide §9 for the second |
| `spawnInv_ne`, `joinHandle_ne` | `Spawn` | nowhere |
| renamings: `wp_array_*` → `*_spec`; `sortAndCheckAdequate` → `sortAndCheck_adequate`; namespace `LandinKnot` → `LandinsKnot`; `own_auth_auth_False` → `…_false`; `RwLock` a `structure` upstream, a `class` here | `Array`, `Quicksort`, `LandinsKnot`, `RwSpinLock`, `RwLock` | nowhere (`SpinLock`, `NondetBool` do say theirs) |

Recommendation: one line per file, "Not carried over: …", and for the lock family the sentence
that is now in a test: a client converts what the rules give and take
(`Tests/Interface/Lock.lean:23, 33`, which should move into `Lock.lean`).

## X7. **minor** — repeated proof text

| what | where | size | remedy |
|---|---|---|---|
| the task specialization of a container | `LockedQueue.lean:153-180` ≡ `Mailbox.lean:133-160` | 2 × 28 lines | X3 |
| the acquire loop (same program shape, same proof) | `SpinLock.lean:125-137`, `RwSpinLock.lean:229-245`, `RwSpinLock.lean:320-334` | 45 lines | one program `retry` with one specification; or at least one spelling (`wp_pure` in the first, `wp_if_false`/`wp_if_true` in the others) |
| tying the knot | `LandinsKnot.lean:63-77`, `101-115`, `149-163`; `hknown` at `52-62` ≈ `86-100` | 3 × 15 and 2 × 11 lines | export the unapplied statement (`LandinsKnot.lean` finding 3) |
| the mailbox's three proofs, again in an example | `Mailbox.lean:65-121` ≈ `Examples/RecursiveMailbox.lean:87-135` | 49 lines in the example | X12 |
| `simp only [↓reduceIte]`, `simp only [Bool.false_eq_true, ↓reduceIte]` | `SpinLock.lean:116, 122, 136`; `RwSpinLock.lean:215, 222, 226, 242, 311, 317, 333` | 10 lines | postconditions by cases, not `if b then … else True` (check (p)); upstream has 17 such lines |
| open an invariant, read, close it unchanged, in the long form | `Counter.lean:64-68`, `TicketLock.lean:182-185`, `220-223`, `RwSpinLock.lean:187-190` | 4–5 lines each | the framing form `iintro !> {$…}` that `LandinsKnot`, `NondetBool`, `Spawn`, `SpinLock` use |
| `abbrev own γ a := ownBaseNamed γ a` | `TicketLock.lean:62`, `RwSpinLock.lean:69` | 2 × 3 lines | none needed, or the general layer's name used directly |
| private general lemmas copied from upstream | `Array.lean:59`, `64`, `218` | 30 lines | move to `HeapLang/Array.lean` / `Prelude/` |

Two styles of closing an invariant coexist: the closing hypothesis (`imod Hclose`, 21 uses, in
`Counter`, `Mailbox`, `RwSpinLock`, `TicketLock`) and the framing introduction
(`iintro !> {$…}`, 8 uses, in `LandinsKnot`, `NondetBool`, `Spawn`, `SpinLock`). Both are needed
(the first when the body changes by an update); but the first is also used where the second
would do, and a showcase should show one habit.

Between the spin lock and the ticket lock, and between either and the reader-writer lock, there
is otherwise little shared text: the invariants and the ghost state differ, and each proof is the
upstream argument. The repetition is in the loops and in the residue above, not in the
lock-specific parts.

## X8. **minor** — notation and names against upstream

- `Par.lean:42`: `syntax:55 hl_exp:56 " ‖ " hl_exp:55 : hl_exp`, unscoped, identical to upstream's
  `Par.lean:33`, expanding to another `par`. It is the only notation declared in the directory
  (searched `^syntax|^notation|^macro|^infix|^scoped` in the nineteen files) and the only
  unscoped one that duplicates upstream; the package's other notations are `scoped`
  (`HeapLang/Sig/Notation.lean:118-149`). No clash inside the package, which never imports
  `Iris.HeapLang.Lib.*`; a clash for a user who imports both. Make it `scoped`. Check (r).
- Namespaces mirror upstream's one level down: `NoStepIndex.HeapLang.SpinLock.acquire_spec` beside
  `Iris.HeapLang.SpinLock.acquire_spec`, with the same short names for programs, handles and most
  specifications. Deliberate, and what a port should do. Inside `namespace NoStepIndex` the
  relative name wins, so `HeapLang.Lock` is the package's; a user file that opens both `Iris` and
  `NoStepIndex` and imports upstream's libraries must qualify.
- Kept Rocq-style or upstream-inconsistent names: `arrayInit_spec_fmap` (`Array.lean:236`; the
  statement says `map`), `own_auth_singleton_2` (`RwSpinLock.lean:114`), and triples named `wp_…`
  among `…_spec`: `wp_makeList`, `wp_checkSorted` (`Quicksort.lean:226, 241`), `wp_landinsKnot`
  (`LandinsKnot.lean:79`). The rules that are not triples are consistently `wp_…` (`wp_assert`,
  `wp_diverge`, `wp_par`), which is a good convention and could be stated in `docs/naming.md`.
- Binder names for codes and meanings vary: `R`/`P` (locks), `Φ`/`P` (containers, rw lock),
  `Ψ`/`P` (spawn), `Ψ₁`/`P₁` with `Ψ₂` a proposition (par), `p q`/`P Q` (Landin's knot).

## X9. **minor** — what the libraries needed that the interface or the general layer does not give

- A word for the type of coinduction hypotheses: `Par.lean:52, 71` write
  `Conf S.Base S.GF Exp Val → S.iProp` (a `ProgramLogic/` name and two fields of the signature).
  Any rule in the guide's sense needs it; if X1 is acted on, four more statements will.
- The derived rules of a lock under a change of resource (`acquire_spec_wand`,
  `release_spec_wand`): in `Tests/Interface/Lock.lean:23, 33`, not in `Lock.lean`.
- A lemma or tactic for "prove what the code of this invariant means" when the statement is a
  helper lemma: `RwSpinLock.lean:140-145` does it by hand with `Code.Means.pred_eq` and
  `clear`. Not in `ProofMode/Codes.lean`, not in the guide.
- Facts about `Loc` and about `[∗list]`: `Array.lean:59`, `64`, `218` (private copies of
  upstream's private lemmas).
- Ghost state: the interface has no word for ownership, so the libraries with their own algebra
  import `Model/Ghost/Named` directly (`TicketLock.lean:4`, `RwSpinLock.lean:4`) and write
  `[Component (GenMap …) S.Base]`, `ownBaseNamed`, `ownNamed_valid_op`, `ownNamed_update`,
  `GName`. The guide (§9) presents these as the user's vocabulary, so this is by design; it does
  mean that "written against `HeapLang/Sig/`" is true of the statements' logic and not of their
  ghost state. `Counter`, `Spawn`, `SpinLock` go through `Lib/MonoNat.lean` and `Lib/Token.lean`,
  which is the better pattern.
- A generic retry loop (X7).

## X10. Use (question (a))

Searched for each library its imports and its names outside its own file, in `NoStepIndex/` and
`scripts/`; the lead's table (`docs/publication-review-2/declarations/heaplang.md`) agrees.

| library | used by another library | used by an example | tests only | nothing |
|---|---|---|---|---|
| `Arith` | | | | nothing (only `Core.lean` imports it) |
| `Array` | | `ArrayClient` | | |
| `Assert` | imported by `Unwrap`, which uses nothing of it | | | nothing |
| `Counter` | | `CounterClient`, `ParClient` | (+ `Tests/Interface/Codes`) | |
| `Diverge` | | | | nothing |
| `LandinsKnot` | | `LandinsKnot`, `StoredTask` | (+ `Codes`, `Printing`) | |
| `Lock` | `SpinLock`, `TicketLock`, `LockedQueue` | `LockClient`, `SentHandles`, `TwoLocks`, `NestedLocks`, `LockedCallback`, `TaskQueue/Closed` | (+ `Tests/Interface/Lock`, `Codes`) | |
| `LockedQueue` | | `SentHandles`, `TaskQueue/Closed` | (+ `Codes`) | |
| `Mailbox` | | `SentHandles`, `TaskQueue/Closed`; `RecursiveMailbox` (the programs only) | (+ `Codes`, `Printing`) | |
| `NondetBool` | | | | nothing (upstream's users, the two coin libraries, are not ported) |
| `Par` | | `ParClient`, `ArrayClient`, `RwLockClient` | (+ `Printing`) | |
| `Quicksort` | | closed in the file itself (`sortAndCheck_adequate`, in `scripts/Axioms.lean:112`) | | no other user |
| `RwLock` | `RwSpinLock` | `RwLockClient` | | |
| `RwSpinLock` | | `RwLockClient` | (+ `Codes`) | |
| `Spawn` | `Par` | `SentHandles` | (+ `Codes`) | |
| `SpinLock` | | `LockClient`, `TwoLocks`, `NestedLocks`, `LockedCallback`, `TaskQueue/Closed` | (+ `Codes`, `Printing`) | |
| `TaskQueue` | `LockedQueue`, `Mailbox` | `TaskQueue/Clients`, `TaskQueue/Closed` | | |
| `TicketLock` | | `TwoLocks`, `NestedLocks`, `LockedCallback`; `SentHandles` and `LockClient`'s clients through `ticketSig` (`Examples/TwoLocks.lean:29-38`) | (+ `Codes`) | |
| `Unwrap` | | | | nothing |

No library is used by tests only. Five are used by nothing at all, not even a test: `Arith`,
`Assert`, `Diverge`, `NondetBool`, `Unwrap` (242 lines). They are upstream's small libraries and
belong in a port; each should be applied once in `Tests/` so that the gate exercises its
statement as a client would.

Statements that nothing uses: every statement of the five unused libraries (`minimum_spec`,
`maximum_spec` and their `_nat` forms, `wp_assert`, `twp_assert`, `wp_diverge`, `nondetBool_spec`,
`unwrap_spec`); and, inside libraries that are used, `arrayInit_spec_fmap` (`Array.lean:236`),
`read_contrib_spec` (`Counter.lean:226`), `wp_landinsKnot` (`LandinsKnot.lean:79`; one `#check`
in `Tests/Interface/Printing.lean`). Used only inside their file: `arrayCopyTo_spec`, `arrayInitLoop_spec`,
`waitLoop_spec`, `issued`, `tryAcquireReader_spec`, `tryAcquireWriter_spec`,
`auth_valid_singleton`, `own_auth_singleton_2`, `par_spec`, `worker_spec`; the field
`newlock_spec_delay_init` only through `Lock.newlock_spec`.

## X11. **minor** — documentation around the directory

- The guide's table of libraries (`docs/no-step-index-usage.md` §8) has a "Lines" column that is
  out of date on every row I checked (for instance `Diverge.lean | 48`, the file has 34; the
  three new libraries "152", "223", "193" for 134, 200, 179). The upstream column is right.
- The guide's §4 says the counters ask rank `0` "of the user's tracker"; the generic
  specifications are private (`Counter.lean:56, 88`).
- The guide's §8 presents `abbrev … : S.Code := code(…)` as the way to write the body of an
  invariant; `NondetBool.lean:36` writes it inline and works. Say that the `abbrev` is for
  reuse, not a requirement.
- `Diverge.lean`, `NondetBool.lean`, `Unwrap.lean` have no "## Main statements" header (the
  other sixteen do).
- `noncomputable section` in six files that define only values and theorems (`Arith`, `Array`,
  `Assert`, `Diverge`, `NondetBool`, `Unwrap`); `Lock.lean` and `RwLock.lean` show that a plain
  `public section` is used when it suffices. Check (a).
- `open Iris.ProgramLogic Iris.ProgramLogic.Language` in `Array.lean:21`, `LandinsKnot.lean:24`,
  `Quicksort.lean:23` and `open Iris.ProgramLogic` in `Par.lean:22`, `Spawn.lean:23`: likely
  unused except for `Conf` in `Par` and `Adequate` in `Quicksort`. Check (s).

## X12. **minor (to verify)** — the mailbox's specifications are tied to the syntax of its invariant's code

`Mailbox.lean:65-121` proves `newMailbox_spec`, `send_spec`, `take_spec` for the handle
`isMailbox Φ q := ∃ l, ⌜q = #l⌝ ∗ inv mailboxN (mailboxInv Φ l)`, that is for one particular code.
`Examples/RecursiveMailbox.lean` needs mailboxes whose messages are mailboxes; its invariant is at
another code (a node of the user's, `mailboxCode l`) *with the same meaning*, so the library's
theorems do not apply and the example proves the three specifications again
(`Examples/RecursiveMailbox.lean:87-135`, the same tactic text for the same programs, imported by
`open HeapLang.Mailbox (newMailbox send take)`). The proofs use only what the code means. A
library statement at any code with that meaning would serve both:
```lean
theorem send_spec_of_means {c : S.Code} {P : Val → S.Know → S.iProp} {l : Loc}
    [c.Means fun G => iprop(l ↦ hl_val(injl(#())) ∨ ∃ m : Val, l ↦ hl_val(injr(&m)) ∗ P m G)]
    (N : Namespace) (m : Val) :
    {{ inv N c ∗ P m G }} hl(&send #l &m) @ G ; ⊤ {{ RET hl_val(#()); True }}
```
This is the same lesson as `RwSpinLock.lean:140`: where the design is "a code and what it means",
the reusable statement is the one about the meaning. It is a design remark more than a defect of
this file; worth one paragraph in the review because the example is one of the package's main
exhibits and currently reads as "the library could not be used". Check (t).

---

# Answers to the lead's questions

**(a) Which libraries are used, and by what.** X10. In one line: thirteen libraries are used by an
example or another library; `Quicksort` is closed in its own file; `Arith`, `Assert`, `Diverge`,
`NondetBool`, `Unwrap` are used by nothing, not even a test.

**(b) The class-based interfaces.**

- `Lock S` (`Lock.lean:29`). Two instances, `SpinLock.instLock` (`SpinLock.lean:159`) and
  `TicketLock.instLock` (`TicketLock.lean:243`). They do share one specification: the three
  specification fields are filled by theorems whose statements are identical up to the names of
  the handle and the token, and clients are written once and closed at either, or at both in one
  program (`Examples/TwoLocks.lean:121`, `Examples/SentHandles.lean:96, 100`). Generality: masks,
  the token, exclusivity and the `acquire`/`release` rules are upstream's. Short of upstream:
  X2 (`newlock_spec_delay_init`), and no law to change the resource (`isLock_iff`), with its
  replacement in a test file. Beyond upstream: `isLock_hasCode`. Parameters: the handle is
  indexed by the code alone, the meaning enters by `[R.Means P]` in the three specifications:
  right. The class bundles programs with proofs and is indexed by the signature, so a client
  program is a function of `S` and of an instance (as upstream; `Lock.lean` finding 3).
- `RwLock S` (`RwLock.lean:32`). One instance (`RwSpinLock.instRwLock`), one client. The five
  specifications are upstream's, fractions included. Wrong in one respect: the handle takes the
  meaning and its instances (X4).
- `TaskQueue S` (`TaskQueue.lean:48`). Two instances (`LockedQueue.instTaskQueue`,
  `Mailbox.instTaskQueue`), which share the three specifications exactly; one client file closed
  at both. It is stated below its natural generality (X3), and its specification is of safety
  only: an implementation that drops tasks satisfies it (`Mailbox` does drop).
- All three use the same recipe: fields for programs, names, handle, laws, specifications;
  `attribute [instance]` on the law fields; instances as `@[instance_reducible] def`s that the
  client installs. Consistent.

**(c) Repeated proof text.** X7. The large items: 56 lines of task specialization (X3), 45 lines
of acquire loops, about 50 lines in `LandinsKnot.lean`, 49 lines of an example that repeats
`Mailbox.lean` (X12). Between spin lock, ticket lock and reader-writer lock the lock-specific
proofs are not repeated; between `Mailbox` and `LockedQueue` only the task specialization is.

**(d) Threading of `G`, codes and `Means`; reaching below the interface.**

- Uniform rule, followed everywhere: a specification names `G` (`@ G ; E`) exactly when its pre-
  or postcondition mentions a meaning `P G`, a claim `known[G](…)` or a weakest precondition at
  `G`; otherwise it is the triple at every knowledge (all of `Arith`, `Counter`, `NondetBool`,
  `Quicksort`, `Unwrap`; `arrayFree/CopyTo/Clone_spec`; `newQueue_spec`, `newMailbox_spec`,
  `run/worker/start_spec`). `{G : S.Know}` is always an implicit variable. Only
  `landinsKnot_total_spec` is at `S.known` (X5), and only `LandinsKnot.lean` asks
  `[S.Generated G]`.
- Uniform shape for codes: the protected resource is `(R : S.Code) {P} [R.Means P]`, a family is
  `(Φ : Val → S.Code) {P} [∀ v, (Φ v).Means (P v)]`; handles take the codes only; bodies of
  invariants are `abbrev … : S.Code := code(…)` (inline in `NondetBool`); handles are `def`s with
  a `…_hasCode` instance. Exceptions: `RwLock.isRwLock` takes the meaning (X4); the counters'
  handles are `@[reducible] def`s without the instance (`Counter.lean:121, 192`);
  `Par.par_spec` takes a code on one side and a proposition on the other; `SpinLock.locked` is an
  `abbrev`, `TicketLock.locked` a `def`.
- Names from below `HeapLang/Sig/` in *statements*: `Conf S.Base S.GF Exp Val`
  (`Par.lean:52, 71`; from `ProgramLogic/WeakestPre/Core.lean:35`); `Component (GenMap …) S.Base`
  (six files; `Model/Logic/Own.lean:83`); `HasRank … Rank.zero` (`Model/Tower/HasRank.lean`) and
  `HasCode S.level …` (`Model/Formula/Meaning.lean`), in the interfaces' law fields and the
  handles' instances (`open Formula` in eleven files); `NSet Name` for masks
  (`Model/Inv/Bound.lean`); `S.Claim`, `S.callClaim` (`TaskQueue.lean:34-35`; these are the
  interface's). In *definitions*: `ownBaseNamed`
  (`Counter.lean:183, 192`, `TicketLock.lean:62`, `RwSpinLock.lean:69`). In *proofs*:
  `ownNamed_valid_op`, `ownNamed_update…`, `ownBaseNamed_alloc` (three files),
  `Code.Means.pred_eq` (`RwSpinLock.lean:143-145`). Imports below the interface:
  `Model/Ghost/Named` (`TicketLock.lean:4`, `RwSpinLock.lean:4`), `Lib/Token`
  (`SpinLock.lean:4`, `Spawn.lean:5`), `Lib/MonoNat` (`Counter.lean:5`). No library names a
  definition of the model of propositions, of ranks other than `Rank.zero`, or of the knowledge
  lattice; no proof unfolds a `Sig` definition.

**(e) Notation and names that clash with upstream.** X8: the unscoped `‖` of `Par.lean:42` is the
one real clash; the rest are parallel namespaces with deliberately equal short names, and a few
names that depart from the package's own convention.

---

# Compared with Iris-Lean, library by library

"Same" means: the same statement up to the triple form, the absence of `▷`, `P G` for the
protected resource and `HasRank … 0` for `Timeless`. The port's sixteen files are 2,451 lines for
upstream's 2,705; upstream's `ClairvoyantCoin` and `LazyCoin` are not ported, and the guide says
so and why (`docs/no-step-index-usage.md:573-574`).

| file | statements | masks, fractions, postconditions | weaker / stronger | docstring's account of the difference |
|---|---|---|---|---|
| `Arith` | same four | any mask | — | accurate; no word on `Stuckness` |
| `Array` | same six, renamed | any mask, any `dq` | `arrayInit…`: X1 | accurate; renaming and `Stuckness` not said |
| `Assert` | `wp_assert` same; `twp_assert` new | any mask | X1 (both sides at no hypothesis) | accurate |
| `Counter` | same seven | mask `⊤`, explicit `N`, fractions as upstream | — | accurate (`HasRank` for `Timeless`); ghost-state classes not said |
| `Diverge` | same | any mask | — | accurate |
| `LandinsKnot` | different: three statements for upstream's one | mask `⊤` | weaker: `P`, `Q` meanings of codes; total form at `S.known`. Stronger: the functional may store what it is given; a total form exists | the stated reason is not the operative one (finding 2 there); the restriction to codes is not said |
| `Lock` | `acquire`, `release`, `newlock_spec` same | mask `⊤` | weaker: X2; no `isLock_iff`. New: `isLock_hasCode` | lists what is there; silent on both weakenings |
| `NondetBool` | same | mask `⊤` | — | accurate, names the renaming |
| `Par` | same shape | mask `⊤` | weaker: X1; first postcondition a code (said) | accurate but incomplete (X1) |
| `Quicksort` | same eleven | mask `⊤` | — | accurate; `sortAndCheckAdequate` renamed, not said |
| `RwLock` | same five | mask `⊤`, fractions as upstream | no `isRwLock_iff`; `Fractional` at every knowledge for `AsFractional` (said) | accurate; silent on `isRwLock_iff` |
| `RwSpinLock` | same seven | as upstream | as `RwLock` | accurate; silent on what is dropped |
| `Spawn` | same two, as triples (upstream's TODO) | mask `⊤`, explicit `N` | weaker: X1; `Ψ` a family of codes (said). New: `joinHandle_hasCode` | accurate; `…_ne` not said |
| `SpinLock` | same three + `newlock` | mask `⊤` | weaker: X2; no `is_lock_iff` | accurate, names two renamings; silent on `is_lock_iff` and X2 |
| `TicketLock` | same three + `newlock` | mask `⊤` | weaker: X2; no `isLock_iff` | accurate; silent on both |
| `Unwrap` | same | mask `⊤` | — | accurate |

Nowhere is a mask, a fraction or the shape of a postcondition less general than upstream's. The
weakenings are of three kinds, each systematic: the resource is a code (inherent to the design,
and said); premises at no hypothesis (X1; probably an accident); the lock's delayed
initialization and the missing change of resource (X2, X6; the first probably an accident, the
second inherent and replaceable by the two lemmas now in a test).

Where the interface makes a statement heavier than Iris-Lean's: `(R : S.Code) {P} [R.Means P]`
and `P G` for `R` (one extra binder group per specification: light, and invisible at use);
`@ G ; ⊤` (light); `par`'s two kinds of postcondition (visible at every use; avoidable by a second
rule); `Fractional` and other side conditions stated at a meaning written out again (X4);
`[S.Generated G]` and claims in `LandinsKnot` (heavy; partly avoidable, X5). Where it makes a
proof heavier: the meaning adapter of `RwSpinLock.lean:140-145`; `unfold isLock` at the head of
proofs (a consequence of handles being `def`s; upstream does the same). Everywhere else the
proofs are shorter than upstream's.

---

# Overall judgment

**Minimal.** Mostly. The sixteen ports are 9% shorter than their originals while proving the same
statements, and the three new libraries are small. Not minimal: about 150 lines of repeated text
that a better-placed statement removes (X3, X7, `LandinsKnot`), five small files and ten
statements that nothing exercises (X10), and `wp_landinsKnot`, whose precondition no example
shows how to obtain.

**Clean.** The files have one layout (docstring with counterpart and main statements; programs;
namespace; codes; handle; specifications; instance), one naming scheme with few exceptions, no
`sorry`, no `axiom`, no `set_option`, no commented-out code, and proofs free of anything about
ranks or knowledge. Blemishes: two styles of closing an invariant; `abbrev`/`def`/`@[reducible] def`
chosen differently for the same role in sibling files (`locked`; the counters' handles); ten
residual `simp only [↓reduceIte]`; hypotheses consumed silently by the `wpDecideOmega` simproc
(`Arith.lean:37`, `Quicksort.lean:268`); `noncomputable section` and `open`s that are probably
not needed; a lint exception that a restatement removes (X4).

**Usable.** For first-order specifications, yes, and convincingly: an Iris user can read every
statement of the lock family, the counters, `spawn`/`join`, the containers and quicksort, and
apply them with the tactics they know; `[R.Means P]` composes through three layers
(`SpinLock` → `LockedQueue` → `TaskQueue` clients) without one lemma about meanings. For
higher-order use the libraries are behind upstream in ways the files do not state: recursion
through `par`, `spawn`, `arrayInit` (X1); a lock whose resource is chosen after allocation (X2);
a lock handle under an equivalent resource (X6); Landin's knot at arbitrary propositions (X5).

**Publication-ready?** Not yet as "ports of Iris-Lean's files": that sentence needs either the
four items above fixed or a stated list of what is weaker. As a showcase of usability `SpinLock`,
`TicketLock`, `Counter`, `Quicksort`, `LockedQueue` and `Mailbox` are ready after cosmetic work
and the one restated field of `Lock` (X2); `Spawn`, `Par`, `LandinsKnot` and the interface
classes `RwLock` and `TaskQueue` need a restatement first (X1, X5, X4, X3).

**Three things to fix first.**

1. **X1**: decide the premises of `spawn_spec`, `par_spec`/`wp_par`, `arrayInit…`, `wp_assert`.
   Run checks (k) and (l). If guarded premises are provable, restate; if not, document the limit
   in the files and in the guide's §7/§12. Then correct the docstring of `LandinsKnot.lean`
   (L11–13), whose stated reason for the claims is not the real one.
2. **The two lock interfaces**: `newlock_spec_delay_init` with the resource quantified in the
   postcondition (X2, check (j)); `acquire_spec_wand`/`release_spec_wand` moved from
   `Tests/Interface/Lock.lean` into `Lock.lean` with the sentence about `isLock_iff`;
   `isRwLock` as a function of the codes (X4, checks (n), (o)).
3. **`LandinsKnot.lean`**: the total form by plain induction for arbitrary propositions (X5,
   check (h)); the unapplied statement exported and the three proofs derived from it; remove or
   justify `wp_landinsKnot`.

After these: the general container class (X3), one "Not carried over" line per file (X6), a test
for each of the five unused libraries (X10), the `scoped` `‖` (X8), the guide's table (X11).

---

# To verify with Lean (consolidated)

None of these was run. Each is stated in full in the section named.

| id | check | section | decides |
|---|---|---|---|
| (a) | `section` for `noncomputable section` in `Arith`, `Array`, `Assert`, `Diverge`, `NondetBool`, `Unwrap` | §1 | nit X11 |
| (b), (s) | unused `open`s: `Iris.ProofMode` in `Arith.lean:19`; `Iris.ProgramLogic(.Language)` in `Array.lean:21`, `LandinsKnot.lean:24`, `Quicksort.lean:23`, `Par.lean:22`, `Spawn.lean:23` (delete and rebuild) | §1, X11 | nit |
| (c) | `arrayInitLoop_spec`, `arrayInit_spec` with the calls of `f` at `WP[g, g]` | §2 | X1 |
| (d) | terminal `simp only` for the non-terminal `simp` at `Array.lean:102, 112, 138` | §2 | minor |
| (e) | `wp_assert'` at `{r g}` with `WP[r, g]` on both sides, present proof text | §3 | X1 |
| (f) | `read_mono_spec` with `monoNat_lb_get` for `monoNat_update (Nat.le_refl c)` (`Counter.lean:172`) | §4 | nit |
| (g) | `mcounter`, `ccounter` as plain `def`s with `…_hasCode` instances; do `Tests/Interface/Codes.lean` and the two examples still compile | §4 | minor |
| (h) | `landinsKnot_total_spec'` for arbitrary `P Q : … → S.iProp`, at any `G`, by `Nat.strong_induction_on` (full text in §6) | §6 | X5 |
| (i) | the unapplied statement: `landinsKnot F` returns `f` with `□ ∀ v, known({{ p v }} f v {{ u, q u v }})`; the three applied forms from it | §6 | minor |
| (j) | `newlock_spec_delay_init` with `∀ (R : S.Code) (E : NSet Name), R.pred G ={E}=∗[G] isLock γ lk R` in the postcondition, in `SpinLock`, `TicketLock`, and the class; `Lock.newlock_spec` from it | §7 | X2 |
| (k) | negative: a function recursive under `‖` (`pfib`) cannot be closed with `wp_cofix` and the present `wp_par` | §11 | X1 |
| (l) | `spawn_spec'`, `par_spec'`, `wp_par'` with premises at `WP[g, g]`, conclusion at `WP[r, g]`; then (k) succeeds | §11 | X1 |
| (m) | `wp_par` with both postconditions propositions under `[∀ v, HasCode S.level (Ψ₁ v)]`, derived | §11 | minor |
| (n) | is `L.isRwLock γ lk (evenCell c)` at the default `Means` instance the same handle as at the structural one (`iexact` between them) | §13 | X4 |
| (o) | `isRwLock` without `{P} [Means]`, the fractional condition at `(Φ q).pred`; the class, the seven specifications, the client; the entry of `scripts/LintAll.lean:37` then goes | §13 | X4 |
| (p) | `tryAcquire_spec`, `tryAcquireReader_spec`, `tryAcquireWriter_spec` with a postcondition by cases: do the ten `simp only [… ↓reduceIte]` lines go | §14 | X7 |
| (q) | a class of containers of elements `Φ : Val → S.Code` with `put_spec`/`take_spec` under `[∀ t, (Φ t).Means (P t)]`; `LockedQueue` and `Mailbox` as instances; the task specialization once in `TaskQueue.lean`; `Examples/TaskQueue/` unchanged | X3 | X3 |
| (r) | `scoped syntax` for `‖` in `Par.lean:42` with `open scoped` in the three examples; and a file importing both `NoStepIndex.HeapLang.Lib.Par` and `Iris.HeapLang.Lib.Par` that writes `hl(e₁ ‖ e₂)` (expected today: ambiguous) | X8 | X8 |
| (t) | `Mailbox.send_spec`/`take_spec` at any code `c` with `[c.Means fun G => …body…]`; `Examples/RecursiveMailbox.lean:87-135` then by `wp_apply` of the library's | X12 | X12 |
| (u) | a generic `retry` program and specification from which `SpinLock.acquire_spec`, `acquireReader_spec`, `acquireWriter_spec` follow (requires the programs to be defined through it, so a change of program text) | §14 | X7 |

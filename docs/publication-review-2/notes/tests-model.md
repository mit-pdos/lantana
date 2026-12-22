# Reader's notes: `NoStepIndex/Tests/Model/`

Scope: the 19 `.lean` files under `no-step-index/NoStepIndex/Tests/Model/` (2,533 lines; the task
message said 20 files, the directory holds 19 and the line total matches). Every line of each was
read. Library read to understand them: `Model/Tower/*`, `Model/Logic/{Pred,Own}`, `Model/Ghost/*`,
`Model/Inv/*`, `Model/Order/Lattice`, `Model/Knowledge/*`, `Model/Combined/KnownFits`,
`Model/Formula/*`, `Extensions/Model/Knowledge/{Robust,Strata}`, `Extensions/Model/Formula/Above`,
`ProofMode/{Invariants,Namespaces}`, `Lib/{Token,GhostVar}`, `IProp.lean`, `scripts/check-layers.py`
(header and tables), `docs/two-foundations.md` (all), `docs/naming.md`, README.

No Lean was run. Every claim that needs Lean is under "To verify with Lean" of its file.
All paths are relative to `no-step-index/` unless they start with `docs/`.

Conventions used below. "Pins" = what would make the declaration stop compiling. A *positive
instance test* is `example : C … := inferInstance`; a *negative* one is
`example : True := by fail_if_success have : C … := inferInstance; trivial`.

Import facts (computed from the import lines, transitively, over the modules of the package):

| test | reaches `Model/Tower/Rank` | reaches `Model/Knowledge/Knowledge` | reaches `Model/Formula/*` | reaches `Model/Inv/Ordinals` | other tests it imports |
|---|---|---|---|---|---|
| `Ranks/Naturals` | yes | no | no | no | - |
| `Ranks/Omega` | yes | no | no | yes | - |
| `Ranks/RankInference` | yes | no | no | yes | `Ranks/Naturals`, `Ranks/Omega` |
| `Inv/Tower` | yes | no | no | yes | `Ranks/Naturals`, `Ranks/Omega`, `Ghost/BaseNames` |
| `Inv/Namespaces` | yes | no | no | no | - |
| `Ghost/OneShot` | yes | no | no | no | - |
| `Ghost/BaseNames` | yes | no | no | no | - |
| `Ghost/Worlds` | yes | no | no | no | `Ranks/Naturals` |
| `Ghost/Saved` | yes | no | no | no | `Ghost/Worlds` (and `Ranks/Naturals` through it) |
| `Ghost/Libraries` | yes | no | no | yes | - (imports five `Lib/` modules) |
| `Foundations/Storage` | yes | **no** | no | no | - |
| `Foundations/TwoClaims` | **no** | yes | no | no | - |
| `Foundations/StoredUpdate` | yes | yes | no | no | `Ghost/OneShot` |
| `Knowledge/Strata` | no | yes | no | no | - (tests `Extensions/Model/Knowledge/Strata`) |
| `Formula/TruthLibrary` | yes | yes | yes | no | - |
| `Formula/SmallWorlds` | yes | yes | yes | yes | `Formula/TruthLibrary` |
| `Formula/Sums` | yes | yes | yes | yes | - (imports `Extensions/Model/Formula/Above`) |
| `Formula/UpdateWorld` | yes | yes | yes | yes | `Ghost/OneShot` |
| `Formula/ThirdParty` | yes | yes | yes | yes | `Formula/UpdateWorld`, `Formula/TruthLibrary`, `Ghost/OneShot` |

Importers of each test from outside `Tests/Model/` (grep `import NoStepIndex.Tests.Model.<X>` over
`NoStepIndex/`, `NoStepIndex.lean`, `scripts/`): `Ghost/OneShot` <- `Limits/Model/WorldUpdate.lean`;
`Formula/UpdateWorld` <- `Limits/Model/UpdateLimit.lean`; `Ranks/Omega` <-
`Tests/ProgramLogic/WeakestPre/OrdinalHeap.lean`; `Formula/Sums` <- `Tests/Interface/Extended.lean`.
All others are imported only by `NoStepIndex.lean` and by other files of `Tests/Model/`.

---

## 1. `Tests/Model/Ranks/Naturals.lean` (34 lines)

**Purpose.** Not a test: it declares the instance `Rank Nat` and two `RankLe` instances at
numerals of `Nat`. It is the only instance of `Rank` in the package other than the ordinals
(`Model/Inv/Ordinals.lean:26`). The docstring says the same ("The rank order of the tests that need
no limit rank: `Rank Nat`, with rank inference at numerals ...") and is accurate.

**Inventory.**

| line | kind | name | what it says | verdict | why |
|---|---|---|---|---|---|
| 15-21 | instance (anonymous, global) | `instRankNat` (auto) | `Nat` with its own order is a rank order: `succ := Nat.succ`, `zero := 0`, `<` well-founded | move | the only witness that `Rank` (`Model/Tower/Rank.lean:17`) has an instance without limit ranks; it is library content that tests *and users* need, declared in namespace `NoStepIndex` from inside `Tests/` |
| 25 | instance | `RankLe.nat_zero` | `0 ≤ r` at `Nat`, for instance search | move, merge | needed because the numeral `0` is not matched by the pattern `Rank.zero` of `RankLe.zero`; same shape as `NatLe.zero` (`Model/Inv/Ordinals.lean:43`) |
| 27-28 | instance | `RankLe.nat_succ` | `r ≤ s → r+1 ≤ s+1` at `Nat` | move, merge | same shape as `NatLe.succ` (`Model/Inv/Ordinals.lean:45`) |

**Findings.**

1. **minor (placement; see cross-file finding C1 for why it matters).** The second rank order of
   the package is declared in a test module, as a global unnamed instance in namespace
   `NoStepIndex`:
   `instance : Rank Nat where lt_wf := Nat.lt_wfRel.wf ...` (`Tests/Model/Ranks/Naturals.lean:15`).
   `Model/Tower/Rank.lean:6` says "The model is stated at every rank order, the program logic at the
   ordinals", and `docs/two-foundations.md:74` points here for the naturals. A reader who wants the
   tower at `Nat` (no limit rank, no dependency on the package `Ordinals`, everything in `Type`)
   must import a file of `Tests/`. The README has to list the file as an exception to its own rule
   that tests declare in `NoStepIndex.Tests.<Directory>.<File>` (README "Conventions", l. 510-511).
   Recommendation: move the three instances to the library, off the critical path
   (`Extensions/Model/Tower/Naturals.lean`; R9 of `scripts/check-layers.py` forbids a file of
   `Model/` that the interface does not reach). The exception in the README then goes away.
2. **minor (duplication).** Comparison of numerals by structural recursion is written twice:
   `RankLe.nat_zero`/`RankLe.nat_succ` here and
   `class NatLe (m n : Nat) : Prop` with `NatLe.zero`/`NatLe.succ` at
   `Model/Inv/Ordinals.lean:37-48`. With `NatLe` in a common place the instance at `Nat` is one
   line (`instance [h : NatLe m n] : RankLe (m : Nat) n := ⟨h.le⟩`).
3. **nit.** The two rank orders are equipped differently for numerals: at the ordinals a rank is
   *computed* to a numeral (`RankEq.of_ordNat`, `Model/Inv/Ordinals.lean:87`), at `Nat` it is left
   as `Rank.succ 2` and accepted as `3` by unfolding (see file 3, finding 3). If `Nat` becomes a
   library instance it should get the same treatment (`RankEq` at `Nat` numerals), or the
   difference should be stated in the docstring.

**To verify with Lean.**
- `example (r : Nat) : RankLe r (r + 2) := inferInstance` (I expect it to fail: `r + 2` is not
  matched by `Rank.succ _`, and `nat_succ` needs a successor on the left). If it fails, say so in
  the docstring: at `Nat`, write `Rank.succ` for abstract ranks.

**Good.** Six lines for an instance on core's order classes: the design of `Rank` ("an instance
keeps its own order") pays off here.

---

## 2. `Tests/Model/Ranks/Omega.lean` (33 lines)

**Purpose.** Not a test: two lemmas at the limit rank `ω` that other tests use. The docstring says
so ("Facts at the limit rank `ω` of the ordinals that the tests use") and is accurate.

**Inventory.**

| line | kind | name | what it says | verdict | why |
|---|---|---|---|---|---|
| 20-21 | theorem | `ofNat_lt_succ_omega` | `ofNat n < Rank.succ ω` | remove | one use (`Tests/Model/Ranks/RankInference.lean:140`), a one-step composition of `ofNat_lt_omega` and `Rank.lt_succ` |
| 26-28 | theorem | `hasRank_exists` | if `Ψ n` has the rank `Rank.succ (ofNat n)` for each `n : Nat`, then `∃ n, Ψ n` has the rank `ω` | generalize, move | the *only* way the package offers to give a rank to a family of unbounded finite ranks; used by three tests (`RankInference.lean:167`, `Inv/Tower.lean:109`, `Tests/ProgramLogic/WeakestPre/OrdinalHeap.lean:55`); it is library content |

**Findings.**

1. **major (generality + placement).** `hasRank_exists` is the lemma a user needs whenever a
   quantifier's body has a rank that depends on the bound variable (the case
   `docs/two-foundations.md:334-335` says is "written by hand"), and it exists only in a test
   namespace, in an over-special form:

   ```lean
   theorem hasRank_exists {Ψ : Nat → IProp Ordinal.{w} B GF}
       [∀ n, HasRank (Ψ n) (Rank.succ (ofNat n))] : HasRank iprop(∃ n, Ψ n) ω
   ```
   (`Tests/Model/Ranks/Omega.lean:26-27`). Three restrictions that the proof does not need
   (`Fits.exists fun n => HasRank.fits_of_le ...`): the index is `Nat`; the rank of `Ψ n` must be
   *literally* `Rank.succ (ofNat n)` (a family of rank `ofNat n`, or `ofNat (2 * n)`, is not
   covered); the quantifier is `∃` (the same holds of `∀`, `[∗list]`, ...); the rank type is the
   ordinals. The general statement is at every rank order:

   ```lean
   theorem HasRank.exists_of_le {α : Sort _} {Ψ : α → IProp I B GF} {ρ : α → I} {s : I}
       [∀ a, HasRank (Ψ a) (ρ a)] (h : ∀ a, ρ a ≤ s) : HasRank iprop(∃ a, Ψ a) s
   -- and HasRank.forall_of_le
   ```
   with the case of `ω` a corollary whose side condition is `∀ n, RankLe (ρ n) ω`, found by
   `RankLe.le_omega` (`Model/Inv/Ordinals.lean:77`). Recommendation: state the general lemma in
   `Model/Tower/HasRank.lean` (it is three lines), the `ω` corollary in `Model/Inv/Ordinals.lean`,
   delete this file. A test of the program logic (`OrdinalHeap.lean`) then no longer imports a test
   of the model for a lemma.
2. **minor.** `ofNat_lt_succ_omega` has one use, in a proof that is itself questionable (file 3,
   finding 5). Remove with it.

**To verify with Lean.**
- That the general form elaborates and is usable as the tests use it:
  ```lean
  theorem HasRank.exists_of_le {α : Sort _} {Ψ : α → IProp I B GF} {ρ : α → I} {s : I}
      [∀ a, HasRank (Ψ a) (ρ a)] (h : ∀ a, ρ a ≤ s) : HasRank iprop(∃ a, Ψ a) s :=
    ⟨Fits.exists fun a => HasRank.fits_of_le (h a)⟩
  -- then, in RankInference.lean's section Ordinal:
  example (e : (r : Ordinal.{0}) → GF (Carrier B GF r)) :
      HasRank (iprop(∃ n : Nat, flag e n) : IProp Ordinal.{0} B GF) ω :=
    HasRank.exists_of_le fun n => Rank.succ_le_of_lt (ofNat_lt_omega n)
  ```
  (the point to check is that `ρ` is solved by unification from the instance problem
  `∀ a, HasRank (Ψ a) (?ρ a)`).

**Good.** The docstring is honest that this is support for tests, not a test.

---

## 3. `Tests/Model/Ranks/RankInference.lean` (364 lines)

**Purpose.** A regression table for the four classes of rank inference: `HasRank`
(`Model/Tower/HasRank.lean`, `Model/Inv/Fits.lean`, `Model/Inv/Invariants.lean`), `RankLe`/`RankEq`
(`HasRank.lean`, `Model/Inv/Ordinals.lean`, `Ranks/Naturals.lean`), `RankIn`/`BoundLe`
(`Model/Inv/Bound.lean`), at `Nat`, at the ordinals and at an abstract rank order; with 14 negative
tests, one caveat stated as a theorem (`defaultHandle_ne_weakenedHandle`) and one small limit
theorem as an `example` (l. 188-196). The docstring matches, except that it does not mention the
caveat (the review guide does: `docs/no-step-index-review-guide.md:546`) nor the masked updates
(l. 301-334).

**Inventory.** (`ex` = `example ... := inferInstance` unless said otherwise.)

| line | kind | name | what it says | verdict | why |
|---|---|---|---|---|---|
| 28-30 | ex | - | `Nat`: `ownM (base b) ∗ ownM (point 2 x)` has rank `3` | keep | pins `HasRank.sep`, `ownM_base`, `ownM_point`, `RankEq.max_eq_right`, and that `Rank.succ 2` is accepted for `3` |
| 33-39 | ex | - | one formula with `∀ → ∃ ⌜⌝ ∗ -∗ □ |==> ∧ <pers> ∨ ▷ lift` has rank `4` | keep | covers 13 instances at once; a break is detected, not located |
| 42-45 | ex (`⟨_, inferInstance⟩`) | - | *some* rank exists for `<affine> … ∗-∗ emp ↔ [∗list] …` | restate | `∃ r, HasRank … r` pins that search succeeds, not what it finds; a regression that returns an unsimplified `max` passes. State the rank (`2`) |
| 48-50, 52-54 | ex (`⟨_, inferInstance⟩`) | - | some rank for `∀ q : Carrier B GF 2, …` and for `∀ P : {P // Fits 3 P}, …` (`HasRank.val`) | restate | same; state `2` and `3` |
| 57-60 | example | - | `lift 5 (repr 5 P) = P` by `HasRank.lift_repr_of_le (by decide)` | keep | the use a client makes of a rank: storage at a larger rank |
| 63-65 | example | - | `HasRank (P ∗ Q) (max 1 2) := HasRank.of_eq (r := 2) rfl` | keep | documents that the rank found is `2`, not `max 1 2` |
| 68-72 | negative | - | `∃ n, ownM (point n (e n))`: no rank found | keep, pin message | failure class F1 (below) |
| 75-76 | def | `ownZero` | a connective by `def` | keep | fixture of the next three |
| 78-82 | negative | - | `∀ γ, ownZero x γ`: no rank found | keep, pin message | F2 |
| 84-86 | scoped instance (anonymous) | - | `ownZero x γ` has rank `1` | keep | |
| 88-89 | ex | - | with the instance, the quantifier has rank `1` | keep | |
| 92-95 | example | - | a local `HasRank … 7` is preferred to the instances | keep | pins the mechanism behind the caveat of l. 123 |
| 98-100 | example | - | `Fits (succ r) (invAt N r x) ∧ ¬Fits r (invAt N r x) := ⟨HasRank.fits, not_fits_invAt hN⟩` | remove | restates two library facts as a pair; `not_fits_invAt` is used again at l. 120 and in `Limits/Model/` |
| 107 | def | `defaultHandle` | `invP ⊤ emp` at `Nat`, base `Unit`, `Over NativeOnly RegF` | move | with the next four: a caveat of `invP`, see finding 2 |
| 110-112 | def | `weakenedHandle` | the same text elaborated under `have : HasRank emp 1` | move | |
| 114-116 | theorem | `fits_defaultHandle` | `Fits 1 defaultHandle` | move | |
| 118-120 | theorem | `not_fits_weakenedHandle` | `¬Fits 1 weakenedHandle` | move | |
| 123-124 | theorem | `defaultHandle_ne_weakenedHandle` | the two are different propositions | move (to `Limits/Model/`), keep | the most valuable statement of the file |
| 133-140 | example | - | ordinals: the formula of l. 33 with ghost state at `ω` fits at `succ ω`, by `HasRank.fits_of_le (Std.max_le_iff.2 ⟨…⟩)` | restate | see finding 5: the rank is compared by hand, and the docstring does not say why |
| 143-145 | ex (`⟨_, inferInstance⟩`) | - | some rank for `∀ q : Carrier B GF ω, …` | restate | state `ω` |
| 152-153 | abbrev | `flag` | `ownM (point (ofNat n) (e (ofNat n)))` | merge | defined again, identically, at `Tests/Model/Inv/Tower.lean:103-104` |
| 155-157 | ex | - | `flag e n` has rank `Rank.succ (ofNat n)` | keep | pins that the numeral `ofNat (n+1)` computed by `RankEq.of_ordNat` is accepted for `Rank.succ (ofNat n)` |
| 159-163 | negative | - | `∃ n, flag e n`: no rank found | keep, pin message | F1 again, at the ordinals |
| 165-167 | scoped instance | `hasRank_exists_flag` | `∃ n, flag e n` has rank `ω` | merge | defined again, identically, at `Tests/Model/Inv/Tower.lean:107-109` |
| 170-173 | ex | - | under an `∃` and a wand the rank is exactly `ω` | keep | |
| 176-180 | example | - | `lift ω (repr ω P) = P` | keep | |
| 182-185 | ex | - | `(∃ n, flag e n) ∗ ownM (point ω y)` has rank `Rank.succ ω` | keep | pins `RankLe.succ_right` at a limit |
| 188-196 | example (10-line proof in the model) | - | `∃ n, flag e n` fits at no finite rank | generalize, move | a limit theorem proved inside a test of instance search; see finding 6 |
| 202-205 | ex ×4 | - | `RankLe` at `Nat` numerals, `Rank.succ`, `max` | keep | pins `RankLe.nat_zero/nat_succ`, `max_left` |
| 207-210 | negative ×2 | - | `RankLe (max (succ 2) 4) 3`, `RankLe 2 1` not found | keep | F3 (false statements) |
| 217-221, 224-225 | ex ×6 | - | `RankLe` at an abstract `I`: `succ_right`, `max_left`, `le_max_right`, `succ_succ`, a hypothesis | keep | `RankLe.le_max_left` is the one instance of `RankLe` with no test (to add: `RankLe r (max r s)`) |
| 227-230 | negative ×2 | - | `RankLe (succ r) r`, `RankLe r s` not found | keep | F3 |
| 237-240 | ex ×3 | - | `RankIn` at `Nat` | keep | |
| 243-245 | negative | - | `RankIn 6 (.rank 6)` not found | keep | F3 |
| 247-248 | ex ×2 | - | `BoundLe` of two numerals, and below `⊤` | keep | |
| 251 | ex | - | `[RankIn 3 β] → BoundLe (.rank 3) β` | keep | pins `BoundLe.of_rankIn`, which `elimModal_fupd_bound` needs |
| 254 | ex | - | `[RankIn 3 β] → BoundLe (.rank (Rank.succ 3)) β` | keep | pins `BoundLe.succ_of_rankIn` |
| 256-258 | negative | - | `[RankIn 3 β]`: `BoundLe (.rank 4) β` is **not** found | keep, document | F4: a *true* statement that search misses; see finding 3 |
| 260-263 | negative ×2 | - | `BoundLe ⊤ (.rank 5)`, `BoundLe (.rank 5) (.rank 3)` | keep | F3 |
| 268-280 | ex ×8 | - | ordinals: `ω` and finite ranks (as `ofNat n`, numerals, successors) in `.rank ω`, `.rank (succ ω)`, … | keep | pins `OrdNat.*`, `RankLe.le_omega`, `RankIn.rank` |
| 281-282 | example | - | `¬RankIn (succ zero) (.rank (succ zero)) := fun h => Std.lt_irrefl h.lt` | keep | not instance search: a proof of the negation by `RankIn.lt` (its only use besides `Bound.lean`) |
| 285-286 | ex ×2 | - | `RankLe (3 : Ordinal) 6`; `RankEq (Rank.succ 2) 3` | keep | pins `RankLe.of_ordNat`, `RankEq.of_ordNat` |
| 293-297 | ex ×5 | - | `RankIn`/`BoundLe` at an abstract `I` | keep | |
| 309 | ex | - | `fupd (.rank 3) (dec D) E₁ E₂ P` has rank `3` when `P` has rank `1` | merge | repeated verbatim at `Tests/Model/Inv/Tower.lean:148-150` |
| 311 | ex | - | … rank `5` when `P` has rank `5` | keep | |
| 314-315 | ex | - | `invP N (fupd (.rank 3) …)` has rank `4` | keep | |
| 318-325 | negative ×3 | - | `fupd ⊤ …` and `fupd (.rank 0) …` have no rank; `invP ⊤ (fupd ⊤ …)` does not elaborate | keep, pin message | F5: the error a user of `invP` meets most |
| 329-334 | ex | - | abstract `I`: `fupd (.rank b) d E₁ E₂ P` has rank `max b r` | keep | pins the statement of `HasRank.fupd` |
| 343-347 | ex ×2 | - | of two ranks in order (`RankLe`), the greater, on either side | keep | pins `RankEq.max_eq_left/right` |
| 350-356 | ex ×2 | - | ghost state at two abstract ranks: `Rank.succ (max r s)`; beside the least rank, `Rank.succ r` | keep | pins `RankEq.max_succ_succ` |

**The design the file exercises, and whether it is predictable** (the lead's question).

What works without thought: a closed formula over the connectives of the logic, ghost state at
ranks written as numerals, `Rank.zero`, `Rank.succ _` or `max _ _`, quantifiers whose body has one
rank, `invP`/`invAt`/`fupd (.rank b)`. The rank found is the syntactic maximum, simplified by
`RankEq` when `RankLe` orders the two sides. That part is predictable and the table shows it.

Where a user is surprised (each is pinned by this file, or should be):

- **F1, a family of unbounded ranks** (l. 68-72, 159-163): search fails; the remedy is a manual
  instance, and the only lemma for it is in a test (file 2, finding 1).
- **F2, a `def`** (l. 78-82): search fails until the definition's author gives an instance.
  Expected, and documented (`docs/two-foundations.md:335`).
- **F4, numerals against successors.** At `Nat`, from `[RankIn 3 β]` search finds
  `BoundLe (.rank (Rank.succ 3)) β` and not `BoundLe (.rank 4) β` (l. 253-258: "found at the
  successor, not at the numeral `4`"). The two bounds are the same bound. At the ordinals the
  opposite convention holds: `Rank.succ 2` is rewritten to the numeral `3`
  (`RankEq.of_ordNat`, pinned at l. 286). So which spelling of a rank works depends on the rank
  type and on the class (`RankEq` normalises at the ordinals; `BoundLe.succ_of_rankIn` matches
  `Rank.succ` only).
- **F5, masked update under `⊤`** (l. 318-325): `invP ⊤ (fupd ⊤ …)` does not elaborate. This is a
  theorem of the model (`not_fits_fupd_top`), but the user sees a failed instance search.
- **The caveat** (l. 104-124): the proposition `invP N P` depends on which `HasRank P _` instance
  is in scope.

On the messages: **no test of this file, and none in `Tests/Model/`, pins a message**
(`grep -rn guard_msgs NoStepIndex/Tests/Model` has no hit; `Tests/Interface/` has 251 and
`Tests/HeapLang/` 17). All 14 negative tests are `fail_if_success have … := inferInstance` inside
`example : True`. So the file answers "what fails" and not "with what message", and a negative
test passes for *any* failure of elaboration (a mistyped statement, a missing `UCMRA` instance, a
universe error), not only for the intended one.

**Findings.**

1. **major (tests pin no message; negative tests are weak).** Evidence: l. 68-72

   ```lean
   example : True := by
     fail_if_success have : ∀ e : (n : Nat) → GF (Carrier B GF n), ∃ r, HasRank (iprop(∃ n : Nat,
       Pred.ownM (World.point n (e n))) : IProp Nat B GF) r :=
       fun _ => ⟨_, inferInstance⟩
     trivial
   ```
   and the 13 others of the same shape (l. 78-82, 159-163, 207-210, 227-230, 243-245, 256-258,
   260-263, 318-325). What a user of the model sees when rank inference fails is the heart of
   "usability of the instance design", and it is unpinned and undocumented at this layer (at the
   interface the failure is turned into a written message, `Tests/Interface/Codes.lean:903`: "has
   no rank (no instance of `HasRank`) and no code …"). Recommendation: for each failure class F1,
   F2, F4, F5 one `/-- error: … -/ #guard_msgs in example …` that pins Lean's message (as
   `Tests/HeapLang/ProofModeErrors.lean` does), so that the file documents the message and a
   negative test cannot pass for the wrong reason; keep `fail_if_success` for the plain false
   comparisons (F3).
2. **minor (placement of the caveat).** `defaultHandle_ne_weakenedHandle` (l. 104-124) is not a
   test of instance search: it is a statement about the definition
   `abbrev invP (N) (P) {r : I} [HasRank P r] := invAt N r (NativeLabel.native (repr r P))`
   (`Model/Inv/Invariants.lean:178`), namely that the implicit instance argument changes the
   proposition:

   ```lean
   /-- A local bound changes the invariant of a handle: `invP N P` is at the rank `HasRank` finds. -/
   theorem defaultHandle_ne_weakenedHandle : defaultHandle ≠ weakenedHandle
   ```
   It is the right thing to prove (and `docs/two-foundations.md:325-326` states the consequence:
   "a handle that two proofs share states its rank at its definition"), but a reader looks for it
   among the limits (`Limits/Model/`), where every other "what the model does not give" theorem
   of the package lives, and it deserves a name that says what it shows
   (`invP_ne_of_rank`: `invP` at two ranks of the same body are different propositions, for *any*
   body and any two ranks `r < s`, not only `emp`, `0`, `1`). General statement to consider:
   `r < s → (invP N P (r := r) : IProp I B GF) ≠ invP N P (r := s)` for a non-empty `N`
   (same proof: `HasRank.fits` at `Rank.succ r` against `not_fits_invAt` at `s`).
3. **minor (inconsistent normal form of ranks; pinned as a feature).** l. 253-258:

   ```lean
   /-- Also at least `.rank (Rank.succ 3)`, found at the successor, not at the numeral `4`. -/
   example (β : Bound Nat) [RankIn 3 β] : BoundLe (.rank (Rank.succ 3)) β := inferInstance

   example (β : Bound Nat) [RankIn 3 β] : True := by
     fail_if_success have : BoundLe (.rank 4) β := inferInstance
   ```
   The test documents an incompleteness of `BoundLe.succ_of_rankIn`
   (`Model/Inv/Bound.lean:174`), whose head `.rank (Rank.succ r)` is not matched by a numeral. At
   the ordinals nothing tests the same question, although there `RankEq.of_ordNat` produces
   numerals (`Rank.succ 2` becomes `3`), so the rank of a stored update is a numeral and the bound
   a user writes is likely `.rank 4`. Recommendation: either make the instance complete at the two
   rank types the package has (an instance `[RankEq (Rank.succ r) s] [RankIn r β] : BoundLe (.rank
   s) β` is not possible as stated since `r` would be an output; at the ordinals
   `[OrdNat s (n+1)] [RankIn (OfNat.ofNat n) β]` is), or keep the limitation and say it once in the
   docstring of `BoundLe.succ_of_rankIn`; and add the ordinal twin of this pair of tests.
4. **minor (duplication across files).** `flag` and `hasRank_exists_flag` (l. 152-153, 165-167)
   are declared again, token for token, at `Tests/Model/Inv/Tower.lean:103-109`; the example at
   l. 309 is repeated at `Tests/Model/Inv/Tower.lean:148-150`. Declare the fixture once (in the
   file that replaces `Ranks/Omega.lean`, or import this file from `Inv/Tower.lean`) and delete the
   repeated example.
5. **minor (a test that does not test inference).** l. 132-140: the docstring says "The same at
   the ordinals, with ghost state at `ω`: it fits at `succ ω` by the order laws", and the proof is

   ```lean
   HasRank.fits_of_le
     (Std.max_le_iff.2 ⟨Rank.succ_le_of_lt (Ranks.Omega.ofNat_lt_succ_omega 2), Std.le_refl _⟩)
   ```
   So here instance search returns an unsimplified `max (Rank.succ 2) (succ ω)`-like rank and the
   comparison is done by hand. The statement is written with `succ` (= `Ordinal.succ`, from
   `open Ordinals.Ordinal`), where every instance of `RankLe`/`RankEq` matches `Rank.succ`. If
   that is the reason, this example silently shows a trap (writing `succ ω` for `Rank.succ ω`
   defeats the simplification) without saying so; if it is not the reason, the hand proof is a
   leftover from before `RankLe.le_omega` existed. Either way the test should be
   `HasRank (…) (Rank.succ ω) := inferInstance`, plus, if the trap is real, one explicit negative
   test with a docstring that names it.
6. **minor (theory in a test).** l. 187-196 proves, in the model (unfolding `Pred.exists_holds`,
   `Pred.ownM_holds`, `World.ord_iff`, `World.point_snd_self`), that `∃ n, flag e n` fits at no
   finite rank. It is a limit ("`ω` is needed: the rank found by the manual instance is sharp") and
   the natural companion of `not_fits_ownIn`; as an anonymous `example` in a file about instance
   search nobody will find or cite it. Recommendation: a named theorem in `Limits/Model/` (general
   form: if `Ψ a` holds at a world that has ghost state only at rank `ρ a` and not at the unit
   world, then `∃ a, Ψ a` does not fit at any `r ≤ ρ a`), cited from `docs/two-foundations.md` §2
   where the manual instance at `ω` is mentioned.
7. **minor (weak positive tests).** Four tests (l. 42-45, 48-50, 52-54, 143-145) have the form
   `∃ r, HasRank (…) r := ⟨_, inferInstance⟩`. They pass whatever rank is found. Since the point
   of `RankEq` is that the rank found is *simplified*, state it.
8. **nit (size and structure).** 364 lines is acceptable for a table of this kind, but the file
   mixes four subjects. Suggested split, with the duplicates removed and the theory moved out
   (findings 2, 4, 6): `Ranks/HasRank.lean` (connectives, binders, `def`s, limits; ~150 lines),
   `Ranks/Compare.lean` (`RankLe`, `RankEq`, `RankIn`, `BoundLe`; ~100 lines),
   and the masked updates (l. 301-334) into `Inv/Tower.lean`, which already has one of them.
   Coverage to add while there: `HasRank.bigSepM`, `HasRank.bigSepS` (no test anywhere in
   `Tests/Model/`), `RankLe.le_max_left`, `RankIn.of_omega` at an abstract bound (tested only in
   `Tests/ProgramLogic/WeakestPre/OrdinalHeap.lean`).

**To verify with Lean.**
- The messages of F1, F2, F5, to pin them:
  ```lean
  example (e : (n : Nat) → GF (Carrier B GF n)) :
      HasRank (iprop(∃ n : Nat, Pred.ownM (World.point n (e n))) : IProp Nat B GF) 0 := inferInstance
  example [HasRank P 1] [NativeLabel U] : IProp Nat B GF :=
      invP ⊤ (fupd (⊤ : Bound Nat) (dec D) E₁ E₂ P)
  ```
- Finding 5: in the section `Ordinal` of the file,
  ```lean
  example (b : B) (x : Nat → GF (Carrier B GF 2)) (y : Nat → GF (Carrier B GF ω))
      (q : Carrier B GF (Rank.succ ω)) :
      HasRank (iprop(∀ n : Nat, ⌜n < 5⌝ → ∃ c : Bool, ⌜c = true⌝ ∗
          ((Pred.ownM (World.base b) ∗ □ Pred.ownM (World.point 2 (x n))) -∗
            |==> (lift (Rank.succ ω) q ∧ <pers> Pred.ownM (World.point ω (y n))) ∨ ▷ False)) :
        IProp Ordinal.{0} B GF) (Rank.succ ω) := inferInstance
  ```
  and the same with `succ ω` for `Rank.succ ω` (expected: the first succeeds; the second fails or
  needs the hand proof).
- Finding 3 at the ordinals:
  `example (β : Bound Ordinal.{0}) [RankIn 3 β] : BoundLe (.rank 4) β := inferInstance`
  and `… : BoundLe (.rank (Rank.succ 3)) β := inferInstance`.
- Finding 2, the general form:
  `example {r s : I} (h : r < s) (hN : ∃ i, i ∈ N) (P) [hr : HasRank P r] : @invP … N P r hr ≠ @invP … N P s (HasRank.mono (Std.le_of_lt h))`.

**Good.** The table at an abstract rank order (l. 212-232, 290-299, 329-358) is the only place in
the package where the instances are shown to work with no property of the rank type; the caveat is
proved, not only described; the negative tests exist at all (most Lean developments have none).

---

## 4. `Tests/Model/Inv/Tower.lean` (175 lines)

**Purpose.** Seven examples of allocating, nesting and opening invariants with Iris-Lean's proof
mode *through the lemmas* `invAt_acc`, `invP_alloc`, `invP_acc` and `imod`: at an abstract rank
order (l. 25-57), at `Nat` (l. 61-91), at the ordinals across `ω` (l. 95-137), and a masked update
stored in an invariant and run under a larger bound (l. 141-170). The title and docstring say
"Invariants in the proof mode"; that is misleading, see finding 1.

**Inventory.**

| line | kind | name | what it says | verdict | why |
|---|---|---|---|---|---|
| 32-39 | example | - | abstract `I`: `invAt N r x ∗ (D r x ==∗ D r x ∗ Q) ⊢ fupd β (dec D) E E Q`, with `[RankIn r β]`, `N ⊆ E` | keep | pins `invAt_acc`, `elimModal_fupd_fupd`, `elimModal_bupd_fupd`, `fromModal_fupd` |
| 42-55 | example | - | nested: the inner handle comes out of the outer body by a hypothesis `hbody : D r x ⊢ invAt N' r' x' ∗ D r x` | merge | same script as 71-85 and 119-135; the hypothesis `hbody` is artificial |
| 67-68 | ex | - | `Nat`: `invP N P ∗ Q` has rank `3` for `P` of rank `2`, `Q` of rank `3` | keep | pins `HasRank.invAt` through `invP` |
| 71-85 | example | - | `Nat`: allocate `invP N P`, then `invP N' (invP N P ∗ Q)`, open both (disjoint namespaces), use, close | keep | the test of nesting; pins `invP_alloc`, `invP_acc`, `[RankIn 2 β] [RankIn 3 β]` |
| 88-89 | ex | - | `∀ i : Name, invP {i} P` has rank `3` | keep | the rank does not depend on the namespace |
| 103-104 | abbrev | `flag` | duplicate of `Ranks/RankInference.lean:152-153` | merge | |
| 107-109 | scoped instance | `hasRank_exists_flag` | duplicate of `Ranks/RankInference.lean:165-167` | merge | |
| 112-116 | ex | - | ordinals: `invP N (∃ n, flag e n) ∗ Q` has rank `Rank.succ ω` | keep | |
| 119-135 | example | - | the script of 71-85 at the ordinals under `⊤`, inner body of rank `ω` | keep | the one model test where a limit rank is *used* (stored and opened) |
| 148-150 | ex | - | duplicate of `Ranks/RankInference.lean:309` | remove | |
| 153-168 | example | - | `invP N (fupd (.rank 3) (dec D) ⊤ ⊤ R ∨ tok γ ()) ∗ tok γ () ⊢ fupd β (dec D) ⊤ ⊤ R` with `[RankIn 3 β]` | keep | the only test of `elimModal_fupd_bound` (`imod Hu`, l. 163) in `Tests/Model/`, and the minimal form of the "stored update" story |

**Findings.**

1. **major (the proof mode of invariants has no test in `Tests/Model/`; its tests are in a
   HeapLang file).** The file is titled "Invariants in the proof mode" but imports
   `Model.Inv.Invariants` only, never `ProofMode/Invariants.lean`, and no file of `Tests/Model/`
   uses `iinv` (`grep -rn iinv NoStepIndex/Tests/Model`: no hit). `ProofMode/Invariants.lean`
   advertises "`iinv H with pat`", "`iinv H with pat Hclose`", "`iinv N with …`" for the
   invariants of the *model* (it imports only `Model/Inv/Invariants` and `ProofMode/Namespaces`).
   Its only tests at a bare masked-update goal are `Tests/HeapLang/ProofMode.lean:766-777` and
   `:811-820`, two examples that mention no construct of HeapLang:

   ```lean
   /-- At a masked update: two invariants opened at once, in two namespaces. -/
   example (N : Namespace) (P Q R : iProp B GF) [HasRank P rk] [HasRank Q rk] (hN : ↑N ⊆ E) :
       invP ↑(N.@"left") P ∗ invP ↑(N.@"right") Q ∗ □ (P -∗ Q -∗ P ∗ Q ∗ R) ⊢
         fupd β (dec D) E E R := by
     iintro ⟨#Hl, #Hr, #Huse⟩
     iinv Hl with HP Hclose
     iinv Hr with HQ Hclose₂
   ```
   while here every invariant is opened the long way
   (`imod invAt_acc x hNE $$ Hinv with ⟨Hd, Hclose⟩`, l. 35). So (a) the instances
   `intoInv_invAt`, `intoAcc_invAt`, `intoAcc_invP`, `elimAcc_fupd` are tested only at the
   ordinals and only from a file whose directory says HeapLang; (b) the model tests show a reader
   a style (`imod invP_acc (…) $$ H with ⟨HP, Hclose⟩`) that the package's own proof mode makes
   unnecessary. Recommendation: move those two examples to `Tests/Model/Inv/` (stated at an
   abstract `I`, as l. 25-57 here), use `iinv` in the examples of this file and of
   `Inv/Namespaces.lean` wherever the point is not `invAt_acc` itself, keep one example that opens
   by the lemma. Then the title is true.
2. **minor (three copies of one script).** l. 47-55, 75-85 and 124-135 are the same nine tactic
   lines (allocate/open outer, open inner at `E \ N`, use, close inner, close outer). One at an
   abstract `I` with `invP` would cover the first two (the abstract example at l. 42-55 needs the
   artificial hypothesis `hbody` only because it uses `invAt`); the ordinal one earns its place by
   the limit rank.
3. **minor (fixtures taken from other tests).** `tok`, `tok_exclusive` come from
   `Tests/Model/Ghost/BaseNames.lean` (l. 19), `Rank Nat` from `Ranks/Naturals.lean`,
   `hasRank_exists` from `Ranks/Omega.lean`. Tests importing tests for fixtures is a sign that the
   fixtures are library content (see C2).
4. **nit.** l. 70: "Nested invariants of ranks `2` and `3` need disjoint namespaces: a name guards
   every rank." The second half states a design fact of `ownE` (one enabled-token per name, for
   all ranks) that a reader would want in `docs/two-foundations.md` §2 if it is not there
   already; in a test docstring it is easy to miss.

**To verify with Lean.**
- That the examples can be restated with `iinv` after `public import NoStepIndex.ProofMode.Invariants`:
  ```lean
  example [RankIn r β] {Q : IProp I B GF} (hNE : N ⊆ E) :
      invAt N r x ∗ (D r x ==∗ D r x ∗ Q) ⊢ fupd β (dec D) E E Q := by
    iintro ⟨#Hinv, Hstep⟩
    iinv Hinv with Hd Hclose
    imod Hstep $$ Hd with ⟨Hd, HQ⟩
    imod Hclose $$ Hd
    imodintro
    iexact HQ
  ```
  (the side condition `N ⊆ E` should be left as a goal or closed from `hNE`).

**Good.** l. 153-168 is a model of a good test: a small statement that a user would write, one
instance (`elimModal_fupd_bound`) that it alone exercises, both branches of the invariant shown.
The ordinal example (l. 119-135) shows that "no rank is written" survives a limit rank.

---

## 5. `Tests/Model/Inv/Namespaces.lean` (60 lines)

**Purpose.** Invariants allocated in Iris-Lean's namespaces (`↑(N.@"left")`), with the mask side
conditions closed by the tactic `solve_ndisj` of `ProofMode/Namespaces.lean`. General in the rank
order. Docstring accurate.

**Inventory.**

| line | kind | name | what it says | verdict | why |
|---|---|---|---|---|---|
| 25-36 | example | - | two invariants below `N` with `↑N ⊆ E`, allocated and opened at once | keep | pins `InfiniteNames` of a namespace (`invP_alloc ↑(N.@"left")`), `solve_ndisj` for `↑(N.@"left") ⊆ E` and for `↑(N.@"right") ⊆ E \ ↑(N.@"left")` |
| 39-49 | example | - | the same at `⊤`, below `nroot`, no hypothesis | merge | the script is identical; only the two `solve_ndisj` goals differ |
| 52-55 | example | - | `solve_ndisj` two levels deep, and through a hypothesis `↑N ## E` | keep | |

**Findings.**

1. **minor (no negative test of `solve_ndisj`).** `ProofMode/Namespaces.lean` (l. 93-111) has its
   own failure messages; no test in `Tests/Model/` pins one (0 `#guard_msgs` in the directory).
   `Tests/HeapLang/ProofModeErrors.lean:166-170` pins what `iinv` does when `solve_ndisj` fails,
   not the tactic's own message. Recommendation: one `#guard_msgs` example of an unprovable
   disjointness here.
2. **minor (near-duplicate across directories).** The statement of l. 25-36 is, up to currying,
   that of `Tests/HeapLang/ProofMode.lean:767-777`; the HeapLang copy uses `iinv`, this one
   `imod invP_acc (by solve_ndisj)`. Keep one, here, with `iinv` (see file 4, finding 1), and keep
   one use of `by solve_ndisj` as an explicit argument.
3. **nit.** The two long examples differ in one hypothesis. A single example at `E` with `hN`,
   and the three `solve_ndisj` goals of the `⊤`/`nroot` case as a conjunction like l. 52-55, would
   say the same in half the lines.

**To verify with Lean.** Nothing beyond finding 1's message.

**Good.** General in `I`, in `B`, `GF`, `U`, `D`: the right generality for a test of the model.

---

## 6. `Tests/Model/Ghost/OneShot.lean` (90 lines)

**Purpose.** Not a test: a resource algebra (the one-shot token,
`Option (Csum (Excl Unit) Unit)`: `pending`, exclusive, updates to `shot`, persistent) with nine
facts about it, and one proposition `tokState` with one rule. It is a fixture: imported by
`Tests/Model/Foundations/StoredUpdate.lean`, `Tests/Model/Formula/UpdateWorld.lean` and
**`Limits/Model/WorldUpdate.lean`** (and through `UpdateWorld` by `Limits/Model/UpdateLimit.lean`
and `Tests/Model/Formula/ThirdParty.lean`). The docstring describes the algebra accurately but
does not say that the file is a fixture, nor for whom half of its lemmas exist.

**Inventory.** (uses from the census `docs/publication-review-2/census/out/census.tsv`)

| line | kind | name | what it says | verdict | why |
|---|---|---|---|---|---|
| 22 | def | `Tests.Model.Ghost.OneShot` | the type of the cell; a `def`, "so that instance terms stay small" | move | the name of the type is the namespace of the file; used by 74 declarations, 14 of them in `Limits/` |
| 26, 29 | instance | `instUCMRA`, `instIsInc` | by `inferInstanceAs` | move | |
| 33 | def | `empty` | the unit | move | used by `Limits/Model/WorldUpdate.lean` and by the proofs below only |
| 36, 39 | def | `pending`, `shot` | the two tokens | move | |
| 43 | instance | `shot_coreId` | `shot` is its own core | move | |
| 45 | theorem | `not_valid_pending_op_shot` | `¬✓ (pending • shot)`, proof `id` | move | **only** user: `Limits.Model.WorldUpdate.ownPending_sep_ownShot` |
| 47-49 | theorem | `valid_shot_op_of_valid_op` | auxiliary of `pending_shot` | merge | only user is `pending_shot`; inline |
| 51-55 | theorem | `pending_shot` | `pending ~~> shot` | move | users: `tokState_shot`, `Limits.Model.WorldUpdate.ownM_pending_shot` |
| 57-60 | theorem | `eq_empty_of_valid_pending_op` | a frame of `pending` is the unit | move | users: `eq_pending_of_ord`, `Limits…valid_worldUpd_ownPending_or_ownShot` |
| 62-65 | theorem | `eq_pending_of_ord` | a valid element above `pending` is `pending` | move | **only** user: `Limits.Model.WorldUpdate.ownPending_holds_iff` |
| 67-71 | theorem | `eq_shot_of_ord` | a valid element above `shot` is `shot` | move | **only** user: `Limits.Model.WorldUpdate.ownShot_holds_iff` |
| 77 | abbrev | `tokState` | `ownBase pending ∨ ownBase shot`, at any rank order, in a world whose base is the cell | move | 15 users, all tests |
| 79-82 | theorem | `tokState_shot` | `tokState ⊢ |==> ownBase shot` | move | the rule the two stored-update stories run; pins `ownOf_update` at the base |

**Findings.**

1. **major (a limit of the model rests on a file of `Tests/`).** `Limits/Model/WorldUpdate.lean`
   imports this file and takes five of its statements; three theorems here have no user but that
   limit (`not_valid_pending_op_shot`, `eq_pending_of_ord`, `eq_shot_of_ord`). The limits are
   claims of the package (`docs/two-foundations.md` "The limits" cites them); their supporting
   algebra should not live in a directory whose name says "test", in a namespace
   `NoStepIndex.Tests.Model.Ghost.OneShot`. `scripts/check-layers.py` allows it only because the
   rows of `Tests/Model` and `Limits/Model` are unconstrained (`(None, None)`, l. 129, 133).
   Recommendation: `Lib/OneShot.lean` (the directory of "first-order ghost state"; it would import
   `Model/Ghost` only, which the row of `Lib` allows), namespace `NoStepIndex.OneShot`, with a
   docstring that says which files use it. Iris-Lean has no one-shot algebra
   (`grep -rli "one.\?shot" .lake/packages/iris/Iris`: no hit), so it is not a duplicate.
2. **minor (fragile proofs for a fixture of a limit).** The facts are proved by unfolding the
   algebra to its constructors:
   `theorem not_valid_pending_op_shot : ¬✓ (pending • shot) := id` (l. 45),
   `rcases hx with rfl | rfl <;> rcases z with _ | ((_ | _) | _ | _) <;> trivial` (l. 49),
   `all_goals first | rfl | exact hy.elim` (l. 71). They hold as long as `•` and `✓` of
   `Option`, `Csum` and `Excl` in Iris-Lean reduce by `whnf` to `True`/`False`; a change of
   Iris-Lean's definitions (not of their meaning) breaks them, with no hint in the script of what
   was meant. Acceptable in a test; if the file moves to the library, a comment on each
   ("by cases on `z`: the only frame of `pending` is the unit") or the lemmas of
   `Iris/Algebra/Csum.lean` would make them robust.
3. **nit.** `valid_shot_op_of_valid_op` (l. 47) is public, has one user (`pending_shot`) and a
   hypothesis `hx : x = pending ∨ x = shot` that is used at `x = pending` only. Inline it.

**To verify with Lean.** Nothing.

**Good.** `tokState` and `tokState_shot` are stated at every rank order and every `GF`; the type
is a `def` with instances by `inferInstanceAs` for a stated reason.

---

## 7. `Tests/Model/Ghost/BaseNames.lean` (96 lines)

**Purpose.** Tests first-order ghost state under ghost names in the base
(`Model/Ghost/Named.lean`: `ownBaseNamed`; `Model/Logic/Own.lean`: `ownNamed_alloc`, `ownNamed_op`,
`ownNamed_valid`, `ownNamed_update`) and the search for a `Component` in a product base. To do so
it defines its own token, `tok γ a` (an exclusive ghost variable), with five lemmas, at every rank
order. The docstring is accurate. Half of the file is a fixture: `tok`, `tok_exclusive`,
`hasRank_tok` are imported by `Tests/Model/Inv/Tower.lean`.

**Inventory.**

| line | kind | name | what it says | verdict | why |
|---|---|---|---|---|---|
| 23 | abbrev | `Tok α` | `Excl (DiscreteO α)` | merge | `Lib/Token.lean:26` `TokenR := Excl Unit` is the case without a value |
| 32 | def | `tok γ a` | `ownBaseNamed γ (Excl.excl ⟨a⟩)`, at any `I`, `B`, `GF` | merge | `Lib/Token.lean:32` `token γ := ownBaseNamed γ (Excl.excl ())`, at `iProp` only |
| 34-35 | theorem | `tok_alloc` | `⊢ |==> ∃ γ, tok γ a` | merge | = `token_alloc`; proved from `ownNamed_alloc`, where the library offers `ownBaseNamed_alloc` (`Model/Ghost/Named.lean:78`) |
| 37-40 | theorem | `tok_exclusive` | `tok γ a ∗ tok γ b ⊢ False` | merge | = `token_exclusive` (`Lib/Token.lean:49`), proved the long way (`ownNamed_op.2.trans (ownNamed_valid.trans …)`) where the library uses `ownNamed_valid_op` |
| 42-43 | theorem | `tok_update` | `tok γ a ⊢ |==> tok γ b` | merge | an exclusive ghost variable; `Lib/GhostVar.lean:122` `ghostVar_update` |
| 45-46 | theorem | `fits_tok` | fits at every rank | keep | the **only** user of `fits_ownBaseNamed` (`Model/Ghost/Named.lean:59`) |
| 48-49 | instance | `hasRank_tok` | rank zero | rename | the library writes `HasRank.token`, `HasRank.ghostVar` (see C5) |
| 52-55 | example | - | `Storable D r (tok γ a)` at every `r`, for `D` that reads native labels | keep | pins `storable_of_fits` at a first-order proposition: "ghost state of every rank stores them" |
| 62 | abbrev | `TBase` | `GenMap (Tok Nat) × GenMap (Tok Bool)` | keep | |
| 64-65 | ex ×2 | - | each component is found | merge | `Ghost/Libraries.lean:32-36` does the same at a base of five components |
| 70-72 | ex | - | `tok γ 3 ∗ tok γ' true` has rank zero | keep | |
| 75-82 | example | - | allocate two, update both | keep | pins `ownNamed_alloc`, `ownNamed_update` through `tok` |
| 85-89 | example | - | one ghost name in two components is consistent; twice in one is not | keep | the only test that names are per component |

**Findings.**

1. **major (the test re-implements a library because the library is less general than the
   model; evidence for a finding on `Lib/`).** `tok` is `Lib/Token.token` with a value, and its
   lemmas are `token_alloc`, `token_exclusive`, `ghostVar_update` under other names. The test
   cannot use `Lib/` because `Lib/Token.lean:28-33` and `Lib/GhostVar.lean:28-33` fix the
   propositions:

   ```lean
   variable {B : Type} [UCMRA B] {GF : Type 1 → Type 1} [∀ X, UCMRA (GF X)]
     [Component (GenMap TokenR) B]
   def token (γ : GName) : iProp B GF := ownBaseNamed γ (Excl.excl () : TokenR)
   ```
   while every lemma they use (`ownBaseNamed_alloc_strong`, `ownNamed_valid_op`,
   `HasRank.ownBaseNamed`) is stated at `IProp I B GF` for every rank order and universe. This
   file proves that the general statements go through unchanged (l. 28-49 are that proof). So
   either the libraries of first-order ghost state are stated at `IProp I B GF` (then `tok` is
   deleted, and `Inv/Tower.lean:153` uses `token`), or the package says why they are not.
2. **minor (the test uses older spellings than the library it tests).** `tok_alloc` (l. 35) goes
   through `ownNamed_alloc fun _ => …` although `ownBaseNamed_alloc` exists for exactly this, and
   `ownBaseNamed_alloc_cofinite` (`Model/Ghost/Named.lean:73`) has no user in the package at all
   (census: 0 users). A test of `Model/Ghost/Named.lean` should call the lemmas of that file.
3. **minor (naming).** `hasRank_tok` (l. 48). Rank instances have three spellings in the package:
   `HasRank.x` (17 instances: the connectives and `Lib/`), `x_hasRank` (6: `HeapLang/Lib/*`,
   `Tests/Interface/Var.lean`), `hasRank_x` (8, all in `Tests/`: here, `Ghost/Saved.lean:70,102`,
   `Ranks/RankInference.lean:165`, `Inv/Tower.lean:107`, `Tests/ProgramLogic/…`).
   `docs/naming.md` (l. 79-88) gives `class_subject` for "an inference class" and `subject_class`
   for "a property of a definition"; `HasRank` is both, and the document does not decide. Pick
   one and say it in `docs/naming.md`.

**To verify with Lean.**
- That `Lib/Token.lean` compiles with its `variable` line replaced by
  `{I : Type u} [Rank I] {B : Type v} [UCMRA B] {GF : Type (max u v) → Type (max u v)} [∀ X, UCMRA (GF X)] [Component (GenMap TokenR) B]`
  and `iProp B GF` by `IProp I B GF` (the lead's call whether to try; `BaseNames.lean:28-49`
  suggests it does).

**Good.** l. 85-89 is a sharp test (it would fail if names were global). The first half is
stated at every rank order and three universes.

---

## 8. `Tests/Model/Ghost/Worlds.lean` (194 lines)

**Purpose.** Builds four *closed* worlds at the ranks `Nat` and the base `Unit` (invariants alone;
invariants + saved propositions; + saved predicates; labels beside the native ones) and runs
adequacy (`fupd_soundness`, `fupd_soundness_of_holds`) at each. This is the file that shows the
abstract interfaces of the ghost state (`InvIn`, `GhostIn`, `GProd`, `GNamed`, `Over`,
`WithNative`, `NativeOnly`, `FunLabels`) are inhabited and compose by instance search. The
docstring is accurate and honest about what the runs conclude ("Each run reads the name of an
invariant off adequacy").

**Inventory.**

| line | kind | name | what it says | verdict | why |
|---|---|---|---|---|---|
| 23 | def | `even` | the set of even names | merge | defined again as `libNames` with the same proof of infinity at `Tests/ProgramLogic/WeakestPre/HiddenLibrary.lean:101-109` |
| 25-28 | instance | `even_infiniteNames` | `even` is infinite | merge | one of the two hand-written instances of `InfiniteNames`; shows the class for a set that is not a `Namespace` |
| 33-34 | example (`rfl`) | - | `World I B (Over U RegF) = B × ((r : I) → Name → Cell (LabelAt … U r))` | keep | pins the definitional shape of the world; documentation in checked form |
| 37 | ex | - | that world has invariants | keep | pins `InvIn` at one component |
| 42, 45 | abbrev | `TwoGF`, `TwoProp` | invariants × named saved propositions, native labels only; propositions at `Nat`, `Unit` | keep | fixture also of `Ghost/Saved.lean` |
| 47-51 | ex ×5 | - | `UCMRA`, `InvIn`, `NativeLabel`, two `GhostIn` | keep | pins `GProd` instance search, left and right |
| 54-55 | ex | - | `InvIn` found in the right component of a product | keep | |
| 58-73 | example | - | closed run: save `⌜1 = 1⌝` natively, put the saved proposition in an invariant in `even`, open it, agree, close; conclude `∃ i, i % 2 = 0` from `invAt_name` | keep | pins `fupd_soundness` at this world, `savedProp_alloc_native`, `invP_alloc`, `invP_acc`, `savedProp_agree`, `invAt_name` |
| 78-80, 83 | abbrev | `ThreeGF`, `ThreeProp` | + saved predicates (`FunLabels Nat NativeOnly`) | keep | |
| 85-88 | ex ×4 | - | instances at three components | keep | |
| 91-113 | example | - | the run of l. 58 with a saved predicate added (`savedPred_alloc`, `savedPred_agree`) | merge | 15 of its 20 lines repeat l. 58-73 |
| 118-120, 122 | example (`rfl`) ×2 | - | `LabelAt B GF (WithNative U') r = Carrier B GF r ⊕ U' (Carrier B GF r)`; `Over (WithNative U') F X = F (X ⊕ U' X)` | keep | pins what `WithNative` is |
| 125, 128-129, 132 | abbrev | `BoolU`, `SumGF`, `SumProp` | two extra labels beside the native ones | keep | |
| 134-135 | ex ×2 | - | instances at `WithNative BoolU` | keep | |
| 138, 140 | def, instance | `boolInterp`, `boolInterp_stratified` | the label `x` reads `⌜x = true⌝` | keep | |
| 142-143 | ex ×2 | - | the extension is stratified and reads native labels | keep | the only user of `WithNative.extend_stratified` (`Model/Ghost/Labels.lean:169`) |
| 146-147 | example | - | `DecBelow (dec (WithNative.extend boolInterp)) b := DecBelow.extend_of_fits fun _ _ _ => fits_pure _ _` | restate | finding 2 |
| 150-165 | example | - | closed run: an invariant at the label `.inr true` and an `invP` | keep | pins `invAt_alloc`/`invAt_acc` at a non-native label and `WithNative.extend_inr` |
| 170-171 | def | `savedInterp γ` | every label of `BoolU` reads as a saved proposition named `γ` | keep | |
| 174-189 | example | - | closed run where the decoder is chosen **after** the saved proposition it reads is allocated (`iexists dec (WithNative.extend (savedInterp γ))`) | keep | the **only** test of `fupd_soundness_of_holds` and of `initial_ownBase` in `Tests/` and `Limits/` (grep) |

**Findings.**

1. **minor (the four closed statements are true without the logic).** All four runs prove
   `example : ∃ i : Name, i % 2 = 0` (l. 58, 91, 150, 174), which is `⟨0, rfl⟩`. Nothing about
   the statement can regress; only the script can stop elaborating. That is inherent to a test of
   adequacy (it can only conclude true pure facts), and the docstring says so, but the choice has
   two costs. (a) The reader of the statement learns nothing; a conclusion that is the *logical*
   content of the run would read better, for instance `⌜k.2 ∈ even ∧ P = Q⌝`-style facts that
   the run derived (the agreement `ihave %_ := savedProp_agree …` at l. 68 is discarded). (b) Lean
   caches the auxiliary proof of a statement by its type, so the four examples share one
   statement and tools that look at the kernel terms see only the first proof (this is why the
   census reports `tests = 0` for `fupd_soundness_of_holds`, `initial_ownBase`,
   `WithNative.extend_inr` and no user for `savedInterp`, all used at l. 155-183; tell the owner
   of the census). Recommendation: state each run as an entailment
   `ownBase () ⊢ fupd ⊤ (dec …) ⊤ ⊤ ⌜…⌝` (a named theorem or example in the logic), and apply
   adequacy to one of them.
2. **minor (a lemma tested where it is not needed).** l. 145-147:

   ```lean
   /-- A local bound on the labels of `BoolU` bounds the extension. -/
   example (b : Nat) : DecBelow (dec (WithNative.extend boolInterp)) b :=
     DecBelow.extend_of_fits fun _ _ _ => fits_pure _ _
   ```
   `boolInterp` is stratified (l. 140), so `WithNative.extend boolInterp` is (l. 142) and the
   instance `DecBelow.of_stratified` (`Model/Ghost/Labels.lean:70`) gives this goal at every `b`.
   `DecBelow.extend_of_fits` exists for an interpretation that fits only below `b` (its one real
   use: `Tests.ProgramLogic.Knowledge.Callback.worldInterp_decBelow`). Recommendation: either
   `:= inferInstance` here, or an interpretation that is *not* stratified (for instance one that
   reads a knowledge), which is the case the lemma is for.
3. **minor (repetition).** The scripts at l. 58-73, 91-113, 150-165, 174-189 share the frame
   `refine fupd_soundness … ; iintro _ ; … ; icases invAt_name $$ H with ⟨%k, %hk⟩ ; imodintro ;
   ipureintro ; exact ⟨k.2, hk.2⟩`. With finding 1's restatement the frame is written once.
4. **nit.** `even` (l. 22: "The even names, a namespace.") is not a `Namespace` in the sense of
   `ProofMode/Namespaces.lean`; say "a set of names". The second copy of the even names
   (`HiddenLibrary.lean:101`) could import this one, or both use a `Namespace`.

**To verify with Lean.**
- Finding 2: `example (b : Nat) : DecBelow (dec (WithNative.extend boolInterp)) b := inferInstance`
  (in the file, after l. 143).

**Good.** This is the most valuable file of `Tests/Model/Ghost/`: concrete worlds, in `Type`, at
`Nat`, with the instances found and adequacy applied, including the decoder chosen after an
update (l. 174-189), which is the subtle clause of `fupd_soundness_of_holds`. The `rfl` examples
(l. 33, 118, 122) document the definitions in a form that cannot go stale.

---

## 9. `Tests/Model/Ghost/Saved.lean` (173 lines)

**Purpose.** Two things. (a) Three tests of saved propositions (`Model/Ghost/Saved.lean`) at
`Nat`: the rank of a nested one, agreement through a nested one, update of the whole (l. 20-51).
(b) A small development, `AuthPtr` (l. 53-144), general in the rank order: a *mutable
higher-order ghost variable* built from a first-order pointer in the base (`ExclAuth` over
`I × GName`) to the name and rank of a saved proposition, with `alloc`/`agree`/`update`; then its
use inside an invariant at `Nat` (l. 146-168). The docstring says the same. (b) is theory in a
test.

**Inventory.**

| line | kind | name | what it says | verdict | why |
|---|---|---|---|---|---|
| 27-28 | ex | - | `savedProp D 3 γ' .discard (savedProp D 2 γ .discard P)` has rank `4` | keep | pins `HasRank.savedProp`; the rank does not depend on the saved `P` |
| 31-40 | example | - | from two fractions of `γ'` saving `savedProp D 2 γ .discard P` and `… Q`, and the inner one: `⌜P = Q⌝` | keep | pins that `savedProp_agree` gives an *equality* of propositions strong enough to rewrite a saved proposition (`e ▸ .rfl`); the showcase of "no later" for saved propositions |
| 43-49 | example | - | the full fraction updates to any `R` storable at the rank, and splits in halves | keep | the only test of `savedProp_update` in `Tests/Model/`, and the only user of `asFractional_savedProp` (census) |
| 59 | abbrev | `AuthPtr.Ptr I` | `ExclAuthUR (DiscreteO (I × GName))` | move | with the rest of `AuthPtr` |
| 62 | abbrev | `AuthPtr.WProp I` | `IProp I (Ptr I) Worlds.TwoGF` | specialize→generalize | the base **is** the pointer and the ghost state **is** `Worlds.TwoGF`; see finding 2 |
| 65, 68 | def | `ptrAuth`, `ptrFrag` | authority / fragment holding `k : I × GName` | move | |
| 70-71 | instance | `hasRank_ptrAuth` | rank zero | rename, complete | `ptrFrag` has no instance |
| 74 | abbrev | `ptrNone` | the unallocated pointer `● none` | move | |
| 76-78 | theorem | `ptr_alloc` | `ptrNone ⊢ |==> ptrAuth k ∗ ptrFrag k` | move | pins `ownOf_update`, `ownOf_op` at the base |
| 80-82 | theorem | `ptr_agree` | `ptrAuth k ∗ ptrFrag k' ⊢ ⌜k = k'⌝` | move | pins `ownOf_valid` |
| 84-86 | theorem | `ptr_update` | both halves update to any `k'` | move | |
| 89-90 | def | `mutablePropAuth P` | `∃ γ, ptrAuth (r, γ) ∗ savedProp nativeOnlyInterp r γ .discard P`, `r` the rank found for `P` | move | the rank is an implicit instance argument, as in `invP` |
| 93-94 | def | `mutableProp P` | the same with `ptrFrag` | move | |
| 98-100 | theorem | `fits_mutablePropAuth` | fits at `Rank.succ r` | move | proved by `inferInstance` at the unfolded body |
| 102-104 | instance | `hasRank_mutablePropAuth` | rank `Rank.succ r` (through `RankEq`) | move, rename | `mutableProp` has no instance |
| 106-117 | theorem | `mutableProp_alloc` | `ptrNone ⊢ |==> mutablePropAuth P ∗ mutableProp P` | move | |
| 119-126 | theorem | `mutableProp_agree` | `mutablePropAuth P ∗ mutableProp Q ⊢ ⌜P = Q⌝`, for `P`, `Q` of any two ranks | move | the pointer stores the rank, so agreement of the pointer gives the ranks equal too: the idea of the development |
| 128-142 | theorem | `mutableProp_update` | both halves update to any `R`, of any rank `t` | move | the content may change rank |
| 150-151 | ex | - | `∃ Q : {Q // Fits 2 Q}, mutablePropAuth Q.1` has rank `3` | keep | pins `HasRank.val` with a user instance |
| 154-166 | example | - | with that body in an invariant and the fragment `mutableProp P`: `⊢ fupd β … E E (mutableProp R)` | restate | finding 1 |

**Findings.**

1. **minor (docstring promises more than the statement; a dead step in the proof).** l. 153-166:

   ```lean
   /-- A higher-order ghost variable in an invariant: opening it gives back `P` exactly. -/
   example … : invP N iprop(∃ Q : {Q : WProp Nat // Fits (2 : Nat) Q}, mutablePropAuth Q.1) ∗
       mutableProp P ⊢ fupd β (dec nativeOnlyInterp) E E (mutableProp R) := by
     …
     ihave %e := mutableProp_agree $$ [$Ha $Hf]
     imod mutableProp_update $$ [$Ha $Hf] with ⟨Ha, Hf⟩
   ```
   The statement says only that the variable can be updated to `R` through the invariant. The
   fact the docstring advertises ("gives back `P` exactly") is the hypothesis `e : ↑Q = P`, which
   is introduced and never used. Recommendation: let the invariant hold the content, which is
   what such a variable is for, so that `e` does work:
   `invP N (∃ Q : {Q // Fits 2 Q}, mutablePropAuth Q.1 ∗ Q.1) ∗ mutableProp P ∗ R ⊢
   fupd β … E E (P ∗ mutableProp R)` (the `P` returned is the `↑Q` found inside, by `e ▸`); or
   keep the statement and change the docstring to "… is updated through the invariant".
2. **minor (theory in a test, stated less generally than its proof).** `AuthPtr` is a worked
   example of a technique the documents advertise (a first-order name in the base pointing to
   higher-order ghost state; agreement with equality and no later), 90 lines with five theorems,
   and nothing else in the package uses or cites it (`grep -rn "AuthPtr\|mutableProp"` over
   `NoStepIndex/`, README and the four documents: only this file and the review guide's table).
   As written it is tied to one world: `WProp I := IProp I (Ptr I) Worlds.TwoGF` (l. 62) makes the
   pointer the *whole* base (`ownBase`, not a `Component`) and fixes the ghost state to a test
   fixture of another file and the interpretation to `nativeOnlyInterp`. Nothing in the proofs
   needs that: they use `ownOf_update`, `ownOf_op`, `ownOf_valid`, `savedProp_alloc_native`,
   `savedProp_agree`. The general statement is over any `B` with `[Component (Ptr I) B]` (or
   `GenMap` of it, for many variables), any `GF` with `[GhostIn (GNamed (Over U SavedF)) GF]`,
   any `D` with `[NativeLabel U] [ReadsNative D]`. Recommendation: either move it to `Examples/`
   (model-level examples do not exist there today; all of `Examples/` is at the interface) or to
   `Lib/` in the general form, with `ptrFrag`/`mutableProp` given their rank instances; or cut it
   down to the 25 lines that the test needs. Left where it is, it is the largest piece of
   uncited theory in `Tests/Model/`.
3. **minor (the `invP` caveat is reproduced).** `mutablePropAuth P {r} [HasRank P r]` (l. 89)
   denotes a different proposition for each rank found for `P`, like `invP`
   (`Ranks/RankInference.lean:123`). Here it is benign because `mutableProp_agree` compares the
   ranks through the pointer, but a reader should be told; one sentence in the docstring.
4. **nit.** `fits_mutablePropAuth` (l. 98-100) restates the body of the definition to get an
   instance; `unfold mutablePropAuth; exact HasRank.fits` or making the definition an `abbrev`
   says the same without a second copy of the body that can drift.

**To verify with Lean.**
- That `e` at l. 160 is unused: delete the line `ihave %e := mutableProp_agree $$ [$Ha $Hf]`
  and rebuild the file; it should still compile.

**Good.** l. 31-40 is the best small demonstration in the package of what agreement without a
later buys (rewriting under a saved proposition with a propositional equality). The design of
`AuthPtr` (store the rank next to the name, so that one agreement gives both) is neat and worth
showing somewhere a reader will find it.

---

## 10. `Tests/Model/Ghost/Libraries.lean` (169 lines)

**Purpose.** Tests `Lib/` (the heap, tokens, ghost variables, ghost maps, monotone numbers), not
`Model/`: a base that is the product of the five algebras, each component found by instance
search, every proposition of rank zero, then eight small lemmas that use the libraries' rules
under invariants. It is the one file of `Tests/Model/Ghost/` at the ordinals, because `Lib/` is
stated at `iProp` only. The docstring is accurate.

**Inventory.**

| line | kind | name | what it says | verdict | why |
|---|---|---|---|---|---|
| 25 | abbrev | `NatMap` | `Std.ExtTreeMap Nat · compare` | keep | |
| 28-30 | abbrev | `Base` | heap × tokens × ghost variables × ghost maps × monotone numbers | keep | a concrete base: shows `HeapIn`, `GhostMapIn`, `Component` are inhabited together |
| 32-36 | ex ×5 | - | each of the five components is found in `Base` | keep | pins `Component` search through a 5-fold product (`Ghost/BaseNames.lean:64-65` does a 2-fold one) |
| 43-46 | ex | - | `token γ₁ ∗ γ₂ ↪VAR true ∗ γ₃ ↪◯MAP[0] 1 ∗ γ₄ ↪◯MN 2` has rank zero | keep | pins the four `HasRank` instances of `Lib/` |
| 51-52 | abbrev | `flag t γ` | half of a variable `false`, or a token and half `true` | rename | the fifth `flag` of `Tests/Model/` (see C5) |
| 54-65 | theorem | `flag_alloc` | allocate the token, the variable, the invariant | keep (as `example`) | pins `token_alloc`, `ghostVar_alloc`, the fractional split, `invP_alloc` with `[RankIn Rank.zero β]` |
| 67-82 | theorem | `flag_set` | set the flag once through the invariant | keep | pins `invP_acc`, `icombine … as` on two halves, `ghostVar_update`, `icombine … gives` on two tokens; cited by the review guide |
| 84-91 | theorem | `tokens_distinct` | two tokens with distinct names | keep (as `example`) | the only user of `token_alloc_cofinite` |
| 96 | abbrev | `counter γ` | the authority of a monotone number | keep | |
| 98-106, 108-121 | theorem | `counter_alloc`, `counter_tick` | a monotone counter in an invariant; a lower bound `m` becomes `m + 1` | keep | pins `monoNat_alloc`, `monoNat_auth_lb_valid`, `monoNat_update`, `monoNat_lb_le` |
| 125-139 | theorem | `ghostMap_lookup_update` | lookup and update of a ghost map | keep (as `example`) | pins `icombine … gives` and `ghostMap_update` |
| 142-151 | theorem | `ghostMap_alloc_delete_big` | allocate a map and delete all its keys | keep (as `example`) | pins `ghostMap_alloc`, `ghostMap_delete_big` |
| 155-164 | theorem | `pointsTo_halves` | two halves of a points-to agree and combine | keep (as `example`) | pins `icombine` on `pointsTo` |

**Findings.**

1. **major, for the lead's section on `Lib/` (two libraries have no client but this test).**
   `grep -rln "import NoStepIndex.Lib.GhostVar"` and `… Lib.GhostMap` over `NoStepIndex/` give
   `Core.lean` and this file only; no file outside `Lib/` mentions `ghostVar`/`↪VAR` or
   `ghostMap`/`↪●MAP` except this one. So `Lib/GhostVar.lean` (ghost variables) and
   `Lib/GhostMap.lean` (350 lines) are in the package for no example, no case study and no
   HeapLang library; this test is their whole use. By the owner's criterion ("only the theory …
   and minimal examples") they need a client or a reason. (`Lib/Token.lean` and `Lib/MonoNat.lean`
   do have clients: `HeapLang/Lib/{Spawn,SpinLock,Counter}.lean`.)
2. **minor (placement).** A test of `Lib/` sits under `Tests/Model/Ghost/`. The header of
   `scripts/check-layers.py` describes `Tests/Model/` as "the tests of the rules of the model"
   and R1 notes that these tests "may use `Lib/`"; using is not the same as testing. A reader who
   wants to know what tests the model's ghost state reads a file about HeapLang-style libraries
   at the ordinals. Recommendation: `Tests/Lib/Libraries.lean`, one more row in the table.
3. **minor (eight public theorems that nothing uses).** Sibling files write such checks as
   `example`. Here they are `theorem`s named like library lemmas (`ghostMap_lookup_update`,
   `pointsTo_halves`, `tokens_distinct`); the census lists all eight as unreferenced, two cited
   by the review guide (`flag_set`, `counter_tick`), six cited nowhere. Keep names only where a
   document cites them.
4. **nit (longer scripts than the proof mode needs).** l. 112-115, 131-134, 145-148 specialise
   with `$$ [Hγ Hlb]` and then split by hand:

   ```lean
   ihave %hmn := monoNat_auth_lb_valid $$ [Hγ Hlb]
   · isplitl [Hγ]
     · iexact Hγ
     · iexact Hlb
   ```
   where the same directory writes `$$ [$Hs' $Hs]` (`Ghost/Worlds.lean:68`). If the framing form
   fails on these propositions, that is a finding about the libraries' `Frame` instances worth a
   comment; if it works, use it.

**To verify with Lean.**
- Finding 4: replace l. 112-115 by `ihave %hmn := monoNat_auth_lb_valid $$ [$Hγ $Hlb]`, and the
  same at l. 131 and l. 145.

**Good.** `Base` is the concrete product that a client of several libraries would write, and the
file shows that nothing else is needed (no side condition on ranks beyond `[RankIn Rank.zero β]`).
`flag_set` exercises `icombine` both ways in twelve lines.

---

## 11. `Tests/Model/Foundations/Storage.lean` (110 lines)

**Purpose.** The file that is meant to show stratification alone. It states what a rank *stores*
(`Storable D r P`: some label of rank `r` means `P`) for three families of labels: native labels
only (what fits at `r`; the ownership of the cell, "the receipt", is one rank up); labels that are
ghost names, with an interpretation of its own (a cell of rank `r` saves a proposition about
itself, which does not fit at `r`); no label (nothing is stored, not even `True`). General in the
rank order. The docstring says the same and is accurate.

**The claim "no knowledge".** Holds, by imports and by content. The only import is
`NoStepIndex.Model.Ghost.Saved`; the transitive closure reaches `Model/Tower/Rank` and not
`Model/Knowledge/Knowledge` (computed; and `scripts/check-layers.py` R6 checks exactly this for the
three listed modules, `FOUNDATIONS`, l. 155-159). It also reaches no `Model/Inv/`: no invariant.
No declaration mentions `known`, `Lattice` or a validity.

**Inventory.**

| line | kind | name | what it says | verdict | why |
|---|---|---|---|---|---|
| 26-30 | theorem | `receipt_rank` | with native labels only, `saved r γ .discard x` is not storable at `r` and is storable at `Rank.succ r` | keep (as an example) | two library lemmas paired (`not_fits_saved`, `fits_saved`, through `storable_nativeOnlyInterp_iff`, `storable_of_fits`); cited by `docs/consistent-knowledge.md:1184` |
| 32-42 | theorem | `save_twice` | `P` that fits at `r` is saved at `r`, and that saved proposition is saved at `Rank.succ r` | keep (as an example) | the only place where a saved proposition is stored in another *with a proof* that it is storable (`Ghost/Saved.lean:27` only checks the rank); cited by `docs/consistent-knowledge.md:1184` |
| 54 | abbrev | `SelfU` | the family of labels `fun _ => ULift GName`: a label is a ghost name | move | with the next four |
| 59-60 | def | `selfInterp` | the label `γ` means "the name `γ` holds the label `γ`" | move | |
| 62-63 | instance | `selfInterp_stratified` | it fits one rank up | move | |
| 65-70 | theorem | `exists_savedProp_self` | `⊢ |==> ∃ γ, savedProp selfInterp r γ .discard (selfInterp r ⟨γ⟩)`: a cell of rank `r` that saves a proposition about itself | move (to `Limits/Model/`), keep | the one statement of the file with content; the only user of `saved_alloc_dep` outside its file; cited by `docs/two-foundations.md:307` as a fact of the theory |
| 73-75 | example | - | `savedProp_agree` at `selfInterp` | remove | restates the library lemma at an instance; it pins only that agreement needs no native label, which its statement already shows |
| 77-78 | theorem | `not_fits_selfInterp` | that proposition does not fit at `r` | move, with `exists_savedProp_self` | one-line corollary of `not_fits_saved`; cited by `docs/two-foundations.md:308` |
| 89 | abbrev | `EmptyU` | the family with no label | keep | |
| 92 | def | `emptyInterp` | `nomatch` | keep | |
| 94-95 | instance | `emptyInterp_stratified` | vacuous | remove | no user (census: unreferenced, cited nowhere) |
| 97-98 | theorem | `not_storable_emptyInterp` | nothing is storable | keep | trivial, but it is the checked form of "storage is a capability of the family of labels"; cited by `docs/two-foundations.md:177` |
| 101-103 | example | - | `True` fits at `r` and is not storable | keep | makes the difference between `Fits` and `Storable` visible |

**Is it a useful result?** It is not a toy, and it is not a *use* either. It shows the notion
(`Storable`) and its three regimes; nothing is ever taken out of storage and used, there is no
invariant, no update, no adequacy. The middle section has real content: with a label that is not
native, rank `r` holds a proposition that does not fit at `r` (`exists_savedProp_self` with
`not_fits_selfInterp`), which is exactly the door through which the second foundation enters in
`Model/Combined/`. As the witness for "stratification reaches useful results without knowledge"
it undersells the package: ten other files of `Tests/Model/` (all of `Ranks/`, `Inv/`, `Ghost/`)
are also free of knowledge (import table at the top of these notes), and among them are nested
invariants across a limit rank (`Inv/Tower.lean:119`), a stored masked update run under a larger
bound (`Inv/Tower.lean:153`), closed worlds with adequacy (`Ghost/Worlds.lean`) and a mutable
higher-order ghost variable in an invariant (`Ghost/Saved.lean:154`). Those are the useful
results of ranks alone, and nothing checks that they stay free of knowledge.

**Findings.**

1. **major (the witness of the first foundation is weaker than what the package has, and the
   stronger witnesses are unchecked).** Evidence: the paragraph above; R6 of
   `scripts/check-layers.py` (l. 53-58): "the examples, the tests and the limits have no
   foundation: a module there may use either or both. But each module of
   `Tests/Model/Foundations/` … has the foundation listed for it". Recommendation: give
   `Tests/Model/Ranks`, `Tests/Model/Inv`, `Tests/Model/Ghost` the foundation `ranks` and
   `Tests/Model/Knowledge` the foundation `knowledge` in the table (they satisfy it today), and
   let the documents name one *use* as the witness of ranks alone (the stored update of
   `Inv/Tower.lean:153-168`, twelve lines, is the natural counterpart of
   `Foundations/StoredUpdate.lean`: a stored update with ranks only, hence under a larger bound
   and with no self-reference).
2. **minor (theory cited by the documents lives in a test namespace).** `docs/two-foundations.md`
   cites `Tests.Model.Foundations.Storage.exists_savedProp_self`, `.not_fits_selfInterp`
   (l. 307-308) and `.not_storable_emptyInterp` (l. 177) in the running text of §2 as facts of
   the theory, and `docs/consistent-knowledge.md:1184` cites `receipt_rank`, `save_twice`. A
   reader of the paper-level document is sent to `Tests/` for a statement about what the model
   can and cannot store. `exists_savedProp_self` + `not_fits_selfInterp` are a limit in the sense
   of `Limits/Model/` ("native storage is predicative; storage by a label is not") and belong
   there, as one theorem:
   `∃ D, Stratified D ∧ ⊢ |==> ∃ γ P, savedProp D r γ .discard P ∗ ⌜¬Fits r P⌝`
   (for a world with `GhostIn (GNamed (Over SelfU SavedF)) GF`).
3. **nit.** "receipt" (l. 25, and the name `receipt_rank`) is used nowhere else in the code and
   once in `docs/consistent-knowledge.md:939`; `docs/two-foundations.md` does not use it. Either
   introduce the word where saved propositions are explained or name the theorem for what it
   says (`saved_storable_succ` / `not_storable_saved`).
4. **nit.** `save_twice` proves its first allocation through `storable_nativeOnlyInterp_iff.mpr`
   and its second through `storable_of_fits (D := nativeOnlyInterp)`; both are instances of
   `savedProp_alloc_native` at `[HasRank P r]`. The statement holds for every family with native
   labels and every interpretation that reads them; the restriction to `NativeOnly` is the point
   of the section title only.

**To verify with Lean.** Nothing.

**Good.** General in the rank order and three universes; each section is under 25 lines; the
three regimes are the right three.

---

## 12. `Tests/Model/Foundations/TwoClaims.lean` (37 lines)

**Purpose.** The file that is meant to show consistent knowledge alone: on the lattice
`Bool → Prop` (sets of two claims), a validity with no fixed point, for which `known` keeps the
claim that is always valid and drops the claim that is valid exactly when it is not known. It is
the checked form of the running example "Two claims" of `docs/consistent-knowledge.md` §1.2
(l. 131-136) and `docs/two-foundations.md` §3 (l. 411-416). The docstring is accurate.

**The claim "no rank".** Holds, by imports and by content: the only import is
`NoStepIndex.Model.Knowledge.Knowledge` (→ `Model/Order/Lattice`); the closure does not reach
`Model/Tower/Rank` (computed; checked by R6 for this module). No proposition of a separation
logic occurs: the lattice is `Bool → Prop`.

**Inventory.**

| line | kind | name | what it says | verdict | why |
|---|---|---|---|---|---|
| 18-20 | def | `valid` | `valid G false = True`, `valid G true = ¬G true` | restate | finding 1 |
| 22-24 | theorem | `first_known` | `known valid false` | restate | the **only** use of `known_mem` (`Model/Knowledge/Knowledge.lean:71`) in the package (grep); also one of the two users of `prop_sInf_iff`/`set_le_iff` (`Model/Order/Lattice.lean:113,127`), which only tests use |
| 26-27 | theorem | `second_not_known` | `¬known valid true` | restate | pins `known_consistent` in one line: the claim would be valid at what is known, where it says it is not known |
| 29-32 | theorem | `no_solution` | no `G` equals `valid G` | move/restate | the witness of the sentence "`V` need not have a fixed point" in the module docstring of `Model/Knowledge/Knowledge.lean:10-11` |

**Is it a useful result?** It is a toy by size (two claims, in `Prop`) and it does one job well:
it shows that `known` is defined and informative where neither a least nor a greatest fixed point
exists. It does **not** show knowledge *reaching a result*: no claim is introduced by coinduction,
nothing is derived from a known claim except its own validity. That matters because of what the
rest of `Tests/Model/` does not contain either: **no file of `Tests/Model/` or `Limits/Model/`
uses a coinduction rule of knowledge** (`grep -rn "cofix\|coind"` over the two directories: no
hit). `Lattice.known_coind`, `Lattice.known_cofix`, `Lattice.known_cofix_map`
(`Model/Knowledge/BIKnowledge.lean:30-41`) and their forms in the formula layer
(`Theory.known_cofix`, `Theory.known_cofix_map`, `Theory.known_inject_cofix`,
`Theory.known_inject_cofix_map`, `Model/Formula/Theory.lean:92-132`) are first used in
`Tests/ProgramLogic/`. So the rule that `Model/Knowledge/Knowledge.lean:9-10` announces ("a claim
is introduced by coinduction") is never exercised on the model alone, and the knowledge-only
witness is weaker than the ranks-only one.

**Findings.**

1. **major (the second foundation alone has no test of its introduction rule; the witness shows
   the definition, not a use).** Evidence above. Recommendation: add to this file (it stays
   rank-free) one family of claims introduced by coinduction in an arbitrary BI, with
   `Lattice.known_cofix_map`, and one consequence drawn from it with `known_consistent`; the
   smallest honest example is two claims that justify each other
   (`V G a := G b`, `V G b := G a`, both known from `emp` by `known_cofix_map`, where a least
   fixed point would know neither), or the documents' own motivating shape, a claim whose
   validity uses itself under a wand. Then `Foundations/` shows each foundation *doing* something.
2. **minor (the encoding hides the statement).** The claims are the Booleans, so the two
   theorems read `known valid false` and `¬known valid true` (l. 22, 26), where `false` and
   `true` are names of claims, not truth values; both documents call them `a` and `b`. And the
   sentence the documents state, "what is known is `{a}`", is split in two half-statements.
   Proposed:

   ```lean
   /-- The two claims: `a` is always valid, `b` is valid exactly where it is not known. -/
   inductive Claim | a | b
   def valid (G : Claim → Prop) : Claim → Prop
     | .a => True
     | .b => ¬G .b
   theorem known_valid : known valid = fun c => c = .a
   theorem ne_valid (G : Claim → Prop) : G ≠ valid G
   ```
3. **minor (a claim of the library's docstring is witnessed in `Tests/`).**
   `Model/Knowledge/Knowledge.lean:10-11`: "Consistent knowledges have no join in general, and `V`
   need not have a fixed point." The first half is the library theorem
   `exists_consistent_no_upper_bound` (same file, l. 121, also on `Bool → Prop`); the second half
   is `Tests.Model.Foundations.TwoClaims.no_solution`. State the second half beside the first
   (`exists_validity_no_fixed_point : ∃ V : (Bool → Prop) → Bool → Prop, ∀ x, x ≠ V x`, three
   lines), or move both to `Limits/Model/`, where a reader looks for "what does not exist".
4. **nit.** The proof of `first_known` goes through `known_mem` with the property
   `fun G => G false` and a hand-written closure under meets
   (`prop_sInf_iff.mpr fun _ ⟨G, hG, e⟩ => e ▸ h G hG`). The introduction rule `le_known`
   (`Knowledge.lean:64`) at `z := (· = false)` proves the same without the closure argument, and
   is the rule a reader expects to see used; then `known_mem` has no user left and can go.

**To verify with Lean.**
- The restatement of finding 2:
  ```lean
  theorem known_valid : known valid = fun c => c = .a := by
    funext c; cases c
    · exact propext ⟨fun _ => rfl, fun _ => first_known⟩
    · exact propext ⟨fun h => (second_not_known h).elim, nofun⟩
  ```
- The example of finding 1, in any BI `PROP`:
  ```lean
  def mutual (G : Bool → PROP) : Bool → PROP := fun c => G (!c)
  example : (emp : PROP) ⊢ Lattice.known mutual true :=
    Lattice.known_cofix_map (P := fun _ => emp) id (fun G _ hP c => hP (!c)) true
  ```

**Good.** 20 lines of proof for the documents' running example, with names the documents cite;
`second_not_known` is a one-line use of `known_consistent` that explains the definition better
than prose.

---

## 13. `Tests/Model/Foundations/StoredUpdate.lean` (210 lines)

**Purpose.** The file that is meant to show the two foundations together, with no program and
without the formula layer: a development of 32 declarations, general in the rank order. Claims
are `finish | copy N c`; a cell of rank `r` is an invariant at a label `cell c` (no native label)
whose body, read at a knowledge `G`, is the one-shot token and `□ G c`; the validity of a claim is
a masked update under `.rank (Rank.succ r)` at the decoder that reads the cells by `G` (mixed
variance); `update r := Lattice.known (valid r)`. Three facts are proved, numbered as in
`docs/consistent-knowledge.md` §2.1 (l. 494-515): (1) `update r` fits at `Rank.succ r`; (2) whoever
opens a cell runs the update it holds (`cell_run`, by `known_consistent`); (3) an update is put in
by a proof at every generated knowledge (`finish_update`, `copy_update`, by `known_intro`). A
closed instance ties the knot by allocating the cell from its own handle (`finish_run`) and
applies adequacy (`finish_adequate`). The docstring matches, except for its last clause (finding 2).

**Imports.** `Model.Inv.{Invariants,Soundness}`, `Model.Combined.KnownFits`,
`Model.Knowledge.BIKnowledge`, `Tests.Model.Ghost.OneShot`: both foundations, as R6 lists
("combined"); no `Model/Formula/`.

**Inventory.**

| line | kind | name | what it says | verdict | why |
|---|---|---|---|---|---|
| 28-32 | inductive | `Claim` | `finish` and `copy N c` | keep | |
| 35-37 | inductive | `CellU` | the labels: a cell per claim, no native label | keep | cited by `docs/two-foundations.md:183` as one of the families of labels |
| 40 | abbrev | `WProp I` | `IProp I OneShot (Over CellU RegF)` | keep | |
| 45 | abbrev | `cellInv N r c` | `invAt N r (CellU.cell c)` | keep | |
| 48-50 | def | `post r` | the postcondition of a claim | keep | |
| 52-56 | def | `cellInterp r G` | a cell of rank `r` holds `tokState ∗ □ G c`; cells of other ranks `True` | keep | the by-hand form of `Formula.Level.interp` (`Model/Formula/Syntax.lean:224`) |
| 59-60 | def | `valid r G c` | `fupd (.rank (Rank.succ r)) (dec (cellInterp r G)) ⊤ ⊤ (post r c)` | keep | the by-hand form of `Formula.updatesValidity` (`Model/Formula/Updates.lean:67`) |
| 63 | def | `update r` | `Lattice.known (valid r)` | keep | |
| 68-69, 71-72 | theorem | `cellInterp_cell`, `cellInterp_self` | unfolding lemmas | keep | |
| 76-77 | theorem | `fits_tokState` | the token fits at every rank | move | a fact about `Ghost/OneShot.lean`'s `tokState`; `Formula/UpdateWorld.lean:71` gets it from instance search (`HasRank.fits`) |
| 79-82 | theorem | `fits_post` | | keep | |
| 84-91 | theorem | `cellInterp_stratified` | stratified at a knowledge that fits at `Rank.succ r` | keep | |
| 93-96 | theorem | `fits_valid` | the validity preserves fitting at `Rank.succ r` | keep | pins `fits_fupd` under a hand-made `Stratified` |
| 98-99 | theorem | `fits_update` | `FitsAll (Rank.succ r) (update r)` | keep, **use** | the only user of `fits_known` (`Model/Combined/KnownFits.lean:46`) outside its file; see finding 1 |
| 101-102 | instance | `cellInterp_update_stratified` | the interpretation at what is known is stratified | keep, **use** | no declaration uses it (census) |
| 106-110, 112-115, 117-120 | theorem | `cellInv_acc`, `cellInv_alloc`, `cellInv_alloc_self` | `invAt_acc`, `invAt_alloc`, `invAt_alloc_self` with the body unfolded | keep | by-hand forms of `Level.inv_acc/inv_alloc/inv_alloc_self` (`Model/Formula/Invariants.lean:37-48`) |
| 124-130 | theorem | `cell_run_of` | if `∀ c, G c ⊢ valid r G c` then `cellInv N r c ⊢ valid r G c` | restate | the hypothesis is `Lattice.Consistent (valid r) G`; say so |
| 133-136 | theorem | `cell_run` | at what is known, with no hypothesis | keep | pins `known_consistent` in a logic |
| 140-148, 151-152 | theorem | `finish_valid`, `finish_update` | the claim `finish` is known from the handle of its cell | keep | pins `Lattice.known_intro` |
| 154-164, 167-169 | theorem | `copy_valid`, `copy_update` | the claim `copy N c` is known from the handle of a cell of `c`: `G c` is moved, not run | keep | the illustration of "may move a stored claim" |
| 174-185 | theorem | `finish_run` | `ownBase .pending ⊢ fupd … ⊤ ⊤ (ownBase .shot)` at the decoder of what is known | keep | the knot: `cellInv_alloc_self` + `finish_update` + `cell_run` |
| 187-188 | theorem | `finish_adequate` | a pure consequence of the shot token is true | keep | pins `fupd_soundness` at this world, rank zero |
| 193-194 | theorem | `update_valid_true` | `update r c ⊢ valid r (fun _ => True) c := Lattice.known_elim_true c` | remove or restate | restates the library lemma (it is that lemma's only user); see finding 2 |
| 198-200 | theorem | `fits_updateAt` | the same fitting at a cut `u` that fits | keep, use | the only user of `fits_knownAt` (`KnownFits.lean:60`) |
| 202-205 | theorem | `cell_runAt` | the cell runs at a cut | keep | the only test of `knownAt_consistent` in `Tests/Model/` |

**Is it a useful result?** Yes: `finish_run`/`finish_adequate` is a genuine result that neither
foundation gives alone, an invariant of rank `r` whose body holds an update that opens the
invariants of rank `r`, itself included, run by a client with no side condition, with adequacy.
It is the best single file to read to understand the package. Two reservations follow.

**Findings.**

1. **major (the combination theorem is proved and never used: sections 2, 3 and the closed
   instance do not depend on section 1).** `fits_update` (l. 98) has one user, the instance
   `cellInterp_update_stratified` (l. 101), and that instance has none (census:
   `StoredUpdate.cellInterp_update_stratified … users=0`; and by reading: `cell_run_of`,
   `cell_run`, `finish_valid`, `copy_valid`, `finish_run`, `finish_adequate`, `cell_runAt` take no
   `FitsAll`/`Stratified` hypothesis, and `invAt_acc`, `invAt_alloc`, `invAt_alloc_self`,
   `fupd_soundness` ask none: `Stratified`/`DecBelow` occur in `Model/Inv/` only in `Fits.lean`).
   So the run that the file is about uses knowledge and invariants at labels, and would compile
   with `Model.Combined.KnownFits` not imported, once l. 74-102 and 198-200 are deleted. The
   document tells it otherwise (`docs/consistent-knowledge.md:500-502`: "The validity preserves
   fitting at b, so what is known fits at b, **and** an invariant of rank r holds a stored
   update …"): in the Lean development storage by a label needs no fitting; fitting is what
   makes the decoder at what is known stratified, i.e. what gives the stored update a *rank*
   (`HasRank.fupd` needs `DecBelow`) and a second, native route of storage one rank up
   (`storable_and_fits_known`). The showcase of the combination should consume that. Smallest
   repair: after l. 102, an example that the instance is what rank inference needs,

   ```lean
   example : HasRank (fupd (.rank (Rank.succ r)) (dec (cellInterp r (update r))) ⊤ ⊤
       (ownBase .shot : WProp I)) (Rank.succ r) := inferInstance
   ```
   and, better, a world with native labels beside the cells (`WithNative CellU`) in which the
   update at what is known is stored natively by `invP` one rank up and run under the larger
   bound (the script of `Inv/Tower.lean:153-168`). Then the file shows what the fitting of what
   is known is *for*, and `docs/consistent-knowledge.md` §2.1 item 1 can say it.
2. **minor (a section and a docstring promise an impossibility; the file proves a
   restatement).** Module docstring, l. 13: "its own proof may move a stored claim but not run
   it"; section "## What cannot be had", l. 190-194:

   ```lean
   /-- A stored claim gives nothing to run: what is known is valid where every claim is `True`. -/
   theorem update_valid_true : update r c ⊢ valid r (fun _ => iprop(True)) c :=
     Lattice.known_elim_true c
   ```
   This is a derivable entailment, an instance of a library lemma, not a proof that something
   cannot be had. "May not run" is argued in prose (`docs/consistent-knowledge.md:506-511`,
   517-519) and proved only for the formula-layer version
   (`Limits.Model.UpdateLimit.not_storedUpdate_elim_generated`). Recommendation: prove the
   negative statement for this world too, in `Limits/Model/` (there is a generated knowledge `G`
   at which `cellInv N r .finish ⊢ valid r G .finish` holds but `G .finish ⊢ valid r G .finish`
   does not: `G := fun _ => True`), or retitle the section "Elimination at the top knowledge"
   and drop "but not run it" from the docstring.
3. **minor (two tellings of one theorem in `Tests/Model/`, neither mentions the other).** This
   file builds by hand what `Model/Formula/` now provides in general: `cellInterp` /
   `Level.interp`, `valid` / `updatesValidity`, `update` / `Theory.known`, `cellInv_*` /
   `Level.inv_*`, `cell_run` / `Theory.storedUpdate_elim`, `finish_update` /
   `Theory.storedUpdate_intro`; and its closed instance (pending token, cell allocated, token
   shot, adequacy) is told again through the library in
   `Tests/Model/Formula/UpdateWorld.lean:78-116` (`allocCell_known`, `allocCell_run`, the
   adequacy example). The by-hand version earns its place as the witness that `Model/Combined/`
   suffices without the formula layer, and it is the more general of the two (any rank order;
   `UpdateWorld` is at `Ordinal.{0}`). But a reader meets the same story twice (and twice more in
   `Tests/ProgramLogic/Knowledge/StoredTask.lean` and `Examples/StoredTask.lean`) with no
   pointer. Recommendation: one sentence in each docstring naming the other and saying what
   differs; consider moving this file out of `Tests/` (see C3).
4. **nit.** `cell_run_of (hG : ∀ c, G c ⊢ valid r G c)`: write the hypothesis as
   `Lattice.Consistent (valid r) G` (it is that, by unfolding), so that `cell_run` and
   `cell_runAt` read "at what is known" / "at a cut" *because these are consistent*.
5. **nit.** Section headers mix numbered and unnumbered ("## The setting", "## 1. It can be
   stored", "## Cells", "## 2. …", "## 3. …", "## The closed instance", "## What cannot be had",
   "## At a cut"); "Cells" interrupts the numbering.

**To verify with Lean.**
- Finding 1: the `example` above, placed after l. 102 (it needs `HasRank (ownBase .shot) _`,
  `HasRank.ownBase`, and `DecBelow.of_stratified` from the instance of l. 101).
- Finding 1, the independence claim: comment out l. 74-102 and l. 196-200 and the import of
  `Model.Combined.KnownFits`; the rest of the file should still compile.
- Finding 2: `theorem not_run_of_generated : ¬ ∀ G, Lattice.Generated (valid (I := I) r) G →
  ∀ c, G c ⊢ valid r G c`. Sketch: at `G := fun _ => True` (`Lattice.generated_true`) the
  hypothesis gives `True ⊢ fupd … ⊤ ⊤ (ownBase .shot)`; frame `ownBase .pending` around it
  (`fupd_frame_left`), then `ownBase .pending ∗ ownBase .shot ⊢ False` by validity
  (`OneShot.not_valid_pending_op_shot`), and `fupd_soundness (b := .pending)` concludes `False`.
  This is the analogue of `Limits.Model.UpdateLimit.not_storedUpdate_elim_generated`, whose own
  proof is one line because its world has a claim with postcondition `False`.

**Good.** The construction is small, complete and closed; every step of
`docs/consistent-knowledge.md` §2.1 has a named theorem; the knot is tied by
`invAt_alloc_self`, with no coinduction and no later, which is the point of the package.

---

## 14. `Tests/Model/Knowledge/Strata.lean` (44 lines)

**Purpose.** The only test of `Extensions/Model/Knowledge/Strata.lean` (`knownStrat`: knowledge
along a well-founded order, each stratum reading the strata below exactly and itself robustly),
and through it of `Extensions/Model/Knowledge/Robust.lean` (`knownAmong_generated`). Two strata
(`Bool`, `false` below `true`), knowledges `Nat → Prop`; the lower validity is the constant
`(· = 0)`, the upper one is `fun n => lower n ∧ ¬G (n + 1)`. It imports the extension only: no
rank, as the import table says. It is the only file of `Tests/Model/Knowledge/`, and it tests an
extension: the core `Model/Knowledge/` is tested in `Foundations/TwoClaims.lean` and, for the cut,
in `Foundations/StoredUpdate.lean` (see C4).

**Inventory.**

| line | kind | name | what it says | verdict | why |
|---|---|---|---|---|---|
| 18 | def | `Below` | `s = false ∧ r = true` | keep or specialize | a hand-made order on `Bool`; with `Nat` and `<` (`Nat.lt_wfRel.wf`) l. 18-23 disappear |
| 20, 22-23 | theorem | `acc_false`, `below_wf` | the order is well founded | keep | needed by `knownStrat` |
| 26-28 | def | `valid` | the validity of each stratum, by cases, with the dependent `lower` | keep | shows how a client writes the dependent argument: the useful part of the file |
| 31-32 | abbrev | `Known` | `knownStrat below_wf (fun r lower => Generated (valid r lower)) valid` | keep | |
| 34-35 | theorem | `upper_eq` | `Known true = known (valid true fun s _ => Known s)` | keep | `knownStrat_eq` then `knownAmong_generated`, at an instance: restates the library |
| 37-39 | theorem | `upper_zero` | `Known true n → n = 0` | **restate** | true, but its hypothesis never holds; see finding 1 |

**Findings.**

1. **major (the headline theorem is vacuous: the upper knowledge is empty, and the docstring
   says "it holds only `0`").** l. 7-9: "the upper validity refers negatively to itself: the
   upper knowledge is what is known for its validity at the lower one (`upper_eq`), and it holds
   only `0` (`upper_zero`)". A reader takes this as: `0` is known above and nothing else. In
   fact nothing is known above. By `upper_eq`, `Known true = known V` with
   `V G = fun n => Known false n ∧ ¬G (n + 1)`. The top knowledge is generated
   (`Lattice.generated_top`, `Model/Knowledge/Knowledge.lean:56`), so
   `known V ≤ V ⊤` (`Generated.known_le_apply`, l. 46), and `V ⊤ n = (Known false n ∧ ¬True)` is
   false for every `n`. Hence `∀ n, ¬Known true n`, and `upper_zero` holds because its
   hypothesis is contradictory. Three consequences:
   - the statement that the documents cite as "the test" of strata
     (`docs/two-foundations.md:435-436`, `docs/consistent-knowledge.md:1160`) pins less than
     the exact value, and the exact value is easier to state;
   - the proof (l. 38-39) uses consistency at the two strata and only the first conjunct
     (`.1`): the negative self-reference `¬G (n + 1)`, announced as the point of the example, is
     used by neither theorem, and the file would compile unchanged with `valid true lower G :=
     lower false ⟨rfl, rfl⟩`;
   - "reads the strata below exactly" is not tested either: `upper_zero` needs only
     `Known true ≤ Known false ≤ (· = 0)`, which also holds if `knownStrat` were `fun _ => ⊥`.
     Nothing in the file would fail if the definition of `knownStrat` were wrong in a way that
     keeps it consistent.

   Recommendation: state the two values, and choose a validity where both halves of the
   sentence "below exactly, itself robustly" are visible. A candidate (to check with Lean):

   ```lean
   def valid : (r : Bool) → (∀ s, Below s r → Nat → Prop) → (Nat → Prop) → Nat → Prop
     | false, _, _ => fun n => n = 0
     | true, lower, G => fun n => (n = 1 ∧ ¬lower false ⟨rfl, rfl⟩ 1) ∨ (n = 2 ∧ ¬G 3)

   theorem lower_eq : Known false = fun n => n = 0
   theorem upper_eq' : Known true = fun n => n = 1
   ```
   `1` is known above because it is *not* known below (a negative reading of a lower stratum is
   exact), and `2` is not known although `3` is not, because its validity is negative in its own
   stratum and must hold at every generated knowledge above (at `⊤`). With the present validity
   the honest statements are `Known false = (· = 0)` and `Known true = fun _ => False`, and the
   docstring should say "the upper knowledge is empty: a claim that is negative in its own
   stratum is not known".
2. **minor (the second main statement of the extension has no test and no user).**
   `Extensions/Model/Knowledge/Strata.lean:12-13` lists `eq_knownStrat_of_const` ("if no
   stratum reads itself, it is the only solution of the recursion on the strata") as a main
   statement; the census gives it no user, and `knownStrat_eq_of_const`, `knownAmong_const`
   only that chain (grep `knownStrat\|knownAmong` over `NoStepIndex`: this test and the two
   extension files). A six-line test would show what it is for, e.g. over `Nat` with `<`:
   `V₀ 0 _ = True`, `V₀ (r + 1) below = ¬below r (Nat.lt_succ_self r)`, and
   `eq_knownStrat_of_const` identifies the knowledge with `fun r => r % 2 = 0`: a definition by
   well-founded recursion with a negative reference, recovered as knowledge.
3. **nit.** `Bool` as the type of strata and `Below` with `acc_false`/`below_wf` (l. 18-23)
   are six lines of scaffolding for a two-element order; `Nat` with `<` needs none and reads as
   "strata" (cf. `TwoClaims.lean`, finding 3 of §12: `Bool` as a type of claims).

**To verify with Lean.**
- Finding 1 (the upper knowledge is empty), in the namespace of the file:

  ```lean
  example (n : Nat) : ¬Known true n := by
    intro h
    rw [upper_eq] at h
    exact (set_le_iff.mp
      (generated_top (V := valid true fun s _ => Known s)).known_le_apply n h).2
      (set_le_iff.mp (le_top fun _ : Nat => True) (n + 1) trivial)
  ```
- Finding 1 (the negative part is unused): replace l. 28 by
  `| true, lower, _ => fun n => lower false ⟨rfl, rfl⟩ n` and adjust `.1` at l. 39; the file
  should compile.
- The candidate validity and its two equalities.

**Good.** The file shows the one thing a client of `knownStrat` must learn, how to write a
validity by cases on the stratum with the knowledge of the strata below as a dependent argument;
and `upper_eq` shows that with the generated class the stratum's knowledge is `known` of §1.2.

---

## 15. `Tests/Model/Formula/TruthLibrary.lean` (67 lines)

**Purpose.** Not a test (it has no `example`): the smallest possible library of claims over the
formula layer, written as a third party would write one. The fragment `truth` has one operation
with one child; the claim "the child is true" is valid at a knowledge `G` where the child reads
at `G`; `truth_intro`/`truth_elim` are the two rules. Everything is general in the rank order,
the signatures, the base and the ghost state. The docstring is accurate. Two roles:
- a fixture: `Formula/SmallWorlds.lean` (l. 120-149) and `Formula/ThirdParty.lean` (l. 59-122)
  install it;
- the documented template: `docs/two-foundations.md:1092-1162` ("Adding a library of claims …
  The worked case is a third party's library (`Tests/Model/Formula/TruthLibrary.lean`)")
  reproduces the file and explains it in six steps, citing `Tests.Model.Formula.TruthLibrary.*`
  nine times, and again in the table at l. 1317.

**Inventory.**

| line | kind | name | what it says | verdict | why |
|---|---|---|---|---|---|
| 22-24 | inductive | `TruthOp : Type x` | one operation, in every universe | keep | its own type, so that the fragment is told apart (as the document says, step 1) |
| 27 | abbrev | `truth` | the fragment: one child at every carrier | keep | |
| 33-34 | def | `truthValidity L` | valid at `G` iff the child reads at `G` | keep | |
| 36-38 | theorem | `truthValidity_preservesFits` | by `Level.fits_eval` | keep, complete | see finding 1 |
| 41-42 | abbrev | `Truth T` | `ValidityIn T (truthValidity L)` | keep | same form as `Updates T` (`Model/Formula/Updates.lean:84`) |
| 45 | abbrev | `truthClaim p` | the local claim of a code | keep | |
| 48-49 | abbrev | `truthCode p` | its ask, `Code.ofClaim` through the coercion | keep | |
| 53-58 | theorem | `truth_intro` | `(∀ G generated, R ⊢ p.pred G) → R ⊢ T.known (truthClaim p)` | keep | pins `Theory.known_inject_intro` and `Code.read`; one user (`ThirdParty.lean:122`) |
| 60-62 | theorem | `truth_elim` | `T.known (truthClaim p) ⊢ p.pred T.known` | keep | pins `Theory.known_inject_elim`; three users |

**Findings.**

1. **minor (the documented template is two declarations short of what the package's own
   libraries declare, so its clients cannot use sums).** A library of the package declares, after
   the proof of fitting, a class instance and its validity (`Model/Formula/Updates.lean:75-80`):

   ```lean
   instance updatesValidity_preservesFitsAll (L : Level S A B GF r) :
       (updatesValidity L).PreservesFitsAll := ⟨updatesValidity_preservesFits L⟩
   instance updates_validityFor (L : Level S A B GF r) : ValidityFor updates L (updatesValidity L) := ⟨⟩
   ```
   (likewise `ProgramLogic/Formula/TotalCalls.lean:156,172`, and the three test libraries of
   `Sums.lean:69-85`). These are what `Validities.PreservesFitsAll.single` and
   `ValiditiesFor.single` (`Model/Formula/Sum.lean:164,224`) search for; without them a world
   that is a sum of signatures (`⊕ₛ`, `Theory.declared`) cannot install the library by instance
   search. `TruthLibrary` stops at the theorem (l. 36-38), the six steps of the document stop
   there too, and both clients of `truth` write the slot type, the two tables and the fitting
   by cases, by hand (`SmallWorlds.lean:93-127`, `ThirdParty.lean:52-93`), although
   `docs/two-foundations.md:1219-1224` says of sums that such a world "writes none of these
   lines". Recommendation: add the two instances (`truthValidity_preservesFitsAll`,
   `truth_validityFor`), add them to the steps of the document, and let one of the two clients
   be a sum (`asks := Signature.single updates ⊕ₛ Signature.single truth`, `Theory.declared L`),
   which also tests that a third party's library composes with a library of the package by
   search. (To verify with Lean.)
2. **minor (placement).** A file with no test that the main document presents as the worked
   case is an example or a library, not a test. See C2. If it stays here, say "fixture" in the
   docstring and name the two files that use it.
3. **nit (two styles for one thing).** The template writes the injection as a coercion
   (`T.known (truthClaim p)`, `Code.ofClaim (truthClaim p)`; the instance is
   `Model/Formula/Syntax.lean:88`), the library writes it out every time
   (`T.known (Claim.inject (Code.storedUpdateClaim E₁ E₂ p))`, 61 occurrences of
   `known (Claim.inject` in `Model/`, `ProgramLogic/`, `Extensions/`, `HeapLang/Sig/`). A third
   party who copies the template and then reads `Updates.lean` sees two idioms. Choose one; if the
   coercion is the recommended form, the library's rules should use it.
4. **nit.** `TruthLibrary.lean` is "a third party's library"; `ThirdParty.lean` (§19) is a
   world that installs it beside the stored updates and contains no library. The names suggest
   the opposite. Rename the second (`TwoLibraries.lean`) or the first.

**To verify with Lean.**
- Finding 1: after l. 38,

  ```lean
  instance truthValidity_preservesFitsAll (L : Level S A B GF r) :
      (truthValidity L).PreservesFitsAll := ⟨truthValidity_preservesFits L⟩
  instance truth_validityFor (L : Level S A B GF r) : ValidityFor truth L (truthValidity L) := ⟨⟩
  ```
  and, in `ThirdParty.lean`, with `asks := Signature.single updates ⊕ₛ Signature.single truth`
  and `L : Level nodes asks Unit GF (0 : Ordinal.{0})`:
  `example : Updates (Theory.declared L) := inferInstance`,
  `example : Truth (Theory.declared L) := inferInstance`,
  `example : (Theory.declared L).PreservesFits := inferInstance`.

**Good.** Nine declarations, each one of the six steps a library author takes, fully general,
with proofs of two and three lines: this is the clearest statement in the package of what a
library of claims is.

---

## 16. `Tests/Model/Formula/SmallWorlds.lean` (181 lines)

**Purpose.** Four groups of small tests of `Model/Formula/` with no program, as the docstring
says: (1) instance search and universe unification at signatures with no slot and one slot
(l. 24-48); (2) the injections of a fragment installed at two slots (l. 50-82); (3) a toy theory,
general in the rank order, with the library `truth` of `TruthLibrary.lean` beside claims of pure
facts (l. 84-161); (4) quantifiers over data in `Type` at a level of any universe (l. 163-176).
No document cites the file. Its 21 `example`s are all `rfl`, `inferInstance` or a one-line term.

**Inventory.**

| line | kind | name | what it says | verdict | why |
|---|---|---|---|---|---|
| 27 | abbrev | `noSlots` | the signature with no slot | remove | it is `Signature.none` (`Model/Formula/Sum.lean:45`), in scope here through `Binders`; a third copy is `ThirdParty.lean:67` |
| 29, 31-32 | example | `NativeLabel (Form S noSlots)`, `InvIn (Over (Form S noSlots) RegF) (Form S noSlots)` | found by search at every signature universe | keep | pins `Form.nativeLabel` and that the formulas are a family of labels for `Over` |
| 35-36 | abbrev | `bigFrag` | a fragment in `Type 1` whose operation holds a `Bound Ordinal.{0}` | keep | shows that operations may hold data of the tower |
| 39 | abbrev | `bigAsks` | one slot with `bigFrag` | specialize | it is `Signature.single bigFrag` |
| 42 | abbrev | `BigGF` | the invariants over these formulas | keep | |
| 44, 46 | example | the same two instances at concrete universes | keep | a universe check; repeats l. 29-32 at an instance |
| 48 | example | `Level noSlots bigAsks Unit BigGF 0 := Level.ground nofun` | a level exists with no algebra | keep | inhabits `Level` at a concrete world |
| 55, 58, 61 | abbrev | `flag`, `twice`, `flagAt b` | one fragment at two slots, the installation passed by hand | keep | `flag` is defined again at `Sums.lean:237` |
| 65-66, 68-70 | example | `Claim.inject a = ⟨b, a⟩`, `Form.put ⟨⟩ kids = .node b ⟨⟩ kids`, by `rfl` | keep | pins that the transport in `inject`/`put` computes at an installation `⟨b, rfl⟩`: what every dispatch law by `rfl` rests on |
| 72-75 | example | equal injections have equal children | remove or keep | `Claim.inject_injective` under a `congrArg`: restates the lemma |
| 78-80 | example | two installations of one fragment give distinct claims | keep | the only use of `Claim.inject_ne` (`Model/Formula/Syntax.lean:103`) in the package |
| 90 | abbrev | `factFrag` | `⟨ULift Prop, fun _ _ => PEmpty⟩` | merge | the library `facts` of `Sums.lean:32-45` again; see finding 2 |
| 93-97, 100 | inductive, abbrev | `ToySlot`, `toyAsks` | two slots by hand | keep | one by-hand table is worth having; `ThirdParty.lean` is a second |
| 102, 104 | instance | (anonymous) `FragmentIn truth toyAsks`, `FragmentIn factFrag toyAsks` | | keep | |
| 111-112 | def | `factValidity` | a fact is valid when it holds | merge | `Sums.factsValidity` |
| 115-118 | def | `toyTheory` | the table of validities | keep | |
| 120, 122, 124-127 | instance | (anonymous) `Truth`, `ValidityIn`, `PreservesFits` | | keep | |
| 130 | abbrev | `factCode φ` | `Code.ask ⟨φ⟩ nofun` | merge | `Sums.factCode`; these two are the only uses of `Code.ask` in the package |
| 135-137, 139-141 | example | the dispatch laws by `rfl` | keep | pins `Theory.valid` at an injected claim |
| 144-145 | example | a true fact is known from nothing | keep | pins `Theory.known_inject_intro` |
| 148-149 | example | a known claim that the claim of a fact is true gives the fact | keep | nesting across two libraries: `truth_elim` then `known_inject_elim` |
| 151, 154 | example | `Stratified (L.interp (toyTheory L).known)`, `DecBelow (L.dec …) (Rank.succ r)` | keep | pins the instance `Theory.interp_known_stratified` at every rank order |
| 159-161 | example | l. 151 at `Ordinal.{0}` | keep | universe check |
| 171-174 | example | `(forallData fun n => existsData fun m => pure (n < m)).pred G = iprop(∀ n, ∃ m, ⌜n < m⌝)` by `rfl` | keep, document | pins that `Code.existsData`/`forallData` elaborate at `Level.{u+1,u}` with data in `Type`; see finding 4 |

**Findings.**

1. **minor (no formula world at a rank order other than the ordinals; a sentence of the
   document about such a world has no test).** Every concrete level of
   `Tests/Model/Formula/` is at `(0 : Ordinal.{0})` (12 occurrences; none of the five files
   imports `Tests/Model/Ranks/Naturals.lean`, whose importers are `Inv/Tower`, `Ghost/Worlds`,
   `Ranks/RankInference`). The general sections (here l. 106-154, `TruthLibrary`, `Sums`
   l. 50-108) are stated over `[Rank I]` and instantiated only at the ordinals.
   `docs/two-foundations.md:1333-1335` says: "The type codes put a type of data one universe
   below the carrier, so a world at the ranks `Nat` (`Tests/Model/Ranks/Naturals.lean`), a tower
   in `Type`, gives its own type codes to `Connectives`". The constraint is real
   (`Model/Formula/Binders.lean:64`: `{I : Type (max d e + 1)}`, so `Ty`, `Code.existsData`,
   `Code.forallData`, `HasCode.exists` do not apply at `I := Nat`), but no file gives "its own
   type codes" at `Nat`, and no level at `Nat` exists. Recommendation: one example here, a level
   at `(0 : Nat)` with `connectives El` for a two-line `El` and one quantified code; or reword
   the sentence so that it does not point to a test. See C1.
2. **minor (the library of pure facts is written twice, and this copy breaks the convention
   that the package states).** `factFrag`/`factValidity`/`factCode` (l. 90, 111-112, 130) and
   `FactOp`/`facts`/`factsValidity`/`factCode` (`Sums.lean:32-34, 45, 60-61, 97-98`) are one
   library. The copy here takes `ULift Prop` as its operation type; `Model/Formula/Sum.lean:33-35`
   says "a library gives its fragment an operation type of its own, so that no other library
   shares its slot", and `docs/two-foundations.md:1126-1129` repeats it. It works here because
   the installation is given by hand. Recommendation: one fixture file with the small libraries
   (`truth`, `facts`, `guard`, `refutations`), used by `SmallWorlds`, `Sums` and `ThirdParty`.
3. **nit.** l. 153: "Rank inference sees through the decoder of what is known" stands over a
   `DecBelow` instance. The rank inference that consumes it is tested at
   `UpdateWorld.lean:64-66` (`HasRank (L.fupdAt (theory L).known E₁ E₂ P) (Rank.succ 0)`); say
   "the decoder of what is known fits below `Rank.succ r`".
4. **nit.** l. 171-174 holds by `rfl` whatever the quantifiers are, because the meaning of
   `Code.existsData` is the stated one (`Code.stated`, `Model/Formula/Binders.lean:87-90`). What
   the example pins is that the term elaborates with `d := u`, `e := 0`. Say so in its
   docstring ("elaborates, with the meaning as written"), so that a reader does not take the
   `rfl` for a check of the meaning.

**To verify with Lean.**
- Finding 1: a level at `Nat`, after `import NoStepIndex.Tests.Model.Ranks.Naturals`:
  `abbrev El0 : Type → Unit → Type := fun _ _ => Nat`,
  `example (L : Level (Signature.single (connectives El0)) Signature.none Unit GF0 (0 : Nat))
  [Connectives L El0] (G : L.Know) : (Code.exists () fun n => Code.pure (L := L) (n = n)).pred G
  = iprop(∃ n : Nat, ⌜n = n⌝) := rfl` for a suitable `GF0 : Type → Type`.
- Row l. 27: replace `noSlots` by `Signature.none` throughout; the file should compile.

**Good.** The injection tests (l. 65-80) and the dispatch laws by `rfl` (l. 135-141) pin exactly
the computations that every world relies on, in the smallest setting; the toy theory is general
in the rank order and shows two libraries nesting in eight lines.

---

## 17. `Tests/Model/Formula/Sums.lean` (248 lines)

**Purpose.** The test of `Model/Formula/Sum.lean`: three one-fragment libraries (a node `guard`,
two kinds of claims `facts` and `refutations`), written generally and declaring their algebra and
validities; a world at `Ordinal.{0}` whose signatures are sums; then what instance search finds
there (slots, algebras, validities, fitting, stratification), the laws by `rfl`, the same world
obtained from the signatures alone (`Level.declared`, `Theory.declared`), and the edge cases (one
part, no part, one fragment in both parts). The docstring says the same, except that it counts
"two small libraries" (also the header l. 24) where the file has three fragments, three operation
types and three declarations, and `Model/Formula/Sum.lean:194` speaks of "the library of the
fragment `F`".

**Role besides testing.** `Tests/Interface/Extended.lean:6,26,84-102` imports this file for
`facts` and `factsValidity` (its `factSig`). `docs/two-foundations.md:1224` cites the file for
`Level.declared`/`Theory.declared`.

**Inventory.**

| line | kind | name | what it says | verdict | why |
|---|---|---|---|---|---|
| 27-39 | structure | `GuardOp`, `FactOp`, `RefutationOp` | an operation type per library, each holding a fact | keep | the convention of `Sum.lean:33-35`, followed |
| 42, 45, 48 | abbrev | `guard`, `facts`, `refutations` | a node with one child; two fragments of asks with none | move | to a fixture file (C2): `facts` is used by `Tests/Interface/Extended.lean` and re-made in `SmallWorlds.lean:90` |
| 55-57 | def | `guardAlgebra` | `⌜φ⌝ → child` | keep | the only algebra written by a user in `Tests/Model/`; `Examples/RecursiveMailbox.lean:55` is the other in the package |
| 60-61, 64-65 | def | `factsValidity`, `refutationsValidity` | valid when the fact holds / does not | move | with the fragments |
| 69-85 | instance | `guard_algebraFor`, `facts_validityFor`, `refutations_validityFor`, `factsValidity_preservesFitsAll`, `refutationsValidity_preservesFitsAll` | what each library declares | keep | the declarations that `TruthLibrary.lean` lacks (§15, finding 1) |
| 92-94, 97-98 | abbrev | `guardCode`, `factCode` | the codes | keep | `factCode` is the second definition of that name (`SmallWorlds.lean:130`) |
| 102-108 | theorem | `guard_fact` | a known fact discharges a guard by it, at every level and theory | keep | a lemma across a library of nodes and one of claims; used once (l. 193) |
| 115 | abbrev | `El` | `Ty.El` with no added constructor | keep | |
| 118-138 | abbrev | `nodes`, `asks`, `GF`, `algebras`, `level`, `theory` | the world, written as sums | keep | names shared with `UpdateWorld` and `ThirdParty` (C5) |
| 143-146 | example | the slot of each fragment, by `rfl` | keep | pins `FragmentIn.left/right/single` and that `⊕ₛ` associates to the right |
| 149-152 | example | the algebras at the level, `Handles level` | keep | pins `Level.ground_algebraIn`, `AlgebraOf.single/left/right` |
| 155 | instance | (anonymous) `Connectives level El := ⟨inferInstance⟩` | keep | the documented one line (`Connectives.lean:88-90`) |
| 158-162 | example | the validities in the theory, its fitting, `Stratified`, `DecBelow` | keep | pins `ValidityOf.*`, `Validities.theory_validityIn`, `Validities.PreservesFitsAll.sum`, `theory_preservesFits` |
| 165-166 | example | the level of rank `1` above what the theory knows installs the algebras | move | the only uses of `Level.above_algebraIn` (`Extensions/Model/Formula/Above.lean:91`); see finding 3 |
| 174-176 | example | the reduction law of a guard, by `rfl` | keep | pins that `Level.eval` computes through `Level.ground` and a sum of algebras |
| 179-183 | example | the dispatch laws of the two slots, by `rfl` | keep | |
| 186-187 | example | a true fact is known from nothing | remove | the same statement and proof as `SmallWorlds.lean:144-145` |
| 190-193 | example | `guard_fact` over `p.inv N` gives `p.handle N` | keep | pins the stated meaning of `Code.inv` |
| 200-204 | abbrev | `declaredLevel`, `declaredTheory` | the world from its signatures alone | keep | with l. 233 the only uses of `Level.declared` and `Theory.declared` in the package |
| 207 | example | `declaredLevel = level := rfl` | keep | the decisive test: the search writes the family that the user wrote |
| 209-214 | example, instance | the instances again at the declared level and theory | merge | see finding 1 |
| 219-225 | example | one part: `Validities.single` installs and fits | keep | |
| 228-230, 232-234 | example | a part with no fragment; a theory of no ask preserves fitting | keep | pins `AlgebrasFor.none`, `ValiditiesFor.none`, `PreservesFitsAll.none` |
| 237 | abbrev | `flag` | one operation, one child | merge | the same definition as `SmallWorlds.lean:55` |
| 240-243 | example | a fragment in both parts is found in the right one | keep | pins the priority that `Sum.lean:33-35` documents |

**Findings.**

1. **minor (the checks at the declared world are satisfied by the hand-written one).**
   `declaredLevel` is an abbreviation that unfolds to `Level.ground` of the family that the
   search wrote, and l. 207 proves by `rfl` that it is `level`. So l. 209-214 repeat l. 149-161 on
   a term that is reducibly the same, and they pass through the earlier instances: the census
   lists the instance of l. 155 (`Connectives level El`) as used by exactly one declaration, the
   instance of l. 211 (`Connectives declaredLevel El`), and lists that one as used by nothing.
   So l. 211 does not show that "the connectives take one line" at a declared level; it shows
   that the first line already covers it. What the declared world needs beyond l. 207 is one
   statement about the theory, which the file does not have:

   ```lean
   example : declaredTheory = theory := rfl
   ```
   Recommendation: keep l. 200-207, add this equality, delete l. 209-214; or put the declared
   world in a section of its own, before the hand-written one, so that its instances are found
   with nothing else in scope. (To verify with Lean.)
2. **minor (`Level.declared` and `Theory.declared` have no client).** A search over
   `no-step-index/NoStepIndex` for `\.declared\b` finds only this file (l. 201, 204, 233). The
   interface uses the classes directly, with the families as implicit arguments
   (`HeapLang/Sig/Standard.lean:26-38`, `heapSig`). So the two abbreviations
   (`Model/Formula/Sum.lean:236-245`) exist for this test and for the sentence of
   `docs/two-foundations.md:1222-1224`. They are a reasonable user-facing form for a world with
   no program logic; say in `Sum.lean` who is meant to use them, or remove them and let this
   file state the test with the classes (`example : AlgebrasFor nodes nodes asks Unit GF 0
   (algebras 0) := inferInstance`). For the lead's section on `Model/Formula/`.
3. **minor (a test of `Model/` that imports an extension for two lines, and is itself imported
   by a test of the interface).** l. 5 imports `Extensions.Model.Formula.Above` for l. 164-166
   only. Because `Tests/Interface/Extended.lean` imports this file for `facts`, a test of the
   interface depends on an extension of the model that it does not use. The other parts of
   `Above.lean` are tested in `Tests/ProgramLogic/Formula/{ImportReader,NativeLeaves,Ambient}`.
   Recommendation: move l. 164-166 to the test that builds a level above
   (`Tests/ProgramLogic/Formula/NativeLeaves.lean:138`), and the three libraries to a fixture
   file; then this file imports `Model/Formula/` only and nothing imports it.
4. **nit.** "Two small libraries" (l. 10, 24): three. The second sentence of the docstring joins
   two facts with a colon as if one explained the other ("Each library has an operation type of
   its own: a fragment in both parts is found in the right one"); the first is why two
   libraries never share a slot, the second is what happens when one fragment is given twice.
5. **nit (no negative case).** What a user sees when a library has not declared its validity
   (`ValiditiesFor` not found: the case of `TruthLibrary`), or when two libraries share an
   operation type (the case of `SmallWorlds.factFrag` beside another `⟨ULift Prop, …⟩`), is not
   shown. One `#guard_msgs` block for the first would document the failure; see C4.

**To verify with Lean.**
- Finding 1: `example : declaredTheory = theory := rfl`; and, with l. 211 deleted,
  `example : Connectives declaredLevel El := inferInstance`.
- Finding 5: `#guard_msgs in example (L : Level nodes (Signature.single TruthLibrary.truth) Unit
  GF' (0 : Ordinal.{0})) : Theory L := Theory.declared L` (expected: failure to synthesize
  `ValiditiesFor`), to record the message.

**Good.** The slots by `rfl`, `declaredLevel = level := rfl` and the right-part priority are
sharp tests: each would fail if the instance design changed. The three libraries follow every
convention the package states, in 60 general lines, and `guard_fact` shows a lemma that spans a
library of nodes and a library of claims without either knowing the other.

---

## 18. `Tests/Model/Formula/UpdateWorld.lean` (121 lines)

**Purpose.** The smallest world with the library of stored updates
(`Model/Formula/Updates.lean`): nodes are the handles, asks are the stored updates, the base is
the one-shot token, the rank order is `Ordinal.{0}`. It checks that the installation and the
fitting are found, that the dispatch law holds by `rfl`, that a masked update at the decoder of
what is known has a rank; then a story with a real resource (from the pending token, a stored
update that allocates the invariant of the token is known; it runs; the invariant is opened and
the token shot), a rule of consequence, and adequacy at a ground level. The docstring says the
same ("an invariant of the pending token" is the invariant of `tokState`, pending or shot,
allocated from the pending token).

**Role besides testing.** It is the world of `Limits/Model/UpdateLimit.lean` (l. 3, 68-87: `nodes`,
`asks`, `GF`, `theory`) and of the first section of `ThirdParty.lean` (l. 37-47: `allocCell`,
`cell`, `theory`); it takes the token from `Tests/Model/Ghost/OneShot.lean`.
`docs/two-foundations.md:1070-1073` cites `allocCell_known` and `allocCell_run` ("A stored update
is allocated from a real resource and run, the invariant it allocates opened") and l. 1525 the
file ("the theory of the stored updates alone").

**Inventory.**

| line | kind | name | what it says | verdict | why |
|---|---|---|---|---|---|
| 27, 30, 33, 36 | abbrev | `nodes`, `asks`, `GF`, `WProp` | the world | keep | names shared with `Sums`, `ThirdParty`, `StoredUpdate`, `Saved` (C5) |
| 41 | abbrev | `theory L` | `(Validities.single (updatesValidity L)).theory` | keep | |
| 44, 46 | example | `Updates (theory L)`, `(theory L).PreservesFits` | found | keep | pins `ValidityOf.single`, `Validities.theory_validityIn`, `updatesValidity_preservesFitsAll`, `theory_preservesFits` |
| 51-52 | example | what is known, restricted to the local claims, is `Lattice.known (updatesValidity L).onLocal` | keep | `Theory.restrictLocal_known` at an instance: pins that `Subsingleton asks.Slot` is found; the lemma's other user is `ProgramLogic/Formula/CallsAlone.lean:71` |
| 55-58 | example | the dispatch law by `rfl` | keep | the statement of `Theory.valid_storedUpdate` (`Updates.lean:92`), proved without it; see finding 4 |
| 61 | example | `DecBelow (L.dec (theory L).known) (Rank.succ 0)` | merge | third copy of this check with this comment (`SmallWorlds.lean:153-154`, `ThirdParty.lean:97-98`); implied by l. 64-66 |
| 64-66 | example | `HasRank (L.fupdAt (theory L).known E₁ E₂ P) (Rank.succ 0)` | keep | the one test in `Tests/Model/Formula/` of rank inference through the decoder of what is known (`HasRank.fupd`) |
| 71 | abbrev | `cell` | the native code of `tokState` | keep | |
| 76 | def | `allocCell N` | `Code.storedUpdate ⊤ ⊤ (cell.inv N)` | keep | |
| 78-80 | theorem | `allocCell_known` | `ownBase pending ⊢ (allocCell N).pred known` | keep | pins `Theory.storedUpdate_intro`, `Code.handle_alloc` |
| 82-93 | theorem | `allocCell_run` | `ownBase pending ⊢ L.fupdAt known ⊤ ⊤ (ownBase shot)` | restate | see finding 1 |
| 96-103 | example | consequence: `R ∗ storedUpdate E₁ E₂ p ⊢ storedUpdate E₁ E₃ q` if `R ∗ p ⊢ fupd E₂ E₃ q` at every generated knowledge | generalize, move | a rule of the library, anonymous and at one world; see finding 2 |
| 108-109 | abbrev | `level` | `Level.ground fun _ => handlesAlgebra` | specialize | finding 5 |
| 111 | instance | (anonymous) `Handles level := ⟨rfl⟩` | | specialize | finding 5 |
| 114-116 | example | adequacy: a pure consequence of the shot token is true | keep | `fupd_soundness` through a formula world, end to end |

**Findings.**

1. **minor (the stored update of the story is never stored; no test of the library stores
   one).** `allocCell_run` (l. 86) composes the introduction with the elimination,

   ```lean
   imod (allocCell_known N).trans ((theory L).storedUpdate_elim _ _ _) $$ Hp with #Hinv
   ```
   which is the premise of the introduction at the knowledge `(theory L).known`:
   `or_intro_l.trans (cell.handle_alloc (theory L).known N)` proves the same line with no claim.
   So the theorem pins that elimination after introduction gives back the premise, which is a
   sound check of the two rules, but nothing is kept as a claim between two parties. Across the
   package, a search for `storedUpdate` finds introductions followed by eliminations
   (`UpdateWorld`, `ThirdParty`, `Limits/Model/UpdateLimit.lean`, `Tests/Interface/Saved.lean:66-76`)
   and one update returned in the postcondition of a known call
   (`Tests/ProgramLogic/Formula/Integration.lean:52-58, 80-83, 112`); no code of a stored update
   is put under a handle. The use that gives the library its name, "an invariant of rank r
   holds a stored update that opens the invariants of rank r, that one included"
   (`docs/consistent-knowledge.md:500-502`), is proved only by hand, in
   `Foundations/StoredUpdate.lean` (`finish_run`), without the library. And the rule that ties
   that knot for codes, `Code.handle_alloc_self` (`Model/Formula/Invariants.lean:82`), has no test
   in `Tests/Model/` (its one direct user is `Sig.inv_alloc_self`,
   `HeapLang/Sig/Invariants.lean:45`, which Landin's knot uses, with a program).
   Recommendation: state `finish_run` through the library
   here: nodes `handles ⊕ₛ connectives`, the cell `p := tokState ∗ □ (stored update ⊤ ⊤ of the
   shot token)`, allocated from its own handle by `p.handle_alloc_self`, run by whoever opens
   it with `storedUpdate_elim`. Then this file and `Foundations/StoredUpdate.lean` prove one
   statement twice, by hand and through the library, and each can say so (§13, finding 3).
2. **minor (two derived rules of the library live in tests, one anonymous, both at fixed
   universes).** The example of l. 96-103 is a rule of consequence for stored updates. Its proof
   uses `storedUpdate_intro`, `Generated.storedUpdate_le_valid`, `fupd_frame_left`, `fupd_elim`:
   nothing of this world. It is the only use of `Theory.Generated.storedUpdate_le_valid`
   (`Updates.lean:116`) in the package, that is, the only evidence of what the rule "at a
   generated knowledge" is for. `ThirdParty.storedUpdate_seq` (§19) is the second such rule.
   Recommendation: state both in `Model/Formula/Updates.lean`, over the variables of that file
   (every rank order, every theory with `[Updates T]`),

   ```lean
   theorem Theory.storedUpdate_consequence {R : IProp I B GF} {E₁ E₂ E₃ : NSet Name} {p q : Code L}
       (h : ∀ G, T.Generated G → R ∗ p.pred G ⊢ L.fupdAt G E₂ E₃ (q.pred G)) :
       R ∗ T.known (Claim.inject (Code.storedUpdateClaim E₁ E₂ p)) ⊢
         T.known (Claim.inject (Code.storedUpdateClaim E₁ E₃ q))
   theorem Theory.storedUpdate_seq (E₁ E₂ E₃ : NSet Name) (p : Code L) :
       T.known (Claim.inject (Code.storedUpdateClaim E₁ E₂ (Code.storedUpdate E₂ E₃ p))) ⊢
         L.fupdAt T.known E₁ E₃ (p.pred T.known)
   ```
   and keep one instance of each here.
3. **minor (a test that is the world of a limit).** `Limits/Model/UpdateLimit.lean` imports this
   file to state its three examples at `theory L`. The world (l. 27-41, 108-111) is a fixture;
   see C2.
4. **nit.** The dispatch law has a named lemma, `Theory.valid_storedUpdate`, which
   `docs/two-foundations.md:1062` lists as the first rule of the library and l. 1159-1161
   motivates ("so that no client unfolds its validity"). Nothing uses it (search
   `valid_storedUpdate`: its definition only); the test proves the law by `rfl` (l. 55-58), which
   is the stronger check. Add `example … := (theory L).valid_storedUpdate G E₁ E₂ x` beside it,
   so that the lemma a client is told to use is exercised once.
5. **nit.** l. 43 says the installation of the updates is found "by the instances of the sums",
   and the theory is written with `Validities.single` so that it is. The level is written as a
   bare function (l. 109) and its installation by hand (l. 111), although
   `Sums.lean:152` shows that `Handles level` is found when the level is
   `Level.ground (Algebras.single handlesAlgebra)`. Write it so, and replace l. 111 by
   `example : Handles level := inferInstance`. (To verify with Lean.)
6. **nit.** l. 63: "has the rank `Rank.succ 0`: a mask has none" is cryptic; "whatever the
   masks" says it.

**To verify with Lean.**
- Finding 1: in `allocCell_run`, replace l. 86 by
  `imod (or_intro_l.trans ((cell (L := L)).handle_alloc (theory L).known N)) $$ Hp with #Hinv`;
  the proof should go through unchanged.
- Finding 2: the two statements above in `Updates.lean`, with the proofs of
  `UpdateWorld.lean:101-103` and `ThirdParty.lean:31`.
- Finding 5: `abbrev level := Level.ground (Algebras.single handlesAlgebra)` and
  `example : Handles level := inferInstance`.

**Good.** In 120 lines the file takes a library from its installation to adequacy at a closed
world, with a real resource; `allocCell_known` is a one-line introduction, which shows how
light the rules are in use.

---

## 19. `Tests/Model/Formula/ThirdParty.lean` (127 lines)

**Purpose.** Two libraries of claims in one theory: the stored updates of the package and
`truth` of `TruthLibrary.lean`. Three parts: a lemma over every theory with the stored updates
(`storedUpdate_seq`, l. 21-33); its instance at the world of `UpdateWorld.lean` (l. 35-47); a
world with two slots of asks written by hand, and four examples in which the claims of the two
libraries nest in both directions (l. 49-122). The docstring says the same.
`docs/two-foundations.md:1163-1169` cites `storedUpdate_seq` for "A lemma proved over every
theory where a library is installed holds at every theory that installs it", and l. 1765 lists
the file among "the worlds of the tests".

**Inventory.**

| line | kind | name | what it says | verdict | why |
|---|---|---|---|---|---|
| 24-25 | variable | | `S A : Signature.{1}`, `B : Type`, `GF : Type 1 → Type 1`, `r : Ordinal.{0}` | generalize | finding 1 |
| 27-31 | theorem | `storedUpdate_seq` | a stored update whose postcondition is a stored update runs both: `⊢ L.fupdAt T.known E₁ E₃ (p.pred T.known)` | generalize, move | a derived rule of `Model/Formula/Updates.lean` (§18, finding 2) |
| 42-45 | example | `storedUpdate_seq` at `UpdateWorld.theory`, on `allocCell N` | keep | shows the lemma at a first theory |
| 52-56 | inductive | `AskSlot` | `update`, `truth` | keep or remove | finding 2 |
| 59-61 | def | `askParts` | the fragment at each slot | keep or remove | a `def`, where `SmallWorlds.toyAsks` writes the same table inline |
| 64 | abbrev | `asks` | `⟨AskSlot, askParts⟩` | keep or remove | |
| 67 | abbrev | `nodes` | `⟨Empty, nofun⟩` | remove | `Signature.none` (`Model/Formula/Sum.lean:45`); third copy with `SmallWorlds.noSlots` |
| 70 | abbrev | `GF` | the invariants over these formulas | keep | |
| 72, 74 | instance | (anonymous) `FragmentIn updates asks`, `FragmentIn truth asks` | | keep or remove | |
| 79-81, 84 | def | `validity`, `theory` | the table of validities and its theory | keep or remove | |
| 86, 88, 90-93 | instance | (anonymous) `Updates (theory L)`, `Truth (theory L)`, `(theory L).PreservesFits` | | keep or remove | |
| 98 | example | `DecBelow (L.dec (theory L).known) (Rank.succ 0)` | merge | third copy (§18, row l. 61) |
| 101-104 | example | `storedUpdate (storedUpdate (truth p))` runs to `p` | keep | the lemma at a second theory, composed with the other library's rule |
| 107-110 | example | `truth (storedUpdate E₁ E₂ p)` gives the update of `p` | keep | nesting the other way |
| 113-116 | example | a known `truth p` gives the known stored update of it at equal masks | keep | with l. 122 the only uses of `Theory.storedUpdate_of_known` (`Updates.lean:110`) in the package |
| 119-122 | example | a proposition of rank `0` gives the known stored update of the claim that its native code is true | keep, restate docstring | the only use of `truth_intro`; the docstring (l. 118) leaves the stored update out |

**Findings.**

1. **minor (a lemma "over every theory" that is stated at the universes of one test).**
   `storedUpdate_seq` is announced as a lemma over every theory with the stored updates (l. 8-9,
   21) and cited as such by the document. Its variables (l. 24-25) fix `Signature.{1}`,
   `B : Type`, `GF : Type 1 → Type 1` and `r : Ordinal.{0}`. The proof (l. 31) is two library
   rules and `fupd_elim`, all general. `TruthLibrary.lean`, the other "written once" file, uses
   the general variables (`{I : Type u} [Rank I] {S A : Signature.{max u v}} …`). State it over
   those; better, state it in `Model/Formula/Updates.lean` (§18, finding 2). (To verify with
   Lean: replace l. 24-25 by the variable block of `Updates.lean:41-42` with
   `[InvIn GF (Form S A)]`.)
2. **minor (a third hand-written world of two slots, where one line of sums would do).** The
   world of l. 52-93 is 42 lines: a slot type, the table of fragments, two memberships, the table
   of validities, the theory, two installations and the fitting by cases. `SmallWorlds.lean`
   l. 93-127 is the same construction for `truth` and facts, and
   `Tests/ProgramLogic/Formula/MixedWorld.lean` the one that the document shows
   (`docs/two-foundations.md:1170-1213`). One hand-written world shows the tables; the second
   and third show nothing new. With the two declarations that `TruthLibrary` lacks (§15,
   finding 1) this world is

   ```lean
   abbrev asks : Signature.{1} := Signature.single updates ⊕ₛ Signature.single truth
   abbrev theory (L : Level Signature.none asks Unit GF (0 : Ordinal.{0})) : Theory L := Theory.declared L
   ```
   and the test then shows what the file's title promises, a third party's library composed
   with a library of the package by search.
3. **nit.** l. 118: "A proposition of rank `0` gives the known claim that its native code is
   true"; the statement gives the known *stored update* of that claim (l. 120-121). Either drop
   `Code.storedUpdate ⊤ ⊤` and `storedUpdate_of_known` from the example (then it is `truth_intro`
   alone, which has no other test), or say "gives the known stored update, at the full mask, of
   the claim that its native code is true".
4. **nit.** The file name: see §15, finding 4.

**To verify with Lean.** Finding 1 (the general statement compiles); finding 2 (the two
`abbrev`s, with the instances `truthValidity_preservesFitsAll` and `truth_validityFor` of §15,
and the four examples of l. 101-122 unchanged).

**Good.** The four nesting examples are one line each and say exactly what "the libraries do
not know each other" means: a rule of one library applied under a claim of the other.

---

# Cross-file findings

Sources for this part: the 19 sections above; text searches over `no-step-index/NoStepIndex`
(each stated where used); the lead's census (`docs/publication-review-2/census/out/census.tsv`)
and declaration table (`…/declarations/declarations.tsv`, columns `users` and `reach`), used as a
first filter and confirmed by text search where a name can be searched. Instances cannot be
searched by name, so for instances the numbers are the census's. I did not use the `verdict`
column of the lead's table.

## C1. The rank order: general in the statements, exercised at `Nat` by four tests, and the rank inference that the tests specify has no other client

**major (structure and scope of the claim of generality).**

*The facts.* Files stated over `[Rank I]`, and files that mention `Ordinal`, per part (text
search):

| part | files | over `[Rank I]` | mention `Ordinal` |
|---|---:|---:|---:|
| `Model/Tower`, `Model/Ghost`, `Model/Combined`, `Model/Formula` | 21 | 21 | 0 |
| `Model/Inv` | 10 | 8 | 1 (`Ordinals.lean`) |
| `ProgramLogic` | 18 | 0 | 17 |
| `Lib` | 5 | 0 | 1 |
| `HeapLang` | 35 | 0 | 8 |
| `Examples` | 19 | 0 | 1 |
| `Tests/Model` | 19 | 12 | 8 |
| `Tests/ProgramLogic`, `Tests/Interface`, `Tests/HeapLang` | 40 | 0 | 28 |

(The parts above the program logic are at the ordinals through `iProp B GF`, the abbreviation
of `IProp.lean:21` for `IProp Ordinal.{0} B GF` in `Type 1`, so few of their files name
`Ordinal`; none has a rank variable.)

- The only instance of `Rank` besides the ordinals is `instance : Rank Nat` at
  `Tests/Model/Ranks/Naturals.lean:15`, a global instance in a test that the root module imports
  (§1).
- The only files that state anything at `Nat` are `Tests/Model/Inv/Tower.lean`,
  `Ghost/Worlds.lean`, `Ghost/Saved.lean` and `Ranks/RankInference.lean`.
- What they show at `Nat`: the tower, the ghost state, the invariants and adequacy close at a
  rank order with no limit, in `Type` (`Ghost/Worlds.lean:58-189`, four closed worlds with
  `fupd_soundness`); saved propositions (`Ghost/Saved.lean`); nested `invP` (`Inv/Tower.lean`);
  numerals in rank inference (`RankInference.lean`). This is real evidence that the model does
  not depend on the ordinals.
- What is not shown at `Nat`: any level of the formula layer (§16, finding 1: 12 concrete levels,
  all at `Ordinal.{0}`; `Ty` and the data quantifiers require `I : Type (max d e + 1)`,
  `Model/Formula/Binders.lean:64`), and nothing above the model. `Foundations/StoredUpdate.lean`
  is stated over every rank order and so needs no instance.

So the answer to "is the generality exercised": yes for the model below the formula layer, by
tests only and at one further instance; no for the formula layer; and by design not above the
model (`Model/Tower/Rank.lean:6`: "The model is stated at every rank order, the program logic at
the ordinals").

*The rank inference.* By the lead's reach data, the user's side of the package (examples,
`HeapLang/`, `Lib/`, limits) reaches, of `Model/Tower/HasRank.lean`, only `HasRank.pure`,
`HasRank.ownM_base`, `HasRank.bigSepL`, `RankLe.refl/zero/succ_succ` and `RankEq.refl`. Reached by
tests only: 18 of the 23 instances of `HasRank` in that file (`HasRank.sep` 29 users, `exists`
14, `ownM_point` 13, `or` 10, `forall` 7, `lift` 7, `wand` 6, `bupd` 6, …),
`RankLe.succ_right/max_left/le_max_left/le_max_right`,
`RankEq.max_eq_left/max_eq_right/max_succ_succ`, `HasRank.mono/of_eq/lift_repr_of_le`; all of the
numerals of `Model/Inv/Ordinals.lean:36-87` (`NatLe`, `OrdNat`, `RankLe.of_ordNat`,
`RankLe.le_omega`, `RankIn.of_omega`, `RankEq.of_ordNat`); `BoundLe.top/rank/of_rankIn/
succ_of_rankIn`; `HasRank.fupd` (`Model/Inv/Fits.lean:79`); `invP_alloc`; `intoAcc_invP`,
`intoAcc_invAt`; `elimModal_fupd_bound`. Reached by nothing: `HasRank.bigSepM`, `HasRank.bigSepS`.
A text search agrees for what can be searched: `invP` occurs in `Model/Inv/Invariants.lean`,
`Model/Formula/Invariants.lean` (`native_handle`, itself unused), `ProofMode/` and tests, and
nowhere in `ProgramLogic/`, `HeapLang/`, `Lib/`, `Examples/`. The reason is the design above the
model: a user of the interface writes a code, whose leaves need a rank (`Code.ofProp`:
`[HasRank P s] [RankIn s L.bound]`) and whose connectives are codes (`Code.sep`, `HasCode.sep`),
so no rank of a compound proposition is ever inferred there.

*Why it matters.* `Ranks/RankInference.lean` (364 lines) and `Inv/Tower.lean` (175) are then
not regression tests of something the package uses: they are the only specification, and the
only use, of the model's own user interface (`invP N P` with the rank of `P` inferred). Read as
a specification, the file's size is justified, and its weaknesses weigh more: no failure
message is pinned (C4), the caveat that `invP` at two ranks gives two invariants is an
anonymous example (§3), the instance for a family of unbounded ranks is a lemma in another test
(§2).

*Recommendation.* (1) Decide and say in the README whether the model with `invP` and rank
inference is offered to users without the formula layer. If yes: move `instance : Rank Nat` and
`HasRank.exists_of_le` into the library, give the model-level interface one example outside
`Tests/` (one closed world of `Ghost/Worlds.lean` is enough), and pin the failures. If no: the
connective instances, the numerals and `BoundLe` belong in `Extensions/Model/Tower/` with their
tests, and `Model/` keeps what the formula layer needs. (2) Either add one level at `Nat` or
state that the formula layer is exercised at the ordinals only
(`docs/two-foundations.md:1333-1335`).

## C2. `Tests/Model/` holds libraries, fixtures and worked examples that other parts import and that the documents cite as the theory

**major (structure).** Seven of the 19 files contain no `example` (`Ranks/Naturals`,
`Ranks/Omega`, `Ghost/OneShot`, `Foundations/TwoClaims`, `Foundations/StoredUpdate`,
`Knowledge/Strata`, `Formula/TruthLibrary`; 515 lines). Eight files are imported by other
files:

| file | imported by | what is taken | what it is |
|---|---|---|---|
| `Ranks/Naturals.lean` | `Inv/Tower`, `Ghost/Worlds`, `Ranks/RankInference` | `instance : Rank Nat`, two `RankLe` instances | library content (§1) |
| `Ranks/Omega.lean` | `Inv/Tower`, `Ranks/RankInference`, `Tests/ProgramLogic/WeakestPre/OrdinalHeap.lean` | `hasRank_exists`, `ofNat_lt_succ_omega` | a library lemma, over-special (§2) |
| `Ghost/OneShot.lean` | `Limits/Model/WorldUpdate.lean`, `Foundations/StoredUpdate`, `Formula/UpdateWorld` | the one-shot algebra, `tokState`, its lemmas | a resource algebra with no counterpart in Iris-Lean: `Lib/OneShot.lean` (§6) |
| `Ghost/BaseNames.lean` | `Inv/Tower` | `tok`, `tok_alloc` | a copy of `Lib/Token` at a general rank order (§7) |
| `Ghost/Worlds.lean` | `Ghost/Saved` | `TwoGF` and the worlds | a fixture |
| `Formula/TruthLibrary.lean` | `Formula/SmallWorlds`, `Formula/ThirdParty` | the library `truth` | the documented template of a library (§15) |
| `Formula/Sums.lean` | `Tests/Interface/Extended.lean` | `facts`, `factsValidity` | a fixture; drags `Extensions/Model/Formula/Above` along (§17) |
| `Formula/UpdateWorld.lean` | `Limits/Model/UpdateLimit.lean`, `Formula/ThirdParty` | the world, `allocCell`, `cell` | a fixture (§18) |

Two limits and a test of the program logic and one of the interface therefore depend on tests
of the model. `scripts/check-layers.py` allows it (rows `Tests/Model` and `Limits/Model` are
`(None, None)`, l. 129, 133).

The documents cite `Tests.Model.*` declarations 40 times as the Lean side of statements of the
theory (20 in `docs/two-foundations.md`, 20 in `docs/consistent-knowledge.md`), and the files 22
times: `Foundations/StoredUpdate` 15, `Formula/TruthLibrary` 11, `Foundations/TwoClaims` 9,
`Foundations/Storage` 9, `Knowledge/Strata` 4, `Formula/UpdateWorld` 3, `Formula/ThirdParty` 3,
`Ranks/Naturals` 3. A reader who follows a reference of §2.1 of the note on knowledge lands in
`Tests/`.

*Why it matters.* The owner's criterion is "only the theory … and minimal examples". Under it a
file is theory, an example, or a test. These files are in the third place and play the first
two roles; the first thing a reviewer of the package does, deleting `Tests/` to see what the
theory is, breaks two limits, the worked cases of both documents and the second rank order.

*Recommendation* (one possible layout; the lead's call):
- into the library: `instance : Rank Nat` (`Model/Tower/Naturals.lean`, or
  `Extensions/Model/Tower/` if C1 is decided that way); `HasRank.exists_of_le` (general form,
  §2) in `Model/Tower/HasRank.lean`; the one-shot algebra in `Lib/OneShot.lean`; the two derived
  rules of stored updates in `Model/Formula/Updates.lean` (§18, finding 2); `Lib/Token` and
  `Lib/GhostVar` generalized to every rank order, which deletes `tok` (§7);
- into `Examples/` (a subdirectory for the model, with no program): `Foundations/Storage`,
  `Foundations/TwoClaims`, `Foundations/StoredUpdate` (the three demonstrations that the
  documents cite), `Formula/TruthLibrary` (the documented template, completed);
- one fixture file for the small libraries of the formula tests (`facts`, `guard`,
  `refutations`, `flag`) and one for the update world, named as fixtures, or the limits import
  the example instead;
- `Ghost/Libraries.lean` to a directory of tests of `Lib/` (it tests no declaration of `Model/`,
  §10); `Knowledge/Strata.lean` beside a test of the core of `Model/Knowledge/` (C4);
- `scripts/check-layers.py`: forbid `Limits/` and the other test directories to import
  `Tests/Model/` once the fixtures are out, and give every test of `Tests/Model/{Ranks,Inv,
  Ghost}` the foundation `ranks` and those of `Knowledge/` the foundation `knowledge` (§11,
  finding 2: ten files pass the first by their imports, one the second; only three files are
  checked today).

## C3. Duplication

**minor each; together about 250 lines.** Confirmed by reading both sides.

| what | where | action |
|---|---|---|
| comparison of numerals by structural recursion | `Ranks/Naturals.lean:20-28` and `Model/Inv/Ordinals.lean:37-48` | one class (§1) |
| the fixture `flag` with `hasRank_exists_flag` | `Ranks/RankInference.lean:152-153, 165-167` = `Inv/Tower.lean:103-109` | declare once |
| `fupd (.rank 3) …` has rank `3` | `Ranks/RankInference.lean:309` = `Inv/Tower.lean:148-150` | remove one |
| one nested-invariant script, three times | `Inv/Tower.lean:47-55, 75-85, 124-135` | one lemma or one example (§4) |
| allocate two invariants in sub-namespaces and open both | `Inv/Namespaces.lean:25-36` and `Tests/HeapLang/ProofMode.lean:767-777` | keep the model-level one, with `iinv` (§5) |
| the token | `Ghost/BaseNames.lean:28-49` re-implements `Lib/Token.lean` | generalize the library (§7) |
| the run of a closed world, with one resource added | `Ghost/Worlds.lean:58-73` and `91-113` (15 of 20 lines) | factor (§8) |
| the infinite set of even names | `Ghost/Worlds.lean` (`even`) and `Tests/ProgramLogic/WeakestPre/HiddenLibrary.lean:101-109` (`libNames`) | one fixture |
| open a cell, shoot the token, close | `Foundations/StoredUpdate.lean:140-148` and `154-164` | one lemma (§13) |
| the library of pure facts | `Formula/SmallWorlds.lean:90, 111-112, 130` and `Formula/Sums.lean:32-34, 45, 60-61, 97-98` | one fixture (§16) |
| the signature with no slot | `SmallWorlds.lean:27`, `ThirdParty.lean:67` = `Signature.none` (`Model/Formula/Sum.lean:45`) | use the library's |
| a hand-written world of two slots | `SmallWorlds.lean:93-127`, `ThirdParty.lean:52-93`, and `Tests/ProgramLogic/Formula/MixedWorld.lean` | keep one (§19) |
| "Rank inference sees through the decoder": `DecBelow (L.dec T.known) (Rank.succ r)` | `SmallWorlds.lean:153-154`, `Sums.lean:161-162`, `UpdateWorld.lean:60-61`, `ThirdParty.lean:97-98` (and `Stratified (L.interp T.known)` at `SmallWorlds.lean:151`, `Sums.lean:161, 214`) | keep the `HasRank` test of `UpdateWorld.lean:64-66`, which is the use; these checks are among the 14 users of the instance `Theory.interp_known_stratified`, all of which are tests (see the last section) |
| a true fact is known from nothing | `SmallWorlds.lean:144-145` = `Sums.lean:186-187` | remove one |
| the instances of the declared world | `Sums.lean:209-214` repeat `149-161` | remove (§17) |

One more repetition is by layer and is not a defect, but no file names the others: the update
or task stored in the invariant that it opens is proved by hand at the model
(`Foundations/StoredUpdate.lean`), told without storing through the formula library
(`Formula/UpdateWorld.lean`), proved for programs with claims at a rank
(`Tests/ProgramLogic/Knowledge/StoredTask.lean`) and through the interface
(`Examples/StoredTask.lean`). One sentence in each docstring, saying which layer it is and
naming the others, would make the four a deliberate series.

## C4. Coverage: what the model's tests do not test

**major.** Four gaps, most important first.

1. **No failure message is pinned.** `#guard_msgs` occurs 0 times in `Tests/Model/` (251 in
   `Tests/Interface/`, 17 in `Tests/HeapLang/`). The 14 negative tests, all in
   `Ranks/RankInference.lean`, are `fail_if_success have … := inferInstance` inside
   `example : True`, which pass for any elaboration error, a typo included (§3). The rank
   inference is the part of the model where a user meets failures (an unbounded family, a
   `def` that hides the rank, a bound that is not above the rank, a mask update under the top
   bound), and the formula layer has two more (a library that declared no validity, two
   libraries with one operation type; §17, finding 5). None is shown to the reader.
2. **No test at the level of the model proves a claim by coinduction.** A search for
   `cofix|coind` in `Tests/Model/` and `Limits/Model/` finds nothing. `Lattice.known_coind`, a
   main statement of `Model/Knowledge/Knowledge.lean` (l. 14), is used only inside the library.
   `Theory.known_inject_cofix_map` and `Theory.known_inject_cofix`
   (`Model/Formula/Theory.lean:113, 127`), the coinduction rules that the author of a library of
   claims is given, are used by nothing in the package. No validity in `Tests/Model/` uses its
   injection argument (`valid _ G a` at `TruthLibrary.lean:34`, `SmallWorlds.lean:112`,
   `Sums.lean:61, 65`), so no library of the tests has claims that refer to one another. The
   self-reference that the theory is about is first exercised with a program
   (`Tests/ProgramLogic/Knowledge/Mutual.lean`, `Examples/EvenOdd.lean`). The two demonstrations
   of `Foundations/` introduce claims by `known_intro` and `known_mem` only (§12, §13). A
   ten-line test closes the gap (to verify with Lean):

   ```lean
   structure ChainOp : Type x where
     index : Nat
   abbrev chain : Fragment.{x} := ⟨ChainOp, fun _ _ => PEmpty⟩
   abbrev chainClaim {L : Level S A B GF r} (n : Nat) : L.Local chain := ⟨⟨n⟩, nofun⟩
   /-- The claim `n` is valid when the claim `n + 1` is known: it names its own claims. -/
   def chainValidity (L : Level S A B GF r) : Validity L chain where
     valid ι G a := G (ι (chainClaim (a.op.index + 1)))
   example (T : Theory L) [FragmentIn chain A] [ValidityIn T (chainValidity L)] (n : Nat) :
       (emp : IProp I B GF) ⊢ T.known (Claim.inject (chainClaim (L := L) n)) :=
     T.known_inject_cofix_map (chainValidity L) chainClaim (P := fun _ => emp)
       (fun _ _ hP n => hP (n + 1)) n
   ```
   (in the variables of `TruthLibrary.lean:28-29`; every claim of the chain is known, and no
   finite unfolding proves it: the proof is the coinduction hypothesis at `n + 1`).
3. **`iinv` is not tested at the model.** `ProofMode/Invariants.lean` (`intoAcc_invAt`,
   `intoAcc_invP`) is imported by no file of `Tests/Model/`; `Inv/Tower.lean`, titled
   "Invariants in the proof mode", opens every invariant by `imod invAt_acc …` (§4). The tests
   of `iinv` at a bare `fupd` are `Tests/HeapLang/ProofMode.lean:766-777, 811-820`, statements
   with no construct of HeapLang, in a directory that R4 keeps away from the model's tests.
4. **The core of `Model/Knowledge/` has one toy and no test of its own.** `Tests/Model/Knowledge/`
   holds one file, which tests an extension and whose headline theorem is vacuous (§14).
   `Model/Knowledge/Cut.lean` is exercised by two lines of `Foundations/StoredUpdate.lean`
   (l. 198-205); `Measure.lean` and `BIKnowledge.known_equiv_forall` by nothing in my scope.

*Declarations of the library whose only users are tests, most of them of my scope* (so the test
is the whole evidence that the declaration is wanted; census, confirmed by text search for the
theorems):

| declaration | only user |
|---|---|
| `Lattice.known_mem` (`Knowledge.lean:71`), `prop_sInf_iff`, `set_le_iff` (`Order/Lattice.lean:113, 127`) | `Foundations/TwoClaims.lean`, `Knowledge/Strata.lean` |
| `Lattice.known_elim_true` (`BIKnowledge.lean:25`) | `Foundations/StoredUpdate.lean:193-194` |
| `fits_known`, `fits_knownAt` (`Combined/KnownFits.lean:46, 60`) | `Foundations/StoredUpdate.lean:98, 198`; and what they give is not used there (§13) |
| `fits_ownBase`, `HasRank.ownBase` (`Ghost/Base.lean:28, 31`) | `Foundations/StoredUpdate.lean:77, 79-82`; `Formula/UpdateWorld.lean:71`, `Ghost/Saved.lean:70` |
| `fits_ownBaseNamed` (`Ghost/Named.lean:59`) | `Ghost/BaseNames.lean` |
| `storable_nativeOnlyInterp_iff` (`Ghost/Labels.lean:136`), `not_fits_saved` (`Ghost/Saved.lean:133`) | `Foundations/Storage.lean` |
| `WithNative.extend_stratified`, `DecBelow.extend_of_fits` (`Ghost/Labels.lean:169, 174`), `invAt_name` (`Inv/Invariants.lean:55`), `InvIn.right` | `Ghost/Worlds.lean` (and one test of the program logic for `extend_of_fits`) |
| `savedProp_alloc_native`, `savedProp_agree` | `Ghost/Worlds.lean`, `Ghost/Saved.lean`, `Foundations/Storage.lean`, `Tests/Interface/Saved.lean` |
| `elimModal_fupd_bound` (`Inv/FUpd.lean:179`) | `Inv/Tower.lean:153-168` |
| `not_fits_invAt` (`Inv/Limits.lean:71`) | `Ranks/RankInference.lean:98-124` |
| `Claim.inject_ne` (`Formula/Syntax.lean:103`), `Code.ask` (`Formula/Code.lean:56`) | `Formula/SmallWorlds.lean`, `Formula/Sums.lean` |
| `Level.declared`, `Theory.declared`, `AlgebrasFor.sum`, `ValiditiesFor.sum` (`Formula/Sum.lean`) | `Formula/Sums.lean` |
| `Theory.storedUpdate_of_known`, `Theory.Generated.storedUpdate_le_valid` (`Formula/Updates.lean:110, 116`) | `Formula/ThirdParty.lean`, `Formula/UpdateWorld.lean` |
| `Lattice.knownStrat_generated_consistent`, `Level.above_algebraIn` (extensions) | `Knowledge/Strata.lean`, `Formula/Sums.lean:165-166` |

*Declarations of `Model/` with no test and no use outside their file* (text search over
`NoStepIndex/` and `scripts/`: the name occurs only in its own file; three of them,
`fupd_pure_keep`, `WithNative.storable_extend_iff` and `Code.native_handle`, also in the list
`mainTheorems` of `scripts/Axioms.lean:45, 49, 90`, which is the README's list of main
theorems: a main theorem with no test and no user). Rules that a user
is meant to apply, so the absence of a test is a gap: `fupd_pure_keep`, `fupd_pure_forall_keep`
(`Inv/FUpd.lean:127, 134`);
`ownBaseNamed_alloc_cofinite`; `saved_alloc_cofinite`, `saved_update_halves`, `saved_agree`,
`saved_unpersist`, `savedProp_alloc_cofinite`, `savedProp_valid`, `savedProp_unpersist`,
`savedPred_update`, `savedPred_update_2`, `savedPred_update_halves`, `savedPred_valid`;
`WithNative.extend_inl`, `WithNative.storable_extend_iff`, `storable_label`,
`fits_of_storable`, `dec_mk`; `Theory.known_inject_cofix_map`, `Theory.known_inject_cofix`,
`Theory.valid_storedUpdate`, `Theory.generated_restrictLocal`, `Theory.generated_extendLocal`,
`Code.native_handle`; `Lattice.known_equiv_forall`, `Lattice.known_eq_apply`,
`Lattice.consistent_iff_exists_knownAt`, `Lattice.knownAt_top`, `Lattice.knownAt_measured_le`.
Instances with no user in the census, and none in `Tests/Model/` that I could find by reading
(for instances the census is the only evidence, and see the caveat): `HasRank.bigSepM`,
`HasRank.bigSepS`, `HasRank.handle`, `updates_validityFor`,
`Code.Means.native/ite/dite/wand/forall/exists`, `HasCode.or/wand/box/bigSepL/forall`. End
results that need no user: `exists_consistent_no_upper_bound`, `not_fits_savedProp`,
`not_fits_fupd_of_rankIn`, `fits_gfp`, `fits_lfp`, `repr_lift`, `lift_inj`,
`fits_iff_exists_lift`.

A caveat on the census for the lead: it does not see uses inside the tactic blocks of
`example`s. It counts no user for `savedPred_alloc`, `savedPred_agree`,
`savedPred_persistent`, `HasRank.savedPred` and `WithNative.extend_inr`, which
`Ghost/Worlds.lean:97-108, 155, 183` use (the note in the lead's table shows this is known for
the saved predicates), and none for `elimAcc_fupd`, which `iinv` at a masked update needs
(`Tests/HeapLang/ProofMode.lean:771`). So "no user" for an instance of the proof mode, or for
a lemma that a test applies by `imod`, has to be checked by reading before anything is
removed.

## C5. Names and docstrings

**minor.**

1. Three spellings for an instance of `HasRank`: `HasRank.x` in the library (23 in
   `Model/Tower/HasRank.lean`, 18 elsewhere: `HasRank.token`, `HasRank.pointsTo`, …);
   `x_hasRank` in `HeapLang/Lib/` and `Tests/Interface/Var.lean` (6 instances, and the fields
   of the lock interfaces: `locked_hasRank`); `hasRank_x` in tests (10 declarations, 6 of them
   in `Tests/Model/`: `hasRank_tok`, `hasRank_exists`, `hasRank_exists_flag` twice,
   `hasRank_ptrAuth`, `hasRank_mutablePropAuth`). `docs/naming.md:79-88` gives two rules and
   `HasRank` fits either reading. Choose one and state it.
2. `flag` is defined five times in `Tests/Model/` with three meanings:
   `Ranks/RankInference.lean:152` and `Inv/Tower.lean:103` (a point of ghost state),
   `Ghost/Libraries.lean:51` (a ghost variable), `Formula/SmallWorlds.lean:55` and
   `Formula/Sums.lean:237` (a fragment). `WProp` three times with three meanings
   (`Foundations/StoredUpdate.lean:40`, `Ghost/Saved.lean:62`, `Formula/UpdateWorld.lean:36`).
   `factCode` twice (`SmallWorlds.lean:130`, `Sums.lean:97`).
3. In `Formula/ThirdParty.lean` the identifiers `nodes`, `asks`, `GF` and `theory` mean those of
   `UpdateWorld` at l. 39-45 (through `open UpdateWorld`) and the file's own from l. 64 on.
4. Titles and docstrings that say something else than the file: `Inv/Tower.lean` ("Invariants in
   the proof mode", no proof-mode instance for invariants in scope; §4);
   `Knowledge/Strata.lean:9` ("it holds only `0`": it holds nothing; §14);
   `Foundations/StoredUpdate.lean:13, 190` ("may move a stored claim but not run it", "What
   cannot be had": a restatement of a library lemma; §13); `Ghost/Saved.lean:153` ("gives back
   `P` exactly": the equality obtained is not used; §9); `Formula/Sums.lean:10` ("Two small
   libraries": three; §17); `Formula/ThirdParty.lean:118` (leaves the stored update out; §19);
   `SmallWorlds.lean:153`, `UpdateWorld.lean:60`, `ThirdParty.lean:97` ("Rank inference sees
   through …" over a `DecBelow`); the file names `ThirdParty.lean` and `TruthLibrary.lean`
   (§15).
5. Three idioms for the ask of a local claim: `Code.ask o p` (two tests),
   `Code.ofClaim (Claim.inject ⟨o, kids⟩)` (the library, 61 occurrences of
   `known (Claim.inject`), and the coercion `Code.ofClaim ↑claim` (the documented template,
   §15). A third party sees all three.
6. No name, comment or path in the 19 files refers to something that no longer exists: every
   identifier in backticks in their comments occurs in the code of the package, and every
   quoted path exists (checked mechanically). I found no legacy of an earlier design in this
   directory; what is out of place is placement and duplication, not dead code.

---

# Answers to the questions of the task

**1. Do the two foundations stay apart in `Tests/Model/Foundations/`, and is each a useful
result?**

- `Storage.lean` uses no knowledge: its one import is `Model.Ghost.Saved`, its closure does not
  reach `Model/Knowledge/`, and no declaration mentions `known` or a validity (§11). It is not
  a toy and not a result either: it shows the notion `Storable` under three families of labels,
  with no invariant, no update and no adequacy. The useful result of stratification alone is
  in the package already and is not presented as such: the closed worlds of
  `Ghost/Worlds.lean:58-189` (ghost state, saved propositions and predicates in an invariant,
  adequacy, at `Nat`) and the nested invariants of `Inv/Tower.lean`, which reach no knowledge
  either.
- `TwoClaims.lean` uses no rank: its one import is `Model.Knowledge.Knowledge`, and its lattice
  is `Bool → Prop` (§12). It is a toy, a good one for the definition (a validity with no fixed
  point, what is known of it) and silent on the proof rule: no coinduction. The useful result
  of knowledge alone is a mutual recursion proved by `Lattice.known_cofix_map` in an arbitrary
  BI, three lines (§12, to verify).
- `StoredUpdate.lean` (the combination) is a real result, general in the rank order, with a
  closed instance and adequacy. Its weakness is that the theorem of the combination is proved
  and not consumed (§13, finding 1).
- The separation is checked by `scripts/check-layers.py` (R6) for these three files only. Ten
  other files of `Tests/Model/` are free of knowledge and one more is free of ranks, by their
  imports (table at the top of these notes); nothing checks them.

**2. What does each test pin, and which declarations of `Model/` have no test?** Per test: the
inventory table of each section (column "why" says what breaks it and what repeats it).
Duplicates: C3. Library declarations whose only users are tests, and those with no test and no
use outside their file: C4.

Tests that construct a concrete world or instance, and so show that an abstract interface is
inhabited (the valuable ones):

| test | what it inhabits |
|---|---|
| `Ghost/Worlds.lean:58-73, 91-113, 150-165, 174-189` | four closed worlds at the ranks `Nat`, in `Type`: `Over`, `GhostIn`, `InvIn`, `NativeLabel`, `WithNative.extend`, `InfiniteNames`, each run to a pure conclusion by `fupd_soundness` / `fupd_soundness_of_holds` |
| `Ranks/Naturals.lean:15` | `Rank` at a second rank order |
| `Ghost/OneShot.lean` | a `UCMRA` that Iris-Lean does not have, with its updates |
| `Ghost/Saved.lean:53-144` | a world whose base is a pointer to a saved proposition (a mutable higher-order ghost variable) |
| `Foundations/Storage.lean:54-63, 89-95` | two more families of labels with `Stratified` interpretations: ghost names as labels (a meaning that does not fit at its own rank), and no label |
| `Foundations/StoredUpdate.lean:171-188` | a closed world of the combination, with adequacy |
| `Formula/SmallWorlds.lean:48`, `93-127` | the smallest level (no node, a fragment in `Type 1`); a level of two slots written by hand |
| `Formula/Sums.lean:112-166, 197-214` | a level and a theory assembled from three libraries, the connectives and the handles, by hand and from the declarations |
| `Formula/UpdateWorld.lean:104-116` | a level with handles, with adequacy |
| `Knowledge/Strata.lean` | a stratified validity (but see §14) |

Tests that restate a library lemma or hold by definition (candidates to remove):
`Formula/SmallWorlds.lean:72-75` (`inject_injective`), `171-174` (`Code.stated`, by `rfl`);
`Formula/UpdateWorld.lean:55-58` (dispatch, by `rfl`); `Formula/Sums.lean:209-214` (instances
found by the hand-written world); `Foundations/StoredUpdate.lean:193-194`
(`update_valid_true := Lattice.known_elim_true c`); the copies of the `DecBelow` check
(C3); the four `∃ r, HasRank … r` tests of `Ranks/RankInference.lean:42-54, 143-145`, which
pass at any rank (§3, finding 7).

**3. Theory in the tests.**

General results that belong in the library, stated generally:

| in the tests | general statement | where |
|---|---|---|
| `Ranks/Omega.lean:26-27` `hasRank_exists` | `HasRank.exists_of_le {ρ : α → I} [∀ a, HasRank (Ψ a) (ρ a)] (h : ∀ a, ρ a ≤ s) : HasRank (∃ a, Ψ a) s`, and the same for `∀` | `Model/Tower/HasRank.lean` (§2) |
| `Ranks/Naturals.lean:15-28` | `instance : Rank Nat`; one class for comparing numerals | `Model/Tower/` or `Extensions/Model/Tower/` (§1, C1) |
| `Ranks/RankInference.lean:104-124` `defaultHandle_ne_weakenedHandle` | `r < s → (∃ i, i ∈ N) → invP N P (r := r) ≠ invP N P (r := s)` | `Limits/Model/` (§3, finding 2) |
| `Ranks/RankInference.lean:187-196` (anonymous) | `∃ a, Ψ a` fits at no rank `r ≤ ρ a` when `Ψ a` needs ghost state of the rank `ρ a`: with unbounded `ρ`, at no rank below the bound | `Limits/Model/` (§3, finding 6) |
| `Ghost/OneShot.lean` | the one-shot algebra and its token | `Lib/OneShot.lean` (§6) |
| `Ghost/BaseNames.lean:28-49` `tok` | `Lib/Token` and `Lib/GhostVar` over `IProp I B GF` | `Lib/` (§7) |
| `Formula/ThirdParty.lean:27-31` `storedUpdate_seq` | at every level and universe: `Theory.storedUpdate_seq` | `Model/Formula/Updates.lean` (§19) |
| `Formula/UpdateWorld.lean:96-103` (anonymous) | the rule of consequence of a stored update, `Theory.storedUpdate_consequence` | `Model/Formula/Updates.lean` (§18) |
| `Formula/TruthLibrary.lean` | complete (two declarations missing, §15) | the documented template: `Examples/` or `Lib/` |
| (absent) | `¬ ∀ G, Generated (valid r) G → ∀ c, G c ⊢ valid r G c`: the stored update cannot be run at every generated knowledge | beside `Foundations/StoredUpdate.lean:190-194` (§13, finding 2) |

Worked examples that belong in `Examples/` or in the documents: `Foundations/Storage.lean`,
`Foundations/TwoClaims.lean`, `Foundations/StoredUpdate.lean` (the documents cite them 33
times), `Formula/TruthLibrary.lean` with one world that uses it, the first closed world of
`Ghost/Worlds.lean`. `Ghost/Saved.lean:53-144` (`AuthPtr`, a saved proposition that an
authority may replace) is theory that no document and no other file mentions: an example if it
is wanted, otherwise remove (§9).

Legacy of an earlier design: none found (C5, item 6).

**4. `Ranks/RankInference.lean`: is the instance design predictable, and is the size
justified?** Predictable for what it is designed for: a proposition built from the connectives
over leaves that have a rank gets the simplified maximum, at an abstract rank order as well as
at `Nat` and the ordinals (the table at l. 212-232, 290-299, 329-358 is the best part of the
file). Five things fail (§3): a family of unbounded ranks (a manual instance is needed, and the
lemma for it is in another test); a `def` (its author gives the instance); a comparison that is
false; a numeral against a successor (`[RankIn 3 β]` gives `BoundLe (.rank (Rank.succ 3)) β`
and not `BoundLe (.rank 4) β`, l. 253-258, while at the ordinals `Rank.succ 2` is normalised to
`3`); a mask update under the top bound (no rank, by a theorem of the model). One thing
succeeds and surprises: `invP N P` is a different proposition at each instance of `HasRank P _`
in scope (l. 104-124). "With what message" cannot be answered from the file: no message is
pinned (C4). The size is justified only under the reading of C1 (the file is the specification
of an interface that nothing else in the package uses); about 40 lines repeat `Inv/Tower.lean`
or are theory to move, and the file mixes four subjects (split proposed in §3, finding 8).

**5. Is the generality in the rank type exercised?** C1: at `Nat` by four files of
`Tests/Model/`, for the tower, the ghost state, the invariants and adequacy; not for the
formula layer; nowhere outside `Tests/Model/`.

---

# Overall judgment

**Is `Tests/Model/` publication-ready? No: correct, and not minimal and not clean.**

What is right. Everything I could check by reading is sound, and I found one statement that is
vacuous and none that is false. The tests are stated at the generality of the library (12 of
19 files over every rank order). Several files are models of what a test of a theory should be:
`Ghost/Worlds.lean` (closed worlds with adequacy), the abstract-rank table of
`Ranks/RankInference.lean`, the slot tests of `Formula/Sums.lean:143-166`, the 67 lines of
`Formula/TruthLibrary.lean`, the proof of the knot in `Foundations/StoredUpdate.lean`. Negative
tests exist. No legacy.

What is not.
1. **The directory is not a directory of tests.** Eight files are imported as libraries or
   fixtures, by two limits and two other test directories among others; seven files contain no
   `example`; the documents cite 40 of its declarations as the theory (C2). Under "only the
   theory and minimal examples", the reader cannot tell which is which.
2. **Two of the four demonstrations that the documents rest on say less than their
   docstrings.** `Knowledge/Strata.lean:37-39` is vacuous (§14). `Foundations/StoredUpdate.lean`
   proves that what is known fits and uses it for nothing (§13). And the two single-foundation
   witnesses show definitions where the package has results (answer 1).
3. **The tests specify an interface that only the tests use, and do not show how it fails.**
   Rank inference through the connectives, `invP` with an inferred rank, the numerals, and the
   declared worlds `Level.declared`/`Theory.declared` have no client outside tests (C1, C4);
   no message is pinned in the whole directory; nothing at this level uses coinduction or
   `iinv` (C4).
4. **Repetition**: about 250 lines (C3), and names reused with different meanings (C5).

**The three things to fix first.**

1. **Sort the directory** (C2): library content into the library (`Rank Nat`,
   `HasRank.exists_of_le`, the one-shot algebra, the two derived rules of stored updates, the
   token over every rank order); the documented demonstrations and the template library into
   `Examples/`; fixtures named as fixtures; then make `Limits/` and the other test directories
   independent of `Tests/Model/` and let the layer check enforce it. Decide C1 at the same
   time: whether the model with `invP` and rank inference is offered to users.
2. **Make the demonstrations prove what the documents say** (§14, §13, §11, §12, C4): replace
   `upper_zero` by a non-vacuous pair of equalities; make `StoredUpdate.lean` store the update
   one rank up, so that the fitting is consumed, and state the negative half; give each
   foundation alone a result (a closed world; a coinductive proof); add the model-level test of
   `Theory.known_inject_cofix_map`; extend R6 to every file that is on one side.
3. **Pin the failures and remove the repetitions** (C4 item 1, C3, C5): one `#guard_msgs` for
   each failure class of rank inference and of the declared worlds; delete the duplicates of
   the table in C3; one name per fixture.

---

# To verify with Lean (consolidated, most important first)

No Lean was run for these notes. Each item points to the section that has the exact text.

1. §14: `example (n : Nat) : ¬Known true n` (the upper knowledge of `Knowledge/Strata.lean` is
   empty, so `upper_zero` is vacuous); and that the file compiles with the negative conjunct
   of l. 28 removed.
2. §13: `Foundations/StoredUpdate.lean` compiles without `Model.Combined.KnownFits` once
   l. 74-102 and 196-200 are commented out (the fitting is unused); the `HasRank` example that
   would use it; `not_run_of_generated`.
3. C4, item 2: the `chain` test of `Theory.known_inject_cofix_map`; §12: the `mutual` example
   of `Lattice.known_cofix_map` and `known_valid`.
4. §2: `HasRank.exists_of_le` elaborates and instance search solves `ρ` as the tests need.
5. §3: the messages of the failure classes (to pin them); the ordinal twin of the pair at
   l. 253-258; `Rank.succ ω` against `succ ω` (finding 5); the general `invP` at two ranks.
6. §4: one example of `Inv/Tower.lean` restated with `iinv` after importing
   `NoStepIndex.ProofMode.Invariants`.
7. §15, §19: the two declarations missing from the truth library; then the world of
   `ThirdParty.lean` as `Signature.single updates ⊕ₛ Signature.single truth` with
   `Theory.declared`, its four examples unchanged.
8. §17: `example : declaredTheory = theory := rfl`; `Connectives declaredLevel El` found
   without l. 211; the message when a library declares no validity.
9. §18: `allocCell_run` without the stored update; `Theory.storedUpdate_consequence` and
   `Theory.storedUpdate_seq` at every level in `Updates.lean`; `Handles level` by
   `inferInstance`.
10. §16: a level at the ranks `Nat` with the connectives; `noSlots` replaced by
    `Signature.none`.
11. Small ones: §1 (`RankLe r (r + 2)` at `Nat`), §7 (`Lib/Token` over `IProp I B GF`), §8
    (`DecBelow` of the extended interpretation), §9 (`e` at `Ghost/Saved.lean:160` is unused),
    §10 (`monoNat_auth_lb_valid` at l. 112-115, 131, 145).

---

# Outside the scope, for the lead

- `docs/two-foundations.md:1600`: a stray line `>>>`.
- `docs/two-foundations.md` §6 says that no test uses `fupd_pure_keep`; the README lists it
  among the main theorems. It has no user in the package (C4).
- `Lib/GhostVar.lean` and `Lib/GhostMap.lean` are imported only by `Core.lean` and by
  `Tests/Model/Ghost/Libraries.lean` (§10); `Lib/Token.lean` and `Lib/GhostVar.lean` fix
  `iProp B GF` although the proofs are general (§7).
- `Model/Formula/Binders.lean` is titled "# Open type codes".
- **The conclusion of the combination has no consumer on the user's side** (the package-wide
  form of §13, finding 1; from the lead's table and census, names confirmed by text search; I
  did not read `HeapLang/Sig/` in full, so this is for the lead to check). "What is generated
  fits, so what is known fits" is `fits_generated` (`Model/Combined/KnownFits.lean:40`). In the
  census it has five users, and every chain of users from it ends in a test:
  - `fits_known`, `same_known_of_fitsAll` (same file): tests only; `fits_knownAt`,
    `storable_and_fits_known`: tests only.
  - `Theory.fits_generated`, then `Theory.fits_known` (`Model/Formula/Theory.lean:163, 166`),
    then (a) the instance `Theory.interp_known_stratified` (l. 170), whose 14 users are all
    tests (among them the checks of C3), and (b) the extension `Theory.above`, whose users are
    tests and `Theory.above_above`, whose one user is a test.
  - `Claims.AtRank.fits_generated` and `fits_tgenerated`, then `Claims.AtRank.fits_known`
    (`ProgramLogic/Knowledge/AtRank.lean:64`; 3 users, tests) and `fits_tknown` (1 user, a
    test).

  At the interface, `Sig.theoryOf_preservesFits` (`HeapLang/Sig/Basic.lean:194`) has 2 users,
  both in `Tests/Interface/Extended.lean` (l. 39, 65).

  The premise, on the other hand, is carried everywhere: every library of claims proves that
  its validity preserves fitting (`updatesValidity_preservesFits`, `callsValidity_preservesFits`,
  …), and `Sig` has the field `extValidities_preservesFits` (`HeapLang/Sig/Basic.lean:231`),
  which a user who adds a library must fill. The reason, as far as I can see: with the formula
  layer a claim is stored as syntax, and reading syntax needs no rank; the fitting is needed
  only to store natively a proposition that mentions what is known (`HasRank.fupd` at the
  decoder: tests only) and to build the level above (an extension). So no example, no library
  of `HeapLang/Lib/` and no limit depends on the theorem that the documents present as the
  point where the two foundations meet. Either an example should consume it (a masked update
  or a task stored natively, as `Tests/ProgramLogic/Knowledge/StoredTask.lean:85` does with
  `Claims.AtRank.fits_known`), or the documents should say that the formula layer has made it
  optional, and then the obligation in `Sig` is a cost with no user.
- The census counts no user for declarations that are used only inside tactic blocks of
  `example`s or only by tactics (C4, last paragraph).

End of notes.

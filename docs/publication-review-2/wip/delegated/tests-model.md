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

<!-- NOTES-CONTINUE -->

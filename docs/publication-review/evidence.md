# Checks and small reproductions

[Review](README.md) · [Scope of the checks](package.md)

I used the repository layout, dependencies and toolchain at `c82abbd7289bdd4115a71a73fe752dbd5fd82595`. Run in a worktree with its own build directory.

```sh
cd no-step-index
export LEAN_NUM_THREADS=8
scripts/check-all.sh
```

The gate passed, including the 464-job build, layout, citations, guide, lint, naming, axiom scan, separate total-calls check and statement scan. The build emitted no `declaration uses 'sorry'` warnings. The lint pass accepts 13 unused-argument reports and the naming pass accepts 45 findings. The axiom traversal covered 5,941 package constants including 118 designated main entries and 22 entries selected by the closed-name heuristic. No package axioms, direct uses of `sorryAx` or dependencies outside `propext`, `Classical.choice` and `Quot.sound` were reported. The external total-calls check printed those same three for its five roots.

I introduced no check suppressions. The existing local `synthInstance.checkSynthOrder false` settings occur in Model/Logic/Own (307, 313, 319, 325), Model/Inv/FUpd (252), ProofMode/Invariants (40, 56) and ProofMode/Codes (31). Document what later input determines the output at each site. Disabling that instance-order diagnostic does not change kernel checking. Display options such as `pp.mvars false` concern message rendering.

Each block below was checked as an independent file with `lake env lean path/to/File.lean` from the package directory. I extracted the twelve Lean blocks from this document and checked them again. Ten passed without warnings. The missing binder type and the Boolean fetch-add deliberately produced the errors described below. The files are reproduced here so they can be run without changing the library.

## What depends on the foundations

The layer checker counts 59 modules reached by imports. StatementBase counts definitions reached from the types of four closing results, following definitions under its filtering policy.

| Closing theorem in Sig | Definitions | Of those on the path | Path modules | Additional modules |
|---|---:|---:|---:|---:|
| triple_adequacy | 291 | 243 | 44 | 4 |
| wp_adequacy | 293 | 243 | 44 | 4 |
| twp_total | 282 | 235 | 43 | 4 |
| total_triple_adequacy | 282 | 236 | 44 | 4 |

The four additional modules are HeapLang.Adequacy, HeapLang.Basic, HeapLang.Sig.Basic and Lib.Heap.Heap. Here is a third measurement. Follow references from types **and values including proofs** among package constants, counting helpers too. Include every constant originating in a Sig module, even one declared in a different namespace.

* 340 signature roots reach 1,616 package constants. Five of the 59 have no reached constant. They are Model.Inv.FUpdLe, Model.Inv.Limits, Model.Knowledge.Cut, ProgramLogic.Knowledge.Positions and ProgramLogic.WeakestPre.Simulation.
* Four closing roots reach 964 constants. The same five and six more are absent. The extra six are ProgramLogic.WeakestPre.Fits, Model.Knowledge.BIKnowledge, ProgramLogic.Knowledge.AtRank, Model.Formula.Code, Model.Formula.Meaning and Model.Tower.FitsFix.

A module may supply notation, tactics, attributes, instances for other users, elaboration behavior or important theory without leaving a constant in this traversal. Changing imports requires rebuilding. In particular, the first list does not authorize deleting Positions while Calls still uses its lemmas. The useful correction is to label each graph by the question it answers.

```lean
import NoStepIndex
open Lean

def ownerOf (env : Environment) (n : Name) : Name :=
  match env.getModuleIdxFor? n with
  | some i => env.header.moduleNames[i.toNat]!
  | none => .anonymous

run_cmd do
  let env ← getEnv
  let mut core : NameSet := {}
  let mut api := #[]
  for (n, _) in env.constants.map₁.toList do
    let m := ownerOf env n
    if [`NoStepIndex.IProp, `NoStepIndex.Model, `NoStepIndex.ProgramLogic].any (·.isPrefixOf m) then
      core := core.insert m
    if (`NoStepIndex.HeapLang.Sig).isPrefixOf m then api := api.push n
  let closing := #[``NoStepIndex.Sig.wp_adequacy, ``NoStepIndex.Sig.triple_adequacy,
    ``NoStepIndex.Sig.twp_total, ``NoStepIndex.Sig.total_triple_adequacy]
  for seeds in [api, closing] do
    let mut todo := seeds
    let mut seen : NameSet := {}
    let mut used : NameSet := {}
    while !todo.isEmpty do
      let n := todo.back!
      todo := todo.pop
      if seen.contains n then continue
      let m := ownerOf env n
      if m.getRoot != `NoStepIndex then continue
      seen := seen.insert n
      used := used.insert m
      if let some ci := env.find? n then
        todo := todo ++ ci.getUsedConstantsAsSet.toList.toArray
    let missing := core.toList.filter (!used.contains ·)
    logInfo m!"{seeds.size} roots, {seen.toList.length} constants. Missing {missing.length} of {core.toList.length} modules {missing}"
```

## Two weaker order laws, two registry witnesses and a missing inference case

Both comparisons elaborate without a monotonicity hypothesis on the larger closure. The explicit registry witnesses show a limitation of the proposed uniqueness convention across label types. They do not make either individual selection inconsistent. The last proof first requires inference to fail and then constructs exactly the requested conclusion. The Nat instances are from the prototype's own test module.

```lean
import NoStepIndex.Model.Order.GPaco
import NoStepIndex.Model.Inv.Fits
import NoStepIndex.Tests.Model.Ranks.Naturals

open Iris NoStepIndex
namespace NoStepIndex.Lattice

theorem compareClosures {L : Type _} [CompleteLattice L] {c d : L → L} {r : L}
    (h : ∀ x, c x ≤ d x) : rclo c r ≤ rclo d r :=
  lfp_mono fun x => sup_le_sup_left (h x)

example {L : Type _} [CompleteLattice L] {c d F : L → L} {r g : L}
    (hF : Monotone F) (h : ∀ x, c x ≤ d x) : gpaco F c r g ≤ gpaco F d r g :=
  Std.le_trans (rclo_monotone (sup_le_sup_right (pgfp_mono fun _ => hF (compareClosures h))))
    (compareClosures h)
end NoStepIndex.Lattice

namespace NoStepIndex
noncomputable section
abbrev PairReg := GProd (Over NativeOnly RegF) (Over Option RegF)
example : InvIn PairReg NativeOnly := InvIn.left
example : InvIn PairReg Option := InvIn.right

example {B : Type} [UCMRA B] {GF U : Type → Type} [∀ X, UCMRA (GF X)] [InvIn GF U]
    {d : Label Nat B GF U → IProp Nat B GF} [DecBelow d 0]
    {P : IProp Nat B GF} [HasRank P 1] : HasRank (fupd (.rank 0) d ⊤ ⊤ P) 1 := by
  fail_if_success exact inferInstance
  exact ⟨fits_fupd_of_le (Nat.zero_le 1) (Nat.zero_lt_succ 0) HasRank.fits⟩
end
end NoStepIndex
```

## One proposition, two tags

The proof uses only the public formula layer. The ordinary coercion picks a native leaf while the explicit class-based conversion picks a connective node. Their predicates agree at every knowledge. Their forms differ by constructor discrimination. This proves a syntactic distinction. It does not by itself prove inequivalence of two ownership assertions. See also [the limit on rewriting under handles](model-tests.md#file-141).

```lean
import NoStepIndex.Model.Formula.Meaning
open Iris NoStepIndex NoStepIndex.Formula
universe u v
variable {I : Type u} [Rank I] {S A : Signature.{max u v}} {B : Type v} [UCMRA B]
  {GF : Type (max u v) → Type (max u v)} [∀ X, UCMRA (GF X)] {r : I}
  {L : Level S A B GF r} {TyCode : Type (max u v)}
  {El : Type (max u v) → TyCode → Type (max u v)} [Connectives L El]

example (φ : Prop) :
    let p := (↑(iprop(⌜φ⌝) : IProp I B GF) : Code L)
    let q := Code.ofHasCode (L := L) iprop(⌜φ⌝)
    p.pred = q.pred ∧ p.form ≠ q.form := by
  intro p q
  constructor
  · rfl
  · unfold p q
    apply Form.native_ne_put (S := S) (A := A) (F := connectives El) (o := .pure φ)
```

## Copying printed binders

Both checks print `code(∃ _x, True) : Code S.level`. The last line fails with an unresolved implicit type argument and `Failed to infer type of binder`. Retain the domain on output. A round-trip test should require a fully elaborated definition and compare its form with the original.

```lean
import NoStepIndex.HeapLang.Sig.Notation
open Iris NoStepIndex NoStepIndex.Formula
open scoped NoStepIndex.Sig
variable {S : Sig}
#check (code(∃ _x : Nat, True) : S.Code)
#check (code(∃ _x : Bool, True) : S.Code)
example : S.Code := code(∃ _x, True)
```

## Wrong explanation for a rejected write

This negative example fails as expected, but the message says the share is `DFrac.own 1` and requests the whole points-to. The missing condition is an integer in the cell. Check the content after recognizing a full spatial share and mention the actual and required content in this branch.

```lean
import NoStepIndex.HeapLang.HeapLang
namespace NoStepIndex
open Iris BI Iris.ProofMode Iris.ProgramLogic
open Iris.HeapLang (Loc Exp Val)
open HeapLangNotation
open Ordinals (Ordinal)
variable {B : Type} [UCMRA B] {GF : Type 1 → Type 1} [∀ X, UCMRA (GF X)]
  {U : Type 1 → Type 1} [InvIn GF U] [HeapLangIn B]
variable {β : Bound Ordinal.{0}} {d : Label Ordinal.{0} B GF U → iProp B GF}
  {J : CallSpec B GF Exp Val} {E : NSet Name} {r g : Conf B GF Exp Val → iProp B GF}
example (l : Loc) (Φ : Val → iProp B GF) :
    l ↦ hl_val(#true) ⊢ gwp β d J r g E hl(faa(#l, #1)) Φ := by
  iintro Hl
  wp_faa
end NoStepIndex
```

## The two closing boundaries

All-true knowledge is generated. At this knowledge the relative partial WP of **any nonvalue** can have postcondition False, since it can spend its own token. This includes stuck programs. The shipped partial closing theorem correctly requires canonical knowledge. The final example strengthens the total interface at arbitrary knowledge using empty ambient calls. All three examples elaborate.

```lean
import NoStepIndex.HeapLang.Sig.Claims
namespace NoStepIndex
open Iris BI Iris.ProgramLogic Iris.ProgramLogic.Language Formula
open Iris.HeapLang (Exp Val State)
variable {S : Sig} {e : Exp}

example (S : Sig) : S.Generated (fun _ => iprop(True)) :=
  ⟨S.theory.generated_true⟩

example (S : Sig) (h : toVal e = none) :
    ⊢ S.wpAt (fun _ => iprop(True)) ⊤ e (fun _ => iprop(False)) :=
  true_intro.trans (Formula.pwp_of_callClaim (L := S.level) (G := fun _ => iprop(True))
    (J := ∅) (E := ⊤) (p := fun _ => Code.pure False) h)

example {G : S.Know} {φ : Val → Prop} (σ : State)
    (h : ⊢ S.twpAt G ⊤ e fun v => iprop(⌜φ v⌝)) :
    Adequate e σ φ ∧ Relation.StronglyNormalizing ErasedStep ([e], σ) :=
  ⟨pwp_adequacy_heap (d := S.level.dec G) (β := S.bound) (h.trans twp_gwp),
   Sig.twpAt_total h σ⟩
end NoStepIndex
```

## Two provably different bounds both print as S.bound

This is a false abbreviation at the public interface. The first two checks print `S.Code : Type 1`, then both bounds print as `S.bound : Bound Ordinals.Ordinal`. Disabling notation reveals the constructed level. The proof below establishes inequality, since the displayed signature has rank at least omega and the constructed level has rank zero. The printer has no effect on the kernel proof. A useful regression test prints this pair both with and without notation and requires the two bounds to remain distinguishable.

```lean
import NoStepIndex.HeapLang.Sig.Printing
open Iris NoStepIndex NoStepIndex.Formula
open scoped NoStepIndex.Sig
variable (S : Sig)

#check Code (Sig.levelOf S.ExtRes S.ExtGF .none .none Rank.zero .none)
#check S.Code
#check (Sig.levelOf S.ExtRes S.ExtGF .none .none Rank.zero .none).bound
#check S.bound
set_option pp.notation false in
#check (Sig.levelOf S.ExtRes S.ExtGF .none .none Rank.zero .none).bound

open Ordinals.Ordinal
example :
    (Sig.levelOf S.ExtRes S.ExtGF .none .none Rank.zero .none).bound ≠ S.bound := by
  intro h
  have eq : Rank.succ (0 : Ordinals.Ordinal.{0}) = Rank.succ S.rank := Bound.rank.inj h
  have hpos : (0 : Ordinals.Ordinal.{0}) < S.rank :=
    Std.lt_of_lt_of_le (ofNat_lt_omega 0) S.omega_le.le
  exact (Std.ne_of_lt (Std.lt_of_le_of_lt (Rank.succ_le_iff.2 hpos)
    (Rank.lt_succ S.rank))) eq
```

## Even zero is absent from the upper stratum

[Strata](model-tests.md#file-122) proves a one-way implication. In fact any known upper claim must be valid at top because the empty meet is generated. Validity there demands that top omit the successor, which is impossible. This checked proof uses no fact about the lower stratum. Keep this as a test of the difference between consistent solutions and the meet construction. If the intended upper set is exactly the singleton, make the zero case independent of negative self-reference and prove both directions.

```lean
import NoStepIndex.Tests.Model.Knowledge.Strata
open NoStepIndex NoStepIndex.Lattice NoStepIndex.Tests.Model.Knowledge.Strata
example (n : Nat) : ¬ Known true n := by
  rw [upper_eq]
  intro h
  have hv := set_le_iff.mp generated_top.known_le_apply n h
  exact hv.2 (set_le_iff.mp (le_top (fun _ : Nat => True)) (n + 1) trivial)
```

## Fit can hold at either exceptional bound

[RankInference, lines 317–325](model-tests.md#file-130) tests failure of synthesis. For equal masks and postcondition True, introduction and validity make the update equal to True at **every** bound. This includes top and rank zero. The earlier rank-one example also handles arbitrary masks with a fitting post at the zero bound. Compare the non-fit theorem for a False post in [Inv.Limits](storage.md#file-28).

```lean
import NoStepIndex.Model.Inv.Fits
open Iris BI NoStepIndex
example {I B : Type} [Rank I] [UCMRA B] {GF U : Type → Type}
    [∀ X, UCMRA (GF X)] [InvIn GF U] {d : Label I B GF U → IProp I B GF}
    (β : Bound I) (E : NSet Name) (r : I) : Fits r (fupd β d E E iprop(True)) := by
  have h : fupd β d E E iprop(True) = iprop(True) :=
    Pred.ext fun w => ⟨fun hw => ⟨trivial, (fupd β d E E iprop(True)).holds_valid hw⟩,
      (show ∀ x, (iprop(True) : IProp I B GF).holds x →
          (fupd β d E E iprop(True)).holds x from fupd_intro) w⟩
  rw [h]
  exact fits_true _
```

## One-use lock conversions

These are the [lock interface tests](interface-tests.md#file-176) with linear conversion wands. Both pass. In release the spatial wand must be sent to the precondition subgoal. The resource identity in the handle stays fixed.

```lean
module

public import NoStepIndex.HeapLang.Lib.Lock


@[expose] public noncomputable section

namespace NoStepIndex
namespace OneUse
open Iris Iris.BI Iris.ProofMode
open Iris.HeapLang (Val)
open HeapLangNotation
open scoped Sig
open HeapLang (Lock)

variable {S : Sig} [L : Lock S] {G : S.Know} {P : S.Know → S.iProp}

theorem acquire_spec_wand (γ : L.name) (lk : Val) (R : S.Code) [R.Means P] {Q : S.iProp} :
    {{ L.isLock γ lk R ∗ (P G -∗ Q) }} hl(&L.acquire &lk) @ G ; ⊤
    {{ RET hl_val(#()); L.locked γ ∗ Q }} := by
  wp_start
  iintro %Φ ⟨Hlk, Hc⟩ HΦ
  wp_apply L.acquire_spec γ lk R $$ Hlk with ⟨Hγ, HR⟩
  iapply HΦ
  iframe Hγ
  iapply Hc $$ HR

theorem release_spec_wand (γ : L.name) (lk : Val) (R : S.Code) [R.Means P] {Q : S.iProp} :
    {{ L.isLock γ lk R ∗ L.locked γ ∗ (Q -∗ P G) ∗ Q }} hl(&L.release &lk) @ G ; ⊤
    {{ RET hl_val(#()); True }} := by
  wp_start
  iintro %Φ ⟨Hlk, Hγ, Hc, HQ⟩ HΦ
  wp_apply L.release_spec γ lk R $$ [Hlk Hγ HQ Hc]
  · iframe Hlk Hγ
    iapply Hc $$ HQ
  iexact HΦ

end OneUse
end NoStepIndex

end
```

## A queue that discards every task

This is an implementation of the actual [TaskQueue class](libraries.md#file-112) for **every** signature. It allocates no storage, ignores its inputs and always takes the left branch. The linear inputs can be discarded by affinity. This is a useful test of what is observable to generic clients. It says nothing adverse about the implementations' actual instructions. The common contract can support task safety even if no task is ever delivered.

```lean
import NoStepIndex.HeapLang.Lib.TaskQueue
namespace NoStepIndex.HeapLang
open Iris Iris.BI Iris.ProofMode Formula HeapLangNotation
open scoped Sig

@[instance_reducible] noncomputable def discardAll (S : Sig) : TaskQueue S where
  newQueue := hl_val(λ _, #())
  put := hl_val(λ _ _, #())
  take := hl_val(λ _, injl(#()))
  isQueue _ := iprop(True)
  isQueue_persistent _ := by infer_instance
  isQueue_hasCode _ := by infer_instance
  newQueue_spec := by
    wp_start
    iintro %Φ - HΦ
    wp_rec
    iapply HΦ
    itrivial
  put_spec _ _ _ := by
    wp_start
    iintro %Φ - HΦ
    wp_rec
    wp_pures
    iapply HΦ
    itrivial
  take_spec _ := by
    wp_start
    iintro %Φ - HΦ
    wp_rec
    wp_pures
    iapply HΦ
    ileft
    ipureintro
    rfl
end NoStepIndex.HeapLang
```

## A nested total WP changes how a partial triple opens

The first proof invokes `wp_start` on a disjunction. The second checks that the generalized partial WP remains in the target after `wp_start`. Applying `Sig.triple_intro` by hand then works. Neither proof relies on the total WP being true. A regression should reject the first use and leave the ordinary partial WP at empty hypotheses in the second proof. See [the tactic](interface.md#file-97).

```lean
import NoStepIndex.HeapLang.Sig.Triple
import NoStepIndex.HeapLang.Tactics
open Iris Iris.BI Iris.ProofMode NoStepIndex
open scoped NoStepIndex.Sig
open Iris.HeapLang (Val Exp)
variable {S : Sig} (G : S.Know) (e : Exp) (Q : Val → S.iProp)

example : ⊢ True ∨ S.twpAt G ⊤ e Q := by
  wp_start
  ileft
  itrivial

example (v : Val) :
    {{ S.twpAt G ⊤ e Q }} (Iris.HeapLang.Exp.val v) @ G ; ⊤ {{ RET v; True }} := by
  wp_start
  run_tac do
    let t ← Lean.Elab.Tactic.getMainTarget
    unless (t.find? (·.isAppOf ``Sig.gwpAt)).isSome do
      throwError "expected the generalized partial WP"
  apply Sig.triple_intro
  iintro %Φ - HΦ
  wp_value
  iapply HΦ
  itrivial
```

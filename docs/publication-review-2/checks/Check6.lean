import NoStepIndex.Tests.ProgramLogic.Formula.Decorator
import NoStepIndex.Limits.ProgramLogic.PlainNotKnownTask
import NoStepIndex.Tests.ProgramLogic.Knowledge.Mutual
import NoStepIndex.Tests.ProgramLogic.Knowledge.Ambient
import NoStepIndex.Extensions.ProgramLogic.Knowledge.Replacement
import NoStepIndex.ProgramLogic.WeakestPre.Fits
import NoStepIndex.Tests.ProgramLogic.Formula.Ambient
import NoStepIndex.Tests.ProgramLogic.WeakestPre.BackEdge
import NoStepIndex.HeapLang.Sig.Notation
import NoStepIndex.HeapLang.Sig.Invariants

/-! # Checks for chapter 6, §6.3 (the tests of the program logic)

Run from `no-step-index/`:  `lake env lean ../docs/publication-review-2/checks/Check6.lean`
Expected: no output. -/

open NoStepIndex NoStepIndex.Formula
open Iris Iris.BI Iris.ProofMode
open Iris.HeapLang (Loc Exp Val)
open HeapLangNotation

/-! ## C21. The bridges of the two tests of `Theory.withdraw_inject` and `Theory.deposit_inject`

`Tests/ProgramLogic/Formula/Decorator.lean` applies the two rules once each, under a hypothesis
called a bridge. The bridge of `withdraw_wp` is false; the bridge of `deposit_wp` says that the
conclusion needs no rule. -/
namespace C21
open Tests.ProgramLogic.Formula Tests.ProgramLogic.Formula.World
open Tests.ProgramLogic.Formula.Decorator
open Limits.ProgramLogic.PlainNotKnownTask

/-- The hypothesis of `Decorator.withdraw_wp` holds for no world: at the function `λ _, !#l` it is
what `Limits/ProgramLogic/PlainNotKnownTask.lean` refutes. -/
theorem withdraw_bridge_false : ¬ ∀ f : Val, inputWp f ⊢ World.known (input f) := fun bridge =>
  not_known_of_plain ⟨0⟩ ((plain_input (reader ⟨0⟩)).symm ▸ bridge (reader ⟨0⟩))

/-- The hypothesis of `Decorator.deposit_wp` at `f` is that the output claim is known from
nothing. -/
theorem deposit_bridge_iff (m f : Val) :
    (decoratedWp m f ⊢ World.known (decorated m f)) ↔ (⊢ World.known (decorated m f)) := by
  rw [← plain_decorated]
  exact plain_entails_iff theory ((boxCode (decorated m f)).read _) rfl (theory.known_plain _)

/-- And then the conclusion of `deposit_wp` holds of anything, with no rule of replacement. -/
theorem deposit_wp_trivial (m : Val) (output : ∀ f, ⊢ World.known (decorated m f))
    (P : WProp) : P ⊢ contract m World.known := by
  iintro -
  imodintro
  iintro %f -
  iapply output f

end C21

/-! ## C22. The test of two rules of linking does not need them

`docs/two-foundations.md` (the table "Parts that call each other") gives
`Tests.ProgramLogic.Knowledge.Mutual.parity_close` as the example of `CallSpec.pwp_close_union` and
`Mutual.even_valid` as the example of `Claims.valid_of_fupdLe`. Both statements are proved here by
the plain rules: `CallSpec.pwp_close` at the union, and the monotonicity of a step in its call
specification. -/
namespace C22
open Iris.ProgramLogic Iris.ProgramLogic.Language
open Iris.Std.LawfulSet
open Ordinals
open Tests.ProgramLogic.Knowledge.Mutual

variable {B : Type} [UCMRA B] {GF : Type 1 → Type 1} [∀ X, UCMRA (GF X)]
  {U : Type 1 → Type 1} [InvIn GF U] [HeapLangIn B]
variable {β : Bound Ordinal.{0}} {d : Label Ordinal.{0} B GF U → iProp B GF}

/-- `Mutual.parity_close`, by `CallSpec.pwp_close`: neither part takes its step against the
other. -/
theorem parity_close' {J : CallSpec B GF Exp Val} {E' : NSet Name} {e : Exp}
    {Φ : Val → iProp B GF} :
    pwp β d (evenSpec ∪ oddSpec ∪ J) ⊥ E' e Φ ⊢ pwp β d J ⊥ E' e Φ :=
  CallSpec.pwp_close fun _ _ _ => or_elim
    (by
      iintro ⟨%n, Htok, %he, HQ⟩
      obtain ⟨rfl, -, -⟩ := he
      iapply wpStep_mono_callSpec (CallSpec.empty_le J)
      iapply even_spec _ odd (CallSpec.le_trans CallSpec.le_union_right CallSpec.le_union_left)
      iframe Htok
      iapply HQ
      ipureintro; rfl)
    (by
      iintro ⟨%n, Htok, %he, HQ⟩
      obtain ⟨rfl, -, -⟩ := he
      iapply wpStep_mono_callSpec (CallSpec.empty_le J)
      iapply odd_spec _ even (CallSpec.le_trans CallSpec.le_union_left CallSpec.le_union_left)
      iframe Htok
      iapply HQ
      ipureintro; rfl)

/-- `Mutual.even_valid`, by the definition of validity and the monotonicity of a step in its call
specification: the bound, the decoder, the mask and the postcondition are those of the claim. -/
theorem even_valid' {J : CallSpec B GF Exp Val} (G : Claim → iProp B GF) (n : Int) :
    G (.odd (n - 1)) ⊢ (parity d).valid β J G (.even n) := by
  rw [Claims.valid_eq]
  iintro HG -
  iapply wpStep_mono_callSpec (CallSpec.empty_le J)
  iapply even_spec (fun m => G (.odd m)) odd
    (partSpec_le_relative (J := J) G odd even isOdd Claim.odd (fun _ => rfl) fun _ _ => rfl)
  iframe HG
  ipureintro; rfl

end C22

/-! ## C23. A later is accepted as the body of an invariant and stores nothing

The later modality of the model is `True` (chapter 1, T7). At the interface: `code(▷ B)` is a code
for every proposition `B`, of rank zero, and the invariant of `▷ False` is allocated from
nothing. -/
namespace C23
open Iris.ProgramLogic
open scoped Sig

variable {S : Sig}

/-- Any proposition holds later, from anything. -/
theorem later_anything {P : S.iProp} (B : S.iProp) : P ⊢ ▷ B :=
  fun _ h => Pred.later_holds.mpr (Pred.holds_valid _ h)

/-- `▷ B` is a code, whatever `B` is. -/
noncomputable example (B : S.iProp) : S.Code := code(▷ B)

/-- The invariant of `▷ False`, from nothing. -/
theorem inv_later_false (N : Namespace) : ⊢@{S.iProp} |={⊤}=> inv N (▷ False) := by
  imod Sig.inv_alloc N code(▷ False) $$ [] with #H
  · iapply later_anything
  imodintro
  iexact H

end C23

/-! ## C24. A bridge that is proved

In the tests of replacement a bridge is a hypothesis (C21; `Tests/ProgramLogic/Knowledge/
Replacement.lean` l. 32). The library has a supplier of bridges that nothing uses,
`Claims.plain_known_of_fupdLe`: for a family whose decoder and conditions do not read the
knowledge. The family of `Tests/ProgramLogic/Knowledge/Ambient.lean` is one, and a deposit at it
needs no hypothesis. -/
namespace C24
open Iris.ProgramLogic Iris.ProgramLogic.Language
open Ordinals
open Tests.ProgramLogic.Knowledge.Ambient

variable {B : Type} [UCMRA B] {GF : Type 1 → Type 1} [∀ X, UCMRA (GF X)]
  {U : Type 1 → Type 1} [InvIn GF U] [HeapLangIn B]
variable {β : Bound Ordinal.{0}} {d : Label Ordinal.{0} B GF U → iProp B GF} {E : NSet Name}
  {J : CallSpec B GF Exp Val}

/-- The plain weakest precondition of a claim of the family is the known claim. -/
theorem bridge (f : Val) (n : Int) :
    (claims d E f).plain β J ((claims d E f).known β J) n ⊣⊢ (claims d E f).known β J n :=
  Claims.plain_known_of_fupdLe (fun _ _ => FUpdLe.refl β d) (fun _ _ => .rfl) fun _ _ _ => .rfl

/-- A wand between two claims is deposited, the bridge at its output proved. -/
theorem deposit_wand (f : Val) (n m : Int) :
    ((claims d E f).plain β J ((claims d E f).known β J) n -∗
        (claims d E f).plain β J ((claims d E f).known β J) m) ⊢
      ((claims d E f).known β J n -∗ (claims d E f).known β J m) :=
  Claims.deposit (s := ⟨(· = m), (· = n)⟩) (P := fun G => iprop(G n -∗ G m))
    (Moves.wand (Moves.claim rfl) (Moves.claim rfl)) fun _ hc => hc ▸ (bridge f m).1

end C24

/-! ## C25. A call specification written with `CallSpec.triples` preserves fitting

A theory of the calls against a call specification `J` asks `J.PreservesFits`. The library has the
instances for `∅` and `∪`; for the constructor with which every specification of the package is
written the instance is proved in a test, for one specification
(`Tests/ProgramLogic/Formula/Ambient.lean` ll. 32–34). The general statement, and the test's
instance from it. -/
namespace C25
open Iris.ProgramLogic Iris.ProgramLogic.Language
open Ordinals

variable {B : Type} [UCMRA B] {GF : Type 1 → Type 1} [∀ X, UCMRA (GF X)]
variable {Expr State Obs Val : Type _} [Language Expr State Obs Val]

theorem preservesFits_triples {α : Type _} {P : α → iProp B GF} {e : α → Expr}
    {E : α → NSet Name} {Φ : α → Val → iProp B GF} {b : Ordinal.{0}}
    (hP : ∀ i, Fits b (P i)) (hΦ : ∀ i v, Fits b (Φ i v)) :
    (CallSpec.triples P e E Φ).PreservesFits b where
  fits _ _ _ _ _ ha := Fits.exists fun i => (hP i).sep
    ((fits_pure _ _).sep (Fits.forall fun v => (hΦ i v).wand (ha v)))

open Tests.ProgramLogic.Formula.Ambient in
example (f : Iris.HeapLang.Val) (b : Ordinal.{0}) : (ambient f).PreservesFits b :=
  preservesFits_triples (fun _ => fits_emp _) fun _ _ => fits_pure _ _

end C25

/-! ## C26. The test of the guarded bind is about a program that never returns

`Tests/ProgramLogic/WeakestPre/BackEdge.lean` (`loop_pwp`) asks that `e₀`, not a value, returns
only values `v` with `ctx (ofVal v) = ctx e₀`. At an injective context, as every evaluation context
of HeapLang is, no value is such a `v`: the postcondition is `False`, and the statement follows
from the plain bind, with neither `gwp_bind_guarded` nor a coinduction. -/
namespace C26
open Iris.ProgramLogic Iris.ProgramLogic.Language
open ToVal (ofVal)
open Ordinals (Ordinal)

variable {B : Type} [UCMRA B] {GF : Type 1 → Type 1} [∀ X, UCMRA (GF X)]
  {U : Type 1 → Type 1} [InvIn GF U]
variable {Expr State Obs Val : Type _} [Language Expr State Obs Val]
  [ProgramG B GF State Val]
variable {β : Bound Ordinal.{0}} {d : Label Ordinal.{0} B GF U → iProp B GF}
  {J : CallSpec B GF Expr Val} {E : NSet Name} {Φ : Val → iProp B GF}

theorem loop_pwp' {ctx : Expr → Expr} [Context ctx] (hinj : Function.Injective ctx) {e₀ : Expr}
    (he₀ : toVal e₀ = none)
    (hspec : ⊢ pwp β d J ⊥ E e₀ fun v => iprop(⌜ctx (ofVal v) = ctx e₀⌝)) :
    ⊢ pwp β d J ⊥ E (ctx e₀) Φ :=
  hspec.trans <| (pwp_mono fun v => pure_elim' fun hv => by
    rw [← hinj hv, ToVal.toVal_coe] at he₀
    cases he₀).trans (gwp_bind ctx)

end C26

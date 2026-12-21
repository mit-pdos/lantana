module

public import NoStepIndex.HeapLang.Sig.Triple
public import NoStepIndex.HeapLang.Tactics
public import Iris.Algebra.Lib.ExclAuth

/-! # A user's ghost constructor, at every signature that has it

A library of a ghost constructor of its own, `VarF`, whose rules are stated at every ghost
constructor that has it, and a client at a variable signature with it, whose invariant holds a
variable of a rank `s` (`varClient_wpAt`). -/

@[expose] public noncomputable section

namespace NoStepIndex
namespace Tests.Interface.Var
open Iris Iris.BI Iris.ProofMode ORA
open Iris.ProgramLogic Iris.ProgramLogic.Language
open Iris.HeapLang (Loc Exp Val State)
open HeapLangNotation
open Ordinals
open scoped Sig

/-! ## The constructor -/

/-- The variables: Iris-Lean's exclusive authoritative element over `X`. -/
abbrev VarF (X : Type 1) : Type 1 := ExclAuth.ExclAuthUR (A := DiscreteO X)

/-- Its algebra in one step, so that instance search does not take `VarF X` apart. -/
instance VarF.instUCMRA (X : Type 1) : UCMRA (VarF X) := inferInstance

/-! ## The library, at every ghost constructor that has it -/

section Library
variable {B : Type} [UCMRA B] {GF : Type 1 → Type 1} [∀ X, UCMRA (GF X)]
  [GhostIn (GNamed VarF) GF] {r : Ordinal.{0}} {γ : GName} {p q : Carrier B GF r}

/-- The authority of the variable `γ` of the rank `r`: it holds `p`. -/
def auth (r : Ordinal.{0}) (γ : GName) (p : Carrier B GF r) : iProp B GF :=
  own (F := VarF) r γ (ExclAuth.auth (DiscreteO.mk p))

/-- The fragment of the variable `γ` of the rank `r`: it holds `p`. -/
def frag (r : Ordinal.{0}) (γ : GName) (p : Carrier B GF r) : iProp B GF :=
  own (F := VarF) r γ (ExclAuth.frag (DiscreteO.mk p))

instance auth_hasRank : HasRank (auth r γ p : iProp B GF) (Rank.succ r) := by
  unfold auth; infer_instance

instance frag_hasRank : HasRank (frag r γ p : iProp B GF) (Rank.succ r) := by
  unfold frag; infer_instance

theorem alloc (p : Carrier B GF r) :
    ⊢ (|==> ∃ γ, auth r γ p ∗ frag r γ p : iProp B GF) :=
  (ownNamed_alloc fun _ => ExclAuth.valid).trans
    (BIUpdate.mono (exists_mono fun _ => ownNamed_op.1))

theorem agree : (auth r γ p ∗ frag r γ q : iProp B GF) ⊢ ⌜p = q⌝ :=
  ownNamed_valid_op.trans <| pure_mono fun hv =>
    congrArg DiscreteO.car (ExclAuth.agree hv)

theorem update (p' : Carrier B GF r) :
    (auth r γ p ∗ frag r γ q : iProp B GF) ⊢ |==> (auth r γ p' ∗ frag r γ p') :=
  (ownNamed_update_op ExclAuth.update).trans (BIUpdate.mono ownNamed_op.1)

end Library

/-! ## A client at every signature with the variables -/

/-- Allocate a cell holding `0`, store `1` into it, load it. -/
def varClient : Exp := hl(let x := ref(#0); x ← #1; !x)

/-- The namespace of the invariant of the client. -/
abbrev varN : Namespace := nroot.@"var"

variable {S : Sig} [GhostIn (GNamed VarF) S.GF] (s : Ordinal.{0})

/-- The body of the invariant: the variable `γ` holds a proposition of the rank `s`, which holds. -/
abbrev varBody (γ : GName) : S.iProp :=
  iprop(∃ p : Carrier S.Base S.GF s, auth s γ p ∗ lift s p)

/-- The cell holding `n`, as a proposition of the rank `s`. -/
abbrev cell (l : Loc) (n : Int) : Carrier S.Base S.GF s :=
  repr s iprop(l ↦# n)

/-- The thread keeps the fragment of the variable, so it knows what the invariant holds. -/
theorem varClient_wpAt [RankIn (Rank.succ s) S.bound] :
    ⊢ WP varClient {{ v, ⌜v = hl_val(#1)⌝ }} := by
  unfold varClient
  wp_alloc l with Hl
  wp_pures
  imod alloc (cell (S := S) s l 0) with ⟨%γ, Ha, Hf⟩
  imod Sig.inv_alloc varN ↑(varBody s γ) $$ [Ha Hl] with #Hinv
  · iexists cell s l 0
    iframe Ha
    rw [lift_repr (fits_pointsTo _ _ _)]
    iexact Hl
  wp_bind
  iinv Hinv with ⟨%p, Ha, Hp⟩ Hclose
  ihave %e := agree $$ [$Ha $Hf]
  subst e
  ihave Hl := (BiEntails.of_eq (lift_repr (fits_pointsTo _ _ _))).1 $$ Hp
  wp_store
  imod update (cell s l 1) $$ [$Ha $Hf] with ⟨Ha, Hf⟩
  imod Hclose $$ [Ha Hl]
  · iexists cell s l 1
    iframe Ha
    rw [lift_repr (fits_pointsTo _ _ _)]
    iexact Hl
  imodintro
  wp_pures
  iinv Hinv with ⟨%p, Ha, Hp⟩ Hclose
  ihave %e := agree $$ [$Ha $Hf]
  subst e
  ihave Hl := (BiEntails.of_eq (lift_repr (fits_pointsTo _ _ _))).1 $$ Hp
  wp_load
  imod Hclose $$ [Ha Hl]
  · iexists cell s l 1
    iframe Ha
    rw [lift_repr (fits_pointsTo _ _ _)]
    iexact Hl
  imodintro
  ipureintro; rfl

/-- With the variable of the rank `0`, which every bound contains. -/
theorem varClient_wp : ⊢ WP varClient {{ v, ⌜v = hl_val(#1)⌝ }} :=
  varClient_wpAt (S := S) 0

end Tests.Interface.Var
end NoStepIndex

end

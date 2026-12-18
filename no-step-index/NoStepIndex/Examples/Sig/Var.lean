module

public import NoStepIndex.HeapLang.Sig.Adequacy
public import NoStepIndex.HeapLang.Tactics
public import Iris.Algebra.Lib.ExclAuth

/-! # A user's ghost constructor, at every signature that has it

A library of a ghost constructor of its own: `VarF X`, Iris-Lean's exclusive authoritative
element over `X`, which uses its argument: a variable holds a proposition of a rank, as an
element of the carrier of that rank. Its rules (`Var.alloc`, `Var.agree`, `Var.update`) are
stated at every ghost constructor that has it, `[GhostIn (GNamed VarF) GF]`; a signature has it
when its user's ghost constructor does (`Sig.GFOf_ghostIn`), as `heapSig (GF := GNamed VarF)`.

The client (`varClient_wp`) is at a variable signature with the one hypothesis
`[GhostIn (GNamed VarF) S.GF]`: the body of its invariant, `varBody γ`, holds the proposition of
the rank `0` that the variable `γ` holds, so it has the rank `1`, and is a code by the bound of
the signature, which contains every finite rank. It is closed at a concrete signature in
`Examples/Sig/Extended.lean`.

## Main statements
`Var.alloc`, `Var.agree`, `Var.update`, `varClient_wp` -/

@[expose] public noncomputable section

namespace NoStepIndex
namespace Examples.Sig.Var
open Iris Iris.BI Iris.ProofMode ORA
open Iris.ProgramLogic Iris.ProgramLogic.Language
open Iris.HeapLang (Loc Exp Val State)
open HeapLangNotation
open Ordinals

/-! ## The constructor -/

/-- The variables: Iris-Lean's exclusive authoritative element over `X`. -/
abbrev VarF (X : Type 1) : Type 1 := ExclAuth.ExclAuthUR (A := DiscreteO X)

/-- Its algebra, given once. -/
instance (priority := high) VarF.instUCMRA (X : Type 1) : UCMRA (VarF X) := inferInstance

/-! ## The library, at every ghost constructor that has it -/

section Library
variable {B : Type} [UCMRA B] {GF : Type 1 → Type 1} [∀ X, UCMRA (GF X)]
  [GhostIn (GNamed VarF) GF] {r : Ordinal.{0}} {γ : GName} {p q : Carrier B GF r}

/-- The authority of the variable `γ` of the rank `r`: it holds `p`. -/
def auth (r : Ordinal.{0}) (γ : GName) (p : Carrier B GF r) : IProp Ordinal.{0} B GF :=
  own (F := VarF) r γ (ExclAuth.auth (DiscreteO.mk p))

/-- The fragment of the variable `γ` of the rank `r`: it holds `p`. -/
def frag (r : Ordinal.{0}) (γ : GName) (p : Carrier B GF r) : IProp Ordinal.{0} B GF :=
  own (F := VarF) r γ (ExclAuth.frag (DiscreteO.mk p))

/-- The authority has the rank above that of the variable. -/
instance auth_hasRank : HasRank (auth r γ p : IProp Ordinal.{0} B GF) (Rank.succ r) := by
  unfold auth; infer_instance

/-- The fragment has the rank above that of the variable. -/
instance frag_hasRank : HasRank (frag r γ p : IProp Ordinal.{0} B GF) (Rank.succ r) := by
  unfold frag; infer_instance

/-- Allocate a variable holding `p`. -/
theorem alloc (p : Carrier B GF r) :
    ⊢ (|==> ∃ γ, auth r γ p ∗ frag r γ p : IProp Ordinal.{0} B GF) :=
  (ownNamed_alloc fun _ => ExclAuth.valid).trans
    (BIUpdate.mono (exists_mono fun _ => ownNamed_op.1))

/-- The authority and the fragment agree. -/
theorem agree : (auth r γ p ∗ frag r γ q : IProp Ordinal.{0} B GF) ⊢ ⌜p = q⌝ :=
  ownNamed_op.2.trans <| ownNamed_valid.trans <| pure_mono fun hv =>
    congrArg DiscreteO.car (ExclAuth.agree hv)

/-- The authority and the fragment together change what the variable holds. -/
theorem update (p' : Carrier B GF r) :
    (auth r γ p ∗ frag r γ q : IProp Ordinal.{0} B GF) ⊢ |==> (auth r γ p' ∗ frag r γ p') :=
  ownNamed_op.2.trans <| (ownNamed_update ExclAuth.update).trans (BIUpdate.mono ownNamed_op.1)

end Library

/-! ## A client at every signature with the variables -/

/-- Allocate a cell holding `0`, store `1` into it, load it. -/
def varClient : Exp := hl(let x := ref(#0); x ← #1; !x)

/-- The namespace of the invariant of the client. -/
abbrev varN : Namespace := nroot.@"var"

variable {S : Sig} [GhostIn (GNamed VarF) S.GF]

/-- The body of the invariant: the variable `γ` holds a proposition of the rank `0`, which
holds. -/
abbrev varBody (γ : GName) : S.iProp :=
  iprop(∃ p : Carrier S.base S.GF (0 : Ordinal.{0}), auth 0 γ p ∗ lift 0 p)

/-- The cell holding `n`, as a proposition of the rank `0`. -/
abbrev cell (l : Loc) (n : Int) : Carrier S.base S.GF (0 : Ordinal.{0}) :=
  repr 0 iprop(l ↦# n)

/-- At every signature with the variables, the client returns `1`: the cell is in the invariant
under the variable, whose fragment the thread keeps, so the thread knows what the invariant holds
and changes it. -/
theorem varClient_wp : ⊢ S.wp ⊤ varClient (fun v => iprop(⌜v = hl_val(#1)⌝)) := by
  unfold varClient
  hl_bind
  iapply gwp_alloc
  iintro %l Hl
  hl_pures
  imod alloc (cell (S := S) l 0) with ⟨%γ, Ha, Hf⟩
  imod Sig.inv_alloc varN ↑(varBody (S := S) γ) $$ [Ha Hl] with #Hinv
  · iexists cell l 0
    iframe Ha
    rw [lift_repr HasRank.fits]
    iexact Hl
  hl_bind
  imod Sig.inv_acc $$ Hinv with ⟨⟨%p, Ha, Hp⟩, Hclose⟩
  ihave %e := agree $$ [$Ha $Hf]
  subst e
  ihave Hl := (BiEntails.of_eq (lift_repr HasRank.fits)).1 $$ Hp
  iapply gwp_store $$ Hl
  iintro Hl
  imod update (cell l 1) $$ [$Ha $Hf] with ⟨Ha, Hf⟩
  imod Hclose $$ [Ha Hl]
  · iexists cell l 1
    iframe Ha
    rw [lift_repr HasRank.fits]
    iexact Hl
  imodintro
  hl_pures
  imod Sig.inv_acc $$ Hinv with ⟨⟨%p, Ha, Hp⟩, Hclose⟩
  ihave %e := agree $$ [$Ha $Hf]
  subst e
  ihave Hl := (BiEntails.of_eq (lift_repr HasRank.fits)).1 $$ Hp
  iapply gwp_load $$ Hl
  iintro Hl
  imod Hclose $$ [Ha Hl]
  · iexists cell l 1
    iframe Ha
    rw [lift_repr HasRank.fits]
    iexact Hl
  imodintro
  ipureintro; rfl

end Examples.Sig.Var
end NoStepIndex

end

module

public import NoStepIndex.HeapLang.Sig.Triple
public import NoStepIndex.HeapLang.Tactics
public import Iris.Algebra.Lib.ExclAuth

/-! # A user's ghost constructor, at every signature that has it

A library of a ghost constructor of its own: `VarF X`, Iris-Lean's exclusive authoritative
element over `X`, which uses its argument: a variable holds a proposition of a rank, as an
element of the carrier of that rank. Its rules (`Var.alloc`, `Var.agree`, `Var.update`) are
stated at every ghost constructor that has it, `[GhostIn (GNamed VarF) GF]`; a signature has it
when its user's ghost constructor does (`Sig.GFOf.ghostIn`), as `heapSig (ExtGF := GNamed VarF)`.

The client (`varClient_wpAt`) is at a variable signature with the hypotheses
`[GhostIn (GNamed VarF) S.GF]` and `[RankIn (Rank.succ s) S.bound]`: the body of its invariant,
`varBody s γ`, holds the proposition of the rank `s` that the variable `γ` holds, so it has the
rank `Rank.succ s`, and is a code by the bound of the signature. At the rank `0`, the bound of
every signature contains it (`varClient_wp`); at the rank `ω`, the bound of a signature of the
rank `Rank.succ ω`. Both are closed at concrete signatures in `Examples/Sig/Extended.lean`. The
client is stated and proved in Iris-Lean's notation and tactics (`WP varClient {{ v, … }}`,
`wp_alloc`, `iinv`, `wp_store`, `wp_load`).

## Main statements
`Var.alloc`, `Var.agree`, `Var.update`, `varClient_wpAt`, `varClient_wp` -/

@[expose] public noncomputable section

namespace NoStepIndex
namespace Examples.Interface.Var
open Iris Iris.BI Iris.ProofMode ORA
open Iris.ProgramLogic Iris.ProgramLogic.Language
open Iris.HeapLang (Loc Exp Val State)
open HeapLangNotation
open Ordinals
open scoped Sig

/-! ## The constructor -/

/-- The variables: Iris-Lean's exclusive authoritative element over `X`. -/
abbrev VarF (X : Type 1) : Type 1 := ExclAuth.ExclAuthUR (A := DiscreteO X)

/-- Its algebra, found in one step: every search for the algebra of the ghost state of a
signature with the variables reaches it, and the name stands for the authoritative construction
over the exclusive one, which instance search would otherwise take apart there. -/
instance VarF.instUCMRA (X : Type 1) : UCMRA (VarF X) := inferInstance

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

variable {S : Sig} [GhostIn (GNamed VarF) S.GF] (s : Ordinal.{0})

/-- The body of the invariant: the variable `γ` of the rank `s` holds a proposition of the rank
`s`, which holds. -/
abbrev varBody (γ : GName) : S.iProp :=
  iprop(∃ p : Carrier S.Base S.GF s, auth s γ p ∗ lift s p)

/-- The cell holding `n`, as a proposition of the rank `s`. -/
abbrev cell (l : Loc) (n : Int) : Carrier S.Base S.GF s :=
  repr s iprop(l ↦# n)

/-- At every signature with the variables whose bound contains the rank above `s`, the client
returns `1`: the cell is in the invariant under the variable of the rank `s`, whose fragment the
thread keeps, so the thread knows what the invariant holds and changes it. -/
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

/-- At every signature with the variables, the client returns `1`, with the variable of the rank
`0`: the bound contains every finite rank. -/
theorem varClient_wp : ⊢ WP varClient {{ v, ⌜v = hl_val(#1)⌝ }} :=
  varClient_wpAt (S := S) 0

end Examples.Interface.Var
end NoStepIndex

end

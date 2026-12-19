module

public import Iris.Algebra.Lib.ExclAuth
public import NoStepIndex.Tests.Model.Ghost.Worlds

/-! # Saved propositions in the proof mode, and a higher-order ghost variable

The saved propositions of `Model/Ghost/Saved.lean` in the proof mode (`docs/two-foundations.md`
§2): a saved proposition of rank `2` has rank `3`, found by instance search, and agreement through
a nested saved proposition gives back the inner one exactly, and the whole of a saved proposition
writes it in place, at its rank. The discipline of ranks itself, what a rank stores and where a
receipt is stored, is `Tests/Model/Foundations/Storage.lean`. A saved proposition keeps its
rank, but a first-order pointer to its name may change it: the second part builds a mutable
higher-order ghost variable, whose rank changes, from Iris-Lean's exclusive authoritative variable
of names in the base, and shares it through an invariant whose body quantifies over the
propositions of rank `2`. -/

@[expose] public noncomputable section

namespace NoStepIndex
namespace Tests.Model.Ghost.Saved
open Iris Iris.BI Iris.ProofMode ORA

universe u

/-! ## Nesting -/

section Nesting
variable {B : Type} [UCMRA B] {GF : Type → Type} [∀ X, UCMRA (GF X)] {U : Type → Type}
  [GhostIn (GNamed (Over U SavedF)) GF] {D : (r : Nat) → LabelAt B GF U r → IProp Nat B GF}

/-- A saved proposition of rank `2` has rank `3`, and one of rank `3` that saves it has rank
`4`, both by instance search. -/
example (γ γ' : GName) (P : IProp Nat B GF) :
    HasRank (savedProp D 3 γ' .discard (savedProp D 2 γ .discard P)) 4 := inferInstance

/-- Two fractions of a saved proposition of rank `3` agree, and with the inner one the second
gives back `P` exactly. -/
example (γ γ' : GName) (dq₁ dq₂ : DFrac) (P Q : IProp Nat B GF) :
    savedProp D 3 γ' dq₁ (savedProp D 2 γ .discard P) ∗
      savedProp D 3 γ' dq₂ (savedProp D 2 γ .discard Q) ∗ savedProp D 2 γ .discard P ⊢
        ⌜P = Q⌝ := by
  iintro ⟨H₁, H₂, #H⟩
  ihave %e := savedProp_agree $$ [$H₁ $H₂]
  have h : savedProp D 2 γ .discard P ⊢ savedProp D 2 γ .discard Q := e ▸ .rfl
  iapply savedProp_agree
  iframe H
  iapply h $$ H

/-- The whole of a saved proposition of rank `2` writes it in place, with any proposition that
can be stored at rank `2`, and splits in two halves that agree on it. -/
example (γ : GName) (P R : IProp Nat B GF) (h : Storable D 2 R) :
    savedProp D 2 γ (.own 1) P ⊢
      |==> (savedProp D 2 γ (.own (1 : Qp).half) R ∗ savedProp D 2 γ (.own (1 : Qp).half) R) := by
  iintro H
  imod savedProp_update h $$ H with ⟨H₁, H₂⟩
  imodintro
  iframe H₁ H₂

end Nesting

/-! ## A mutable higher-order ghost variable -/

namespace AuthPtr
variable {I : Type u} [Rank I]

/-- The pointer: Iris-Lean's exclusive authoritative variable, which holds a name. -/
abbrev Ptr (I : Type u) : Type u := ExclAuth.ExclAuthUR (A := DiscreteO (I × GName))

/-- The propositions of the world whose base is the pointer, with the invariants and the saved
propositions of `Worlds.TwoGF`. -/
abbrev WProp (I : Type u) [Rank I] : Type u := IProp I (Ptr I) Worlds.TwoGF

/-- The authority of the pointer: it holds the name `k`. -/
def ptrAuth (k : I × GName) : WProp I := ownBase (ExclAuth.auth (DiscreteO.mk k))

/-- The exclusive fragment of the pointer: it holds the name `k`. -/
def ptrFrag (k : I × GName) : WProp I := ownBase (ExclAuth.frag (DiscreteO.mk k))

/-- The authority has the least rank. -/
instance hasRank_ptrAuth (k : I × GName) : HasRank (ptrAuth k : WProp I) Rank.zero :=
  HasRank.ownBase _

/-- The unallocated pointer: the authority of no name. -/
abbrev ptrNone : WProp I := ownBase (● (none : Option (Excl (DiscreteO (I × GName)))))

theorem ptr_alloc (k : I × GName) : (ptrNone : WProp I) ⊢ |==> (ptrAuth k ∗ ptrFrag k) :=
  (ownOf_update (Auth.auth_update_alloc (LocalUpdate.alloc_option _ trivial))).trans
    (bupd_mono ownOf_op.1)

theorem ptr_agree {k k' : I × GName} : (ptrAuth k ∗ ptrFrag k' : WProp I) ⊢ ⌜k = k'⌝ :=
  ownOf_op.2.trans <| ownOf_valid.trans <| pure_mono fun hv =>
    congrArg DiscreteO.car (ExclAuth.agree hv)

theorem ptr_update (k k' : I × GName) :
    (ptrAuth k ∗ ptrFrag k : WProp I) ⊢ |==> (ptrAuth k' ∗ ptrFrag k') :=
  ownOf_op.2.trans <| (ownOf_update ExclAuth.update).trans (bupd_mono ownOf_op.1)

/-- The authority of a mutable saved proposition: the pointer holds the name `(r, γ)`, and `γ`
saves `P` at the rank `r` of `P`. -/
def mutablePropAuth (P : WProp I) {r : I} [HasRank P r] : WProp I :=
  iprop(∃ γ, ptrAuth (r, γ) ∗ savedProp nativeOnlyInterp r γ .discard P)

/-- The exclusive fragment of a mutable saved proposition: the pointer holds the name `(r, γ)`,
and `γ` saves `P` at the rank `r` of `P`. -/
def mutableProp (P : WProp I) {r : I} [HasRank P r] : WProp I :=
  iprop(∃ γ, ptrFrag (r, γ) ∗ savedProp nativeOnlyInterp r γ .discard P)

variable {P Q R : WProp I} {r s t : I}

theorem fits_mutablePropAuth [HasRank P r] : Fits (Rank.succ r) (mutablePropAuth P) :=
  (inferInstance : HasRank iprop(∃ γ, ptrAuth (r, γ) ∗
    savedProp nativeOnlyInterp r γ .discard P) (Rank.succ r)).fits

/-- The authority of a mutable saved proposition of rank `r` has rank `Rank.succ r`, so it can be
kept in an invariant above `r`. -/
instance hasRank_mutablePropAuth [HasRank P r] [e : RankEq (Rank.succ r) t] :
    HasRank (mutablePropAuth P) t :=
  ⟨e.eq ▸ fits_mutablePropAuth⟩

theorem mutableProp_alloc [HasRank P r] : ptrNone ⊢ |==> (mutablePropAuth P ∗ mutableProp P) := by
  unfold mutablePropAuth mutableProp
  iintro Hn
  imod savedProp_alloc_native (D := nativeOnlyInterp) (P := P) .discard DFrac.valid_discard
    with ⟨%γ, #H⟩
  imod ptr_alloc (r, γ) $$ Hn with ⟨Ha, Hf⟩
  imodintro
  isplitl [Ha]
  · iexists γ
    iframe Ha H
  · iexists γ
    iframe Hf H

theorem mutableProp_agree [HasRank P r] [HasRank Q s] :
    mutablePropAuth P ∗ mutableProp Q ⊢ ⌜P = Q⌝ := by
  unfold mutablePropAuth mutableProp
  iintro ⟨⟨%γ, Ha, H⟩, ⟨%γ', Hf, H'⟩⟩
  ihave %e := ptr_agree $$ [$Ha $Hf]
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
  iapply savedProp_agree
  iframe H H'

theorem mutableProp_update [HasRank P r] [HasRank Q s] [HasRank R t] :
    mutablePropAuth P ∗ mutableProp Q ⊢ |==> (mutablePropAuth R ∗ mutableProp R) := by
  unfold mutablePropAuth mutableProp
  iintro ⟨⟨%γ, Ha, _⟩, ⟨%γ', Hf, _⟩⟩
  ihave %e := ptr_agree $$ [$Ha $Hf]
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
  imod savedProp_alloc_native (D := nativeOnlyInterp) (P := R) .discard DFrac.valid_discard
    with ⟨%γ'', #H⟩
  imod ptr_update (r, γ) (t, γ'') $$ [$Ha $Hf] with ⟨Ha, Hf⟩
  imodintro
  isplitl [Ha]
  · iexists γ''
    iframe Ha H
  · iexists γ''
    iframe Hf H

end AuthPtr

section Shared
open AuthPtr

/-- The body of the invariant of a shared variable has rank `3`, by instance search. -/
example : HasRank (iprop(∃ Q : {Q : WProp Nat // Fits (2 : Nat) Q}, mutablePropAuth Q.1)) 3 :=
  inferInstance

/-- A higher-order ghost variable shared through an invariant of rank `3`, under every bound that
contains that rank and at every mask that contains its namespace: opening it gives back `P`
exactly, and the thread sets the variable to `R` before closing it. -/
example {β : Bound Nat} [RankIn 3 β] (N E : NSet Name) (hNE : N ⊆ E) (P R : WProp Nat)
    [HasRank P 2] [HasRank R 2] :
    invP N iprop(∃ Q : {Q : WProp Nat // Fits (2 : Nat) Q}, mutablePropAuth Q.1) ∗ mutableProp P ⊢
      fupd β (dec nativeOnlyInterp) E E (mutableProp R) := by
  iintro ⟨#Hinv, Hf⟩
  imod invP_acc hNE $$ Hinv with ⟨⟨%Q, Ha⟩, Hclose⟩
  ihave %e := mutableProp_agree $$ [$Ha $Hf]
  imod mutableProp_update $$ [$Ha $Hf] with ⟨Ha, Hf⟩
  imod Hclose $$ [Ha]
  · iexists ⟨R, HasRank.fits⟩
    iexact Ha
  imodintro
  iexact Hf

end Shared

end Tests.Model.Ghost.Saved
end NoStepIndex

end

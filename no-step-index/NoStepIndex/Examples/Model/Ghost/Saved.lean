module

public import NoStepIndex.Model.Ghost.Saved
public import NoStepIndex.Model.Heap.HeapCam
public import NoStepIndex.Model.InvTower.Invariants
public import NoStepIndex.Examples.Model.Ranks.Naturals

/-! # Saved propositions: the discipline of ranks, and a higher-order ghost variable

The saved propositions of `Model/Ghost/Saved.lean` in the proof mode (`docs/two-foundations.md`
§2): allocation is a basic update, and agreement is equality, with no later. A saved proposition
of rank `2` owns ghost state of rank `2`, so it has rank `3`: ghost state of rank `3` saves it,
and ghost state of rank `2` cannot. A saved proposition never changes, but a first-order pointer
to its name may: the second part builds a mutable higher-order ghost variable from a ghost heap of
names in the base, and shares it through an invariant whose body quantifies over the
propositions of rank `2`. -/

@[expose] public noncomputable section

namespace NoStepIndex
namespace Ghost.Saved
open Iris Iris.BI Iris.ProofMode ORA

universe u

/-! ## Nesting: the discipline of ranks -/

section Nesting
variable {B : Type} [UCMRA B] {GF : Type → Type} [∀ X, UCMRA (GF X)] {U : Type → Type}
  [GhostIn (GNamed (Over U SavedF)) GF] {D : (r : Nat) → LabelAt B GF U r → IProp Nat B GF}

/-- A saved proposition of rank `2` has rank `3`, and one of rank `3` that saves it has rank
`4`, both by instance search. -/
example (γ γ' : GName) (P : IProp Nat B GF) :
    HasRank (savedProp D 3 γ' (savedProp D 2 γ P)) 4 := inferInstance

/-- Ghost state of rank `3` saves a saved proposition of rank `2`, under an interpretation that
reads native labels. -/
example [NativeLabel U] [ReadsNative D] (P : IProp Nat B GF) [HasRank P 2] :
    ⊢ |==> ∃ γ γ', savedProp D 2 γ P ∗ savedProp D 3 γ' (savedProp D 2 γ P) := by
  imod savedProp_alloc_native (D := D) (P := P) with ⟨%γ, #H⟩
  imod savedProp_alloc_native (D := D) (P := savedProp D 2 γ P) with ⟨%γ', #H'⟩
  imodintro
  iexists γ, γ'
  iframe H H'

/-- Two saved propositions at one name of rank `3` agree, and with the inner one the second
gives back `P` exactly. -/
example (γ γ' : GName) (P Q : IProp Nat B GF) :
    savedProp D 3 γ' (savedProp D 2 γ P) ∗ savedProp D 3 γ' (savedProp D 2 γ Q) ∗
      savedProp D 2 γ P ⊢ ⌜P = Q⌝ := by
  iintro ⟨H₁, H₂, #H⟩
  ihave %e := savedProp_agree $$ [H₁ H₂]
  · iframe H₁ H₂
  have h : savedProp D 2 γ P ⊢ savedProp D 2 γ Q := e ▸ .rfl
  iapply savedProp_agree (r := 2) (γ := γ) (P := P) (Q := Q)
  isplitl []
  · iexact H
  · iapply h
    iexact H

/-- A saved proposition of rank `2` does not fit at `2`, so ghost state of rank `2` cannot save
it (`not_fits_savedProp`). -/
example [NativeLabel U] [ReadsNative D] (γ : GName) (P : IProp Nat B GF) [HasRank P 2] :
    ¬Fits 2 (savedProp D 2 γ P) :=
  not_fits_savedProp (storable_of_fits HasRank.fits)

end Nesting

section NestingNativeOnly
variable {B : Type} [UCMRA B] {GF : Type → Type} [∀ X, UCMRA (GF X)]
  [GhostIn (GNamed (Over NativeOnly SavedF)) GF]

/-- With native labels only, a saved proposition of rank `2` cannot be saved at rank `2` at all.
-/
example (γ : GName) (P : IProp Nat B GF) [HasRank P 2] :
    ¬Storable (U := NativeOnly) nativeOnlyInterp 2
      (savedProp (U := NativeOnly) nativeOnlyInterp 2 γ P) :=
  fun h =>
    not_fits_savedProp (storable_of_fits HasRank.fits) (storable_nativeOnlyInterp_iff.mp h)

end NestingNativeOnly

/-! ## A mutable higher-order ghost variable -/

/-- The ghost state of the pointer: invariants and saved propositions, with native labels only.
-/
abbrev SGF : Type u → Type u := GProd (Over NativeOnly RegF) (GNamed (Over NativeOnly SavedF))

namespace AuthPtr
variable {I : Type u} [Rank I] {Loc Val : Type u}

/-- The propositions of the heap model with one location of a ghost heap of names in the base,
and the ghost state `SGF`. -/
abbrev WProp (I Loc Val : Type u) [Rank I] : Type u :=
  IProp I (HeapCam Loc Val × HeapCam PUnit.{u + 1} (I × GName)) SGF

/-- The authority of the pointer: it holds the name `k`. -/
def ptrAuth (k : I × GName) : WProp I Loc Val :=
  ownBaseIn (HeapCam.auth fun _ => some k : HeapCam PUnit.{u + 1} (I × GName))

/-- The exclusive fragment of the pointer: it holds the name `k`. -/
def ptrFrag (k : I × GName) : WProp I Loc Val :=
  ownBaseIn (HeapCam.frag PUnit.unit k : HeapCam PUnit.{u + 1} (I × GName))

/-- The authority has the least rank. -/
instance hasRank_ptrAuth (k : I × GName) : HasRank (ptrAuth k : WProp I Loc Val) Rank.zero :=
  HasRank.ownBaseIn _

/-- The unallocated pointer is owned by the authority of the empty ghost heap. -/
abbrev ptrNone : WProp I Loc Val :=
  ownBaseIn (HeapCam.auth fun _ => none : HeapCam PUnit.{u + 1} (I × GName))

theorem ptr_alloc (k : I × GName) :
    (ptrNone : WProp I Loc Val) ⊢ |==> (ptrAuth k ∗ ptrFrag k) :=
  (ownOf_update (HeapCam.auth_alloc_update (σ := fun _ => none) (σ' := fun _ => some k)
    (l := PUnit.unit) rfl rfl fun _ h => (h (Subsingleton.elim _ _)).elim)).trans
      (bupd_mono ownOf_op.1)

theorem ptr_agree {k k' : I × GName} :
    (ptrAuth k ∗ ptrFrag k' : WProp I Loc Val) ⊢ ⌜k = k'⌝ :=
  ownOf_op.2.trans <| ownOf_valid.trans <| pure_mono fun hv =>
    Option.some.inj (HeapCam.lookup_of_valid_auth_op_frag (σ := fun _ => some k)
      (l := PUnit.unit) hv)

theorem ptr_update (k k' : I × GName) :
    (ptrAuth k ∗ ptrFrag k : WProp I Loc Val) ⊢ |==> (ptrAuth k' ∗ ptrFrag k') :=
  ownOf_op.2.trans <| (ownOf_update (HeapCam.auth_op_frag_update
    (σ := fun _ => some k) (σ' := fun _ => some k') (l := PUnit.unit) (v := k) rfl
      fun _ h => (h (Subsingleton.elim _ _)).elim)).trans (bupd_mono ownOf_op.1)

/-- The authority of a mutable saved proposition: the pointer holds the name `(r, γ)`, and `γ`
saves `P` at the rank `r` of `P`. -/
def mpropAuth (P : WProp I Loc Val) {r : I} [HasRank P r] : WProp I Loc Val :=
  iprop(∃ γ, ptrAuth (r, γ) ∗ savedProp (U := NativeOnly) nativeOnlyInterp r γ P)

/-- The exclusive fragment of a mutable saved proposition: the pointer holds the name `(r, γ)`,
and `γ` saves `P` at the rank `r` of `P`. -/
def mprop (P : WProp I Loc Val) {r : I} [HasRank P r] : WProp I Loc Val :=
  iprop(∃ γ, ptrFrag (r, γ) ∗ savedProp (U := NativeOnly) nativeOnlyInterp r γ P)

variable {P Q R : WProp I Loc Val} {r s t : I}

theorem fits_mpropAuth [HasRank P r] : Fits (Rank.succ r) (mpropAuth P (r := r)) :=
  (inferInstance : HasRank iprop(∃ γ, ptrAuth (r, γ) ∗
    savedProp (U := NativeOnly) nativeOnlyInterp r γ P) (Rank.succ r)).fits

/-- The authority of a mutable saved proposition of rank `r` has rank `Rank.succ r`, so it can be
kept in an invariant above `r`. -/
instance hasRank_mpropAuth [HasRank P r] [e : RankEq (Rank.succ r) t] :
    HasRank (mpropAuth P (r := r)) t :=
  ⟨e.eq ▸ fits_mpropAuth⟩

theorem mprop_alloc [HasRank P r] : ptrNone ⊢ |==> (mpropAuth P ∗ mprop P) := by
  unfold mpropAuth mprop
  iintro Hn
  imod savedProp_alloc_native (U := NativeOnly) (D := nativeOnlyInterp) (P := P) with ⟨%γ, #H⟩
  imod ptr_alloc (r, γ) $$ Hn with ⟨Ha, Hf⟩
  imodintro
  isplitl [Ha]
  · iexists γ
    iframe Ha H
  · iexists γ
    iframe Hf H

theorem mprop_agree [HasRank P r] [HasRank Q s] :
    mpropAuth P ∗ mprop Q ⊢ ⌜P = Q⌝ := by
  unfold mpropAuth mprop
  iintro ⟨⟨%γ, Ha, H⟩, ⟨%γ', Hf, H'⟩⟩
  ihave %e := ptr_agree $$ [Ha Hf]
  · iframe Ha Hf
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
  iapply savedProp_agree
  iframe H H'

theorem mprop_update [HasRank P r] [HasRank Q s] [HasRank R t] :
    mpropAuth P ∗ mprop Q ⊢ |==> (mpropAuth R ∗ mprop R) := by
  unfold mpropAuth mprop
  iintro ⟨⟨%γ, Ha, _⟩, ⟨%γ', Hf, _⟩⟩
  ihave %e := ptr_agree $$ [Ha Hf]
  · iframe Ha Hf
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
  imod savedProp_alloc_native (U := NativeOnly) (D := nativeOnlyInterp) (P := R) with ⟨%γ'', #H⟩
  imod ptr_update (r, γ) (t, γ'') $$ [Ha Hf] with ⟨Ha, Hf⟩
  · iframe Ha Hf
  imodintro
  isplitl [Ha]
  · iexists γ''
    iframe Ha H
  · iexists γ''
    iframe Hf H

end AuthPtr

section Shared
open AuthPtr
variable {Loc Val : Type}

/-- The body of the invariant of a shared variable has rank `3`, by instance search. -/
example : HasRank (iprop(∃ Q : {Q : WProp Nat Loc Val // Fits (2 : Nat) Q}, mpropAuth Q.1)) 3 :=
  inferInstance

/-- A higher-order ghost variable shared through an invariant of rank `3`: opening it gives
back `P` exactly, and the thread sets the variable to `R` before closing it. -/
example (N : Name → Prop) (P R : WProp Nat Loc Val) [HasRank P 2] [HasRank R 2] :
    invP N iprop(∃ Q : {Q : WProp Nat Loc Val // Fits (2 : Nat) Q}, mpropAuth Q.1) ∗ mprop P ⊢
      fupd (below 5) (dec (U := NativeOnly) nativeOnlyInterp) (below 5) (below 5) (mprop R) := by
  iintro ⟨#Hinv, Hf⟩
  imod invP_acc (U := NativeOnly) (nspace_subset_below (by decide))
    (nspace_subset_below (by decide)) $$ Hinv with ⟨⟨%Q, Ha⟩, Hclose⟩
  ihave %e := mprop_agree $$ [Ha Hf]
  · iframe Ha Hf
  imod mprop_update (R := R) $$ [Ha Hf] with ⟨Ha, Hf⟩
  · iframe Ha Hf
  imod Hclose $$ [Ha]
  · iexists ⟨R, HasRank.fits⟩
    iexact Ha
  imodintro
  iexact Hf

end Shared

end Ghost.Saved
end NoStepIndex

end

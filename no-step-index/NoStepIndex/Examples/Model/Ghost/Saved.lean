import NoStepIndex.Model.Ghost.Saved
import NoStepIndex.Model.Ghost.Base
import NoStepIndex.Model.Heap.HeapCam
import NoStepIndex.Model.InvTower.Invariants

/-! # Saved propositions: the discipline of ranks, and a higher-order ghost variable

The saved propositions of `Model/Ghost/Saved.lean` in the proof mode (`docs/two-foundations.md`
§2). `savedProp D r γ P` says that the ghost name `γ` of rank `r` holds a label that the decoder
`dec D` reads as `P`; allocation is a basic update, and agreement is equality, with no later.

* *Nesting.* A saved proposition of rank `2` owns ghost state of rank `2`, so it has rank `3`:
  ghost state of rank `3` saves it as a proposition of lower rank, with the ranks found by
  instance search, and two such saved propositions at one name of rank `3`, with an inner one,
  give back the inner content exactly. It does not fit at rank `2` (`not_fits_savedProp`), so
  ghost state of rank `2` cannot save it as a proposition of lower rank, and with no names it
  cannot be saved at rank `2` at all.
* *A mutable higher-order ghost variable.* A saved proposition never changes, but a first-order
  pointer to its name may. The base of the world is the heap and one location of a ghost heap of
  names (`HeapCam PUnit (I × GName)`), owned by `ownBaseIn`, and its ghost state is that of
  invariants and saved propositions, with no names (`SGF`). The authority of the pointer and its
  exclusive fragment agree exactly and update together (`AuthPtr.mprop_agree`,
  `AuthPtr.mprop_update`). The authority of a content of rank `2` has rank `3`, so it is shared
  through an invariant whose body quantifies over the propositions of rank `2`. -/

noncomputable section

namespace NoStepIndex
namespace SavedExamples
open Iris Iris.BI Iris.ProofMode ORA

universe u

/-! ## Nesting: the discipline of ranks -/

section Nesting
variable {B : Type} [UCMRA B] {GF : Type → Type} [∀ X, UCMRA (GF X)] {U : Type → Type}
  [GhostIn (GNamed (Over U SavedF)) GF] {D : (r : Nat) → U (Carrier B GF r) → IProp Nat B GF}

/-- A saved proposition of rank `2` has rank `Rank.succ 2`, whatever it saves, and a saved
proposition of rank `3` that saves it has rank `Rank.succ 3`, that is `4`; both found by
instance search. -/
example (γ γ' : GName) (P : IProp Nat B GF) :
    HasRank (savedProp D 3 γ' (savedProp D 2 γ P)) 4 := inferInstance

/-- Allocate a saved proposition for `P` (rank `2`, at rank `2`), then one for it (rank `3`, at
rank `3`): ghost state of rank `3` saves a saved proposition of rank `2`. -/
example (P : IProp Nat B GF) [HasRank P 2] :
    ⊢ |==> ∃ γ γ', savedProp D 2 γ P ∗ savedProp D 3 γ' (savedProp D 2 γ P) := by
  imod savedProp_alloc_native (D := D) (P := P) with ⟨%γ, #H⟩
  imod savedProp_alloc_native (D := D) (P := savedProp D 2 γ P) with ⟨%γ', #H'⟩
  imodintro
  iexists γ, γ'
  iframe H H'

/-- Two saved propositions at one name of rank `3` agree on the saved propositions of rank `2`
that they save, and with the saved proposition of the first, the second gives back `P`
exactly. -/
example (γ γ' : GName) (P Q : IProp Nat B GF) :
    savedProp D 3 γ' (savedProp D 2 γ P) ∗ savedProp D 3 γ' (savedProp D 2 γ Q) ∗
      savedProp D 2 γ P ⊢ ⌜P = Q⌝ := by
  iintro ⟨H₁, H₂, #H⟩
  ihave %e := savedProp_agree $$ [H₁ H₂]
  · iframe H₁ H₂
  have h : savedProp D 2 γ P ⊢ savedProp D 2 γ Q := e ▸ .rfl
  iapply savedProp_agree (D := D) (r := 2) (γ := γ) (P := P) (Q := Q)
  isplitl []
  · iexact H
  · iapply h
    iexact H

/-- A saved proposition of rank `2` does not fit at `2` (`not_fits_savedProp`): ghost state of
rank `2` cannot save it as a proposition of lower rank. -/
example (γ : GName) (P : IProp Nat B GF) [HasRank P 2] : ¬Fits 2 (savedProp D 2 γ P) :=
  not_fits_savedProp (storable_of_fits HasRank.fits)

end Nesting

section NestingNoNames
variable {B : Type} [UCMRA B] {GF : Type → Type} [∀ X, UCMRA (GF X)]
  [GhostIn (GNamed (Over NoNames SavedF)) GF]

/-- With no names, a saved proposition of rank `2` cannot be saved at rank `2` at all: a label
of rank `2` is then a proposition that fits at `2`. -/
example (γ : GName) (P : IProp Nat B GF) [HasRank P 2] :
    ¬Storable (U := NoNames) noNamesDec 2 (savedProp (U := NoNames) noNamesDec 2 γ P) := by
  rintro ⟨c | u, hc⟩
  · refine not_fits_savedProp (U := NoNames) (D := noNamesDec) (γ := γ)
      (storable_of_fits (HasRank.fits (P := P))) ?_
    rw [← hc]
    exact fits_lift 2 c
  · exact u.elim

end NestingNoNames

/-! ## A mutable higher-order ghost variable -/

/-- The ghost state of the pointer: invariants and saved propositions, with no names. -/
abbrev SGF : Type u → Type u := GProd (Over NoNames RegF) (GNamed (Over NoNames SavedF))

namespace AuthPtr
variable {I : Type u} [Rank I] {Loc Val : Type u}

/-- The propositions of the heap model with one location of a ghost heap of names as further
ghost state of the base, and the ghost state `SGF`. -/
abbrev MProp (I Loc Val : Type u) [Rank I] : Type u :=
  IProp I (HeapCam Loc Val × HeapCam PUnit.{u + 1} (I × GName)) SGF

/-- The authority of the pointer: it holds the name `k`. -/
def ptrAuth (k : I × GName) : MProp I Loc Val :=
  ownBaseIn (HeapCam.auth fun _ => some k : HeapCam PUnit.{u + 1} (I × GName))

/-- The exclusive fragment of the pointer: it holds the name `k`. -/
def ptrFrag (k : I × GName) : MProp I Loc Val :=
  ownBaseIn (HeapCam.frag PUnit.unit k : HeapCam PUnit.{u + 1} (I × GName))

/-- The authority has the least rank. -/
instance hasRank_ptrAuth (k : I × GName) : HasRank (ptrAuth k : MProp I Loc Val) Rank.zero :=
  HasRank.ownBaseIn _

/-- The unallocated pointer is owned by the authority of the empty ghost heap. -/
abbrev ptrNone : MProp I Loc Val :=
  ownBaseIn (HeapCam.auth fun _ => none : HeapCam PUnit.{u + 1} (I × GName))

/-- Allocation of the pointer, at any name. -/
theorem ptr_alloc (k : I × GName) :
    (ptrNone : MProp I Loc Val) ⊢ |==> (ptrAuth k ∗ ptrFrag k) :=
  (ownBaseIn_update (HeapCam.auth_alloc_update (σ := fun _ => none) (σ' := fun _ => some k)
    (l := PUnit.unit) rfl rfl fun _ h => (h (Subsingleton.elim _ _)).elim)).trans
      (bupd_mono ownBaseIn_op.1)

/-- The authority and the fragment agree on the name. -/
theorem ptr_agree {k k' : I × GName} :
    (ptrAuth k ∗ ptrFrag k' : MProp I Loc Val) ⊢ ⌜k = k'⌝ :=
  ownBaseIn_op.2.trans <| ownBaseIn_valid.trans <| pure_mono fun hv =>
    Option.some.inj (HeapCam.lookup_of_valid_auth_op_frag (σ := fun _ => some k)
      (l := PUnit.unit) hv)

/-- The authority and the fragment together move the pointer. -/
theorem ptr_update (k k' : I × GName) :
    (ptrAuth k ∗ ptrFrag k : MProp I Loc Val) ⊢ |==> (ptrAuth k' ∗ ptrFrag k') :=
  ownBaseIn_op.2.trans <| (ownBaseIn_update (HeapCam.auth_op_frag_update
    (σ := fun _ => some k) (σ' := fun _ => some k') (l := PUnit.unit) (v := k) rfl
      fun _ h => (h (Subsingleton.elim _ _)).elim)).trans (bupd_mono ownBaseIn_op.1)

/-- The authority of a mutable saved proposition: the pointer holds the name `(r, γ)`, and `γ`
saves `P` at the rank `r` of `P`. -/
def mpropAuth (P : MProp I Loc Val) {r : I} [HasRank P r] : MProp I Loc Val :=
  iprop(∃ γ, ptrAuth (r, γ) ∗ savedProp (U := NoNames) noNamesDec r γ P)

/-- The exclusive fragment of a mutable saved proposition: the pointer holds the name `(r, γ)`,
and `γ` saves `P` at the rank `r` of `P`. -/
def mprop (P : MProp I Loc Val) {r : I} [HasRank P r] : MProp I Loc Val :=
  iprop(∃ γ, ptrFrag (r, γ) ∗ savedProp (U := NoNames) noNamesDec r γ P)

variable {P Q R : MProp I Loc Val} {r r' t : I}

/-- The authority of a mutable saved proposition of rank `r` fits at `Rank.succ r`. -/
theorem fits_mpropAuth [HasRank P r] : Fits (Rank.succ r) (mpropAuth P (r := r)) :=
  (inferInstance : HasRank iprop(∃ γ, ptrAuth (r, γ) ∗
    savedProp (U := NoNames) noNamesDec r γ P) (Rank.succ r)).fits

/-- The authority of a mutable saved proposition of rank `r` has rank `Rank.succ r`, so it can be
kept in an invariant above `r`. -/
instance hasRank_mpropAuth [HasRank P r] [e : RankEq (Rank.succ r) t] :
    HasRank (mpropAuth P (r := r)) t :=
  ⟨e.eq ▸ fits_mpropAuth⟩

/-- Allocation: from the unallocated pointer, a mutable saved proposition for `P`, saved at its
rank `r`. -/
theorem mprop_alloc [HasRank P r] : ptrNone ⊢ |==> (mpropAuth P ∗ mprop P) := by
  unfold mpropAuth mprop
  iintro Hn
  imod savedProp_alloc_native (U := NoNames) (D := noNamesDec) (P := P) with ⟨%γ, #H⟩
  imod ptr_alloc (r, γ) $$ Hn with ⟨Ha, Hf⟩
  imodintro
  isplitl [Ha]
  · iexists γ
    iframe Ha H
  · iexists γ
    iframe Hf H

/-- Agreement: knowing the pointer (the authority) and the saved proposition of the name it
holds gives back the content of the fragment exactly. -/
theorem mprop_agree [HasRank P r] [HasRank Q r'] :
    mpropAuth P ∗ mprop Q ⊢ ⌜P = Q⌝ := by
  unfold mpropAuth mprop
  iintro ⟨⟨%γ, Ha, H⟩, ⟨%γ', Hf, H'⟩⟩
  ihave %e := ptr_agree $$ [Ha Hf]
  · iframe Ha Hf
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
  iapply savedProp_agree
  iframe H H'

/-- Update: the authority and the fragment together allocate a fresh saved proposition for `R`
at its rank `t`, and move the pointer to it. -/
theorem mprop_update [HasRank P r] [HasRank Q r'] [HasRank R t] :
    mpropAuth P ∗ mprop Q ⊢ |==> (mpropAuth R ∗ mprop R) := by
  unfold mpropAuth mprop
  iintro ⟨⟨%γ, Ha, _⟩, ⟨%γ', Hf, _⟩⟩
  ihave %e := ptr_agree $$ [Ha Hf]
  · iframe Ha Hf
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
  imod savedProp_alloc_native (U := NoNames) (D := noNamesDec) (P := R) with ⟨%γ'', #H⟩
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

/-- The body of the invariant of a shared higher-order ghost variable: the authority of some
proposition of rank `2`. Its rank, `Rank.succ 2`, is found by instance search. -/
example : HasRank (iprop(∃ Q : {Q : MProp Nat Loc Val // Fits (2 : Nat) Q}, mpropAuth Q.1)) 3 :=
  inferInstance

/-- A higher-order ghost variable shared through an invariant. The invariant (at rank `3`) holds
the authority of some proposition of rank `2`; the thread holds the fragment of `P`. Opening the
invariant gives back `P` exactly; the thread then sets the variable to `R` and closes the
invariant. -/
example (N : Name → Prop) (P R : MProp Nat Loc Val) [HasRank P 2] [HasRank R 2] :
    invP N iprop(∃ Q : {Q : MProp Nat Loc Val // Fits (2 : Nat) Q}, mpropAuth Q.1) ∗ mprop P ⊢
      fupd (below 5) (dec (U := NoNames) noNamesDec) (below 5) (below 5) (mprop R) := by
  iintro ⟨#Hinv, Hf⟩
  imod invP_acc (U := NoNames) (D := noNamesDec) (nspace_subset_below (by decide))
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

end SavedExamples
end NoStepIndex

end

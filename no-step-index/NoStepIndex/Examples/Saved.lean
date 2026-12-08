/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NoStepIndex.Tower.Saved
public import NoStepIndex.Tower.Heap

/-! # Saved propositions: examples

The saved propositions of `NoStepIndex/Tower/Saved.lean`, at the label functor `SavedU A` and its
interpretation `SavedU.interp` (every label decodes to `emp`), in the proof mode.

* **Allocation and agreement** at `I := Nat`: a saved proposition (and a saved predicate) for a
  content of rank `2` is allocated with no body and no mask condition; any saved proposition at
  the same name is the content itself, exactly. Agreement applies whatever ranks are found for the
  two contents. A closed instance reads off, through `fupd_soundness`, where the allocation took
  place.
* **Nesting.** The handle of a saved proposition of rank `2` has rank `3`, so it can itself be
  saved, at rank `3`, with the ranks found by instance search; two nested handles at one outer
  name, with an inner handle, give back the inner content exactly.
* **Mutable higher-order ghost state by indirection**, in the heap model with base
  `HeapCam Loc Val × G` (`NoStepIndex/Tower/Heap.lean`): a first-order pointer in `G` to the name
  of a saved proposition. With an exclusive pointer (`ExclPtr`) the owner updates it alone; with
  an authoritative pointer (`AuthPtr`, one location of a ghost heap of names) the authority and
  the fragment agree exactly and update together, a higher-order ghost variable. The authority
  of a content of rank `2` has rank `3`, so it is shared through an invariant whose body
  quantifies over the propositions of rank `2`.

## What was awkward

* *Parenthesizing basic updates.* `|==> P ∗ Q` parses as `(|==> P) ∗ Q`; a basic update of a
  separating conjunction is written `|==> (P ∗ Q)`.
* *Unifying the authority of a function.* The lemmas of `HeapCam` take the heap `σ` implicitly;
  for `σ := fun _ => some k` the unifier solves `σ l = some k` by `σ := some`, so `σ` and `l` are
  given by name.
* *Numerals in a binder of an `iprop`.* In `iprop(∃ Q : {Q // Fits 2 Q}, mpropAuth Q.1)` the
  rank of `Q.1` is not found (`HasRank.val`) unless the numeral is typed, `Fits (2 : Nat) Q`.
* *A rank instance proved by instance search* (`hasRank_mpropAuth`) must not have its own
  `RankEq` hypothesis in scope, or instance search uses it for the inner handle; the fitting
  statement is proved first (`fits_mpropAuth`). -/

@[expose] public noncomputable section

namespace NoStepIndex
namespace SavedExamples
open Iris Iris.BI Iris.ProofMode ORA

universe u

/-! ## Allocation and agreement at `I := Nat` -/

section Basic
variable {B A : Type} [UCMRA B]

/-- Allocate a saved proposition for `P`, of rank `2`, over the cut at `3`: any saved
proposition at the same name is `P` itself. -/
example (N : Name → Prop) (hN : ∀ l : List Name, ∃ i, i ∉ l ∧ N i)
    (P Q : IProp Nat B (SavedU A)) [HasRank P 2] [HasRank Q 2] :
    ⊢ fupd (cut 3) (dec SavedU.interp) (cut 3) (cut 3)
      iprop(∃ k, savedProp k P ∗ (savedProp k Q -∗ ⌜P = Q⌝)) := by
  imod savedProp_alloc (D := SavedU.interp) (P := P) hN (nspace_subset_cut (by decide))
    with ⟨%k, %hk, #H⟩
  imodintro
  iexists k
  isplitl []
  · iexact H
  · iintro H'
    iapply savedProp_agree
    isplitl []
    · iexact H
    · iexact H'

/-- Agreement does not need the two contents to be found at the same rank: the tags force both
ranks to be the rank of the name. -/
example (k : IName Nat) (P Q : IProp Nat B (SavedU A)) [HasRank P 2] [HasRank Q 5] :
    savedProp k P ∗ savedProp k Q ⊢ ⌜P = Q⌝ :=
  savedProp_agree

/-- Saved predicates: allocate one for `Φ`, whose values have rank `2`; any saved predicate at the
same name is `Φ` itself. -/
example (N : Name → Prop) (hN : ∀ l : List Name, ∃ i, i ∉ l ∧ N i)
    (Φ Ψ : A → IProp Nat B (SavedU A)) [∀ a, HasRank (Φ a) 2] [∀ a, HasRank (Ψ a) 2] :
    ⊢ fupd NSet.univ (dec SavedU.interp) NSet.univ NSet.univ
      iprop(∃ k, savedPred k Φ ∗ (savedPred k Ψ -∗ ⌜Φ = Ψ⌝)) := by
  imod savedPred_alloc (D := SavedU.interp) (Φ := Φ) hN nspace_subset_univ with ⟨%k, %hk, #H⟩
  imodintro
  iexists k
  isplitl []
  · iexact H
  · iintro H'
    iapply savedPred_agree
    isplitl []
    · iexact H
    · iexact H'

end Basic

/-! ## Non-vacuity

A closed instance (base `Unit`, saved predicates over `Unit`): allocate a saved proposition for a
lift of rank `2` in the namespace of the even names, and read off, through `fupd_soundness`, that
it was allocated at an even name of rank `2`. -/

section Closed

/-- Every finite list of local names misses an even name. -/
theorem exists_even_not_mem (l : List Name) : ∃ i, i ∉ l ∧ i % 2 = 0 := by
  have hb : ∃ m : Nat, ∀ i ∈ l, i < m := by
    induction l with
    | nil => exact ⟨0, fun _ h => nomatch h⟩
    | cons j l ih =>
      obtain ⟨m, hm⟩ := ih
      refine ⟨max (j + 1) m, fun i hi => ?_⟩
      rcases List.mem_cons.mp hi with rfl | hi
      · exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_max_left _ _)
      · exact Nat.lt_of_lt_of_le (hm i hi) (Nat.le_max_right _ _)
  obtain ⟨m, hm⟩ := hb
  refine ⟨2 * m, fun h => ?_, Nat.mul_mod_right 2 m⟩
  have : 2 * m < m := hm _ h
  omega

/-- A raw predicate of rank `2` that holds everywhere, lifted. -/
abbrev top₂ : IProp Nat Unit (SavedU Unit) := lift 2 (ofPred fun _ => True)

/-- Allocate a saved proposition for `top₂` in the namespace of the even names of rank `2`: the
name allocated is an even name of rank `2`. -/
example : ∃ k : IName Nat, k.1 = 2 ∧ k.2 % 2 = 0 := by
  refine fupd_soundness (S := cut 3) (d := dec (SavedU.interp (A := Unit))) (b := ()) trivial ?_
  iintro _
  imod savedProp_alloc (D := SavedU.interp) (P := top₂) (N := fun i => i % 2 = 0)
    exists_even_not_mem (nspace_subset_cut (by decide)) with ⟨%k, %hk, _⟩
  imodintro
  ipureintro
  exact ⟨k, hk⟩

end Closed

/-! ## Nesting: the rank discipline -/

section Nesting
variable {B A : Type} [UCMRA B]

/-- The handle of a saved proposition of rank `2` has rank `Rank.succ 2`, and a saved proposition
saving that handle has rank `Rank.succ (Rank.succ 2)`, that is `4`; both found by instance
search. -/
example (k k' : IName Nat) (P : IProp Nat B (SavedU A)) [HasRank P 2] :
    HasRank (savedProp k' (savedProp k P)) 4 := inferInstance

/-- Allocate a saved proposition for `P` (rank `2`, at a name of rank `2`), then one for its
handle (rank `3`, at a name of rank `3`), over the cut at `4`. -/
example (N M : Name → Prop) (hN : ∀ l : List Name, ∃ i, i ∉ l ∧ N i)
    (hM : ∀ l : List Name, ∃ i, i ∉ l ∧ M i) (P : IProp Nat B (SavedU A)) [HasRank P 2] :
    ⊢ fupd (cut 4) (dec SavedU.interp) (cut 4) (cut 4)
      iprop(∃ k k', savedProp k P ∗ savedProp k' (savedProp k P)) := by
  imod savedProp_alloc (D := SavedU.interp) (P := P) hN (nspace_subset_cut (by decide))
    with ⟨%k, %hk, #H⟩
  imod savedProp_alloc (D := SavedU.interp) (P := savedProp k P) hM
    (nspace_subset_cut (by decide)) with ⟨%k', %hk', #H'⟩
  imodintro
  iexists k, k'
  isplitl []
  · iexact H
  · iexact H'

/-- Two saved handles at one outer name agree on the inner handles, and with the inner handle of
the first, the second gives back `P` exactly. -/
example (k k' : IName Nat) (P Q : IProp Nat B (SavedU A)) [HasRank P 2] [HasRank Q 2] :
    savedProp k' (savedProp k P) ∗ savedProp k' (savedProp k Q) ∗ savedProp k P ⊢ ⌜P = Q⌝ := by
  iintro ⟨H₁, H₂, #H⟩
  ihave %e := savedProp_agree $$ [H₁ H₂]
  · isplitl [H₁]
    · iexact H₁
    · iexact H₂
  have h : savedProp k P ⊢ savedProp k Q := e ▸ .rfl
  iapply savedProp_agree (k := k) (P := P) (Q := Q)
  isplitl []
  · iexact H
  · iapply h
    iexact H

end Nesting

/-! ## Mutable higher-order ghost state, by indirection

A saved proposition never changes, but a first-order pointer to its name may: a mutable saved
proposition is a pointer `k` in the first-order ghost state `G` of the heap model
(`NoStepIndex/Tower/Heap.lean`, base `HeapCam Loc Val × G`) together with the saved proposition at
`k`. Updating it allocates a fresh saved proposition and moves the pointer.

* With an exclusive pointer (`G := Option (Excl (DiscreteO (IName I)))`), `mprop P` alone updates
  to `mprop Q`, but nobody else can know the pointer.
* With an authoritative pointer (`G := HeapCam PUnit (IName I)`, one location of a ghost heap of
  names), the authority `mpropAuth P` and the exclusive fragment `mprop Q` agree, `P = Q`
  exactly, and together they update to `mpropAuth R ∗ mprop R`: a higher-order ghost variable,
  with no later. -/

section Mutable
variable {I : Type u} [Rank I] {Loc Val A : Type u}

namespace ExclPtr

/-- The propositions of the heap model with an exclusive pointer to a name as further ghost
state, and the saved labels. -/
abbrev MProp (I Loc Val A : Type u) [Rank I] : Type u :=
  IProp I (HeapCam Loc Val × Option (Excl (DiscreteO (IName I)))) (SavedU A)

/-- The exclusive pointer holds the name `k`. -/
def ptr (k : IName I) : MProp I Loc Val A := ownG (some (Excl.excl ⟨k⟩))

/-- The pointer has the least rank. -/
instance hasRank_ptr (k : IName I) : HasRank (ptr k : MProp I Loc Val A) Rank.zero :=
  HasRank.ownG _

/-- The pointer can be moved. -/
theorem ptr_update (k k' : IName I) : (ptr k : MProp I Loc Val A) ⊢ |==> ptr k' :=
  ownG_update (Update.option _ _ (Update.exclusive trivial))

/-- A mutable saved proposition: the pointer holds `k`, and `k` saves `P`. -/
def mprop (P : MProp I Loc Val A) {r : I} [HasRank P r] : MProp I Loc Val A :=
  iprop(∃ k, ptr k ∗ savedProp k P)

/-- Update: allocate a fresh saved proposition for `Q` in the namespace `N` of its rank `r'`, and
move the pointer to it. -/
theorem mprop_update {S E : NSet (IName I)} {N : Name → Prop} {P Q : MProp I Loc Val A}
    {r r' : I} [HasRank P r] [HasRank Q r'] (hN : ∀ l : List Name, ∃ i, i ∉ l ∧ N i)
    (hS : NSet.Subset (nspace r' N) S) :
    mprop P ⊢ fupd S (dec SavedU.interp) E E (mprop Q) := by
  unfold mprop
  iintro ⟨%k, Hp, _⟩
  imod savedProp_alloc (D := SavedU.interp) (E := E) (P := Q) hN hS with ⟨%k', %_, #H⟩
  imod ptr_update k k' $$ Hp with Hp
  imodintro
  iexists k'
  isplitl [Hp]
  · iexact Hp
  · iexact H

/-- Reading: the pointer and the saved proposition it holds give back `P` exactly, against any
handle at the same name. -/
theorem mprop_agree {k : IName I} {P Q : MProp I Loc Val A} {r r' : I} [HasRank P r]
    [HasRank Q r'] : ptr k ∗ savedProp k P ∗ savedProp k Q ⊢ ⌜P = Q⌝ := by
  iintro ⟨_, H, H'⟩
  iapply savedProp_agree
  isplitl [H]
  · iexact H
  · iexact H'

end ExclPtr

namespace AuthPtr

/-- The propositions of the heap model with one location of a ghost heap of names as further
ghost state, and the saved labels. -/
abbrev MProp (I Loc Val A : Type u) [Rank I] : Type u :=
  IProp I (HeapCam Loc Val × HeapCam PUnit.{u + 1} (IName I)) (SavedU A)

/-- The authority of the pointer: it holds the name `k`. -/
def ptrAuth (k : IName I) : MProp I Loc Val A := ownG (HeapCam.auth fun _ => some k)

/-- The exclusive fragment of the pointer: it holds the name `k`. -/
def ptrFrag (k : IName I) : MProp I Loc Val A := ownG (HeapCam.frag PUnit.unit k)

/-- The authority has the least rank. -/
instance hasRank_ptrAuth (k : IName I) : HasRank (ptrAuth k : MProp I Loc Val A) Rank.zero :=
  HasRank.ownG _

/-- The fragment has the least rank. -/
instance hasRank_ptrFrag (k : IName I) : HasRank (ptrFrag k : MProp I Loc Val A) Rank.zero :=
  HasRank.ownG _

/-- The unallocated pointer is owned by the authority of the empty ghost heap. -/
abbrev ptrNone : MProp I Loc Val A := ownG (HeapCam.auth fun _ => none)

/-- Allocation of the pointer, at any name. -/
theorem ptr_alloc (k : IName I) : (ptrNone : MProp I Loc Val A) ⊢ |==> (ptrAuth k ∗ ptrFrag k) :=
  (ownG_update (HeapCam.auth_alloc_update (σ := fun _ => none) (σ' := fun _ => some k)
    (l := PUnit.unit) rfl rfl fun _ h => (h (Subsingleton.elim _ _)).elim)).trans
      (bupd_mono (ownG_op (HeapCam.auth fun _ => some k) (HeapCam.frag PUnit.unit k)).1)

/-- The authority and the fragment agree on the name. -/
theorem ptr_agree {k k' : IName I} : (ptrAuth k ∗ ptrFrag k' : MProp I Loc Val A) ⊢ ⌜k = k'⌝ :=
  (ownG_op _ _).2.trans <| (ownG_valid _).trans <| pure_mono fun hv =>
    Option.some.inj (HeapCam.lookup_of_valid_auth_op_frag (σ := fun _ => some k)
      (l := PUnit.unit) hv)

/-- The authority and the fragment together move the pointer. -/
theorem ptr_update (k k' : IName I) :
    (ptrAuth k ∗ ptrFrag k : MProp I Loc Val A) ⊢ |==> (ptrAuth k' ∗ ptrFrag k') :=
  (ownG_op _ _).2.trans <| (ownG_update (HeapCam.auth_op_frag_update (σ := fun _ => some k)
    (σ' := fun _ => some k') (l := PUnit.unit) (v := k) rfl
      fun _ h => (h (Subsingleton.elim _ _)).elim)).trans
        (bupd_mono (ownG_op (HeapCam.auth fun _ => some k') (HeapCam.frag PUnit.unit k')).1)

/-- The authority of a mutable saved proposition: the pointer holds `k`, and `k` saves `P`. -/
def mpropAuth (P : MProp I Loc Val A) {r : I} [HasRank P r] : MProp I Loc Val A :=
  iprop(∃ k, ptrAuth k ∗ savedProp k P)

/-- The exclusive fragment of a mutable saved proposition: the pointer holds `k`, and `k` saves
`P`. -/
def mprop (P : MProp I Loc Val A) {r : I} [HasRank P r] : MProp I Loc Val A :=
  iprop(∃ k, ptrFrag k ∗ savedProp k P)

variable {S E : NSet (IName I)} {N : Name → Prop} {P Q R : MProp I Loc Val A} {r r' t : I}

/-- The authority of a mutable saved proposition of rank `r` fits at `Rank.succ r`. -/
theorem fits_mpropAuth [HasRank P r] : Fits (Rank.succ r) (mpropAuth P (r := r)) :=
  (inferInstance : HasRank iprop(∃ k, ptrAuth k ∗ savedProp k P) (Rank.succ r)).fits

/-- The fragment of a mutable saved proposition of rank `r` fits at `Rank.succ r`. -/
theorem fits_mprop [HasRank P r] : Fits (Rank.succ r) (mprop P (r := r)) :=
  (inferInstance : HasRank iprop(∃ k, ptrFrag k ∗ savedProp k P) (Rank.succ r)).fits

/-- The authority of a mutable saved proposition of rank `r` has rank `Rank.succ r`, so it can be
kept in an invariant above `r`. -/
instance hasRank_mpropAuth [HasRank P r] [e : RankEq (Rank.succ r) t] :
    HasRank (mpropAuth P (r := r)) t :=
  ⟨e.eq ▸ fits_mpropAuth⟩

/-- The fragment of a mutable saved proposition of rank `r` has rank `Rank.succ r`. -/
instance hasRank_mprop [HasRank P r] [e : RankEq (Rank.succ r) t] :
    HasRank (mprop P (r := r)) t :=
  ⟨e.eq ▸ fits_mprop⟩

/-- Allocation: from the unallocated pointer, a mutable saved proposition for `P`, saved in the
namespace `N` of its rank `r`. -/
theorem mprop_alloc [HasRank P r] (hN : ∀ l : List Name, ∃ i, i ∉ l ∧ N i)
    (hS : NSet.Subset (nspace r N) S) :
    ptrNone ⊢ fupd S (dec SavedU.interp) E E iprop(mpropAuth P ∗ mprop P) := by
  unfold mpropAuth mprop
  iintro Hn
  imod savedProp_alloc (D := SavedU.interp) (E := E) (P := P) hN hS with ⟨%k, %_, #H⟩
  imod ptr_alloc k $$ Hn with ⟨Ha, Hf⟩
  imodintro
  isplitl [Ha]
  · iexists k
    isplitl [Ha]
    · iexact Ha
    · iexact H
  · iexists k
    isplitl [Hf]
    · iexact Hf
    · iexact H

/-- Agreement: knowing the pointer (the authority) and the handle it points to gives back the
content of the fragment exactly. -/
theorem mprop_agree [HasRank P r] [HasRank Q r'] :
    mpropAuth P ∗ mprop Q ⊢ ⌜P = Q⌝ := by
  unfold mpropAuth mprop
  iintro ⟨⟨%k, Ha, H⟩, ⟨%k', Hf, H'⟩⟩
  ihave %e := ptr_agree $$ [Ha Hf]
  · isplitl [Ha]
    · iexact Ha
    · iexact Hf
  subst e
  iapply savedProp_agree
  isplitl [H]
  · iexact H
  · iexact H'

/-- Update: the authority and the fragment together allocate a fresh saved proposition for `R`
in the namespace `N` of its rank `t`, and move the pointer to it. -/
theorem mprop_update [HasRank P r] [HasRank Q r'] [HasRank R t]
    (hN : ∀ l : List Name, ∃ i, i ∉ l ∧ N i) (hS : NSet.Subset (nspace t N) S) :
    mpropAuth P ∗ mprop Q ⊢ fupd S (dec SavedU.interp) E E iprop(mpropAuth R ∗ mprop R) := by
  unfold mpropAuth mprop
  iintro ⟨⟨%k, Ha, _⟩, ⟨%k', Hf, _⟩⟩
  ihave %e := ptr_agree $$ [Ha Hf]
  · isplitl [Ha]
    · iexact Ha
    · iexact Hf
  subst e
  imod savedProp_alloc (D := SavedU.interp) (E := E) (P := R) hN hS with ⟨%k'', %_, #H⟩
  imod ptr_update k k'' $$ [Ha Hf] with ⟨Ha, Hf⟩
  · isplitl [Ha]
    · iexact Ha
    · iexact Hf
  imodintro
  isplitl [Ha]
  · iexists k''
    isplitl [Ha]
    · iexact Ha
    · iexact H
  · iexists k''
    isplitl [Hf]
    · iexact Hf
    · iexact H

end AuthPtr

end Mutable

section Shared
open AuthPtr
variable {Loc Val A : Type}

/-- The body of the invariant of a shared higher-order ghost variable: the authority of some
proposition of rank `2`. Its rank, `Rank.succ 2`, is found by instance search. -/
example : HasRank (iprop(∃ Q : {Q : MProp Nat Loc Val A // Fits (2 : Nat) Q}, mpropAuth Q.1)) 3 :=
  inferInstance

/-- A higher-order ghost variable shared through an invariant. The invariant (at rank `3`) holds
the authority of some proposition of rank `2`; the thread holds the fragment of `P`. Opening the
invariant gives back `P` exactly; the thread then sets the variable to `R` and closes the
invariant. -/
example (N M : Name → Prop) (hM : ∀ l : List Name, ∃ i, i ∉ l ∧ M i)
    (P R : MProp Nat Loc Val A) [HasRank P 2] [HasRank R 2] :
    invP N iprop(∃ Q : {Q : MProp Nat Loc Val A // Fits (2 : Nat) Q}, mpropAuth Q.1) ∗ mprop P ⊢
      fupd (cut 5) (dec SavedU.interp) (cut 5) (cut 5) (mprop R) := by
  iintro ⟨#Hinv, Hf⟩
  imod invP_acc (D := SavedU.interp) (nspace_subset_cut (by decide))
    (nspace_subset_cut (by decide)) $$ Hinv with ⟨⟨%Q, Ha⟩, Hclose⟩
  -- the invariant holds `P` itself
  ihave %e := mprop_agree $$ [Ha Hf]
  · isplitl [Ha]
    · iexact Ha
    · iexact Hf
  imod mprop_update (R := R) hM (nspace_subset_cut (by decide)) $$ [Ha Hf] with ⟨Ha, Hf⟩
  · isplitl [Ha]
    · iexact Ha
    · iexact Hf
  imod Hclose $$ [Ha]
  · iexists ⟨R, HasRank.fits⟩
    iexact Ha
  imodintro
  iexact Hf

end Shared

end SavedExamples
end NoStepIndex

end

module

public import NoStepIndex.Model.Saved.Saved
public import NoStepIndex.Model.Ghost.Base
public import NoStepIndex.Model.Heap.HeapCam
public import NoStepIndex.Model.InvTower.Invariants

/-! # Saved propositions: examples

The saved propositions of `NoStepIndex/Model/Saved/Saved.lean`, in the proof mode. A saved
proposition is ghost state of its own: `savedProp D r γ P` says that the ghost name `γ` of rank
`r` holds a label that the decoder `dec D` reads as `P`. Allocation is a basic update, with no
mask, no namespace and no invariant, and agreement is equality, with no later.

* **Allocation and agreement** at `I := Nat`, in any world that has saved propositions
  (`[GhostIn (GNamed (Over U SavedF)) GF]`) and at any interpretation `D` of the names: a saved
  proposition (and a saved predicate) for a content of rank `2` is allocated at rank `2`; any
  saved proposition at the same name is the content itself, exactly. Agreement asks nothing of
  the two contents. A closed instance reads off, through `bupd_soundness`, that two saved
  propositions of different contents were allocated at different names.
* **Nesting: the rank discipline.** A saved proposition of rank `2` owns ghost state of rank `2`,
  so it has rank `3`: ghost state of rank `3` saves it as a proposition of lower rank, with the
  ranks found by instance search, and two such saved propositions at one name of rank `3`, with
  an inner one, give back the inner content exactly. It does not fit at rank `2`
  (`not_fits_savedProp`), so ghost state of rank `2` cannot save it as a proposition of lower
  rank, and with no names it cannot be saved at rank `2` at all. A name can mean such a
  proposition: a saved proposition about the very cell that saves it is
  `NoStepIndex/Examples/Model/Ghost/SavedSelf.lean`.
* **Mutable higher-order ghost state by indirection.** The base of the world is the heap and a
  first-order pointer (`HeapCam Loc Val × G`), owned by `ownBaseIn`, and its ghost state is that
  of invariants, saved propositions and saved predicates, with no names (`SGF A`). The pointer
  holds the name of a saved proposition: a rank and a ghost name. With an exclusive pointer
  (`ExclPtr`) the owner updates it alone; with an authoritative pointer (`AuthPtr`, one location
  of a ghost heap of names) the authority and the fragment agree exactly and update together, a
  higher-order ghost variable. The authority of a content of rank `2` has rank `3`, so it is
  shared through an invariant whose body quantifies over the propositions of rank `2`.

## What was awkward

* *Parenthesizing basic updates.* `|==> P ∗ Q` parses as `(|==> P) ∗ Q`; a basic update of a
  separating conjunction is written `|==> (P ∗ Q)`.
* *A constant signature.* With no names the signature is `NoLabels`, a constant function, so
  Lean does not find it from the type of `noLabelDec`; it is given by name (`(U := NoLabels)`).
* *The component of the pointer is read off its element.* `ownBaseIn a` finds the component of
  the base from the type of `a`, so an element written with an anonymous constructor is given
  its type.
* *Unifying the authority of a function.* The lemmas of `HeapCam` take the heap `σ` implicitly;
  for `σ := fun _ => some k` the unifier solves `σ l = some k` by `σ := some`, so `σ` and `l` are
  given by name.
* *Numerals in a binder of an `iprop`.* In `iprop(∃ Q : {Q // Fits 2 Q}, mpropAuth Q.1)` the
  rank of `Q.1` is not found (`HasRank.val`) unless the numeral is typed, `Fits (2 : Nat) Q`.
* *A rank instance proved by instance search* (`hasRank_mpropAuth`) must not have its own
  `RankEq` hypothesis in scope, or instance search uses it for the inner saved proposition; the
  fitting statement is proved first (`fits_mpropAuth`). -/

@[expose] public noncomputable section

noncomputable section

namespace NoStepIndex
namespace SavedExamples
open Iris Iris.BI Iris.ProofMode ORA

universe u

/-- The ghost state of the closed examples: invariants, saved propositions, and saved predicates
over `A`, all with no names. -/
abbrev SGF (A : Type u) : Type u → Type u :=
  GProd (Over NoLabels RegF)
    (GProd (GNamed (Over NoLabels SavedF)) (GNamed (Over NoLabels (SavedPredF A))))

/-! ## Allocation and agreement at `I := Nat` -/

section Basic
variable {B : Type} [UCMRA B] {GF : Type → Type} [∀ X, UCMRA (GF X)] {U : Type → Type}
  [GhostIn (GNamed (Over U SavedF)) GF] {D : (r : Nat) → U (Carrier B GF r) → IProp Nat B GF}

/-- Allocate a saved proposition for `P`, of rank `2`, at rank `2`: any saved proposition at the
same name is `P` itself. -/
example (P Q : IProp Nat B GF) [HasRank P 2] :
    ⊢ |==> ∃ γ, savedProp D 2 γ P ∗ (savedProp D 2 γ Q -∗ ⌜P = Q⌝) := by
  imod savedProp_alloc_native (D := D) (P := P) with ⟨%γ, #H⟩
  imodintro
  iexists γ
  isplitl []
  · iexact H
  · iintro H'
    iapply savedProp_agree
    isplitl []
    · iexact H
    · iexact H'

/-- Agreement does not need the two contents to be found at the same rank (here `2` and `5`):
the rank is the one of the name. -/
example (γ : GName) (P Q : IProp Nat B GF) [HasRank P 2] [HasRank Q 5] :
    savedProp D 2 γ P ∗ savedProp D 2 γ Q ⊢ ⌜P = Q⌝ :=
  savedProp_agree

end Basic

section BasicPred
variable {B A : Type} [UCMRA B] {GF : Type → Type} [∀ X, UCMRA (GF X)] {U : Type → Type}
  [GhostIn (GNamed (Over U (SavedPredF A))) GF]
  {D : (r : Nat) → U (Carrier B GF r) → IProp Nat B GF}

/-- Saved predicates: allocate one for `Φ`, whose values have rank `2`; any saved predicate at the
same name is `Φ` itself. -/
example (Φ Ψ : A → IProp Nat B GF) [∀ a, HasRank (Φ a) 2] :
    ⊢ |==> ∃ γ, savedPred D 2 γ Φ ∗ (savedPred D 2 γ Ψ -∗ ⌜Φ = Ψ⌝) := by
  imod savedPred_alloc (D := D) (r := 2) (Φ := Φ) (fun _ => storable_of_fits HasRank.fits)
    with ⟨%γ, #H⟩
  imodintro
  iexists γ
  isplitl []
  · iexact H
  · iintro H'
    iapply savedPred_agree
    isplitl []
    · iexact H
    · iexact H'

end BasicPred

/-! ## Non-vacuity

A closed instance (base `Unit`, the ghost state `SGF Unit`, no names): allocate saved
propositions of rank `2` for a lift of rank `2` and for `False`, and read off, through
`bupd_soundness`, that they were allocated at two different names. -/

section Closed

/-- A raw predicate of rank `2` that holds everywhere, lifted. -/
abbrev top₂ : IProp Nat Unit (SGF Unit) := lift 2 (ofPred fun _ => True)

/-- Allocate saved propositions of rank `2` for `top₂` and for `False`: their names differ,
since agreement would make the two contents equal. -/
example : ∃ γ γ' : GName, γ ≠ γ' := by
  have hne : top₂ ≠ iprop(False) := fun e =>
    Pred.consistency (M := World Nat Unit (SGF Unit)) <| e ▸ Pred.emp_entails_iff.2
      ⟨unit_valid, _, ord_refl _, by rw [toPred_ofPred]; trivial⟩
  refine Pred.bupd_soundness (M := World Nat Unit (SGF Unit)) ?_
  imod savedProp_alloc_native (U := NoLabels) (D := noLabelDec) (P := top₂) with ⟨%γ, #H⟩
  imod savedProp_alloc (U := NoLabels) (D := noLabelDec) (r := 2) (P := iprop(False))
    (storable_of_fits (fits_false 2)) with ⟨%γ', #H'⟩
  have key : (savedProp (U := NoLabels) noLabelDec 2 γ top₂ ∗
      savedProp (U := NoLabels) noLabelDec 2 γ' iprop(False) : IProp Nat Unit (SGF Unit)) ⊢
        ⌜γ ≠ γ'⌝ := by
    by_cases e : γ = γ'
    · subst e
      exact savedProp_agree.trans (pure_mono fun h => absurd h hne)
    · exact pure_intro e
  imodintro
  iapply (key.trans (pure_mono fun h => ⟨γ, γ', h⟩))
  isplitl []
  · iexact H
  · iexact H'

end Closed

/-! ## Nesting: the rank discipline -/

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
  isplitl []
  · iexact H
  · iexact H'

/-- Two saved propositions at one name of rank `3` agree on the saved propositions of rank `2`
that they save, and with the saved proposition of the first, the second gives back `P`
exactly. -/
example (γ γ' : GName) (P Q : IProp Nat B GF) :
    savedProp D 3 γ' (savedProp D 2 γ P) ∗ savedProp D 3 γ' (savedProp D 2 γ Q) ∗
      savedProp D 2 γ P ⊢ ⌜P = Q⌝ := by
  iintro ⟨H₁, H₂, #H⟩
  ihave %e := savedProp_agree $$ [H₁ H₂]
  · isplitl [H₁]
    · iexact H₁
    · iexact H₂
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
  [GhostIn (GNamed (Over NoLabels SavedF)) GF]

/-- With no names, a saved proposition of rank `2` cannot be saved at rank `2` at all: a label
of rank `2` is then a proposition that fits at `2`. -/
example (γ : GName) (P : IProp Nat B GF) [HasRank P 2] :
    ¬Storable (U := NoLabels) noLabelDec 2 (savedProp (U := NoLabels) noLabelDec 2 γ P) := by
  rintro ⟨c | u, hc⟩
  · refine not_fits_savedProp (U := NoLabels) (D := noLabelDec) (γ := γ)
      (storable_of_fits (HasRank.fits (P := P))) ?_
    rw [← hc]
    exact fits_lift 2 c
  · exact u.elim

end NestingNoNames

/-! ## Mutable higher-order ghost state, by indirection

A saved proposition never changes, but a first-order pointer to its name may: a mutable saved
proposition is a pointer in the first-order ghost state `G` of a base `HeapCam Loc Val × G`,
which holds a rank and a ghost name, together with the saved proposition of that name. Updating
it allocates a fresh saved proposition and moves the pointer.

* With an exclusive pointer (`G := Option (Excl (DiscreteO (I × GName)))`), `mprop P` alone
  updates to `mprop Q`, but nobody else can know the pointer.
* With an authoritative pointer (`G := HeapCam PUnit (I × GName)`, one location of a ghost heap
  of names), the authority `mpropAuth P` and the exclusive fragment `mprop Q` agree, `P = Q`
  exactly, and together they update to `mpropAuth R ∗ mprop R`: a higher-order ghost variable,
  with no later. -/

section Mutable
variable {I : Type u} [Rank I] {Loc Val A : Type u}

namespace ExclPtr

/-- The propositions of the heap model with an exclusive pointer to a name as further ghost
state of the base, and the ghost state `SGF A`. -/
abbrev MProp (I Loc Val A : Type u) [Rank I] : Type u :=
  IProp I (HeapCam Loc Val × Option (Excl (DiscreteO (I × GName)))) (SGF A)

/-- The exclusive pointer holds the name `k`: a rank and a ghost name. -/
def ptr (k : I × GName) : MProp I Loc Val A :=
  ownBaseIn (some (Excl.excl ⟨k⟩) : Option (Excl (DiscreteO (I × GName))))

/-- The pointer has the least rank. -/
instance hasRank_ptr (k : I × GName) : HasRank (ptr k : MProp I Loc Val A) Rank.zero :=
  HasRank.ownBaseIn _

/-- The pointer can be moved. -/
theorem ptr_update (k k' : I × GName) : (ptr k : MProp I Loc Val A) ⊢ |==> ptr k' :=
  ownBaseIn_update (Update.option _ _ (Update.exclusive trivial))

/-- A mutable saved proposition: the pointer holds the name `(r, γ)`, and `γ` saves `P` at the
rank `r` of `P`. -/
def mprop (P : MProp I Loc Val A) {r : I} [HasRank P r] : MProp I Loc Val A :=
  iprop(∃ γ, ptr (r, γ) ∗ savedProp (U := NoLabels) noLabelDec r γ P)

/-- Update: allocate a fresh saved proposition for `Q` at its rank `r'`, and move the pointer to
it. -/
theorem mprop_update {P Q : MProp I Loc Val A} {r r' : I} [HasRank P r] [HasRank Q r'] :
    mprop P ⊢ |==> mprop Q := by
  unfold mprop
  iintro ⟨%γ, Hp, _⟩
  imod savedProp_alloc_native (U := NoLabels) (D := noLabelDec) (P := Q) with ⟨%γ', #H⟩
  imod ptr_update (r, γ) (r', γ') $$ Hp with Hp
  imodintro
  iexists γ'
  isplitl [Hp]
  · iexact Hp
  · iexact H

/-- Reading: the pointer and the saved proposition of the name it holds give back `P` exactly,
against any saved proposition of the same name. -/
theorem mprop_agree {r : I} {γ : GName} {P Q : MProp I Loc Val A} :
    ptr (r, γ) ∗ savedProp (U := NoLabels) noLabelDec r γ P ∗
      savedProp (U := NoLabels) noLabelDec r γ Q ⊢ ⌜P = Q⌝ := by
  iintro ⟨_, H, H'⟩
  iapply savedProp_agree
  isplitl [H]
  · iexact H
  · iexact H'

end ExclPtr

namespace AuthPtr

/-- The propositions of the heap model with one location of a ghost heap of names as further
ghost state of the base, and the ghost state `SGF A`. -/
abbrev MProp (I Loc Val A : Type u) [Rank I] : Type u :=
  IProp I (HeapCam Loc Val × HeapCam PUnit.{u + 1} (I × GName)) (SGF A)

/-- The authority of the pointer: it holds the name `k`. -/
def ptrAuth (k : I × GName) : MProp I Loc Val A :=
  ownBaseIn (HeapCam.auth fun _ => some k : HeapCam PUnit.{u + 1} (I × GName))

/-- The exclusive fragment of the pointer: it holds the name `k`. -/
def ptrFrag (k : I × GName) : MProp I Loc Val A :=
  ownBaseIn (HeapCam.frag PUnit.unit k : HeapCam PUnit.{u + 1} (I × GName))

/-- The authority has the least rank. -/
instance hasRank_ptrAuth (k : I × GName) : HasRank (ptrAuth k : MProp I Loc Val A) Rank.zero :=
  HasRank.ownBaseIn _

/-- The fragment has the least rank. -/
instance hasRank_ptrFrag (k : I × GName) : HasRank (ptrFrag k : MProp I Loc Val A) Rank.zero :=
  HasRank.ownBaseIn _

/-- The unallocated pointer is owned by the authority of the empty ghost heap. -/
abbrev ptrNone : MProp I Loc Val A :=
  ownBaseIn (HeapCam.auth fun _ => none : HeapCam PUnit.{u + 1} (I × GName))

/-- Allocation of the pointer, at any name. -/
theorem ptr_alloc (k : I × GName) :
    (ptrNone : MProp I Loc Val A) ⊢ |==> (ptrAuth k ∗ ptrFrag k) :=
  (ownBaseIn_update (HeapCam.auth_alloc_update (σ := fun _ => none) (σ' := fun _ => some k)
    (l := PUnit.unit) rfl rfl fun _ h => (h (Subsingleton.elim _ _)).elim)).trans
      (bupd_mono ownBaseIn_op.1)

/-- The authority and the fragment agree on the name. -/
theorem ptr_agree {k k' : I × GName} :
    (ptrAuth k ∗ ptrFrag k' : MProp I Loc Val A) ⊢ ⌜k = k'⌝ :=
  ownBaseIn_op.2.trans <| ownBaseIn_valid.trans <| pure_mono fun hv =>
    Option.some.inj (HeapCam.lookup_of_valid_auth_op_frag (σ := fun _ => some k)
      (l := PUnit.unit) hv)

/-- The authority and the fragment together move the pointer. -/
theorem ptr_update (k k' : I × GName) :
    (ptrAuth k ∗ ptrFrag k : MProp I Loc Val A) ⊢ |==> (ptrAuth k' ∗ ptrFrag k') :=
  ownBaseIn_op.2.trans <| (ownBaseIn_update (HeapCam.auth_op_frag_update
    (σ := fun _ => some k) (σ' := fun _ => some k') (l := PUnit.unit) (v := k) rfl
      fun _ h => (h (Subsingleton.elim _ _)).elim)).trans (bupd_mono ownBaseIn_op.1)

/-- The authority of a mutable saved proposition: the pointer holds the name `(r, γ)`, and `γ`
saves `P` at the rank `r` of `P`. -/
def mpropAuth (P : MProp I Loc Val A) {r : I} [HasRank P r] : MProp I Loc Val A :=
  iprop(∃ γ, ptrAuth (r, γ) ∗ savedProp (U := NoLabels) noLabelDec r γ P)

/-- The exclusive fragment of a mutable saved proposition: the pointer holds the name `(r, γ)`,
and `γ` saves `P` at the rank `r` of `P`. -/
def mprop (P : MProp I Loc Val A) {r : I} [HasRank P r] : MProp I Loc Val A :=
  iprop(∃ γ, ptrFrag (r, γ) ∗ savedProp (U := NoLabels) noLabelDec r γ P)

variable {P Q R : MProp I Loc Val A} {r r' t : I}

/-- The authority of a mutable saved proposition of rank `r` fits at `Rank.succ r`. -/
theorem fits_mpropAuth [HasRank P r] : Fits (Rank.succ r) (mpropAuth P (r := r)) :=
  (inferInstance : HasRank iprop(∃ γ, ptrAuth (r, γ) ∗
    savedProp (U := NoLabels) noLabelDec r γ P) (Rank.succ r)).fits

/-- The fragment of a mutable saved proposition of rank `r` fits at `Rank.succ r`. -/
theorem fits_mprop [HasRank P r] : Fits (Rank.succ r) (mprop P (r := r)) :=
  (inferInstance : HasRank iprop(∃ γ, ptrFrag (r, γ) ∗
    savedProp (U := NoLabels) noLabelDec r γ P) (Rank.succ r)).fits

/-- The authority of a mutable saved proposition of rank `r` has rank `Rank.succ r`, so it can be
kept in an invariant above `r`. -/
instance hasRank_mpropAuth [HasRank P r] [e : RankEq (Rank.succ r) t] :
    HasRank (mpropAuth P (r := r)) t :=
  ⟨e.eq ▸ fits_mpropAuth⟩

/-- The fragment of a mutable saved proposition of rank `r` has rank `Rank.succ r`. -/
instance hasRank_mprop [HasRank P r] [e : RankEq (Rank.succ r) t] :
    HasRank (mprop P (r := r)) t :=
  ⟨e.eq ▸ fits_mprop⟩

/-- Allocation: from the unallocated pointer, a mutable saved proposition for `P`, saved at its
rank `r`. -/
theorem mprop_alloc [HasRank P r] : ptrNone ⊢ |==> (mpropAuth P ∗ mprop P) := by
  unfold mpropAuth mprop
  iintro Hn
  imod savedProp_alloc_native (U := NoLabels) (D := noLabelDec) (P := P) with ⟨%γ, #H⟩
  imod ptr_alloc (r, γ) $$ Hn with ⟨Ha, Hf⟩
  imodintro
  isplitl [Ha]
  · iexists γ
    isplitl [Ha]
    · iexact Ha
    · iexact H
  · iexists γ
    isplitl [Hf]
    · iexact Hf
    · iexact H

/-- Agreement: knowing the pointer (the authority) and the saved proposition of the name it
holds gives back the content of the fragment exactly. -/
theorem mprop_agree [HasRank P r] [HasRank Q r'] :
    mpropAuth P ∗ mprop Q ⊢ ⌜P = Q⌝ := by
  unfold mpropAuth mprop
  iintro ⟨⟨%γ, Ha, H⟩, ⟨%γ', Hf, H'⟩⟩
  ihave %e := ptr_agree $$ [Ha Hf]
  · isplitl [Ha]
    · iexact Ha
    · iexact Hf
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
  iapply savedProp_agree
  isplitl [H]
  · iexact H
  · iexact H'

/-- Update: the authority and the fragment together allocate a fresh saved proposition for `R`
at its rank `t`, and move the pointer to it. -/
theorem mprop_update [HasRank P r] [HasRank Q r'] [HasRank R t] :
    mpropAuth P ∗ mprop Q ⊢ |==> (mpropAuth R ∗ mprop R) := by
  unfold mpropAuth mprop
  iintro ⟨⟨%γ, Ha, _⟩, ⟨%γ', Hf, _⟩⟩
  ihave %e := ptr_agree $$ [Ha Hf]
  · isplitl [Ha]
    · iexact Ha
    · iexact Hf
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
  imod savedProp_alloc_native (U := NoLabels) (D := noLabelDec) (P := R) with ⟨%γ'', #H⟩
  imod ptr_update (r, γ) (t, γ'') $$ [Ha Hf] with ⟨Ha, Hf⟩
  · isplitl [Ha]
    · iexact Ha
    · iexact Hf
  imodintro
  isplitl [Ha]
  · iexists γ''
    isplitl [Ha]
    · iexact Ha
    · iexact H
  · iexists γ''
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
example (N : Name → Prop) (P R : MProp Nat Loc Val A) [HasRank P 2] [HasRank R 2] :
    invP N iprop(∃ Q : {Q : MProp Nat Loc Val A // Fits (2 : Nat) Q}, mpropAuth Q.1) ∗ mprop P ⊢
      fupd (cut 5) (dec (U := NoLabels) noLabelDec) (cut 5) (cut 5) (mprop R) := by
  iintro ⟨#Hinv, Hf⟩
  imod invP_acc (U := NoLabels) (D := noLabelDec) (nspace_subset_cut (by decide))
    (nspace_subset_cut (by decide)) $$ Hinv with ⟨⟨%Q, Ha⟩, Hclose⟩
  -- the invariant holds `P` itself
  ihave %e := mprop_agree $$ [Ha Hf]
  · isplitl [Ha]
    · iexact Ha
    · iexact Hf
  imod mprop_update (R := R) $$ [Ha Hf] with ⟨Ha, Hf⟩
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

end

import NoStepIndex.Model.Tower.Invariants
import NoStepIndex.Model.Labels.Signature

/-! # Saved propositions: higher-order ghost state from labels

An application label of rank `r` may carry raw predicates of rank `r`
(`LabelAt B U r = Carrier B U r ⊕ U (Carrier B U r)`, `NoStepIndex/Model/Tower/World.lean`). A *saved
proposition* is then a registered name whose label carries the representative of a proposition
and whose decoded body is trivial: the registry's one-shot label is the saved datum, and agreement
of labels is agreement of the saved propositions, exactly (Leibniz equality, no later).

* The label signatures (`NoStepIndex/Model/Labels/Signature.lean`) `SavedPropU`, one label saving one
  datum, and `SavedPredU A`, one label saving a family of data indexed by `A`. The library is
  stated for any ambient signature `U` that contains them (`[LabelIn SavedPropU U]`,
  `[LabelIn (SavedPredU A) U]`), so it combines with the labels of other libraries at one decoder.
* `SavedDec D`: the interpretation `D` decodes the saved label to a proposition that holds
  trivially (e.g. `emp`), so that allocating it needs no body.
* `savedProp k P`: the name `k` is registered with the saved label of the representative of `P`
  at the rank `r` found for `P` (`HasRank P r`). It is persistent and has rank `Rank.succ r`
  (`HasRank.savedProp`), so it may itself be saved or stored at any higher rank.
* `savedProp_alloc`: a fresh saved proposition in a namespace of rank `r`, over any domain
  containing it, at any mask (no mask condition, no body).
* `savedProp_agree`: `savedProp k P ∗ savedProp k Q ⊢ ⌜P = Q⌝`, for `P` and `Q` found at any
  ranks: the tag forces both ranks to be the rank of `k`.
* `SavedPredDec A D`, `savedPred k Φ`, `savedPred_alloc`, `savedPred_agree`: the same for saved
  predicates `Φ : A → IProp I B U`, with a label carrying `A → Carrier B U r`; agreement is
  `⌜Φ = Ψ⌝`.
* The trivial open blocks of the two signatures (`savedPropBlock`, `savedPredBlock`: every label
  means `emp`). An interpretation that solves them decodes saved labels trivially
  (`SavedPropU.savedDec_of_solves`, `SavedPredU.savedPredDec_of_solves`), so the library applies
  at any decoder assembled from a sum of signatures that contains these
  (`NoStepIndex/Examples/Model/Labels/LabelSum.lean`).
* `SavedU A`: the sum of the two signatures and nothing else, `LabelSum SavedPropU (SavedPredU A)`,
  with its interpretation `SavedU.interp` (every label decodes to `emp`), which is stratified and
  decodes saved labels trivially; the examples (`NoStepIndex/Examples/Model/Labels/Saved.lean`) use it.

Nothing here needs a new resource algebra or a later: the cells of the registry
(`NoStepIndex/Model/Algebra/Cell.lean`) already carry arbitrary labels, and the tower makes the
labels of rank `r` contain the propositions of rank `r`. -/

noncomputable section

namespace NoStepIndex
open Iris Iris.BI ORA Registry

universe u v

/-! ## The signatures -/

/-- The signature of saved propositions: one label saving one datum. -/
inductive SavedPropU (X : Type u) : Type u where
  /-- A saved datum. -/
  | saved (p : X)

/-- The signature of saved predicates over `A`: one label saving a family of data indexed by
`A`. -/
inductive SavedPredU (A : Type u) (X : Type u) : Type u where
  /-- A saved family of data indexed by `A`. -/
  | savedPred (f : A → X)

section
variable {I : Type u} [Rank I] {B : Type v} [UCMRA B] {U : Type (max u v) → Type (max u v)}

/-- The interpretation `D` decodes a saved label to a proposition that holds trivially. -/
class SavedDec [LabelIn SavedPropU U] (D : (r : I) → U (Carrier B U r) → IProp I B U) :
    Prop where
  /-- A saved label decodes to a proposition that holds trivially. -/
  dec_saved : ∀ r (p : Carrier B U r), ⊢ D r (LabelIn.inj (SavedPropU.saved p))

/-- The interpretation `D` decodes a saved family to a proposition that holds trivially. -/
class SavedPredDec (A : Type (max u v)) [LabelIn (SavedPredU A) U]
    (D : (r : I) → U (Carrier B U r) → IProp I B U) : Prop where
  /-- A saved family decodes to a proposition that holds trivially. -/
  dec_savedPred : ∀ r (f : A → Carrier B U r), ⊢ D r (LabelIn.inj (SavedPredU.savedPred f))

/-! ## Saved propositions -/

section SavedProp

variable [LabelIn SavedPropU U]

/-- The saved proposition `P` at the name `k`: `k` is registered with the saved label of the
representative of `P`, at the rank `r` found for `P`. It holds only if `k` has rank `r`. -/
def savedProp (k : IName I) (P : IProp I B U) {r : I} [HasRank P r] : IProp I B U :=
  Registry.tag k ⟨r, .inr (LabelIn.inj (SavedPropU.saved (repr r P)))⟩

variable {D : (r : I) → U (Carrier B U r) → IProp I B U} {S E : NSet (IName I)}
  {N : Name → Prop} {k : IName I} {P Q : IProp I B U} {r r' : I}

/-- A saved proposition is persistent. -/
instance savedProp_persistent [HasRank P r] : Persistent (savedProp k P (r := r)) := by
  unfold savedProp; infer_instance

/-- The handle of a saved proposition of rank `r` has rank `Rank.succ r` (computed through
`RankEq`, as for an invariant handle, so that it can be ranked under a binder). -/
instance HasRank.savedProp {t : I} [HasRank P r] [e : RankEq (Rank.succ r) t] :
    HasRank (NoStepIndex.savedProp k P (r := r)) t :=
  ⟨e.eq ▸ fits_pure_and fun _ => fits_tagAt (Rank.lt_succ r) k.2 _⟩

/-- A saved proposition lives at the rank found for its content. -/
theorem savedProp_rank [HasRank P r] : savedProp k P (r := r) ⊢ ⌜r = k.1⌝ :=
  and_elim_l

/-- Allocation: a fresh saved proposition for `P` in the namespace `N` of rank `r` (the rank
found for `P`), over any domain `S` that contains it, at any mask. -/
theorem savedProp_alloc [SavedDec D] [HasRank P r] (hN : NSet.Infinite N)
    (hS : NSet.Subset (nspace r N) S) :
    ⊢ fupd S (dec D) E E iprop(∃ k, ⌜nspace r N k⌝ ∗ savedProp k P (r := r)) :=
  (SavedDec.dec_saved r (repr r P)).trans <|
    inv_alloc (S := S) (d := dec D) (E := E) (N := nspace r N)
      (c := ⟨r, .inr (LabelIn.inj (SavedPropU.saved (repr r P)))⟩) (nspace_fresh hN hS _)

/-- Agreement: two saved propositions at one name are equal, exactly. The ranks found for them
may differ a priori; the tags force both to be the rank of `k`. -/
theorem savedProp_agree [HasRank P r] [HasRank Q r'] :
    savedProp k P (r := r) ∗ savedProp k Q (r := r') ⊢ (iprop(⌜P = Q⌝) : IProp I B U) :=
  tag_agree.trans <| pure_mono fun h => by
    obtain ⟨rfl, h⟩ := Sigma.mk.inj h
    exact repr_inj HasRank.fits HasRank.fits
      (SavedPropU.saved.inj (LabelIn.inj_injective (Sum.inr.inj (eq_of_heq h))))

end SavedProp

/-! ## Saved predicates -/

section SavedPred

variable {A : Type (max u v)} [LabelIn (SavedPredU A) U]

/-- The saved predicate `Φ` at the name `k`: `k` is registered with the saved label of the
family of representatives of `Φ`, at the common rank `r` found for the `Φ a`. -/
def savedPred (k : IName I) (Φ : A → IProp I B U) {r : I} [∀ a, HasRank (Φ a) r] :
    IProp I B U :=
  Registry.tag k ⟨r, .inr (LabelIn.inj (SavedPredU.savedPred fun a => repr r (Φ a)))⟩

variable {D : (r : I) → U (Carrier B U r) → IProp I B U} {S E : NSet (IName I)}
  {N : Name → Prop} {k : IName I} {Φ Ψ : A → IProp I B U} {r r' : I}

/-- A saved predicate is persistent. -/
instance savedPred_persistent [∀ a, HasRank (Φ a) r] :
    Persistent (savedPred k Φ (r := r)) := by
  unfold savedPred; infer_instance

/-- The handle of a saved predicate of rank `r` has rank `Rank.succ r`. -/
instance HasRank.savedPred {t : I} [∀ a, HasRank (Φ a) r] [e : RankEq (Rank.succ r) t] :
    HasRank (NoStepIndex.savedPred k Φ (r := r)) t :=
  ⟨e.eq ▸ fits_pure_and fun _ => fits_tagAt (Rank.lt_succ r) k.2 _⟩

/-- A saved predicate lives at the rank found for its values. -/
theorem savedPred_rank [∀ a, HasRank (Φ a) r] : savedPred k Φ (r := r) ⊢ ⌜r = k.1⌝ :=
  and_elim_l

/-- Allocation: a fresh saved predicate for `Φ` in the namespace `N` of rank `r` (the rank found
for the `Φ a`), over any domain `S` that contains it, at any mask. -/
theorem savedPred_alloc [SavedPredDec A D] [∀ a, HasRank (Φ a) r]
    (hN : NSet.Infinite N) (hS : NSet.Subset (nspace r N) S) :
    ⊢ fupd S (dec D) E E iprop(∃ k, ⌜nspace r N k⌝ ∗ savedPred k Φ (r := r)) :=
  (SavedPredDec.dec_savedPred r fun a => repr r (Φ a)).trans <|
    inv_alloc (S := S) (d := dec D) (E := E) (N := nspace r N)
      (c := ⟨r, .inr (LabelIn.inj (SavedPredU.savedPred fun a => repr r (Φ a)))⟩)
      (nspace_fresh hN hS _)

/-- Agreement: two saved predicates at one name are equal, exactly. -/
theorem savedPred_agree [∀ a, HasRank (Φ a) r] [∀ a, HasRank (Ψ a) r'] :
    savedPred k Φ (r := r) ∗ savedPred k Ψ (r := r') ⊢ (iprop(⌜Φ = Ψ⌝) : IProp I B U) :=
  tag_agree.trans <| pure_mono fun h => by
    obtain ⟨rfl, h⟩ := Sigma.mk.inj h
    have e := SavedPredU.savedPred.inj (LabelIn.inj_injective (Sum.inr.inj (eq_of_heq h)))
    exact funext fun a => repr_inj HasRank.fits HasRank.fits (congrFun e a)

end SavedPred

end

/-! ## The open blocks of saved data

Each signature comes with its trivial open block. Any interpretation that solves these blocks (for
instance the least or greatest solution of a sum of open blocks containing them,
`NoStepIndex/Model/Labels/Signature.lean`) decodes saved labels trivially, so allocation and agreement
apply at it. -/

section Blocks
variable {I : Type u} [Rank I] {B : Type v} [UCMRA B] {U : Type (max u v) → Type (max u v)}
  {A : Type (max u v)}

/-- The open block of saved propositions: every saved label means `emp`. -/
def savedPropBlock : SubBlock I B U SavedPropU where
  op _ _ _ := iprop(emp)
  mono _ _ _ _ _ := .rfl
  fits _ _ _ _ := fits_emp _

/-- The open block of saved predicates over `A`: every saved label means `emp`. -/
def savedPredBlock (A : Type (max u v)) : SubBlock I B U (SavedPredU A) where
  op _ _ _ := iprop(emp)
  mono _ _ _ _ _ := .rfl
  fits _ _ _ _ := fits_emp _

variable {D : (r : I) → U (Carrier B U r) → IProp I B U}

/-- An interpretation that solves the open block of saved propositions decodes a saved label
trivially. -/
instance SavedPropU.savedDec_of_solves [LabelIn SavedPropU U]
    [h : (savedPropBlock (I := I) (B := B) (U := U)).Solves D] : SavedDec D :=
  ⟨fun r p => (h.unfold r (SavedPropU.saved p)).2⟩

/-- An interpretation that solves the open block of saved predicates over `A` decodes a saved
family trivially. -/
instance SavedPredU.savedPredDec_of_solves [LabelIn (SavedPredU A) U]
    [h : (savedPredBlock (I := I) (B := B) (U := U) A).Solves D] : SavedPredDec A D :=
  ⟨fun r f => (h.unfold r (SavedPredU.savedPred f)).2⟩

end Blocks

/-! ## The labels of saved data alone -/

/-- The application labels of saved propositions and of saved predicates over `A`, and nothing
else: the sum of the two signatures. -/
abbrev SavedU (A : Type u) : Type u → Type u := LabelSum SavedPropU (SavedPredU A)

namespace SavedU

variable {A : Type (max u v)}
variable {I : Type u} [Rank I] {B : Type v} [UCMRA B]

/-- The interpretation of the saved labels: every label decodes to `emp`. -/
def interp : (r : I) → SavedU A (Carrier B (SavedU A) r) → IProp I B (SavedU A) :=
  fun _ _ => iprop(emp)

/-- The interpretation is stratified: `emp` fits everywhere. -/
instance stratified_interp : Stratified (interp (A := A) (I := I) (B := B)) :=
  ⟨fun _ _ => fits_emp _⟩

/-- A saved proposition decodes to `emp`. -/
instance savedDec_interp : SavedDec (interp (A := A) (I := I) (B := B)) :=
  ⟨fun _ _ => .rfl⟩

/-- A saved predicate decodes to `emp`. -/
instance savedPredDec_interp : SavedPredDec A (interp (A := A) (I := I) (B := B)) :=
  ⟨fun _ _ => .rfl⟩

end SavedU

end NoStepIndex

end

module

public import Iris.Algebra.Agree
public import Iris.ProofMode
public import NoStepIndex.Model.Ghost.Named
public import NoStepIndex.Model.Ghost.Labels

/-! # Saved propositions

A saved proposition is ghost state: an agreement on a label, under a ghost name. It needs no
invariant, no world satisfaction and no mask.

* `saved r γ c`: the ghost name `γ` of rank `r` holds the label `c`. It is persistent, two labels
  of one ghost name are equal (`saved_agree`), and a fresh ghost name is allocated for any label,
  which may depend on the ghost name (`saved_alloc`, `saved_alloc_dep`).
* `savedProp D r γ P`: the ghost name `γ` holds a label that the decoder reads as `P`. Agreement
  is equality of the propositions (`savedProp_agree`), and `P` is any proposition that can be
  stored at `r` (`savedProp_alloc`): one that fits at `r`, or the meaning of a name. A
  proposition whose rank instance search finds is stored at that rank
  (`savedProp_alloc_native`). A saved proposition of rank `r` fits above `r`
  (`fits_savedProp`) and, when its proposition can be stored at `r`, not at `r`
  (`not_fits_savedProp`).
* `savedPred D r γ Φ`: saved predicates. The ghost name `γ` holds a family of labels that the
  decoder reads as the family `Φ` of propositions (`savedFam`); agreement is equality
  (`savedPred_agree`), and a fresh ghost name is allocated for any family that can be stored at
  `r` (`savedPred_alloc`).
* `Examples/Model/Ghost/SavedSelf.lean` saves, under a ghost name of rank `r`, a proposition about
  the ghost state of that ghost name (`exists_savedProp_self`). The proposition does not fit at
  `r` (`not_fits_saved`), so it is held by a name. -/

@[expose] public noncomputable section

noncomputable section

namespace NoStepIndex
open Iris Iris.BI ORA Pred
open ORA (core pcore unit)

universe w u v

/-- The ghost state of one saved label: an agreement. -/
abbrev SavedF (K : Type w) : Type w := Agree (DiscreteO K)

section
variable {I : Type u} [Rank I] {B : Type v} [UCMRA B] {GF : Type (max u v) → Type (max u v)}
  [∀ X, UCMRA (GF X)] {U : Type (max u v) → Type (max u v)}
  [GhostIn (GNamed (Over U SavedF)) GF]

/-! ## Saved labels -/

/-- The ghost name `γ` of rank `r` holds the label `c`. -/
def saved (r : I) (γ : GName) (c : LabelAt B GF U r) : IProp I B GF :=
  own (F := Over U SavedF) r γ (toAgree ⟨c⟩)

variable {r r' : I} {γ : GName} {c c' : LabelAt B GF U r}

instance saved_persistent : Persistent (saved r γ c : IProp I B GF) :=
  inferInstanceAs (Persistent (own (F := Over U SavedF) r γ (toAgree ⟨c⟩)))

/-- Two labels of one ghost name are equal. -/
theorem saved_agree : (saved r γ c ∗ saved r γ c' : IProp I B GF) ⊢ ⌜c = c'⌝ := by
  refine (own_op (F := Over U SavedF)).2.trans (own_valid.trans (pure_mono fun h => ?_))
  exact congrArg DiscreteO.car (toAgree_op_valid_iff_eq.mp h)

/-- A fresh ghost name for a label that may depend on the ghost name. -/
theorem saved_alloc_dep (f : GName → LabelAt B GF U r) :
    ⊢ (|==> ∃ γ, saved r γ (f γ) : IProp I B GF) := by
  refine (ownIn_unit (F := GNamed (Over U SavedF)) r).trans ?_
  have hup : UpdV (unit : GNamed (Over U SavedF) (Carrier B GF r)) fun m =>
      ∃ γ, m = GenMap.singleton γ (toAgree ⟨f γ⟩) := by
    intro z hz
    have hz' : ✓ z := by rwa [unit_left_id] at hz
    obtain ⟨γ, hγ⟩ := z.exists_fresh
    refine ⟨GenMap.singleton γ (toAgree ⟨f γ⟩), ⟨γ, rfl⟩, ?_⟩
    rw [GenMap.op_singleton_comm _ _ hγ]
    intro k
    change ✓ (Iris.alter z.car γ (some (toAgree ⟨f γ⟩)) k)
    unfold Iris.alter
    split
    · exact Agree.toAgree_valid
    · exact hz' k
  refine (ownIn_updV hup).trans (BIUpdate.mono ?_)
  refine exists_elim fun m => pure_elim_left fun ⟨γ, e⟩ => ?_
  subst e
  exact exists_intro_trans γ .rfl

/-- A fresh ghost name for any label. -/
theorem saved_alloc (c : LabelAt B GF U r) : ⊢ (|==> ∃ γ, saved r γ c : IProp I B GF) :=
  saved_alloc_dep fun _ => c

/-- A saved label of rank `r` fits at every rank above `r`. -/
theorem fits_saved (h : r < r') (γ : GName) (c : LabelAt B GF U r) :
    Fits r' (saved r γ c : IProp I B GF) :=
  fits_own (F := Over U SavedF) h γ _

/-- A saved label of rank `r` does not fit at `r`. -/
theorem not_fits_saved (γ : GName) (c : LabelAt B GF U r) :
    ¬Fits r (saved r γ c : IProp I B GF) :=
  not_fits_own (F := Over U SavedF) Agree.toAgree_valid

/-! ## Saved propositions -/

variable {D : (r : I) → U (Carrier B GF r) → IProp I B GF} {P Q : IProp I B GF}

/-- The ghost name `γ` of rank `r` holds a label that `D` reads as `P`. -/
def savedProp (D : (r : I) → U (Carrier B GF r) → IProp I B GF) (r : I) (γ : GName)
    (P : IProp I B GF) : IProp I B GF :=
  iprop(∃ c : LabelAt B GF U r, ⌜dec D ⟨r, c⟩ = P⌝ ∧ saved r γ c)

instance savedProp_persistent : Persistent (savedProp D r γ P) :=
  inferInstanceAs (Persistent iprop(∃ c : LabelAt B GF U r, ⌜dec D ⟨r, c⟩ = P⌝ ∧ saved r γ c))

/-- Agreement of saved propositions is equality. -/
theorem savedProp_agree : savedProp D r γ P ∗ savedProp D r γ Q ⊢ ⌜P = Q⌝ := by
  unfold savedProp
  iintro ⟨⟨%c, %hc, H⟩, ⟨%c', %hc', H'⟩⟩
  ihave %e := saved_agree $$ [H H']
  · isplitl [H]
    · iexact H
    · iexact H'
  ipureintro
  rw [← hc, ← hc', e]

/-- A fresh ghost name for any proposition that can be stored at `r`. -/
theorem savedProp_alloc (h : Storable D r P) : ⊢ |==> ∃ γ, savedProp D r γ P := by
  obtain ⟨c, hc⟩ := h
  refine (saved_alloc c).trans (BIUpdate.mono (exists_mono fun γ => ?_))
  exact exists_intro_trans c (and_intro (pure_intro hc) .rfl)

/-- A fresh ghost name for a proposition whose rank `r` instance search finds: it fits at `r`, so
it is stored at `r` as a proposition of lower rank. -/
theorem savedProp_alloc_native [HasRank P r] : ⊢ |==> ∃ γ, savedProp D r γ P :=
  savedProp_alloc (storable_of_fits HasRank.fits)

/-- A saved proposition of rank `r` fits at every rank above `r`. -/
theorem fits_savedProp (h : r < r') : Fits r' (savedProp D r γ P) :=
  Fits.exists fun c => Fits.and (fits_pure _ _) (fits_saved h γ c)

/-- A saved proposition of rank `r` is observed first at the successor of `r`. -/
instance HasRank.savedProp {t : I} [e : RankEq (Rank.succ r) t] :
    HasRank (savedProp D r γ P) t :=
  ⟨e.eq ▸ fits_savedProp (Rank.lt_succ r)⟩

/-- A saved proposition of rank `r` does not fit at `r`, when its proposition can be stored at
`r`: the world that owns its label and the unit world have the same projection below `r`. (A
proposition that cannot be stored at `r` is saved by no name of rank `r`.) -/
theorem not_fits_savedProp (h : Storable D r P) : ¬Fits r (savedProp D r γ P) := by
  obtain ⟨c, hc⟩ := h
  intro hF
  let w : World I B GF :=
    World.point r (GhostIn.inj (F := GNamed (Over U SavedF)) (GenMap.singleton γ (toAgree ⟨c⟩)))
  have hw : ✓ w := World.point_valid_iff.2 (GhostIn.valid_inj_iff.2
    (GenMap.singleton_valid_iff.2 Agree.toAgree_valid))
  have e : proj r w = proj r (unit : World I B GF) := by
    rw [World.proj_point_of_not_lt (Rank.lt_irrefl r), proj_unit]
  have hP : (savedProp D r γ P).holds w :=
    exists_holds.2 ⟨c, and_holds.2 ⟨pure_holds.2 ⟨hc, hw⟩, ownM_holds.2 ⟨hw, ord_refl _⟩⟩⟩
  obtain ⟨c', hc'⟩ := exists_holds.1 (hF _ _ hw unit_valid e hP)
  have h' := (World.ord_iff.1 (ownM_holds.1 (and_holds.1 hc').2).2).2 r
  rw [World.point_snd_self, World.unit_snd, ← GhostIn.inj_unit (F := GNamed (Over U SavedF))]
    at h'
  exact GenMap.not_singleton_ord_unit γ _ (GhostIn.ord_of_inj_ord (GF := GF) h')

end

/-! ## Saved predicates -/

/-- The ghost state of one saved family of labels, indexed by `A`: an agreement. -/
abbrev SavedPredF (A : Type w) (K : Type w) : Type w := Agree (DiscreteO (A → K))

section Pred
variable {I : Type u} [Rank I] {B : Type v} [UCMRA B] {GF : Type (max u v) → Type (max u v)}
  [∀ X, UCMRA (GF X)] {U : Type (max u v) → Type (max u v)} {A : Type (max u v)}
  [GhostIn (GNamed (Over U (SavedPredF A))) GF]
  {D : (r : I) → U (Carrier B GF r) → IProp I B GF} {r r' : I} {γ : GName}
  {Φ Ψ : A → IProp I B GF}

/-- The ghost name `γ` of rank `r` holds the family of labels `c`. -/
def savedFam (r : I) (γ : GName) (c : A → LabelAt B GF U r) : IProp I B GF :=
  own (F := Over U (SavedPredF A)) r γ (toAgree ⟨c⟩)

instance savedFam_persistent {c : A → LabelAt B GF U r} :
    Persistent (savedFam r γ c : IProp I B GF) :=
  inferInstanceAs (Persistent (own (F := Over U (SavedPredF A)) r γ (toAgree ⟨c⟩)))

/-- Two families of one ghost name are equal. -/
theorem savedFam_agree {c c' : A → LabelAt B GF U r} :
    (savedFam r γ c ∗ savedFam r γ c' : IProp I B GF) ⊢ ⌜c = c'⌝ := by
  refine (own_op (F := Over U (SavedPredF A))).2.trans (own_valid.trans (pure_mono fun h => ?_))
  exact congrArg DiscreteO.car (toAgree_op_valid_iff_eq.mp h)

/-- The ghost name `γ` of rank `r` holds a family of labels that `D` reads as `Φ`. -/
def savedPred (D : (r : I) → U (Carrier B GF r) → IProp I B GF) (r : I) (γ : GName)
    (Φ : A → IProp I B GF) : IProp I B GF :=
  iprop(∃ c : A → LabelAt B GF U r, ⌜∀ a, dec D ⟨r, c a⟩ = Φ a⌝ ∧ savedFam r γ c)

instance savedPred_persistent : Persistent (savedPred D r γ Φ) :=
  inferInstanceAs (Persistent
    iprop(∃ c : A → LabelAt B GF U r, ⌜∀ a, dec D ⟨r, c a⟩ = Φ a⌝ ∧ savedFam r γ c))

/-- Agreement of saved predicates is equality. -/
theorem savedPred_agree : savedPred D r γ Φ ∗ savedPred D r γ Ψ ⊢ ⌜Φ = Ψ⌝ := by
  unfold savedPred
  iintro ⟨⟨%c, %hc, H⟩, ⟨%c', %hc', H'⟩⟩
  ihave %e := savedFam_agree $$ [H H']
  · isplitl [H]
    · iexact H
    · iexact H'
  ipureintro
  subst e
  exact funext fun a => (hc a).symm.trans (hc' a)

/-- A fresh ghost name for any family of propositions that can be stored at `r`. -/
theorem savedPred_alloc (h : ∀ a, Storable D r (Φ a)) : ⊢ |==> ∃ γ, savedPred D r γ Φ := by
  refine (own_alloc (F := Over U (SavedPredF A)) (r := r)
    (a := toAgree ⟨fun a => (h a).choose⟩) Agree.toAgree_valid).trans
    (BIUpdate.mono (exists_mono fun γ => ?_))
  exact exists_intro_trans (fun a => (h a).choose)
    (and_intro (pure_intro fun a => (h a).choose_spec) .rfl)

/-- A saved predicate of rank `r` fits at every rank above `r`. -/
theorem fits_savedPred (h : r < r') : Fits r' (savedPred D r γ Φ) :=
  Fits.exists fun _ => Fits.and (fits_pure _ _) (fits_own (F := Over U (SavedPredF A)) h γ _)

/-- A saved predicate of rank `r` is observed first at the successor of `r`. -/
instance HasRank.savedPred {t : I} [e : RankEq (Rank.succ r) t] :
    HasRank (savedPred D r γ Φ) t :=
  ⟨e.eq ▸ fits_savedPred (Rank.lt_succ r)⟩

end Pred

end NoStepIndex

end

end

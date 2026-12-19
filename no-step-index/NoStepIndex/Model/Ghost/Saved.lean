module

public import Iris.Algebra.Lib.DFracAgree
public import Iris.BI.Lib.Fractional
public import Iris.ProofMode
public import NoStepIndex.Model.Ghost.Named
public import NoStepIndex.Model.Ghost.Labels

/-! # Saved propositions

Iris-Lean's saved propositions and predicates (`Iris.Instances.Lib.SavedProp`), as ghost state with
no invariant: a fraction of a ghost name of a rank holds a label (`saved`), which an interpretation
reads (`savedProp`, `savedPred`). Each law is Iris-Lean's, under a name of the same form
(`saved_agree` for `saved_anything_agree`, `savedProp_agree` for `saved_prop_agree`); allocation is
a basic update and agreement is equality, with no later. A saved proposition of rank `r` fits above
`r` and not at `r`.

## Main statements
`savedProp_alloc`, `savedProp_agree`, `savedProp_update`, `savedPred_agree`, `not_fits_savedProp` -/

@[expose] public noncomputable section

namespace NoStepIndex
open Iris Iris.BI Iris.ProofMode ORA Pred

universe w u v

/-- The ghost state of one saved label: Iris-Lean's fractions that agree on a value. -/
abbrev SavedF (K : Type w) : Type w := DFracAgree.DFracAgreeR (DiscreteO K)

section Labels
variable {I : Type u} [Rank I] {B : Type v} [UCMRA B] {GF : Type (max u v) → Type (max u v)}
  [∀ X, UCMRA (GF X)] {U : Type (max u v) → Type (max u v)}
  [GhostIn (GNamed (Over U SavedF)) GF]

/-! ## Saved labels -/

/-- The fraction `dq` of the ghost name `γ` of rank `r`, which holds the label `x` (Iris-Lean's
`saved_anything_own`). -/
def saved (r : I) (γ : GName) (dq : DFrac) (x : LabelAt B GF U r) : IProp I B GF :=
  own (F := Over U SavedF) r γ (DFracAgree.mk dq ⟨x⟩)

variable {r r' : I} {γ : GName} {dq dq₁ dq₂ : DFrac} {q₁ q₂ : Qp}
  {x y x₁ x₂ : LabelAt B GF U r} {J : GName → Prop}

instance saved_persistent : Persistent (saved r γ .discard x : IProp I B GF) := by
  unfold saved; infer_instance

theorem saved_op :
    (saved r γ (dq₁ • dq₂) x : IProp I B GF) ⊣⊢ saved r γ dq₁ x ∗ saved r γ dq₂ x :=
  (BIBase.BiEntails.of_eq (congrArg (own (F := Over U SavedF) r γ) DFracAgree.mk_op)).trans
    ownNamed_op

instance saved_fractional (r : I) (γ : GName) (x : LabelAt B GF U r) :
    Fractional (fun q : Qp => (saved r γ (.own q) x : IProp I B GF)) where
  fractional p q := saved_op (dq₁ := .own p) (dq₂ := .own q)

instance asFractional_saved {ioΦ ioq : InOut} (r : I) (γ : GName) (x : LabelAt B GF U r)
    (q : Qp) :
    AsFractional (saved r γ (.own q) x : IProp I B GF) ioΦ (fun q => saved r γ (.own q) x) ioq
      q where
  as_fractional := .rfl
  as_fractional_fractional := saved_fractional r γ x

theorem saved_alloc_strong (x : LabelAt B GF U r) (dq : DFrac) (hdq : ✓ dq)
    (hJ : PredInfinite J) : ⊢ (|==> ∃ γ, ⌜J γ⌝ ∗ saved r γ dq x : IProp I B GF) :=
  (ownNamed_alloc_strong hJ fun _ _ => DFracAgree.mk_valid.mpr hdq :
    ⊢ (|==> ∃ γ, ⌜J γ⌝ ∧ saved r γ dq x : IProp I B GF)).trans <|
      bupd_mono <| exists_mono fun _ => persistent_and_sep_mp

theorem saved_alloc_cofinite (x : LabelAt B GF U r) (G : List GName) (dq : DFrac) (hdq : ✓ dq) :
    ⊢ (|==> ∃ γ, ⌜γ ∉ G⌝ ∗ saved r γ dq x : IProp I B GF) :=
  saved_alloc_strong x dq hdq (PredInfinite.not_mem G)

theorem saved_alloc_dep (f : GName → LabelAt B GF U r) (dq : DFrac) (hdq : ✓ dq) :
    ⊢ (|==> ∃ γ, saved r γ dq (f γ) : IProp I B GF) :=
  ownNamed_alloc fun _ => DFracAgree.mk_valid.mpr hdq

theorem saved_alloc (x : LabelAt B GF U r) (dq : DFrac) (hdq : ✓ dq) :
    ⊢ (|==> ∃ γ, saved r γ dq x : IProp I B GF) :=
  saved_alloc_dep (fun _ => x) dq hdq

theorem saved_valid : (saved r γ dq x : IProp I B GF) ⊢ ⌜✓ dq⌝ :=
  ownNamed_valid.trans <| pure_mono DFracAgree.mk_valid.mp

theorem saved_valid_2 :
    (saved r γ dq₁ x ∗ saved r γ dq₂ y : IProp I B GF) ⊢ ⌜✓ (dq₁ • dq₂) ∧ x = y⌝ :=
  ownNamed_op.2.trans <| ownNamed_valid.trans <| pure_mono fun h =>
    let ⟨hq, ha⟩ := DFracAgree.op_valid.mp h
    ⟨hq, congrArg DiscreteO.car ha⟩

theorem saved_agree : (saved r γ dq₁ x ∗ saved r γ dq₂ y : IProp I B GF) ⊢ ⌜x = y⌝ :=
  saved_valid_2.trans <| pure_mono And.right

instance combineSepGives_saved :
    CombineSepGives (saved r γ dq₁ x : IProp I B GF) (saved r γ dq₂ y)
      iprop(⌜✓ (dq₁ • dq₂) ∧ x = y⌝) where
  combine_sep_gives := saved_valid_2.trans persistently_pure.2

instance combineSepAs_saved :
    CombineSepAs (saved r γ dq₁ x : IProp I B GF) (saved r γ dq₂ y) (saved r γ (dq₁ • dq₂) x) where
  combine_sep_as := by
    refine (and_intro saved_agree .rfl).trans (pure_elim_left fun e => ?_)
    subst e
    exact saved_op.2

theorem saved_persist : (saved r γ dq x : IProp I B GF) ⊢ |==> saved r γ .discard x :=
  ownNamed_update DFracAgree.persist

theorem saved_unpersist :
    (saved r γ .discard x : IProp I B GF) ⊢ |==> ∃ q, saved r γ (.own q) x :=
  (ownNamed_updateP DFracAgree.unpersist).trans <| bupd_mono <|
    exists_elim fun _ => pure_elim_left fun ⟨q, e⟩ => by
      subst e; exact exists_intro (Ψ := fun q => saved r γ (.own q) x) q

theorem saved_update (y : LabelAt B GF U r) :
    (saved r γ (.own 1) x : IProp I B GF) ⊢ |==> saved r γ (.own 1) y :=
  ownNamed_update (Update.exclusive (DFracAgree.mk_valid.mpr DFrac.valid_own_one))

theorem saved_update_2 (y : LabelAt B GF U r) (h : q₁ + q₂ = 1) :
    (saved r γ (.own q₁) x₁ ∗ saved r γ (.own q₂) x₂ : IProp I B GF) ⊢
      |==> (saved r γ (.own q₁) y ∗ saved r γ (.own q₂) y) :=
  ownNamed_op.2.trans <| (ownNamed_update (DFracAgree.Frac.update₂ h)).trans <|
    bupd_mono ownNamed_op.1

theorem saved_update_halves (y : LabelAt B GF U r) :
    (saved r γ (.own (1 : Qp).half) x₁ ∗ saved r γ (.own (1 : Qp).half) x₂ : IProp I B GF) ⊢
      |==> (saved r γ (.own (1 : Qp).half) y ∗ saved r γ (.own (1 : Qp).half) y) :=
  saved_update_2 y (Qp.half_add_half 1)

theorem fits_saved (h : r < r') (γ : GName) (dq : DFrac) (x : LabelAt B GF U r) :
    Fits r' (saved r γ dq x : IProp I B GF) :=
  fits_own (F := Over U SavedF) h γ _

theorem not_fits_saved (hdq : ✓ dq) (γ : GName) (x : LabelAt B GF U r) :
    ¬Fits r (saved r γ dq x : IProp I B GF) :=
  not_fits_own (F := Over U SavedF) (DFracAgree.mk_valid.mpr hdq)

/-! ## Saved propositions -/

variable {D : (r : I) → LabelAt B GF U r → IProp I B GF} {P Q P₁ P₂ : IProp I B GF}

/-- The fraction `dq` of the ghost name `γ` of rank `r`, which holds a label that `D` reads as `P`
(Iris-Lean's `saved_prop_own`). -/
def savedProp (D : (r : I) → LabelAt B GF U r → IProp I B GF) (r : I) (γ : GName) (dq : DFrac)
    (P : IProp I B GF) : IProp I B GF :=
  iprop(∃ x : LabelAt B GF U r, ⌜D r x = P⌝ ∧ saved r γ dq x)

private theorem savedProp_intro (hx : D r x = P) : saved r γ dq x ⊢ savedProp D r γ dq P :=
  exists_intro_trans x (and_intro (pure_intro hx) .rfl)

instance savedProp_persistent : Persistent (savedProp D r γ .discard P) := by
  unfold savedProp; infer_instance

theorem savedProp_op :
    savedProp D r γ (dq₁ • dq₂) P ⊣⊢ savedProp D r γ dq₁ P ∗ savedProp D r γ dq₂ P := by
  constructor
  · exact exists_elim fun _ => pure_elim_left fun hx =>
      saved_op.1.trans (sep_mono (savedProp_intro hx) (savedProp_intro hx))
  · unfold savedProp
    iintro ⟨⟨%x, %hx, H₁⟩, ⟨%y, %hy, H₂⟩⟩
    icombine H₁ H₂ gives %⟨_, e⟩
    subst e
    iexists x
    isplit
    · ipureintro
      exact hx
    · iapply saved_op.2
      isplitl [H₁]
      · iexact H₁
      · iexact H₂

instance savedProp_fractional (D : (r : I) → LabelAt B GF U r → IProp I B GF) (r : I)
    (γ : GName) (P : IProp I B GF) :
    Fractional (fun q : Qp => savedProp D r γ (.own q) P) where
  fractional p q := savedProp_op (dq₁ := .own p) (dq₂ := .own q)

instance asFractional_savedProp {ioΦ ioq : InOut} (D : (r : I) → LabelAt B GF U r → IProp I B GF)
    (r : I) (γ : GName) (P : IProp I B GF) (q : Qp) :
    AsFractional (savedProp D r γ (.own q) P) ioΦ (fun q => savedProp D r γ (.own q) P) ioq q where
  as_fractional := .rfl
  as_fractional_fractional := savedProp_fractional D r γ P

theorem savedProp_alloc_strong (h : Storable D r P) (dq : DFrac) (hdq : ✓ dq)
    (hJ : PredInfinite J) : ⊢ |==> ∃ γ, ⌜J γ⌝ ∗ savedProp D r γ dq P := by
  obtain ⟨x, hx⟩ := h
  exact (saved_alloc_strong x dq hdq hJ).trans <| bupd_mono <| exists_mono fun _ =>
    sep_mono_right (savedProp_intro hx)

theorem savedProp_alloc_cofinite (G : List GName) (h : Storable D r P) (dq : DFrac) (hdq : ✓ dq) :
    ⊢ |==> ∃ γ, ⌜γ ∉ G⌝ ∗ savedProp D r γ dq P :=
  savedProp_alloc_strong h dq hdq (PredInfinite.not_mem G)

theorem savedProp_alloc (h : Storable D r P) (dq : DFrac) (hdq : ✓ dq) :
    ⊢ |==> ∃ γ, savedProp D r γ dq P := by
  obtain ⟨x, hx⟩ := h
  exact (saved_alloc x dq hdq).trans <| bupd_mono <| exists_mono fun _ => savedProp_intro hx

theorem savedProp_alloc_native [NativeLabel U] [ReadsNative D] [HasRank P r] (dq : DFrac)
    (hdq : ✓ dq) : ⊢ |==> ∃ γ, savedProp D r γ dq P :=
  savedProp_alloc (storable_of_fits HasRank.fits) dq hdq

theorem savedProp_valid : savedProp D r γ dq P ⊢ ⌜✓ dq⌝ :=
  exists_elim fun _ => pure_elim_left fun _ => saved_valid

theorem savedProp_valid_2 :
    savedProp D r γ dq₁ P ∗ savedProp D r γ dq₂ Q ⊢ ⌜✓ (dq₁ • dq₂) ∧ P = Q⌝ := by
  unfold savedProp
  iintro ⟨⟨%x, %hx, H⟩, ⟨%y, %hy, H'⟩⟩
  icombine H H' gives %⟨hq, e⟩
  ipureintro
  subst e
  exact ⟨hq, hx.symm.trans hy⟩

theorem savedProp_agree : savedProp D r γ dq₁ P ∗ savedProp D r γ dq₂ Q ⊢ ⌜P = Q⌝ :=
  savedProp_valid_2.trans <| pure_mono And.right

theorem savedProp_persist : savedProp D r γ dq P ⊢ |==> savedProp D r γ .discard P :=
  exists_elim fun _ => pure_elim_left fun hx => saved_persist.trans (bupd_mono (savedProp_intro hx))

theorem savedProp_unpersist : savedProp D r γ .discard P ⊢ |==> ∃ q, savedProp D r γ (.own q) P :=
  exists_elim fun _ => pure_elim_left fun hx =>
    saved_unpersist.trans (bupd_mono (exists_mono fun _ => savedProp_intro hx))

theorem savedProp_update (h : Storable D r Q) :
    savedProp D r γ (.own 1) P ⊢ |==> savedProp D r γ (.own 1) Q := by
  obtain ⟨y, hy⟩ := h
  exact exists_elim fun _ => pure_elim_left fun _ =>
    (saved_update y).trans (bupd_mono (savedProp_intro hy))

theorem savedProp_update_2 (h : Storable D r Q) (hq : q₁ + q₂ = 1) :
    savedProp D r γ (.own q₁) P₁ ∗ savedProp D r γ (.own q₂) P₂ ⊢
      |==> (savedProp D r γ (.own q₁) Q ∗ savedProp D r γ (.own q₂) Q) := by
  obtain ⟨y, hy⟩ := h
  unfold savedProp
  iintro ⟨⟨%x₁, -, H₁⟩, ⟨%x₂, -, H₂⟩⟩
  imod saved_update_2 y hq $$ [H₁ H₂] with ⟨H₁, H₂⟩
  · isplitl [H₁]
    · iexact H₁
    · iexact H₂
  imodintro
  isplitl [H₁]
  · iexists y
    isplit
    · ipureintro
      exact hy
    · iexact H₁
  · iexists y
    isplit
    · ipureintro
      exact hy
    · iexact H₂

theorem savedProp_update_halves (h : Storable D r Q) :
    savedProp D r γ (.own (1 : Qp).half) P₁ ∗ savedProp D r γ (.own (1 : Qp).half) P₂ ⊢
      |==> (savedProp D r γ (.own (1 : Qp).half) Q ∗ savedProp D r γ (.own (1 : Qp).half) Q) :=
  savedProp_update_2 h (Qp.half_add_half 1)

theorem fits_savedProp (h : r < r') : Fits r' (savedProp D r γ dq P) :=
  Fits.exists fun x => Fits.and (fits_pure _ _) (fits_saved h γ dq x)

instance HasRank.savedProp {t : I} [e : RankEq (Rank.succ r) t] :
    HasRank (savedProp D r γ dq P) t :=
  ⟨e.eq ▸ fits_savedProp (Rank.lt_succ r)⟩

/-- The hypotheses are no restriction: a proposition that cannot be stored at `r` is saved by no
ghost name of rank `r`, and an invalid fraction holds nowhere. -/
theorem not_fits_savedProp (h : Storable D r P) (hdq : ✓ dq) :
    ¬Fits r (savedProp D r γ dq P) := by
  obtain ⟨x, hx⟩ := h
  have hw : (saved r γ dq x : IProp I B GF).holds _ :=
    ownOf_holds_inj (GenMap.singleton_valid_iff.2 (DFracAgree.mk_valid.mpr hdq))
  refine not_fits_of_point
    (exists_holds.2 ⟨x, and_holds.2 ⟨pure_holds.2 ⟨hx, Pred.holds_valid _ hw⟩, hw⟩⟩) fun hu => ?_
  obtain ⟨y, hy⟩ := exists_holds.1 hu
  exact GenMap.not_singleton_ord_unit γ _ (ord_unit_of_ownOf_holds (and_holds.1 hy).2)

end Labels

/-! ## Saved predicates -/

/-- The labels of `U` indexed by `A`: over the carrier `X`, the functions from `A` to `U X`. -/
abbrev FunLabels (A : Type w) (U : Type w → Type w) (X : Type w) : Type w := A → U X

section Pred
variable {I : Type u} [Rank I] {B : Type v} [UCMRA B] {GF : Type (max u v) → Type (max u v)}
  [∀ X, UCMRA (GF X)] {U : Type (max u v) → Type (max u v)} {A : Type (max u v)}
  [GhostIn (GNamed (Over (FunLabels A U) SavedF)) GF]
  {D : (r : I) → LabelAt B GF U r → IProp I B GF} {r r' : I} {γ : GName} {dq dq₁ dq₂ : DFrac}
  {q₁ q₂ : Qp} {Φ Ψ Φ₁ Φ₂ : A → IProp I B GF} {J : GName → Prop}
  {x : LabelAt B GF (FunLabels A U) r}

/-- The fraction `dq` of the ghost name `γ` of rank `r`, which holds a label of `FunLabels A U`
that `D` reads pointwise as `Φ` (Iris-Lean's `saved_pred_own`). -/
def savedPred (D : (r : I) → LabelAt B GF U r → IProp I B GF) (r : I) (γ : GName) (dq : DFrac)
    (Φ : A → IProp I B GF) : IProp I B GF :=
  iprop(∃ x : LabelAt B GF (FunLabels A U) r, ⌜∀ a, D r (x a) = Φ a⌝ ∧ saved r γ dq x)

private theorem savedPred_intro (hx : ∀ a, D r (x a) = Φ a) :
    saved r γ dq x ⊢ savedPred D r γ dq Φ :=
  exists_intro_trans x (and_intro (pure_intro hx) .rfl)

omit [GhostIn (GNamed (Over (FunLabels A U) SavedF)) GF] in
private theorem exists_funLabel (h : ∀ a, Storable D r (Φ a)) :
    ∃ x : LabelAt B GF (FunLabels A U) r, ∀ a, D r (x a) = Φ a :=
  ⟨fun a => (h a).choose, fun a => (h a).choose_spec⟩

instance savedPred_persistent : Persistent (savedPred D r γ .discard Φ) := by
  unfold savedPred; infer_instance

theorem savedPred_op :
    savedPred D r γ (dq₁ • dq₂) Φ ⊣⊢ savedPred D r γ dq₁ Φ ∗ savedPred D r γ dq₂ Φ := by
  constructor
  · exact exists_elim fun _ => pure_elim_left fun hx =>
      saved_op.1.trans (sep_mono (savedPred_intro hx) (savedPred_intro hx))
  · unfold savedPred
    iintro ⟨⟨%x, %hx, H₁⟩, ⟨%y, %hy, H₂⟩⟩
    icombine H₁ H₂ gives %⟨_, e⟩
    subst e
    iexists x
    isplit
    · ipureintro
      exact hx
    · iapply saved_op.2
      isplitl [H₁]
      · iexact H₁
      · iexact H₂

instance savedPred_fractional (D : (r : I) → LabelAt B GF U r → IProp I B GF) (r : I)
    (γ : GName) (Φ : A → IProp I B GF) :
    Fractional (fun q : Qp => savedPred D r γ (.own q) Φ) where
  fractional p q := savedPred_op (dq₁ := .own p) (dq₂ := .own q)

instance asFractional_savedPred {ioΦ ioq : InOut} (D : (r : I) → LabelAt B GF U r → IProp I B GF)
    (r : I) (γ : GName) (Φ : A → IProp I B GF) (q : Qp) :
    AsFractional (savedPred D r γ (.own q) Φ) ioΦ (fun q => savedPred D r γ (.own q) Φ) ioq q where
  as_fractional := .rfl
  as_fractional_fractional := savedPred_fractional D r γ Φ

theorem savedPred_alloc_strong (h : ∀ a, Storable D r (Φ a)) (dq : DFrac) (hdq : ✓ dq)
    (hJ : PredInfinite J) : ⊢ |==> ∃ γ, ⌜J γ⌝ ∗ savedPred D r γ dq Φ := by
  obtain ⟨x, hx⟩ := exists_funLabel h
  exact (saved_alloc_strong x dq hdq hJ).trans <| bupd_mono <| exists_mono fun _ =>
    sep_mono_right (savedPred_intro hx)

theorem savedPred_alloc_cofinite (G : List GName) (h : ∀ a, Storable D r (Φ a)) (dq : DFrac)
    (hdq : ✓ dq) : ⊢ |==> ∃ γ, ⌜γ ∉ G⌝ ∗ savedPred D r γ dq Φ :=
  savedPred_alloc_strong h dq hdq (PredInfinite.not_mem G)

theorem savedPred_alloc (h : ∀ a, Storable D r (Φ a)) (dq : DFrac) (hdq : ✓ dq) :
    ⊢ |==> ∃ γ, savedPred D r γ dq Φ := by
  obtain ⟨x, hx⟩ := exists_funLabel h
  exact (saved_alloc x dq hdq).trans <| bupd_mono <| exists_mono fun _ => savedPred_intro hx

theorem savedPred_valid : savedPred D r γ dq Φ ⊢ ⌜✓ dq⌝ :=
  exists_elim fun _ => pure_elim_left fun _ => saved_valid

theorem savedPred_valid_2 :
    savedPred D r γ dq₁ Φ ∗ savedPred D r γ dq₂ Ψ ⊢ ⌜✓ (dq₁ • dq₂) ∧ Φ = Ψ⌝ := by
  unfold savedPred
  iintro ⟨⟨%x, %hx, H⟩, ⟨%y, %hy, H'⟩⟩
  icombine H H' gives %⟨hq, e⟩
  ipureintro
  subst e
  exact ⟨hq, funext fun a => (hx a).symm.trans (hy a)⟩

theorem savedPred_agree : savedPred D r γ dq₁ Φ ∗ savedPred D r γ dq₂ Ψ ⊢ ⌜Φ = Ψ⌝ :=
  savedPred_valid_2.trans <| pure_mono And.right

theorem savedPred_persist : savedPred D r γ dq Φ ⊢ |==> savedPred D r γ .discard Φ :=
  exists_elim fun _ => pure_elim_left fun hx => saved_persist.trans (bupd_mono (savedPred_intro hx))

theorem savedPred_unpersist : savedPred D r γ .discard Φ ⊢ |==> ∃ q, savedPred D r γ (.own q) Φ :=
  exists_elim fun _ => pure_elim_left fun hx =>
    saved_unpersist.trans (bupd_mono (exists_mono fun _ => savedPred_intro hx))

theorem savedPred_update (h : ∀ a, Storable D r (Ψ a)) :
    savedPred D r γ (.own 1) Φ ⊢ |==> savedPred D r γ (.own 1) Ψ := by
  obtain ⟨y, hy⟩ := exists_funLabel h
  exact exists_elim fun _ => pure_elim_left fun _ =>
    (saved_update y).trans (bupd_mono (savedPred_intro hy))

theorem savedPred_update_2 (h : ∀ a, Storable D r (Ψ a)) (hq : q₁ + q₂ = 1) :
    savedPred D r γ (.own q₁) Φ₁ ∗ savedPred D r γ (.own q₂) Φ₂ ⊢
      |==> (savedPred D r γ (.own q₁) Ψ ∗ savedPred D r γ (.own q₂) Ψ) := by
  obtain ⟨y, hy⟩ := exists_funLabel h
  unfold savedPred
  iintro ⟨⟨%x₁, -, H₁⟩, ⟨%x₂, -, H₂⟩⟩
  imod saved_update_2 y hq $$ [H₁ H₂] with ⟨H₁, H₂⟩
  · isplitl [H₁]
    · iexact H₁
    · iexact H₂
  imodintro
  isplitl [H₁]
  · iexists y
    isplit
    · ipureintro
      exact hy
    · iexact H₁
  · iexists y
    isplit
    · ipureintro
      exact hy
    · iexact H₂

theorem savedPred_update_halves (h : ∀ a, Storable D r (Ψ a)) :
    savedPred D r γ (.own (1 : Qp).half) Φ₁ ∗ savedPred D r γ (.own (1 : Qp).half) Φ₂ ⊢
      |==> (savedPred D r γ (.own (1 : Qp).half) Ψ ∗ savedPred D r γ (.own (1 : Qp).half) Ψ) :=
  savedPred_update_2 h (Qp.half_add_half 1)

theorem fits_savedPred (h : r < r') : Fits r' (savedPred D r γ dq Φ) :=
  Fits.exists fun _ => Fits.and (fits_pure _ _) (fits_saved h γ dq _)

instance HasRank.savedPred {t : I} [e : RankEq (Rank.succ r) t] :
    HasRank (savedPred D r γ dq Φ) t :=
  ⟨e.eq ▸ fits_savedPred (Rank.lt_succ r)⟩

end Pred

end NoStepIndex

end

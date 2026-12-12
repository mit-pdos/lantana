module

public import NoStepIndex.Model.Tower.IProp

/-! # The storage test

`Fits r P` says that the proposition `P` only observes the world below the rank `r`: it is
constant on the fibres of the projection `proj r`. It is the exact condition for storing `P` in
ghost state of rank `r` (note 1, §2): the representative `repr r P`, a raw predicate on the world
below `r`, is computed from `P` alone, and lifting it back (`lift`) gives `P` again
(`lift_repr`). The storage test `Fits.iff_exists_lift` says that the propositions fitting at `r`
are exactly the lifts of raw predicates of rank `r`.

`Fits r` is closed under every connective of the logic (`Fits.sep`, `Fits.wand`, `Fits.bupd`,
...), stated on the BI notation. The cases `∗`, `-∗`, `→` and `|==>` are the lifting laws of
note 1, §2: a lower split absorbs the upper tail in one of its pieces (`glue`), and a lower frame
or extension is tested in the whole world with a unit tail (`sect`). Ownership of a resource that
lives below `r` fits at `r` (`fits_ownM`); ownership of ghost state of rank `r` does not
(`not_fits_ownM_point`). A proposition that holds nowhere fits everywhere
(`fits_of_forall_not_holds`), so a pure guard need only fit under its hypothesis (`fits_pure_sep`,
`fits_pure_and`).

The model is accessed only through the characterization lemmas of `NoStepIndex/Model/Logic/Pred.lean`
and the algebraic laws of `proj`, `sect` and `glue` (`NoStepIndex/Model/Tower/World.lean`). -/

@[expose] public noncomputable section

noncomputable section

namespace NoStepIndex
open Iris Iris.BI ORA

universe u v

section
variable {I : Type u} [Rank I] {B : Type v} [UCMRA B] {GF : Type (max u v) → Type (max u v)}
  [∀ X, UCMRA (GF X)]

/-! ## The test, the representative and the lift -/

/-- `P` only observes the world below `r`: it is constant on the fibres of `proj r`. -/
def Fits (r : I) (P : IProp I B GF) : Prop :=
  ∀ w w', ✓ w → ✓ w' → proj r w = proj r w' → P.holds w → P.holds w'

/-- The representative of `P` at rank `r`: a raw predicate on the world below `r`. -/
def repr (r : I) (P : IProp I B GF) : Carrier B GF r := ofPred fun h => P.holds (sect r h)

/-- The proposition of a raw predicate on the world below `r`: its upward closure, pulled back
along `proj r`. It is defined for every raw predicate, upward closed or not. -/
def lift (r : I) (p : Carrier B GF r) : IProp I B GF where
  holds w := ✓ w ∧ ∃ h, h ≼ₒ proj r w ∧ toPred p h
  holds_valid h := h.1
  mono := fun ⟨_, h, hh, hp⟩ hww' hw' => ⟨hw', h, ord_trans hh (proj_mono_ord hww'), hp⟩

variable {r r' : I} {P Q : IProp I B GF} {w w' : World I B GF}

/-- The lift in the model. -/
theorem lift_holds {p : Carrier B GF r} :
    (lift r p).holds w ↔ ✓ w ∧ ∃ h, h ≼ₒ proj r w ∧ toPred p h := .rfl

/-- The representative, read back as a predicate. -/
@[simp] theorem toPred_repr (r : I) (P : IProp I B GF) (h : Hlt B GF r) :
    toPred (repr r P) h ↔ P.holds (sect r h) := by
  rw [repr, toPred_ofPred]

/-- A fitting proposition takes the same value on worlds with the same projection. -/
theorem Fits.holds_iff (hP : Fits r P) (hw : ✓ w) (hw' : ✓ w') (e : proj r w = proj r w') :
    P.holds w ↔ P.holds w' :=
  ⟨hP w w' hw hw' e, hP w' w hw' hw e.symm⟩

/-- The second form of the test (note 1, §2): `P` is its restriction to the world below `r`,
pulled back. -/
theorem Fits.iff_holds_sect_proj :
    Fits r P ↔ ∀ w, ✓ w → (P.holds w ↔ P.holds (sect r (proj r w))) := by
  refine ⟨fun hP w hw => hP.holds_iff hw (sect_valid (proj_valid hw)) (proj_sect_proj r w).symm,
    fun h w w' hw hw' e hPw => ?_⟩
  rw [h w' hw', ← e]
  exact (h w hw).mp hPw

/-- A lift fits at its rank. -/
theorem fits_lift (r : I) (p : Carrier B GF r) : Fits r (lift r p) :=
  fun _ _ _ hw' e ⟨_, h, hh, hp⟩ => ⟨hw', h, e ▸ hh, hp⟩

/-- Storing and reading back: the lift of the representative of a fitting proposition is the
proposition itself. -/
theorem lift_repr (hP : Fits r P) : lift r (repr r P) = P := by
  ext w
  rw [lift_holds]
  constructor
  · rintro ⟨hw, h, hh, hp⟩
    rw [toPred_repr] at hp
    have hs : ✓ sect r (proj r w) := sect_valid (proj_valid hw)
    have hP' : P.holds (sect r (proj r w)) := P.mono hp (sect_mono_ord hh) hs
    exact hP _ _ hs hw (proj_sect_proj r w) hP'
  · intro hPw
    have hw := P.holds_valid hPw
    refine ⟨hw, proj r w, ord_refl _, ?_⟩
    rw [toPred_repr]
    exact hP _ _ hw (sect_valid (proj_valid hw)) (proj_sect_proj r w).symm hPw

/-- Two fitting propositions with the same representative are equal. -/
theorem repr_inj (hP : Fits r P) (hQ : Fits r Q) (e : repr r P = repr r Q) : P = Q := by
  rw [← lift_repr hP, ← lift_repr hQ, e]

/-- The exact storage test: the propositions that fit at `r` are the lifts of the raw predicates
of rank `r`. -/
theorem Fits.iff_exists_lift : Fits r P ↔ ∃ p, P = lift r p :=
  ⟨fun hP => ⟨repr r P, (lift_repr hP).symm⟩, fun ⟨p, e⟩ => e ▸ fits_lift r p⟩

/-- Bounds only go up. -/
theorem Fits.mono (hr : r ≤ r') (hP : Fits r P) : Fits r' P :=
  fun w w' hw hw' e => hP w w' hw hw' (proj_eq_of_le hr e)

/-- A lift from `r` is also a lift from any `r' ≥ r`: that of its representative at `r'`. -/
theorem lift_repr_lift (hr : r ≤ r') (p : Carrier B GF r) :
    lift r' (repr r' (lift r p)) = lift r p :=
  lift_repr ((fits_lift r p).mono hr)

/-- A lift from `r` is also a lift from any `r' ≥ r`. -/
theorem exists_lift_eq_lift (hr : r ≤ r') (p : Carrier B GF r) :
    ∃ p' : Carrier B GF r', lift r' p' = lift r p :=
  ⟨_, lift_repr_lift hr p⟩

/-! ## Closure under the connectives -/

/-- A proposition that holds exactly at the valid worlds fits everywhere. -/
theorem fits_of_holds_iff_valid (h : ∀ w, P.holds w ↔ ✓ w) (r : I) : Fits r P :=
  fun _ w' _ hw' _ _ => (h w').mpr hw'

/-- A pure proposition fits everywhere. -/
theorem fits_pure (r : I) (φ : Prop) : Fits r (iprop(⌜φ⌝) : IProp I B GF) :=
  fun _ _ _ hw' _ h => Pred.pure_holds.mpr ⟨(Pred.pure_holds.mp h).1, hw'⟩

/-- `True` fits everywhere. -/
theorem fits_true (r : I) : Fits r (iprop(True) : IProp I B GF) := fits_pure r True

/-- `False` fits everywhere. -/
theorem fits_false (r : I) : Fits r (iprop(False) : IProp I B GF) := fits_pure r False

/-- `emp` fits everywhere: in this affine world it holds at every valid world. -/
theorem fits_emp (r : I) : Fits r (iprop(emp) : IProp I B GF) :=
  fun _ w' _ hw' _ _ => Pred.emp_holds.mpr ⟨hw', World.unit_ord w'⟩

/-- Conjunction. -/
theorem Fits.and (hP : Fits r P) (hQ : Fits r Q) : Fits r iprop(P ∧ Q) :=
  fun w w' hw hw' e h => Pred.and_holds.mpr
    ⟨hP w w' hw hw' e (Pred.and_holds.mp h).1, hQ w w' hw hw' e (Pred.and_holds.mp h).2⟩

/-- Disjunction. -/
theorem Fits.or (hP : Fits r P) (hQ : Fits r Q) : Fits r iprop(P ∨ Q) :=
  fun w w' hw hw' e h => Pred.or_holds.mpr <|
    (Pred.or_holds.mp h).imp (hP w w' hw hw' e) (hQ w w' hw hw' e)

/-- Implication: an extension of the second world is tested by gluing its lower part onto the
first world. -/
theorem Fits.imp (hP : Fits r P) (hQ : Fits r Q) : Fits r iprop(P → Q) := by
  intro w w' hw hw' e h
  obtain ⟨-, h⟩ := Pred.imp_holds.mp h
  refine Pred.imp_holds.mpr ⟨hw', fun y hy hPy => ?_⟩
  have hyv : ✓ y := P.holds_valid hPy
  have hy'v : ✓ glue r (proj r y) w := glue_valid (proj_valid hyv) hw
  have he : proj r (glue r (proj r y) w) = proj r y := proj_glue r _ w
  have hwy : w ≼ₒ glue r (proj r y) w := by
    have := glue_mono_ord (r := r) (e ▸ proj_mono_ord hy) (ord_refl w)
    rwa [glue_proj] at this
  exact hQ _ y hy'v hyv he (h _ hwy (hP y _ hyv hy'v he.symm hPy))

/-- Bi-implication. -/
theorem Fits.iff (hP : Fits r P) (hQ : Fits r Q) : Fits r iprop(P ↔ Q) :=
  (hP.imp hQ).and (hQ.imp hP)

/-- Universal quantification over any binder type. -/
theorem Fits.forall {α : Sort _} {Ψ : α → IProp I B GF} (h : ∀ a, Fits r (Ψ a)) :
    Fits r iprop(∀ a, Ψ a) := fun w w' hw hw' e hΨ =>
  Pred.forall_holds.mpr ⟨hw', fun a => h a w w' hw hw' e ((Pred.forall_holds.mp hΨ).2 a)⟩

/-- Existential quantification over any binder type. -/
theorem Fits.exists {α : Sort _} {Ψ : α → IProp I B GF} (h : ∀ a, Fits r (Ψ a)) :
    Fits r iprop(∃ a, Ψ a) := fun w w' hw hw' e hΨ =>
  let ⟨a, ha⟩ := Pred.exists_holds.mp hΨ
  Pred.exists_holds.mpr ⟨a, h a w w' hw hw' e ha⟩

/-- Universal quantification over a set of propositions that all fit. -/
theorem Fits.sForall {Φ : IProp I B GF → Prop} (h : ∀ p, Φ p → Fits r p) :
    Fits r (BIBase.sForall Φ) := fun w w' hw hw' e hΦ =>
  Pred.sForall_holds.mpr
    ⟨hw', fun p hp => h p hp w w' hw hw' e ((Pred.sForall_holds.mp hΦ).2 p hp)⟩

/-- Existential quantification over a set of propositions that all fit. -/
theorem Fits.sExists {Φ : IProp I B GF → Prop} (h : ∀ p, Φ p → Fits r p) :
    Fits r (BIBase.sExists Φ) := fun w w' hw hw' e hΦ =>
  let ⟨p, hp, hpw⟩ := Pred.sExists_holds.mp hΦ
  Pred.sExists_holds.mpr ⟨p, hp, h p hp w w' hw hw' e hpw⟩

/-- Separating conjunction: the lower split of the second world absorbs its upper tail in the
first piece. -/
theorem Fits.sep (hP : Fits r P) (hQ : Fits r Q) : Fits r iprop(P ∗ Q) := by
  intro w w' hw hw' e h
  obtain ⟨-, x₁, x₂, hle, hP₁, hQ₂⟩ := Pred.sep_holds.mp h
  have hx₁ : ✓ x₁ := P.holds_valid hP₁
  have hx₂ : ✓ x₂ := Q.holds_valid hQ₂
  have hy₁ : ✓ glue r (proj r x₁) w' := glue_valid (proj_valid hx₁) hw'
  have hy₂ : ✓ sect r (proj r x₂) := sect_valid (proj_valid hx₂)
  refine Pred.sep_holds.mpr ⟨hw', glue r (proj r x₁) w', sect r (proj r x₂), ?_,
    hP _ _ hx₁ hy₁ (proj_glue r _ w').symm hP₁, hQ _ _ hx₂ hy₂ (proj_sect_proj r x₂).symm hQ₂⟩
  rw [sect_eq_glue, ← glue_op, unit_right_id, ← proj_op]
  have := glue_mono_ord (r := r) (e ▸ proj_mono_ord hle) (ord_refl w')
  rwa [glue_proj] at this

/-- Separating implication: a frame of the second world is tested on the first one with a unit
tail. -/
theorem Fits.wand (hP : Fits r P) (hQ : Fits r Q) : Fits r iprop(P -∗ Q) := by
  intro w w' hw hw' e h
  obtain ⟨-, h⟩ := Pred.wand_holds.mp h
  refine Pred.wand_holds.mpr ⟨hw', fun y hy hPy => ?_⟩
  have hyv : ✓ y := P.holds_valid hPy
  have hy₀ : ✓ sect r (proj r y) := sect_valid (proj_valid hyv)
  have hlow : proj r w • proj r y = proj r (w' • y) := by rw [e, proj_op]
  have hv : ✓ (w • sect r (proj r y)) := by
    rw [op_sect, hlow]
    exact glue_valid (proj_valid hy) hw
  have hQ₀ := h _ hv (hP y _ hyv hy₀ (proj_sect_proj r y).symm hPy)
  refine hQ _ _ hv hy ?_ hQ₀
  rw [proj_op, proj_sect, hlow]

/-- Separating bi-implication. -/
theorem Fits.wandIff (hP : Fits r P) (hQ : Fits r Q) : Fits r iprop(P ∗-∗ Q) :=
  (hP.wand hQ).and (hQ.wand hP)

/-- The persistence modality: projection commutes with the core. -/
theorem Fits.persistently (hP : Fits r P) : Fits r iprop(<pers> P) := by
  intro w w' hw hw' e h
  refine Pred.persistently_holds.mpr ⟨hw', ?_⟩
  refine hP _ _ (valid_core hw) (valid_core hw') ?_ (Pred.persistently_holds.mp h).2
  rw [proj_core, proj_core, e]

/-- The affinity modality. -/
theorem Fits.affinely (hP : Fits r P) : Fits r iprop(<affine> P) := fun w w' hw hw' e h =>
  Pred.affinely_holds.mpr ⟨World.unit_ord w', hP w w' hw hw' e (Pred.affinely_holds.mp h).2⟩

/-- The intuitionistic modality. -/
theorem Fits.intuitionistically (hP : Fits r P) : Fits r iprop(□ P) :=
  hP.persistently.affinely

/-- The later modality is `True`, so it fits everywhere. -/
theorem fits_later (r : I) (P : IProp I B GF) : Fits r iprop(▷ P) :=
  fun _ _ _ hw' _ _ => Pred.later_holds.mpr hw'

/-- The basic update: a frame of the second world is tested on the first one with a unit tail,
and the upper tail of the second world is glued back onto the updated lower part. -/
theorem Fits.bupd (hP : Fits r P) : Fits r iprop(|==> P) := by
  intro w w' hw hw' e h
  obtain ⟨-, h⟩ := Pred.bupd_holds.mp h
  refine Pred.bupd_holds.mpr ⟨hw', fun f hf => ?_⟩
  have hv : ✓ (w • sect r (proj r f)) := by
    rw [op_sect, e, ← proj_op]
    exact glue_valid (proj_valid hf) hw
  obtain ⟨x, hxf, hPx⟩ := h _ hv
  have hx : ✓ x := P.holds_valid hPx
  have hx' : ✓ glue r (proj r x) w' := glue_valid (proj_valid hx) hw'
  refine ⟨glue r (proj r x) w', ?_, hP _ _ hx hx' (proj_glue r _ w').symm hPx⟩
  rw [← glue_proj r f, ← glue_op]
  refine glue_valid ?_ hf
  have := proj_valid (r := r) hxf
  rwa [proj_op, proj_sect] at this

/-- The big separating conjunction over a list, when each conjunct for a member of the list
fits. -/
theorem Fits.bigSepL_mem {A : Type _} {Φ : Nat → A → IProp I B GF} {l : List A}
    (h : ∀ k x, x ∈ l → Fits r (Φ k x)) : Fits r ([∗list] k ↦ x ∈ l, Φ k x) := by
  induction l generalizing Φ with
  | nil => exact fits_emp r
  | cons x xs ih =>
    exact (h 0 x List.mem_cons_self).sep
      (ih fun k y hy => h (k + 1) y (List.mem_cons_of_mem x hy))

/-- The big separating conjunction over a list. -/
theorem Fits.bigSepL {A : Type _} {Φ : Nat → A → IProp I B GF} {l : List A}
    (h : ∀ k x, Fits r (Φ k x)) : Fits r ([∗list] k ↦ x ∈ l, Φ k x) :=
  Fits.bigSepL_mem fun k x _ => h k x

/-- The big separating conjunction over a finite map. -/
theorem Fits.bigSepM {K V : Type _} {M : Type _ → Type _} [Std.LawfulFiniteMap M K]
    {Φ : K → V → IProp I B GF} {m : M V} (h : ∀ k x, Fits r (Φ k x)) :
    Fits r ([∗map] k ↦ x ∈ m, Φ k x) :=
  Fits.bigSepL fun _ kv => h kv.1 kv.2

/-- The big separating conjunction over a finite set. -/
theorem Fits.bigSepS {A S : Type _} [Std.FiniteSet S A] {Φ : A → IProp I B GF} {X : S}
    (h : ∀ x, Fits r (Φ x)) : Fits r ([∗set] x ∈ X, Φ x) :=
  Fits.bigSepL fun _ x => h x

/-! ## Propositions that hold nowhere, and pure guards -/

section Guards

variable {φ : Prop}

/-- A proposition that holds nowhere fits everywhere. -/
theorem fits_of_forall_not_holds (h : ∀ w, ¬P.holds w) (r : I) : Fits r P :=
  fun w _ _ _ _ hw => (h w hw).elim

/-- A separating conjunction whose left part holds nowhere holds nowhere. -/
theorem sep_not_holds_of_left (h : ∀ w, ¬P.holds w) (w : World I B GF) :
    ¬(iprop(P ∗ Q) : IProp I B GF).holds w := fun hw => by
  obtain ⟨-, x₁, -, -, hP, -⟩ := Pred.sep_holds.mp hw
  exact h x₁ hP

/-- A pure guard: `⌜φ⌝ ∗ P` fits if `P` fits under the hypothesis `φ`. -/
theorem fits_pure_sep (h : φ → Fits r P) : Fits r iprop(⌜φ⌝ ∗ P) := by
  by_cases hφ : φ
  · exact (fits_pure r φ).sep (h hφ)
  · exact fits_of_forall_not_holds
      (sep_not_holds_of_left fun _ hw => hφ (Pred.pure_holds.mp hw).1) r

/-- A pure guard: `⌜φ⌝ ∧ P` fits if `P` fits under the hypothesis `φ`. -/
theorem fits_pure_and (h : φ → Fits r P) : Fits r iprop(⌜φ⌝ ∧ P) := by
  by_cases hφ : φ
  · exact (fits_pure r φ).and (h hφ)
  · exact fits_of_forall_not_holds
      (fun _ hw => hφ (Pred.pure_holds.mp (Pred.and_holds.mp hw).1).1) r

/-- A pure guard: `⌜φ⌝ → P` fits if `P` fits under the hypothesis `φ`. -/
theorem fits_pure_imp (h : φ → Fits r P) : Fits r iprop(⌜φ⌝ → P) := by
  by_cases hφ : φ
  · exact (fits_pure r φ).imp (h hφ)
  · exact fits_of_holds_iff_valid (fun w =>
      ⟨fun hw => (Pred.imp_holds.mp hw).1,
       fun hw => Pred.imp_holds.mpr ⟨hw, fun _ _ hy => (hφ (Pred.pure_holds.mp hy).1).elim⟩⟩) r

end Guards

/-! ## Ownership -/

/-- A resource lives below `r` exactly when it is the unit at every rank not below `r`. -/
theorem livesBelow_iff {a : World I B GF} : LivesBelow r a ↔ ∀ s, ¬s < r → a.2 s = unit := by
  rw [LivesBelow, sect_eq_glue]
  constructor
  · intro h s hs
    rw [← h, glue_snd_of_not_lt _ _ hs, World.unit_snd]
  · intro h
    refine Prod.ext rfl (funext fun s => ?_)
    by_cases hs : s < r
    · rw [glue_snd_of_lt _ _ hs, proj_snd]
    · rw [glue_snd_of_not_lt _ _ hs, World.unit_snd, h s hs]

/-- The unit lives below every rank. -/
theorem livesBelow_unit (r : I) : LivesBelow r (unit : World I B GF) :=
  livesBelow_iff.mpr fun s _ => World.unit_snd s

/-- A composition of resources that live below `r` lives below `r`. -/
theorem livesBelow_op {a b : World I B GF} (ha : LivesBelow r a) (hb : LivesBelow r b) :
    LivesBelow r (a • b) :=
  livesBelow_iff.mpr fun s hs => by
    rw [World.op_snd, livesBelow_iff.mp ha s hs, livesBelow_iff.mp hb s hs, unit_left_id]

/-- Living below a rank is preserved by raising the rank. -/
theorem LivesBelow.mono {a : World I B GF} (hr : r ≤ r') (ha : LivesBelow r a) :
    LivesBelow r' a :=
  livesBelow_iff.mpr fun s hs =>
    livesBelow_iff.mp ha s fun hs' => hs (Rank.lt_of_lt_of_le hs' hr)

/-- The base lives below every rank. -/
theorem livesBelow_base (r : I) (b : B) : LivesBelow r (World.base b : World I B GF) :=
  livesBelow_iff.mpr fun _ _ => rfl

/-- Ghost state of rank `s` lives below every rank above `s`. -/
theorem livesBelow_point {s : I} (hs : s < r) (a : GF (Carrier B GF s)) :
    LivesBelow r (World.point s a) :=
  livesBelow_iff.mpr fun t ht => World.point_snd_of_ne (fun (e : t = s) => ht (e ▸ hs)) a

/-- Ghost state that is the unit at every rank not below `r` lives below `r`. -/
theorem livesBelow_ghost {f : (s : I) → GF (Carrier B GF s)}
    (hf : ∀ s, ¬s < r → f s = unit) : LivesBelow r (World.ghost f) :=
  livesBelow_iff.mpr hf

/-- Ownership of a resource that lives below `r` fits at `r`. -/
theorem fits_ownM {a : World I B GF} (ha : LivesBelow r a) : Fits r (Pred.ownM a) := by
  intro w w' _ hw' e h
  refine Pred.ownM_holds.mpr ⟨hw', ?_⟩
  rw [← ha, sect_eq_glue, ← glue_proj r w']
  exact glue_mono_ord (e ▸ proj_mono_ord (Pred.ownM_holds.mp h).2) (World.unit_ord w')

/-! ## Something that does not fit -/

/-- Ownership of ghost state of rank `r` that is not below the unit does not fit at `r`: the
point and the unit world have the same projection below `r`, and only the point owns it.
Higher-order ghost state is predicative. -/
theorem not_fits_ownM_point {a : GF (Carrier B GF r)} (ha : ✓ a) (hu : ¬a ≼ₒ unit) :
    ¬Fits r (Pred.ownM (World.point r a)) := by
  intro hF
  have hc : ✓ World.point r a := World.point_valid_iff.mpr ha
  have e : proj r (World.point r a) = proj r (unit : World I B GF) := by
    rw [World.proj_point_of_not_lt (Rank.lt_irrefl r), proj_unit]
  have h := hF _ _ hc unit_valid e (Pred.ownM_holds.mpr ⟨hc, ord_refl _⟩)
  have h' := (World.ord_iff.mp (Pred.ownM_holds.mp h).2).2 r
  rw [World.point_snd_self, World.unit_snd] at h'
  exact hu h'

/-- The positive expression `emp -∗ Have` of note 2, §1, with `Have` the ownership of ghost
state of rank `r`, does not fit at `r`: it observes the very coordinate that the projection
below `r` forgets. -/
theorem not_fits_emp_wand_ownM_point {a : GF (Carrier B GF r)} (ha : ✓ a) (hu : ¬a ≼ₒ unit) :
    ¬Fits r (iprop(emp -∗ Pred.ownM (World.point r a)) : IProp I B GF) := by
  have e : (iprop(emp -∗ Pred.ownM (World.point r a)) : IProp I B GF) =
      Pred.ownM (World.point r a) := BI.equiv_iff.mpr emp_wand
  rw [e]
  exact not_fits_ownM_point ha hu

end

end NoStepIndex

end

end

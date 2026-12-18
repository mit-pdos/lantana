module

public import NoStepIndex.Model.Tower.World
public import NoStepIndex.Model.Logic.Own

/-! # The storage test

The propositions of the tower, `IProp I B GF`, are the upward-closed predicates on the whole
world; they carry no rank. `Fits r P`: the proposition `P` observes only the world below the rank
`r`. It is the exact condition for storing `P` in ghost state of rank `r`
(`docs/two-foundations.md` §2): `P` fits at `r` exactly when it is the lift of a unique predicate
on the world below `r` (`fits_iff_exists_lift`, `lift_inj`). `Fits r` is closed under every
connective: in the cases `∗`, `-∗`, `→` and `|==>` a lower split absorbs the upper tail (`glue`),
and a lower frame is tested with a unit tail (`sect`). The model is used only through the
characterizations of `Model/Logic/Pred.lean` and the laws of `proj`, `sect` and `glue`.

## Main statements
`fits_iff_exists_lift`, `lift_repr`, `Fits.wand`, `Fits.bupd`, `fits_ownM`, `not_fits_of_point` -/

@[expose] public section

namespace NoStepIndex
open Iris Iris.BI ORA

universe u v

/-- The propositions of the tower: the upward-closed predicates on the whole world. -/
abbrev IProp (I : Type u) [Rank I] (B : Type v) [UCMRA B] (GF : Type (max u v) → Type (max u v))
    [∀ X, UCMRA (GF X)] : Type (max u v) :=
  Pred (World I B GF)

variable {I : Type u} [Rank I] {B : Type v} [UCMRA B] {GF : Type (max u v) → Type (max u v)}
  [∀ X, UCMRA (GF X)]

/-- The resource `a` lives below rank `r`: it is the unit at the ghost state of every rank not
below `r`. Ownership of such a resource only observes the world below `r`. -/
def LivesBelow (r : I) (a : World I B GF) : Prop := sect r (proj r a) = a

/-! ## The test, the representative and the lift -/

/-- `P` only observes the world below `r`: it is constant on the fibres of `proj r`. -/
def Fits (r : I) (P : IProp I B GF) : Prop :=
  ∀ w w', ✓ w → ✓ w' → proj r w = proj r w' → P.holds w → P.holds w'

/-- Restrict a proposition to the world below `r` by filling the higher components with units. -/
def repr (r : I) (P : IProp I B GF) : Carrier B GF r := ofPred {
  holds u := P.holds (sect r u)
  holds_valid h := sect_valid_iff.mp (P.holds_valid h)
  mono h huv hv := P.mono h (sect_mono_ord huv) (sect_valid hv) }

/-- Pull a carrier predicate back along the projection. The whole world must still be valid. -/
def lift (r : I) (p : Carrier B GF r) : IProp I B GF where
  holds w := ✓ w ∧ (toPred p).holds (proj r w)
  holds_valid h := h.1
  mono h hww' hw' := ⟨hw', (toPred p).mono h.2 (proj_mono_ord hww') (proj_valid hw')⟩

variable {r r' : I} {P Q : IProp I B GF} {w w' : World I B GF}

theorem lift_holds {p : Carrier B GF r} :
    (lift r p).holds w ↔ ✓ w ∧ (toPred p).holds (proj r w) := .rfl

@[simp] theorem toPred_repr (r : I) (P : IProp I B GF) (u : WorldBelow B GF r) :
    (toPred (repr r P)).holds u ↔ P.holds (sect r u) := by
  rw [repr, toPred_ofPred]

theorem Fits.holds_iff (hP : Fits r P) (hw : ✓ w) (hw' : ✓ w') (e : proj r w = proj r w') :
    P.holds w ↔ P.holds w' :=
  ⟨hP w w' hw hw' e, hP w' w hw' hw e.symm⟩

theorem fits_iff_holds_sect_proj :
    Fits r P ↔ ∀ w, ✓ w → (P.holds w ↔ P.holds (sect r (proj r w))) := by
  refine ⟨fun hP w hw => hP.holds_iff hw (sect_valid (proj_valid hw)) (proj_sect_proj r w).symm,
    fun h w w' hw hw' e hPw => ?_⟩
  rw [h w' hw', ← e]
  exact (h w hw).mp hPw

theorem fits_lift (r : I) (p : Carrier B GF r) : Fits r (lift r p) :=
  fun _ _ _ hw' e h => ⟨hw', e ▸ h.2⟩

/-- A fitting proposition is recovered exactly from its restriction. -/
theorem lift_repr (hP : Fits r P) : lift r (repr r P) = P := by
  ext w
  rw [lift_holds, toPred_repr]
  exact ⟨fun h => (fits_iff_holds_sect_proj.mp hP w h.1).mpr h.2,
    fun h => ⟨P.holds_valid h, (fits_iff_holds_sect_proj.mp hP w (P.holds_valid h)).mp h⟩⟩

/-- Every carrier predicate is the unique representative of its lift. -/
@[simp] theorem repr_lift (r : I) (p : Carrier B GF r) : repr r (lift r p) = p := by
  suffices h : toPred (repr r (lift r p)) = toPred p by
    simpa only [ofPred_toPred] using congrArg ofPred h
  ext u
  rw [toPred_repr, lift_holds, proj_sect, sect_valid_iff]
  exact ⟨And.right, fun h => ⟨(toPred p).holds_valid h, h⟩⟩

@[simp] theorem lift_inj {p q : Carrier B GF r} : lift r p = lift r q ↔ p = q :=
  ⟨fun e => by rw [← repr_lift r p, e, repr_lift], congrArg (lift r)⟩

/-- The exact storage test: what fits at `r` is the lift of a carrier predicate. -/
theorem fits_iff_exists_lift : Fits r P ↔ ∃ p, P = lift r p :=
  ⟨fun hP => ⟨repr r P, (lift_repr hP).symm⟩, fun ⟨p, e⟩ => e ▸ fits_lift r p⟩

theorem Fits.mono (hr : r ≤ r') (hP : Fits r P) : Fits r' P :=
  fun w w' hw hw' e => hP w w' hw hw' (proj_eq_of_le hr e)

/-! ## Closure under the connectives -/

theorem fits_pure (r : I) (φ : Prop) : Fits r (iprop(⌜φ⌝) : IProp I B GF) :=
  fun _ _ _ hw' _ h => Pred.pure_holds.mpr ⟨(Pred.pure_holds.mp h).1, hw'⟩

theorem fits_true (r : I) : Fits r (iprop(True) : IProp I B GF) := fits_pure r True

theorem fits_false (r : I) : Fits r (iprop(False) : IProp I B GF) := fits_pure r False

theorem fits_emp (r : I) : Fits r (iprop(emp) : IProp I B GF) :=
  fun _ w' _ hw' _ _ => Pred.emp_holds.mpr ⟨hw', World.unit_ord w'⟩

theorem Fits.and (hP : Fits r P) (hQ : Fits r Q) : Fits r iprop(P ∧ Q) :=
  fun w w' hw hw' e h => Pred.and_holds.mpr
    ⟨hP w w' hw hw' e (Pred.and_holds.mp h).1, hQ w w' hw hw' e (Pred.and_holds.mp h).2⟩

theorem Fits.or (hP : Fits r P) (hQ : Fits r Q) : Fits r iprop(P ∨ Q) :=
  fun w w' hw hw' e h => Pred.or_holds.mpr <|
    (Pred.or_holds.mp h).imp (hP w w' hw hw' e) (hQ w w' hw hw' e)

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

theorem Fits.iff (hP : Fits r P) (hQ : Fits r Q) : Fits r iprop(P ↔ Q) :=
  (hP.imp hQ).and (hQ.imp hP)

theorem Fits.forall {α : Sort _} {Ψ : α → IProp I B GF} (h : ∀ a, Fits r (Ψ a)) :
    Fits r iprop(∀ a, Ψ a) := fun w w' hw hw' e hΨ =>
  Pred.forall_holds.mpr ⟨hw', fun a => h a w w' hw hw' e ((Pred.forall_holds.mp hΨ).2 a)⟩

theorem Fits.exists {α : Sort _} {Ψ : α → IProp I B GF} (h : ∀ a, Fits r (Ψ a)) :
    Fits r iprop(∃ a, Ψ a) := fun w w' hw hw' e hΨ =>
  let ⟨a, ha⟩ := Pred.exists_holds.mp hΨ
  Pred.exists_holds.mpr ⟨a, h a w w' hw hw' e ha⟩

theorem Fits.sForall {Φ : IProp I B GF → Prop} (h : ∀ P, Φ P → Fits r P) :
    Fits r (BIBase.sForall Φ) := fun w w' hw hw' e hΦ =>
  Pred.sForall_holds.mpr
    ⟨hw', fun P hP => h P hP w w' hw hw' e ((Pred.sForall_holds.mp hΦ).2 P hP)⟩

theorem Fits.sExists {Φ : IProp I B GF → Prop} (h : ∀ P, Φ P → Fits r P) :
    Fits r (BIBase.sExists Φ) := fun w w' hw hw' e hΦ =>
  let ⟨P, hP, hPw⟩ := Pred.sExists_holds.mp hΦ
  Pred.sExists_holds.mpr ⟨P, hP, h P hP w w' hw hw' e hPw⟩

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

/-- A wand of propositions that fit at `r` fits at `r`: a frame of the second world is tested on
the first one with a unit tail. -/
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

theorem Fits.wandIff (hP : Fits r P) (hQ : Fits r Q) : Fits r iprop(P ∗-∗ Q) :=
  (hP.wand hQ).and (hQ.wand hP)

theorem Fits.persistently (hP : Fits r P) : Fits r iprop(<pers> P) := by
  intro w w' hw hw' e h
  refine Pred.persistently_holds.mpr ⟨hw', ?_⟩
  refine hP _ _ (valid_core hw) (valid_core hw') ?_ (Pred.persistently_holds.mp h).2
  rw [proj_core, proj_core, e]

theorem Fits.affinely (hP : Fits r P) : Fits r iprop(<affine> P) := fun w w' hw hw' e h =>
  Pred.affinely_holds.mpr ⟨World.unit_ord w', hP w w' hw hw' e (Pred.affinely_holds.mp h).2⟩

theorem Fits.intuitionistically (hP : Fits r P) : Fits r iprop(□ P) :=
  hP.persistently.affinely

theorem Fits.intuitionisticallyIf {p : Bool} (h : Fits r P) : Fits r iprop(□?p P) := by
  cases p
  · exact h
  · exact h.intuitionistically

theorem fits_later (r : I) (P : IProp I B GF) : Fits r iprop(▷ P) :=
  fun _ _ _ hw' _ _ => Pred.later_holds.mpr hw'

/-- A basic update of a proposition that fits at `r` fits at `r`: the upper tail of the second
world is glued back onto the updated lower part. -/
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

theorem Fits.bigSepL_mem {A : Type _} {Φ : Nat → A → IProp I B GF} {l : List A}
    (h : ∀ k x, x ∈ l → Fits r (Φ k x)) : Fits r ([∗list] k ↦ x ∈ l, Φ k x) := by
  induction l generalizing Φ with
  | nil => exact fits_emp r
  | cons x xs ih =>
    exact (h 0 x List.mem_cons_self).sep
      (ih fun k y hy => h (k + 1) y (List.mem_cons_of_mem x hy))

theorem Fits.bigSepL {A : Type _} {Φ : Nat → A → IProp I B GF} {l : List A}
    (h : ∀ k x, Fits r (Φ k x)) : Fits r ([∗list] k ↦ x ∈ l, Φ k x) :=
  Fits.bigSepL_mem fun k x _ => h k x

theorem Fits.bigSepM {K V : Type _} {M : Type _ → Type _} [Std.LawfulFiniteMap M K]
    {Φ : K → V → IProp I B GF} {m : M V} (h : ∀ k x, Fits r (Φ k x)) :
    Fits r ([∗map] k ↦ x ∈ m, Φ k x) :=
  Fits.bigSepL fun _ kv => h kv.1 kv.2

theorem Fits.bigSepS {A S : Type _} [Std.FiniteSet S A] {Φ : A → IProp I B GF} {X : S}
    (h : ∀ x, Fits r (Φ x)) : Fits r ([∗set] x ∈ X, Φ x) :=
  Fits.bigSepL fun _ x => h x

/-! ## Propositions that hold nowhere, and pure conjuncts -/

section PureConjuncts

variable {φ : Prop}

theorem fits_of_forall_not_holds (h : ∀ w, ¬P.holds w) (r : I) : Fits r P :=
  fun w _ _ _ _ hw => (h w hw).elim

theorem sep_not_holds_of_left (h : ∀ w, ¬P.holds w) (w : World I B GF) :
    ¬(iprop(P ∗ Q) : IProp I B GF).holds w := fun hw => by
  obtain ⟨-, x₁, -, -, hP, -⟩ := Pred.sep_holds.mp hw
  exact h x₁ hP

theorem fits_pure_sep (h : φ → Fits r P) : Fits r iprop(⌜φ⌝ ∗ P) := by
  by_cases hφ : φ
  · exact (fits_pure r φ).sep (h hφ)
  · exact fits_of_forall_not_holds
      (sep_not_holds_of_left fun _ hw => hφ (Pred.pure_holds.mp hw).1) r

theorem fits_pure_and (h : φ → Fits r P) : Fits r iprop(⌜φ⌝ ∧ P) := by
  by_cases hφ : φ
  · exact (fits_pure r φ).and (h hφ)
  · exact fits_of_forall_not_holds
      (fun _ hw => hφ (Pred.pure_holds.mp (Pred.and_holds.mp hw).1).1) r

end PureConjuncts

/-! ## Ownership -/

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

theorem livesBelow_base (r : I) (b : B) : LivesBelow r (World.base b : World I B GF) :=
  livesBelow_iff.mpr fun _ _ => rfl

theorem livesBelow_point {s : I} (hs : s < r) (a : GF (Carrier B GF s)) :
    LivesBelow r (World.point s a) :=
  livesBelow_iff.mpr fun t ht => World.point_snd_of_ne (fun (e : t = s) => ht (e ▸ hs)) a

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

/-- A proposition that holds at a point world of rank `r` and not at the unit world does not fit
at `r`: the two worlds have the same projection below `r`. -/
theorem not_fits_of_point {a : GF (Carrier B GF r)} (h : P.holds (World.point r a))
    (hu : ¬P.holds unit) : ¬Fits r P := fun hF =>
  hu (hF _ _ (P.holds_valid h) unit_valid
    (by rw [World.proj_point_of_not_lt Std.lt_irrefl, proj_unit]) h)

end NoStepIndex

end

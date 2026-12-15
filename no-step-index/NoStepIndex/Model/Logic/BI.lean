import NoStepIndex.Model.Logic.Pred

/-! # `Pred M` is a separation logic

The `BI` instance of `Pred M`, the index-free analogue of `instBIUPred`
(`Iris/Instances/UPred/Instance.lean`), together with `BIAffine` (for affine algebras,
`[IncOrd M]`, as for `UPred`), `BIPersistentlyForall`, `BIPersistentlyExist` and the basic
update `BIUpdate`. The logic is sound: a pure proposition that is valid, alone or under a basic
update, is true, and `False` is not valid (`pure_soundness`, `bupd_soundness`, `consistency`).

The OFE structure is discrete (`COFE.ofDiscrete`), so every non-expansiveness law is a
congruence. The later modality is `True` (see `Model/Logic/Pred.lean`), so its laws are
trivial. -/

namespace NoStepIndex
open Iris Iris.BI ORA

variable {M : Type _} [UORA M]

namespace Pred

noncomputable instance : COFE (Pred M) := COFE.ofDiscrete _

/-- Ownership of the unit holds at the core of every valid element. -/
theorem emp_holds_core {x : M} (hx : ✓ x) : (iprop(emp) : Pred M).holds (core x) :=
  ⟨valid_core hx, unit_ord_core x⟩

/-- `Pred M` is a `BI`. -/
noncomputable instance instBI : BI (Pred M) where
  entails_refl _ h := h
  entails_trans h1 h2 x h := h2 x (h1 x h)
  equiv_iff {P Q} := ⟨fun h => h ▸ ⟨fun _ h => h, fun _ h => h⟩,
    fun h => Pred.ext fun x => ⟨h.1 x, h.2 x⟩⟩
  and_ne := ⟨by rintro _ _ _ h1 _ _ h2; exact (h1 : _ = _) ▸ (h2 : _ = _) ▸ rfl⟩
  or_ne := ⟨by rintro _ _ _ h1 _ _ h2; exact (h1 : _ = _) ▸ (h2 : _ = _) ▸ rfl⟩
  imp_ne := ⟨by rintro _ _ _ h1 _ _ h2; exact (h1 : _ = _) ▸ (h2 : _ = _) ▸ rfl⟩
  sep_ne := ⟨by rintro _ _ _ h1 _ _ h2; exact (h1 : _ = _) ▸ (h2 : _ = _) ▸ rfl⟩
  wand_ne := ⟨by rintro _ _ _ h1 _ _ h2; exact (h1 : _ = _) ▸ (h2 : _ = _) ▸ rfl⟩
  persistently_ne := ⟨by rintro _ _ _ h; exact (h : _ = _) ▸ rfl⟩
  later_ne := ⟨by rintro _ _ _ h; exact (h : _ = _) ▸ rfl⟩
  sForall_ne {_ P Q} h := (liftRel_eq.1 (h : liftRel Eq P Q)) ▸ rfl
  sExists_ne {_ P Q} h := (liftRel_eq.1 (h : liftRel Eq P Q)) ▸ rfl

  pure_intro {_ P} hφ x h := ⟨hφ, P.holds_valid h⟩
  pure_elim' h x hφ := h hφ.1 x ⟨trivial, hφ.2⟩

  and_elim_l _ h := h.1
  and_elim_r _ h := h.2
  and_intro h1 h2 x h := ⟨h1 x h, h2 x h⟩

  or_intro_l _ h := .inl h
  or_intro_r _ h := .inr h
  or_elim h1 h2 x
    | .inl h => h1 x h
    | .inr h => h2 x h

  imp_intro {P _ _} h x hP := ⟨P.holds_valid hP, fun y hxy hQ =>
    h y ⟨P.mono hP hxy (Pred.holds_valid _ hQ), hQ⟩⟩
  imp_elim h x := fun ⟨hP, hQ⟩ => (h x hP).2 x (ord_refl x) hQ

  sForall_intro {P _} h x hP := ⟨P.holds_valid hP, fun p hp => h p hp x hP⟩
  sForall_elim hp _ h := h.2 _ hp

  sExists_intro hp _ h := ⟨_, hp, h⟩
  sExists_elim h x := fun ⟨p, hp, hx⟩ => h p hp x hx

  sep_mono h1 h2 _ := fun ⟨hx, x1, x2, hle, hP, hQ⟩ => ⟨hx, x1, x2, hle, h1 x1 hP, h2 x2 hQ⟩
  emp_sep {P} := by
    constructor
    · intro x ⟨hx, x1, x2, hle, ⟨_, hu⟩, hP⟩
      refine P.mono hP (ord_trans ?_ hle) hx
      exact ord_trans (ord_of_eq unit_left_id.symm) (op_mono_left_ord x2 hu)
    · intro x hP
      have hx := P.holds_valid hP
      exact ⟨hx, unit, x, ord_of_eq unit_left_id, ⟨unit_valid, ord_refl _⟩, hP⟩
  sep_symm _ := fun ⟨hx, x1, x2, hle, hP, hQ⟩ => ⟨hx, x2, x1, comm' (x := x1) ▸ hle, hQ, hP⟩
  sep_assoc_l x := fun ⟨hx, x1, x2, hle, ⟨hx1, y1, y2, hle', hP, hQ⟩, hR⟩ => by
    have hle'' : y2 • x2 ≼ₒ y2 • x2 := ord_refl _
    refine ⟨hx, y1, y2 • x2, ?_, hP, ?_, y2, x2, hle'', hQ, hR⟩
    · rw [assoc']
      exact ord_trans (op_mono_left_ord x2 hle') hle
    · refine valid_op_right y1 _ ?_
      rw [assoc']
      exact valid_of_ord (ord_trans (op_mono_left_ord x2 hle') hle) hx

  wand_intro {P _ _} h x hP := ⟨P.holds_valid hP, fun y hxy hQ =>
    h (x • y) ⟨hxy, x, y, ord_refl _, hP, hQ⟩⟩
  wand_elim h x := fun ⟨hx, x1, x2, hle, hP, hQ⟩ => by
    have hv : ✓ (x1 • x2) := valid_of_ord hle hx
    exact Pred.mono _ ((h x1 hP).2 x2 hv hQ) hle hx

  persistently_mono h _ := fun ⟨hx, hP⟩ => ⟨hx, h _ hP⟩
  persistently_idem_2 {P} x := fun ⟨hx, hP⟩ => ⟨hx, valid_core hx, (core_idem x).symm ▸ hP⟩
  persistently_emp_2 x := fun ⟨hx, _⟩ => ⟨hx, emp_holds_core hx⟩
  persistently_and_2 _ h := ⟨h.1.1, h.1.2, h.2.2⟩
  persistently_absorb_l {P _} x := fun ⟨hx, x1, x2, hle, ⟨_, hP⟩, _⟩ =>
    ⟨hx, P.mono hP (ord_trans (core_op_mono_ord x1 x2) (core_mono_ord hle)) (valid_core hx)⟩
  persistently_and_l x := fun ⟨⟨hx, hP⟩, hQ⟩ =>
    ⟨hx, core x, x, ord_of_eq (core_op x), hP, hQ⟩

  later_mono _ _ h := h
  later_intro {P} _ h := ⟨trivial, P.holds_valid h⟩
  later_sForall_2 x h := ⟨trivial, h.1⟩
  later_false_impl_sExists {Φ} x h := by
    obtain ⟨hx, h⟩ := h
    obtain ⟨p, hp, hpx⟩ := h x (ord_refl x) ⟨trivial, hx⟩
    refine ⟨_, ⟨p, rfl⟩, ⟨hp, hx⟩, hx, fun y hxy hy => p.mono hpx hxy hy.2⟩
  later_sExists_false _ h := .inl h
  later_false_impl_sep {P Q} x h := by
    obtain ⟨hx, h⟩ := h
    obtain ⟨_, x1, x2, hle, hP, hQ⟩ := h x (ord_refl x) ⟨trivial, hx⟩
    exact ⟨hx, x1, x2, hle,
      ⟨P.holds_valid hP, fun y hxy hy => P.mono hP hxy hy.2⟩,
      ⟨Q.holds_valid hQ, fun y hxy hy => Q.mono hQ hxy hy.2⟩⟩
  later_sep_1 x h := ⟨h.2, unit, x, ord_of_eq unit_left_id, ⟨trivial, unit_valid⟩, h⟩
  later_sep_2 x := fun ⟨hx, _⟩ => ⟨trivial, hx⟩
  later_or_1 _ h := .inl h
  later_persistently := ⟨fun x h => ⟨h.2, trivial, valid_core h.2⟩, fun _ h => ⟨trivial, h.1⟩⟩
  later_false_em _ h := .inl h

/-- In an affine algebra every predicate is affine. -/
instance [IncOrd M] (P : Pred M) : Affine P where
  affine _ h := ⟨P.holds_valid h, IncOrd.inc_ord inc_unit⟩

/-- In an affine algebra the logic is affine. -/
instance [IncOrd M] : BIAffine (Pred M) := ⟨inferInstance⟩

instance : BIPersistentlyForall (Pred M) where
  persistently_sForall_2 _ x h :=
    ⟨h.1, valid_core h.1, fun p hp => ((h.2 _ ⟨p, rfl⟩).2 x (ord_refl x) ⟨hp, h.1⟩).2⟩

instance : BIPersistentlyExist (Pred M) where
  persistently_sExists_1 _ _ := fun ⟨hx, p, hp, hpx⟩ =>
    ⟨_, ⟨p, rfl⟩, ⟨hp, hx⟩, hx, hpx⟩

/-! ## The basic update -/

instance : OFE.NonExpansive (BUpd.bupd (PROP := Pred M)) :=
  ⟨by rintro _ _ _ h; exact (h : _ = _) ▸ rfl⟩

/-- The basic update of `Pred M` satisfies the laws of `BIUpdate`. -/
noncomputable instance instBIUpdate : BIUpdate (Pred M) where
  intro {P} x hP := ⟨P.holds_valid hP, fun f hf => ⟨x, hf, hP⟩⟩
  mono h _ := fun ⟨hx, hP⟩ => ⟨hx, fun f hf =>
    let ⟨x', hx', hP'⟩ := hP f hf
    ⟨x', hx', h x' hP'⟩⟩
  trans _ := fun ⟨hx, hP⟩ => ⟨hx, fun f hf =>
    let ⟨_, hx', hP'⟩ := hP f hf
    hP'.2 f hx'⟩
  frame_right {P R} x := fun ⟨hx, x1, x2, hle, ⟨_, hP⟩, hR⟩ => by
    refine ⟨hx, fun f hf => ?_⟩
    have hv : ✓ (x1 • (x2 • f)) := by
      rw [assoc']
      exact valid_of_ord (op_mono_left_ord f hle) hf
    obtain ⟨x', hx', hP'⟩ := hP (x2 • f) hv
    rw [assoc'] at hx'
    exact ⟨x' • x2, hx', valid_op_left hx', x', x2, ord_refl _, hP', hR⟩

/-! ## Soundness -/

/-- A proposition is valid (holds under no hypotheses) iff it holds at the unit. -/
theorem emp_entails_iff {P : Pred M} : (⊢ P) ↔ P.holds unit :=
  ⟨fun h => h unit ⟨unit_valid, ord_refl _⟩, fun h _ ⟨hx, hu⟩ => P.mono h hu hx⟩

/-- A valid basic update holds somewhere. -/
theorem exists_holds_of_bupd {P : Pred M} (h : ⊢ |==> P) : ∃ x, P.holds x := by
  obtain ⟨_, hP⟩ := emp_entails_iff.1 h
  obtain ⟨x, _, hx⟩ := hP unit (by rw [unit_left_id]; exact unit_valid)
  exact ⟨x, hx⟩

/-- Soundness of the pure embedding. -/
theorem pure_soundness {φ : Prop} : (⊢ (⌜φ⌝ : Pred M)) → φ :=
  fun h => (emp_entails_iff.1 h).1

/-- Soundness of the basic update. -/
theorem bupd_soundness {φ : Prop} : (⊢ (|==> ⌜φ⌝ : Pred M)) → φ :=
  fun h => (exists_holds_of_bupd h).elim fun _ hx => hx.1

/-- The logic is consistent. -/
theorem consistency : ¬ (⊢ (False : Pred M)) := pure_soundness

end Pred

end NoStepIndex

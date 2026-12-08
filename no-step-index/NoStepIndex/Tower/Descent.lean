/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NoStepIndex.Tower.FitsFix
public import NoStepIndex.Fixpoint.Descent

/-! # Descent in the tower

The tower is the instance of the descent of `docs/fixed-points-of-relational-tests.md`
("note 3", §2.6; `NoStepIndex/Fixpoint/Descent.lean`) along the projection `proj r`, which
forgets the registries of the ranks not below `r`:

| note §2.6 | the tower |
|---|---|
| `U` | the valid worlds, `World I B U` with `✓ w` |
| `U₀` | the valid worlds below `r`, `Hlt B U r` with `✓ h` |
| `π : U ↠ U₀` | `proj r` (onto: `proj r (sect r h) = h`, and `sect r h` is valid for valid `h`) |
| sets of `U` | propositions `IProp I B U` (upward closed), ordered by entailment |
| sets of `U₀` | upward-closed predicates `Pred (Hlt B U r)` below `r` |
| `j = π⁻¹` | `liftPred r` (exactly `w ↦ ✓ w ∧ p (proj r w)`); `lift r` on raw predicates |
| membership constant on fibres | `Fits r P` (`fits_iff_fibreConst`) |
| the lower set `D₀` | `reprPred r P`, `repr r P` |
| `D = j D₀` | `liftPred_reprPred`, `lift_repr` |
| the lower generator `F₀` | `lowerGen r F = reprPred r ∘ F ∘ liftPred r`, `repr_apply_lift` |
| `νF = j(νF₀)`, `μF = j(μF₀)` | `gfp_eq_liftPred`, `lfp_eq_liftPred`, `gfp_eq_lift`, ... |

`lift r` is defined on all raw predicates `Carrier B U r`: it pulls back the upward closure, so
it is `liftPred r` after the closure (`lift_ofPred`, `lift_repr_eq_liftPred`). The exact
preimage `liftPred r` is an order embedding (`liftPred_le_liftPred_iff`) that preserves
arbitrary meets and joins (`preservesSInf_liftPred`, `preservesSSup_liftPred`).

* **`Fits r` is a complete sublattice** of the propositions: closed under the meets and joins of
  the lattice instance `Lattice.instBI` (`fits_sInf`, `fits_sSup`), also for families
  (`fits_sInf_apply`, `fits_sSup_apply`). Through the closure form (`gfp_mem_of_sInf_closed`),
  the lattice fixed points of a monotone operator that preserves `Fits r` fit at `r`
  (`fits_lattice_gfp`, `fits_lattice_lfp`, and on families `fits_lattice_gfp_apply`,
  `fits_lattice_lfp_apply`). The lattice fixed points on families are those of
  `NoStepIndex/Fixpoint/BIFix.lean` (`lattice_gfp_eq_gfp`, `lattice_lfp_eq_lfp`), so `fits_gfp`
  and `fits_lfp` (`NoStepIndex/Tower/FitsFix.lean`) are recovered.
* **The selected-solution principle in the logic.** If Theorem 1 holds in the lattice of
  propositions and the image `C t` of the tests fits at `r`, the selected solution fits at `r`
  (`Lattice.Anchored.fits`) and is the lift of a lower-level denotation computed from the tests
  alone, `d = lift r (repr r (C t))` (`Lattice.Anchored.eq_lift_repr`): it can be stored in a
  registry of rank `r`. The same for families, with a rank per index
  (`Lattice.Anchored.eq_lift_repr_apply`).
* **The lower generator.** An operator `F` that preserves `Fits r` commutes with `liftPred r` and
  its lower generator (`apply_liftPred_eq`), so its least and greatest fixed points are the lifts
  of those of the lower generator (`gfp_eq_liftPred`, `lfp_eq_liftPred`, `gfp_eq_lift`,
  `lfp_eq_lift`). Theorem 1 descends along `liftPred r` (`anchored_liftPred_iff`). -/

@[expose] public noncomputable section

namespace NoStepIndex
open Iris Iris.BI ORA

universe u

/-! ## The lattice fixed points of families are those of the logic -/

section BIFix
variable {PROP : Type _} [BI PROP] {A : Type _} {F : (A → PROP) → (A → PROP)}

/-- External monotonicity of an operator on families is monotonicity for the lattice order. -/
theorem mono_iff_monotone : Mono F ↔ Lattice.Monotone F := .rfl

/-- The lattice greatest fixed point of an operator on families is the greatest fixed point of
the logic. -/
theorem lattice_gfp_eq_gfp (hF : Mono F) : Lattice.gfp F = gfp F :=
  Lattice.le_antisymm (fun a => gfp_coind (X := Lattice.gfp F) (Lattice.gfp_unfold_le hF) a)
    (Lattice.gfp_coind fun a => gfp_unfold_1 hF a)

/-- The lattice least fixed point of an operator on families is the least fixed point of the
logic. -/
theorem lattice_lfp_eq_lfp (hF : Mono F) : Lattice.lfp F = lfp F :=
  Lattice.le_antisymm (Lattice.lfp_ind fun a => lfp_fold hF a)
    (fun a => lfp_ind (X := Lattice.lfp F) (Lattice.lfp_fold hF) a)

end BIFix

section
variable {I : Type u} [Rank I] {B : Type u} [UCMRA B] {U : Type u → Type u} {r : I}
  {P : IProp I B U}

/-! ## `Fits` is constancy on fibres, and a complete sublattice -/

/-- `Fits r` is constancy on the fibres of `proj r`, restricted to the valid worlds. -/
theorem fits_iff_fibreConst :
    Fits r P ↔ Lattice.FibreConst (fun w : {w : World I B U // ✓ w} => proj r w.1)
      (fun w => P.holds w.1) :=
  ⟨fun h w w' e => h w.1 w'.1 w.2 w'.2 e, fun h w w' hw hw' e => h ⟨w, hw⟩ ⟨w', hw'⟩ e⟩

/-- `Fits r` is closed under the meets of the lattice of propositions. -/
theorem fits_sInf {s : IProp I B U → Prop} (h : ∀ P, s P → Fits r P) :
    Fits r (Lattice.sInf s) :=
  Fits.sForall h

/-- `Fits r` is closed under the joins of the lattice of propositions. -/
theorem fits_sSup {s : IProp I B U → Prop} (h : ∀ P, s P → Fits r P) :
    Fits r (Lattice.sSup s) :=
  Fits.sExists h

/-- Families that fit at every index are closed under the meets of the lattice of families. -/
theorem fits_sInf_apply {A : Type _} {s : (A → IProp I B U) → Prop}
    (h : ∀ X, s X → ∀ a, Fits r (X a)) (a : A) : Fits r (Lattice.sInf s a) :=
  Fits.sForall fun _ ⟨X, hX, e⟩ => e ▸ h X hX a

/-- Families that fit at every index are closed under the joins of the lattice of families. -/
theorem fits_sSup_apply {A : Type _} {s : (A → IProp I B U) → Prop}
    (h : ∀ X, s X → ∀ a, Fits r (X a)) (a : A) : Fits r (Lattice.sSup s a) :=
  Fits.sExists fun _ ⟨X, hX, e⟩ => e ▸ h X hX a

/-- The lattice greatest fixed point of a monotone operator that preserves `Fits r` fits at `r`
(the closure form). -/
theorem fits_lattice_gfp {F : IProp I B U → IProp I B U} (hF : Lattice.Monotone F)
    (hFS : ∀ P, Fits r P → Fits r (F P)) : Fits r (Lattice.gfp F) :=
  Lattice.gfp_mem_of_sInf_closed hF (fun _ => fits_sInf) hFS

/-- The lattice least fixed point of a monotone operator that preserves `Fits r` fits at `r`
(the closure form). -/
theorem fits_lattice_lfp {F : IProp I B U → IProp I B U} (hF : Lattice.Monotone F)
    (hFS : ∀ P, Fits r P → Fits r (F P)) : Fits r (Lattice.lfp F) :=
  Lattice.lfp_mem_of_sSup_closed hF (fun _ => fits_sSup) hFS

/-- The lattice greatest fixed point of a monotone operator on families that preserves fitting at
`r` fits at `r` at every index. -/
theorem fits_lattice_gfp_apply {A : Type _} {F : (A → IProp I B U) → (A → IProp I B U)}
    (hF : Lattice.Monotone F) (hFS : ∀ X, (∀ a, Fits r (X a)) → ∀ a, Fits r (F X a)) (a : A) :
    Fits r (Lattice.gfp F a) :=
  Lattice.gfp_mem_of_sInf_closed (S := fun X => ∀ a, Fits r (X a)) hF
    (fun _ => fits_sInf_apply) hFS a

/-- The lattice least fixed point of a monotone operator on families that preserves fitting at
`r` fits at `r` at every index. -/
theorem fits_lattice_lfp_apply {A : Type _} {F : (A → IProp I B U) → (A → IProp I B U)}
    (hF : Lattice.Monotone F) (hFS : ∀ X, (∀ a, Fits r (X a)) → ∀ a, Fits r (F X a)) (a : A) :
    Fits r (Lattice.lfp F a) :=
  Lattice.lfp_mem_of_sSup_closed (S := fun X => ∀ a, Fits r (X a)) hF
    (fun _ => fits_sSup_apply) hFS a

/-- `fits_gfp` (`NoStepIndex/Tower/FitsFix.lean`) through the closure form. -/
example {A : Type _} {F : (A → IProp I B U) → (A → IProp I B U)} (hmono : Mono F)
    (hF : ∀ X, (∀ a, Fits r (X a)) → ∀ a, Fits r (F X a)) (a : A) : Fits r (gfp F a) :=
  lattice_gfp_eq_gfp hmono ▸ fits_lattice_gfp_apply hmono hF a

/-- `fits_lfp` (`NoStepIndex/Tower/FitsFix.lean`) through the closure form. -/
example {A : Type _} {F : (A → IProp I B U) → (A → IProp I B U)} (hmono : Mono F)
    (hF : ∀ X, (∀ a, Fits r (X a)) → ∀ a, Fits r (F X a)) (a : A) : Fits r (lfp F a) :=
  lattice_lfp_eq_lfp hmono ▸ fits_lattice_lfp_apply hmono hF a

/-! ## The selected-solution principle in the logic -/

/-- The selected-solution principle: if Theorem 1 holds in the lattice of propositions and the
image of the tests fits at `r`, the selected solution fits at `r`. -/
theorem Lattice.Anchored.fits {C : IProp I B U → IProp I B U} {t d : IProp I B U}
    (hC : Lattice.Antitone C) (h : Lattice.Anchored C t d) (ht : Fits r (C t)) : Fits r d :=
  h.eq_apply_anchor hC ▸ ht

/-- The selected-solution principle: if Theorem 1 holds and the image of the tests fits at `r`,
the selected solution is the lift of a lower-level denotation computed from the tests alone, so
it can be stored in a registry of rank `r`. -/
theorem Lattice.Anchored.eq_lift_repr {C : IProp I B U → IProp I B U} {t d : IProp I B U}
    (hC : Lattice.Antitone C) (h : Lattice.Anchored C t d) (ht : Fits r (C t)) :
    d = lift r (repr r (C t)) :=
  (h.eq_apply_anchor hC).trans (lift_repr ht).symm

/-- The selected-solution principle for families, with a rank per index: if the image of the
tests fits at `r a` at every index `a`, so does the selected solution. -/
theorem Lattice.Anchored.fits_apply {A : Type _} {C : (A → IProp I B U) → (A → IProp I B U)}
    {t d : A → IProp I B U} {r : A → I} (hC : Lattice.Antitone C) (h : Lattice.Anchored C t d)
    (ht : ∀ a, Fits (r a) (C t a)) (a : A) : Fits (r a) (d a) :=
  h.eq_apply_anchor hC ▸ ht a

/-- The selected-solution principle for families: at every index the selected solution is the
lift of a lower-level denotation computed from the tests alone. -/
theorem Lattice.Anchored.eq_lift_repr_apply {A : Type _}
    {C : (A → IProp I B U) → (A → IProp I B U)} {t d : A → IProp I B U} {r : A → I}
    (hC : Lattice.Antitone C) (h : Lattice.Anchored C t d) (ht : ∀ a, Fits (r a) (C t a))
    (a : A) : d a = lift (r a) (repr (r a) (C t a)) :=
  (congrFun (h.eq_apply_anchor hC) a).trans (lift_repr (ht a)).symm

/-! ## The exact preimage along `proj r` -/

/-- The exact preimage along `proj r` of an upward-closed predicate on the valid worlds below
`r`. -/
def liftPred (r : I) (p : Pred (Hlt B U r)) : IProp I B U where
  holds w := ✓ w ∧ p.holds (proj r w)
  holds_valid h := h.1
  mono h hww' hw' := ⟨hw', p.mono h.2 (proj_mono_ord hww') (proj_valid hw')⟩

/-- The restriction of a proposition to the worlds below `r`, along `sect r`: the
representative `repr r P` as an upward-closed predicate. -/
def reprPred (r : I) (P : IProp I B U) : Pred (Hlt B U r) where
  holds h := P.holds (sect r h)
  holds_valid h := sect_valid_iff.mp (P.holds_valid h)
  mono h hh' hv := P.mono h (sect_mono_ord hh') (sect_valid hv)

variable {p q : Pred (Hlt B U r)}

/-- The exact preimage in the model. -/
theorem liftPred_holds {w : World I B U} : (liftPred r p).holds w ↔ ✓ w ∧ p.holds (proj r w) :=
  .rfl

/-- The restriction in the model. -/
theorem reprPred_holds {h : Hlt B U r} : (reprPred r P).holds h ↔ P.holds (sect r h) := .rfl

/-- The raw representative is the restriction. -/
theorem toPred_repr_eq (r : I) (P : IProp I B U) : toPred (repr r P) = (reprPred r P).holds :=
  funext fun h => propext (toPred_repr r P h)

/-- The exact preimage fits. -/
theorem fits_liftPred (r : I) (p : Pred (Hlt B U r)) : Fits r (liftPred r p) :=
  fun _ _ _ hw' e ⟨_, h⟩ => ⟨hw', e ▸ h⟩

/-- Restricting the preimage gives the predicate back (`proj r` is onto the valid worlds below
`r`). -/
theorem reprPred_liftPred (p : Pred (Hlt B U r)) : reprPred r (liftPred r p) = p :=
  Pred.ext fun h => by
    change ✓ sect r h ∧ p.holds (proj r (sect r h)) ↔ p.holds h
    rw [proj_sect]
    exact ⟨And.right, fun hp => ⟨sect_valid (p.holds_valid hp), hp⟩⟩

/-- A fitting proposition is the preimage of its restriction. -/
theorem liftPred_reprPred (hP : Fits r P) : liftPred r (reprPred r P) = P :=
  Pred.ext fun w => ⟨fun ⟨hw, h⟩ => ((fits_iff_holds_sect_proj.mp hP) w hw).mpr h,
    fun h => ⟨P.holds_valid h, ((fits_iff_holds_sect_proj.mp hP) w (P.holds_valid h)).mp h⟩⟩

/-- The storage test, exactly: the propositions that fit at `r` are the preimages of the
upward-closed predicates below `r`. -/
theorem fits_iff_exists_liftPred : Fits r P ↔ ∃ p, P = liftPred r p :=
  ⟨fun hP => ⟨_, (liftPred_reprPred hP).symm⟩, fun ⟨_, e⟩ => e ▸ fits_liftPred r _⟩

/-- The exact preimage is an order embedding. -/
theorem liftPred_le_liftPred_iff : liftPred r p ≤ liftPred r q ↔ p ≤ q := by
  constructor
  · intro h x hp
    have hq := (h (sect r x) ⟨sect_valid (p.holds_valid hp), (proj_sect r x).symm ▸ hp⟩).2
    rwa [proj_sect] at hq
  · exact fun h w ⟨hw, hp⟩ => ⟨hw, h _ hp⟩

/-- The exact preimage is injective. -/
theorem liftPred_injective (e : liftPred r p = liftPred r q) : p = q := by
  rw [← reprPred_liftPred p, e, reprPred_liftPred]

/-- The exact preimage is monotone. -/
theorem monotone_liftPred (r : I) : Lattice.Monotone (liftPred (B := B) (U := U) r) :=
  fun _ _ h => liftPred_le_liftPred_iff.mpr h

/-- The restriction is monotone. -/
theorem monotone_reprPred (r : I) : Lattice.Monotone (reprPred (I := I) (B := B) (U := U) r) :=
  fun _ _ h _ hP => h _ hP

/-- The exact preimage preserves arbitrary meets. -/
theorem preservesSInf_liftPred (r : I) :
    Lattice.PreservesSInf (liftPred (B := B) (U := U) r) := fun _ =>
  Pred.ext fun _ => ⟨fun ⟨hw, _, h⟩ => ⟨hw, fun _ ⟨p, hp, e⟩ => e ▸ ⟨hw, h p hp⟩⟩,
    fun ⟨hw, h⟩ => ⟨hw, proj_valid hw, fun p hp => (h _ ⟨p, hp, rfl⟩).2⟩⟩

/-- The exact preimage preserves arbitrary joins. -/
theorem preservesSSup_liftPred (r : I) :
    Lattice.PreservesSSup (liftPred (B := B) (U := U) r) := fun _ =>
  Pred.ext fun _ => ⟨fun ⟨hw, p, hp, h⟩ => ⟨_, ⟨p, hp, rfl⟩, hw, h⟩,
    fun ⟨_, ⟨p, hp, e⟩, h⟩ => by subst e; exact ⟨h.1, p, hp, h.2⟩⟩

/-- `lift r` of an upward-closed predicate is its exact preimage. -/
theorem lift_ofPred (p : Pred (Hlt B U r)) : lift r (ofPred p.holds) = liftPred r p :=
  Pred.ext fun w => by
    rw [lift_holds, toPred_ofPred]
    exact ⟨fun ⟨hw, _, hh, hp⟩ => ⟨hw, p.mono hp hh (proj_valid hw)⟩,
      fun ⟨hw, hp⟩ => ⟨hw, _, ord_refl _, hp⟩⟩

/-- For every proposition, storing and reading back is the preimage of the restriction. -/
theorem lift_repr_eq_liftPred (r : I) (P : IProp I B U) :
    lift r (repr r P) = liftPred r (reprPred r P) :=
  lift_ofPred (reprPred r P)

/-- Theorem 1 descends along the exact preimage: for operators that commute with it, the lifted
pair is anchored iff the lower pair is. -/
theorem anchored_liftPred_iff {C : IProp I B U → IProp I B U}
    {C₀ : Pred (Hlt B U r) → Pred (Hlt B U r)} (h : ∀ p, C (liftPred r p) = liftPred r (C₀ p))
    {t d : Pred (Hlt B U r)} :
    Lattice.Anchored C (liftPred r t) (liftPred r d) ↔ Lattice.Anchored C₀ t d :=
  Lattice.anchored_map_iff (fun _ _ => liftPred_le_liftPred_iff) h

/-! ## The lower generator -/

variable {F : IProp I B U → IProp I B U}

/-- The lower generator of an operator on propositions: lift, apply, restrict. -/
def lowerGen (r : I) (F : IProp I B U → IProp I B U) (p : Pred (Hlt B U r)) :
    Pred (Hlt B U r) :=
  reprPred r (F (liftPred r p))

/-- The lower generator, on raw predicates, is `repr r ∘ F ∘ lift r`. -/
theorem repr_apply_lift (r : I) (F : IProp I B U → IProp I B U) (p : Pred (Hlt B U r)) :
    repr r (F (lift r (ofPred p.holds))) = ofPred (lowerGen r F p).holds := by
  rw [lift_ofPred]; rfl

/-- The lower generator of a monotone operator is monotone. -/
theorem monotone_lowerGen (hF : Lattice.Monotone F) : Lattice.Monotone (lowerGen r F) :=
  fun _ _ h => monotone_reprPred r (hF (monotone_liftPred r h))

/-- An operator that preserves `Fits r` commutes with the exact preimage and its lower
generator. -/
theorem apply_liftPred_eq (hFS : ∀ P, Fits r P → Fits r (F P)) (p : Pred (Hlt B U r)) :
    F (liftPred r p) = liftPred r (lowerGen r F p) :=
  (liftPred_reprPred (hFS _ (fits_liftPred r p))).symm

/-- The greatest fixed point of an operator that preserves `Fits r` is the preimage of the
greatest fixed point of its lower generator. -/
theorem gfp_eq_liftPred (hF : Lattice.Monotone F) (hFS : ∀ P, Fits r P → Fits r (F P)) :
    Lattice.gfp F = liftPred r (Lattice.gfp (lowerGen r F)) :=
  Lattice.gfp_eq_map (preservesSInf_liftPred r) hF (monotone_lowerGen hF) (apply_liftPred_eq hFS)

/-- The least fixed point of an operator that preserves `Fits r` is the preimage of the least
fixed point of its lower generator. -/
theorem lfp_eq_liftPred (hF : Lattice.Monotone F) (hFS : ∀ P, Fits r P → Fits r (F P)) :
    Lattice.lfp F = liftPred r (Lattice.lfp (lowerGen r F)) :=
  Lattice.lfp_eq_map (preservesSSup_liftPred r) hF (monotone_lowerGen hF) (apply_liftPred_eq hFS)

/-- The greatest fixed point of an operator that preserves `Fits r` is the lift of a raw
predicate of rank `r`, the greatest fixed point of the lower generator. -/
theorem gfp_eq_lift (hF : Lattice.Monotone F) (hFS : ∀ P, Fits r P → Fits r (F P)) :
    Lattice.gfp F = lift r (ofPred (Lattice.gfp (lowerGen r F)).holds) :=
  (gfp_eq_liftPred hF hFS).trans (lift_ofPred _).symm

/-- The least fixed point of an operator that preserves `Fits r` is the lift of a raw predicate
of rank `r`, the least fixed point of the lower generator. -/
theorem lfp_eq_lift (hF : Lattice.Monotone F) (hFS : ∀ P, Fits r P → Fits r (F P)) :
    Lattice.lfp F = lift r (ofPred (Lattice.lfp (lowerGen r F)).holds) :=
  (lfp_eq_liftPred hF hFS).trans (lift_ofPred _).symm

end

end NoStepIndex

end

module

public import NoStepIndex.Model.Tower.Rank
public import Iris.Algebra.CMRA
public import Iris.Algebra.Updates

/-! # The tower of worlds

Fix a rank order `I : Type u`, a base algebra `B : Type v` (first-order ghost state and the
physical state) and a constructor `GF : Type (max u v) → Type (max u v)` of resource algebras,
the higher-order ghost state. By well-founded recursion on the rank `r`,

    Hlt r     = B × ((s : {s // s < r}) → GF (Carrier s))
    Carrier r = Hlt r → Prop                                  predicates on the world below r
    World     = B × ((r : I) → GF (Carrier r))

A carrier is a type of RAW predicates on the world below its rank, so the recursion needs no
algebra structure, and `GF` needs no law (no functor law, no positivity): it is only applied.
`Carrier` is the only definition by recursion on ranks (`WellFounded.fix`), sealed by the casts
`toPred` and `ofPred`.

`Hlt B GF r` and `World I B GF` are reducible products, so they are unital resource algebras by
instance search when `B` and every `GF X` are, and discrete when those are. The maps between them:

* `proj r : World → Hlt r` forgets the ghost state of the ranks not below `r`;
* `sect r : Hlt r → World` fills it with units;
* `glue r h w` takes the base and the ranks below `r` from `h`, the other ranks from `w`;

and the point elements `World.point r a`, `World.ghost f` and `World.base b`. All of them commute
with the algebra operations (composition, unit, core, validity, both orders). -/

@[expose] public noncomputable section

noncomputable section

namespace NoStepIndex
open Iris
open ORA (core pcore unit)

universe u v

/-! ## Discrete functions -/

section DiscreteFun

variable {α : Type _} {β : α → Type _}

/-- A function into discrete OFEs is discrete. -/
instance instOFEDiscreteFun [∀ x, OFE (β x)] [∀ x, OFE.Discrete (β x)] :
    OFE.Discrete ((x : α) → β x) where
  discrete_0 h := funext fun x => OFE.discrete_0 (h x)

/-- A function into discrete resource algebras is discrete. -/
instance instORADiscreteFun [∀ x, ORA (β x)] [∀ x, IsTotal (β x)] [∀ x, ORA.Discrete (β x)] :
    ORA.Discrete ((x : α) → β x) where
  discrete_valid h x := ORA.discrete_valid (h x)
  discrete_ord h x := ORA.discrete_ord (h x)

end DiscreteFun

/-- The core of the unit is the unit. -/
theorem core_unit {α : Type _} [UORA α] : core (unit : α) = unit := ORA.core_eqv_self _

/-! ## Carriers -/

section Carrier

variable {I : Type u} [Rank I] (B : Type v) (GF : Type (max u v) → Type (max u v))

/-- The world strictly below `r`, given the carriers `A s` of the ranks `s < r`: the base, and
for every rank below `r` the ghost state `GF` at the carrier of that rank. -/
abbrev Below (r : I) (A : (s : I) → s < r → Type (max u v)) : Type (max u v) :=
  B × ((s : {s : I // s < r}) → GF (A s.1 s.2))

/-- The carrier of rank `r`: the predicates on the world below `r`. This is the only definition
by recursion on ranks; nothing outside this section unfolds it. -/
def Carrier : I → Type (max u v) :=
  Rank.lt_wf.fix (C := fun _ => Type (max u v)) fun r A => Below B GF r A → Prop

/-- The world below `r`. -/
abbrev Hlt (r : I) : Type (max u v) := Below B GF r fun s _ => Carrier B GF s

/-- The unfolding of a carrier. -/
theorem carrier_eq (r : I) : Carrier B GF r = (Hlt B GF r → Prop) :=
  Rank.lt_wf.fix_eq _ r

variable {B GF}

/-- A carrier element as the predicate it stands for. -/
def toPred {r : I} (q : Carrier B GF r) : Hlt B GF r → Prop := cast (carrier_eq B GF r) q

/-- A predicate on the world below `r` as an element of the carrier of rank `r`. -/
def ofPred {r : I} (p : Hlt B GF r → Prop) : Carrier B GF r := cast (carrier_eq B GF r).symm p

@[simp] theorem toPred_ofPred {r : I} (p : Hlt B GF r → Prop) : toPred (ofPred p) = p := by
  simp [toPred, ofPred]

@[simp] theorem ofPred_toPred {r : I} (q : Carrier B GF r) : ofPred (toPred q) = q := by
  simp [toPred, ofPred]

theorem toPred_injective {r : I} {q q' : Carrier B GF r} (h : toPred q = toPred q') : q = q' := by
  rw [← ofPred_toPred q, h, ofPred_toPred]

theorem ofPred_injective {r : I} {p p' : Hlt B GF r → Prop} (h : ofPred p = ofPred p') :
    p = p' := by
  rw [← toPred_ofPred p, h, toPred_ofPred]

variable (I B GF) in
/-- The full world: the base, and the ghost state of every rank. -/
abbrev World : Type (max u v) := B × ((r : I) → GF (Carrier B GF r))

end Carrier

/-! ## Projection and gluing -/

section Maps

variable {I : Type u} [Rank I] {B : Type v} {GF : Type (max u v) → Type (max u v)}

/-- The world below `r` of a world: forget the ghost state of the ranks not below `r`. -/
def proj (r : I) (w : World I B GF) : Hlt B GF r := (w.1, fun s => w.2 s.1)

open Classical in
/-- Glue a world below `r` onto a world: the base and the ghost state of the ranks below `r` are
those of `h`, the ghost state of the other ranks that of `w`. -/
def glue (r : I) (h : Hlt B GF r) (w : World I B GF) : World I B GF :=
  (h.1, fun s => if hs : s < r then h.2 ⟨s, hs⟩ else w.2 s)

variable {r r' : I} {w w' : World I B GF}

@[simp] theorem proj_fst (r : I) (w : World I B GF) : (proj r w).1 = w.1 := rfl

@[simp] theorem proj_snd (r : I) (w : World I B GF) (s : {s : I // s < r}) :
    (proj r w).2 s = w.2 s.1 := rfl

@[simp] theorem glue_fst (r : I) (h : Hlt B GF r) (w : World I B GF) : (glue r h w).1 = h.1 := rfl

theorem glue_snd_of_lt (h : Hlt B GF r) (w : World I B GF) {s : I} (hs : s < r) :
    (glue r h w).2 s = h.2 ⟨s, hs⟩ := dite_eq_left hs

theorem glue_snd_of_not_lt (h : Hlt B GF r) (w : World I B GF) {s : I} (hs : ¬s < r) :
    (glue r h w).2 s = w.2 s := dite_eq_right hs

/-- Two worlds have the same projection below `r` exactly when they agree on the base and on
the ranks below `r`. -/
theorem proj_eq_proj_iff :
    proj r w = proj r w' ↔ w.1 = w'.1 ∧ ∀ s, s < r → w.2 s = w'.2 s := by
  constructor
  · intro e
    have e₁ := congrArg Prod.fst e
    have e₂ := congrArg Prod.snd e
    exact ⟨e₁, fun s hs => congrFun e₂ ⟨s, hs⟩⟩
  · intro ⟨e₁, e₂⟩
    exact Prod.ext e₁ (funext fun s => e₂ s.1 s.2)

/-- Projections are coherent: agreeing below `r'` implies agreeing below any `r ≤ r'`. -/
theorem proj_eq_of_le (hr : r ≤ r') (e : proj r' w = proj r' w') : proj r w = proj r w' := by
  rw [proj_eq_proj_iff] at e ⊢
  exact ⟨e.1, fun s hs => e.2 s (Rank.lt_of_lt_of_le hs hr)⟩

/-- Gluing a world with its own projection gives it back. -/
theorem glue_proj (r : I) (w : World I B GF) : glue r (proj r w) w = w := by
  refine Prod.ext rfl (funext fun s => ?_)
  by_cases hs : s < r
  · rw [glue_snd_of_lt _ _ hs]; rfl
  · rw [glue_snd_of_not_lt _ _ hs]

/-- The projection of a glued world is its lower part. -/
theorem proj_glue (r : I) (h : Hlt B GF r) (w : World I B GF) : proj r (glue r h w) = h :=
  Prod.ext rfl (funext fun s => glue_snd_of_lt h w s.2)

/-- Gluing twice: the inner lower part is overwritten. -/
theorem glue_glue (r : I) (h h' : Hlt B GF r) (w : World I B GF) :
    glue r h (glue r h' w) = glue r h w := by
  refine Prod.ext rfl (funext fun s => ?_)
  by_cases hs : s < r
  · rw [glue_snd_of_lt _ _ hs, glue_snd_of_lt _ _ hs]
  · rw [glue_snd_of_not_lt _ _ hs, glue_snd_of_not_lt _ _ hs, glue_snd_of_not_lt _ _ hs]

end Maps

/-! ## The algebra of worlds -/

section Algebra

variable {I : Type u} [Rank I] {B : Type v} [UCMRA B] {GF : Type (max u v) → Type (max u v)}
  [∀ X, UCMRA (GF X)]

example (r : I) : UCMRA (Hlt B GF r) := inferInstance
example : UCMRA (World I B GF) := inferInstance
example [ORA.Discrete B] [∀ X, ORA.Discrete (GF X)] (r : I) : ORA.Discrete (Hlt B GF r) :=
  inferInstance
example [ORA.Discrete B] [∀ X, ORA.Discrete (GF X)] : ORA.Discrete (World I B GF) :=
  inferInstance

namespace World

variable {w w₁ w₂ : World I B GF} {n : SI}

theorem op_fst (w₁ w₂ : World I B GF) : (w₁ • w₂).1 = w₁.1 • w₂.1 := rfl

theorem op_snd (w₁ w₂ : World I B GF) (r : I) : (w₁ • w₂).2 r = w₁.2 r • w₂.2 r := rfl

theorem unit_fst : (unit : World I B GF).1 = unit := rfl

theorem unit_snd (r : I) : (unit : World I B GF).2 r = unit := rfl

theorem core_eq (w : World I B GF) : core w = (core w.1, fun r => core (w.2 r)) :=
  Prod.mk_core w.1 w.2

theorem core_fst (w : World I B GF) : (core w).1 = core w.1 := by rw [core_eq]

theorem core_snd (w : World I B GF) (r : I) : (core w).2 r = core (w.2 r) := by rw [core_eq]

theorem pcore_eq (w : World I B GF) : pcore w = some (core w) := ORA.pcore_eq_core w

/-- Validity of a world is componentwise. -/
theorem valid_iff : ✓ w ↔ ✓ w.1 ∧ ∀ r, ✓ w.2 r := .rfl

theorem validN_iff : ✓{n} w ↔ ✓{n} w.1 ∧ ∀ r, ✓{n} w.2 r := .rfl

/-- The order of worlds is componentwise. -/
theorem ord_iff : w₁ ≼ₒ w₂ ↔ w₁.1 ≼ₒ w₂.1 ∧ ∀ r, w₁.2 r ≼ₒ w₂.2 r := .rfl

/-- The extension inclusion of worlds is componentwise. -/
theorem inc_iff : w₁ ≼ w₂ ↔ w₁.1 ≼ w₂.1 ∧ ∀ r, w₁.2 r ≼ w₂.2 r := by
  rw [Prod.inc_def, DiscreteFun.inc_iff]

open ORA in
/-- The unit is below every world. -/
theorem unit_ord (w : World I B GF) : (unit : World I B GF) ≼ₒ w := IncOrd.inc_ord inc_unit

end World

namespace Hlt

variable {r : I} {h h₁ h₂ : Hlt B GF r} {n : SI}

theorem op_fst (h₁ h₂ : Hlt B GF r) : (h₁ • h₂).1 = h₁.1 • h₂.1 := rfl

theorem op_snd (h₁ h₂ : Hlt B GF r) (s : {s : I // s < r}) : (h₁ • h₂).2 s = h₁.2 s • h₂.2 s :=
  rfl

theorem unit_fst : (unit : Hlt B GF r).1 = unit := rfl

theorem unit_snd (s : {s : I // s < r}) : (unit : Hlt B GF r).2 s = unit := rfl

theorem core_eq (h : Hlt B GF r) : core h = (core h.1, fun s => core (h.2 s)) :=
  Prod.mk_core h.1 h.2

theorem core_fst (h : Hlt B GF r) : (core h).1 = core h.1 := by rw [core_eq]

theorem core_snd (h : Hlt B GF r) (s : {s : I // s < r}) : (core h).2 s = core (h.2 s) := by
  rw [core_eq]

/-- Validity of a world below `r` is componentwise. -/
theorem valid_iff : ✓ h ↔ ✓ h.1 ∧ ∀ s, ✓ h.2 s := .rfl

theorem validN_iff : ✓{n} h ↔ ✓{n} h.1 ∧ ∀ s, ✓{n} h.2 s := .rfl

/-- The order of worlds below `r` is componentwise. -/
theorem ord_iff : h₁ ≼ₒ h₂ ↔ h₁.1 ≼ₒ h₂.1 ∧ ∀ s, h₁.2 s ≼ₒ h₂.2 s := .rfl

/-- The extension inclusion of worlds below `r` is componentwise. -/
theorem inc_iff : h₁ ≼ h₂ ↔ h₁.1 ≼ h₂.1 ∧ ∀ s, h₁.2 s ≼ h₂.2 s := by
  rw [Prod.inc_def, DiscreteFun.inc_iff]

end Hlt

/-! ## Projection, section and gluing in the algebra -/

/-- The world of a world below `r`: the ghost state of the ranks not below `r` is the unit. -/
def sect (r : I) (h : Hlt B GF r) : World I B GF := glue r h unit

variable {r r' : I} {w w' w₁ w₂ : World I B GF} {h h₁ h₂ : Hlt B GF r} {n : SI}

/-- The section is gluing onto the unit world. -/
theorem sect_eq_glue (r : I) (h : Hlt B GF r) : sect r h = glue r h unit := rfl

/-! ### Projection -/

/-- Projection commutes with composition. -/
theorem proj_op (r : I) (w₁ w₂ : World I B GF) : proj r (w₁ • w₂) = proj r w₁ • proj r w₂ := rfl

/-- Projection preserves the unit. -/
theorem proj_unit (r : I) : proj r (unit : World I B GF) = unit := rfl

/-- Projection commutes with the core. -/
theorem proj_core (r : I) (w : World I B GF) : proj r (core w) = core (proj r w) := by
  rw [Hlt.core_eq]
  exact Prod.ext (World.core_fst w) (funext fun s => World.core_snd w s.1)

/-- Projection commutes with the partial core. -/
theorem proj_pcore (r : I) (w : World I B GF) : pcore (proj r w) = (pcore w).map (proj r) := by
  rw [ORA.pcore_eq_core, ORA.pcore_eq_core, Option.map_some, proj_core]

theorem proj_validN : ✓{n} w → ✓{n} proj r w := fun hv => ⟨hv.1, fun s => hv.2 s.1⟩

/-- Projection preserves validity. -/
theorem proj_valid : ✓ w → ✓ proj r w := fun hv => ⟨hv.1, fun s => hv.2 s.1⟩

/-- Projection is monotone for the extension inclusion. -/
theorem proj_mono : w₁ ≼ w₂ → proj r w₁ ≼ proj r w₂ := fun ⟨z, hz⟩ =>
  ⟨proj r z, by rw [hz, proj_op]⟩

/-- Projection is monotone for the order. -/
theorem proj_mono_ord : w₁ ≼ₒ w₂ → proj r w₁ ≼ₒ proj r w₂ := fun ho => ⟨ho.1, fun s => ho.2 s.1⟩

theorem proj_mono_ordN : w₁ ≼ₒ{n} w₂ → proj r w₁ ≼ₒ{n} proj r w₂ := fun ho =>
  ⟨ho.1, fun s => ho.2 s.1⟩

/-! ### Gluing -/

/-- Gluing commutes with composition, in both arguments at once. -/
theorem glue_op (r : I) (h₁ h₂ : Hlt B GF r) (w₁ w₂ : World I B GF) :
    glue r (h₁ • h₂) (w₁ • w₂) = glue r h₁ w₁ • glue r h₂ w₂ := by
  refine Prod.ext rfl (funext fun s => ?_)
  change (glue r (h₁ • h₂) (w₁ • w₂)).2 s = (glue r h₁ w₁).2 s • (glue r h₂ w₂).2 s
  by_cases hs : s < r
  · rw [glue_snd_of_lt _ _ hs, glue_snd_of_lt _ _ hs, glue_snd_of_lt _ _ hs]; rfl
  · rw [glue_snd_of_not_lt _ _ hs, glue_snd_of_not_lt _ _ hs, glue_snd_of_not_lt _ _ hs]; rfl

/-- Gluing units gives the unit. -/
theorem glue_unit (r : I) : glue r (unit : Hlt B GF r) (unit : World I B GF) = unit := by
  rw [← proj_unit r, glue_proj]

/-- Gluing commutes with the core. -/
theorem glue_core (r : I) (h : Hlt B GF r) (w : World I B GF) :
    glue r (core h) (core w) = core (glue r h w) := by
  rw [World.core_eq w, World.core_eq (glue r h w), Hlt.core_eq]
  refine Prod.ext rfl (funext fun s => ?_)
  dsimp only
  by_cases hs : s < r
  · rw [glue_snd_of_lt _ _ hs, glue_snd_of_lt _ _ hs]
  · rw [glue_snd_of_not_lt _ _ hs, glue_snd_of_not_lt _ _ hs]

/-- A glued world is valid exactly when its lower part is, and so is the ghost state it takes
from the upper world. -/
theorem glue_valid_iff :
    ✓ glue r h w ↔ ✓ h ∧ ∀ s, ¬s < r → ✓ w.2 s := by
  refine ⟨fun hv => ⟨?_, fun s hs => ?_⟩, fun ⟨hh, hw⟩ => ⟨hh.1, fun s => ?_⟩⟩
  · rw [← proj_glue r h w]; exact proj_valid hv
  · have := hv.2 s; rwa [glue_snd_of_not_lt _ _ hs] at this
  · by_cases hs : s < r
    · rw [glue_snd_of_lt _ _ hs]; exact hh.2 _
    · rw [glue_snd_of_not_lt _ _ hs]; exact hw s hs

theorem glue_validN_iff :
    ✓{n} glue r h w ↔ ✓{n} h ∧ ∀ s, ¬s < r → ✓{n} w.2 s := by
  refine ⟨fun hv => ⟨?_, fun s hs => ?_⟩, fun ⟨hh, hw⟩ => ⟨hh.1, fun s => ?_⟩⟩
  · rw [← proj_glue r h w]; exact proj_validN hv
  · have := hv.2 s; rwa [glue_snd_of_not_lt _ _ hs] at this
  · by_cases hs : s < r
    · rw [glue_snd_of_lt _ _ hs]; exact hh.2 _
    · rw [glue_snd_of_not_lt _ _ hs]; exact hw s hs

/-- Gluing valid worlds gives a valid world. -/
theorem glue_valid (hh : ✓ h) (hw : ✓ w) : ✓ glue r h w :=
  glue_valid_iff.mpr ⟨hh, fun s _ => hw.2 s⟩

theorem glue_validN (hh : ✓{n} h) (hw : ✓{n} w) : ✓{n} glue r h w :=
  glue_validN_iff.mpr ⟨hh, fun s _ => hw.2 s⟩

/-- The lower part of a valid glued world is valid. -/
theorem valid_of_glue_valid (hv : ✓ glue r h w) : ✓ h := (glue_valid_iff.mp hv).1

theorem validN_of_glue_validN (hv : ✓{n} glue r h w) : ✓{n} h := (glue_validN_iff.mp hv).1

/-- Gluing is monotone in both arguments for the extension inclusion. -/
theorem glue_mono (hh : h₁ ≼ h₂) (hw : w₁ ≼ w₂) : glue r h₁ w₁ ≼ glue r h₂ w₂ := by
  obtain ⟨zh, rfl⟩ := hh
  obtain ⟨zw, rfl⟩ := hw
  exact ⟨glue r zh zw, glue_op r _ _ _ _⟩

/-- Gluing is monotone in both arguments for the order. -/
theorem glue_mono_ord (hh : h₁ ≼ₒ h₂) (hw : w₁ ≼ₒ w₂) : glue r h₁ w₁ ≼ₒ glue r h₂ w₂ := by
  refine ⟨hh.1, fun s => ?_⟩
  by_cases hs : s < r
  · rw [glue_snd_of_lt _ _ hs, glue_snd_of_lt _ _ hs]; exact hh.2 _
  · rw [glue_snd_of_not_lt _ _ hs, glue_snd_of_not_lt _ _ hs]; exact hw.2 s

theorem glue_mono_ordN (hh : h₁ ≼ₒ{n} h₂) (hw : w₁ ≼ₒ{n} w₂) :
    glue r h₁ w₁ ≼ₒ{n} glue r h₂ w₂ := by
  refine ⟨hh.1, fun s => ?_⟩
  by_cases hs : s < r
  · rw [glue_snd_of_lt _ _ hs, glue_snd_of_lt _ _ hs]; exact hh.2 _
  · rw [glue_snd_of_not_lt _ _ hs, glue_snd_of_not_lt _ _ hs]; exact hw.2 s

/-- Composing a world with a section changes only its part below `r`. -/
theorem op_sect (r : I) (w : World I B GF) (h : Hlt B GF r) :
    w • sect r h = glue r (proj r w • h) w := by
  conv => lhs; rw [← glue_proj r w]
  rw [sect_eq_glue, ← glue_op, ORA.unit_right_id]

/-! ### Section -/

/-- The section is a right inverse of the projection. -/
theorem proj_sect (r : I) (h : Hlt B GF r) : proj r (sect r h) = h := proj_glue r h unit

/-- A world and the section of its projection lie in the same fibre. -/
theorem proj_sect_proj (r : I) (w : World I B GF) : proj r (sect r (proj r w)) = proj r w :=
  proj_sect r (proj r w)

/-- The section commutes with composition. -/
theorem sect_op (r : I) (h₁ h₂ : Hlt B GF r) : sect r (h₁ • h₂) = sect r h₁ • sect r h₂ := by
  rw [sect_eq_glue, sect_eq_glue, sect_eq_glue, ← glue_op, ORA.unit_left_id]

/-- The section preserves the unit. -/
theorem sect_unit (r : I) : sect r (unit : Hlt B GF r) = (unit : World I B GF) := glue_unit r

/-- The section commutes with the core. -/
theorem sect_core (r : I) (h : Hlt B GF r) : sect r (core h) = core (sect r h) := by
  rw [sect_eq_glue, sect_eq_glue, ← glue_core, core_unit]

/-- The section preserves and reflects validity. -/
theorem sect_valid_iff : ✓ sect r h ↔ ✓ h :=
  ⟨valid_of_glue_valid, fun hh => glue_valid hh ORA.unit_valid⟩

theorem sect_validN_iff : ✓{n} sect r h ↔ ✓{n} h :=
  ⟨validN_of_glue_validN, fun hh => glue_validN hh ORA.unit_valid.validN⟩

theorem sect_valid : ✓ h → ✓ sect r h := sect_valid_iff.mpr

theorem sect_validN : ✓{n} h → ✓{n} sect r h := sect_validN_iff.mpr

/-- The section is monotone for the extension inclusion. -/
theorem sect_mono (hh : h₁ ≼ h₂) : sect r h₁ ≼ sect r h₂ := glue_mono hh (ORA.inc_refl _)

/-- The section is monotone for the order. -/
theorem sect_mono_ord (hh : h₁ ≼ₒ h₂) : sect r h₁ ≼ₒ sect r h₂ :=
  glue_mono_ord hh (ORA.ord_refl _)

theorem sect_mono_ordN (hh : h₁ ≼ₒ{n} h₂) : sect r h₁ ≼ₒ{n} sect r h₂ :=
  glue_mono_ordN hh (ORA.ordN_refl _)

/-! ## Point elements -/

namespace World

/-- The world with the unit base and the given ghost state at every rank. -/
def ghost (f : (r : I) → GF (Carrier B GF r)) : World I B GF := (unit, f)

theorem ghost_op (f g : (r : I) → GF (Carrier B GF r)) :
    ghost f • ghost g = ghost (f • g) := Prod.ext ORA.unit_left_id rfl

theorem ghost_valid_iff {f : (r : I) → GF (Carrier B GF r)} :
    ✓ ghost f ↔ ∀ r, ✓ f r := ⟨fun hv => hv.2, fun hf => ⟨ORA.unit_valid, hf⟩⟩

open Classical in
/-- The world that is the unit everywhere except at the ghost state of rank `r`, which is `a`. -/
def point (r : I) (a : GF (Carrier B GF r)) : World I B GF :=
  ghost fun s => if e : r = s then e ▸ a else unit

variable {a a' : GF (Carrier B GF r)}

theorem point_fst (r : I) (a : GF (Carrier B GF r)) : (point r a).1 = unit := rfl

@[simp] theorem point_snd_self (r : I) (a : GF (Carrier B GF r)) : (point r a).2 r = a := by
  simp [point, ghost]

theorem point_snd_of_ne {s : I} (hs : s ≠ r) (a : GF (Carrier B GF r)) :
    (point r a).2 s = unit :=
  dite_eq_right fun e => absurd e.symm hs

/-- The points of one rank compose. -/
theorem point_op (r : I) (a a' : GF (Carrier B GF r)) :
    point r a • point r a' = point r (a • a') := by
  refine Prod.ext ORA.unit_left_id (funext fun s => ?_)
  change (point r a).2 s • (point r a').2 s = (point r (a • a')).2 s
  by_cases hs : s = r
  · subst hs; simp only [point_snd_self]
  · rw [point_snd_of_ne hs, point_snd_of_ne hs, point_snd_of_ne hs]
    exact ORA.unit_left_id

theorem point_unit (r : I) : point r (unit : GF (Carrier B GF r)) = unit := by
  refine Prod.ext rfl (funext fun s => ?_)
  by_cases hs : s = r
  · subst hs; rw [point_snd_self]; rfl
  · rw [point_snd_of_ne hs]; rfl

/-- The core of a point world is the point world of the core. -/
theorem point_core (r : I) (a : GF (Carrier B GF r)) : core (point r a) = point r (core a) := by
  rw [core_eq]
  refine Prod.ext core_unit (funext fun s => ?_)
  change core ((point r a).2 s) = (point r (core a)).2 s
  by_cases hs : s = r
  · subst hs; simp only [point_snd_self]
  · rw [point_snd_of_ne hs, point_snd_of_ne hs]; exact core_unit

/-- A point world is valid exactly when its element is. -/
theorem point_valid_iff : ✓ point r a ↔ ✓ a := by
  refine ⟨fun hv => point_snd_self r a ▸ hv.2 r, fun ha => ⟨ORA.unit_valid, fun s => ?_⟩⟩
  by_cases hs : s = r
  · subst hs; rw [point_snd_self]; exact ha
  · rw [point_snd_of_ne hs]; exact ORA.unit_valid

theorem point_validN_iff : ✓{n} point r a ↔ ✓{n} a := by
  refine ⟨fun hv => point_snd_self r a ▸ hv.2 r,
    fun ha => ⟨ORA.unit_valid.validN, fun s => ?_⟩⟩
  by_cases hs : s = r
  · subst hs; rw [point_snd_self]; exact ha
  · rw [point_snd_of_ne hs]; exact ORA.unit_valid.validN

theorem point_mono (h : a ≼ a') : point r a ≼ point r a' := by
  obtain ⟨z, rfl⟩ := h
  exact ⟨point r z, (point_op r a z).symm⟩

/-- A world contains a point world exactly when its ghost state of that rank contains the
point. -/
theorem point_inc_iff {w : World I B GF} : point r a ≼ w ↔ a ≼ w.2 r := by
  rw [inc_iff]
  refine ⟨fun hw => point_snd_self r a ▸ hw.2 r, fun ha => ⟨ORA.inc_unit, fun s => ?_⟩⟩
  by_cases hs : s = r
  · subst hs; rw [point_snd_self]; exact ha
  · rw [point_snd_of_ne hs]; exact ORA.inc_unit

/-- Ghost state of rank `r` is invisible below any rank `r'` that is not above `r`. -/
theorem proj_point_of_not_lt (hr : ¬r < r') (a : GF (Carrier B GF r)) :
    proj r' (point r a) = unit :=
  Prod.ext rfl (funext fun s => point_snd_of_ne (fun (e : s.1 = r) => hr (e ▸ s.2)) a)

/-- The world with base `b` and no ghost state. -/
def base (b : B) : World I B GF := (b, unit)

variable {b b₁ b₂ : B}

/-- Base worlds compose as their bases do. -/
theorem base_op (b₁ b₂ : B) : (base b₁ • base b₂ : World I B GF) = base (b₁ • b₂) :=
  Prod.ext rfl ORA.unit_left_id

theorem base_unit : (base unit : World I B GF) = unit := rfl

theorem base_core (b : B) : core (base b : World I B GF) = base (core b) := by
  rw [core_eq]
  refine Prod.ext rfl (funext fun r => ?_)
  exact (core_unit : core (unit : GF (Carrier B GF r)) = unit)

/-- A base world is valid exactly when its base is. -/
theorem base_valid_iff : ✓ (base b : World I B GF) ↔ ✓ b :=
  ⟨fun hv => hv.1, fun hb => ⟨hb, ORA.unit_valid⟩⟩

theorem base_validN_iff : ✓{n} (base b : World I B GF) ↔ ✓{n} b :=
  ⟨fun hv => hv.1, fun hb => ⟨hb, ORA.unit_valid.validN⟩⟩

theorem base_mono (hb : b₁ ≼ b₂) : (base b₁ : World I B GF) ≼ base b₂ := by
  obtain ⟨z, rfl⟩ := hb
  exact ⟨base z, (base_op b₁ z).symm⟩

/-- A world contains a base world exactly when its base contains the base. -/
theorem base_inc_iff {w : World I B GF} : base b ≼ w ↔ b ≼ w.1 := by
  rw [inc_iff]
  exact ⟨fun hw => hw.1, fun hb => ⟨hb, fun _ => ORA.inc_unit⟩⟩

omit [UCMRA B] in
/-- The base is visible below every rank. -/
theorem proj_base (r : I) (b : B) : proj r (base b : World I B GF) = (b, unit) := rfl

theorem sect_base (r : I) (b : B) : sect r ((b, unit) : Hlt B GF r) = base b := by
  rw [sect_eq_glue]
  refine Prod.ext rfl (funext fun s => ?_)
  by_cases hs : s < r
  · rw [glue_snd_of_lt _ _ hs]; rfl
  · rw [glue_snd_of_not_lt _ _ hs]; rfl

/-- A world is its base composed with its ghost state. -/
theorem base_op_ghost (w : World I B GF) : base w.1 • ghost w.2 = w :=
  Prod.ext ORA.unit_right_id ORA.unit_left_id

end World

end Algebra

end NoStepIndex

end

end

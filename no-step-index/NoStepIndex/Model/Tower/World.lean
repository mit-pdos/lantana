import NoStepIndex.Model.Tower.Rank
import NoStepIndex.Model.Algebra.Cell

/-! # The tower of worlds

Fix a rank order `I : Type u`, a base algebra `B : Type v` (first-order ghost state and the
physical state) and a type constructor `U : Type (max u v) → Type (max u v)` of application labels.
By well-founded recursion on the rank `r`,

    Hlt r     = B × ((s : {s // s < r}) → Name → Cell (Carrier s ⊕ U (Carrier s)))
    Carrier r = Hlt r → Prop                                  predicates on the world below r
    World     = B × ((r : I) → Name → Cell (Carrier r ⊕ U (Carrier r)))

A carrier is a type of RAW predicates on the world below its rank, so the recursion needs no
algebra structure: `Carrier` is the only definition by recursion on ranks (`WellFounded.fix`),
sealed by the casts `toPred` and `ofPred`. The labels of rank `r` are
`LabelAt r = Carrier r ⊕ U (Carrier r)`: a native predicate, or an application label, which may
itself carry raw predicates of rank `r` (`U X` is any type built from `X`, such as `X`, `V → X` or
`List X`; note 2, §3: "a set `K` of labels including any permitted lower-level semantic
parameters"). The recursion is still on the rank alone, so `U` needs no structure (no functor
laws, no positivity). The ranks below `r` form the subtype `{s // s < r}` (the discrete-function
algebra of Iris-Lean wants a domain in `Type`, not a function over a proof of `s < r`).

In Lean the names are `Carrier B U r`, `LabelAt B U r`, `Hlt B U r` and `World I B U`: the rank
type is implicit where a rank determines it, explicit in `World`, where nothing else does.

The ranks and the base need not share a universe: the carriers, the labels and the worlds live in
`Type (max u v)`, and so do the arguments of `U`. The ordinals `Ordinals.Ordinal.{0} : Type 1`
are thus ranks over a base in `Type`, such as the HeapLang heap of `Model/Heap/HeapTower.lean`.

`Hlt B U r` and `World I B U` are reducible products, so they are discrete unital resource
algebras by instance search (the instance for discrete functions, `instORADiscreteFun`, is given
here). The maps between them:

* `proj r : World → Hlt r` forgets the registries of the ranks not below `r`;
* `sect r : Hlt r → World` fills them with units;
* `glue r h w` takes the base and the ranks below `r` from `h`, the other ranks from `w`;

and the point elements `World.cell r i x` and `World.base b`. All of them commute with the
algebra operations (composition, unit, core, validity, both orders). -/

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

/-- Local names of invariants, at each rank. -/
abbrev Name := Nat

/-! ## Carriers -/

section Carrier

variable {I : Type u} [Rank I] (B : Type v) (U : Type (max u v) → Type (max u v))

/-- The world strictly below `r`, given the carriers `A s` of the ranks `s < r`: the base, and
for every rank below `r` a registry of cells whose labels are `A s ⊕ U (A s)`. -/
abbrev Below (r : I) (A : (s : I) → s < r → Type (max u v)) : Type (max u v) :=
  B × ((s : {s : I // s < r}) → Name → Cell (A s.1 s.2 ⊕ U (A s.1 s.2)))

/-- The carrier of rank `r`: the predicates on the world below `r`. This is the only definition
by recursion on ranks; nothing outside this section unfolds it. -/
def Carrier : I → Type (max u v) :=
  Rank.lt_wf.fix (C := fun _ => Type (max u v)) fun r A => Below B U r A → Prop

/-- The world below `r`. -/
abbrev Hlt (r : I) : Type (max u v) := Below B U r fun s _ => Carrier B U s

/-- The unfolding of a carrier. -/
theorem carrier_eq (r : I) : Carrier B U r = (Hlt B U r → Prop) :=
  Rank.lt_wf.fix_eq _ r

/-- The labels of rank `r`: a native label (a raw predicate on the world below `r`) or an
application label, which may carry raw predicates on the world below `r`. -/
abbrev LabelAt (r : I) : Type (max u v) := Carrier B U r ⊕ U (Carrier B U r)

variable {B U}

/-- A carrier element as the predicate it stands for. -/
def toPred {r : I} (q : Carrier B U r) : Hlt B U r → Prop := cast (carrier_eq B U r) q

/-- A predicate on the world below `r` as an element of the carrier of rank `r`. -/
def ofPred {r : I} (p : Hlt B U r → Prop) : Carrier B U r := cast (carrier_eq B U r).symm p

@[simp] theorem toPred_ofPred {r : I} (p : Hlt B U r → Prop) : toPred (ofPred p) = p := by
  simp [toPred, ofPred]

@[simp] theorem ofPred_toPred {r : I} (q : Carrier B U r) : ofPred (toPred q) = q := by
  simp [toPred, ofPred]

theorem toPred_injective {r : I} {q q' : Carrier B U r} (h : toPred q = toPred q') : q = q' := by
  rw [← ofPred_toPred q, h, ofPred_toPred]

theorem ofPred_injective {r : I} {p p' : Hlt B U r → Prop} (h : ofPred p = ofPred p') :
    p = p' := by
  rw [← toPred_ofPred p, h, toPred_ofPred]

variable (I B U) in
/-- The full world: the base, and a registry at every rank. -/
abbrev World : Type (max u v) := B × ((r : I) → Name → Cell (LabelAt B U r))

end Carrier

/-! ## Projection and gluing -/

section Maps

variable {I : Type u} [Rank I] {B : Type v} {U : Type (max u v) → Type (max u v)}

/-- The world below `r` of a world: forget the registries of the ranks not below `r`. -/
def proj (r : I) (w : World I B U) : Hlt B U r := (w.1, fun s => w.2 s.1)

open Classical in
/-- Glue a world below `r` onto a world: the base and the registries of the ranks below `r` are
those of `h`, the registries of the other ranks those of `w`. -/
def glue (r : I) (h : Hlt B U r) (w : World I B U) : World I B U :=
  (h.1, fun s => if hs : s < r then h.2 ⟨s, hs⟩ else w.2 s)

variable {r r' : I} {w w' : World I B U}

@[simp] theorem proj_fst (r : I) (w : World I B U) : (proj r w).1 = w.1 := rfl

@[simp] theorem proj_snd (r : I) (w : World I B U) (s : {s : I // s < r}) :
    (proj r w).2 s = w.2 s.1 := rfl

@[simp] theorem glue_fst (r : I) (h : Hlt B U r) (w : World I B U) : (glue r h w).1 = h.1 := rfl

theorem glue_snd_of_lt (h : Hlt B U r) (w : World I B U) {s : I} (hs : s < r) :
    (glue r h w).2 s = h.2 ⟨s, hs⟩ := dite_eq_left hs

theorem glue_snd_of_not_lt (h : Hlt B U r) (w : World I B U) {s : I} (hs : ¬s < r) :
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
theorem glue_proj (r : I) (w : World I B U) : glue r (proj r w) w = w := by
  refine Prod.ext rfl (funext fun s => ?_)
  by_cases hs : s < r
  · rw [glue_snd_of_lt _ _ hs]; rfl
  · rw [glue_snd_of_not_lt _ _ hs]

/-- The projection of a glued world is its lower part. -/
theorem proj_glue (r : I) (h : Hlt B U r) (w : World I B U) : proj r (glue r h w) = h :=
  Prod.ext rfl (funext fun s => glue_snd_of_lt h w s.2)

/-- Gluing twice: the inner lower part is overwritten. -/
theorem glue_glue (r : I) (h h' : Hlt B U r) (w : World I B U) :
    glue r h (glue r h' w) = glue r h w := by
  refine Prod.ext rfl (funext fun s => ?_)
  by_cases hs : s < r
  · rw [glue_snd_of_lt _ _ hs, glue_snd_of_lt _ _ hs]
  · rw [glue_snd_of_not_lt _ _ hs, glue_snd_of_not_lt _ _ hs, glue_snd_of_not_lt _ _ hs]

end Maps

/-! ## The algebra of worlds -/

section Algebra

variable {I : Type u} [Rank I] {B : Type v} [UCMRA B] {U : Type (max u v) → Type (max u v)}

example (r : I) : UCMRA (Hlt B U r) := inferInstance
example : UCMRA (World I B U) := inferInstance
example [ORA.Discrete B] (r : I) : ORA.Discrete (Hlt B U r) := inferInstance
example [ORA.Discrete B] : ORA.Discrete (World I B U) := inferInstance

namespace World

variable {w w₁ w₂ : World I B U} {n : SI}

theorem op_fst (w₁ w₂ : World I B U) : (w₁ • w₂).1 = w₁.1 • w₂.1 := rfl

theorem op_snd (w₁ w₂ : World I B U) (r : I) : (w₁ • w₂).2 r = w₁.2 r • w₂.2 r := rfl

theorem op_apply (w₁ w₂ : World I B U) (r : I) (i : Name) :
    (w₁ • w₂).2 r i = w₁.2 r i • w₂.2 r i := rfl

theorem unit_fst : (unit : World I B U).1 = unit := rfl

theorem unit_snd (r : I) : (unit : World I B U).2 r = unit := rfl

theorem unit_apply (r : I) (i : Name) : (unit : World I B U).2 r i = unit := rfl

theorem core_eq (w : World I B U) : core w = (core w.1, fun r => core (w.2 r)) :=
  Prod.mk_core w.1 w.2

theorem core_fst (w : World I B U) : (core w).1 = core w.1 := by rw [core_eq]

theorem core_snd (w : World I B U) (r : I) : (core w).2 r = core (w.2 r) := by rw [core_eq]

theorem core_apply (w : World I B U) (r : I) (i : Name) : (core w).2 r i = core (w.2 r i) := by
  rw [core_eq]; rfl

theorem pcore_eq (w : World I B U) : pcore w = some (core w) := ORA.pcore_eq_core w

/-- Validity of a world is componentwise. -/
theorem valid_iff : ✓ w ↔ ✓ w.1 ∧ ∀ r i, ✓ w.2 r i := .rfl

theorem validN_iff : ✓{n} w ↔ ✓{n} w.1 ∧ ∀ r i, ✓{n} w.2 r i := .rfl

/-- The order of worlds is componentwise. -/
theorem ord_iff : w₁ ≼ₒ w₂ ↔ w₁.1 ≼ₒ w₂.1 ∧ ∀ r i, w₁.2 r i ≼ₒ w₂.2 r i := .rfl

/-- The extension inclusion of worlds is componentwise. -/
theorem inc_iff : w₁ ≼ w₂ ↔ w₁.1 ≼ w₂.1 ∧ ∀ r i, w₁.2 r i ≼ w₂.2 r i := by
  rw [Prod.inc_def, DiscreteFun.inc_iff]
  simp only [DiscreteFun.inc_iff]

open ORA in
/-- The unit is below every world. -/
theorem unit_ord (w : World I B U) : (unit : World I B U) ≼ₒ w := IncOrd.inc_ord inc_unit

end World

namespace Hlt

variable {r : I} {h h₁ h₂ : Hlt B U r} {n : SI}

theorem op_fst (h₁ h₂ : Hlt B U r) : (h₁ • h₂).1 = h₁.1 • h₂.1 := rfl

theorem op_snd (h₁ h₂ : Hlt B U r) (s : {s : I // s < r}) : (h₁ • h₂).2 s = h₁.2 s • h₂.2 s :=
  rfl

theorem op_apply (h₁ h₂ : Hlt B U r) (s : {s : I // s < r}) (i : Name) :
    (h₁ • h₂).2 s i = h₁.2 s i • h₂.2 s i := rfl

theorem unit_fst : (unit : Hlt B U r).1 = unit := rfl

theorem unit_snd (s : {s : I // s < r}) : (unit : Hlt B U r).2 s = unit := rfl

theorem core_eq (h : Hlt B U r) : core h = (core h.1, fun s => core (h.2 s)) :=
  Prod.mk_core h.1 h.2

theorem core_fst (h : Hlt B U r) : (core h).1 = core h.1 := by rw [core_eq]

theorem core_snd (h : Hlt B U r) (s : {s : I // s < r}) : (core h).2 s = core (h.2 s) := by
  rw [core_eq]

/-- Validity of a world below `r` is componentwise. -/
theorem valid_iff : ✓ h ↔ ✓ h.1 ∧ ∀ s i, ✓ h.2 s i := .rfl

theorem validN_iff : ✓{n} h ↔ ✓{n} h.1 ∧ ∀ s i, ✓{n} h.2 s i := .rfl

/-- The order of worlds below `r` is componentwise. -/
theorem ord_iff : h₁ ≼ₒ h₂ ↔ h₁.1 ≼ₒ h₂.1 ∧ ∀ s i, h₁.2 s i ≼ₒ h₂.2 s i := .rfl

/-- The extension inclusion of worlds below `r` is componentwise. -/
theorem inc_iff : h₁ ≼ h₂ ↔ h₁.1 ≼ h₂.1 ∧ ∀ s i, h₁.2 s i ≼ h₂.2 s i := by
  rw [Prod.inc_def, DiscreteFun.inc_iff]
  simp only [DiscreteFun.inc_iff]

end Hlt

/-! ## Projection, section and gluing in the algebra -/

/-- The world of a world below `r`: the registries of the ranks not below `r` are units. -/
def sect (r : I) (h : Hlt B U r) : World I B U := glue r h unit

variable {r r' : I} {w w' w₁ w₂ : World I B U} {h h₁ h₂ : Hlt B U r} {n : SI}

/-- The section is gluing onto the unit world. -/
theorem sect_eq_glue (r : I) (h : Hlt B U r) : sect r h = glue r h unit := rfl

/-! ### Projection -/

/-- Projection commutes with composition. -/
theorem proj_op (r : I) (w₁ w₂ : World I B U) : proj r (w₁ • w₂) = proj r w₁ • proj r w₂ := rfl

/-- Projection preserves the unit. -/
theorem proj_unit (r : I) : proj r (unit : World I B U) = unit := rfl

/-- Projection commutes with the core. -/
theorem proj_core (r : I) (w : World I B U) : proj r (core w) = core (proj r w) := by
  rw [Hlt.core_eq]
  exact Prod.ext (World.core_fst w) (funext fun s => World.core_snd w s.1)

/-- Projection commutes with the partial core. -/
theorem proj_pcore (r : I) (w : World I B U) : pcore (proj r w) = (pcore w).map (proj r) := by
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
theorem glue_op (r : I) (h₁ h₂ : Hlt B U r) (w₁ w₂ : World I B U) :
    glue r (h₁ • h₂) (w₁ • w₂) = glue r h₁ w₁ • glue r h₂ w₂ := by
  refine Prod.ext rfl (funext fun s => ?_)
  show (glue r (h₁ • h₂) (w₁ • w₂)).2 s = (glue r h₁ w₁).2 s • (glue r h₂ w₂).2 s
  by_cases hs : s < r
  · rw [glue_snd_of_lt _ _ hs, glue_snd_of_lt _ _ hs, glue_snd_of_lt _ _ hs]; rfl
  · rw [glue_snd_of_not_lt _ _ hs, glue_snd_of_not_lt _ _ hs, glue_snd_of_not_lt _ _ hs]; rfl

/-- Gluing units gives the unit. -/
theorem glue_unit (r : I) : glue r (unit : Hlt B U r) (unit : World I B U) = unit := by
  rw [← proj_unit r, glue_proj]

/-- Gluing commutes with the core. -/
theorem glue_core (r : I) (h : Hlt B U r) (w : World I B U) :
    glue r (core h) (core w) = core (glue r h w) := by
  rw [World.core_eq w, World.core_eq (glue r h w), Hlt.core_eq]
  refine Prod.ext rfl (funext fun s => ?_)
  dsimp only
  by_cases hs : s < r
  · rw [glue_snd_of_lt _ _ hs, glue_snd_of_lt _ _ hs]
  · rw [glue_snd_of_not_lt _ _ hs, glue_snd_of_not_lt _ _ hs]

/-- A glued world is valid exactly when its lower part is, and so are the registries it takes
from the upper world. -/
theorem glue_valid_iff :
    ✓ glue r h w ↔ ✓ h ∧ ∀ s, ¬s < r → ∀ i, ✓ w.2 s i := by
  refine ⟨fun hv => ⟨?_, fun s hs i => ?_⟩, fun ⟨hh, hw⟩ => ⟨hh.1, fun s => ?_⟩⟩
  · rw [← proj_glue r h w]; exact proj_valid hv
  · have := hv.2 s i; rwa [glue_snd_of_not_lt _ _ hs] at this
  · by_cases hs : s < r
    · rw [glue_snd_of_lt _ _ hs]; exact hh.2 _
    · rw [glue_snd_of_not_lt _ _ hs]; exact hw s hs

theorem glue_validN_iff :
    ✓{n} glue r h w ↔ ✓{n} h ∧ ∀ s, ¬s < r → ∀ i, ✓{n} w.2 s i := by
  refine ⟨fun hv => ⟨?_, fun s hs i => ?_⟩, fun ⟨hh, hw⟩ => ⟨hh.1, fun s => ?_⟩⟩
  · rw [← proj_glue r h w]; exact proj_validN hv
  · have := hv.2 s i; rwa [glue_snd_of_not_lt _ _ hs] at this
  · by_cases hs : s < r
    · rw [glue_snd_of_lt _ _ hs]; exact hh.2 _
    · rw [glue_snd_of_not_lt _ _ hs]; exact hw s hs

/-- Gluing valid worlds gives a valid world. -/
theorem glue_valid (hh : ✓ h) (hw : ✓ w) : ✓ glue r h w :=
  glue_valid_iff.mpr ⟨hh, fun s _ i => hw.2 s i⟩

theorem glue_validN (hh : ✓{n} h) (hw : ✓{n} w) : ✓{n} glue r h w :=
  glue_validN_iff.mpr ⟨hh, fun s _ i => hw.2 s i⟩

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
theorem op_sect (r : I) (w : World I B U) (h : Hlt B U r) :
    w • sect r h = glue r (proj r w • h) w := by
  conv => lhs; rw [← glue_proj r w]
  rw [sect_eq_glue, ← glue_op, ORA.unit_right_id]

/-! ### Section -/

/-- The section is a right inverse of the projection. -/
theorem proj_sect (r : I) (h : Hlt B U r) : proj r (sect r h) = h := proj_glue r h unit

/-- A world and the section of its projection lie in the same fibre. -/
theorem proj_sect_proj (r : I) (w : World I B U) : proj r (sect r (proj r w)) = proj r w :=
  proj_sect r (proj r w)

/-- The section commutes with composition. -/
theorem sect_op (r : I) (h₁ h₂ : Hlt B U r) : sect r (h₁ • h₂) = sect r h₁ • sect r h₂ := by
  rw [sect_eq_glue, sect_eq_glue, sect_eq_glue, ← glue_op, ORA.unit_left_id]

/-- The section preserves the unit. -/
theorem sect_unit (r : I) : sect r (unit : Hlt B U r) = (unit : World I B U) := glue_unit r

/-- The section commutes with the core. -/
theorem sect_core (r : I) (h : Hlt B U r) : sect r (core h) = core (sect r h) := by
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

/-- The world with the unit base and the given registries. -/
def ofRegs (f : (r : I) → Name → Cell (LabelAt B U r)) : World I B U := (unit, f)

theorem ofRegs_op (f g : (r : I) → Name → Cell (LabelAt B U r)) :
    ofRegs f • ofRegs g = ofRegs (f • g) := Prod.ext ORA.unit_left_id rfl

theorem ofRegs_valid_iff {f : (r : I) → Name → Cell (LabelAt B U r)} :
    ✓ ofRegs f ↔ ∀ r i, ✓ f r i := ⟨fun hv => hv.2, fun hf => ⟨ORA.unit_valid, hf⟩⟩

open Classical in
/-- The world that is the unit everywhere except at the cell of name `i` of rank `r`, which is
`x`. -/
def cell (r : I) (i : Name) (x : Cell (LabelAt B U r)) : World I B U :=
  ofRegs fun s j => if e : r = s then (if j = i then e ▸ x else unit) else unit

variable {i j : Name} {x y : Cell (LabelAt B U r)}

theorem cell_fst (r : I) (i : Name) (x : Cell (LabelAt B U r)) :
    (cell r i x).1 = unit := rfl

@[simp] theorem cell_apply_self (r : I) (i : Name) (x : Cell (LabelAt B U r)) :
    (cell r i x).2 r i = x := by
  simp [cell, ofRegs]

theorem cell_snd_of_ne {s : I} (hs : s ≠ r) (x : Cell (LabelAt B U r)) :
    (cell r i x).2 s = unit :=
  funext fun _ => dite_eq_right fun e => hs e.symm

theorem cell_apply_of_ne (s : I) (hj : j ≠ i) (x : Cell (LabelAt B U r)) :
    (cell r i x).2 s j = unit := by
  simp [cell, ofRegs, hj]

/-- The cells of one name compose. -/
theorem cell_op (r : I) (i : Name) (x y : Cell (LabelAt B U r)) :
    cell r i x • cell r i y = cell r i (x • y) := by
  refine Prod.ext ORA.unit_left_id (funext fun s => funext fun j => ?_)
  show (cell r i x).2 s j • (cell r i y).2 s j = (cell r i (x • y)).2 s j
  by_cases hs : s = r
  · subst hs
    by_cases hj : j = i
    · subst hj; simp only [cell_apply_self]
    · rw [cell_apply_of_ne _ hj, cell_apply_of_ne _ hj, cell_apply_of_ne _ hj, ORA.unit_left_id]
  · rw [cell_snd_of_ne hs, cell_snd_of_ne hs, cell_snd_of_ne hs]
    exact ORA.unit_left_id

theorem cell_unit (r : I) (i : Name) : cell r i (unit : Cell (LabelAt B U r)) = unit := by
  refine Prod.ext rfl (funext fun s => funext fun j => ?_)
  by_cases hs : s = r
  · subst hs
    by_cases hj : j = i
    · subst hj; rw [cell_apply_self]; rfl
    · rw [cell_apply_of_ne _ hj]; rfl
  · rw [cell_snd_of_ne hs]; rfl

/-- The core of a point world is the point world of the core. -/
theorem cell_core (r : I) (i : Name) (x : Cell (LabelAt B U r)) :
    core (cell r i x) = cell r i (core x) := by
  rw [core_eq]
  refine Prod.ext core_unit (funext fun s => funext fun j => ?_)
  show core ((cell r i x).2 s j) = (cell r i (core x)).2 s j
  by_cases hs : s = r
  · subst hs
    by_cases hj : j = i
    · subst hj; simp only [cell_apply_self]
    · rw [cell_apply_of_ne _ hj, cell_apply_of_ne _ hj]; exact core_unit
  · rw [cell_snd_of_ne hs, cell_snd_of_ne hs]; exact core_unit

/-- A point world is valid exactly when its cell is. -/
theorem cell_valid_iff : ✓ cell r i x ↔ ✓ x := by
  refine ⟨fun hv => cell_apply_self r i x ▸ hv.2 r i, fun hx => ⟨ORA.unit_valid, fun s j => ?_⟩⟩
  by_cases hs : s = r
  · subst hs
    by_cases hj : j = i
    · subst hj; rw [cell_apply_self]; exact hx
    · rw [cell_apply_of_ne _ hj]; exact ORA.unit_valid
  · rw [cell_snd_of_ne hs]; exact ORA.unit_valid

theorem cell_validN_iff : ✓{n} cell r i x ↔ ✓{n} x := by
  refine ⟨fun hv => cell_apply_self r i x ▸ hv.2 r i,
    fun hx => ⟨ORA.unit_valid.validN, fun s j => ?_⟩⟩
  by_cases hs : s = r
  · subst hs
    by_cases hj : j = i
    · subst hj; rw [cell_apply_self]; exact hx
    · rw [cell_apply_of_ne _ hj]; exact ORA.unit_valid.validN
  · rw [cell_snd_of_ne hs]; exact ORA.unit_valid.validN

theorem cell_mono (hxy : x ≼ y) : cell r i x ≼ cell r i y := by
  obtain ⟨z, rfl⟩ := hxy
  exact ⟨cell r i z, (cell_op r i x z).symm⟩

/-- A world contains a point world exactly when its cell contains the point. -/
theorem cell_inc_iff {w : World I B U} : cell r i x ≼ w ↔ x ≼ w.2 r i := by
  rw [inc_iff]
  refine ⟨fun hw => cell_apply_self r i x ▸ hw.2 r i, fun hx => ⟨ORA.inc_unit, fun s j => ?_⟩⟩
  by_cases hs : s = r
  · subst hs
    by_cases hj : j = i
    · subst hj; rw [cell_apply_self]; exact hx
    · rw [cell_apply_of_ne _ hj]; exact ORA.inc_unit
  · rw [cell_snd_of_ne hs]; exact ORA.inc_unit

/-- A cell of rank `r` is invisible below any rank `r'` that is not above `r`. -/
theorem proj_cell_of_not_lt (hr : ¬r < r') (i : Name) (x : Cell (LabelAt B U r)) :
    proj r' (cell r i x) = unit :=
  Prod.ext rfl (funext fun s => cell_snd_of_ne (fun (e : s.1 = r) => hr (e ▸ s.2)) x)

/-- The world with base `b` and unit registries. -/
def base (b : B) : World I B U := (b, unit)

variable {b b₁ b₂ : B}

/-- Base worlds compose as their bases do. -/
theorem base_op (b₁ b₂ : B) : (base b₁ • base b₂ : World I B U) = base (b₁ • b₂) :=
  Prod.ext rfl ORA.unit_left_id

theorem base_unit : (base unit : World I B U) = unit := rfl

theorem base_core (b : B) : core (base b : World I B U) = base (core b) := by
  rw [core_eq]
  refine Prod.ext rfl (funext fun r => ?_)
  exact (core_unit : core (unit : Name → Cell (LabelAt B U r)) = unit)

/-- A base world is valid exactly when its base is. -/
theorem base_valid_iff : ✓ (base b : World I B U) ↔ ✓ b :=
  ⟨fun hv => hv.1, fun hb => ⟨hb, ORA.unit_valid⟩⟩

theorem base_validN_iff : ✓{n} (base b : World I B U) ↔ ✓{n} b :=
  ⟨fun hv => hv.1, fun hb => ⟨hb, ORA.unit_valid.validN⟩⟩

theorem base_mono (hb : b₁ ≼ b₂) : (base b₁ : World I B U) ≼ base b₂ := by
  obtain ⟨z, rfl⟩ := hb
  exact ⟨base z, (base_op b₁ z).symm⟩

/-- A world contains a base world exactly when its base contains the base. -/
theorem base_inc_iff {w : World I B U} : base b ≼ w ↔ b ≼ w.1 := by
  rw [inc_iff]
  exact ⟨fun hw => hw.1, fun hb => ⟨hb, fun _ _ => ORA.inc_unit⟩⟩

omit [UCMRA B] in
/-- The base is visible below every rank. -/
theorem proj_base (r : I) (b : B) : proj r (base b : World I B U) = (b, unit) := rfl

theorem sect_base (r : I) (b : B) : sect r ((b, unit) : Hlt B U r) = base b := by
  rw [sect_eq_glue]
  refine Prod.ext rfl (funext fun s => ?_)
  by_cases hs : s < r
  · rw [glue_snd_of_lt _ _ hs]; rfl
  · rw [glue_snd_of_not_lt _ _ hs]; rfl

/-- A world is its base composed with its registries. -/
theorem base_op_ofRegs (w : World I B U) : base w.1 • ofRegs w.2 = w :=
  Prod.ext ORA.unit_right_id ORA.unit_left_id

end World

end Algebra

end NoStepIndex

end

module

public import NoStepIndex.Model.Tower.Rank
public import NoStepIndex.Model.Logic.Pred
public import Iris.Algebra.CMRA
public import Iris.Algebra.Updates

/-! # The tower of worlds

Fix a rank order `I`, a base algebra `B` (first-order ghost state and the physical state) and a
constructor `GF` of resource algebras, the higher-order ghost state. By well-founded recursion on
the rank `r`,

    WorldBelow r = B × ((s : {s // s < r}) → GF (Carrier s))
    Carrier r    = Pred (WorldBelow r)   carrier predicates: predicates on the world below r
    World        = B × ((r : I) → GF (Carrier r))

The recursion uses the algebra on `B` and on each `GF X`. The argument `X` is only a type. No
functor or positivity law on `GF` is needed. Only `Carrier` recurses on ranks, and the casts
`toPred` and `ofPred` expose its equation. `WorldBelow B GF r` and `World I B GF` are unital
resource algebras by instance search. `proj r` forgets the ghost state of the ranks not below `r`,
`sect r` fills it with units, and `glue r u w` takes the base and the ranks below `r` from `u` and
the others from `w`. A world is built from a base (`World.base`), from ghost state at every rank
(`World.ghost`) and from ghost state at one rank (`World.point`). The laws of all of these relate
them to composition, the core, validity and `≼ₒ` (`docs/two-foundations.md` §2).

The base holds the state that no stored proposition mentions, such as the heap: it lies below
every rank, the least included, so owning it fits at every rank, while ghost state of rank `r`
fits only above `r` (`not_fits_ownIn`). Over a trivial base, what fits at the least rank is
constant on valid worlds. -/

@[expose] public noncomputable section

namespace NoStepIndex
open Iris
open ORA (core pcore unit)

universe u v

theorem core_unit {α : Type _} [UORA α] : core (unit : α) = unit := ORA.core_eqv_self _

/-! ## Carriers -/

section Carrier

variable {I : Type u} [Rank I] (B : Type v) (GF : Type (max u v) → Type (max u v))

/-- The world strictly below `r`, given the carriers `A s` of the ranks `s < r`: the base, and
for every rank below `r` the ghost state `GF` at the carrier of that rank. -/
abbrev PiBelow (r : I) (A : (s : I) → s < r → Type (max u v)) : Type (max u v) :=
  B × ((s : {s : I // s < r}) → GF (A s.1 s.2))

variable [UCMRA B] [∀ X, UCMRA (GF X)]

/-- The carrier of rank `r`: the predicates on the world below `r`. This is the only definition
by recursion on ranks; nothing outside this section unfolds it. -/
def Carrier : I → Type (max u v) :=
  Rank.lt_wf.fix (C := fun _ => Type (max u v)) fun r A => Pred (PiBelow B GF r A)

/-- The world below `r`. -/
abbrev WorldBelow (r : I) : Type (max u v) := PiBelow B GF r fun s _ => Carrier B GF s

theorem carrier_eq (r : I) : Carrier B GF r = Pred (WorldBelow B GF r) :=
  Rank.lt_wf.fix_eq _ r

variable {B GF}

/-- A carrier predicate as a predicate on the world below `r`. -/
def toPred {r : I} (p : Carrier B GF r) : Pred (WorldBelow B GF r) := cast (carrier_eq B GF r) p

/-- A predicate on the world below `r` as a carrier predicate of rank `r`. -/
def ofPred {r : I} (p : Pred (WorldBelow B GF r)) : Carrier B GF r :=
  cast (carrier_eq B GF r).symm p

@[simp] theorem toPred_ofPred {r : I} (p : Pred (WorldBelow B GF r)) : toPred (ofPred p) = p := by
  simp [toPred, ofPred]

@[simp] theorem ofPred_toPred {r : I} (p : Carrier B GF r) : ofPred (toPred p) = p := by
  simp [toPred, ofPred]

variable (I B GF) in
/-- The full world: the base, and the ghost state of every rank. -/
abbrev World : Type (max u v) := B × ((r : I) → GF (Carrier B GF r))

end Carrier

/-! ## Projection and gluing -/

section Maps

variable {I : Type u} [Rank I] {B : Type v} [UCMRA B] {GF : Type (max u v) → Type (max u v)}
  [∀ X, UCMRA (GF X)]

/-- The world below `r` of a world: forget the ghost state of the ranks not below `r`. -/
def proj (r : I) (w : World I B GF) : WorldBelow B GF r := (w.1, fun s => w.2 s.1)

open Classical in
/-- Glue a world below `r` onto a world: the base and the ghost state of the ranks below `r` are
those of `u`, the ghost state of the other ranks that of `w`. -/
def glue (r : I) (u : WorldBelow B GF r) (w : World I B GF) : World I B GF :=
  (u.1, fun s => if hs : s < r then u.2 ⟨s, hs⟩ else w.2 s)

variable {r r' : I} {w w' : World I B GF}

@[simp] theorem proj_snd (r : I) (w : World I B GF) (s : {s : I // s < r}) :
    (proj r w).2 s = w.2 s.1 := rfl

theorem glue_snd_of_lt (u : WorldBelow B GF r) (w : World I B GF) {s : I} (hs : s < r) :
    (glue r u w).2 s = u.2 ⟨s, hs⟩ := dite_eq_left hs

theorem glue_snd_of_not_lt (u : WorldBelow B GF r) (w : World I B GF) {s : I} (hs : ¬s < r) :
    (glue r u w).2 s = w.2 s := dite_eq_right hs

theorem proj_eq_proj_iff :
    proj r w = proj r w' ↔ w.1 = w'.1 ∧ ∀ s, s < r → w.2 s = w'.2 s := by
  constructor
  · intro e
    have e₁ := congrArg Prod.fst e
    have e₂ := congrArg Prod.snd e
    exact ⟨e₁, fun s hs => congrFun e₂ ⟨s, hs⟩⟩
  · intro ⟨e₁, e₂⟩
    exact Prod.ext e₁ (funext fun s => e₂ s.1 s.2)

theorem proj_eq_of_le (hr : r ≤ r') (e : proj r' w = proj r' w') : proj r w = proj r w' := by
  rw [proj_eq_proj_iff] at e ⊢
  exact ⟨e.1, fun s hs => e.2 s (Std.lt_of_lt_of_le hs hr)⟩

theorem glue_proj (r : I) (w : World I B GF) : glue r (proj r w) w = w := by
  refine Prod.ext rfl (funext fun s => ?_)
  by_cases hs : s < r
  · rw [glue_snd_of_lt _ _ hs]; rfl
  · rw [glue_snd_of_not_lt _ _ hs]

theorem proj_glue (r : I) (u : WorldBelow B GF r) (w : World I B GF) : proj r (glue r u w) = u :=
  Prod.ext rfl (funext fun s => glue_snd_of_lt u w s.2)

end Maps

/-! ## The algebra of worlds -/

section Algebra

variable {I : Type u} [Rank I] {B : Type v} [UCMRA B] {GF : Type (max u v) → Type (max u v)}
  [∀ X, UCMRA (GF X)]

namespace World

variable {w₁ w₂ : World I B GF}

theorem op_snd (w₁ w₂ : World I B GF) (r : I) : (w₁ • w₂).2 r = w₁.2 r • w₂.2 r := rfl

theorem unit_snd (r : I) : (unit : World I B GF).2 r = unit := rfl

theorem core_eq (w : World I B GF) : core w = (core w.1, fun r => core (w.2 r)) :=
  Prod.mk_core w.1 w.2

theorem core_fst (w : World I B GF) : (core w).1 = core w.1 := by rw [core_eq]

theorem core_snd (w : World I B GF) (r : I) : (core w).2 r = core (w.2 r) := by rw [core_eq]

theorem pcore_eq (w : World I B GF) : pcore w = some (core w) := ORA.pcore_eq_core w

theorem ord_iff : w₁ ≼ₒ w₂ ↔ w₁.1 ≼ₒ w₂.1 ∧ ∀ r, w₁.2 r ≼ₒ w₂.2 r := .rfl

open ORA in
theorem unit_ord (w : World I B GF) : (unit : World I B GF) ≼ₒ w := IncOrd.inc_ord inc_unit

end World

namespace WorldBelow

theorem core_eq {r : I} (u : WorldBelow B GF r) : core u = (core u.1, fun s => core (u.2 s)) :=
  Prod.mk_core u.1 u.2

end WorldBelow

/-! ## Projection, section and gluing in the algebra -/

/-- The world of a world below `r`: the ghost state of the ranks not below `r` is the unit. -/
def sect (r : I) (u : WorldBelow B GF r) : World I B GF := glue r u unit

variable {r r' : I} {w w₁ w₂ : World I B GF} {u u₁ u₂ : WorldBelow B GF r}

theorem sect_eq_glue (r : I) (u : WorldBelow B GF r) : sect r u = glue r u unit := rfl

/-! ### Projection -/

theorem proj_op (r : I) (w₁ w₂ : World I B GF) : proj r (w₁ • w₂) = proj r w₁ • proj r w₂ := rfl

theorem proj_unit (r : I) : proj r (unit : World I B GF) = unit := rfl

theorem proj_core (r : I) (w : World I B GF) : proj r (core w) = core (proj r w) := by
  rw [WorldBelow.core_eq]
  exact Prod.ext (World.core_fst w) (funext fun s => World.core_snd w s.1)

theorem proj_valid : ✓ w → ✓ proj r w := fun hv => ⟨hv.1, fun s => hv.2 s.1⟩

theorem proj_mono_ord : w₁ ≼ₒ w₂ → proj r w₁ ≼ₒ proj r w₂ := fun ho => ⟨ho.1, fun s => ho.2 s.1⟩

/-! ### Gluing -/

theorem glue_op (r : I) (u₁ u₂ : WorldBelow B GF r) (w₁ w₂ : World I B GF) :
    glue r (u₁ • u₂) (w₁ • w₂) = glue r u₁ w₁ • glue r u₂ w₂ := by
  refine Prod.ext rfl (funext fun s => ?_)
  change (glue r (u₁ • u₂) (w₁ • w₂)).2 s = (glue r u₁ w₁).2 s • (glue r u₂ w₂).2 s
  by_cases hs : s < r
  · rw [glue_snd_of_lt _ _ hs, glue_snd_of_lt _ _ hs, glue_snd_of_lt _ _ hs]; rfl
  · rw [glue_snd_of_not_lt _ _ hs, glue_snd_of_not_lt _ _ hs, glue_snd_of_not_lt _ _ hs]; rfl

theorem glue_core (r : I) (u : WorldBelow B GF r) (w : World I B GF) :
    glue r (core u) (core w) = core (glue r u w) := by
  rw [World.core_eq w, World.core_eq (glue r u w), WorldBelow.core_eq]
  refine Prod.ext rfl (funext fun s => ?_)
  dsimp only
  by_cases hs : s < r
  · rw [glue_snd_of_lt _ _ hs, glue_snd_of_lt _ _ hs]
  · rw [glue_snd_of_not_lt _ _ hs, glue_snd_of_not_lt _ _ hs]

theorem glue_valid_iff :
    ✓ glue r u w ↔ ✓ u ∧ ∀ s, ¬s < r → ✓ w.2 s := by
  refine ⟨fun hv => ⟨?_, fun s hs => ?_⟩, fun ⟨hu, hw⟩ => ⟨hu.1, fun s => ?_⟩⟩
  · rw [← proj_glue r u w]; exact proj_valid hv
  · have := hv.2 s; rwa [glue_snd_of_not_lt _ _ hs] at this
  · by_cases hs : s < r
    · rw [glue_snd_of_lt _ _ hs]; exact hu.2 _
    · rw [glue_snd_of_not_lt _ _ hs]; exact hw s hs

theorem glue_valid (hu : ✓ u) (hw : ✓ w) : ✓ glue r u w :=
  glue_valid_iff.mpr ⟨hu, fun s _ => hw.2 s⟩

theorem valid_of_glue_valid (hv : ✓ glue r u w) : ✓ u := (glue_valid_iff.mp hv).1

theorem glue_mono_ord (hu : u₁ ≼ₒ u₂) (hw : w₁ ≼ₒ w₂) : glue r u₁ w₁ ≼ₒ glue r u₂ w₂ := by
  refine ⟨hu.1, fun s => ?_⟩
  by_cases hs : s < r
  · rw [glue_snd_of_lt _ _ hs, glue_snd_of_lt _ _ hs]; exact hu.2 _
  · rw [glue_snd_of_not_lt _ _ hs, glue_snd_of_not_lt _ _ hs]; exact hw.2 s

theorem op_sect (r : I) (w : World I B GF) (u : WorldBelow B GF r) :
    w • sect r u = glue r (proj r w • u) w := by
  conv => lhs; rw [← glue_proj r w]
  rw [sect_eq_glue, ← glue_op, ORA.unit_right_id]

/-! ### Section -/

theorem proj_sect (r : I) (u : WorldBelow B GF r) : proj r (sect r u) = u := proj_glue r u unit

theorem proj_sect_proj (r : I) (w : World I B GF) : proj r (sect r (proj r w)) = proj r w :=
  proj_sect r (proj r w)

theorem sect_core (r : I) (u : WorldBelow B GF r) : sect r (core u) = core (sect r u) := by
  rw [sect_eq_glue, sect_eq_glue, ← glue_core, core_unit]

theorem sect_valid_iff : ✓ sect r u ↔ ✓ u :=
  ⟨valid_of_glue_valid, fun hu => glue_valid hu ORA.unit_valid⟩

theorem sect_valid : ✓ u → ✓ sect r u := sect_valid_iff.mpr

theorem sect_mono_ord (hu : u₁ ≼ₒ u₂) : sect r u₁ ≼ₒ sect r u₂ :=
  glue_mono_ord hu (ORA.ord_refl _)

theorem sect_proj_ord (r : I) (w : World I B GF) : sect r (proj r w) ≼ₒ w := by
  have h := glue_mono_ord (r := r) (ORA.ord_refl (proj r w)) (World.unit_ord w)
  rwa [glue_proj] at h

/-! ## Embeddings

A world is a base and ghost state at every rank: `World.base` and `World.ghost` embed the two, and
every world is the composition of one of each (`World.base_op_ghost`). `World.point` is the ghost
state of one rank. -/

namespace World

/-- The world with base `b` and no ghost state. -/
def base (b : B) : World I B GF := (b, unit)

/-- The world with the unit base and ghost state `f r` at every rank `r`. A library owns the family
of its own algebra through a component (`World.ghostIn`, `Model/Ghost/In.lean`), as the registry
of invariants owns the unregistered cells at every rank (`pend`, `Model/Inv/WSat.lean`). -/
def ghost (f : (r : I) → GF (Carrier B GF r)) : World I B GF := (unit, f)

theorem ghost_op (f g : (r : I) → GF (Carrier B GF r)) :
    ghost f • ghost g = ghost (f • g) := Prod.ext ORA.unit_left_id rfl

theorem ghost_valid_iff {f : (r : I) → GF (Carrier B GF r)} :
    ✓ ghost f ↔ ∀ r, ✓ f r := ⟨fun hv => hv.2, fun hf => ⟨ORA.unit_valid, hf⟩⟩

theorem base_op_ghost (b : B) (f : (r : I) → GF (Carrier B GF r)) :
    base b • ghost f = (b, f) :=
  Prod.ext ORA.unit_right_id (funext fun _ => ORA.unit_left_id)

open Classical in
/-- The world that is the unit everywhere except at the ghost state of rank `r`, which is `a`. -/
def point (r : I) (a : GF (Carrier B GF r)) : World I B GF :=
  ghost fun s => if e : r = s then e ▸ a else unit

variable {a : GF (Carrier B GF r)}

@[simp] theorem point_snd_self (r : I) (a : GF (Carrier B GF r)) : (point r a).2 r = a := by
  simp [point, ghost]

theorem point_snd_of_ne {s : I} (hs : s ≠ r) (a : GF (Carrier B GF r)) :
    (point r a).2 s = unit :=
  dite_eq_right fun e => absurd e.symm hs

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

theorem point_core (r : I) (a : GF (Carrier B GF r)) : core (point r a) = point r (core a) := by
  rw [core_eq]
  refine Prod.ext core_unit (funext fun s => ?_)
  change core ((point r a).2 s) = (point r (core a)).2 s
  by_cases hs : s = r
  · subst hs; simp only [point_snd_self]
  · rw [point_snd_of_ne hs, point_snd_of_ne hs]; exact core_unit

theorem point_valid_iff : ✓ point r a ↔ ✓ a := by
  refine ⟨fun hv => point_snd_self r a ▸ hv.2 r, fun ha => ⟨ORA.unit_valid, fun s => ?_⟩⟩
  by_cases hs : s = r
  · subst hs; rw [point_snd_self]; exact ha
  · rw [point_snd_of_ne hs]; exact ORA.unit_valid

theorem proj_point_of_not_lt (hr : ¬r < r') (a : GF (Carrier B GF r)) :
    proj r' (point r a) = unit :=
  Prod.ext rfl (funext fun s => point_snd_of_ne (fun (e : s.1 = r) => hr (e ▸ s.2)) a)

end World

end Algebra

end NoStepIndex

end

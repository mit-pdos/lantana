/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Iris.Algebra.CMRA
public import Iris.Algebra.Updates

/-! # The heap algebra

`HeapCam Loc Val` is the resource algebra of exclusive points-to assertions with an authority,
for arbitrary types `Loc` of locations and `Val` of values (equality is Leibniz equality; neither
type carries any structure). It is the discrete-function algebra `Loc → HCell Val` of a small
algebra `HCell Val` of one location, built by hand with `CMRA.ofDiscreteTotal`:

* `HCell.empty`, the unit;
* `HCell.auth o`, the authority, which knows the content `o` of the location (`none` is
  unallocated);
* `HCell.frag v`, the exclusive fragment: the location holds `v`;
* `HCell.both o v`, the authority `auth o` composed with the fragment `frag v`; it is valid
  exactly when `o = some v`, so composition needs no equality test on `Val`;
* `HCell.invalid`, every other composition of non-units.

The core is the unit everywhere. Being a unital algebra, `HeapCam Loc Val` is a discrete unital
resource algebra by instance search (the instances of the discrete-function algebra).

The elements of the heap algebra: `HeapCam.auth σ` (the authority of the heap `σ` at every
location) and `HeapCam.frag l v` (the fragment of `l`), and, for the initial resources,
`HeapCam.frags σ ls` (the fragments of the locations of `ls` at their content in `σ`). The laws
are the ones the heap interface needs: lookup (`HeapCam.lookup_of_valid_auth_op_frag`),
exclusivity (`HeapCam.not_valid_frag_op_frag`) and two frame-preserving updates
(`HeapCam.auth_op_frag_update`, `HeapCam.auth_alloc_update`). -/

@[expose] public noncomputable section

namespace NoStepIndex
open Iris

universe u v

/-! ## The algebra of one location -/

/-- The resource of one location holding values in `Val`. -/
inductive HCell (Val : Type v) where
  /-- The unit: no resource. -/
  | empty
  /-- The authority, which knows the content of the location (`none`: unallocated). -/
  | auth (o : Option Val)
  /-- The exclusive fragment: the location holds `v`. -/
  | frag (v : Val)
  /-- The authority `auth o` together with the fragment `frag v`. -/
  | both (o : Option Val) (v : Val)
  /-- The invalid element, absorbing every other composition. -/
  | invalid

namespace HCell

variable {Val : Type v}

/-- Composition: `empty` is the unit, an authority and a fragment compose to `both`, and every
other composition of non-units is invalid. -/
def op : HCell Val → HCell Val → HCell Val
  | empty, x => x
  | x, empty => x
  | auth o, frag v => both o v
  | frag v, auth o => both o v
  | _, _ => invalid

/-- Validity: an authority and a fragment together agree on the content. -/
def Valid : HCell Val → Prop
  | empty => True
  | auth _ => True
  | frag _ => True
  | both o v => o = some v
  | invalid => False

end HCell

instance {Val : Type v} : COFE (HCell Val) := COFE.ofDiscrete _
instance {Val : Type v} : OFE.Discrete (HCell Val) := ⟨fun h => h⟩

/-- `HCell Val` is a discrete resource algebra; the core is the unit everywhere. -/
instance HCell.instCMRA {Val : Type v} : CMRA (HCell Val) :=
  CMRA.ofDiscreteTotal (fun _ => HCell.empty) HCell.op HCell.Valid
    (by intro x y z; cases x <;> cases y <;> cases z <;> rfl)
    (by intro x y; cases x <;> cases y <;> rfl)
    (fun _ => rfl)
    (fun _ => rfl)
    (by intro x y h; cases x <;> cases y <;> trivial)
    (fun _ _ => ⟨.empty, rfl⟩)

/-- `HCell Val` is a unital resource algebra, with unit `empty`. -/
instance HCell.instUCMRA {Val : Type v} : UCMRA (HCell Val) := UORA.ofUCMRAData {
  unit := .empty
  unit_valid := trivial
  unit_left_id := rfl
  pcore_unit := rfl }

namespace HCell

variable {Val : Type v} {x y : HCell Val} {o : Option Val} {v w : Val} {n : SI}

theorem op_eq (x y : HCell Val) : x • y = HCell.op x y := rfl

theorem valid_iff : ✓ x ↔ HCell.Valid x := .rfl

/-- The algebra is discrete: step-indexed validity is validity. -/
theorem validN_iff : ✓{n} x ↔ ✓ x := .rfl

theorem unit_eq : (ORA.unit : HCell Val) = empty := rfl

theorem auth_op_frag (o : Option Val) (v : Val) : auth o • frag v = both o v := rfl

/-- The authority and a fragment agree on the content. -/
theorem valid_auth_op_frag_iff : ✓ (auth o • frag v) ↔ o = some v := .rfl

/-- The fragment is exclusive. -/
theorem not_valid_frag_op_frag : ¬✓ (frag v • frag w : HCell Val) := id

/-- The only frame compatible with an authority and a fragment is the unit. -/
theorem eq_empty_of_valid_both_op (h : ✓ (both o v • x)) : x = empty := by
  cases x
  · rfl
  all_goals exact h.elim

/-- The only frame compatible with the authority of an unallocated location is the unit. -/
theorem eq_empty_of_valid_auth_none_op (h : ✓ (auth (none : Option Val) • x)) : x = empty := by
  cases x
  · rfl
  · exact h.elim
  · cases (show (none : Option Val) = some _ from h)
  · exact h.elim
  · exact h.elim

end HCell

/-! ## The heap algebra -/

/-- The heap algebra: a resource of one location at every location. -/
abbrev HeapCam (Loc : Type u) (Val : Type v) : Type (max u v) := Loc → HCell Val

example (Loc : Type u) (Val : Type v) : UCMRA (HeapCam Loc Val) := inferInstance

namespace HeapCam

variable {Loc : Type u} {Val : Type v}

/-- The authority of the heap `σ`, at every location (`σ l = none`: `l` is unallocated). -/
def auth (σ : Loc → Option Val) : HeapCam Loc Val := fun l => HCell.auth (σ l)

open Classical in
/-- The fragment of the location `l`, holding `v`. -/
def frag (l : Loc) (v : Val) : HeapCam Loc Val :=
  fun l' => if l' = l then HCell.frag v else HCell.empty

open Classical in
/-- The fragments of the locations of `ls` that are allocated in `σ`, at their content. -/
def frags (σ : Loc → Option Val) (ls : List Loc) : HeapCam Loc Val :=
  fun l => if l ∈ ls then (match σ l with | some v => HCell.frag v | none => HCell.empty)
    else HCell.empty

variable {σ σ' : Loc → Option Val} {l l' : Loc} {v w : Val} {ls : List Loc}
  {x y : HeapCam Loc Val} {n : SI}

theorem op_apply (x y : HeapCam Loc Val) (l : Loc) : (x • y) l = x l • y l := rfl

theorem unit_apply (l : Loc) : (ORA.unit : HeapCam Loc Val) l = HCell.empty := rfl

/-- Validity is pointwise. -/
theorem valid_iff : ✓ x ↔ ∀ l, ✓ x l := .rfl

/-- The algebra is discrete: step-indexed validity is validity. -/
theorem validN_iff : ✓{n} x ↔ ✓ x := .rfl

theorem auth_apply (σ : Loc → Option Val) (l : Loc) :
    (auth σ : HeapCam Loc Val) l = HCell.auth (σ l) := rfl

@[simp] theorem frag_apply_self (l : Loc) (v : Val) : (frag l v : HeapCam Loc Val) l = .frag v := by
  simp [frag]

theorem frag_apply_of_ne (h : l' ≠ l) (v : Val) : (frag l v : HeapCam Loc Val) l' = .empty := by
  simp [frag, h]

/-- The authority is valid. -/
theorem auth_valid (σ : Loc → Option Val) : ✓ (auth σ : HeapCam Loc Val) := fun _ => trivial

/-- A fragment is valid. -/
theorem frag_valid (l : Loc) (v : Val) : ✓ (frag l v : HeapCam Loc Val) := fun l' => by
  by_cases h : l' = l
  · subst h; rw [frag_apply_self]; trivial
  · rw [frag_apply_of_ne h]; trivial

/-- Lookup: the authority and a fragment of `l` agree on the content of `l`. -/
theorem lookup_of_valid_auth_op_frag (h : ✓ (auth σ • frag l v)) : σ l = some v := by
  have hl := h l
  rwa [op_apply, auth_apply, frag_apply_self, HCell.valid_auth_op_frag_iff] at hl

/-- The fragments of one location are exclusive. -/
theorem not_valid_frag_op_frag : ¬✓ (frag l v • frag l w : HeapCam Loc Val) := fun h => by
  have hl := h l
  rw [op_apply, frag_apply_self, frag_apply_self] at hl
  exact HCell.not_valid_frag_op_frag hl

/-- Update: the content of a location is replaced by its owner. The new heap `σ'` holds `w` at
`l` and agrees with `σ` elsewhere. -/
theorem auth_op_frag_update (hl : σ' l = some w) (h : ∀ l', l' ≠ l → σ' l' = σ l') :
    auth σ • frag l v ~~> (auth σ' • frag l w : HeapCam Loc Val) := by
  refine Update.total.mpr fun n z hz l' => ?_
  have hzl := hz l'
  rw [HCell.validN_iff] at hzl ⊢
  by_cases e : l' = l
  · subst e
    rw [op_apply, op_apply, auth_apply, frag_apply_self, HCell.auth_op_frag] at hzl
    rw [op_apply, op_apply, auth_apply, frag_apply_self, HCell.auth_op_frag,
      HCell.eq_empty_of_valid_both_op hzl, hl]
    rfl
  · rw [op_apply, op_apply, auth_apply, frag_apply_of_ne e] at hzl ⊢
    rwa [h l' e]

/-- Allocation: an unallocated location `l` receives the content `v`, and its fragment. The new
heap `σ'` holds `v` at `l` and agrees with `σ` elsewhere. -/
theorem auth_alloc_update (hσ : σ l = none) (hl : σ' l = some v)
    (h : ∀ l', l' ≠ l → σ' l' = σ l') :
    auth σ ~~> (auth σ' • frag l v : HeapCam Loc Val) := by
  refine Update.total.mpr fun n z hz l' => ?_
  have hzl := hz l'
  rw [HCell.validN_iff] at hzl ⊢
  by_cases e : l' = l
  · subst e
    rw [op_apply, auth_apply, hσ] at hzl
    rw [op_apply, op_apply, auth_apply, frag_apply_self, HCell.auth_op_frag,
      HCell.eq_empty_of_valid_auth_none_op hzl, hl]
    rfl
  · rw [op_apply, auth_apply] at hzl
    rw [op_apply, op_apply, auth_apply, frag_apply_of_ne e, h l' e]
    exact hzl

/-! ### The fragments of a list of locations -/

/-- No fragments. -/
theorem frags_nil (σ : Loc → Option Val) : frags σ [] = (ORA.unit : HeapCam Loc Val) :=
  funext fun _ => by simp [frags]; rfl

/-- The fragments of a list of distinct locations split off the fragment of their head. -/
theorem frags_cons (hl : l ∉ ls) (hv : σ l = some v) :
    frags σ (l :: ls) = (frag l v • frags σ ls : HeapCam Loc Val) := funext fun l' => by
  rw [op_apply]
  simp only [frags]
  by_cases e : l' = l
  · subst e
    rw [frag_apply_self, ite_eq_left List.mem_cons_self, ite_eq_right hl, hv]
    rfl
  · rw [frag_apply_of_ne e]
    by_cases hm : l' ∈ ls
    · rw [ite_eq_left (List.mem_cons_of_mem _ hm), ite_eq_left hm]; rfl
    · have hm' : l' ∉ l :: ls := fun h => (List.mem_cons.mp h).elim e hm
      rw [ite_eq_right hm', ite_eq_right hm]; rfl

/-- The authority of `σ` with the fragments of any locations at their content in `σ` is valid. -/
theorem auth_op_frags_valid (σ : Loc → Option Val) (ls : List Loc) :
    ✓ (auth σ • frags σ ls : HeapCam Loc Val) := fun l => by
  rw [op_apply, auth_apply]
  by_cases hl : l ∈ ls
  · cases hσ : σ l with
    | none => simp [frags, hl, hσ]; trivial
    | some v => simp [frags, hl, hσ]; exact (HCell.valid_auth_op_frag_iff).mpr rfl
  · simp [frags, hl]; trivial

end HeapCam

end NoStepIndex

end

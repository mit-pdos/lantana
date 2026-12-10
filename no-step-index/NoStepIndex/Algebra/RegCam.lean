import Iris.Algebra.CMRA
import Iris.Algebra.Updates

/-! # The registry of instance data

`RegCam H` is the resource algebra of a registry of first-order instance data `h : H`, for an
arbitrary type `H` (equality is Leibniz equality, decided classically; `H` carries no
structure). It is the discrete-function algebra `Nat × H → RCell` of a one-shot cell `RCell`,
built by hand with `CMRA.ofDiscreteTotal`:

* `RCell.empty`, the unit;
* `RCell.pending`, exclusive: the key is not registered yet;
* `RCell.shot`, persistent (`shot • shot = shot`, it is its own core): the key is registered;
* `RCell.invalid`, every other composition of non-units (`pending • pending`, `pending • shot`).

A key `(γ, h)` is an instance `h` of the *registry* `γ : Nat`: a static name, which each library
picks for itself. Being a unital algebra, `RegCam H` is a discrete unital resource algebra by
instance search (the instances of the discrete-function algebra).

The elements:

* `RegCam.auth γ hs`, the authority of the registry `γ` with the registered instances `hs`: at a
  key `(γ, h)`, `shot` if `h ∈ hs` and `pending` otherwise; the unit at the keys of the other
  registries;
* `RegCam.tok γ h`, the token of the instance `h` of the registry `γ`: `shot` at `(γ, h)`, the
  unit elsewhere; it is its own core (`RegCam.tok_coreId`);
* `RegCam.free γs`, the registries not taken yet: `pending` at every key `(γ, h)` with `γ ∉ γs`,
  the unit elsewhere. `RegCam.free []` is the initial resource of a run.

The laws: validity (`RegCam.auth_valid`, `RegCam.tok_valid`, `RegCam.free_valid`); a token is
registered at the authority (`RegCam.mem_of_valid_auth_op_tok`); registration, a frame-preserving
update whether or not the instance is registered already (`RegCam.auth_update_tok`); and taking a
registry from the free ones (`RegCam.free_eq_op_auth`, an equation). What is not here: removing
an instance from a registry (a token is persistent, so there is no such update). -/

noncomputable section

namespace NoStepIndex
open Iris

universe u

/-! ## The one-shot cell -/

/-- The resource of one key of a registry: a one-shot cell. -/
inductive RCell where
  /-- The unit: no resource. -/
  | empty
  /-- The key is not registered yet (exclusive). -/
  | pending
  /-- The key is registered (persistent). -/
  | shot
  /-- The invalid element, absorbing every other composition. -/
  | invalid

namespace RCell

/-- Composition: `empty` is the unit, `shot` is idempotent, and every other composition of
non-units is invalid. -/
def op : RCell → RCell → RCell
  | empty, x => x
  | x, empty => x
  | shot, shot => shot
  | _, _ => invalid

/-- The core: `shot` and `invalid` are their own cores, the other elements have the unit. -/
def core : RCell → RCell
  | shot => shot
  | invalid => invalid
  | _ => empty

/-- Validity: everything but `invalid`. -/
def Valid : RCell → Prop
  | invalid => False
  | _ => True

end RCell

instance : COFE RCell := COFE.ofDiscrete _
instance : OFE.Discrete RCell := ⟨fun h => h⟩

/-- `RCell` is a discrete resource algebra. -/
instance RCell.instCMRA : CMRA RCell :=
  CMRA.ofDiscreteTotal RCell.core RCell.op RCell.Valid
    (by intro x y z; cases x <;> cases y <;> cases z <;> rfl)
    (by intro x y; cases x <;> cases y <;> rfl)
    (by intro x; cases x <;> rfl)
    (by intro x; cases x <;> rfl)
    (by intro x y h; cases x <;> cases y <;> first | trivial | exact h)
    (by
      intro x y
      cases x <;> cases y <;> first
        | exact ⟨.empty, rfl⟩
        | exact ⟨.invalid, rfl⟩
        | exact ⟨.shot, rfl⟩)

/-- `RCell` is a unital resource algebra, with unit `empty`. -/
instance RCell.instUCMRA : UCMRA RCell := UORA.ofUCMRAData {
  unit := .empty
  unit_valid := trivial
  unit_left_id := rfl
  pcore_unit := rfl }

namespace RCell

variable {x z : RCell} {n : SI}

theorem op_eq (x y : RCell) : x • y = RCell.op x y := rfl

theorem valid_iff : ✓ x ↔ RCell.Valid x := .rfl

/-- The algebra is discrete: step-indexed validity is validity. -/
theorem validN_iff : ✓{n} x ↔ ✓ x := .rfl

theorem unit_eq : (ORA.unit : RCell) = empty := rfl

@[simp] theorem op_empty (x : RCell) : x • empty = x := by cases x <;> rfl

@[simp] theorem empty_op (x : RCell) : empty • x = x := rfl

/-- `shot` is its own core. -/
instance shot_coreId : ORA.CoreId shot := ⟨rfl⟩

/-- A pending key has no registration. -/
theorem not_valid_pending_op_shot : ¬✓ (pending • shot) := id

/-- A pending key is exclusive. -/
theorem not_valid_pending_op_pending : ¬✓ (pending • pending) := id

/-- A frame compatible with a pending or registered key is compatible with a registered one. -/
theorem valid_shot_op_of_valid_op (hx : x = pending ∨ x = shot) (h : ✓ (x • z)) :
    ✓ (shot • z) := by
  rcases hx with rfl | rfl <;> cases z <;> first | trivial | exact h.elim

end RCell

/-! ## The registry algebra -/

/-- The registry algebra: a one-shot cell at every key `(γ, h)`, an instance `h` of the registry
`γ`. -/
abbrev RegCam (H : Type u) : Type u := Nat × H → RCell

example (H : Type u) : UCMRA (RegCam H) := inferInstance

namespace RegCam

variable {H : Type u}

open Classical in
/-- The authority of the registry `γ`, with the registered instances `hs`: `shot` at the keys
of `hs`, `pending` at the other keys of `γ`, the unit at the keys of the other registries. -/
def auth (γ : Nat) (hs : List H) : RegCam H :=
  fun k => if k.1 = γ then (if k.2 ∈ hs then .shot else .pending) else .empty

open Classical in
/-- The token of the instance `h` of the registry `γ`: `shot` at `(γ, h)`. -/
def tok (γ : Nat) (h : H) : RegCam H := fun k => if k = (γ, h) then .shot else .empty

open Classical in
/-- The registries not in `γs`: `pending` at every key of a registry `γ ∉ γs`. -/
def free (γs : List Nat) : RegCam H := fun k => if k.1 ∈ γs then .empty else .pending

variable {γ : Nat} {γs : List Nat} {h : H} {hs : List H} {k : Nat × H} {x : RegCam H} {n : SI}

theorem op_apply (x y : RegCam H) (k : Nat × H) : (x • y) k = x k • y k := rfl

theorem unit_apply (k : Nat × H) : (ORA.unit : RegCam H) k = RCell.empty := rfl

/-- Validity is pointwise. -/
theorem valid_iff : ✓ x ↔ ∀ k, ✓ x k := .rfl

/-- The algebra is discrete: step-indexed validity is validity. -/
theorem validN_iff : ✓{n} x ↔ ✓ x := .rfl

/-- Every element of the cell other than `invalid` is valid. -/
private theorem cell_valid_of_ne {c : RCell} (hc : c ≠ .invalid) : ✓ c := by
  cases c <;> first | trivial | exact hc rfl

/-- The authority is valid. -/
theorem auth_valid (γ : Nat) (hs : List H) : ✓ auth γ hs := fun k => by
  unfold auth; split <;> (try split) <;> trivial

/-- A token is valid. -/
theorem tok_valid (γ : Nat) (h : H) : ✓ tok γ h := fun k => by
  unfold tok; split <;> trivial

/-- The free registries are valid. -/
theorem free_valid (γs : List Nat) : ✓ (free γs : RegCam H) := fun k => by
  unfold free; split <;> trivial

/-- A token is its own core. -/
instance tok_coreId (γ : Nat) (h : H) : ORA.CoreId (tok γ h) :=
  ⟨congrArg some (funext fun k => by
    by_cases e : k = (γ, h) <;> simp only [tok, e, ite_true, ite_false] <;> rfl)⟩

/-- A token is duplicable. -/
theorem tok_op_tok (γ : Nat) (h : H) : tok γ h • tok γ h = tok γ h := ORA.op_self _

@[simp] theorem tok_apply_self (γ : Nat) (h : H) : tok γ h (γ, h) = .shot := by simp [tok]

theorem tok_apply_of_ne (hk : k ≠ (γ, h)) : tok γ h k = .empty := by simp [tok, hk]

theorem auth_apply_self_of_mem (hh : h ∈ hs) : auth γ hs (γ, h) = .shot := by
  simp [auth, hh]

theorem auth_apply_self_of_not_mem (hh : h ∉ hs) : auth γ hs (γ, h) = .pending := by
  simp [auth, hh]

/-- A token is registered at the authority of its registry. -/
theorem mem_of_valid_auth_op_tok (hv : ✓ (auth γ hs • tok γ h)) : h ∈ hs := by
  have hk := hv (γ, h)
  rw [op_apply, tok_apply_self] at hk
  refine Classical.byContradiction fun hh => ?_
  rw [auth_apply_self_of_not_mem hh] at hk
  exact RCell.not_valid_pending_op_shot hk

/-- Away from the key `(γ, h)`, registering `h` changes nothing. -/
private theorem auth_cons_op_tok_apply_of_ne (hk : k ≠ (γ, h)) :
    (auth γ (h :: hs) • tok γ h) k = auth γ hs k := by
  rw [op_apply, tok_apply_of_ne hk]
  obtain ⟨γ', h'⟩ := k
  by_cases e : γ' = γ
  · subst e
    have hh : h' ≠ h := fun e => hk (e ▸ rfl)
    simp only [auth, ite_true, RCell.op_empty]
    by_cases hm : h' ∈ hs
    · rw [ite_eq_left (List.mem_cons_of_mem _ hm), ite_eq_left hm]
    · rw [ite_eq_right fun h => (List.mem_cons.mp h).elim hh hm, ite_eq_right hm]
  · simp [auth, e]

/-- Registration: the authority of `γ` registers the instance `h`, and gives its token (whether
or not `h` is registered already). -/
theorem auth_update_tok (h : H) : auth γ hs ~~> auth γ (h :: hs) • tok γ h := by
  refine Update.total.mpr fun n z hz k => ?_
  have hzk := hz k
  rw [RCell.validN_iff] at hzk ⊢
  by_cases e : k = (γ, h)
  · subst e
    rw [op_apply] at hzk
    rw [op_apply, op_apply, tok_apply_self, auth_apply_self_of_mem List.mem_cons_self]
    refine RCell.valid_shot_op_of_valid_op ?_ hzk
    by_cases hh : h ∈ hs
    · exact .inr (auth_apply_self_of_mem hh)
    · exact .inl (auth_apply_self_of_not_mem hh)
  · rw [op_apply, auth_cons_op_tok_apply_of_ne e]
    exact hzk

/-- Taking a registry: the free registries outside `γs` are those outside `γ :: γs`, with the
authority of `γ` without registered instances. -/
theorem free_eq_op_auth (hγ : γ ∉ γs) :
    (free γs : RegCam H) = free (γ :: γs) • auth γ [] := funext fun k => by
  obtain ⟨γ', h'⟩ := k
  rw [op_apply]
  by_cases e : γ' = γ
  · subst e
    simp [free, auth, hγ]
  · by_cases hm : γ' ∈ γs
    · simp [free, auth, e, hm]
    · simp [free, auth, e, hm]

end RegCam

end NoStepIndex

end

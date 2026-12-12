module

public import Iris.Algebra.CMRA
public import Iris.Algebra.Csum
public import Iris.Algebra.Excl
public import Iris.Algebra.Updates

/-! # The registry of instance data

`RegCam H` is the resource algebra of a registry of first-order instance data `h : H`, for an
arbitrary type `H` (equality is Leibniz equality, decided classically; `H` carries no
structure). It is the discrete-function algebra `Nat × H → RCell` of a one-shot cell `RCell`,
the library's `Option (Csum (Excl Unit) Unit)`:

* `RCell.empty`, the unit (`none`);
* `RCell.pending`, exclusive (`Excl` on the left of the sum): the key is not registered yet (or,
  in the row of the tickets, the ticket is not used);
* `RCell.shot`, persistent (`Unit` on the right of the sum: `shot • shot = shot`, it is its own
  core): the key is registered;
* every other composition of non-units (`pending • pending`, `pending • shot`) is invalid.

A registry is named by a static name `γ : Nat`, which each library picks for itself, and uses
two rows of keys: its instances `h` at the keys `(2 γ, h)`, and their *tickets* at the keys
`(2 γ + 1, h)`. Being a unital algebra, `RegCam H` is a discrete unital resource algebra by
instance search (the instances of the discrete-function algebra).

The elements:

* `RegCam.auth γ hs`, the authority of the registry `γ` with the registered instances `hs`: at
  `(2 γ, h)`, `shot` if `h ∈ hs` and `pending` otherwise; at `(2 γ + 1, h)`, `pending` if
  `h ∉ hs` (the ticket of an instance not registered yet) and the unit otherwise; the unit at the
  keys of the other registries;
* `RegCam.tok γ h`, the token of the instance `h` of the registry `γ`: `shot` at `(2 γ, h)`, the
  unit elsewhere; it is its own core (`RegCam.tok_coreId`);
* `RegCam.tkt γ h`, the ticket of the instance `h`: `pending` at `(2 γ + 1, h)`, exclusive
  (`RegCam.not_valid_tkt_op_tkt`);
* `RegCam.free γs`, the registries not taken yet: `pending` at every key of both rows of every
  registry `γ ∉ γs`, the unit elsewhere. `RegCam.free []` is the initial resource of a run.

The laws: validity (`RegCam.auth_valid`, `RegCam.tok_valid`, `RegCam.tkt_valid`,
`RegCam.free_valid`); a token is registered at the authority (`RegCam.mem_of_valid_auth_op_tok`);
registration, a frame-preserving update whether or not the instance is registered already
(`RegCam.auth_update_tok`); registration of an instance not registered yet, which also hands out
its ticket (`RegCam.auth_update_tok_tkt`); and taking a registry from the free ones
(`RegCam.free_eq_op_auth`, an equation). A ticket is handed out once: the authority holds it
until the first registration of its instance. What is not here: removing an instance from a
registry (a token is persistent, so there is no such update). -/

@[expose] public noncomputable section

noncomputable section

namespace NoStepIndex
open Iris

universe u

/-! ## The one-shot cell -/

/-- The resource of one key of a registry: a one-shot cell, the library's
`Option (Csum (Excl Unit) Unit)`. It is a definition with its own instances, so that instance
search finds the algebra of a registry in one step (instance terms stay small). -/
def RCell : Type := Option (Csum (Excl Unit) Unit)

instance : COFE RCell := inferInstanceAs (COFE (Option (Csum (Excl Unit) Unit)))
instance : OFE.Discrete RCell := inferInstanceAs (OFE.Discrete (Option (Csum (Excl Unit) Unit)))

/-- `RCell` is a discrete unital resource algebra, with unit `empty`. -/
instance RCell.instUCMRA : UCMRA RCell := inferInstanceAs (UCMRA (Option (Csum (Excl Unit) Unit)))

namespace RCell

/-- The unit: no resource. -/
def empty : RCell := none

/-- The key is not registered yet (exclusive). -/
def pending : RCell := some (.inl (.excl ()))

/-- The key is registered (persistent). -/
def shot : RCell := some (.inr ())

variable {x z : RCell} {n : SI}

/-- The algebra is discrete: step-indexed validity is validity. -/
theorem validN_iff : ✓{n} x ↔ ✓ x := .rfl

@[simp] theorem op_empty (x : RCell) : x • empty = x := by
  rcases x with _ | ((_ | _) | _ | _) <;> rfl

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
  rcases hx with rfl | rfl <;> rcases z with _ | ((_ | _) | _ | _) <;> trivial

/-- A frame compatible with a pending key is the unit, so it is compatible with every valid
cell: a pending key may become anything. -/
theorem valid_op_of_valid_pending_op {c : RCell} (hc : ✓ c) (h : ✓ (pending • z)) :
    ✓ (c • z) := by
  rcases z with _ | ((_ | _) | _ | _)
  · exact (op_empty c).symm ▸ hc
  all_goals exact h.elim

end RCell

/-! ## The registry algebra -/

/-- The registry algebra: a one-shot cell at every key `(j, h)`. The registry `γ` uses two rows of
keys: its instances at `(2 γ, h)` and their tickets at `(2 γ + 1, h)`. -/
abbrev RegCam (H : Type u) : Type u := Nat × H → RCell

example (H : Type u) : UCMRA (RegCam H) := inferInstance

namespace RegCam

variable {H : Type u}

open Classical in
/-- The authority of the registry `γ`, with the registered instances `hs`: in the row `2 γ`,
`shot` at the instances of `hs` and `pending` at the others; in the row `2 γ + 1` of the tickets,
`pending` at the instances outside `hs` (the tickets not handed out yet) and the unit at those of
`hs`; the unit in the other rows. -/
def auth (γ : Nat) (hs : List H) : RegCam H := fun k =>
  if k.1 = 2 * γ then (if k.2 ∈ hs then .shot else .pending)
  else if k.1 = 2 * γ + 1 then (if k.2 ∈ hs then .empty else .pending)
  else .empty

open Classical in
/-- The token of the instance `h` of the registry `γ`: `shot` at `(2 γ, h)`. -/
def tok (γ : Nat) (h : H) : RegCam H := fun k => if k = (2 * γ, h) then .shot else .empty

open Classical in
/-- The ticket of the instance `h` of the registry `γ`: `pending` at `(2 γ + 1, h)`. -/
def tkt (γ : Nat) (h : H) : RegCam H := fun k => if k = (2 * γ + 1, h) then .pending else .empty

open Classical in
/-- The registries not in `γs`: `pending` at every key of the two rows of a registry `γ ∉ γs`. -/
def free (γs : List Nat) : RegCam H := fun k => if k.1 / 2 ∈ γs then .empty else .pending

variable {γ : Nat} {γs : List Nat} {h : H} {hs : List H} {k : Nat × H} {x y : RegCam H} {n : SI}

theorem op_apply (x y : RegCam H) (k : Nat × H) : (x • y) k = x k • y k := rfl

theorem unit_apply (k : Nat × H) : (ORA.unit : RegCam H) k = RCell.empty := rfl

/-- Validity is pointwise. -/
theorem valid_iff : ✓ x ↔ ∀ k, ✓ x k := .rfl

/-- The algebra is discrete: step-indexed validity is validity. -/
theorem validN_iff : ✓{n} x ↔ ✓ x := .rfl

/-- A pointwise frame-preserving change is a frame-preserving update. -/
theorem update_of_apply (hxy : ∀ k (z : RCell), ✓ (x k • z) → ✓ (y k • z)) : x ~~> y :=
  Update.total.mpr fun _ z hz k => by
    have hzk := hz k
    rw [RCell.validN_iff] at hzk ⊢
    exact hxy k (z k) hzk

/-- The authority is valid. -/
theorem auth_valid (γ : Nat) (hs : List H) : ✓ auth γ hs := fun k => by
  unfold auth; split <;> (try split) <;> (try split) <;> trivial

/-- A token is valid. -/
theorem tok_valid (γ : Nat) (h : H) : ✓ tok γ h := fun k => by
  unfold tok; split <;> trivial

/-- A ticket is valid. -/
theorem tkt_valid (γ : Nat) (h : H) : ✓ tkt γ h := fun k => by
  unfold tkt; split <;> trivial

/-- The free registries are valid. -/
theorem free_valid (γs : List Nat) : ✓ (free γs : RegCam H) := fun k => by
  unfold free; split <;> trivial

/-- A token is its own core. -/
instance tok_coreId (γ : Nat) (h : H) : ORA.CoreId (tok γ h) :=
  ⟨congrArg some (funext fun k => by
    by_cases e : k = (2 * γ, h) <;> simp only [tok, e, ite_true, ite_false] <;> rfl)⟩

/-- A token is duplicable. -/
theorem tok_op_tok (γ : Nat) (h : H) : tok γ h • tok γ h = tok γ h := ORA.op_self _

@[simp] theorem tok_apply_self (γ : Nat) (h : H) : tok γ h (2 * γ, h) = .shot := by simp [tok]

theorem tok_apply_of_ne (hk : k ≠ (2 * γ, h)) : tok γ h k = .empty := by simp [tok, hk]

@[simp] theorem tkt_apply_self (γ : Nat) (h : H) : tkt γ h (2 * γ + 1, h) = .pending := by
  simp [tkt]

theorem tkt_apply_of_ne (hk : k ≠ (2 * γ + 1, h)) : tkt γ h k = .empty := by simp [tkt, hk]

theorem auth_apply_self_of_mem (hh : h ∈ hs) : auth γ hs (2 * γ, h) = .shot := by
  simp [auth, hh]

theorem auth_apply_self_of_not_mem (hh : h ∉ hs) : auth γ hs (2 * γ, h) = .pending := by
  simp [auth, hh]

/-- The ticket of an instance that is not registered is still held by the authority. -/
theorem auth_apply_tkt_of_not_mem (hh : h ∉ hs) : auth γ hs (2 * γ + 1, h) = .pending := by
  simp [auth, hh]

/-- The keys of the authority of `γ` at an instance `h' ≠ h` do not depend on whether `h` is
registered. -/
private theorem auth_cons_apply_of_ne {h' : H} (hh : h' ≠ h) (j : Nat) :
    auth γ (h :: hs) (j, h') = auth γ hs (j, h') := by
  by_cases hm : h' ∈ hs <;> simp [auth, hh, hm]

/-- Away from the row of a registry, its authority is the unit. -/
private theorem auth_apply_of_div_ne {j : Nat} (hj : j / 2 ≠ γ) (h' : H) :
    auth γ hs (j, h') = .empty := by
  have h1 : j ≠ 2 * γ := fun e => hj (by omega)
  have h2 : j ≠ 2 * γ + 1 := fun e => hj (by omega)
  simp [auth, h1, h2]

/-- A token is registered at the authority of its registry. -/
theorem mem_of_valid_auth_op_tok (hv : ✓ (auth γ hs • tok γ h)) : h ∈ hs := by
  have hk := hv (2 * γ, h)
  rw [op_apply, tok_apply_self] at hk
  refine Classical.byContradiction fun hh => ?_
  rw [auth_apply_self_of_not_mem hh] at hk
  exact RCell.not_valid_pending_op_shot hk

/-- A ticket is exclusive. -/
theorem not_valid_tkt_op_tkt : ¬✓ (tkt γ h • tkt γ h) := fun hv => by
  have hk := hv (2 * γ + 1, h)
  rw [op_apply, tkt_apply_self] at hk
  exact RCell.not_valid_pending_op_pending hk

/-- Registration: the authority of `γ` registers the instance `h`, and gives its token (whether
or not `h` is registered already). The ticket of `h`, if it was still held, is dropped. -/
theorem auth_update_tok (h : H) : auth γ hs ~~> auth γ (h :: hs) • tok γ h := by
  refine update_of_apply fun k z hz => ?_
  obtain ⟨j, h'⟩ := k
  rw [op_apply]
  by_cases e : (j, h') = (2 * γ, h)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    rw [tok_apply_self, auth_apply_self_of_mem List.mem_cons_self]
    refine RCell.valid_shot_op_of_valid_op ?_ hz
    by_cases hh : h' ∈ hs
    · exact .inr (auth_apply_self_of_mem hh)
    · exact .inl (auth_apply_self_of_not_mem hh)
  rw [tok_apply_of_ne e, RCell.op_empty]
  by_cases e' : (j, h') = (2 * γ + 1, h)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e'
    have hc : auth γ (h' :: hs) (2 * γ + 1, h') = .empty := by simp [auth]
    rw [hc, RCell.empty_op]
    exact ORA.valid_op_right _ _ hz
  by_cases hh : h' = h
  · subst hh
    have hj1 : j ≠ 2 * γ := fun ej => e (by rw [ej])
    have hj2 : j ≠ 2 * γ + 1 := fun ej => e' (by rw [ej])
    have hc : ∀ l : List H, auth γ l (j, h') = .empty := fun l => by simp [auth, hj1, hj2]
    rw [hc, ← hc hs]
    exact hz
  · rw [auth_cons_apply_of_ne hh]
    exact hz

/-- **Registration with a ticket**: the authority of `γ` registers an instance `h` that is not
registered yet, and gives its token and its ticket. -/
theorem auth_update_tok_tkt (hh : h ∉ hs) :
    auth γ hs ~~> (auth γ (h :: hs) • tok γ h) • tkt γ h := by
  refine update_of_apply fun k z hz => ?_
  obtain ⟨j, h'⟩ := k
  rw [op_apply, op_apply]
  by_cases e : (j, h') = (2 * γ, h)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    have hne : ((2 * γ, h') : Nat × H) ≠ (2 * γ + 1, h') := fun e => by
      have := (Prod.mk.inj e).1; omega
    rw [tok_apply_self, auth_apply_self_of_mem List.mem_cons_self, tkt_apply_of_ne hne,
      RCell.op_empty]
    exact RCell.valid_shot_op_of_valid_op (.inl (auth_apply_self_of_not_mem hh)) hz
  rw [tok_apply_of_ne e, RCell.op_empty]
  by_cases e' : (j, h') = (2 * γ + 1, h)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e'
    have hc : auth γ (h' :: hs) (2 * γ + 1, h') = .empty := by simp [auth]
    rw [hc, RCell.empty_op, tkt_apply_self, ← auth_apply_tkt_of_not_mem hh]
    exact hz
  rw [tkt_apply_of_ne e', RCell.op_empty]
  by_cases hh' : h' = h
  · subst hh'
    have hj1 : j ≠ 2 * γ := fun ej => e (by rw [ej])
    have hj2 : j ≠ 2 * γ + 1 := fun ej => e' (by rw [ej])
    have hc : ∀ l : List H, auth γ l (j, h') = .empty := fun l => by simp [auth, hj1, hj2]
    rw [hc, ← hc hs]
    exact hz
  · rw [auth_cons_apply_of_ne hh']
    exact hz

/-- Taking a registry: the free registries outside `γs` are those outside `γ :: γs`, with the
authority of `γ` without registered instances. -/
theorem free_eq_op_auth (hγ : γ ∉ γs) :
    (free γs : RegCam H) = free (γ :: γs) • auth γ [] := funext fun k => by
  obtain ⟨j, h'⟩ := k
  rw [op_apply]
  by_cases hj : j / 2 = γ
  · subst hj
    have hm : j / 2 ∈ j / 2 :: γs := List.mem_cons_self
    have ha : auth (j / 2) ([] : List H) (j, h') = .pending := by
      rcases Nat.mod_two_eq_zero_or_one j with hm' | hm'
      · have hj : j = 2 * (j / 2) := by omega
        simp [auth, ← hj]
      · have hj : j = 2 * (j / 2) + 1 := by omega
        have hj' : j ≠ 2 * (j / 2) := by omega
        simp [auth, hj', ← hj]
    simp only [free, hγ, hm, ite_true, ite_false]
    rw [ha]; rfl
  · rw [auth_apply_of_div_ne hj]
    have hm : j / 2 ∈ γ :: γs ↔ j / 2 ∈ γs := by simp [hj]
    simp only [free, hm, RCell.op_empty]

end RegCam

end NoStepIndex

end

end

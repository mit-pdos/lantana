/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.

Adapted from Iris-Lean's `Iris.BI.Lib.InvHeap`, whose header reads:
  Copyright (c) The Iris-Lean Contributors
  Released under Apache 2.0 license as described in the file LICENSE.
  Authors: Markus de Medeiros
Modified by the Lantana-Lean Contributors; the module documentation describes the changes.
-/
module

public import Lantana.BaseLogic.Invariants
public import Iris.Algebra
public import Iris.Algebra.Auth
public import Iris.Algebra.Excl
public import Lantana.BaseLogic.Ghost.GenHeap

/-! # Invariant locations

Heap locations whose values satisfy an invariant. The file is Iris-Lean's `Iris.BI.Lib.InvHeap`
over Lantana's logic and `Lantana.inv`: the same declarations and statements without the later,
in namespace `Lantana`, with the class names of `docs/naming.md`, §2. The invariant
`invHeapInv` takes the label under which its body `invHeapInvP` is stored.
-/

@[expose] public noncomputable section

namespace Lantana

open Iris Iris.Std Std.PartialMap Std.LawfulPartialMap Iris.Algebra ORA Iris.BI Iris.ProofMode
open Agree Auth BigSepM Excl Heap NoStepIndex

universe u

/-- The namespace of the invariant `invHeapInv`. -/
def invHeapN : Namespace := nroot.@"inv_heap"

/-- The camera of the invariant heap: at each location, an exclusive value (or none) and the
agreed predicate on its values. -/
abbrev InvHeapMapUR (V : Type _) (H : Type _ → Type _) : Type _ :=
  H (Option (Excl (DiscreteO V)) × Agree (DiscreteO (V → Prop)))

section toInvHeap

variable {L V : Type _} {H : Type _ → Type _} [LawfulFiniteMap H L]

/-- The element of the camera for a heap of values with their predicates. -/
def toInvHeap (h : H (V × (V → Prop))) : InvHeapMapUR V H :=
  map (fun p => (some (.excl ⟨p.1⟩), toAgree ⟨p.2⟩)) h

theorem get?_toInvHeap_none {h : H (V × (V → Prop))} {l : L} (hl : get? h l = none) :
    get? (toInvHeap h) l = none := by
  rw [toInvHeap, get?_map, hl, Option.map_none]

theorem get?_heap_some_toInvHeap {h : H (V × (V → Prop))} {l : L} {v : V} {I : V → Prop}
    (hl : get? h l = some (v, I)) :
    get? (toInvHeap h) l = some (some (.excl ⟨v⟩), toAgree ⟨I⟩) := by
  rw [toInvHeap, get?_map, hl, Option.map_some]

theorem get?_toInvHeap_some {h : H (V × (V → Prop))} {l : L}
    {v' : Option (Excl (DiscreteO V))} {I' : Agree (DiscreteO (V → Prop))}
    (hl : get? (toInvHeap h) l = some (v', I')) :
    ∃ v I, v' = some (.excl ⟨v⟩) ∧ I' = toAgree ⟨I⟩ ∧ get? h l = some (v, I) := by
  rw [toInvHeap, get?_map] at hl
  rcases hh : get? h l with _ | ⟨v, I⟩ <;> rw [hh] at hl <;> simp_all

private theorem singleton_inc_toInvHeap {h : H (V × (V → Prop))} {l : L} {I : V → Prop}
    {mv : Option (Excl (DiscreteO V))}
    (hinc : ({[l := (mv, toAgree ⟨I⟩)]} : InvHeapMapUR V H) ≼ toInvHeap h) :
    ∃ v, get? h l = some (v, I) ∧ mv ≼ some (excl ⟨v⟩) := by
  obtain ⟨⟨_, _⟩, hy, hinc⟩ := singleton_inc_iff.mp hinc
  obtain ⟨v, I', rfl, rfl, hh⟩ := get?_toInvHeap_some hy
  obtain ⟨hv, hI⟩ := Prod.inc_def.mp (Option.some_inc_some_iff_is_total.mp hinc)
  cases DiscreteO.eqv_inj (toAgree_included.mp hI)
  exact ⟨v, hh, hv⟩

theorem toInvHeap_valid (h : H (V × (V → Prop))) : ✓ toInvHeap h := fun l => by
  rcases hh : get? h l with _ | ⟨v, I⟩
  · rw [get?_toInvHeap_none hh]; trivial
  · exact get?_heap_some_toInvHeap hh ▸ ⟨trivial, toAgree_valid⟩

theorem toInvHeap_singleton [DecidableEq L] (l : L) (v : V) (I : V → Prop) :
    toInvHeap (H := H) {[l := (v, I)]} = {[l := (some (.excl ⟨v⟩), toAgree ⟨I⟩)]} := by
  rw [PartialMap.singleton, toInvHeap, map_insert, map_empty]; rfl

theorem toInvHeap_insert [DecidableEq L] (l : L) (v : V) (I : V → Prop) (h : H (V × (V → Prop))) :
    toInvHeap (insert h l (v, I)) = insert (toInvHeap h) l (some (.excl ⟨v⟩), toAgree ⟨I⟩) :=
  map_insert

end toInvHeap

/-- The ghost state of the invariant heap that a world provides. -/
class InvHeapGpreS_gen (L V : Type _) (G : GSig.{u}) (H : outParam <| Type _ → Type _)
    [LawfulFiniteMap H L] where
  /-- The authoritative camera of the invariant heap. -/
  invHeap : Ghost.ElemG G (Auth (InvHeapMapUR V H))

attribute [reducible, instance] InvHeapGpreS_gen.invHeap

/-- The ghost state of the invariant heap: the name of its camera. -/
class InvHeapGS_gen (L V : outParam <| Type _) (G : outParam <| GSig.{u})
    (H : outParam <| Type _ → Type _) [LawfulFiniteMap H L]
    extends toInvHeapGpreS : InvHeapGpreS_gen L V G H where
  /-- The ghost name of the invariant heap. -/
  invHeapName : GName

open InvHeapGS_gen

section definitions

variable {PROP : Type _} {G : GSig.{u}} {Nm K : Type _} [LogicG PROP G Nm K] {L V : Type _}
  {H : Type _ → Type _} [LawfulFiniteMap H L]
variable [DecGS PROP K] [genHeapGS_gen L V G H] [InvHeapGS_gen L V G H]

/-- The body of `invHeapInv`: the authority of a heap of values with their predicates, and for
each location the points-to of its value, which satisfies its predicate. -/
@[reducible]
def invHeapInvP : PROP := iprop%
  ∃ h : H (V × (V → Prop)),
    iOwn (E := InvHeapGpreS_gen.invHeap) invHeapName (● toInvHeap h) ∗
    [∗map] l ↦ p ∈ h, ⌜p.2 p.1⌝ ∗ l ↦ p.1


/-- The invariant of the invariant heap, its body stored under the label `c`. -/
def invHeapInv {c : K} [Stored (invHeapInvP (PROP := PROP) (L := L) (V := V) (H := H)) c] : PROP :=
  inv invHeapN invHeapInvP

/-- The location `l` holds `v`, and its values satisfy `I` (notation `l ↦_I v`). -/
def invPointsToOwn (l : L) (v : V) (I : V → Prop) : PROP :=
  iOwn (E := InvHeapGpreS_gen.invHeap (L := L)) invHeapName
    (◯ {[l := (some (.excl ⟨v⟩), toAgree ⟨I⟩)]})

/-- The values of the location `l` satisfy `I` (notation `l ↦_I □`); persistent. -/
def invPointsTo (l : L) (I : V → Prop) : PROP :=
  iOwn (E := InvHeapGpreS_gen.invHeap (L := L)) invHeapName (◯ {[l := (none, toAgree ⟨I⟩)]})

end definitions

/-- `l ↦_I v`: the location `l` holds `v`, and its values satisfy `I`. -/
scoped notation:50 l:50 " ↦_" I:max v:50 => invPointsToOwn l v I
/-- `l ↦_I □`: the values of the location `l` satisfy `I`. -/
scoped notation:50 l:50 " ↦_" I:max "□" => invPointsTo l I

section lemmas

variable {PROP : Type _} {G : GSig.{u}} {Nm K : Type _} [LogicG PROP G Nm K] {L V : Type _}
  {H : Type _ → Type _} [LawfulFiniteMap H L]
variable [DecGS PROP K] [InvHeapGS_gen L V G H]

omit [DecGS PROP K] in
theorem invPointsTo_get?_some (l : L) (h : H (V × (V → Prop))) (I : V → Prop) :
    (l ↦_I □ : PROP) -∗ iOwn (E := InvHeapGpreS_gen.invHeap) invHeapName (● toInvHeap h) -∗
      ⌜∃ v I', get? h l = some (v, I') ∧ I = I'⌝ := by
  iintro Hl Hauth
  unfold invPointsTo
  icombine Hauth Hl gives %hvalid
  ipureintro
  obtain ⟨v, hh, -⟩ := singleton_inc_toInvHeap (auth_both_valid_discrete.mp hvalid).1
  exact ⟨v, I, hh, rfl⟩

omit [DecGS PROP K] in
theorem invPointsToOwn_get?_some (l : L) (v : V) (h : H (V × (V → Prop))) (I : V → Prop) :
    (l ↦_I v : PROP) -∗ iOwn (E := InvHeapGpreS_gen.invHeap) invHeapName (● toInvHeap h) -∗
      ⌜∃ I', get? h l = some (v, I') ∧ I = I'⌝ := by
  iintro Hl Hauth
  unfold invPointsToOwn
  icombine Hauth Hl gives %hvalid
  ipureintro
  obtain ⟨v', hh, hv⟩ := singleton_inc_toInvHeap (auth_both_valid_discrete.mp hvalid).1
  cases DiscreteO.eqv_inj (excl_included.mp hv)
  exact ⟨I, hh, rfl⟩

instance instPersistentInvPointsTo (l : L) (I : V → Prop) : Persistent (l ↦_I □ : PROP) := by
  haveI : CoreId (none : Option (Excl (DiscreteO V))) := unit_CoreId
  unfold invPointsTo
  infer_instance



instance instPersistentInvHeapInv [genHeapGS_gen L V G H] {c : K}
    [Stored (invHeapInvP (PROP := PROP) (L := L) (V := V) (H := H)) c] :
    Persistent (invHeapInv (PROP := PROP) (L := L) (V := V) (H := H)) := by
  unfold invHeapInv
  infer_instance


omit [DecGS PROP K] in
theorem invPointsToOwn_inv (l : L) (v : V) (I : V → Prop) :
    (l ↦_I v : PROP) -∗ l ↦_I □ := by
  iintro Hl
  unfold invPointsToOwn invPointsTo
  iapply iOwn_mono $$ Hl
  refine (frag_inc_of_inc (singleton_inc_singleton_mono ?_))
  exact ⟨(some (.excl ⟨v⟩), toAgree ⟨I⟩), Prod.ext rfl Agree.idemp.symm⟩

variable [genHeapGS_gen L V G H] {c : K}
  [Stored (invHeapInvP (PROP := PROP) (L := L) (V := V) (H := H)) c]

theorem invPointsTo_acc {E : CoPset} {l : L} {I : V → Prop} (hN : ↑invHeapN ⊆ E) :
    (invHeapInv : PROP) -∗ l ↦_I □ ={E, E \ ↑invHeapN}=∗
    ∃ v, ⌜I v⌝ ∗ l ↦ v ∗ (l ↦ v ={E \ ↑invHeapN, E}=∗ ⌜True⌝) := by
  unfold invHeapInv
  iintro #Hinv Hl_inv
  imod inv_acc hN $$ Hinv with ⟨HP, Hclose⟩
  imodintro
  icases HP with ⟨%h, Hauth, HsepM⟩
  icases invPointsTo_get?_some l h I $$ Hl_inv Hauth with %⟨v, I', hh, rfl⟩
  icases bigSepM_lookup_acc hh $$ HsepM with ⟨⟨%hIv, Hl⟩, HsepM⟩
  iexists v
  iframe Hl %hIv
  iintro Hl
  imod Hclose $$ [Hauth HsepM Hl] with -
  · iexists h
    iframe Hauth
    iapply HsepM
    iframe Hl %hIv
  · imodintro; itrivial

variable [DecidableEq L]

theorem make_invPointsTo {l : L} {v : V} {I : V → Prop} {E : CoPset} (hN : ↑invHeapN ⊆ E)
    (hI : I v) : (invHeapInv : PROP) -∗ l ↦ v ={E}=∗ l ↦_I v := by
  unfold invHeapInv
  iintro #Hinv Hl
  imod inv_acc hN $$ Hinv with ⟨HP, Hclose⟩
  icases HP with ⟨%h, Hauth, HsepM⟩
  rcases hlk : get? h l with _ | ⟨v', I'⟩
  · imod iOwn_update (auth_update_alloc (alloc_singleton_local_update
      (x := ((some (.excl ⟨v⟩), toAgree ⟨I⟩) :
        Option (Excl (DiscreteO V)) × Agree (DiscreteO (V → Prop))))
      (get?_toInvHeap_none hlk) ⟨trivial, toAgree_valid⟩)) $$ Hauth with ⟨Hauth, Hfrag⟩
    imod Hclose $$ [Hauth HsepM Hl] with -
    · iexists insert h l (v, I)
      rw [toInvHeap_insert]
      iframe Hauth
      iapply bigSepM_insert hlk
      iframe Hl HsepM %hI
    · imodintro
      unfold invPointsToOwn
      iexact Hfrag
  · icases bigSepM_lookup hlk $$ HsepM with ⟨-, Hl'⟩
    icases pointsTo_ne $$ Hl Hl' with %hne
    exact absurd rfl hne

theorem invPointsToOwn_acc_strong {E : CoPset} (hN : (↑invHeapN : CoPset) ⊆ E) :
    (invHeapInv : PROP) ={E, E \ ↑invHeapN}=∗ ∀ (l : L) (v : V) (I : V → Prop), l ↦_I v -∗
      ⌜I v⌝ ∗ l ↦ v ∗ ∀ w, ⌜I w⌝ -∗ l ↦ w ==∗ l ↦_I w ∗ |={E \ ↑invHeapN, E}=> True := by
  unfold invHeapInv
  iintro #Hinv
  imod inv_acc hN $$ Hinv with ⟨HP, Hclose⟩
  imodintro
  iintro %l %v %I Hl_inv
  icases HP with ⟨%h, Hauth, HsepM⟩
  icases invPointsToOwn_get?_some $$ Hl_inv Hauth with %⟨I', hh, rfl⟩
  iunfold invPointsToOwn at Hl_inv
  icases bigSepM_delete hh $$ HsepM with ⟨⟨$, $⟩, HsepM⟩
  iintro %w %hIw Hl
  imod iOwn_update_op (auth_update (singleton_local_update
      (get?_heap_some_toInvHeap hh)
      (LocalUpdate.prod_1 _ _
        (LocalUpdate.option (LocalUpdate.exclusive (x' := excl ⟨w⟩) trivial)))))
    $$ [$Hauth $Hl_inv] with ⟨Hauth, Hfrag⟩
  iunfold invPointsToOwn
  iframe Hfrag
  iapply Hclose $$ [Hauth HsepM Hl]
  iexists insert h l (w, I)
  rw [toInvHeap_insert]
  iframe Hauth
  iapply bigSepM_insert_delete
  iframe Hl HsepM %hIw

theorem invPointsToOwn_acc {E : CoPset} {l : L} {v : V} {I : V → Prop}
    (hN : (↑invHeapN : CoPset) ⊆ E) :
    (invHeapInv : PROP) -∗ l ↦_I v ={E, E \ ↑invHeapN}=∗
      ⌜I v⌝ ∗ l ↦ v ∗ ∀ w, ⌜I w⌝ -∗ l ↦ w ={E \ ↑invHeapN, E}=∗ l ↦_I w := by
  iintro #Hinv Hl
  imod invPointsToOwn_acc_strong hN $$ Hinv with Hacc
  icases Hacc $$ %l %v %I Hl with ⟨$, $, Hclose⟩
  iintro !> %w %hIw Hl
  imod Hclose $$ %w [//] Hl with ⟨Hfrag, >-⟩
  iexact Hfrag

end lemmas

theorem invHeap_init (L V : Type _) {PROP : Type _} {G : GSig.{u}} {Nm K : Type _}
    [LogicG PROP G Nm K] {H : Type _ → Type _} [LawfulFiniteMap H L] [DecidableEq L]
    [DecGS PROP K] [genHeapGS_gen L V G H] [InvHeapGpreS_gen L V G H]
    {c : InvHeapGS_gen L V G H → K}
    [∀ _ : InvHeapGS_gen L V G H, Stored (invHeapInvP (PROP := PROP) (L := L) (V := V)) (c ‹_›)]
    (E : CoPset) :
    ⊢ |==> ∃ _ : InvHeapGS_gen L V G H, |={E}=> invHeapInv (PROP := PROP) (L := L) (V := V) := by
  imod (iOwn_alloc (E := InvHeapGpreS_gen.invHeap)
    (● toInvHeap (∅ : H (V × (V → Prop)))) (auth_valid.mpr (toInvHeap_valid ∅)))
    with ⟨%γ, Hauth⟩
  letI GI : InvHeapGS_gen L V G H := ⟨γ⟩
  imodintro
  iexists GI
  unfold invHeapInv
  iapply inv_alloc invHeapN E invHeapInvP $$ [Hauth]
  iexists ∅
  iframe Hauth
  iapply bigSepM_empty; itrivial

end Lantana

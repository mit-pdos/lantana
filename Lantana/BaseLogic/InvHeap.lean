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
public import NoStepIndex.Ghost.Lib.GenHeap

/-! # Invariant locations

Heap locations whose values satisfy an invariant, over Lantana's invariants. This file is
Iris-Lean's `Iris.BI.Lib.InvHeap` re-instantiated over `Lantana.InvGS` and `Lantana.inv`: the same
declarations and statements without the later, in namespace `Lantana`, with the class names of
`docs/naming.md` §2 (`InvHeapGpreS`, `InvHeapGS`). The body of the invariant has the least rank
(`instHasRankInvHeapInvP`), so the accessors take `InDomain G Rank.zero`.
-/

@[expose] public noncomputable section

namespace Lantana

open Iris Iris.Std Std.PartialMap Std.LawfulPartialMap Iris.Algebra ORA Iris.BI Iris.ProofMode
open Agree Auth BigSepM Excl Heap NoStepIndex

universe u

def invHeapN : Namespace := nroot.@"inv_heap"

abbrev InvHeapMapUR (V : Type _) (H : Type _ → Type _) : Type _ :=
  H (Option (Excl (DiscreteO V)) × Agree (DiscreteO (V → Prop)))

section toInvHeap

variable {L V : Type _} {H : Type _ → Type _} [LawfulFiniteMap H L]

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

class InvHeapGpreS (L V : Type _) (GF : WorldSig.{u}) (H : outParam <| Type _ → Type _)
    [LawfulFiniteMap H L] where
  invHeap : ElemG GF (Auth (InvHeapMapUR V H))

attribute [reducible, instance] InvHeapGpreS.invHeap

class InvHeapGS (L V : outParam <| Type _) (GF : outParam <| WorldSig.{u})
    (H : outParam <| Type _ → Type _) [LawfulFiniteMap H L]
    extends InvHeapGpreS L V GF H where
  invHeapName : GName

open InvHeapGS

section definitions

variable {GF : WorldSig.{u}} {L V : Type _} {H : Type _ → Type _} [LawfulFiniteMap H L]
variable [InvGS GF] [genHeapGS L V GF.G H] [InvHeapGS L V GF H]

@[reducible]
def invHeapInvP : IProp GF := iprop%
  ∃ h : H (V × (V → Prop)),
    iOwn (E := InvHeapGpreS.invHeap) invHeapName (● toInvHeap h) ∗
    [∗map] l ↦ p ∈ h, ⌜p.2 p.1⌝ ∗ l ↦ p.1

omit [InvGS GF] in
instance instHasRankInvHeapInvP : HasRank (invHeapInvP (GF := GF) (L := L) (V := V)) Rank.zero := by
  -- the big separating conjunction over a map is one over its list of entries
  haveI (h : H (V × (V → Prop))) :
      HasRank (iprop([∗map] l ↦ p ∈ h, ⌜p.2 p.1⌝ ∗ l ↦ p.1) : IProp GF) Rank.zero :=
    ⟨Fits.bigSepL fun _ _ => HasRank.fits⟩
  unfold invHeapInvP
  infer_instance

def invHeapInv : IProp GF := inv invHeapN invHeapInvP

def invPointsToOwn (l : L) (v : V) (I : V → Prop) : IProp GF :=
  iOwn (E := InvHeapGpreS.invHeap (L := L)) invHeapName (◯ {[l := (some (.excl ⟨v⟩), toAgree ⟨I⟩)]})

def invPointsTo (l : L) (I : V → Prop) : IProp GF :=
  iOwn (E := InvHeapGpreS.invHeap (L := L)) invHeapName (◯ {[l := (none, toAgree ⟨I⟩)]})

end definitions

/-- `l ↦_I v`: the location `l` holds `v`, and its values satisfy `I`. -/
scoped notation:50 l:50 " ↦_" I:max v:50 => invPointsToOwn l v I
/-- `l ↦_I □`: the values of the location `l` satisfy `I`. -/
scoped notation:50 l:50 " ↦_" I:max "□" => invPointsTo l I

section lemmas

variable {GF : WorldSig.{u}} {L V : Type _} {H : Type _ → Type _} [LawfulFiniteMap H L]
variable [G : InvGS GF] [InvHeapGS L V GF H]

omit [InvGS GF] in
theorem invPointsTo_get?_some (l : L) (h : H (V × (V → Prop))) (I : V → Prop) :
    l ↦_I □ -∗ iOwn (E := InvHeapGpreS.invHeap) invHeapName (● toInvHeap h) -∗
      ⌜∃ v I', get? h l = some (v, I') ∧ I = I'⌝ := by
  iintro Hl Hauth
  unfold invPointsTo
  icombine Hauth Hl gives %hvalid
  ipureintro
  obtain ⟨v, hh, -⟩ := singleton_inc_toInvHeap (auth_both_valid_discrete.mp hvalid).1
  exact ⟨v, I, hh, rfl⟩

omit [InvGS GF] in
theorem invPointsToOwn_get?_some (l : L) (v : V) (h : H (V × (V → Prop))) (I : V → Prop) :
    l ↦_I v -∗ iOwn (E := InvHeapGpreS.invHeap) invHeapName (● toInvHeap h) -∗
      ⌜∃ I', get? h l = some (v, I') ∧ I = I'⌝ := by
  iintro Hl Hauth
  unfold invPointsToOwn
  icombine Hauth Hl gives %hvalid
  ipureintro
  obtain ⟨v', hh, hv⟩ := singleton_inc_toInvHeap (auth_both_valid_discrete.mp hvalid).1
  cases DiscreteO.eqv_inj (excl_included.mp hv)
  exact ⟨I, hh, rfl⟩

instance instPersistentInvPointsTo (l : L) (I : V → Prop) : Persistent (l ↦_I □) := by
  haveI : CoreId (none : Option (Excl (DiscreteO V))) := unit_CoreId
  unfold invPointsTo
  infer_instance

instance instHasRankInvPointsTo (l : L) (I : V → Prop) : HasRank (l ↦_I □) Rank.zero := by
  unfold invPointsTo
  infer_instance

instance instHasRankInvPointsToOwn (l : L) (I : V → Prop) v : HasRank (l ↦_I v) Rank.zero := by
  unfold invPointsToOwn
  infer_instance

instance instPersistentInvHeapInv [genHeapGS L V GF.G H] :
    Persistent invHeapInv := by
  unfold invHeapInv
  infer_instance

instance instHasRankInvHeapInv [genHeapGS L V GF.G H] :
    HasRank (invHeapInv (GF := GF) (L := L) (V := V)) (Rank.succ Rank.zero) := by
  unfold invHeapInv
  infer_instance

omit [InvGS GF] in
theorem invPointsToOwn_inv (l : L) (v : V) (I : V → Prop) :
    l ↦_I v -∗ l ↦_I □ := by
  iintro Hl
  unfold invPointsToOwn invPointsTo
  iapply iOwn_mono $$ Hl
  refine (frag_inc_of_inc (singleton_inc_singleton_mono ?_))
  exact ⟨(some (.excl ⟨v⟩), toAgree ⟨I⟩), Prod.ext rfl Agree.idemp.symm⟩

variable [genHeapGS L V GF.G H] [InDomain G Rank.zero]

theorem invPointsTo_acc {E : CoPset} {l : L} {I : V → Prop} (hN : ↑invHeapN ⊆ E) :
    invHeapInv -∗ l ↦_I □ ={E, E \ ↑invHeapN}=∗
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
    (hI : I v) : invHeapInv -∗ l ↦ v ={E}=∗ l ↦_I v := by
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
    invHeapInv ={E, E \ ↑invHeapN}=∗ ∀ (l : L) (v : V) (I : V → Prop), l ↦_I v -∗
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
    invHeapInv -∗ l ↦_I v ={E, E \ ↑invHeapN}=∗
      ⌜I v⌝ ∗ l ↦ v ∗ ∀ w, ⌜I w⌝ -∗ l ↦ w ={E \ ↑invHeapN, E}=∗ l ↦_I w := by
  iintro #Hinv Hl
  imod invPointsToOwn_acc_strong hN $$ Hinv with Hacc
  icases Hacc $$ %l %v %I Hl with ⟨$, $, Hclose⟩
  iintro !> %w %hIw Hl
  imod Hclose $$ %w [//] Hl with ⟨Hfrag, >-⟩
  iexact Hfrag

end lemmas

theorem invHeap_init (L V : Type _) {GF : WorldSig.{u}} {H : Type _ → Type _}
    [LawfulFiniteMap H L] [DecidableEq L] [G : InvGS GF] [InDomain G Rank.zero]
    [genHeapGS L V GF.G H] [InvHeapGpreS L V GF H] (E : CoPset) :
    ⊢ |==> ∃ _ : InvHeapGS L V GF H, |={E}=> invHeapInv := by
  imod (iOwn_alloc (E := InvHeapGpreS.invHeap)
    (● toInvHeap (∅ : H (V × (V → Prop)))) (auth_valid.mpr (toInvHeap_valid ∅)))
    with ⟨%γ, Hauth⟩
  letI GI : InvHeapGS L V GF H := ⟨γ⟩
  imodintro
  iexists GI
  unfold invHeapInv
  iapply inv_alloc invHeapN E invHeapInvP $$ [Hauth]
  iexists ∅
  iframe Hauth
  iapply bigSepM_empty; itrivial

end Lantana

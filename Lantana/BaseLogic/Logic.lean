/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.BaseLogic.Ghost.Res
public import NoStepIndex.Model.Inv.Soundness
public import Iris.Std.Namespaces
public import Iris.ProofMode

/-! # The logic of Lantana, as an interface

`PROP` is the type of propositions. `GhostG PROP G`: an affine separation logic with a basic
update and ownership `ownG` of the ghost resource of the cameras `G`. `MaskG PROP Nm K`: a
registry of invariants whose names have a local name, a positive, and admit every label at fresh
names of every namespace. `LogicG PROP G Nm K`: both, with pure facts under the basic update
and the persistence modality commuting with universal quantification (`BIPersistentlyForall`).
`DecGS PROP K`: the decoder of a development, which reads the labels; `Stored P c`: it reads the
label `c` as `P`. `SoundG PROP`: a pure fact proved under a masked update from the ownership of a
valid ghost resource is true. -/

@[expose] public section

namespace Lantana
open Iris Iris.BI Iris.Std NoStepIndex ORA Ghost

export Iris (GName)

export Ghost (GSig GRes)

/-- An affine separation logic with a basic update and ownership of the first-order ghost state
of the cameras `G`. -/
class GhostG (PROP : Type _) (G : outParam GSig) extends BI PROP, BIAffine PROP,
    BIUpdate PROP where
  /-- Ownership of a ghost resource. -/
  ownG : GRes G → PROP
  ownG_op {b b' : GRes G} : ownG (b • b') ⊣⊢ ownG b ∗ ownG b'
  ownG_valid {b : GRes G} : ownG b ⊢ ⌜✓ b⌝
  ownG_ord_mono {b b' : GRes G} : b' ≼ₒ b → ownG b ⊢ ownG b'
  ownG_updateP {b : GRes G} {P : GRes G → Prop} :
    b ~~>: P → ownG b ⊢ |==> ∃ b', ⌜P b'⌝ ∗ ownG b'
  ownG_unit : ⊢ ownG (UCMRA.unit : GRes G)
  ownG_persistent {b : GRes G} [CoreId b] : Persistent (ownG b)

attribute [instance] GhostG.ownG_persistent

/-- A registry of invariants whose names `Nm` have a local name, a positive; outside any list,
every namespace has a name that admits a given label. -/
class MaskG (PROP : Type _) [BI PROP] [BIUpdate PROP] (Nm : outParam (Type _))
    (K : outParam (Type _)) extends Registry PROP Nm K where
  /-- The local name of a name. -/
  localName : Nm → Pos
  localName_fresh (c : K) (N : Namespace) (l : List Nm) :
    ∃ k, k ∉ l ∧ localName k ∈ (↑N : CoPset) ∧ Registry.admits (PROP := PROP) k c

/-- The logic of Lantana: ghost state, a registry of invariants, pure facts under the basic
update, and the persistence modality commuting with universal quantification. -/
class LogicG (PROP : Type _) (G : outParam GSig) (Nm K : outParam (Type _)) extends
    GhostG PROP G, BUpdPure PROP, MaskG PROP Nm K, BIPersistentlyForall PROP

/-- The decoder of a development: the proposition that a label is read as. -/
class DecGS (PROP : Type _) (K : outParam (Type _)) where
  /-- The decoder. -/
  dec : K → PROP

/-- `P` is stored under the label `c`: the decoder of the development reads `c` as `P`. -/
class Stored {PROP : Type _} {K : Type _} [D : DecGS PROP K] (P : PROP) (c : outParam K) :
    Prop where
  dec_eq : D.dec c = P

/-- Soundness of masked updates over every name, at a decoder chosen after a basic update: a pure
fact proved from the ownership of a valid ghost resource, under a basic update that gives a
decoder and then a masked update from all the names at it, is true. -/
class SoundG (PROP : Type _) {G : outParam GSig} {Nm K : outParam (Type _)}
    [LogicG PROP G Nm K] : Prop where
  fupd_soundness_dec_late {b : GRes G} {E : NSet Nm} {φ : Prop} (hb : ✓ b)
    (h : GhostG.ownG b ⊢
      |==> ∃ d : K → PROP, NoStepIndex.fupd NSet.univ d NSet.univ E iprop(⌜φ⌝)) : φ

/-- Soundness of masked updates over every name, at any decoder. -/
theorem SoundG.fupd_soundness {PROP : Type _} {G : GSig} {Nm K : Type _} [LogicG PROP G Nm K]
    [SoundG PROP] {d : K → PROP} {b : GRes G} {E : NSet Nm} {φ : Prop} (hb : ✓ b)
    (h : GhostG.ownG b ⊢ NoStepIndex.fupd NSet.univ d NSet.univ E iprop(⌜φ⌝)) : φ :=
  fupd_soundness_dec_late (E := E) hb <| h.trans <|
    (exists_intro (Ψ := fun d => NoStepIndex.fupd NSet.univ d NSet.univ E iprop(⌜φ⌝)) d).trans
      BIUpdate.intro

/-- Ownership is antitone in the order of the resource. -/
theorem Pred.ownM_ord_mono {M : Type _} [UORA M] {a b : M} (h : b ≼ₒ a) :
    Pred.ownM a ⊢ Pred.ownM b :=
  fun _ ⟨hx, ha⟩ => ⟨hx, ord_trans h ha⟩

/-- A pure fact proved, from a premise that holds with the pending cells and the enabled tokens
of all of `S`, under a basic update that gives a decoder and then a masked update over `S` from
the full mask at it, is true. -/
theorem fupd_soundness_dec_late_of_holds {M : Type _} [UCMRA M] {Nm K : Type _}
    [Registry (Pred M) Nm K] {S E : NSet Nm} {P : Pred M} {φ : Prop}
    (hP : ∃ w, (iprop(P ∗ Registry.pend S NSet.empty ∗ Registry.ownE S) : Pred M).holds w)
    (h : P ⊢ |==> ∃ d : K → Pred M, NoStepIndex.fupd S d S E iprop(⌜φ⌝)) : φ := by
  obtain ⟨w, hw⟩ := hP
  have H : iprop(P ∗ Registry.pend S NSet.empty ∗ Registry.ownE S) ⊢ (iprop(⌜φ⌝) : Pred M) := by
    have h' := h
    unfold NoStepIndex.fupd at h'
    iintro ⟨HP, Hp, HE⟩
    iapply bupd_pure
    imod h' $$ HP with ⟨%d, Hu⟩
    ihave Hw := wsat_of_pend (d := d) $$ Hp
    imod Hu $$ [Hw HE] with ⟨_, _, %hφ⟩
    · isplitl [Hw]
      · iexact Hw
      · iexact HE
    imodintro
    ipureintro
    exact hφ
  exact (Pred.pure_holds.mp (H w hw)).1

end Lantana

end

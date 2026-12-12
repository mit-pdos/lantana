module

public import NoStepIndex.Model.Inv.Invariants

/-! # The order on worlds

A *world* is a pair `(S, d)` of a domain `S` of invariant names and a decoder `d` from labels to
propositions. The masked updates (`NoStepIndex/Model/Inv/FUpd.lean`), and everything built on them,
depend on the world only through the family of updates `fupd S d`. The world `(S', d')`
*extends* `(S, d)` (`SubWorld S d S' d'`) when the domain grows and every masked update of the
smaller world is one of the larger.

Two facts generate the order:

* inclusion of domains: an update over `S` is one over any larger domain `S'` at the same
  decoder (`fupd_mono_domain`, so `SubWorld.of_subset`);
* *locality of the decoder*: world satisfaction over `S` reads the decoder only at the labels
  admitted by the names of `S` (`Registry.tag_admits`), so decoders that agree there
  (`DecAgree`) give the same updates over `S` (`fupd_congr_on`, so `SubWorld.of_decAgree`).

Together: a world extends another when its domain is larger and its decoder agrees with the
smaller one on the labels admitted by the smaller domain (`SubWorld.of_subset_decAgree`); the
decoder may be arbitrary on the labels admitted only by the new names. In particular two worlds
whose decoders agree on the labels admitted by names of both domains have a common extension
over the union of the domains (`SubWorld.join_left`, `SubWorld.join_right`, at the decoder
`decJoin`).

The consequences that need no program logic: a masked update with an unchanged mask moves to a
larger world and a larger mask (`SubWorld.fupd_mask`), and the accessor of an invariant of the
smaller domain is one of the larger world (`SubWorld.inv_acc`).

The order on worlds and the locality of the decoder are the metatheory behind the level layer
(`NoStepIndex/ProgramLogic/Level/Level.lean`); a program proof uses levels and interfaces. -/

@[expose] public noncomputable section

namespace NoStepIndex
open Iris BI Registry

variable {PROP : Type _} [BI PROP] [BIAffine PROP] [BIUpdate PROP] {Nm K : Type _}
  [Registry PROP Nm K]

/-- The world `(S', d')` extends the world `(S, d)`: the domain grows and every masked update
of the smaller world is one of the larger. -/
structure SubWorld (S : NSet Nm) (d : K → PROP) (S' : NSet Nm) (d' : K → PROP) : Prop where
  /-- The domain grows. -/
  subset : NSet.Subset S S'
  /-- Every masked update of the smaller world is one of the larger. -/
  fupd_le : ∀ (E₁ E₂ : NSet Nm) (P : PROP), fupd S d E₁ E₂ P ⊢ fupd S' d' E₁ E₂ P

namespace SubWorld

variable {S S' S'' T : NSet Nm} {d d' d'' : K → PROP}

omit [BIAffine PROP] in
/-- Every world extends itself. -/
theorem refl (S : NSet Nm) (d : K → PROP) : SubWorld S d S d :=
  ⟨NSet.Subset.refl S, fun _ _ _ => .rfl⟩

omit [BIAffine PROP] in
/-- The extension of worlds is transitive. -/
theorem trans (h₁ : SubWorld S d S' d') (h₂ : SubWorld S' d' S'' d'') : SubWorld S d S'' d'' :=
  ⟨h₁.subset.trans h₂.subset, fun E₁ E₂ P => (h₁.fupd_le E₁ E₂ P).trans (h₂.fupd_le E₁ E₂ P)⟩

/-- A larger domain at the same decoder is an extension. -/
theorem of_subset (h : NSet.Subset S S') : SubWorld S d S' d :=
  ⟨h, fun _ _ _ => fupd_mono_domain h⟩

omit [BIAffine PROP] in
/-- A decoder that agrees on the labels admitted by the names of the domain is an extension. -/
theorem of_decAgree (h : DecAgree S d d') : SubWorld S d S d' :=
  ⟨NSet.Subset.refl S, fun _ _ _ => (fupd_congr_on h).1⟩

/-- A larger domain, at a decoder that agrees with the smaller world's decoder on the labels
admitted by the names of the smaller domain, is an extension. -/
theorem of_subset_decAgree (hS : NSet.Subset S S') (h : DecAgree S d d') : SubWorld S d S' d' :=
  (of_decAgree h).trans (of_subset hS)

/-- The union of domains extends the left one. -/
theorem union_left : SubWorld S d (NSet.union S T) d :=
  of_subset (NSet.subset_union_left S T)

/-- The union of domains extends the right one. -/
theorem union_right : SubWorld T d (NSet.union S T) d :=
  of_subset (NSet.subset_union_right S T)

omit [BIAffine PROP] in
/-- A masked update with an unchanged mask is one of any larger world, at any larger mask. -/
theorem fupd_mask (h : SubWorld S d S' d') {E E' : NSet Nm} {P : PROP}
    (hE : NSet.Subset E E') : fupd S d E E P ⊢ fupd S' d' E' E' P :=
  (h.fupd_le E E P).trans (fupd_mask_mono hE)

/-- The accessor of an invariant of the smaller domain is one of the larger world: open it in
the larger world to obtain the body read by the smaller world's decoder, and a way to close it
in the larger world. -/
theorem inv_acc (h : SubWorld S d S' d') {E N : NSet Nm} {c : K} (hNS : NSet.Subset N S)
    (hNE : NSet.Subset N E) :
    inv N c ⊢
      fupd S' d' E (NSet.diff E N) iprop(d c ∗ (d c -∗ fupd S' d' (NSet.diff E N) E emp)) :=
  (NoStepIndex.inv_acc hNS hNE).trans <|
    (fupd_mono (sep_mono_right (wand_mono_right (h.fupd_le _ _ _)))).trans (h.fupd_le _ _ _)

end SubWorld

/-! ## A common extension of two compatible worlds -/

section join

variable {S₁ S₂ : NSet Nm} {d₁ d₂ : K → PROP}

/-- The decoders `d₁` (of the domain `S₁`) and `d₂` (of the domain `S₂`) are compatible: they
agree on every label admitted both by a name of `S₁` and by a name of `S₂`. -/
def DecCompat (S₁ : NSet Nm) (d₁ : K → PROP) (S₂ : NSet Nm) (d₂ : K → PROP) : Prop :=
  ∀ k₁ k₂ c, S₁ k₁ → S₂ k₂ → admits (PROP := PROP) k₁ c → admits (PROP := PROP) k₂ c →
    (d₁ c ⊣⊢ d₂ c)

open Classical in
/-- The join of the decoders `d₁` (of the domain `S₁`) and `d₂`: it reads a label admitted by a
name of `S₁` by `d₁`, and any other label by `d₂`. -/
noncomputable def decJoin (S₁ : NSet Nm) (d₁ d₂ : K → PROP) (c : K) : PROP :=
  if ∃ k, S₁ k ∧ admits (PROP := PROP) k c then d₁ c else d₂ c

omit [BIAffine PROP] in
/-- The join decoder agrees with `d₁` on the labels admitted by the names of `S₁`. -/
theorem decAgree_decJoin_left : DecAgree S₁ d₁ (decJoin S₁ d₁ d₂) := by
  intro k c hk ha
  unfold decJoin
  split
  · exact .rfl
  · next h => exact absurd ⟨k, hk, ha⟩ h

omit [BIAffine PROP] in
/-- For compatible decoders, the join decoder agrees with `d₂` on the labels admitted by the
names of `S₂`. -/
theorem decAgree_decJoin_right (h : DecCompat S₁ d₁ S₂ d₂) :
    DecAgree S₂ d₂ (decJoin S₁ d₁ d₂) := by
  intro k c hk ha
  unfold decJoin
  split
  · next h₁ =>
    obtain ⟨k₁, hk₁, ha₁⟩ := h₁
    exact (h k₁ k c hk₁ hk ha₁ ha).symm
  · exact .rfl

/-- The union of the domains, at the join decoder, extends the left world. -/
theorem SubWorld.join_left : SubWorld S₁ d₁ (NSet.union S₁ S₂) (decJoin S₁ d₁ d₂) :=
  .of_subset_decAgree (NSet.subset_union_left S₁ S₂) decAgree_decJoin_left

/-- For compatible decoders, the union of the domains, at the join decoder, extends the right
world. -/
theorem SubWorld.join_right (h : DecCompat S₁ d₁ S₂ d₂) :
    SubWorld S₂ d₂ (NSet.union S₁ S₂) (decJoin S₁ d₁ d₂) :=
  .of_subset_decAgree (NSet.subset_union_right S₁ S₂) (decAgree_decJoin_right h)

/-- Two worlds with compatible decoders have a common extension over the union of their
domains. -/
theorem SubWorld.exists_join (h : DecCompat S₁ d₁ S₂ d₂) :
    ∃ d, SubWorld S₁ d₁ (NSet.union S₁ S₂) d ∧ SubWorld S₂ d₂ (NSet.union S₁ S₂) d :=
  ⟨decJoin S₁ d₁ d₂, .join_left, .join_right h⟩

end join

end NoStepIndex

end

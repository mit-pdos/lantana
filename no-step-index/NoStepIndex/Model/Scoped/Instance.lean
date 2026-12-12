module

public import NoStepIndex.Model.Heap.Heap
public import NoStepIndex.Model.Inv.Invariants

/-! # Ghost state over monotone predicates

The ghost state of the registry and of the heap, lifted to the logic of *monotone predicates*
`MonPred I PROP` over a preorder `I` of indices (Iris-Lean's `Iris/BI/MonPred.lean`): a
proposition is a family `P i` of base propositions, monotone in the index; the wand quantifies over
larger indices, `(P -∗ Q) i = ∀ j ≥ i, P j -∗ Q j`, and `⎡P⎤` embeds a base proposition as the
constant family. The judgment at this logic is in `NoStepIndex/ProgramLogic/Scoped/Instance.lean`; this
file mentions no program.

* **The lifted ghost state.** Every atom of the registry and of the heap is embedded:
  `registryMonPred` (`tag k c := ⎡tag k c⎤`, `ownE`, `ownD`, `pend`, the same `admits`) and
  `heapGMonPred` (`heapInterp σ := ⎡heapInterp σ⎤`, `pointsTo l v := ⎡pointsTo l v⎤`). Every law
  transfers pointwise: the laws are entailments between atoms, pure facts and basic updates, all of
  which are computed pointwise in `MonPred`.
* **The decoder of the lifted logic** is `liftDec d := fun c => ⎡d c⎤`.
* **Pointwise characterizations.** World satisfaction is the embedded one
  (`wsat_liftDec : wsat S (liftDec d) ⊣⊢ ⎡wsat S d⎤`), and so is an invariant handle
  (`inv_liftDec`). A masked update at an index is the base masked update of the proposition at
  that index (`monPred_at_fupd_liftDec`). -/

@[expose] public noncomputable section

namespace NoStepIndex
open Iris Iris.BI Iris.ProofMode Registry BigSepL

/-! ## The lifted registry -/

section registry

variable {I : BiIndex} {PROP : Type _} [BI PROP] [BIUpdate PROP] {Nm K : Type _}
  [Registry PROP Nm K]

/-- The registry of the logic of monotone predicates: every atom is embedded, and `admits` is
the base one. -/
instance registryMonPred : Registry (MonPred I PROP) Nm K where
  tag k c := iprop(⎡tag (PROP := PROP) k c⎤)
  admits := admits (PROP := PROP)
  ownE E := iprop(⎡ownE (PROP := PROP) E⎤)
  ownD k := iprop(⎡ownD (PROP := PROP) k⎤)
  pend S A := iprop(⎡pend (PROP := PROP) S A⎤)
  tag_persistent _ _ := inferInstance
  tag_agree := entails_at.mpr fun _ => tag_agree
  tag_admits := entails_at.mpr fun _ => tag_admits
  ownE_empty := entails_at.mpr fun _ => ownE_empty
  ownE_union h :=
    ⟨entails_at.mpr fun _ => (ownE_union h).1, entails_at.mpr fun _ => (ownE_union h).2⟩
  ownE_disjoint := entails_at.mpr fun _ => ownE_disjoint
  ownD_exclusive := entails_at.mpr fun _ => ownD_exclusive
  pend_congr h := entails_at.mpr fun _ => pend_congr h
  pend_union h :=
    ⟨entails_at.mpr fun _ => (pend_union h).1, entails_at.mpr fun _ => (pend_union h).2⟩
  pend_tag hk := entails_at.mpr fun _ => pend_tag hk
  pend_alloc hk hA hadm := entails_at.mpr fun _ => pend_alloc hk hA hadm

/-- A tag of the lifted registry is the embedded tag. -/
theorem tag_monPred (k : Nm) (c : K) :
    tag (PROP := MonPred I PROP) k c = iprop(⎡tag (PROP := PROP) k c⎤) := rfl

/-- The enabled tokens of the lifted registry are the embedded ones. -/
theorem ownE_monPred (E : NSet Nm) :
    ownE (PROP := MonPred I PROP) E = iprop(⎡ownE (PROP := PROP) E⎤) := rfl

/-- A disabled token of the lifted registry is the embedded one. -/
theorem ownD_monPred (k : Nm) :
    ownD (PROP := MonPred I PROP) k = iprop(⎡ownD (PROP := PROP) k⎤) := rfl

/-- `pend` of the lifted registry is the embedded one. -/
theorem pend_monPred (S A : NSet Nm) :
    pend (PROP := MonPred I PROP) S A = iprop(⎡pend (PROP := PROP) S A⎤) := rfl

end registry

/-! ## The lifted heap -/

section heap

variable {I : BiIndex} {PROP : Type _} [BI PROP] [BIUpdate PROP] {Loc Val : Type _}
  [HeapG PROP Loc Val]

/-- The heap interface of the logic of monotone predicates: both atoms are embedded. -/
instance heapGMonPred : HeapG (MonPred I PROP) Loc Val where
  heapInterp σ := iprop(⎡HeapG.heapInterp (PROP := PROP) σ⎤)
  pointsToFrac l q v := iprop(⎡HeapG.pointsToFrac (PROP := PROP) l q v⎤)
  pointsToFrac_lookup := entails_at.mpr fun _ => HeapG.pointsToFrac_lookup
  pointsToFrac_valid := entails_at.mpr fun _ => HeapG.pointsToFrac_valid
  pointsToFrac_agree := entails_at.mpr fun _ => HeapG.pointsToFrac_agree
  pointsToFrac_add := ⟨entails_at.mpr fun _ => HeapG.pointsToFrac_add.1,
    entails_at.mpr fun _ => HeapG.pointsToFrac_add.2⟩
  heap_update w := entails_at.mpr fun _ => HeapG.heap_update w
  heap_alloc v h := entails_at.mpr fun _ => HeapG.heap_alloc v h

/-- A fractional points-to assertion of the lifted heap is the embedded one. -/
theorem pointsToFrac_monPred (l : Loc) (q : Qp) (v : Val) :
    HeapG.pointsToFrac (PROP := MonPred I PROP) l q v =
      iprop(⎡HeapG.pointsToFrac (PROP := PROP) l q v⎤) :=
  rfl

/-- A points-to assertion of the lifted heap is the embedded one. -/
theorem pointsTo_monPred (l : Loc) (v : Val) :
    HeapG.pointsTo (PROP := MonPred I PROP) l v = iprop(⎡HeapG.pointsTo (PROP := PROP) l v⎤) :=
  rfl

/-- An embedded points-to assertion is a points-to assertion of the lifted heap, as an
entailment for the proof mode (which does not unfold the instance: a hypothesis `⎡l ↦ v⎤`, as
obtained from an embedded resource, is converted with `ihave H := embed_pointsTo.1 $$ H`). -/
theorem embed_pointsTo {l : Loc} {v : Val} :
    iprop(⎡HeapG.pointsTo (PROP := PROP) l v⎤) ⊣⊢ HeapG.pointsTo (PROP := MonPred I PROP) l v :=
  .rfl

/-- The heap interpretation of the lifted heap is the embedded one. -/
theorem heapInterp_monPred (σ : Heap Loc Val) :
    HeapG.heapInterp (PROP := MonPred I PROP) σ = iprop(⎡HeapG.heapInterp (PROP := PROP) σ⎤) :=
  rfl

end heap

/-! ## The decoder, world satisfaction and masked updates -/

section lift

variable {I : BiIndex} {PROP : Type _} [BI PROP] [BIAffine PROP] [BIUpdate PROP] {Nm K : Type _}
  [Registry PROP Nm K]

/-- The decoder of the lifted logic: the embedded decoder. -/
abbrev liftDec (d : K → PROP) : K → MonPred I PROP := fun c => iprop(⎡d c⎤)

variable {S : NSet Nm} {d : K → PROP}

omit [BIAffine PROP] in
/-- World satisfaction at the lifted decoder, at an index, is the base world satisfaction. -/
theorem monPred_at_wsat_liftDec (i : I.car) :
    (wsat S (liftDec (I := I) d)).monPred_at i ⊣⊢ wsat S d := by
  rw [wsat_eq, wsat_eq]
  refine (MonPred.monPred_at_exist i _).trans (exists_congr fun l => ?_)
  refine sep_congr .rfl (sep_congr .rfl ?_)
  refine (MonPred.monPred_at_big_sepL i _ l).trans
    ⟨bigSepL_mono fun {_ k} _ => (MonPred.monPred_at_exist (Φ := fun c =>
        iprop(tag (PROP := MonPred I PROP) k c ∗ ((⎡d c⎤ ∗ ownD k) ∨ ownE (NSet.single k)))) i).1,
      bigSepL_mono fun {_ k} _ => (MonPred.monPred_at_exist (Φ := fun c =>
        iprop(tag (PROP := MonPred I PROP) k c ∗ ((⎡d c⎤ ∗ ownD k) ∨ ownE (NSet.single k)))) i).2⟩

omit [BIAffine PROP] in
/-- World satisfaction at the lifted decoder is the embedded world satisfaction. -/
theorem wsat_liftDec : wsat S (liftDec (I := I) d) ⊣⊢ iprop(⎡wsat S d⎤) :=
  ⟨entails_at.mpr fun i => (monPred_at_wsat_liftDec i).1,
    entails_at.mpr fun i => (monPred_at_wsat_liftDec i).2⟩

omit [BIAffine PROP] in
/-- An invariant handle of the lifted logic is the embedded handle. -/
theorem inv_liftDec {N : NSet Nm} {c : K} :
    NoStepIndex.inv (PROP := MonPred I PROP) N c ⊣⊢
      iprop(⎡NoStepIndex.inv (PROP := PROP) N c⎤) := by
  unfold NoStepIndex.inv
  refine ⟨entails_at.mpr fun i => ?_, entails_at.mpr fun i => ?_⟩
  · exact (MonPred.monPred_at_exist (Φ := fun k =>
      iprop(⌜N k⌝ ∗ tag (PROP := MonPred I PROP) k c)) i).1
  · exact (MonPred.monPred_at_exist (Φ := fun k =>
      iprop(⌜N k⌝ ∗ tag (PROP := MonPred I PROP) k c)) i).2

omit [BIAffine PROP] in
/-- A masked update at the lifted decoder, at an index, is the base masked update of the
proposition at that index. -/
theorem monPred_at_fupd_liftDec {E₁ E₂ : NSet Nm} {P : MonPred I PROP} (i : I.car) :
    (fupd S (liftDec d) E₁ E₂ P).monPred_at i ⊣⊢ fupd S d E₁ E₂ (P.monPred_at i) := by
  unfold fupd
  constructor
  · refine (forall_elim i).trans ((pure_imp_elim (Std.Refl.refl i : I.rel.le i i)).trans ?_)
    refine wand_mono (sep_mono_left (monPred_at_wsat_liftDec i).2) ?_
    exact BIUpdate.mono (sep_mono_left (monPred_at_wsat_liftDec i).1)
  · refine forall_intro fun j => imp_intro_swap (pure_elim_left fun hij => ?_)
    refine wand_mono (sep_mono_left (monPred_at_wsat_liftDec j).1) ?_
    exact BIUpdate.mono (sep_mono (monPred_at_wsat_liftDec j).2
      (sep_mono_right (P.monPred_mono hij)))

end lift

end NoStepIndex

end

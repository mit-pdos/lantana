import NoStepIndex.Program.HeapLang
import NoStepIndex.Inv.Invariants

/-! # The program logic over monotone predicates

The judgment `pwp S d J X E e Φ` is generic in its logic `PROP`. This file instantiates it at the
logic of *monotone predicates* `MonPred I PROP` over a preorder `I` of indices (Iris-Lean's
`Iris/BI/MonPred.lean`): a proposition is a family `P i` of base propositions, monotone in the
index; the wand quantifies over larger indices, `(P -∗ Q) i = ∀ j ≥ i, P j -∗ Q j`, and `⎡P⎤`
embeds a base proposition as the constant family. No index is added to the judgment: it is the
same `pwp`, at another logic.

* **The lifted ghost state.** Every atom of the registry and of the heap is embedded:
  `registryMonPred` (`tag k c := ⎡tag k c⎤`, `ownE`, `ownD`, `pend`, the same `admits`) and
  `heapGMonPred` (`heapInterp σ := ⎡heapInterp σ⎤`, `pointsTo l v := ⎡pointsTo l v⎤`). Every law
  transfers pointwise: the laws are entailments between atoms, pure facts and basic updates, all of
  which are computed pointwise in `MonPred`.
* **The lifted program interface.** `programGMonPred` (low priority): the state interpretation
  and the postcondition of forked threads are embedded. For HeapLang the instance found is
  `heapLangProgramG` at the lifted heap, which is the embedded one (`liftsProgramG_heapLang`,
  by `rfl`). The lemmas below take any instance on `MonPred I PROP` together with the class
  `LiftsProgramG`, which says that it is the embedded one.
* **The decoder of the lifted logic** is `liftDec d := fun c => ⎡d c⎤`.
* **Pointwise characterizations.** World satisfaction is the embedded one
  (`wsat_liftDec : wsat S (liftDec d) ⊣⊢ ⎡wsat S d⎤`), and so is an invariant handle
  (`inv_liftDec`). A masked update at an index is the base masked update of the proposition at
  that index (`monPred_at_fupd_liftDec`). The step functional at an index, for embedded
  postconditions, is the base step functional at the family of the continuations taken at that
  index (`monPred_at_wpPre_liftDec_elim`), and conversely at every larger index
  (`monPred_at_wpPre_liftDec_intro`); `monPred_at_wpPre_liftDec_elim_frame` carries a persistent
  base resource along (the step case of an interpretation of a lifted judgment at an index).
* **Sanity: closed judgments agree.** A closed base judgment embeds into a closed lifted one
  (`pwp_embed_closed`), and a closed lifted judgment with an embedded postcondition is, at every
  index, a closed base one (`monPred_at_pwp_closed`). Both are direct coinductions (`pwp_coind`).
  Neither direction needs composability or framing: against the empty interface a step of one
  side is a step of the other at the same index. -/

namespace NoStepIndex
open Iris Iris.BI Iris.ProofMode Registry BigSepL
open Iris.ProgramLogic Iris.ProgramLogic.Language Language.Notation PrimStep
open ToVal (ofVal)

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

/-! ## The lifted program interface -/

section programG

variable {I : BiIndex} {PROP : Type _} [BI PROP] {State Val : Type _}

/-- The program interface of the logic of monotone predicates: the state interpretation and the
postcondition of forked threads are embedded. Low priority: for HeapLang, the instance derived
from the lifted heap (`heapLangProgramG`) is found first; it is the same
(`liftsProgramG_heapLang`). -/
instance (priority := low) programGMonPred [ProgramG PROP State Val] :
    ProgramG (MonPred I PROP) State Val where
  stateInterp σ := iprop(⎡stateInterp (PROP := PROP) σ⎤)
  forkPost v := iprop(⎡forkPost (PROP := PROP) v⎤)

/-- The program interface of `MonPred I PROP` is the embedding of that of `PROP`. -/
class LiftsProgramG (I : BiIndex) (PROP : Type _) [BI PROP] (State Val : Type _)
    [ProgramG PROP State Val] [ProgramG (MonPred I PROP) State Val] : Prop where
  /-- The state interpretation is embedded. -/
  stateInterp_eq : ∀ σ : State,
    stateInterp (PROP := MonPred I PROP) σ = iprop(⎡stateInterp (PROP := PROP) σ⎤)
  /-- The postcondition of forked threads is embedded. -/
  forkPost_eq : (forkPost : Val → MonPred I PROP) = fun v => iprop(⎡forkPost (PROP := PROP) v⎤)

/-- The generic lifted program interface is the embedded one. -/
instance liftsProgramG_monPred [ProgramG PROP State Val] :
    @LiftsProgramG I PROP _ State Val _ programGMonPred :=
  @LiftsProgramG.mk I PROP _ State Val _ programGMonPred (fun _ => rfl) rfl

end programG

section heapLang

open Iris.HeapLang (Loc Exp Val State)

variable {I : BiIndex} {PROP : Type _} [BI PROP] [BIUpdate PROP] [HeapG PROP Loc (Option Val)]

/-- For HeapLang, the program interface derived from the lifted heap is the embedded one. -/
instance liftsProgramG_heapLang : LiftsProgramG I PROP State Val where
  stateInterp_eq _ := rfl
  forkPost_eq := rfl

end heapLang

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

/-! ## The step functional at an index -/

section wpPre

variable {I : BiIndex} {PROP : Type _} [BI PROP] [BIAffine PROP] [BIUpdate PROP] {Nm K : Type _}
  [Registry PROP Nm K]
variable {Expr State Obs Val : Type _} [Language Expr State Obs Val] [ProgramG PROP State Val]
  [ProgramG (MonPred I PROP) State Val] [LiftsProgramG I PROP State Val]
variable {S : NSet Nm} {d : K → PROP}

/-- The step functional at the lifted decoder, at the index `i`, for an embedded postcondition,
gives the base step functional at any family `W₀` that contains the continuations of the lifted
one taken at `i` (with embedded postconditions; forked threads have the embedded `forkPost`). -/
theorem monPred_at_wpPre_liftDec_elim
    {W : NSet Nm × Expr × (Val → MonPred I PROP) → MonPred I PROP}
    {W₀ : NSet Nm × Expr × (Val → PROP) → PROP} {i : I.car} {E : NSet Nm} {e : Expr}
    {Φ : Val → PROP}
    (hW : ∀ E' e' (Φ' : Val → PROP),
      (W (E', e', fun v => iprop(⎡Φ' v⎤))).monPred_at i ⊢ W₀ (E', e', Φ')) :
    (wpPre S (liftDec d) W (E, e, fun v => iprop(⎡Φ v⎤))).monPred_at i ⊢
      wpPre S d W₀ (E, e, Φ) := by
  cases h : toVal e with
  | some v =>
    rw [wpPre_of_toVal_some h, wpPre_of_toVal_some h]
    exact (monPred_at_fupd_liftDec i).1
  | none =>
    rw [wpPre_of_toVal_none h, wpPre_of_toVal_none h, LiftsProgramG.forkPost_eq (I := I)]
    simp only [LiftsProgramG.stateInterp_eq (I := I) (PROP := PROP)]
    iintro H %σ HSI
    ispecialize H $$ %σ
    ihave H := MonPred.monPred_wand_force i _ _ $$ H
    ispecialize H $$ HSI
    ihave H := (monPred_at_fupd_liftDec i).1 $$ H
    imod H with ⟨%hred, H⟩
    imodintro
    isplitr
    · ipureintro; exact hred
    iintro %obs %e₂ %σ₂ %efs %hstep
    ispecialize H $$ %obs %e₂ %σ₂ %efs %hstep
    ihave H := (monPred_at_fupd_liftDec i).1 $$ H
    imod H with ⟨HSI, H, Hefs⟩
    imodintro
    isplitl [HSI]
    · iexact HSI
    isplitl [H]
    · iapply hW
      iexact H
    · ihave Hefs := (MonPred.monPred_at_big_sepL i _ efs).1 $$ Hefs
      iapply bigSepL_mono fun _ => hW _ _ _
      iexact Hefs

/-- `monPred_at_wpPre_liftDec_elim` with a persistent frame `R` of the base logic, which every
continuation receives, and with the family carried over only at the two masks at which the
continuations of a step are: the mask `E` of the reduct and the domain `S` of the forked threads.
This is the step case of a proof by coinduction that interprets a lifted judgment at an index
with resources (`R`) that hold at that index. -/
theorem monPred_at_wpPre_liftDec_elim_frame {R : PROP} [Persistent R]
    {W : NSet Nm × Expr × (Val → MonPred I PROP) → MonPred I PROP}
    {W₀ : NSet Nm × Expr × (Val → PROP) → PROP} {i : I.car} {E : NSet Nm} {e : Expr}
    {Φ : Val → PROP}
    (hWE : ∀ e' (Φ' : Val → PROP),
      R ∗ (W (E, e', fun v => iprop(⎡Φ' v⎤))).monPred_at i ⊢ W₀ (E, e', Φ'))
    (hWS : ∀ e' (Φ' : Val → PROP),
      R ∗ (W (S, e', fun v => iprop(⎡Φ' v⎤))).monPred_at i ⊢ W₀ (S, e', Φ')) :
    R ∗ (wpPre S (liftDec d) W (E, e, fun v => iprop(⎡Φ v⎤))).monPred_at i ⊢
      wpPre S d W₀ (E, e, Φ) := by
  cases h : toVal e with
  | some v =>
    rw [wpPre_of_toVal_some h, wpPre_of_toVal_some h]
    exact sep_elim_right.trans (monPred_at_fupd_liftDec i).1
  | none =>
    rw [wpPre_of_toVal_none h, wpPre_of_toVal_none h, LiftsProgramG.forkPost_eq (I := I)]
    simp only [LiftsProgramG.stateInterp_eq (I := I) (PROP := PROP)]
    iintro ⟨#HR, H⟩ %σ HSI
    ispecialize H $$ %σ
    ihave H := MonPred.monPred_wand_force i _ _ $$ H
    ispecialize H $$ HSI
    ihave H := (monPred_at_fupd_liftDec i).1 $$ H
    imod H with ⟨%hred, H⟩
    imodintro
    isplitr
    · ipureintro; exact hred
    iintro %obs %e₂ %σ₂ %efs %hstep
    ispecialize H $$ %obs %e₂ %σ₂ %efs %hstep
    ihave H := (monPred_at_fupd_liftDec i).1 $$ H
    imod H with ⟨HSI, H, Hefs⟩
    imodintro
    isplitl [HSI]
    · iexact HSI
    isplitl [H]
    · iapply hWE
      isplitr
      · iexact HR
      · iexact H
    · ihave Hefs := (MonPred.monPred_at_big_sepL i _ efs).1 $$ Hefs
      iapply bigSepL_impl $$ Hefs
      imodintro
      iintro %k %x %_ Hx
      iapply hWS
      isplitr
      · iexact HR
      · iexact Hx

/-- The base step functional at a family `W₀` whose configurations give those of the lifted
family at every index above `i` (with embedded postconditions) gives the step functional at the
lifted decoder, at the index `i`, for the embedded postcondition. -/
theorem monPred_at_wpPre_liftDec_intro
    {W : NSet Nm × Expr × (Val → MonPred I PROP) → MonPred I PROP}
    {W₀ : NSet Nm × Expr × (Val → PROP) → PROP} {i : I.car} {E : NSet Nm} {e : Expr}
    {Φ : Val → PROP}
    (hW : ∀ j, I.rel.le i j → ∀ E' e' (Φ' : Val → PROP),
      W₀ (E', e', Φ') ⊢ (W (E', e', fun v => iprop(⎡Φ' v⎤))).monPred_at j) :
    wpPre S d W₀ (E, e, Φ) ⊢
      (wpPre S (liftDec d) W (E, e, fun v => iprop(⎡Φ v⎤))).monPred_at i := by
  cases h : toVal e with
  | some v =>
    rw [wpPre_of_toVal_some h, wpPre_of_toVal_some h]
    exact (monPred_at_fupd_liftDec (S := S) (d := d) (P := iprop(⎡Φ v⎤)) i).2
  | none =>
    rw [wpPre_of_toVal_none h, wpPre_of_toVal_none h, LiftsProgramG.forkPost_eq (I := I)]
    simp only [LiftsProgramG.stateInterp_eq (I := I) (PROP := PROP)]
    iintro H %σ %j %hij HSI
    ihave H := H $$ %σ HSI
    iapply (monPred_at_fupd_liftDec (S := S) (d := d) j).2
    imod H with ⟨%hred, H⟩
    imodintro
    isplitr
    · ipureintro; exact hred
    iintro %obs %e₂ %σ₂ %efs %k %hjk %hstep
    ihave H := H $$ %obs %e₂ %σ₂ %efs %hstep
    iapply (monPred_at_fupd_liftDec (S := S) (d := d) k).2
    imod H with ⟨HSI, H, Hefs⟩
    imodintro
    isplitl [HSI]
    · iexact HSI
    have hik : I.rel.le i k := Trans.trans hij hjk
    isplitl [H]
    · iapply hW k hik
      iexact H
    · iapply (MonPred.monPred_at_big_sepL k _ efs).2
      iapply bigSepL_mono fun _ => hW k hik _ _ _
      iexact Hefs

end wpPre

/-! ## Sanity: closed judgments agree -/

section closed

variable {I : BiIndex} {PROP : Type _} [BI PROP] [BIAffine PROP] [BIUpdate PROP] {Nm K : Type _}
  [Registry PROP Nm K]
variable {Expr State Obs Val : Type _} [Language Expr State Obs Val] [ProgramG PROP State Val]
  [ProgramG (MonPred I PROP) State Val] [LiftsProgramG I PROP State Val]
variable {S : NSet Nm} {d : K → PROP}

/-- **A closed lifted judgment is, at every index, a closed base judgment**, for an embedded
postcondition: a step of the lifted judgment at the index `i` is a base step whose continuations
are lifted judgments at `i` again (coinduction, at a fixed index). -/
theorem monPred_at_pwp_closed {i : I.car} {E : NSet Nm} {e : Expr} {Φ : Val → PROP} :
    (pwp S (liftDec d) (∅ : Iface (MonPred I PROP) Nm Expr Val) ⊥ E e
      (fun v => iprop(⎡Φ v⎤))).monPred_at i ⊢ pwp S d (∅ : Iface PROP Nm Expr Val) ⊥ E e Φ := by
  refine pwp_coind_bot (X := fun a => (pwp S (liftDec d) (∅ : Iface (MonPred I PROP) Nm Expr Val)
    ⊥ a.1 a.2.1 (fun v => iprop(⎡a.2.2 v⎤))).monPred_at i) ?_
  rintro ⟨E, e, Φ⟩
  refine (entails_at.mp pwp_unfold_bot.1 i).trans ?_
  rw [wpStep_eq, wpStep_eq]
  refine (monPred_at_fupd_liftDec i).1.trans (fupd_mono (or_elim ?_ ?_))
  · exact (monPred_at_wpPre_liftDec_elim fun _ _ _ => .rfl).trans or_intro_l
  · exact false_elim

/-- **A closed base judgment embeds into a closed lifted judgment**, with the embedded
postcondition: a base step is a step of the lifted judgment at every index, whose continuations
are embedded base judgments (coinduction over the configurations with an embedded
postcondition). -/
theorem pwp_embed_closed {E : NSet Nm} {e : Expr} {Φ : Val → PROP} :
    iprop(⎡pwp S d (∅ : Iface PROP Nm Expr Val) ⊥ E e Φ⎤) ⊢
      pwp S (liftDec (I := I) d) (∅ : Iface (MonPred I PROP) Nm Expr Val) ⊥ E e
        (fun v => iprop(⎡Φ v⎤)) := by
  refine Entails.trans ?_ (pwp_coind_bot (X := fun a => iprop(∃ Φ₀ : Val → PROP,
    ⌜a.2.2 = fun v => iprop(⎡Φ₀ v⎤)⌝ ∗ ⎡pwp S d (∅ : Iface PROP Nm Expr Val) ⊥ a.1 a.2.1 Φ₀⎤)) ?_)
  · iintro H
    iexists Φ
    isplitr
    · ipureintro; rfl
    · iexact H
  rintro ⟨E, e, Ψ⟩
  refine entails_at.mpr fun i => ?_
  have key : ∀ Φ₀ : Val → PROP, pwp S d (∅ : Iface PROP Nm Expr Val) ⊥ E e Φ₀ ⊢
      (wpStep S (liftDec d) (∅ : Iface (MonPred I PROP) Nm Expr Val) (fun a => iprop(
        ∃ Φ₀ : Val → PROP, ⌜a.2.2 = fun v => iprop(⎡Φ₀ v⎤)⌝ ∗
          ⎡pwp S d (∅ : Iface PROP Nm Expr Val) ⊥ a.1 a.2.1 Φ₀⎤))
        (E, e, fun v => iprop(⎡Φ₀ v⎤))).monPred_at i := by
    intro Φ₀
    refine pwp_unfold_bot.1.trans ?_
    rw [wpStep_eq, wpStep_eq]
    refine (fupd_mono (or_elim ?_ false_elim)).trans (monPred_at_fupd_liftDec i).2
    refine (monPred_at_wpPre_liftDec_intro fun j _ E' e' Φ' => ?_).trans or_intro_l
    iintro H
    iexists Φ'
    isplitr
    · ipureintro; rfl
    · iexact H
  iintro ⟨%Φ₀, %hΨ, H⟩
  subst hΨ
  iapply key
  iexact H

end closed

end NoStepIndex

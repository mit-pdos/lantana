import NoStepIndex.Tower.Decoder
import NoStepIndex.Tower.FitsFix
import NoStepIndex.Program.WeakestPre

/-! # What fits at a cut

The cut at `b` is the set of the names of rank below `b` (`cut`). This file shows that the
invariant machinery over the cut at `b` only observes the world below `b`
(`docs/ordinal-semantic-levels-for-higher-order-separation-logic.md`, §4 and §5):

* the registry's atoms of names below `b` (`fits_tag`, `fits_ownE`, `fits_ownD`, `fits_pend`)
  and invariants in a namespace below `b` (`fits_inv`); conversely a satisfiable proposition that
  owns a tag of a name of rank `r` does not fit at `r` (`not_fits_of_entails_tag`, and
  `not_fits_of_entails_exists_tag` when the name is hidden, as in an invariant handle);
* world satisfaction over the cut at `b`, at the decoder of a stratified interpretation
  (`fits_wsat`): each registered name has a rank `r < b` and its decoded label fits at
  `Rank.succ r ≤ b`;
* masked updates over the cut at `b` with masks below `b` (`fits_fupd`);
* weakest preconditions over the cut at `b` (`fits_pwp_bot`, `fits_twp`), by the fixed-point
  lemmas of `NoStepIndex/Tower/FitsFix.lean`, for a state interpretation and a postcondition of
  forked threads that fit at `b` and, for `pwp`, at the empty hypothesis, against a composable
  interface that preserves fitting at `b`. There `pwp` is the greatest fixed point of its step
  (`pwp_eq_gfp`); at another hypothesis it is not (its closure quantifies over intermediate
  postconditions, which need not fit). The class `Iface.FitsAt J b` says that `J` is composable
  and preserves fitting at `b`; it holds of the empty interface and of unions
  (`Iface.FitsAt.empty`, `Iface.FitsAt.union`), and then the weakest precondition fits
  (`fits_pwp_iface`).

So a masked update or a weakest precondition over a cut can be stored in an invariant at that
cut or above. It is then reused over any larger domain (`fupd_mono_domain`, `gwp_mono_domain`,
`twp_mono_domain`, in `NoStepIndex/Inv/FUpd.lean`, `NoStepIndex/Program/World.lean` and
`NoStepIndex/Program/Total/Judgment.lean`), in particular over
a larger cut and over the whole domain `NSet.univ` (`fupd_cut_mono`, `gwp_cut_mono`,
`twp_cut_mono`, `fupd_cut_univ`, ...).

Finally rank inference (`HasRank`, `NoStepIndex/Tower/HasRank.lean`) is extended to masked updates
and weakest preconditions over a cut `cut a`: the rank found is the maximum of `a` and the ranks
of the postcondition (and of the program parameters, `ProgramRank`), provided the masks are below
`a` (`MaskBelow`, found by instance search for the masks built from `cut a` by difference and
union) and, for `pwp`, the interface preserves fitting at the rank found (`HasRank.pwp_iface`). -/

noncomputable section

namespace NoStepIndex
open Iris Iris.BI ORA Registry
open Iris.ProgramLogic Iris.ProgramLogic.Language

universe u

section
variable {I : Type u} [Rank I] {B : Type u} [UCMRA B] {U : Type u → Type u}

/-! ## Reuse over a larger cut -/

section CutMono

variable {d : Label I B U → IProp I B U} {a b : I} {E E₁ E₂ : NSet (IName I)}
  {P : IProp I B U}

/-- Every cut is contained in the whole domain. -/
theorem cut_subset_univ (a : I) : NSet.Subset (cut a) NSet.univ := fun _ _ => trivial

/-- A masked update over a cut is one over any larger cut. -/
theorem fupd_cut_mono (h : a ≤ b) : fupd (cut a) d E₁ E₂ P ⊢ fupd (cut b) d E₁ E₂ P :=
  fupd_mono_domain (cut_mono h)

/-- A masked update over a cut is one over the whole domain. -/
theorem fupd_cut_univ : fupd (cut a) d E₁ E₂ P ⊢ fupd NSet.univ d E₁ E₂ P :=
  fupd_mono_domain (cut_subset_univ a)

variable {Expr State Obs Val : Type _} [Language Expr State Obs Val]
  [ProgramG (IProp I B U) State Val] {e : Expr} {Φ : Val → IProp I B U}
  {J : Iface (IProp I B U) (IName I) Expr Val}
  {r g : NSet (IName I) × Expr × (Val → IProp I B U) → IProp I B U}

/-- A weakest precondition over a cut is one over any larger cut, at all hypotheses. -/
theorem gwp_cut_mono (h : a ≤ b) : gwp (cut a) d J r g E e Φ ⊢ gwp (cut b) d J r g E e Φ :=
  gwp_mono_domain (cut_mono h)

/-- A weakest precondition over a cut is one over the whole domain, at all hypotheses. -/
theorem gwp_cut_univ : gwp (cut a) d J r g E e Φ ⊢ gwp NSet.univ d J r g E e Φ :=
  gwp_mono_domain (cut_subset_univ a)

/-- A total weakest precondition over a cut is one over any larger cut. -/
theorem twp_cut_mono (h : a ≤ b) : twp (cut a) d E e Φ ⊢ twp (cut b) d E e Φ :=
  twp_mono_domain (cut_mono h)

/-- A total weakest precondition over a cut is one over the whole domain. -/
theorem twp_cut_univ : twp (cut a) d E e Φ ⊢ twp NSet.univ d E e Φ :=
  twp_mono_domain (cut_subset_univ a)

end CutMono

/-! ## The atoms of the registry -/

section Atoms

variable {b : I} {k : IName I} {c : Label I B U} {E S A N : NSet (IName I)}

/-- A tag holds only for a label of the rank of the name. -/
theorem rank_eq_of_tag_holds {w : World I B U}
    (h : (Registry.tag (PROP := IProp I B U) k c).holds w) : c.1 = k.1 :=
  (Pred.and_holds.mp h).1.1

/-- A label of a name of rank `s < b` fits at `b`. -/
theorem fits_tagAt {s : I} (hs : s < b) (i : Name) (x : LabelAt B U s) :
    Fits b (tagAt s i x) :=
  fits_ownM (livesBelow_cell hs i _)

/-- The tag of a name below `b` fits at `b`. -/
theorem fits_tag (hk : k.1 < b) : Fits b (Registry.tag (PROP := IProp I B U) k c) :=
  fits_pure_and fun (e : c.1 = k.1) => fits_tagAt (e ▸ hk) k.2 c.2

/-- A proposition that holds somewhere and owns a tag of the name `k` does not fit at the rank of
`k`: the tag lives in the registry of rank `k.1`, which the projection below `k.1` forgets. So
such a proposition is the lift of no raw predicate of rank `k.1` (`fits_iff_exists_lift`). -/
theorem not_fits_of_entails_tag {P : IProp I B U} (hP : P ⊢ ∃ c, Registry.tag k c)
    {w : World I B U} (hw : P.holds w) : ¬Fits k.1 P := by
  intro hF
  have hv : ✓ w := P.holds_valid hw
  have hs : ✓ sect k.1 (proj k.1 w) := sect_valid (proj_valid hv)
  obtain ⟨⟨s, x⟩, ht⟩ := Pred.exists_holds.mp (hP _ (hF _ _ hv hs (proj_sect_proj k.1 w).symm hw))
  obtain ⟨he, ho⟩ := Pred.and_holds.mp ht
  obtain ⟨e, -⟩ := Pred.pure_holds.mp he
  change s = k.1 at e
  subst e
  have h := (World.ord_iff.mp (Pred.ownM_holds.mp ho).2).2 k.1 k.2
  rw [World.cell_apply_self, sect_eq_glue, glue_snd_of_not_lt _ _ (Rank.lt_irrefl k.1)] at h
  exact Cell.not_tag_ord_unit x h

/-- The same for a tag of a hidden name: a proposition that holds somewhere and owns a tag of
some name of rank `r` (as an invariant handle in a namespace of rank `r` does) does not fit at
`r`. -/
theorem not_fits_of_entails_exists_tag {r : I} {P : IProp I B U}
    (hP : P ⊢ ∃ (k : IName I) (c : Label I B U), ⌜k.1 = r⌝ ∧ Registry.tag k c)
    {w : World I B U} (hw : P.holds w) : ¬Fits r P := by
  intro hF
  have hv : ✓ w := P.holds_valid hw
  have hs : ✓ sect r (proj r w) := sect_valid (proj_valid hv)
  obtain ⟨k, hk⟩ := Pred.exists_holds.mp (hP _ (hF _ _ hv hs (proj_sect_proj r w).symm hw))
  obtain ⟨⟨s, x⟩, hc⟩ := Pred.exists_holds.mp hk
  obtain ⟨hkr, ht⟩ := Pred.and_holds.mp hc
  obtain ⟨hkr, -⟩ := Pred.pure_holds.mp hkr
  subst hkr
  obtain ⟨he, ho⟩ := Pred.and_holds.mp ht
  obtain ⟨e, -⟩ := Pred.pure_holds.mp he
  change s = k.1 at e
  subst e
  have h := (World.ord_iff.mp (Pred.ownM_holds.mp ho).2).2 k.1 k.2
  rw [World.cell_apply_self, sect_eq_glue, glue_snd_of_not_lt _ _ (Rank.lt_irrefl k.1)] at h
  exact Cell.not_tag_ord_unit x h

/-- The enabled tokens of a mask below `b` fit at `b`. -/
theorem fits_ownE (h : NSet.Subset E (cut b)) : Fits b (Registry.ownE (PROP := IProp I B U) E) :=
  fits_ownM (enW_livesBelow h)

/-- The disabled token of a name below `b` fits at `b`. -/
theorem fits_ownD (hk : k.1 < b) : Fits b (Registry.ownD (PROP := IProp I B U) k) :=
  fits_ownM (livesBelow_cell hk k.2 _)

/-- The pending cells of a domain below `b` fit at `b`. -/
theorem fits_pend (h : NSet.Subset S (cut b)) :
    Fits b (Registry.pend (PROP := IProp I B U) S A) :=
  fits_ownM (pendW_livesBelow h)

/-- An invariant in a namespace below `b` fits at `b`, whatever its label. -/
theorem fits_inv (h : NSet.Subset N (cut b)) : Fits b (inv (PROP := IProp I B U) N c) :=
  Fits.exists fun k => fits_pure_sep fun hk => fits_tag (h k hk)

end Atoms

/-! ## World satisfaction and masked updates -/

section WSat

variable {D : (r : I) → U (Carrier B U r) → IProp I B U} {b : I} {k : IName I}
  {S E₁ E₂ : NSet (IName I)} {P : IProp I B U}

/-- The entry of world satisfaction of a name below `b` fits at `b`: its decoded label has the
rank `r < b` of the name, so it fits at `Rank.succ r ≤ b`. -/
theorem fits_wsatEntry [Stratified D] (hk : k.1 < b) : Fits b (wsatEntry (dec D) k) := by
  refine Fits.exists fun c => ?_
  by_cases e : c.1 = k.1
  · have hc : Fits b (dec D c) := (fits_dec c).mono (Rank.succ_le_of_lt (e ▸ hk))
    exact (fits_tag hk).sep ((hc.sep (fits_ownD hk)).or
      (fits_ownE (NSet.single_subset (S := cut b) hk)))
  · exact fits_of_forall_not_holds
      (sep_not_holds_of_left fun _ hw => e (rank_eq_of_tag_holds hw)) b

/-- World satisfaction over a domain below `b` fits at `b`. -/
theorem fits_wsat_of [Stratified D] (hS : NSet.Subset S (cut b)) : Fits b (wsat S (dec D)) := by
  rw [wsat_eq]
  exact Fits.exists fun l => fits_pure_sep fun hl =>
    (fits_pend hS).sep (Fits.bigSepL_mem fun _ k hk => fits_wsatEntry (hS k (hl.2 k hk)))

/-- World satisfaction over the cut at `b` fits at `b`. -/
theorem fits_wsat [Stratified D] : Fits b (wsat (cut b) (dec D)) :=
  fits_wsat_of (NSet.Subset.refl _)

/-- A masked update whose world satisfaction, masks and postcondition fit at `b` fits at `b`. -/
theorem fits_fupd_of {S : NSet (IName I)} {d : Label I B U → IProp I B U}
    (hw : Fits b (wsat S d)) (h₁ : NSet.Subset E₁ (cut b)) (h₂ : NSet.Subset E₂ (cut b))
    (hP : Fits b P) : Fits b (fupd S d E₁ E₂ P) :=
  (hw.sep (fits_ownE h₁)).wand (hw.sep ((fits_ownE h₂).sep hP)).bupd

/-- A masked update over the cut at `b`, with masks below `b` and a postcondition that fits at
`b`, fits at `b`. -/
theorem fits_fupd [Stratified D] (h₁ : NSet.Subset E₁ (cut b)) (h₂ : NSet.Subset E₂ (cut b))
    (hP : Fits b P) : Fits b (fupd (cut b) (dec D) E₁ E₂ P) :=
  fits_fupd_of fits_wsat h₁ h₂ hP

end WSat

/-! ## Weakest preconditions -/

section WeakestPre

variable {Expr State Obs Val : Type _} [Language Expr State Obs Val]
  [ProgramG (IProp I B U) State Val]
variable {D : (r : I) → U (Carrier B U r) → IProp I B U} {b : I} {S E : NSet (IName I)}
  {d : Label I B U → IProp I B U}
  {e : Expr} {Φ : Val → IProp I B U}

/-- The step functional of the weakest precondition preserves fitting at `b` on the indices
with a mask below `b` and a postcondition that fits at `b`. -/
theorem fits_wpPre (hw : Fits b (wsat S d)) (hS : NSet.Subset S (cut b))
    (hσ : ∀ σ : State, Fits b (stateInterp (PROP := IProp I B U) σ))
    (hfork : ∀ v : Val, Fits b (forkPost (PROP := IProp I B U) v))
    (X : NSet (IName I) × Expr × (Val → IProp I B U) → IProp I B U)
    (hX : ∀ a, (NSet.Subset a.1 (cut b) ∧ ∀ v, Fits b (a.2.2 v)) → Fits b (X a))
    (a : NSet (IName I) × Expr × (Val → IProp I B U))
    (ha : NSet.Subset a.1 (cut b) ∧ ∀ v, Fits b (a.2.2 v)) : Fits b (wpPre S d X a) := by
  obtain ⟨E, e, Φ⟩ := a
  obtain ⟨hE, hΦ⟩ := ha
  cases h : toVal e with
  | some v =>
    rw [wpPre_of_toVal_some h]
    exact fits_fupd_of hw hE hE (hΦ v)
  | none =>
    rw [wpPre_of_toVal_none h]
    refine Fits.forall fun σ => (hσ σ).wand (fits_fupd_of hw hE (NSet.empty_subset _)
      ((fits_pure _ _).sep (Fits.forall fun obs => Fits.forall fun e₂ => Fits.forall fun σ₂ =>
        Fits.forall fun efs => (fits_pure _ _).wand (fits_fupd_of hw (NSet.empty_subset _) hE
          ((hσ σ₂).sep ((hX (E, e₂, Φ) ⟨hE, hΦ⟩).sep
            (Fits.bigSepL fun _ ef => hX (S, ef, forkPost) ⟨hS, hfork⟩)))))))

/-- A total weakest precondition whose domain, world satisfaction, program parameters, mask and
postcondition fit at `b` fits at `b`. -/
theorem fits_twp_of (hw : Fits b (wsat S d)) (hS : NSet.Subset S (cut b))
    (hσ : ∀ σ : State, Fits b (stateInterp (PROP := IProp I B U) σ))
    (hfork : ∀ v : Val, Fits b (forkPost (PROP := IProp I B U) v))
    (hE : NSet.Subset E (cut b)) (hΦ : ∀ v, Fits b (Φ v)) : Fits b (twp S d E e Φ) :=
  fits_lfp_of (fun a => NSet.Subset a.1 (cut b) ∧ ∀ v, Fits b (a.2.2 v)) wpPre_mono
    (fits_wpPre hw hS hσ hfork) (a := (E, e, Φ)) ⟨hE, hΦ⟩

/-- A total weakest precondition over the cut at `b`, with a mask below `b`, a postcondition that
fits at `b`, and program parameters that fit at `b`, fits at `b`. -/
theorem fits_twp [Stratified D]
    (hσ : ∀ σ : State, Fits b (stateInterp (PROP := IProp I B U) σ))
    (hfork : ∀ v : Val, Fits b (forkPost (PROP := IProp I B U) v))
    (hE : NSet.Subset E (cut b)) (hΦ : ∀ v, Fits b (Φ v)) :
    Fits b (twp (cut b) (dec D) E e Φ) :=
  fits_twp_of fits_wsat (NSet.Subset.refl _) hσ hfork hE hΦ

variable {J : Iface (IProp I B U) (IName I) Expr Val}
  {X : NSet (IName I) × Expr × (Val → IProp I B U) → IProp I B U}

/-- One step of the weakest precondition preserves fitting at `b` on the indices with a mask
below `b` and a postcondition that fits at `b`, if the interface does. -/
theorem fits_wpStep (hw : Fits b (wsat S d)) (hS : NSet.Subset S (cut b))
    (hσ : ∀ σ : State, Fits b (stateInterp (PROP := IProp I B U) σ))
    (hfork : ∀ v : Val, Fits b (forkPost (PROP := IProp I B U) v))
    (hJ : ∀ X, (∀ a, (NSet.Subset a.1 (cut b) ∧ ∀ v, Fits b (a.2.2 v)) → Fits b (X a)) →
      ∀ a, (NSet.Subset a.1 (cut b) ∧ ∀ v, Fits b (a.2.2 v)) → Fits b (J X a))
    (X : NSet (IName I) × Expr × (Val → IProp I B U) → IProp I B U)
    (hX : ∀ a, (NSet.Subset a.1 (cut b) ∧ ∀ v, Fits b (a.2.2 v)) → Fits b (X a))
    (a : NSet (IName I) × Expr × (Val → IProp I B U))
    (ha : NSet.Subset a.1 (cut b) ∧ ∀ v, Fits b (a.2.2 v)) : Fits b (wpStep S d J X a) := by
  obtain ⟨E, e, Φ⟩ := a
  exact fits_fupd_of hw ha.1 ha.1 ((fits_wpPre hw hS hσ hfork X hX _ ha).or (hJ X hX _ ha))

/-- A weakest precondition at the empty hypothesis, against a composable interface, whose
domain, world satisfaction, program parameters, mask and postcondition fit at `b` fits at `b`, if
the interface preserves fitting at `b`: it is the greatest fixed point of its step
(`pwp_eq_gfp`). -/
theorem fits_pwp_of [J.Composable] (hw : Fits b (wsat S d)) (hS : NSet.Subset S (cut b))
    (hσ : ∀ σ : State, Fits b (stateInterp (PROP := IProp I B U) σ))
    (hfork : ∀ v : Val, Fits b (forkPost (PROP := IProp I B U) v))
    (hJ : ∀ X, (∀ a, (NSet.Subset a.1 (cut b) ∧ ∀ v, Fits b (a.2.2 v)) → Fits b (X a)) →
      ∀ a, (NSet.Subset a.1 (cut b) ∧ ∀ v, Fits b (a.2.2 v)) → Fits b (J X a))
    (hE : NSet.Subset E (cut b)) (hΦ : ∀ v, Fits b (Φ v)) : Fits b (pwp S d J ⊥ E e Φ) := by
  have h : pwp S d J ⊥ E e Φ = gfp (wpStep S d J) (E, e, Φ) := congrFun pwp_eq_gfp (E, e, Φ)
  rw [h]
  exact fits_gfp_of (fun a => NSet.Subset a.1 (cut b) ∧ ∀ v, Fits b (a.2.2 v)) wpStep_mono
    (fun W hW => fits_wpStep hw hS hσ hfork hJ W hW) (a := (E, e, Φ)) ⟨hE, hΦ⟩

/-- A weakest precondition at the empty hypothesis over the cut at `b`, against a composable
interface that preserves fitting at `b`, with a mask below `b`, a postcondition that fits at `b`
and program parameters that fit at `b`, fits at `b`: it can be stored in an invariant of rank
`b`. -/
theorem fits_pwp_bot [Stratified D] [J.Composable]
    (hσ : ∀ σ : State, Fits b (stateInterp (PROP := IProp I B U) σ))
    (hfork : ∀ v : Val, Fits b (forkPost (PROP := IProp I B U) v))
    (hJ : ∀ X, (∀ a, (NSet.Subset a.1 (cut b) ∧ ∀ v, Fits b (a.2.2 v)) → Fits b (X a)) →
      ∀ a, (NSet.Subset a.1 (cut b) ∧ ∀ v, Fits b (a.2.2 v)) → Fits b (J X a))
    (hE : NSet.Subset E (cut b)) (hΦ : ∀ v, Fits b (Φ v)) :
    Fits b (pwp (cut b) (dec D) J ⊥ E e Φ) :=
  fits_pwp_of fits_wsat (NSet.Subset.refl _) hσ hfork hJ hE hΦ

omit [ProgramG (IProp I B U) State Val] in
/-- The interface of a call specification preserves fitting at `b` if the specification
does: for a family that fits at `b`, a mask below `b` and a postcondition that fits at `b`. -/
theorem fits_callSpec_iface (C : CallSpec (IProp I B U) (IName I) Expr Val)
    (hC : ∀ X, (∀ a, (NSet.Subset a.1 (cut b) ∧ ∀ v, Fits b (a.2.2 v)) → Fits b (X a)) →
      ∀ E e Q, NSet.Subset E (cut b) → (∀ v, Fits b (Q v)) → Fits b (C.spec X E e Q))
    (X : NSet (IName I) × Expr × (Val → IProp I B U) → IProp I B U)
    (hX : ∀ a, (NSet.Subset a.1 (cut b) ∧ ∀ v, Fits b (a.2.2 v)) → Fits b (X a))
    (a : NSet (IName I) × Expr × (Val → IProp I B U))
    (ha : NSet.Subset a.1 (cut b) ∧ ∀ v, Fits b (a.2.2 v)) : Fits b (C.iface X a) := by
  obtain ⟨E, e, Φ⟩ := a
  rw [CallSpec.iface_eq]
  exact Fits.exists fun ctx => Fits.exists fun e' => (fits_pure _ _).sep
    (hC X hX E e' _ ha.1 fun v => hX _ ⟨ha.1, ha.2⟩)

/-- A weakest precondition that is inductive in its steps and coinductive at named points (the
mixed fixed point of `Fixpoint/Linking.lean` with the step functional `wpPre` as its step
operator; the operator `C` of named points may include an interface), over the cut at `b`, with
a mask below `b`, a postcondition that fits at `b` and program parameters that fit at `b`, fits
at `b` if `C` preserves fitting at `b`: it can be stored in an invariant of rank `b`. -/
theorem fits_mixedFix_wpPre [Stratified D]
    {C : (NSet (IName I) × Expr × (Val → IProp I B U) → IProp I B U) →
      NSet (IName I) × Expr × (Val → IProp I B U) → IProp I B U}
    (hσ : ∀ σ : State, Fits b (stateInterp (PROP := IProp I B U) σ))
    (hfork : ∀ v : Val, Fits b (forkPost (PROP := IProp I B U) v)) (hJm : Mono C)
    (hJ : ∀ X, (∀ a, (NSet.Subset a.1 (cut b) ∧ ∀ v, Fits b (a.2.2 v)) → Fits b (X a)) →
      ∀ a, (NSet.Subset a.1 (cut b) ∧ ∀ v, Fits b (a.2.2 v)) → Fits b (C X a))
    (hE : NSet.Subset E (cut b)) (hΦ : ∀ v, Fits b (Φ v)) :
    Fits b (mixedFix (wpPre (cut b) (dec D)) C (E, e, Φ)) :=
  fits_mixedFix_of (fun a => NSet.Subset a.1 (cut b) ∧ ∀ v, Fits b (a.2.2 v)) wpPre_mono hJm
    (fits_wpPre fits_wsat (NSet.Subset.refl _) hσ hfork) hJ (a := (E, e, Φ)) ⟨hE, hΦ⟩

end WeakestPre

/-! ## Interfaces that preserve fitting -/

section fitsAt

variable {Expr State Obs Val : Type _} [Language Expr State Obs Val]
variable {b : I}

/-- The interface `J` is composable and preserves fitting at `b`: for a family of continuations
that fits at `b` on the configurations with a mask below `b` and a postcondition that fits at `b`,
the operations of `J` at such a configuration fit at `b`. This is the hypothesis on the interface
of `fits_pwp_bot` (composability makes the weakest precondition at the empty hypothesis the
greatest fixed point of its step). -/
class Iface.FitsAt (J : Iface (IProp I B U) (IName I) Expr Val) (b : I) : Prop
    extends Iface.Composable (State := State) (Obs := Obs) J where
  /-- The interface preserves fitting at `b`. -/
  fits : ∀ X : NSet (IName I) × Expr × (Val → IProp I B U) → IProp I B U,
    (∀ a, (NSet.Subset a.1 (cut b) ∧ ∀ v, Fits b (a.2.2 v)) → Fits b (X a)) →
      ∀ a, (NSet.Subset a.1 (cut b) ∧ ∀ v, Fits b (a.2.2 v)) → Fits b (J X a)

variable {J₁ J₂ : Iface (IProp I B U) (IName I) Expr Val}

/-- The empty interface preserves fitting at every rank. -/
instance Iface.FitsAt.empty (b : I) :
    (∅ : Iface (IProp I B U) (IName I) Expr Val).FitsAt (State := State) (Obs := Obs) b where
  fits _ _ _ _ := fits_false b

/-- The union of two interfaces that preserve fitting at `b` preserves fitting at `b`. -/
instance Iface.FitsAt.union [h₁ : J₁.FitsAt (State := State) (Obs := Obs) b]
    [h₂ : J₂.FitsAt (State := State) (Obs := Obs) b] :
    (J₁ ∪ J₂).FitsAt (State := State) (Obs := Obs) b where
  fits X hX a ha := (h₁.fits X hX a ha).or (h₂.fits X hX a ha)

end fitsAt

section fitsPwp

variable {Expr State Obs Val : Type _} [Language Expr State Obs Val]
  [ProgramG (IProp I B U) State Val]
variable {D : (r : I) → U (Carrier B U r) → IProp I B U}
  {J : Iface (IProp I B U) (IName I) Expr Val} {b : I} {E : NSet (IName I)}
  {e : Expr} {Φ : Val → IProp I B U}

/-- A weakest precondition at the empty hypothesis over the cut at `b`, against a composable
interface that preserves fitting at `b`, with a mask below `b`, a postcondition that fits at `b`
and program parameters that fit at `b`, fits at `b`. -/
theorem fits_pwp_iface [Stratified D] [J.FitsAt b]
    (hσ : ∀ σ : State, Fits b (stateInterp (PROP := IProp I B U) σ))
    (hfork : ∀ v : Val, Fits b (forkPost (PROP := IProp I B U) v))
    (hE : NSet.Subset E (cut b)) (hΦ : ∀ v, Fits b (Φ v)) :
    Fits b (pwp (cut b) (dec D) J ⊥ E e Φ) :=
  fits_pwp_bot hσ hfork (Iface.FitsAt.fits State Obs) hE hΦ

end fitsPwp

/-! ## Rank inference for masked updates and weakest preconditions -/

/-- The mask `E` is a set of names of rank below `a`. Instance search finds it for the cut at `a`,
the empty mask, and differences and unions of such masks; other masks need a local instance
(`MaskBelow.mk`). -/
class MaskBelow (E : NSet (IName I)) (a : I) : Prop where
  /-- The mask is contained in the cut. -/
  subset : NSet.Subset E (cut a)

namespace MaskBelow

/-- The cut at `a` is below `a`. -/
instance cut (a : I) : MaskBelow (NoStepIndex.cut a) a := ⟨NSet.Subset.refl _⟩

/-- The empty mask is below every rank. -/
instance empty (a : I) : MaskBelow (NSet.empty : NSet (IName I)) a := ⟨NSet.empty_subset _⟩

/-- A difference of a mask below `a` is below `a`. -/
instance diff {E F : NSet (IName I)} {a : I} [h : MaskBelow E a] : MaskBelow (NSet.diff E F) a :=
  ⟨(NSet.diff_subset E F).trans h.subset⟩

/-- The union of two masks below `a` is below `a`. -/
instance union {E F : NSet (IName I)} {a : I} [hE : MaskBelow E a] [hF : MaskBelow F a] :
    MaskBelow (NSet.union E F) a :=
  ⟨fun k hk => hk.elim (hE.subset k) (hF.subset k)⟩

/-- A mask below `a` is below every rank above `a`. -/
theorem mono {E : NSet (IName I)} {a b : I} [h : MaskBelow E a] (hab : a ≤ b) :
    NSet.Subset E (NoStepIndex.cut b) :=
  h.subset.trans (cut_mono hab)

end MaskBelow

/-- The program parameters (the state interpretation and the postcondition of forked threads)
fit at rank `s`, found by instance search. -/
class ProgramRank (I : Type u) [Rank I] (B : Type u) [UCMRA B] (U : Type u → Type u)
    (State Val : Type _)
    [ProgramG (IProp I B U) State Val] (s : outParam I) : Prop where
  /-- The state interpretation fits at `s`. -/
  fits_stateInterp : ∀ σ : State, Fits s (stateInterp (PROP := IProp I B U) σ)
  /-- The postcondition of forked threads fits at `s`. -/
  fits_forkPost : ∀ v : Val, Fits s (forkPost (PROP := IProp I B U) v)

namespace HasRank

variable {D : (r : I) → U (Carrier B U r) → IProp I B U} {a r s t t' : I}
  {E E₁ E₂ : NSet (IName I)} {P : IProp I B U}

/-- A masked update over the cut at `a` with masks below `a` has the rank of the maximum of `a`
and the rank of its postcondition. -/
instance fupd [Stratified D] [HasRank P r] [MaskBelow E₁ a] [MaskBelow E₂ a]
    [e : RankEq (Rank.max a r) t] : HasRank (NoStepIndex.fupd (cut a) (dec D) E₁ E₂ P) t :=
  ⟨e.eq ▸ fits_fupd_of (fits_wsat_of (cut_mono (Rank.le_max_left a r)))
    (MaskBelow.mono (Rank.le_max_left a r)) (MaskBelow.mono (Rank.le_max_left a r))
    (fits_of_le (Rank.le_max_right a r))⟩

variable {Expr State Obs Val : Type _} [Language Expr State Obs Val]
  [ProgramG (IProp I B U) State Val] {e : Expr} {Φ : Val → IProp I B U}

variable {J : Iface (IProp I B U) (IName I) Expr Val}

/-- The rank of a weakest precondition at the empty hypothesis over the cut at `a`, against an
interface that preserves fitting at the rank found, as a fitting statement: the maximum of `a`,
the rank of the program parameters and the rank of the postcondition. -/
theorem fits_pwp_iface_max [Stratified D] [ProgramRank I B U State Val s]
    [∀ v, HasRank (Φ v) r] [MaskBelow E a] [J.FitsAt (Rank.max a (Rank.max s r))] :
    Fits (Rank.max a (Rank.max s r)) (NoStepIndex.pwp (cut a) (dec D) J ⊥ E e Φ) := by
  have ha := Rank.le_max_left a (Rank.max s r)
  have hs := Rank.le_trans (Rank.le_max_left s r) (Rank.le_max_right a (Rank.max s r))
  have hr := Rank.le_trans (Rank.le_max_right s r) (Rank.le_max_right a (Rank.max s r))
  exact fits_pwp_of (fits_wsat_of (cut_mono ha)) (cut_mono ha)
    (fun σ => (ProgramRank.fits_stateInterp σ).mono hs)
    (fun v => (ProgramRank.fits_forkPost v).mono hs) (Iface.FitsAt.fits State Obs)
    (MaskBelow.mono ha) (fun v => fits_of_le hr)

/-- A weakest precondition at the empty hypothesis over the cut at `a` with a mask below `a`,
against an interface that preserves fitting at the rank found (the empty interface:
`Iface.FitsAt.empty`), has the rank of the maximum of `a`, the rank of the program parameters and
the rank of the postcondition. -/
instance pwp_iface [Stratified D] [ProgramRank I B U State Val s]
    [∀ v, HasRank (Φ v) r] [MaskBelow E a] [e₁ : RankEq (Rank.max s r) t']
    [e₂ : RankEq (Rank.max a t') t] [J.FitsAt t] :
    HasRank (NoStepIndex.pwp (cut a) (dec D) J ⊥ E e Φ) t := by
  obtain ⟨h₁⟩ := e₁
  obtain ⟨h₂⟩ := e₂
  subst h₁ h₂
  exact ⟨fits_pwp_iface_max⟩

/-- The rank of a total weakest precondition over the cut at `a`, as a fitting statement. -/
theorem fits_twp_max [Stratified D] [ProgramRank I B U State Val s] [∀ v, HasRank (Φ v) r]
    [MaskBelow E a] : Fits (Rank.max a (Rank.max s r)) (twp (cut a) (dec D) E e Φ) := by
  have ha := Rank.le_max_left a (Rank.max s r)
  have hs := Rank.le_trans (Rank.le_max_left s r) (Rank.le_max_right a (Rank.max s r))
  have hr := Rank.le_trans (Rank.le_max_right s r) (Rank.le_max_right a (Rank.max s r))
  exact fits_twp_of (fits_wsat_of (cut_mono ha)) (cut_mono ha)
    (fun σ => (ProgramRank.fits_stateInterp σ).mono hs)
    (fun v => (ProgramRank.fits_forkPost v).mono hs) (MaskBelow.mono ha)
    (fun v => fits_of_le hr)

/-- A total weakest precondition over the cut at `a` with a mask below `a` has the rank of the
maximum of `a`, the rank of the program parameters and the rank of the postcondition. -/
instance twp [Stratified D] [ProgramRank I B U State Val s] [∀ v, HasRank (Φ v) r]
    [MaskBelow E a] [e₁ : RankEq (Rank.max s r) t'] [e₂ : RankEq (Rank.max a t') t] :
    HasRank (NoStepIndex.twp (cut a) (dec D) E e Φ) t :=
  ⟨e₂.eq ▸ e₁.eq ▸ fits_twp_max⟩

end HasRank

end

end NoStepIndex

end

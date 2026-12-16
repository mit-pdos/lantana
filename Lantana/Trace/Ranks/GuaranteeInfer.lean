/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.Trace.GuaranteeInfer
public import Lantana.Trace.Ranks.TemporalFormulaRun

/-! # Inferring guarantees: the temporal formulas

The instances of `GuarOfAt` and `IntoGuarAt` for the temporal formulas compare a rank, that of
their content with the level `s` (`RankLe`), which a world decides by evaluation
(`RankLe.offset`, `Lantana.BaseLogic.Ranks.OrdinalRank`); an instance at a rank holds above it
(`GuarOfAt.mono_rank`). Examples close the file. -/
@[expose] public noncomputable section

namespace Lantana

open Iris Iris.BI NoStepIndex
open Iris.ProgramLogic (Language)
open Lantana.Model
open Iris.Std LawfulPartialMap
open scoped Lantana.TrProp

universe u

variable {Expr State Event Val : Type} {GF : WorldSig} [Language Expr State Event Val]
variable [Crash Expr State Event Val] {Idx : Type} [InvGS GF] [ModelGS_gen Idx GF.G]
  [TemporalGS_gen Expr State Event GF.I GF.G] [StateInterp_gen Expr State Event (IProp GF)]
  [Fairness.Assumptions Idx Expr State]

/-- An instance at the rank `r` holds at every rank above `r`: the instance of a definition at the
ranks above its own, from the instance at its own rank found by unfolding it. -/
theorem GuarOfAt.mono_rank {r s : GF.I} {P : IProp GF} {G : TrProp (EventCfg Expr State Event)}
    [hr : RankLe r s] (h : GuarOfAt r P G) : GuarOfAt s P G :=
  ⟨h.guar_of.trans (guarAt_mono_rank hr.le)⟩

theorem IntoGuarAt.mono_rank {r s : GF.I} {P : IProp GF} {G : TrProp (EventCfg Expr State Event)}
    [hr : RankLe r s] (h : IntoGuarAt r P G) : IntoGuarAt s P G :=
  ⟨h.into_guar.trans (guarAt_mono_rank hr.le)⟩

/-! ## Inference -/

section Infer
variable {N : Namespace} {k : OblId} {q : Qp} {P Q : IProp GF} {r r' s : GF.I}

/-- A leaf that reads a registered entry: the rank `r` of its content is below `s`. -/
instance guarOfAt_alwaysIGuar (G : TrProp (EventCfg Expr State Event)) [HasRank P r]
    [hr : RankLe (Rank.succ r) s] :
    GuarOfAt s (alwaysIGuar (Expr := Expr) (State := State) N P G) (□ₜ G) :=
  ⟨guarAt_alwaysIGuarAt (Rank.succ_le_iff.mp hr.le)⟩

instance guarOfAt_alwaysIAs (V : IProp GF) [HasRank P r] [HasRank V r']
    [hr : RankLe (Rank.succ r) s] (G : TrProp (EventCfg Expr State Event)) [GuarOfAt r' V G] :
    GuarOfAt s (alwaysIAs (Expr := Expr) (State := State) N P V) (□ₜ G) :=
  ⟨guarAt_alwaysIAs_valid (Rank.succ_le_iff.mp hr.le) GuarOfAt.guar_of⟩

instance guarOfAt_alwaysI [HasRank P r] [hr : RankLe (Rank.succ r) s]
    (G : TrProp (EventCfg Expr State Event)) [GuarOfAt r P G] :
    GuarOfAt s (alwaysI (Expr := Expr) (State := State) N P) (□ₜ G) :=
  ⟨guarAt_alwaysI_valid (Rank.succ_le_iff.mp hr.le) GuarOfAt.guar_of⟩

/-- A leaf that reads a registered until: its level `t` is below `s`. -/
instance guarOfAt_untilIGuar (t : GF.I) (G₁ G₂ : TrProp (EventCfg Expr State Event))
    [HasRank P r] [hr : RankLe (Rank.succ t) s] :
    GuarOfAt s (untilIGuar (Expr := Expr) (State := State) t N k q P Q G₁ G₂) (G₁ Uₜ G₂) :=
  ⟨guarAt_untilIGuar (Rank.succ_le_iff.mp hr.le)⟩

instance guarOfAt_untilI [HasRank P r] [HasRank Q r'] [hr : RankLe (Rank.succ (max r r')) s]
    (G₁ G₂ : TrProp (EventCfg Expr State Event)) [GuarOfAt r P G₁] [GuarOfAt r' Q G₂] :
    GuarOfAt s (untilI (Expr := Expr) (State := State) N k q P Q) (G₁ Uₜ G₂) :=
  ⟨guarAt_untilI_valid (Rank.succ_le_iff.mp hr.le) GuarOfAt.guar_of GuarOfAt.guar_of⟩

/-- A finally is inferred as such (`finallyI` is not unfolded by instance search). -/
instance guarOfAt_finallyI [HasRank Q r'] [hr : RankLe (Rank.succ r') s]
    (G : TrProp (EventCfg Expr State Event)) [GuarOfAt r' Q G] :
    GuarOfAt s (finallyI (Expr := Expr) (State := State) N k q Q) (◇ₜ G) :=
  ⟨guarAt_finallyI_valid (Rank.succ_le_iff.mp hr.le) guarAt_true GuarOfAt.guar_of⟩

/-- A done until has no left formula: it is inferred as a finally. -/
instance guarOfAt_untilIDoneGuar (t : GF.I) (G₂ : TrProp (EventCfg Expr State Event))
    [hr : RankLe t s] :
    GuarOfAt s (untilIDoneGuar (Expr := Expr) (State := State) t k Q G₂) (◇ₜ G₂) :=
  ⟨guarAt_untilIDoneGuar hr.le ⌜True⌝ₜ⟩

instance guarOfAt_untilIDone [HasRank Q r'] [hr : RankLe r' s]
    (G₂ : TrProp (EventCfg Expr State Event)) [GuarOfAt r' Q G₂] :
    GuarOfAt s (untilIDone (Expr := Expr) (State := State) k Q) (◇ₜ G₂) :=
  ⟨guarAt_untilIDone_valid hr.le ⌜True⌝ₜ GuarOfAt.guar_of⟩

end Infer

/-! ## Checking against a target -/

section Check
variable {N : Namespace} {k : OblId} {q : Qp} {P Q : IProp GF} {r r' s : GF.I}

/-- The canonical trace property at the rank `r` found for `P`, at every rank above it. -/
instance intoGuarAt_canon [HasRank P r] [hr : RankLe r s] :
    IntoGuarAt s P (TrProp.canon (Expr := Expr) (State := State) P) :=
  ⟨(guarAt_canon r P).trans (guarAt_mono_rank hr.le)⟩

instance intoGuarAt_alwaysIGuar (G : TrProp (EventCfg Expr State Event)) [HasRank P r]
    [hr : RankLe (Rank.succ r) s] :
    IntoGuarAt s (alwaysIGuar (Expr := Expr) (State := State) N P G) (□ₜ G) :=
  ⟨guarAt_alwaysIGuarAt (Rank.succ_le_iff.mp hr.le)⟩

instance intoGuarAt_alwaysIAs (V : IProp GF) (G : TrProp (EventCfg Expr State Event))
    [HasRank P r] [HasRank V r'] [hr : RankLe (Rank.succ r) s] [IntoGuarAt r' V G] :
    IntoGuarAt s (alwaysIAs (Expr := Expr) (State := State) N P V) (□ₜ G) :=
  ⟨guarAt_alwaysIAs_valid (Rank.succ_le_iff.mp hr.le) IntoGuarAt.into_guar⟩

instance intoGuarAt_alwaysI (G : TrProp (EventCfg Expr State Event)) [HasRank P r]
    [hr : RankLe (Rank.succ r) s] [IntoGuarAt r P G] :
    IntoGuarAt s (alwaysI (Expr := Expr) (State := State) N P) (□ₜ G) :=
  ⟨guarAt_alwaysI_valid (Rank.succ_le_iff.mp hr.le) IntoGuarAt.into_guar⟩

instance intoGuarAt_untilIGuar (t : GF.I) (G₁ G₂ : TrProp (EventCfg Expr State Event))
    [HasRank P r] [hr : RankLe (Rank.succ t) s] :
    IntoGuarAt s (untilIGuar (Expr := Expr) (State := State) t N k q P Q G₁ G₂) (G₁ Uₜ G₂) :=
  ⟨guarAt_untilIGuar (Rank.succ_le_iff.mp hr.le)⟩

instance intoGuarAt_untilI (G₁ G₂ : TrProp (EventCfg Expr State Event)) [HasRank P r]
    [HasRank Q r'] [hr : RankLe (Rank.succ (max r r')) s] [IntoGuarAt r P G₁]
    [IntoGuarAt r' Q G₂] :
    IntoGuarAt s (untilI (Expr := Expr) (State := State) N k q P Q) (G₁ Uₜ G₂) :=
  ⟨guarAt_untilI_valid (Rank.succ_le_iff.mp hr.le) IntoGuarAt.into_guar IntoGuarAt.into_guar⟩

instance intoGuarAt_finallyI (G₁ G₂ : TrProp (EventCfg Expr State Event)) [HasRank Q r']
    [hr : RankLe (Rank.succ r') s] [IntoGuarAt Rank.zero (iprop(True) : IProp GF) G₁]
    [IntoGuarAt r' Q G₂] :
    IntoGuarAt s (finallyI (Expr := Expr) (State := State) N k q Q) (G₁ Uₜ G₂) :=
  ⟨guarAt_finallyI_valid (Rank.succ_le_iff.mp hr.le) IntoGuarAt.into_guar IntoGuarAt.into_guar⟩

/-- A done until, against an until with any left formula. -/
instance intoGuarAt_untilIDoneGuar (t : GF.I) (G₁ G₂ : TrProp (EventCfg Expr State Event))
    [hr : RankLe t s] :
    IntoGuarAt s (untilIDoneGuar (Expr := Expr) (State := State) t k Q G₂) (G₁ Uₜ G₂) :=
  ⟨guarAt_untilIDoneGuar hr.le G₁⟩

instance intoGuarAt_untilIDone (G₁ G₂ : TrProp (EventCfg Expr State Event)) [HasRank Q r']
    [hr : RankLe r' s] [IntoGuarAt r' Q G₂] :
    IntoGuarAt s (untilIDone (Expr := Expr) (State := State) k Q) (G₁ Uₜ G₂) :=
  ⟨guarAt_untilIDone_valid hr.le G₁ IntoGuarAt.into_guar⟩

end Check

/-! ## Examples -/

namespace GuaranteeInfer

section Examples
variable {E : CoPset} {N N₁ N₂ : Namespace} {k : OblId} {s : GF.I}

/-- Ghost quantification over the propositions of a rank, scoping over two temporal operators. -/
theorem example_iprop :
    ⊢@{IProp GF} iprop(∃ Ψ : IPropAt GF s, alwaysI (Expr := Expr) (State := State) N₁ Ψ.1 ∗
      finallyI (Expr := Expr) (State := State) N₂ k 1 Ψ.1) ⊨ₜ (□ₜ ⌜True⌝ₜ ∧ₜ ◇ₜ ⌜True⌝ₜ) := by
  iapply guarAt_exists_ghost
  iintro %Ψ
  iapply guar_sep Rank.le_rfl Rank.le_rfl $$ [] []
  · iapply guarAt_alwaysI_valid (Rank.lt_succ s) guarAt_true
  · iapply (show ⊢ finallyI (Expr := Expr) (State := State) N₂ k 1 Ψ.1 ⊨ₜ ◇ₜ ⌜True⌝ₜ from
      guarAt_finallyI_valid (Rank.lt_succ s) guarAt_true guarAt_true)

/-- An invariant whose content changes over time, each content with a valid guarantee. -/
theorem example_dynamic_inv (G : TrProp (EventCfg Expr State Event)) :
    ⊢@{IProp GF} alwaysI (Expr := Expr) (State := State) N
      iprop(∃ P : IPropAt GF s, P.1 ∗ ⌜⊢ P.1 ⊨ₜ G⌝) ⊨ₜ □ₜ G :=
  guarAt_alwaysI_valid (Rank.lt_succ s) (guar_packed s G)

/-- The same guarantee as `example_iprop`, inferred. -/
theorem example_iprop_inferred :
    ⊢@{IProp GF} iprop(∃ Ψ : IPropAt GF s, alwaysI (Expr := Expr) (State := State) N₁ Ψ.1 ∗
      finallyI (Expr := Expr) (State := State) N₂ k 1 Ψ.1) ⊨ₜ (□ₜ ⌜True⌝ₜ ∧ₜ ◇ₜ ⌜True⌝ₜ) :=
  GuarOfAt.guar_of

/-- Trace-visible quantification is inferred when the guarantee of the body depends on the
witness. -/
theorem example_visible_inferred (f : Nat → Prop) :
    ⊢@{IProp GF} iprop(∃ n : Nat, alwaysI (Expr := Expr) (State := State) N iprop(⌜f n⌝)) ⊨ₜ
      TrProp.exists fun n : Nat => □ₜ ⌜f n⌝ₜ :=
  GuarOfAt.guar_of

/-- The inferred trace property as a closed term. -/
def exampleInferred (N₁ N₂ : Namespace) (k : OblId) (s : GF.I) :
    TrProp (EventCfg Expr State Event) :=
  TrProp.inferredAt (Rank.succ s)
    iprop(∃ Ψ : IPropAt GF s, alwaysI (Expr := Expr) (State := State) N₁ Ψ.1 ∗
      finallyI (Expr := Expr) (State := State) N₂ k 1 Ψ.1)

theorem exampleInferred_eq :
    exampleInferred (Expr := Expr) (State := State) (Event := Event) (GF := GF) N₁ N₂ k s =
      (□ₜ ⌜True⌝ₜ ∧ₜ ◇ₜ ⌜True⌝ₜ) :=
  rfl

/-- A done until, allocated with its right formula at hand, exports the until of any left
formula in the form the adequacy takes: a formula of the rank of `Q`, its guarantee, and `Q`
back. The bill of `p` becomes its children. -/
theorem example_until_done_export (p : Parent) (K B : OblIds) (ℓ : Layer)
    (μ : Measure) (Q : IProp GF) {r' : GF.I} [HasRank Q r'] (φ : State → ThreadPool Expr → Prop)
    [StateFact Q φ] (G₁ : TrProp (EventCfg Expr State Event)) :
    Par.le (PROP := IProp GF) p ℓ ⊢ Par.kids p K -∗ Par.bill p B -∗ Q -∗
      |={E}=>m Par.kids p K ∗ Par.bill p K ∗
        ∃ P : IPropAt GF r', (P.1 ⊨ₜ (G₁ Uₜ TrProp.state φ)) ∗ P.1 ∗ (P.1 -∗ Q) := by
  iintro Hl Kp HB HQ
  imod Obl.new E p K B ℓ μ $$ Hl Kp HB with ⟨%k, %hk, Kp, HB, Kk, Oa, -, -⟩
  have hmem : k ∈ K.insert k := Std.ExtTreeSet.mem_insert_self
  have heq : (K.insert k).erase k = K := Std.ExtTreeSet.ext_mem fun a => by
    simp only [Std.ExtTreeSet.mem_erase, Std.ExtTreeSet.mem_insert, ne_eq,
      Std.LawfulEqCmp.compare_eq_iff_eq]
    constructor
    · rintro ⟨hne, h | h⟩
      · exact absurd h hne
      · exact h
    · intro h
      exact ⟨fun hka => by subst hka; exact hk h, .inr h⟩
  have hinit := untilIDone_init (E := E) (Expr := Expr) (State := State) (Q := Q) p
    (K.insert k) hmem
  rw [heq] at hinit
  imod hinit $$ Oa Kp Kk HQ with ⟨U, Kp⟩
  imod Par.bill_resync E p K (B.insert k) $$ Kp HB with ⟨Kp, HB⟩
  imodintro
  iframe Kp HB
  iexists ⟨untilIDone (Expr := Expr) (State := State) k Q, HasRank.fits⟩
  iframe U
  isplitl []
  · iapply (IntoGuarAt.into_guar :
      ⊢ untilIDone (Expr := Expr) (State := State) k Q ⊨ₜ (G₁ Uₜ TrProp.state φ))
  · iintro U
    icases untilIDone_elim $$ U with ⟨HQ, -⟩
    iexact HQ

/-- A strong until, once discharged, is a done until with the same guarantee. -/
theorem example_until_discharged (p : Parent) (K : OblIds)
    (Q : IProp GF) {r r' : GF.I} [HasRank Q r'] (φ : State → ThreadPool Expr → Prop)
    [StateFact Q φ] (P : IProp GF) [HasRank P r] (hN : ↑N ⊆ E) (hk : k ∈ K) :
    untilI (Expr := Expr) (State := State) N k 1 P Q ⊢ Par.kids p K -∗ oblKids k ∅ -∗ Q -∗
      |={E}=>m P ∗ ∃ U : IPropAt GF r',
        (U.1 ⊨ₜ (TrProp.canon (Expr := Expr) (State := State) P Uₜ TrProp.state φ)) ∗ U.1 ∗
        Par.kids p (K.erase k) := by
  iintro HU Kp Kk HQ
  imod untilI_discharge_done hN $$ HU with HU
  icases HU with ⟨HP, HU⟩
  imod HU $$ %p %K %hk Kp Kk HQ %(E \ ↑N) with HU
  imod HU with ⟨U, Kp⟩
  imodintro
  iframe HP
  iexists ⟨untilIDone (Expr := Expr) (State := State) k Q, HasRank.fits⟩
  iframe U Kp
  iapply (IntoGuarAt.into_guar :
    ⊢ untilIDone (Expr := Expr) (State := State) k Q ⊨ₜ
      (TrProp.canon (Expr := Expr) (State := State) P Uₜ TrProp.state φ))

/-- The inferred trace property of a done until is the finally of its right formula. -/
def exampleInferredDone (k : OblId) (Q : IProp GF) {r' : GF.I} [HasRank Q r']
    (φ : State → ThreadPool Expr → Prop) [StateFact Q φ] : TrProp (EventCfg Expr State Event) :=
  TrProp.inferredAt r' (untilIDone (Expr := Expr) (State := State) k Q)

theorem exampleInferredDone_eq (Q : IProp GF) {r' : GF.I} [HasRank Q r']
    (φ : State → ThreadPool Expr → Prop) [StateFact Q φ] :
    exampleInferredDone (Expr := Expr) (State := State) k Q φ = ◇ₜ TrProp.state φ :=
  rfl

theorem example_finally_done (Q : IProp GF) {r' : GF.I} [HasRank Q r']
    (φ : State → ThreadPool Expr → Prop) [StateFact Q φ] :
    ⊢@{IProp GF} untilIDone (Expr := Expr) (State := State) k Q ⊨ₜ ◇ₜ TrProp.state φ :=
  IntoGuarAt.into_guar

/-- A higher-order specification quantifies over the content of a rank together with its
guarantee (the guarantee of the content of an `alwaysI` must be valid, not a hypothesis). -/
theorem example_higher_order (G : TrProp (EventCfg Expr State Event)) :
    ⊢@{IProp GF} iprop(∃ P : IPropAt GF s, alwaysI (Expr := Expr) (State := State) N
      iprop(P.1 ∗ ⌜⊢ P.1 ⊨ₜ G⌝)) ⊨ₜ □ₜ G := by
  have hP : ∀ P : IPropAt GF s, ⊢ iprop(P.1 ∗ ⌜⊢ P.1 ⊨ₜ G⌝) ⊨ₜ G := fun P => by
    iapply guar_mono (P := iprop(∃ P' : IPropAt GF s, P'.1 ∗ ⌜⊢ P'.1 ⊨ₜ G⌝)) Rank.le_rfl $$ []
    · imodintro
      iintro ⟨HP, %hG⟩
      iexists P
      iframe HP
      ipureintro
      exact hG
    · iapply guar_packed
  exact (forall_intro fun P => guarAt_alwaysI_valid (Rank.lt_succ s) (hP P)).trans
    (guarAt_exists_ghost _)

/-- A temporal antecedent: the trace reading of "eventually `φ`" strengthens a guarantee, by
weakening. -/
theorem example_imp_guar (P : IProp GF) [HasRank P s] (φ : State → ThreadPool Expr → Prop)
    (G : TrProp (EventCfg Expr State Event)) :
    (P ⊨ₜ G) ⊢ P ⊨ₜ (◇ₜ TrProp.state φ →ₜ (◇ₜ TrProp.state φ ∧ₜ G)) :=
  guarAt_weaken fun _ hG hA => ⟨hA, hG⟩

/-- An implication exported on traces: the canonical property of a case split implies it
(compare `guarAt_imp`). The guarantees of `P` and `Q` hold at every rank above their own. -/
theorem example_imp_cast (φ : Prop) (P Q : IProp GF) {r r' : GF.I} [HasRank P r] [HasRank Q r']
    (G H : TrProp (EventCfg Expr State Event)) [∀ s, [RankLe r s] → GuarOfAt s P G]
    [∀ s, [RankLe r' s] → GuarOfAt s Q H] :
    TrProp.canon (Expr := Expr) (State := State) iprop((⌜φ⌝ ∗ P) ∨ (⌜¬φ⌝ ∗ Q)) ⊆
      (⌜φ⌝ₜ →ₜ G) :=
  TrProp.subset_trans (TrProp.canon_le GuarOfAt.guar_of) fun _ h hφ => by
    rcases h with ⟨-, hG⟩ | ⟨hnφ, -⟩
    · exact hG
    · exact absurd hφ hnφ

end Examples

end GuaranteeInfer

end Lantana

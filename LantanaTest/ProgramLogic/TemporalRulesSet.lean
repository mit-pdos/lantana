/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.ProgramLogic.TemporalRulesSet
public import LantanaTest.ProgramLogic.TemporalRules

/-! # Tests of the rules of sets and forests of untils

At the base and the decoder of `LantanaTest/ProgramLogic/TemporalRules.lean`: two untils with the
namespaces `N₀.@k` opened at once; a set of finallys, untils with a true left formula, opened from
their persistent parts and the users' halves; and a forest of untils below one thread discharged
in one model update with one resource that guarantees each right formula.
See `Lantana/ProgramLogic/TemporalRulesSet.lean`. -/

@[expose] public noncomputable section

namespace LantanaTest.ProgramLogic.TemporalRulesSet

open Iris Iris.BI Iris.ProofMode NoStepIndex Lantana Lantana.Model Lantana.HeapLang BigSepS
open Ordinals (Ordinal)
open LantanaTest.ProgramLogic.TraceCells (Base)
open LantanaTest.ProgramLogic.TemporalRules (nlabel dec_nlabel)
open scoped Lantana.TrProp

variable {GF : Type 3 → Type 3} [∀ X, UCMRA (GF X)] {U : Type 3 → Type 3} [NativeLabel U]
  [InvIn GF U] {D : (r : Ordinal.{2}) → LabelAt Base GF U r → iProp Base GF} [ReadsNative D]
  {β : Bound Ordinal.{2}} [RankIn Rank.zero β]
  (s : Ordinal.{0}) (N₀ : Namespace) (P : OblId → iProp Base GF) [∀ k, HasRank (P k) Rank.zero]
  (G₁ G₂ : OblId → TrProp (EventCfg Exp State Empty))

/-- The label of the content of the until on `k`. -/
abbrev contentLabel (k : OblId) : Label Ordinal.{2} Base GF U :=
  nlabel U Rank.zero (Obl.content k (P k) (untilDischarged s k (G₂ k)))

/-- Two untils with the namespaces `N₀.@k` open at once; the contents go back and the halves
of the assignments kept rebuild the untils. -/
example (k₁ k₂ : OblId) (hk : k₁ ≠ k₂) :
    untilIGuar s (N₀.@k₁) k₁ 1 (contentLabel (U := U) s P G₂ k₁) (G₁ k₁) (G₂ k₁) ∗
        untilIGuar s (N₀.@k₂) k₂ 1 (contentLabel (U := U) s P G₂ k₂) (G₁ k₂) (G₂ k₂) ⊢
      fupd β (dec D) ⊤ ⊤
        iprop(untilIGuar s (N₀.@k₁) k₁ 1 (contentLabel (U := U) s P G₂ k₁) (G₁ k₁) (G₂ k₁) ∗
          untilIGuar s (N₀.@k₂) k₂ 1 (contentLabel (U := U) s P G₂ k₂) (G₁ k₂) (G₂ k₂)) := by
  have h : k₁ ∉ ({k₂} : OblIds) := by simpa using hk.symm
  iintro ⟨U₁, U₂⟩
  imod untilIGuar_acc_assigned_set_ndot (N₀ := N₀) (P := P) (G₁ := G₁)
    (c := contentLabel s P G₂) (fun _ => dec_nlabel) (NSet.subset_univ _) $$ [U₁ U₂]
    with ⟨H, Hclose⟩
  · iapply (bigSepS_insert h).2
    iframe U₁
    iapply bigSepS_singleton.2
    iexact U₂
  icases (bigSepS_mono_of_forall fun k =>
      (sep_mono_left (Obl.assigned_halves k).1).trans sep_assoc.1).trans bigSepS_sep.1 $$ H
    with ⟨Ha, Hv⟩
  imod Hclose $$ [Hv] with Ws
  · iapply bigSepS_mono_of_forall (fun k => or_intro_l.trans
      (Obl.variant_unfold k (P k) _).2) $$ Hv
  ihave Us := bigSepS_wand $$ Ha Ws
  icases (bigSepS_insert h).1 $$ Us with ⟨U₁, Us⟩
  icases bigSepS_singleton.1 $$ Us with U₂
  imodintro
  iframe U₁ U₂

/-- A set of finallys with the namespaces `N₀.@k`, from their persistent parts and the users'
halves, opens with the whole assignments, and the closing gives the halves back. -/
example (S : OblIds) :
    ([∗set] k ∈ S, Obl.assigned k (Qp.half 1) ∗ untilIGuarPers s (N₀.@k) k
      (contentLabel (U := U) s (fun _ => iprop(True)) G₂ k) (G₁ k) (G₂ k)) ⊢
      fupd β (dec D) ⊤ ⊤ ([∗set] k ∈ S, Obl.assigned k (Qp.half 1)) := by
  iintro Us
  imod untilIGuarPers_acc_assigned_set_ndot (N₀ := N₀) (P := fun _ => iprop(True)) (G₁ := G₁)
    (c := contentLabel s (fun _ => iprop(True)) G₂) (fun _ => dec_nlabel) (NSet.subset_univ _)
    $$ Us with ⟨H, Hclose⟩
  icases (bigSepS_mono_of_forall fun k => (Obl.assigned_halves k).1).trans bigSepS_sep.1 $$ H
    with ⟨Ha, Hv⟩
  imod Hclose $$ [Hv] with -
  · iapply bigSepS_mono_of_forall (fun k => sep_true.2.trans (or_intro_l.trans
      (Obl.variant_unfold k iprop(True) _).2)) $$ Hv
  imodintro
  iexact Ha

/-- A forest of untils below the thread `i`, each without children, discharged in one model
update with one resource `X` that guarantees each right formula; the thread ends without
children. -/
example [LProgramG Base GF Exp State Empty Val] [Fairness.Assumptions Nat Exp State]
    (S : OblIds) (i : ThreadId) (X : iProp Base GF) :
    thKids i S ⊢
      ([∗set] k ∈ S, guarAt β (dec D) s X (G₂ k) ∗ Obl.assigned k (Qp.half 1) ∗ oblKids k ∅ ∗
        untilIGuarPers s (N₀.@k) k (contentLabel (U := U) s P G₂ k) (G₁ k) (G₂ k)) -∗ X -∗
      mupd β (dec D) ⊤ ⊤ iprop(X ∗ thKids i ∅ ∗ [∗set] k ∈ S, Obl.discharged k) := by
  iintro T HS HX
  imod untilIGuarPers_discharge_forest_threads (N₀ := N₀) (P := P) (G₁ := G₁)
    (c := contentLabel s P G₂) (fun _ => dec_nlabel)
    (NSet.subset_univ _) [i] (fun _ => S) (fun _ => ∅) (fun _ _ => fun _ h => h)
    (fun _ _ => Iris.Std.LawfulSet.empty_subset)
    (fun x hx => .inl ⟨i, List.mem_singleton_self i, hx⟩) $$ [T] HS HX with ⟨HX, T, HD⟩
  · iapply BigSepL.bigSepL_singleton.2
    iexact T
  icases BigSepL.bigSepL_singleton.1 $$ T with T
  imodintro
  iframe HX T HD

end LantanaTest.ProgramLogic.TemporalRulesSet

/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.Trace.CrashRegistry.Operations
public import Lantana.Trace.Ranks.CrashRegistry.Basic

/-! # The crash registry at the ranks of the tower: the members' operations

The operations of a ranked group with formulas and resources of ranks at most `s`, their
guarantees at their own ranks: a promise is made (`promise_create`, `promise_create_true`), its
content stored natively, and discharged (`promise_discharge`, `promise_discharge_drop`,
`promise_discharge_mupd`). -/

@[expose] public noncomputable section

namespace Lantana

open Iris Iris.BI Iris.ProofMode Iris.Std NoStepIndex
open Iris.ProgramLogic (Language)
open Lantana.Model
open scoped Lantana.TrProp

namespace CrashRegistry

variable {Expr State Event Val : Type} {GF : WorldSig} [Language Expr State Event Val]
variable [Crash Expr State Event Val] {Idx : Type} [InvGS GF] [ModelGS_gen Idx GF.G]
  [TemporalGS_gen Expr State Event GF.I GF.G]
  [StateInterp_gen Expr State Event (IProp GF)] [Fairness.Assumptions Idx Expr State]
variable {Tag : Type} {s : GF.I}

variable [CrashRegistryG_gen GF.G Tag] {S : Spec_gen Expr State Event (IProp GF) Tag s} [S.Ranked]
  {γ : Names} {tags : OblMap Tag} {E : CoPset} {k : OblId} {t : Tag} {p : Parent} {K : OblIds}
  {P Q R : IProp GF} {r : GF.I}

/-! ## The promises -/

/-- A promise with tag `t` and the formulas `P`, `Q` of ranks at most `s` made below the node `p`
by its children's record: the model's children predicate of `p` out, for `Obl.new`, and back with
the new obligation `k`, which becomes the promise and was not registered before. -/
theorem promise_create (t : Tag) (P Q : IProp GF) {r r' : GF.I} [HasRank P r] [HasRank Q r']
    (hr : r ≤ s) (hr' : r' ≤ s) :
    live S γ tags ⊢ kids γ p K -∗ Par.kids p K ∗
      ∀ k, Par.kids p (K.insert k) -∗ oblKids k ∅ -∗ Obl.assigned k 1 -∗
        Wit.layer k (S.layer t) -∗ (P ⊨ₜ S.left t) -∗ (Q ⊨ₜ S.goal t) -∗ P -∗
        |={E}=>m ⌜get? tags k = none⌝ ∗ live S γ (insert tags k t) ∗ kids γ p (K.insert k) ∗
          own γ k t p ∗ kids γ (.obl k) ∅ ∗ promisePers S k t P Q := by
  iintro Ho Hk
  icases promise_create_at (E := E) t P Q (fun _ => Spec_gen.Ranked.labels_native hr) $$ Ho Hk
    with ⟨Kp, Hcr⟩
  iframe Kp
  iintro %k Kp Kk Oa #W #HG₁ #HG₂ HP
  iapply Hcr $$ %k Kp Kk Oa W [] [] HP
  · iapply guarAt_mono_rank hr $$ HG₁
  · iapply guarAt_mono_rank hr' $$ HG₂

/-- A promise with tag `t`, the left formula `True` and the right formula `Q`, for a tag whose
left reading `True` guarantees: `promise_create` without the left formula and its guarantee. -/
theorem promise_create_true (t : Tag) (Q : IProp GF) {r' : GF.I} [HasRank Q r'] (hr' : r' ≤ s)
    (hleft : ⊢@{IProp GF} iprop(True) ⊨ₜ S.left t) :
    live S γ tags ⊢ kids γ p K -∗ Par.kids p K ∗
      ∀ k, Par.kids p (K.insert k) -∗ oblKids k ∅ -∗ Obl.assigned k 1 -∗
        Wit.layer k (S.layer t) -∗ (Q ⊨ₜ S.goal t) -∗
        |={E}=>m ⌜get? tags k = none⌝ ∗ live S γ (insert tags k t) ∗ kids γ p (K.insert k) ∗
          own γ k t p ∗ kids γ (.obl k) ∅ ∗ promisePers S k t iprop(True) Q := by
  iintro Ho Hk
  icases promise_create (E := E) t iprop(True) Q (Rank.zero_le s) hr' $$ Ho Hk with ⟨Kp, Hcr⟩
  iframe Kp
  iintro %k Kp Kk Oa #W HG
  iapply Hcr $$ %k Kp Kk Oa W [] HG []
  · iapply hleft
  · itrivial

omit [S.Ranked] in
/-- The discharge of a leaf promise with a resource `R` of rank at most `s` that guarantees its
goal's reading, at once: its records go, `R` is given back, and its left formula is dropped. -/
theorem promise_discharge_drop [HasRank R r] (hN : ↑(S.oblN.@k) ⊆ E) (hR : r ≤ s) :
    live S γ tags ⊢ own γ k t p -∗ kids γ (.obl k) ∅ -∗ kids γ p K -∗
      promisePers S k t P Q -∗ (R ⊨ₜ S.goal t) -∗ R -∗
      |={E}=>m live S γ (delete tags k) ∗ kids γ p (K.erase k) ∗ R ∗ Obl.discharged k := by
  iintro Ho Hown Hkk Hk #U #HG HX
  ihave #HG := guarAt_mono_rank hR $$ HG
  iapply promise_discharge_drop_at hN $$ Ho Hown Hkk Hk U HG HX

omit [S.Ranked] in
/-- The discharge of a leaf promise in the shape of a step: its left formula, and then, with a
resource `R` of rank at most `s` that guarantees its goal's reading, its records go and `R` is
given back. -/
theorem promise_discharge [HasRank R r] (hN : ↑(S.oblN.@k) ⊆ E) (hR : r ≤ s) :
    live S γ tags ⊢ own γ k t p -∗ kids γ (.obl k) ∅ -∗ kids γ p K -∗
      promisePers S k t P Q -∗ (R ⊨ₜ S.goal t) -∗
      |={E, E \ ↑(S.oblN.@k)}=> (P ∗ (R -∗ ∀ E' : CoPset, |={E'}=>m |={E \ ↑(S.oblN.@k), E}=>
        (live S γ (delete tags k) ∗ kids γ p (K.erase k) ∗ R ∗ Obl.discharged k))) := by
  iintro Ho Hown Hkk Hk #U #HG
  ihave #HG := guarAt_mono_rank hR $$ HG
  iapply promise_discharge_at hN $$ Ho Hown Hkk Hk U HG

omit [S.Ranked] in
/-- The discharge of a leaf promise in the shape of a step, `promise_discharge` with its closing
one model update from the opened mask back to `E`. -/
theorem promise_discharge_mupd [HasRank R r] (hN : ↑(S.oblN.@k) ⊆ E) (hR : r ≤ s) :
    live S γ tags ⊢ own γ k t p -∗ kids γ (.obl k) ∅ -∗ kids γ p K -∗
      promisePers S k t P Q -∗ (R ⊨ₜ S.goal t) -∗
      |={E, E \ ↑(S.oblN.@k)}=> (P ∗ (R -∗ |={E \ ↑(S.oblN.@k), E}=>m
        (live S γ (delete tags k) ∗ kids γ p (K.erase k) ∗ R ∗ Obl.discharged k))) := by
  iintro Ho Hown Hkk Hk #U #HG
  ihave #HG := guarAt_mono_rank hR $$ HG
  iapply promise_discharge_mupd_at hN $$ Ho Hown Hkk Hk U HG

end CrashRegistry

end Lantana

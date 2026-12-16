/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.Trace.CrashRegistry
public import Lantana.Trace.Ranks.TemporalFormulaRules
public import Lantana.Trace.Ranks.TemporalFormulaRun
public import Lantana.Trace.Ranks.AtWorld
public import Lantana.BaseLogic.Ranks

/-! # The crash registry at the ranks of the tower

A group whose promises fit at the rank `s` is ranked (`Spec_gen.Ranked`): its labels are those of
rank at most `s`, and its link and dead state have the least rank. The records have the least
rank, the persistent part of a promise and the live registry the rank above `s`, and the
registry, its content stored natively, the rank above that. The operations and the crash of a
ranked group take formulas, resources and facts of ranks at most `s`, with their guarantees at
their own ranks. See `docs/crash-registry.md`. -/

@[expose] public noncomputable section

namespace Lantana

open Iris Iris.BI Iris.ProofMode Iris.Std NoStepIndex
open Iris.ProgramLogic (Language)
open Lantana.Model
open scoped Lantana.TrProp

namespace CrashRegistry

variable {Expr State Event Val : Type} {GF : WorldSig} [Language Expr State Event Val]
variable [Crash Expr State Event Val] {Idx : Type} [InvGS GF] [ModelGS Idx GF]
  [TemporalGS Expr State Event GF] [StateInterp Expr State Event GF]
  [Fairness.Assumptions Idx Expr State]
variable {Tag : Type} {s : GF.I}

/-- A group whose promises fit at the rank `s`: its labels are those of rank at most `s`, and
its link and dead state have the least rank. -/
class Spec_gen.Ranked (S : Spec Expr State Event GF Tag s) : Prop where
  /-- The labels of the group are those of rank at most `s`. -/
  labels_iff : ∀ c, S.labels c ↔ c.1 ≤ s
  /-- The link has the least rank. -/
  link_hasRank : ∀ tags, HasRank (S.link tags) Rank.zero
  /-- The dead state has the least rank. -/
  dead_hasRank : HasRank S.dead Rank.zero

attribute [instance] Spec_gen.Ranked.link_hasRank Spec_gen.Ranked.dead_hasRank

/-- The native label of a body of rank at most `s` is a label of a ranked group. -/
theorem Spec_gen.Ranked.labels_native {S : Spec Expr State Event GF Tag s} [S.Ranked]
    {X : IProp GF} {r : GF.I} [HasRank X r] (hr : r ≤ s) :
    S.labels (⟨r, NativeLabel.encode (repr r X)⟩ : GF.Labels) :=
  (Spec_gen.Ranked.labels_iff _).2 hr

/-! ## The records -/

section Records
variable [GhostVarG GF (List Member)]

instance members_hasRank (γ : Names) (js : List ThreadId) :
    HasRank (members (PROP := IProp GF) γ js) Rank.zero := by
  unfold members; infer_instance

end Records

instance kids_hasRank (γ : Names) (p : Parent) (K : OblIds) :
    HasRank (kids (PROP := IProp GF) γ p K) Rank.zero := by
  unfold kids; infer_instance

instance kidsAuth_hasRank (γ : Names) (C : ParentMap OblIds) :
    HasRank (kidsAuth (PROP := IProp GF) γ C) Rank.zero := by
  unfold kidsAuth; infer_instance

section

variable [CrashRegistryG GF Tag]

instance own_hasRank (γ : Names) (k : OblId) (t : Tag) (p : Parent) :
    HasRank (own (PROP := IProp GF) γ k t p) Rank.zero := by
  unfold own; infer_instance

instance recordAuth_hasRank (γ : Names) (R : OblMap (Tag × Parent)) :
    HasRank (recordAuth (PROP := IProp GF) γ R) Rank.zero := by
  unfold recordAuth; infer_instance

instance logAuth_hasRank (γ : Names) (l : List (OblId × Tag)) :
    HasRank (logAuth (PROP := IProp GF) γ l) Rank.zero := by
  unfold logAuth; infer_instance

instance nodeHandle_hasRank (p : Parent) :
    HasRank (nodeHandle (PROP := IProp GF) p) Rank.zero := by
  cases p <;> unfold nodeHandle <;> infer_instance

/-! ## The registry -/

section Registry
variable (S : Spec Expr State Event GF Tag s) [S.Ranked]

/-- The persistent part of a promise of a ranked group has the rank above `s`. -/
instance promisePers_hasRank (k : OblId) (t : Tag) (P Q : IProp GF) :
    HasRank (promisePers S k t P Q) (Rank.succ s) := by
  unfold promisePers
  refine ⟨Fits.exists fun c => Fits.exists fun _ => Fits.exists fun hc => ?_⟩
  exact (untilIGuarPers_fits s _ k P _ _).mono
    (Rank.succ_le_succ_iff.2 ((Spec_gen.Ranked.labels_iff c).1 hc))

instance core_hasRank (γ : Names) (tags : OblMap Tag) (l : List (OblId × Tag)) :
    HasRank (core S γ tags l) Rank.zero := by
  unfold core; infer_instance

instance live_hasRank (γ : Names) (tags : OblMap Tag) :
    HasRank (live S γ tags) (Rank.succ s) := by
  unfold live; infer_instance

instance content_hasRank (γ : Names) : HasRank (content S γ) (Rank.succ s) := by
  unfold content; infer_instance

/-- The registry of a ranked group, its content stored natively. -/
instance registry_hasRank (γ : Names) :
    HasRank (registry S γ) (Rank.succ (Rank.succ s)) := by
  unfold registry; infer_instance

end Registry

end

/-! ## The members' operations

A promise is made, its content stored natively, and discharged. -/

section Operations

variable [CrashRegistryG GF Tag] {S : Spec Expr State Event GF Tag s} [S.Ranked]
  {γ : Names} {tags : OblMap Tag} {E : CoPset} {k : OblId} {t : Tag} {p : Parent} {K : OblIds}
  {P Q R : IProp GF} {r : GF.I}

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

end Operations

/-! ## The crash of a group

`crash` discharges the forest; `crash_close_si` and `crash_close` are the tail of a crashing
step. -/

section Crash

variable {S : Spec Expr State Event GF Tag s} {γ : Names} {E : CoPset}
  {tags : OblMap Tag} {js : List ThreadId} {R : OblMap (Tag × Parent)} {C : ParentMap OblIds}
  {l : List (OblId × Tag)}

/-- After the crashing step, in one model update: the forest is discharged with the killer's
fact `X` of rank at most `s`, which is given back; the left sides of the promises are dropped. -/
theorem crash {X : IProp GF} {r : GF.I} [HasRank X r] (hwf : Wf js R C l) (hE : ↑S.oblN ⊆ E)
    (hr : r ≤ s) (hX : ∀ t, ⊢ X ⊨ₜ S.goal t) :
    ([∗list] j ∈ nodeThreads C, thKids j (kidsOf C (.thread j))) ⊢
      ([∗map] k ↦ _x ∈ R, Obl.assigned k (Qp.half 1) ∗ oblKids k (kidsOf C (.obl k))) -∗
      ([∗map] k ↦ x ∈ R, ∃ P Q, promisePers S k x.1 P Q) -∗ X -∗
      |={E}=>m X ∗ ([∗list] j ∈ nodeThreads C, thKids j ∅) ∗
        [∗map] k ↦ _x ∈ R, Obl.discharged k :=
  crash_at hwf hE fun t => (hX t).trans (guarAt_mono_rank hr)

variable [CrashRegistryG GF Tag]

omit [CrashRegistryG GF Tag] in
/-- The whole tail of a crashing step, at the empty mask: the registry is closed dead, the
machine's closing returns `P` (its state interpretation), the forest is discharged with the
killer's fact `X` of rank at most `s`, and the members' nodes are handed in. -/
theorem crash_close_si {X P W Q : IProp GF} {r : GF.I} [HasRank X r] {E₁ E' : CoPset} {tc : Nat}
    {φ : ThreadId → Prop} (hE₁ : ↑S.oblN ⊆ E₁) (hr : r ≤ s) (hX : ∀ t, ⊢ X ⊨ₜ S.goal t)
    (hφ : ∀ j, j < tc → φ j → j ∈ js) :
    crashing S E js tags ⊢ X -∗ S.dead -∗
      (|={E, E₁}=> P ∗
        (X -∗ ([∗map] k ↦ _t ∈ tags, Obl.discharged k) -∗ W -∗ |={E₁, E'}=>m Q)) -∗
      |={∅}=> P ∗ |={∅}=>m (Th.nodes tc φ ∗ (W -∗ |={∅, E'}=>m Q)) :=
  crash_close_si_at hE₁ (fun t => (hX t).trans (guarAt_mono_rank hr)) hφ

omit [CrashRegistryG GF Tag] in
/-- The model update of the tail of a crashing step, at the empty mask: with the killer's fact
`X` of rank at most `s` and the dead state, the forest is discharged and the members' nodes are
handed in; the continuation gets `X` back, the discharged promises and what the step gives after
the hand-in, at the mask `E` with the registry closed dead. -/
theorem crash_close {X W Q : IProp GF} {r : GF.I} [HasRank X r] {E' : CoPset} {tc : Nat}
    {φ : ThreadId → Prop} (hN : ↑S.N ⊆ E) (hr : r ≤ s) (hX : ∀ t, ⊢ X ⊨ₜ S.goal t)
    (hφ : ∀ j, j < tc → φ j → j ∈ js) :
    crashing S E js tags ⊢ X -∗ S.dead -∗
      (X -∗ ([∗map] k ↦ _t ∈ tags, Obl.discharged k) -∗ W -∗ |={E, E'}=>m Q) -∗
      |={∅}=>m (Th.nodes tc φ ∗ (W -∗ |={∅, E'}=>m Q)) :=
  crash_close_at hN (fun t => (hX t).trans (guarAt_mono_rank hr)) hφ

end Crash

end CrashRegistry

end Lantana

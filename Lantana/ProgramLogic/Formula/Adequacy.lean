/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.ProgramLogic.Adequacy.Safety
public import Lantana.ProgramLogic.Formula.Temporal

/-! # Adequacy at a theory

Temporal adequacy (`Lantana/ProgramLogic/Adequacy/Temporal.lean`), safety adequacy
(`Lantana/ProgramLogic/Adequacy/Safety.lean`), the two on the same runs, and the temporal property
with the fact that no thread is ever stuck, at a level `L` and a theory `T` of it: under the bound
of the level and at its decoder at what is known in the theory. The premise is stated with the
words of the level (`L.fupdAt`, `L.mupdAt`, `L.guarAt`) at `T.known`, and chooses no decoder: the
decoder of what is known is below the bound.

## Main statements
`Theory.plwp_adequacy_temporal`, `Theory.plwp_adequacy_safety`,
`Theory.plwp_adequacy_temporal_safety`, `Theory.plwp_adequacy_temporal_notStuck` -/

@[expose] public noncomputable section

namespace NoStepIndex
namespace Formula

open Iris Iris.BI Iris.ProofMode Lantana
open Iris.ProgramLogic (Language EvContext)
open Lantana.Model
open Ordinals (Ordinal)
open scoped Lantana.TrProp

variable {S A : Signature.{3}} {B : Type 2} [UCMRA B] {GF : Type 3 → Type 3}
  [∀ X, UCMRA (GF X)] {r : Ordinal.{2}} [InvIn GF (Form S A)] {Idx : Type} [ModelIn Idx B]
  {Expr State Event Val Ectx : Type} [Language Expr State Event Val] [EvContext Expr Ectx]
  [TraceIn Expr State Event B] [LProgramG B GF Expr State Event Val]
  [Crash Expr State Event Val] [Fairness.Assumptions Idx Expr State] {L : Level S A B GF r}

/-- **Temporal adequacy at a theory.** Every fair run from `(tp, σ)` satisfies `X`, when, from
the initial element of the cells of the model and of the trace layer beside the user's resource
`Q`, with the pieces of the threads and the counts, a basic update and then a masked update at
what is known give the state interpretation and a model update to a resource `P` that
guarantees `X` at some level `s`, and from `P` to the judgments of the threads against no call,
with postconditions `Ψ` that fit at the rank of the bound (automatic for a postcondition with a
rank, a pure one included). The program parameters fit at the rank of the bound (`hP`). -/
theorem Theory.plwp_adequacy_temporal (T : Theory L) [T.PreservesFits]
    (hP : LProgramRank B GF Expr State Event Val (Rank.succ r)) {Q : iProp B GF} {σ : State}
    {tp : ThreadPool Expr} {X : TrProp (EventCfg Expr State Event)}
    {Ψ : ThreadId → Val → iProp B GF}
    (hQ : ∀ es : List Event, Initial L.bound
      iprop(ownBaseIn (modelInit Idx 0) ∗ ownBaseIn (traceInit (σ, tp, es)) ∗ Q))
    (h : Q ⊢ initPieces σ tp -∗ Fair.counts (fun _ : Idx => some 0) -∗
      |==> L.fupdAt T.known ⊤ ⊤ iprop(stateInterp σ [] tp ∗
        L.mupdAt T.known ⊤ ⊤ iprop(∃ (s : Ordinal.{0}) (P : iProp B GF),
          L.guarAt T.known s P X ∗ P ∗
          (P -∗ L.mupdAt T.known ⊤ ⊤ iprop([∗list] j ↦ e ∈ tp,
            plwp L.bound (L.dec T.known) ∅ ⊥ j ⊤ e (lwp.liftTerm j Ψ))))))
    {τ : Trace (EventCfg Expr State Event)} (hτ : FairFrom Idx σ tp τ)
    (hΨ : ∀ j v, Fits (Rank.succ r) (Ψ j v) :=
      by exact fun _ _ => HasRank.fits_of_le RankLe.le) :
    X τ := by
  refine Lantana.plwp_adequacy_temporal (Rank.lt_succ_iff.2 (Rank.zero_le _)) hP hQ ?_ hτ
  iintro HQ Hk Hc
  imod h $$ HQ Hk Hc with H
  imodintro
  iexists L.dec T.known, Ψ
  isplitr
  · ipureintro
    exact ⟨inferInstance, hΨ⟩
  iexact H

/-- **Safety adequacy at a theory.** On every fair run from `(tp, σ)`, no thread of the pool is
ever stuck, and the thread `j` of the pool, once terminated, satisfies `Φ j`, when, from the
initial element of the cells of the model and of the trace layer beside the user's resource `Q`,
with the pieces of the threads and the counts, a basic update and then a masked update at what is
known give the state interpretation and a model update the judgments of the threads against no
call, with the postconditions `Φ`. It asks nothing of fitting. -/
theorem Theory.plwp_adequacy_safety (T : Theory L) {Q : iProp B GF} {σ : State}
    {tp : ThreadPool Expr} (j : ThreadId) (Φ : ThreadId → Val → Prop)
    (hQ : ∀ es : List Event, Initial L.bound
      iprop(ownBaseIn (modelInit Idx 0) ∗ ownBaseIn (traceInit (σ, tp, es)) ∗ Q))
    (h : Q ⊢ initPieces σ tp -∗ Fair.counts (fun _ : Idx => some 0) -∗
      |==> L.fupdAt T.known ⊤ ⊤ iprop(stateInterp σ [] tp ∗
        L.mupdAt T.known ⊤ ⊤ iprop([∗list] i ↦ e ∈ tp,
          plwp L.bound (L.dec T.known) ∅ ⊥ i ⊤ e (lwp.liftTerm i fun i v => iprop(⌜Φ i v⌝)))))
    (hj : j < tp.length) {τ : Trace (EventCfg Expr State Event)} (hτ : FairFrom Idx σ tp τ) :
    safetyIris j Φ τ := by
  refine Lantana.plwp_adequacy_safety j Φ hQ ?_ hj hτ
  iintro HQ Hk Hc
  imod h $$ HQ Hk Hc with H
  imodintro
  iexists L.dec T.known
  iexact H

/-- **Temporal adequacy and safety on the same runs at a theory**, from the premise of temporal
adequacy at the theory with the pure postconditions `Φ`. -/
theorem Theory.plwp_adequacy_temporal_safety (T : Theory L) [T.PreservesFits]
    (hP : LProgramRank B GF Expr State Event Val (Rank.succ r)) {Q : iProp B GF} {σ : State}
    {tp : ThreadPool Expr} {X : TrProp (EventCfg Expr State Event)} (j : ThreadId)
    (Φ : ThreadId → Val → Prop)
    (hQ : ∀ es : List Event, Initial L.bound
      iprop(ownBaseIn (modelInit Idx 0) ∗ ownBaseIn (traceInit (σ, tp, es)) ∗ Q))
    (h : Q ⊢ initPieces σ tp -∗ Fair.counts (fun _ : Idx => some 0) -∗
      |==> L.fupdAt T.known ⊤ ⊤ iprop(stateInterp σ [] tp ∗
        L.mupdAt T.known ⊤ ⊤ iprop(∃ (s : Ordinal.{0}) (P : iProp B GF),
          L.guarAt T.known s P X ∗ P ∗
          (P -∗ L.mupdAt T.known ⊤ ⊤ iprop([∗list] i ↦ e ∈ tp,
            plwp L.bound (L.dec T.known) ∅ ⊥ i ⊤ e
              (lwp.liftTerm i fun i v => iprop(⌜Φ i v⌝)))))))
    (hj : j < tp.length) {τ : Trace (EventCfg Expr State Event)} (hτ : FairFrom Idx σ tp τ) :
    X τ ∧ safetyIris j Φ τ := by
  refine Lantana.plwp_adequacy_temporal_safety (Rank.lt_succ_iff.2 (Rank.zero_le _)) hP j Φ hQ
    ?_ hj hτ
  iintro HQ Hk Hc
  imod h $$ HQ Hk Hc with H
  imodintro
  iexists L.dec T.known
  isplitr
  · ipureintro
    exact inferInstance
  iexact H

/-- **No thread is ever stuck**, beside the temporal property, at a theory: from the premise of
temporal adequacy at the theory, for a pool with a thread. -/
theorem Theory.plwp_adequacy_temporal_notStuck (T : Theory L) [T.PreservesFits]
    (hP : LProgramRank B GF Expr State Event Val (Rank.succ r)) {Q : iProp B GF} {σ : State}
    {tp : ThreadPool Expr} {X : TrProp (EventCfg Expr State Event)}
    {Ψ : ThreadId → Val → iProp B GF}
    (hQ : ∀ es : List Event, Initial L.bound
      iprop(ownBaseIn (modelInit Idx 0) ∗ ownBaseIn (traceInit (σ, tp, es)) ∗ Q))
    (h : Q ⊢ initPieces σ tp -∗ Fair.counts (fun _ : Idx => some 0) -∗
      |==> L.fupdAt T.known ⊤ ⊤ iprop(stateInterp σ [] tp ∗
        L.mupdAt T.known ⊤ ⊤ iprop(∃ (s : Ordinal.{0}) (P : iProp B GF),
          L.guarAt T.known s P X ∗ P ∗
          (P -∗ L.mupdAt T.known ⊤ ⊤ iprop([∗list] j ↦ e ∈ tp,
            plwp L.bound (L.dec T.known) ∅ ⊥ j ⊤ e (lwp.liftTerm j Ψ))))))
    (htp : tp ≠ []) {τ : Trace (EventCfg Expr State Event)} (hτ : FairFrom Idx σ tp τ)
    (hΨ : ∀ j v, Fits (Rank.succ r) (Ψ j v) :=
      by exact fun _ _ => HasRank.fits_of_le RankLe.le) :
    X τ ∧ (□ₜ TrProp.atomic fun c : EventCfg Expr State Event => c.cfg.NotStuck) τ := by
  refine Lantana.plwp_adequacy_temporal_notStuck (Rank.lt_succ_iff.2 (Rank.zero_le _)) hP hQ ?_
    htp hτ
  iintro HQ Hk Hc
  imod h $$ HQ Hk Hc with H
  imodintro
  iexists L.dec T.known, Ψ
  isplitr
  · ipureintro
    exact ⟨inferInstance, hΨ⟩
  iexact H

end Formula
end NoStepIndex

end

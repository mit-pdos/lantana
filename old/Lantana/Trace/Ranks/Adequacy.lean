/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.Trace.Adequacy.Safety
public import Lantana.Trace.Ranks.AtWorld
public import Lantana.Trace.Ranks.Guarantee

/-! # Adequacy at a world, with a resource of a rank

The adequacy theorems at a world `GF`. Where the general theorems of `Lantana.Trace.Adequacy` take
a resource and a level at which it guarantees `G`, the user here gives a resource of some rank
(`IPropAt GF s`) that guarantees `G` at its rank. Each theorem takes one named premise and
converts it into `AdequacyPremise`. The premises come in three forms: the plain one takes
`[InvGS GF]` and asks for the state interpretation before the pieces of the initial threads, the
form `SiLate` asks for it after them, and the form `DecLate` chooses the invariant state of the
world after basic updates. `lwp_adequacy_temporal` and `lwp_adequacy_safety` exist in the three
forms (suffixes `_si_late`, `_dec_late`), `lwp_adequacy_temporal_safety` and
`lwp_adequacy_temporal_notStuck` in the plain form and `_si_late`.
See `docs/adequacy.md`, §5.1 and §5.5.
-/

@[expose] public noncomputable section

namespace Lantana

open Iris Iris.BI Iris.ProofMode NoStepIndex
open Lantana.Model
open scoped Lantana.TrProp

/-! ## The premises at a world -/

section Premises

open Iris.ProgramLogic (Language EvContext)

variable {Expr State Event Val Ectx : Type} [Language Expr State Event Val] [EvContext Expr Ectx]
  [Crash Expr State Event Val] (GF : WorldSig) (Idx : Type) [Fairness.Assumptions Idx Expr State]
  (σ : State) (tp : ThreadPool Expr)

/-- The premise of the temporal theorems at a world: at the ghost state of the temporal layer, a
fancy update gives a state interpretation of `σ` and `tp`, the postcondition of the forked
threads and postconditions `Ψ` of the initial threads, and then, from the pieces of the initial
threads and the counts, a model update gives a resource `P` of some rank that guarantees `G` at
its rank and, from `P`, the `lWP`s of the initial threads. Reducible, as are the other premises
of this file, so that a proof of it starts with `intro _ _`. -/
abbrev AdequacyPremiseAt [InvGS GF] (G : TrProp (EventCfg Expr State Event)) : Prop :=
  ∀ [ModelGS Idx GF] [TemporalGS Expr State Event GF],
    ⊢@{IProp GF} |={⊤}=>
      ∃ (SI : StateInterp Expr State Event GF) (forkPost : ThreadId → Val → IProp GF)
        (Ψ : ThreadId → Val → IProp GF),
        let _ : LantanaGS Expr State Event Val GF :=
          { toTemporalGS := inferInstance, toStateInterp := SI, forkPost := forkPost }
        iprop(stateInterp σ [] tp ∗
          (initPieces σ tp -∗ Fair.counts (fun (_ : Idx) => some 0) -∗
            |={⊤}=>m ∃ (s : GF.I) (P : IPropAt GF s), (P.1 ⊨ₜ G) ∗ P.1 ∗
              (P.1 -∗ |={⊤}=>m [∗list] j ↦ e ∈ tp, lWP e @ j; ⊤ {{ lwp.liftTerm j Ψ }})))

/-- `AdequacyPremiseAt` with the state interpretation asked after the pieces of the initial
threads and the counts, so that it may hold them. -/
abbrev AdequacyPremiseAt.SiLate [InvGS GF] (G : TrProp (EventCfg Expr State Event)) : Prop :=
  ∀ [ModelGS Idx GF] [TemporalGS Expr State Event GF],
    ⊢@{IProp GF} initPieces σ tp -∗ Fair.counts (fun (_ : Idx) => some 0) ={⊤}=∗
      ∃ (SI : StateInterp Expr State Event GF) (forkPost : ThreadId → Val → IProp GF)
        (Ψ : ThreadId → Val → IProp GF),
        let _ : LantanaGS Expr State Event Val GF :=
          { toTemporalGS := inferInstance, toStateInterp := SI, forkPost := forkPost }
        iprop(stateInterp σ [] tp ∗
          |={⊤}=>m ∃ (s : GF.I) (P : IPropAt GF s), (P.1 ⊨ₜ G) ∗ P.1 ∗
            (P.1 -∗ |={⊤}=>m [∗list] j ↦ e ∈ tp, lWP e @ j; ⊤ {{ lwp.liftTerm j Ψ }}))

/-- `AdequacyPremiseAt` with the invariant state of the world chosen after basic updates, so
that it may depend on the ghost names allocated before it. -/
abbrev AdequacyPremiseAt.DecLate (G : TrProp (EventCfg Expr State Event)) : Prop :=
  ∀ [ModelGS Idx GF] [TemporalGS Expr State Event GF],
    ⊢@{IProp GF} |==> ∃ I : InvGS GF, letI := I; iprop(|={⊤}=>
      ∃ (SI : StateInterp Expr State Event GF) (forkPost : ThreadId → Val → IProp GF)
        (Ψ : ThreadId → Val → IProp GF),
        let _ : LantanaGS Expr State Event Val GF :=
          { toTemporalGS := inferInstance, toStateInterp := SI, forkPost := forkPost }
        iprop(stateInterp σ [] tp ∗
          (initPieces σ tp -∗ Fair.counts (fun (_ : Idx) => some 0) -∗
            |={⊤}=>m ∃ (s : GF.I) (P : IPropAt GF s), (P.1 ⊨ₜ G) ∗ P.1 ∗
              (P.1 -∗ |={⊤}=>m [∗list] j ↦ e ∈ tp, lWP e @ j; ⊤ {{ lwp.liftTerm j Ψ }}))))

/-- `AdequacyPremiseAt` with a condition on the postconditions: the postcondition of the initial
thread `j` implies `Φ j`. -/
abbrev TemporalSafetyPremiseAt [InvGS GF] (G : TrProp (EventCfg Expr State Event))
    (j : ThreadId) (Φ : ThreadId → Val → Prop) : Prop :=
  ∀ [ModelGS Idx GF] [TemporalGS Expr State Event GF],
    ⊢@{IProp GF} |={⊤}=>
      ∃ (SI : StateInterp Expr State Event GF) (forkPost : ThreadId → Val → IProp GF)
        (Ψ : ThreadId → Val → IProp GF),
        let _ : LantanaGS Expr State Event Val GF :=
          { toTemporalGS := inferInstance, toStateInterp := SI, forkPost := forkPost }
        iprop(⌜∀ v, Ψ j v ⊢ ⌜Φ j v⌝⌝ ∧ stateInterp σ [] tp ∗
          (initPieces σ tp -∗ Fair.counts (fun (_ : Idx) => some 0) -∗
            |={⊤}=>m ∃ (s : GF.I) (P : IPropAt GF s), (P.1 ⊨ₜ G) ∗ P.1 ∗
              (P.1 -∗ |={⊤}=>m [∗list] j ↦ e ∈ tp, lWP e @ j; ⊤ {{ lwp.liftTerm j Ψ }})))

/-- `TemporalSafetyPremiseAt` with the state interpretation asked after the pieces of the initial
threads and the counts. -/
abbrev TemporalSafetyPremiseAt.SiLate [InvGS GF] (G : TrProp (EventCfg Expr State Event))
    (j : ThreadId) (Φ : ThreadId → Val → Prop) : Prop :=
  ∀ [ModelGS Idx GF] [TemporalGS Expr State Event GF],
    ⊢@{IProp GF} initPieces σ tp -∗ Fair.counts (fun (_ : Idx) => some 0) ={⊤}=∗
      ∃ (SI : StateInterp Expr State Event GF) (forkPost : ThreadId → Val → IProp GF)
        (Ψ : ThreadId → Val → IProp GF),
        let _ : LantanaGS Expr State Event Val GF :=
          { toTemporalGS := inferInstance, toStateInterp := SI, forkPost := forkPost }
        iprop(⌜∀ v, Ψ j v ⊢ ⌜Φ j v⌝⌝ ∧ stateInterp σ [] tp ∗
          |={⊤}=>m ∃ (s : GF.I) (P : IPropAt GF s), (P.1 ⊨ₜ G) ∗ P.1 ∗
            (P.1 -∗ |={⊤}=>m [∗list] j ↦ e ∈ tp, lWP e @ j; ⊤ {{ lwp.liftTerm j Ψ }}))

/-- The premise of the safety theorems at a world: at the ghost state of the temporal layer, a
fancy update gives a state interpretation of `σ` and `tp`, the postcondition of the forked
threads and postconditions `Ψ` of the initial threads, that of the initial thread `j` implying
`Φ j`, and then, from the pieces of the initial threads and the counts, a model update gives the
`lWP`s of the initial threads. -/
abbrev SafetyPremiseAt [InvGS GF] (j : ThreadId) (Φ : ThreadId → Val → Prop) : Prop :=
  ∀ [ModelGS Idx GF] [TemporalGS Expr State Event GF],
    ⊢@{IProp GF} |={⊤}=>
      ∃ (SI : StateInterp Expr State Event GF) (forkPost : ThreadId → Val → IProp GF)
        (Ψ : ThreadId → Val → IProp GF),
        let _ : LantanaGS Expr State Event Val GF :=
          { toTemporalGS := inferInstance, toStateInterp := SI, forkPost := forkPost }
        iprop(⌜∀ v, Ψ j v ⊢ ⌜Φ j v⌝⌝ ∧ stateInterp σ [] tp ∗
          (initPieces σ tp -∗ Fair.counts (fun (_ : Idx) => some 0) -∗
            |={⊤}=>m [∗list] j ↦ e ∈ tp, lWP e @ j; ⊤ {{ lwp.liftTerm j Ψ }}))

/-- `SafetyPremiseAt` with the state interpretation asked after the pieces of the initial threads
and the counts, so that it may hold them. -/
abbrev SafetyPremiseAt.SiLate [InvGS GF] (j : ThreadId) (Φ : ThreadId → Val → Prop) : Prop :=
  ∀ [ModelGS Idx GF] [TemporalGS Expr State Event GF],
    ⊢@{IProp GF} initPieces σ tp -∗ Fair.counts (fun (_ : Idx) => some 0) ={⊤}=∗
      ∃ (SI : StateInterp Expr State Event GF) (forkPost : ThreadId → Val → IProp GF)
        (Ψ : ThreadId → Val → IProp GF),
        let _ : LantanaGS Expr State Event Val GF :=
          { toTemporalGS := inferInstance, toStateInterp := SI, forkPost := forkPost }
        iprop(⌜∀ v, Ψ j v ⊢ ⌜Φ j v⌝⌝ ∧ stateInterp σ [] tp ∗
          |={⊤}=>m [∗list] j ↦ e ∈ tp, lWP e @ j; ⊤ {{ lwp.liftTerm j Ψ }})

/-- `SafetyPremiseAt` with the invariant state of the world chosen after basic updates, so that it
may depend on the ghost names allocated before it. -/
abbrev SafetyPremiseAt.DecLate (j : ThreadId) (Φ : ThreadId → Val → Prop) : Prop :=
  ∀ [ModelGS Idx GF] [TemporalGS Expr State Event GF],
    ⊢@{IProp GF} |==> ∃ I : InvGS GF, letI := I; iprop(|={⊤}=>
      ∃ (SI : StateInterp Expr State Event GF) (forkPost : ThreadId → Val → IProp GF)
        (Ψ : ThreadId → Val → IProp GF),
        let _ : LantanaGS Expr State Event Val GF :=
          { toTemporalGS := inferInstance, toStateInterp := SI, forkPost := forkPost }
        iprop(⌜∀ v, Ψ j v ⊢ ⌜Φ j v⌝⌝ ∧ stateInterp σ [] tp ∗
          (initPieces σ tp -∗ Fair.counts (fun (_ : Idx) => some 0) -∗
            |={⊤}=>m [∗list] j ↦ e ∈ tp, lWP e @ j; ⊤ {{ lwp.liftTerm j Ψ }})))

end Premises

/-! ## Temporal properties -/

section Theorems

open Iris.ProgramLogic (toVal Language EvContext)

variable {Expr State Event Val Ectx : Type} [Language Expr State Event Val] [EvContext Expr Ectx]
  [Crash Expr State Event Val] {GF : WorldSig} {Idx : Type}

/-- A resource of some rank that guarantees `G` at its rank is a resource that guarantees `G` at
some level. -/
theorem exists_guarAt_of_exists_guar [InvGS GF] [ModelGS Idx GF] [LantanaGS Expr State Event Val GF]
    [Fairness.Assumptions Idx Expr State] (G : TrProp (EventCfg Expr State Event))
    (R : IProp GF → IProp GF) :
    iprop(∃ (s : GF.I) (P : IPropAt GF s), (P.1 ⊨ₜ G) ∗ P.1 ∗ R P.1) ⊢
      ∃ (s : GF.I) (P : IProp GF), (P ⊨ₜ[s] G) ∗ P ∗ R P :=
  exists_elim fun s => exists_elim fun P => exists_intro_trans s (exists_intro_trans P.1 .rfl)

variable [TemporalGpreS Idx Expr State Event GF] [Fairness.Assumptions Idx Expr State]

/-- Theorem 1 at a world, with the state interpretation asked after the pieces of the initial
threads: under `AdequacyPremiseAt.SiLate GF Idx σ tp G`, every fair behavior from `(tp, σ)` on
which the declared fairness assumptions hold satisfies `R`, a consequence of `G`. -/
theorem lwp_adequacy_temporal_si_late [InvGS GF]
    (σ : State) (tp : ThreadPool Expr) (G : TrProp (EventCfg Expr State Event))
    (R : TrProp (EventCfg Expr State Event)) (hGR : G ⊆ R)
    (τ : Trace (EventCfg Expr State Event)) (hbeh : isBehavior τ) (hfair : fairScheduling τ)
    (hhold : Fairness.Assumptions.hold (Idx := Idx) (τ.map EventCfg.cfg)) (hpos : τ.pos = 0)
    (hinit : (τ.seq 0).cfg = (tp, σ)) (h : AdequacyPremiseAt.SiLate GF Idx σ tp G) : R τ := by
  refine lwp_adequacy_temporal_gen (PROP := IProp GF) σ tp G R hGR τ hbeh hfair hhold hpos hinit
    (φ := fun _ => True) (.ofDec fun {_ _} => ?_)
  iintro Hk Hcnt
  imod h $$ Hk Hcnt with ⟨%SI, %fp, %Ψ, H⟩
  letI : LantanaGS Expr State Event Val GF :=
    { toTemporalGS := inferInstance, toStateInterp := SI, forkPost := fp }
  icases H with ⟨Hs, Hwp⟩
  imodintro
  iexists SI, fp, Ψ
  isplit
  · ipureintro
    trivial
  iframe Hs
  iapply mupd_mono (exists_guarAt_of_exists_guar G fun P =>
    iprop(P -∗ |={⊤}=>m [∗list] j ↦ e ∈ tp, lWP e @ j; ⊤ {{ lwp.liftTerm j Ψ }})) $$ Hwp

/-- Theorem 1 at a world, with the invariant state of the world chosen after basic updates:
under `AdequacyPremiseAt.DecLate GF Idx σ tp G`, every fair behavior from `(tp, σ)` on which the
declared fairness assumptions hold satisfies `R`, a consequence of `G`. -/
theorem lwp_adequacy_temporal_dec_late
    (σ : State) (tp : ThreadPool Expr) (G : TrProp (EventCfg Expr State Event))
    (R : TrProp (EventCfg Expr State Event)) (hGR : G ⊆ R)
    (τ : Trace (EventCfg Expr State Event)) (hbeh : isBehavior τ) (hfair : fairScheduling τ)
    (hhold : Fairness.Assumptions.hold (Idx := Idx) (τ.map EventCfg.cfg)) (hpos : τ.pos = 0)
    (hinit : (τ.seq 0).cfg = (tp, σ)) (h : AdequacyPremiseAt.DecLate GF Idx σ tp G) : R τ := by
  refine lwp_adequacy_temporal_gen (PROP := IProp GF) σ tp G R hGR τ hbeh hfair hhold hpos hinit
    (φ := fun _ => True) (.ofEarlySI fun {_ _} => ?_)
  imod h with ⟨%I, H⟩
  imodintro
  iexists @InvGS.toDecGS GF I
  imod H with ⟨%SI, %fp, %Ψ, H⟩
  letI : LantanaGS Expr State Event Val GF :=
    { toTemporalGS := inferInstance, toStateInterp := SI, forkPost := fp }
  icases H with ⟨Hs, Hwp⟩
  imodintro
  iexists SI, fp, Ψ
  isplit
  · ipureintro
    trivial
  iframe Hs
  iintro Hk Hcnt
  iapply mupd_mono (exists_guarAt_of_exists_guar G fun P =>
    iprop(P -∗ |={⊤}=>m [∗list] j ↦ e ∈ tp, lWP e @ j; ⊤ {{ lwp.liftTerm j Ψ }}))
  iapply Hwp $$ Hk Hcnt

/-- Theorem 1 at a world: under `AdequacyPremiseAt GF Idx σ tp G`, every fair behavior from
`(tp, σ)` on which the declared fairness assumptions hold satisfies `R`, a consequence of `G`. -/
theorem lwp_adequacy_temporal [InvGS GF]
    (σ : State) (tp : ThreadPool Expr) (G : TrProp (EventCfg Expr State Event))
    (R : TrProp (EventCfg Expr State Event)) (hGR : G ⊆ R)
    (τ : Trace (EventCfg Expr State Event)) (hbeh : isBehavior τ) (hfair : fairScheduling τ)
    (hhold : Fairness.Assumptions.hold (Idx := Idx) (τ.map EventCfg.cfg)) (hpos : τ.pos = 0)
    (hinit : (τ.seq 0).cfg = (tp, σ)) (h : AdequacyPremiseAt GF Idx σ tp G) : R τ := by
  refine lwp_adequacy_temporal_dec_late (GF := GF) σ tp G R hGR τ hbeh hfair hhold hpos hinit
    fun {_ _} => ?_
  imodintro
  iexists inferInstance
  iapply h

/-! ## Temporal properties with safety -/

/-- Theorem 1 with safety at a world, with the state interpretation asked after the pieces of the
initial threads: under `TemporalSafetyPremiseAt.SiLate GF Idx σ tp G j Φ`, every fair behavior
from `(tp, σ)` on which the declared fairness assumptions hold satisfies `R`, a consequence of
`G`, and `safetyIris j Φ`: no thread is ever stuck, and the initial thread `j`, once a value `v`,
satisfies `Φ j v`. -/
theorem lwp_adequacy_temporal_safety_si_late [InvGS GF]
    (σ : State) (tp : ThreadPool Expr) (G : TrProp (EventCfg Expr State Event))
    (R : TrProp (EventCfg Expr State Event)) (hGR : G ⊆ R) (j : ThreadId)
    (Φ : ThreadId → Val → Prop)
    (τ : Trace (EventCfg Expr State Event)) (hbeh : isBehavior τ) (hfair : fairScheduling τ)
    (hhold : Fairness.Assumptions.hold (Idx := Idx) (τ.map EventCfg.cfg)) (hpos : τ.pos = 0)
    (hinit : (τ.seq 0).cfg = (tp, σ)) (hj : j < tp.length)
    (h : TemporalSafetyPremiseAt.SiLate GF Idx σ tp G j Φ) : R τ ∧ safetyIris j Φ τ := by
  refine lwp_adequacy_temporal_safety_gen (PROP := IProp GF) σ tp G R hGR j Φ τ hbeh hfair hhold
    hpos hinit hj (.ofDec fun {_ _} => ?_)
  iintro Hk Hcnt
  imod h $$ Hk Hcnt with ⟨%SI, %fp, %Ψ, H⟩
  letI : LantanaGS Expr State Event Val GF :=
    { toTemporalGS := inferInstance, toStateInterp := SI, forkPost := fp }
  icases H with ⟨%hΨ, Hs, Hwp⟩
  imodintro
  iexists SI, fp, Ψ
  isplit
  · ipureintro
    exact hΨ
  iframe Hs
  iapply mupd_mono (exists_guarAt_of_exists_guar G fun P =>
    iprop(P -∗ |={⊤}=>m [∗list] j ↦ e ∈ tp, lWP e @ j; ⊤ {{ lwp.liftTerm j Ψ }})) $$ Hwp

/-- Theorem 1 with safety at a world: under `TemporalSafetyPremiseAt GF Idx σ tp G j Φ`, every fair
behavior from `(tp, σ)` on which the declared fairness assumptions hold satisfies `R`, a
consequence of `G`, and `safetyIris j Φ`: no thread is ever stuck, and the initial thread `j`,
once a value `v`, satisfies `Φ j v`. -/
theorem lwp_adequacy_temporal_safety [InvGS GF]
    (σ : State) (tp : ThreadPool Expr) (G : TrProp (EventCfg Expr State Event))
    (R : TrProp (EventCfg Expr State Event)) (hGR : G ⊆ R) (j : ThreadId)
    (Φ : ThreadId → Val → Prop)
    (τ : Trace (EventCfg Expr State Event)) (hbeh : isBehavior τ) (hfair : fairScheduling τ)
    (hhold : Fairness.Assumptions.hold (Idx := Idx) (τ.map EventCfg.cfg)) (hpos : τ.pos = 0)
    (hinit : (τ.seq 0).cfg = (tp, σ)) (hj : j < tp.length)
    (h : TemporalSafetyPremiseAt GF Idx σ tp G j Φ) : R τ ∧ safetyIris j Φ τ := by
  refine lwp_adequacy_temporal_safety_si_late (GF := GF) σ tp G R hGR j Φ τ hbeh
    hfair hhold hpos hinit hj fun {_ _} => ?_
  iintro Hk Hcnt
  ihave H := h
  imod H with ⟨%SI, %fp, %Ψ, H⟩
  letI : LantanaGS Expr State Event Val GF :=
    { toTemporalGS := inferInstance, toStateInterp := SI, forkPost := fp }
  icases H with ⟨%hΨ, Hs, Hwp⟩
  imodintro
  iexists SI, fp, Ψ
  isplit
  · ipureintro
    exact hΨ
  iframe Hs
  iapply Hwp $$ Hk Hcnt

/-- Theorem 1 with progress at a world, with the state interpretation asked after the pieces of
the initial threads: under `AdequacyPremiseAt.SiLate GF Idx σ tp G`, every fair behavior from
`(tp, σ)`, `tp` nonempty, on which the declared fairness assumptions hold satisfies `R`, a
consequence of `G`, and no thread of it is ever stuck. -/
theorem lwp_adequacy_temporal_notStuck_si_late [InvGS GF]
    (σ : State) (tp : ThreadPool Expr) (G : TrProp (EventCfg Expr State Event))
    (R : TrProp (EventCfg Expr State Event)) (hGR : G ⊆ R)
    (τ : Trace (EventCfg Expr State Event)) (hbeh : isBehavior τ) (hfair : fairScheduling τ)
    (hhold : Fairness.Assumptions.hold (Idx := Idx) (τ.map EventCfg.cfg)) (hpos : τ.pos = 0)
    (hinit : (τ.seq 0).cfg = (tp, σ)) (htp : tp ≠ []) (h : AdequacyPremiseAt.SiLate GF Idx σ tp G) :
    R τ ∧ (□ₜ TrProp.atomic fun c : EventCfg Expr State Event => c.cfg.NotStuck) τ := by
  refine lwp_adequacy_temporal_notStuck_gen (PROP := IProp GF) σ tp G R hGR τ hbeh hfair hhold
    hpos hinit htp (φ := fun _ => True) (.ofDec fun {_ _} => ?_)
  iintro Hk Hcnt
  imod h $$ Hk Hcnt with ⟨%SI, %fp, %Ψ, H⟩
  letI : LantanaGS Expr State Event Val GF :=
    { toTemporalGS := inferInstance, toStateInterp := SI, forkPost := fp }
  icases H with ⟨Hs, Hwp⟩
  imodintro
  iexists SI, fp, Ψ
  isplit
  · ipureintro
    trivial
  iframe Hs
  iapply mupd_mono (exists_guarAt_of_exists_guar G fun P =>
    iprop(P -∗ |={⊤}=>m [∗list] j ↦ e ∈ tp, lWP e @ j; ⊤ {{ lwp.liftTerm j Ψ }})) $$ Hwp

/-- Theorem 1 with progress at a world: under `AdequacyPremiseAt GF Idx σ tp G`, every fair behavior
from `(tp, σ)`, `tp` nonempty, on which the declared fairness assumptions hold satisfies `R`, a
consequence of `G`, and no thread of it is ever stuck. -/
theorem lwp_adequacy_temporal_notStuck [InvGS GF]
    (σ : State) (tp : ThreadPool Expr) (G : TrProp (EventCfg Expr State Event))
    (R : TrProp (EventCfg Expr State Event)) (hGR : G ⊆ R)
    (τ : Trace (EventCfg Expr State Event)) (hbeh : isBehavior τ) (hfair : fairScheduling τ)
    (hhold : Fairness.Assumptions.hold (Idx := Idx) (τ.map EventCfg.cfg)) (hpos : τ.pos = 0)
    (hinit : (τ.seq 0).cfg = (tp, σ)) (htp : tp ≠ []) (h : AdequacyPremiseAt GF Idx σ tp G) :
    R τ ∧ (□ₜ TrProp.atomic fun c : EventCfg Expr State Event => c.cfg.NotStuck) τ := by
  refine lwp_adequacy_temporal_notStuck_si_late (GF := GF) σ tp G R hGR τ hbeh
    hfair hhold hpos hinit htp fun {_ _} => ?_
  iintro Hk Hcnt
  ihave H := h
  imod H with ⟨%SI, %fp, %Ψ, H⟩
  letI : LantanaGS Expr State Event Val GF :=
    { toTemporalGS := inferInstance, toStateInterp := SI, forkPost := fp }
  icases H with ⟨Hs, Hwp⟩
  imodintro
  iexists SI, fp, Ψ
  iframe Hs
  iapply Hwp $$ Hk Hcnt

/-! ## Safety alone -/

/-- Safety at a world, with the state interpretation asked after the pieces of the initial
threads: under `SafetyPremiseAt.SiLate GF Idx σ tp j Φ`, on every fair behavior from `(tp, σ)` on
which the declared fairness assumptions hold no thread is ever stuck, and the initial thread `j`,
once a value `v`, satisfies `Φ j v`. -/
theorem lwp_adequacy_safety_si_late [InvGS GF]
    (σ : State) (tp : ThreadPool Expr) (j : ThreadId) (Φ : ThreadId → Val → Prop)
    (τ : Trace (EventCfg Expr State Event)) (hbeh : isBehavior τ) (hfair : fairScheduling τ)
    (hhold : Fairness.Assumptions.hold (Idx := Idx) (τ.map EventCfg.cfg)) (hpos : τ.pos = 0)
    (hinit : (τ.seq 0).cfg = (tp, σ)) (hj : j < tp.length)
    (h : SafetyPremiseAt.SiLate GF Idx σ tp j Φ) : safetyIris j Φ τ := by
  refine lwp_adequacy_safety_gen (PROP := IProp GF) (G := ⌜True⌝ₜ) σ tp j Φ τ hbeh hfair hhold
    hpos hinit hj (.ofDec fun {_ _} => ?_)
  iintro Hk Hcnt
  imod h $$ Hk Hcnt with ⟨%SI, %fp, %Ψ, H⟩
  letI : LantanaGS Expr State Event Val GF :=
    { toTemporalGS := inferInstance, toStateInterp := SI, forkPost := fp }
  icases H with ⟨%hΨ, Hs, Hwp⟩
  imodintro
  iexists SI, fp, Ψ
  isplit
  · ipureintro
    exact hΨ
  iframe Hs
  iapply mupd_exists_guarAt_true $$ Hwp

/-- Safety at a world: under `SafetyPremiseAt GF Idx σ tp j Φ`, on every fair behavior from
`(tp, σ)` on which the declared fairness assumptions hold no thread is ever stuck, and the initial
thread `j`, once a value `v`, satisfies `Φ j v`. -/
theorem lwp_adequacy_safety [InvGS GF]
    (σ : State) (tp : ThreadPool Expr) (j : ThreadId) (Φ : ThreadId → Val → Prop)
    (τ : Trace (EventCfg Expr State Event)) (hbeh : isBehavior τ) (hfair : fairScheduling τ)
    (hhold : Fairness.Assumptions.hold (Idx := Idx) (τ.map EventCfg.cfg)) (hpos : τ.pos = 0)
    (hinit : (τ.seq 0).cfg = (tp, σ)) (hj : j < tp.length)
    (h : SafetyPremiseAt GF Idx σ tp j Φ) : safetyIris j Φ τ := by
  refine lwp_adequacy_safety_si_late (GF := GF) σ tp j Φ τ hbeh hfair hhold hpos hinit hj
    fun {_ _} => ?_
  iintro Hk Hcnt
  imod h with ⟨%SI, %fp, %Ψ, H⟩
  letI : LantanaGS Expr State Event Val GF :=
    { toTemporalGS := inferInstance, toStateInterp := SI, forkPost := fp }
  icases H with ⟨%hΨ, Hs, Hwp⟩
  imodintro
  iexists SI, fp, Ψ
  isplit
  · ipureintro
    exact hΨ
  iframe Hs
  iapply Hwp $$ Hk Hcnt

/-- Safety at a world, with the invariant state of the world chosen after basic updates: under
`SafetyPremiseAt.DecLate GF Idx σ tp j Φ`, on every fair behavior from `(tp, σ)` on which the
declared fairness assumptions hold no thread is ever stuck, and the initial thread `j`, once a
value `v`, satisfies `Φ j v`. -/
theorem lwp_adequacy_safety_dec_late
    (σ : State) (tp : ThreadPool Expr) (j : ThreadId) (Φ : ThreadId → Val → Prop)
    (τ : Trace (EventCfg Expr State Event)) (hbeh : isBehavior τ) (hfair : fairScheduling τ)
    (hhold : Fairness.Assumptions.hold (Idx := Idx) (τ.map EventCfg.cfg)) (hpos : τ.pos = 0)
    (hinit : (τ.seq 0).cfg = (tp, σ)) (hj : j < tp.length)
    (h : SafetyPremiseAt.DecLate GF Idx σ tp j Φ) : safetyIris j Φ τ := by
  refine lwp_adequacy_safety_gen (PROP := IProp GF) (G := ⌜True⌝ₜ) σ tp j Φ τ hbeh hfair hhold
    hpos hinit hj (.ofEarlySI fun {_ _} => ?_)
  imod h with ⟨%I, H⟩
  imodintro
  iexists @InvGS.toDecGS GF I
  imod H with ⟨%SI, %fp, %Ψ, H⟩
  letI : LantanaGS Expr State Event Val GF :=
    { toTemporalGS := inferInstance, toStateInterp := SI, forkPost := fp }
  icases H with ⟨%hΨ, Hs, Hwp⟩
  imodintro
  iexists SI, fp, Ψ
  isplit
  · ipureintro
    exact hΨ
  iframe Hs
  iintro Hk Hcnt
  iapply mupd_exists_guarAt_true
  iapply Hwp $$ Hk Hcnt

end Theorems

end Lantana

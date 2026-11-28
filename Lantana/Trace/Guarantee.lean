/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.Trace.TrSpec
public import Lantana.Trace.Adequacy.Step
public import Lantana.ProgramLogic.WeakestPre

/-! # Temporal guarantees `P ⊨ₜ G`: records, certificates and the one-step property

The guarantee `P ⊨ₜ G` (`guar`): whenever `P` holds, the rest of the execution satisfies `G`.
Its records (`record`, the guarded fixpoint `recordTrI`), the certificates and bundles of the
checks (`cert`, `bundle`), the one-step property of a running system (`sysStep`), the canonical
specification `TrSpec.canon` and the class `StateFact`. See `docs/adequacy.md`, §2.
Rocq: `lantana/trace/guarantee.v`.
-/

@[expose] public noncomputable section

namespace Lantana

open Iris Iris.BI
open Iris.ProgramLogic (Language)
open Lantana.Model
open scoped Lantana.TrSpec Lantana.TrProp

variable {Expr State Obs Val : Type} {GF : BundledGFunctors}

/-! ## Records, certificates and the one-step property -/

/-- The ghost history `h` is a prefix of the run `τf`. -/
@[lantana_alias hist_trace]
def HistTrace (h : List (HistEntry Expr State)) (τf : Nat → Cfg Expr State) : Prop :=
  ∀ n' σ' tp', h[n']? = some (σ', tp') → τf n' = (tp', σ')

/-- Records: a reading `f` at a position (Rocq `recT`). -/
abbrev RecT (Expr State : Type) (GF : BundledGFunctors) :=
  (Trace (Cfg Expr State) → IProp GF) → Nat → IProp GF

/-- A running system: a resource indexed by the position and the configuration
(Rocq `sysT`). -/
abbrev SysT (Expr State : Type) (GF : BundledGFunctors) :=
  Nat → State → ThreadPool Expr → IProp GF

section Pre
variable {Idx : Type} [ModelGS Idx GF] [TemporalGS Expr State GF]

/-- The certificate of a registered entry at `n`: a later-guarded record of its content at `n`,
or, for an until discharged at `n' ≤ n`, of its right formula at `n'`. -/
@[lantana_alias cert_pre]
def certPre (tg : RecT Expr State GF) (n : Nat) : RegEntry → IProp GF
  | .mark => iprop(True)
  | .always _ γ => iprop(∃ f : Trace (Cfg Expr State) → IProp GF, savedTrI γ f ∗ ▷ tg f n)
  | .until _ k γP γQ => iprop(∃ fP fQ : Trace (Cfg Expr State) → IProp GF,
      savedTrI γP fP ∗ savedTrI γQ fQ ∗
      (▷ (tg fP n ∨ tg fQ n) ∨
        ▷ (∃ (n' i' : Nat) (Ω' : Obligations),
          ⌜n' ≤ n⌝ ∗ eventObl i' (n', Ω') k .discharged ∗ tg fQ n')))

/-- The bundle for position `n`: a registry prefix ending with the marker of `n` and the
certificates of its entries. -/
@[lantana_alias bundle_pre]
def bundlePre (tg : RecT Expr State GF) (l : List (Nat × RegEntry)) (n : Nat) : IProp GF :=
  iprop(regLb l ∗ ⌜l.getLast? = some (n, .mark)⌝ ∗ [∗list] pe ∈ l, certPre tg n pe.2)

variable [Language Expr State Obs Val] [Crash Expr State Obs Val] [StateInterp Expr State GF]
  [Fairness.Assumptions Idx Expr State]

/-- The one-step property of `Sys`: from the system at `n`, the bundle for `n`, then after the
step the system at `n + 1`, the facts about the step and `c` later credits; the fairness witnesses
stay above the counters `δ` of the declared assumptions. -/
@[lantana_alias sys_step_pre]
def sysStepPre (tg : RecT Expr State GF) (Sys : SysT Expr State GF) : IProp GF :=
  iprop(□ ∀ (c : Nat) (h : List (HistEntry Expr State)) (n : Nat) (σ : State)
      (tp : ThreadPool Expr) (g : List MEvent) (v : Nat) (Ω : Obligations) (W : Witnesses)
      (FW : FairWitnessMap (Idx × FairWitness))
      (τf : Nat → Cfg Expr State) (sched : Nat → ThreadId) (γ : Nat → ThreadId → Nat)
      (δ : Idx → Nat → Nat),
    ⌜schedule sched ⟨0, τf⟩ ∧ schedCounters sched γ ⟨0, τf⟩ ∧
      Fairness.Assumptions.counters δ ⟨0, τf⟩ ∧ OWitInvLb (fairMeasure (γ n)) Ω W ∧
      FairInvLb (fun f => δ f n) FW ∧ HistTrace h τf⌝ -∗
    historyInterp h n σ tp ∗ modelInterp g v Ω W FW n tp.length (Cfg.Crashed (tp, σ)) ∗
      Sys n σ tp -∗
    |={⊤,∅}=> ∃ l, bundlePre tg l n ∗ ▷ |={∅,⊤}=> |={⊤,∅}=> alc iprop(|={∅,⊤}=>
      ∃ (σ' : State) (tp' : ThreadPool Expr) (g' : List MEvent) (v' : Nat) (Ω' : Obligations)
        (W' : Witnesses) (FW' : FairWitnessMap (Idx × FairWitness)),
        ⌜OWitInvLb (fairMeasure (γ (n + 1))) Ω' W' ∧ FairInvLb (fun f => δ f (n + 1)) FW' ∧
          HistTrace (h ++ [(σ', tp')]) τf ∧
          ObligationsDrop (fairMeasure (γ n)) (fairMeasure (γ (n + 1))) Ω Ω'⌝ ∗
        £ₙ c ∗ historyInterp (h ++ [(σ', tp')]) (n + 1) σ' tp' ∗
        modelInterp g' v' Ω' W' FW' (n + 1) tp'.length (Cfg.Crashed (tp', σ')) ∗
        Sys (n + 1) σ' tp'))

/-- A record for `f` at `n`: for any system with the one-step property, given the bundle for
`n` and the system at `n + 1` consistent with the trace, `f` holds at `n` on the trace. -/
@[lantana_alias record_pre]
def recordPre (tg : RecT Expr State GF) : RecT Expr State GF := fun f n =>
  iprop(□ ∀ (Sys : SysT Expr State GF) (l : List (Nat × RegEntry))
      (h : List (HistEntry Expr State)) (g : List MEvent) (v : Nat) (Ω : Obligations)
      (W : Witnesses) (FW : FairWitnessMap (Idx × FairWitness))
      (τf : Nat → Cfg Expr State) (sched : Nat → ThreadId) (γ : Nat → ThreadId → Nat)
      (δ : Idx → Nat → Nat) (σ : State) (tp : ThreadPool Expr),
    sysStepPre tg Sys -∗
    ⌜schedule sched ⟨0, τf⟩ ∧ schedCounters sched γ ⟨0, τf⟩ ∧
      Fairness.Assumptions.counters δ ⟨0, τf⟩ ∧ OWitInvLb (fairMeasure (γ (n + 1))) Ω W ∧
      FairInvLb (fun f => δ f (n + 1)) FW ∧ HistTrace h τf⌝ -∗
    bundlePre tg l n -∗
    historyInterp h (n + 1) σ tp ∗
      modelInterp g v Ω W FW (n + 1) tp.length (Cfg.Crashed (tp, σ)) ∗
      Sys (n + 1) σ tp -∗
    f ⟨n, τf⟩)

end Pre

/-! ### Contractiveness: the certificates hold the records under a later -/

section Contractive
variable {Idx : Type} [ModelGS Idx GF] [TemporalGS Expr State GF]

@[lantana_alias cert_pre_contractive]
theorem certPre_contractive {k : SI} {tg₁ tg₂ : RecT Expr State GF} (h : OFE.DistLater k tg₁ tg₂)
    (n : Nat) (e : RegEntry) : certPre tg₁ n e ≡{k}≡ certPre tg₂ n e := by
  rcases e with _ | ⟨N, γ⟩ | ⟨N, o, γP, γQ⟩
  · exact .rfl
  · exact exists_ne fun f => sep_ne.ne .rfl <|
      OFE.Contractive.distLater_dist (f := BIBase.later) fun m hm => h m hm f n
  · exact exists_ne fun fP => exists_ne fun fQ => sep_ne.ne .rfl <| sep_ne.ne .rfl <|
      or_ne.ne
        (OFE.Contractive.distLater_dist (f := BIBase.later) fun m hm =>
          or_ne.ne (h m hm fP n) (h m hm fQ n))
        (OFE.Contractive.distLater_dist (f := BIBase.later) fun m hm =>
          exists_ne fun n' => exists_ne fun _ => exists_ne fun _ =>
            sep_ne.ne .rfl (sep_ne.ne .rfl (h m hm fQ n')))

@[lantana_alias bundle_pre_contractive]
theorem bundlePre_contractive {k : SI} {tg₁ tg₂ : RecT Expr State GF}
    (h : OFE.DistLater k tg₁ tg₂) (l : List (Nat × RegEntry)) (n : Nat) :
    bundlePre tg₁ l n ≡{k}≡ bundlePre tg₂ l n :=
  sep_ne.ne .rfl <| sep_ne.ne .rfl <|
    BigSepL.bigSepL_dist fun _ => certPre_contractive h n _

variable [Language Expr State Obs Val] [Crash Expr State Obs Val] [StateInterp Expr State GF]
  [Fairness.Assumptions Idx Expr State]

@[lantana_alias sys_step_pre_contractive]
theorem sysStepPre_contractive {k : SI} {tg₁ tg₂ : RecT Expr State GF}
    (h : OFE.DistLater k tg₁ tg₂) (Sys : SysT Expr State GF) :
    sysStepPre tg₁ Sys ≡{k}≡ sysStepPre tg₂ Sys := by
  unfold sysStepPre
  refine intuitionistically_ne.ne ?_
  iterate 14 refine forall_ne fun _ => ?_
  exact wand_ne.ne .rfl <| wand_ne.ne .rfl <| fupd_ne.ne <| exists_ne fun l =>
    sep_ne.ne (bundlePre_contractive h l _) .rfl

@[lantana_alias record_pre_contractive]
instance recordPre_contractive :
    OFE.Contractive (recordPre (Expr := Expr) (State := State) (GF := GF)) where
  distLater_dist h f n := by
    unfold recordPre
    refine intuitionistically_ne.ne ?_
    iterate 14 refine forall_ne fun _ => ?_
    exact wand_ne.ne (sysStepPre_contractive h _) <| wand_ne.ne .rfl <|
      wand_ne.ne (bundlePre_contractive h _ _) .rfl

end Contractive

/-! ### Records, bundles, certificates and the one-step property -/

section Records
variable {Idx : Type} [ModelGS Idx GF] [TemporalGS Expr State GF] [Language Expr State Obs Val]
  [Crash Expr State Obs Val] [StateInterp Expr State GF] [Fairness.Assumptions Idx Expr State]

/-- Records of step-indexed readings: the guarded fixpoint of `recordPre`. -/
@[lantana_alias record_trI]
def recordTrI : RecT Expr State GF := fixpoint recordPre

theorem recordTrI_eq (f : Trace (Cfg Expr State) → IProp GF) (n : Nat) :
    recordTrI f n = recordPre recordTrI f n :=
  congrFun (congrFun (fixpoint_unfold (recordPre (Expr := Expr) (State := State)
    (GF := GF)).toContractiveHom) f) n

@[lantana_alias record_trI_unfold]
theorem recordTrI_unfold (f : Trace (Cfg Expr State) → IProp GF) (n : Nat) :
    recordTrI f n ⊣⊢ recordPre recordTrI f n :=
  BiEntails.of_eq (recordTrI_eq f n)

@[lantana_alias record_trI_persistent]
instance recordTrI_persistent (f : Trace (Cfg Expr State) → IProp GF) (n : Nat) :
    Persistent (recordTrI f n) := by
  rw [recordTrI_eq]
  unfold recordPre
  infer_instance

@[lantana_alias record_trI_ne]
instance recordTrI_ne (n : Nat) :
    OFE.NonExpansive (fun f : Trace (Cfg Expr State) → IProp GF => recordTrI f n) where
  ne k f₁ f₂ hf := by
    simp only [recordTrI_eq]
    unfold recordPre
    refine intuitionistically_ne.ne ?_
    iterate 14 refine forall_ne fun _ => ?_
    exact wand_ne.ne .rfl <| wand_ne.ne .rfl <| wand_ne.ne .rfl <| wand_ne.ne .rfl (hf _)

/-- Records of internally equal readings. -/
@[lantana_alias record_trI_eq]
theorem recordTrI_internalEq (f g : Trace (Cfg Expr State) → IProp GF) (n : Nat) :
    iprop(f ≡ g) ⊢ recordTrI f n -∗ recordTrI g n :=
  wand_intro <| sep_and.trans <| imp_elim (internalEq.rewrite (fun f => recordTrI f n))

/-- The record of a trace specification at `n`. -/
@[lantana_alias record]
def record (G : TrSpec Expr State GF) (n : Nat) : IProp GF := recordTrI G.internal n

/-- The bundle for `n`, with records as the certified readings. Irreducible, so that `inext`
does not strip the laters of the certificates. -/
@[lantana_alias bundle, irreducible]
def bundle (l : List (Nat × RegEntry)) (n : Nat) : IProp GF :=
  bundlePre (recordTrI (Expr := Expr) (State := State)) l n

/-- The certificate of an entry at `n` (irreducible, as `bundle`). -/
@[lantana_alias cert, irreducible]
def cert (n : Nat) (e : RegEntry) : IProp GF :=
  certPre (recordTrI (Expr := Expr) (State := State)) n e

/-- The one-step property of a running system (irreducible, as `bundle`). -/
@[lantana_alias sys_step, irreducible]
def sysStep (Sys : SysT Expr State GF) : IProp GF := sysStepPre recordTrI Sys

theorem bundle_eq (l : List (Nat × RegEntry)) (n : Nat) :
    bundle (Expr := Expr) (State := State) (GF := GF) l n = bundlePre recordTrI l n := by
  unfold bundle; rfl

theorem cert_eq (n : Nat) (e : RegEntry) :
    cert (Expr := Expr) (State := State) (GF := GF) n e = certPre recordTrI n e := by
  unfold cert; rfl

theorem sysStep_eq (Sys : SysT Expr State GF) : sysStep Sys = sysStepPre recordTrI Sys := by
  unfold sysStep; rfl

@[lantana_alias record_persistent]
instance record_persistent (G : TrSpec Expr State GF) (n : Nat) : Persistent (record G n) := by
  unfold record; infer_instance

@[lantana_alias cert_pre_persistent]
instance certPre_persistent (n : Nat) (e : RegEntry) :
    Persistent (certPre (recordTrI (Expr := Expr) (State := State) (GF := GF)) n e) := by
  rcases e with _ | ⟨N, γ⟩ | ⟨N, o, γP, γQ⟩ <;> unfold certPre <;> infer_instance

@[lantana_alias cert_persistent]
instance cert_persistent (n : Nat) (e : RegEntry) :
    Persistent (cert (Expr := Expr) (State := State) (GF := GF) n e) := by
  rw [cert_eq]; infer_instance

@[lantana_alias bundle_persistent]
instance bundle_persistent (l : List (Nat × RegEntry)) (n : Nat) :
    Persistent (bundle (Expr := Expr) (State := State) (GF := GF) l n) := by
  rw [bundle_eq]; unfold bundlePre; infer_instance

@[lantana_alias sys_step_persistent]
instance sysStep_persistent (Sys : SysT Expr State GF) : Persistent (sysStep Sys) := by
  rw [sysStep_eq]; unfold sysStepPre; infer_instance

/-! ### Introducing and eliminating records -/

@[lantana_alias record_trI_intro]
theorem recordTrI_intro (f : Trace (Cfg Expr State) → IProp GF) (n : Nat) :
    iprop(□ ∀ (Sys : SysT Expr State GF) (l : List (Nat × RegEntry))
      (h : List (HistEntry Expr State)) (g : List MEvent) (v : Nat) (Ω : Obligations)
      (W : Witnesses) (FW : FairWitnessMap (Idx × FairWitness))
      (τf : Nat → Cfg Expr State) (sched : Nat → ThreadId) (γ : Nat → ThreadId → Nat)
      (δ : Idx → Nat → Nat) (σ : State) (tp : ThreadPool Expr),
    sysStep Sys -∗
    ⌜schedule sched ⟨0, τf⟩ ∧ schedCounters sched γ ⟨0, τf⟩ ∧
      Fairness.Assumptions.counters δ ⟨0, τf⟩ ∧ OWitInvLb (fairMeasure (γ (n + 1))) Ω W ∧
      FairInvLb (fun f => δ f (n + 1)) FW ∧ HistTrace h τf⌝ -∗
    bundle l n -∗
    historyInterp h (n + 1) σ tp ∗
      modelInterp g v Ω W FW (n + 1) tp.length (Cfg.Crashed (tp, σ)) ∗
      Sys (n + 1) σ tp -∗
    f ⟨n, τf⟩) ⊢ recordTrI f n := by
  rw [recordTrI_eq]
  unfold recordPre
  simp only [sysStep_eq, bundle_eq]
  exact .rfl

@[lantana_alias record_trI_elim]
theorem recordTrI_elim (f : Trace (Cfg Expr State) → IProp GF) {Sys : SysT Expr State GF}
    {l : List (Nat × RegEntry)} {h : List (HistEntry Expr State)} {n : Nat} {g : List MEvent}
    {v : Nat} {Ω : Obligations} {W : Witnesses} {FW : FairWitnessMap (Idx × FairWitness)}
    {τf : Nat → Cfg Expr State} {sched : Nat → ThreadId} {γ : Nat → ThreadId → Nat}
    {δ : Idx → Nat → Nat} {σ : State} {tp : ThreadPool Expr} :
    recordTrI f n ⊢ sysStep Sys -∗
    ⌜schedule sched ⟨0, τf⟩ ∧ schedCounters sched γ ⟨0, τf⟩ ∧
      Fairness.Assumptions.counters δ ⟨0, τf⟩ ∧ OWitInvLb (fairMeasure (γ (n + 1))) Ω W ∧
      FairInvLb (fun f => δ f (n + 1)) FW ∧ HistTrace h τf⌝ -∗
    bundle l n -∗
    historyInterp h (n + 1) σ tp ∗
      modelInterp g v Ω W FW (n + 1) tp.length (Cfg.Crashed (tp, σ)) ∗
      Sys (n + 1) σ tp -∗
    f ⟨n, τf⟩ := by
  rw [recordTrI_eq]
  unfold recordPre
  simp only [sysStep_eq, bundle_eq]
  exact intuitionistically_elim.trans <| (forall_elim Sys).trans <| (forall_elim l).trans <|
    (forall_elim h).trans <| (forall_elim g).trans <| (forall_elim v).trans <|
    (forall_elim Ω).trans <| (forall_elim W).trans <| (forall_elim FW).trans <|
    (forall_elim τf).trans <| (forall_elim sched).trans <| (forall_elim γ).trans <|
    (forall_elim δ).trans <| (forall_elim σ).trans <| forall_elim tp

@[lantana_alias record_intro]
theorem record_intro (G : TrSpec Expr State GF) (n : Nat) :
    iprop(□ ∀ (Sys : SysT Expr State GF) (l : List (Nat × RegEntry))
      (h : List (HistEntry Expr State)) (g : List MEvent) (v : Nat) (Ω : Obligations)
      (W : Witnesses) (FW : FairWitnessMap (Idx × FairWitness))
      (τf : Nat → Cfg Expr State) (sched : Nat → ThreadId) (γ : Nat → ThreadId → Nat)
      (δ : Idx → Nat → Nat) (σ : State) (tp : ThreadPool Expr),
    sysStep Sys -∗
    ⌜schedule sched ⟨0, τf⟩ ∧ schedCounters sched γ ⟨0, τf⟩ ∧
      Fairness.Assumptions.counters δ ⟨0, τf⟩ ∧ OWitInvLb (fairMeasure (γ (n + 1))) Ω W ∧
      FairInvLb (fun f => δ f (n + 1)) FW ∧ HistTrace h τf⌝ -∗
    bundle l n -∗
    historyInterp h (n + 1) σ tp ∗
      modelInterp g v Ω W FW (n + 1) tp.length (Cfg.Crashed (tp, σ)) ∗
      Sys (n + 1) σ tp -∗
    G.internal ⟨n, τf⟩) ⊢ record G n :=
  recordTrI_intro G.internal n

@[lantana_alias record_elim]
theorem record_elim (G : TrSpec Expr State GF) {Sys : SysT Expr State GF}
    {l : List (Nat × RegEntry)} {h : List (HistEntry Expr State)} {n : Nat} {g : List MEvent}
    {v : Nat} {Ω : Obligations} {W : Witnesses} {FW : FairWitnessMap (Idx × FairWitness)}
    {τf : Nat → Cfg Expr State} {sched : Nat → ThreadId} {γ : Nat → ThreadId → Nat}
    {δ : Idx → Nat → Nat} {σ : State} {tp : ThreadPool Expr} :
    record G n ⊢ sysStep Sys -∗
    ⌜schedule sched ⟨0, τf⟩ ∧ schedCounters sched γ ⟨0, τf⟩ ∧
      Fairness.Assumptions.counters δ ⟨0, τf⟩ ∧ OWitInvLb (fairMeasure (γ (n + 1))) Ω W ∧
      FairInvLb (fun f => δ f (n + 1)) FW ∧ HistTrace h τf⌝ -∗
    bundle l n -∗
    historyInterp h (n + 1) σ tp ∗
      modelInterp g v Ω W FW (n + 1) tp.length (Cfg.Crashed (tp, σ)) ∗
      Sys (n + 1) σ tp -∗
    G.internal ⟨n, τf⟩ :=
  recordTrI_elim G.internal

/-- Records are monotone in the reading. -/
theorem recordTrI_mono {f f' : Trace (Cfg Expr State) → IProp GF} (hf : ∀ τ, f τ ⊢ f' τ) (n : Nat) :
    recordTrI f n ⊢ recordTrI f' n := by
  rw [recordTrI_eq, recordTrI_eq]
  unfold recordPre
  refine intuitionistically_mono ?_
  iterate 14 refine forall_mono fun _ => ?_
  exact wand_mono_right <| wand_mono_right <| wand_mono_right <| wand_mono_right (hf _)

@[lantana_alias record_mono]
theorem record_mono {G G' : TrSpec Expr State GF} (hG : G ⊑ₛ G') (n : Nat) :
    record G n ⊢ record G' n :=
  recordTrI_mono (fun τ => hG τ) n

/-! ## Guarantees -/

/-- `P ⊨ₜ G`: whenever `P` holds, the rest of the execution satisfies `G`; `P` comes with the
history and the model at any view. -/
@[lantana_alias guar]
def guar (P : IProp GF) (G : TrSpec Expr State GF) : IProp GF :=
  iprop(□ ∀ (h : List (HistEntry Expr State)) (n : Nat) (σ : State) (tp : ThreadPool Expr)
      (m : List MEvent) (i : Nat) (Ω : Obligations) (W : Witnesses)
      (FW : FairWitnessMap (Idx × FairWitness)) (tc : Nat) (crashed : ThreadId → Prop),
    historyInterp h n σ tp ∗ modelInterp m i Ω W FW n tc crashed ∗ P -∗ record G n)

@[inherit_doc] scoped infix:25 " ⊨ₜ " => guar

@[lantana_alias guar_persistent]
instance guar.persistent (P : IProp GF) (G : TrSpec Expr State GF) : Persistent (P ⊨ₜ G) := by
  unfold guar; infer_instance

@[lantana_alias guar_ne]
instance guar.ne (G : TrSpec Expr State GF) : OFE.NonExpansive (fun P : IProp GF => P ⊨ₜ G) where
  ne k P₁ P₂ hP := by
    unfold guar
    refine intuitionistically_ne.ne ?_
    iterate 11 refine forall_ne fun _ => ?_
    exact wand_ne.ne (sep_ne.ne .rfl (sep_ne.ne .rfl hP)) .rfl

#lantana_ignore guar_proper "OFE is Leibniz: `guar.ne` gives the equalities."
#lantana_ignore guar_proper_ne "`guar.ne`."
#lantana_ignore record_trI_proper "OFE is Leibniz: `recordTrI_ne` gives the equalities."

theorem guar_intro (P : IProp GF) (G : TrSpec Expr State GF) :
    iprop(□ ∀ (h : List (HistEntry Expr State)) (n : Nat) (σ : State) (tp : ThreadPool Expr)
      (m : List MEvent) (i : Nat) (Ω : Obligations) (W : Witnesses)
      (FW : FairWitnessMap (Idx × FairWitness)) (tc : Nat) (crashed : ThreadId → Prop),
    historyInterp h n σ tp ∗ modelInterp m i Ω W FW n tc crashed ∗ P -∗ record G n) ⊢ P ⊨ₜ G :=
  .rfl

@[lantana_alias guar_elim]
theorem guar_elim (P : IProp GF) (G : TrSpec Expr State GF) (h : List (HistEntry Expr State))
    (n : Nat) (σ : State) (tp : ThreadPool Expr) (m : List MEvent) (i : Nat) (Ω : Obligations)
    (W : Witnesses) (FW : FairWitnessMap (Idx × FairWitness)) (tc : Nat)
    (crashed : ThreadId → Prop) :
    (P ⊨ₜ G) ⊢ historyInterp h n σ tp ∗ modelInterp m i Ω W FW n tc crashed ∗ P -∗ record G n :=
  intuitionistically_elim.trans <| (forall_elim h).trans <| (forall_elim n).trans <|
    (forall_elim σ).trans <| (forall_elim tp).trans <| (forall_elim m).trans <|
    (forall_elim i).trans <| (forall_elim Ω).trans <| (forall_elim W).trans <|
    (forall_elim FW).trans <| (forall_elim tc).trans <| forall_elim crashed

/-- For the certificates: a later-guarded content gives a later-guarded record. -/
@[lantana_alias guar_elim_later]
theorem guar_elim_later (P : IProp GF) (G : TrSpec Expr State GF)
    (h : List (HistEntry Expr State)) (n : Nat) (σ : State) (tp : ThreadPool Expr)
    (m : List MEvent) (i : Nat) (Ω : Obligations) (W : Witnesses)
    (FW : FairWitnessMap (Idx × FairWitness)) (tc : Nat) (crashed : ThreadId → Prop) :
    (P ⊨ₜ G) ⊢ ▷ P ∗ historyInterp h n σ tp ∗ modelInterp m i Ω W FW n tc crashed -∗
      ▷ record G n := by
  iintro #HG ⟨HP, HI, MI⟩
  inext
  iapply guar_elim P G h n σ tp m i Ω W FW tc crashed $$ HG
  iframe

/-- The same with a later-guarded guarantee, as stored with a registered structure. -/
@[lantana_alias guar_elim_later_guar]
theorem guar_elim_later_guar (P : IProp GF) (G : TrSpec Expr State GF)
    (h : List (HistEntry Expr State)) (n : Nat) (σ : State) (tp : ThreadPool Expr)
    (m : List MEvent) (i : Nat) (Ω : Obligations) (W : Witnesses)
    (FW : FairWitnessMap (Idx × FairWitness)) (tc : Nat) (crashed : ThreadId → Prop) :
    ▷ (P ⊨ₜ G) ⊢ ▷ P ∗ historyInterp h n σ tp ∗ modelInterp m i Ω W FW n tc crashed -∗
      ▷ record G n := by
  iintro HG ⟨HP, HI, MI⟩
  inext
  iapply guar_elim P G h n σ tp m i Ω W FW tc crashed $$ HG
  iframe

end Records

/-! ## The canonical specification -/

section Canon
variable {Idx : Type} [ModelGS Idx GF] [TemporalGS Expr State GF] [Language Expr State Obs Val]
  [Crash Expr State Obs Val] [StateInterp Expr State GF] [Fairness.Assumptions Idx Expr State]

/-- The canonical specification guaranteed by `Q`: the meet of all specifications validly
guaranteed by `Q`. -/
@[lantana_alias trSpec_canon]
def TrSpec.canon (Q : IProp GF) : TrSpec Expr State GF :=
  TrSpec.forall fun G : { G : TrSpec Expr State GF // ⊢ Q ⊨ₜ G } => G.1

end Canon

/-! ## State facts -/

/-- `StateFact P φ`: the state interpretation and `P` determine the state predicate `φ` (the
rule is `guar_stateFact`). -/
@[lantana_alias StateFact]
class StateFact [StateInterp Expr State GF] (P : IProp GF)
    (φ : outParam (State → ThreadPool Expr → Prop)) : Prop where
  state_fact : ∀ (σ : State) (tp : ThreadPool Expr), stateInterp σ tp ∗ P ⊢ ⌜φ σ tp⌝

end Lantana

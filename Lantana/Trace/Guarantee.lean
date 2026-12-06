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
specification `TrSpec.canon` and the classes of state facts (`StateFact`, `StateEventsFact`, and
their forms under `◇`, `StateFactExcept0`, `StateEventsFactExcept0`).
See `docs/adequacy.md`, §2.
-/

@[expose] public noncomputable section

namespace Lantana

open Iris Iris.BI
open Iris.ProgramLogic (Language)
open Lantana.Model
open scoped Lantana.TrSpec Lantana.TrProp

variable {Expr State Event Val : Type} {GF : BundledGFunctors}

/-! ## Records, certificates and the one-step property -/

/-- The ghost history `h` is a prefix of the run `τf`: each entry has the configuration and the
events of the position of the run with its index. -/
def HistTrace (h : List (HistEntry Expr State Event)) (τf : Nat → EventCfg Expr State Event) :
    Prop :=
  ∀ n' σ' tp' es', h[n']? = some (σ', tp', es') → τf n' = ((tp', σ'), es')

/-- A prefix of a ghost history that matches a run matches it. -/
theorem HistTrace.of_prefix {h h' : List (HistEntry Expr State Event)}
    {τf : Nat → EventCfg Expr State Event} (hh : HistTrace h' τf) (hpre : h <+: h') :
    HistTrace h τf := by
  obtain ⟨t, rfl⟩ := hpre
  intro n' σ' tp' es' hn'
  exact hh n' σ' tp' es' (by
    rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hn').1]
    exact hn')

/-- A ghost history of `n + 1` entries that matches a run has the events of the run so far at
position `n`. -/
theorem HistTrace.histEvents_eq {h : List (HistEntry Expr State Event)}
    {τf : Nat → EventCfg Expr State Event} {n : Nat} (hh : HistTrace h τf)
    (hlen : h.length = n + 1) : histEvents h = Trace.events ⟨n, τf⟩ := by
  have hmap : h.tail.map (·.2.2) = (List.range n).map fun k => (τf (k + 1)).events := by
    refine List.ext_getElem (by simp [hlen]) fun k hk₁ hk₂ => ?_
    simp only [List.length_map, List.length_range] at hk₂
    have hk : k + 1 < h.length := by omega
    have he := hh (k + 1) h[k + 1].1 h[k + 1].2.1 h[k + 1].2.2 (List.getElem?_eq_getElem hk)
    simp [List.getElem_tail, he]
  simp only [histEvents, Trace.events, List.flatMap_def, ← hmap]

/-- Records: a reading `f` at a position. -/
abbrev RecT (Expr State Event : Type) (GF : BundledGFunctors) :=
  (Trace (EventCfg Expr State Event) → IProp GF) → Nat → IProp GF

/-- A running system: a resource indexed by the position and the configuration. -/
abbrev SysT (Expr State : Type) (GF : BundledGFunctors) :=
  Nat → State → ThreadPool Expr → IProp GF

section Pre
variable {Idx : Type} [ModelGS Idx GF] [TemporalGS Expr State Event GF]

/-- The certificate of a registered entry at `n`: a later-guarded record of its content at `n`,
or, for an until discharged at `n' ≤ n`, of its right formula at `n'`. -/
def certPre (tg : RecT Expr State Event GF) (n : Nat) : RegEntry → IProp GF
  | .mark => iprop(True)
  | .always _ γ =>
    iprop(∃ f : Trace (EventCfg Expr State Event) → IProp GF, savedTrI γ f ∗ ▷ tg f n)
  | .until _ k γP γQ => iprop(∃ fP fQ : Trace (EventCfg Expr State Event) → IProp GF,
      savedTrI γP fP ∗ savedTrI γQ fQ ∗
      (▷ (tg fP n ∨ tg fQ n) ∨
        ▷ (∃ (n' i' : Nat) (Ω' : Obligations),
          ⌜n' ≤ n⌝ ∗ eventObl i' (n', Ω') k .discharged ∗ tg fQ n')))

/-- The bundle for position `n`: a registry prefix ending with the marker of `n` and the
certificates of its entries. -/
def bundlePre (tg : RecT Expr State Event GF) (l : List (Nat × RegEntry)) (n : Nat) : IProp GF :=
  iprop(regLb l ∗ ⌜l.getLast? = some (n, .mark)⌝ ∗ [∗list] pe ∈ l, certPre tg n pe.2)

variable [Language Expr State Event Val] [Crash Expr State Event Val]
  [StateInterp Expr State Event GF]
  [Fairness.Assumptions Idx Expr State]

/-- The one-step property of `Sys`: from the system at `n`, the bundle for `n`, then after the
step the system at `n + 1`, the facts about the step and `c` later credits; the fairness witnesses
stay above the counters `δ` of the declared assumptions. -/
def sysStepPre (tg : RecT Expr State Event GF) (Sys : SysT Expr State GF) : IProp GF :=
  iprop(□ ∀ (c : Nat) (h : List (HistEntry Expr State Event)) (n : Nat) (σ : State)
      (tp : ThreadPool Expr) (g : List MEvent) (v : Nat) (Ω : Obligations) (W : Witnesses)
      (FW : FairWitMap (Idx × FairWitness))
      (τf : Nat → EventCfg Expr State Event) (sched : Nat → ThreadId) (γ : Nat → ThreadId → Nat)
      (δ : Idx → Nat → Nat),
    ⌜schedule sched ⟨0, τf⟩ ∧ schedCounters sched γ ⟨0, τf⟩ ∧
      Fairness.Assumptions.counters δ (Trace.map EventCfg.cfg ⟨0, τf⟩) ∧
      OWitInvLb (fairMeasure (γ n)) Ω W ∧ FairInvLb (fun f => δ f n) FW ∧
      HistTrace h τf⌝ -∗
    historyInterp h n σ tp ∗ modelInterp g v Ω W FW n tp.length (Cfg.Crashed (tp, σ)) ∗
      Sys n σ tp -∗
    |={⊤,∅}=> ∃ l, bundlePre tg l n ∗ ▷ |={∅,⊤}=> |={⊤,∅}=> alc iprop(|={∅,⊤}=>
      ∃ (σ' : State) (tp' : ThreadPool Expr) (es' : List Event) (g' : List MEvent) (v' : Nat)
        (Ω' : Obligations) (W' : Witnesses) (FW' : FairWitMap (Idx × FairWitness)),
        ⌜OWitInvLb (fairMeasure (γ (n + 1))) Ω' W' ∧ FairInvLb (fun f => δ f (n + 1)) FW' ∧
          HistTrace (h ++ [(σ', tp', es')]) τf ∧
          ObligationsDrop (fairMeasure (γ n)) (fairMeasure (γ (n + 1))) Ω Ω'⌝ ∗
        £ₙ c ∗ historyInterp (h ++ [(σ', tp', es')]) (n + 1) σ' tp' ∗
        modelInterp g' v' Ω' W' FW' (n + 1) tp'.length (Cfg.Crashed (tp', σ')) ∗
        Sys (n + 1) σ' tp'))

/-- A record for `f` at `n`: for any system with the one-step property, given the bundle for
`n` and the system at `n + 1` consistent with the trace, `f` holds at `n` on the trace. -/
def recordPre (tg : RecT Expr State Event GF) : RecT Expr State Event GF := fun f n =>
  iprop(□ ∀ (Sys : SysT Expr State GF) (l : List (Nat × RegEntry))
      (h : List (HistEntry Expr State Event)) (g : List MEvent) (v : Nat) (Ω : Obligations)
      (W : Witnesses) (FW : FairWitMap (Idx × FairWitness))
      (τf : Nat → EventCfg Expr State Event) (sched : Nat → ThreadId) (γ : Nat → ThreadId → Nat)
      (δ : Idx → Nat → Nat) (σ : State) (tp : ThreadPool Expr),
    sysStepPre tg Sys -∗
    ⌜schedule sched ⟨0, τf⟩ ∧ schedCounters sched γ ⟨0, τf⟩ ∧
      Fairness.Assumptions.counters δ (Trace.map EventCfg.cfg ⟨0, τf⟩) ∧
      OWitInvLb (fairMeasure (γ (n + 1))) Ω W ∧ FairInvLb (fun f => δ f (n + 1)) FW ∧
      HistTrace h τf⌝ -∗
    bundlePre tg l n -∗
    historyInterp h (n + 1) σ tp ∗
      modelInterp g v Ω W FW (n + 1) tp.length (Cfg.Crashed (tp, σ)) ∗
      Sys (n + 1) σ tp -∗
    f ⟨n, τf⟩)

end Pre

/-! ### Contractiveness: the certificates hold the records under a later -/

section Contractive
variable {Idx : Type} [ModelGS Idx GF] [TemporalGS Expr State Event GF]

theorem certPre_contractive {k : SI} {tg₁ tg₂ : RecT Expr State Event GF}
    (h : OFE.DistLater k tg₁ tg₂)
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

theorem bundlePre_contractive {k : SI} {tg₁ tg₂ : RecT Expr State Event GF}
    (h : OFE.DistLater k tg₁ tg₂) (l : List (Nat × RegEntry)) (n : Nat) :
    bundlePre tg₁ l n ≡{k}≡ bundlePre tg₂ l n :=
  sep_ne.ne .rfl <| sep_ne.ne .rfl <|
    BigSepL.bigSepL_dist fun _ => certPre_contractive h n _

variable [Language Expr State Event Val] [Crash Expr State Event Val]
  [StateInterp Expr State Event GF]
  [Fairness.Assumptions Idx Expr State]

theorem sysStepPre_contractive {k : SI} {tg₁ tg₂ : RecT Expr State Event GF}
    (h : OFE.DistLater k tg₁ tg₂) (Sys : SysT Expr State GF) :
    sysStepPre tg₁ Sys ≡{k}≡ sysStepPre tg₂ Sys := by
  unfold sysStepPre
  refine intuitionistically_ne.ne ?_
  iterate 14 refine forall_ne fun _ => ?_
  exact wand_ne.ne .rfl <| wand_ne.ne .rfl <| fupd_ne.ne <| exists_ne fun l =>
    sep_ne.ne (bundlePre_contractive h l _) .rfl

instance recordPre_contractive :
    OFE.Contractive (recordPre (Expr := Expr) (State := State) (Event := Event) (GF := GF)) where
  distLater_dist h f n := by
    unfold recordPre
    refine intuitionistically_ne.ne ?_
    iterate 14 refine forall_ne fun _ => ?_
    exact wand_ne.ne (sysStepPre_contractive h _) <| wand_ne.ne .rfl <|
      wand_ne.ne (bundlePre_contractive h _ _) .rfl

end Contractive

/-! ### Records, bundles, certificates and the one-step property -/

section Records
variable {Idx : Type} [ModelGS Idx GF] [TemporalGS Expr State Event GF]
  [Language Expr State Event Val] [Crash Expr State Event Val] [StateInterp Expr State Event GF]
  [Fairness.Assumptions Idx Expr State]

/-- Records of step-indexed readings: the guarded fixpoint of `recordPre`. -/
def recordTrI : RecT Expr State Event GF := fixpoint recordPre

theorem recordTrI_eq (f : Trace (EventCfg Expr State Event) → IProp GF) (n : Nat) :
    recordTrI f n = recordPre recordTrI f n :=
  congrFun (congrFun (fixpoint_unfold (recordPre (Expr := Expr) (State := State) (Event := Event)
    (GF := GF)).toContractiveHom) f) n

theorem recordTrI_unfold (f : Trace (EventCfg Expr State Event) → IProp GF) (n : Nat) :
    recordTrI f n ⊣⊢ recordPre recordTrI f n :=
  BiEntails.of_eq (recordTrI_eq f n)

instance recordTrI_persistent (f : Trace (EventCfg Expr State Event) → IProp GF) (n : Nat) :
    Persistent (recordTrI f n) := by
  rw [recordTrI_eq]
  unfold recordPre
  infer_instance

instance recordTrI_ne (n : Nat) :
    OFE.NonExpansive (fun f : Trace (EventCfg Expr State Event) → IProp GF => recordTrI f n) where
  ne k f₁ f₂ hf := by
    simp only [recordTrI_eq]
    unfold recordPre
    refine intuitionistically_ne.ne ?_
    iterate 14 refine forall_ne fun _ => ?_
    exact wand_ne.ne .rfl <| wand_ne.ne .rfl <| wand_ne.ne .rfl <| wand_ne.ne .rfl (hf _)

/-- Records of internally equal readings. -/
theorem recordTrI_internalEq (f g : Trace (EventCfg Expr State Event) → IProp GF) (n : Nat) :
    iprop(f ≡ g) ⊢ recordTrI f n -∗ recordTrI g n :=
  wand_intro <| sep_and.trans <| imp_elim (internalEq.rewrite (fun f => recordTrI f n))

/-- The record of a trace specification at `n`. -/
def record (G : TrSpec Expr State Event GF) (n : Nat) : IProp GF := recordTrI G.internal n

/-- The bundle for `n`, with records as the certified readings. Irreducible, so that `inext`
does not strip the laters of the certificates. -/
@[irreducible]
def bundle (l : List (Nat × RegEntry)) (n : Nat) : IProp GF :=
  bundlePre (recordTrI (Expr := Expr) (State := State) (Event := Event)) l n

/-- The certificate of an entry at `n` (irreducible, as `bundle`). -/
@[irreducible]
def cert (n : Nat) (e : RegEntry) : IProp GF :=
  certPre (recordTrI (Expr := Expr) (State := State) (Event := Event)) n e

/-- The one-step property of a running system (irreducible, as `bundle`). -/
@[irreducible]
def sysStep (Sys : SysT Expr State GF) : IProp GF := sysStepPre recordTrI Sys

theorem bundle_eq (l : List (Nat × RegEntry)) (n : Nat) :
    bundle (Expr := Expr) (State := State) (Event := Event) (GF := GF) l n =
      bundlePre recordTrI l n := by
  unfold bundle; rfl

theorem cert_eq (n : Nat) (e : RegEntry) :
    cert (Expr := Expr) (State := State) (Event := Event) (GF := GF) n e =
      certPre recordTrI n e := by
  unfold cert; rfl

theorem sysStep_eq (Sys : SysT Expr State GF) : sysStep Sys = sysStepPre recordTrI Sys := by
  unfold sysStep; rfl

instance record_persistent (G : TrSpec Expr State Event GF) (n : Nat) :
    Persistent (record G n) := by
  unfold record; infer_instance

instance certPre_persistent (n : Nat) (e : RegEntry) :
    Persistent
      (certPre (recordTrI (Expr := Expr) (State := State) (Event := Event) (GF := GF)) n e) := by
  rcases e with _ | ⟨N, γ⟩ | ⟨N, o, γP, γQ⟩ <;> unfold certPre <;> infer_instance

instance cert_persistent (n : Nat) (e : RegEntry) :
    Persistent (cert (Expr := Expr) (State := State) (Event := Event) (GF := GF) n e) := by
  rw [cert_eq]; infer_instance

instance bundle_persistent (l : List (Nat × RegEntry)) (n : Nat) :
    Persistent (bundle (Expr := Expr) (State := State) (Event := Event) (GF := GF) l n) := by
  rw [bundle_eq]; unfold bundlePre; infer_instance

instance sysStep_persistent (Sys : SysT Expr State GF) : Persistent (sysStep Sys) := by
  rw [sysStep_eq]; unfold sysStepPre; infer_instance

/-! ### Introducing and eliminating records -/

theorem recordTrI_intro (f : Trace (EventCfg Expr State Event) → IProp GF) (n : Nat) :
    iprop(□ ∀ (Sys : SysT Expr State GF) (l : List (Nat × RegEntry))
      (h : List (HistEntry Expr State Event)) (g : List MEvent) (v : Nat) (Ω : Obligations)
      (W : Witnesses) (FW : FairWitMap (Idx × FairWitness))
      (τf : Nat → EventCfg Expr State Event) (sched : Nat → ThreadId) (γ : Nat → ThreadId → Nat)
      (δ : Idx → Nat → Nat) (σ : State) (tp : ThreadPool Expr),
    sysStep Sys -∗
    ⌜schedule sched ⟨0, τf⟩ ∧ schedCounters sched γ ⟨0, τf⟩ ∧
      Fairness.Assumptions.counters δ (Trace.map EventCfg.cfg ⟨0, τf⟩) ∧
      OWitInvLb (fairMeasure (γ (n + 1))) Ω W ∧ FairInvLb (fun f => δ f (n + 1)) FW ∧
      HistTrace h τf⌝ -∗
    bundle l n -∗
    historyInterp h (n + 1) σ tp ∗
      modelInterp g v Ω W FW (n + 1) tp.length (Cfg.Crashed (tp, σ)) ∗
      Sys (n + 1) σ tp -∗
    f ⟨n, τf⟩) ⊢ recordTrI f n := by
  rw [recordTrI_eq]
  unfold recordPre
  simp only [sysStep_eq, bundle_eq]
  exact .rfl

theorem recordTrI_elim (f : Trace (EventCfg Expr State Event) → IProp GF) {Sys : SysT Expr State GF}
    {l : List (Nat × RegEntry)} {h : List (HistEntry Expr State Event)} {n : Nat} {g : List MEvent}
    {v : Nat} {Ω : Obligations} {W : Witnesses} {FW : FairWitMap (Idx × FairWitness)}
    {τf : Nat → EventCfg Expr State Event} {sched : Nat → ThreadId} {γ : Nat → ThreadId → Nat}
    {δ : Idx → Nat → Nat} {σ : State} {tp : ThreadPool Expr} :
    recordTrI f n ⊢ sysStep Sys -∗
    ⌜schedule sched ⟨0, τf⟩ ∧ schedCounters sched γ ⟨0, τf⟩ ∧
      Fairness.Assumptions.counters δ (Trace.map EventCfg.cfg ⟨0, τf⟩) ∧
      OWitInvLb (fairMeasure (γ (n + 1))) Ω W ∧ FairInvLb (fun f => δ f (n + 1)) FW ∧
      HistTrace h τf⌝ -∗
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

theorem record_intro (G : TrSpec Expr State Event GF) (n : Nat) :
    iprop(□ ∀ (Sys : SysT Expr State GF) (l : List (Nat × RegEntry))
      (h : List (HistEntry Expr State Event)) (g : List MEvent) (v : Nat) (Ω : Obligations)
      (W : Witnesses) (FW : FairWitMap (Idx × FairWitness))
      (τf : Nat → EventCfg Expr State Event) (sched : Nat → ThreadId) (γ : Nat → ThreadId → Nat)
      (δ : Idx → Nat → Nat) (σ : State) (tp : ThreadPool Expr),
    sysStep Sys -∗
    ⌜schedule sched ⟨0, τf⟩ ∧ schedCounters sched γ ⟨0, τf⟩ ∧
      Fairness.Assumptions.counters δ (Trace.map EventCfg.cfg ⟨0, τf⟩) ∧
      OWitInvLb (fairMeasure (γ (n + 1))) Ω W ∧ FairInvLb (fun f => δ f (n + 1)) FW ∧
      HistTrace h τf⌝ -∗
    bundle l n -∗
    historyInterp h (n + 1) σ tp ∗
      modelInterp g v Ω W FW (n + 1) tp.length (Cfg.Crashed (tp, σ)) ∗
      Sys (n + 1) σ tp -∗
    G.internal ⟨n, τf⟩) ⊢ record G n :=
  recordTrI_intro G.internal n

theorem record_elim (G : TrSpec Expr State Event GF) {Sys : SysT Expr State GF}
    {l : List (Nat × RegEntry)} {h : List (HistEntry Expr State Event)} {n : Nat} {g : List MEvent}
    {v : Nat} {Ω : Obligations} {W : Witnesses} {FW : FairWitMap (Idx × FairWitness)}
    {τf : Nat → EventCfg Expr State Event} {sched : Nat → ThreadId} {γ : Nat → ThreadId → Nat}
    {δ : Idx → Nat → Nat} {σ : State} {tp : ThreadPool Expr} :
    record G n ⊢ sysStep Sys -∗
    ⌜schedule sched ⟨0, τf⟩ ∧ schedCounters sched γ ⟨0, τf⟩ ∧
      Fairness.Assumptions.counters δ (Trace.map EventCfg.cfg ⟨0, τf⟩) ∧
      OWitInvLb (fairMeasure (γ (n + 1))) Ω W ∧ FairInvLb (fun f => δ f (n + 1)) FW ∧
      HistTrace h τf⌝ -∗
    bundle l n -∗
    historyInterp h (n + 1) σ tp ∗
      modelInterp g v Ω W FW (n + 1) tp.length (Cfg.Crashed (tp, σ)) ∗
      Sys (n + 1) σ tp -∗
    G.internal ⟨n, τf⟩ :=
  recordTrI_elim G.internal

/-- Records are monotone in the reading. -/
theorem recordTrI_mono {f f' : Trace (EventCfg Expr State Event) → IProp GF} (hf : ∀ τ, f τ ⊢ f' τ)
    (n : Nat) :
    recordTrI f n ⊢ recordTrI f' n := by
  rw [recordTrI_eq, recordTrI_eq]
  unfold recordPre
  refine intuitionistically_mono ?_
  iterate 14 refine forall_mono fun _ => ?_
  exact wand_mono_right <| wand_mono_right <| wand_mono_right <| wand_mono_right (hf _)

theorem record_mono {G G' : TrSpec Expr State Event GF} (hG : G ⊑ₛ G') (n : Nat) :
    record G n ⊢ record G' n :=
  recordTrI_mono (fun τ => hG τ) n

/-! ## Guarantees -/

/-- `P ⊨ₜ G`: whenever `P` holds, the rest of the execution satisfies `G`; `P` comes with the
history and the model at any view. -/
def guar (P : IProp GF) (G : TrSpec Expr State Event GF) : IProp GF :=
  iprop(□ ∀ (h : List (HistEntry Expr State Event)) (n : Nat) (σ : State) (tp : ThreadPool Expr)
      (m : List MEvent) (i : Nat) (Ω : Obligations) (W : Witnesses)
      (FW : FairWitMap (Idx × FairWitness)) (tc : Nat) (crashed : ThreadId → Prop),
    historyInterp h n σ tp ∗ modelInterp m i Ω W FW n tc crashed ∗ P -∗ record G n)

@[inherit_doc] scoped infix:25 " ⊨ₜ " => guar

instance guar_persistent (P : IProp GF) (G : TrSpec Expr State Event GF) : Persistent (P ⊨ₜ G) := by
  unfold guar; infer_instance

instance guar_ne (G : TrSpec Expr State Event GF) :
    OFE.NonExpansive (fun P : IProp GF => P ⊨ₜ G) where
  ne k P₁ P₂ hP := by
    unfold guar
    refine intuitionistically_ne.ne ?_
    iterate 11 refine forall_ne fun _ => ?_
    exact wand_ne.ne (sep_ne.ne .rfl (sep_ne.ne .rfl hP)) .rfl

theorem guar_intro (P : IProp GF) (G : TrSpec Expr State Event GF) :
    iprop(□ ∀ (h : List (HistEntry Expr State Event)) (n : Nat) (σ : State) (tp : ThreadPool Expr)
      (m : List MEvent) (i : Nat) (Ω : Obligations) (W : Witnesses)
      (FW : FairWitMap (Idx × FairWitness)) (tc : Nat) (crashed : ThreadId → Prop),
    historyInterp h n σ tp ∗ modelInterp m i Ω W FW n tc crashed ∗ P -∗ record G n) ⊢ P ⊨ₜ G :=
  .rfl

theorem guar_elim (P : IProp GF) (G : TrSpec Expr State Event GF)
    (h : List (HistEntry Expr State Event))
    (n : Nat) (σ : State) (tp : ThreadPool Expr) (m : List MEvent) (i : Nat) (Ω : Obligations)
    (W : Witnesses) (FW : FairWitMap (Idx × FairWitness)) (tc : Nat)
    (crashed : ThreadId → Prop) :
    (P ⊨ₜ G) ⊢ historyInterp h n σ tp ∗ modelInterp m i Ω W FW n tc crashed ∗ P -∗ record G n :=
  intuitionistically_elim.trans <| (forall_elim h).trans <| (forall_elim n).trans <|
    (forall_elim σ).trans <| (forall_elim tp).trans <| (forall_elim m).trans <|
    (forall_elim i).trans <| (forall_elim Ω).trans <| (forall_elim W).trans <|
    (forall_elim FW).trans <| (forall_elim tc).trans <| forall_elim crashed

/-- For the certificates: a later-guarded content gives a later-guarded record. -/
theorem guar_elim_later (P : IProp GF) (G : TrSpec Expr State Event GF)
    (h : List (HistEntry Expr State Event)) (n : Nat) (σ : State) (tp : ThreadPool Expr)
    (m : List MEvent) (i : Nat) (Ω : Obligations) (W : Witnesses)
    (FW : FairWitMap (Idx × FairWitness)) (tc : Nat) (crashed : ThreadId → Prop) :
    (P ⊨ₜ G) ⊢ ▷ P ∗ historyInterp h n σ tp ∗ modelInterp m i Ω W FW n tc crashed -∗
      ▷ record G n := by
  iintro #HG ⟨HP, HI, MI⟩
  inext
  iapply guar_elim P G h n σ tp m i Ω W FW tc crashed $$ HG
  iframe

/-- The same with a later-guarded guarantee, as stored with a registered structure. -/
theorem guar_elim_later_guar (P : IProp GF) (G : TrSpec Expr State Event GF)
    (h : List (HistEntry Expr State Event)) (n : Nat) (σ : State) (tp : ThreadPool Expr)
    (m : List MEvent) (i : Nat) (Ω : Obligations) (W : Witnesses)
    (FW : FairWitMap (Idx × FairWitness)) (tc : Nat) (crashed : ThreadId → Prop) :
    ▷ (P ⊨ₜ G) ⊢ ▷ P ∗ historyInterp h n σ tp ∗ modelInterp m i Ω W FW n tc crashed -∗
      ▷ record G n := by
  iintro HG ⟨HP, HI, MI⟩
  inext
  iapply guar_elim P G h n σ tp m i Ω W FW tc crashed $$ HG
  iframe

end Records

/-! ## The canonical specification -/

section Canon
variable {Idx : Type} [ModelGS Idx GF] [TemporalGS Expr State Event GF]
  [Language Expr State Event Val] [Crash Expr State Event Val] [StateInterp Expr State Event GF]
  [Fairness.Assumptions Idx Expr State]

/-- The canonical specification guaranteed by `Q`: the meet of all specifications validly
guaranteed by `Q`. -/
def TrSpec.canon (Q : IProp GF) : TrSpec Expr State Event GF :=
  TrSpec.forall fun G : { G : TrSpec Expr State Event GF // ⊢ Q ⊨ₜ G } => G.1

end Canon

/-! ## State facts -/

/-- `StateFact P φ`: the state interpretation, after any events, and `P` determine the state
predicate `φ` (the rule is `guar_stateFact`). -/
class StateFact [StateInterp Expr State Event GF] (P : IProp GF)
    (φ : outParam (State → ThreadPool Expr → Prop)) : Prop where
  state_fact : ∀ (σ : State) (es : List Event) (tp : ThreadPool Expr),
    stateInterp σ es tp ∗ P ⊢ ⌜φ σ tp⌝

/-- `StateEventsFact P φ`: the state interpretation and `P` determine the predicate `φ` of the
state, the events so far and the thread pool (the rule is `guar_stateEventsFact`). -/
class StateEventsFact [StateInterp Expr State Event GF] (P : IProp GF)
    (φ : outParam (State → List Event → ThreadPool Expr → Prop)) : Prop where
  stateEvents_fact : ∀ (σ : State) (es : List Event) (tp : ThreadPool Expr),
    stateInterp σ es tp ∗ P ⊢ ⌜φ σ es tp⌝

/-- `StateFactExcept0 P φ`: the state interpretation, after any events, and `P` determine the
state predicate `φ` under `◇` (the rule is `guar_stateFactExcept0`). -/
class StateFactExcept0 [StateInterp Expr State Event GF] (P : IProp GF)
    (φ : outParam (State → ThreadPool Expr → Prop)) : Prop where
  state_fact_except0 : ∀ (σ : State) (es : List Event) (tp : ThreadPool Expr),
    stateInterp σ es tp ∗ P ⊢ ◇ ⌜φ σ tp⌝

/-- `StateEventsFactExcept0 P φ`: the state interpretation and `P` determine the predicate `φ`
of the state, the events so far and the thread pool under `◇` (the rule is
`guar_stateEventsFactExcept0`). -/
class StateEventsFactExcept0 [StateInterp Expr State Event GF] (P : IProp GF)
    (φ : outParam (State → List Event → ThreadPool Expr → Prop)) : Prop where
  stateEvents_fact_except0 : ∀ (σ : State) (es : List Event) (tp : ThreadPool Expr),
    stateInterp σ es tp ∗ P ⊢ ◇ ⌜φ σ es tp⌝

section StateFactInstances
variable [StateInterp Expr State Event GF]

instance (priority := low) stateFactExcept0_of_stateFact (P : IProp GF)
    (φ : State → ThreadPool Expr → Prop) [StateFact P φ] : StateFactExcept0 P φ :=
  ⟨fun σ es tp => (StateFact.state_fact σ es tp).trans except0_intro⟩

instance (priority := low) stateEventsFactExcept0_of_stateEventsFact (P : IProp GF)
    (φ : State → List Event → ThreadPool Expr → Prop) [StateEventsFact P φ] :
    StateEventsFactExcept0 P φ :=
  ⟨fun σ es tp => (StateEventsFact.stateEvents_fact σ es tp).trans except0_intro⟩

/-- A timeless resource under a later, as the content of an invariant comes out: its fact
holds under `◇`. -/
instance stateFactExcept0_later (P : IProp GF) (φ : State → ThreadPool Expr → Prop)
    [Timeless P] [StateFactExcept0 P φ] : StateFactExcept0 iprop(▷ P) φ :=
  ⟨fun σ es tp => (sep_mono except0_intro timeless_except0.mp).trans <| except0_sep.mpr.trans <|
    (except0_mono (StateFactExcept0.state_fact_except0 σ es tp)).trans except0_idem.mp⟩

/-- A timeless resource under a later, as the content of an invariant comes out: its fact about the
events so far holds under `◇`. -/
instance stateEventsFactExcept0_later (P : IProp GF)
    (φ : State → List Event → ThreadPool Expr → Prop) [Timeless P]
    [StateEventsFactExcept0 P φ] : StateEventsFactExcept0 iprop(▷ P) φ :=
  ⟨fun σ es tp => (sep_mono except0_intro timeless_except0.mp).trans <| except0_sep.mpr.trans <|
    (except0_mono (StateEventsFactExcept0.stateEvents_fact_except0 σ es tp)).trans
      except0_idem.mp⟩

end StateFactInstances

end Lantana

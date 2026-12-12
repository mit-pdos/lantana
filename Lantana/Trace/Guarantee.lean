/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.Trace.StateAtom
public import Lantana.Trace.Adequacy.Step
public import Lantana.ProgramLogic.Fairness
public import Lantana.ProgramLogic.OblForestRules
public import NoStepIndex.Model.Tower.Floor

/-! # Temporal guarantees `P ⊨ₜ[s] G`: records, bundles and the one-step property

The guarantee `P ⊨ₜ[s] G` (`guarAt`) at the level `s`: whenever `P` holds, the rest of the
execution satisfies the trace property `G`, recorded at `s`; `P ⊨ₜ G` (`guar`) is the guarantee
at the rank found for `P`. The certificates and bundles of the checks (`cert`, `bundle`), the
one-step properties of a running system (`physStep`, and `sysStep` at a level), the records of
a fact after a step (`record`, by well-founded recursion on the level, `record_unfold`), read
off the registry below their level (`reads`), the canonical properties `TrProp.canonAt` and
`TrProp.canon` and the classes of state facts (`StateFact`, `StateEventsFact`).
-/

@[expose] public noncomputable section

namespace Lantana

open Iris Iris.BI Iris.ProofMode NoStepIndex
open Iris.Std LawfulPartialMap
open Iris.ProgramLogic (Language)
open Lantana.Model
open scoped Lantana.TrProp

variable {Expr State Event Val : Type} {GF : WorldSig}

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

/-- The facts of a fair run `τf` at position `n`: the schedule `sched` with its counters `γ`, the
counters `δ` of the declared assumptions, the lower bounds of the witnesses `W` and of the
fairness witnesses `FW` at `n`, and the history `h` as a prefix of the run. -/
structure FairRunAt [Language Expr State Event Val] [Crash Expr State Event Val] {Idx : Type}
    [Fairness.Assumptions Idx Expr State] (τf : Nat → EventCfg Expr State Event)
    (sched : Nat → ThreadId) (γ : Nat → ThreadId → Nat) (δ : Idx → Nat → Nat)
    (h : List (HistEntry Expr State Event)) (n : Nat) (Ω : Obligations) (W : Witnesses)
    (FW : FairWitMap (Idx × FairWitness)) : Prop where
  schedule : schedule sched ⟨0, τf⟩
  counters : schedCounters sched γ ⟨0, τf⟩
  assumptions : Fairness.Assumptions.counters δ (Trace.map EventCfg.cfg ⟨0, τf⟩)
  owit : OWitInvLb (fairMeasure (γ n)) Ω W
  fair : FairInvLb (fun f => δ f n) FW
  hist : HistTrace h τf

/-- A running system: a resource indexed by the position and the configuration. -/
abbrev SysT (Expr State : Type) (GF : WorldSig) :=
  Nat → State → ThreadPool Expr → IProp GF

section Cert
variable [MHistGS GF.G]

/-- What the check at `n` at level `s` certifies of an entry of level below `s`: the property
of an `always` entry; the left or the right property of an `until` entry, unless its obligation
was discharged at a position before `n`; nothing of a marker or a record. -/
def cert (s : GF.I) (n : Nat) (τf : Nat → EventCfg Expr State Event) :
    RegEntry GF.I (EventCfg Expr State Event) → IProp GF
  | .mark => iprop(True)
  | .always s' _ G => iprop(⌜s' < s → G ⟨n, τf⟩⌝)
  | .until s' _ k G₁ G₂ => iprop(⌜s' < s → G₁ ⟨n, τf⟩ ∨ G₂ ⟨n, τf⟩⌝ ∨
      ∃ (n' i' : Nat) (Ω' : Obligations), ⌜n' < n⌝ ∗ eventObl i' (n', Ω') k .discharged)
  | .record _ _ => iprop(True)

instance cert_persistent (s : GF.I) (n : Nat) (τf : Nat → EventCfg Expr State Event)
    (e : RegEntry GF.I (EventCfg Expr State Event)) : Persistent (cert (GF := GF) s n τf e) := by
  cases e <;> unfold cert <;> infer_instance

theorem cert_mono {s t : GF.I} {n : Nat} {τf : Nat → EventCfg Expr State Event}
    {e : RegEntry GF.I (EventCfg Expr State Event)} (h : s ≤ t) :
    cert t n τf e ⊢ cert (GF := GF) s n τf e := by
  cases e with
  | mark => exact .rfl
  | always s' N G => exact pure_mono fun hc hs => hc (Rank.lt_of_lt_of_le hs h)
  | «until» s' N k G₁ G₂ =>
    exact or_mono (pure_mono fun hc hs => hc (Rank.lt_of_lt_of_le hs h)) .rfl
  | record s' G => exact .rfl

end Cert

section Bundle
variable [MHistGS GF.G] [TemporalGS Expr State Event GF.I GF.G]

/-- The bundle of the check at `n` at level `s`: a registry prefix ending with the marker of
`n`, and the certificates of its entries. -/
def bundle (s : GF.I) (l : List (Nat × RegEntry GF.I (EventCfg Expr State Event))) (n : Nat)
    (τf : Nat → EventCfg Expr State Event) : IProp GF :=
  iprop(regLb l ∗ ⌜l.getLast? = some (n, .mark)⌝ ∗ [∗list] pe ∈ l, cert s n τf pe.2)

instance bundle_persistent (s : GF.I) (l : List (Nat × RegEntry GF.I (EventCfg Expr State Event)))
    (n : Nat) (τf : Nat → EventCfg Expr State Event) :
    Persistent (bundle (GF := GF) s l n τf) := by
  unfold bundle; infer_instance

theorem bundle_mono {s t : GF.I} {l : List (Nat × RegEntry GF.I (EventCfg Expr State Event))}
    {n : Nat} {τf : Nat → EventCfg Expr State Event} (h : s ≤ t) :
    bundle t l n τf ⊢ bundle (GF := GF) s l n τf := by
  unfold bundle
  exact sep_mono_right (sep_mono_right (BigSepL.bigSepL_mono_of_forall (cert_mono h)))

end Bundle

section Records
variable {Idx : Type} [InvGS GF] [ModelGS Idx GF.G] [TemporalGS Expr State Event GF.I GF.G]
  [Language Expr State Event Val] [Crash Expr State Event Val]
  [StateInterp Expr State Event (IProp GF)]
  [Fairness.Assumptions Idx Expr State]

/-- The physical step of `Sys`: from the system at `n` on a fair run, the system at `n + 1`, the
facts about the obligations across the step and the fairness facts at `n + 1`. -/
def physStep (Sys : SysT Expr State GF) : IProp GF :=
  iprop(□ ∀ (h : List (HistEntry Expr State Event)) (n : Nat) (σ : State)
      (tp : ThreadPool Expr) (g : List MEvent) (v : Nat) (Ω : Obligations) (W : Witnesses)
      (FW : FairWitMap (Idx × FairWitness)) (τf : Nat → EventCfg Expr State Event)
      (sched : Nat → ThreadId) (γ : Nat → ThreadId → Nat) (δ : Idx → Nat → Nat),
    ⌜FairRunAt τf sched γ δ h n Ω W FW⌝ -∗
    historyInterp h n σ tp ∗ modelInterp g v Ω W FW n tp.length (Cfg.Crashed (tp, σ)) ∗
      Sys n σ tp -∗
    |={⊤}=> ∃ (σ' : State) (tp' : ThreadPool Expr) (es' : List Event) (g' : List MEvent)
        (v' : Nat) (Ω' : Obligations) (W' : Witnesses) (FW' : FairWitMap (Idx × FairWitness)),
      ⌜OblStep γ n Ω Ω' ∧ FairRunAt τf sched γ δ (h ++ [(σ', tp', es')]) (n + 1) Ω' W' FW'⌝ ∗
      historyInterp (h ++ [(σ', tp', es')]) (n + 1) σ' tp' ∗
      modelInterp g' v' Ω' W' FW' (n + 1) tp'.length (Cfg.Crashed (tp', σ')) ∗
      Sys (n + 1) σ' tp')

/-- The one-step property of `Sys` at level `s`: the physical step, with the bundle of the check
at `n` at level `s`. -/
def sysStep (s : GF.I) (Sys : SysT Expr State GF) : IProp GF :=
  iprop(□ ∀ (h : List (HistEntry Expr State Event)) (n : Nat) (σ : State)
      (tp : ThreadPool Expr) (g : List MEvent) (v : Nat) (Ω : Obligations) (W : Witnesses)
      (FW : FairWitMap (Idx × FairWitness)) (τf : Nat → EventCfg Expr State Event)
      (sched : Nat → ThreadId) (γ : Nat → ThreadId → Nat) (δ : Idx → Nat → Nat),
    ⌜FairRunAt τf sched γ δ h n Ω W FW⌝ -∗
    historyInterp h n σ tp ∗ modelInterp g v Ω W FW n tp.length (Cfg.Crashed (tp, σ)) ∗
      Sys n σ tp -∗
    |={⊤}=> ∃ (l : List (Nat × RegEntry GF.I (EventCfg Expr State Event))) (σ' : State)
        (tp' : ThreadPool Expr) (es' : List Event) (g' : List MEvent) (v' : Nat)
        (Ω' : Obligations) (W' : Witnesses) (FW' : FairWitMap (Idx × FairWitness)),
      ⌜OblStep γ n Ω Ω' ∧ FairRunAt τf sched γ δ (h ++ [(σ', tp', es')]) (n + 1) Ω' W' FW'⌝ ∗
      bundle s l n τf ∗ historyInterp (h ++ [(σ', tp', es')]) (n + 1) σ' tp' ∗
      modelInterp g' v' Ω' W' FW' (n + 1) tp'.length (Cfg.Crashed (tp', σ')) ∗
      Sys (n + 1) σ' tp')

/-- `Sys` gives, by `R`, the records below `s` that are registered: at any position, a registry
entry `.record s' G` at `p` with `s' < s` gives `R s' _ G p`. -/
def readsWith (s : GF.I)
    (R : ∀ s' : GF.I, s' < s → TrProp (EventCfg Expr State Event) → Nat → IProp GF)
    (Sys : SysT Expr State GF) : IProp GF :=
  iprop(□ ∀ (n : Nat) (σ : State) (tp : ThreadPool Expr) (j p : Nat) (s' : GF.I)
      (hs : s' < s) (G : TrProp (EventCfg Expr State Event)),
    regIdx j p (.record s' G) -∗ Sys n σ tp -∗ Sys n σ tp ∗ R s' hs G p)

/-- The body of a record of `G` at `n` at level `s`, given the records `R` below `s`. -/
def recordBody (s : GF.I)
    (R : ∀ s' : GF.I, s' < s → TrProp (EventCfg Expr State Event) → Nat → IProp GF)
    (G : TrProp (EventCfg Expr State Event)) (n : Nat) : IProp GF :=
  iprop(□ ∀ (Sys : SysT Expr State GF)
      (l : List (Nat × RegEntry GF.I (EventCfg Expr State Event)))
      (h : List (HistEntry Expr State Event)) (g : List MEvent) (v : Nat) (Ω Ω' : Obligations)
      (W : Witnesses) (FW : FairWitMap (Idx × FairWitness))
      (τf : Nat → EventCfg Expr State Event) (sched : Nat → ThreadId) (γ : Nat → ThreadId → Nat)
      (δ : Idx → Nat → Nat) (σ : State) (tp : ThreadPool Expr),
    sysStep s Sys -∗ readsWith s R Sys -∗
    ⌜OblStep γ n Ω Ω' ∧ FairRunAt τf sched γ δ h (n + 1) Ω' W FW⌝ -∗
    bundle s l n τf -∗
    historyInterp h (n + 1) σ tp ∗
      modelInterp g v Ω' W FW (n + 1) tp.length (Cfg.Crashed (tp, σ)) ∗ Sys (n + 1) σ tp -∗
    |={⊤}=> ⌜G ⟨n, τf⟩⌝)

/-- A record of `G` at `n` at level `s` (`record_unfold`). -/
def record : GF.I → TrProp (EventCfg Expr State Event) → Nat → IProp GF :=
  WellFounded.fix (C := fun _ => TrProp (EventCfg Expr State Event) → Nat → IProp GF)
    Rank.lt_wf recordBody

/-- `reads s Sys`: the system gives the records below `s` that are registered. -/
def reads (s : GF.I) (Sys : SysT Expr State GF) : IProp GF :=
  readsWith s (fun s' _ => record s') Sys

/-- A record of `G` at `n` at level `s`: for any system with the one-step property at `s` that
gives the registered records below `s`, given the bundle of the check at `n` and the system at
`n + 1` after the step from `n`, the fancy update of `G` at `n` on the run. -/
theorem record_unfold (s : GF.I) (G : TrProp (EventCfg Expr State Event)) (n : Nat) :
    record s G n = iprop(□ ∀ (Sys : SysT Expr State GF)
      (l : List (Nat × RegEntry GF.I (EventCfg Expr State Event)))
      (h : List (HistEntry Expr State Event)) (g : List MEvent) (v : Nat) (Ω Ω' : Obligations)
      (W : Witnesses) (FW : FairWitMap (Idx × FairWitness))
      (τf : Nat → EventCfg Expr State Event) (sched : Nat → ThreadId) (γ : Nat → ThreadId → Nat)
      (δ : Idx → Nat → Nat) (σ : State) (tp : ThreadPool Expr),
    sysStep s Sys -∗ reads s Sys -∗
    ⌜OblStep γ n Ω Ω' ∧ FairRunAt τf sched γ δ h (n + 1) Ω' W FW⌝ -∗
    bundle s l n τf -∗
    historyInterp h (n + 1) σ tp ∗
      modelInterp g v Ω' W FW (n + 1) tp.length (Cfg.Crashed (tp, σ)) ∗ Sys (n + 1) σ tp -∗
    |={⊤}=> ⌜G ⟨n, τf⟩⌝) := by
  unfold record
  rw [WellFounded.fix_eq]
  rfl

instance record_persistent (s : GF.I) (G : TrProp (EventCfg Expr State Event)) (n : Nat) :
    Persistent (record s G n) := by
  rw [record_unfold]; infer_instance

instance reads_persistent (s : GF.I) (Sys : SysT Expr State GF) : Persistent (reads s Sys) := by
  unfold reads readsWith; infer_instance

/-- A record registered below `s`, read off the system. -/
theorem reads_elim {s s' : GF.I} {Sys : SysT Expr State GF} {G : TrProp (EventCfg Expr State Event)}
    {n j p : Nat} {σ : State} {tp : ThreadPool Expr} (hs : s' < s) :
    reads s Sys ⊢ regIdx j p (.record s' G) -∗ Sys n σ tp -∗ Sys n σ tp ∗ record s' G p := by
  unfold reads readsWith
  iintro #H Hj HS
  iapply H $$ %n %σ %tp %j %p %s' %hs %G Hj HS

/-- A system that gives the records below `t` gives those below `s ≤ t`. -/
theorem reads_mono {s t : GF.I} {Sys : SysT Expr State GF} (hst : s ≤ t) :
    reads t Sys ⊢ reads s Sys := by
  unfold reads readsWith
  iintro #H !> %n %σ %tp %j %p %s' %hs %G Hj HS
  iapply H $$ %n %σ %tp %j %p %s' %(Rank.lt_of_lt_of_le hs hst) %G Hj HS

instance physStep_persistent (Sys : SysT Expr State GF) : Persistent (physStep Sys) := by
  unfold physStep; infer_instance

instance sysStep_persistent (s : GF.I) (Sys : SysT Expr State GF) :
    Persistent (sysStep s Sys) := by
  unfold sysStep; infer_instance

theorem physStep_elim {Sys : SysT Expr State GF} {h : List (HistEntry Expr State Event)}
    {n : Nat} {σ : State} {tp : ThreadPool Expr} {g : List MEvent} {v : Nat} {Ω : Obligations}
    {W : Witnesses} {FW : FairWitMap (Idx × FairWitness)} {τf : Nat → EventCfg Expr State Event}
    {sched : Nat → ThreadId} {γ : Nat → ThreadId → Nat} {δ : Idx → Nat → Nat}
    (hr : FairRunAt τf sched γ δ h n Ω W FW) :
    physStep Sys ∗ historyInterp h n σ tp ∗
      modelInterp g v Ω W FW n tp.length (Cfg.Crashed (tp, σ)) ∗ Sys n σ tp ⊢
    |={⊤}=> ∃ (σ' : State) (tp' : ThreadPool Expr) (es' : List Event) (g' : List MEvent)
        (v' : Nat) (Ω' : Obligations) (W' : Witnesses) (FW' : FairWitMap (Idx × FairWitness)),
      ⌜OblStep γ n Ω Ω' ∧ FairRunAt τf sched γ δ (h ++ [(σ', tp', es')]) (n + 1) Ω' W' FW'⌝ ∗
      historyInterp (h ++ [(σ', tp', es')]) (n + 1) σ' tp' ∗
      modelInterp g' v' Ω' W' FW' (n + 1) tp'.length (Cfg.Crashed (tp', σ')) ∗
      Sys (n + 1) σ' tp' := by
  unfold physStep
  iintro ⟨#H, HS⟩
  iapply H $$ %h %n %σ %tp %g %v %Ω %W %FW %τf %sched %γ %δ %hr HS

theorem sysStep_elim {s : GF.I} {Sys : SysT Expr State GF} {h : List (HistEntry Expr State Event)}
    {n : Nat} {σ : State} {tp : ThreadPool Expr} {g : List MEvent} {v : Nat} {Ω : Obligations}
    {W : Witnesses} {FW : FairWitMap (Idx × FairWitness)} {τf : Nat → EventCfg Expr State Event}
    {sched : Nat → ThreadId} {γ : Nat → ThreadId → Nat} {δ : Idx → Nat → Nat}
    (hr : FairRunAt τf sched γ δ h n Ω W FW) :
    sysStep s Sys ∗ historyInterp h n σ tp ∗
      modelInterp g v Ω W FW n tp.length (Cfg.Crashed (tp, σ)) ∗ Sys n σ tp ⊢
    |={⊤}=> ∃ (l : List (Nat × RegEntry GF.I (EventCfg Expr State Event))) (σ' : State)
        (tp' : ThreadPool Expr) (es' : List Event) (g' : List MEvent) (v' : Nat)
        (Ω' : Obligations) (W' : Witnesses) (FW' : FairWitMap (Idx × FairWitness)),
      ⌜OblStep γ n Ω Ω' ∧ FairRunAt τf sched γ δ (h ++ [(σ', tp', es')]) (n + 1) Ω' W' FW'⌝ ∗
      bundle s l n τf ∗ historyInterp (h ++ [(σ', tp', es')]) (n + 1) σ' tp' ∗
      modelInterp g' v' Ω' W' FW' (n + 1) tp'.length (Cfg.Crashed (tp', σ')) ∗
      Sys (n + 1) σ' tp' := by
  unfold sysStep
  iintro ⟨#H, HS⟩
  iapply H $$ %h %n %σ %tp %g %v %Ω %W %FW %τf %sched %γ %δ %hr HS

/-- The one-step property at a level gives it at every lower level. -/
theorem sysStep_mono {s t : GF.I} {Sys : SysT Expr State GF} (hst : s ≤ t) :
    sysStep t Sys ⊢ sysStep s Sys := by
  unfold sysStep
  iintro #H !> %h %n %σ %tp %g %v %Ω %W %FW %τf %sched %γ %δ %hr HS
  imod H $$ %h %n %σ %tp %g %v %Ω %W %FW %τf %sched %γ %δ %hr HS with
    ⟨%l, %σ', %tp', %es', %g', %v', %Ω', %W', %FW', %hs, #Hb, HS⟩
  ihave #Hb' := bundle_mono hst $$ Hb
  imodintro
  iexists l, σ', tp', es', g', v', Ω', W', FW'
  iframe Hb' HS
  ipureintro
  exact hs

/-! ### Introducing and eliminating records -/

theorem record_intro (s : GF.I) (G : TrProp (EventCfg Expr State Event)) (n : Nat) :
    iprop(□ ∀ (Sys : SysT Expr State GF)
      (l : List (Nat × RegEntry GF.I (EventCfg Expr State Event)))
      (h : List (HistEntry Expr State Event)) (g : List MEvent) (v : Nat) (Ω Ω' : Obligations)
      (W : Witnesses) (FW : FairWitMap (Idx × FairWitness))
      (τf : Nat → EventCfg Expr State Event) (sched : Nat → ThreadId) (γ : Nat → ThreadId → Nat)
      (δ : Idx → Nat → Nat) (σ : State) (tp : ThreadPool Expr),
    sysStep s Sys -∗ reads s Sys -∗
    ⌜OblStep γ n Ω Ω' ∧ FairRunAt τf sched γ δ h (n + 1) Ω' W FW⌝ -∗
    bundle s l n τf -∗
    historyInterp h (n + 1) σ tp ∗
      modelInterp g v Ω' W FW (n + 1) tp.length (Cfg.Crashed (tp, σ)) ∗ Sys (n + 1) σ tp -∗
    |={⊤}=> ⌜G ⟨n, τf⟩⌝) ⊢ record s G n := by
  rw [record_unfold]

theorem record_elim {s : GF.I} {G : TrProp (EventCfg Expr State Event)} {n : Nat}
    {Sys : SysT Expr State GF} {l : List (Nat × RegEntry GF.I (EventCfg Expr State Event))}
    {h : List (HistEntry Expr State Event)} {g : List MEvent} {v : Nat} {Ω Ω' : Obligations}
    {W : Witnesses} {FW : FairWitMap (Idx × FairWitness)} {τf : Nat → EventCfg Expr State Event}
    {sched : Nat → ThreadId} {γ : Nat → ThreadId → Nat} {δ : Idx → Nat → Nat} {σ : State}
    {tp : ThreadPool Expr} (hr : FairRunAt τf sched γ δ h (n + 1) Ω' W FW)
    (hs : OblStep γ n Ω Ω') :
    record s G n ∗ sysStep s Sys ∗ reads s Sys ∗ bundle s l n τf ∗
      historyInterp h (n + 1) σ tp ∗
      modelInterp g v Ω' W FW (n + 1) tp.length (Cfg.Crashed (tp, σ)) ∗ Sys (n + 1) σ tp ⊢
    |={⊤}=> ⌜G ⟨n, τf⟩⌝ := by
  rw [record_unfold]
  iintro ⟨#H, #ST, #RD, #Hb, HS⟩
  iapply H $$ %Sys %l %h %g %v %Ω %Ω' %W %FW %τf %sched %γ %δ %σ %tp ST RD %⟨hs, hr⟩ Hb HS

/-- A record eliminated against the one-step property and the bundle of a higher level. -/
theorem record_elim_le {s t : GF.I} {G : TrProp (EventCfg Expr State Event)} {n : Nat}
    {Sys : SysT Expr State GF} {l : List (Nat × RegEntry GF.I (EventCfg Expr State Event))}
    {h : List (HistEntry Expr State Event)} {g : List MEvent} {v : Nat} {Ω Ω' : Obligations}
    {W : Witnesses} {FW : FairWitMap (Idx × FairWitness)} {τf : Nat → EventCfg Expr State Event}
    {sched : Nat → ThreadId} {γ : Nat → ThreadId → Nat} {δ : Idx → Nat → Nat} {σ : State}
    {tp : ThreadPool Expr} (hst : s ≤ t) (hr : FairRunAt τf sched γ δ h (n + 1) Ω' W FW)
    (hs : OblStep γ n Ω Ω') :
    record s G n ∗ sysStep t Sys ∗ reads t Sys ∗ bundle t l n τf ∗
      historyInterp h (n + 1) σ tp ∗
      modelInterp g v Ω' W FW (n + 1) tp.length (Cfg.Crashed (tp, σ)) ∗ Sys (n + 1) σ tp ⊢
    |={⊤}=> ⌜G ⟨n, τf⟩⌝ := by
  iintro ⟨#H, #ST, #RD, #Hb, HS⟩
  ihave #ST' := sysStep_mono hst $$ ST
  ihave #RD' := reads_mono hst $$ RD
  ihave #Hb' := bundle_mono hst $$ Hb
  iapply record_elim hr hs
  iframe H ST' RD' Hb' HS

/-- A record read off a step of the system from `n`. -/
theorem record_elim_step {s t : GF.I} {G : TrProp (EventCfg Expr State Event)} {n : Nat}
    {Sys : SysT Expr State GF} {h : List (HistEntry Expr State Event)} {σ : State}
    {tp : ThreadPool Expr} {g : List MEvent} {v : Nat} {Ω : Obligations} {W : Witnesses}
    {FW : FairWitMap (Idx × FairWitness)} {τf : Nat → EventCfg Expr State Event}
    {sched : Nat → ThreadId} {γ : Nat → ThreadId → Nat} {δ : Idx → Nat → Nat} (hst : s ≤ t)
    (hr : FairRunAt τf sched γ δ h n Ω W FW) :
    record s G n ∗ sysStep t Sys ∗ reads t Sys ∗ historyInterp h n σ tp ∗
      modelInterp g v Ω W FW n tp.length (Cfg.Crashed (tp, σ)) ∗ Sys n σ tp ⊢
    |={⊤}=> ⌜G ⟨n, τf⟩⌝ := by
  iintro ⟨#H, #ST, #RD, HS⟩
  imod sysStep_elim hr $$ [ST HS] with
    ⟨%l, %σ', %tp', %es', %g', %v', %Ω', %W', %FW', %⟨hs, hr'⟩, #Hb, HS⟩
  · iframe ST HS
  iapply record_elim_le hst hr' hs
  iframe H ST RD Hb HS

/-- Records are monotone in the trace property. -/
theorem record_mono {s : GF.I} {G G' : TrProp (EventCfg Expr State Event)} (hG : G ⊆ G')
    (n : Nat) : record s G n ⊢ record s G' n := by
  rw [record_unfold, record_unfold]
  iintro #H !> %Sys %l %h %g %v %Ω %Ω' %W %FW %τf %sched %γ %δ %σ %tp #ST #RD %hr #Hb HS
  ihave H' := H $$ %Sys %l %h %g %v %Ω %Ω' %W %FW %τf %sched %γ %δ %σ %tp ST RD %hr Hb HS
  iapply fupd_mono (pure_mono (hG _)) $$ H'

/-- Records are monotone in the level: a higher level assumes more of the system. -/
theorem record_mono_rank {s t : GF.I} {G : TrProp (EventCfg Expr State Event)} {n : Nat}
    (hst : s ≤ t) : record s G n ⊢ record t G n := by
  rw [record_unfold, record_unfold]
  iintro #H !> %Sys %l %h %g %v %Ω %Ω' %W %FW %τf %sched %γ %δ %σ %tp #ST #RD %hr #Hb HS
  iapply H $$ %Sys %l %h %g %v %Ω %Ω' %W %FW %τf %sched %γ %δ %σ %tp [] [] %hr [] HS
  · iapply sysStep_mono hst $$ ST
  · iapply reads_mono hst $$ RD
  · iapply bundle_mono hst $$ Hb

/-- The record of a meet of trace properties, from the records of its members. -/
theorem record_forall {X : Sort _} {s : GF.I} (G : X → TrProp (EventCfg Expr State Event))
    (n : Nat) : iprop(∀ x, record s (G x) n) ⊢ record s (∀ₜ x, G x) n := by
  simp only [record_unfold]
  iintro #H !> %Sys %l %h %g %v %Ω %Ω' %W %FW %τf %sched %γ %δ %σ %tp #ST #RD %hr #Hb HS
  unfold TrProp.forall
  iapply fupd_pure_forall
  iintro %x
  iapply H $$ %x %Sys %l %h %g %v %Ω %Ω' %W %FW %τf %sched %γ %δ %σ %tp ST RD %hr Hb HS

theorem record_and {s : GF.I} (G₁ G₂ : TrProp (EventCfg Expr State Event)) (n : Nat) :
    iprop(record s G₁ n ∧ record s G₂ n) ⊢ record s (G₁ ∧ₜ G₂) n := by
  simp only [record_unfold]
  iintro ⟨#H₁, #H₂⟩ !> %Sys %l %h %g %v %Ω %Ω' %W %FW %τf %sched %γ %δ %σ %tp #ST #RD %hr #Hb HS
  imod fupd_pure_keep $$ [HS] with ⟨%h₁, HS⟩
  · isplitl []
    · iintro HS
      iapply H₁ $$ %Sys %l %h %g %v %Ω %Ω' %W %FW %τf %sched %γ %δ %σ %tp ST RD %hr Hb HS
    · iexact HS
  imod H₂ $$ %Sys %l %h %g %v %Ω %Ω' %W %FW %τf %sched %γ %δ %σ %tp ST RD %hr Hb HS with %h₂
  imodintro
  ipureintro
  exact ⟨h₁, h₂⟩

/-! ## Guarantees at a level -/

/-- `P ⊨ₜ[s] G`: whenever `P` holds, the rest of the execution satisfies `G`; `P` comes with the
history and the model at any view, and gives the record of `G` at the level `s`. -/
def guarAt (s : GF.I) (P : IProp GF) (G : TrProp (EventCfg Expr State Event)) : IProp GF :=
  iprop(□ ∀ (h : List (HistEntry Expr State Event)) (n : Nat) (σ : State) (tp : ThreadPool Expr)
      (m : List MEvent) (i : Nat) (Ω : Obligations) (W : Witnesses)
      (FW : FairWitMap (Idx × FairWitness)) (tc : Nat) (crashed : ThreadId → Prop),
    historyInterp h n σ tp ∗ modelInterp m i Ω W FW n tc crashed ∗ P -∗ record s G n)

@[inherit_doc guarAt]
scoped notation:25 P:26 " ⊨ₜ[" s "] " G:26 => guarAt s P G

instance guarAt_persistent (s : GF.I) (P : IProp GF) (G : TrProp (EventCfg Expr State Event)) :
    Persistent (P ⊨ₜ[s] G) := by
  unfold guarAt; infer_instance

theorem guarAt_intro (s : GF.I) (P : IProp GF) (G : TrProp (EventCfg Expr State Event)) :
    iprop(□ ∀ (h : List (HistEntry Expr State Event)) (n : Nat) (σ : State) (tp : ThreadPool Expr)
      (m : List MEvent) (i : Nat) (Ω : Obligations) (W : Witnesses)
      (FW : FairWitMap (Idx × FairWitness)) (tc : Nat) (crashed : ThreadId → Prop),
    historyInterp h n σ tp ∗ modelInterp m i Ω W FW n tc crashed ∗ P -∗ record s G n) ⊢
      P ⊨ₜ[s] G :=
  .rfl

theorem guarAt_elim (s : GF.I) (P : IProp GF) (G : TrProp (EventCfg Expr State Event))
    (h : List (HistEntry Expr State Event)) (n : Nat) (σ : State) (tp : ThreadPool Expr)
    (m : List MEvent) (i : Nat) (Ω : Obligations) (W : Witnesses)
    (FW : FairWitMap (Idx × FairWitness)) (tc : Nat) (crashed : ThreadId → Prop) :
    (P ⊨ₜ[s] G) ⊢ historyInterp h n σ tp ∗ modelInterp m i Ω W FW n tc crashed ∗ P -∗
      record s G n :=
  intuitionistically_elim.trans <| (forall_elim h).trans <| (forall_elim n).trans <|
    (forall_elim σ).trans <| (forall_elim tp).trans <| (forall_elim m).trans <|
    (forall_elim i).trans <| (forall_elim Ω).trans <| (forall_elim W).trans <|
    (forall_elim FW).trans <| (forall_elim tc).trans <| forall_elim crashed

/-- The guarantee applied with the resources kept: its conclusion is persistent. -/
theorem guarAt_elim_keep (s : GF.I) (P : IProp GF) (G : TrProp (EventCfg Expr State Event))
    (h : List (HistEntry Expr State Event)) (n : Nat) (σ : State) (tp : ThreadPool Expr)
    (m : List MEvent) (i : Nat) (Ω : Obligations) (W : Witnesses)
    (FW : FairWitMap (Idx × FairWitness)) (tc : Nat) (crashed : ThreadId → Prop) :
    (P ⊨ₜ[s] G) ⊢ historyInterp h n σ tp ∗ modelInterp m i Ω W FW n tc crashed ∗ P -∗
      record s G n ∗ historyInterp h n σ tp ∗ modelInterp m i Ω W FW n tc crashed ∗ P := by
  iintro #HG ⟨HI, HM, HP⟩
  ihave #R := guarAt_elim s P G h n σ tp m i Ω W FW tc crashed $$ HG [HI HM HP]
  · iframe HI HM HP
  iframe R HI HM HP

/-! ## Guarantees at the rank found -/

/-- `P ⊨ₜ G`: the guarantee at the level `s`, the rank found for `P`. -/
@[reducible] def guar (P : IProp GF) {s : GF.I} [HasRank P s]
    (G : TrProp (EventCfg Expr State Event)) : IProp GF :=
  guarAt s P G

@[inherit_doc] scoped infix:25 " ⊨ₜ " => guar

theorem guar_eq_guarAt (P : IProp GF) {s : GF.I} [HasRank P s]
    (G : TrProp (EventCfg Expr State Event)) : (P ⊨ₜ G) = (P ⊨ₜ[s] G) :=
  rfl

theorem guar_intro (P : IProp GF) {s : GF.I} [HasRank P s]
    (G : TrProp (EventCfg Expr State Event)) :
    iprop(□ ∀ (h : List (HistEntry Expr State Event)) (n : Nat) (σ : State) (tp : ThreadPool Expr)
      (m : List MEvent) (i : Nat) (Ω : Obligations) (W : Witnesses)
      (FW : FairWitMap (Idx × FairWitness)) (tc : Nat) (crashed : ThreadId → Prop),
    historyInterp h n σ tp ∗ modelInterp m i Ω W FW n tc crashed ∗ P -∗ record s G n) ⊢
      P ⊨ₜ G :=
  guarAt_intro s P G

theorem guar_elim (P : IProp GF) {s : GF.I} [HasRank P s] (G : TrProp (EventCfg Expr State Event))
    (h : List (HistEntry Expr State Event)) (n : Nat) (σ : State) (tp : ThreadPool Expr)
    (m : List MEvent) (i : Nat) (Ω : Obligations) (W : Witnesses)
    (FW : FairWitMap (Idx × FairWitness)) (tc : Nat) (crashed : ThreadId → Prop) :
    (P ⊨ₜ G) ⊢ historyInterp h n σ tp ∗ modelInterp m i Ω W FW n tc crashed ∗ P -∗
      record s G n :=
  guarAt_elim s P G h n σ tp m i Ω W FW tc crashed

theorem guar_elim_keep (P : IProp GF) {s : GF.I} [HasRank P s]
    (G : TrProp (EventCfg Expr State Event)) (h : List (HistEntry Expr State Event)) (n : Nat)
    (σ : State) (tp : ThreadPool Expr) (m : List MEvent) (i : Nat) (Ω : Obligations)
    (W : Witnesses) (FW : FairWitMap (Idx × FairWitness)) (tc : Nat)
    (crashed : ThreadId → Prop) :
    (P ⊨ₜ G) ⊢ historyInterp h n σ tp ∗ modelInterp m i Ω W FW n tc crashed ∗ P -∗
      record s G n ∗ historyInterp h n σ tp ∗ modelInterp m i Ω W FW n tc crashed ∗ P :=
  guarAt_elim_keep s P G h n σ tp m i Ω W FW tc crashed

end Records

/-! ## The canonical trace property -/

section Canon
variable {Idx : Type} [InvGS GF] [ModelGS Idx GF.G] [TemporalGS Expr State Event GF.I GF.G]
  [Language Expr State Event Val] [Crash Expr State Event Val]
  [StateInterp Expr State Event (IProp GF)]
  [Fairness.Assumptions Idx Expr State]

/-- The canonical trace property guaranteed by `Q` at `s`: the meet of all trace properties
validly guaranteed by `Q` at `s`. -/
def TrProp.canonAt (s : GF.I) (Q : IProp GF) : TrProp (EventCfg Expr State Event) :=
  fun τ => ∀ G : {G : TrProp (EventCfg Expr State Event) // ⊢ Q ⊨ₜ[s] G}, G.1 τ

/-- The canonical trace property guaranteed by `Q`, at the rank found for `Q`. -/
def TrProp.canon (Q : IProp GF) {s : GF.I} [HasRank Q s] : TrProp (EventCfg Expr State Event) :=
  TrProp.canonAt s Q

theorem TrProp.canon_eq_canonAt (Q : IProp GF) {s : GF.I} [HasRank Q s] :
    TrProp.canon (Expr := Expr) (State := State) Q = TrProp.canonAt s Q :=
  rfl

end Canon

/-! ## State facts -/

/-- `StateFact P φ`: the state interpretation, after any events, and `P` determine the state
predicate `φ` (the rule is `guar_stateFact`). -/
class StateFact [StateInterp Expr State Event (IProp GF)] (P : IProp GF)
    (φ : outParam (State → ThreadPool Expr → Prop)) : Prop where
  state_fact : ∀ (σ : State) (es : List Event) (tp : ThreadPool Expr),
    stateInterp σ es tp ∗ P ⊢ ⌜φ σ tp⌝

/-- `StateEventsFact P φ`: the state interpretation and `P` determine the predicate `φ` of the
state, the events so far and the thread pool (the rule is `guar_stateEventsFact`). -/
class StateEventsFact [StateInterp Expr State Event (IProp GF)] (P : IProp GF)
    (φ : outParam (State → List Event → ThreadPool Expr → Prop)) : Prop where
  stateEvents_fact : ∀ (σ : State) (es : List Event) (tp : ThreadPool Expr),
    stateInterp σ es tp ∗ P ⊢ ⌜φ σ es tp⌝

end Lantana

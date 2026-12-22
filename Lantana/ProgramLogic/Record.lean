/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.Model.Update
public import Lantana.ProgramLogic.Registry
public import Lantana.ProgramLogic.StateAtom
public import Lantana.ProgramLogic.Adequacy.Step

/-! # Records and guarantees under a bound

The guarantee `guarAt β d s P T` at the level `s`: whenever `P` holds, the rest of the execution
satisfies the trace property `T`, recorded at `s`. A record of a fact (`record β d s T n`) is
defined by well-founded recursion on the level: it gives the fact against any running system
whose states fit under the bound `β` (`FitSys β`), that has the one-step property at its level
(`sysStep`) and that gives the records below it (`reads`). Every masked update is `fupd β d ⊤ ⊤`,
under the one bound `β` at the decoder `d`; a record ranges over the systems that fit, so that it
fits itself, at the rank of the bound. Levels are an index of their own, the ordinals
`Ordinal.{0}`, unrelated to the ranks of the propositions. The file also holds the facts of a
fair run at a position (`FairRunAt`) and the certificates and bundles of the checks of adequacy.
See `docs/adequacy.md`, §2.

## Main statements
`FairRunAt`, `FitSys`, `cert`, `bundle`, `physStep`, `sysStep`, `record`, `record_eq`,
`record_elim`, `guarAt`, `guarAt_elim` -/

@[expose] public noncomputable section

namespace Lantana

open Iris Iris.BI Iris.ProofMode NoStepIndex
open Iris.Std LawfulPartialMap
open Iris.ProgramLogic (Language)
open Lantana.Model
open Ordinals (Ordinal)
open scoped Lantana.TrProp

/-! ## Fair runs -/

section Run

variable {Expr State Event Val : Type}

/-- The ghost history `h` is a prefix of the run `τf`: each entry has the configuration and the
events of the position of the run with its index. -/
def HistTrace (h : List (HistEntry Expr State Event)) (τf : Nat → EventCfg Expr State Event) :
    Prop :=
  ∀ n' σ' tp' es', h[n']? = some (σ', tp', es') → τf n' = ((tp', σ'), es')

theorem HistTrace.of_prefix {h h' : List (HistEntry Expr State Event)}
    {τf : Nat → EventCfg Expr State Event} (hh : HistTrace h' τf) (hpre : h <+: h') :
    HistTrace h τf := by
  obtain ⟨t, rfl⟩ := hpre
  intro n' σ' tp' es' hn'
  exact hh n' σ' tp' es' (by
    rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hn').1]
    exact hn')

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

end Run

/-! ## Systems that fit under a bound -/

section Systems

variable {B : Type 2} [UCMRA B] {GF : Type 3 → Type 3} [∀ X, UCMRA (GF X)] {Expr State : Type}

/-- A running system: a resource indexed by the position and the configuration. -/
abbrev SysT (B : Type 2) [UCMRA B] (GF : Type 3 → Type 3) [∀ X, UCMRA (GF X)]
    (Expr State : Type) : Type 3 :=
  Nat → State → ThreadPool Expr → iProp B GF

/-- `P` fits at the rank of the bound `β`. Under `⊤`, which is no rank, every proposition does. -/
def FitsUnder (β : Bound Ordinal.{2}) (P : iProp B GF) : Prop :=
  ∀ b, β = .rank b → Fits b P

/-- The systems whose every state fits under `β`: those over which a record ranges. A system
appears on the left of a wand in a record, so that the proof that a record fits needs its
systems to fit. -/
abbrev FitSys (β : Bound Ordinal.{2}) : Type 3 :=
  {Sys : SysT B GF Expr State // ∀ n σ tp, FitsUnder β (Sys n σ tp)}

end Systems

variable {B : Type 2} [UCMRA B] {GF : Type 3 → Type 3} [∀ X, UCMRA (GF X)]
  {U : Type 3 → Type 3} [InvIn GF U]
  {Expr State Event Val : Type} {Idx : Type} [ModelIn Idx B]

/-! ## Certificates and bundles -/

/-- What the check at `n` at level `s` certifies of an entry of level below `s`: the property
of an `always` entry; the left or the right property of an `until` entry, unless its obligation
was discharged at a position before `n`; nothing of a marker or a record. -/
def cert (s : Ordinal.{0}) (n : Nat) (τf : Nat → EventCfg Expr State Event) :
    RegEntry (EventCfg Expr State Event) → iProp B GF
  | .mark => iprop(True)
  | .always s' _ T => iprop(⌜s' < s → T ⟨n, τf⟩⌝)
  | .until s' _ k T₁ T₂ => iprop(⌜s' < s → T₁ ⟨n, τf⟩ ∨ T₂ ⟨n, τf⟩⌝ ∨
      ∃ (n' i' : Nat) (Ω' : Obligations), ⌜n' < n⌝ ∗ eventObl i' (n', Ω') k .discharged)
  | .record _ _ => iprop(True)

instance cert_persistent (s : Ordinal.{0}) (n : Nat) (τf : Nat → EventCfg Expr State Event)
    (e : RegEntry (EventCfg Expr State Event)) : Persistent (cert s n τf e : iProp B GF) := by
  cases e <;> unfold cert <;> infer_instance

/-- A certificate has the rank zero. -/
instance cert_hasRank (s : Ordinal.{0}) (n : Nat) (τf : Nat → EventCfg Expr State Event)
    (e : RegEntry (EventCfg Expr State Event)) :
    HasRank (cert s n τf e : iProp B GF) Rank.zero := by
  cases e <;> unfold cert <;> infer_instance

/-- Antitone in the level: what the check at `t` certifies, it certifies at any `s ≤ t`. -/
theorem cert_mono {s t : Ordinal.{0}} {n : Nat} {τf : Nat → EventCfg Expr State Event}
    {e : RegEntry (EventCfg Expr State Event)} (h : s ≤ t) :
    cert t n τf e ⊢ (cert s n τf e : iProp B GF) := by
  cases e with
  | mark => exact .rfl
  | always s' N T => exact pure_mono fun hc hs => hc (Ordinal.lt_of_lt_of_le hs h)
  | «until» s' N k T₁ T₂ =>
    exact or_mono (pure_mono fun hc hs => hc (Ordinal.lt_of_lt_of_le hs h)) .rfl
  | record s' T => exact .rfl

variable [TraceIn Expr State Event B]

/-- The bundle of the check at `n` at level `s`: a registry prefix ending with the marker of
`n`, and the certificates of its entries. -/
def bundle (s : Ordinal.{0}) (l : List (Nat × RegEntry (EventCfg Expr State Event))) (n : Nat)
    (τf : Nat → EventCfg Expr State Event) : iProp B GF :=
  iprop(regLb l ∗ ⌜l.getLast? = some (n, .mark)⌝ ∗ [∗list] pe ∈ l, cert s n τf pe.2)

instance bundle_persistent (s : Ordinal.{0}) (l : List (Nat × RegEntry (EventCfg Expr State Event)))
    (n : Nat) (τf : Nat → EventCfg Expr State Event) :
    Persistent (bundle s l n τf : iProp B GF) := by
  unfold bundle; infer_instance

/-- A bundle has the rank zero. -/
instance bundle_hasRank (s : Ordinal.{0}) (l : List (Nat × RegEntry (EventCfg Expr State Event)))
    (n : Nat) (τf : Nat → EventCfg Expr State Event) :
    HasRank (bundle s l n τf : iProp B GF) Rank.zero := by
  unfold bundle; infer_instance

/-- Antitone in the level: the bundle at `t` gives the bundle at any `s ≤ t`. -/
theorem bundle_mono {s t : Ordinal.{0}} {l : List (Nat × RegEntry (EventCfg Expr State Event))}
    {n : Nat} {τf : Nat → EventCfg Expr State Event} (h : s ≤ t) :
    bundle t l n τf ⊢ (bundle s l n τf : iProp B GF) := by
  unfold bundle
  exact sep_mono_right (sep_mono_right (BigSepL.bigSepL_mono_of_forall (cert_mono h)))

/-! ## Records -/

section Records

variable [LProgramG B GF Expr State Event Val] [Language Expr State Event Val]
  [Crash Expr State Event Val] [Fairness.Assumptions Idx Expr State]

/-- The physical step of a system: from the system at `n` on a fair run, the system at `n + 1`,
the facts about the obligations across the step and the fairness facts at `n + 1`. -/
def physStep (β : Bound Ordinal.{2}) (d : Label Ordinal.{2} B GF U → iProp B GF)
    (Sys : SysT B GF Expr State) : iProp B GF :=
  iprop(□ ∀ (h : List (HistEntry Expr State Event)) (n : Nat) (σ : State)
      (tp : ThreadPool Expr) (g : List MEvent) (v : Nat) (Ω : Obligations) (W : Witnesses)
      (FW : FairWitMap (Idx × FairWitness)) (τf : Nat → EventCfg Expr State Event)
      (sched : Nat → ThreadId) (γ : Nat → ThreadId → Nat) (δ : Idx → Nat → Nat),
    ⌜FairRunAt τf sched γ δ h n Ω W FW⌝ -∗
    historyInterp h n σ tp ∗ modelInterp g v Ω W FW n tp.length (Cfg.Crashed (tp, σ)) ∗
      Sys n σ tp -∗
    fupd β d ⊤ ⊤ iprop(∃ (σ' : State) (tp' : ThreadPool Expr) (es' : List Event)
        (g' : List MEvent) (v' : Nat) (Ω' : Obligations) (W' : Witnesses)
        (FW' : FairWitMap (Idx × FairWitness)),
      ⌜OblStep γ n Ω Ω' ∧ FairRunAt τf sched γ δ (h ++ [(σ', tp', es')]) (n + 1) Ω' W' FW'⌝ ∗
      historyInterp (h ++ [(σ', tp', es')]) (n + 1) σ' tp' ∗
      modelInterp g' v' Ω' W' FW' (n + 1) tp'.length (Cfg.Crashed (tp', σ')) ∗
      Sys (n + 1) σ' tp'))

/-- The one-step property of a system at level `s`: the physical step, with the bundle of the
check at `n` at level `s`. -/
def sysStep (β : Bound Ordinal.{2}) (d : Label Ordinal.{2} B GF U → iProp B GF)
    (s : Ordinal.{0}) (Sys : SysT B GF Expr State) : iProp B GF :=
  iprop(□ ∀ (h : List (HistEntry Expr State Event)) (n : Nat) (σ : State)
      (tp : ThreadPool Expr) (g : List MEvent) (v : Nat) (Ω : Obligations) (W : Witnesses)
      (FW : FairWitMap (Idx × FairWitness)) (τf : Nat → EventCfg Expr State Event)
      (sched : Nat → ThreadId) (γ : Nat → ThreadId → Nat) (δ : Idx → Nat → Nat),
    ⌜FairRunAt τf sched γ δ h n Ω W FW⌝ -∗
    historyInterp h n σ tp ∗ modelInterp g v Ω W FW n tp.length (Cfg.Crashed (tp, σ)) ∗
      Sys n σ tp -∗
    fupd β d ⊤ ⊤ iprop(∃ (l : List (Nat × RegEntry (EventCfg Expr State Event))) (σ' : State)
        (tp' : ThreadPool Expr) (es' : List Event) (g' : List MEvent) (v' : Nat)
        (Ω' : Obligations) (W' : Witnesses) (FW' : FairWitMap (Idx × FairWitness)),
      ⌜OblStep γ n Ω Ω' ∧ FairRunAt τf sched γ δ (h ++ [(σ', tp', es')]) (n + 1) Ω' W' FW'⌝ ∗
      bundle s l n τf ∗ historyInterp (h ++ [(σ', tp', es')]) (n + 1) σ' tp' ∗
      modelInterp g' v' Ω' W' FW' (n + 1) tp'.length (Cfg.Crashed (tp', σ')) ∗
      Sys (n + 1) σ' tp'))

/-- The system gives, by `R`, the records below `s` that are registered: at any position, a
registry entry `.record s' T` at `p` with `s' < s` gives `R s' _ T p`. -/
def readsWith (s : Ordinal.{0})
    (R : ∀ s' : Ordinal.{0}, s' < s → TrProp (EventCfg Expr State Event) → Nat → iProp B GF)
    (Sys : SysT B GF Expr State) : iProp B GF :=
  iprop(□ ∀ (n : Nat) (σ : State) (tp : ThreadPool Expr) (j p : Nat) (s' : Ordinal.{0})
      (hs : s' < s) (T : TrProp (EventCfg Expr State Event)),
    regIdx j p (.record s' T) -∗ Sys n σ tp -∗ Sys n σ tp ∗ R s' hs T p)

/-- The body of a record of `T` at `n` at level `s`, given the records `R` below `s`: against any
system that fits under `β`, with the one-step property at `s` and that gives the records `R`, a
step of the run from `n` satisfies `T`. Reducible, so that the proof mode sees through
`record_unfold`. -/
@[reducible] def recordBody (β : Bound Ordinal.{2}) (d : Label Ordinal.{2} B GF U → iProp B GF)
    (s : Ordinal.{0})
    (R : ∀ s' : Ordinal.{0}, s' < s → TrProp (EventCfg Expr State Event) → Nat → iProp B GF)
    (T : TrProp (EventCfg Expr State Event)) (n : Nat) : iProp B GF :=
  iprop(□ ∀ (Sys : FitSys β) (l : List (Nat × RegEntry (EventCfg Expr State Event)))
      (h : List (HistEntry Expr State Event)) (g : List MEvent) (v : Nat) (Ω Ω' : Obligations)
      (W : Witnesses) (FW : FairWitMap (Idx × FairWitness))
      (τf : Nat → EventCfg Expr State Event) (sched : Nat → ThreadId) (γ : Nat → ThreadId → Nat)
      (δ : Idx → Nat → Nat) (σ : State) (tp : ThreadPool Expr),
    sysStep β d s Sys.1 -∗ readsWith s R Sys.1 -∗
    ⌜OblStep γ n Ω Ω' ∧ FairRunAt τf sched γ δ h (n + 1) Ω' W FW⌝ -∗
    bundle s l n τf -∗
    historyInterp h (n + 1) σ tp ∗
      modelInterp g v Ω' W FW (n + 1) tp.length (Cfg.Crashed (tp, σ)) ∗ Sys.1 (n + 1) σ tp -∗
    fupd β d ⊤ ⊤ iprop(⌜T ⟨n, τf⟩⌝))

/-- A record of `T` at `n` at level `s` under the bound `β` at the decoder `d`
(`record_unfold`). -/
def record (β : Bound Ordinal.{2}) (d : Label Ordinal.{2} B GF U → iProp B GF) :
    Ordinal.{0} → TrProp (EventCfg Expr State Event) → Nat → iProp B GF :=
  WellFounded.fix (C := fun _ => TrProp (EventCfg Expr State Event) → Nat → iProp B GF)
    Ordinal.lt_wf (recordBody β d)

/-- `reads β d s Sys`: the system gives the records below `s` that are registered. Reducible, so
that it is the `readsWith` of `record_unfold`. -/
abbrev reads (β : Bound Ordinal.{2}) (d : Label Ordinal.{2} B GF U → iProp B GF)
    (s : Ordinal.{0}) (Sys : SysT B GF Expr State) : iProp B GF :=
  readsWith s (fun s' _ => record β d s') Sys

/-- `P ⊨ₜ[s] T` under the bound `β` at the decoder `d`: whenever `P` holds, the rest of the
execution satisfies `T`; `P` comes with the history and the model at any view, and gives the
record of `T` at the level `s`. -/
def guarAt (β : Bound Ordinal.{2}) (d : Label Ordinal.{2} B GF U → iProp B GF)
    (s : Ordinal.{0}) (P : iProp B GF) (T : TrProp (EventCfg Expr State Event)) : iProp B GF :=
  iprop(□ ∀ (h : List (HistEntry Expr State Event)) (n : Nat) (σ : State) (tp : ThreadPool Expr)
      (g : List MEvent) (v : Nat) (Ω : Obligations) (W : Witnesses)
      (FW : FairWitMap (Idx × FairWitness)) (tc : Nat) (crashed : ThreadId → Prop),
    historyInterp h n σ tp ∗ modelInterp g v Ω W FW n tc crashed ∗ P -∗ record β d s T n)

variable {β : Bound Ordinal.{2}} {d : Label Ordinal.{2} B GF U → iProp B GF}

/-! ### Unfolding and structure -/

theorem record_eq (s : Ordinal.{0}) :
    record β d s = recordBody β d s (fun s' _ => record β d s') :=
  WellFounded.fix_eq _ _ _

theorem record_unfold (s : Ordinal.{0}) (T : TrProp (EventCfg Expr State Event)) (n : Nat) :
    record β d s T n = recordBody β d s (fun s' _ => record β d s') T n := by
  rw [record_eq]

instance record_persistent (s : Ordinal.{0}) (T : TrProp (EventCfg Expr State Event)) (n : Nat) :
    Persistent (record β d s T n) := by
  rw [record_unfold]; infer_instance

instance readsWith_persistent (s : Ordinal.{0})
    (R : ∀ s' : Ordinal.{0}, s' < s → TrProp (EventCfg Expr State Event) → Nat → iProp B GF)
    (Sys : SysT B GF Expr State) : Persistent (readsWith s R Sys) := by
  unfold readsWith; infer_instance

instance physStep_persistent (Sys : SysT B GF Expr State) : Persistent (physStep β d Sys) := by
  unfold physStep; infer_instance

instance sysStep_persistent (s : Ordinal.{0}) (Sys : SysT B GF Expr State) :
    Persistent (sysStep β d s Sys) := by
  unfold sysStep; infer_instance

instance guarAt_persistent (s : Ordinal.{0}) (P : iProp B GF)
    (T : TrProp (EventCfg Expr State Event)) : Persistent (guarAt β d s P T) := by
  unfold guarAt; infer_instance

/-! ### The rules of the one-step property -/

theorem reads_elim {s s' : Ordinal.{0}} {Sys : SysT B GF Expr State}
    {T : TrProp (EventCfg Expr State Event)} {n j p : Nat} {σ : State} {tp : ThreadPool Expr}
    (hs : s' < s) :
    reads β d s Sys ⊢
      regIdx j p (.record s' T) -∗ Sys n σ tp -∗ Sys n σ tp ∗ record β d s' T p := by
  unfold reads readsWith
  iintro #H Hj HS
  iapply H $$ %n %σ %tp %j %p %s' %hs %T Hj HS

/-- Antitone in the level: a system that gives the records below `t` gives those below any
`s ≤ t`. -/
theorem reads_mono {s t : Ordinal.{0}} {Sys : SysT B GF Expr State} (hst : s ≤ t) :
    reads β d t Sys ⊢ reads β d s Sys := by
  unfold reads readsWith
  iintro #H !> %n %σ %tp %j %p %s' %hs %T Hj HS
  iapply H $$ %n %σ %tp %j %p %s' %(Ordinal.lt_of_lt_of_le hs hst) %T Hj HS

theorem physStep_elim {Sys : SysT B GF Expr State} {h : List (HistEntry Expr State Event)}
    {n : Nat} {σ : State} {tp : ThreadPool Expr} {g : List MEvent} {v : Nat} {Ω : Obligations}
    {W : Witnesses} {FW : FairWitMap (Idx × FairWitness)} {τf : Nat → EventCfg Expr State Event}
    {sched : Nat → ThreadId} {γ : Nat → ThreadId → Nat} {δ : Idx → Nat → Nat}
    (hr : FairRunAt τf sched γ δ h n Ω W FW) :
    physStep β d Sys ∗ historyInterp h n σ tp ∗
      modelInterp g v Ω W FW n tp.length (Cfg.Crashed (tp, σ)) ∗ Sys n σ tp ⊢
    fupd β d ⊤ ⊤ iprop(∃ (σ' : State) (tp' : ThreadPool Expr) (es' : List Event)
        (g' : List MEvent) (v' : Nat) (Ω' : Obligations) (W' : Witnesses)
        (FW' : FairWitMap (Idx × FairWitness)),
      ⌜OblStep γ n Ω Ω' ∧ FairRunAt τf sched γ δ (h ++ [(σ', tp', es')]) (n + 1) Ω' W' FW'⌝ ∗
      historyInterp (h ++ [(σ', tp', es')]) (n + 1) σ' tp' ∗
      modelInterp g' v' Ω' W' FW' (n + 1) tp'.length (Cfg.Crashed (tp', σ')) ∗
      Sys (n + 1) σ' tp') := by
  unfold physStep
  iintro ⟨#H, HS⟩
  iapply H $$ %h %n %σ %tp %g %v %Ω %W %FW %τf %sched %γ %δ %hr HS

theorem sysStep_elim {s : Ordinal.{0}} {Sys : SysT B GF Expr State}
    {h : List (HistEntry Expr State Event)} {n : Nat} {σ : State} {tp : ThreadPool Expr}
    {g : List MEvent} {v : Nat} {Ω : Obligations} {W : Witnesses}
    {FW : FairWitMap (Idx × FairWitness)} {τf : Nat → EventCfg Expr State Event}
    {sched : Nat → ThreadId} {γ : Nat → ThreadId → Nat} {δ : Idx → Nat → Nat}
    (hr : FairRunAt τf sched γ δ h n Ω W FW) :
    sysStep β d s Sys ∗ historyInterp h n σ tp ∗
      modelInterp g v Ω W FW n tp.length (Cfg.Crashed (tp, σ)) ∗ Sys n σ tp ⊢
    fupd β d ⊤ ⊤ iprop(∃ (l : List (Nat × RegEntry (EventCfg Expr State Event))) (σ' : State)
        (tp' : ThreadPool Expr) (es' : List Event) (g' : List MEvent) (v' : Nat)
        (Ω' : Obligations) (W' : Witnesses) (FW' : FairWitMap (Idx × FairWitness)),
      ⌜OblStep γ n Ω Ω' ∧ FairRunAt τf sched γ δ (h ++ [(σ', tp', es')]) (n + 1) Ω' W' FW'⌝ ∗
      bundle s l n τf ∗ historyInterp (h ++ [(σ', tp', es')]) (n + 1) σ' tp' ∗
      modelInterp g' v' Ω' W' FW' (n + 1) tp'.length (Cfg.Crashed (tp', σ')) ∗
      Sys (n + 1) σ' tp') := by
  unfold sysStep
  iintro ⟨#H, HS⟩
  iapply H $$ %h %n %σ %tp %g %v %Ω %W %FW %τf %sched %γ %δ %hr HS

/-- Antitone in the level: the one-step property at `t` gives it at any `s ≤ t`. -/
theorem sysStep_mono {s t : Ordinal.{0}} {Sys : SysT B GF Expr State} (hst : s ≤ t) :
    sysStep β d t Sys ⊢ sysStep β d s Sys := by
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

/-! ### The rules of records -/

theorem record_elim {s : Ordinal.{0}} {T : TrProp (EventCfg Expr State Event)} {n : Nat}
    {Sys : FitSys β} {l : List (Nat × RegEntry (EventCfg Expr State Event))}
    {h : List (HistEntry Expr State Event)} {g : List MEvent} {v : Nat} {Ω Ω' : Obligations}
    {W : Witnesses} {FW : FairWitMap (Idx × FairWitness)} {τf : Nat → EventCfg Expr State Event}
    {sched : Nat → ThreadId} {γ : Nat → ThreadId → Nat} {δ : Idx → Nat → Nat} {σ : State}
    {tp : ThreadPool Expr} (hr : FairRunAt τf sched γ δ h (n + 1) Ω' W FW)
    (hs : OblStep γ n Ω Ω') :
    record β d s T n ∗ sysStep β d s Sys.1 ∗ reads β d s Sys.1 ∗ bundle s l n τf ∗
      historyInterp h (n + 1) σ tp ∗
      modelInterp g v Ω' W FW (n + 1) tp.length (Cfg.Crashed (tp, σ)) ∗ Sys.1 (n + 1) σ tp ⊢
    fupd β d ⊤ ⊤ iprop(⌜T ⟨n, τf⟩⌝) := by
  rw [record_unfold]
  iintro ⟨#H, #ST, #RD, #Hb, HS⟩
  iapply H $$ %Sys %l %h %g %v %Ω %Ω' %W %FW %τf %sched %γ %δ %σ %tp ST RD %⟨hs, hr⟩ Hb HS

/-- A record eliminated against the one-step property and the bundle of a higher level. -/
theorem record_elim_le {s t : Ordinal.{0}} {T : TrProp (EventCfg Expr State Event)} {n : Nat}
    {Sys : FitSys β} {l : List (Nat × RegEntry (EventCfg Expr State Event))}
    {h : List (HistEntry Expr State Event)} {g : List MEvent} {v : Nat} {Ω Ω' : Obligations}
    {W : Witnesses} {FW : FairWitMap (Idx × FairWitness)} {τf : Nat → EventCfg Expr State Event}
    {sched : Nat → ThreadId} {γ : Nat → ThreadId → Nat} {δ : Idx → Nat → Nat} {σ : State}
    {tp : ThreadPool Expr} (hst : s ≤ t) (hr : FairRunAt τf sched γ δ h (n + 1) Ω' W FW)
    (hs : OblStep γ n Ω Ω') :
    record β d s T n ∗ sysStep β d t Sys.1 ∗ reads β d t Sys.1 ∗ bundle t l n τf ∗
      historyInterp h (n + 1) σ tp ∗
      modelInterp g v Ω' W FW (n + 1) tp.length (Cfg.Crashed (tp, σ)) ∗ Sys.1 (n + 1) σ tp ⊢
    fupd β d ⊤ ⊤ iprop(⌜T ⟨n, τf⟩⌝) := by
  iintro ⟨#H, #ST, #RD, #Hb, HS⟩
  ihave #ST' := sysStep_mono hst $$ ST
  ihave #RD' := reads_mono hst $$ RD
  ihave #Hb' := bundle_mono hst $$ Hb
  iapply record_elim hr hs
  iframe H ST' RD' Hb' HS

/-- A record read off a step of the system from `n`. -/
theorem record_elim_step {s t : Ordinal.{0}} {T : TrProp (EventCfg Expr State Event)} {n : Nat}
    {Sys : FitSys β} {h : List (HistEntry Expr State Event)} {σ : State}
    {tp : ThreadPool Expr} {g : List MEvent} {v : Nat} {Ω : Obligations} {W : Witnesses}
    {FW : FairWitMap (Idx × FairWitness)} {τf : Nat → EventCfg Expr State Event}
    {sched : Nat → ThreadId} {γ : Nat → ThreadId → Nat} {δ : Idx → Nat → Nat} (hst : s ≤ t)
    (hr : FairRunAt τf sched γ δ h n Ω W FW) :
    record β d s T n ∗ sysStep β d t Sys.1 ∗ reads β d t Sys.1 ∗ historyInterp h n σ tp ∗
      modelInterp g v Ω W FW n tp.length (Cfg.Crashed (tp, σ)) ∗ Sys.1 n σ tp ⊢
    fupd β d ⊤ ⊤ iprop(⌜T ⟨n, τf⟩⌝) := by
  iintro ⟨#H, #ST, #RD, HS⟩
  imod sysStep_elim hr $$ [ST HS] with
    ⟨%l, %σ', %tp', %es', %g', %v', %Ω', %W', %FW', %⟨hs, hr'⟩, #Hb, HS⟩
  · iframe ST HS
  iapply record_elim_le hst hr' hs
  iframe H ST RD Hb HS

/-- Monotone in the guarantee: a record of `T` is a record of any `T'` with `T ⊆ T'`. -/
theorem record_mono {s : Ordinal.{0}} {T T' : TrProp (EventCfg Expr State Event)} (hT : T ⊆ T')
    (n : Nat) : record β d s T n ⊢ record β d s T' n := by
  rw [record_unfold, record_unfold]
  iintro #H !> %Sys %l %h %g %v %Ω %Ω' %W %FW %τf %sched %γ %δ %σ %tp #ST #RD %hr #Hb HS
  ihave H' := H $$ %Sys %l %h %g %v %Ω %Ω' %W %FW %τf %sched %γ %δ %σ %tp ST RD %hr Hb HS
  iapply fupd_mono (pure_mono (hT _)) $$ H'

/-- Records are monotone in the level: a higher level assumes more of the system. -/
theorem record_mono_level {s t : Ordinal.{0}} {T : TrProp (EventCfg Expr State Event)} {n : Nat}
    (hst : s ≤ t) : record β d s T n ⊢ record β d t T n := by
  rw [record_unfold, record_unfold]
  iintro #H !> %Sys %l %h %g %v %Ω %Ω' %W %FW %τf %sched %γ %δ %σ %tp #ST #RD %hr #Hb HS
  iapply H $$ %Sys %l %h %g %v %Ω %Ω' %W %FW %τf %sched %γ %δ %σ %tp [] [] %hr [] HS
  · iapply sysStep_mono hst $$ ST
  · iapply reads_mono hst $$ RD
  · iapply bundle_mono hst $$ Hb

theorem record_forall {X : Sort _} {s : Ordinal.{0}} (T : X → TrProp (EventCfg Expr State Event))
    (n : Nat) : iprop(∀ x, record β d s (T x) n) ⊢ record β d s (∀ₜ x, T x) n := by
  simp only [record_unfold]
  iintro #H !> %Sys %l %h %g %v %Ω %Ω' %W %FW %τf %sched %γ %δ %σ %tp #ST #RD %hr #Hb HS
  unfold TrProp.forall
  iapply fupd_pure_forall
  iintro %x
  iapply H $$ %x %Sys %l %h %g %v %Ω %Ω' %W %FW %τf %sched %γ %δ %σ %tp ST RD %hr Hb HS

theorem record_and {s : Ordinal.{0}} (T₁ T₂ : TrProp (EventCfg Expr State Event)) (n : Nat) :
    iprop(record β d s T₁ n ∧ record β d s T₂ n) ⊢ record β d s (T₁ ∧ₜ T₂) n := by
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

/-! ### The rules of guarantees -/

theorem guarAt_intro (s : Ordinal.{0}) (P : iProp B GF) (T : TrProp (EventCfg Expr State Event)) :
    iprop(□ ∀ (h : List (HistEntry Expr State Event)) (n : Nat) (σ : State) (tp : ThreadPool Expr)
      (g : List MEvent) (v : Nat) (Ω : Obligations) (W : Witnesses)
      (FW : FairWitMap (Idx × FairWitness)) (tc : Nat) (crashed : ThreadId → Prop),
    historyInterp h n σ tp ∗ modelInterp g v Ω W FW n tc crashed ∗ P -∗ record β d s T n) ⊢
      guarAt β d s P T :=
  .rfl

theorem guarAt_elim (s : Ordinal.{0}) (P : iProp B GF) (T : TrProp (EventCfg Expr State Event))
    (h : List (HistEntry Expr State Event)) (n : Nat) (σ : State) (tp : ThreadPool Expr)
    (g : List MEvent) (v : Nat) (Ω : Obligations) (W : Witnesses)
    (FW : FairWitMap (Idx × FairWitness)) (tc : Nat) (crashed : ThreadId → Prop) :
    guarAt β d s P T ⊢ historyInterp h n σ tp ∗ modelInterp g v Ω W FW n tc crashed ∗ P -∗
      record β d s T n :=
  intuitionistically_elim.trans <| (forall_elim h).trans <| (forall_elim n).trans <|
    (forall_elim σ).trans <| (forall_elim tp).trans <| (forall_elim g).trans <|
    (forall_elim v).trans <| (forall_elim Ω).trans <| (forall_elim W).trans <|
    (forall_elim FW).trans <| (forall_elim tc).trans <| forall_elim crashed

/-- The guarantee applied with the resources kept: its conclusion is persistent. -/
theorem guarAt_elim_keep (s : Ordinal.{0}) (P : iProp B GF)
    (T : TrProp (EventCfg Expr State Event)) (h : List (HistEntry Expr State Event)) (n : Nat)
    (σ : State) (tp : ThreadPool Expr) (g : List MEvent) (v : Nat) (Ω : Obligations)
    (W : Witnesses) (FW : FairWitMap (Idx × FairWitness)) (tc : Nat)
    (crashed : ThreadId → Prop) :
    guarAt β d s P T ⊢ historyInterp h n σ tp ∗ modelInterp g v Ω W FW n tc crashed ∗ P -∗
      record β d s T n ∗ historyInterp h n σ tp ∗ modelInterp g v Ω W FW n tc crashed ∗ P := by
  iintro #HT ⟨HI, HM, HP⟩
  ihave #R := guarAt_elim s P T h n σ tp g v Ω W FW tc crashed $$ HT [HI HM HP]
  · iframe HI HM HP
  iframe R HI HM HP

end Records

end Lantana

/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.Trace.TemporalFormula

/-! # The run: certification of the temporal formulas, and the loops that read them off a run

The check `reg_check`, which marks the registry and certifies every registered formula, and the
loops `always_run` and `until_run`, which read a registered `alwaysI` or `untilI` off a run for
any system with the one-step property. See `docs/adequacy.md`, §3.
-/

@[expose] public noncomputable section

namespace Lantana

open Iris Iris.BI
open Iris.ProgramLogic (Language)
open Lantana.Model
open Iris.Std LawfulPartialMap
open scoped Lantana.TrSpec Lantana.TrProp

variable {Expr State Event Val : Type} {GF : BundledGFunctors} [Language Expr State Event Val]
variable [Crash Expr State Event Val] {Idx : Type} [ModelGS Idx GF] [TemporalGS Expr State Event GF]
  [StateInterp Expr State Event GF] [Fairness.Assumptions Idx Expr State]

/-- An obligation discharged at an event is discharged after any event at which it is
assigned. -/
theorem eventObl_assigned_discharged_le {v i' n n' : Nat} {Ω Ω' : Obligations} {k : OblId}
    {fu : Fuel} {o : ThreadId} :
    eventObl (GF := GF) v (n, Ω) k (.assigned fu o) ∗ eventObl i' (n', Ω') k .discharged ⊢
      ⌜n ≤ n'⌝ := by
  by_cases hle : i' ≤ v
  · iintro ⟨EA, EF⟩
    icases eventObl_compare (n', Ω') (n, Ω) k .discharged (.assigned fu o) hle $$ [EF EA]
      with %⟨-, -, hle'⟩
    · iframe EF EA
    exact absurd hle' (by simp [Model.Obligation.le])
  · iintro ⟨EA, EF⟩
    icases eventObl_compare (i := v) (j := i') (n, Ω) (n', Ω') k (.assigned fu o) .discharged
      (by omega) $$ [EA EF]
      with %⟨hn, -, -⟩
    · iframe EA EF
    ipureintro
    exact hn

/-! ## Certification -/

section Certification

/-- With `P ⊨ₜ G₁`, the variant of an assigned obligation `k` gives a record of `G₁` or of `G₂`
at `n`. -/
theorem until_cert_assigned (k : OblId) (P R : IProp GF) (G₁ G₂ : TrSpec Expr State Event GF)
    (h : List (HistEntry Expr State Event)) (n : Nat) (σ : State) (tp : ThreadPool Expr)
    (g : List MEvent) (v : Nat) (Ω : Obligations) (W : Witnesses)
    (FW : FairWitMap (Idx × FairWitness))
    (fu : Fuel) (o : ThreadId) (hk : get? Ω k = some (.assigned fu o)) :
    ▷ (P ⊨ₜ G₁) ⊢ ▷ Obl.variant k P R ∗ historyInterp h n σ tp ∗
      modelInterp g v Ω W FW n tp.length (Cfg.Crashed (tp, σ)) -∗
      ▷ (record G₁ n ∨ record G₂ n) := by
  iintro #HG ⟨Var, HI, MI⟩
  inext
  icases (Obl.variant_unfold k P R).1 $$ Var with (⟨-, HP⟩ | ⟨D, -⟩)
  · ileft
    iapply guar_elim P G₁ h n σ tp g v Ω W FW tp.length (Cfg.Crashed (tp, σ)) $$ HG
    iframe HI MI HP
  · icases Obl.discharged_modelInterp_lookup k g v Ω W FW n tp.length (Cfg.Crashed (tp, σ))
        $$ [D MI] with %hd
    · iframe D MI
    rw [hk] at hd
    cases hd

/-- The variant of a discharged obligation `k` gives a record of `G₂` at a position `n' ≤ n` where
`k` is discharged. -/
theorem until_cert_discharged (k : OblId) (P : IProp GF) (G₂ : TrSpec Expr State Event GF)
    (h : List (HistEntry Expr State Event)) (n : Nat) (σ : State) (tp : ThreadPool Expr)
    (g : List MEvent) (v : Nat) (Ω : Obligations) (W : Witnesses)
    (FW : FairWitMap (Idx × FairWitness))
    (hk : get? Ω k = some .discharged) :
    ▷ Obl.variant k P (untilDischarged k G₂) ∗ historyInterp h n σ tp ∗
      modelInterp g v Ω W FW n tp.length (Cfg.Crashed (tp, σ)) ⊢
      ▷ (∃ (n' i' : Nat) (Ω' : Obligations), ⌜n' ≤ n⌝ ∗ eventObl i' (n', Ω') k .discharged ∗
        record G₂ n') := by
  iintro ⟨Var, -, MI⟩
  inext
  icases (Obl.variant_unfold k P _).1 $$ Var with (⟨A, -⟩ | ⟨-, R⟩)
  · icases Obl.assigned_modelInterp_lookup k _ g v Ω W FW n tp.length (Cfg.Crashed (tp, σ))
        $$ [A MI] with %ha
    · iframe A MI
    obtain ⟨a, t, ha⟩ := ha
    rw [hk] at ha
    cases ha
  · iunfold untilDischarged at R
    icases R with ⟨%n', %i', %Ω', #EF, #TF⟩
    icases modelInterp_eventObl_lookup g v Ω W FW n tp.length (Cfg.Crashed (tp, σ)) i' (n', Ω') k
      .discharged $$ [MI EF] with %⟨-, -, -, hn, -⟩
    · iframe MI EF
    iexists n', i', Ω'
    iframe EF TF
    ipureintro
    exact hn

/-- The certificate of one registered entry, from its interpretation. -/
theorem cert_of_entry (n : Nat) (e : RegEntry) (h : List (HistEntry Expr State Event)) (σ : State)
    (tp : ThreadPool Expr) (g : List MEvent) (v : Nat) (Ω : Obligations) (W : Witnesses)
    (FW : FairWitMap (Idx × FairWitness)) :
    regEntryInterp (Expr := Expr) (State := State) e ⊢ historyInterp h n σ tp -∗
      modelInterp g v Ω W FW n tp.length (Cfg.Crashed (tp, σ)) ={⊤}=∗
      historyInterp h n σ tp ∗ modelInterp g v Ω W FW n tp.length (Cfg.Crashed (tp, σ)) ∗
        cert (Expr := Expr) (State := State) (Event := Event) (GF := GF) n e := by
  rw [cert_eq]
  rcases e with _ | ⟨N, γ⟩ | ⟨N, k, γP, γQ⟩
  · simp only [regEntryInterp, certPre]
    iintro - HI MI
    imodintro
    iframe HI MI
  · simp only [regEntryInterp, certPre]
    iintro #⟨%P, %G, #SP, #Hinv, #HG⟩ HI MI
    imod inv_acc (E := ⊤) CoPset.subseteq_top $$ Hinv with ⟨HP, Hclose⟩
    ihave #C : ▷ record G n $$ [HP HI MI]
    · iapply guar_elim_later_guar P G h n σ tp g v Ω W FW tp.length (Cfg.Crashed (tp, σ)) $$ HG
      iframe HP HI MI
    imod Hclose $$ HP with -
    imodintro
    iframe HI MI
    iexists G.internal
    iframe SP
    iunfold record at C
    iexact C
  · simp only [regEntryInterp, certPre]
    iintro #⟨%P, %G₁, %G₂, #SP, #SQ, #OI, #HG⟩ HI MI
    imod Obl.inv_acc ⊤ N k P _ CoPset.subseteq_top $$ OI with ⟨Var, Hclose⟩
    ihave #C : (▷ (record G₁ n ∨ record G₂ n) ∨
        ▷ (∃ (n' i' : Nat) (Ω' : Obligations), ⌜n' ≤ n⌝ ∗ eventObl i' (n', Ω') k .discharged ∗
          record G₂ n')) $$ [Var HI MI]
    · rcases hk : get? Ω k with _ | ⟨fu, o⟩ | _
      · ileft
        inext
        icases (Obl.variant_unfold k P _).1 $$ Var with (⟨A, -⟩ | ⟨D, -⟩)
        · icases Obl.assigned_modelInterp_lookup k _ g v Ω W FW n tp.length (Cfg.Crashed (tp, σ))
              $$ [A MI] with %ha
          · iframe A MI
          obtain ⟨a, t, ha⟩ := ha
          rw [hk] at ha
          cases ha
        · icases Obl.discharged_modelInterp_lookup k g v Ω W FW n tp.length (Cfg.Crashed (tp, σ))
              $$ [D MI] with %hd
          · iframe D MI
          rw [hk] at hd
          cases hd
      · ileft
        iapply until_cert_assigned k P _ G₁ G₂ h n σ tp g v Ω W FW fu o hk $$ HG
        iframe Var HI MI
      · iright
        iapply until_cert_discharged k P G₂ h n σ tp g v Ω W FW hk
        iframe Var HI MI
    imod Hclose $$ Var with -
    imodintro
    iframe HI MI
    iexists G₁.internal, G₂.internal
    iframe SP SQ
    iunfold record at C
    iexact C

/-- The certificates of all the registered entries. -/
theorem certify_entries (n : Nat) (l : List (Nat × RegEntry))
    (h : List (HistEntry Expr State Event))
    (σ : State) (tp : ThreadPool Expr) (g : List MEvent) (v : Nat) (Ω : Obligations)
    (W : Witnesses) (FW : FairWitMap (Idx × FairWitness)) :
    regEntries (regEntryInterp (Expr := Expr) (State := State)) l ⊢ historyInterp h n σ tp -∗
      modelInterp g v Ω W FW n tp.length (Cfg.Crashed (tp, σ)) ={⊤}=∗
      historyInterp h n σ tp ∗ modelInterp g v Ω W FW n tp.length (Cfg.Crashed (tp, σ)) ∗
        [∗list] pe ∈ l,
          cert (Expr := Expr) (State := State) (Event := Event) (GF := GF) n pe.2 := by
  induction l with
  | nil =>
    iintro - HI MI
    imodintro
    iframe HI MI
    iapply BigSepL.bigSepL_nil.mpr
    iempintro
  | cons pe l ih =>
    have hcons : regEntries (regEntryInterp (Expr := Expr) (State := State)) (pe :: l) ⊢
        iprop(((∃ st : HistEntry Expr State Event, histEvent (GF := GF) pe.1 st) ∗
            regEntryInterp (Expr := Expr) (State := State) pe.2) ∗
          regEntries (regEntryInterp (Expr := Expr) (State := State)) l) := by
      unfold regEntries
      exact BigSepL.bigSepL_cons.mp
    iintro #Hl HI MI
    icases hcons $$ Hl with ⟨⟨-, #Hd⟩, #Hl'⟩
    imod cert_of_entry n pe.2 h σ tp g v Ω W FW $$ Hd HI MI with ⟨HI, MI, #C⟩
    imod ih $$ Hl' HI MI with ⟨HI, MI, #Cs⟩
    imodintro
    iframe HI MI
    iapply BigSepL.bigSepL_cons.mpr
    isplitl []
    · iexact C
    · iexact Cs

/-- The check at `n` appends the marker. -/
theorem reg_mark (n : Nat) (l : List (Nat × RegEntry)) (h : List (HistEntry Expr State Event))
    (σ : State) (tp : ThreadPool Expr) :
    regAuth (GF := GF) l ⊢ regEntries (regEntryInterp (Expr := Expr) (State := State)) l -∗
      historyInterp h n σ tp ==∗
      historyInterp h n σ tp ∗ regAuth (l ++ [(n, .mark)]) ∗
        regEntries regEntryInterp (l ++ [(n, .mark)]) ∗ regLb (l ++ [(n, .mark)]) := by
  iintro Ha #Hl HI
  ihave %hb := regEntries_bound regEntryInterp l h n σ tp $$ Hl HI
  imod regAuth_append l n .mark hb $$ Ha with ⟨Ha, -⟩
  ihave ⟨%es, #Hnow⟩ := historyInterp_histEvent_now h n σ tp $$ HI
  ihave #Hlb := regAuth_lb _ $$ Ha
  imodintro
  iframe HI Ha
  isplitl []
  · unfold regEntries
    iapply BigSepL.bigSepL_snoc.mpr
    isplitl []
    · iexact Hl
    · isplitl []
      · iexists (σ, tp, es)
        iexact Hnow
      · simp only [regEntryInterp]
        itrivial
  · iexact Hlb

theorem bundle_intro (n : Nat) (l : List (Nat × RegEntry)) (hlast : l.getLast? = some (n, .mark)) :
    regLb (GF := GF) l ⊢
      ([∗list] pe ∈ l, cert (Expr := Expr) (State := State) (Event := Event) (GF := GF) n pe.2)
      -∗ bundle (Expr := Expr) (State := State) l n := by
  rw [bundle_eq]
  simp only [cert_eq]
  unfold bundlePre
  iintro #Hlb #Cs
  iframe Hlb
  isplitl []
  · ipureintro
    exact hlast
  · iexact Cs

/-- The check at `n`: the bundle for `n`, and the registry state back. -/
theorem reg_check (n : Nat) (h : List (HistEntry Expr State Event)) (σ : State)
    (tp : ThreadPool Expr)
    (g : List MEvent) (v : Nat) (Ω : Obligations) (W : Witnesses)
    (FW : FairWitMap (Idx × FairWitness)) :
    regState (Expr := Expr) (State := State) (Event := Event) (GF := GF) ⊢ historyInterp h n σ tp -∗
      modelInterp g v Ω W FW n tp.length (Cfg.Crashed (tp, σ)) ={⊤}=∗
      regState (Expr := Expr) (State := State) ∗ historyInterp h n σ tp ∗
        modelInterp g v Ω W FW n tp.length (Cfg.Crashed (tp, σ)) ∗
        ∃ l, bundle (Expr := Expr) (State := State) l n := by
  unfold regState regStateWith
  iintro ⟨%l, Ha, #Hl⟩ HI MI
  imod reg_mark n l h σ tp $$ Ha Hl HI with ⟨HI, Ha, #Hl', #Hlb⟩
  imod certify_entries n _ h σ tp g v Ω W FW $$ Hl' HI MI with ⟨HI, MI, #Cs⟩
  ihave #B := bundle_intro n (l ++ [(n, .mark)]) (by simp) $$ Hlb Cs
  imodintro
  iframe HI MI
  isplitl [Ha]
  · iexists l ++ [(n, .mark)]
    iframe Ha
    iexact Hl'
  · iexists l ++ [(n, .mark)]
    iexact B

end Certification

/-! ## Reading the registered structures off a run -/

section Loops

/-- The certificate of a registered always at a position `n` after its registration
position `r`: from the bundle, or, at `r` itself, the allocation record. -/
theorem bundle_always_cert (l : List (Nat × RegEntry)) (n j r : Nat) (N : Namespace) (γ : GName)
    (G : TrSpec Expr State Event GF) (hrn : r ≤ n) :
    bundle (Expr := Expr) (State := State) l n ⊢ regIdx j r (.always N γ) -∗
      savedTrI γ G.internal -∗ (⌜r = n⌝ -∗ ▷ record G n) -∗ ▷ record G n := by
  rw [bundle_eq]
  unfold bundlePre
  iintro ⟨#Hlb, %hlast, #Cs⟩ #Hj #Hγ AC
  icases regIdx_lb_pos j r _ hlast $$ Hlb Hj with %hpos
  rcases hpos with hin | hle
  · have hc : ([∗list] pe ∈ l, certPre (recordTrI (Expr := Expr) (State := State)) n pe.2) ⊢
        iprop(∃ f : Trace (EventCfg Expr State Event) → IProp GF, savedTrI γ f ∗ ▷ recordTrI f n) :=
      BigSepL.bigSepL_lookup (Φ := fun _ pe =>
        certPre (recordTrI (Expr := Expr) (State := State)) n pe.2) hin
    icases hc $$ Cs with ⟨%f, #Hf, #Cj⟩
    ihave #Heq := savedTrI_agree_fun γ f G.internal $$ Hf Hγ
    inext
    unfold record
    iapply recordTrI_internalEq f G.internal n $$ Heq Cj
  · iapply AC
    ipureintro
    omega

/-- The certificate of a registered until at a position `n` after its registration position `r`:
from the bundle, or, at `r` itself, the allocation record. -/
theorem bundle_until_cert (l : List (Nat × RegEntry)) (n j r : Nat) (N : Namespace) (k : OblId)
    (γP γQ : GName) (G₁ G₂ : TrSpec Expr State Event GF) (hrn : r ≤ n) :
    bundle (Expr := Expr) (State := State) l n ⊢ regIdx j r (.until N k γP γQ) -∗
      savedTrI γP G₁.internal -∗ savedTrI γQ G₂.internal -∗
      (⌜r = n⌝ -∗ ▷ (record G₁ n ∨ record G₂ n)) -∗
      ▷ (record G₁ n ∨ record G₂ n) ∨
        ▷ (∃ (n' i' : Nat) (Ω' : Obligations), ⌜n' ≤ n⌝ ∗ eventObl i' (n', Ω') k .discharged ∗
          record G₂ n') := by
  rw [bundle_eq]
  unfold bundlePre
  iintro ⟨#Hlb, %hlast, #Cs⟩ #Hj #HγP #HγQ AC
  icases regIdx_lb_pos j r _ hlast $$ Hlb Hj with %hpos
  rcases hpos with hin | hle
  · have hc : ([∗list] pe ∈ l, certPre (recordTrI (Expr := Expr) (State := State)) n pe.2) ⊢
        iprop(∃ fP fQ : Trace (EventCfg Expr State Event) → IProp GF, savedTrI γP fP ∗
          savedTrI γQ fQ ∗
          (▷ (recordTrI fP n ∨ recordTrI fQ n) ∨
            ▷ (∃ (n' i' : Nat) (Ω' : Obligations),
              ⌜n' ≤ n⌝ ∗ eventObl i' (n', Ω') k .discharged ∗ recordTrI fQ n'))) :=
      BigSepL.bigSepL_lookup (Φ := fun _ pe =>
        certPre (recordTrI (Expr := Expr) (State := State)) n pe.2) hin
    icases hc $$ Cs with ⟨%fP, %fQ, #HfP, #HfQ, (#Cj | #Cj)⟩
    · ileft
      ihave #HeqP := savedTrI_agree_fun γP fP G₁.internal $$ HfP HγP
      ihave #HeqQ := savedTrI_agree_fun γQ fQ G₂.internal $$ HfQ HγQ
      inext
      unfold record
      icases Cj with (#Cj | #Cj)
      · ileft
        iapply recordTrI_internalEq fP G₁.internal n $$ HeqP Cj
      · iright
        iapply recordTrI_internalEq fQ G₂.internal n $$ HeqQ Cj
    · iright
      ihave #HeqQ := savedTrI_agree_fun γQ fQ G₂.internal $$ HfQ HγQ
      inext
      icases Cj with ⟨%n', %i', %Ω', %hn', #EF, #Cj⟩
      iexists n', i', Ω'
      iframe EF
      isplitl []
      · ipureintro
        exact hn'
      unfold record
      iapply recordTrI_internalEq fQ G₂.internal n' $$ HeqQ Cj
  · ileft
    iapply AC
    ipureintro
    omega

/-- One iteration of a loop, in the deferred shape: the certificate `C` from the bundle loses
its later, and the step gives the system at `n + 1` and `c` later credits. -/
theorem sysStep_iter (Sys : SysT Expr State GF) (c : Nat) (h : List (HistEntry Expr State Event))
    (n : Nat) (σ : State) (tp : ThreadPool Expr) (g : List MEvent) (v : Nat) (Ω : Obligations)
    (W : Witnesses) (FW : FairWitMap (Idx × FairWitness)) (τf : Nat → EventCfg Expr State Event)
    (sched : Nat → ThreadId) (γ : Nat → ThreadId → Nat) (δ : Idx → Nat → Nat) (C Φ : IProp GF)
    (hf : schedule sched ⟨0, τf⟩ ∧ schedCounters sched γ ⟨0, τf⟩ ∧
      Fairness.Assumptions.counters δ (Trace.map EventCfg.cfg ⟨0, τf⟩) ∧
      OWitInvLb (fairMeasure (γ n)) Ω W ∧ FairInvLb (fun f => δ f n) FW ∧
      HistTrace h τf) :
    sysStep Sys ⊢
      historyInterp h n σ tp ∗ modelInterp g v Ω W FW n tp.length (Cfg.Crashed (tp, σ)) ∗
        Sys n σ tp -∗
      (∀ l, bundle (Expr := Expr) (State := State) l n -∗ ▷ C) -∗
      ▷ (∀ (l : List (Nat × RegEntry)) (σ' : State) (tp' : ThreadPool Expr) (es' : List Event)
          (g' : List MEvent) (v' : Nat) (Ω' : Obligations) (W' : Witnesses)
          (FW' : FairWitMap (Idx × FairWitness)),
        ⌜OWitInvLb (fairMeasure (γ (n + 1))) Ω' W' ∧ FairInvLb (fun f => δ f (n + 1)) FW' ∧
          HistTrace (h ++ [(σ', tp', es')]) τf ∧
          ObligationsDrop (fairMeasure (γ n)) (fairMeasure (γ (n + 1))) Ω Ω'⌝ -∗
        bundle (Expr := Expr) (State := State) l n -∗ C -∗ £ₙ c -∗
        historyInterp (h ++ [(σ', tp', es')]) (n + 1) σ' tp' ∗
          modelInterp g' v' Ω' W' FW' (n + 1) tp'.length (Cfg.Crashed (tp', σ')) ∗
          Sys (n + 1) σ' tp' -∗
        |={⊤}=> Φ) -∗
      TrIProp.defer Φ := by
  rw [sysStep_eq]
  unfold sysStepPre TrIProp.defer
  iintro #ST HS HC K
  imod ST $$ %c %h %n %σ %tp %g %v %Ω %W %FW %τf %sched %γ %δ %hf HS with ⟨%l, B, Step⟩
  have hb : bundlePre (recordTrI (Expr := Expr) (State := State) (Event := Event) (GF := GF)) l n ⊢
      bundle (Expr := Expr) (State := State) l n := by
    rw [bundle_eq]
  ihave #B' := hb $$ B
  ihave HC := HC $$ %l B'
  imodintro
  inext
  imod Step
  imodintro
  imod Step
  imodintro
  iapply alc_wand $$ [K HC] Step
  iintro Hs
  imod Hs with ⟨%σ', %tp', %es', %g', %v', %Ω', %W', %FW', %hf', LC, HI, MI, Sy⟩
  iapply K $$ %l %σ' %tp' %es' %g' %v' %Ω' %W' %FW' %hf' B' HC LC
  iframe HI MI Sy

/-! ### The always loop -/

/-- A registered always, read off a run after its registration. -/
theorem always_run (Sys : SysT Expr State GF) (N : Namespace) (γa : GName)
    (G : TrSpec Expr State Event GF) (j r : Nat) :
    sysStep Sys ⊢ regIdx j r (.always N γa) -∗ savedTrI γa G.internal -∗
      ∀ (h : List (HistEntry Expr State Event)) (n : Nat) (σ : State) (tp : ThreadPool Expr)
        (g : List MEvent) (v : Nat) (Ω : Obligations) (W : Witnesses)
        (FW : FairWitMap (Idx × FairWitness))
        (τf : Nat → EventCfg Expr State Event) (sched : Nat → ThreadId) (γ : Nat → ThreadId → Nat)
        (δ : Idx → Nat → Nat),
        ⌜r < n ∧ schedule sched ⟨0, τf⟩ ∧ schedCounters sched γ ⟨0, τf⟩ ∧
          Fairness.Assumptions.counters δ (Trace.map EventCfg.cfg ⟨0, τf⟩) ∧
          OWitInvLb (fairMeasure (γ n)) Ω W ∧ FairInvLb (fun f => δ f n) FW ∧
          HistTrace h τf⌝ -∗
        historyInterp h n σ tp ∗ modelInterp g v Ω W FW n tp.length (Cfg.Crashed (tp, σ)) ∗
          Sys n σ tp -∗
        TrIProp.always G.internal ⟨n, τf⟩ := by
  iintro #ST #Hj #Hγ
  iloeb as IH
  iintro %h %n %σ %tp %g %v %Ω %W %FW %τf %sched %γ %δ %⟨hrn, hsch, hfs, hδ, hlb, hFlb, hht⟩ HS
  have hU : TrIProp.defer iprop(G.internal ⟨n, τf⟩ ∧ TrIProp.always G.internal ⟨n + 1, τf⟩) ⊢
      TrIProp.always G.internal ⟨n, τf⟩ :=
    (TrIProp.always_unfold G.internal ⟨n, τf⟩).mpr
  iapply hU
  iapply sysStep_iter Sys 0 h n σ tp g v Ω W FW τf sched γ δ (record G n)
    iprop(G.internal ⟨n, τf⟩ ∧ TrIProp.always G.internal ⟨n + 1, τf⟩)
    ⟨hsch, hfs, hδ, hlb, hFlb, hht⟩ $$ ST HS [] []
  · iintro %l #B
    iapply bundle_always_cert l n j r N γa G (Nat.le_of_lt hrn) $$ B Hj Hγ
    iintro %hr
    exfalso
    omega
  · inext
    iintro %l %σ' %tp' %es' %g' %v' %Ω' %W' %FW' %⟨hlb', hFlb', hht', -⟩ #B #C - HS'
    imodintro
    isplit
    · iapply record_elim G $$ C ST %⟨hsch, hfs, hδ, hlb', hFlb', hht'⟩ B HS'
    · iapply IH $$ %(h ++ [(σ', tp', es')]) %(n + 1) %σ' %tp' %g' %v' %Ω' %W' %FW' %τf %sched %γ
        %δ %⟨by omega, hsch, hfs, hδ, hlb', hFlb', hht'⟩ HS'

/-! ### The until loop -/

/-- With the record of the right reading at hand, one iteration proves the until at once. -/
theorem until_run_discharged (Sys : SysT Expr State GF) (fP : TrIProp Expr State Event GF)
    (G₂ : TrSpec Expr State Event GF) (a : Fuel) (h : List (HistEntry Expr State Event)) (n : Nat)
    (σ : State) (tp : ThreadPool Expr) (g : List MEvent) (v : Nat) (Ω : Obligations)
    (W : Witnesses) (FW : FairWitMap (Idx × FairWitness))
    (τf : Nat → EventCfg Expr State Event) (sched : Nat → ThreadId) (γ : Nat → ThreadId → Nat)
    (δ : Idx → Nat → Nat)
    (hf : schedule sched ⟨0, τf⟩ ∧ schedCounters sched γ ⟨0, τf⟩ ∧
      Fairness.Assumptions.counters δ (Trace.map EventCfg.cfg ⟨0, τf⟩) ∧
      OWitInvLb (fairMeasure (γ n)) Ω W ∧ FairInvLb (fun f => δ f n) FW ∧
      HistTrace h τf) :
    sysStep Sys ⊢ record G₂ n -∗
      historyInterp h n σ tp ∗ modelInterp g v Ω W FW n tp.length (Cfg.Crashed (tp, σ)) ∗
        Sys n σ tp -∗
      TrIProp.strongUntil fP G₂.internal a ⟨n, τf⟩ := by
  iintro #ST #TQ HS
  have hU : TrIProp.defer iprop(G₂.internal ⟨n, τf⟩ ∨ (fP ⟨n, τf⟩ ∧ ∃ a' : Fuel, ⌜a' < a⌝ ∧
      TrIProp.strongUntil fP G₂.internal a' ⟨n + 1, τf⟩)) ⊢
      TrIProp.strongUntil fP G₂.internal a ⟨n, τf⟩ :=
    (TrIProp.until_unfold fP G₂.internal a ⟨n, τf⟩).mpr
  iapply hU
  iapply sysStep_iter Sys 0 h n σ tp g v Ω W FW τf sched γ δ iprop(True)
    iprop(G₂.internal ⟨n, τf⟩ ∨ (fP ⟨n, τf⟩ ∧ ∃ a' : Fuel, ⌜a' < a⌝ ∧
      TrIProp.strongUntil fP G₂.internal a' ⟨n + 1, τf⟩))
    hf $$ ST HS [] []
  · iintro %l -
    inext
    itrivial
  · inext
    iintro %l %σ' %tp' %es' %g' %v' %Ω' %W' %FW' %⟨hlb', hFlb', hht', -⟩ #B - - HS'
    imodintro
    ileft
    iapply record_elim G₂ $$ TQ ST %⟨hf.1, hf.2.1, hf.2.2.1, hlb', hFlb', hht'⟩ B HS'

/-- A registered until whose obligation is assigned at `n`, read off a run after its
registration, with the rank of the obligation's measure at `n`. -/
theorem until_run (Sys : SysT Expr State GF) (N : Namespace) (k : OblId) (γP γQ : GName)
    (j r : Nat) (P : IProp GF) (G₁ G₂ : TrSpec Expr State Event GF) :
    sysStep Sys ⊢ regIdx j r (.until N k γP γQ) -∗ savedTrI γP G₁.internal -∗
      savedTrI γQ G₂.internal -∗ Obl.inv N k P (untilDischarged k G₂) -∗
      ∀ (h : List (HistEntry Expr State Event)) (n : Nat) (σ : State) (tp : ThreadPool Expr)
        (g : List MEvent) (v : Nat) (Ω : Obligations) (W : Witnesses)
        (FW : FairWitMap (Idx × FairWitness))
        (τf : Nat → EventCfg Expr State Event) (sched : Nat → ThreadId) (γ : Nat → ThreadId → Nat)
        (δ : Idx → Nat → Nat) (fu : Fuel) (o : ThreadId),
        ⌜r < n ∧ schedule sched ⟨0, τf⟩ ∧ schedCounters sched γ ⟨0, τf⟩ ∧
          Fairness.Assumptions.counters δ (Trace.map EventCfg.cfg ⟨0, τf⟩) ∧
          OWitInvLb (fairMeasure (γ n)) Ω W ∧ FairInvLb (fun f => δ f n) FW ∧
          HistTrace h τf ∧
          get? Ω k = some (.assigned fu o)⌝ -∗
        historyInterp h n σ tp ∗ modelInterp g v Ω W FW n tp.length (Cfg.Crashed (tp, σ)) ∗
          Sys n σ tp -∗
        TrIProp.strongUntil G₁.internal G₂.internal
          (Ordinals.Ordinal.succ (fairMeasure (γ n) o fu)) ⟨n, τf⟩ := by
  iintro #ST #Hj #HγP #HγQ #OI
  iloeb as IH
  iintro %h %n %σ %tp %g %v %Ω %W %FW %τf %sched %γ %δ %fu %o
    %⟨hrn, hsch, hfs, hδ, hlb, hFlb, hht, hk⟩
    ⟨HI, MI, Sy⟩
  ihave #EA := modelInterp_eventObl hk $$ MI
  have hU : TrIProp.defer iprop(G₂.internal ⟨n, τf⟩ ∨ (G₁.internal ⟨n, τf⟩ ∧ ∃ a' : Fuel,
      ⌜a' < Ordinals.Ordinal.succ (fairMeasure (γ n) o fu)⌝ ∧
      TrIProp.strongUntil G₁.internal G₂.internal a' ⟨n + 1, τf⟩)) ⊢
      TrIProp.strongUntil G₁.internal G₂.internal
        (Ordinals.Ordinal.succ (fairMeasure (γ n) o fu)) ⟨n, τf⟩ :=
    (TrIProp.until_unfold G₁.internal G₂.internal _ ⟨n, τf⟩).mpr
  iapply hU
  iapply sysStep_iter Sys 1 h n σ tp g v Ω W FW τf sched γ δ
    iprop((record G₁ n ∨ record G₂ n) ∨
      (∃ (n' i' : Nat) (Ω' : Obligations), ⌜n' ≤ n⌝ ∗ eventObl i' (n', Ω') k .discharged ∗
        record G₂ n'))
    iprop(G₂.internal ⟨n, τf⟩ ∨ (G₁.internal ⟨n, τf⟩ ∧ ∃ a' : Fuel,
      ⌜a' < Ordinals.Ordinal.succ (fairMeasure (γ n) o fu)⌝ ∧
      TrIProp.strongUntil G₁.internal G₂.internal a' ⟨n + 1, τf⟩))
    ⟨hsch, hfs, hδ, hlb, hFlb, hht⟩ $$ ST [HI MI Sy] [] []
  · iframe HI MI Sy
  · iintro %l #B
    icases bundle_until_cert l n j r N k γP γQ G₁ G₂ (Nat.le_of_lt hrn) $$ B Hj HγP HγQ []
      with (#C | #C)
    · iintro %hr
      exfalso
      omega
    · inext
      ileft
      iexact C
    · inext
      iright
      iexact C
  inext
  iintro %l %σ' %tp' %es' %g' %v' %Ω' %W' %FW' %⟨hlb', hFlb', hht', hdrop⟩ #B #C LC
    ⟨HI', MI', Sy'⟩
  icases C with ((#TrecP | #TrecQ) | ⟨%n', %i', %Ω'', %hn', #EF, #TQ'⟩)
  · imod Obl.inv_acc ⊤ N k P _ CoPset.subseteq_top $$ OI with ⟨Var, Hclose⟩
    imod lc_fupd_elim_later $$ LC Var with Var
    icases (Obl.variant_unfold k P _).1 $$ Var with (⟨Oa', HP'⟩ | ⟨#Of, #R⟩)
    · icases Obl.assigned_modelInterp_lookup k _ g' v' Ω' W' FW' (n + 1) tp'.length
        (Cfg.Crashed (tp', σ')) $$ [Oa' MI'] with %hk'
      · iframe Oa' MI'
      obtain ⟨fu', o', hk'⟩ := hk'
      imod Hclose $$ [Oa' HP'] with -
      · inext
        iapply (Obl.variant_unfold k P _).2
        ileft
        iframe Oa' HP'
      imodintro
      iright
      isplit
      · iapply record_elim G₁ $$ TrecP ST %⟨hsch, hfs, hδ, hlb', hFlb', hht'⟩ B [HI' MI' Sy']
        iframe HI' MI' Sy'
      · iexists Ordinals.Ordinal.succ (fairMeasure (γ (n + 1)) o' fu')
        isplit
        · ipureintro
          exact Ordinals.Ordinal.succ_lt_succ_iff.mpr (hdrop k fu o fu' o' hk hk')
        · iapply IH $$ %(h ++ [(σ', tp', es')]) %(n + 1) %σ' %tp' %g' %v' %Ω' %W' %FW' %τf %sched %γ
            %δ %fu' %o' %⟨by omega, hsch, hfs, hδ, hlb', hFlb', hht', hk'⟩ [HI' MI' Sy']
          iframe HI' MI' Sy'
    · iunfold untilDischarged at R
      icases R with ⟨%n', %i', %Ω'', #EF, #TQ'⟩
      icases modelInterp_eventObl_lookup g' v' Ω' W' FW' (n + 1) tp'.length
        (Cfg.Crashed (tp', σ')) i'
        (n', Ω'') k .discharged $$ [MI' EF] with %⟨-, -, -, hn₁, -⟩
      · iframe MI' EF
      icases eventObl_assigned_discharged_le $$ [EA EF] with %hn₂
      · iframe EA EF
      imod Hclose $$ [] with -
      · inext
        iapply (Obl.variant_unfold k P _).2
        iright
        iframe Of
        iunfold untilDischarged
        iexists n', i', Ω''
        iframe EF TQ'
      imodintro
      by_cases hnn : n' = n
      · subst hnn
        ileft
        iapply record_elim G₂ $$ TQ' ST %⟨hsch, hfs, hδ, hlb', hFlb', hht'⟩ B [HI' MI' Sy']
        iframe HI' MI' Sy'
      · have hn' : n' = n + 1 := by simp only at hn₁; omega
        subst hn'
        iright
        isplit
        · iapply record_elim G₁ $$ TrecP ST %⟨hsch, hfs, hδ, hlb', hFlb', hht'⟩ B [HI' MI' Sy']
          iframe HI' MI' Sy'
        · iexists 0
          isplit
          · ipureintro
            exact Ordinals.Ordinal.zero_lt_succ _
          · iapply until_run_discharged Sys G₁.internal G₂ 0 (h ++ [(σ', tp', es')]) (n + 1)
              σ' tp' g' v' Ω' W' FW' τf sched γ δ ⟨hsch, hfs, hδ, hlb', hFlb', hht'⟩ $$
              ST TQ' [HI' MI' Sy']
            iframe HI' MI' Sy'
  · imodintro
    ileft
    iapply record_elim G₂ $$ TrecQ ST %⟨hsch, hfs, hδ, hlb', hFlb', hht'⟩ B [HI' MI' Sy']
    iframe HI' MI' Sy'
  · icases eventObl_assigned_discharged_le $$ [EA EF] with %hn₂
    · iframe EA EF
    have hnn : n' = n := by omega
    subst hnn
    imodintro
    ileft
    iapply record_elim G₂ $$ TQ' ST %⟨hsch, hfs, hδ, hlb', hFlb', hht'⟩ B [HI' MI' Sy']
    iframe HI' MI' Sy'

end Loops

end Lantana

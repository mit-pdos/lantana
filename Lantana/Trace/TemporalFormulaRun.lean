/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.Trace.TemporalFormula

/-! # The run: certification of the registry, and the loops that read the formulas off a run

The running system `sysOf Rest` gives the registered records (`reads_sysOf`) and has the
one-step property at every level (`sysStep_sysOf`, by induction on levels through the check
`reg_check`); a registered `alwaysI` or `untilI` is read off a run by an induction on positions
(`always_run`) or on the measure of its obligation (`until_run`), whence the guarantees of the
formulas at every level above their own (`guarAt_alwaysIGuar`, `guarAt_untilIGuar`), and at the
rank found (`guar_alwaysIGuar`).
-/

@[expose] public noncomputable section

namespace Lantana

open Iris Iris.BI Iris.ProofMode NoStepIndex
open Iris.ProgramLogic (Language)
open Lantana.Model
open Iris.Std LawfulPartialMap
open scoped Lantana.TrProp

variable {Expr State Event Val : Type} {GF : WorldSig} [Language Expr State Event Val]
variable [Crash Expr State Event Val] {Idx : Type} [InvGS GF] [ModelGS Idx GF.G]
  [TemporalGS Expr State Event GF.I GF.G] [StateInterp Expr State Event (IProp GF)]
  [Fairness.Assumptions Idx Expr State]

omit [InvGS GF] in
/-- An obligation discharged at an event is discharged after any event at which it is
assigned. -/
theorem eventObl_assigned_discharged_le {v i' n n' : Nat} {Ω Ω' : Obligations} {k : OblId}
    {fu : Fuel} {o : ThreadId} :
    eventObl (PROP := IProp GF) v (n, Ω) k (.assigned fu o) ∗ eventObl i' (n', Ω') k .discharged ⊢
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

/-- The running system: the registry state and the resource `Rest`. -/
def sysOf (Rest : SysT Expr State GF) : SysT Expr State GF :=
  fun n σ tp => iprop(regState (Expr := Expr) (State := State) ∗ Rest n σ tp)

section Certification
variable {Rest : SysT Expr State GF} {s : GF.I} {R : IProp GF}
  {h : List (HistEntry Expr State Event)} {n : Nat} {σ : State} {tp : ThreadPool Expr}
  {g : List MEvent} {v : Nat} {Ω : Obligations} {W : Witnesses}
  {FW : FairWitMap (Idx × FairWitness)} {τf : Nat → EventCfg Expr State Event}
  {sched : Nat → ThreadId} {γ : Nat → ThreadId → Nat} {δ : Idx → Nat → Nat}

/-- A registered record is an interpretation of its entry: the running system gives it. -/
theorem sysOf_record {s' : GF.I} {G : TrProp (EventCfg Expr State Event)} {j p : Nat} :
    regIdx j p (.record s' G) ∗ sysOf Rest n σ tp ⊢
      sysOf Rest n σ tp ∗ record (Expr := Expr) (State := State) s' G p := by
  unfold sysOf regState regStateWith
  iintro ⟨#Hj, ⟨%l, Ha, #Hl⟩, HR⟩
  ihave %hl := regAuth_idx_lookup l j p _ $$ Ha Hj
  have hlk : regEntries (regEntryInterp (Expr := Expr) (State := State)) l ⊢
      record (Expr := Expr) (State := State) s' G p := by
    unfold regEntries
    exact (BigSepL.bigSepL_lookup (Φ := fun _ pe => iprop((∃ st : HistEntry Expr State Event,
      histEvent (PROP := IProp GF) pe.1 st) ∗ regEntryInterp (Expr := Expr)
        (State := State) pe.1 pe.2))
      hl).trans sep_elim_right
  ihave #Rec := hlk $$ Hl
  iframe Rec HR
  iexists l
  iframe Ha Hl

/-- The running system gives the registered records below any level. -/
theorem reads_sysOf (s : GF.I) : ⊢ reads (Expr := Expr) (State := State) s (sysOf Rest) := by
  unfold reads readsWith
  iintro !> %n %σ %tp %j %p %s' %hs %G #Hj HS
  iapply sysOf_record
  iframe Hj HS

/-- A record below `s`, read off a hypothetical step of the system at `n`, with the resources
kept. -/
theorem record_elim_sysOf (IH : ∀ s' < s, ⊢ sysStep s' (sysOf Rest))
    (hr : FairRunAt τf sched γ δ h n Ω W FW) (hR : R ⊢ sysOf Rest n σ tp) {s' : GF.I}
    (hs' : s' < s) {G : TrProp (EventCfg Expr State Event)} :
    record s' G n ∗ historyInterp h n σ tp ∗
      modelInterp g v Ω W FW n tp.length (Cfg.Crashed (tp, σ)) ∗ R ⊢
    |={⊤}=> ⌜G ⟨n, τf⟩⌝ ∗ historyInterp h n σ tp ∗
      modelInterp g v Ω W FW n tp.length (Cfg.Crashed (tp, σ)) ∗ R := by
  iintro ⟨#Rec, HS⟩
  iapply fupd_pure_keep
  iframe HS
  iintro ⟨HI, MI, HR⟩
  ihave #ST := IH s' hs'
  ihave #RD := reads_sysOf (Rest := Rest) s'
  ihave HS := hR $$ HR
  iapply record_elim_step Rank.le_rfl hr $$ [Rec ST RD HI MI HS]
  iframe Rec ST RD HI MI HS

/-- A record registered at `n` below `s`, read off a hypothetical step of the system at `n`,
with the resources kept. -/
theorem regIdx_record_elim_sysOf (IH : ∀ s' < s, ⊢ sysStep s' (sysOf Rest))
    (hr : FairRunAt τf sched γ δ h n Ω W FW) (hR : R ⊢ sysOf Rest n σ tp) {s' : GF.I}
    (hs' : s' < s) {G : TrProp (EventCfg Expr State Event)} {j : Nat} :
    regIdx j n (.record s' G) ∗ historyInterp h n σ tp ∗
      modelInterp g v Ω W FW n tp.length (Cfg.Crashed (tp, σ)) ∗ R ⊢
    |={⊤}=> ⌜G ⟨n, τf⟩⌝ ∗ historyInterp h n σ tp ∗
      modelInterp g v Ω W FW n tp.length (Cfg.Crashed (tp, σ)) ∗ R := by
  iintro ⟨#Hj, HS⟩
  iapply fupd_pure_keep
  iframe HS
  iintro ⟨HI, MI, HR⟩
  ihave #ST := IH s' hs'
  ihave #RD := reads_sysOf (Rest := Rest) s'
  ihave HS := hR $$ HR
  ihave ⟨HS, #Rec⟩ := sysOf_record $$ [Hj HS]
  · iframe Hj HS
  iapply record_elim_step Rank.le_rfl hr $$ [Rec ST RD HI MI HS]
  iframe Rec ST RD HI MI HS

/-- The certificate of one registered entry at level `s`, from its interpretation, with the
resources kept. -/
theorem cert_of_entry (IH : ∀ s' < s, ⊢ sysStep s' (sysOf Rest))
    (hr : FairRunAt τf sched γ δ h n Ω W FW) (hR : R ⊢ sysOf Rest n σ tp) (p : Nat)
    (e : RegEntry GF.I (EventCfg Expr State Event)) :
    regEntryInterp (Expr := Expr) (State := State) p e ⊢ historyInterp h n σ tp ∗
      modelInterp g v Ω W FW n tp.length (Cfg.Crashed (tp, σ)) ∗ R -∗
    |={⊤}=> cert s n τf e ∗ historyInterp h n σ tp ∗
      modelInterp g v Ω W FW n tp.length (Cfg.Crashed (tp, σ)) ∗ R := by
  cases e with
  | mark =>
    iintro - HS
    imodintro
    iframe HS
    unfold cert
    itrivial
  | record s' G =>
    iintro - HS
    imodintro
    iframe HS
    unfold cert
    itrivial
  | always s' N G =>
    by_cases hs' : s' < s
    · unfold regEntryInterp
      iintro ⟨%r, %P, #Hinv, #HG⟩ ⟨HI, MI, HR⟩
      imod inv_acc (E := ⊤) CoPset.subseteq_top $$ Hinv with ⟨HP, Hclose⟩
      ihave ⟨#Hrec, HI, MI, HP⟩ := guarAt_elim_keep s' P.1 G h n σ tp g v Ω W FW tp.length
        (Cfg.Crashed (tp, σ)) $$ HG [HI MI HP]
      · iframe HI MI HP
      imod Hclose $$ HP with -
      imod record_elim_sysOf IH hr hR hs' $$ [Hrec HI MI HR] with ⟨%hG, HS⟩
      · iframe Hrec HI MI HR
      imodintro
      iframe HS
      unfold cert
      ipureintro
      exact fun _ => hG
    · iintro - HS
      imodintro
      iframe HS
      unfold cert
      ipureintro
      exact fun h => absurd h hs'
  | «until» s' N k G₁ G₂ =>
    by_cases hs' : s' < s
    · unfold regEntryInterp
      iintro ⟨%r, %P, #OI, #HG⟩ ⟨HI, MI, HR⟩
      imod Obl.inv_acc ⊤ N k P.1 _ CoPset.subseteq_top $$ OI with ⟨Var, Hclose⟩
      icases (Obl.variant_unfold k P.1 _).1 $$ Var with (⟨A, HP⟩ | ⟨#D, #Hd⟩)
      · ihave ⟨#Hrec, HI, MI, HP⟩ := guarAt_elim_keep s' P.1 G₁ h n σ tp g v Ω W FW tp.length
          (Cfg.Crashed (tp, σ)) $$ HG [HI MI HP]
        · iframe HI MI HP
        imod Hclose $$ [A HP] with -
        · iapply (Obl.variant_unfold k P.1 _).2
          ileft
          iframe A HP
        imod record_elim_sysOf IH hr hR hs' $$ [Hrec HI MI HR] with ⟨%hG, HS⟩
        · iframe Hrec HI MI HR
        imodintro
        iframe HS
        unfold cert
        ileft
        ipureintro
        exact fun _ => .inl hG
      · iunfold untilDischarged at Hd
        icases Hd with ⟨%n', %i', %j', %Ω', #EF, #Hj⟩
        icases modelInterp_eventObl_lookup g v Ω W FW n tp.length (Cfg.Crashed (tp, σ)) i'
          (n', Ω') k .discharged $$ [MI EF] with %⟨-, -, -, hn', -⟩
        · iframe MI EF
        imod Hclose $$ [] with -
        · iapply (Obl.variant_unfold k P.1 _).2
          iright
          iframe D
          iunfold untilDischarged
          iexists n', i', j', Ω'
          iframe EF Hj
        rcases Nat.lt_or_eq_of_le hn' with hlt | heq
        · imodintro
          iframe HI MI HR
          unfold cert
          iright
          iexists n', i', Ω'
          iframe EF
          ipureintro
          exact hlt
        · subst heq
          imod regIdx_record_elim_sysOf IH hr hR hs' $$ [Hj HI MI HR] with ⟨%hG, HS⟩
          · iframe Hj HI MI HR
          imodintro
          iframe HS
          unfold cert
          ileft
          ipureintro
          exact fun _ => .inr hG
    · iintro - HS
      imodintro
      iframe HS
      unfold cert
      ileft
      ipureintro
      exact fun h => absurd h hs'

/-- The certificates of the entries `l` at level `s`, with the resources kept. -/
theorem certify_entries (IH : ∀ s' < s, ⊢ sysStep s' (sysOf Rest))
    (hr : FairRunAt τf sched γ δ h n Ω W FW) (hR : R ⊢ sysOf Rest n σ tp)
    (l : List (Nat × RegEntry GF.I (EventCfg Expr State Event))) :
    regEntries (regEntryInterp (Expr := Expr) (State := State)) l ⊢ historyInterp h n σ tp ∗
      modelInterp g v Ω W FW n tp.length (Cfg.Crashed (tp, σ)) ∗ R -∗
    |={⊤}=> ([∗list] pe ∈ l, cert s n τf pe.2) ∗ historyInterp h n σ tp ∗
      modelInterp g v Ω W FW n tp.length (Cfg.Crashed (tp, σ)) ∗ R := by
  induction l with
  | nil =>
    iintro - HS
    imodintro
    iframe HS
    iapply BigSepL.bigSepL_nil.mpr
    iempintro
  | cons pe l ih =>
    have hcons : regEntries (regEntryInterp (Expr := Expr) (State := State)) (pe :: l) ⊢
        iprop(((∃ st : HistEntry Expr State Event, histEvent (PROP := IProp GF) pe.1 st) ∗
            regEntryInterp (Expr := Expr) (State := State) pe.1 pe.2) ∗
          regEntries (regEntryInterp (Expr := Expr) (State := State)) l) := by
      unfold regEntries
      exact BigSepL.bigSepL_cons.mp
    iintro #Hl HS
    icases hcons $$ Hl with ⟨⟨-, #Hd⟩, #Hl'⟩
    imod cert_of_entry IH hr hR pe.1 pe.2 $$ Hd HS with ⟨#C, HS⟩
    imod ih $$ Hl' HS with ⟨#Cs, HS⟩
    imodintro
    iframe HS
    iapply BigSepL.bigSepL_cons.mpr
    iframe C Cs

/-- The check at `n` at level `s`: the marker of `n` appended to the registry, and the bundle of
the check. -/
theorem reg_check (IH : ∀ s' < s, ⊢ sysStep s' (sysOf Rest))
    (hr : FairRunAt τf sched γ δ h n Ω W FW) :
    historyInterp h n σ tp ∗ modelInterp g v Ω W FW n tp.length (Cfg.Crashed (tp, σ)) ∗
      sysOf Rest n σ tp ⊢
    |={⊤}=> ∃ l, bundle s l n τf ∗ historyInterp h n σ tp ∗
      modelInterp g v Ω W FW n tp.length (Cfg.Crashed (tp, σ)) ∗ sysOf Rest n σ tp := by
  iintro ⟨HI, MI, HS⟩
  unfold sysOf regState regStateWith
  icases HS with ⟨⟨%l, Ha, #Hl⟩, HR⟩
  have hR : iprop(regAuth l ∗ regEntries (regEntryInterp (Expr := Expr) (State := State)) l ∗
      Rest n σ tp) ⊢ sysOf Rest n σ tp := by
    unfold sysOf regState regStateWith
    iintro ⟨Ha, Hl, HR⟩
    iframe HR
    iexists l
    iframe Ha Hl
  imod certify_entries IH hr hR l $$ Hl [HI MI Ha HR] with ⟨#Cs, HI, MI, Ha, -, HR⟩
  · iframe HI MI Ha Hl HR
  ihave %hb := regEntries_bound regEntryInterp l h n σ tp $$ Hl HI
  imod regAuth_append l n .mark hb $$ Ha with ⟨Ha, -⟩
  ihave ⟨%es, #Hnow⟩ := historyInterp_histEvent_now h n σ tp $$ HI
  ihave #Hlb := regAuth_lb _ $$ Ha
  imodintro
  iexists l ++ [(n, .mark)]
  isplitl []
  · unfold bundle
    iframe Hlb
    isplitr
    · ipureintro
      simp
    iapply BigSepL.bigSepL_snoc.mpr
    iframe Cs
    unfold cert
    itrivial
  iframe HI MI HR
  iexists l ++ [(n, .mark)]
  iframe Ha
  unfold regEntries
  iapply BigSepL.bigSepL_snoc.mpr
  iframe Hl
  isplitr
  · iexists (σ, tp, es)
    iexact Hnow
  · unfold regEntryInterp
    itrivial

/-- **The one-step property of the running system, at every rank**, by well-founded induction
on the rank: the check at rank `s` certifies the entries of rank below `s` by the one-step
property at their ranks. -/
theorem sysStep_sysOf (hstep : ⊢ physStep (sysOf Rest)) (s : GF.I) : ⊢ sysStep s (sysOf Rest) := by
  refine Rank.lt_wf.induction (C := fun s => ⊢ sysStep (Expr := Expr) s (sysOf Rest)) s ?_
  intro s IH
  ihave #ST := hstep
  unfold sysStep
  iintro !> %h %n %σ %tp %g %v %Ω %W %FW %τf %sched %γ %δ %hr HS
  imod reg_check IH hr $$ HS with ⟨%l, #Hb, HS⟩
  imod physStep_elim hr $$ [ST HS] with ⟨%σ', %tp', %es', %g', %v', %Ω', %W', %FW', %hs, HS⟩
  · iframe ST HS
  imodintro
  iexists l, σ', tp', es', g', v', Ω', W', FW'
  iframe Hb HS
  ipureintro
  exact hs

end Certification

/-! ## Reading the registered formulas off a run -/

section Loops

omit [InvGS GF] [StateInterp Expr State Event (IProp GF)] [Fairness.Assumptions Idx Expr State] in
/-- The bundle of the check at `n` at a rank above `s` certifies an `always` entry of rank `s`
registered before `n`. -/
theorem bundle_always_cert {s t : GF.I} {l : List (Nat × RegEntry GF.I (EventCfg Expr State Event))}
    {n j p : Nat} {N : Namespace} {G : TrProp (EventCfg Expr State Event)}
    {τf : Nat → EventCfg Expr State Event} (hst : s < t) (hpn : p < n) :
    bundle t l n τf ∗ regIdx j p (.always s N G) ⊢ ⌜G ⟨n, τf⟩⌝ := by
  unfold bundle
  iintro ⟨⟨#Hlb, %hlast, #Cs⟩, #Hj⟩
  icases regIdx_lb_pos j p _ hlast $$ Hlb Hj with %hpos
  rcases hpos with hin | hle
  · have hc : ([∗list] pe ∈ l, cert (GF := GF) t n τf pe.2) ⊢ ⌜s < t → G ⟨n, τf⟩⌝ :=
      BigSepL.bigSepL_lookup (Φ := fun _ pe => cert (GF := GF) t n τf pe.2) hin
    ihave %hc := hc $$ Cs
    ipureintro
    exact hc hst
  · exfalso
    omega

/-- The loop of `always`, by induction on the number `k` of steps: from any position `m` after
the registration, the system reaches `m + k`, where the check certifies the entry. -/
theorem always_run {Sys : SysT Expr State GF} {s t : GF.I} (hst : s < t) {j p : Nat}
    {N : Namespace} {G : TrProp (EventCfg Expr State Event)} (k : Nat) :
    sysStep t Sys ∗ regIdx j p (.always s N G) ⊢
      ∀ (m : Nat) (h : List (HistEntry Expr State Event)) (σ : State) (tp : ThreadPool Expr)
        (g : List MEvent) (v : Nat) (Ω : Obligations) (W : Witnesses)
        (FW : FairWitMap (Idx × FairWitness)) (τf : Nat → EventCfg Expr State Event)
        (sched : Nat → ThreadId) (γ : Nat → ThreadId → Nat) (δ : Idx → Nat → Nat),
        ⌜p < m ∧ FairRunAt τf sched γ δ h m Ω W FW⌝ -∗
        historyInterp h m σ tp ∗ modelInterp g v Ω W FW m tp.length (Cfg.Crashed (tp, σ)) ∗
          Sys m σ tp -∗
        |={⊤}=> ⌜G ⟨m + k, τf⟩⌝ := by
  induction k with
  | zero =>
    iintro ⟨#ST, #Hj⟩ %m %h %σ %tp %g %v %Ω %W %FW %τf %sched %γ %δ %⟨hpm, hr⟩ HS
    imod sysStep_elim hr $$ [ST HS] with
      ⟨%l, %σ', %tp', %es', %g', %v', %Ω', %W', %FW', -, #Hb, -⟩
    · iframe ST HS
    ihave %hG := bundle_always_cert hst hpm $$ [Hb Hj]
    · iframe Hb Hj
    imodintro
    ipureintro
    exact hG
  | succ k ih =>
    iintro ⟨#ST, #Hj⟩ %m %h %σ %tp %g %v %Ω %W %FW %τf %sched %γ %δ %⟨hpm, hr⟩ HS
    imod sysStep_elim hr $$ [ST HS] with
      ⟨%l, %σ', %tp', %es', %g', %v', %Ω', %W', %FW', %⟨-, hr'⟩, -, HS⟩
    · iframe ST HS
    ihave IH := ih $$ [ST Hj]
    · iframe ST Hj
    rw [show m + (k + 1) = m + 1 + k by omega]
    iapply IH $$ %(m + 1) %(h ++ [(σ', tp', es')]) %σ' %tp' %g' %v' %Ω' %W' %FW' %τf %sched %γ
      %δ %⟨by omega, hr'⟩ HS

/-- The record of `□ₜ G` at a position `n` from the registration on, at a level above the level
of the entry. -/
theorem always_record {s t : GF.I} (hst : s < t) {j j' p n : Nat} (hpn : p ≤ n) {N : Namespace}
    {G : TrProp (EventCfg Expr State Event)} :
    regIdx j p (.always s N G) ∗ regIdx j' p (.record s G) ⊢
      record (Expr := Expr) (State := State) t (□ₜ G) n := by
  rw [record_unfold]
  iintro ⟨#Hj, #Hj'⟩ !> %Sys %l %h %g %v %Ω %Ω' %W %FW %τf %sched %γ %δ %σ %tp #ST #RD
    %⟨hs, hr⟩ #Hb ⟨HI, MI, HS⟩
  iapply fupd_mono (pure_mono (TrProp.always_iff (R := G)).mpr)
  iapply fupd_pure_forall
  iintro %k
  cases k with
  | zero =>
    rcases Nat.lt_or_eq_of_le hpn with hlt | rfl
    · ihave %hG := bundle_always_cert hst hlt $$ [Hb Hj]
      · iframe Hb Hj
      imodintro
      ipureintro
      exact hG
    · ihave ⟨HS, #R⟩ := reads_elim hst $$ RD Hj' HS
      iapply record_elim_le (Rank.le_of_lt hst) hr hs $$ [R ST RD Hb HI MI HS]
      iframe R ST RD Hb HI MI HS
  | succ k =>
    ihave R := always_run hst k $$ [ST Hj]
    · iframe ST Hj
    rw [show n + (k + 1) = n + 1 + k by omega]
    iapply R $$ %(n + 1) %h %σ %tp %g %v %Ω' %W %FW %τf %sched %γ %δ %⟨by omega, hr⟩
      [HI MI HS]
    iframe HI MI HS

/-! ### The guarantees of `alwaysI` -/

section Always
variable {N : Namespace} {P : IProp GF} {s t : GF.I} [HasRank P s]

/-- A registered always guarantees the always of its property at every level above the rank of
its content. -/
theorem guarAt_alwaysIGuar {G : TrProp (EventCfg Expr State Event)} (hst : s < t) :
    ⊢ alwaysIGuar (Expr := Expr) (State := State) N P G ⊨ₜ[t] □ₜ G := by
  have hA : alwaysIGuar (Expr := Expr) (State := State) N P G ⊢
      iprop(∃ (j j' r : Nat) (st : HistEntry Expr State Event), regIdx j r (.always s N G) ∗
        regIdx j' r (.record s G) ∗ histEvent r st ∗ inv N P) := by
    rw [alwaysIGuar_unfold]
  iapply guarAt_intro
  imodintro
  iintro %h %n %σ %tp %m %i %Ω %W %FW %tc %crashed ⟨HI, -, A⟩
  icases hA $$ A with ⟨%j, %j', %r, %st, #Hj, #Hj', #HE, -⟩
  icases historyInterp_histEvent_lookup h n σ tp r st $$ [HI HE] with %hr
  · iframe HI HE
  icases historyInterp_wf h n σ tp $$ HI with %⟨hlen, -⟩
  have hrn : r ≤ n := by
    have := (List.getElem?_eq_some_iff.mp hr).1
    omega
  iapply always_record hst hrn
  iframe Hj Hj'

theorem guarAt_alwaysIAs {V : IProp GF} {r : GF.I} [HasRank V r] (hst : s < t) :
    ⊢ alwaysIAs (Expr := Expr) (State := State) N P V ⊨ₜ[t] □ₜ TrProp.canon V := by
  rw [alwaysIAs_eq]
  exact guarAt_alwaysIGuar hst

theorem guarAt_alwaysI (hst : s < t) :
    ⊢ alwaysI (Expr := Expr) (State := State) N P ⊨ₜ[t] □ₜ TrProp.canon P := by
  rw [alwaysI_eq]
  exact guarAt_alwaysIGuar hst

theorem guarAt_alwaysIAs_valid {V : IProp GF} {r : GF.I} [HasRank V r]
    {G : TrProp (EventCfg Expr State Event)} (hst : s < t) (hG : ⊢ V ⊨ₜ[r] G) :
    ⊢ alwaysIAs (Expr := Expr) (State := State) N P V ⊨ₜ[t] □ₜ G :=
  (guarAt_alwaysIAs hst).trans (guarAt_weaken (TrProp.always_mono (TrProp.canon_le hG)))

theorem guarAt_alwaysI_valid {G : TrProp (EventCfg Expr State Event)} (hst : s < t)
    (hG : ⊢ P ⊨ₜ[s] G) : ⊢ alwaysI (Expr := Expr) (State := State) N P ⊨ₜ[t] □ₜ G :=
  (guarAt_alwaysI hst).trans (guarAt_weaken (TrProp.always_mono (TrProp.canon_le hG)))

/-! The same at the rank found for the formula. -/

theorem guar_alwaysIGuar {G : TrProp (EventCfg Expr State Event)}
    [HasRank (alwaysIGuar (Expr := Expr) (State := State) N P G) t] (hst : s < t) :
    ⊢ alwaysIGuar (Expr := Expr) (State := State) N P G ⊨ₜ □ₜ G :=
  guarAt_alwaysIGuar hst

theorem guar_alwaysIAs {V : IProp GF} {r : GF.I} [HasRank V r]
    [HasRank (alwaysIAs (Expr := Expr) (State := State) N P V) t] (hst : s < t) :
    ⊢ alwaysIAs (Expr := Expr) (State := State) N P V ⊨ₜ □ₜ TrProp.canon V :=
  guarAt_alwaysIAs hst

theorem guar_alwaysI [HasRank (alwaysI (Expr := Expr) (State := State) N P) t] (hst : s < t) :
    ⊢ alwaysI (Expr := Expr) (State := State) N P ⊨ₜ □ₜ TrProp.canon P :=
  guarAt_alwaysI hst

theorem guar_alwaysIAs_valid {V : IProp GF} {r : GF.I} [HasRank V r]
    [HasRank (alwaysIAs (Expr := Expr) (State := State) N P V) t]
    {G : TrProp (EventCfg Expr State Event)} (hst : s < t) (hG : ⊢ V ⊨ₜ G) :
    ⊢ alwaysIAs (Expr := Expr) (State := State) N P V ⊨ₜ □ₜ G :=
  guarAt_alwaysIAs_valid hst hG

theorem guar_alwaysI_valid [HasRank (alwaysI (Expr := Expr) (State := State) N P) t]
    {G : TrProp (EventCfg Expr State Event)} (hst : s < t) (hG : ⊢ P ⊨ₜ G) :
    ⊢ alwaysI (Expr := Expr) (State := State) N P ⊨ₜ □ₜ G :=
  guarAt_alwaysI_valid hst hG

end Always

/-! ### The until loop -/

omit [InvGS GF] [StateInterp Expr State Event (IProp GF)] [Fairness.Assumptions Idx Expr State] in
/-- The bundle of the check at `n` at a rank above `s` certifies the left or the right property
of an `until` entry of rank `s` registered before `n`, whose obligation is assigned at `n`. -/
theorem bundle_until_cert {s t : GF.I} {l : List (Nat × RegEntry GF.I (EventCfg Expr State Event))}
    {n j p : Nat} {N : Namespace} {k : OblId} {G₁ G₂ : TrProp (EventCfg Expr State Event)}
    {τf : Nat → EventCfg Expr State Event} {v : Nat} {Ω : Obligations} {fu : Fuel} {o : ThreadId}
    (hst : s < t) (hpn : p < n) :
    bundle t l n τf ∗ regIdx j p (.until s N k G₁ G₂) ∗ eventObl v (n, Ω) k (.assigned fu o) ⊢
      ⌜G₁ ⟨n, τf⟩ ∨ G₂ ⟨n, τf⟩⌝ := by
  unfold bundle
  iintro ⟨⟨#Hlb, %hlast, #Cs⟩, #Hj, #EA⟩
  icases regIdx_lb_pos j p _ hlast $$ Hlb Hj with %hpos
  rcases hpos with hin | hle
  · have hc : ([∗list] pe ∈ l, cert (GF := GF) t n τf pe.2) ⊢
        iprop(⌜s < t → G₁ ⟨n, τf⟩ ∨ G₂ ⟨n, τf⟩⌝ ∨
          ∃ (n' i' : Nat) (Ω' : Obligations), ⌜n' < n⌝ ∗ eventObl i' (n', Ω') k .discharged) :=
      BigSepL.bigSepL_lookup (Φ := fun _ pe => cert (GF := GF) t n τf pe.2) hin
    icases hc $$ Cs with (%hc | ⟨%n', %i', %Ω', %hn', #EF⟩)
    · ipureintro
      exact hc hst
    · icases eventObl_assigned_discharged_le $$ [EA EF] with %hle
      · iframe EA EF
      exfalso
      omega
  · exfalso
    omega

/-- The step from `m` discharged `k`, assigned at `m`: with `G₁` at `m`, the record of `G₂`
registered at the discharge, at `m` or at `m + 1`, read off the run, gives the until at `m`. -/
theorem until_run_discharged {Sys : SysT Expr State GF} {s t : GF.I} (hst : s < t)
    {N : Namespace} {k : OblId} {P : IProp GF} {r : GF.I} [HasRank P r]
    {G₁ G₂ : TrProp (EventCfg Expr State Event)}
    {l : List (Nat × RegEntry GF.I (EventCfg Expr State Event))} {m v : Nat}
    {Ω Ω₀ Ω' : Obligations} {fu : Fuel} {o : ThreadId} {h : List (HistEntry Expr State Event)}
    {σ : State} {tp : ThreadPool Expr} {g : List MEvent} {v' : Nat} {W : Witnesses}
    {FW : FairWitMap (Idx × FairWitness)} {τf : Nat → EventCfg Expr State Event}
    {sched : Nat → ThreadId} {γ : Nat → ThreadId → Nat} {δ : Idx → Nat → Nat}
    (hs : OblStep γ m Ω₀ Ω') (hr : FairRunAt τf sched γ δ h (m + 1) Ω' W FW)
    (hd : get? Ω' k = some .discharged) (hG₁ : G₁ ⟨m, τf⟩) :
    sysStep t Sys ∗ reads t Sys ∗
      Obl.inv N k P (untilDischarged (Expr := Expr) (State := State) s k G₂) ∗
      eventObl v (m, Ω) k (.assigned fu o) ∗ bundle t l m τf ∗ historyInterp h (m + 1) σ tp ∗
      modelInterp g v' Ω' W FW (m + 1) tp.length (Cfg.Crashed (tp, σ)) ∗ Sys (m + 1) σ tp ⊢
    |={⊤}=> ⌜(G₁ Uₜ G₂) ⟨m, τf⟩⌝ := by
  iintro ⟨#ST, #RD, #OI, #EA, #Hb, HI, MI, HS⟩
  imod Obl.inv_acc ⊤ N k P _ CoPset.subseteq_top $$ OI with ⟨Var, Hclose⟩
  icases (Obl.variant_unfold k P _).1 $$ Var with (⟨A, -⟩ | ⟨#D, #Hd⟩)
  · icases Obl.assigned_modelInterp_lookup k _ g v' Ω' W FW (m + 1) tp.length
      (Cfg.Crashed (tp, σ)) $$ [A MI] with %ha
    · iframe A MI
    obtain ⟨a, t', ha⟩ := ha
    rw [hd] at ha
    cases ha
  · iunfold untilDischarged at Hd
    icases Hd with ⟨%n', %i', %j₂, %Ω'', #EF, #Hj₂⟩
    icases modelInterp_eventObl_lookup g v' Ω' W FW (m + 1) tp.length (Cfg.Crashed (tp, σ)) i'
      (n', Ω'') k .discharged $$ [MI EF] with %⟨-, -, -, hn₁, -⟩
    · iframe MI EF
    icases eventObl_assigned_discharged_le $$ [EA EF] with %hn₂
    · iframe EA EF
    imod Hclose $$ [] with -
    · iapply (Obl.variant_unfold k P _).2
      iright
      iframe D
      iunfold untilDischarged
      iexists n', i', j₂, Ω''
      iframe EF Hj₂
    ihave ⟨HS, #Rec⟩ := reads_elim hst $$ RD Hj₂ HS
    simp only at hn₁
    rcases Nat.lt_or_eq_of_le hn₁ with hlt | heq
    · obtain rfl : n' = m := by omega
      ihave H := record_elim_le (Rank.le_of_lt hst) hr hs $$ [Rec ST RD Hb HI MI HS]
      · iframe Rec ST RD Hb HI MI HS
      iapply fupd_mono (pure_mono (TrProp.until_now (R := G₁) _)) $$ H
    · subst heq
      ihave H := record_elim_step (Rank.le_of_lt hst) hr $$ [Rec ST RD HI MI HS]
      · iframe Rec ST RD HI MI HS
      iapply fupd_mono (pure_mono fun hG₂ => TrProp.until_next hG₁ (TrProp.until_now _ hG₂))
        $$ H

/-- The loop of `until`, by well-founded induction on the measure `w` of the obligation `k`,
assigned at a position `m` after the registration: the check at `m` certifies `G₁` or `G₂`
there; if the step from `m` discharges `k`, the record of `G₂` registered at the discharge, at
`m` or at `m + 1`, is read off the run; otherwise the measure dropped. -/
theorem until_run {Sys : SysT Expr State GF} {s t : GF.I} (hst : s < t)
    {j p : Nat} {N : Namespace} {k : OblId} {P : IProp GF} {r : GF.I} [HasRank P r]
    {G₁ G₂ : TrProp (EventCfg Expr State Event)} (w : Fuel) :
    sysStep t Sys ∗ reads t Sys ∗ regIdx j p (.until s N k G₁ G₂) ∗
      Obl.inv N k P (untilDischarged (Expr := Expr) (State := State) s k G₂) ⊢
      ∀ (m : Nat) (h : List (HistEntry Expr State Event)) (σ : State) (tp : ThreadPool Expr)
        (g : List MEvent) (v : Nat) (Ω : Obligations) (W : Witnesses)
        (FW : FairWitMap (Idx × FairWitness)) (τf : Nat → EventCfg Expr State Event)
        (sched : Nat → ThreadId) (γ : Nat → ThreadId → Nat) (δ : Idx → Nat → Nat) (fu : Fuel)
        (o : ThreadId),
        ⌜p < m ∧ FairRunAt τf sched γ δ h m Ω W FW ∧ get? Ω k = some (.assigned fu o) ∧
          fairMeasure (γ m) o fu = w⌝ -∗
        historyInterp h m σ tp ∗ modelInterp g v Ω W FW m tp.length (Cfg.Crashed (tp, σ)) ∗
          Sys m σ tp -∗
        |={⊤}=> ⌜(G₁ Uₜ G₂) ⟨m, τf⟩⌝ := by
  induction w using Ordinals.Ordinal.lt_wf.induction with
  | _ w ih =>
  iintro ⟨#ST, #RD, #Hj, #OI⟩ %m %h %σ %tp %g %v %Ω %W %FW %τf %sched %γ %δ %fu %o
    %⟨hpm, hr, hk, hw⟩ ⟨HI, MI, HS⟩
  ihave #EA := modelInterp_eventObl hk $$ MI
  imod sysStep_elim hr $$ [ST HI MI HS] with
    ⟨%l, %σ', %tp', %es', %g', %v', %Ω', %W', %FW', %⟨hs, hr'⟩, #Hb, HI, MI, HS⟩
  · iframe ST HI MI HS
  ihave %hG := bundle_until_cert hst hpm $$ [Hb Hj EA]
  · iframe Hb Hj EA
  rcases hG with hG₁ | hG₂
  rotate_left
  · imodintro
    ipureintro
    exact TrProp.until_now _ hG₂
  rcases hs.cases hk with hd | ⟨fu', o', hk', hlt⟩
  · iapply until_run_discharged hst (P := P) hs hr' hd hG₁ $$ [ST RD OI EA Hb HI MI HS]
    iframe ST RD OI EA Hb HI MI HS
  · ihave IH := ih _ (hw ▸ hlt) $$ [ST RD Hj OI]
    · iframe ST RD Hj OI
    ihave H := IH $$ %(m + 1) %(h ++ [(σ', tp', es')]) %σ' %tp' %g' %v' %Ω' %W' %FW' %τf %sched
      %γ %δ %fu' %o' %⟨by omega, hr', hk', rfl⟩ [HI MI HS]
    · iframe HI MI HS
    iapply fupd_mono (pure_mono (TrProp.until_next hG₁)) $$ H

/-- The record of `G₁ Uₜ G₂` at a position `n` from the registration on at which `k` is
assigned, at a level above the level of the entry. -/
theorem until_record {s t : GF.I} (hst : s < t) {j j' p n : Nat}
    (hpn : p ≤ n) {N : Namespace} {k : OblId} {P : IProp GF} {r : GF.I} [HasRank P r]
    {G₁ G₂ : TrProp (EventCfg Expr State Event)} {v : Nat} {Ω : Obligations} {fu : Fuel}
    {o : ThreadId} :
    regIdx j p (.until s N k G₁ G₂) ∗ regIdx j' p (.record s G₁) ∗
      Obl.inv N k P (untilDischarged (Expr := Expr) (State := State) s k G₂) ∗
      eventObl v (n, Ω) k (.assigned fu o) ⊢
      record (Expr := Expr) (State := State) t (G₁ Uₜ G₂) n := by
  rw [record_unfold]
  iintro ⟨#Hj, #Hj', #OI, #EA⟩ !> %Sys %l %h %g %v' %Ω₀ %Ω' %W %FW %τf %sched %γ %δ %σ %tp #ST
    #RD %⟨hs, hr⟩ #Hb HS
  ihave H₁ : iprop(|={⊤}=> ⌜G₁ ⟨n, τf⟩ ∨ G₂ ⟨n, τf⟩⌝ ∗ historyInterp h (n + 1) σ tp ∗
      modelInterp g v' Ω' W FW (n + 1) tp.length (Cfg.Crashed (tp, σ)) ∗ Sys (n + 1) σ tp)
    $$ [HS]
  · rcases Nat.lt_or_eq_of_le hpn with hlt | rfl
    · ihave %hG := bundle_until_cert hst hlt $$ [Hb Hj EA]
      · iframe Hb Hj EA
      imodintro
      iframe HS
      ipureintro
      exact hG
    · iapply fupd_pure_keep
      iframe HS
      iintro ⟨HI, MI, HS⟩
      ihave ⟨HS, #R⟩ := reads_elim hst $$ RD Hj' HS
      iapply fupd_mono (pure_mono Or.inl)
      iapply record_elim_le (Rank.le_of_lt hst) hr hs $$ [R ST RD Hb HI MI HS]
      iframe R ST RD Hb HI MI HS
  imod H₁ with ⟨%hG, HI, MI, HS⟩
  rcases hG with hG₁ | hG₂
  rotate_left
  · imodintro
    ipureintro
    exact TrProp.until_now _ hG₂
  icases modelInterp_eventObl_lookup g v' Ω' W FW (n + 1) tp.length (Cfg.Crashed (tp, σ)) v
    (n, Ω) k (.assigned fu o) $$ [MI EA] with %⟨-, hk, -, -, hle⟩
  · iframe MI EA
  simp only at hk
  obtain ⟨x, hx⟩ : ∃ x, get? Ω' k = some x :=
    Option.isSome_iff_exists.mp (hle.1 k (by rw [hk]; rfl))
  cases x with
  | assigned fu' o' =>
    ihave R := until_run hst (P := P) (fairMeasure (γ (n + 1)) o' fu') $$ [ST RD Hj OI]
    · iframe ST RD Hj OI
    ihave H := R $$ %(n + 1) %h %σ %tp %g %v' %Ω' %W %FW %τf %sched %γ %δ %fu' %o'
      %⟨by omega, hr, hx, rfl⟩ [HI MI HS]
    · iframe HI MI HS
    iapply fupd_mono (pure_mono (TrProp.until_next hG₁)) $$ H
  | discharged =>
    iapply until_run_discharged hst (P := P) hs hr hx hG₁ $$ [ST RD OI EA Hb HI MI HS]
    iframe ST RD OI EA Hb HI MI HS

/-! ### The guarantees of `untilI` and `untilIDone` -/

section Until
variable {N : Namespace} {k : OblId} {q : Qp} {P Q : IProp GF} {r r' s t : GF.I}

/-- A registered until guarantees the until of its properties at every level above its own. -/
theorem guarAt_untilIGuar [HasRank P r] {G₁ G₂ : TrProp (EventCfg Expr State Event)}
    (hst : s < t) :
    ⊢ untilIGuar (Expr := Expr) (State := State) s N k q P Q G₁ G₂ ⊨ₜ[t] (G₁ Uₜ G₂) := by
  have hU : untilIGuar (Expr := Expr) (State := State) s N k q P Q G₁ G₂ ⊢
      iprop(Obl.assigned k q.half ∗ ⌜⊢ Q ⊨ₜ[s] G₂⌝ ∗ untilIGuarPers s N k P G₁ G₂) := by
    rw [untilIGuar_unfold]
  iapply guarAt_intro
  imodintro
  iintro %h %n %σ %tp %m %i %Ω %W %FW %tc %crashed ⟨HI, MI, U⟩
  icases hU $$ U with ⟨Oa, -, U⟩
  iunfold untilIGuarPers at U
  icases U with ⟨%j, %j', %p, %st, %v, %Ω₁, %fu₁, %o₁, #Hj, #Hj', #HE, #OI, -⟩
  icases Obl.assigned_modelInterp_lookup k _ m i Ω W FW n tc crashed $$ [Oa MI] with %hk
  · iframe Oa MI
  obtain ⟨fu, o, hk⟩ := hk
  ihave #EA := modelInterp_eventObl hk $$ MI
  icases historyInterp_histEvent_lookup h n σ tp p st $$ [HI HE] with %hp
  · iframe HI HE
  icases historyInterp_wf h n σ tp $$ HI with %⟨hlen, -⟩
  have hpn : p ≤ n := by
    have := (List.getElem?_eq_some_iff.mp hp).1
    omega
  iapply until_record hst (P := P) hpn
  iframe Hj Hj' OI EA

theorem guarAt_untilI [HasRank P r] [HasRank Q r'] (hst : Rank.max r r' < t) :
    ⊢ untilI (Expr := Expr) (State := State) N k q P Q ⊨ₜ[t]
      (TrProp.canon P Uₜ TrProp.canon Q) := by
  rw [untilI_eq]
  exact guarAt_untilIGuar hst

theorem guarAt_untilI_valid [HasRank P r] [HasRank Q r']
    {G₁ G₂ : TrProp (EventCfg Expr State Event)}
    (hst : Rank.max r r' < t) (hG₁ : ⊢ P ⊨ₜ[r] G₁) (hG₂ : ⊢ Q ⊨ₜ[r'] G₂) :
    ⊢ untilI (Expr := Expr) (State := State) N k q P Q ⊨ₜ[t] (G₁ Uₜ G₂) :=
  (guarAt_untilI hst).trans
    (guarAt_weaken (TrProp.until_mono (TrProp.canon_le hG₁) (TrProp.canon_le hG₂)))

/-- A done until guarantees the until of any left property at every level above its own. -/
theorem guarAt_untilIDoneGuar {G₂ : TrProp (EventCfg Expr State Event)} (hst : s ≤ t)
    (G₁ : TrProp (EventCfg Expr State Event)) :
    ⊢ untilIDoneGuar (Expr := Expr) (State := State) s k Q G₂ ⊨ₜ[t] (G₁ Uₜ G₂) := by
  have hU : untilIDoneGuar (Expr := Expr) (State := State) s k Q G₂ ⊢
      iprop(Q ∗ Obl.discharged k ∗ ⌜⊢ Q ⊨ₜ[s] G₂⌝) := by
    rw [untilIDoneGuar_unfold]
  iapply guarAt_intro
  imodintro
  iintro %h %n %σ %tp %m %i %Ω %W %FW %tc %crashed ⟨HI, MI, U⟩
  icases hU $$ U with ⟨HQ, -, %hG₂⟩
  iapply record_mono_rank hst
  iapply record_mono TrProp.until_now
  iapply guarAt_elim s Q G₂ h n σ tp m i Ω W FW tc crashed $$ [] [HI MI HQ]
  · iapply hG₂
  · iframe HI MI HQ

theorem guarAt_untilIDone [HasRank Q r'] (h : r' ≤ t) (G₁ : TrProp (EventCfg Expr State Event)) :
    ⊢ untilIDone (Expr := Expr) (State := State) k Q ⊨ₜ[t] (G₁ Uₜ TrProp.canon Q) := by
  rw [untilIDone_eq]
  exact guarAt_untilIDoneGuar h G₁

theorem guarAt_untilIDone_finally [HasRank Q r'] (h : r' ≤ t) :
    ⊢ untilIDone (Expr := Expr) (State := State) k Q ⊨ₜ[t]
      ◇ₜ (TrProp.canon (Expr := Expr) (State := State) Q) :=
  guarAt_untilIDone h ⌜True⌝ₜ

theorem guarAt_untilIDone_valid [HasRank Q r'] (h : r' ≤ t)
    (G₁ : TrProp (EventCfg Expr State Event))
    {G₂ : TrProp (EventCfg Expr State Event)} (hG₂ : ⊢ Q ⊨ₜ[r'] G₂) :
    ⊢ untilIDone (Expr := Expr) (State := State) k Q ⊨ₜ[t] (G₁ Uₜ G₂) :=
  (guarAt_untilIDone h G₁).trans
    (guarAt_weaken (TrProp.until_mono (fun _ h => h) (TrProp.canon_le hG₂)))

/-- `finallyI` as the until of `True`, whose rank is `Rank.zero`. -/
theorem guarAt_finallyI_valid [HasRank Q r'] (hst : r' < t)
    {G₁ G₂ : TrProp (EventCfg Expr State Event)}
    (hG₁ : ⊢ (iprop(True) : IProp GF) ⊨ₜ[Rank.zero] G₁) (hG₂ : ⊢ Q ⊨ₜ[r'] G₂) :
    ⊢ finallyI (Expr := Expr) (State := State) N k q Q ⊨ₜ[t] (G₁ Uₜ G₂) :=
  guarAt_untilI_valid ((Rank.max_zero_left r').symm ▸ hst) hG₁ hG₂

/-! The same at the rank found for the formula. -/

theorem guar_untilIGuar [HasRank P r] {G₁ G₂ : TrProp (EventCfg Expr State Event)}
    [HasRank (untilIGuar (Expr := Expr) (State := State) s N k q P Q G₁ G₂) t]
    (hst : s < t) :
    ⊢ untilIGuar (Expr := Expr) (State := State) s N k q P Q G₁ G₂ ⊨ₜ (G₁ Uₜ G₂) :=
  guarAt_untilIGuar hst

theorem guar_untilI [HasRank P r] [HasRank Q r']
    [HasRank (untilI (Expr := Expr) (State := State) N k q P Q) t]
    (hst : Rank.max r r' < t) :
    ⊢ untilI (Expr := Expr) (State := State) N k q P Q ⊨ₜ
      (TrProp.canon P Uₜ TrProp.canon Q) :=
  guarAt_untilI hst

theorem guar_untilI_valid [HasRank P r] [HasRank Q r']
    [HasRank (untilI (Expr := Expr) (State := State) N k q P Q) t]
    {G₁ G₂ : TrProp (EventCfg Expr State Event)} (hst : Rank.max r r' < t)
    (hG₁ : ⊢ P ⊨ₜ G₁) (hG₂ : ⊢ Q ⊨ₜ G₂) :
    ⊢ untilI (Expr := Expr) (State := State) N k q P Q ⊨ₜ (G₁ Uₜ G₂) :=
  guarAt_untilI_valid hst hG₁ hG₂

theorem guar_untilIDoneGuar {G₂ : TrProp (EventCfg Expr State Event)}
    [HasRank (untilIDoneGuar (Expr := Expr) (State := State) s k Q G₂) t] (hst : s ≤ t)
    (G₁ : TrProp (EventCfg Expr State Event)) :
    ⊢ untilIDoneGuar (Expr := Expr) (State := State) s k Q G₂ ⊨ₜ (G₁ Uₜ G₂) :=
  guarAt_untilIDoneGuar hst G₁

theorem guar_untilIDone [HasRank Q r']
    [HasRank (untilIDone (Expr := Expr) (State := State) k Q) t]
    (h : r' ≤ t) (G₁ : TrProp (EventCfg Expr State Event)) :
    ⊢ untilIDone (Expr := Expr) (State := State) k Q ⊨ₜ (G₁ Uₜ TrProp.canon Q) :=
  guarAt_untilIDone h G₁

theorem guar_untilIDone_finally [HasRank Q r']
    [HasRank (untilIDone (Expr := Expr) (State := State) k Q) t] (h : r' ≤ t) :
    ⊢ untilIDone (Expr := Expr) (State := State) k Q ⊨ₜ
      ◇ₜ (TrProp.canon (Expr := Expr) (State := State) Q) :=
  guarAt_untilIDone_finally h

theorem guar_untilIDone_valid [HasRank Q r']
    [HasRank (untilIDone (Expr := Expr) (State := State) k Q) t]
    (h : r' ≤ t) (G₁ : TrProp (EventCfg Expr State Event))
    {G₂ : TrProp (EventCfg Expr State Event)} (hG₂ : ⊢ Q ⊨ₜ G₂) :
    ⊢ untilIDone (Expr := Expr) (State := State) k Q ⊨ₜ (G₁ Uₜ G₂) :=
  guarAt_untilIDone_valid h G₁ hG₂

/-- `finallyI` as the until of `True`, at the rank of its right formula. -/
theorem guar_finallyI_valid [HasRank Q r']
    [HasRank (finallyI (Expr := Expr) (State := State) N k q Q) t] (hst : r' < t)
    {G₁ G₂ : TrProp (EventCfg Expr State Event)}
    (hG₁ : ⊢ (iprop(True) : IProp GF) ⊨ₜ G₁) (hG₂ : ⊢ Q ⊨ₜ G₂) :
    ⊢ finallyI (Expr := Expr) (State := State) N k q Q ⊨ₜ (G₁ Uₜ G₂) :=
  guarAt_finallyI_valid hst hG₁ hG₂

end Until

end Loops

end Lantana

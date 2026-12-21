/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.ProgramLogic.Adequacy.Step
public import Lantana.ProgramLogic.RecordFits
public import Lantana.ProgramLogic.TemporalRules

/-! # The run: certification of the registry, and the loops that read the formulas off a run

The running system (`sysOf β d Rest`) gives the registered records, and, when it fits under the
bound `β`, has the one-step property at every level, by induction on levels through the check that
opens the invariants at the labels of the registered entries. Under `.rank b` the running system
fits when the rest does (`fitsUnder_sysOf`). A registered always or until is read off a run by an
induction on positions or on the measure of its obligation, whence the guarantees of the tokens at
every level above their own. See `docs/adequacy.md`, §3.

## Main statements
`sysStep_sysOf`, `fitsUnder_sysOf`, `guarAt_alwaysIGuarAt`, `guarAt_untilIGuar`,
`guarAt_untilIDoneGuar` -/

@[expose] public noncomputable section

namespace Lantana

open Iris Iris.BI Iris.ProofMode NoStepIndex
open Iris.ProgramLogic (Language)
open Lantana.Model
open Iris.Std LawfulPartialMap
open Ordinals (Ordinal)
open scoped Lantana.TrProp

variable {B : Type 2} [UCMRA B] {GF : Type 3 → Type 3} [∀ X, UCMRA (GF X)]
  {Idx : Type} [ModelIn Idx B]

/-- An obligation discharged at an event is discharged after any event at which it is
assigned. -/
theorem eventObl_assigned_discharged_le {v i' n n' : Nat} {Ω Ω' : Obligations} {k : OblId}
    {fu : Fuel} {o : ThreadId} :
    eventObl v (n, Ω) k (.assigned fu o) ∗ eventObl i' (n', Ω') k .discharged ⊢@{iProp B GF}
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

variable {U : Type 3 → Type 3} [InvIn GF U]
  {Expr State Event Val : Type} [TraceIn Expr State Event B]
  [LProgramG B GF Expr State Event Val] [Language Expr State Event Val]
  [Crash Expr State Event Val] [Fairness.Assumptions Idx Expr State]
  {β : Bound Ordinal.{2}} {d : Label Ordinal.{2} B GF U → iProp B GF}

/-! ## Certification -/

/-- The running system: the registry state and a resource of the rest of the system. -/
def sysOf (β : Bound Ordinal.{2}) (d : Label Ordinal.{2} B GF U → iProp B GF)
    (Rest : SysT B GF Expr State) : SysT B GF Expr State :=
  fun n σ tp => iprop(regState β d ∗ Rest n σ tp)

/-- Under `.rank b`, at a decoder that fits below `b`, the running system fits under the bound
when the rest does. -/
theorem fitsUnder_sysOf {b : Ordinal.{2}} [DecBelow d b] (hb : Rank.zero < b)
    (hP : LProgramRank B GF Expr State Event Val b) {Rest : SysT B GF Expr State}
    (hRest : ∀ n σ tp, Fits b (Rest n σ tp)) (n : Nat) (σ : State) (tp : ThreadPool Expr) :
    FitsUnder (.rank b) (sysOf (.rank b) d Rest n σ tp) :=
  fitsUnder_rank_iff.2 ((fits_regState hb hP).sep (hRest n σ tp))

section Certification
variable {Rest : SysT B GF Expr State} {s : Ordinal.{0}} {R : iProp B GF}
  {h : List (HistEntry Expr State Event)} {n : Nat} {σ : State} {tp : ThreadPool Expr}
  {g : List MEvent} {v : Nat} {Ω : Obligations} {W : Witnesses}
  {FW : FairWitMap (Idx × FairWitness)} {τf : Nat → EventCfg Expr State Event}
  {sched : Nat → ThreadId} {γ : Nat → ThreadId → Nat} {δ : Idx → Nat → Nat}

/-- A registered record is an interpretation of its entry: the running system gives it. -/
theorem sysOf_record {s' : Ordinal.{0}} {G : TrProp (EventCfg Expr State Event)} {j p : Nat} :
    regIdx j p (.record s' G) ∗ sysOf β d Rest n σ tp ⊢
      sysOf β d Rest n σ tp ∗ record β d s' G p := by
  unfold sysOf regState regStateWith
  iintro ⟨#Hj, ⟨%l, Ha, #Hl⟩, HR⟩
  ihave %hl := regAuth_idx_lookup l j p _ $$ Ha Hj
  have hlk : regEntries (regEntryInterp β d) l ⊢ record β d s' G p := by
    unfold regEntries
    exact (BigSepL.bigSepL_lookup (Φ := fun _ pe => iprop((∃ st : HistEntry Expr State Event,
      (histEvent pe.1 st : iProp B GF)) ∗ regEntryInterp β d pe.1 pe.2))
      hl).trans sep_elim_right
  ihave #Rec := hlk $$ Hl
  iframe Rec HR
  iexists l
  iframe Ha Hl

theorem reads_sysOf (s : Ordinal.{0}) : ⊢ reads β d s (sysOf β d Rest) := by
  unfold reads readsWith
  iintro !> %n %σ %tp %j %p %s' %hs %G #Hj HS
  iapply sysOf_record
  iframe Hj HS

/-- A record below `s`, read off a hypothetical step of the system at `n`, with the resources
kept. -/
theorem record_elim_sysOf (hSys : ∀ n σ tp, FitsUnder β (sysOf β d Rest n σ tp))
    (IH : ∀ s' < s, ⊢ sysStep β d s' (sysOf β d Rest))
    (hr : FairRunAt τf sched γ δ h n Ω W FW) (hR : R ⊢ sysOf β d Rest n σ tp) {s' : Ordinal.{0}}
    (hs' : s' < s) {G : TrProp (EventCfg Expr State Event)} :
    record β d s' G n ∗ historyInterp h n σ tp ∗
      modelInterp g v Ω W FW n tp.length (Cfg.Crashed (tp, σ)) ∗ R ⊢
    fupd β d ⊤ ⊤ iprop(⌜G ⟨n, τf⟩⌝ ∗ historyInterp h n σ tp ∗
      modelInterp g v Ω W FW n tp.length (Cfg.Crashed (tp, σ)) ∗ R) := by
  iintro ⟨#Rec, HS⟩
  iapply fupd_pure_keep
  iframe HS
  iintro ⟨HI, MI, HR⟩
  ihave #ST := IH s' hs'
  ihave #RD := reads_sysOf (β := β) (d := d) (Rest := Rest) s'
  ihave HS := hR $$ HR
  iapply record_elim_step (Sys := ⟨sysOf β d Rest, hSys⟩) (Std.le_refl _) hr
    $$ [Rec ST RD HI MI HS]
  iframe Rec ST RD HI MI HS

/-- A record registered at `n` below `s`, read off a hypothetical step of the system at `n`,
with the resources kept. -/
theorem regIdx_record_elim_sysOf (hSys : ∀ n σ tp, FitsUnder β (sysOf β d Rest n σ tp))
    (IH : ∀ s' < s, ⊢ sysStep β d s' (sysOf β d Rest))
    (hr : FairRunAt τf sched γ δ h n Ω W FW) (hR : R ⊢ sysOf β d Rest n σ tp) {s' : Ordinal.{0}}
    (hs' : s' < s) {G : TrProp (EventCfg Expr State Event)} {j : Nat} :
    regIdx j n (.record s' G) ∗ historyInterp h n σ tp ∗
      modelInterp g v Ω W FW n tp.length (Cfg.Crashed (tp, σ)) ∗ R ⊢
    fupd β d ⊤ ⊤ iprop(⌜G ⟨n, τf⟩⌝ ∗ historyInterp h n σ tp ∗
      modelInterp g v Ω W FW n tp.length (Cfg.Crashed (tp, σ)) ∗ R) := by
  iintro ⟨#Hj, HS⟩
  iapply fupd_pure_keep
  iframe HS
  iintro ⟨HI, MI, HR⟩
  ihave #ST := IH s' hs'
  ihave #RD := reads_sysOf (β := β) (d := d) (Rest := Rest) s'
  ihave HS := hR $$ HR
  ihave ⟨HS, #Rec⟩ := sysOf_record $$ [Hj HS]
  · iframe Hj HS
  iapply record_elim_step (Sys := ⟨sysOf β d Rest, hSys⟩) (Std.le_refl _) hr
    $$ [Rec ST RD HI MI HS]
  iframe Rec ST RD HI MI HS

/-- The certificate of one registered entry at level `s`, from its interpretation, with the
resources kept. The invariant of an always or an until is opened at its label, which the entry
holds under the bound. -/
theorem cert_of_entry (hSys : ∀ n σ tp, FitsUnder β (sysOf β d Rest n σ tp))
    (IH : ∀ s' < s, ⊢ sysStep β d s' (sysOf β d Rest))
    (hr : FairRunAt τf sched γ δ h n Ω W FW) (hR : R ⊢ sysOf β d Rest n σ tp) (p : Nat)
    (e : RegEntry (EventCfg Expr State Event)) :
    regEntryInterp β d p e ⊢ historyInterp h n σ tp ∗
      modelInterp g v Ω W FW n tp.length (Cfg.Crashed (tp, σ)) ∗ R -∗
    fupd β d ⊤ ⊤ iprop(cert s n τf e ∗ historyInterp h n σ tp ∗
      modelInterp g v Ω W FW n tp.length (Cfg.Crashed (tp, σ)) ∗ R) := by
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
      iintro ⟨%c, %hc, #Hinv, #HG⟩ ⟨HI, MI, HR⟩
      haveI := hc
      imod invAt_acc_label c (NSet.subset_univ _) $$ Hinv with ⟨HP, Hclose⟩
      ihave ⟨#Hrec, HI, MI, HP⟩ := guarAt_elim_keep s' (d c) G h n σ tp g v Ω W FW tp.length
        (Cfg.Crashed (tp, σ)) $$ HG [HI MI HP]
      · iframe HI MI HP
      imod Hclose $$ HP with -
      imod record_elim_sysOf hSys IH hr hR hs' $$ [Hrec HI MI HR] with ⟨%hG, HS⟩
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
      iintro ⟨%c, %c₁, %⟨hc, -, hcd⟩, #Hinv, #HG⟩ ⟨HI, MI, HR⟩
      haveI := hc
      imod invAt_acc_label c (NSet.subset_univ _) $$ Hinv with ⟨Var, Hclose⟩
      rw [hcd]
      icases (OSat.variant_unfold k _ _ _).1 $$ Var with (⟨A, HP⟩ | ⟨#D, #Hd⟩)
      · ihave ⟨#Hrec, HI, MI, HP⟩ := guarAt_elim_keep s' (d c₁) G₁ h n σ tp g v Ω W FW
          tp.length (Cfg.Crashed (tp, σ)) $$ HG [HI MI HP]
        · iframe HI MI HP
        imod Hclose $$ [A HP] with -
        · iapply (OSat.variant_unfold k _ _ _).2
          ileft
          iframe A HP
        imod record_elim_sysOf hSys IH hr hR hs' $$ [Hrec HI MI HR] with ⟨%hG, HS⟩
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
        · iapply (OSat.variant_unfold k _ _ _).2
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
          imod regIdx_record_elim_sysOf hSys IH hr hR hs' $$ [Hj HI MI HR] with ⟨%hG, HS⟩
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
theorem certify_entries (hSys : ∀ n σ tp, FitsUnder β (sysOf β d Rest n σ tp))
    (IH : ∀ s' < s, ⊢ sysStep β d s' (sysOf β d Rest))
    (hr : FairRunAt τf sched γ δ h n Ω W FW) (hR : R ⊢ sysOf β d Rest n σ tp)
    (l : List (Nat × RegEntry (EventCfg Expr State Event))) :
    regEntries (regEntryInterp β d) l ⊢ historyInterp h n σ tp ∗
      modelInterp g v Ω W FW n tp.length (Cfg.Crashed (tp, σ)) ∗ R -∗
    fupd β d ⊤ ⊤ iprop(([∗list] pe ∈ l, cert s n τf pe.2) ∗ historyInterp h n σ tp ∗
      modelInterp g v Ω W FW n tp.length (Cfg.Crashed (tp, σ)) ∗ R) := by
  induction l with
  | nil =>
    iintro - HS
    imodintro
    iframe HS
    iapply BigSepL.bigSepL_nil.mpr
    iempintro
  | cons pe l ih =>
    have hcons : regEntries (regEntryInterp β d) (pe :: l) ⊢
        iprop(((∃ st : HistEntry Expr State Event, (histEvent pe.1 st : iProp B GF)) ∗
            regEntryInterp β d pe.1 pe.2) ∗
          regEntries (regEntryInterp β d) l) := by
      unfold regEntries
      exact BigSepL.bigSepL_cons.mp
    iintro #Hl HS
    icases hcons $$ Hl with ⟨⟨-, #Hd⟩, #Hl'⟩
    imod cert_of_entry hSys IH hr hR pe.1 pe.2 $$ Hd HS with ⟨#C, HS⟩
    imod ih $$ Hl' HS with ⟨#Cs, HS⟩
    imodintro
    iframe HS
    iapply BigSepL.bigSepL_cons.mpr
    iframe C Cs

/-- The check at `n` at level `s`: the marker of `n` appended to the registry, and the bundle of
the check. -/
theorem reg_check (hSys : ∀ n σ tp, FitsUnder β (sysOf β d Rest n σ tp))
    (IH : ∀ s' < s, ⊢ sysStep β d s' (sysOf β d Rest))
    (hr : FairRunAt τf sched γ δ h n Ω W FW) :
    historyInterp h n σ tp ∗ modelInterp g v Ω W FW n tp.length (Cfg.Crashed (tp, σ)) ∗
      sysOf β d Rest n σ tp ⊢
    fupd β d ⊤ ⊤ iprop(∃ l, bundle s l n τf ∗ historyInterp h n σ tp ∗
      modelInterp g v Ω W FW n tp.length (Cfg.Crashed (tp, σ)) ∗ sysOf β d Rest n σ tp) := by
  iintro ⟨HI, MI, HS⟩
  unfold sysOf regState regStateWith
  icases HS with ⟨⟨%l, Ha, #Hl⟩, HR⟩
  have hR : iprop(regAuth l ∗ regEntries (regEntryInterp β d) l ∗ Rest n σ tp) ⊢
      sysOf β d Rest n σ tp := by
    unfold sysOf regState regStateWith
    iintro ⟨Ha, Hl, HR⟩
    iframe HR
    iexists l
    iframe Ha Hl
  imod certify_entries hSys IH hr hR l $$ Hl [HI MI Ha HR] with ⟨#Cs, HI, MI, Ha, -, HR⟩
  · iframe HI MI Ha Hl HR
  ihave %hb := regEntries_bound (regEntryInterp β d) l h n σ tp $$ Hl HI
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

/-- **The one-step property of the running system**, at every level, by well-founded induction
on the level: the check at level `s` certifies the entries of level below `s` by the one-step
property at their levels. The system fits under the bound, as the records it gives range over the
systems that do. -/
theorem sysStep_sysOf (hSys : ∀ n σ tp, FitsUnder β (sysOf β d Rest n σ tp))
    (hstep : ⊢ physStep β d (sysOf β d Rest)) (s : Ordinal.{0}) :
    ⊢ sysStep β d s (sysOf β d Rest) := by
  refine Ordinal.lt_wf.induction (C := fun s => ⊢ sysStep β d s (sysOf β d Rest)) s ?_
  intro s IH
  ihave #ST := hstep
  unfold sysStep
  iintro !> %h %n %σ %tp %g %v %Ω %W %FW %τf %sched %γ %δ %hr HS
  imod reg_check hSys IH hr $$ HS with ⟨%l, #Hb, HS⟩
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

omit [LProgramG B GF Expr State Event Val] [Language Expr State Event Val]
  [Crash Expr State Event Val] [Fairness.Assumptions Idx Expr State] [InvIn GF U] in
/-- The bundle of the check at `n` at a level above `s` certifies an `always` entry of level `s`
registered before `n`. -/
theorem bundle_always_cert {s t : Ordinal.{0}}
    {l : List (Nat × RegEntry (EventCfg Expr State Event))} {n j p : Nat} {N : Namespace}
    {G : TrProp (EventCfg Expr State Event)} {τf : Nat → EventCfg Expr State Event}
    (hst : s < t) (hpn : p < n) :
    bundle t l n τf ∗ regIdx j p (.always s N G) ⊢@{iProp B GF} ⌜G ⟨n, τf⟩⌝ := by
  unfold bundle
  iintro ⟨⟨#Hlb, %hlast, #Cs⟩, #Hj⟩
  icases regIdx_lb_pos j p _ hlast $$ Hlb Hj with %hpos
  rcases hpos with hin | hle
  · have hc : ([∗list] pe ∈ l, cert t n τf pe.2) ⊢@{iProp B GF} ⌜s < t → G ⟨n, τf⟩⌝ :=
      BigSepL.bigSepL_lookup (Φ := fun _ pe => (cert t n τf pe.2 : iProp B GF)) hin
    ihave %hc := hc $$ Cs
    ipureintro
    exact hc hst
  · exfalso
    omega

/-- The loop of `always`, by induction on the number `k` of steps: from any position `m` after
the registration, the system reaches `m + k`, where the check certifies the entry. -/
theorem always_run {Sys : SysT B GF Expr State} {s t : Ordinal.{0}} (hst : s < t) {j p : Nat}
    {N : Namespace} {G : TrProp (EventCfg Expr State Event)} (k : Nat) :
    sysStep β d t Sys ∗ regIdx j p (.always s N G) ⊢
      ∀ (m : Nat) (h : List (HistEntry Expr State Event)) (σ : State) (tp : ThreadPool Expr)
        (g : List MEvent) (v : Nat) (Ω : Obligations) (W : Witnesses)
        (FW : FairWitMap (Idx × FairWitness)) (τf : Nat → EventCfg Expr State Event)
        (sched : Nat → ThreadId) (γ : Nat → ThreadId → Nat) (δ : Idx → Nat → Nat),
        ⌜p < m ∧ FairRunAt τf sched γ δ h m Ω W FW⌝ -∗
        historyInterp h m σ tp ∗ modelInterp g v Ω W FW m tp.length (Cfg.Crashed (tp, σ)) ∗
          Sys m σ tp -∗
        fupd β d ⊤ ⊤ iprop(⌜G ⟨m + k, τf⟩⌝) := by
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
theorem always_record {s t : Ordinal.{0}} (hst : s < t) {j j' p n : Nat} (hpn : p ≤ n)
    {N : Namespace} {G : TrProp (EventCfg Expr State Event)} :
    regIdx j p (.always s N G) ∗ regIdx j' p (.record s G) ⊢ record β d t (□ₜ G) n := by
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
      iapply record_elim_le (Sys := Sys) (Ordinal.le_of_lt hst) hr hs
        $$ [R ST RD Hb HI MI HS]
      iframe R ST RD Hb HI MI HS
  | succ k =>
    ihave R := always_run hst k $$ [ST Hj]
    · iframe ST Hj
    rw [show n + (k + 1) = n + 1 + k by omega]
    iapply R $$ %(n + 1) %h %σ %tp %g %v %Ω' %W %FW %τf %sched %γ %δ %⟨by omega, hr⟩
      [HI MI HS]
    iframe HI MI HS

/-! ### The guarantee of an always -/

/-- **A registered always guarantees the always of its property** at every level above `s`, the
level of its content. -/
theorem guarAt_alwaysIGuarAt {s t : Ordinal.{0}} {N : Namespace} {c : Label Ordinal.{2} B GF U}
    {G : TrProp (EventCfg Expr State Event)} (hst : s < t) :
    ⊢ guarAt β d t (alwaysIGuarAt s N c G) (□ₜ G) := by
  rw [alwaysIGuarAt_unfold]
  iapply guarAt_intro
  imodintro
  iintro %h %n %σ %tp %m %i %Ω %W %FW %tc %crashed ⟨HI, -, ⟨%j, %j', %r, %st, #Hj, #Hj', #HE, -⟩⟩
  icases historyInterp_histEvent_lookup h n σ tp r st $$ [HI HE] with %hr
  · iframe HI HE
  icases historyInterp_wf h n σ tp $$ HI with %⟨hlen, -⟩
  have hrn : r ≤ n := by
    have := (List.getElem?_eq_some_iff.mp hr).1
    omega
  iapply always_record hst hrn
  iframe Hj Hj'

/-! ### The until loop -/

omit [LProgramG B GF Expr State Event Val] [Language Expr State Event Val]
  [Crash Expr State Event Val] [Fairness.Assumptions Idx Expr State] [InvIn GF U] in
/-- The bundle of the check at `n` at a level above `s` certifies the left or the right property
of an `until` entry of level `s` registered before `n`, whose obligation is assigned at `n`. -/
theorem bundle_until_cert {s t : Ordinal.{0}}
    {l : List (Nat × RegEntry (EventCfg Expr State Event))} {n j p : Nat} {N : Namespace}
    {k : OblId} {G₁ G₂ : TrProp (EventCfg Expr State Event)}
    {τf : Nat → EventCfg Expr State Event} {v : Nat} {Ω : Obligations} {fu : Fuel} {o : ThreadId}
    (hst : s < t) (hpn : p < n) :
    bundle t l n τf ∗ regIdx j p (.until s N k G₁ G₂) ∗
      eventObl v (n, Ω) k (.assigned fu o) ⊢@{iProp B GF}
      ⌜G₁ ⟨n, τf⟩ ∨ G₂ ⟨n, τf⟩⌝ := by
  unfold bundle
  iintro ⟨⟨#Hlb, %hlast, #Cs⟩, #Hj, #EA⟩
  icases regIdx_lb_pos j p _ hlast $$ Hlb Hj with %hpos
  rcases hpos with hin | hle
  · have hc : ([∗list] pe ∈ l, cert t n τf pe.2) ⊢@{iProp B GF}
        iprop(⌜s < t → G₁ ⟨n, τf⟩ ∨ G₂ ⟨n, τf⟩⌝ ∨
          ∃ (n' i' : Nat) (Ω' : Obligations), ⌜n' < n⌝ ∗ eventObl i' (n', Ω') k .discharged) :=
      BigSepL.bigSepL_lookup (Φ := fun _ pe => (cert t n τf pe.2 : iProp B GF)) hin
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
theorem until_run_discharged {Sys : FitSys β} {s t : Ordinal.{0}} (hst : s < t)
    {N : Namespace} {k : OblId} {P : iProp B GF} {G₁ G₂ : TrProp (EventCfg Expr State Event)}
    {c : Label Ordinal.{2} B GF U} [RankIn c.1 β]
    (hc : d c = Obl.content k P (untilDischarged s k G₂))
    {l : List (Nat × RegEntry (EventCfg Expr State Event))} {m v : Nat}
    {Ω Ω₀ Ω' : Obligations} {fu : Fuel} {o : ThreadId} {h : List (HistEntry Expr State Event)}
    {σ : State} {tp : ThreadPool Expr} {g : List MEvent} {v' : Nat} {W : Witnesses}
    {FW : FairWitMap (Idx × FairWitness)} {τf : Nat → EventCfg Expr State Event}
    {sched : Nat → ThreadId} {γ : Nat → ThreadId → Nat} {δ : Idx → Nat → Nat}
    (hs : OblStep γ m Ω₀ Ω') (hr : FairRunAt τf sched γ δ h (m + 1) Ω' W FW)
    (hd : get? Ω' k = some .discharged) (hG₁ : G₁ ⟨m, τf⟩) :
    sysStep β d t Sys.1 ∗ reads β d t Sys.1 ∗ (OSat.elem k ∗ invAt ↑N c.1 c.2) ∗
      eventObl v (m, Ω) k (.assigned fu o) ∗ bundle t l m τf ∗ historyInterp h (m + 1) σ tp ∗
      modelInterp g v' Ω' W FW (m + 1) tp.length (Cfg.Crashed (tp, σ)) ∗ Sys.1 (m + 1) σ tp ⊢
    fupd β d ⊤ ⊤ iprop(⌜(G₁ Uₜ G₂) ⟨m, τf⟩⌝) := by
  iintro ⟨#ST, #RD, #OI, #EA, #Hb, HI, MI, HS⟩
  imod untilIGuarPers_inv_acc hc (NSet.subset_univ _) $$ OI with ⟨Var, Hclose⟩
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
      ihave H := record_elim_le (Sys := Sys) (Ordinal.le_of_lt hst) hr hs
        $$ [Rec ST RD Hb HI MI HS]
      · iframe Rec ST RD Hb HI MI HS
      iapply fupd_mono (pure_mono (TrProp.until_now (R := G₁) _)) $$ H
    · subst heq
      ihave H := record_elim_step (Sys := Sys) (Ordinal.le_of_lt hst) hr
        $$ [Rec ST RD HI MI HS]
      · iframe Rec ST RD HI MI HS
      iapply fupd_mono (pure_mono fun hG₂ => TrProp.until_next hG₁ (TrProp.until_now _ hG₂))
        $$ H

/-- The loop of `until`, by well-founded induction on the measure `w` of the obligation `k`,
assigned at a position `m` after the registration: the check at `m` certifies `G₁` or `G₂`
there; if the step from `m` discharges `k`, the record of `G₂` registered at the discharge, at
`m` or at `m + 1`, is read off the run; otherwise the measure dropped. -/
theorem until_run {Sys : FitSys β} {s t : Ordinal.{0}} (hst : s < t)
    {j p : Nat} {N : Namespace} {k : OblId} {P : iProp B GF}
    {G₁ G₂ : TrProp (EventCfg Expr State Event)} {c : Label Ordinal.{2} B GF U} [RankIn c.1 β]
    (hc : d c = Obl.content k P (untilDischarged s k G₂)) (w : Fuel) :
    sysStep β d t Sys.1 ∗ reads β d t Sys.1 ∗ regIdx j p (.until s N k G₁ G₂) ∗
      (OSat.elem k ∗ invAt ↑N c.1 c.2) ⊢
      ∀ (m : Nat) (h : List (HistEntry Expr State Event)) (σ : State) (tp : ThreadPool Expr)
        (g : List MEvent) (v : Nat) (Ω : Obligations) (W : Witnesses)
        (FW : FairWitMap (Idx × FairWitness)) (τf : Nat → EventCfg Expr State Event)
        (sched : Nat → ThreadId) (γ : Nat → ThreadId → Nat) (δ : Idx → Nat → Nat) (fu : Fuel)
        (o : ThreadId),
        ⌜p < m ∧ FairRunAt τf sched γ δ h m Ω W FW ∧ get? Ω k = some (.assigned fu o) ∧
          fairMeasure (γ m) o fu = w⌝ -∗
        historyInterp h m σ tp ∗ modelInterp g v Ω W FW m tp.length (Cfg.Crashed (tp, σ)) ∗
          Sys.1 m σ tp -∗
        fupd β d ⊤ ⊤ iprop(⌜(G₁ Uₜ G₂) ⟨m, τf⟩⌝) := by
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
  · iapply until_run_discharged (Sys := Sys) hst hc hs hr' hd hG₁ $$ [ST RD OI EA Hb HI MI HS]
    iframe ST RD OI EA Hb HI MI HS
  · ihave IH := ih _ (hw ▸ hlt) $$ [ST RD Hj OI]
    · iframe ST RD Hj OI
    ihave H := IH $$ %(m + 1) %(h ++ [(σ', tp', es')]) %σ' %tp' %g' %v' %Ω' %W' %FW' %τf %sched
      %γ %δ %fu' %o' %⟨by omega, hr', hk', rfl⟩ [HI MI HS]
    · iframe HI MI HS
    iapply fupd_mono (pure_mono (TrProp.until_next hG₁)) $$ H

/-- The record of `G₁ Uₜ G₂` at a position `n` from the registration on at which `k` is
assigned, at a level above the level of the entry. -/
theorem until_record {s t : Ordinal.{0}} (hst : s < t) {j j' p n : Nat}
    (hpn : p ≤ n) {N : Namespace} {k : OblId} {P : iProp B GF}
    {G₁ G₂ : TrProp (EventCfg Expr State Event)} {c : Label Ordinal.{2} B GF U} [RankIn c.1 β]
    (hc : d c = Obl.content k P (untilDischarged s k G₂)) {v : Nat} {Ω : Obligations} {fu : Fuel}
    {o : ThreadId} :
    regIdx j p (.until s N k G₁ G₂) ∗ regIdx j' p (.record s G₁) ∗
      (OSat.elem k ∗ invAt ↑N c.1 c.2) ∗ eventObl v (n, Ω) k (.assigned fu o) ⊢
      record β d t (G₁ Uₜ G₂) n := by
  rw [record_unfold]
  iintro ⟨#Hj, #Hj', #OI, #EA⟩ !> %Sys %l %h %g %v' %Ω₀ %Ω' %W %FW %τf %sched %γ %δ %σ %tp #ST
    #RD %⟨hs, hr⟩ #Hb HS
  ihave H₁ : fupd β d ⊤ ⊤ iprop(⌜G₁ ⟨n, τf⟩ ∨ G₂ ⟨n, τf⟩⌝ ∗ historyInterp h (n + 1) σ tp ∗
      modelInterp g v' Ω' W FW (n + 1) tp.length (Cfg.Crashed (tp, σ)) ∗ Sys.1 (n + 1) σ tp)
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
      iapply record_elim_le (Sys := Sys) (Ordinal.le_of_lt hst) hr hs
        $$ [R ST RD Hb HI MI HS]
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
    ihave R := until_run (Sys := Sys) hst hc (fairMeasure (γ (n + 1)) o' fu') $$ [ST RD Hj OI]
    · iframe ST RD Hj OI
    ihave H := R $$ %(n + 1) %h %σ %tp %g %v' %Ω' %W %FW %τf %sched %γ %δ %fu' %o'
      %⟨by omega, hr, hx, rfl⟩ [HI MI HS]
    · iframe HI MI HS
    iapply fupd_mono (pure_mono (TrProp.until_next hG₁)) $$ H
  | discharged =>
    iapply until_run_discharged (Sys := Sys) hst hc hs hr hx hG₁ $$ [ST RD OI EA Hb HI MI HS]
    iframe ST RD OI EA Hb HI MI HS

/-! ### The guarantees of an until and of a done until -/

/-- **A registered until guarantees the until of its properties** at every level above its own.
-/
theorem guarAt_untilIGuar {s t : Ordinal.{0}} {N : Namespace} {k : OblId} {q : Qp}
    {P : iProp B GF} {G₁ G₂ : TrProp (EventCfg Expr State Event)}
    {c : Label Ordinal.{2} B GF U} [RankIn c.1 β]
    (hc : d c = Obl.content k P (untilDischarged s k G₂)) (hst : s < t) :
    ⊢ guarAt β d t (untilIGuar s N k q c G₁ G₂) (G₁ Uₜ G₂) := by
  rw [untilIGuar_unfold]
  unfold untilIGuarPers
  iapply guarAt_intro
  imodintro
  iintro %h %n %σ %tp %m %i %Ω %W %FW %tc %crashed ⟨HI, MI, Oa,
    %j, %j', %p, %st, %v, %Ω₁, %fu₁, %o₁, #Hj, #Hj', #HE, #EK, #Hinv, -⟩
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
  iapply until_record hst hpn hc
  iframe Hj Hj' EK Hinv EA

/-- **A done until guarantees the until of any left property** at every level from that of the
guarantee of its right formula. -/
theorem guarAt_untilIDoneGuar {s t : Ordinal.{0}} {k : OblId} {Q : iProp B GF}
    {G₂ : TrProp (EventCfg Expr State Event)} (hst : s ≤ t)
    (G₁ : TrProp (EventCfg Expr State Event)) :
    guarAt β d s Q G₂ ⊢ guarAt β d t (untilIDoneGuar k Q) (G₁ Uₜ G₂) :=
  guarAt_until_now.trans <| (guarAt_mono_level hst).trans <|
    guarAt_of_entails (untilIDoneGuar_elim.trans sep_elim_left)

end Loops

end Lantana

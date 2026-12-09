/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.Trace.TemporalFormula

/-! # The run: certification of the registry, and the loops that read the formulas off a run

The running system `sysOf Rest` has the one-step property at every rank (`sysStep_sysOf`, by
induction on ranks through the check `reg_check`); a registered `alwaysI` or `untilI` is read off
a run by an induction on positions (`always_run`) or on the measure of its obligation
(`until_run`), whence the guarantees of the formulas (`guar_alwaysIGuar`, `guar_untilIGuar`).
See `docs/trace-without-step-indexing.md`, §4–§6.
-/

@[expose] public noncomputable section

namespace Lantana

open Iris Iris.BI Iris.ProofMode NoStepIndex
open Iris.ProgramLogic (Language)
open Lantana.Model
open Iris.Std LawfulPartialMap
open scoped Lantana.TrProp

variable {Expr State Event Val : Type} {GF : WorldSig} [Language Expr State Event Val]
variable [Crash Expr State Event Val] {Idx : Type} [M : ModelGS Idx GF]
  [TemporalGS Expr State Event GF] [StateInterp Expr State Event GF]
  [Fairness.Assumptions Idx Expr State]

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

/-- The running system: the registry state and the resource `Rest`. -/
def sysOf (Rest : SysT Expr State GF) : SysT Expr State GF :=
  fun n σ tp => iprop(regState (Expr := Expr) (State := State) ∗ Rest n σ tp)

section Certification
variable {Rest : SysT Expr State GF} {s : GF.I} {R : IProp GF}
  {h : List (HistEntry Expr State Event)} {n : Nat} {σ : State} {tp : ThreadPool Expr}
  {g : List MEvent} {v : Nat} {Ω : Obligations} {W : Witnesses}
  {FW : FairWitMap (Idx × FairWitness)} {τf : Nat → EventCfg Expr State Event}
  {sched : Nat → ThreadId} {γ : Nat → ThreadId → Nat} {δ : Idx → Nat → Nat}

/-- A record of a rank below `s`, read off a hypothetical step of the system at `n`, with the
resources kept. -/
theorem recordAt_elim_sysOf (IH : ∀ s' < s, ⊢ sysStep s' (sysOf Rest))
    (hr : FairRunAt τf sched γ δ h n Ω W FW) (hR : R ⊢ sysOf Rest n σ tp) {s' : GF.I}
    (hs' : s' < s) {G : TrProp (EventCfg Expr State Event)} :
    recordAt s' G n ∗ historyInterp h n σ tp ∗
      modelInterp g v Ω W FW n tp.length (Cfg.Crashed (tp, σ)) ∗ R ⊢
    |={⊤}=> ⌜G ⟨n, τf⟩⌝ ∗ historyInterp h n σ tp ∗
      modelInterp g v Ω W FW n tp.length (Cfg.Crashed (tp, σ)) ∗ R := by
  iintro ⟨#Hrec, HS⟩
  iapply fupd_pure_keep
  iframe HS
  iintro ⟨HI, MI, HR⟩
  ihave #ST := IH s' hs'
  ihave #Rec := recordAt_elim $$ Hrec
  ihave HS := hR $$ HR
  iapply record_elim_step Rank.le_rfl hr $$ [Rec ST HI MI HS]
  iframe Rec ST HI MI HS

variable [FullDomain GF]

/-- The certificate of one registered entry at rank `s`, from its interpretation, with the
resources kept. -/
theorem cert_of_entry (IH : ∀ s' < s, ⊢ sysStep s' (sysOf Rest))
    (hr : FairRunAt τf sched γ δ h n Ω W FW) (hR : R ⊢ sysOf Rest n σ tp)
    (e : RegEntry GF.I (EventCfg Expr State Event)) :
    regEntryInterp (Expr := Expr) (State := State) e ⊢ historyInterp h n σ tp ∗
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
  | always s' N G =>
    by_cases hs' : s' < s
    · unfold regEntryInterp
      iintro ⟨%P, #Hinv, #HG⟩ ⟨HI, MI, HR⟩
      imod inv_acc (E := ⊤) CoPset.subseteq_top $$ Hinv with ⟨HP, Hclose⟩
      ihave ⟨#Hrec, HI, MI, HP⟩ := guar_elim_keep P.1 G h n σ tp g v Ω W FW tp.length
        (Cfg.Crashed (tp, σ)) $$ HG [HI MI HP]
      · iframe HI MI HP
      imod Hclose $$ HP with -
      imod recordAt_elim_sysOf IH hr hR hs' $$ [Hrec HI MI HR] with ⟨%hG, HS⟩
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
      iintro ⟨%P, #OI, #HG⟩ ⟨HI, MI, HR⟩
      imod Obl.inv_acc ⊤ N k P.1 _ CoPset.subseteq_top $$ OI with ⟨Var, Hclose⟩
      icases (Obl.variant_unfold k P.1 _).1 $$ Var with (⟨A, HP⟩ | ⟨#D, #Hd⟩)
      · ihave ⟨#Hrec, HI, MI, HP⟩ := guar_elim_keep P.1 G₁ h n σ tp g v Ω W FW tp.length
          (Cfg.Crashed (tp, σ)) $$ HG [HI MI HP]
        · iframe HI MI HP
        imod Hclose $$ [A HP] with -
        · iapply (Obl.variant_unfold k P.1 _).2
          ileft
          iframe A HP
        imod recordAt_elim_sysOf IH hr hR hs' $$ [Hrec HI MI HR] with ⟨%hG, HS⟩
        · iframe Hrec HI MI HR
        imodintro
        iframe HS
        unfold cert
        ileft
        ipureintro
        exact fun _ => .inl hG
      · iunfold untilDischarged at Hd
        icases Hd with ⟨%n', %i', %Ω', #EF, #R₂⟩
        icases modelInterp_eventObl_lookup g v Ω W FW n tp.length (Cfg.Crashed (tp, σ)) i'
          (n', Ω') k .discharged $$ [MI EF] with %⟨-, -, -, hn', -⟩
        · iframe MI EF
        imod Hclose $$ [] with -
        · iapply (Obl.variant_unfold k P.1 _).2
          iright
          iframe D
          iunfold untilDischarged
          iexists n', i', Ω'
          iframe EF R₂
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
          imod recordAt_elim_sysOf IH hr hR hs' $$ [R₂ HI MI HR] with ⟨%hG, HS⟩
          · iframe R₂ HI MI HR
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

/-- The certificates of the entries `l` at rank `s`, with the resources kept. -/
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
        iprop(((∃ st : HistEntry Expr State Event, histEvent (GF := GF) pe.1 st) ∗
            regEntryInterp (Expr := Expr) (State := State) pe.2) ∗
          regEntries (regEntryInterp (Expr := Expr) (State := State)) l) := by
      unfold regEntries
      exact BigSepL.bigSepL_cons.mp
    iintro #Hl HS
    icases hcons $$ Hl with ⟨⟨-, #Hd⟩, #Hl'⟩
    imod cert_of_entry IH hr hR pe.2 $$ Hd HS with ⟨#C, HS⟩
    imod ih $$ Hl' HS with ⟨#Cs, HS⟩
    imodintro
    iframe HS
    iapply BigSepL.bigSepL_cons.mpr
    iframe C Cs

/-- The check at `n` at rank `s`: the marker of `n` appended to the registry, and the bundle of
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

end Lantana

/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NoStepIndex.Pilot.Always

/-! # The one-step property of a running system, by induction on ranks

The system `sys Rest n Ω := Rest n Ω ∗ regInterp n`, with a physical step of its own
(`physStep`), has the one-step property at every rank (`sysStep_sys`). The check at rank `s`
certifies an entry of rank `s' < s` by opening its invariant, applying its guarantee, and reading
the record of rank `s'` off a step of the same system at rank `s'` (`cert_entry`); an `until` entry
whose obligation is discharged certifies nothing. The induction is on `Rank.lt_wf`. See
`docs/trace-without-step-indexing.md`, §5. -/

@[expose] public noncomputable section

namespace NoStepIndex
open Iris Iris.BI Iris.ProofMode

universe u v

variable {I : Type u} [Rank I] {B : Type u} [UCMRA B] {U : Type u → Type u} {C : Type v}
  {W : Type v} [MeasureOrder W] [TraceG I B U C W] [RunSpec C]

/-- The physical step of a system: from the history, the model state and the system at `n`, the
facts about the obligations across the step, and the history, the model state and the system
after the step along the run. -/
def physStep (Sys : Nat → Obls W → IProp I B U) : IProp I B U :=
  iprop(□ ∀ (h : List C) (n : Nat) (Ω : Obls W) (τf : Nat → C), ⌜RunAt h n τf⌝ -∗
    hist h ∗ oblAuth n Ω ∗ Sys n Ω -∗
    upd iprop(∃ Ω' : Obls W, ⌜OblStep n Ω Ω'⌝ ∗ hist (h ++ [τf (n + 1)]) ∗
      oblAuth (n + 1) Ω' ∗ Sys (n + 1) Ω'))

/-- The running system: a resource `Rest` and the registry. -/
def sys (Rest : Nat → Obls W → IProp I B U) (n : Nat) (Ω : Obls W) : IProp I B U :=
  iprop(Rest n Ω ∗ regInterp (C := C) n)

theorem sys_intro {Rest : Nat → Obls W → IProp I B U} {n : Nat} {Ω : Obls W}
    {l : List (Nat × RegEntry I C)} (hl : RegWf l ∧ ∀ pe ∈ l, pe.1 ≤ n) :
    Rest n Ω ∗ regAuth l ∗ □ (∀ pe, ⌜pe ∈ l⌝ → entryInterp pe.2) ⊢ sys Rest n Ω := by
  unfold sys regInterp
  iintro ⟨HR, Ha, #Hl⟩
  isplitl [HR]
  · iexact HR
  iexists l
  isplitl [Ha]
  · iexact Ha
  isplitr
  · ipureintro; exact hl
  · iexact Hl

theorem sys_elim {Rest : Nat → Obls W → IProp I B U} {n : Nat} {Ω : Obls W} :
    sys Rest n Ω ⊢ ∃ l : List (Nat × RegEntry I C), Rest n Ω ∗ regAuth l ∗
      ⌜RegWf l ∧ ∀ pe ∈ l, pe.1 ≤ n⌝ ∗ □ (∀ pe, ⌜pe ∈ l⌝ → entryInterp pe.2) := by
  unfold sys regInterp
  iintro ⟨HR, %l, Ha, %hl, #Hl⟩
  iexists l
  isplitl [HR]
  · iexact HR
  isplitl [Ha]
  · iexact Ha
  isplitr
  · ipureintro; exact hl
  · iexact Hl

/-- A physical step of `Rest` alone is a step of the system that registers nothing. -/
theorem physStep_sys {Rest : Nat → Obls W → IProp I B U} (hstep : ⊢ physStep Rest) :
    ⊢ physStep (C := C) (sys Rest) := by
  ihave #ST := hstep
  unfold physStep sys
  iintro !> %h %n %Ω %τf %hr ⟨Hh, Ho, HR, HI⟩
  imod ST $$ %h %n %Ω %τf %hr [Hh Ho HR] with ⟨%Ω', %hΩ, Hh, Ho, HR⟩
  · isplitl [Hh]
    · iexact Hh
    isplitl [Ho]
    · iexact Ho
    · iexact HR
  imodintro
  iexists Ω'
  isplitr
  · ipureintro; exact hΩ
  isplitl [Hh]
  · iexact Hh
  isplitl [Ho]
  · iexact Ho
  isplitl [HR]
  · iexact HR
  · iapply regInterp_mono (Nat.le_succ n) $$ HI

section Induction

variable {Rest : Nat → Obls W → IProp I B U} {s : I}

/-- The certificate of one entry at rank `s`, given the one-step property at the ranks below
`s`: a hypothetical run of the system from `n`. -/
theorem cert_entry (IH : ∀ s' < s, ⊢ sysStep s' (sys Rest)) {e : RegEntry I C} {h : List C}
    {n : Nat} {Ω : Obls W} {τf : Nat → C} (hr : RunAt h n τf) :
    entryInterp e ⊢ hist h ∗ oblAuth n Ω ∗ sys Rest n Ω -∗ upd iprop(⌜Cert s n τf Ω e⌝) := by
  cases e with
  | mark =>
    iintro - -
    imodintro
    ipureintro
    trivial
  | always s' N G =>
    by_cases hs' : s' < s
    · rw [entryInterp_always]
      iintro ⟨%P, #Hinv, #Hg⟩ ⟨Hh, Ho, HS⟩
      imod invP_acc (D := TraceG.interp) nspace_subset_univ nspace_subset_univ $$ Hinv
        with ⟨HP, Hclose⟩
      ihave #Hrec := guar_elim hr.2.2 $$ [Hh Ho HP]
      · isplitl []
        · iexact Hg
        isplitl [Hh]
        · iexact Hh
        isplitl [Ho]
        · iexact Ho
        · iexact HP
      imod Hclose $$ HP
      ihave #ST := IH s' hs'
      ihave #R := recordAt_elim $$ Hrec
      ihave H := record_elim_step Rank.le_rfl hr $$ [R ST Hh Ho HS]
      · isplitl []
        · iexact R
        isplitl []
        · iexact ST
        isplitl [Hh]
        · iexact Hh
        isplitl [Ho]
        · iexact Ho
        · iexact HS
      iapply fupd_mono (pure_mono
        (show G ⟨n, τf⟩ → Cert s n τf Ω (.always s' N G) from fun hG _ => hG)) $$ H
    · iintro - -
      imodintro
      ipureintro
      exact fun h => absurd h hs'
  | «until» s' N k G₁ G₂ =>
    by_cases hs' : s' < s
    · rw [entryInterp_until]
      iintro ⟨%P, #Hinv, #Hg⟩ ⟨Hh, Ho, HS⟩
      imod invP_acc (D := TraceG.interp) nspace_subset_univ nspace_subset_univ $$ Hinv
        with ⟨HB, Hclose⟩
      icases untilBody_elim $$ HB with (⟨HA, HP⟩ | ⟨%n', #HD, #HR⟩)
      · ihave #Hrec := guar_elim hr.2.2 $$ [Hh Ho HP]
        · isplitl []
          · iexact Hg
          isplitl [Hh]
          · iexact Hh
          isplitl [Ho]
          · iexact Ho
          · iexact HP
        imod Hclose $$ [HA HP]
        · iapply untilBody_assigned
          isplitl [HA]
          · iexact HA
          · iexact HP
        ihave #ST := IH s' hs'
        ihave #R := recordAt_elim $$ Hrec
        ihave H := record_elim_step Rank.le_rfl hr $$ [R ST Hh Ho HS]
        · isplitl []
          · iexact R
          isplitl []
          · iexact ST
          isplitl [Hh]
          · iexact Hh
          isplitl [Ho]
          · iexact Ho
          · iexact HS
        iapply fupd_mono (pure_mono (show G₁ ⟨n, τf⟩ → Cert s n τf Ω (.until s' N k G₁ G₂)
          from fun hG _ _ => hG)) $$ H
      · ihave %hd := TraceG.oblAuth_dischargedAt n Ω k n' $$ [Ho HD]
        · isplitl [Ho]
          · iexact Ho
          · iexact HD
        imod Hclose $$ []
        · iapply untilBody_discharged
          isplitl []
          · iexact HD
          · iexact HR
        imodintro
        ipureintro
        exact fun _ hu => absurd hd (hu n')
    · iintro - -
      imodintro
      ipureintro
      exact fun h => absurd h hs'

/-- The certificates of all the entries of the registry `l`, with the resources kept. -/
theorem certify (IH : ∀ s' < s, ⊢ sysStep s' (sys Rest)) {l : List (Nat × RegEntry I C)}
    {h : List C} {n : Nat} {Ω : Obls W} {τf : Nat → C} (hr : RunAt h n τf)
    (hl : RegWf l ∧ ∀ pe ∈ l, pe.1 ≤ n) :
    □ (∀ pe, ⌜pe ∈ l⌝ → entryInterp pe.2) ∗ hist h ∗ oblAuth n Ω ∗ Rest n Ω ∗ regAuth l ⊢
      upd iprop(⌜∀ pe ∈ l, Cert s n τf Ω pe.2⌝ ∗ hist h ∗ oblAuth n Ω ∗ Rest n Ω ∗
        regAuth l) := by
  iintro ⟨#Hl, HR⟩
  iapply fupd_pure_forall_keep
  isplitl []
  · iintro %pe ⟨Hh, Ho, HRest, Ha⟩
    by_cases hpe : pe ∈ l
    · ihave E := Hl $$ %pe %hpe
      ihave HS := sys_intro (Ω := Ω) hl $$ [HRest Ha]
      · isplitl [HRest]
        · iexact HRest
        isplitl [Ha]
        · iexact Ha
        · iexact Hl
      ihave H := cert_entry IH (e := pe.2) hr $$ E [Hh Ho HS]
      · isplitl [Hh]
        · iexact Hh
        isplitl [Ho]
        · iexact Ho
        · iexact HS
      iapply fupd_mono (pure_mono fun hc _ => hc) $$ H
    · imodintro
      ipureintro
      exact fun h => absurd h hpe
  · iexact HR

/-- **The one-step property of the running system, at every rank**, by well-founded induction
on the rank: the check at rank `s` certifies the entries of rank below `s` by the one-step
property at their ranks. -/
theorem sysStep_sys (hstep : ⊢ physStep (sys Rest)) (s : I) : ⊢ sysStep s (sys Rest) := by
  refine Rank.lt_wf.induction (C := fun s => ⊢ sysStep (C := C) s (sys Rest)) s ?_
  intro s IH
  ihave #ST := hstep
  unfold sysStep
  iintro !> %h %n %Ω %τf %hr ⟨Hh, Ho, HS⟩
  icases sys_elim $$ HS with ⟨%l, HRest, Ha, %⟨hwf, hle⟩, #Hl⟩
  imod certify IH hr ⟨hwf, hle⟩ $$ [Hh Ho HRest Ha] with ⟨%hc, Hh, Ho, HRest, Ha⟩
  · isplitl []
    · iexact Hl
    isplitl [Hh]
    · iexact Hh
    isplitl [Ho]
    · iexact Ho
    isplitl [HRest]
    · iexact HRest
    · iexact Ha
  imod TraceG.regAuth_snoc l (n, .mark) $$ Ha with Ha
  ihave #Hlb := TraceG.regAuth_lb _ $$ Ha
  have hwf' := regWf_append (e := .mark) hwf hle
  have hle' : ∀ pe ∈ l ++ [(n, .mark)], pe.1 ≤ n := fun pe hpe => by
    rcases List.mem_append.mp hpe with hpe | hpe
    · exact hle pe hpe
    · simp [List.mem_singleton.mp hpe]
  have hc' : ∀ pe ∈ l ++ [(n, .mark)], Cert s n τf Ω pe.2 := fun pe hpe => by
    rcases List.mem_append.mp hpe with hpe | hpe
    · exact hc pe hpe
    · rw [List.mem_singleton.mp hpe]; trivial
  ihave HS := sys_intro (Rest := Rest) (n := n) (Ω := Ω) ⟨hwf', hle'⟩ $$ [HRest Ha]
  · isplitl [HRest]
    · iexact HRest
    isplitl [Ha]
    · iexact Ha
    · iintro !> %pe %hpe
      rcases List.mem_append.mp hpe with hpe | hpe
      · iapply Hl $$ %pe %hpe
      · rw [List.mem_singleton.mp hpe]
        unfold entryInterp
        itrivial
  unfold physStep
  imod ST $$ %h %n %Ω %τf %hr [Hh Ho HS] with ⟨%Ω', %hΩ, Hh, Ho, HS⟩
  · isplitl [Hh]
    · iexact Hh
    isplitl [Ho]
    · iexact Ho
    · iexact HS
  imodintro
  iexists l ++ [(n, .mark)], Ω'
  isplitr
  · ipureintro; exact hΩ
  isplitr
  · unfold bundle
    isplitl
    · iexact Hlb
    · ipureintro
      exact ⟨by simp, hwf', hc'⟩
  isplitl [Hh]
  · iexact Hh
  isplitl [Ho]
  · iexact Ho
  · iexact HS

end Induction

end NoStepIndex

end

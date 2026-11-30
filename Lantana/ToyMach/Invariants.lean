/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.ToyMach.Rules
public import Lantana.ToyMach.World
public import Lantana.ToyMach.EraRegistry
public import Lantana.Trace.TemporalFormulaRules

/-! # ToyMach: the invariants of the safety properties

The other halves of the mirrors, for the proof of the toy's programs.

* One invariant per era (`sendInv`) holds the queue, a quarter of the bytes the era has emitted
  and what the primary has sent: the emitted bytes followed by the queue are what was sent, a
  prefix of `1, 2`.  The primary holds the other half of what it has sent (`sentVar`); the
  link of the era's group holds the other quarter of the bytes emitted.
* One "always" formula per era (`resvAlways`) holds the reservation, which is not the primary's
  (`resvContent`), and reads as that fact while the era is live (`resvSpec`,
  `guar_resvContent`).  The fact is stated the way a proof that opens the invariant has it,
  from the content under a later and hence under `◇` (`resvContent_fact`), and the guarantee
  is the rule for a state fact under `◇` (`guar_state_except0`).
* One global "always" formula (`toyAlways`) holds the events so far, which are well formed, and,
  while an era is open, the records of that era's formula and of its crash registry
  (`toyContent`).  It reads: the events so far are well formed, and the power is off or, at the
  current generation, the reservation's fact and the reading of the era's group hold from here
  on (`toySpec`, `guar_toyContent`).  The reading of the group is stated with its readings
  (`eraReadings`), which mention no ghost state.

The events of the global invariant are those of the state interpretation, so its case and its
generation are the power bit and the generation of the state (`EraBytes.eras_eq`), and the bytes
of its open era are the bytes emitted since the last power event (`EraBytes.openBytes_eq`).  A pop
keeps the events well formed (`EraBytes.pop`).
-/

@[expose] public noncomputable section

namespace Lantana.ToyMach

open Iris Iris.BI Iris.ProofMode
open scoped Lantana.TrSpec

/-! ## The events of the global invariant and of the state interpretation -/

section Events

variable {es : List Event} {g g' : Nat} {p : Bool} {o : Option (List Nat)} {bs : List Nat}

/-- The cases of `Eras`: the last event and the eras before it. -/
theorem Eras.cases_eq (h : Eras es g p) :
    (es = [] ∧ g = 0 ∧ p = false) ∨
      (∃ es₀, es = es₀ ++ [.powerOn] ∧ Eras es₀ g false ∧ p = true) ∨
      (∃ es₀ b, es = es₀ ++ [.byteOut b] ∧ Eras es₀ g true ∧ p = true) ∨
      (∃ es₀ g₀, es = es₀ ++ [.powerOff] ∧ Eras es₀ g₀ true ∧ g = g₀ + 1 ∧ p = false) := by
  cases h with
  | nil => exact .inl ⟨rfl, rfl, rfl⟩
  | powerOn h => exact .inr (.inl ⟨_, rfl, h, rfl⟩)
  | byteOut b h => exact .inr (.inr (.inl ⟨_, b, rfl, h, rfl⟩))
  | powerOff h => exact .inr (.inr (.inr ⟨_, _, rfl, h, rfl, rfl⟩))

/-- Events that are well formed parse as eras in one way: the generation is the number of closed
eras, and the power is on exactly when an era is open. -/
theorem EraBytes.eras_eq (h : EraBytes es g o) (h' : Eras es g' p) : g' = g ∧ p = o.isSome := by
  induction h generalizing g' p with
  | nil =>
    rcases h'.cases_eq with ⟨-, rfl, rfl⟩ | ⟨_, he, -⟩ | ⟨_, _, he, -⟩ | ⟨_, _, he, -⟩
    · exact ⟨rfl, rfl⟩
    all_goals simp at he
  | powerOn _ ih =>
    rcases h'.cases_eq with ⟨he, -⟩ | ⟨_, he, h₀, rfl⟩ | ⟨_, _, he, -⟩ | ⟨_, _, he, -⟩
    · simp at he
    · obtain ⟨rfl, -⟩ := List.append_singleton_inj.mp he
      exact ⟨(ih h₀).1, rfl⟩
    all_goals cases (List.append_singleton_inj.mp he).2
  | byteOut b _ _ ih =>
    rcases h'.cases_eq with ⟨he, -⟩ | ⟨_, he, -⟩ | ⟨_, _, he, h₀, rfl⟩ | ⟨_, _, he, -⟩
    · simp at he
    · cases (List.append_singleton_inj.mp he).2
    · obtain ⟨rfl, -⟩ := List.append_singleton_inj.mp he
      exact ⟨(ih h₀).1, rfl⟩
    · cases (List.append_singleton_inj.mp he).2
  | powerOff _ ih =>
    rcases h'.cases_eq with ⟨he, -⟩ | ⟨_, he, -⟩ | ⟨_, _, he, -⟩ | ⟨_, _, he, h₀, rfl, rfl⟩
    · simp at he
    · cases (List.append_singleton_inj.mp he).2
    · cases (List.append_singleton_inj.mp he).2
    · obtain ⟨rfl, -⟩ := List.append_singleton_inj.mp he
      exact ⟨by rw [(ih h₀).1], rfl⟩

/-- The bytes of the open era are the bytes emitted since the last power event. -/
theorem EraBytes.openBytes_eq (h : EraBytes es g (some bs)) : bs = openBytes es := by
  generalize ho : some bs = o at h
  induction h generalizing bs with
  | nil => cases ho
  | powerOn _ _ =>
    cases ho
    simp
  | byteOut b _ _ ih =>
    cases ho
    rw [openBytes_append_byteOut, ← ih rfl]
  | powerOff _ _ => cases ho

/-- Where the state's events parse to a live era `g`, well-formed events are at generation `g`
with an open era whose bytes are those emitted since the last power event. -/
theorem EraBytes.of_eras_true (h : EraBytes es g' o) (h' : Eras es g true) :
    g' = g ∧ o = some (openBytes es) := by
  obtain ⟨rfl, ho⟩ := h.eras_eq h'
  cases o with
  | none => cases ho
  | some bs => exact ⟨rfl, by rw [h.openBytes_eq]⟩

/-- Where the state's events parse with the power off at generation `g`, well-formed events are
`g` closed eras. -/
theorem EraBytes.of_eras_false (h : EraBytes es g' o) (h' : Eras es g false) :
    g' = g ∧ o = none := by
  obtain ⟨rfl, ho⟩ := h.eras_eq h'
  cases o with
  | none => exact ⟨rfl, rfl⟩
  | some bs => cases ho

/-- A pop keeps the events well formed: the bytes emitted followed by the queue are what was
sent, a prefix of `1, 2`. -/
theorem EraBytes.pop {q sent : List Nat} (h : EraBytes es g (some bs)) (hq : bs ++ q = sent)
    (hs : sent <+: [1, 2]) : EraBytes (es ++ popEvents q) g (some (bs ++ q.take 1)) := by
  cases q with
  | nil => simpa [popEvents] using h
  | cons b q =>
    simp only [popEvents, List.take_succ_cons, List.take_zero]
    refine .byteOut b ?_ h
    rw [← hq] at hs
    exact (List.prefix_append_right_inj bs |>.mpr (List.prefix_cons_inj b |>.mpr
      List.nil_prefix)).trans hs

end Events

variable {GF : BundledGFunctors} [ModelGS Idx GF] [TemporalGS Expr State Event GF] [ToyGS GF]

/-! ## The other halves -/

/-- The namespace of the global invariant on the events. -/
def eventsN : Namespace := toyN.@"events"

/-- The namespace of the eras' invariants on what was sent: era `g`'s is `sendN.@g`. -/
def sendN : Namespace := toyN.@"send"

/-- The namespace of the eras' invariants on the reservation: era `g`'s is `resvN.@g`. -/
def resvN : Namespace := toyN.@"resv"

theorem eventsN_subset : (↑eventsN : CoPset) ⊆ ⊤ := fun _ _ => CoPset.mem_full

theorem sendN_subset (g : Nat) : (↑(sendN.@g) : CoPset) ⊆ ⊤ := fun _ _ => CoPset.mem_full

theorem resvN_subset (g : Nat) : (↑(resvN.@g) : CoPset) ⊆ ⊤ := fun _ _ => CoPset.mem_full

/-- Half of what the primary of an era has sent, at the name `γ`. -/
def sentVar (γ : GName) (bs : List Nat) : IProp GF := γ ↪VAR{.own (1 : Qp).half} bs

omit [ModelGS Idx GF] [TemporalGS Expr State Event GF] in
/-- Two halves of what the primary has sent agree, and update together. -/
theorem sentVar_update (γ : GName) (bs₁ bs₂ bs : List Nat) :
    sentVar (GF := GF) γ bs₁ ⊢ sentVar γ bs₂ ==∗ ⌜bs₁ = bs₂⌝ ∗ sentVar γ bs ∗ sentVar γ bs := by
  unfold sentVar
  iintro H₁ H₂
  ihave %h := ghost_var_agree _ _ _ _ _ $$ H₁ H₂
  imod ghost_var_update_halves bs _ _ _ $$ H₁ H₂ with ⟨H₁, H₂⟩
  imodintro
  iframe H₁ H₂
  ipureintro
  exact h

omit [ModelGS Idx GF] [TemporalGS Expr State Event GF] in
/-- A new ghost variable for what the primary of an era has sent, in halves. -/
theorem sentVar_alloc :
    ⊢@{IProp GF} |==> ∃ γ, sentVar γ [] ∗ sentVar γ [] := by
  imod ghost_var_alloc (GF := GF) ([] : List Nat) with ⟨%γ, H⟩
  imodintro
  iexists γ
  have h := ghost_var_split (GF := GF) γ ([] : List Nat) (1 : Qp).half (1 : Qp).half
  rw [Qp.half_add_half] at h
  unfold sentVar
  iapply h $$ H

/-- The content of an era's invariant on what was sent: the queue, a quarter of the bytes the era
has emitted and what the primary has sent; the emitted bytes followed by the queue are what was
sent, a prefix of `1, 2`. -/
def sendContent (γs : EraNames) (γ : GName) : IProp GF :=
  iprop(∃ q bs sent, queueVar γs q ∗ outShare γs (1 : Qp).half.half bs ∗ sentVar γ sent ∗
    ⌜bs ++ q = sent ∧ sent <+: [1, 2]⌝)

/-- The invariant of era `g` on what was sent. -/
def sendInv (g : Nat) (γs : EraNames) (γ : GName) : IProp GF :=
  inv (sendN.@g) (sendContent γs γ)

instance sendInv_persistent (g : Nat) (γs : EraNames) (γ : GName) :
    Persistent (sendInv (GF := GF) g γs γ) := by
  unfold sendInv
  infer_instance

omit [ModelGS Idx GF] [TemporalGS Expr State Event GF] in
theorem eventsVar_agree (es₁ es₂ : List Event) :
    eventsVar (GF := GF) es₁ ⊢ eventsVar es₂ -∗ ⌜es₁ = es₂⌝ := by
  unfold eventsVar
  iintro H₁ H₂
  iapply ghost_var_agree _ _ _ _ _ $$ H₁ H₂

omit [ModelGS Idx GF] [TemporalGS Expr State Event GF] in
theorem resvVar_agree (γs : EraNames) (r₁ r₂ : Option HartId) :
    resvVar (GF := GF) γs r₁ ⊢ resvVar γs r₂ -∗ ⌜r₁ = r₂⌝ := by
  unfold resvVar
  iintro H₁ H₂
  iapply ghost_var_agree _ _ _ _ _ $$ H₁ H₂

/-! ## The reservation of an era -/

/-- The content of an era's formula on the reservation: the names of the era, and the
reservation, which is not the primary's. -/
def resvContent (g : Nat) (γs : EraNames) : IProp GF :=
  iprop(eraName g γs ∗ ∃ r, resvVar γs r ∗ ⌜r ≠ some HartId.primary⌝)

/-- The reading of an era's formula on the reservation: while era `g` is live, the primary does
not hold the reservation. -/
def resvSpec (g : Nat) : TrSpec Expr State Event GF :=
  TrSpec.state fun σ _ => σ.Live g → σ.m.resv ≠ some .primary

/-- The "always" formula of era `g` on the reservation. -/
def resvAlways (g : Nat) (γs : EraNames) : IProp GF :=
  alwaysIGuar (resvN.@g) (resvContent g γs) (resvSpec g)

instance resvAlways_persistent (g : Nat) (γs : EraNames) :
    Persistent (resvAlways (GF := GF) g γs) := by
  unfold resvAlways
  infer_instance

instance resvContent_timeless (g : Nat) (γs : EraNames) :
    Timeless (resvContent (GF := GF) g γs) := by
  unfold resvContent eraName resvVar
  infer_instance

/-- The reservation's fact, read from the content of its invariant as a proof that opens the
invariant has it, under a later: the names of a live era are those of the state interpretation,
whose half of the reservation agrees with the content's.  The content is timeless, so the fact
holds under `◇`. -/
theorem resvContent_fact (g : Nat) (γs : EraNames) (σ : State) (es : List Event)
    (tp : ThreadPool Expr) :
    stateInterp σ es tp ∗ ▷ resvContent g γs ⊢@{IProp GF}
      ◇ ⌜σ.Live g → σ.m.resv ≠ some .primary⌝ := by
  refine (sep_mono_right (later_except0_only0.trans (except0_mono Timeless.timeless))).trans
    (except0_frame_left.trans (except0_mono ?_))
  rw [stateInterp_eq]
  unfold resvContent
  iintro ⟨⟨%hS, Hm, Hl⟩, #Hn, %r, Hr, %hr⟩
  by_cases hl : σ.Live g
  · icases stateMirrors_live hl $$ Hn Hm with ⟨Hμ, -, -, -⟩
    iunfold eraMirror at Hμ
    icases Hμ with ⟨-, Hr', -⟩
    icases resvVar_agree _ _ _ $$ Hr Hr' with %h
    ipureintro
    intro _
    rw [← h]
    exact hr
  · ipureintro
    exact fun h => absurd h hl

/-- The reservation's content guarantees its reading, a state fact read under `◇`. -/
theorem guar_resvContent (g : Nat) (γs : EraNames) :
    ⊢@{IProp GF} resvContent g γs ⊨ₜ resvSpec g :=
  guar_state_except0 _ _ fun σ es tp =>
    (sep_mono_right later_intro).trans (resvContent_fact g γs σ es tp)

/-! ## The events -/

/-- The content of the global formula: half of the events so far, which are well formed, and,
while an era is open, the records of that era's formula on the reservation and of its crash
registry. -/
def toyContent : IProp GF :=
  iprop(∃ es g, eventsVar es ∗
    (⌜EraBytes es g none⌝ ∨ ∃ bs γs γr, ⌜EraBytes es g (some bs)⌝ ∗ resvAlways g γs ∗
      CrashRegistry.registry (eraSpec g) γr))

/-- The reading of the global formula: the events so far are well formed, and the power is off
or, at the current generation `g`, the reservation's fact of era `g` and the reading of era
`g`'s group hold from here on. -/
def toySpec : TrSpec Expr State Event GF :=
  TrSpec.stateEvents (fun _ es _ => EventsWellFormed es) ∧ₛ
    (TrSpec.state (fun σ _ => σ.pow = false) ∨ₛ
      TrSpec.exists fun g : Nat => TrSpec.state (fun σ _ => σ.gen = g) ∧ₛ □ₛ resvSpec g ∧ₛ
        □ₛ (eraReadings g).spec)

/-- The global "always" formula of the toy. -/
def toyAlways : IProp GF := alwaysIGuar eventsN toyContent toySpec

instance toyAlways_persistent : Persistent (toyAlways (GF := GF)) := by
  unfold toyAlways
  infer_instance

/-- The global content guarantees its reading. -/
theorem guar_toyContent : ⊢@{IProp GF} toyContent ⊨ₜ toySpec := by
  unfold toyContent toySpec
  iapply guar_exists_ghost
  iintro %es
  iapply guar_exists_ghost
  iintro %g
  have h1 : ⊢@{IProp GF} iprop(eventsVar es ∗ (⌜EraBytes es g none⌝ ∨
      ∃ bs γs γr, ⌜EraBytes es g (some bs)⌝ ∗ resvAlways g γs ∗
        CrashRegistry.registry (eraSpec g) γr)) ⊨ₜ
        TrSpec.stateEvents (fun _ es _ => EventsWellFormed es) := by
    refine guar_stateEvents _ _ fun σ es' tp => ?_
    rw [stateInterp_eq]
    iintro ⟨⟨%hS, Hm, Hl⟩, He, H⟩
    iunfold stateMirrors at Hm
    icases Hm with ⟨-, -, He', -⟩
    icases eventsVar_agree _ _ $$ He He' with %h
    subst h
    icases H with (%h | ⟨%bs, %γs, %γr, %h, -⟩)
    · ipureintro
      exact ⟨g, none, h⟩
    · ipureintro
      exact ⟨g, some bs, h⟩
  have h2 : ⊢@{IProp GF} iprop(eventsVar es ∗ ⌜EraBytes es g none⌝) ⊨ₜ
      TrSpec.state (fun σ _ => σ.pow = false) := by
    refine guar_state _ _ fun σ es' tp => ?_
    rw [stateInterp_eq]
    iintro ⟨⟨%hS, Hm, Hl⟩, He, %h⟩
    iunfold stateMirrors at Hm
    icases Hm with ⟨-, -, He', -⟩
    icases eventsVar_agree _ _ $$ He He' with %h'
    subst h'
    ipureintro
    exact (h.eras_eq hS.eras).2
  have h3 : ⊢@{IProp GF} iprop(eventsVar es ∗ ∃ bs γs γr, ⌜EraBytes es g (some bs)⌝ ∗
      resvAlways g γs ∗ CrashRegistry.registry (eraSpec g) γr) ⊨ₜ
      (TrSpec.state (fun σ _ => σ.gen = g) ∧ₛ □ₛ resvSpec g ∧ₛ □ₛ (eraReadings g).spec) := by
    have h3a : ⊢@{IProp GF} iprop(eventsVar es ∗ ∃ bs, ⌜EraBytes es g (some bs)⌝) ⊨ₜ
        TrSpec.state (fun σ _ => σ.gen = g) := by
      refine guar_state _ _ fun σ es' tp => ?_
      rw [stateInterp_eq]
      iintro ⟨⟨%hS, Hm, Hl⟩, He, %bs, %h⟩
      iunfold stateMirrors at Hm
      icases Hm with ⟨-, -, He', -⟩
      icases eventsVar_agree _ _ $$ He He' with %h'
      subst h'
      ipureintro
      exact (h.eras_eq hS.eras).1
    have h3b : ⊢@{IProp GF} iprop(∃ γs, resvAlways g γs) ⊨ₜ □ₛ resvSpec g := by
      iapply guar_exists_ghost
      iintro %γs
      unfold resvAlways
      iapply guar_alwaysIGuar
    have h3c : ⊢@{IProp GF} iprop(∃ γr, CrashRegistry.registry (eraSpec g) γr) ⊨ₜ
        □ₛ (eraReadings g).spec := by
      iapply guar_exists_ghost
      iintro %γr
      exact guar_alwaysIGuar
    iapply guar_mono (P := iprop((eventsVar es ∗ ∃ bs, ⌜EraBytes es g (some bs)⌝) ∧
      ((∃ γs, resvAlways g γs) ∗ ∃ γr, CrashRegistry.registry (eraSpec g) γr)))
    · imodintro
      iintro ⟨He, %bs, %γs, %γr, %h, #Hr, #HR⟩
      isplit
      · iframe He
        iexists bs
        ipureintro
        exact h
      · isplitl
        · iexists γs
          iexact Hr
        · iexists γr
          iexact HR
    iapply guar_and $$ [] []
    · iapply h3a
    · iapply guar_sep $$ [] []
      · iapply h3b
      · iapply h3c
  iapply guar_mono (P := iprop((eventsVar es ∗ (⌜EraBytes es g none⌝ ∨
      ∃ bs γs γr, ⌜EraBytes es g (some bs)⌝ ∗ resvAlways g γs ∗
        CrashRegistry.registry (eraSpec g) γr)) ∧
      ((eventsVar es ∗ ⌜EraBytes es g none⌝) ∨
        (eventsVar es ∗ ∃ bs γs γr, ⌜EraBytes es g (some bs)⌝ ∗ resvAlways g γs ∗
          CrashRegistry.registry (eraSpec g) γr))))
  · imodintro
    iintro ⟨He, H⟩
    isplit
    · iframe He H
    · icases H with (H | H)
      · ileft
        iframe He H
      · iright
        iframe He H
  iapply guar_and $$ [] []
  · iapply h1
  · iapply guar_or $$ [] []
    · iapply h2
    · iapply guar_weaken (G := TrSpec.state (fun σ _ => σ.gen = g) ∧ₛ □ₛ resvSpec g ∧ₛ
          □ₛ (eraReadings g).spec)
        (fun τ => exists_intro (Ψ := fun g' => ((TrSpec.state (Expr := Expr) (GF := GF)
          (fun σ _ => σ.gen = g') ∧ₛ □ₛ resvSpec g' ∧ₛ □ₛ (eraReadings g').spec)).internal τ) g)
      iapply h3

end Lantana.ToyMach

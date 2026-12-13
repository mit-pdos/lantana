/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.ToyMach.BaseLemmas
public import Lantana.Trace.CrashRegistry

/-! # ToyMach: the crash registry of an era

Each era is a group of the crash registry (`eraSpec g`), at the least level: its three threads
are the members and the power thread is the killer.  Its promises (`Promise`) are that the flag
is stored, that the secondary halts and that the device pops, each "or the era is over"; the
lemmas `guarAt_…` give their goals.  The contents of the promises are stored under labels that
the development fixes (`EraLabels_gen`).  A thread holds `eraPromise` of its promise.  The power-on
starts the registry of its era and forks the threads with their promises (`eraRegistry_start`,
`wpPower_on_era`).  The ranks are in `Lantana.ToyMach.Ranks.EraRegistry`.
See `docs/toymach.md`, §7. -/

@[expose] public noncomputable section

namespace Lantana.ToyMach

open Iris Iris.BI Iris.ProofMode Iris.Std
open scoped Lantana.Measure Lantana.TrProp NoStepIndex.Lattice
open Iris.ProgramLogic (toVal Language PrimStep EvContext)
open Iris.ProgramLogic.PrimStep (primStep)

/-! ## The readings -/

/-- Era `g` is live and its stores begin with the reset value and the flag. -/
def FlagStored (g : Nat) (σ : State) : Prop := σ.Live g ∧ [0, 1] <+: σ.m.stores

/-- The namespace of the eras' crash registries: era `g`'s is `eraRegN.@g`. -/
def eraRegN : Namespace := toyN.@"era_reg"

/-- Era `g` is live, and it has emitted more than `m` bytes or its queue is empty. -/
def DevPopped (g m : Nat) (σ : State) (es : List Event) : Prop :=
  σ.Live g ∧ (m < (openBytes es).length ∨ σ.m.queue = [])

/-- The readings of era `g`'s group: the left sides `True`; the goals, the flag stored, the
secondary halted and one more pop of the device, each or the era over; the link, the secondary
halted or its promise registered, and, while the era is live, a promise `devPops` of the bytes
emitted registered; the dead state, the era over. -/
def eraReadings (g : Nat) : CrashRegistry.Readings Expr State Event Promise where
  left _ := ⌜True⌝ₜ
  goal t := match t with
    | .flagStored => TrProp.state fun σ _ => FlagStored g σ ∨ g < σ.gen
    | .secHalts => TrProp.state fun σ tp => SecHalted g tp ∨ g < σ.gen
    | .devPops m => TrProp.stateEvents fun σ es _ => DevPopped g m σ es ∨ g < σ.gen
  linkSpec tags := TrProp.stateEvents fun σ es tp =>
    (SecHalted g tp ∨ ∃ k, get? tags k = some Promise.secHalts) ∧
      (σ.Live g → ∃ k, get? tags k = some (Promise.devPops (openBytes es).length))
  deadSpec := TrProp.state fun σ _ => g < σ.gen

variable {Lv : Type _} [Level Lv] {PROP : Type _} {GS : GSig} {Nm K : Type _}
  [LogicG PROP GS Nm K] [DecGS PROP K] [ModelGS_gen Idx GS] [TemporalGS_gen Expr State Event Lv GS]
  [ToyGS_gen GS] {rh gh : lwp.Hyp_gen Expr Val PROP}

omit [DecGS PROP K] in
/-- The generation is past an era that is over. -/
theorem stateInterp_eraOver {g : Nat} {σ : State} {es : List Event} {tp : ThreadPool Expr} :
    stateInterp σ es tp ∗ eraOver g ⊢@{PROP} ⌜g < σ.gen⌝ := by
  rw [stateInterp_eq]
  iintro ⟨⟨-, Hm, -, -⟩, #Ho⟩
  icases stateMirrors_eraOver $$ Hm Ho with ⟨%h, -⟩
  ipureintro
  exact h

/-! ## The link -/

omit [DecGS PROP K] [ModelGS_gen Idx GS] [TemporalGS_gen Expr State Event Lv GS] in
/-- Half of the bytes emitted in an era is two quarters. -/
theorem outVar_quarters (γs : EraNames) (bs : List Nat) :
    outVar γs bs ⊣⊢@{PROP}
      outShare γs (1 : Qp).half.half bs ∗ outShare γs (1 : Qp).half.half bs := by
  have h := outShare_add (PROP := PROP) γs (1 : Qp).half.half (1 : Qp).half.half bs
  rw [Qp.half_add_half] at h
  exact h

/-- The secondary's part of the link of era `g`: its promise is registered, or it has halted. -/
def secLink (g : Nat) (tags : OblMap Promise) : PROP :=
  iprop(⌜∃ k, get? tags k = some Promise.secHalts⌝ ∨ hartHalted (3 * g + 2) g .secondary)

/-- The device's part of the link of era `g`: a quarter of the bytes the era has emitted, `bs`,
and a promise `devPops` of their count registered. -/
def devLink (g : Nat) (tags : OblMap Promise) : PROP :=
  iprop(∃ γs bs, eraName g γs ∗ outShare γs (1 : Qp).half.half bs ∗
    ⌜∃ k, get? tags k = some (Promise.devPops bs.length)⌝)

omit [DecGS PROP K] in
/-- The secondary's part of the link reads: the secondary has halted or its promise is
registered. -/
theorem secLink_fact {g : Nat} {tags : OblMap Promise} {σ : State} {es : List Event}
    {tp : ThreadPool Expr} :
    stateInterp σ es tp ∗ secLink g tags ⊢@{PROP}
      ⌜SecHalted g tp ∨ ∃ k, get? tags k = some Promise.secHalts⌝ := by
  unfold secLink
  iintro ⟨Hs, %h | #Hh⟩
  · ipureintro
    exact .inr h
  · ihave %h := hartHalted_lookup $$ Hs Hh
    ipureintro
    exact .inl h

omit [DecGS PROP K] in
/-- The device's part of the link reads: while the era is live, a promise `devPops` of the bytes
it has emitted is registered. -/
theorem devLink_fact {g : Nat} {tags : OblMap Promise} {σ : State} {es : List Event}
    {tp : ThreadPool Expr} :
    stateInterp σ es tp ∗ devLink g tags ⊢@{PROP}
      ⌜σ.Live g → ∃ k, get? tags k = some (Promise.devPops (openBytes es).length)⌝ := by
  rw [stateInterp_eq]
  unfold devLink
  iintro ⟨⟨-, Hm, -, -⟩, %γs, %bs, #Hn, Ho, %⟨k, hk⟩⟩
  by_cases hl : σ.Live g
  · icases stateMirrors_live hl $$ Hn Hm with ⟨-, -, Ho', -⟩
    rw [outVar_eq_outShare]
    ihave %h := outShare_agree _ _ _ _ _ $$ Ho' Ho
    ipureintro
    intro _
    exact ⟨k, h ▸ hk⟩
  · ipureintro
    exact fun h => absurd h hl

/-! ## The era's group -/

/-- The content of the promise `k` of era `g` with tag `t`: `True` until the goal of `t`, at the
least level, or the discharge of `k`. -/
abbrev eraPromiseContent (g : Nat) (t : Promise) (k : OblId) : PROP :=
  Obl.content k iprop(True) (untilDischarged (Level.zero : Lv) k ((eraReadings g).goal t))

/-- The labels under which a development stores the contents of the eras' promises: the labels
of the eras' groups, among which a label for the content of each promise. -/
class EraLabels_gen (PROP : Type _) {Lv : outParam (Type _)} [Level Lv] {GS : outParam GSig}
    {Nm K : outParam (Type _)} [LogicG PROP GS Nm K] [DecGS PROP K] [ModelGS_gen Idx GS]
    [TemporalGS_gen Expr State Event Lv GS] where
  /-- The labels of the eras' groups. -/
  labels : K → Prop
  /-- The label of the content of the promise `k` of era `g` with tag `t`. -/
  label : Nat → Promise → OblId → K
  stored : ∀ g t k, Stored (eraPromiseContent (PROP := PROP) g t k) (label g t k)
  label_mem : ∀ g t k, labels (label g t k)

variable [EraLabels_gen PROP]

/-- The group of era `g`, at the least level: tags `Promise`, with the readings `eraReadings g`,
the device's at the layer `0` with the primary's, the secondary's at `1`; the labels of
`EraLabels_gen`; the link, its secondary's part and its device's part; the dead state, the era is
over. -/
def eraSpec (g : Nat) : CrashRegistry.Spec_gen Expr State Event PROP Promise (Level.zero : Lv) where
  toReadings := eraReadings g
  N := eraRegN.@g
  layer t := match t with
    | .flagStored => 0
    | .secHalts => 1
    | .devPops _ => 0
  labels := EraLabels_gen.labels (PROP := PROP)
  link tags := iprop(secLink g tags ∗ devLink g tags)
  guar_link tags := by
    dsimp only [eraReadings]
    refine guarAt_stateEvents _ _ fun σ es tp => ?_
    refine (and_intro ((sep_mono_right sep_elim_left).trans secLink_fact)
      ((sep_mono_right sep_elim_right).trans devLink_fact)).trans ?_
    exact pure_and.1
  dead := eraOver g
  guar_dead := by
    dsimp only [eraReadings]
    exact guarAt_state _ _ fun _ _ _ => stateInterp_eraOver

/-- The labels of an era's group are those of `EraLabels_gen`. -/
theorem eraSpec_labels (g : Nat) :
    (eraSpec (PROP := PROP) g).labels = EraLabels_gen.labels (PROP := PROP) :=
  rfl

/-- The link of an era's group is its secondary's part and its device's part. -/
theorem eraSpec_link_eq (g : Nat) (tags : OblMap Promise) :
    (eraSpec (PROP := PROP) g).link tags = iprop(secLink g tags ∗ devLink g tags) :=
  rfl

/-- The layer of the device's promise. -/
theorem eraSpec_layer_devPops {g m : Nat} : (eraSpec (PROP := PROP) g).layer (.devPops m) = 0 :=
  rfl

/-- The layer of the primary's promise. -/
theorem eraSpec_layer_flagStored {g : Nat} : (eraSpec (PROP := PROP) g).layer .flagStored = 0 :=
  rfl

/-- The layer of the secondary's promise. -/
theorem eraSpec_layer_secHalts {g : Nat} : (eraSpec (PROP := PROP) g).layer .secHalts = 1 :=
  rfl

/-- The dead state of an era's group: the era is over. -/
theorem eraSpec_dead (g : Nat) : (eraSpec (PROP := PROP) g).dead = eraOver g := rfl

/-- Every formula guarantees, at any level, the left reading of a promise of the era. -/
theorem guarAt_eraSpec_left (g : Nat) (t : Promise) (P : PROP) {s : Lv} :
    ⊢ P ⊨ₜ[s] (eraSpec (PROP := PROP) g).left t :=
  guarAt_true

omit [DecGS PROP K] [ModelGS_gen Idx GS] [TemporalGS_gen Expr State Event Lv GS] in
/-- The secondary's part of the link holds without a promise that is not the secondary's. -/
theorem secLink_delete {g : Nat} {tags : OblMap Promise} {k : OblId} {t : Promise}
    (hk : get? tags k = some t) (ht : t ≠ .secHalts) :
    secLink g tags ⊢@{PROP} secLink g (delete tags k) := by
  unfold secLink
  refine or_mono (pure_mono ?_) .rfl
  rintro ⟨k', hk'⟩
  have hne : k ≠ k' := by
    rintro rfl
    rw [hk] at hk'
    exact ht (Option.some.inj hk')
  exact ⟨k', (get?_delete_ne hne).trans hk'⟩

omit [DecGS PROP K] [ModelGS_gen Idx GS] [TemporalGS_gen Expr State Event Lv GS] in
/-- The secondary's part of the link holds with a new promise. -/
theorem secLink_insert {g : Nat} {tags : OblMap Promise} {k : OblId} {t : Promise}
    (hk : get? tags k = none) :
    secLink g tags ⊢@{PROP} secLink g (insert tags k t) := by
  unfold secLink
  refine or_mono (pure_mono ?_) .rfl
  rintro ⟨k', hk'⟩
  have hne : k ≠ k' := by
    rintro rfl
    rw [hk] at hk'
    cases hk'
  exact ⟨k', (get?_insert_ne hne).trans hk'⟩

omit [DecGS PROP K] [ModelGS_gen Idx GS] [TemporalGS_gen Expr State Event Lv GS] in
/-- The device's part of the link holds without a promise that is not the device's. -/
theorem devLink_delete {g : Nat} {tags : OblMap Promise} {k : OblId} {t : Promise}
    (hk : get? tags k = some t) (ht : ∀ m, t ≠ .devPops m) :
    devLink g tags ⊢@{PROP} devLink g (delete tags k) := by
  unfold devLink
  iintro ⟨%γs, %bs, #Hn, Ho, %⟨k', hk'⟩⟩
  iexists γs, bs
  iframe Hn Ho
  ipureintro
  have hne : k ≠ k' := by
    rintro rfl
    rw [hk] at hk'
    exact ht _ (Option.some.inj hk')
  exact ⟨k', (get?_delete_ne hne).trans hk'⟩

omit [DecGS PROP K] [ModelGS_gen Idx GS] [TemporalGS_gen Expr State Event Lv GS] in
/-- The device's part of the link, from the era's names, a quarter of the bytes the era has
emitted and a registered promise `devPops` of their count. -/
theorem devLink_intro {g : Nat} {tags : OblMap Promise} {γs : EraNames} {bs : List Nat}
    {k : OblId} (hk : get? tags k = some (.devPops bs.length)) :
    eraName g γs ⊢@{PROP} outShare γs (1 : Qp).half.half bs -∗ devLink g tags := by
  unfold devLink
  iintro #Hn Ho
  iexists γs, bs
  iframe Hn Ho
  ipureintro
  exact ⟨k, hk⟩

/-- The link holds without the secondary's promise once the secondary has halted. -/
theorem eraSpec_link_delete_secHalts {g : Nat} {tags : OblMap Promise} {k : OblId}
    (hk : get? tags k = some .secHalts) :
    hartHalted (3 * g + 2) g .secondary ⊢@{PROP}
      (eraSpec g).link tags -∗ (eraSpec g).link (delete tags k) := by
  rw [eraSpec_link_eq, eraSpec_link_eq]
  iintro #Hh ⟨-, Hd⟩
  isplitr [Hd]
  · unfold secLink
    iright
    iexact Hh
  · iapply devLink_delete hk (fun _ h => nomatch h) $$ Hd

/-- The link of an era's registry holds without the primary's promise. -/
theorem eraSpec_link_delete_flagStored {g : Nat} {tags : OblMap Promise} {k : OblId}
    (hk : get? tags k = some .flagStored) :
    (eraSpec g).link tags ⊢@{PROP} (eraSpec g).link (delete tags k) := by
  rw [eraSpec_link_eq, eraSpec_link_eq]
  exact sep_mono (secLink_delete hk fun h => nomatch h) (devLink_delete hk fun _ h => nomatch h)

/-- The link holds with a new promise `devPops` of the bytes emitted, from the era's names and a
quarter of those bytes, once the old promises `devPops` are gone. -/
theorem eraSpec_link_insert_devPops {g : Nat} {tags : OblMap Promise} {γs : EraNames}
    {bs : List Nat} {k : OblId} (hk : get? tags k = none) :
    secLink g tags ⊢@{PROP} eraName g γs -∗ outShare γs (1 : Qp).half.half bs -∗
      (eraSpec g).link (insert tags k (.devPops bs.length)) := by
  rw [eraSpec_link_eq]
  iintro Hs #Hn Ho
  isplitl [Hs]
  · iapply secLink_insert hk $$ Hs
  · iapply devLink_intro (get?_insert_eq rfl) $$ Hn Ho

/-- An era that is over guarantees, at any level, the goal of each of its promises. -/
theorem guarAt_eraOver_goal (g : Nat) (t : Promise) {s : Lv} :
    ⊢@{PROP} eraOver g ⊨ₜ[s] (eraSpec (PROP := PROP) g).goal t := by
  cases t
  · change ⊢ eraOver g ⊨ₜ[s] TrProp.state fun σ _ => FlagStored g σ ∨ g < σ.gen
    refine guarAt_state _ _ fun σ es tp => ?_
    iintro H
    ihave %h := stateInterp_eraOver $$ H
    ipureintro
    exact .inr h
  · change ⊢ eraOver g ⊨ₜ[s] TrProp.state fun (σ : State) tp => SecHalted g tp ∨ g < σ.gen
    refine guarAt_state _ _ fun σ es tp => ?_
    iintro H
    ihave %h := stateInterp_eraOver $$ H
    ipureintro
    exact .inr h
  · rename_i m
    change ⊢ eraOver g ⊨ₜ[s] TrProp.stateEvents fun σ es _ => DevPopped g m σ es ∨ g < σ.gen
    refine guarAt_stateEvents _ _ fun σ es tp => ?_
    iintro H
    ihave %h := stateInterp_eraOver $$ H
    ipureintro
    exact .inr h

/-- The record of the halted secondary guarantees, at any level, the goal of the secondary's
promise. -/
theorem guarAt_hartHalted_secHalts (g : Nat) {s : Lv} :
    ⊢@{PROP} hartHalted (3 * g + 2) g .secondary ⊨ₜ[s]
      (eraSpec (PROP := PROP) g).goal .secHalts := by
  change ⊢ _ ⊨ₜ[s] TrProp.state fun (σ : State) tp => SecHalted g tp ∨ g < σ.gen
  refine guarAt_state _ _ fun σ es tp => ?_
  iintro ⟨Hs, #Hh⟩
  ihave %h := hartHalted_lookup $$ Hs Hh
  ipureintro
  exact .inl h

/-- A snapshot of an era's stores that holds the flag guarantees, at any level, the goal of the
flag's promise. -/
theorem guarAt_storesSnap_flagStored (g : Nat) (γs : EraNames) {s : Lv} :
    ⊢@{PROP} iprop(eraName g γs ∗ storesSnap γs [0, 1]) ⊨ₜ[s]
      (eraSpec (PROP := PROP) g).goal .flagStored := by
  change ⊢ _ ⊨ₜ[s] TrProp.state fun σ _ => FlagStored g σ ∨ g < σ.gen
  refine guarAt_state _ _ fun σ es tp => ?_
  rw [stateInterp_eq]
  iintro ⟨⟨-, Hm, -, -⟩, #Hn, #Hs⟩
  by_cases hl : σ.Live g
  · icases stateMirrors_live hl $$ Hn Hm with ⟨Hμ, -, -, -⟩
    iunfold eraMirror at Hμ
    icases Hμ with ⟨Hst, -, -⟩
    ihave %h := storesHalf_snap_prefix _ _ _ $$ Hst Hs
    ipureintro
    exact .inl ⟨hl, h⟩
  · ihave %h := stateMirrors_eraName $$ Hn Hm
    ipureintro
    exact .inr (lt_gen_of_not_live h hl)

omit [EraLabels_gen PROP] in
/-- A snapshot of the bytes an era has emitted guarantees, at any level, that, while the era is
live, they begin with the snapshot, or that the era is over. -/
theorem guarAt_outSnap (g : Nat) (γs : EraNames) (bs : List Nat) {s : Lv} :
    ⊢@{PROP} iprop(eraName g γs ∗ outSnap γs bs) ⊨ₜ[s]
      TrProp.stateEvents fun σ es _ => (σ.Live g ∧ bs <+: openBytes es) ∨ g < σ.gen := by
  refine guarAt_stateEvents _ _ fun σ es tp => ?_
  rw [stateInterp_eq]
  iintro ⟨⟨-, Hm, -, -⟩, #Hn, #Hs⟩
  by_cases hl : σ.Live g
  · icases stateMirrors_live hl $$ Hn Hm with ⟨-, -, Ho, -⟩
    ihave %h := outVar_snap_prefix _ _ _ $$ Ho Hs
    ipureintro
    exact .inl ⟨hl, h⟩
  · ihave %h := stateMirrors_eraName $$ Hn Hm
    ipureintro
    exact .inr (lt_gen_of_not_live h hl)

/-- A snapshot of more than `m` bytes an era has emitted guarantees, at any level, the goal of the
device's promise `devPops m`. -/
theorem guarAt_outSnap_devPops {g m : Nat} {γs : EraNames} {bs : List Nat} {s : Lv}
    (hm : m < bs.length) :
    ⊢@{PROP} iprop(eraName g γs ∗ outSnap γs bs) ⊨ₜ[s]
      (eraSpec (PROP := PROP) g).goal (.devPops m) := by
  change ⊢ _ ⊨ₜ[s] TrProp.stateEvents fun σ es _ => DevPopped g m σ es ∨ g < σ.gen
  refine guarAt_stateEvents _ _ fun σ es tp => ?_
  rw [stateInterp_eq]
  iintro ⟨⟨-, Hm, -, -⟩, #Hn, #Hs⟩
  by_cases hl : σ.Live g
  · icases stateMirrors_live hl $$ Hn Hm with ⟨-, -, Ho, -⟩
    ihave %h := outVar_snap_prefix _ _ _ $$ Ho Hs
    ipureintro
    exact .inl ⟨hl, .inl (Nat.lt_of_lt_of_le hm h.length_le)⟩
  · ihave %h := stateMirrors_eraName $$ Hn Hm
    ipureintro
    exact .inr (lt_gen_of_not_live h hl)

/-- Half of an era's queue at the empty queue guarantees, at any level, the goal of the device's
promise `devPops m`. -/
theorem guarAt_queueVar_devPops {g m : Nat} {γs : EraNames} {s : Lv} :
    ⊢@{PROP} iprop(eraName g γs ∗ queueVar γs []) ⊨ₜ[s]
      (eraSpec (PROP := PROP) g).goal (.devPops m) := by
  change ⊢ _ ⊨ₜ[s] TrProp.stateEvents fun σ es _ => DevPopped g m σ es ∨ g < σ.gen
  refine guarAt_stateEvents _ _ fun σ es tp => ?_
  rw [stateInterp_eq]
  iintro ⟨⟨-, Hm, -, -⟩, #Hn, Hq⟩
  by_cases hl : σ.Live g
  · icases stateMirrors_live hl $$ Hn Hm with ⟨Hμ, -, -, -⟩
    iunfold eraMirror at Hμ
    icases Hμ with ⟨-, -, Hq'⟩
    iunfold queueVar at Hq Hq'
    ihave %h := ghost_var_agree _ _ _ _ _ $$ Hq Hq'
    ipureintro
    exact .inl ⟨hl, .inr h.symm⟩
  · ihave %h := stateMirrors_eraName $$ Hn Hm
    ipureintro
    exact .inr (lt_gen_of_not_live h hl)

/-! ## A thread's promise -/

/-- What a thread of era `g` at thread id `j` holds of its promise `k` with tag `t` in the era's
registry `γr`: the records of its children, `{k}`, of the promise and of the promise's
children, none; the persistent part of the promise; its layer; and a reserve `μ` of its
fuel. -/
def eraPromise (γr : CrashRegistry.Names) (g : Nat) (j : ThreadId) (k : OblId) (t : Promise)
    (μ : Measure) : PROP :=
  iprop(CrashRegistry.kids γr (.thread j) {k} ∗ CrashRegistry.own γr k t (.thread j) ∗
    CrashRegistry.kids γr (.obl k) ∅ ∗
    (∃ P Q, CrashRegistry.promisePers (eraSpec g) k t P Q) ∗
    Wit.layer k ((eraSpec (PROP := PROP) g).layer t) ∗
    Obl.fuel k ((eraSpec (PROP := PROP) g).layer t) μ)

/-! ## The start of an era's registry -/

/-- A promise with tag `t` made under thread `j`, a member of the live registry with no
children, with the formulas `True` and `eraOver g`: the obligation, not registered before, joins
the thread's bill, with a reserve `μ` of its fuel. -/
theorem eraPromise_create {γr : CrashRegistry.Names} {tags : OblMap Promise} {g : Nat}
    {j : ThreadId} {E : CoPset} (t : Promise) (μ : Measure) :
    CrashRegistry.live (eraSpec g) γr tags ⊢@{PROP}
      CrashRegistry.kids γr (.thread j) ∅ -∗ billIs j ∅ -∗
      |={E}=>m ∃ k, ⌜get? tags k = none⌝ ∗
        CrashRegistry.live (eraSpec g) γr (insert tags k t) ∗ eraPromise γr g j k t μ ∗
        billIs j {k} := by
  iintro Ho Hk Hb
  haveI : ∀ k, Stored (Obl.content k (iprop(True) : PROP)
      (untilDischarged (Level.zero : Lv) k ((eraSpec (PROP := PROP) g).goal t)))
      (EraLabels_gen.label (PROP := PROP) g t k) := EraLabels_gen.stored g t
  icases CrashRegistry.promise_create_true_at (E := E) t (eraOver g)
    (c := EraLabels_gen.label (PROP := PROP) g t) (EraLabels_gen.label_mem g t)
    (guarAt_eraSpec_left g t _) $$ Ho Hk with ⟨Kp, Hcr⟩
  imod bill_obl_new (E := E) ((eraSpec g).layer t) μ $$ Hb Kp
    with ⟨%k, -, Hb, Kp, Kk, Oa, #W, Hf⟩
  imod Hcr $$ %k Kp Kk Oa W [] with ⟨%hk, Ho, Hk, Hown, Hkk, #U⟩
  · iapply guarAt_eraOver_goal
  imodintro
  iexists k
  rw [show (∅ : OblIds).insert k = {k} from rfl]
  iframe Ho Hb
  isplitr
  · ipureintro
    exact hk
  unfold eraPromise
  iframe Hk Hown Hkk W Hf
  iexists _, _
  iexact U

/-- **The start of an era's registry**, in a model update: from the nodes of the era's three
threads and the records of their empty bills, the registry of their group, with a promise under
each thread, in its bill and with a reserve `μ₁`, `μ₂`, `μ₃` of its fuel; the content of the
registry is stored under the label `ce γr`. -/
theorem eraRegistry_start (g : Nat) (γs : EraNames) (μ₁ μ₂ μ₃ : Measure) {E : CoPset}
    {ce : CrashRegistry.Names → K}
    [∀ γr, Stored (CrashRegistry.content (eraSpec (PROP := PROP) g) γr) (ce γr)] :
    ([∗list] j ∈ [3 * g + 1, 3 * g + 2, 3 * g + 3], thActive j ∗ thKids j ∅) ⊢@{PROP}
      billIs (3 * g + 1) ∅ -∗ billIs (3 * g + 2) ∅ -∗ billIs (3 * g + 3) ∅ -∗ eraName g γs -∗
      outShare γs (1 : Qp).half.half [] -∗
      |={E}=>m ∃ γr k₁ k₂ k₃, CrashRegistry.registry (eraSpec g) γr ∗
        CrashRegistry.members γr [3 * g + 1, 3 * g + 2, 3 * g + 3] ∗
        eraPromise γr g (3 * g + 1) k₁ .flagStored μ₁ ∗
        eraPromise γr g (3 * g + 2) k₂ .secHalts μ₂ ∗
        eraPromise γr g (3 * g + 3) k₃ (.devPops 0) μ₃ ∗
        billIs (3 * g + 1) {k₁} ∗ billIs (3 * g + 2) {k₂} ∗ billIs (3 * g + 3) {k₃} := by
  iintro Hn Hb₁ Hb₂ Hb₃ #Hna Ho
  imod CrashRegistry.alloc (S := eraSpec g) _ $$ Hn with ⟨%γr, Hr, Hm, Hks⟩
  icases BigSepL.bigSepL_cons.mp $$ Hks with ⟨Hk₁, Hks⟩
  icases BigSepL.bigSepL_cons.mp $$ Hks with ⟨Hk₂, Hks⟩
  icases BigSepL.bigSepL_cons.mp $$ Hks with ⟨Hk₃, -⟩
  imod eraPromise_create (E := E) .flagStored μ₁ $$ Hr Hk₁ Hb₁ with ⟨%k₁, -, Hr, Hp₁, Hb₁⟩
  imod eraPromise_create (E := E) .secHalts μ₂ $$ Hr Hk₂ Hb₂ with ⟨%k₂, -, Hr, Hp₂, Hb₂⟩
  imod eraPromise_create (E := E) (.devPops 0) μ₃ $$ Hr Hk₃ Hb₃ with ⟨%k₃, %hk₃, Hr, Hp₃, Hb₃⟩
  imod CrashRegistry.register (E := E) $$ Hr [Ho] with #R
  · iapply eraSpec_link_insert_devPops (bs := []) hk₃ $$ [] Hna Ho
    iunfold secLink
    ileft
    ipureintro
    exact ⟨k₂, get?_insert_eq rfl⟩
  imodintro
  iexists γr, k₁, k₂, k₃
  iframe R Hm Hp₁ Hp₂ Hp₃ Hb₁ Hb₂ Hb₃

/-! ## The power-on -/

/-- **The power thread at a power-on, with the era's registry**: in the model update after the
step the registry of era `g` is started (`eraRegistry_start`), and the caller gives the weakest
preconditions of the three forked threads, at their thread ids and with their promises in their
bills, and of the power thread; the content of the registry is stored under the label `ce γr`. -/
theorem wpPower_on_era (i : ThreadId) (g : Nat) (μ₁ μ₂ μ₃ : Measure)
    {ce : CrashRegistry.Names → K}
    [∀ γr, Stored (CrashRegistry.content (eraSpec (PROP := PROP) g) γr) (ce γr)] :
    powerVar g false ⊢@{PROP}
      (∀ es, ⌜Eras es g false⌝ -∗ eventsVar es ={⊤,∅}=∗
        |={∅}=> eventsVar (es ++ [.powerOn]) ∗
          ∀ γs γr k₁ k₂ k₃, isEra g γs -∗ eraMirror γs MState.reset -∗
            outShare γs (1 : Qp).half.half [] -∗ powerVar g true -∗
            CrashRegistry.registry (eraSpec g) γr -∗
            CrashRegistry.members γr [3 * g + 1, 3 * g + 2, 3 * g + 3] -∗
            eraPromise γr g (3 * g + 1) k₁ .flagStored μ₁ -∗
            eraPromise γr g (3 * g + 2) k₂ .secHalts μ₂ -∗
            eraPromise γr g (3 * g + 3) k₃ (.devPops 0) μ₃ -∗
            |={∅,⊤}=>m (wpHartAt γs g .primary (3 * g + 1) (fun _ => 0) {k₁} primaryProg ∗
              wpHartAt γs g .secondary (3 * g + 2) (fun _ => 0) {k₂} secondaryProg ∗
              wpDevAt γs g (3 * g + 3) (fun _ => 0) {k₃} .top ∗ wpPower i gh gh)) -∗
      wpPower i rh gh := by
  iintro Hp H
  unfold wpPower
  iapply lwp_lift_step_gen_si_late_owned rfl
  iintro %K %σ %es %tp %_ %hi Hs
  rw [fill_eq] at hi
  rw [stateInterp_eq]
  icases Hs with ⟨%hS, Hm, Hl, Hh⟩
  icases stateMirrors_powerOn $$ Hp Hm with ⟨%⟨rfl, hp⟩, He, Hm⟩
  icases ledger_acc_power hi $$ Hl with ⟨HG, Hl⟩
  have heras : Eras es σ.gen false := hp ▸ hS.eras
  imod H $$ %es %heras He with H
  imodintro
  isplitr
  · ipureintro
    exact reducible_power
  iintro %es' %e₂ %σ₂ %efs %hstep
  have hstep' := hstep
  obtain ⟨rfl, rfl, rfl, rfl⟩ := (primStep_power_iff_of_pow_eq_false hp).1 hstep
  imod Fair.countsOn_false (PROP := PROP) (fun _ : Idx => 0) with Hc
  imodintro
  iexists ∅, ∅
  iframe HG
  isplitr
  · ileft
    isplitr
    · iapply Obl.fuels_empty
    · ipureintro
      rfl
  iexists ∅, ∅, (fun _ : Idx => False), (fun _ => 0)
  iframe Hc
  isplitr
  · ipureintro
    exact fun f hf hen => power_not_enabled hi f hf hen
  isplitr
  · iapply Wit.layers_empty
  isplitr
  · iapply Fair.witnesses_empty
  iintro HG - - - Hforks
  imod H with ⟨He, H⟩
  imod Hm $$ He with ⟨%γs, #Hn, Hμ, Ho, Hp, Hm⟩
  have hlen := hS.shape.length_of_pow_eq_false hp
  icases forks_split tp.length (powerFork σ.gen).length $$ Hforks with ⟨Hnodes, HGs⟩
  have hla := ledger_append (PROP := PROP) (tp.set i Expr.power) (powerFork σ.gen)
    (by simp [powerFork])
  rw [List.length_set] at hla
  imod hla $$ [Hl HG HGs] with ⟨Hl, Hcs⟩
  · iframe HGs
    iapply Hl $$ HG
  imodintro
  simp only [fill_eq]
  rw [stateInterp_eq]
  isplitl [Hm Hl Hh]
  · isplitr
    · ipureintro
      exact hS.step hi hstep'
    iframe Hm Hl
    iapply haltedMirror_step hi hstep' $$ Hh
  iapply mupd_intro
  iapply Th.nodes_unchanged _ (Shape.crashed_powerOn_eq hi hp hstep' hS.shape)
  rw [hlen, show List.range' (3 * σ.gen + 1) (powerFork σ.gen).length =
    [3 * σ.gen + 1, 3 * σ.gen + 2, 3 * σ.gen + 3] from rfl]
  simp only [powerFork, WpOwns]
  icases BigSepL.bigSepL_cons.mp $$ Hcs with ⟨⟨Hc₁, Hb₁⟩, Hcs⟩
  icases BigSepL.bigSepL_cons.mp $$ Hcs with ⟨⟨Hc₂, Hb₂⟩, Hcs⟩
  icases BigSepL.bigSepL_cons.mp $$ Hcs with ⟨⟨Hc₃, Hb₃⟩, -⟩
  icases (outVar_quarters γs []).1 $$ Ho with ⟨Ho, Ho'⟩
  imod eraRegistry_start σ.gen γs μ₁ μ₂ μ₃ $$ Hnodes Hb₁ Hb₂ Hb₃ Hn Ho
    with ⟨%γr, %k₁, %k₂, %k₃, #R, Hmem, Hp₁, Hp₂, Hp₃, Hb₁, Hb₂, Hb₃⟩
  ihave #Hera : isEra σ.gen γs $$ [Hn]
  · iunfold isEra
    iexact Hn
  imod H $$ %γs %γr %k₁ %k₂ %k₃ Hera Hμ Ho' Hp R Hmem Hp₁ Hp₂ Hp₃ with ⟨Hw₁, Hw₂, Hd, Hw⟩
  imodintro
  iframe Hw
  iapply BigSepL.bigSepL_cons.mpr
  have hbot : ∀ a, (⊥ : lwp.Hyp_gen Expr Val PROP) a ⊢ gh a := fun a =>
    (NoStepIndex.Lattice.pi_bot_apply a).1.trans false_elim
  isplitl [Hw₁ Hc₁ Hb₁]
  · iapply wpHartAt_lwp $$ Hera Hc₁ Hb₁
    iapply wpHartAt_hyp_mono hbot hbot $$ Hw₁
  iapply BigSepL.bigSepL_cons.mpr
  isplitl [Hw₂ Hc₂ Hb₂]
  · iapply wpHartAt_lwp $$ Hera Hc₂ Hb₂
    iapply wpHartAt_hyp_mono hbot hbot $$ Hw₂
  iapply BigSepL.bigSepL_cons.mpr
  isplitl [Hd Hc₃ Hb₃]
  · iapply wpDevAt_lwp $$ Hera Hc₃ Hb₃
    iapply wpDevAt_hyp_mono hbot hbot $$ Hd
  iapply BigSepL.bigSepL_nil.mpr
  iempintro

end Lantana.ToyMach

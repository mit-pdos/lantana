/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.ToyMach.BaseLemmas
public import Lantana.Trace.CrashRegistry

/-! # ToyMach: the crash registry of an era

Each era is a group of the crash registry (`Lantana.Trace.CrashRegistry`): its three threads
are the members, and the power thread, which cuts them all, is the killer.  The era's group
(`eraSpec g`) has three kinds of promise (`Promise`): the primary's, that the flag is stored
(`FlagStored`), the secondary's, that it halts (`SecHalted`), and the device's standing promise
`devPops m`, made when the era had emitted `m` bytes, that it emits more or its queue is empty
(`DevPopped`); each reads "or the era is over".  The secondary waits on the first while it owes
the second, so the first is at the lower layer, with the device's.  The link has two parts:
while the secondary has not halted, its promise is registered (`secLink`); and a quarter of the
bytes the era has emitted with a promise `devPops` of their count registered (`devLink`), which
reads, against the state interpretation's half, that while the era is live a promise `devPops`
of the bytes emitted is registered.  The dead state is that the era is over (`eraOver g`).  An
era that is over guarantees the goal of every promise (`guar_eraOver_goal`), a snapshot of the
era's stores that holds the flag the goal of the flag's (`guar_storesSnap_flagStored`), the
record of the halted secondary the goal of the secondary's (`guar_hartHalted_secHalts`), and a
snapshot of more than `m` bytes emitted or half of the queue at the empty queue the goal of
`devPops m` (`guar_outSnap_devPops`, `guar_queueVar_devPops`).  A snapshot of the bytes an era
has emitted guarantees that, while the era is live, they begin with it, or that the era is over
(`guar_outSnap`).

A thread holds of its promise `eraPromise`: the records of its children, of the promise and of
the promise's children, the persistent part of the promise, its layer and a reserve of its fuel.

The power-on on the registry (`wpPower_on_era`): in the model update after the step, the era's
registry is started from the forked threads' nodes, with a promise under each thread that joins
the thread's bill and the link's quarter of the bytes emitted, none yet (`eraRegistry_start`),
and the forked threads' weakest preconditions are at their own thread ids, with their bills.  A
model update here is at the registry's interpretation of the temporal layer,
`regTemporalInterp`, as the registry's operations are.
-/

@[expose] public noncomputable section

namespace Lantana.ToyMach

open Iris Iris.BI Iris.ProofMode Iris.Std
open scoped Lantana.Measure Lantana.TrSpec
open Iris.ProgramLogic (toVal Language PrimStep EvContext)
open Iris.ProgramLogic.PrimStep (primStep)

/-! ## The readings -/

/-- The secondary of generation `g`, thread `3 * g + 2`, has halted. -/
def SecHalted (g : Nat) (tp : ThreadPool Expr) : Prop :=
  tp[3 * g + 2]? = some (Expr.hart g .secondary .halt)

/-- Era `g` is live and its stores begin with the reset value and the flag. -/
def FlagStored (g : Nat) (σ : State) : Prop := σ.Live g ∧ [0, 1] <+: σ.m.stores

/-- The namespace of the eras' crash registries: era `g`'s is `eraRegN.@g`. -/
def eraRegN : Namespace := toyN.@"reg"

/-- Era `g` is live, and it has emitted more than `m` bytes or its queue is empty. -/
def DevPopped (g m : Nat) (σ : State) (es : List Event) : Prop :=
  σ.Live g ∧ (m < (openBytes es).length ∨ σ.m.queue = [])

/-- The readings of era `g`'s group: the left sides `True`; the goals, the flag stored, the
secondary halted and one more pop of the device, each or the era over; the link, the secondary
halted or its promise registered, and, while the era is live, a promise `devPops` of the bytes
emitted registered; the dead state, the era over. -/
def eraReadings {GF : BundledGFunctors} (g : Nat) :
    CrashRegistry.Readings Expr State Event (GF := GF) Promise where
  left _ := TrSpec.true
  goal t := match t with
    | .flagStored => TrSpec.state fun σ _ => FlagStored g σ ∨ g < σ.gen
    | .secHalts => TrSpec.state fun σ tp => SecHalted g tp ∨ g < σ.gen
    | .devPops m => TrSpec.stateEvents fun σ es _ => DevPopped g m σ es ∨ g < σ.gen
  linkSpec tags := TrSpec.stateEvents fun σ es tp =>
    (SecHalted g tp ∨ ∃ k, get? tags k = some Promise.secHalts) ∧
      (σ.Live g → ∃ k, get? tags k = some (Promise.devPops (openBytes es).length))
  deadSpec := TrSpec.state fun σ _ => g < σ.gen

variable {GF : BundledGFunctors} [ModelGS Idx GF] [TemporalGS Expr State Event GF] [ToyGS GF]

/-- The generation is past an era that is over. -/
theorem stateInterp_eraOver {g : Nat} {σ : State} {es : List Event} {tp : ThreadPool Expr} :
    stateInterp σ es tp ∗ eraOver g ⊢@{IProp GF} ⌜g < σ.gen⌝ := by
  rw [stateInterp_eq]
  iintro ⟨⟨-, Hm, -, -⟩, #Ho⟩
  icases stateMirrors_eraOver $$ Hm Ho with ⟨%h, -⟩
  ipureintro
  exact h

/-! ## The link -/

omit [ModelGS Idx GF] [TemporalGS Expr State Event GF] in
/-- Half of the bytes emitted in an era is two quarters. -/
theorem outVar_quarters (γs : EraNames) (bs : List Nat) :
    outVar γs bs ⊣⊢@{IProp GF}
      outShare γs (1 : Qp).half.half bs ∗ outShare γs (1 : Qp).half.half bs := by
  have h := outShare_add (GF := GF) γs (1 : Qp).half.half (1 : Qp).half.half bs
  rw [Qp.half_add_half] at h
  exact h

/-- The secondary's part of the link of era `g`: its promise is registered, or it has halted. -/
def secLink (g : Nat) (tags : OblMap Promise) : IProp GF :=
  iprop(⌜∃ k, get? tags k = some Promise.secHalts⌝ ∨ hartHalted (3 * g + 2) g .secondary)

/-- The device's part of the link of era `g`: a quarter of the bytes the era has emitted, `bs`,
and a promise `devPops` of their count registered. -/
def devLink (g : Nat) (tags : OblMap Promise) : IProp GF :=
  iprop(∃ γs bs, eraName g γs ∗ outShare γs (1 : Qp).half.half bs ∗
    ⌜∃ k, get? tags k = some (Promise.devPops bs.length)⌝)

instance secLink_timeless (g : Nat) (tags : OblMap Promise) :
    Timeless (secLink (GF := GF) g tags) := by
  unfold secLink hartHalted
  infer_instance

instance devLink_timeless (g : Nat) (tags : OblMap Promise) :
    Timeless (devLink (GF := GF) g tags) := by
  unfold devLink eraName
  infer_instance

/-- The secondary's part of the link reads: the secondary has halted or its promise is
registered. -/
theorem secLink_fact {g : Nat} {tags : OblMap Promise} {σ : State} {es : List Event}
    {tp : ThreadPool Expr} :
    stateInterp σ es tp ∗ secLink g tags ⊢@{IProp GF}
      ⌜SecHalted g tp ∨ ∃ k, get? tags k = some Promise.secHalts⌝ := by
  unfold secLink
  iintro ⟨Hs, %h | #Hh⟩
  · ipureintro
    exact .inr h
  · ihave %h := hartHalted_lookup $$ Hs Hh
    ipureintro
    exact .inl h

/-- The device's part of the link reads: while the era is live, a promise `devPops` of the bytes
it has emitted is registered. -/
theorem devLink_fact {g : Nat} {tags : OblMap Promise} {σ : State} {es : List Event}
    {tp : ThreadPool Expr} :
    stateInterp σ es tp ∗ devLink g tags ⊢@{IProp GF}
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

/-- The group of era `g`: tags `Promise`, with the readings `eraReadings g`, the device's at the
layer `0` with the primary's, the secondary's at `1`; the link, its secondary's part and its
device's part; the dead state, the era is over. -/
def eraSpec (g : Nat) : CrashRegistry.Spec Expr State Event (GF := GF) Promise where
  toReadings := eraReadings g
  N := eraRegN.@g
  layer t := match t with
    | .flagStored => 0
    | .secHalts => 1
    | .devPops _ => 0
  link tags := iprop(secLink g tags ∗ devLink g tags)
  guar_link tags := by
    dsimp only [eraReadings]
    refine guar_stateEvents _ _ fun σ es tp => ?_
    refine (and_intro ((sep_mono_right sep_elim_left).trans secLink_fact)
      ((sep_mono_right sep_elim_right).trans devLink_fact)).trans ?_
    exact pure_and.2
  dead := eraOver g
  guar_dead := by
    dsimp only [eraReadings]
    exact guar_state _ _ fun _ _ _ => stateInterp_eraOver

/-- The link of an era's group is its secondary's part and its device's part. -/
theorem eraSpec_link_eq (g : Nat) (tags : OblMap Promise) :
    (eraSpec (GF := GF) g).link tags = iprop(secLink g tags ∗ devLink g tags) :=
  rfl

/-- The layer of the device's promise. -/
theorem eraSpec_layer_devPops {g m : Nat} : (eraSpec (GF := GF) g).layer (.devPops m) = 0 :=
  rfl

/-- Every formula guarantees the left reading of a promise of the era. -/
theorem guar_eraSpec_left (g : Nat) (t : Promise) (P : IProp GF) :
    ⊢ P ⊨ₜ (eraSpec g).left t :=
  guar_true

omit [ModelGS Idx GF] [TemporalGS Expr State Event GF] in
/-- The secondary's part of the link holds without a promise that is not the secondary's. -/
theorem secLink_delete {g : Nat} {tags : OblMap Promise} {k : OblId} {t : Promise}
    (hk : get? tags k = some t) (ht : t ≠ .secHalts) :
    secLink g tags ⊢@{IProp GF} secLink g (delete tags k) := by
  unfold secLink
  refine or_mono (pure_mono ?_) .rfl
  rintro ⟨k', hk'⟩
  have hne : k ≠ k' := by
    rintro rfl
    rw [hk] at hk'
    exact ht (Option.some.inj hk')
  exact ⟨k', (get?_delete_ne hne).trans hk'⟩

omit [ModelGS Idx GF] [TemporalGS Expr State Event GF] in
/-- The secondary's part of the link holds with a new promise. -/
theorem secLink_insert {g : Nat} {tags : OblMap Promise} {k : OblId} {t : Promise}
    (hk : get? tags k = none) :
    secLink g tags ⊢@{IProp GF} secLink g (insert tags k t) := by
  unfold secLink
  refine or_mono (pure_mono ?_) .rfl
  rintro ⟨k', hk'⟩
  have hne : k ≠ k' := by
    rintro rfl
    rw [hk] at hk'
    cases hk'
  exact ⟨k', (get?_insert_ne hne).trans hk'⟩

omit [ModelGS Idx GF] [TemporalGS Expr State Event GF] in
/-- The device's part of the link holds without a promise that is not the device's. -/
theorem devLink_delete {g : Nat} {tags : OblMap Promise} {k : OblId} {t : Promise}
    (hk : get? tags k = some t) (ht : ∀ m, t ≠ .devPops m) :
    devLink g tags ⊢@{IProp GF} devLink g (delete tags k) := by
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

omit [ModelGS Idx GF] [TemporalGS Expr State Event GF] in
/-- The device's part of the link, from the era's names, a quarter of the bytes the era has
emitted and a registered promise `devPops` of their count. -/
theorem devLink_intro {g : Nat} {tags : OblMap Promise} {γs : EraNames} {bs : List Nat}
    {k : OblId} (hk : get? tags k = some (.devPops bs.length)) :
    eraName g γs ⊢@{IProp GF} outShare γs (1 : Qp).half.half bs -∗ devLink g tags := by
  unfold devLink
  iintro #Hn Ho
  iexists γs, bs
  iframe Hn Ho
  ipureintro
  exact ⟨k, hk⟩

/-- The link holds without the secondary's promise once the secondary has halted. -/
theorem eraSpec_link_delete_of_hartHalted {g : Nat} {tags : OblMap Promise} {k : OblId}
    (hk : get? tags k = some .secHalts) :
    hartHalted (3 * g + 2) g .secondary ⊢@{IProp GF}
      (eraSpec g).link tags -∗ (eraSpec g).link (delete tags k) := by
  rw [eraSpec_link_eq, eraSpec_link_eq]
  iintro #Hh ⟨-, Hd⟩
  isplitr [Hd]
  · unfold secLink
    iright
    iexact Hh
  · iapply devLink_delete hk (fun _ h => nomatch h) $$ Hd

/-- The link holds with a new promise `devPops` of the bytes emitted, from the era's names and a
quarter of those bytes, once the old promises `devPops` are gone. -/
theorem eraSpec_link_insert_devPops {g : Nat} {tags : OblMap Promise} {γs : EraNames}
    {bs : List Nat} {k : OblId} (hk : get? tags k = none) :
    secLink g tags ⊢@{IProp GF} eraName g γs -∗ outShare γs (1 : Qp).half.half bs -∗
      (eraSpec g).link (insert tags k (.devPops bs.length)) := by
  rw [eraSpec_link_eq]
  iintro Hs #Hn Ho
  isplitl [Hs]
  · iapply secLink_insert hk $$ Hs
  · iapply devLink_intro (get?_insert_eq rfl) $$ Hn Ho

/-- An era that is over guarantees the goal of each of its promises. -/
theorem guar_eraOver_goal (g : Nat) (t : Promise) :
    ⊢@{IProp GF} eraOver g ⊨ₜ (eraSpec g).goal t := by
  cases t
  · change ⊢ eraOver g ⊨ₜ TrSpec.state fun σ _ => FlagStored g σ ∨ g < σ.gen
    refine guar_state _ _ fun σ es tp => ?_
    iintro H
    ihave %h := stateInterp_eraOver $$ H
    ipureintro
    exact .inr h
  · change ⊢ eraOver g ⊨ₜ TrSpec.state fun (σ : State) tp => SecHalted g tp ∨ g < σ.gen
    refine guar_state _ _ fun σ es tp => ?_
    iintro H
    ihave %h := stateInterp_eraOver $$ H
    ipureintro
    exact .inr h
  · rename_i m
    change ⊢ eraOver g ⊨ₜ TrSpec.stateEvents fun σ es _ => DevPopped g m σ es ∨ g < σ.gen
    refine guar_stateEvents _ _ fun σ es tp => ?_
    iintro H
    ihave %h := stateInterp_eraOver $$ H
    ipureintro
    exact .inr h

/-- The record of the halted secondary guarantees the goal of the secondary's promise. -/
theorem guar_hartHalted_secHalts (g : Nat) :
    ⊢@{IProp GF} hartHalted (3 * g + 2) g .secondary ⊨ₜ (eraSpec g).goal .secHalts := by
  change ⊢ _ ⊨ₜ TrSpec.state fun (σ : State) tp => SecHalted g tp ∨ g < σ.gen
  refine guar_state _ _ fun σ es tp => ?_
  iintro ⟨Hs, #Hh⟩
  ihave %h := hartHalted_lookup $$ Hs Hh
  ipureintro
  exact .inl h

/-- A snapshot of an era's stores that holds the flag guarantees the goal of the flag's
promise. -/
theorem guar_storesSnap_flagStored (g : Nat) (γs : EraNames) :
    ⊢@{IProp GF} iprop(eraName g γs ∗ storesSnap γs [0, 1]) ⊨ₜ
      (eraSpec g).goal .flagStored := by
  change ⊢ _ ⊨ₜ TrSpec.state fun σ _ => FlagStored g σ ∨ g < σ.gen
  refine guar_state _ _ fun σ es tp => ?_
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

/-- A snapshot of the bytes an era has emitted guarantees that, while the era is live, they begin
with the snapshot, or that the era is over. -/
theorem guar_outSnap (g : Nat) (γs : EraNames) (bs : List Nat) :
    ⊢@{IProp GF} iprop(eraName g γs ∗ outSnap γs bs) ⊨ₜ
      TrSpec.stateEvents fun σ es _ => (σ.Live g ∧ bs <+: openBytes es) ∨ g < σ.gen := by
  refine guar_stateEvents _ _ fun σ es tp => ?_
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

/-- A snapshot of more than `m` bytes an era has emitted guarantees the goal of the device's
promise `devPops m`. -/
theorem guar_outSnap_devPops {g m : Nat} {γs : EraNames} {bs : List Nat} (hm : m < bs.length) :
    ⊢@{IProp GF} iprop(eraName g γs ∗ outSnap γs bs) ⊨ₜ (eraSpec g).goal (.devPops m) := by
  change ⊢ _ ⊨ₜ TrSpec.stateEvents fun σ es _ => DevPopped g m σ es ∨ g < σ.gen
  refine guar_stateEvents _ _ fun σ es tp => ?_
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

/-- Half of an era's queue at the empty queue guarantees the goal of the device's promise
`devPops m`. -/
theorem guar_queueVar_devPops {g m : Nat} {γs : EraNames} :
    ⊢@{IProp GF} iprop(eraName g γs ∗ queueVar γs []) ⊨ₜ (eraSpec g).goal (.devPops m) := by
  change ⊢ _ ⊨ₜ TrSpec.stateEvents fun σ es _ => DevPopped g m σ es ∨ g < σ.gen
  refine guar_stateEvents _ _ fun σ es tp => ?_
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
    (μ : Measure) : IProp GF :=
  iprop(CrashRegistry.kids γr (.thread j) {k} ∗ CrashRegistry.own γr k t (.thread j) ∗
    CrashRegistry.kids γr (.obl k) ∅ ∗
    (∃ P Q, CrashRegistry.promisePers (eraSpec g) k t P Q) ∗
    Wit.layer k ((eraSpec (GF := GF) g).layer t) ∗
    Obl.fuel k ((eraSpec (GF := GF) g).layer t) μ)

/-! ## The start of an era's registry -/

/-- A promise with tag `t` made under thread `j`, a member of the opened registry with no
children, with the formulas `True` and `eraOver g`: the obligation, not registered before, joins
the thread's bill, with a reserve `μ` of its fuel. -/
theorem eraPromise_create {γr : CrashRegistry.Names} {tags : OblMap Promise} {g : Nat}
    {j : ThreadId} {E : CoPset} (t : Promise) (μ : Measure) :
    CrashRegistry.opened (eraSpec g) γr tags ⊢@{IProp GF}
      CrashRegistry.kids γr (.thread j) ∅ -∗ billIs j ∅ -∗
      |={E}=>m ∃ k, ⌜get? tags k = none⌝ ∗
        CrashRegistry.opened (eraSpec g) γr (insert tags k t) ∗ eraPromise γr g j k t μ ∗
        billIs j {k} := by
  iintro Ho Hk Hb
  icases CrashRegistry.promise_create_true (E := E) t (eraOver g) (guar_eraSpec_left g t _)
    $$ Ho Hk with ⟨Kp, Hcr⟩
  imod bill_obl_new (E := E) ((eraSpec g).layer t) μ $$ Hb Kp
    with ⟨%k, -, Hb, Kp, Kk, Oa, #W, Hf⟩
  imod Hcr $$ %k Kp Kk Oa W [] with ⟨%hk, Ho, Hk, Hown, Hkk, #U⟩
  · inext
    iapply guar_eraOver_goal
  imodintro
  iexists k
  rw [show (∅ : OblIds).insert k = {k} from rfl]
  iframe Ho Hb
  isplitr
  · ipureintro
    exact hk
  unfold eraPromise
  iframe Hk Hown Hkk W Hf
  iexists iprop(True), eraOver g
  iexact U

/-- **The start of an era's registry**, in a model update: from the nodes of the era's three
threads, the halves of the records of their empty bills, the era's names `γs` and a quarter of
the bytes it has emitted, none yet, the registry of the group whose members are the three
threads, with a promise `flagStored` under the primary, a promise `secHalts` under the secondary
and a promise `devPops 0` under the device, each with a reserve `μ₁`, `μ₂`, `μ₃` of its fuel and
in its thread's bill, the quarter in the link; and the outer half of the record of the
members. -/
theorem eraRegistry_start (g : Nat) (γs : EraNames) (μ₁ μ₂ μ₃ : Measure) {E : CoPset} :
    ([∗list] j ∈ [3 * g + 1, 3 * g + 2, 3 * g + 3], thActive j ∗ thKids j ∅) ⊢@{IProp GF}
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

/-- **The power thread at a power-on, with the era's registry**: as `wpPower_on_at`, and in the
model update after the step, the registry of era `g` is started (`eraRegistry_start`); the
caller, given the certificate of era `g` with new names `γs`, the other halves of the era's
mirrors at the reset machine, a quarter of its bytes, none yet, the power mirror on, the registry
`γr`, the outer half of the record of its members, and each thread's promise `k₁`, `k₂`, `k₃`
with the reserves `μ₁`, `μ₂`, `μ₃`, gives the weakest preconditions of the three forked threads
at their thread ids, at the counts zero and with their bills, and of the power thread, under a
model update that restores the mask. -/
theorem wpPower_on_era (i : ThreadId) (g : Nat) (μ₁ μ₂ μ₃ : Measure) :
    powerVar g false ⊢@{IProp GF}
      (∀ es, ⌜Eras es g false⌝ -∗ eventsVar es ={⊤,∅}=∗
        ▷ (£ 1 ={∅}=∗ eventsVar (es ++ [.powerOn]) ∗
          ∀ γs γr k₁ k₂ k₃, isEra g γs -∗ eraMirror γs MState.reset -∗
            outShare γs (1 : Qp).half.half [] -∗ powerVar g true -∗
            CrashRegistry.registry (eraSpec g) γr -∗
            CrashRegistry.members γr [3 * g + 1, 3 * g + 2, 3 * g + 3] -∗
            eraPromise γr g (3 * g + 1) k₁ .flagStored μ₁ -∗
            eraPromise γr g (3 * g + 2) k₂ .secHalts μ₂ -∗
            eraPromise γr g (3 * g + 3) k₃ (.devPops 0) μ₃ -∗
            |={∅,⊤}=>m (wpHartAt γs g .primary (3 * g + 1) (fun _ => 0) {k₁} primaryProg ∗
              wpHartAt γs g .secondary (3 * g + 2) (fun _ => 0) {k₂} secondaryProg ∗
              wpDevAt γs g (3 * g + 3) (fun _ => 0) {k₃} .top ∗ wpPower i))) -∗
      wpPower i := by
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
  imod Fair.countsOn_false (GF := GF) (fun _ : Idx => 0) with Hc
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
  iapply (alc_credits (Ordinals.Ordinal.ofNat 1)).mpr
  iapply alc_later.mpr
  iapply alc_intro
  inext
  iintro Hcr
  imod H $$ Hcr with ⟨He, H⟩
  imod Hm $$ He with ⟨%γs, #Hn, Hμ, Ho, Hp, Hm⟩
  have hlen := hS.shape.length_of_pow_eq_false hp
  icases forks_split tp.length (powerFork σ.gen).length $$ Hforks with ⟨Hnodes, HGs⟩
  have hla := ledger_append (GF := GF) (tp.set i Expr.power) (powerFork σ.gen) (by simp [powerFork])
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
  rw [show List.range (powerFork σ.gen).length = [0, 1, 2] from rfl]
  icases BigSepL.bigSepL_cons.mp $$ Hcs with ⟨⟨Hc₁, Hb₁⟩, Hcs⟩
  icases BigSepL.bigSepL_cons.mp $$ Hcs with ⟨⟨Hc₂, Hb₂⟩, Hcs⟩
  icases BigSepL.bigSepL_cons.mp $$ Hcs with ⟨⟨Hc₃, Hb₃⟩, -⟩
  rw [hlen, show List.range' (3 * σ.gen + 1) (powerFork σ.gen).length =
    [3 * σ.gen + 1, 3 * σ.gen + 2, 3 * σ.gen + 3] from rfl]
  icases (outVar_quarters γs []).1 $$ Ho with ⟨Ho, Ho'⟩
  imod eraRegistry_start σ.gen γs μ₁ μ₂ μ₃ $$ Hnodes Hb₁ Hb₂ Hb₃ Hn Ho
    with ⟨%γr, %k₁, %k₂, %k₃, #R, Hmem, Hp₁, Hp₂, Hp₃, Hb₁, Hb₂, Hb₃⟩
  ihave #Hera : isEra σ.gen γs $$ [Hn]
  · iunfold isEra
    iexact Hn
  imod H $$ %γs %γr %k₁ %k₂ %k₃ Hera Hμ Ho' Hp R Hmem Hp₁ Hp₂ Hp₃ with ⟨Hw₁, Hw₂, Hd, Hw⟩
  imodintro
  iframe Hw
  simp only [powerFork]
  iapply BigSepL.bigSepL_cons.mpr
  isplitl [Hw₁ Hc₁ Hb₁]
  · iapply wpHartAt_lwp $$ Hera Hc₁ Hb₁ Hw₁
  iapply BigSepL.bigSepL_cons.mpr
  isplitl [Hw₂ Hc₂ Hb₂]
  · iapply wpHartAt_lwp $$ Hera Hc₂ Hb₂ Hw₂
  iapply BigSepL.bigSepL_cons.mpr
  isplitl [Hd Hc₃ Hb₃]
  · iapply wpDevAt_lwp $$ Hera Hc₃ Hb₃ Hd
  iapply BigSepL.bigSepL_nil.mpr
  iempintro

end Lantana.ToyMach

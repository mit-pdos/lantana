/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.ToyMach.Sig
public import Lantana.ToyMach.Readings
public import Lantana.Extensions.CrashRegistry.Operations

/-! # ToyMach: the crash registry of an era

Each era is a group of the crash registry (`eraSpec`) whose promises are at the level `0`, with
the readings `eraReadings`: its three threads are the members and the power thread is the killer.
Its link and its dead state are the native codes of propositions of the base. Its promises are
that the flag is stored, that the secondary halts and that the device pops, each "or the era is
over"; the lemmas `guar_…` give their goals. The power-on starts the registry of its era and
forks the threads with their promises. Every statement is at a signature `S` and, where it
updates, at a knowledge `G`; the registry's four cells are memberships of `S.Base` at the tags
`Promise`. See `docs/toymach.md`, §7.

## Main statements
`eraSpec`, `guar_eraLink`, `guar_eraOver_dead`, `guar_eraOver_goal`, `guar_hartHalted_secHalts`,
`guar_storesSnap_flagStored`, `guar_outSnap`, `guar_outSnap_devPops`, `guar_queueVar_devPops`,
`eraPromise`, `guar_eraRegistry`, `eraPromise_create`, `eraRegistry_start`, `wpPower_on_era` -/

@[expose] public noncomputable section

namespace Lantana.ToyMach

open Iris Iris.BI Iris.ProofMode Iris.Std NoStepIndex NoStepIndex.Formula
open Lantana.Model
open Ordinals (Ordinal)
open scoped Lantana.Measure Lantana.TrProp
open Iris.ProgramLogic (toVal Language PrimStep EvContext)
open Iris.ProgramLogic.PrimStep (primStep)

/-- The namespace of the toy's invariants, registries and "always" formulas. -/
abbrev toyN : Namespace := nroot.@"toy"

/-- The namespace of the eras' crash registries: era `g`'s is `eraRegN.@g`. -/
abbrev eraRegN : Namespace := toyN.@"era_reg"

variable {S : Sig} {G : S.Know}

/-- With the state interpretation, an era that is over is below the generation. -/
theorem stateInterp_eraOver {g : Nat} {σ : State} {es : List Event} {tp : ThreadPool Expr} :
    stateInterp σ es tp ∗ eraOver g ⊢@{S.iProp} ⌜g < σ.gen⌝ := by
  rw [stateInterp_eq]
  iintro ⟨⟨-, Hm, -, -⟩, #Ho⟩
  icases stateMirrors_eraOver $$ Hm Ho with ⟨%h, -⟩
  ipureintro
  exact h

/-! ## The link -/

/-- The secondary's part of the link of era `g`: its promise is registered, or it has halted. -/
def secLink (g : Nat) (tags : OblMap Promise) : S.iProp :=
  iprop(⌜∃ k, get? tags k = some Promise.secHalts⌝ ∨ hartHalted (3 * g + 2) g .secondary)

/-- The device's part of the link of era `g`: a quarter of the bytes the era has emitted, `bs`,
and a promise `devPops` of their count registered. -/
def devLink (g : Nat) (tags : OblMap Promise) : S.iProp :=
  iprop(∃ γs bs, eraName g γs ∗ outQuarter γs bs ∗
    ⌜∃ k, get? tags k = some (Promise.devPops bs.length)⌝)

/-- The secondary's part of the link lives in the base. -/
instance secLink_hasRank (g : Nat) (tags : OblMap Promise) :
    HasRank (secLink (S := S) g tags) Rank.zero := by
  unfold secLink
  infer_instance

/-- The device's part of the link lives in the base. -/
instance devLink_hasRank (g : Nat) (tags : OblMap Promise) :
    HasRank (devLink (S := S) g tags) Rank.zero := by
  unfold devLink
  infer_instance

/-- The state interpretation reads the secondary's part of the link: the secondary has halted or
its promise is registered. -/
theorem secLink_fact {g : Nat} {tags : OblMap Promise} {σ : State} {es : List Event}
    {tp : ThreadPool Expr} :
    stateInterp σ es tp ∗ secLink g tags ⊢@{S.iProp}
      ⌜SecHalted g tp ∨ ∃ k, get? tags k = some Promise.secHalts⌝ := by
  unfold secLink
  iintro ⟨Hs, %h | #Hh⟩
  · ipureintro
    exact .inr h
  · ihave %h := hartHalted_lookup $$ Hs Hh
    ipureintro
    exact .inl h

/-- The state interpretation reads the device's part of the link: while the era is live, a
promise `devPops` of the count of the bytes it has emitted is registered. -/
theorem devLink_fact {g : Nat} {tags : OblMap Promise} {σ : State} {es : List Event}
    {tp : ThreadPool Expr} :
    stateInterp σ es tp ∗ devLink g tags ⊢@{S.iProp}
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

/-- The link of era `g` guarantees its reading, at every level. -/
theorem guar_eraLink {s : Ordinal.{0}} (g : Nat) (tags : OblMap Promise) :
    ⊢ S.guarAt G s iprop(secLink g tags ∗ devLink g tags) ((eraReadings g).linkSpec tags) := by
  dsimp only [eraReadings]
  refine guarAt_stateEvents _ _ fun σ es tp => ?_
  refine (and_intro ((sep_mono_right sep_elim_left).trans secLink_fact)
    ((sep_mono_right sep_elim_right).trans devLink_fact)).trans ?_
  exact pure_and.1

/-- That era `g` is over guarantees the reading of the dead state, at every level. -/
theorem guar_eraOver_dead {s : Ordinal.{0}} (g : Nat) :
    ⊢ S.guarAt G s (eraOver g) (eraReadings g).deadSpec := by
  dsimp only [eraReadings]
  exact guarAt_state _ _ fun _ _ _ => stateInterp_eraOver

variable (S) in
/-- The group of era `g`, its promises at the level `0`: tags `Promise`, with the readings
`eraReadings g`, the device's at the layer `0` with the primary's, the secondary's at `1`; the
link, its secondary's part and its device's part, and the dead state, the era is over, are the
native codes of propositions of the base. -/
def eraSpec (g : Nat) : CrashRegistry.Spec S.level Promise 0 where
  toReadings := eraReadings g
  N := eraRegN.@g
  layer t := match t with
    | .flagStored => 0
    | .secHalts => 1
    | .devPops _ => 0
  link tags := code(secLink g tags ∗ devLink g tags)
  guar_link tags _ := guar_eraLink g tags
  dead := code(eraOver g)
  guar_dead _ := guar_eraOver_dead g
  dead_persistent _ := eraOver_persistent g

/-- The link of era `g` means its secondary's part and its device's part. -/
theorem eraSpec_link_eq (g : Nat) (tags : OblMap Promise) :
    ((eraSpec S g).link tags).pred G = iprop(secLink g tags ∗ devLink g tags) :=
  rfl

/-- The device's promise is at the layer `0`. -/
theorem eraSpec_layer_devPops {g m : Nat} : (eraSpec S g).layer (.devPops m) = 0 :=
  rfl

/-- The primary's promise is at the layer `0`. -/
theorem eraSpec_layer_flagStored {g : Nat} : (eraSpec S g).layer .flagStored = 0 :=
  rfl

/-- The secondary's promise is at the layer `1`. -/
theorem eraSpec_layer_secHalts {g : Nat} : (eraSpec S g).layer .secHalts = 1 :=
  rfl

/-- The dead state of era `g` means that the era is over. -/
theorem eraSpec_dead (g : Nat) : (eraSpec S g).dead.pred G = eraOver g := rfl

/-- Everything guarantees the left reading of every promise of an era. -/
theorem guar_eraSpec_left {s : Ordinal.{0}} (g : Nat) (t : Promise) (P : S.iProp) :
    ⊢ S.guarAt G s P ((eraSpec S g).left t) :=
  guarAt_true

/-- The secondary's part of the link outlives a promise other than the secondary's. -/
theorem secLink_delete {g : Nat} {tags : OblMap Promise} {k : OblId} {t : Promise}
    (hk : get? tags k = some t) (ht : t ≠ .secHalts) :
    secLink g tags ⊢@{S.iProp} secLink g (delete tags k) := by
  unfold secLink
  refine or_mono (pure_mono ?_) .rfl
  rintro ⟨k', hk'⟩
  have hne : k ≠ k' := by
    rintro rfl
    rw [hk] at hk'
    exact ht (Option.some.inj hk')
  exact ⟨k', (get?_delete_ne hne).trans hk'⟩

/-- The secondary's part of the link outlives the registration of a new promise. -/
theorem secLink_insert {g : Nat} {tags : OblMap Promise} {k : OblId} {t : Promise}
    (hk : get? tags k = none) :
    secLink g tags ⊢@{S.iProp} secLink g (insert tags k t) := by
  unfold secLink
  refine or_mono (pure_mono ?_) .rfl
  rintro ⟨k', hk'⟩
  have hne : k ≠ k' := by
    rintro rfl
    rw [hk] at hk'
    cases hk'
  exact ⟨k', (get?_insert_ne hne).trans hk'⟩

/-- The device's part of the link outlives a promise other than a device's. -/
theorem devLink_delete {g : Nat} {tags : OblMap Promise} {k : OblId} {t : Promise}
    (hk : get? tags k = some t) (ht : ∀ m, t ≠ .devPops m) :
    devLink g tags ⊢@{S.iProp} devLink g (delete tags k) := by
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

/-- The device's part of the link, from the era's names and a quarter of its bytes, with a
promise `devPops` of their count registered. -/
theorem devLink_intro {g : Nat} {tags : OblMap Promise} {γs : EraNames} {bs : List Nat}
    {k : OblId} (hk : get? tags k = some (.devPops bs.length)) :
    eraName g γs ⊢@{S.iProp} outQuarter γs bs -∗ devLink g tags := by
  unfold devLink
  iintro #Hn Ho
  iexists γs, bs
  iframe Hn Ho
  ipureintro
  exact ⟨k, hk⟩

/-- Once the secondary has halted, the link outlives its promise. -/
theorem eraSpec_link_delete_secHalts {g : Nat} {tags : OblMap Promise} {k : OblId}
    (hk : get? tags k = some .secHalts) :
    hartHalted (3 * g + 2) g .secondary ⊢@{S.iProp}
      ((eraSpec S g).link tags).pred G -∗ ((eraSpec S g).link (delete tags k)).pred G := by
  rw [eraSpec_link_eq, eraSpec_link_eq]
  iintro #Hh ⟨-, Hd⟩
  isplitr [Hd]
  · unfold secLink
    iright
    iexact Hh
  · iapply devLink_delete hk (fun _ h => nomatch h) $$ Hd

/-- The link outlives the primary's promise. -/
theorem eraSpec_link_delete_flagStored {g : Nat} {tags : OblMap Promise} {k : OblId}
    (hk : get? tags k = some .flagStored) :
    ((eraSpec S g).link tags).pred G ⊢ ((eraSpec S g).link (delete tags k)).pred G := by
  rw [eraSpec_link_eq, eraSpec_link_eq]
  exact sep_mono (secLink_delete hk fun h => nomatch h) (devLink_delete hk fun _ h => nomatch h)

/-- The link with a promise `devPops` of the bytes emitted, from the era's names and a quarter of
those bytes, once the device's part of the link is gone. -/
theorem eraSpec_link_insert_devPops {g : Nat} {tags : OblMap Promise} {γs : EraNames}
    {bs : List Nat} {k : OblId} (hk : get? tags k = none) :
    secLink g tags ⊢@{S.iProp} eraName g γs -∗ outQuarter γs bs -∗
      ((eraSpec S g).link (insert tags k (.devPops bs.length))).pred G := by
  rw [eraSpec_link_eq]
  iintro Hs #Hn Ho
  isplitl [Hs]
  · iapply secLink_insert hk $$ Hs
  · iapply devLink_intro (get?_insert_eq rfl) $$ Hn Ho

/-- That era `g` is over guarantees the goal of each of its promises. -/
theorem guar_eraOver_goal {s : Ordinal.{0}} (g : Nat) (t : Promise) :
    ⊢ S.guarAt G s (eraOver g) ((eraSpec S g).goal t) := by
  cases t
  · change ⊢ S.guarAt G s (eraOver g) (TrProp.state fun σ _ => FlagStored g σ ∨ g < σ.gen)
    refine guarAt_state _ _ fun σ es tp => ?_
    iintro H
    ihave %h := stateInterp_eraOver $$ H
    ipureintro
    exact .inr h
  · change ⊢ S.guarAt G s (eraOver g)
      (TrProp.state fun (σ : State) tp => SecHalted g tp ∨ g < σ.gen)
    refine guarAt_state _ _ fun σ es tp => ?_
    iintro H
    ihave %h := stateInterp_eraOver $$ H
    ipureintro
    exact .inr h
  · rename_i m
    change ⊢ S.guarAt G s (eraOver g)
      (TrProp.stateEvents fun σ es _ => DevPopped g m σ es ∨ g < σ.gen)
    refine guarAt_stateEvents _ _ fun σ es tp => ?_
    iintro H
    ihave %h := stateInterp_eraOver $$ H
    ipureintro
    exact .inr h

/-- The record that the secondary has halted guarantees the goal of its promise. -/
theorem guar_hartHalted_secHalts {s : Ordinal.{0}} (g : Nat) :
    ⊢ S.guarAt G s (hartHalted (3 * g + 2) g .secondary) ((eraSpec S g).goal .secHalts) := by
  change ⊢ S.guarAt G s _ (TrProp.state fun (σ : State) tp => SecHalted g tp ∨ g < σ.gen)
  refine guarAt_state _ _ fun σ es tp => ?_
  iintro ⟨Hs, #Hh⟩
  ihave %h := hartHalted_lookup $$ Hs Hh
  ipureintro
  exact .inl h

/-- A snapshot of the stores at the reset value and the flag, with the era's names, guarantees
the goal of the primary's promise. -/
theorem guar_storesSnap_flagStored {s : Ordinal.{0}} (g : Nat) (γs : EraNames) :
    ⊢ S.guarAt G s iprop(eraName g γs ∗ storesSnap γs [0, 1]) ((eraSpec S g).goal .flagStored) := by
  change ⊢ S.guarAt G s _ (TrProp.state fun σ _ => FlagStored g σ ∨ g < σ.gen)
  refine guarAt_state _ _ fun σ es tp => ?_
  rw [stateInterp_eq]
  iintro ⟨⟨-, Hm, -, -⟩, #Hn, #Hs⟩
  by_cases hl : σ.Live g
  · icases stateMirrors_live hl $$ Hn Hm with ⟨⟨Hst, -, -⟩, -, -, -⟩
    ihave %h := storesHalf_snap_prefix _ _ _ $$ Hst Hs
    ipureintro
    exact .inl ⟨hl, h⟩
  · ihave %h := stateMirrors_eraName $$ Hn Hm
    ipureintro
    exact .inr (lt_gen_of_not_live h hl)

/-- A snapshot of an era's bytes, with its names, guarantees that while the era is live its bytes
begin with the snapshot, or that the era is over. -/
theorem guar_outSnap {s : Ordinal.{0}} (g : Nat) (γs : EraNames) (bs : List Nat) :
    ⊢ S.guarAt G s iprop(eraName g γs ∗ outSnap γs bs)
      (TrProp.stateEvents fun σ es _ => (σ.Live g ∧ bs <+: openBytes es) ∨ g < σ.gen) := by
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

/-- A snapshot of more than `m` bytes, with the era's names, guarantees the goal of the promise
`devPops m`. -/
theorem guar_outSnap_devPops {s : Ordinal.{0}} {g m : Nat} {γs : EraNames} {bs : List Nat}
    (hm : m < bs.length) :
    ⊢ S.guarAt G s iprop(eraName g γs ∗ outSnap γs bs) ((eraSpec S g).goal (.devPops m)) := by
  change ⊢ S.guarAt G s _ (TrProp.stateEvents fun σ es _ => DevPopped g m σ es ∨ g < σ.gen)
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

/-- The era's queue empty, with its names, guarantees the goal of every promise `devPops`. -/
theorem guar_queueVar_devPops {s : Ordinal.{0}} {g m : Nat} {γs : EraNames} :
    ⊢ S.guarAt G s iprop(eraName g γs ∗ queueVar γs []) ((eraSpec S g).goal (.devPops m)) := by
  change ⊢ S.guarAt G s _ (TrProp.stateEvents fun σ es _ => DevPopped g m σ es ∨ g < σ.gen)
  refine guarAt_stateEvents _ _ fun σ es tp => ?_
  rw [stateInterp_eq]
  iintro ⟨⟨-, Hm, -, -⟩, #Hn, Hq⟩
  by_cases hl : σ.Live g
  · icases stateMirrors_live hl $$ Hn Hm with ⟨⟨-, -, Hq'⟩, -, -, -⟩
    iunfold queueVar at Hq Hq'
    ihave %h := ghostVar_agree $$ [$Hq $Hq']
    ipureintro
    exact .inl ⟨hl, .inr h.symm⟩
  · ihave %h := stateMirrors_eraName $$ Hn Hm
    ipureintro
    exact .inr (lt_gen_of_not_live h hl)

/-! ## A thread's promise -/

section Promise
variable [GhostMapIn Parent OblIds ParentMap S.Base]
  [GhostMapIn OblId (Promise × Parent) OblMap S.Base]

/-- What a thread of an era holds of its promise in the era's registry: the records of its
children, the persistent part of the promise, its layer and a reserve of its fuel. -/
def eraPromise (γr : CrashRegistry.Names) (g : Nat) (j : ThreadId) (k : OblId) (t : Promise)
    (μ : Measure) : S.iProp :=
  iprop(CrashRegistry.kids γr (.thread j) {k} ∗ CrashRegistry.own γr k t (.thread j) ∗
    CrashRegistry.kids γr (.obl k) ∅ ∗ (∃ P, CrashRegistry.promisePers (eraSpec S g) k t P) ∗
    Wit.layer k ((eraSpec S g).layer t) ∗ Obl.fuel k ((eraSpec S g).layer t) μ)

/-- A thread's promise splits off the record of its children. -/
instance intoSep_eraPromise (γr : CrashRegistry.Names) (g : Nat) (j : ThreadId) (k : OblId)
    (t : Promise) (μ : Measure) :
    IntoSep (eraPromise (S := S) γr g j k t μ) (CrashRegistry.kids γr (.thread j) {k})
      iprop(CrashRegistry.own γr k t (.thread j) ∗ CrashRegistry.kids γr (.obl k) ∅ ∗
        (∃ P, CrashRegistry.promisePers (eraSpec S g) k t P) ∗
        Wit.layer k ((eraSpec S g).layer t) ∗ Obl.fuel k ((eraSpec S g).layer t) μ) := ⟨.rfl⟩

end Promise

/-! ## The registry of an era -/

section Start
variable [Component (GenMap (GhostVarR (List CrashRegistry.Member))) S.Base]
  [GhostMapIn Parent OblIds ParentMap S.Base] [GhostMapIn OblId (Promise × Parent) OblMap S.Base]
  [Component (GenMap (MonoList (DiscreteO (OblId × Promise)))) S.Base]

/-- The registry of era `g` guarantees, at every level above its own, the era's readings at every
position. -/
theorem guar_eraRegistry {t : Ordinal.{0}} (ht : Ordinal.succ 0 < t) (g : Nat)
    (γr : CrashRegistry.Names) :
    ⊢ S.guarAt G t (CrashRegistry.registry (eraSpec S g) γr) (□ₜ (eraReadings g).spec) :=
  CrashRegistry.guar_registry ht

/-- A promise with tag `t` made under thread `j`, a member of the live registry with no children
and an empty bill: the obligation, not registered before, becomes the thread's bill, with the
fuel `μ`. -/
theorem eraPromise_create {γr : CrashRegistry.Names} {tags : OblMap Promise} {g : Nat}
    {j : ThreadId} {E : NSet Name} (t : Promise) (μ : Measure) :
    CrashRegistry.live (eraSpec S g) γr tags ⊢
      CrashRegistry.kids γr (.thread j) ∅ -∗ billIs j ∅ -∗
      S.mupdAt G E E iprop(∃ k, ⌜get? tags k = none⌝ ∗
        CrashRegistry.live (eraSpec S g) γr (insert tags k t) ∗ eraPromise γr g j k t μ ∗
        billIs j {k}) := by
  iintro Ho Hk Hb
  icases CrashRegistry.promise_create_true (G := G) (E := E) t (guar_eraSpec_left g t _)
    $$ Ho Hk with ⟨Kp, Hcr⟩
  imod billIs_insert_new (β := S.bound) (d := S.level.dec G) (E := E) ((eraSpec S g).layer t) μ
    $$ Hb Kp with ⟨%k, -, Hb, Kp, Kk, Oa, #W, Hf⟩
  imod Hcr $$ %k Kp Kk Oa W with ⟨%hk, Ho, Hk, Hown, Hkk, #U⟩
  imodintro
  iexists k
  rw [show (∅ : OblIds).insert k = {k} from rfl]
  iframe Ho Hb
  isplitr
  · ipureintro
    exact hk
  unfold eraPromise
  iframe Hk Hown Hkk W Hf
  iexists _
  iexact U

/-- The start of an era's registry, from the nodes of its three threads: a promise under each
thread, in its bill. -/
theorem eraRegistry_start (g : Nat) (γs : EraNames) (μ₁ μ₂ μ₃ : Measure) {E : NSet Name} :
    ([∗list] j ∈ [3 * g + 1, 3 * g + 2, 3 * g + 3], thActive j ∗ thKids j ∅) ⊢@{S.iProp}
      billIs (3 * g + 1) ∅ -∗ billIs (3 * g + 2) ∅ -∗ billIs (3 * g + 3) ∅ -∗ eraName g γs -∗
      outQuarter γs [] -∗
      S.mupdAt G E E iprop(∃ γr k₁ k₂ k₃, CrashRegistry.registry (eraSpec S g) γr ∗
        CrashRegistry.members γr [3 * g + 1, 3 * g + 2, 3 * g + 3] ∗
        eraPromise γr g (3 * g + 1) k₁ .flagStored μ₁ ∗
        eraPromise γr g (3 * g + 2) k₂ .secHalts μ₂ ∗
        eraPromise γr g (3 * g + 3) k₃ (.devPops 0) μ₃ ∗
        billIs (3 * g + 1) {k₁} ∗ billIs (3 * g + 2) {k₂} ∗ billIs (3 * g + 3) {k₃}) := by
  iintro Hn Hb₁ Hb₂ Hb₃ #Hna Ho
  imod CrashRegistry.alloc (Y := eraSpec S g) _ $$ Hn with ⟨%γr, Hr, Hm, Hks⟩
  icases BigSepL.bigSepL_cons.mp $$ Hks with ⟨Hk₁, Hks⟩
  icases BigSepL.bigSepL_cons.mp $$ Hks with ⟨Hk₂, Hks⟩
  icases BigSepL.bigSepL_cons.mp $$ Hks with ⟨Hk₃, -⟩
  imod eraPromise_create (G := G) (E := E) .flagStored μ₁ $$ Hr Hk₁ Hb₁
    with ⟨%k₁, -, Hr, Hp₁, Hb₁⟩
  imod eraPromise_create (G := G) (E := E) .secHalts μ₂ $$ Hr Hk₂ Hb₂
    with ⟨%k₂, -, Hr, Hp₂, Hb₂⟩
  imod eraPromise_create (G := G) (E := E) (.devPops 0) μ₃ $$ Hr Hk₃ Hb₃
    with ⟨%k₃, %hk₃, Hr, Hp₃, Hb₃⟩
  imod CrashRegistry.register (G := G) (E := E) $$ Hr [Ho] with #R
  · iapply eraSpec_link_insert_devPops (bs := []) hk₃ $$ [] Hna Ho
    iunfold secLink
    ileft
    ipureintro
    exact ⟨k₂, get?_insert_eq rfl⟩
  imodintro
  iexists γr, k₁, k₂, k₃
  iframe R Hm Hp₁ Hp₂ Hp₃ Hb₁ Hb₂ Hb₃

/-! ## The power-on -/

/-- The power thread at a power-on: the era's registry starts after the step, and the caller gives
the weakest preconditions of the forked threads, with their promises, and of the power thread. -/
theorem wpPower_on_era {rh gh : LConf S.Base S.GF Expr Val → S.iProp} (i : ThreadId) (g : Nat)
    (μ₁ μ₂ μ₃ : Measure) :
    powerVar g false ⊢@{S.iProp}
      (∀ es, ⌜Eras es g false⌝ -∗ eventsVar es -∗ S.fupdAt G ⊤ ∅ (S.fupdAt G ∅ ∅
        iprop(eventsVar (es ++ [.powerOn]) ∗
          ∀ γs γr k₁ k₂ k₃, eraName g γs -∗ eraMirror γs MState.reset -∗
            outQuarter γs [] -∗ powerVar g true -∗
            CrashRegistry.registry (eraSpec S g) γr -∗
            CrashRegistry.members γr [3 * g + 1, 3 * g + 2, 3 * g + 3] -∗
            eraPromise γr g (3 * g + 1) k₁ .flagStored μ₁ -∗
            eraPromise γr g (3 * g + 2) k₂ .secHalts μ₂ -∗
            eraPromise γr g (3 * g + 3) k₃ (.devPops 0) μ₃ -∗
            S.mupdAt G ∅ ⊤
              iprop(S.wpHartAt G γs g .primary (3 * g + 1) (fun _ => 0) {k₁} primaryProg ∗
                S.wpHartAt G γs g .secondary (3 * g + 2) (fun _ => 0) {k₂} secondaryProg ∗
                S.wpDevAt G γs g (3 * g + 3) (fun _ => 0) {k₃} .top ∗
                S.wpPower G i gh gh)))) -∗
      S.wpPower G i rh gh := by
  iintro Hp H
  unfold Sig.wpPower ToyMach.wpPower
  iapply glwp_lift_step_nodes_si_late_owned rfl
  iintro %K %σ %es %tp %hK %hi Hs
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
  ihave Hc := Fair.countsOn_false (fun _ : Idx => 0)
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
  have hla : ledger _ ∗ _ ⊢@{S.iProp} _ :=
    ledger_append (tp.set i Expr.power) (powerFork σ.gen) (by simp [powerFork])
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
  imod eraRegistry_start (G := G) σ.gen γs μ₁ μ₂ μ₃ $$ Hnodes Hb₁ Hb₂ Hb₃ Hn Ho
    with ⟨%γr, %k₁, %k₂, %k₃, #R, Hmem, Hp₁, Hp₂, Hp₃, Hb₁, Hb₂, Hb₃⟩
  imod H $$ %γs %γr %k₁ %k₂ %k₃ Hn Hμ Ho' Hp R Hmem Hp₁ Hp₂ Hp₃ with ⟨Hw₁, Hw₂, Hd, Hw⟩
  imodintro
  iframe Hw
  iapply BigSepL.bigSepL_cons.mpr
  have hno : ∀ a, (noHyp : LConf S.Base S.GF Expr Val → S.iProp) a ⊢ gh a := fun _ => false_elim
  isplitl [Hw₁ Hc₁ Hb₁]
  · iapply wpThreadAt_glwp $$ Hn Hc₁ Hb₁
    iapply wpThreadAt_hyp_mono hno hno $$ Hw₁
  iapply BigSepL.bigSepL_cons.mpr
  isplitl [Hw₂ Hc₂ Hb₂]
  · iapply wpThreadAt_glwp $$ Hn Hc₂ Hb₂
    iapply wpThreadAt_hyp_mono hno hno $$ Hw₂
  iapply BigSepL.bigSepL_cons.mpr
  isplitl [Hd Hc₃ Hb₃]
  · iapply wpThreadAt_glwp $$ Hn Hc₃ Hb₃
    iapply wpThreadAt_hyp_mono hno hno $$ Hd
  iapply BigSepL.bigSepL_nil.mpr
  iempintro

end Start

end Lantana.ToyMach

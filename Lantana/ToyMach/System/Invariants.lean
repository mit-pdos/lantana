/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.ToyMach.Rules
public import Lantana.ToyMach.System.EraRegistry
public import Lantana.ProofMode.Temporal

/-! # ToyMach: the invariants of the safety properties

The other halves of the mirrors, for the proofs of the toy's programs, under the namespaces of
`toyN`: an invariant per era on what was sent, an "always" formula per era on the reservation,
registered with `resvSpec`, with the rules of a hart's reserve and release under it, and the
global "always" formula on the events, registered with `toySpec`, which has the reading of the
current era's group. Each content is a code at the level of the signature; the reservation's
always is at the level `0`, under the era's registry at `1`, and the global always at `2`.
See `docs/toymach.md`, §4.1.

## Main statements
`sendInv`, `resvAlways`, `guar_resvContent`, `wpHartAt_reserve_resvAlways`,
`wpHartAt_release_resvAlways`, `toyAlways`, `guar_toyContent` -/

@[expose] public noncomputable section

namespace Lantana.ToyMach

open Iris Iris.BI Iris.ProofMode Iris.Std NoStepIndex NoStepIndex.Formula
open Lantana.Model
open Ordinals (Ordinal)
open scoped Lantana.TrProp

variable {S : Sig} {G : S.Know}

/-! ## The namespaces -/

/-- The namespace of the global invariant on the events. -/
abbrev eventsN : Namespace := toyN.@"events"

/-- The namespace of the eras' invariants on what was sent: era `g`'s is `sendN.@g`. -/
abbrev sendN : Namespace := toyN.@"send"

/-- The namespace of the eras' invariants on the reservation: era `g`'s is `resvN.@g`. -/
abbrev resvN : Namespace := toyN.@"resv"

/-! ## What was sent -/

section Sent
variable [Component (GenMap (GhostVarR (List Nat))) S.Base]

/-- Half of what the primary of an era has sent, at the name `γ`. -/
def sentVar (γ : GName) (bs : List Nat) : S.iProp := γ ↪VAR{.own (1 : Qp).half} bs

/-- What was sent is a ghost variable of the base. -/
instance sentVar_hasRank (γ : GName) (bs : List Nat) :
    HasRank (sentVar (S := S) γ bs) Rank.zero := by
  unfold sentVar
  infer_instance

/-- Two halves of what was sent agree, and update together. -/
theorem sentVar_update (γ : GName) (bs₁ bs₂ bs : List Nat) :
    sentVar (S := S) γ bs₁ ⊢ sentVar γ bs₂ ==∗ ⌜bs₁ = bs₂⌝ ∗ sentVar γ bs ∗ sentVar γ bs := by
  unfold sentVar
  iintro H₁ H₂
  iapply ghostVar_update_halves_agree $$ [$H₁ $H₂]

/-- A new name, with both halves of nothing sent. -/
theorem sentVar_alloc : ⊢@{S.iProp} |==> ∃ γ, sentVar γ [] ∗ sentVar γ [] := by
  unfold sentVar
  iapply ghostVar_alloc_halves

/-- The content of an era's invariant on what was sent: the queue, a quarter of the bytes the era
has emitted and what the primary has sent; the emitted bytes followed by the queue are what was
sent, a prefix of `1, 2`. -/
abbrev sendContent (γs : EraNames) (γ : GName) : S.Code :=
  code(∃ q bs sent, queueVar γs q ∗ outQuarter γs bs ∗ sentVar γ sent ∗
    ⌜bs ++ q = sent ∧ sent <+: [1, 2]⌝)

/-- The content of the invariant on what was sent, from its parts. -/
theorem sendContent_join {γs : EraNames} {γ : GName} {q bs sent : List Nat} :
    queueVar γs q ⊢@{S.iProp} outQuarter γs bs -∗ sentVar γ sent -∗
      ⌜bs ++ q = sent ∧ sent <+: [1, 2]⌝ -∗ (sendContent γs γ).pred G := by
  dsimp only
  iintro Hq Hb Hs %h
  iexists q, bs, sent
  iframe Hq Hb Hs
  ipureintro
  exact h

/-- The invariant of era `g` on what was sent. -/
def sendInv (g : Nat) (γs : EraNames) (γ : GName) : S.iProp :=
  (sendContent γs γ).handle ↑(sendN.@g)

/-- The invariant on what was sent is persistent. -/
instance sendInv_persistent (g : Nat) (γs : EraNames) (γ : GName) :
    Persistent (sendInv (S := S) g γs γ) := by
  unfold sendInv
  infer_instance

/-- The invariant on what was sent has a code, so that a content may hold it. -/
instance sendInv_hasCode (g : Nat) (γs : EraNames) (γ : GName) :
    HasCode S.level (sendInv (S := S) g γs γ) := by
  unfold sendInv
  infer_instance

end Sent

/-! ## The reservation of an era -/

/-- The content of an era's formula on the reservation: the names of the era, and the
reservation, which is not the primary's. -/
abbrev resvContent (g : Nat) (γs : EraNames) : S.Code :=
  code(eraName g γs ∗ ∃ r, resvVar γs r ∗ ⌜r ≠ some HartId.primary⌝)

/-- The content of the formula on the reservation, from its parts. -/
theorem resvContent_join {g : Nat} {γs : EraNames} {r : Option HartId} :
    eraName g γs ⊢@{S.iProp} resvVar γs r -∗ ⌜r ≠ some HartId.primary⌝ -∗
      (resvContent g γs).pred G := by
  dsimp only
  iintro #Hn Hr %h
  iframe Hn
  iexists r
  iframe Hr
  ipureintro
  exact h

/-- The "always" formula of era `g` on the reservation. -/
def resvAlways (g : Nat) (γs : EraNames) : S.iProp :=
  S.level.alwaysIAs 0 (resvN.@g) (resvContent g γs) (resvSpec g)

/-- The formula on the reservation is persistent. -/
instance resvAlways_persistent (g : Nat) (γs : EraNames) :
    Persistent (resvAlways (S := S) g γs) := by
  unfold resvAlways
  infer_instance

/-- The formula on the reservation has a code, so that the global content holds it. -/
instance resvAlways_hasCode (g : Nat) (γs : EraNames) :
    HasCode S.level (resvAlways (S := S) g γs) := by
  unfold resvAlways
  infer_instance

/-- The state interpretation reads the content of the formula on the reservation: while the era
is live, the primary has not reserved. -/
theorem resvContent_fact (g : Nat) (γs : EraNames) (σ : State) (es : List Event)
    (tp : ThreadPool Expr) :
    stateInterp σ es tp ∗ (resvContent g γs).pred G ⊢@{S.iProp}
      ⌜σ.Live g → σ.m.resv ≠ some .primary⌝ := by
  dsimp only
  rw [stateInterp_eq]
  iintro ⟨⟨%hS, Hm, Hl⟩, #Hn, %r, Hr, %hr⟩
  by_cases hl : σ.Live g
  · icases stateMirrors_live hl $$ Hn Hm with ⟨⟨-, Hr', -⟩, -, -, -⟩
    icases resvVar_agree _ _ _ $$ Hr Hr' with %h
    ipureintro
    intro _
    rw [← h]
    exact hr
  · ipureintro
    exact fun h => absurd h hl

/-- The content of the formula on the reservation guarantees its reading, at every level. -/
theorem guar_resvContent {s : Ordinal.{0}} (g : Nat) (γs : EraNames) :
    ⊢ S.guarAt G s ((resvContent g γs).pred G) (resvSpec g) :=
  guarAt_state _ _ (resvContent_fact g γs)

/-! ### A hart's reserve and release -/

section Rules

variable {rh gh : LConf S.Base S.GF Expr Val → S.iProp} {γs : EraNames} {g : Nat} {i : ThreadId}
  {c : Idx → Nat} {D : OblIds}

/-- The secondary's reserve, under the formula on the reservation. -/
theorem wpHartAt_reserve_resvAlways {k : Prog} :
    resvAlways g γs ⊢ S.wpHartAt G γs g .secondary i c D k gh gh -∗
      S.wpHartAt G γs g .secondary i c D (.reserve k) rh gh := by
  iintro #Hres K
  iapply wpHartAt_reserve_acc
  iunfold resvAlways at Hres
  iinv Hres with Hr Hclose
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hclose'
  icases Hr with ⟨#Hn, %r, Hr, -⟩
  iexists r
  iframe Hr
  iintro Hr
  imod Hclose'
  imod Hclose $$ [Hr] with -
  · iapply resvContent_join (G := G) $$ Hn Hr
    ipureintro
    exact nofun
  imodintro
  iexact K

/-- A hart's release, under the formula on the reservation. -/
theorem wpHartAt_release_resvAlways {h : HartId} {k : Prog} :
    resvAlways g γs ⊢ S.wpHartAt G γs g h i c D k gh gh -∗
      S.wpHartAt G γs g h i c D (.release k) rh gh := by
  iintro #Hres K
  iapply wpHartAt_release_acc
  iunfold resvAlways at Hres
  iinv Hres with Hr Hclose
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hclose'
  icases Hr with ⟨#Hn, %r, Hr, -⟩
  iexists r
  iframe Hr
  iintro Hr
  imod Hclose'
  imod Hclose $$ [Hr] with -
  · iapply resvContent_join (G := G) $$ Hn Hr
    ipureintro
    exact nofun
  imodintro
  iexact K

end Rules

/-! ## The events -/

section Events
variable [Component (GenMap (GhostVarR (List CrashRegistry.Member))) S.Base]
  [GhostMapIn Parent OblIds ParentMap S.Base] [GhostMapIn OblId (Promise × Parent) OblMap S.Base]
  [Component (GenMap (MonoList (DiscreteO (OblId × Promise)))) S.Base]

/-- The content of the global formula: half of the events so far, which are well formed, and,
while an era is open, the records of that era's formula on the reservation and of its crash
registry. -/
abbrev toyContent : S.Code :=
  code(∃ es g, eventsVar es ∗
    (⌜EraBytes es g none⌝ ∨ ∃ bs γs γr, ⌜EraBytes es g (some bs)⌝ ∗ resvAlways g γs ∗
      CrashRegistry.registry (eraSpec S g) γr))

/-- The global content while the power is off: what `toyContent` means, as an opened formula
asks it back. -/
theorem toyContent_off {P : S.Know → S.iProp} [hP : (toyContent (S := S)).Means P]
    {es : List Event} {g : Nat} (h : EraBytes es g none) : eventsVar es ⊢ P G := by
  cases hP.pred_eq
  dsimp only [Code.ofHasCode]
  iintro He
  iexists es, g
  iframe He
  ileft
  ipureintro
  exact h

/-- The global content while an era is open, from the records of its formula on the reservation
and of its registry. -/
theorem toyContent_on {P : S.Know → S.iProp} [hP : (toyContent (S := S)).Means P]
    {es : List Event} {g : Nat} {bs : List Nat} {γs : EraNames} {γr : CrashRegistry.Names}
    (h : EraBytes es g (some bs)) :
    eventsVar es ⊢ resvAlways g γs -∗ CrashRegistry.registry (eraSpec S g) γr -∗ P G := by
  cases hP.pred_eq
  dsimp only [Code.ofHasCode]
  iintro He #Hr #HR
  iexists es, g
  iframe He
  iright
  iexists bs, γs, γr
  iframe Hr HR
  ipureintro
  exact h

/-- The global "always" formula of the toy. -/
def toyAlways : S.iProp := S.level.alwaysIAs 2 eventsN toyContent toySpec

/-- The global formula is persistent. -/
instance toyAlways_persistent : Persistent (toyAlways (S := S)) := by
  unfold toyAlways
  infer_instance

/-- The global formula has a code, so that a content may hold it. -/
instance toyAlways_hasCode : HasCode S.level (toyAlways (S := S)) := by
  unfold toyAlways
  infer_instance

/-- The global content guarantees `toySpec` at the level `2`, above the formulas on the
reservation and the eras' registries that it holds. -/
theorem guar_toyContent {P : S.Know → S.iProp} [hP : (toyContent (S := S)).Means P] :
    ⊢ S.guarAt G 2 (P G) toySpec := by
  cases hP.pred_eq
  dsimp only [Code.ofHasCode]
  unfold toySpec
  iapply guarAt_exists_ghost
  iintro %es
  iapply guarAt_exists_ghost
  iintro %g
  have h1 : ⊢ S.guarAt G 2 iprop(eventsVar es ∗ (⌜EraBytes es g none⌝ ∨
      ∃ bs γs γr, ⌜EraBytes es g (some bs)⌝ ∗ resvAlways g γs ∗
        CrashRegistry.registry (eraSpec S g) γr))
        (TrProp.stateEvents (fun _ es _ => EventsWellFormed es)) := by
    refine guarAt_stateEvents _ _ fun σ es' tp => ?_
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
  have h2 : ⊢ S.guarAt G 2 iprop(eventsVar es ∗ ⌜EraBytes es g none⌝) powerOff := by
    refine guarAt_state _ _ fun σ es' tp => ?_
    rw [stateInterp_eq]
    iintro ⟨⟨%hS, Hm, Hl⟩, He, %h⟩
    iunfold stateMirrors at Hm
    icases Hm with ⟨-, -, He', -⟩
    icases eventsVar_agree _ _ $$ He He' with %h'
    subst h'
    ipureintro
    exact (h.eras_eq hS.eras).2
  have h3 : ⊢ S.guarAt G 2 iprop(eventsVar es ∗ ∃ bs γs γr, ⌜EraBytes es g (some bs)⌝ ∗
      resvAlways g γs ∗ CrashRegistry.registry (eraSpec S g) γr)
      (TrProp.state (fun σ _ => σ.gen = g) ∧ₜ □ₜ resvSpec g ∧ₜ □ₜ (eraReadings g).spec) := by
    have h3a : ⊢ S.guarAt G 2 iprop(eventsVar es ∗ ∃ bs, ⌜EraBytes es g (some bs)⌝)
        (TrProp.state (fun σ _ => σ.gen = g)) := by
      refine guarAt_state _ _ fun σ es' tp => ?_
      rw [stateInterp_eq]
      iintro ⟨⟨%hS, Hm, Hl⟩, He, %bs, %h⟩
      iunfold stateMirrors at Hm
      icases Hm with ⟨-, -, He', -⟩
      icases eventsVar_agree _ _ $$ He He' with %h'
      subst h'
      ipureintro
      exact (h.eras_eq hS.eras).1
    have h3b : ⊢ S.guarAt G 2 iprop(∃ γs, resvAlways g γs) (□ₜ resvSpec g) := by
      iapply guarAt_exists_ghost
      iintro %γs
      unfold resvAlways
      exact Level.guar_alwaysIAs (Ordinal.ofNat_lt_ofNat_iff.2 (by decide))
    have h3c : ⊢ S.guarAt G 2 iprop(∃ γr, CrashRegistry.registry (eraSpec S g) γr)
        (□ₜ (eraReadings g).spec) := by
      iapply guarAt_exists_ghost
      iintro %γr
      exact guar_eraRegistry (Ordinal.lt_succ _) g γr
    iapply guarAt_mono (P := iprop((eventsVar es ∗ ∃ bs, ⌜EraBytes es g (some bs)⌝) ∧
      ((∃ γs, resvAlways g γs) ∗ ∃ γr, CrashRegistry.registry (eraSpec S g) γr)))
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
    iapply guarAt_and $$ [] []
    · iapply h3a
    · iapply guarAt_sep $$ [] []
      · iapply h3b
      · iapply h3c
  iapply guarAt_mono (P := iprop((eventsVar es ∗ (⌜EraBytes es g none⌝ ∨
      ∃ bs γs γr, ⌜EraBytes es g (some bs)⌝ ∗ resvAlways g γs ∗
        CrashRegistry.registry (eraSpec S g) γr)) ∧
      ((eventsVar es ∗ ⌜EraBytes es g none⌝) ∨
        (eventsVar es ∗ ∃ bs γs γr, ⌜EraBytes es g (some bs)⌝ ∗ resvAlways g γs ∗
          CrashRegistry.registry (eraSpec S g) γr))))
  · imodintro
    iintro ⟨He, H⟩
    isplit
    · iframe He H
    · icases H with (H | H)
      · ileft
        iframe He H
      · iright
        iframe He H
  iapply guarAt_and $$ [] []
  · iapply h1
  · iapply guarAt_or $$ [] []
    · iapply h2
    · iapply guarAt_weaken (H := ∃ₜ g : Nat, TrProp.state (fun σ _ => σ.gen = g) ∧ₜ
          □ₜ resvSpec g ∧ₜ □ₜ (eraReadings g).spec)
        (G := TrProp.state (fun σ _ => σ.gen = g) ∧ₜ □ₜ resvSpec g ∧ₜ □ₜ (eraReadings g).spec)
        (fun _ h => ⟨g, h⟩)
      iapply h3

end Events

end Lantana.ToyMach

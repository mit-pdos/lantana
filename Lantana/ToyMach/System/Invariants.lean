/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.ToyMach.Rules
public import Lantana.ToyMach.System.EraRegistry

/-! # ToyMach: the invariants of the safety properties

The other halves of the mirrors, for the proofs of the toy's programs, under the namespaces of
`toyN`: an invariant per era on what was sent, an "always" formula per era on the reservation,
whose reading is `resvSpec`, with the rules of a hart's reserve and release under it, and the
global "always" formula on the events, whose reading `toySpec` has the reading of the current
era's group.  Each content has a rank and is stored natively.
See `docs/toymach.md`, §4.1. -/

@[expose] public noncomputable section

namespace Lantana.ToyMach

open Iris Iris.BI Iris.ProofMode NoStepIndex
open scoped Lantana.TrProp

variable {GF : WorldSig} [InvGS GF] [ModelGS Idx GF] [TemporalGS Expr State Event GF]
  [ToyGS GF]

/-! ## The namespaces -/

/-- The namespace of the global invariant on the events. -/
def eventsN : Namespace := toyN.@"events"

/-- The namespace of the eras' invariants on what was sent: era `g`'s is `sendN.@g`. -/
def sendN : Namespace := toyN.@"send"

/-- The namespace of the eras' invariants on the reservation: era `g`'s is `resvN.@g`. -/
def resvN : Namespace := toyN.@"resv"

theorem eventsN_subset : (↑eventsN : CoPset) ⊆ ⊤ := fun _ _ => CoPset.mem_full

theorem sendN_subset (g : Nat) : (↑(sendN.@g) : CoPset) ⊆ ⊤ := fun _ _ => CoPset.mem_full

theorem resvN_subset (g : Nat) : (↑(resvN.@g) : CoPset) ⊆ ⊤ := fun _ _ => CoPset.mem_full

/-! ## What was sent -/

/-- Half of what the primary of an era has sent, at the name `γ`. -/
def sentVar (γ : GName) (bs : List Nat) : IProp GF := γ ↪VAR{.own (1 : Qp).half} bs

omit [InvGS GF] [ModelGS Idx GF] [TemporalGS Expr State Event GF] in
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

omit [InvGS GF] [ModelGS Idx GF] [TemporalGS Expr State Event GF] in
theorem sentVar_alloc :
    ⊢@{IProp GF} |==> ∃ γ, sentVar γ [] ∗ sentVar γ [] := by
  unfold sentVar
  iapply ghost_var_alloc_halves

/-- The content of an era's invariant on what was sent: the queue, a quarter of the bytes the era
has emitted and what the primary has sent; the emitted bytes followed by the queue are what was
sent, a prefix of `1, 2`. -/
def sendContent (γs : EraNames) (γ : GName) : IProp GF :=
  iprop(∃ q bs sent, queueVar γs q ∗ outShare γs (1 : Qp).half.half bs ∗ sentVar γ sent ∗
    ⌜bs ++ q = sent ∧ sent <+: [1, 2]⌝)

instance sentVar_hasRank (γ : GName) (bs : List Nat) :
    HasRank (sentVar (GF := GF) γ bs) Rank.zero := by
  unfold sentVar
  infer_instance

instance sendContent_hasRank (γs : EraNames) (γ : GName) :
    HasRank (sendContent (GF := GF) γs γ) Rank.zero := by
  unfold sendContent
  infer_instance

instance intoExists_sendContent (γs : EraNames) (γ : GName) :
    IntoExists (sendContent (GF := GF) γs γ) fun q => iprop(∃ bs sent, queueVar γs q ∗
      outShare γs (1 : Qp).half.half bs ∗ sentVar γ sent ∗ ⌜bs ++ q = sent ∧ sent <+: [1, 2]⌝) :=
  ⟨.rfl⟩

omit [InvGS GF] [ModelGS Idx GF] [TemporalGS Expr State Event GF] in
theorem sendContent_join {γs : EraNames} {γ : GName} {q bs sent : List Nat} :
    queueVar γs q ⊢@{IProp GF} outShare γs (1 : Qp).half.half bs -∗ sentVar γ sent -∗
      ⌜bs ++ q = sent ∧ sent <+: [1, 2]⌝ -∗ sendContent γs γ := by
  iintro Hq Hb Hs %h
  unfold sendContent
  iexists q, bs, sent
  iframe Hq Hb Hs
  ipureintro
  exact h

/-- The invariant of era `g` on what was sent. -/
def sendInv (g : Nat) (γs : EraNames) (γ : GName) : IProp GF :=
  inv (sendN.@g) (sendContent γs γ)

instance sendInv_persistent (g : Nat) (γs : EraNames) (γ : GName) :
    Persistent (sendInv (GF := GF) g γs γ) := by
  unfold sendInv
  infer_instance

instance sendInv_hasRank (g : Nat) (γs : EraNames) (γ : GName) :
    HasRank (sendInv (GF := GF) g γs γ) (Rank.succ Rank.zero) := by
  unfold sendInv
  infer_instance

omit [InvGS GF] [ModelGS Idx GF] [TemporalGS Expr State Event GF] in
theorem eventsVar_agree (es₁ es₂ : List Event) :
    (eventsVar es₁ : IProp GF) ⊢ eventsVar es₂ -∗ ⌜es₁ = es₂⌝ := by
  unfold eventsVar
  iintro H₁ H₂
  iapply ghost_var_agree _ _ _ _ _ $$ H₁ H₂

omit [InvGS GF] [ModelGS Idx GF] [TemporalGS Expr State Event GF] in
theorem resvVar_agree (γs : EraNames) (r₁ r₂ : Option HartId) :
    (resvVar γs r₁ : IProp GF) ⊢ resvVar γs r₂ -∗ ⌜r₁ = r₂⌝ := by
  unfold resvVar
  iintro H₁ H₂
  iapply ghost_var_agree _ _ _ _ _ $$ H₁ H₂

/-! ## The reservation of an era -/

/-- The content of an era's formula on the reservation: the names of the era, and the
reservation, which is not the primary's. -/
def resvContent (g : Nat) (γs : EraNames) : IProp GF :=
  iprop(eraName g γs ∗ ∃ r, resvVar γs r ∗ ⌜r ≠ some HartId.primary⌝)

instance resvContent_hasRank (g : Nat) (γs : EraNames) :
    HasRank (resvContent (GF := GF) g γs) Rank.zero := by
  unfold resvContent
  infer_instance

instance intoSep_resvContent (g : Nat) (γs : EraNames) :
    IntoSep (resvContent (GF := GF) g γs) (eraName g γs)
      iprop(∃ r, resvVar γs r ∗ ⌜r ≠ some HartId.primary⌝) := ⟨.rfl⟩

omit [InvGS GF] [ModelGS Idx GF] [TemporalGS Expr State Event GF] in
theorem resvContent_join {g : Nat} {γs : EraNames} {r : Option HartId} :
    eraName g γs ⊢@{IProp GF} resvVar γs r -∗ ⌜r ≠ some HartId.primary⌝ -∗ resvContent g γs := by
  iintro #Hn Hr %h
  unfold resvContent
  iframe Hn
  iexists r
  iframe Hr
  ipureintro
  exact h

/-- The "always" formula of era `g` on the reservation. -/
def resvAlways (g : Nat) (γs : EraNames) : IProp GF :=
  alwaysIGuar (resvN.@g) (resvContent g γs) (resvSpec g)

instance resvAlways_persistent (g : Nat) (γs : EraNames) :
    Persistent (resvAlways (GF := GF) g γs) := by
  unfold resvAlways
  infer_instance

instance resvAlways_hasRank (g : Nat) (γs : EraNames) :
    HasRank (resvAlways (GF := GF) g γs) (Rank.succ Rank.zero) := by
  unfold resvAlways
  infer_instance

omit [InvGS GF] [TemporalGS Expr State Event GF] in
theorem resvContent_fact (g : Nat) (γs : EraNames) (σ : State) (es : List Event)
    (tp : ThreadPool Expr) :
    stateInterp σ es tp ∗ resvContent g γs ⊢@{IProp GF}
      ⌜σ.Live g → σ.m.resv ≠ some .primary⌝ := by
  rw [stateInterp_eq]
  unfold resvContent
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

theorem guar_resvContent (g : Nat) (γs : EraNames) :
    ⊢@{IProp GF} resvContent g γs ⊨ₜ resvSpec g :=
  guarAt_state _ _ (resvContent_fact g γs)

/-! ### A hart's reserve and release -/

section Rules

variable [TemporalInterp Expr State Event GF] {rh gh : lwp.Hyp Expr Val GF} {γs : EraNames}
  {g : Nat} {i : ThreadId} {c : Idx → Nat} {B : OblIds}

theorem wpHartAt_reserve_resvAlways {k : Prog} :
    resvAlways g γs ⊢@{IProp GF} wpHartAt γs g .secondary i c B k gh gh -∗
      wpHartAt γs g .secondary i c B (.reserve k) rh gh := by
  have hN := resvN_subset g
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
  · iapply resvContent_join $$ Hn Hr
    ipureintro
    exact nofun
  imodintro
  iexact K

theorem wpHartAt_release_resvAlways {h : HartId} {k : Prog} :
    resvAlways g γs ⊢@{IProp GF} wpHartAt γs g h i c B k gh gh -∗
      wpHartAt γs g h i c B (.release k) rh gh := by
  have hN := resvN_subset g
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
  · iapply resvContent_join $$ Hn Hr
    ipureintro
    exact nofun
  imodintro
  iexact K

end Rules

/-! ## The events -/

/-- The content of the global formula: half of the events so far, which are well formed, and,
while an era is open, the records of that era's formula on the reservation and of its crash
registry. -/
def toyContent : IProp GF :=
  iprop(∃ es g, eventsVar es ∗
    (⌜EraBytes es g none⌝ ∨ ∃ bs γs γr, ⌜EraBytes es g (some bs)⌝ ∗ resvAlways g γs ∗
      CrashRegistry.registry (eraSpec g) γr))

instance toyContent_hasRank :
    HasRank (toyContent (GF := GF)) (Rank.succ (Rank.succ Rank.zero)) := by
  unfold toyContent
  infer_instance

instance intoExists_toyContent :
    IntoExists (toyContent (GF := GF)) fun es => iprop(∃ g, eventsVar es ∗
      (⌜EraBytes es g none⌝ ∨ ∃ bs γs γr, ⌜EraBytes es g (some bs)⌝ ∗ resvAlways g γs ∗
        CrashRegistry.registry (eraSpec g) γr)) := ⟨.rfl⟩

theorem toyContent_off {es : List Event} {g : Nat} (h : EraBytes es g none) :
    eventsVar es ⊢@{IProp GF} toyContent := by
  iintro He
  unfold toyContent
  iexists es, g
  iframe He
  ileft
  ipureintro
  exact h

theorem toyContent_on {es : List Event} {g : Nat} {bs : List Nat} {γs : EraNames}
    {γr : CrashRegistry.Names} (h : EraBytes es g (some bs)) :
    eventsVar es ⊢@{IProp GF} resvAlways g γs -∗ CrashRegistry.registry (eraSpec g) γr -∗
      toyContent := by
  iintro He #Hr #HR
  unfold toyContent
  iexists es, g
  iframe He
  iright
  iexists bs, γs, γr
  iframe Hr HR
  ipureintro
  exact h

/-- The global "always" formula of the toy. -/
def toyAlways : IProp GF := alwaysIGuar eventsN toyContent toySpec

instance toyAlways_persistent : Persistent (toyAlways (GF := GF)) := by
  unfold toyAlways
  infer_instance

instance toyAlways_hasRank :
    HasRank (toyAlways (GF := GF)) (Rank.succ (Rank.succ (Rank.succ Rank.zero))) := by
  unfold toyAlways
  infer_instance

theorem guar_toyContent : ⊢@{IProp GF} toyContent ⊨ₜ toySpec := by
  unfold toyContent toySpec
  iapply guarAt_exists_ghost
  iintro %es
  iapply guarAt_exists_ghost
  iintro %g
  have h1 : ⊢@{IProp GF} iprop(eventsVar es ∗ (⌜EraBytes es g none⌝ ∨
      ∃ bs γs γr, ⌜EraBytes es g (some bs)⌝ ∗ resvAlways g γs ∗
        CrashRegistry.registry (eraSpec g) γr)) ⊨ₜ
        TrProp.stateEvents (fun _ es _ => EventsWellFormed es) := by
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
  have h2 : ⊢@{IProp GF} iprop(eventsVar es ∗ ⌜EraBytes es g none⌝) ⊨ₜ
      TrProp.state (fun σ _ => σ.pow = false) := by
    refine guarAt_state _ _ fun σ es' tp => ?_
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
      (TrProp.state (fun σ _ => σ.gen = g) ∧ₜ □ₜ resvSpec g ∧ₜ □ₜ (eraReadings g).spec) := by
    have h3a : ⊢@{IProp GF} iprop(eventsVar es ∗ ∃ bs, ⌜EraBytes es g (some bs)⌝) ⊨ₜ
        TrProp.state (fun σ _ => σ.gen = g) := by
      refine guarAt_state _ _ fun σ es' tp => ?_
      rw [stateInterp_eq]
      iintro ⟨⟨%hS, Hm, Hl⟩, He, %bs, %h⟩
      iunfold stateMirrors at Hm
      icases Hm with ⟨-, -, He', -⟩
      icases eventsVar_agree _ _ $$ He He' with %h'
      subst h'
      ipureintro
      exact (h.eras_eq hS.eras).1
    have h3b : ⊢@{IProp GF} iprop(∃ γs, resvAlways g γs) ⊨ₜ □ₜ resvSpec g := by
      iapply guarAt_exists_ghost
      iintro %γs
      unfold resvAlways
      exact guarAt_alwaysIGuarAt (Rank.lt_succ _)
    have h3c : ⊢@{IProp GF} iprop(∃ γr, CrashRegistry.registry (eraSpec g) γr) ⊨ₜ
        □ₜ (eraReadings g).spec := by
      iapply guarAt_exists_ghost
      iintro %γr
      exact guarAt_alwaysIGuarAt (Rank.lt_succ _)
    iapply guar_mono (P := iprop((eventsVar es ∗ ∃ bs, ⌜EraBytes es g (some bs)⌝) ∧
      ((∃ γs, resvAlways g γs) ∗ ∃ γr, CrashRegistry.registry (eraSpec g) γr))) Rank.le_rfl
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
    iapply guar_and (Rank.zero_le _) Rank.le_rfl $$ [] []
    · iapply h3a
    · iapply guar_sep (Rank.le_succ _) Rank.le_rfl $$ [] []
      · iapply h3b
      · iapply h3c
  iapply guar_mono (P := iprop((eventsVar es ∗ (⌜EraBytes es g none⌝ ∨
      ∃ bs γs γr, ⌜EraBytes es g (some bs)⌝ ∗ resvAlways g γs ∗
        CrashRegistry.registry (eraSpec g) γr)) ∧
      ((eventsVar es ∗ ⌜EraBytes es g none⌝) ∨
        (eventsVar es ∗ ∃ bs γs γr, ⌜EraBytes es g (some bs)⌝ ∗ resvAlways g γs ∗
          CrashRegistry.registry (eraSpec g) γr)))) Rank.le_rfl
  · imodintro
    iintro ⟨He, H⟩
    isplit
    · iframe He H
    · icases H with (H | H)
      · ileft
        iframe He H
      · iright
        iframe He H
  iapply guar_and Rank.le_rfl Rank.le_rfl $$ [] []
  · iapply h1
  · iapply guar_or (Rank.zero_le _) Rank.le_rfl $$ [] []
    · iapply h2
    · iapply guarAt_weaken (G := TrProp.state (fun σ _ => σ.gen = g) ∧ₜ □ₜ resvSpec g ∧ₜ
          □ₜ (eraReadings g).spec)
        (fun _ h => ⟨g, h⟩)
      iapply h3

end Lantana.ToyMach

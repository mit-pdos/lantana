/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.ToyMach.System.Wait

/-! # ToyMach: the two harts with their promises

The two harts at the bills the power-on gives them, each with one promise in the era's crash
registry, and the invariant on the flag that they share, the invariant of a code at the level of
the signature. The primary (`primary_spec`) stores the flag and discharges its promise in front of
its last jump; the secondary (`secondary_spec`) waits on the primary's promise, then on the
visibility of the flag, and discharges its own at its halt. The reserve of each promise pays the
boundaries of the hart's instructions.
See `docs/toymach.md`, §8.

## Main statements
`storesQuarter`, `storeContent`, `storeInv`, `wpHartAt_discharge`, `wpHartAt_halt_discharge`,
`primaryReserve`, `primaryPromise`, `storeInv_alloc`, `primary_store`, `primary_spec`,
`secondaryReserve`, `storesSnap_of_discharged`, `spin_wait_flagStored`, `secondary_spec` -/

@[expose] public noncomputable section

namespace Lantana.ToyMach

open Iris Iris.BI Iris.ProofMode Iris.Std NoStepIndex NoStepIndex.Formula
open Lantana.Model
open Ordinals (Ordinal)
open scoped Lantana.Measure Lantana.TrProp

variable {S : Sig} {G : S.Know}

/-! ## A quarter of the stores -/

/-- A quarter of the authority over the stores of an era. -/
def storesQuarter (γs : EraNames) (l : List Nat) : S.iProp :=
  γs.stores ↪●ML{.own (1 : Qp).half.half} l

/-- A quarter of the stores lives in the base. -/
instance storesQuarter_hasRank (γs : EraNames) (l : List Nat) :
    HasRank (storesQuarter (S := S) γs l) Rank.zero := by
  unfold storesQuarter
  infer_instance

/-- Half of the stores of an era is two quarters. -/
theorem storesHalf_quarters (γs : EraNames) (l : List Nat) :
    storesHalf γs l ⊣⊢@{S.iProp} storesQuarter γs l ∗ storesQuarter γs l := by
  unfold storesHalf storesQuarter
  have h := (monoListAuth_fractional (B := S.Base) (GF := S.GF) γs.stores l).fractional
    (1 : Qp).half.half (1 : Qp).half.half
  rw [Qp.half_add_half] at h
  exact h

/-- A quarter and a half of the stores of an era agree. -/
theorem storesQuarter_agree (γs : EraNames) (l₁ l₂ : List Nat) :
    storesQuarter (S := S) γs l₁ ⊢ storesHalf γs l₂ -∗ ⌜l₁ = l₂⌝ := by
  unfold storesQuarter storesHalf
  iintro H₁ H₂
  ihave %h := monoList_auth_agree $$ [$H₁ $H₂]
  ipureintro
  exact h.2

/-- A snapshot of the stores of an era is a prefix of a quarter of them. -/
theorem storesQuarter_snap_prefix (γs : EraNames) (l l' : List Nat) :
    storesQuarter (S := S) γs l ⊢ storesSnap γs l' -∗ ⌜l' <+: l⌝ := by
  unfold storesQuarter storesSnap
  iintro H #Hs
  ihave %h := monoList_auth_lb_valid $$ [$H $Hs]
  ipureintro
  exact h.2

/-! ## The invariant on the flag -/

/-- The namespace of the eras' invariants on the flag: era `g`'s is `storeN.@g`. -/
abbrev storeN : Namespace := toyN.@"store"

section Store
variable [GhostMapIn OblId (Promise × Parent) OblMap S.Base]

/-- The content of era `g`'s invariant on the flag: a quarter of the stores at `[0]` and the
record of the primary's promise `k`, before the primary's store; half of the stores at `[0, 1]`,
after it. -/
abbrev storeContent (g : Nat) (γs : EraNames) (γr : CrashRegistry.Names) (k : OblId) : S.Code :=
  code((storesQuarter γs [0] ∗
      CrashRegistry.own γr k Promise.flagStored (.thread (3 * g + 1))) ∨
    storesHalf γs [0, 1])

/-- The content of the invariant on the flag before the primary's store. -/
theorem storeContent_before {g : Nat} {γs : EraNames} {γr : CrashRegistry.Names} {k : OblId} :
    storesQuarter γs [0] ⊢@{S.iProp}
      CrashRegistry.own γr k Promise.flagStored (.thread (3 * g + 1)) -∗
      (storeContent g γs γr k).pred G := by
  dsimp only
  iintro Hq Hown
  ileft
  iframe Hq Hown

/-- The content of the invariant on the flag after the primary's store. -/
theorem storeContent_after {g : Nat} {γs : EraNames} {γr : CrashRegistry.Names} {k : OblId} :
    storesHalf γs [0, 1] ⊢@{S.iProp} (storeContent g γs γr k).pred G := by
  dsimp only
  iintro Hs
  iright
  iexact Hs

/-- The invariant on the flag of era `g`, with the layer of the primary's promise `k`. -/
def storeInv (g : Nat) (γs : EraNames) (γr : CrashRegistry.Names) (k : OblId) : S.iProp :=
  iprop((storeContent g γs γr k).handle ↑(storeN.@g) ∗ Wit.layer k 0)

/-- The invariant on the flag is persistent. -/
instance storeInv_persistent (g : Nat) (γs : EraNames) (γr : CrashRegistry.Names) (k : OblId) :
    Persistent (storeInv (S := S) g γs γr k) := by
  unfold storeInv
  infer_instance

/-- The proof mode takes the invariant on the flag apart into its handle and the layer. -/
instance intoAnd_storeInv (p : Bool) (g : Nat) (γs : EraNames) (γr : CrashRegistry.Names)
    (k : OblId) :
    IntoAnd p (storeInv (S := S) g γs γr k) ((storeContent g γs γr k).handle ↑(storeN.@g))
      (Wit.layer k 0) :=
  inferInstanceAs
    (IntoAnd p iprop((storeContent (S := S) g γs γr k).handle ↑(storeN.@g) ∗ Wit.layer k 0) _ _)

/-- The content of the invariant on the flag bounds every snapshot of the stores by `[0, 1]`,
given one at `[0, 1]`. -/
theorem storeContent_snap_prefix (g : Nat) (γs : EraNames) (γr : CrashRegistry.Names) (k : OblId)
    (l : List Nat) :
    (storeContent g γs γr k).pred G ⊢@{S.iProp} storesSnap γs [0, 1] -∗ storesSnap γs l -∗
      ⌜l <+: [0, 1]⌝ := by
  dsimp only
  iintro (⟨Hq, -⟩ | Hs) #Hsn #Hsl
  · ihave %h := storesQuarter_snap_prefix _ _ _ $$ Hq Hsn
    exact absurd h.length_le (by decide)
  · iapply storesHalf_snap_prefix _ _ _ $$ Hs Hsl

end Store

/-- An era's invariant on the flag is apart from the era's registry. -/
theorem storeN_subset_diff_regN (g : Nat) :
    (↑(storeN.@g) : NSet Name) ⊆ ⊤ \ ↑(eraSpec S g).regN := by
  change (↑(storeN.@g) : NSet Name) ⊆ ⊤ \ ↑((eraRegN.@g).@"reg")
  solve_ndisj

/-! ## A hart's promise in front of an instruction -/

section Discharge
variable [Component (GenMap (GhostVarR (List CrashRegistry.Member))) S.Base]
  [GhostMapIn Parent OblIds ParentMap S.Base] [GhostMapIn OblId (Promise × Parent) OblMap S.Base]
  [Component (GenMap (MonoList (DiscreteO (OblId × Promise)))) S.Base]
  {rh gh : LConf S.Base S.GF Expr Val → S.iProp}

/-- A hart discharges its promise in front of an instruction, with a resource that guarantees the
promise's goal and keeps the registry's link; it goes on at the empty bill. -/
theorem wpHartAt_discharge {γs : EraNames} {g : Nat} {h : HartId} {i : ThreadId}
    {c : Idx → Nat} {γr : CrashRegistry.Names} {k : OblId} {t : Promise} {R : S.iProp}
    {m : Prog} (hR : ⊢ S.guarAt G 0 R ((eraSpec S g).goal t))
    (hlink : ∀ tags : OblMap Promise, get? tags k = some t →
      R ⊢ ((eraSpec S g).link tags).pred G -∗ ((eraSpec S g).link (delete tags k)).pred G) :
    CrashRegistry.registry (eraSpec S g) γr ⊢ R -∗
      CrashRegistry.kids γr (.thread i) {k} -∗ CrashRegistry.own γr k t (.thread i) -∗
      CrashRegistry.kids γr (.obl k) ∅ -∗
      (∃ P, CrashRegistry.promisePers (eraSpec S g) k t P) -∗
      S.wpHartAt G γs g h i c ∅ m rh gh -∗ S.wpHartAt G γs g h i c {k} m rh gh := by
  have hN : (↑(eraSpec S g).N : NSet Name) ⊆ ⊤ := NSet.subset_univ _
  iintro #Hr HR Hk Hown Hkk ⟨%P, #U⟩ Hwp
  iapply wpThreadAt_bill
  iintro Hb
  imod CrashRegistry.registry_acc ((eraSpec S g).regN_subset hN) $$ Hr with ⟨H, Hclose⟩
  icases H with (⟨%tags, Ho, HL⟩ | #HD)
  · icases CrashRegistry.get?_of_own $$ Ho Hown with ⟨%ht, Ho, Hown⟩
    imod CrashRegistry.promise_discharge_drop ((eraSpec S g).oblN_ndot_subset_diff hN k)
      $$ Ho Hown Hkk Hk U [] HR with ⟨Ho, -, HR, #Hd⟩
    · iapply hR
    imod Hclose $$ [Ho HL HR] with -
    · ileft
      iexists delete tags k
      iframe Ho
      iapply hlink tags ht $$ HR HL
    imod billIs_erase_discharged $$ Hb Hd with Hb
    imodintro
    iexists ∅
    rw [OblIds.erase_singleton] at *
    iframe Hb Hwp
  · imod Hclose $$ [] with -
    · iright
      iexact HD
    imodintro
    iexists {k}
    iframe Hb
    rw [eraSpec_dead]
    iapply wpHartAt_of_eraOver γs g h m $$ HD

/-- A hart at its halt discharges its promise and halts at the empty bill. -/
theorem wpHartAt_halt_discharge {γs : EraNames} {g : Nat} {h : HartId} {i : ThreadId}
    {c : Idx → Nat} {γr : CrashRegistry.Names} {k : OblId} {t : Promise} {R : S.iProp}
    (hR : ⊢ S.guarAt G 0 R ((eraSpec S g).goal t))
    (hlink : ∀ tags : OblMap Promise, get? tags k = some t →
      R ⊢ ((eraSpec S g).link tags).pred G -∗ ((eraSpec S g).link (delete tags k)).pred G) :
    CrashRegistry.registry (eraSpec S g) γr ⊢ R -∗
      CrashRegistry.kids γr (.thread i) {k} -∗ CrashRegistry.own γr k t (.thread i) -∗
      CrashRegistry.kids γr (.obl k) ∅ -∗
      (∃ P, CrashRegistry.promisePers (eraSpec S g) k t P) -∗
      S.wpHartAt G γs g h i c {k} .halt rh gh := by
  iintro #Hr HR Hk Hown Hkk HP
  iapply wpHartAt_discharge hR hlink $$ Hr HR Hk Hown Hkk HP
  iapply wpHartAt_halt

end Discharge

/-! ## The primary -/

/-- The reserve of the primary's promise: the boundaries of its three instructions to the flag's
store. -/
def primaryReserve : Measure := lapMeasure 3

section PrimaryPromise
variable [GhostMapIn Parent OblIds ParentMap S.Base]
  [GhostMapIn OblId (Promise × Parent) OblMap S.Base]

/-- What the primary holds of its promise while the invariant on the flag holds the promise's
record: the records of the children, the persistent part of the promise and a reserve of its
fuel. -/
def primaryPromise (γr : CrashRegistry.Names) (g : Nat) (k : OblId) (μ : Measure) : S.iProp :=
  iprop(CrashRegistry.kids γr (.thread (3 * g + 1)) {k} ∗ CrashRegistry.kids γr (.obl k) ∅ ∗
    (∃ P, CrashRegistry.promisePers (eraSpec S g) k Promise.flagStored P) ∗ Obl.fuel k 0 μ)

/-- The invariant on the flag, allocated from the proofs' half of the stores at the reset machine
and the primary's promise; the primary keeps a quarter of the stores. -/
theorem storeInv_alloc (g : Nat) (γs : EraNames) (γr : CrashRegistry.Names) (k : OblId)
    (μ : Measure) {E : NSet Name} :
    storesHalf γs [0] ⊢@{S.iProp} eraPromise γr g (3 * g + 1) k .flagStored μ -∗
      S.fupdAt G E E
        iprop(storeInv g γs γr k ∗ storesQuarter γs [0] ∗ primaryPromise γr g k μ) := by
  iintro Hl Hp
  icases Hp with ⟨Hk, Hown, Hkk, HP, #W, Hf⟩
  rw [eraSpec_layer_flagStored]
  icases (storesHalf_quarters γs [0]).1 $$ Hl with ⟨Hq, Hq'⟩
  imod Code.handle_alloc (storeContent g γs γr k) G ↑(storeN.@g) $$ [Hq' Hown] with #Hinv
  · iapply storeContent_before (G := G) $$ Hq' Hown
  imodintro
  iframe Hq
  isplitr [Hk Hkk HP Hf]
  · iunfold storeInv
    iframe Hinv
    iexact W
  · iunfold primaryPromise
    iframe Hk Hkk HP Hf

end PrimaryPromise

section PrimaryStore
variable [GhostMapIn OblId (Promise × Parent) OblMap S.Base]
  {rh gh : LConf S.Base S.GF Expr Val → S.iProp}

/-- The primary's store through the invariant on the flag leaves the stores at `[0, 1]`; a blocked
store is the same goal again, by coinduction. -/
theorem primary_store {g : Nat} {γs : EraNames} {γr : CrashRegistry.Names} {k : OblId}
    {i : ThreadId} {c : Idx → Nat} :
    storesQuarter γs [0] ⊢ (storeContent g γs γr k).handle ↑(storeN.@g) -∗
      (storesSnap γs [0, 1] -∗
        CrashRegistry.own γr k Promise.flagStored (.thread (3 * g + 1)) -∗
        S.wpHartAt G γs g .primary i c {k} (.jump .stop) gh gh) -∗
      S.wpHartAt G γs g .primary i c {k} (.store 1 (.jump .stop)) rh gh := by
  iintro Hq #HI K
  iapply (wpHartAt_coind (rh := rh) (gh := gh) (c := fun _ : Unit => c) (D := fun _ => {k})
    (m := fun _ => .store 1 (.jump .stop))
    (I := fun _ => iprop(storesQuarter γs [0] ∗ (storesSnap γs [0, 1] -∗
      CrashRegistry.own γr k Promise.flagStored (.thread (3 * g + 1)) -∗
      S.wpHartAt G γs g .primary i c {k} (.jump .stop) gh gh)))) $$ [] %() [Hq K]
  rotate_left
  · iframe Hq K
  iintro !> %gh' %hg #IH %_ ⟨Hq, K⟩
  iapply wpHartAt_store_acc
  iinv HI with HC Hclose₁
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hclose
  icases HC with (⟨Hq', Hown⟩ | Hs)
  · ihave Hl := (storesHalf_quarters γs [0]).2 $$ [Hq Hq']
    · iframe Hq Hq'
    iexists [0]
    iframe Hl
    isplit
    · rw [show ([0] ++ [1] : List Nat) = [0, 1] from rfl]
      iintro Hl
      ihave #Hsn := storesHalf_snap $$ Hl
      imod Hclose
      imod Hclose₁ $$ [Hl] with -
      · iapply storeContent_after (G := G) $$ Hl
      imodintro
      iapply wpThreadAt_hyp_mono hg hg
      iapply K $$ Hsn Hown
    · iintro Hl
      icases (storesHalf_quarters γs [0]).1 $$ Hl with ⟨Hq, Hq'⟩
      imod Hclose
      imod Hclose₁ $$ [Hq' Hown] with -
      · iapply storeContent_before (G := G) $$ Hq' Hown
      imodintro
      iapply IH $$ %() [Hq K]
      iframe Hq K
  · ihave %h := storesQuarter_agree _ _ _ $$ Hq Hs
    cases h

end PrimaryStore

section Primary
variable [Component (GenMap (GhostVarR (List CrashRegistry.Member))) S.Base]
  [GhostMapIn Parent OblIds ParentMap S.Base] [GhostMapIn OblId (Promise × Parent) OblMap S.Base]
  [Component (GenMap (MonoList (DiscreteO (OblId × Promise)))) S.Base]
  [Component (GenMap (GhostVarR (List Nat))) S.Base]
  {rh gh : LConf S.Base S.GF Expr Val → S.iProp}

/-- The primary sends `1` and `2`, stores the flag, discharges its promise in front of its last
jump and halts at the empty bill; its reserve pays the boundaries of its instructions. -/
theorem primary_spec (g : Nat) (γs : EraNames) (γ : GName) (γr : CrashRegistry.Names)
    (k : OblId) :
    CrashRegistry.registry (eraSpec S g) γr ⊢ storeInv g γs γr k -∗ sendInv g γs γ -∗
      sentVar γ [] -∗ storesQuarter γs [0] -∗ primaryPromise γr g k primaryReserve -∗
      S.wpHartAt G γs g .primary (3 * g + 1) (fun _ => 0) {k} primaryProg rh gh := by
  iintro #Hr #HI #Hs Hp Hq Hpp
  icases HI with ⟨#HI, -⟩
  iunfold primaryPromise at Hpp
  icases Hpp with ⟨Hk, Hkk, #HP, Hf⟩
  unfold primaryReserve
  ihave Hlap := lapFuels_singleton k 0 3 $$ Hf
  icases (lapFuels_succ {k} 2).1 $$ Hlap with ⟨Hf₁, Hlap⟩
  icases (lapFuels_succ {k} 1).1 $$ Hlap with ⟨Hf₂, Hlap⟩
  icases (lapFuels_succ {k} 0).1 $$ Hlap with ⟨Hf₃, -⟩
  unfold primaryProg
  iunfold sendInv at Hs
  iapply wpHartAt_jump $$ Hf₁
  simp only [code]
  iapply wpHartAt_send_acc
  iinv Hs with HS Hclose₁
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hclose
  icases HS with ⟨%q, %bs, %sent, Hq', Hb, Hsent, %⟨hsent, -⟩⟩
  iexists q
  iframe Hq'
  iintro Hq'
  imod sentVar_update _ _ _ [1] $$ Hsent Hp with ⟨%h, Hsent, Hp⟩
  subst h
  imod Hclose
  imod Hclose₁ $$ [Hq' Hb Hsent] with -
  · iapply sendContent_join (G := G) $$ Hq' Hb Hsent
    ipureintro
    refine ⟨?_, ⟨[2], rfl⟩⟩
    rw [← List.append_assoc, hsent, List.nil_append]
  imodintro
  iapply wpHartAt_jump $$ Hf₂
  simp only [code]
  iapply wpHartAt_send_acc
  iinv Hs with HS Hclose₁
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hclose
  icases HS with ⟨%q, %bs, %sent, Hq', Hb, Hsent, %⟨hsent, -⟩⟩
  iexists q
  iframe Hq'
  iintro Hq'
  imod sentVar_update _ _ _ [1, 2] $$ Hsent Hp with ⟨%h, Hsent, Hp⟩
  subst h
  imod Hclose
  imod Hclose₁ $$ [Hq' Hb Hsent] with -
  · iapply sendContent_join (G := G) $$ Hq' Hb Hsent
    ipureintro
    refine ⟨?_, List.prefix_refl _⟩
    rw [← List.append_assoc, hsent]
    rfl
  imodintro
  iapply wpHartAt_jump $$ Hf₃
  simp only [code]
  iapply primary_store $$ Hq HI
  iintro #Hsn Hown
  iapply wpThreadAt_eraName
  iintro #Hera
  iapply wpHartAt_discharge (R := iprop(eraName g γs ∗ storesSnap γs [0, 1]))
    (guar_storesSnap_flagStored g γs)
    (fun _ ht => wand_intro (sep_elim_right.trans (eraSpec_link_delete_flagStored ht)))
    $$ Hr [] Hk Hown Hkk HP
  · iframe Hera Hsn
  iapply wpHartAt_jump $$ []
  · iapply Obl.fuels_empty
  simp only [code]
  iapply wpHartAt_halt

end Primary

/-! ## The secondary -/

/-- The reserve of the secondary's promise: the boundaries of its entry, of its first load and of
its exit, the packages of the witnesses of the primary's promise and of the flag's visibility, and
the lap that learns the primary's promise discharged, which gets no credit. -/
def secondaryReserve : Measure :=
  lapMeasure 2 + lapMeasure 3 * ▽ + (lapMeasure 3 + lapMeasure 3 * ▽) + lapMeasure 2

section Secondary
variable [Component (GenMap (GhostVarR (List CrashRegistry.Member))) S.Base]
  [GhostMapIn Parent OblIds ParentMap S.Base] [GhostMapIn OblId (Promise × Parent) OblMap S.Base]
  [Component (GenMap (MonoList (DiscreteO (OblId × Promise)))) S.Base]
  {rh gh : LConf S.Base S.GF Expr Val → S.iProp}

/-- Once the primary's promise is discharged, the invariant on the flag holds the stores at
`[0, 1]`, or the era is over. -/
theorem storesSnap_of_discharged {g : Nat} {γs : EraNames} {γr : CrashRegistry.Names}
    {k : OblId} :
    CrashRegistry.registry (eraSpec S g) γr ⊢ (storeContent g γs γr k).handle ↑(storeN.@g) -∗
      Obl.discharged k -∗ S.fupdAt G ⊤ ⊤ iprop(storesSnap γs [0, 1] ∨ eraOver g) := by
  have hN : (↑(eraSpec S g).N : NSet Name) ⊆ ⊤ := NSet.subset_univ _
  iintro #Hr #HI #Hd
  imod CrashRegistry.registry_acc ((eraSpec S g).regN_subset hN) $$ Hr with ⟨H, Hclose⟩
  icases H with (⟨%tags, Ho, HL⟩ | #HD)
  · iinv HI with HC Hclose'
    · exact ⟨storeN_subset_diff_regN g, trivial⟩
    icases HC with (⟨-, Hown⟩ | Hs)
    · iexfalso
      iapply CrashRegistry.own_discharged_false $$ Ho Hown Hd
    ihave #Hsn := storesHalf_snap $$ Hs
    imod Hclose' $$ [Hs] with -
    · iapply storeContent_after (G := G) $$ Hs
    imod Hclose $$ [Ho HL] with -
    · ileft
      iexists tags
      iframe Ho HL
    imodintro
    ileft
    iexact Hsn
  · imod Hclose $$ [] with -
    · iright
      iexact HD
    imodintro
    iright
    rw [eraSpec_dead]
    iexact HD

/-- The secondary's wait on the primary's promise: each lap's load observes it as an obligation
witness, by induction on the budget; once it is discharged, the wait for the flag. -/
theorem spin_wait_flagStored {g : Nat} {γs : EraNames} {γr : CrashRegistry.Names}
    {k₁ k₂ : OblId} {i : ThreadId} (α : Fuel) :
    ∀ c : Idx → Nat,
      CrashRegistry.registry (eraSpec S g) γr ⊢
        (storeContent g γs γr k₁).handle ↑(storeN.@g) -∗ Wit.layer k₁ 0 -∗ resvAlways g γs -∗
        Wit.fuels k₁ 0 α (lapPackage {k₂} 1 3) -∗ Obl.fuels {k₂} hartLarge -∗
        lapFuels {k₂} 3 -∗ Obl.fuel k₂ 1 (lapMeasure 3 * ▽) -∗
        (∀ c', S.wpHartAt G γs g .secondary i c' {k₂} (.jump .spinExit) gh gh) -∗
        S.wpHartAt G γs g .secondary i c {k₂} (code .spin) rh gh := by
  induction α using WellFounded.induction Ordinal.lt_wf generalizing rh with
  | h α IH =>
    intro c
    iintro #Hr #HI #Hl #Hres Hfu Hf Hpass Hp Hexit
    simp only [code]
    iapply wpHartAt_reserve_resvAlways $$ Hres
    iapply wpHartAt_jump $$ Hf
    simp only [code]
    iapply wpHartAt_load_obl_acc (R := {k₁}) $$ []
    · iapply Wit.layers_singleton k₁ 0 $$ Hl
    iapply fupd_mask_intro Std.LawfulSet.empty_subset
    iintro Hclose
    iintro %l %t' %v %_ - HW
    imod Hclose
    icases Wit.creds_singleton k₁ $$ HW with (Hcr | #Hd)
    · imod lapPackage_refill k₁ 0 α {k₂} 1 3 $$ Hfu Hcr with ⟨%α₀, %hlt, Hfu, Hlap⟩
      imodintro
      by_cases hv1 : v = 1
      · rw [ite_eq_left hv1]
        iapply Hexit
      · rw [ite_eq_right hv1]
        icases (lapFuels_succ {k₂} 2).1 $$ Hlap with ⟨Hf₁, Hlap⟩
        icases (lapFuels_succ {k₂} 1).1 $$ Hlap with ⟨Hf₂, Hlap⟩
        icases (lapFuels_succ {k₂} 0).1 $$ Hlap with ⟨Hf₃, -⟩
        iapply wpHartAt_jump $$ Hf₁
        simp only [code]
        iapply wpHartAt_release_resvAlways $$ Hres
        iapply wpHartAt_jump $$ Hf₂
        iapply IH α₀ hlt (loadCounts i t' c) $$ Hr HI Hl Hres Hfu Hf₃ Hpass Hp Hexit
    · imod storesSnap_of_discharged $$ Hr HI Hd with (#Hsn | #Ho)
      · imodintro
        by_cases hv1 : v = 1
        · rw [ite_eq_left hv1]
          iapply Hexit
        · rw [ite_eq_right hv1]
          icases (lapFuels_succ {k₂} 2).1 $$ Hpass with ⟨Hf₁, Hpass⟩
          icases (lapFuels_succ {k₂} 1).1 $$ Hpass with ⟨Hf₂, Hpass⟩
          icases (lapFuels_succ {k₂} 0).1 $$ Hpass with ⟨Hf₃, -⟩
          iapply wpHartAt_jump $$ Hf₁
          simp only [code]
          iapply wpHartAt_release_resvAlways $$ Hres
          iapply wpHartAt_jump $$ Hf₂
          iapply wpHartAt_wit_alloc (i := i) (f := .visible i 1) ⟨rfl, nofun⟩
          iintro %kw #Hw
          icases Fair.fuels_init kw _ _ $$ Hw with ⟨%α₁, Hfu'⟩
          iapply wpThreadAt_fupd
          imod lapPackage_fair_fill kw α₁ {k₂} 1 3 $$ Hfu' [Hp] with Hfu'
          · iapply BigSepS.bigSepS_singleton.mpr
            iexact Hp
          imodintro
          iapply spin_wait_inv (storeN.@g) _ (storeContent_snap_prefix (G := G) g γs γr k₁) _
            kw _ ((lapPackage_fuels {k₂} 1 3).trans BIUpdate.intro) α₁
            (loadCounts i t' c) rfl $$ Hsn HI Hres Hw Hfu' Hf₃ Hexit
      · imodintro
        iapply wpHartAt_of_eraOver γs g .secondary _ $$ Ho

/-- The secondary waits on the primary's promise and on the visibility of the flag, leaves its
loop, and at its halt records that it has halted, which discharges its promise. -/
theorem secondary_spec (g : Nat) (γs : EraNames) (γr : CrashRegistry.Names) (k₁ k₂ : OblId) :
    CrashRegistry.registry (eraSpec S g) γr ⊢ storeInv g γs γr k₁ -∗
      resvAlways g γs -∗ eraPromise γr g (3 * g + 2) k₂ .secHalts secondaryReserve -∗
      S.wpHartAt G γs g .secondary (3 * g + 2) (fun _ => 0) {k₂} secondaryProg rh gh := by
  iintro #Hr #HI #Hres Hp
  icases HI with ⟨#HI, #Hl⟩
  icases Hp with ⟨Hk, Hown, Hkk, #HP, -, Hf⟩
  rw [eraSpec_layer_secHalts]
  unfold secondaryReserve
  icases (Obl.fuel_add k₂ 1 _ (lapMeasure 2)).1 $$ Hf with ⟨Hf, Hex⟩
  icases (Obl.fuel_add k₂ 1 _ (lapMeasure 3 + lapMeasure 3 * ▽)).1 $$ Hf with ⟨Hf₁, Hf₂⟩
  icases (Obl.fuel_add k₂ 1 (lapMeasure 2) (lapMeasure 3 * ▽)).1 $$ Hf₁ with ⟨Hent, Hp₁⟩
  icases (Obl.fuel_add k₂ 1 (lapMeasure 3) (lapMeasure 3 * ▽)).1 $$ Hf₂ with ⟨Hpass, Hp₂⟩
  ihave Hent := lapFuels_singleton k₂ 1 2 $$ Hent
  icases (lapFuels_succ {k₂} 1).1 $$ Hent with ⟨Hj, Hent⟩
  icases (lapFuels_succ {k₂} 0).1 $$ Hent with ⟨Hj', -⟩
  unfold secondaryProg
  iapply wpHartAt_jump $$ Hj
  icases Wit.fuels_init k₁ 0 $$ Hl with ⟨%α, Hfu⟩
  iapply wpThreadAt_fupd
  imod lapPackage_fill k₁ 0 α {k₂} 1 3 Ordinal.zero_lt_one $$ Hfu [Hp₁] with Hfu
  · iapply BigSepS.bigSepS_singleton.mpr
    iexact Hp₁
  imodintro
  iapply spin_wait_flagStored α (fun _ => 0) $$ Hr HI Hl Hres Hfu Hj' [Hpass] Hp₂
  · iapply lapFuels_singleton k₂ 1 3 $$ Hpass
  iintro %c'
  iapply spin_exit $$ Hres [Hex]
  · iapply lapFuels_singleton k₂ 1 2 $$ Hex
  iapply wpHartAt_halted
  iintro #Hh
  iapply wpHartAt_halt_discharge (R := hartHalted (3 * g + 2) g .secondary)
    (guar_hartHalted_secHalts g)
    (fun _ ht => eraSpec_link_delete_secHalts ht)
    $$ Hr Hh Hk Hown Hkk HP

end Secondary

end Lantana.ToyMach

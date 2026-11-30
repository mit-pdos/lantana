/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.ToyMach.EraRegistry
public import Lantana.ToyMach.Wait

/-! # ToyMach: the two harts with their promises

The two harts' programs at the bills the power-on gives them, each with one promise in the era's
crash registry (`Lantana.ToyMach.EraRegistry`).

The invariant on the flag (`storeInv`).  The proofs' half of the era's stores is shared between
the primary and one invariant per era.  Before the primary's store, the invariant holds a quarter
of the stores at `[0]` and the record of the primary's promise `flagStored`, and the primary holds
the other quarter; after it, the invariant holds half of the stores, frozen at `[0, 1]`
(`storeContent`).  The primary's quarter rules out the second case at its store.  A discharged
promise rules out the first: a recorded promise is registered, and the registry holds half of its
assignment (`CrashRegistry.own_discharged_false`).  A snapshot of the stores at `[0, 1]` rules it
out too, so that the invariant bounds the stores by `[0, 1]` once they begin with it
(`storeContent_snap_prefix`).  The invariant is allocated from the primary's promise and the
proofs' half of the stores at the reset machine (`storeInv_alloc`).

A hart at its halt discharges its promise with a resource that guarantees the promise's goal,
cleans its bill and halts at the empty bill, or finds its era over (`wpHartAt_halt_discharge`).

The primary (`primary_spec`) sends its two bytes, which the ledger pays.  Its store, with a
fairness witness of its progress, pays a large unit of its promise for each attempt; a blocked
store's credit buys it back from the witness's package.  After the store it takes the record of
its promise out of the invariant and discharges the promise with a snapshot of the stores at
`[0, 1]`.

The secondary (`secondary_spec`) jumps into its loop with a large unit of its promise from its
reserve.  While it does not know the flag stored, each lap's load observes the primary's promise
as an obligation witness, at the lower layer; a credit pays out a large unit of the secondary's
promise from the witness's package, which pays the lap's jump (`spin_wait_flagStored`).  Once the
primary's promise is discharged, the invariant gives a snapshot of the stores at `[0, 1]`, and the
secondary waits on the visibility of the flag with a fairness witness (`spin_wait_inv`).  At the
halt it records that it has halted, which guarantees its promise's goal and the registry's link.

The reserves (`primaryReserve`, `secondaryReserve`) are the fuel the power-on gives each promise.
The lemmas that open the registry are at the registry's interpretation of the temporal layer,
`regTemporalInterp`, as the registry's operations are.
-/

@[expose] public noncomputable section

namespace Lantana.ToyMach

open Iris Iris.BI Iris.ProofMode Iris.Std
open scoped Lantana.Measure Lantana.TrSpec

/-! ## A quarter of the stores -/

section Quarter

variable {GF : BundledGFunctors} [ToyGS GF]

/-- A quarter of the authority over the stores of an era. -/
def storesQuarter (γs : EraNames) (l : List Nat) : IProp GF :=
  MonoList.auth_own γs.stores (.own (1 : Qp).half.half) l

instance storesQuarter_timeless (γs : EraNames) (l : List Nat) :
    Timeless (storesQuarter (GF := GF) γs l) := by
  unfold storesQuarter
  infer_instance

/-- Half of the authority over the stores is two quarters. -/
theorem storesHalf_quarters (γs : EraNames) (l : List Nat) :
    storesHalf γs l ⊣⊢@{IProp GF} storesQuarter γs l ∗ storesQuarter γs l := by
  unfold storesHalf storesQuarter
  have h := Fractional.fractional (PROP := IProp GF)
    (Φ := fun q : Qp => MonoList.auth_own γs.stores (.own q) l) (1 : Qp).half.half
    (1 : Qp).half.half
  rw [Qp.half_add_half] at h
  exact h

/-- A quarter and a half of the stores agree. -/
theorem storesQuarter_agree (γs : EraNames) (l₁ l₂ : List Nat) :
    storesQuarter (GF := GF) γs l₁ ⊢ storesHalf γs l₂ -∗ ⌜l₁ = l₂⌝ := by
  unfold storesQuarter storesHalf
  iintro H₁ H₂
  ihave %h := MonoList.auth_own_agree _ _ _ _ _ $$ H₁ H₂
  ipureintro
  exact h.2

/-- A snapshot of the stores is a prefix of a quarter of them. -/
theorem storesQuarter_snap_prefix (γs : EraNames) (l l' : List Nat) :
    storesQuarter (GF := GF) γs l ⊢ storesSnap γs l' -∗ ⌜l' <+: l⌝ := by
  unfold storesQuarter storesSnap
  iintro H #Hs
  ihave %h := MonoList.auth_lb_own_valid _ _ _ _ $$ H Hs
  ipureintro
  exact h.2

end Quarter

variable {GF : BundledGFunctors} [ModelGS Idx GF] [TemporalGS Expr State Event GF] [ToyGS GF]

/-! ## The registry -/

-- For `Lantana.Trace.CrashRegistry.Operations`.
/-- A promise recorded in an opened registry is not discharged: the registry holds half of its
assignment. -/
theorem _root_.Lantana.CrashRegistry.own_discharged_false
    {S : CrashRegistry.Spec Expr State Event (GF := GF) Promise} {γ : CrashRegistry.Names}
    {tags : OblMap Promise} {k : OblId} {t : Promise} {p : Parent} :
    CrashRegistry.opened S γ tags ⊢@{IProp GF} CrashRegistry.own γ k t p -∗ Obl.discharged k -∗
      False := by
  unfold CrashRegistry.opened CrashRegistry.core CrashRegistry.own CrashRegistry.recordAuth
  iintro ⟨%l, -, ⟨%js, %R, %C, -, -, HR, -, -, HA⟩, -⟩ Ho #Hd
  icases ghost_map_lookup $$ HR Ho with %hk
  icases BigSepM.bigSepM_lookup (Φ := fun k x => iprop(Obl.assigned k (Qp.half 1) ∗
    Wit.layer k (S.layer x.1))) hk $$ HA with ⟨Oa, -⟩
  iapply Obl.assigned_discharged_false $$ Oa Hd

/-- The layer of the primary's promise. -/
theorem eraSpec_layer_flagStored {g : Nat} : (eraSpec (GF := GF) g).layer .flagStored = 0 :=
  rfl

/-- The layer of the secondary's promise. -/
theorem eraSpec_layer_secHalts {g : Nat} : (eraSpec (GF := GF) g).layer .secHalts = 1 :=
  rfl

/-- The link of an era's registry holds without the primary's promise. -/
theorem eraSpec_link_delete_flagStored {g : Nat} {tags : OblMap Promise} {k : OblId}
    (hk : get? tags k = some .flagStored) :
    (eraSpec g).link tags ⊢@{IProp GF} (eraSpec g).link (delete tags k) := by
  change iprop(⌜∃ k', get? tags k' = some Promise.secHalts⌝ ∨
      hartHalted (3 * g + 2) g .secondary) ⊢
    iprop(⌜∃ k', get? (delete tags k) k' = some Promise.secHalts⌝ ∨
      hartHalted (3 * g + 2) g .secondary)
  refine or_mono (pure_mono ?_) .rfl
  rintro ⟨k', hk'⟩
  have hne : k ≠ k' := by
    rintro rfl
    rw [hk] at hk'
    cases hk'
  exact ⟨k', (get?_delete_ne hne).trans hk'⟩

/-! ## The invariant on the flag -/

/-- The namespace of the eras' invariants on the flag: era `g`'s is `storeN.@g`. -/
def storeN : Namespace := toyN.@"store"

/-- The content of era `g`'s invariant on the flag: a quarter of the stores at `[0]` and the
record of the primary's promise `k`, before the primary's store; half of the stores at `[0, 1]`,
after it. -/
def storeContent (g : Nat) (γs : EraNames) (γr : CrashRegistry.Names) (k : OblId) : IProp GF :=
  iprop((storesQuarter γs [0] ∗
      CrashRegistry.own γr k Promise.flagStored (.thread (3 * g + 1))) ∨
    storesHalf γs [0, 1])

/-- The invariant on the flag of era `g`, with the layer of the primary's promise `k`. -/
def storeInv (g : Nat) (γs : EraNames) (γr : CrashRegistry.Names) (k : OblId) : IProp GF :=
  iprop(inv (storeN.@g) (storeContent g γs γr k) ∗ Wit.layer k 0)

instance storeContent_timeless (g : Nat) (γs : EraNames) (γr : CrashRegistry.Names) (k : OblId) :
    Timeless (storeContent (GF := GF) g γs γr k) := by
  unfold storeContent
  infer_instance

instance storeInv_persistent (g : Nat) (γs : EraNames) (γr : CrashRegistry.Names) (k : OblId) :
    Persistent (storeInv (GF := GF) g γs γr k) := by
  unfold storeInv
  infer_instance

omit [ModelGS Idx GF] [TemporalGS Expr State Event GF] in
/-- The invariant on the flag bounds the stores by `[0, 1]` once they begin with it. -/
theorem storeContent_snap_prefix (g : Nat) (γs : EraNames) (γr : CrashRegistry.Names) (k : OblId)
    (l : List Nat) :
    storeContent g γs γr k ⊢@{IProp GF} storesSnap γs [0, 1] -∗ storesSnap γs l -∗
      ⌜l <+: [0, 1]⌝ := by
  unfold storeContent
  iintro (⟨Hq, -⟩ | Hs) #Hsn #Hsl
  · ihave %h := storesQuarter_snap_prefix _ _ _ $$ Hq Hsn
    exact absurd h.length_le (by decide)
  · iapply storesHalf_snap_prefix _ _ _ $$ Hs Hsl

/-- The invariant on the flag is apart from the era's registry. -/
theorem storeN_subset_diff_regN (g : Nat) :
    (↑(storeN.@g) : CoPset) ⊆ ⊤ \ ↑(eraSpec (GF := GF) g).regN := by
  intro p hp
  refine LawfulSet.mem_diff.mpr ⟨CoPset.mem_full, fun h' => ?_⟩
  exact ndot_ne_disjoint toyN (by decide : "store" ≠ "reg") p
    ⟨nclose_subseteq storeN g p hp,
      nclose_subseteq eraRegN g p (nclose_subseteq (eraRegN.@g) "reg" p h')⟩

/-! ## A hart's promise at its halt -/

/-- A hart of an era whose registry is dead loops for ever, at any bill. -/
theorem wpHartAt_of_eraSpec_dead (γs : EraNames) (g : Nat) (h : HartId) (m : Prog) :
    (eraSpec (GF := GF) g).dead ⊢ ∀ i c B, wpHartAt γs g h i c B m :=
  wpHartAt_of_eraOver γs g h m

-- For `Lantana.ProgramLogic.OblForestRules`.
omit [TemporalGS Expr State Event GF] [ToyGS GF] in
/-- Fuel `μ` of `k`, at any layer, is the fuels of `{k}` at `μ`. -/
theorem _root_.Lantana.Obl.fuels_singleton (k : OblId) (ℓ : Layer) (μ : Measure) :
    Obl.fuel (GF := GF) k ℓ μ ⊢ Obl.fuels {k} μ := by
  iintro H
  iapply Obl.fuels_insert ∅ k ℓ μ $$ H
  iapply Obl.fuels_empty

-- For `Lantana.Prelude.Ids`.
/-- The singleton without its element is empty. -/
theorem _root_.Lantana.OblIds.erase_singleton (k : OblId) : ({k} : OblIds).erase k = ∅ :=
  LawfulSet.ext fun x => by
    rw [OblIds.mem_erase, LawfulSet.mem_singleton]
    exact ⟨fun ⟨h₁, h₂⟩ => absurd h₂ h₁, fun h => absurd h Std.ExtTreeSet.not_mem_empty⟩

/-- **A hart at its halt discharges its promise** `k` with tag `t`, from the records of its
children, of the promise and of the promise's children, and the persistent part of the promise,
with a resource `R` that guarantees the promise's goal (`hR`) and keeps the registry's link when
the promise goes (`hlink`); its bill is then empty, and it halts.  If its era is over, it loops
for ever. -/
theorem wpHartAt_halt_discharge {γs : EraNames} {g : Nat} {h : HartId} {i : ThreadId}
    {c : Idx → Nat} {γr : CrashRegistry.Names} {k : OblId} {t : Promise} {R : IProp GF}
    (hR : ⊢ R ⊨ₜ (eraSpec g).goal t)
    (hlink : ∀ tags : OblMap Promise, get? tags k = some t →
      R ⊢ (eraSpec g).link tags -∗ (eraSpec g).link (delete tags k)) :
    CrashRegistry.registry (eraSpec g) γr ⊢@{IProp GF} R -∗
      CrashRegistry.kids γr (.thread i) {k} -∗ CrashRegistry.own γr k t (.thread i) -∗
      CrashRegistry.kids γr (.obl k) ∅ -∗ (∃ P Q, CrashRegistry.promisePers (eraSpec g) k t P Q) -∗
      wpHartAt γs g h i c {k} .halt := by
  have hN : (↑(eraSpec (GF := GF) g).N : CoPset) ⊆ ⊤ := fun _ _ => CoPset.mem_full
  iintro #Hr HR Hk Hown Hkk ⟨%P, %Q, #U⟩
  iapply wpHartAt_bill
  iintro Hb
  imod CrashRegistry.registry_acc ((eraSpec g).regN_subset hN) $$ Hr with ⟨H, Hclose⟩
  icases H with (⟨%tags, Ho, HL⟩ | #HD)
  · icases CrashRegistry.get?_of_own $$ Ho Hown with ⟨%ht, Ho, Hown⟩
    imod CrashRegistry.promise_discharge_drop ((eraSpec g).oblN_ndot_subset_diff hN k) $$ Ho Hown
      Hkk Hk U [] HR with ⟨Ho, -, HR, #Hd⟩
    · inext
      iapply hR
    imod Hclose $$ [Ho HL HR] with -
    · ileft
      iexists delete tags k
      iframe Ho
      iapply hlink tags ht $$ HR HL
    imod bill_erase_discharged $$ Hb Hd with Hb
    imodintro
    iexists ∅
    rw [OblIds.erase_singleton] at *
    iframe Hb
    iapply wpHartAt_halt
  · imod Hclose $$ [] with -
    · iright
      iexact HD
    imodintro
    iexists {k}
    iframe Hb
    iapply wpHartAt_of_eraSpec_dead γs g h .halt $$ HD

/-! ## The primary -/

/-- The reserve of the primary's promise: the payment of its store, a large unit, and the fuel
of its witness's package, a large unit for each blocked attempt. -/
def primaryReserve : Measure := ℵ + ℵ * ▽

/-- What the primary holds of its promise `k` in era `g`'s registry `γr` while the invariant on
the flag holds the promise's record: the records of its children, `{k}`, and of the promise's
children, none; the persistent part of the promise; and a reserve `μ` of its fuel. -/
def primaryPromise (γr : CrashRegistry.Names) (g : Nat) (k : OblId) (μ : Measure) : IProp GF :=
  iprop(CrashRegistry.kids γr (.thread (3 * g + 1)) {k} ∗ CrashRegistry.kids γr (.obl k) ∅ ∗
    (∃ P Q, CrashRegistry.promisePers (eraSpec g) k Promise.flagStored P Q) ∗ Obl.fuel k 0 μ)

/-- **The invariant on the flag is allocated** from the proofs' half of the stores at the reset
machine and the primary's promise `k`: the primary keeps a quarter of the stores and the rest of
its promise. -/
theorem storeInv_alloc (g : Nat) (γs : EraNames) (γr : CrashRegistry.Names) (k : OblId)
    (μ : Measure) {E : CoPset} :
    storesHalf γs [0] ⊢@{IProp GF} eraPromise γr g (3 * g + 1) k .flagStored μ ={E}=∗
      storeInv g γs γr k ∗ storesQuarter γs [0] ∗ primaryPromise γr g k μ := by
  iintro Hl Hp
  iunfold eraPromise at Hp
  rw [eraSpec_layer_flagStored]
  icases Hp with ⟨Hk, Hown, Hkk, HP, #W, Hf⟩
  icases (storesHalf_quarters γs [0]).1 $$ Hl with ⟨Hq, Hq'⟩
  imod inv_alloc (storeN.@g) E (storeContent g γs γr k) $$ [Hq' Hown] with #Hinv
  · inext
    iunfold storeContent
    ileft
    iframe Hq' Hown
  imodintro
  iframe Hq
  isplitr [Hk Hkk HP Hf]
  · iunfold storeInv
    iframe Hinv
    iexact W
  · iunfold primaryPromise
    iframe Hk Hkk HP Hf

/-- The primary's store with a fairness witness `kw` of its progress at its count `e`, whose
package carries a large unit of its promise `k`, and with the large unit that pays the attempt:
the store takes the second quarter of the stores and the record of the promise out of the
invariant on the flag and leaves the stores there at `[0, 1]`; a blocked store puts them back,
and its credit buys the payment back from the package, by induction on the budget `α`.  After
the store the caller gets a snapshot of the stores at `[0, 1]` and the record of the promise. -/
theorem primary_store {g : Nat} {γs : EraNames} {γr : CrashRegistry.Names} {k : OblId}
    {i : ThreadId} {kw : FairWitId} {e : Nat} (α : Fuel) :
    ∀ c : Idx → Nat, c (.progress i) = e →
      storesQuarter γs [0] ⊢@{IProp GF} inv (storeN.@g) (storeContent g γs γr k) -∗
        Fair.wit kw (.progress i) e -∗
        Fair.fuels kw α ((∅ : OblMap (Layer × Measure)).insert k (0, ℵ)) -∗ Obl.fuels {k} ℵ -∗
        (∀ c', storesSnap γs [0, 1] -∗
          CrashRegistry.own γr k Promise.flagStored (.thread (3 * g + 1)) -∗
          wpHartAt γs g .primary i c' {k} .halt) -∗
        wpHartAt γs g .primary i c {k} (.store 1 .halt) := by
  have hN : (↑(storeN.@g) : CoPset) ⊆ ⊤ := fun _ _ => CoPset.mem_full
  induction α using WellFounded.induction Ordinals.Ordinal.lt_wf with
  | h α IH =>
    intro c he
    iintro Hq #HI #Hw Hfu Hf K
    iapply wpHartAt_store_wit_acc he $$ Hw Hf
    iinv HI with HC Hclose₁
    iapply fupd_mask_intro Std.LawfulSet.empty_subset
    iintro Hclose
    inext
    iunfold storeContent at HC
    icases HC with (⟨Hq', Hown⟩ | Hs)
    · ihave Hl := (storesHalf_quarters γs [0]).2 $$ [Hq Hq']
      · iframe Hq Hq'
      iexists [0]
      iframe Hl
      isplit
      · rw [show ([0] ++ [1] : List Nat) = [0, 1] from rfl]
        iintro - Hl Hf
        ihave #Hsn := storesHalf_snap $$ Hl
        imod Hclose
        imod Hclose₁ $$ [Hl] with -
        · inext
          iunfold storeContent
          iright
          iexact Hl
        imodintro
        iapply K $$ Hsn Hown
      · iintro - Hcr Hl
        icases (storesHalf_quarters γs [0]).1 $$ Hl with ⟨Hq, Hq'⟩
        imod Hclose
        imod Hclose₁ $$ [Hq' Hown] with -
        · inext
          iunfold storeContent
          ileft
          iframe Hq' Hown
        imod Fair.fuels_decr kw α _ $$ Hfu Hcr with ⟨%α₀, %hlt, Hfu, HP⟩
        ihave Hf := fuels_singleton_of_package k 0 ℵ rfl $$ HP
        imodintro
        iapply IH α₀ hlt c he $$ Hq HI Hw Hfu Hf K
    · ihave %h := storesQuarter_agree _ _ _ $$ Hq Hs
      cases h

/-- **The primary** at its thread `3 * g + 1`, from the fork, at the counts zero and with its
promise `k` in its bill: it sends `1` and `2` through the era's invariant on what was sent, which
the ledger pays; it stores the flag through the invariant on the flag, with a fairness witness of
its progress whose package refills the payment of a blocked store; and it discharges its promise
with a snapshot of the stores at `[0, 1]` and halts. -/
theorem primary_spec (g : Nat) (γs : EraNames) (γ : GName) (γr : CrashRegistry.Names)
    (k : OblId) :
    CrashRegistry.registry (eraSpec g) γr ⊢@{IProp GF} storeInv g γs γr k -∗ sendInv g γs γ -∗
      sentVar γ [] -∗ storesQuarter γs [0] -∗ primaryPromise γr g k primaryReserve -∗
      wpHartAt γs g .primary (3 * g + 1) (fun _ => 0) {k} primaryProg := by
  have hN := sendN_subset g
  iintro #Hr #HI #Hs Hp Hq Hpp
  iunfold storeInv at HI
  icases HI with ⟨#HI, -⟩
  iunfold primaryPromise at Hpp
  icases Hpp with ⟨Hk, Hkk, #HP, Hf⟩
  unfold primaryProg
  iunfold sendInv at Hs
  iapply wpHartAt_send_acc
  iinv Hs with HS Hclose₁
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hclose
  inext
  iunfold sendContent at HS
  icases HS with ⟨%q, %bs, %sent, Hq', Hb, Hsent, %⟨hsent, -⟩⟩
  iexists q
  iframe Hq'
  iintro - Hq'
  imod sentVar_update _ _ _ [1] $$ Hsent Hp with ⟨%h, Hsent, Hp⟩
  subst h
  imod Hclose
  imod Hclose₁ $$ [Hq' Hb Hsent] with -
  · inext
    iunfold sendContent
    iexists q ++ [1], bs, [1]
    iframe Hq' Hb Hsent
    ipureintro
    refine ⟨?_, ⟨[2], rfl⟩⟩
    rw [← List.append_assoc, hsent, List.nil_append]
  imodintro
  iapply wpHartAt_send_acc
  iinv Hs with HS Hclose₁
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hclose
  inext
  iunfold sendContent at HS
  icases HS with ⟨%q, %bs, %sent, Hq', Hb, Hsent, %⟨hsent, -⟩⟩
  iexists q
  iframe Hq'
  iintro - Hq'
  imod sentVar_update _ _ _ [1, 2] $$ Hsent Hp with ⟨%h, Hsent, Hp⟩
  subst h
  imod Hclose
  imod Hclose₁ $$ [Hq' Hb Hsent] with -
  · inext
    iunfold sendContent
    iexists q ++ [2], bs, [1, 2]
    iframe Hq' Hb Hsent
    ipureintro
    refine ⟨?_, List.prefix_refl _⟩
    rw [← List.append_assoc, hsent]
    rfl
  imodintro
  unfold primaryReserve
  icases (Obl.fuel_add k 0 ℵ (ℵ * ▽)).1 $$ Hf with ⟨Hf, Hp'⟩
  iapply wpHartAt_wit_alloc (i := 3 * g + 1) (f := .progress (3 * g + 1)) rfl
  iintro %kw #Hw
  icases Fair.fuels_init kw _ _ $$ Hw with ⟨%α, Hfu⟩
  iapply wpHartAt_fupd
  imod Fair.fuels_add kw α ∅ k 0 ℵ $$ Hfu Hp' with Hfu
  imodintro
  iapply primary_store (i := 3 * g + 1) (kw := kw) α (fun _ => 0) rfl $$ Hq HI Hw Hfu [Hf]
  · iapply Obl.fuels_singleton $$ Hf
  iintro %c' #Hsn Hown
  iapply wpHartAt_isEra
  iintro #Hera
  iapply wpHartAt_halt_discharge (R := iprop(eraName g γs ∗ storesSnap γs [0, 1]))
    (guar_storesSnap_flagStored g γs)
    (fun _ ht => wand_intro (sep_elim_right.trans (eraSpec_link_delete_flagStored ht)))
    $$ Hr [] Hk Hown Hkk HP
  iunfold isEra at Hera
  iframe Hera Hsn

/-! ## The secondary -/

/-- The reserve of the secondary's promise: the payment of its first jump and of the jump after
it learns the flag stored, a large unit each, and the fuel of the packages of its two witnesses,
a large unit for each credit. -/
def secondaryReserve : Measure := ℵ + ℵ * ▽ + (ℵ + ℵ * ▽)

/-- Once the primary's promise `k` is discharged, the stores of its era hold the flag, or the era
is over. -/
theorem storesSnap_of_discharged {g : Nat} {γs : EraNames} {γr : CrashRegistry.Names}
    {k : OblId} :
    CrashRegistry.registry (eraSpec g) γr ⊢@{IProp GF} inv (storeN.@g) (storeContent g γs γr k) -∗
      Obl.discharged k -∗ |={⊤}=> storesSnap γs [0, 1] ∨ eraOver g := by
  have hN : (↑(eraSpec (GF := GF) g).N : CoPset) ⊆ ⊤ := fun _ _ => CoPset.mem_full
  have hS := storeN_subset_diff_regN (GF := GF) g
  iintro #Hr #HI #Hd
  imod CrashRegistry.registry_acc ((eraSpec g).regN_subset hN) $$ Hr with ⟨H, Hclose⟩
  icases H with (⟨%tags, Ho, HL⟩ | #HD)
  · imod inv_acc_timeless hS $$ HI with ⟨HC, Hclose'⟩
    iunfold storeContent at HC
    icases HC with (⟨-, Hown⟩ | Hs)
    · iexfalso
      iapply CrashRegistry.own_discharged_false $$ Ho Hown Hd
    ihave #Hsn := storesHalf_snap $$ Hs
    imod Hclose' $$ [Hs] with -
    · iunfold storeContent
      iright
      iexact Hs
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
    rw [show (eraSpec (GF := GF) g).dead = eraOver g from rfl]
    iexact HD

/-- **The secondary's wait on the primary's promise** `k₁`, at the bill `{k₂}` of its own
promise: each lap's load observes `k₁` as an obligation witness at the lower layer, whose package
carries a large unit of `k₂`, and a credit pays the lap's jump, by induction on the budget `α`.
Once `k₁` is discharged the stores hold the flag, and the secondary waits on its visibility with
a fairness witness (`spin_wait_inv`); the jump into that wait is paid by a large unit of `k₂`,
and the witness's package is filled from fuel of `k₂`.  At the halt the caller owes the hart
with the bill `{k₂}`. -/
theorem spin_wait_flagStored {g : Nat} {γs : EraNames} {γr : CrashRegistry.Names}
    {k₁ k₂ : OblId} {i : ThreadId} (α : Fuel) :
    ∀ c : Idx → Nat,
      CrashRegistry.registry (eraSpec g) γr ⊢@{IProp GF}
        inv (storeN.@g) (storeContent g γs γr k₁) -∗ Wit.layer k₁ 0 -∗ resvAlways g γs -∗
        Wit.fuels k₁ 0 α ((∅ : OblMap (Layer × Measure)).insert k₂ (1, ℵ)) -∗
        Obl.fuels {k₂} ℵ -∗ Obl.fuel k₂ 1 (ℵ * ▽) -∗
        (∀ c', wpHartAt γs g .secondary i c' {k₂} .halt) -∗
        wpHartAt γs g .secondary i c {k₂} (code .spin) := by
  induction α using WellFounded.induction Ordinals.Ordinal.lt_wf with
  | h α IH =>
    intro c
    iintro #Hr #HI #Hl #Hres Hfu Hf Hp Hhalt
    simp only [code]
    iapply wpHartAt_reserve_resvAlways $$ Hres
    inext
    iintro -
    iapply wpHartAt_load_obl_acc (R := {k₁}) $$ []
    · unfold Wit.layers
      iapply BigSepS.bigSepS_singleton.mpr
      iexists 0
      iexact Hl
    iapply fupd_mask_intro Std.LawfulSet.empty_subset
    iintro Hclose
    inext
    iintro %l %t' %v %_ - - HW
    imod Hclose
    icases Wit.creds_singleton k₁ $$ HW with (Hcr | #Hd)
    · imod Wit.fuels_decr k₁ 0 α _ $$ Hfu Hcr with ⟨%α₀, %hlt, Hfu, HP⟩
      ihave Hf' := fuels_singleton_of_package k₂ 1 ℵ rfl $$ HP
      imodintro
      iapply wpHartAt_release_resvAlways $$ Hres
      inext
      iintro -
      by_cases hv1 : v = 1
      · rw [ite_eq_left hv1]
        iapply Hhalt
      · rw [ite_eq_right hv1]
        iapply wpHartAt_jump $$ Hf'
        inext
        iintro -
        iapply IH α₀ hlt (loadCounts i t' c) $$ Hr HI Hl Hres Hfu Hf Hp Hhalt
    · imod storesSnap_of_discharged $$ Hr HI Hd with (#Hsn | #Ho)
      · imodintro
        iapply wpHartAt_release_resvAlways $$ Hres
        inext
        iintro -
        by_cases hv1 : v = 1
        · rw [ite_eq_left hv1]
          iapply Hhalt
        · rw [ite_eq_right hv1]
          iapply wpHartAt_jump $$ Hf
          inext
          iintro -
          iapply wpHartAt_wit_alloc (i := i) (f := .visible i 1) rfl
          iintro %kw #Hw
          icases Fair.fuels_init kw _ _ $$ Hw with ⟨%β, Hfu'⟩
          iapply wpHartAt_fupd
          imod Fair.fuels_add kw β ∅ k₂ 1 ℵ $$ Hfu' Hp with Hfu'
          imodintro
          iapply spin_wait_inv (storeN.@g) _ (storeContent_snap_prefix g γs γr k₁) _ kw _
            ((fuels_singleton_of_package k₂ 1 ℵ rfl).trans BIUpdate.intro) β
            (loadCounts i t' c) rfl $$ Hsn HI Hres Hw Hfu' Hhalt
      · imodintro
        iapply wpHartAt_of_eraOver γs g .secondary _ $$ Ho

/-- **The secondary** at its thread `3 * g + 2`, from the fork, at the counts zero and with its
promise `k₂` in its bill: it jumps into its loop with a large unit of `k₂` from its reserve,
waits on the primary's promise `k₁` with an obligation witness and then on the visibility of the
flag with a fairness witness (`spin_wait_flagStored`), and at its halt records that it has
halted, which discharges its promise and keeps the registry's link. -/
theorem secondary_spec (g : Nat) (γs : EraNames) (γr : CrashRegistry.Names) (k₁ k₂ : OblId) :
    CrashRegistry.registry (eraSpec g) γr ⊢@{IProp GF} storeInv g γs γr k₁ -∗
      resvAlways g γs -∗ eraPromise γr g (3 * g + 2) k₂ .secHalts secondaryReserve -∗
      wpHartAt γs g .secondary (3 * g + 2) (fun _ => 0) {k₂} secondaryProg := by
  iintro #Hr #HI #Hres Hp
  iunfold storeInv at HI
  icases HI with ⟨#HI, #Hl⟩
  iunfold eraPromise at Hp
  rw [eraSpec_layer_secHalts]
  icases Hp with ⟨Hk, Hown, Hkk, #HP, -, Hf⟩
  unfold secondaryReserve
  icases (Obl.fuel_add k₂ 1 (ℵ + ℵ * ▽) (ℵ + ℵ * ▽)).1 $$ Hf with ⟨Hf₁, Hf₂⟩
  icases (Obl.fuel_add k₂ 1 ℵ (ℵ * ▽)).1 $$ Hf₁ with ⟨Hj, Hp₁⟩
  icases (Obl.fuel_add k₂ 1 ℵ (ℵ * ▽)).1 $$ Hf₂ with ⟨Hj', Hp₂⟩
  unfold secondaryProg
  iapply wpHartAt_jump $$ [Hj]
  · iapply Obl.fuels_singleton $$ Hj
  inext
  iintro -
  icases Wit.fuels_init k₁ 0 $$ Hl with ⟨%α, Hfu⟩
  iapply wpHartAt_fupd
  imod Wit.fuels_add k₁ α ∅ k₂ ℵ Ordinals.Ordinal.zero_lt_one $$ Hfu Hp₁ with Hfu
  imodintro
  iapply spin_wait_flagStored α (fun _ => 0) $$ Hr HI Hl Hres Hfu [Hj'] Hp₂
  · iapply Obl.fuels_singleton $$ Hj'
  iintro %c'
  iapply wpHartAt_halted
  iintro #Hh
  iapply wpHartAt_halt_discharge (R := hartHalted (3 * g + 2) g .secondary)
    (guar_hartHalted_secHalts g)
    (fun _ _ => wand_intro (sep_elim_left.trans eraSpec_link_of_hartHalted))
    $$ Hr Hh Hk Hown Hkk HP

end Lantana.ToyMach

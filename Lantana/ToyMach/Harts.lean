/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.ToyMach.EraRegistry
public import Lantana.ToyMach.Wait

/-! # ToyMach: the two harts with their promises

The two harts at the bills the power-on gives them, each with one promise in the era's crash
registry: `primary_spec` and `secondary_spec`, with the invariant on the flag that they share
(`storeInv`), the discharge of a promise in front of an instruction (`wpHartAt_discharge`), the
primary's store (`primary_store`), the secondary's wait on the primary's promise
(`spin_wait_flagStored`) and the reserves that pay the boundaries of their instructions
(`primaryReserve`, `secondaryReserve`).
See `docs/toymach.md`, §8. -/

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
  rw [eraSpec_link_eq, eraSpec_link_eq]
  exact sep_mono (secLink_delete hk fun h => nomatch h) (devLink_delete hk fun _ h => nomatch h)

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

/-! ## A hart's promise in front of an instruction -/

/-- A hart of an era whose registry is dead loops for ever, at any bill. -/
theorem wpHartAt_of_eraSpec_dead (γs : EraNames) (g : Nat) (h : HartId) (m : Prog) :
    (eraSpec (GF := GF) g).dead ⊢ ∀ i c B, wpHartAt γs g h i c B m :=
  wpHartAt_of_eraOver γs g h m

/-- **A hart discharges its promise** `k` with tag `t` in front of an instruction, from the
records of its children, of the promise and of the promise's children, and the persistent part of
the promise, with a resource `R` that guarantees the promise's goal (`hR`) and keeps the
registry's link when the promise goes (`hlink`); it goes on at the empty bill.  If its era is
over, it loops for ever. -/
theorem wpHartAt_discharge {γs : EraNames} {g : Nat} {h : HartId} {i : ThreadId}
    {c : Idx → Nat} {γr : CrashRegistry.Names} {k : OblId} {t : Promise} {R : IProp GF}
    {m : Prog} (hR : ⊢ R ⊨ₜ (eraSpec g).goal t)
    (hlink : ∀ tags : OblMap Promise, get? tags k = some t →
      R ⊢ (eraSpec g).link tags -∗ (eraSpec g).link (delete tags k)) :
    CrashRegistry.registry (eraSpec g) γr ⊢@{IProp GF} R -∗
      CrashRegistry.kids γr (.thread i) {k} -∗ CrashRegistry.own γr k t (.thread i) -∗
      CrashRegistry.kids γr (.obl k) ∅ -∗ (∃ P Q, CrashRegistry.promisePers (eraSpec g) k t P Q) -∗
      wpHartAt γs g h i c ∅ m -∗ wpHartAt γs g h i c {k} m := by
  have hN : (↑(eraSpec (GF := GF) g).N : CoPset) ⊆ ⊤ := fun _ _ => CoPset.mem_full
  iintro #Hr HR Hk Hown Hkk ⟨%P, %Q, #U⟩ Hwp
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
    iframe Hb Hwp
  · imod Hclose $$ [] with -
    · iright
      iexact HD
    imodintro
    iexists {k}
    iframe Hb
    iapply wpHartAt_of_eraSpec_dead γs g h m $$ HD

/-- **A hart at its halt discharges its promise**, as `wpHartAt_discharge`, and halts at the
empty bill. -/
theorem wpHartAt_halt_discharge {γs : EraNames} {g : Nat} {h : HartId} {i : ThreadId}
    {c : Idx → Nat} {γr : CrashRegistry.Names} {k : OblId} {t : Promise} {R : IProp GF}
    (hR : ⊢ R ⊨ₜ (eraSpec g).goal t)
    (hlink : ∀ tags : OblMap Promise, get? tags k = some t →
      R ⊢ (eraSpec g).link tags -∗ (eraSpec g).link (delete tags k)) :
    CrashRegistry.registry (eraSpec g) γr ⊢@{IProp GF} R -∗
      CrashRegistry.kids γr (.thread i) {k} -∗ CrashRegistry.own γr k t (.thread i) -∗
      CrashRegistry.kids γr (.obl k) ∅ -∗ (∃ P Q, CrashRegistry.promisePers (eraSpec g) k t P Q) -∗
      wpHartAt γs g h i c {k} .halt := by
  iintro #Hr HR Hk Hown Hkk HP
  iapply wpHartAt_discharge hR hlink $$ Hr HR Hk Hown Hkk HP
  iapply wpHartAt_halt

/-! ## The primary -/

/-- The reserve of the primary's promise: the boundaries of its three instructions to the flag's
store, the payment of the store, and the fuel of its witness's package, a large unit for each
blocked attempt. -/
def primaryReserve : Measure := lapMeasure 3 + (hartLarge + lapMeasure 1 * ▽)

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
package pays a large unit of its promise `k` at each credit, and with the large unit that pays
the attempt: the store takes the second quarter of the stores and the record of the promise out
of the invariant on the flag and leaves the stores there at `[0, 1]`; a blocked store puts them
back, and its credit buys the payment back, by induction on the budget `α`.  After the store the
caller gets a snapshot of the stores at `[0, 1]` and the record of the promise. -/
theorem primary_store {g : Nat} {γs : EraNames} {γr : CrashRegistry.Names} {k : OblId}
    {i : ThreadId} {kw : FairWitId} {e : Nat} (α : Fuel) :
    ∀ c : Idx → Nat, c (.progress i) = e →
      storesQuarter γs [0] ⊢@{IProp GF} inv (storeN.@g) (storeContent g γs γr k) -∗
        Fair.wit kw (.progress i) e -∗ Fair.fuels kw α (lapPackage {k} 0 1) -∗
        Obl.fuels {k} hartLarge -∗
        (∀ c', storesSnap γs [0, 1] -∗
          CrashRegistry.own γr k Promise.flagStored (.thread (3 * g + 1)) -∗
          wpHartAt γs g .primary i c' {k} (.jump .stop)) -∗
        wpHartAt γs g .primary i c {k} (.store 1 (.jump .stop)) := by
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
        iintro - Hl -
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
        imod lap_fair_refill kw α {k} 0 1 $$ Hfu Hcr with ⟨%α₀, %hlt, Hfu, Hlap⟩
        icases (lapFuels_succ {k} 0).1 $$ Hlap with ⟨Hf, -⟩
        imodintro
        iapply IH α₀ hlt c he $$ Hq HI Hw Hfu Hf K
    · ihave %h := storesQuarter_agree _ _ _ $$ Hq Hs
      cases h

/-- **The primary** at its thread `3 * g + 1`, from the fork, at the counts zero and with its
promise `k` in its bill: it sends `1` and `2` through the era's invariant on what was sent and
stores the flag through the invariant on the flag, with a fairness witness of its progress whose
package refills the payment of a blocked store; its reserve pays the boundaries of the three
instructions.  In front of its last jump it discharges its promise with a snapshot of the stores
at `[0, 1]`, and it halts at the empty bill. -/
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
  unfold primaryReserve
  icases (Obl.fuel_add k 0 (lapMeasure 3) (hartLarge + lapMeasure 1 * ▽)).1 $$ Hf with ⟨Hlap, Hf⟩
  ihave Hlap := lapFuels_singleton k 0 3 $$ Hlap
  icases (lapFuels_succ {k} 2).1 $$ Hlap with ⟨Hf₁, Hlap⟩
  icases (lapFuels_succ {k} 1).1 $$ Hlap with ⟨Hf₂, Hlap⟩
  icases (lapFuels_succ {k} 0).1 $$ Hlap with ⟨Hf₃, -⟩
  unfold primaryProg
  iunfold sendInv at Hs
  iapply wpHartAt_jump $$ Hf₁
  inext
  iintro -
  simp only [code]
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
  iapply wpHartAt_jump $$ Hf₂
  inext
  iintro -
  simp only [code]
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
  iapply wpHartAt_jump $$ Hf₃
  inext
  iintro -
  simp only [code]
  icases (Obl.fuel_add k 0 hartLarge (lapMeasure 1 * ▽)).1 $$ Hf with ⟨Hf, Hp'⟩
  iapply wpHartAt_wit_alloc (i := 3 * g + 1) (f := .progress (3 * g + 1)) rfl
  iintro %kw #Hw
  icases Fair.fuels_init kw _ _ $$ Hw with ⟨%α, Hfu⟩
  iapply wpHartAt_fupd
  imod lapPackage_fair_fill kw α {k} 0 1 $$ Hfu [Hp'] with Hfu
  · iapply BigSepS.bigSepS_singleton.mpr
    iexact Hp'
  imodintro
  iapply primary_store (i := 3 * g + 1) (kw := kw) α (fun _ => 0) rfl $$ Hq HI Hw Hfu [Hf]
  · iapply Obl.fuels_singleton $$ Hf
  iintro %c' #Hsn Hown
  iapply wpHartAt_isEra
  iintro #Hera
  iapply wpHartAt_discharge (R := iprop(eraName g γs ∗ storesSnap γs [0, 1]))
    (guar_storesSnap_flagStored g γs)
    (fun _ ht => wand_intro (sep_elim_right.trans (eraSpec_link_delete_flagStored ht)))
    $$ Hr [] Hk Hown Hkk HP
  · iunfold isEra at Hera
    iframe Hera Hsn
  iapply wpHartAt_jump $$ []
  · iapply Obl.fuels_empty
  inext
  iintro -
  simp only [code]
  iapply wpHartAt_halt

/-! ## The secondary -/

/-- The reserve of the secondary's promise: the boundaries of its entry and in front of its first
load; the package of the witness of the primary's promise, a lap of three instructions for each
credit; the lap that learns the primary's promise discharged, which gets no credit, and the
package of the witness of the flag's visibility; and the two boundaries of its exit. -/
def secondaryReserve : Measure :=
  lapMeasure 2 + lapMeasure 3 * ▽ + (lapMeasure 3 + lapMeasure 3 * ▽) + lapMeasure 2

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
promise: each lap's load observes `k₁` as an obligation witness at the lower layer, and a credit
pays the three boundaries of the next lap from the witness's package, by induction on the budget
`α`.  The secondary holds the large unit of the boundary in front of its load.  Once `k₁` is
discharged the stores hold the flag, and the secondary waits on its visibility with a fairness
witness (`spin_wait_inv`): the lap into that wait is paid by three large units of `k₂`, and the
witness's package is filled from fuel of `k₂`.  At the exit of the loop the caller owes the hart
with the bill `{k₂}`. -/
theorem spin_wait_flagStored {g : Nat} {γs : EraNames} {γr : CrashRegistry.Names}
    {k₁ k₂ : OblId} {i : ThreadId} (α : Fuel) :
    ∀ c : Idx → Nat,
      CrashRegistry.registry (eraSpec g) γr ⊢@{IProp GF}
        inv (storeN.@g) (storeContent g γs γr k₁) -∗ Wit.layer k₁ 0 -∗ resvAlways g γs -∗
        Wit.fuels k₁ 0 α (lapPackage {k₂} 1 3) -∗ Obl.fuels {k₂} hartLarge -∗
        lapFuels {k₂} 3 -∗ Obl.fuel k₂ 1 (lapMeasure 3 * ▽) -∗
        (∀ c', wpHartAt γs g .secondary i c' {k₂} (.jump .spinExit)) -∗
        wpHartAt γs g .secondary i c {k₂} (code .spin) := by
  induction α using WellFounded.induction Ordinals.Ordinal.lt_wf with
  | h α IH =>
    intro c
    iintro #Hr #HI #Hl #Hres Hfu Hf Hpass Hp Hexit
    simp only [code]
    iapply wpHartAt_reserve_resvAlways $$ Hres
    inext
    iintro -
    iapply wpHartAt_jump $$ Hf
    inext
    iintro -
    simp only [code]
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
    · imod lap_refill k₁ 0 α {k₂} 1 3 $$ Hfu Hcr with ⟨%α₀, %hlt, Hfu, Hlap⟩
      imodintro
      by_cases hv1 : v = 1
      · rw [ite_eq_left hv1]
        iapply Hexit
      · rw [ite_eq_right hv1]
        icases (lapFuels_succ {k₂} 2).1 $$ Hlap with ⟨Hf₁, Hlap⟩
        icases (lapFuels_succ {k₂} 1).1 $$ Hlap with ⟨Hf₂, Hlap⟩
        icases (lapFuels_succ {k₂} 0).1 $$ Hlap with ⟨Hf₃, -⟩
        iapply wpHartAt_jump $$ Hf₁
        inext
        iintro -
        simp only [code]
        iapply wpHartAt_release_resvAlways $$ Hres
        inext
        iintro -
        iapply wpHartAt_jump $$ Hf₂
        inext
        iintro -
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
          inext
          iintro -
          simp only [code]
          iapply wpHartAt_release_resvAlways $$ Hres
          inext
          iintro -
          iapply wpHartAt_jump $$ Hf₂
          inext
          iintro -
          iapply wpHartAt_wit_alloc (i := i) (f := .visible i 1) rfl
          iintro %kw #Hw
          icases Fair.fuels_init kw _ _ $$ Hw with ⟨%β, Hfu'⟩
          iapply wpHartAt_fupd
          imod lapPackage_fair_fill kw β {k₂} 1 3 $$ Hfu' [Hp] with Hfu'
          · iapply BigSepS.bigSepS_singleton.mpr
            iexact Hp
          imodintro
          iapply spin_wait_inv (storeN.@g) _ (storeContent_snap_prefix g γs γr k₁) _ kw _
            ((lapPackage_fuels {k₂} 1 3).trans BIUpdate.intro) β
            (loadCounts i t' c) rfl $$ Hsn HI Hres Hw Hfu' Hf₃ Hexit
      · imodintro
        iapply wpHartAt_of_eraOver γs g .secondary _ $$ Ho

/-- **The secondary** at its thread `3 * g + 2`, from the fork, at the counts zero and with its
promise `k₂` in its bill: it jumps into its loop, waits on the primary's promise `k₁` with an
obligation witness and then on the visibility of the flag with a fairness witness
(`spin_wait_flagStored`), and leaves its loop; its reserve pays the boundaries.  At its halt it
records that it has halted, which discharges its promise and keeps the registry's link. -/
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
  icases (Obl.fuel_add k₂ 1 _ (lapMeasure 2)).1 $$ Hf with ⟨Hf, Hex⟩
  icases (Obl.fuel_add k₂ 1 _ (lapMeasure 3 + lapMeasure 3 * ▽)).1 $$ Hf with ⟨Hf₁, Hf₂⟩
  icases (Obl.fuel_add k₂ 1 (lapMeasure 2) (lapMeasure 3 * ▽)).1 $$ Hf₁ with ⟨Hent, Hp₁⟩
  icases (Obl.fuel_add k₂ 1 (lapMeasure 3) (lapMeasure 3 * ▽)).1 $$ Hf₂ with ⟨Hpass, Hp₂⟩
  ihave Hent := lapFuels_singleton k₂ 1 2 $$ Hent
  icases (lapFuels_succ {k₂} 1).1 $$ Hent with ⟨Hj, Hent⟩
  icases (lapFuels_succ {k₂} 0).1 $$ Hent with ⟨Hj', -⟩
  unfold secondaryProg
  iapply wpHartAt_jump $$ Hj
  inext
  iintro -
  icases Wit.fuels_init k₁ 0 $$ Hl with ⟨%α, Hfu⟩
  iapply wpHartAt_fupd
  imod lapPackage_fill k₁ 0 α {k₂} 1 3 Ordinals.Ordinal.zero_lt_one $$ Hfu [Hp₁] with Hfu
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
    (fun _ ht => eraSpec_link_delete_of_hartHalted ht)
    $$ Hr Hh Hk Hown Hkk HP

end Lantana.ToyMach

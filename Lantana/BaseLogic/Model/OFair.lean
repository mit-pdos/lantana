/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.BaseLogic.FairWitness
public import Lantana.BaseLogic.Model.OWit
public import Lantana.BaseLogic.Model.OPredsBase

/-! # The ghost state of fairness witnesses

A fairness witness has an assumption (`OFair.wit`), a bound and credits in the cameras of `OWit`
(`OFair.bound`, `OFair.cred`), and once granted the persistent `OFair.granted`.  The invariant
`ofair FW` holds credits above the bound of every waiting witness; `ofair_extends` adds
witnesses, `ofair_move` gives every witness the outcome of a move, and `OFair.fuels` is the
induction package, at any layer.  See `docs/fairness.md`. -/

@[expose] public noncomputable section

namespace Lantana.Model

open Iris Iris.BI Iris.ProofMode Iris.Std LawfulPartialMap
open Ordinals Ordinal
open Fairness.FairnessAssumption (CounterMove)
open scoped Lantana.Measure

/-- The ghost state of fairness witnesses that a world provides: the cameras of `OWit` for the
credits, a map of assumptions and a map of granted witnesses. -/
class OFairGpreS (Idx : outParam Type) (GF : BundledGFunctors) where
  witG : OWitGpreS GF
  idxG : GhostMapG GF Oid Idx OidMap
  grantedG : GhostMapG GF Oid Unit OidMap

/-- The ghost state of fairness witnesses: the names of its three maps. -/
class OFairGS (Idx : outParam Type) (GF : BundledGFunctors) extends OFairGpreS Idx GF where
  /-- The ghost name of the map of credit names. -/
  credName : GName
  /-- The ghost name of the map of assumptions. -/
  idxName : GName
  /-- The ghost name of the map of granted witnesses. -/
  grantedName : GName

/-- The ghost state of `OWit` that holds the credits of fairness witnesses. -/
@[reducible] def OFairGS.witGS {Idx : Type} {GF : BundledGFunctors} [OFairGS Idx GF] :
    OWitGS GF where
  toOWitGpreS := OFairGpreS.witG (Idx := Idx)
  namesName := OFairGS.credName (Idx := Idx) (GF := GF)

attribute [reducible] OFairGpreS.witG OFairGpreS.idxG OFairGpreS.grantedG
attribute [local instance] OFairGpreS.witG OFairGpreS.idxG OFairGpreS.grantedG OFairGS.witGS

namespace OFair

variable {Idx : Type} {GF : BundledGFunctors} [OFairGS Idx GF]

/-- `k` is a fairness witness of the assumption `f` (persistent). -/
def wit (k : Oid) (f : Idx) : IProp GF :=
  OFairGS.idxName (Idx := Idx) (GF := GF) ↪◯MAP[k]{DFrac.discard} f

/-- The fairness witness `k` is granted (persistent). -/
def granted (k : Oid) : IProp GF :=
  OFairGS.grantedName (Idx := Idx) (GF := GF) ↪◯MAP[k]{DFrac.discard} ()

/-- The credits of the fairness witness `k` are below `a` (persistent). -/
def bound (k : Oid) (a : Fuel) : IProp GF :=
  OWit.bound k a

/-- `a` credits of the fairness witness `k`. -/
def cred (k : Oid) (a : Fuel) : IProp GF :=
  OWit.cred k a

/-- The authoritative map of assumptions. -/
def idxAuth (Is : OidMap Idx) : IProp GF :=
  OFairGS.idxName (Idx := Idx) (GF := GF) ↪●MAP Is

/-- The authoritative map of granted witnesses. -/
def grantedAuth (Gs : OidMap Unit) : IProp GF :=
  OFairGS.grantedName (Idx := Idx) (GF := GF) ↪●MAP Gs

/-- The content of the invariant for one witness. -/
@[reducible] def witInv (k : Oid) : FairWitness → IProp GF
  | .waiting b => iprop(∃ α, ⌜(b : Fuel) ≤ α⌝ ∗ cred k α)
  | .granted => granted k

/-- What a move gives for one witness: a credit at a drop, the grant at a reset, nothing at a
stay; a granted witness stays granted. -/
@[reducible] def outcome (k : Oid) : CounterMove → FairWitness → IProp GF
  | .drop, .waiting _ => cred k 1
  | .reset, .waiting _ => granted k
  | .stay, .waiting _ => iprop(emp)
  | _, .granted => granted k

instance wit_persistent (k : Oid) (f : Idx) : Persistent (wit (GF := GF) k f) := by
  unfold wit; infer_instance

instance wit_timeless (k : Oid) (f : Idx) : Timeless (wit (GF := GF) k f) := by
  unfold wit; infer_instance

instance granted_persistent (k : Oid) : Persistent (granted (GF := GF) k) := by
  unfold granted; infer_instance

instance granted_timeless (k : Oid) : Timeless (granted (GF := GF) k) := by
  unfold granted; infer_instance

instance bound_persistent (k : Oid) (a : Fuel) : Persistent (bound (GF := GF) k a) := by
  unfold bound; infer_instance

instance bound_timeless (k : Oid) (a : Fuel) : Timeless (bound (GF := GF) k a) := by
  unfold bound; infer_instance

instance cred_timeless (k : Oid) (a : Fuel) : Timeless (cred (GF := GF) k a) := by
  unfold cred; infer_instance

instance idxAuth_timeless (Is : OidMap Idx) : Timeless (idxAuth (GF := GF) Is) := by
  unfold idxAuth; infer_instance

instance grantedAuth_timeless (Gs : OidMap Unit) : Timeless (grantedAuth (GF := GF) Gs) := by
  unfold grantedAuth; infer_instance

instance witInv_timeless (k : Oid) (w : FairWitness) : Timeless (witInv (GF := GF) k w) := by
  cases w <;> infer_instance

instance outcome_timeless (k : Oid) (m : CounterMove) (w : FairWitness) :
    Timeless (outcome (GF := GF) k m w) := by
  cases m <;> cases w <;> infer_instance

theorem wit_agree (k : Oid) (f f' : Idx) : wit k f ⊢@{IProp GF} wit k f' -∗ ⌜f = f'⌝ := by
  unfold wit
  iintro H H'
  iapply ghost_map_elem_agree
  isplitl [H]
  · iexact H
  · iexact H'

theorem cred_mono {k : Oid} {a₀ a₁ : Fuel} (h : a₀ ≤ a₁) :
    cred k a₁ ⊢@{IProp GF} |==> cred k a₀ :=
  OWit.cred_mono h

theorem cred_split (k : Oid) (a₀ a₁ : Fuel) :
    cred k (a₀ +ₕ a₁) ⊣⊢@{IProp GF} cred k a₀ ∗ cred k a₁ :=
  OWit.cred_split k a₀ a₁

/-- Spending a positive credit strictly lowers the bound. -/
theorem cred_spend {k : Oid} {a₀ a₁ : Fuel} (h : 0 < a₁) :
    bound k a₀ ∗ cred k a₁ ⊢@{IProp GF} |==> ∃ a₂, ⌜a₂ < a₀⌝ ∗ bound k a₂ :=
  OWit.cred_spend h

end OFair

/-! ## The invariant `ofair` -/

section Ofair

variable {Idx : Type} {GF : BundledGFunctors} [OFairGS Idx GF]

/-- The invariant of the ghost state of fairness witnesses: the credit names and the
assumptions are those of witnesses of `FW`, the granted map holds granted witnesses, and every
waiting witness has credits above its bound. -/
def ofair (FW : OidMap (Idx × FairWitness)) : IProp GF :=
  iprop(∃ (Ns : OidMap GName) (Is : OidMap Idx) (Gs : OidMap Unit),
    ⌜(∀ k, (get? Ns k).isSome → (get? FW k).isSome) ∧
      (∀ k f, get? Is k = some f → ∃ w, get? FW k = some (f, w)) ∧
      ∀ k, (get? Gs k).isSome → ∃ f, get? FW k = some (f, .granted)⌝ ∗
    OWit.namesAuth Ns ∗ OFair.idxAuth Is ∗ OFair.grantedAuth Gs ∗
    [∗map] k ↦ fw ∈ FW, OFair.witInv k fw.2)

instance ofair_timeless (FW : OidMap (Idx × FairWitness)) : Timeless (ofair (GF := GF) FW) := by
  unfold ofair; infer_instance

theorem ofair_lookup_wit (FW : OidMap (Idx × FairWitness)) (k : Oid) (f : Idx) :
    ofair FW ∗ OFair.wit k f ⊢@{IProp GF} ofair FW ∗ ⌜∃ w, get? FW k = some (f, w)⌝ := by
  unfold ofair OFair.idxAuth OFair.wit
  iintro ⟨⟨%Ns, %Is, %Gs, %hwf, HN, HI, HG, HM⟩, #Hw⟩
  icases ghost_map_lookup $$ HI Hw with %hk
  isplitl
  · iexists Ns, Is, Gs
    iframe HN HI HG HM
    ipureintro
    exact hwf
  · ipureintro
    exact hwf.2.1 k f hk

theorem ofair_lookup_granted (FW : OidMap (Idx × FairWitness)) (k : Oid) :
    ofair FW ∗ OFair.granted k ⊢@{IProp GF}
      ofair FW ∗ ⌜∃ f, get? FW k = some (f, .granted)⌝ := by
  unfold ofair OFair.grantedAuth OFair.granted
  iintro ⟨⟨%Ns, %Is, %Gs, %hwf, HN, HI, HG, HM⟩, #Hg⟩
  icases ghost_map_lookup $$ HG Hg with %hk
  isplitl
  · iexists Ns, Is, Gs
    iframe HN HI HG HM
    ipureintro
    exact hwf
  · ipureintro
    exact hwf.2.2 k (by simp [hk])

/-- One waiting witness at a fresh id. -/
private theorem ofair_insert {FW : OidMap (Idx × FairWitness)} {k : Oid}
    (hk : get? FW k = none) (f : Idx) (b : Nat) :
    ofair FW ⊢@{IProp GF}
      |==> (ofair (insert FW k (f, .waiting b)) ∗ OFair.wit k f ∗ OFair.bound k b) := by
  unfold ofair
  iintro ⟨%Ns, %Is, %Gs, %⟨hN, hI, hG⟩, HN, HI, HG, HM⟩
  have hNs : get? Ns k = none := by
    cases e : get? Ns k with
    | none => rfl
    | some _ => simpa [hk] using hN k (by simp [e])
  have hIs : get? Is k = none := by
    cases e : get? Is k with
    | none => rfl
    | some f' => obtain ⟨_, hw⟩ := hI k f' e; simp [hk] at hw
  imod OWit.names_alloc hNs (b : Fuel) $$ HN with ⟨%γ, HN, #Hb, Hc⟩
  unfold OFair.idxAuth
  imod ghost_map_insert_persist k f hIs $$ HI with ⟨HI, #Hw⟩
  imodintro
  isplitl
  · iexists insert Ns k γ, insert Is k f, Gs
    iframe HN HI HG
    isplitr
    · ipureintro
      refine ⟨fun k' hk' => ?_, fun k' f' hk' => ?_, fun k' hk' => ?_⟩
      · by_cases hkk : k = k'
        · subst hkk; simp [get?_insert_eq rfl]
        · rw [get?_insert_ne hkk] at hk' ⊢; exact hN k' hk'
      · by_cases hkk : k = k'
        · subst hkk; rw [get?_insert_eq rfl] at hk' ⊢; cases hk'; exact ⟨_, rfl⟩
        · rw [get?_insert_ne hkk] at hk' ⊢; exact hI k' f' hk'
      · by_cases hkk : k = k'
        · subst hkk
          obtain ⟨_, hw⟩ := hG k hk'
          simp [hk] at hw
        · rw [get?_insert_ne hkk]; exact hG k' hk'
    · iapply (BigSepM.bigSepM_insert hk).mpr
      iframe HM
      iexists (b : Fuel)
      isplitr
      · ipureintro
        exact Ordinal.le_rfl
      · unfold OFair.cred
        iexact Hc
  · unfold OFair.wit OFair.bound
    isplitl
    · iexact Hw
    · iexact Hb

/-- `Extends` without the first id of `new`. -/
private theorem extends_delete {new : OidMap Idx} {FW₁ FW₂ : OidMap (Idx × FairWitness)}
    {k : Oid} {f : Idx} (hk : get? new k = none)
    (h : FairWitnesses.Extends (insert new k f) FW₁ FW₂) :
    FairWitnesses.Extends new FW₁ (delete FW₂ k) := by
  refine ⟨fun k' hk' => ?_, fun k' f' hk' => ?_⟩
  · by_cases hkk : k = k'
    · subst hkk
      rw [get?_delete_eq rfl, (h.2 k f (get?_insert_eq rfl)).1]
    · rw [get?_delete_ne hkk]
      exact h.1 k' (by rw [get?_insert_ne hkk]; exact hk')
  · have hkk : k ≠ k' := by rintro rfl; rw [hk] at hk'; cases hk'
    rw [get?_delete_ne hkk]
    exact h.2 k' f' (by rw [get?_insert_ne hkk]; exact hk')

/-- A user round adds the witnesses of `new`, with their assumptions and natural bounds. -/
theorem ofair_extends {new : OidMap Idx} {FW₁ FW₂ : OidMap (Idx × FairWitness)}
    (h : FairWitnesses.Extends new FW₁ FW₂) :
    ofair FW₁ ⊢@{IProp GF} |==> (ofair FW₂ ∗
      [∗map] k ↦ f ∈ new, OFair.wit k f ∗ ∃ b : Nat, OFair.bound k b) := by
  induction new using LawfulFiniteMap.induction_on generalizing FW₂ with
  | hemp =>
    rw [FairWitnesses.extends_empty_iff.mp h]
    iintro H
    imodintro
    iframe H
    iapply BigSepM.bigSepM_empty.mpr
    iempintro
  | hins k f new hk ih =>
    obtain ⟨-, b, hFW₂⟩ := h.2 k f (get?_insert_eq rfl)
    rw [← insert_delete_cancel hFW₂]
    iintro H
    imod ih (extends_delete hk h) $$ H with ⟨H, HB⟩
    imod ofair_insert (get?_delete_eq rfl) f b $$ H with ⟨H, #Hw, #Hb⟩
    imodintro
    iframe H
    iapply (BigSepM.bigSepM_insert hk).mpr
    iframe HB Hw
    iexists b
    iexact Hb

/-- A step moves every witness by the move of its assumption and gives each its outcome. -/
theorem ofair_move {mv : Idx → CounterMove} {FW₁ FW₂ : OidMap (Idx × FairWitness)}
    (h : FairWitnesses.Move mv FW₁ FW₂) :
    ofair FW₁ ⊢@{IProp GF}
      |==> (ofair FW₂ ∗ [∗map] k ↦ fw ∈ FW₁, OFair.outcome k (mv fw.1) fw.2) := by
  unfold ofair
  iintro ⟨%Ns, %Is, %Gs, %⟨hN, hI, hG⟩, HN, HI, HG, HM⟩
  let R : OidMap Unit := bindAlter (fun _ fw => match fw.2, mv fw.1 with
    | .waiting _, .reset => some ()
    | _, _ => none) FW₁
  have hR : ∀ k, (get? R k).isSome ↔
      ∃ f b, get? FW₁ k = some (f, .waiting b) ∧ mv f = .reset := by
    intro k
    simp only [R, get?_bindAlter]
    cases e : get? FW₁ k with
    | none => simp
    | some fw =>
      obtain ⟨f, w⟩ := fw
      cases w <;> cases hm : mv f <;> simp [hm]
  have hdisj : PartialMap.disjoint R Gs := by
    intro k ⟨hRk, hGk⟩
    obtain ⟨f, b, e, -⟩ := (hR k).mp hRk
    obtain ⟨f', e'⟩ := hG k hGk
    rw [e] at e'
    cases e'
  unfold OFair.grantedAuth
  imod ghost_map_insert_persist_big R hdisj $$ HG with ⟨HG, #HR⟩
  have hgranted : ([∗map] k ↦ v ∈ R,
      OFairGS.grantedName (Idx := Idx) (GF := GF) ↪◯MAP[k]{DFrac.discard} v) ⊢
      [∗map] k ↦ _v ∈ R, OFair.granted (GF := GF) k :=
    BigSepM.bigSepM_mono fun _ => .rfl
  icases hgranted $$ HR with #HR
  have hrel : MapForall2 (fun k fw₁ fw₂ =>
      (fw₂.1 = fw₁.1 ∧ fw₁.2.Move (mv fw₁.1) fw₂.2) ∧ get? FW₁ k = some fw₁) FW₁ FW₂ :=
    mapForall2_intro fun k => (h.inv k).imp id fun ⟨a, b, e₁, e₂, hab⟩ =>
      ⟨a, b, e₁, e₂, hab, e₁⟩
  have hpt : ∀ k (fw₁ fw₂ : Idx × FairWitness),
      ((fw₂.1 = fw₁.1 ∧ fw₁.2.Move (mv fw₁.1) fw₂.2) ∧ get? FW₁ k = some fw₁) →
      iprop((□ [∗map] k ↦ _v ∈ R, OFair.granted (GF := GF) k) ∗ OFair.witInv k fw₁.2) ⊢
        |==> (OFair.witInv (GF := GF) k fw₂.2 ∗ OFair.outcome k (mv fw₁.1) fw₁.2) := by
    rintro k ⟨f, w₁⟩ ⟨f₂, w₂⟩ ⟨⟨hf, hw⟩, e⟩
    simp only at hf hw e ⊢
    subst f₂
    cases w₁ with
    | granted =>
      cases w₂ with
      | waiting _ => cases hm : mv f <;> simp [hm, FairWitness.Move] at hw
      | granted =>
        iintro ⟨-, #Hg⟩
        imodintro
        isplitl
        · iexact Hg
        · cases mv f <;> iexact Hg
    | waiting b =>
      cases hm : mv f with
      | drop =>
        cases w₂ with
        | granted => simp [hm, FairWitness.Move] at hw
        | waiting b' =>
          simp only [hm, FairWitness.Move] at hw
          have hle : (b' : Fuel) +ₕ 1 ≤ (b : Fuel) := by
            rw [nadd_one, natCast_def, natCast_def, ← ofNat_succ, ofNat_le_ofNat_iff]
            omega
          iintro ⟨-, %α, %hα, Hc⟩
          imod OFair.cred_mono (Ordinal.le_trans hle hα) $$ Hc with Hc
          icases (OFair.cred_split k _ _).mp $$ Hc with ⟨Hb, H1⟩
          imodintro
          isplitl [Hb]
          · iexists (b' : Fuel)
            iframe Hb
            ipureintro
            exact Ordinal.le_rfl
          · iexact H1
      | stay =>
        cases w₂ with
        | granted => simp [hm, FairWitness.Move] at hw
        | waiting b' =>
          simp only [hm, FairWitness.Move] at hw
          have hle : (b' : Fuel) ≤ (b : Fuel) := by
            rw [natCast_def, natCast_def, ofNat_le_ofNat_iff]
            exact hw
          iintro ⟨-, %α, %hα, Hc⟩
          imodintro
          isplitl
          · iexists α
            iframe Hc
            ipureintro
            exact Ordinal.le_trans hle hα
          · iempintro
      | reset =>
        cases w₂ with
        | waiting _ => simp [hm, FairWitness.Move] at hw
        | granted =>
          have hRk : get? R k = some () := by
            obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp ((hR k).mpr ⟨f, b, e, hm⟩)
            rw [hu]
          iintro ⟨#HR, -⟩
          icases BigSepM.bigSepM_lookup hRk $$ HR with #Hg
          imodintro
          isplitl
          · iexact Hg
          · iexact Hg
  icases (BigSepM.bigSepM_intro (m := FW₁) (Φ := fun _ _ =>
      iprop(□ [∗map] k ↦ _v ∈ R, OFair.granted (GF := GF) k)) fun _ => .rfl) $$ HR with HRs
  icases (BiEntails.of_eq BigSepM.bigSepM_sep_eq).2 $$ [HRs HM] with HM
  · isplitl [HRs]
    · iexact HRs
    · iexact HM
  imod bigSepM_mapForall2_bupd hrel hpt $$ HM with ⟨HM, HO⟩
  imodintro
  iframe HO
  iexists Ns, Is, PartialMap.union R Gs
  iframe HN HI HM
  isplitr
  · ipureintro
    refine ⟨fun k hk => (h.isSome_iff k).mp (hN k hk), fun k f hk => ?_, fun k hk => ?_⟩
    · obtain ⟨w₁, e₁⟩ := hI k f hk
      obtain ⟨w₂, e₂, -⟩ := h.lookup_left e₁
      exact ⟨w₂, e₂⟩
    · simp only [PartialMap.union, get?_merge] at hk
      cases eR : get? R k with
      | some u =>
        obtain ⟨f, b, e₁, hm⟩ := (hR k).mp (by simp [eR])
        obtain ⟨w₂, e₂, hw⟩ := h.lookup_left e₁
        rw [hm] at hw
        cases w₂ with
        | waiting _ => exact hw.elim
        | granted => exact ⟨f, e₂⟩
      | none =>
        rw [eR] at hk
        cases eG : get? Gs k with
        | none => rw [eG] at hk; cases hk
        | some u =>
          obtain ⟨f, e₁⟩ := hG k (by simp [eG])
          obtain ⟨w₂, e₂, hw⟩ := h.lookup_left e₁
          cases w₂ with
          | waiting _ => cases hm : mv f <;> simp [hm, FairWitness.Move] at hw
          | granted => exact ⟨f, e₂⟩
  · iexact HG

end Ofair

/-- The ghost names of fairness witnesses. -/
structure OFairNames where
  /-- The map of credit names. -/
  cred : GName
  /-- The map of assumptions. -/
  idx : GName
  /-- The map of granted witnesses. -/
  granted : GName

/-- The ghost state of fairness witnesses at the names `γ`, over the world's cameras. -/
@[reducible] def OFairGS.ofNames {Idx : Type} {GF : BundledGFunctors} [OFairGpreS Idx GF]
    (γ : OFairNames) : OFairGS Idx GF where
  credName := γ.cred
  idxName := γ.idx
  grantedName := γ.granted

/-- `ofair_alloc` at ghost names `γ`. -/
theorem ofair_alloc_names {Idx : Type} {GF : BundledGFunctors} [OFairGpreS Idx GF] :
    ⊢@{IProp GF} |==> ∃ γ : OFairNames, letI := OFairGS.ofNames (Idx := Idx) (GF := GF) γ;
      ofair (∅ : OidMap (Idx × FairWitness)) := by
  imod ghost_map_alloc_empty (GF := GF) (K := Oid) (V := GName) (H := OidMap) with ⟨%γc, HN⟩
  imod ghost_map_alloc_empty (GF := GF) (K := Oid) (V := Idx) (H := OidMap) with ⟨%γi, HI⟩
  imod ghost_map_alloc_empty (GF := GF) (K := Oid) (V := Unit) (H := OidMap) with ⟨%γg, HG⟩
  imodintro
  iexists ⟨γc, γi, γg⟩
  unfold ofair OWit.namesAuth OFair.idxAuth OFair.grantedAuth
  iexists ∅, ∅, ∅
  isplitr
  · ipureintro
    simp [get?_empty]
  isplitl [HN]
  · iexact HN
  isplitl [HI]
  · iexact HI
  isplitl [HG]
  · iexact HG
  · iapply BigSepM.bigSepM_empty.mpr
    iempintro

/-- Allocation of the ghost state of fairness witnesses, with no witness. -/
theorem ofair_alloc {Idx : Type} {GF : BundledGFunctors} [OFairGpreS Idx GF] :
    ⊢@{IProp GF} |==> ∃ _ : OFairGS Idx GF, ofair (∅ : OidMap (Idx × FairWitness)) := by
  imod ofair_alloc_names (Idx := Idx) (GF := GF) with ⟨%γ, H⟩
  imodintro
  iexists OFairGS.ofNames γ
  iexact H

/-! ## The induction package -/

namespace OFair

variable {Idx : Type} {GF : BundledGFunctors} [OSatGS GF] [OFairGS Idx GF]

/-- The induction package of a fairness witness: its bound `α`, below `ω`, and the fuels of `F`
scaled by `α`. -/
def fuels (k : Oid) (α : Fuel) (F : OidMap (Layer × Measure)) : IProp GF :=
  iprop(⌜α < ω⌝ ∗ bound k α ∗ OPreds.collectFuels α F)

instance fuels_timeless (k : Oid) (α : Fuel) (F : OidMap (Layer × Measure)) :
    Timeless (fuels (GF := GF) k α F) := by
  unfold fuels; infer_instance

theorem fuels_init (k : Oid) : (∃ b : Nat, bound k b) ⊢@{IProp GF} ∃ α, fuels k α ∅ := by
  unfold fuels OPreds.collectFuels
  iintro ⟨%b, #Hb⟩
  iexists (b : Fuel)
  isplitr
  · ipureintro
    rw [natCast_def]
    exact ofNat_lt_omega b
  isplitl
  · iexact Hb
  · iapply BigSepM.bigSepM_empty.mpr
    iempintro

/-- Add the fuel of an obligation at any layer to the package; an earlier entry for `g` is
dropped. -/
theorem fuels_add (k : Oid) (α : Fuel) (F : OidMap (Layer × Measure)) (g : Oid) (ℓ : Layer)
    (μ : Measure) :
    fuels k α F ⊢@{IProp GF} OPreds.oblFuel g ℓ (μ * ▽) ==∗ fuels k α (insert F g (ℓ, μ)) := by
  unfold fuels
  iintro ⟨%hα, #Hb, HF⟩ Hf
  have hω : α ≤ Measure.rep ℓ ▽ := by
    rw [Measure.rep_extend_eq]
    exact Ordinal.le_trans (Ordinal.le_of_lt hα) (le_nadd_self _ _)
  imod OPreds.collectFuels_insert F g μ hω $$ HF Hf with HF
  imodintro
  iframe Hb HF
  ipureintro
  exact hα

/-- Spending one credit strictly lowers the bound and releases one copy of every collected
fuel. -/
theorem fuels_decr (k : Oid) (α : Fuel) (F : OidMap (Layer × Measure)) :
    fuels k α F ⊢@{IProp GF} cred k 1 ==∗
      ∃ α₀, ⌜α₀ < α⌝ ∗ fuels k α₀ F ∗ [∗map] g ↦ lm ∈ F, OPreds.oblFuel g lm.1 lm.2 := by
  unfold fuels
  iintro ⟨%hα, #Hb, HF⟩ Hc
  imod cred_spend zero_lt_one $$ [$Hb $Hc] with ⟨%α₀, %hα₀, #Hb₀⟩
  imod OPreds.collectFuels_decr F hα₀ $$ HF with ⟨HF, HC⟩
  imodintro
  iexists α₀
  isplitr
  · ipureintro
    exact hα₀
  iframe HC HF Hb₀
  ipureintro
  exact Ordinal.lt_trans hα₀ hα

end OFair

end Lantana.Model

/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.Model.Ghost.Cells
public import Lantana.Model.Obligations.Forest

/-! # The ghost state of obligations

The ghost state of the obligations, in the cells of the model (`Lantana/Model/Ghost/Cells.lean`):
the map of states (`ModelIn.oblState`), the map of the names of each obligation's cells
(`ModelIn.oblNames`), and per obligation a bound and a bank of fuel, named in the maps of names
`ModelIn.oblBound` and `ModelIn.oblBank`. Each obligation has a persistent bound, a state (a
fraction of assigned, or the persistent discharged) and a bank: the invariant `osat` holds the
debt, which bounds the cash in circulation. `OSat.oblInv k g` is what `osat` holds of one
obligation. They have the rank zero. See `docs/model.md`, §8.

## Main statements
`OSat.names_alloc`, `OSat.assigned_to_discharged`, `OSat.fuel_split`, `OSat.supply_issue`,
`OSat.supply_spend` -/

@[expose] public noncomputable section

namespace Lantana.Model

open Iris Iris.BI Iris.ProofMode Iris.Std LawfulPartialMap NoStepIndex
open Ordinals Ordinal

/-! ## Per-obligation predicates -/

namespace OSat

variable {B : Type 2} [UCMRA B] {GF : Type 3 → Type 3} [∀ X, UCMRA (GF X)] {Idx : Type}
  [ModelIn Idx B]

/-- The ghost names of the cells of obligation `k` are `ns` (persistent). -/
def names (k : OblId) (ns : OblNames) : iProp B GF :=
  ghostMapElemAt ModelIn.oblNames .discard k ns

instance names_hasRank (k : OblId) (ns : OblNames) :
    HasRank (names k ns : iProp B GF) Rank.zero := by
  unfold names; infer_instance

/-- Obligation `k` exists. -/
def elem (k : OblId) : iProp B GF :=
  iprop(∃ ns, names k ns)

instance elem_hasRank (k : OblId) : HasRank (elem k : iProp B GF) Rank.zero := by
  unfold elem; infer_instance

/-- Ownership of the bound named `γ`. -/
def boundOwn (γ : GName) (β : Fuel) : iProp B GF :=
  ownNamed (Component.base.comp ModelIn.oblBound) γ (toAgree ⟨β⟩)

instance boundOwn_hasRank (γ : GName) (β : Fuel) :
    HasRank (boundOwn γ β : iProp B GF) Rank.zero :=
  HasRank.ownM_base _

/-- Ownership of the bank named `γ`. -/
def bankOwn (γ : GName) (x : Bank Fuel) : iProp B GF :=
  ownNamed (Component.base.comp ModelIn.oblBank) γ x

instance bankOwn_hasRank (γ : GName) (x : Bank Fuel) :
    HasRank (bankOwn γ x : iProp B GF) Rank.zero :=
  HasRank.ownM_base _

instance boundOwn_persistent (γ : GName) (β : Fuel) :
    Persistent (boundOwn γ β : iProp B GF) := by
  unfold boundOwn; infer_instance

theorem bankOwn_op (γ : GName) (x y : Bank Fuel) :
    bankOwn γ (x • y) ⊣⊢@{iProp B GF} bankOwn γ x ∗ bankOwn γ y := by
  unfold bankOwn; exact ownNamed_op

theorem bankOwn_valid (γ : GName) (x : Bank Fuel) :
    bankOwn γ x ⊢@{iProp B GF} ⌜✓ x⌝ := by
  unfold bankOwn; exact ownNamed_valid

theorem bankOwn_update {γ : GName} {x y : Bank Fuel} (h : x ~~> y) :
    bankOwn γ x ⊢@{iProp B GF} |==> bankOwn γ y := by
  unfold bankOwn; exact ownNamed_update h

theorem bankOwn_updateP {γ : GName} {x : Bank Fuel} {P : Bank Fuel → Prop} (h : x ~~>: P) :
    bankOwn γ x ⊢@{iProp B GF} |==> ∃ y, ⌜P y⌝ ∗ bankOwn γ y := by
  unfold bankOwn
  iintro H
  imod ownNamed_updateP h $$ H with ⟨%y, %hy, H⟩
  imodintro
  iexists y
  iframe H
  ipureintro
  exact hy

theorem boundOwn_agree (γ : GName) (β₁ β₂ : Fuel) :
    boundOwn γ β₁ ∗ boundOwn γ β₂ ⊢@{iProp B GF} ⌜β₁ = β₂⌝ := by
  unfold boundOwn
  iintro ⟨H₁, H₂⟩
  icombine H₁ H₂ gives %hv
  ipureintro
  exact DiscreteO.eqv_inj (toAgree_op_valid_iff_eq.mp hv)

/-- The fuel bound of obligation `k` is `β` (persistent). -/
def bound (k : OblId) (β : Fuel) : iProp B GF :=
  iprop(∃ ns, names k ns ∗ boundOwn ns.bound β)

instance bound_hasRank (k : OblId) (β : Fuel) : HasRank (bound k β : iProp B GF) Rank.zero := by
  unfold bound; infer_instance

/-- A fraction `q` of the assigned state of obligation `k`. -/
def assigned (k : OblId) (q : Qp) : iProp B GF :=
  ghostMapElemAt ModelIn.oblState (.own q) k false

instance assigned_hasRank (k : OblId) (q : Qp) :
    HasRank (assigned k q : iProp B GF) Rank.zero := by
  unfold assigned; infer_instance

/-- Obligation `k` is discharged (persistent). -/
def discharged (k : OblId) : iProp B GF :=
  ghostMapElemAt ModelIn.oblState .discard k true

instance discharged_hasRank (k : OblId) : HasRank (discharged k : iProp B GF) Rank.zero := by
  unfold discharged; infer_instance

/-- Fuel (cash) `a` of obligation `k`. -/
def fuel (k : OblId) (a : Fuel) : iProp B GF :=
  iprop(∃ ns, names k ns ∗ bankOwn ns.bank (Bank.cash a))

instance fuel_hasRank (k : OblId) (a : Fuel) : HasRank (fuel k a : iProp B GF) Rank.zero := by
  unfold fuel; infer_instance

/-- A positive fuel of obligation `k`. Reducible, so that the proof mode sees the existential. -/
abbrev fuelPos (k : OblId) : iProp B GF :=
  iprop(∃ c, ⌜0 < c⌝ ∗ fuel k c)

/-- A fraction `q` of the fuel supply (debt) `a` of obligation `k`: the cash of `k` in
circulation is at most `a`. -/
def supply (k : OblId) (a : Fuel) (q : Qp) : iProp B GF :=
  iprop(∃ ns, names k ns ∗ bankOwn ns.bank (Bank.debtOf a q))

instance supply_hasRank (k : OblId) (a : Fuel) (q : Qp) :
    HasRank (supply k a q : iProp B GF) Rank.zero := by
  unfold supply; infer_instance

/-- The authoritative state map. -/
def stateAuth (S : OblMap Bool) : iProp B GF :=
  ghostMapAuthAt ModelIn.oblState (.own 1) S

instance stateAuth_hasRank (S : OblMap Bool) : HasRank (stateAuth S : iProp B GF) Rank.zero := by
  unfold stateAuth; infer_instance

/-- The authoritative map of names. -/
def namesAuth (Ns : OblMap OblNames) : iProp B GF :=
  ghostMapAuthAt ModelIn.oblNames (.own 1) Ns

instance namesAuth_hasRank (Ns : OblMap OblNames) :
    HasRank (namesAuth Ns : iProp B GF) Rank.zero := by
  unfold namesAuth; infer_instance

/-! ### Instances -/

instance names_persistent (k : OblId) (ns : OblNames) :
    Persistent (names k ns : iProp B GF) := by
  unfold names; infer_instance

instance elem_persistent (k : OblId) : Persistent (elem k : iProp B GF) := by
  unfold elem; infer_instance

instance bound_persistent (k : OblId) (β : Fuel) : Persistent (bound k β : iProp B GF) := by
  unfold bound; infer_instance

instance assigned_fractional (k : OblId) : Fractional (assigned k : Qp → iProp B GF) where
  fractional p q := by
    unfold assigned
    exact (ghostMapElemAt_fractional _ k false).fractional p q

instance assigned_asFractional (k : OblId) (q : Qp) {ioΦ ioq : InOut} :
    AsFractional (assigned k q : iProp B GF) ioΦ (assigned k) ioq q where
  as_fractional := .rfl
  as_fractional_fractional := assigned_fractional k

instance discharged_persistent (k : OblId) : Persistent (discharged k : iProp B GF) := by
  unfold discharged; infer_instance

/-! ### Names -/

theorem names_agree (k : OblId) (ns₁ ns₂ : OblNames) :
    names k ns₁ ∗ names k ns₂ ⊢@{iProp B GF} ⌜ns₁ = ns₂⌝ :=
  ghostMapElemAt_agree

theorem names_lookup (Ns : OblMap OblNames) (k : OblId) (ns : OblNames) :
    namesAuth Ns ∗ names k ns ⊢@{iProp B GF} ⌜get? Ns k = some ns⌝ := by
  unfold namesAuth names
  exact ghostMapAt_lookup

theorem elem_lookup (Ns : OblMap OblNames) (k : OblId) :
    namesAuth Ns ∗ elem k ⊢@{iProp B GF} ⌜(get? Ns k).isSome⌝ := by
  unfold elem
  iintro ⟨Ha, %ns, Hn⟩
  icases names_lookup Ns k ns $$ [$Ha $Hn] with %h
  ipureintro
  simp [h]

theorem names_insert {Ns : OblMap OblNames} {k : OblId} (hk : get? Ns k = none) (ns : OblNames) :
    namesAuth Ns ⊢@{iProp B GF} |==> (namesAuth (insert Ns k ns) ∗ names k ns) := by
  unfold namesAuth names
  iintro Ha
  iapply ghostMapAt_insert_persist k ns hk $$ Ha

theorem names_alloc {Ns : OblMap OblNames} {k : OblId} (hk : get? Ns k = none) (β a : Fuel) :
    namesAuth Ns ⊢@{iProp B GF} |==> ∃ ns, namesAuth (insert Ns k ns) ∗ bound k β ∗
      supply k a 1 ∗ fuel k a := by
  iintro Ha
  imod ownNamed_alloc (c := Component.base.comp ModelIn.oblBound)
    (f := fun _ => toAgree (⟨β⟩ : DiscreteO Fuel)) (fun _ => Agree.toAgree_valid)
    with ⟨%γb, #Hb⟩
  imod ownNamed_alloc (c := Component.base.comp ModelIn.oblBank)
    (f := fun _ => Bank.debtOf a 1 • Bank.cash a)
    (fun _ => Bank.debtOf_cash_valid.mpr ⟨OCM.le_rfl, (Qp.le_iff).mpr (by simp)⟩) with ⟨%γf, Hf⟩
  imod names_insert hk ⟨γb, γf⟩ $$ Ha with ⟨Ha, #Hn⟩
  icases ownNamed_op $$ Hf with ⟨Hs, Hc⟩
  imodintro
  iexists ⟨γb, γf⟩
  iframe Ha
  unfold bound supply fuel boundOwn bankOwn
  isplitr
  · iexists ⟨γb, γf⟩
    iframe Hn
    iexact Hb
  isplitl [Hs]
  · iexists ⟨γb, γf⟩
    iframe Hn
    iexact Hs
  · iexists ⟨γb, γf⟩
    iframe Hn
    iexact Hc

/-! ### Bound -/

theorem bound_agree (k : OblId) (β₁ β₂ : Fuel) :
    bound k β₁ ∗ bound k β₂ ⊢@{iProp B GF} ⌜β₁ = β₂⌝ := by
  unfold bound
  iintro ⟨⟨%ns₁, #Hn₁, H₁⟩, ⟨%ns₂, #Hn₂, H₂⟩⟩
  icases names_agree k ns₁ ns₂ $$ [$Hn₁ $Hn₂] with %h
  subst h
  iapply boundOwn_agree $$ [$H₁ $H₂]

theorem bound_elem (k : OblId) (β : Fuel) : bound k β ⊢@{iProp B GF} elem k := by
  unfold bound elem
  iintro ⟨%ns, #Hn, -⟩
  iexists ns
  iexact Hn

/-! ### State -/

theorem assigned_frac_valid (k : OblId) (q : Qp) : assigned k q ⊢@{iProp B GF} ⌜q ≤ 1⌝ := by
  unfold assigned
  iintro H
  icases ghostMapElemAt_valid $$ H with %h
  ipureintro
  exact DFrac.valid_own.mp h

theorem assigned_valid_2 (k : OblId) (q₁ q₂ : Qp) :
    assigned k q₁ ∗ assigned k q₂ ⊢@{iProp B GF} ⌜q₁ + q₂ ≤ 1⌝ := by
  unfold assigned
  iintro ⟨H₁, H₂⟩
  icombine H₁ H₂ gives %⟨h, -⟩
  ipureintro
  exact DFrac.valid_own.mp h

theorem assigned_discharged_false (k : OblId) (q : Qp) :
    assigned k q ∗ discharged k ⊢@{iProp B GF} False := by
  unfold assigned discharged
  iintro ⟨H₁, H₂⟩
  icases ghostMapElemAt_agree $$ [$H₁ $H₂] with %h
  cases h

theorem state_lookup_assigned (S : OblMap Bool) (k : OblId) (q : Qp) :
    stateAuth S ∗ assigned k q ⊢@{iProp B GF} ⌜get? S k = some false⌝ := by
  unfold stateAuth assigned
  exact ghostMapAt_lookup

theorem state_lookup_discharged (S : OblMap Bool) (k : OblId) :
    stateAuth S ∗ discharged k ⊢@{iProp B GF} ⌜get? S k = some true⌝ := by
  unfold stateAuth discharged
  exact ghostMapAt_lookup

theorem state_insert_assigned {S : OblMap Bool} {k : OblId} (hk : get? S k = none) :
    stateAuth S ⊢@{iProp B GF} |==> (stateAuth (insert S k false) ∗ assigned k 1) := by
  unfold stateAuth assigned
  iintro Ha
  iapply ghostMapAt_insert k false hk $$ Ha

theorem state_insert_discharged {S : OblMap Bool} {k : OblId} (hk : get? S k = none) :
    stateAuth S ⊢@{iProp B GF} |==> (stateAuth (insert S k true) ∗ discharged k) := by
  unfold stateAuth discharged
  iintro Ha
  iapply ghostMapAt_insert_persist k true hk $$ Ha

theorem assigned_to_discharged (S : OblMap Bool) (k : OblId) :
    stateAuth S ∗ assigned k 1 ⊢@{iProp B GF}
      |==> (stateAuth (insert S k true) ∗ discharged k) := by
  unfold stateAuth assigned discharged
  iintro ⟨Ha, H⟩
  imod ghostMapAt_update true $$ [$Ha $H] with ⟨Ha, H⟩
  imod ghostMapElemAt_persist $$ H with H
  imodintro
  iframe

/-! ### Fuel (cash) -/

private theorem bank_combine (k : OblId) (x y : Bank Fuel) :
    (∃ ns, names k ns ∗ bankOwn ns.bank x) ∗ (∃ ns, names k ns ∗ bankOwn ns.bank y) ⊢@{iProp B GF}
      ∃ ns, names k ns ∗ bankOwn ns.bank (x • y) := by
  iintro ⟨⟨%ns₁, #Hn₁, H₁⟩, ⟨%ns₂, #Hn₂, H₂⟩⟩
  icases names_agree k ns₁ ns₂ $$ [$Hn₁ $Hn₂] with %h
  subst h
  iexists ns₁
  iframe Hn₁
  iapply (bankOwn_op _ x y).mpr
  isplitl [H₁]
  · iexact H₁
  · iexact H₂

private theorem bank_split (k : OblId) (x y : Bank Fuel) :
    (∃ ns, names k ns ∗ bankOwn ns.bank (x • y)) ⊢@{iProp B GF}
      (∃ ns, names k ns ∗ bankOwn ns.bank x) ∗ (∃ ns, names k ns ∗ bankOwn ns.bank y) := by
  iintro ⟨%ns, #Hn, H⟩
  icases bankOwn_op _ x y $$ H with ⟨H₁, H₂⟩
  isplitl [H₁]
  · iexists ns
    iframe Hn
    iexact H₁
  · iexists ns
    iframe Hn
    iexact H₂

private theorem bank_update {k : OblId} {x y : Bank Fuel} (h : x ~~> y) :
    (∃ ns, names k ns ∗ bankOwn ns.bank x) ⊢@{iProp B GF}
      |==> ∃ ns, names k ns ∗ bankOwn ns.bank y := by
  iintro ⟨%ns, #Hn, H⟩
  imod bankOwn_update h $$ H with H
  imodintro
  iexists ns
  iframe Hn
  iexact H

theorem fuel_mono {k : OblId} {a₀ a₁ : Fuel} (h : a₀ ≤ a₁) :
    fuel k a₁ ⊢@{iProp B GF} |==> fuel k a₀ :=
  bank_update (Bank.cash_update h)

theorem fuel_split (k : OblId) (a₀ a₁ : Fuel) :
    fuel k (a₀ +ₕ a₁) ⊣⊢@{iProp B GF} fuel k a₀ ∗ fuel k a₁ :=
  ⟨bank_split k (Bank.cash a₀) (Bank.cash a₁), bank_combine k (Bank.cash a₀) (Bank.cash a₁)⟩

theorem fuel_mono_split {k : OblId} {a₀ a₁ a₂ : Fuel} (h : a₀ +ₕ a₁ ≤ a₂) :
    fuel k a₂ ⊢@{iProp B GF} |==> (fuel k a₀ ∗ fuel k a₁) :=
  (fuel_mono h).trans (BIUpdate.mono (fuel_split k a₀ a₁).mp)

theorem fuel_lt {k : OblId} {a₀ a₁ : Fuel} (h : a₀ < a₁) :
    fuel k a₁ ⊢@{iProp B GF} |==> (fuel k a₀ ∗ fuelPos k) := by
  obtain ⟨c, hc, hle⟩ := Ordinal.lt_exists_left.mpr h
  iintro H
  imod fuel_mono_split hle $$ H with ⟨H₀, Hc⟩
  imodintro
  iframe H₀
  iexists c
  iframe Hc
  ipureintro
  exact hc

instance fuel_intoSep (k : OblId) (a₀ a₁ : Fuel) :
    IntoSep (fuel k (a₀ +ₕ a₁) : iProp B GF) (fuel k a₀) (fuel k a₁) where
  into_sep := (fuel_split k a₀ a₁).mp

instance fuel_fromSep (k : OblId) (a₀ a₁ : Fuel) :
    FromSep (fuel k (a₀ +ₕ a₁) : iProp B GF) (fuel k a₀) (fuel k a₁) where
  from_sep := (fuel_split k a₀ a₁).mpr

instance fuel_combineSepAs (k : OblId) (a₀ a₁ : Fuel) :
    CombineSepAs (fuel k a₀ : iProp B GF) (fuel k a₁) (fuel k (a₀ +ₕ a₁)) where
  combine_sep_as := (fuel_split k a₀ a₁).mpr

/-! #### Over lists and sets of obligations -/

theorem fuel_mono_list {L : List OblId} {a₀ a₁ : Fuel} (h : a₀ ≤ a₁) :
    ([∗list] k ∈ L, fuel k a₁) ⊢@{iProp B GF} |==> [∗list] k ∈ L, fuel k a₀ :=
  (BigSepL.bigSepL_mono_of_forall (fuel_mono h)).trans (BigSepL.bigSepL_bupd _ L)

theorem fuel_split_list (L : List OblId) (a₀ a₁ : Fuel) :
    ([∗list] k ∈ L, fuel k (a₀ +ₕ a₁)) ⊣⊢@{iProp B GF}
      ([∗list] k ∈ L, fuel k a₀) ∗ [∗list] k ∈ L, fuel k a₁ :=
  ⟨(BigSepL.bigSepL_mono_of_forall (fuel_split _ a₀ a₁).mp).trans BigSepL.bigSepL_sep_eqv.mp,
    BigSepL.bigSepL_sep_eqv.mpr.trans (BigSepL.bigSepL_mono_of_forall (fuel_split _ a₀ a₁).mpr)⟩

theorem fuel_mono_split_list {L : List OblId} {a₀ a₁ a₂ : Fuel} (h : a₀ +ₕ a₁ ≤ a₂) :
    ([∗list] k ∈ L, fuel k a₂) ⊢@{iProp B GF}
      |==> (([∗list] k ∈ L, fuel k a₀) ∗ [∗list] k ∈ L, fuel k a₁) :=
  (fuel_mono_list h).trans (BIUpdate.mono (fuel_split_list L a₀ a₁).mp)

theorem fuel_lt_list {L : List OblId} {a₀ a₁ : Fuel} (h : a₀ < a₁) :
    ([∗list] k ∈ L, fuel k a₁) ⊢@{iProp B GF}
      |==> (([∗list] k ∈ L, fuel k a₀) ∗ [∗list] k ∈ L, fuelPos k) :=
  (BigSepL.bigSepL_mono_of_forall (fuel_lt h)).trans <|
    (BigSepL.bigSepL_bupd _ L).trans (BIUpdate.mono BigSepL.bigSepL_sep_eqv.mp)

theorem fuel_mono_set {K : OblIds} {a₀ a₁ : Fuel} (h : a₀ ≤ a₁) :
    ([∗set] k ∈ K, fuel k a₁) ⊢@{iProp B GF} |==> [∗set] k ∈ K, fuel k a₀ :=
  (BigSepS.bigSepS_mono_of_forall fun _ => fuel_mono h).trans (BigSepS.bigSepS_bupd _ K)

theorem fuel_split_set (K : OblIds) (a₀ a₁ : Fuel) :
    ([∗set] k ∈ K, fuel k (a₀ +ₕ a₁)) ⊣⊢@{iProp B GF}
      ([∗set] k ∈ K, fuel k a₀) ∗ [∗set] k ∈ K, fuel k a₁ :=
  ⟨(BigSepS.bigSepS_mono_of_forall fun _ => (fuel_split _ a₀ a₁).mp).trans BigSepS.bigSepS_sep.mp,
    BigSepS.bigSepS_sep.mpr.trans
      (BigSepS.bigSepS_mono_of_forall fun _ => (fuel_split _ a₀ a₁).mpr)⟩

theorem fuel_mono_split_set {K : OblIds} {a₀ a₁ a₂ : Fuel} (h : a₀ +ₕ a₁ ≤ a₂) :
    ([∗set] k ∈ K, fuel k a₂) ⊢@{iProp B GF}
      |==> (([∗set] k ∈ K, fuel k a₀) ∗ [∗set] k ∈ K, fuel k a₁) :=
  (fuel_mono_set h).trans (BIUpdate.mono (fuel_split_set K a₀ a₁).mp)

theorem fuel_lt_set {K : OblIds} {a₀ a₁ : Fuel} (h : a₀ < a₁) :
    ([∗set] k ∈ K, fuel k a₁) ⊢@{iProp B GF}
      |==> (([∗set] k ∈ K, fuel k a₀) ∗ [∗set] k ∈ K, fuelPos k) :=
  (BigSepS.bigSepS_mono_of_forall fun _ => fuel_lt h).trans <|
    (BigSepS.bigSepS_bupd _ K).trans (BIUpdate.mono BigSepS.bigSepS_sep.mp)

/-! ### Fuel (supply) -/

instance supply_fractional (k : OblId) (a : Fuel) :
    Fractional (supply k a : Qp → iProp B GF) where
  fractional p q := by
    unfold supply
    rw [Bank.debtOf_split (add := nadd) a p q]
    exact ⟨bank_split k _ _, bank_combine k _ _⟩

instance supply_asFractional (k : OblId) (a : Fuel) (q : Qp) {ioΦ ioq : InOut} :
    AsFractional (supply k a q : iProp B GF) ioΦ (supply k a) ioq q where
  as_fractional := .rfl
  as_fractional_fractional := supply_fractional k a

theorem supply_mono {k : OblId} {a₀ a₁ : Fuel} (q : Qp) (h : a₀ ≤ a₁) :
    supply k a₀ q ⊢@{iProp B GF} |==> supply k a₁ q :=
  bank_update (Bank.debtOf_update h)

theorem supply_add (k : OblId) (a₀ a₁ : Fuel) (q₀ q₁ : Qp) :
    supply k a₀ q₀ ∗ supply k a₁ q₁ ⊢@{iProp B GF}
      ∃ b, supply k b (q₀ + q₁) ∗ ⌜b ≤ a₀ ∧ b ≤ a₁⌝ := by
  refine (bank_combine k _ _).trans ?_
  rw [Bank.debtOf_op_debtOf (add := nadd)]
  unfold supply
  iintro H
  iexists min a₀ a₁
  iframe H
  ipureintro
  exact ⟨OCM.min_le_left a₀ a₁, OCM.min_le_right a₀ a₁⟩

theorem supply_frac_valid (k : OblId) (a : Fuel) (q : Qp) :
    supply k a q ⊢@{iProp B GF} ⌜q ≤ 1⌝ := by
  unfold supply
  iintro ⟨%ns, -, H⟩
  icases bankOwn_valid _ _ $$ H with %h
  ipureintro
  exact (Bank.debt_valid.mp h).2

theorem supply_fuel_le (k : OblId) (a c : Fuel) (q : Qp) :
    supply k a q ∗ fuel k c ⊢@{iProp B GF} ⌜c ≤ a⌝ := by
  refine (bank_combine k _ _).trans ?_
  iintro ⟨%ns, -, H⟩
  icases bankOwn_valid _ _ $$ H with %hv
  ipureintro
  exact (Bank.debtOf_cash_valid.mp hv).1

theorem supply_issue (k : OblId) (a₀ a₁ : Fuel) :
    supply k a₀ 1 ⊢@{iProp B GF} |==> (supply k (a₀ +ₕ a₁) 1 ∗ fuel k a₁) :=
  (bank_update (Bank.debtOf_owe a₀ a₁)).trans (BIUpdate.mono (bank_split k _ _))

theorem supply_spend (k : OblId) (a₀ a₁ : Fuel) (q : Qp) :
    supply k a₀ q ∗ fuel k a₁ ⊢@{iProp B GF} |==> ∃ a₂, ⌜a₁ +ₕ a₂ ≤ a₀⌝ ∗ supply k a₂ q := by
  refine (bank_combine k _ _).trans ?_
  unfold supply
  iintro ⟨%ns, #Hn, H⟩
  imod bankOwn_updateP (Bank.debtOf_pay a₀ a₁ q) $$ H with ⟨%x, %⟨a₂, rfl, ha₂⟩, H⟩
  imodintro
  iexists a₂
  isplitr
  · ipureintro
    exact ha₂
  · iexists ns
    iframe Hn
    iexact H

theorem supply_issue_2 {k : OblId} {q₀ q₁ : Qp} (hq : q₀ + q₁ = 1) (a₀ a₁ b : Fuel) :
    supply k a₀ q₀ ∗ supply k a₁ q₁ ⊢@{iProp B GF}
      |==> (supply k (a₀ +ₕ b) q₀ ∗ supply k (a₀ +ₕ b) q₁ ∗ fuel k b) := by
  have e₁ : supply k a₀ (q₀ + q₁) ⊢@{iProp B GF} supply k a₀ 1 := by
    rw [hq]
  have e₂ : supply k (a₀ +ₕ b) 1 ⊢@{iProp B GF} supply k (a₀ +ₕ b) q₀ ∗ supply k (a₀ +ₕ b) q₁ := by
    rw [← hq]
    exact ((supply_fractional k _).fractional q₀ q₁).mp
  iintro H
  icases supply_add k a₀ a₁ q₀ q₁ $$ H with ⟨%c, H, %hc⟩
  imod supply_mono (q₀ + q₁) hc.1 $$ H with H
  ihave H := e₁ $$ H
  imod supply_issue k a₀ b $$ H with ⟨H, Hf⟩
  icases e₂ $$ H with ⟨H₀, H₁⟩
  imodintro
  iframe

theorem supply_spend_2 (k : OblId) (a₀ a₁ c : Fuel) (q₀ q₁ : Qp) :
    supply k a₀ q₀ ∗ supply k a₁ q₁ ∗ fuel k c ⊢@{iProp B GF}
      |==> ∃ a₂, ⌜c +ₕ a₂ ≤ a₀ ∧ c +ₕ a₂ ≤ a₁⌝ ∗ supply k a₂ q₀ ∗ supply k a₂ q₁ := by
  iintro ⟨H₀, H₁, Hf⟩
  icases supply_add k a₀ a₁ q₀ q₁ $$ [$H₀ $H₁] with ⟨%b, H, %hb⟩
  imod supply_spend k b c (q₀ + q₁) $$ [$H $Hf] with ⟨%a₂, %ha₂, H⟩
  icases (supply_fractional k a₂).fractional q₀ q₁ $$ H with ⟨H₀, H₁⟩
  imodintro
  iexists a₂
  iframe H₀ H₁
  ipureintro
  exact ⟨Ordinal.le_trans ha₂ hb.1, Ordinal.le_trans ha₂ hb.2⟩

/-! ### The invariant of one obligation -/

/-- The invariant of obligation `k` in state `g`: a bound `β`, the whole supply `α ≤ β`, and `α`
at most the model fuel (assigned) or the persistent discharged state. -/
@[reducible] def oblInv (k : OblId) : Obligation → iProp B GF
  | .assigned a _ => iprop(∃ β, bound k β ∗ ∃ α, supply k α 1 ∗ ⌜α ≤ β ∧ α ≤ a⌝)
  | .discharged => iprop(∃ β, bound k β ∗ ∃ α, supply k α 1 ∗ ⌜α ≤ β⌝ ∗ discharged k)

instance oblInv_hasRank (k : OblId) (g : Obligation) :
    HasRank (oblInv k g : iProp B GF) Rank.zero := by
  cases g <;> unfold oblInv <;> infer_instance

end OSat

end Lantana.Model

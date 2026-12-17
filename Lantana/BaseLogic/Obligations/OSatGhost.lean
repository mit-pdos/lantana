/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Iris.Algebra.Agree
public import Lantana.BaseLogic.Ghost.GhostMap
public import Lantana.Algebra.Bank
public import Lantana.BaseLogic.Ghost.Own
public import Lantana.BaseLogic.Obligations.Obligation
public import Lantana.BaseLogic.Obligations.Forest

/-! # The ghost state of obligations

The ghost state of the obligations (`OSatGS_gen`): a state map, a map of per-obligation ghost
names, and per obligation a bound and a bank of fuel. Each obligation `k` has a persistent bound
`OSat.bound k β`, a state (`OSat.assigned k q` or the persistent `OSat.discharged k`) and a bank
of fuel: the debt `OSat.supply k α 1`, which the invariant `osat` holds, and the cash
`OSat.fuel k a`; `OSat.oblInv k g` is what `osat` holds of one obligation.
See `docs/model.md`, §8. -/

@[expose] public noncomputable section

namespace Lantana.Model

open Iris Iris.BI Iris.ProofMode Iris.Std LawfulPartialMap NoStepIndex
open Ordinals Ordinal

namespace Obligation

/-- Whether an obligation is discharged: the status kept by the state ghost map. -/
def isDischarged : Obligation → Bool
  | assigned _ _ => false
  | discharged => true

@[simp] theorem isDischarged_assigned {a : Fuel} {t : ThreadId} :
    (assigned a t).isDischarged = false := rfl

@[simp] theorem isDischarged_discharged : discharged.isDischarged = true := rfl

end Obligation

/-! ## Ghost state -/

/-- The ghost names of the per-obligation cameras: the bound and the bank. -/
structure OblNames where
  /-- The ghost name of the bound (`Agree (DiscreteO Fuel)`). -/
  bound : GName
  /-- The ghost name of the bank of fuel (`Bank Fuel`). -/
  bank : GName
  deriving DecidableEq

/-- The ghost state of obligations that a world provides: the state map, the name map, and the
per-obligation cameras of the bound and of the bank (in `Type 2`). -/
class OSatGpreS_gen (G : GSig) where
  [stateG : GhostMapG_gen G OblId Bool OblMap]
  [namesG : GhostMapG_gen G OblId OblNames OblMap]
  boundG : Ghost.ElemG G (Agree (DiscreteO Fuel))
  bankG : Ghost.ElemG G (Bank Fuel)

attribute [reducible, instance] OSatGpreS_gen.stateG OSatGpreS_gen.namesG OSatGpreS_gen.boundG
  OSatGpreS_gen.bankG

/-- The ghost state of obligations: the names of the state map and of the name map. -/
class OSatGS_gen (G : GSig) extends toOSatGpreS : OSatGpreS_gen G where
  /-- The ghost name of the state map. -/
  stateName : GName
  /-- The ghost name of the map of per-obligation names. -/
  namesName : GName

/-! ## Per-obligation predicates -/

namespace OSat

variable {PROP : Type _} {G : GSig} [GhostG PROP G] [OSatGS_gen G]

/-- The ghost names of the cameras of obligation `k` are `ns` (persistent). -/
def names (k : OblId) (ns : OblNames) : PROP :=
  OSatGS_gen.namesName (G := G) ↪◯MAP[k]{DFrac.discard} ns

/-- Obligation `k` exists. -/
def elem (k : OblId) : PROP :=
  iprop(∃ ns, names k ns)

/-- Ownership of the bound camera at the name `γ`. -/
def boundOwn (γ : GName) (β : Fuel) : PROP :=
  iOwn (A := Agree (DiscreteO Fuel)) γ (toAgree ⟨β⟩)

/-- Ownership of the bank camera at the name `γ`. -/
def bankOwn (γ : GName) (x : Bank Fuel) : PROP :=
  iOwn (A := Bank Fuel) γ x

instance boundOwn_persistent (γ : GName) (β : Fuel) : Persistent (boundOwn (PROP := PROP) γ β) := by
  unfold boundOwn; infer_instance



theorem bankOwn_op (γ : GName) (x y : Bank Fuel) :
    bankOwn γ (x • y) ⊣⊢@{PROP} bankOwn γ x ∗ bankOwn γ y := by
  unfold bankOwn; exact iOwn_op

theorem bankOwn_valid (γ : GName) (x : Bank Fuel) :
    bankOwn γ x ⊢@{PROP} ⌜✓ x⌝ := by
  unfold bankOwn
  iintro H
  icases iOwn_valid $$ H with %h
  ipureintro
  exact h

theorem bankOwn_update {γ : GName} {x y : Bank Fuel} (h : x ~~> y) :
    bankOwn γ x ⊢@{PROP} |==> bankOwn γ y := by
  unfold bankOwn; exact iOwn_update h

theorem bankOwn_updateP {γ : GName} {x : Bank Fuel} {P : Bank Fuel → Prop} (h : x ~~>: P) :
    bankOwn γ x ⊢@{PROP} |==> ∃ y, ⌜P y⌝ ∗ bankOwn γ y := by
  unfold bankOwn; exact iOwn_updateP h

theorem boundOwn_agree (γ : GName) (β₁ β₂ : Fuel) :
    boundOwn γ β₁ ∗ boundOwn γ β₂ ⊢@{PROP} ⌜β₁ = β₂⌝ := by
  unfold boundOwn
  iintro ⟨H₁, H₂⟩
  icombine H₁ H₂ gives %hv
  ipureintro
  exact DiscreteO.eqv_inj (toAgree_op_valid_iff_eq.mp hv)

/-- The fuel bound of obligation `k` is `β` (persistent). -/
def bound (k : OblId) (β : Fuel) : PROP :=
  iprop(∃ ns, names k ns ∗ boundOwn ns.bound β)

/-- A fraction `q` of the assigned state of obligation `k`. -/
def assigned (k : OblId) (q : Qp) : PROP :=
  OSatGS_gen.stateName (G := G) ↪◯MAP[k]{DFrac.own q} false

/-- Obligation `k` is discharged (persistent). -/
def discharged (k : OblId) : PROP :=
  OSatGS_gen.stateName (G := G) ↪◯MAP[k]{DFrac.discard} true

/-- Fuel (cash) `a` of obligation `k`. -/
def fuel (k : OblId) (a : Fuel) : PROP :=
  iprop(∃ ns, names k ns ∗ bankOwn ns.bank (Bank.cash a))

/-- A fraction `q` of the fuel supply (debt) `a` of obligation `k`: the cash of `k` in
circulation is at most `a`. -/
def supply (k : OblId) (a : Fuel) (q : Qp) : PROP :=
  iprop(∃ ns, names k ns ∗ bankOwn ns.bank (Bank.debtOf a q))

/-- The authoritative state map. -/
def stateAuth (S : OblMap Bool) : PROP :=
  OSatGS_gen.stateName (G := G) ↪●MAP S

/-- The authoritative map of names. -/
def namesAuth (Ns : OblMap OblNames) : PROP :=
  OSatGS_gen.namesName (G := G) ↪●MAP Ns

/-! ### Instances -/

instance names_persistent (k : OblId) (ns : OblNames) : Persistent (names (PROP := PROP) k ns) := by
  unfold names; infer_instance


instance elem_persistent (k : OblId) : Persistent (elem (PROP := PROP) k) := by
  unfold elem; infer_instance


instance bound_persistent (k : OblId) (β : Fuel) : Persistent (bound (PROP := PROP) k β) := by
  unfold bound; infer_instance



instance assigned_fractional (k : OblId) : Fractional (assigned (PROP := PROP) k) where
  fractional p q := by
    unfold assigned
    exact (ghost_map_elem_fractional _ k false).fractional p q

instance assigned_asFractional (k : OblId) (q : Qp) {ioΦ ioq : InOut} :
    AsFractional (assigned (PROP := PROP) k q) ioΦ (assigned k) ioq q where
  as_fractional := .rfl
  as_fractional_fractional := assigned_fractional k

instance discharged_persistent (k : OblId) : Persistent (discharged (PROP := PROP) k) := by
  unfold discharged; infer_instance






/-! ### Names -/

theorem names_agree (k : OblId) (ns₁ ns₂ : OblNames) :
    names k ns₁ ∗ names k ns₂ ⊢@{PROP} ⌜ns₁ = ns₂⌝ :=
  ghost_map_elem_agree _ _ _ _ _ _

/-- The names of an obligation are in the authoritative map. -/
theorem names_lookup (Ns : OblMap OblNames) (k : OblId) (ns : OblNames) :
    namesAuth Ns ∗ names k ns ⊢@{PROP} ⌜get? Ns k = some ns⌝ := by
  unfold namesAuth names
  iintro ⟨Ha, Hn⟩
  iapply ghost_map_lookup $$ Ha Hn

theorem elem_lookup (Ns : OblMap OblNames) (k : OblId) :
    namesAuth Ns ∗ elem k ⊢@{PROP} ⌜(get? Ns k).isSome⌝ := by
  unfold elem
  iintro ⟨Ha, %ns, Hn⟩
  icases names_lookup Ns k ns $$ [$Ha $Hn] with %h
  ipureintro
  simp [h]

theorem names_insert {Ns : OblMap OblNames} {k : OblId} (hk : get? Ns k = none) (ns : OblNames) :
    namesAuth Ns ⊢@{PROP} |==> (namesAuth (insert Ns k ns) ∗ names k ns) := by
  unfold namesAuth names
  iintro Ha
  iapply ghost_map_insert_persist k ns hk $$ Ha

/-- Allocation of the ghost state of a new obligation `k`: fresh names for its bound `β` and its
bank, with the whole supply `a` and the cash `a`. -/
theorem names_alloc {Ns : OblMap OblNames} {k : OblId} (hk : get? Ns k = none) (β a : Fuel) :
    namesAuth Ns ⊢@{PROP} |==> ∃ ns, namesAuth (insert Ns k ns) ∗ bound k β ∗
      supply k a 1 ∗ fuel k a := by
  iintro Ha
  imod iOwn_alloc (A := Agree (DiscreteO Fuel)) (toAgree ⟨β⟩)
    Agree.toAgree_valid with ⟨%γb, #Hb⟩
  imod iOwn_alloc (A := Bank Fuel) (Bank.debtOf a 1 • Bank.cash a)
    (Bank.valid_debtOf_cash.mpr ⟨OCM.le_rfl, (Qp.le_iff).mpr (by simp)⟩) with ⟨%γf, Hf⟩
  imod names_insert hk ⟨γb, γf⟩ $$ Ha with ⟨Ha, #Hn⟩
  icases iOwn_op $$ Hf with ⟨Hs, Hc⟩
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
    bound k β₁ ∗ bound k β₂ ⊢@{PROP} ⌜β₁ = β₂⌝ := by
  unfold bound
  iintro ⟨⟨%ns₁, #Hn₁, H₁⟩, ⟨%ns₂, #Hn₂, H₂⟩⟩
  icases names_agree k ns₁ ns₂ $$ [$Hn₁ $Hn₂] with %h
  subst h
  iapply boundOwn_agree $$ [$H₁ $H₂]

theorem bound_elem (k : OblId) (β : Fuel) : bound k β ⊢@{PROP} elem k := by
  unfold bound elem
  iintro ⟨%ns, #Hn, -⟩
  iexists ns
  iexact Hn

/-! ### State -/

theorem assigned_frac_valid (k : OblId) (q : Qp) : assigned k q ⊢@{PROP} ⌜q ≤ 1⌝ := by
  unfold assigned
  iintro H
  icases ghost_map_elem_valid _ _ _ _ $$ H with %h
  ipureintro
  exact DFrac.valid_own.mp h

theorem assigned_agree (k : OblId) (q₁ q₂ : Qp) :
    assigned k q₁ ∗ assigned k q₂ ⊢@{PROP} ⌜q₁ + q₂ ≤ 1⌝ := by
  unfold assigned
  iintro ⟨H₁, H₂⟩
  icombine H₁ H₂ gives %⟨h, -⟩
  ipureintro
  exact DFrac.valid_own.mp h

theorem assigned_discharged_false (k : OblId) (q : Qp) :
    assigned k q ∗ discharged k ⊢@{PROP} False := by
  unfold assigned discharged
  iintro ⟨H₁, H₂⟩
  icases ghost_map_elem_agree _ _ _ _ _ _ $$ [$H₁ $H₂] with %h
  cases h

theorem state_lookup_assigned (S : OblMap Bool) (k : OblId) (q : Qp) :
    stateAuth S ∗ assigned k q ⊢@{PROP} ⌜get? S k = some false⌝ := by
  unfold stateAuth assigned
  iintro ⟨Ha, H⟩
  iapply ghost_map_lookup $$ Ha H

theorem state_lookup_discharged (S : OblMap Bool) (k : OblId) :
    stateAuth S ∗ discharged k ⊢@{PROP} ⌜get? S k = some true⌝ := by
  unfold stateAuth discharged
  iintro ⟨Ha, H⟩
  iapply ghost_map_lookup $$ Ha H

theorem state_insert_assigned {S : OblMap Bool} {k : OblId} (hk : get? S k = none) :
    stateAuth S ⊢@{PROP} |==> (stateAuth (insert S k false) ∗ assigned k 1) := by
  unfold stateAuth assigned
  iintro Ha
  iapply ghost_map_insert k false hk $$ Ha

theorem state_insert_discharged {S : OblMap Bool} {k : OblId} (hk : get? S k = none) :
    stateAuth S ⊢@{PROP} |==> (stateAuth (insert S k true) ∗ discharged k) := by
  unfold stateAuth discharged
  iintro Ha
  iapply ghost_map_insert_persist k true hk $$ Ha

/-- Discharge: the full assigned state becomes discharged, against the authoritative state
map. -/
theorem assigned_to_discharged (S : OblMap Bool) (k : OblId) :
    stateAuth S ∗ assigned k 1 ⊢@{PROP}
      |==> (stateAuth (insert S k true) ∗ discharged k) := by
  unfold stateAuth assigned discharged
  iintro ⟨Ha, H⟩
  imod ghost_map_update true $$ Ha H with ⟨Ha, H⟩
  imod ghost_map_elem_persist $$ H with H
  imodintro
  iframe

/-! ### Fuel (cash) -/

/-- Two pieces of the bank of `k` (fuel or supply) are under the same names. -/
private theorem bank_combine (k : OblId) (x y : Bank Fuel) :
    (∃ ns, names k ns ∗ bankOwn ns.bank x) ∗ (∃ ns, names k ns ∗ bankOwn ns.bank y) ⊢@{PROP}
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
    (∃ ns, names k ns ∗ bankOwn ns.bank (x • y)) ⊢@{PROP}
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
    (∃ ns, names k ns ∗ bankOwn ns.bank x) ⊢@{PROP}
      |==> ∃ ns, names k ns ∗ bankOwn ns.bank y := by
  iintro ⟨%ns, #Hn, H⟩
  imod bankOwn_update h $$ H with H
  imodintro
  iexists ns
  iframe Hn
  iexact H

theorem fuel_mono {k : OblId} {a₀ a₁ : Fuel} (h : a₀ ≤ a₁) :
    fuel k a₁ ⊢@{PROP} |==> fuel k a₀ :=
  bank_update (Bank.cash_update h)

theorem fuel_split (k : OblId) (a₀ a₁ : Fuel) :
    fuel k (a₀ +ₕ a₁) ⊣⊢@{PROP} fuel k a₀ ∗ fuel k a₁ :=
  ⟨bank_split k (Bank.cash a₀) (Bank.cash a₁), bank_combine k (Bank.cash a₀) (Bank.cash a₁)⟩

theorem fuel_mono_split {k : OblId} {a₀ a₁ a₂ : Fuel} (h : a₀ +ₕ a₁ ≤ a₂) :
    fuel k a₂ ⊢@{PROP} |==> (fuel k a₀ ∗ fuel k a₁) :=
  (fuel_mono h).trans (BIUpdate.mono (fuel_split k a₀ a₁).mp)

/-- Split off a positive unit of fuel. -/
theorem fuel_lt {k : OblId} {a₀ a₁ : Fuel} (h : a₀ < a₁) :
    fuel k a₁ ⊢@{PROP} |==> (fuel k a₀ ∗ ∃ c, ⌜0 < c⌝ ∗ fuel k c) := by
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
    IntoSep (fuel (PROP := PROP) k (a₀ +ₕ a₁)) (fuel k a₀) (fuel k a₁) where
  into_sep := (fuel_split k a₀ a₁).mp

instance fuel_fromSep (k : OblId) (a₀ a₁ : Fuel) :
    FromSep (fuel (PROP := PROP) k (a₀ +ₕ a₁)) (fuel k a₀) (fuel k a₁) where
  from_sep := (fuel_split k a₀ a₁).mpr

instance fuel_combineSepAs (k : OblId) (a₀ a₁ : Fuel) :
    CombineSepAs (fuel (PROP := PROP) k a₀) (fuel k a₁) (fuel k (a₀ +ₕ a₁)) where
  combine_sep_as := (fuel_split k a₀ a₁).mpr

/-! Big-operator versions, over lists and sets of obligations. -/

theorem fuel_mono_list {L : List OblId} {a₀ a₁ : Fuel} (h : a₀ ≤ a₁) :
    ([∗list] k ∈ L, fuel k a₁) ⊢@{PROP} |==> [∗list] k ∈ L, fuel k a₀ :=
  (BigSepL.bigSepL_mono_of_forall (fuel_mono h)).trans (BigSepL.bigSepL_bupd _ L)

theorem fuel_split_list (L : List OblId) (a₀ a₁ : Fuel) :
    ([∗list] k ∈ L, fuel k (a₀ +ₕ a₁)) ⊣⊢@{PROP}
      ([∗list] k ∈ L, fuel k a₀) ∗ [∗list] k ∈ L, fuel k a₁ :=
  ⟨(BigSepL.bigSepL_mono_of_forall (fuel_split _ a₀ a₁).mp).trans BigSepL.bigSepL_sep_eqv.mp,
    BigSepL.bigSepL_sep_eqv.mpr.trans (BigSepL.bigSepL_mono_of_forall (fuel_split _ a₀ a₁).mpr)⟩

theorem fuel_mono_split_list {L : List OblId} {a₀ a₁ a₂ : Fuel} (h : a₀ +ₕ a₁ ≤ a₂) :
    ([∗list] k ∈ L, fuel k a₂) ⊢@{PROP}
      |==> (([∗list] k ∈ L, fuel k a₀) ∗ [∗list] k ∈ L, fuel k a₁) :=
  (fuel_mono_list h).trans (BIUpdate.mono (fuel_split_list L a₀ a₁).mp)

theorem fuel_lt_list {L : List OblId} {a₀ a₁ : Fuel} (h : a₀ < a₁) :
    ([∗list] k ∈ L, fuel k a₁) ⊢@{PROP}
      |==> (([∗list] k ∈ L, fuel k a₀) ∗ [∗list] k ∈ L, ∃ c, ⌜0 < c⌝ ∗ fuel k c) :=
  (BigSepL.bigSepL_mono_of_forall (fuel_lt h)).trans <|
    (BigSepL.bigSepL_bupd _ L).trans (BIUpdate.mono BigSepL.bigSepL_sep_eqv.mp)

theorem fuel_mono_set {K : OblIds} {a₀ a₁ : Fuel} (h : a₀ ≤ a₁) :
    ([∗set] k ∈ K, fuel k a₁) ⊢@{PROP} |==> [∗set] k ∈ K, fuel k a₀ :=
  (BigSepS.bigSepS_mono_of_forall fun _ => fuel_mono h).trans (BigSepS.bigSepS_bupd _ K)

theorem fuel_split_set (K : OblIds) (a₀ a₁ : Fuel) :
    ([∗set] k ∈ K, fuel k (a₀ +ₕ a₁)) ⊣⊢@{PROP}
      ([∗set] k ∈ K, fuel k a₀) ∗ [∗set] k ∈ K, fuel k a₁ :=
  ⟨(BigSepS.bigSepS_mono_of_forall fun _ => (fuel_split _ a₀ a₁).mp).trans BigSepS.bigSepS_sep.mp,
    BigSepS.bigSepS_sep.mpr.trans
      (BigSepS.bigSepS_mono_of_forall fun _ => (fuel_split _ a₀ a₁).mpr)⟩

theorem fuel_mono_split_set {K : OblIds} {a₀ a₁ a₂ : Fuel} (h : a₀ +ₕ a₁ ≤ a₂) :
    ([∗set] k ∈ K, fuel k a₂) ⊢@{PROP}
      |==> (([∗set] k ∈ K, fuel k a₀) ∗ [∗set] k ∈ K, fuel k a₁) :=
  (fuel_mono_set h).trans (BIUpdate.mono (fuel_split_set K a₀ a₁).mp)

theorem fuel_lt_set {K : OblIds} {a₀ a₁ : Fuel} (h : a₀ < a₁) :
    ([∗set] k ∈ K, fuel k a₁) ⊢@{PROP}
      |==> (([∗set] k ∈ K, fuel k a₀) ∗ [∗set] k ∈ K, ∃ c, ⌜0 < c⌝ ∗ fuel k c) :=
  (BigSepS.bigSepS_mono_of_forall fun _ => fuel_lt h).trans <|
    (BigSepS.bigSepS_bupd _ K).trans (BIUpdate.mono BigSepS.bigSepS_sep.mp)

/-! ### Fuel (supply) -/

instance supply_fractional (k : OblId) (a : Fuel) : Fractional (supply (PROP := PROP) k a) where
  fractional p q := by
    unfold supply
    rw [Bank.debt_split (add := nadd) a p q]
    exact ⟨bank_split k _ _, bank_combine k _ _⟩

instance supply_asFractional (k : OblId) (a : Fuel) (q : Qp) {ioΦ ioq : InOut} :
    AsFractional (supply (PROP := PROP) k a q) ioΦ (supply k a) ioq q where
  as_fractional := .rfl
  as_fractional_fractional := supply_fractional k a

theorem supply_mono {k : OblId} {a₀ a₁ : Fuel} (q : Qp) (h : a₀ ≤ a₁) :
    supply k a₀ q ⊢@{PROP} |==> supply k a₁ q :=
  bank_update (Bank.debtOf_update h)

theorem supply_add (k : OblId) (a₀ a₁ : Fuel) (q₀ q₁ : Qp) :
    supply k a₀ q₀ ∗ supply k a₁ q₁ ⊢@{PROP}
      ∃ b, supply k b (q₀ + q₁) ∗ ⌜b ≤ a₀ ∧ b ≤ a₁⌝ := by
  refine (bank_combine k _ _).trans ?_
  rw [Bank.debtOf_op (add := nadd)]
  unfold supply
  iintro H
  iexists min a₀ a₁
  iframe H
  ipureintro
  exact ⟨OCM.min_le_left a₀ a₁, OCM.min_le_right a₀ a₁⟩

theorem supply_frac_valid (k : OblId) (a : Fuel) (q : Qp) :
    supply k a q ⊢@{PROP} ⌜q ≤ 1⌝ := by
  unfold supply
  iintro ⟨%ns, -, H⟩
  icases bankOwn_valid _ _ $$ H with %h
  ipureintro
  exact (Bank.valid_debt.mp h).2

/-- The cash of an obligation is at most its supply. -/
theorem supply_fuel_le (k : OblId) (a c : Fuel) (q : Qp) :
    supply k a q ∗ fuel k c ⊢@{PROP} ⌜c ≤ a⌝ := by
  refine (bank_combine k _ _).trans ?_
  iintro ⟨%ns, -, H⟩
  icases bankOwn_valid _ _ $$ H with %hv
  ipureintro
  exact (Bank.valid_debtOf_cash.mp hv).1

/-- Issue cash `a₁`, raising the supply (the full fraction is needed). -/
theorem supply_issue (k : OblId) (a₀ a₁ : Fuel) :
    supply k a₀ 1 ⊢@{PROP} |==> (supply k (a₀ +ₕ a₁) 1 ∗ fuel k a₁) :=
  (bank_update (Bank.debtOf_owe a₀ a₁)).trans (BIUpdate.mono (bank_split k _ _))

/-- Spend cash `a₁`, lowering the supply (any fraction). -/
theorem supply_spend (k : OblId) (a₀ a₁ : Fuel) (q : Qp) :
    supply k a₀ q ∗ fuel k a₁ ⊢@{PROP} |==> ∃ a₂, ⌜a₁ +ₕ a₂ ≤ a₀⌝ ∗ supply k a₂ q := by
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
    supply k a₀ q₀ ∗ supply k a₁ q₁ ⊢@{PROP}
      |==> (supply k (a₀ +ₕ b) q₀ ∗ supply k (a₀ +ₕ b) q₁ ∗ fuel k b) := by
  have e₁ : supply k a₀ (q₀ + q₁) ⊢@{PROP} supply k a₀ 1 := by
    rw [hq]
  have e₂ : supply k (a₀ +ₕ b) 1 ⊢@{PROP} supply k (a₀ +ₕ b) q₀ ∗ supply k (a₀ +ₕ b) q₁ := by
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
    supply k a₀ q₀ ∗ supply k a₁ q₁ ∗ fuel k c ⊢@{PROP}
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
@[reducible] def oblInv (k : OblId) : Obligation → PROP
  | .assigned a _ => iprop(∃ β, bound k β ∗ ∃ α, supply k α 1 ∗ ⌜α ≤ β ∧ α ≤ a⌝)
  | .discharged => iprop(∃ β, bound k β ∗ ∃ α, supply k α 1 ∗ ⌜α ≤ β⌝ ∗ discharged k)


end OSat

end Lantana.Model

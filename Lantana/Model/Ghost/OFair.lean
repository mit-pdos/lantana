/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.Model.Obligations.FairWitness
public import Lantana.Model.Ghost.OWit
public import Lantana.Prelude.FunMap

/-! # The ghost state of fairness witnesses

The grants of every assumption are counted in the cell `ModelIn.counts` of the model
(`Lantana/Model/Ghost/Cells.lean`), one monotone number per assumption: the user holds half of the
exact counts (`OFair.counts`, `OFair.count`), and a lower bound of a count is persistent
(`OFair.granted`). A witness records the count at its allocation in the map `ModelIn.record`, and
its bound; its credits are those of `OWit` at the second copy of the cells of the witnesses,
`ModelIn.fairWit`. The invariant `ofair FW` keeps the model's half of the counts: a user round adds
witnesses, and a step counts its grants and gives every witness its outcome. The initial authority
of the cells gives `ofair ∅` and the user's half of the counts at zero (`ofair_init`). They have
the rank zero. See `docs/fairness.md`, §3.

## Main statements
`OFair.counts_granted_le`, `OFair.wit_agree`, `ofair_extends`, `ofair_move`, `ofair_init` -/

@[expose] public noncomputable section

namespace Lantana.Model

open Iris Iris.BI Iris.ProofMode Iris.Std LawfulPartialMap NoStepIndex
open Ordinals Ordinal
open Fairness.FairnessAssumption (CounterMove GrantsOnly)

namespace OFair

variable {B : Type 2} [UCMRA B] {GF : Type 3 → Type 3} [∀ X, UCMRA (GF X)] {Idx : Type}
  [ModelIn Idx B]

-- The entry of an assumption in the counts needs equality of assumptions to be decidable; the
-- definitions take it classically, so that their users ask nothing of `Idx`.
open Classical in
/-- The assumption `f` has been granted at least `e` times (persistent). -/
def granted (f : Idx) (e : Nat) : iProp B GF :=
  monoNatLbAt (ModelIn.counts.comp (entryComponent f)) e

instance granted_hasRank (f : Idx) (e : Nat) :
    HasRank (granted f e : iProp B GF) Rank.zero := by
  unfold granted; infer_instance

/-- The user's half of the counts of the family `c`: every `f` with `c f = some e` has been
granted exactly `e` times. -/
def counts (c : FunMap Idx Nat) : iProp B GF :=
  ownOf (Component.base.comp ModelIn.counts)
    fun f => (c f).elim UORA.unit fun e => MonoNat.auth (.own (Qp.half 1)) (MaxNat.ofNat e)

instance counts_hasRank (c : FunMap Idx Nat) : HasRank (counts c : iProp B GF) Rank.zero :=
  HasRank.ownM_base _

open Classical in
/-- The user's half of the count of `f` alone: `f` has been granted exactly `e` times. -/
def count (f : Idx) (e : Nat) : iProp B GF :=
  monoNatAuthAt (ModelIn.counts.comp (entryComponent f)) (.own (Qp.half 1)) e

instance count_hasRank (f : Idx) (e : Nat) : HasRank (count f e : iProp B GF) Rank.zero := by
  unfold count; infer_instance

/-- The credits of the fairness witness `k` are below `a` (persistent). -/
def bound (k : FairWitId) (a : Fuel) : iProp B GF :=
  OWit.bound ModelIn.fairWit k a

instance bound_hasRank (k : FairWitId) (a : Fuel) :
    HasRank (bound k a : iProp B GF) Rank.zero := by
  unfold bound; infer_instance

/-- `k` is a fairness witness of the assumption `f`, allocated after `e` grants, with a natural
bound (persistent). -/
def wit (k : FairWitId) (f : Idx) (e : Nat) : iProp B GF :=
  iprop(ghostMapElemAt ModelIn.record .discard k (f, e) ∗ granted f e ∗ ∃ b : Nat, bound k b)

instance wit_hasRank (k : FairWitId) (f : Idx) (e : Nat) :
    HasRank (wit k f e : iProp B GF) Rank.zero := by
  unfold wit; infer_instance

/-- `a` credits of the fairness witness `k`. -/
def cred (k : FairWitId) (a : Fuel) : iProp B GF :=
  OWit.cred ModelIn.fairWit k a

instance cred_hasRank (k : FairWitId) (a : Fuel) : HasRank (cred k a : iProp B GF) Rank.zero := by
  unfold cred; infer_instance

/-- The model's half of the counts: every `f` has been granted exactly `E f` times. -/
def countsAuth (E : Idx → Nat) : iProp B GF :=
  ownOf (Component.base.comp ModelIn.counts)
    fun f => MonoNat.auth (.own (Qp.half 1)) (MaxNat.ofNat (E f))

instance countsAuth_hasRank (E : Idx → Nat) : HasRank (countsAuth E : iProp B GF) Rank.zero :=
  HasRank.ownM_base _

/-- The authoritative map of records. -/
def recordAuth (Rs : FairWitMap (Idx × Nat)) : iProp B GF :=
  ghostMapAuthAt ModelIn.record (.own 1) Rs

instance recordAuth_hasRank (Rs : FairWitMap (Idx × Nat)) :
    HasRank (recordAuth Rs : iProp B GF) Rank.zero := by
  unfold recordAuth; infer_instance

/-- The content of the invariant for one witness of `f`, at the counts `E`. -/
@[reducible] def witInv (E : Idx → Nat) (k : FairWitId) (f : Idx) : FairWitness → iProp B GF
  | .waiting b => iprop(wit k f (E f) ∗ ∃ α, ⌜(b : Fuel) ≤ α⌝ ∗ cred k α)
  | .granted => iprop(∃ e, ⌜e < E f⌝ ∗ wit k f e)

instance witInv_hasRank (E : Idx → Nat) (k : FairWitId) (f : Idx) (w : FairWitness) :
    HasRank (witInv E k f w : iProp B GF) Rank.zero := by
  cases w <;> infer_instance

/-- What a move gives to the witness `k` of `f`, allocated after `e` grants. -/
@[reducible] def outcome (k : FairWitId) (f : Idx) (e : Nat) : CounterMove → iProp B GF
  | .drop => iprop(cred k 1 ∨ granted f (e + 1))
  | .reset => granted f (e + 1)
  | .stay => iprop(emp)

instance outcome_hasRank (k : FairWitId) (f : Idx) (e : Nat) (m : CounterMove) :
    HasRank (outcome k f e m : iProp B GF) Rank.zero := by
  cases m <;> infer_instance

instance granted_persistent (f : Idx) (e : Nat) : Persistent (granted f e : iProp B GF) := by
  unfold granted; infer_instance

instance bound_persistent (k : FairWitId) (a : Fuel) : Persistent (bound k a : iProp B GF) := by
  unfold bound; infer_instance

instance wit_persistent (k : FairWitId) (f : Idx) (e : Nat) :
    Persistent (wit k f e : iProp B GF) := by
  unfold wit; infer_instance

/-! ## The ghost state -/

/-! ### The counts -/

open Classical in
/-- A lower bound of one count is a family of the counts: the lower bound at `f`, the unit
elsewhere. -/
private theorem granted_eq (f : Idx) (e : Nat) :
    (granted f e : iProp B GF) = ownOf (Component.base.comp ModelIn.counts)
      (discreteFunSingleton f (MonoNat.lb (MaxNat.ofNat e)) : Idx → MonoNat) :=
  rfl

open Classical in
/-- The user's half of one count is a family of the counts: the half at `f`, the unit
elsewhere. -/
private theorem count_eq (f : Idx) (e : Nat) :
    (count f e : iProp B GF) = ownOf (Component.base.comp ModelIn.counts)
      (discreteFunSingleton f (MonoNat.auth (.own (Qp.half 1)) (MaxNat.ofNat e)) :
        Idx → MonoNat) :=
  rfl

private theorem singleton_inc [DecidableEq Idx] {f : Idx} {x : MonoNat} {g : Idx → MonoNat}
    (h : x ≼ g f) : discreteFunSingleton f x ≼ g := by
  refine DiscreteFun.inc_iff.mpr fun f' => ?_
  by_cases hf : f = f'
  · subst hf
    rw [discreteFunSingleton_self]
    exact h
  · rw [discreteFunSingleton_of_ne _ hf]
    exact ORA.inc_unit

private theorem half_op (n : Nat) :
    (MonoNat.auth (.own (Qp.half 1)) (MaxNat.ofNat n) : MonoNat) •
        MonoNat.auth (.own (Qp.half 1)) (MaxNat.ofNat n) =
      MonoNat.auth (.own 1) (MaxNat.ofNat n) := by
  rw [← MonoNat.auth_dfrac_op, DFrac.op_own, Qp.half_add_half]

private instance lb_coreId (E : Idx → Nat) :
    ORA.CoreId (fun f => MonoNat.lb (MaxNat.ofNat (E f)) : Idx → MonoNat) :=
  ORA.coreId_iff_core_eqv_self.mpr (funext fun f =>
    (DiscreteFun.core_apply _ f).trans (ORA.coreId_iff_core_eqv_self.mp inferInstance))

theorem granted_mono {f : Idx} {e e' : Nat} (h : e' ≤ e) :
    granted f e ⊢@{iProp B GF} granted f e' := by
  unfold granted
  exact monoNatAt_lb_le h

/-- No assumption has been granted fewer than zero times: the lower bound zero is the unit. -/
theorem granted_zero (f : Idx) : ⊢@{iProp B GF} granted f 0 := by
  unfold granted
  exact monoNatAt_lb_zero

theorem counts_granted {c : FunMap Idx Nat} {f : Idx} {e : Nat} (h : c f = some e) :
    counts c ⊢@{iProp B GF} granted f e := by
  classical
  rw [granted_eq]
  unfold counts
  refine ownOf_mono (IncOrd.inc_ord (singleton_inc ?_))
  simp only [h, Option.elim]
  exact MonoNat.included _ _

theorem counts_granted_le {c : FunMap Idx Nat} {f : Idx} {e e' : Nat} (h : c f = some e) :
    counts c ∗ granted f e' ⊢@{iProp B GF} ⌜e' ≤ e⌝ := by
  classical
  rw [granted_eq]
  unfold counts
  refine ownOf_op.2.trans (ownOf_valid.trans (pure_mono fun hv => ?_))
  have hf := hv f
  simp only [DiscreteFun.op_apply, h, Option.elim, discreteFunSingleton_self] at hf
  exact ((MonoNat.both_dfrac_valid _ _ _).mp hf).2

theorem counts_union {c₁ c₂ : FunMap Idx Nat} (h : ∀ f, c₁ f = none ∨ c₂ f = none) :
    counts (fun f => (c₁ f).or (c₂ f)) ⊣⊢@{iProp B GF} counts c₁ ∗ counts c₂ := by
  unfold counts
  refine (BiEntails.of_eq (congrArg (ownOf _) (funext fun f => ?_))).trans ownOf_op
  rw [DiscreteFun.op_apply]
  rcases h f with h₁ | h₂
  · simp only [h₁, Option.none_or, Option.elim]
    exact UORA.unit_left_id.symm
  · simp only [h₂, Option.or_none, Option.elim]
    exact ORA.unit_right_id.symm

/-- The user's half of the counts of no assumption is the unit. -/
theorem counts_none : ⊢@{iProp B GF} counts fun (_ : Idx) => none := by
  unfold counts
  exact (ownOf_unit (A := Idx → MonoNat)).2

theorem counts_congr {c c' : FunMap Idx Nat} (h : ∀ f, c f = c' f) :
    counts c ⊢@{iProp B GF} counts c' := by
  rw [funext h]

theorem counts_singleton [DecidableEq Idx] (f : Idx) (e : Nat) :
    counts (insert ∅ f e) ⊣⊢@{iProp B GF} count f e := by
  rw [count_eq]
  unfold counts
  refine BiEntails.of_eq (congrArg (ownOf _) (funext fun g => ?_))
  by_cases hg : f = g
  · subst hg
    simp [FunMap.insert_apply, discreteFunSingleton, discreteFunInsert]
  · simp [FunMap.insert_apply, discreteFunSingleton, discreteFunInsert, hg, FunMap.empty_apply]

theorem counts_delete [DecidableEq Idx] {c : FunMap Idx Nat} {f : Idx} {e : Nat}
    (h : c f = some e) : counts c ⊣⊢@{iProp B GF} count f e ∗ counts (delete c f) := by
  refine (BiEntails.of_eq (congrArg counts (funext fun g => ?_))).trans
    ((counts_union (c₁ := insert ∅ f e) (c₂ := delete c f) fun g => ?_).trans
      (sep_congr_left (counts_singleton f e)))
  · by_cases hg : f = g
    · subst hg
      simp [FunMap.insert_apply, FunMap.delete_apply, h]
    · simp [FunMap.insert_apply, FunMap.delete_apply, hg, FunMap.empty_apply]
  · by_cases hg : f = g
    · exact .inr (by simp [FunMap.delete_apply, hg])
    · exact .inl (by simp [FunMap.insert_apply, hg, FunMap.empty_apply])

theorem counts_insert [DecidableEq Idx] {c : FunMap Idx Nat} {f : Idx} {e : Nat}
    (h : c f = none) : counts (insert c f e) ⊣⊢@{iProp B GF} count f e ∗ counts c := by
  refine (counts_delete (by simp [FunMap.insert_apply])).trans (sep_congr_right ?_)
  refine BiEntails.of_eq (congrArg counts (funext fun g => ?_))
  by_cases hg : f = g
  · subst hg
    simp [FunMap.delete_apply, h]
  · simp [FunMap.delete_apply, FunMap.insert_apply, hg]

theorem count_granted (f : Idx) (e : Nat) : count f e ⊢@{iProp B GF} granted f e := by
  unfold count granted
  exact monoNatAt_lb_get

theorem count_granted_le (f : Idx) (e e' : Nat) :
    count f e ∗ granted f e' ⊢@{iProp B GF} ⌜e' ≤ e⌝ := by
  unfold count granted
  exact monoNatAt_auth_lb_valid.trans (pure_mono And.right)

theorem cred_mono {k : FairWitId} {a₀ a₁ : Fuel} (h : a₀ ≤ a₁) :
    cred k a₁ ⊢@{iProp B GF} |==> cred k a₀ :=
  OWit.cred_mono h

theorem cred_split (k : FairWitId) (a₀ a₁ : Fuel) :
    cred k (a₀ +ₕ a₁) ⊣⊢@{iProp B GF} cred k a₀ ∗ cred k a₁ :=
  OWit.cred_split k a₀ a₁

theorem cred_spend_of_pos {k : FairWitId} {a₀ a₁ : Fuel} (h : 0 < a₁) :
    bound k a₀ ∗ cred k a₁ ⊢@{iProp B GF} |==> ∃ a₂, ⌜a₂ < a₀⌝ ∗ bound k a₂ :=
  OWit.cred_spend_of_pos h

theorem wit_granted (k : FairWitId) (f : Idx) (e : Nat) :
    wit k f e ⊢@{iProp B GF} granted f e := by
  unfold wit
  iintro ⟨-, #Hg, -⟩
  iexact Hg

theorem wit_agree (k : FairWitId) (f f' : Idx) (e e' : Nat) :
    wit k f e ⊢@{iProp B GF} wit k f' e' -∗ ⌜f = f' ∧ e = e'⌝ := by
  unfold wit
  iintro ⟨H, -⟩ ⟨H', -⟩
  icases ghostMapElemAt_agree $$ [$H $H'] with %h
  ipureintro
  exact Prod.mk.inj h

theorem wit_count_le (k : FairWitId) (f : Idx) (e e' : Nat) :
    wit k f e ∗ count f e' ⊢@{iProp B GF} ⌜e ≤ e'⌝ := by
  iintro ⟨Hw, Hc⟩
  icases wit_granted k f e $$ Hw with Hg
  iapply count_granted_le f e' e
  iframe

theorem wit_counts_le {c : FunMap Idx Nat} {k : FairWitId} {f : Idx} {e e' : Nat}
    (h : c f = some e') : wit k f e ∗ counts c ⊢@{iProp B GF} ⌜e ≤ e'⌝ := by
  iintro ⟨Hw, Hc⟩
  icases wit_granted k f e $$ Hw with Hg
  iapply counts_granted_le h
  iframe

private theorem granted_outcome (k : FairWitId) (f : Idx) (e : Nat) (m : CounterMove) :
    granted f (e + 1) ⊢@{iProp B GF} outcome k f e m := by
  cases m
  · exact .rfl
  · iintro #H
    iright
    iexact H
  · iintro -
    iempintro

/-! ### The model's half -/

private theorem countsAuth_granted_le (E : Idx → Nat) (f : Idx) (e : Nat) :
    countsAuth E ∗ granted f e ⊢@{iProp B GF} ⌜e ≤ E f⌝ := by
  classical
  rw [granted_eq]
  unfold countsAuth
  refine ownOf_op.2.trans (ownOf_valid.trans (pure_mono fun hv => ?_))
  have hf := hv f
  simp only [DiscreteFun.op_apply, discreteFunSingleton_self] at hf
  exact ((MonoNat.both_dfrac_valid _ _ _).mp hf).2

private theorem countsAuth_granted (E : Idx → Nat) :
    countsAuth E ⊢@{iProp B GF} countsAuth E ∗ □ ∀ f, granted f (E f) := by
  classical
  refine persistent_entails_left ?_
  unfold countsAuth
  refine (ownOf_mono (b := fun f => MonoNat.lb (MaxNat.ofNat (E f)))
    (IncOrd.inc_ord (DiscreteFun.inc_iff.mpr fun _ => MonoNat.included _ _))).trans ?_
  iintro #H
  imodintro
  iintro %f
  rw [granted_eq]
  iapply ownOf_mono (IncOrd.inc_ord (singleton_inc (ORA.inc_refl _))) $$ H

private theorem countsAuth_counts_agree (E : Idx → Nat) (c : FunMap Idx Nat) :
    countsAuth E ∗ counts c ⊢@{iProp B GF} ⌜∀ f e, c f = some e → E f = e⌝ := by
  unfold countsAuth counts
  refine ownOf_op.2.trans (ownOf_valid.trans (pure_mono fun hv f e h => ?_))
  have hf := hv f
  simp only [DiscreteFun.op_apply, h, Option.elim] at hf
  exact congrArg MaxNat.toNat ((MonoNat.auth_dfrac_op_valid _ _ _ _).mp hf).2

private theorem countsAuth_counts_update (mv : Idx → CounterMove) (E E' : Idx → Nat)
    (hE : ∀ f, E' f = E f + (mv f).grants) (c : FunMap Idx Nat)
    (hc : GrantsOnly (fun f => (c f).isSome) mv) :
    countsAuth E ∗ counts c ⊢@{iProp B GF}
      |==> (countsAuth E' ∗ counts (fun f => (c f).map (· + (mv f).grants))) := by
  iintro ⟨Ha, Hc⟩
  icases countsAuth_counts_agree E c $$ [$Ha $Hc] with %hag
  have hupd : ((fun f => MonoNat.auth (.own (Qp.half 1)) (MaxNat.ofNat (E f)) :
        Idx → MonoNat) •
        fun f => (c f).elim UORA.unit fun e => MonoNat.auth (.own (Qp.half 1)) (MaxNat.ofNat e)) ~~>
      ((fun f => MonoNat.auth (.own (Qp.half 1)) (MaxNat.ofNat (E' f)) : Idx → MonoNat) •
        fun f => ((c f).map (· + (mv f).grants)).elim UORA.unit
          fun e => MonoNat.auth (.own (Qp.half 1)) (MaxNat.ofNat e)) := by
    refine discreteFun_update fun f => ?_
    rw [DiscreteFun.op_apply, DiscreteFun.op_apply, hE f]
    by_cases hm : mv f = .reset
    · obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp (hc f hm)
      simp only [hm, he, hag f e he, CounterMove.grants_reset, Option.elim, Option.map]
      rw [half_op, half_op]
      exact MonoNat.update _ (Nat.le_succ e)
    · simp only [CounterMove.grants_of_ne_reset hm, Nat.add_zero]
      cases c f
      · exact Update.id
      · exact Update.id
  unfold countsAuth counts
  icases ownOf_op.mpr $$ [$Ha $Hc] with H
  imod ownOf_update hupd $$ H with H
  icases ownOf_op.mp $$ H with ⟨Ha, Hc⟩
  imodintro
  isplitl [Ha]
  · iexact Ha
  · iexact Hc

end OFair

/-! ## The invariant `ofair` -/

section Ofair

variable {B : Type 2} [UCMRA B] {GF : Type 3 → Type 3} [∀ X, UCMRA (GF X)] {Idx : Type}
  [ModelIn Idx B]

/-- The invariant of the ghost state of fairness witnesses: the credit names and the records are
those of witnesses of `FW`, and the model's half of the counts `E` is related to every witness
of `FW` by `OFair.witInv`. -/
def ofair (FW : FairWitMap (Idx × FairWitness)) : iProp B GF :=
  iprop(∃ (Ns : FairWitMap GName) (Rs : FairWitMap (Idx × Nat)) (E : Idx → Nat),
    ⌜(∀ k, (get? Ns k).isSome → (get? FW k).isSome) ∧
      ∀ k f e, get? Rs k = some (f, e) → ∃ w, get? FW k = some (f, w)⌝ ∗
    OWit.namesAuth ModelIn.fairWit Ns ∗ OFair.recordAuth Rs ∗ OFair.countsAuth E ∗
    [∗map] k ↦ fw ∈ FW, OFair.witInv E k fw.1 fw.2)

instance ofair_hasRank (FW : FairWitMap (Idx × FairWitness)) :
    HasRank (ofair FW : iProp B GF) Rank.zero := by
  unfold ofair; infer_instance

theorem ofair_lookup_wit (FW : FairWitMap (Idx × FairWitness)) (k : FairWitId) (f : Idx)
    (e : Nat) :
    ofair FW ∗ OFair.wit k f e ⊢@{iProp B GF} ofair FW ∗ ⌜∃ w, get? FW k = some (f, w)⌝ := by
  unfold ofair OFair.recordAuth OFair.wit
  iintro ⟨⟨%Ns, %Rs, %E, %hwf, HN, HR, HE, HM⟩, #Hw, -⟩
  icases ghostMapAt_lookup $$ [$HR $Hw] with %hk
  isplitl
  · iexists Ns, Rs, E
    iframe HN HR HE HM
    ipureintro
    exact hwf
  · ipureintro
    exact hwf.2 k f e hk

theorem ofair_lookup_witnesses (FW : FairWitMap (Idx × FairWitness)) (R : FairWitIds) :
    ofair FW ∗ ([∗set] k ∈ R, ∃ f e, OFair.wit k f e) ⊢@{iProp B GF}
      ⌜∀ k, k ∈ R → (get? FW k).isSome⌝ := by
  refine (BI.forall_intro fun k => ?_).trans BI.pure_forall.2
  by_cases hk : k ∈ R
  · refine (?_ : _ ⊢ ⌜(get? FW k).isSome⌝).trans (BI.pure_mono fun h _ => h)
    iintro ⟨H, HR⟩
    icases BigSepS.bigSepS_elem_of_acc hk $$ HR with ⟨⟨%f, %e, Hw⟩, -⟩
    icases ofair_lookup_wit FW k f e $$ [$H $Hw] with ⟨-, %⟨w, hw⟩⟩
    ipureintro
    simp [hw]
  · exact BI.pure_intro fun h => (hk h).elim

private theorem ofair_insert {FW : FairWitMap (Idx × FairWitness)} {k : FairWitId}
    (hk : get? FW k = none) (f : Idx) (e₀ b : Nat) :
    ofair FW ∗ OFair.granted f e₀ ⊢@{iProp B GF}
      |==> (ofair (insert FW k (f, .waiting b)) ∗ ∃ e, ⌜e₀ ≤ e⌝ ∗ OFair.wit k f e) := by
  unfold ofair
  iintro ⟨⟨%Ns, %Rs, %E, %⟨hN, hR⟩, HN, HR, HE, HM⟩, #Hg⟩
  have hNs : get? Ns k = none := by
    cases e : get? Ns k with
    | none => rfl
    | some _ => simpa [hk] using hN k (by simp [e])
  have hRs : get? Rs k = none := by
    cases e : get? Rs k with
    | none => rfl
    | some fe => obtain ⟨_, hw⟩ := hR k fe.1 fe.2 e; simp [hk] at hw
  icases OFair.countsAuth_granted_le E f e₀ $$ [$HE $Hg] with %hle
  icases OFair.countsAuth_granted E $$ HE with ⟨HE, #HG⟩
  imod OWit.names_alloc hNs (b : Fuel) $$ HN with ⟨%γ, HN, #Hb, Hc⟩
  unfold OFair.recordAuth
  imod ghostMapAt_insert_persist k (f, E f) hRs $$ HR with ⟨HR, #Hw⟩
  ihave #Hwit : OFair.wit k f (E f) $$ [Hw HG]
  · unfold OFair.wit OFair.bound
    iframe Hw
    isplitl
    · iapply HG
    · iexists b
      iexact Hb
  imodintro
  isplitl
  · iexists insert Ns k γ, insert Rs k (f, E f), E
    iframe HN HR HE
    isplitr
    · ipureintro
      refine ⟨fun k' hk' => ?_, fun k' f' e' hk' => ?_⟩
      · by_cases hkk : k = k'
        · subst hkk; simp [get?_insert_eq rfl]
        · rw [get?_insert_ne hkk] at hk' ⊢; exact hN k' hk'
      · by_cases hkk : k = k'
        · subst hkk; rw [get?_insert_eq rfl] at hk' ⊢; cases hk'; exact ⟨_, rfl⟩
        · rw [get?_insert_ne hkk] at hk' ⊢; exact hR k' f' e' hk'
    · iapply (BigSepM.bigSepM_insert hk).mpr
      iframe HM
      isplitr [Hc]
      · iexact Hwit
      · iexists (b : Fuel)
        isplitr
        · ipureintro
          exact Ordinal.le_rfl
        · unfold OFair.cred
          iexact Hc
  · iexists E f
    iframe Hwit
    ipureintro
    exact hle

/-- A user round adds the witnesses of `new`, with their assumptions and counts above the lower
bounds `lb`. -/
theorem ofair_extends {new : FairWitMap Idx} {FW₁ FW₂ : FairWitMap (Idx × FairWitness)}
    (h : FairWitnesses.Extends new FW₁ FW₂) (lb : FairWitId → Nat) :
    ofair FW₁ ⊢@{iProp B GF} ([∗map] k ↦ f ∈ new, OFair.granted f (lb k)) ==∗ ofair FW₂ ∗
      [∗map] k ↦ f ∈ new, ∃ e, ⌜lb k ≤ e⌝ ∗ OFair.wit k f e := by
  induction new using LawfulFiniteMap.induction_on generalizing FW₂ with
  | hemp =>
    rw [FairWitnesses.extends_empty_iff.mp h]
    iintro H -
    imodintro
    iframe H
    iapply BigSepM.bigSepM_empty.mpr
    iempintro
  | hins k f new hk ih =>
    obtain ⟨-, b, hFW₂⟩ := h.2 k f (get?_insert_eq rfl)
    rw [← insert_delete_cancel hFW₂]
    iintro H HG
    icases (BigSepM.bigSepM_insert hk).1 $$ HG with ⟨#Hg, HG⟩
    imod ih (FairWitnesses.Extends.delete hk h) $$ H HG with ⟨H, HB⟩
    imod ofair_insert (get?_delete_eq rfl) f (lb k) b $$ [$H $Hg] with ⟨H, %e, %he, #Hw⟩
    imodintro
    iframe H
    iapply (BigSepM.bigSepM_insert hk).mpr
    iframe HB
    iexists e
    iframe Hw
    ipureintro
    exact he

/-- A step moves every witness by the move of its assumption, counts the grants, and gives
every witness its outcome. -/
theorem ofair_move {mv : Idx → CounterMove} {FW₁ FW₂ : FairWitMap (Idx × FairWitness)}
    (h : FairWitnesses.Move mv FW₁ FW₂) (c : FunMap Idx Nat)
    (hc : GrantsOnly (fun f => (c f).isSome) mv) :
    ofair FW₁ ∗ OFair.counts c ⊢@{iProp B GF} |==> (ofair FW₂ ∗
      OFair.counts (fun f => (c f).map (· + (mv f).grants)) ∗
      [∗map] k ↦ fw ∈ FW₁, ∃ e, OFair.wit k fw.1 e ∗ OFair.outcome k fw.1 e (mv fw.1)) := by
  unfold ofair
  iintro ⟨⟨%Ns, %Rs, %E, %⟨hN, hR⟩, HN, HR, HE, HM⟩, Hc⟩
  obtain ⟨E', hE'⟩ : ∃ E' : Idx → Nat, ∀ f, E' f = E f + (mv f).grants := ⟨_, fun _ => rfl⟩
  imod OFair.countsAuth_counts_update mv E E' hE' c hc $$ [$HE $Hc] with ⟨HE, Hc⟩
  icases OFair.countsAuth_granted E' $$ HE with ⟨HE, #HG⟩
  have hrel : MapForall2 (fun _ fw₁ fw₂ =>
      fw₂.1 = fw₁.1 ∧ fw₁.2.Move (mv fw₁.1) fw₂.2) FW₁ FW₂ := h
  have hpt : ∀ k (fw₁ fw₂ : Idx × FairWitness),
      (fw₂.1 = fw₁.1 ∧ fw₁.2.Move (mv fw₁.1) fw₂.2) →
      iprop((□ ∀ f, OFair.granted f (E' f)) ∗ OFair.witInv E k fw₁.1 fw₁.2) ⊢@{iProp B GF}
        |==> (OFair.witInv E' k fw₂.1 fw₂.2 ∗
          ∃ e, OFair.wit k fw₁.1 e ∗ OFair.outcome k fw₁.1 e (mv fw₁.1)) := by
    rintro k ⟨f, w₁⟩ ⟨f₂, w₂⟩ ⟨hf, hw⟩
    simp only at hf hw ⊢
    subst f₂
    have hEE : E f ≤ E' f := by
      rw [hE']
      omega
    cases w₁ with
    | granted =>
      cases w₂ with
      | waiting _ => cases hm : mv f <;> simp [hm, FairWitness.Move] at hw
      | granted =>
        simp only [OFair.witInv]
        iintro ⟨#HG, %e, %he, #Hw⟩
        ihave #Hg : OFair.granted f (e + 1) $$ [HG]
        · iapply OFair.granted_mono (show e + 1 ≤ E' f by omega)
          iapply HG
        imodintro
        isplitl []
        · iexists e
          iframe Hw
          ipureintro
          omega
        · iexists e
          iframe Hw
          iapply OFair.granted_outcome
          iexact Hg
    | waiting b =>
      cases hm : mv f with
      | drop =>
        have hE : E' f = E f := by simp [hE', hm]
        cases w₂ with
        | granted => simp [hm, FairWitness.Move] at hw
        | waiting b' =>
          simp only [hm, FairWitness.Move] at hw
          have hle : (b' : Fuel) +ₕ 1 ≤ (b : Fuel) := by
            rw [nadd_one, natCast_def, natCast_def, ← ofNat_succ, ofNat_le_ofNat_iff]
            omega
          simp only [OFair.witInv, OFair.outcome, hE]
          iintro ⟨-, #Hw, %α, %hα, Hc⟩
          imod OFair.cred_mono (Ordinal.le_trans hle hα) $$ Hc with Hc
          icases (OFair.cred_split k _ _).mp $$ Hc with ⟨Hb, H1⟩
          imodintro
          isplitl [Hb]
          · iframe Hw
            iexists (b' : Fuel)
            iframe Hb
            ipureintro
            exact Ordinal.le_rfl
          · iexists E f
            iframe Hw
            ileft
            iexact H1
      | stay =>
        have hE : E' f = E f := by simp [hE', hm]
        cases w₂ with
        | granted => simp [hm, FairWitness.Move] at hw
        | waiting b' =>
          simp only [hm, FairWitness.Move] at hw
          have hle : (b' : Fuel) ≤ (b : Fuel) := by
            rw [natCast_def, natCast_def, ofNat_le_ofNat_iff]
            exact hw
          simp only [OFair.witInv, OFair.outcome, hE]
          iintro ⟨-, #Hw, %α, %hα, Hc⟩
          imodintro
          isplitl
          · iframe Hw
            iexists α
            iframe Hc
            ipureintro
            exact Ordinal.le_trans hle hα
          · iexists E f
            iframe Hw
      | reset =>
        have hE : E' f = E f + 1 := by simp [hE', hm]
        cases w₂ with
        | waiting _ => simp [hm, FairWitness.Move] at hw
        | granted =>
          simp only [OFair.witInv, OFair.outcome]
          iintro ⟨#HG, #Hw, -⟩
          ihave #Hg : OFair.granted f (E f + 1) $$ [HG]
          · rw [← hE]
            iapply HG
          imodintro
          isplitl []
          · iexists E f
            iframe Hw
            ipureintro
            omega
          · iexists E f
            iframe Hw Hg
  icases (BigSepM.bigSepM_intro (m := FW₁) (Φ := fun _ _ =>
      iprop(□ ∀ f, OFair.granted f (E' f) : iProp B GF)) fun _ => .rfl) $$ HG with HGs
  icases (BiEntails.of_eq BigSepM.bigSepM_sep_eq).2 $$ [HGs HM] with HM
  · isplitl [HGs]
    · iexact HGs
    · iexact HM
  imod bigSepM_mapForall2_bupd hrel hpt $$ HM with ⟨HM, HO⟩
  imodintro
  iframe Hc HO
  iexists Ns, Rs, E'
  iframe HN HR HE HM
  ipureintro
  refine ⟨fun k hk => (h.isSome_iff k).mp (hN k hk), fun k f e hk => ?_⟩
  obtain ⟨w₁, e₁⟩ := hR k f e hk
  obtain ⟨w₂, e₂, -⟩ := h.lookup_left e₁
  exact ⟨w₂, e₂⟩

/-! ## The initial state -/

/-- The whole authority of the empty maps of credit names and of records, and of the counts at
zero, which the initial element of the model gives (`ownBaseIn_modelInit`), are the invariant of
no fairness witness and the user's half of the counts. -/
theorem ofair_init :
    OWit.namesAuth ModelIn.fairWit ∅ ∗ OFair.recordAuth ∅ ∗
        ownOf (Component.base.comp ModelIn.counts)
          (fun _ => MonoNat.auth (.own 1) (MaxNat.ofNat 0) : Idx → MonoNat) ⊢@{iProp B GF}
      ofair (∅ : FairWitMap (Idx × FairWitness)) ∗ OFair.counts fun _ => some 0 := by
  have hsplit : (fun _ => MonoNat.auth (.own 1) (MaxNat.ofNat 0) : Idx → MonoNat) =
      (fun _ => MonoNat.auth (.own (Qp.half 1)) (MaxNat.ofNat 0)) •
        fun _ => (some 0 : Option Nat).elim UORA.unit
          fun e => MonoNat.auth (.own (Qp.half 1)) (MaxNat.ofNat e) :=
    funext fun _ => (OFair.half_op 0).symm
  unfold ofair OFair.countsAuth OFair.counts
  rw [hsplit]
  iintro ⟨HN, HR, HC⟩
  icases ownOf_op.mp $$ HC with ⟨HE, HC⟩
  iframe HC
  iexists ∅, ∅, fun _ => 0
  iframe HN HR HE
  isplitr
  · ipureintro
    simp [get?_empty]
  · iapply BigSepM.bigSepM_empty.mpr
    iempintro

end Ofair

end Lantana.Model

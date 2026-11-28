/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Iris.Algebra.Functions
public import Iris.Algebra.Lib.MonoNat
public import Lantana.BaseLogic.FairWitness
public import Lantana.BaseLogic.Model.OWit
public import Lantana.BaseLogic.Model.OPredsBase
public import Lantana.Prelude.FunMap

/-! # The ghost state of fairness witnesses

The grants of every assumption are counted: `OFair.counts` is the user's half of the exact
counts, `OFair.count` its part for one assumption, `OFair.granted` a lower bound.  A witness
(`OFair.wit`) records the count at its allocation and its bound; its credits are in the cameras
of `OWit`.  The invariant `ofair FW` keeps the model's half; `ofair_extends` adds witnesses,
`ofair_move` counts the grants of a step and gives every witness its `OFair.outcome`,
`OFair.fuels` is the induction package.
See `docs/fairness.md`. -/

@[expose] public noncomputable section

namespace Lantana.Model

open Iris Iris.BI Iris.ProofMode Iris.Std LawfulPartialMap
open Ordinals Ordinal
open Fairness.FairnessAssumption (CounterMove GrantsOnly)
open scoped Lantana.Measure

/-- The ghost state of fairness witnesses that a world provides: the cameras of `OWit` for the
credits, a map of records and the counts of the assumptions. -/
class OFairGpreS (Idx : outParam Type) (GF : BundledGFunctors) where
  witG : OWitGpreS GF
  recordG : GhostMapG GF FairWitnessId (Idx × Nat) FairWitnessMap
  countsG : ElemG GF (constOF (Idx → MonoNat))

/-- The ghost state of fairness witnesses: the names of its two maps and of the counts. -/
class OFairGS (Idx : outParam Type) (GF : BundledGFunctors) extends OFairGpreS Idx GF where
  /-- The ghost name of the map of credit names. -/
  credName : GName
  /-- The ghost name of the map of records: the assumption and the count at the allocation. -/
  recordName : GName
  /-- The ghost name of the counts. -/
  countsName : GName

/-- The ghost state of `OWit` that holds the credits of fairness witnesses. -/
@[reducible] def OFairGS.witGS {Idx : Type} {GF : BundledGFunctors} [OFairGS Idx GF] :
    OWitGS GF where
  toOWitGpreS := OFairGpreS.witG (Idx := Idx)
  namesName := OFairGS.credName (Idx := Idx) (GF := GF)

attribute [reducible] OFairGpreS.witG OFairGpreS.recordG OFairGpreS.countsG
attribute [local instance] OFairGpreS.witG OFairGpreS.recordG OFairGpreS.countsG OFairGS.witGS

namespace OFair

variable {Idx : Type} {GF : BundledGFunctors} [OFairGS Idx GF]

open Classical in
/-- The assumption `f` has been granted at least `e` times (persistent). -/
def granted (f : Idx) (e : Nat) : IProp GF :=
  iOwn (F := constOF (Idx → MonoNat)) (OFairGS.countsName (Idx := Idx) (GF := GF))
    (discreteFunSingleton f (◯MN ⟨e⟩))

/-- The user's half of the counts of the family `c`: every `f` with `c f = some e` has been
granted exactly `e` times. -/
def counts (c : FunMap Idx Nat) : IProp GF :=
  iOwn (F := constOF (Idx → MonoNat)) (OFairGS.countsName (Idx := Idx) (GF := GF))
    fun f => (c f).elim UORA.unit fun e => ●MN{DFrac.own (Qp.half 1)} ⟨e⟩

open Classical in
/-- The user's half of the count of `f` alone: `f` has been granted exactly `e` times. -/
def count (f : Idx) (e : Nat) : IProp GF :=
  iOwn (F := constOF (Idx → MonoNat)) (OFairGS.countsName (Idx := Idx) (GF := GF))
    (discreteFunSingleton f (●MN{DFrac.own (Qp.half 1)} ⟨e⟩))

/-- The credits of the fairness witness `k` are below `a` (persistent). -/
def bound (k : FairWitnessId) (a : Fuel) : IProp GF :=
  OWit.bound k a

/-- `k` is a fairness witness of the assumption `f`, allocated after `e` grants, with a natural
bound (persistent). -/
def wit (k : FairWitnessId) (f : Idx) (e : Nat) : IProp GF :=
  iprop((OFairGS.recordName (Idx := Idx) (GF := GF) ↪◯MAP[k]{DFrac.discard} (f, e)) ∗
    granted f e ∗ ∃ b : Nat, bound k b)

/-- `a` credits of the fairness witness `k`. -/
def cred (k : FairWitnessId) (a : Fuel) : IProp GF :=
  OWit.cred k a

/-- The model's half of the counts: every `f` has been granted exactly `E f` times. -/
def countsAuth (E : Idx → Nat) : IProp GF :=
  iOwn (F := constOF (Idx → MonoNat)) (OFairGS.countsName (Idx := Idx) (GF := GF))
    fun f => ●MN{DFrac.own (Qp.half 1)} ⟨E f⟩

/-- The authoritative map of records. -/
def recordAuth (Rs : FairWitnessMap (Idx × Nat)) : IProp GF :=
  OFairGS.recordName (Idx := Idx) (GF := GF) ↪●MAP Rs

/-- The content of the invariant for one witness of `f`, at the counts `E`. -/
@[reducible] def witInv (E : Idx → Nat) (k : FairWitnessId) (f : Idx) : FairWitness → IProp GF
  | .waiting b => iprop(wit k f (E f) ∗ ∃ α, ⌜(b : Fuel) ≤ α⌝ ∗ cred k α)
  | .granted => iprop(∃ e, ⌜e < E f⌝ ∗ wit k f e)

/-- What a move gives to the witness `k` of `f`, allocated after `e` grants. -/
@[reducible] def outcome (k : FairWitnessId) (f : Idx) (e : Nat) : CounterMove → IProp GF
  | .drop => iprop(cred k 1 ∨ granted f (e + 1))
  | .reset => granted f (e + 1)
  | .stay => iprop(emp)

instance granted_persistent (f : Idx) (e : Nat) : Persistent (granted (GF := GF) f e) := by
  unfold granted; infer_instance

instance granted_timeless (f : Idx) (e : Nat) : Timeless (granted (GF := GF) f e) := by
  unfold granted; infer_instance

instance counts_timeless (c : FunMap Idx Nat) : Timeless (counts (GF := GF) c) := by
  unfold counts; infer_instance

instance count_timeless (f : Idx) (e : Nat) : Timeless (count (GF := GF) f e) := by
  unfold count; infer_instance

instance bound_persistent (k : FairWitnessId) (a : Fuel) : Persistent (bound (GF := GF) k a) := by
  unfold bound; infer_instance

instance bound_timeless (k : FairWitnessId) (a : Fuel) : Timeless (bound (GF := GF) k a) := by
  unfold bound; infer_instance

instance wit_persistent (k : FairWitnessId) (f : Idx) (e : Nat) :
    Persistent (wit (GF := GF) k f e) := by
  unfold wit; infer_instance

instance wit_timeless (k : FairWitnessId) (f : Idx) (e : Nat) :
    Timeless (wit (GF := GF) k f e) := by
  unfold wit; infer_instance

instance cred_timeless (k : FairWitnessId) (a : Fuel) : Timeless (cred (GF := GF) k a) := by
  unfold cred; infer_instance

instance countsAuth_timeless (E : Idx → Nat) : Timeless (countsAuth (GF := GF) E) := by
  unfold countsAuth; infer_instance

instance recordAuth_timeless (Rs : FairWitnessMap (Idx × Nat)) :
    Timeless (recordAuth (GF := GF) Rs) := by
  unfold recordAuth; infer_instance

instance witInv_timeless (E : Idx → Nat) (k : FairWitnessId) (f : Idx) (w : FairWitness) :
    Timeless (witInv (GF := GF) E k f w) := by
  cases w <;> infer_instance

instance outcome_timeless (k : FairWitnessId) (f : Idx) (e : Nat) (m : CounterMove) :
    Timeless (outcome (GF := GF) k f e m) := by
  cases m <;> infer_instance

/-! ### The counts -/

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
    (●MN{DFrac.own (Qp.half 1)} ⟨n⟩ : MonoNat) • (●MN{DFrac.own (Qp.half 1)} ⟨n⟩) =
      (●MN ⟨n⟩ : MonoNat) := by
  rw [← MonoNat.auth_dfrac_op, DFrac.op_own, Qp.half_add_half]

private instance lb_coreId (E : Idx → Nat) :
    ORA.CoreId (fun f => ◯MN ⟨E f⟩ : Idx → MonoNat) :=
  ORA.coreId_iff_core_eqv_self.mpr (funext fun f =>
    (DiscreteFun.core_apply _ f).trans (ORA.coreId_iff_core_eqv_self.mp inferInstance))

theorem granted_mono {f : Idx} {e e' : Nat} (h : e' ≤ e) :
    granted f e ⊢@{IProp GF} granted f e' := by
  classical
  unfold granted
  refine iOwn_mono (singleton_inc ?_)
  rw [discreteFunSingleton_self]
  exact MonoNat.lb_mono _ _ h

theorem granted_zero (f : Idx) : ⊢@{IProp GF} |==> granted f 0 := by
  classical
  unfold granted
  rw [show (◯MN ⟨0⟩ : MonoNat) = UORA.unit from rfl, discreteFunSingleton_unit_eq]
  exact iOwn_unit

theorem counts_granted {c : FunMap Idx Nat} {f : Idx} {e : Nat} (h : c f = some e) :
    counts c ⊢@{IProp GF} granted f e := by
  classical
  unfold counts granted
  refine iOwn_mono (singleton_inc ?_)
  simp only [h, Option.elim]
  exact MonoNat.included _ _

theorem counts_granted_le {c : FunMap Idx Nat} {f : Idx} {e e' : Nat} (h : c f = some e) :
    counts c ∗ granted f e' ⊢@{IProp GF} ⌜e' ≤ e⌝ := by
  classical
  unfold counts granted
  iintro ⟨Hc, Hg⟩
  icases iOwn_cmraValid_op $$ [$Hc $Hg] with %hv
  ipureintro
  have hf := hv f
  simp only [DiscreteFun.op_apply, h, Option.elim, discreteFunSingleton_self] at hf
  exact ((MonoNat.both_dfrac_valid _ _ _).mp hf).2

/-- `counts` splits along families with disjoint domains. -/
theorem counts_union {c₁ c₂ : FunMap Idx Nat} (h : ∀ f, c₁ f = none ∨ c₂ f = none) :
    counts (fun f => (c₁ f).or (c₂ f)) ⊣⊢@{IProp GF} counts c₁ ∗ counts c₂ := by
  unfold counts
  refine (BiEntails.of_eq (congrArg (iOwn _) (funext fun f => ?_))).trans iOwn_op
  rw [DiscreteFun.op_apply]
  rcases h f with h₁ | h₂
  · simp only [h₁, Option.none_or, Option.elim]
    exact UORA.unit_left_id.symm
  · simp only [h₂, Option.or_none, Option.elim]
    exact ORA.unit_right_id.symm

theorem counts_none : ⊢@{IProp GF} |==> counts fun (_ : Idx) => none := by
  unfold counts
  exact iOwn_unit (F := constOF (Idx → MonoNat)) (ε := (UORA.unit : Idx → MonoNat))

theorem counts_congr {c c' : FunMap Idx Nat} (h : ∀ f, c f = c' f) :
    counts c ⊢@{IProp GF} counts c' := by
  rw [funext h]

/-- The count of `f` alone is the bundle with `f` alone. -/
theorem counts_singleton [DecidableEq Idx] (f : Idx) (e : Nat) :
    counts (insert ∅ f e) ⊣⊢@{IProp GF} count f e := by
  unfold counts count
  refine BiEntails.of_eq (congrArg (iOwn _) (funext fun g => ?_))
  by_cases hg : f = g
  · subst hg
    simp [FunMap.insert_apply, discreteFunSingleton, discreteFunInsert]
  · simp [FunMap.insert_apply, discreteFunSingleton, discreteFunInsert, hg, FunMap.empty_apply]

/-- The count of `f` out of a bundle that has it. -/
theorem counts_take [DecidableEq Idx] {c : FunMap Idx Nat} {f : Idx} {e : Nat}
    (h : c f = some e) : counts c ⊣⊢@{IProp GF} count f e ∗ counts (delete c f) := by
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

/-- The count of `f` into a bundle that does not have it. -/
theorem counts_insert [DecidableEq Idx] {c : FunMap Idx Nat} {f : Idx} {e : Nat}
    (h : c f = none) : counts (insert c f e) ⊣⊢@{IProp GF} count f e ∗ counts c := by
  refine (counts_take (by simp [FunMap.insert_apply])).trans (sep_congr_right ?_)
  refine BiEntails.of_eq (congrArg counts (funext fun g => ?_))
  by_cases hg : f = g
  · subst hg
    simp [FunMap.delete_apply, h]
  · simp [FunMap.delete_apply, FunMap.insert_apply, hg]

theorem count_granted (f : Idx) (e : Nat) : count f e ⊢@{IProp GF} granted f e := by
  classical
  exact (counts_singleton f e).2.trans (counts_granted (by simp [FunMap.insert_apply]))

theorem count_granted_le (f : Idx) (e e' : Nat) :
    count f e ∗ granted f e' ⊢@{IProp GF} ⌜e' ≤ e⌝ := by
  classical
  exact (sep_mono_left (counts_singleton f e).2).trans
    (counts_granted_le (by simp [FunMap.insert_apply]))

theorem cred_mono {k : FairWitnessId} {a₀ a₁ : Fuel} (h : a₀ ≤ a₁) :
    cred k a₁ ⊢@{IProp GF} |==> cred k a₀ :=
  OWit.cred_mono h

theorem cred_split (k : FairWitnessId) (a₀ a₁ : Fuel) :
    cred k (a₀ +ₕ a₁) ⊣⊢@{IProp GF} cred k a₀ ∗ cred k a₁ :=
  OWit.cred_split k a₀ a₁

/-- Spending a positive credit strictly lowers the bound. -/
theorem cred_spend {k : FairWitnessId} {a₀ a₁ : Fuel} (h : 0 < a₁) :
    bound k a₀ ∗ cred k a₁ ⊢@{IProp GF} |==> ∃ a₂, ⌜a₂ < a₀⌝ ∗ bound k a₂ :=
  OWit.cred_spend h

theorem wit_granted (k : FairWitnessId) (f : Idx) (e : Nat) :
    wit k f e ⊢@{IProp GF} granted f e := by
  unfold wit
  iintro ⟨-, #Hg, -⟩
  iexact Hg

theorem wit_agree (k : FairWitnessId) (f f' : Idx) (e e' : Nat) :
    wit k f e ⊢@{IProp GF} wit k f' e' -∗ ⌜f = f' ∧ e = e'⌝ := by
  unfold wit
  iintro ⟨H, -⟩ ⟨H', -⟩
  icases ghost_map_elem_agree $$ [$H $H'] with %h
  ipureintro
  exact Prod.mk.inj h

theorem wit_count_le (k : FairWitnessId) (f : Idx) (e e' : Nat) :
    wit k f e ∗ count f e' ⊢@{IProp GF} ⌜e ≤ e'⌝ := by
  iintro ⟨Hw, Hc⟩
  icases wit_granted k f e $$ Hw with Hg
  iapply count_granted_le f e' e
  iframe

theorem wit_counts_le {c : FunMap Idx Nat} {k : FairWitnessId} {f : Idx} {e e' : Nat}
    (h : c f = some e') : wit k f e ∗ counts c ⊢@{IProp GF} ⌜e ≤ e'⌝ := by
  iintro ⟨Hw, Hc⟩
  icases wit_granted k f e $$ Hw with Hg
  iapply counts_granted_le h
  iframe

private theorem granted_outcome (k : FairWitnessId) (f : Idx) (e : Nat) (m : CounterMove) :
    granted f (e + 1) ⊢@{IProp GF} outcome k f e m := by
  cases m
  · exact .rfl
  · iintro #H
    iright
    iexact H
  · iintro -
    iempintro

/-! ### The model's half -/

private theorem countsAuth_granted_le (E : Idx → Nat) (f : Idx) (e : Nat) :
    countsAuth E ∗ granted f e ⊢@{IProp GF} ⌜e ≤ E f⌝ := by
  classical
  unfold countsAuth granted
  iintro ⟨Ha, Hg⟩
  icases iOwn_cmraValid_op $$ [$Ha $Hg] with %hv
  ipureintro
  have hf := hv f
  simp only [DiscreteFun.op_apply, discreteFunSingleton_self] at hf
  exact ((MonoNat.both_dfrac_valid _ _ _).mp hf).2

private theorem countsAuth_granted (E : Idx → Nat) :
    countsAuth E ⊢@{IProp GF} countsAuth E ∗ □ ∀ f, granted f (E f) := by
  classical
  refine persistent_entails_left ?_
  unfold countsAuth granted
  refine (iOwn_mono (a2 := fun f => ◯MN ⟨E f⟩)
    (DiscreteFun.inc_iff.mpr fun _ => MonoNat.included _ _)).trans ?_
  iintro #H
  imodintro
  iintro %f
  iapply iOwn_mono (singleton_inc (ORA.inc_refl _)) $$ H

private theorem countsAuth_counts_agree (E : Idx → Nat) (c : FunMap Idx Nat) :
    countsAuth E ∗ counts c ⊢@{IProp GF} ⌜∀ f e, c f = some e → E f = e⌝ := by
  classical
  unfold countsAuth counts
  iintro ⟨Ha, Hc⟩
  icases iOwn_cmraValid_op $$ [$Ha $Hc] with %hv
  ipureintro
  intro f e h
  have hf := hv f
  simp only [DiscreteFun.op_apply, h, Option.elim] at hf
  exact congrArg MaxNat.toNat ((MonoNat.auth_dfrac_op_valid _ _ _ _).mp hf).2

/-- The counts of the assumptions granted by `mv` go up by one; the user presents them. -/
private theorem countsAuth_counts_update (mv : Idx → CounterMove) (E E' : Idx → Nat)
    (hE : ∀ f, E' f = E f + (mv f).grants) (c : FunMap Idx Nat)
    (hc : GrantsOnly (fun f => (c f).isSome) mv) :
    countsAuth E ∗ counts c ⊢@{IProp GF}
      |==> (countsAuth E' ∗ counts (fun f => (c f).map (· + (mv f).grants))) := by
  iintro ⟨Ha, Hc⟩
  icases countsAuth_counts_agree E c $$ [$Ha $Hc] with %hag
  have hupd : ((fun f => ●MN{DFrac.own (Qp.half 1)} ⟨E f⟩ : Idx → MonoNat) •
        fun f => (c f).elim UORA.unit fun e => ●MN{DFrac.own (Qp.half 1)} ⟨e⟩) ~~>
      ((fun f => ●MN{DFrac.own (Qp.half 1)} ⟨E' f⟩ : Idx → MonoNat) •
        fun f => ((c f).map (· + (mv f).grants)).elim UORA.unit
          fun e => ●MN{DFrac.own (Qp.half 1)} ⟨e⟩) := by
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
  icases iOwn_op.mpr $$ [$Ha $Hc] with H
  imod iOwn_update hupd $$ H with H
  icases iOwn_op.mp $$ H with ⟨Ha, Hc⟩
  imodintro
  isplitl [Ha]
  · iexact Ha
  · iexact Hc

end OFair

/-! ## The invariant `ofair` -/

section Ofair

variable {Idx : Type} {GF : BundledGFunctors} [OFairGS Idx GF]

/-- The invariant of the ghost state of fairness witnesses: the credit names and the records are
those of witnesses of `FW`, and the model's half of the counts `E` is related to every witness
of `FW` by `OFair.witInv`. -/
def ofair (FW : FairWitnessMap (Idx × FairWitness)) : IProp GF :=
  iprop(∃ (Ns : FairWitnessMap GName) (Rs : FairWitnessMap (Idx × Nat)) (E : Idx → Nat),
    ⌜(∀ k, (get? Ns k).isSome → (get? FW k).isSome) ∧
      ∀ k f e, get? Rs k = some (f, e) → ∃ w, get? FW k = some (f, w)⌝ ∗
    OWit.namesAuth Ns ∗ OFair.recordAuth Rs ∗ OFair.countsAuth E ∗
    [∗map] k ↦ fw ∈ FW, OFair.witInv E k fw.1 fw.2)

instance ofair_timeless (FW : FairWitnessMap (Idx × FairWitness)) :
    Timeless (ofair (GF := GF) FW) := by
  unfold ofair; infer_instance

theorem ofair_lookup_wit (FW : FairWitnessMap (Idx × FairWitness)) (k : FairWitnessId) (f : Idx)
    (e : Nat) :
    ofair FW ∗ OFair.wit k f e ⊢@{IProp GF} ofair FW ∗ ⌜∃ w, get? FW k = some (f, w)⌝ := by
  unfold ofair OFair.recordAuth OFair.wit
  iintro ⟨⟨%Ns, %Rs, %E, %hwf, HN, HR, HE, HM⟩, #Hw, -⟩
  icases ghost_map_lookup $$ HR Hw with %hk
  isplitl
  · iexists Ns, Rs, E
    iframe HN HR HE HM
    ipureintro
    exact hwf
  · ipureintro
    exact hwf.2 k f e hk

/-- The fairness witnesses of `R` are in `FW`. -/
theorem ofair_lookup_witnesses (FW : FairWitnessMap (Idx × FairWitness)) (R : FairWitnessIds) :
    ofair FW ∗ ([∗set] k ∈ R, ∃ f e, OFair.wit k f e) ⊢@{IProp GF}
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

/-- One waiting witness at a fresh id, at a count above a lower bound. -/
private theorem ofair_insert {FW : FairWitnessMap (Idx × FairWitness)} {k : FairWitnessId}
    (hk : get? FW k = none) (f : Idx) (e₀ b : Nat) :
    ofair FW ∗ OFair.granted f e₀ ⊢@{IProp GF}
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
  imod ghost_map_insert_persist k (f, E f) hRs $$ HR with ⟨HR, #Hw⟩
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

/-- `Extends` without the first id of `new`. -/
private theorem extends_delete {new : FairWitnessMap Idx}
    {FW₁ FW₂ : FairWitnessMap (Idx × FairWitness)} {k : FairWitnessId} {f : Idx}
    (hk : get? new k = none)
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

/-- A user round adds the witnesses of `new`, with their assumptions and counts above the lower
bounds `lb`. -/
theorem ofair_extends {new : FairWitnessMap Idx} {FW₁ FW₂ : FairWitnessMap (Idx × FairWitness)}
    (h : FairWitnesses.Extends new FW₁ FW₂) (lb : FairWitnessId → Nat) :
    ofair FW₁ ⊢@{IProp GF} ([∗map] k ↦ f ∈ new, OFair.granted f (lb k)) ==∗ ofair FW₂ ∗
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
    imod ih (extends_delete hk h) $$ H HG with ⟨H, HB⟩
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
theorem ofair_move {mv : Idx → CounterMove} {FW₁ FW₂ : FairWitnessMap (Idx × FairWitness)}
    (h : FairWitnesses.Move mv FW₁ FW₂) (c : FunMap Idx Nat)
    (hc : GrantsOnly (fun f => (c f).isSome) mv) :
    ofair FW₁ ∗ OFair.counts c ⊢@{IProp GF} |==> (ofair FW₂ ∗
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
      iprop((□ ∀ f, OFair.granted (GF := GF) f (E' f)) ∗ OFair.witInv E k fw₁.1 fw₁.2) ⊢
        |==> (OFair.witInv (GF := GF) E' k fw₂.1 fw₂.2 ∗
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
      iprop(□ ∀ f, OFair.granted (GF := GF) f (E' f))) fun _ => .rfl) $$ HG with HGs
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

end Ofair

/-- The ghost names of fairness witnesses. -/
structure OFairNames where
  /-- The map of credit names. -/
  cred : GName
  /-- The map of records. -/
  record : GName
  /-- The counts. -/
  counts : GName

/-- The ghost state of fairness witnesses at the names `γ`, over the world's cameras. -/
@[reducible] def OFairGS.ofNames {Idx : Type} {GF : BundledGFunctors} [OFairGpreS Idx GF]
    (γ : OFairNames) : OFairGS Idx GF where
  credName := γ.cred
  recordName := γ.record
  countsName := γ.counts

/-- `ofair_alloc` at ghost names `γ`. -/
theorem ofair_alloc_names {Idx : Type} {GF : BundledGFunctors} [OFairGpreS Idx GF] :
    ⊢@{IProp GF} |==> ∃ γ : OFairNames, letI := OFairGS.ofNames (Idx := Idx) (GF := GF) γ;
      iprop(ofair (∅ : FairWitnessMap (Idx × FairWitness)) ∗ OFair.counts fun _ => some 0) := by
  have hsplit : (fun _ => ●MN ⟨0⟩ : Idx → MonoNat) =
      (fun _ => ●MN{DFrac.own (Qp.half 1)} ⟨0⟩) •
        fun _ => (some 0 : Option Nat).elim UORA.unit fun e => ●MN{DFrac.own (Qp.half 1)} ⟨e⟩ :=
    funext fun _ => (OFair.half_op 0).symm
  imod ghost_map_alloc_empty (GF := GF) (K := Oid) (V := GName) (H := OidMap) with ⟨%γc, HN⟩
  imod ghost_map_alloc_empty (GF := GF) (K := FairWitnessId) (V := Idx × Nat)
    (H := FairWitnessMap) with ⟨%γr, HR⟩
  imod iOwn_alloc (F := constOF (Idx → MonoNat)) (GF := GF)
    ((fun _ => ●MN{DFrac.own (Qp.half 1)} ⟨0⟩) •
      fun _ => (some 0 : Option Nat).elim UORA.unit fun e => ●MN{DFrac.own (Qp.half 1)} ⟨e⟩)
    (by rw [← hsplit]; exact fun _ => MonoNat.auth_valid _) with ⟨%γn, HC⟩
  icases iOwn_op.mp $$ HC with ⟨HE, HC⟩
  imodintro
  iexists ⟨γc, γr, γn⟩
  unfold ofair OWit.namesAuth OFair.recordAuth OFair.countsAuth OFair.counts
  isplitl [HN HR HE]
  · iexists ∅, ∅, fun _ => 0
    isplitr
    · ipureintro
      simp [get?_empty]
    isplitl [HN]
    · iexact HN
    isplitl [HR]
    · iexact HR
    isplitl [HE]
    · iexact HE
    · iapply BigSepM.bigSepM_empty.mpr
      iempintro
  · iexact HC

/-- Allocation of the ghost state of fairness witnesses, with no witness and the counts of all
assumptions at `0`. -/
theorem ofair_alloc {Idx : Type} {GF : BundledGFunctors} [OFairGpreS Idx GF] :
    ⊢@{IProp GF} |==> ∃ _ : OFairGS Idx GF,
      ofair (∅ : FairWitnessMap (Idx × FairWitness)) ∗ OFair.counts fun _ => some 0 := by
  imod ofair_alloc_names (Idx := Idx) (GF := GF) with ⟨%γ, H⟩
  imodintro
  iexists OFairGS.ofNames γ
  iexact H

/-! ## The induction package -/

namespace OFair

variable {Idx : Type} {GF : BundledGFunctors} [OSatGS GF] [OFairGS Idx GF]

/-- The induction package of a fairness witness: its bound `α`, below `ω`, and the fuels of `F`
scaled by `α`. -/
def fuels (k : FairWitnessId) (α : Fuel) (F : OidMap (Layer × Measure)) : IProp GF :=
  iprop(⌜α < ω⌝ ∗ bound k α ∗ OPreds.collectFuels α F)

instance fuels_timeless (k : FairWitnessId) (α : Fuel) (F : OidMap (Layer × Measure)) :
    Timeless (fuels (GF := GF) k α F) := by
  unfold fuels; infer_instance

theorem fuels_init (k : FairWitnessId) (f : Idx) (e : Nat) :
    wit k f e ⊢@{IProp GF} ∃ α, fuels k α ∅ := by
  unfold wit fuels OPreds.collectFuels
  iintro ⟨-, -, %b, #Hb⟩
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
theorem fuels_add (k : FairWitnessId) (α : Fuel) (F : OidMap (Layer × Measure)) (g : Oid)
    (ℓ : Layer) (μ : Measure) :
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
theorem fuels_decr (k : FairWitnessId) (α : Fuel) (F : OidMap (Layer × Measure)) :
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
